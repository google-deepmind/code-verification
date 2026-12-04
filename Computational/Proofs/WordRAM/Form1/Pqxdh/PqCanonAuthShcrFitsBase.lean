/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthShcrDomShort  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KeyIndSigGdhHaltsClosed  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ShcrAssemblyH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhDW
import Computational.Proofs.WordRAM.Form1.PqT1TightHalts
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.NatRangeDispatchAuthS
import Computational.Proofs.WordRAM.Compile.ShcrPreSmallAH
import Computational.Proofs.WordRAM.Compile.ShcrPreSessAH
import Computational.Proofs.WordRAM.Compile.ShcrPostSmallAH
import Computational.Proofs.WordRAM.Compile.ShcrPostSessAH
import Computational.Proofs.WordRAM.Compile.ShcrBoundsAH
import Computational.Proofs.WordRAM.Compile.ShcrSyncAH

/-!
# `(c0, c1)`-Split `compFitsW` & State-Shape Closure for `canonAuShcrR2` (`PqCanonAuthShcrFits`)

**Not trusted.** Untrusted proof module (`std3` axioms only).

Proves all six per-phase `compFitsW` obligations (`init`, `handlePre`, `chDone`, `resume`,
`handlePost`, `finish`) and `(c0, c1)`-split `Shp.unif pqCap` state reachability for
`canonAuShcrR2 S b w hw0` across **all** `64 ≤ w ≤ 192`, **all** `b : QueryBudget`, **all**
`SetupFits32 S`, and **arbitrary** `n : Nat` (**zero** `n ≤ ramWireMax` hypothesis):

1. **`(c0, c1)`-Split `AuthArmHyp` (`shcrArmHyp_c0c1`, §1):**
   Steps `Bk` by `shcrδ = 2 ^ 31` only on online (`kind = 0`) steps + `resume`
   (`c0 ≤ min b.q_on b.q_total + 1`), and steps `Nk` by `2048` on offline (`kind ≠ 0`) RO steps
   (`c1 ≤ b.q_total`), using `n / 256` block scaling so `16 * w * (2048 * Bm + 1) < 2 ^ w` holds
   directly from `RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n)`
   across `64 ≤ w ≤ 192` with zero upper bound on `n`.
2. **Non-Canonical `AuthPTag` Widening & Parameter-Free `compCheckSigAff` (§2):**
   Exploits `canonAuthPTagQuery W inj t e = inj t e` whenever `canonAuthPTag W t = t`, reducing
   widening `compQFit` on `shcrAuth1KeyKindProgH` solely to `.sigSign 33` and `.sigVerify 33`,
   which `compCheckSigAff` discharges by `rfl` from `Sat sEnc _ (Shp.unif pqCap Bm Nm _)`.
3. **Offline RO `(c0, c1 + 1)` `Sat` Preservation & All 6 `canonAuShcrR2` `compFitsW`s (§3–§4):**
   Combines `ShcrAssemblyH`'s 12-arm `SOK`s with direct `(Bk, Nk + 2048)` preservation on
   `roBaseShadowArmC` / `roRootBaseShadowArmC` (`RoBothAvlReach.roBothAvlInv_tyFits`) and
   `PqCanonClampIn` challenger-input clamping, plus machine-checked witnesses at Regimes A and B
   (`q` up to `2 ^ 30`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrFitsBase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow ramTime)
open _root_.ReductionDsl (AtomicPureOp AtomicSort B Comp Env Expr Iface Ops PB Sig Ty Var bits
  bundleV pqAtomicOps pqAtomicOps_sizeHonest pqAtomicSamplers pqAtomicSamplers_sizeHonest
  pqAtomicSig pqAtomicSig_ioCapSound)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup SetupFits32 authSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec authQT authQenc pqAuthPrimIface preKeyMsgV)
open _root_.SignalPqxdh.Security (authKindCounts stepCostBudget stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame pqxdhRAMTime pqxdhRAMTimeSplit shcrWire)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (pauseTy shcrStTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim compRename embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aNoneAtomicE aRootKdfAtomicE authBaseAtomicTy authBaseShadowStTy authQueryAtomicTy
  authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy baseRoCacheE baseRootRoCacheE
  baseSetRoCacheE baseSetRootRoCacheE corruptKB dispatchAuthQ genOpkKB initPrin1KeyKB registerKB
  roBaseShadowArmC roBothAvlTy roRootBaseShadowArmC roRootShadowStepC roShadowStepC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (
  liftAuthPrim1 shcrAcceptKB shcrAuth1KeyKindProgH shcrBaseArmC shcrKindChDoneC shcrKindFinishC
  shcrKindHandlePostC shcrKindHandlePreC shcrKindInitC shcrKindResumeC shcrSendKC
  syncShcrShadowRespC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_letE)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Form1.ByteRange (sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.NatRange (EnvSat Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks genIfHooks_ansSound
  genIfHooks_smpSound)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pbW pqCap pqCap_mono pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif caps_unif_le unif_mono)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK compFitsW_rename sok_cons_le
  sok_out_le wireEval_rename)
open Computational.Proofs.WordRAM.Compile.NatRangeDispatchAuthS (sok_dispatchAuthQ)
open Computational.Proofs.WordRAM.Compile.AuthArmPrelude (AuthArmHyp)
open Computational.Proofs.WordRAM.Compile.ShcrBoundsAH (initSOKA)
open Computational.Proofs.WordRAM.Compile.ShcrPreSmallAH (preCkC1 preCkC2 preCkC3 preCkC4 preCkC9
  preCkC10 preCkC11 preCkC12)
open Computational.Proofs.WordRAM.Compile.ShcrPreSessAH (preCkC5 preCkC6 preCkC7 preCkC8)
open Computational.Proofs.WordRAM.Compile.ShcrPostSmallAH (postC1 postC2 postC3 postC4 postC9
  postC10 postC11 postC12)
open Computational.Proofs.WordRAM.Compile.ShcrPostSessAH (postC5 postC6 postC7 postC8 resumeArmSOKA)
open Computational.Proofs.WordRAM.Compile.ShcrAssemblyH (shcrStTyA shcr_chDoneSOKA shcr_finishSOKA
  shcr_postOutLe shcr_preOutLe shcrσ1A shcrσ2A shcrσPA shcrπA)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (layNoNat pqAuthPrimAnsBridge valFitsW_of_layNoNat)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (authQLay authQ_layEnc bundleLay
  pbPairLay pbPair_layEnc pbPq_layEnc preKeyMsgLay)
open Computational.Proofs.WordRAM.Form1.KeyIndSigGdhHaltsClosed (NatsLe pqCap_sound
  pqOpHooks_pqCap_sound sat_unif_of_fits)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange CanonWidths PBT
  ansBridgeReSamp canonAuthPTag canonAuthPTagQuery canonAuthPrimC tightWidths widenAeadDom
  widenDmkDom widenPBE widenPBE_self widenSigDom widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrAH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedE_eval
  clampFixedVal clampIn2 clampPhase1 clampPhase3 queriesIn_clampPhase1 queriesIn_clampPhase3
  renClamp1 renClamp3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (CompSim.gsupp_subset
  compFitsW_reSampC gsupp_coins_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthPTagArgLen CompSim.fitsW_args
  WidenRoom compSim_mapQueryComp_inL)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (canonAuthPTagQuery_fitsW_raw
  canonAuthPTagQuery_gsupp_raw nativeAnsAG_reSamp_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhDW (compQFit_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 Pair32Bytes32
  RoBothAvlInv roBothAvlInv_tyFits roRootShadowStepC_preserves roShadowStepC_preserves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthShcrDomShort (AuthQueryShort ShcrPausePtOk
  ShcrRoBothInv avlHStep shcrKindHandlePostC_ok shcrKindHandlePreC_ok shcrKindInitC_clamped_ok
  shcrKindResumeC_clamped_ok shcrReach1 shcrReach2 shcrReachP)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (widenRoom_of_ge64_le192)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (witnessSetup witnessSetup_fits32)

/-! ## §1. `(c0, c1)`-Split `pqCap` Schedule & `AuthArmHyp` (Zero `n ≤ ramWireMax`) -/

/-- Per-online-step `Shp.unif` increment (`2 ^ 31 = 131072 * 16384`). -/
@[expose] def shcrδ : Nat := 2 ^ 31

/-- Answer-shape ceiling (`2 ^ 23 = authAnsCap`). -/
@[expose] def shcrBA : Nat := 2 ^ 23

/-- Adversary/challenger input block ceiling (`32`-byte blocks: `(n / 9 + 31) / 32 ≤ n / 256 + 1`). -/
@[expose] def shcrBpS (n : Nat) : Nat := n / 256 + 65536

/-- Adversary/challenger `.nat` ceiling (`SetupFits32` indices `≤ 2 ^ 32`). -/
@[expose] def shcrNpS (n : Nat) : Nat := n / 256 + 4294967296

/-- Initial `Bk0` base-block ceiling. -/
@[expose] def shcrBk0S (n B_A : Nat) : Nat := max (n / 256) B_A + 65536

/-- Initial `Nk0` nat/list ceiling. -/
@[expose] def shcrNk0S (S : Setup) (b : QueryBudget) (n B_A : Nat) : Nat :=
  max (n / 256) B_A + 8589934592 + 8 * b.q_total +
    S.N_id + S.N_recv + S.N_opk + S.N_no_opk + S.N_send_opk + S.N_send_no_opk

/-- `(c0, c1)`-indexed `Bk` (`Bk` advances ONLY on `kind = 0` queries and `resume`, NEVER on offline RO). -/
@[expose] def shcrBkAt (n B_A c0 : Nat) : Nat :=
  shcrBk0S n B_A + c0 * shcrδ

/-- `(c0, c1)`-indexed `Nk` (`shcrδ` per online step, `2048` per offline RO step). -/
@[expose] def shcrNkAt (S : Setup) (b : QueryBudget) (n B_A c0 c1 : Nat) : Nat :=
  shcrNk0S S b n B_A + c0 * shcrδ + 2048 * c1

/-- Maximum `Bm` across all `c0 ≤ min b.q_on b.q_total + 1`. -/
@[expose] def shcrBmS (_S : Setup) (b : QueryBudget) (n B_A : Nat) : Nat :=
  shcrBk0S n B_A + (min b.q_on b.q_total + 2) * shcrδ + 100000

/-- Maximum `Nm` across all `c0 ≤ min b.q_on b.q_total + 1` and `c1 ≤ b.q_total`. -/
@[expose] def shcrNmS (S : Setup) (b : QueryBudget) (n B_A : Nat) : Nat :=
  max (16384 * shcrBmS S b n B_A)
    (shcrNk0S S b n B_A + 2048 * b.q_total + (min b.q_on b.q_total + 2) * shcrδ + 100000)

/-- Maximum `Kio` (`2048 * Bm`). -/
@[expose] def shcrKioS (S : Setup) (b : QueryBudget) (n B_A : Nat) : Nat :=
  2048 * shcrBmS S b n B_A

/-- Canonical `RoBothAvlInv` key-length ceiling (`87411 = 32 + 4 * (2^17 / 9) + 2^18 / 9`). -/
@[expose] def shcrLKey (n : Nat) : Nat := max (n / 8) 87411

section ScheduleProofs

private theorem ramWidthOK_lt_pow {w T nIO : Nat} (hw : RAMWidthOK w T nIO) :
    (T + nIO + 1) * (w + 1) < 2 ^ w := by
  unfold RAMWidthOK at hw
  exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
    (Nat.pow_le_pow_right (by decide) hw)

private theorem pqxdhRAMTimeMin_quad_lb (S : Setup) (b : QueryBudget) (q_off nIO : Nat) :
    let mOn := min b.q_on b.q_total
    38520487936 * (mOn + 1) * (mOn + 1) +
      1024 * ((b.q_total + 1) * (nIO + 1)) + 1024 ≤ pqxdhRAMTimeMin S b q_off nIO := by
  intro mOn
  have hm_le : mOn + 1 ≤ b.q_total + 1 := Nat.succ_le_succ (Nat.min_le_right _ _)
  have hm_sq : (mOn + 1) * (mOn + 1) ≤ (b.q_total + 1) * (b.q_total + 1) :=
    Nat.mul_le_mul hm_le hm_le
  have hLead : 2 ^ 16 + 64 * ((_root_.SignalPqxdh.authMaxWireLen : Nat) - 32) = 587776 := by
    decide
  have hU0 : 587776 * (mOn + 1) * (mOn + 1) ≤ stepCostBudgetRAM S b := by
    unfold stepCostBudgetRAM
    dsimp only
    rw [hLead]
    have h1 : 587776 * (mOn + 1) * (mOn + 1) ≤ 587776 * (b.q_total + 1) * (b.q_total + 1) := by
      calc 587776 * (mOn + 1) * (mOn + 1)
          = 587776 * ((mOn + 1) * (mOn + 1)) := by ring
        _ ≤ 587776 * ((b.q_total + 1) * (b.q_total + 1)) := Nat.mul_le_mul_left _ hm_sq
        _ = 587776 * (b.q_total + 1) * (b.q_total + 1) := by ring
    exact le_trans h1
      (le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _)
          (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
  have hS0 : 587776 * (mOn + 1) * (mOn + 1) ≤ stepCostBudgetSplitRAM S b q_off := by
    unfold stepCostBudgetSplitRAM
    dsimp only
    rw [hLead]
    exact le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _)
          (le_trans (Nat.le_add_right _ _)
            (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
  have hU : 38520487936 * (mOn + 1) * (mOn + 1) +
      1024 * ((b.q_total + 1) * (nIO + 1)) + 1024 ≤ pqxdhRAMTime S b nIO := by
    unfold pqxdhRAMTime
    dsimp only [ramTime, _root_.MainSecurity.RAMBound.ramTimeK,
      _root_.MainSecurity.RAMBound.ramQueryIOK, _root_.MainSecurity.RAMBound.ramTime0]
    have hmul : 38520487936 * (mOn + 1) * (mOn + 1) ≤ 65536 * stepCostBudgetRAM S b := by
      have heq : 38520487936 * (mOn + 1) * (mOn + 1) =
          65536 * (587776 * (mOn + 1) * (mOn + 1)) := by ring
      rw [heq]
      exact Nat.mul_le_mul_left 65536 hU0
    exact Nat.add_le_add (Nat.add_le_add hmul le_rfl) le_rfl
  have hSp : 38520487936 * (mOn + 1) * (mOn + 1) +
      1024 * ((b.q_total + 1) * (nIO + 1)) + 1024 ≤ pqxdhRAMTimeSplit S b q_off nIO := by
    unfold pqxdhRAMTimeSplit
    dsimp only [ramTime, _root_.MainSecurity.RAMBound.ramTimeK,
      _root_.MainSecurity.RAMBound.ramQueryIOK, _root_.MainSecurity.RAMBound.ramTime0]
    have hmul : 38520487936 * (mOn + 1) * (mOn + 1) ≤ 65536 * stepCostBudgetSplitRAM S b q_off := by
      have heq : 38520487936 * (mOn + 1) * (mOn + 1) =
          65536 * (587776 * (mOn + 1) * (mOn + 1)) := by ring
      rw [heq]
      exact Nat.mul_le_mul_left 65536 hS0
    exact Nat.add_le_add (Nat.add_le_add hmul le_rfl) le_rfl
  exact le_min hU hSp

private theorem shcrKio_regime {w n nd bm mOn wMin wMax cW cBm mCut : Nat}
    (hwLo : wMin ≤ w) (hwHi : w ≤ wMax)
    (h16 : 16 * wMax = cW) (hcBm : cW * 2048 = cBm)
    (hdiv256 : 256 * nd ≤ n)
    (hBm_ub : bm ≤ nd + ((mOn + 2) * 2147483648 + 8554144))
    (hTLt : 5007663431680 * ((mOn + 1) * (mOn + 1)) + 133120 * n < 2 ^ w)
    (hSmall : 2 * (cBm * ((mCut + 1) * 2147483648 + 8554144) + cW) ≤ 2 ^ wMin)
    (hNd2 : 2 * cBm ≤ 133120 * 256)
    (hStep1 : 2156037792 ≤ 1516352 * (mCut + 1))
    (hStep3 : cBm * 2149000000 + cW ≤ 5007663431680 * (mCut + 1)) :
    16 * w * (2048 * bm + 1) < 2 ^ w := by
  have hpow : 2 ^ wMin ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hwLo
  have hw_mul : 16 * w * (2048 * bm + 1) ≤
      cBm * nd + (cBm * ((mOn + 2) * 2147483648 + 8554144) + cW) := by
    have hw16 : 16 * w ≤ cW := h16 ▸ Nat.mul_le_mul_left 16 hwHi
    calc 16 * w * (2048 * bm + 1)
        ≤ cW * (2048 * bm + 1) := Nat.mul_le_mul_right _ hw16
      _ = cBm * bm + cW := by rw [← hcBm]; ring
      _ ≤ cBm * (nd + ((mOn + 2) * 2147483648 + 8554144)) + cW :=
          Nat.add_le_add_right (Nat.mul_le_mul_left cBm hBm_ub) cW
      _ = cBm * nd + (cBm * ((mOn + 2) * 2147483648 + 8554144) + cW) := by ring
  have hnd2_le : 2 * (cBm * nd) ≤ 133120 * n := by
    have hmul : 2 * (cBm * nd) * 256 = (2 * cBm) * (256 * nd) := by ring
    have hle : (2 * cBm) * (256 * nd) ≤ (133120 * 256) * n := Nat.mul_le_mul hNd2 hdiv256
    have hrhs : (133120 * 256) * n = (133120 * n) * 256 := by ring
    exact Nat.le_of_mul_le_mul_right (hmul.trans_le (hle.trans_eq hrhs)) (by decide : 0 < 256)
  by_cases hm : mOn < mCut
  · have hm_le : mOn + 2 ≤ mCut + 1 := by omega
    have hconst : 2 * (cBm * ((mOn + 2) * 2147483648 + 8554144) + cW) ≤ 2 ^ wMin :=
      le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
        (Nat.mul_le_mul_left cBm (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm_le) _)) cW)) hSmall
    have hnd2 : 2 * (cBm * nd) < 2 ^ w := lt_of_le_of_lt (le_trans hnd2_le (Nat.le_add_left _ _)) hTLt
    have h2lt : 2 * (16 * w * (2048 * bm + 1)) < 2 * 2 ^ w := by
      calc 2 * (16 * w * (2048 * bm + 1))
          ≤ 2 * (cBm * nd + (cBm * ((mOn + 2) * 2147483648 + 8554144) + cW)) := Nat.mul_le_mul_left 2 hw_mul
        _ = 2 * (cBm * nd) + 2 * (cBm * ((mOn + 2) * 2147483648 + 8554144) + cW) := by ring
        _ < 2 ^ w + 2 ^ w := Nat.add_lt_add_of_lt_of_le hnd2 (le_trans hconst hpow)
        _ = 2 * 2 ^ w := by ring
    exact Nat.lt_of_mul_lt_mul_left h2lt
  · have hmCut : mCut + 1 ≤ mOn + 1 := by omega
    have hnd1 : cBm * nd ≤ 133120 * n := le_trans (by omega) hnd2_le
    have hstep1 : 2156037792 ≤ 1516352 * (mOn + 1) :=
      le_trans hStep1 (Nat.mul_le_mul_left _ hmCut)
    have hstep2 : (mOn + 2) * 2147483648 + 8554144 ≤ 2149000000 * (mOn + 1) := by
      calc (mOn + 2) * 2147483648 + 8554144
          = 2147483648 * (mOn + 1) + 2156037792 := by ring
        _ ≤ 2147483648 * (mOn + 1) + 1516352 * (mOn + 1) := Nat.add_le_add_left hstep1 _
        _ = 2149000000 * (mOn + 1) := by ring
    have hquad : cBm * ((mOn + 2) * 2147483648 + 8554144) + cW ≤
        5007663431680 * ((mOn + 1) * (mOn + 1)) := by
      have h3 : cBm * (2149000000 * (mOn + 1)) + cW ≤ 5007663431680 * ((mCut + 1) * (mOn + 1)) := by
        calc cBm * (2149000000 * (mOn + 1)) + cW
            ≤ (cBm * 2149000000) * (mOn + 1) + cW * (mOn + 1) := by
              rw [show cBm * (2149000000 * (mOn + 1)) = (cBm * 2149000000) * (mOn + 1) by ring]
              exact Nat.add_le_add_left (Nat.le_mul_of_pos_right cW (Nat.succ_pos _)) _
          _ = (cBm * 2149000000 + cW) * (mOn + 1) := by ring
          _ ≤ (5007663431680 * (mCut + 1)) * (mOn + 1) := Nat.mul_le_mul_right _ hStep3
          _ = 5007663431680 * ((mCut + 1) * (mOn + 1)) := by ring
      exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left cBm hstep2) cW)
        (le_trans h3 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmCut)))
    have htot : 16 * w * (2048 * bm + 1) ≤
        5007663431680 * ((mOn + 1) * (mOn + 1)) + 133120 * n := by
      rw [Nat.add_comm (5007663431680 * _) (133120 * n)]
      exact le_trans hw_mul (Nat.add_le_add hnd1 hquad)
    exact lt_of_le_of_lt htot hTLt

/-- `Fits w (opFitsK * w * (shcrKioS S b n B_A + 1))` across **all** `64 ≤ w ≤ 192` and **all**
`n : Nat` (zero `n ≤ ramWireMax`!). -/
theorem shcrKio_fitsW {S : Setup} {b : QueryBudget} {w n B_A : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hBA : B_A ≤ 2 ^ 23)
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n)) :
    Fits w (opFitsK * w * (shcrKioS S b n B_A + 1)) := by
  unfold Fits
  have hlt := ramWidthOK_lt_pow hwOK
  have hT := pqxdhRAMTimeMin_quad_lb S b (b.q_ro + b.q_roRoot) (authNIO n)
  dsimp only at hT; clear hwOK
  have hNIO_n : n + 262144 ≤ authNIO n := by
    have h18 : (2 : Nat) ^ 18 = 262144 := by decide
    unfold authNIO; rw [h18]; exact le_max_left _ _
  generalize pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n) = T at hlt hT
  generalize authNIO n = nio at hlt hT hNIO_n
  have hqn : n + 1 ≤ (b.q_total + 1) * (nio + 1) :=
    le_trans (Nat.succ_le_succ (le_trans (Nat.le_add_right n 262144) hNIO_n))
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h130T : 130 * T < 2 ^ w := by
    have h1 : 130 * T ≤ (2 * T + nio + 1) * 65 := by
      rw [show 130 * T = 2 * T * 65 by ring]
      exact Nat.mul_le_mul_right 65 (le_trans (Nat.le_add_right _ nio) (Nat.le_add_right _ 1))
    exact lt_of_le_of_lt (le_trans h1 (Nat.mul_le_mul_left _ (Nat.succ_le_succ hw64))) hlt
  clear hlt hNIO_n
  have hBm_ub : shcrBmS S b n B_A ≤
      n / 256 + ((min b.q_on b.q_total + 2) * 2147483648 + 8554144) := by
    unfold shcrBmS shcrBk0S shcrδ
    have h23 : (2 : Nat) ^ 23 = 8388608 := by decide
    have h31 : (2 : Nat) ^ 31 = 2147483648 := by decide
    rw [h23] at hBA; rw [h31]
    have hmax : max (n / 256) B_A ≤ n / 256 + 8388608 :=
      Nat.max_le.mpr ⟨Nat.le_add_right _ _, le_trans hBA (Nat.le_add_left _ _)⟩
    have h1 : max (n / 256) B_A + 65536 ≤ n / 256 + 8454144 := by
      rw [show n / 256 + 8454144 = n / 256 + 8388608 + 65536 by ring]
      exact Nat.add_le_add_right hmax 65536
    rw [show n / 256 + ((min b.q_on b.q_total + 2) * 2147483648 + 8554144) =
      (n / 256 + 8454144) + (min b.q_on b.q_total + 2) * 2147483648 + 100000 by ring]
    exact Nat.add_le_add_right (Nat.add_le_add_right h1 _) 100000
  clear hBA
  generalize min b.q_on b.q_total = mOn at hBm_ub hT ⊢
  have hT130 : 5007663431680 * ((mOn + 1) * (mOn + 1)) + 133120 * n ≤ 130 * T := by
    have h1 : 1024 * n ≤ 1024 * ((b.q_total + 1) * (nio + 1)) :=
      Nat.mul_le_mul_left 1024 (le_trans (Nat.le_succ n) hqn)
    have hT' : 38520487936 * ((mOn + 1) * (mOn + 1)) + 1024 * n ≤ T := by
      rw [show 38520487936 * (mOn + 1) * (mOn + 1) = 38520487936 * ((mOn + 1) * (mOn + 1)) by ring] at hT
      exact le_trans (Nat.add_le_add_left h1 _) (le_trans (Nat.le_add_right _ 1024) hT)
    calc 5007663431680 * ((mOn + 1) * (mOn + 1)) + 133120 * n
        = 130 * (38520487936 * ((mOn + 1) * (mOn + 1)) + 1024 * n) := by ring
      _ ≤ 130 * T := Nat.mul_le_mul_left 130 hT'
  have hTLt : 5007663431680 * ((mOn + 1) * (mOn + 1)) + 133120 * n < 2 ^ w :=
    lt_of_le_of_lt hT130 h130T
  clear hT hqn hT130 h130T
  unfold opFitsK shcrKioS
  have hdiv256 : 256 * (n / 256) ≤ n := Nat.mul_div_le n 256
  by_cases hw73 : w ≤ 73
  · exact shcrKio_regime (wMin := 64) (wMax := 73) (cW := 1168) (cBm := 2392064) (mCut := 1500)
      hw64 hw73 rfl rfl hdiv256 hBm_ub hTLt (by decide) (by decide) (by decide) (by decide)
  · exact shcrKio_regime (wMin := 74) (wMax := 192) (cW := 3072) (cBm := 6291456) (mCut := 6000)
      (by omega) hw192 rfl rfl hdiv256 hBm_ub hTLt (by decide) (by decide) (by decide) (by decide)

theorem shcrNm_lt {S : Setup} {b : QueryBudget} {w n B_A : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hS : SetupFits32 S) (hBA : B_A ≤ 2 ^ 23)
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n)) :
    shcrNmS S b n B_A < 2 ^ w := by
  have hkio : opFitsK * w * (shcrKioS S b n B_A + 1) < 2 ^ w :=
    shcrKio_fitsW hw64 hw192 hBA hwOK
  have hlt := ramWidthOK_lt_pow hwOK
  have hT := pqxdhRAMTimeMin_quad_lb S b (b.q_ro + b.q_roRoot) (authNIO n)
  dsimp only at hT
  clear hwOK hBA
  have hNIO_min : 1048576 ≤ authNIO n := by
    have h20 : (2 : Nat) ^ 20 = 1048576 := by decide
    unfold authNIO; rw [h20]; exact le_max_right _ _
  generalize pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n) = T at hlt hT
  generalize authNIO n = nio at hlt hT hNIO_min
  have hBm_lt : 2097152 * shcrBmS S b n B_A < 2 ^ w := by
    unfold opFitsK shcrKioS at hkio
    have h1024 : 1024 * (2048 * shcrBmS S b n B_A + 1) ≤
        16 * w * (2048 * shcrBmS S b n B_A + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul : 2097152 * shcrBmS S b n B_A ≤ 1024 * (2048 * shcrBmS S b n B_A + 1) := by
      have : 1024 * (2048 * shcrBmS S b n B_A + 1) = 2097152 * shcrBmS S b n B_A + 1024 := by ring
      rw [this]; exact Nat.le_add_right _ 1024
    exact lt_of_le_of_lt hmul (lt_of_le_of_lt h1024 hkio)
  clear hkio
  have h1 : 16384 * shcrBmS S b n B_A < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide)) hBm_lt
  have hq_mul : (b.q_total + 1) * 1048577 ≤ (b.q_total + 1) * (nio + 1) :=
    Nat.mul_le_mul_left (b.q_total + 1) (Nat.succ_le_succ hNIO_min)
  have hpow64 : 18446744073709551616 ≤ 2 ^ w := by
    have hp : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
    rw [← hp]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hw64
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSo, hSno⟩ := hS
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32] at hId hRecv hOpk hNoOpk hSo hSno
  have hSetupSum : S.N_id + S.N_recv + S.N_opk + S.N_no_opk + S.N_send_opk + S.N_send_no_opk ≤
      25769803776 := by
    calc S.N_id + S.N_recv + S.N_opk + S.N_no_opk + S.N_send_opk + S.N_send_no_opk
        ≤ 4294967296 + 4294967296 + 4294967296 + 4294967296 + 4294967296 + 4294967296 :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (Nat.add_le_add (Nat.add_le_add hId hRecv) hOpk) hNoOpk) hSo) hSno
      _ = 25769803776 := by decide
  clear hId hRecv hOpk hNoOpk hSo hSno hNIO_min
  have hq_lt : 139586570240 * (b.q_total + 1) < 2 ^ w := by
    have hw65 : 65 ≤ w + 1 := Nat.succ_le_succ hw64
    have h65 : 130 * T ≤ (2 * T + nio + 1) * (w + 1) := by
      have h1' : 130 * T = 2 * T * 65 := by ring
      rw [h1']
      exact le_trans (Nat.mul_le_mul_right 65
        (le_trans (Nat.le_add_right _ nio) (Nat.le_add_right _ 1)))
        (Nat.mul_le_mul_left _ hw65)
    have hT_q : 1073742848 * (b.q_total + 1) ≤ T := by
      have h1' : 1073742848 * (b.q_total + 1) ≤ 1024 * ((b.q_total + 1) * (nio + 1)) := by
        have heq : 1073742848 * (b.q_total + 1) = 1024 * ((b.q_total + 1) * 1048577) := by ring
        rw [heq]; exact Nat.mul_le_mul_left 1024 hq_mul
      exact le_trans h1' (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ 1024) hT))
    have h130q : 139586570240 * (b.q_total + 1) ≤ 130 * T := by
      have heq : 139586570240 * (b.q_total + 1) = 130 * (1073742848 * (b.q_total + 1)) := by ring
      rw [heq]; exact Nat.mul_le_mul_left 130 hT_q
    exact lt_of_le_of_lt (le_trans h130q h65) hlt
  clear hlt hT hq_mul
  unfold shcrNmS
  refine max_lt h1 ?_
  have hrhs_ub : shcrNk0S S b n B_A + 2048 * b.q_total + (min b.q_on b.q_total + 2) * shcrδ + 100000 ≤
      shcrBmS S b n B_A + 2056 * b.q_total + 34359738368 := by
    unfold shcrNk0S shcrBmS shcrBk0S
    generalize (min b.q_on b.q_total + 2) * shcrδ = dterm
    generalize max (n / 256) B_A = mx
    calc mx + 8589934592 + 8 * b.q_total + S.N_id + S.N_recv + S.N_opk + S.N_no_opk +
            S.N_send_opk + S.N_send_no_opk + 2048 * b.q_total + dterm + 100000
        = mx + 8589934592 + (S.N_id + S.N_recv + S.N_opk + S.N_no_opk +
            S.N_send_opk + S.N_send_no_opk) + 2056 * b.q_total + dterm + 100000 := by ring
      _ ≤ mx + 8589934592 + 25769803776 + 2056 * b.q_total + dterm + 100000 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add_left hSetupSum _) _) _) _
      _ ≤ (mx + 65536 + dterm + 100000) + 2056 * b.q_total + 34359738368 := by
          have hsum : 8589934592 + 25769803776 ≤ 65536 + 34359738368 := by decide
          calc mx + 8589934592 + 25769803776 + 2056 * b.q_total + dterm + 100000
              = mx + dterm + 100000 + 2056 * b.q_total + (8589934592 + 25769803776) := by ring
            _ ≤ mx + dterm + 100000 + 2056 * b.q_total + (65536 + 34359738368) :=
                Nat.add_le_add_left hsum _
            _ = (mx + 65536 + dterm + 100000) + 2056 * b.q_total + 34359738368 := by ring
  have h3lt : 3 * (shcrBmS S b n B_A + 2056 * b.q_total + 34359738368) < 3 * 2 ^ w := by
    have hp1 : 3 * shcrBmS S b n B_A < 2 ^ w :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2097152)) hBm_lt
    have hp2 : 3 * (2056 * b.q_total) < 2 ^ w := by
      have : 3 * (2056 * b.q_total) ≤ 139586570240 * (b.q_total + 1) := by
        calc 3 * (2056 * b.q_total) = 6168 * b.q_total := by ring
          _ ≤ 6168 * (b.q_total + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
          _ ≤ 139586570240 * (b.q_total + 1) := Nat.mul_le_mul_right _ (by decide)
      exact lt_of_le_of_lt this hq_lt
    have hp3 : 3 * 34359738368 ≤ 2 ^ w :=
      le_trans (by decide : 3 * 34359738368 ≤ 18446744073709551616) hpow64
    calc 3 * (shcrBmS S b n B_A + 2056 * b.q_total + 34359738368)
        = 3 * shcrBmS S b n B_A + 3 * (2056 * b.q_total) + 3 * 34359738368 := by ring
      _ < 2 ^ w + 2 ^ w + 2 ^ w :=
          Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add hp1 hp2) hp3
      _ = 3 * 2 ^ w := by ring
  exact lt_of_le_of_lt hrhs_ub (Nat.lt_of_mul_lt_mul_left h3lt)

private theorem pqCap_lt_of_kio' {w Bm : Nat} (hw : 64 ≤ w)
    (hKio : Fits w (opFitsK * w * (2048 * Bm + 1)))
    (x : pqAtomicSig.Base) (hx : pbW x ≤ 65536) :
    pqCap x Bm < 2 ^ w := by
  unfold Fits opFitsK at hKio
  have hpow64 : 18446744073709551616 ≤ 2 ^ w := by
    have hp : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
    rw [← hp]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have h1024 : 2097152 * Bm + 1024 < 2 ^ w := by
    have : 1024 * (2048 * Bm + 1) ≤ 16 * w * (2048 * Bm + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    exact lt_of_le_of_lt (by omega) (lt_of_le_of_lt this hKio)
  cases x with
  | pbytes m | bytes m =>
    have hm : m.val * Bm ≤ 65536 * Bm := Nat.mul_le_mul_right Bm hx
    simp only [pqCap, Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap, AtomicSort.ioCap]
    generalize 2 ^ w = pw at hpow64 h1024 ⊢
    omega
  | ghostSt | binSt => simp [pbW] at hx
  | _ =>
    simp only [pqCap, Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap, AtomicSort.ioCap]
    generalize 2 ^ w = pw at hpow64 h1024 ⊢
    omega

private theorem bits_le_of_lt_pow {x k : Nat} (hk : 1 ≤ k) (h : x < 2 ^ k) : bits x ≤ k := by
  unfold bits
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simpa using hk
  · have hlog : Nat.log 2 x < k := Nat.log_lt_of_lt_pow (by omega) h
    omega

/-- **`(c0, c1)`-split `AuthArmHyp`** across all `64 ≤ w ≤ 192` and arbitrary `n : Nat`
(**zero** `n ≤ ramWireMax`), valid for every `c0 ≤ min b.q_on b.q_total + 1` and `c1 ≤ b.q_total`. -/
theorem shcrArmHyp_c0c1 {S : Setup} {b : QueryBudget} {w n B_A c0 c1 : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hS : SetupFits32 S) (hBA : B_A ≤ 2 ^ 23)
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n))
    (hc0 : c0 ≤ min b.q_on b.q_total + 1) (hc1 : c1 ≤ b.q_total) :
    AuthArmHyp w pqCap B_A S b (shcrBpS n) (shcrNpS n)
      (shcrBkAt n B_A c0) (shcrNkAt S b n B_A c0 c1) shcrδ
      (shcrBmS S b n B_A) (shcrNmS S b n B_A) (shcrKioS S b n B_A) := by
  have hNmLt := shcrNm_lt hw64 hw192 hS hBA hwOK
  have hKioFit := shcrKio_fitsW hw64 hw192 hBA hwOK
  have hNm192 : shcrNmS S b n B_A < 2 ^ 192 :=
    lt_of_lt_of_le hNmLt (Nat.pow_le_pow_right (by decide) hw192)
  have hc0_mul : (c0 + 1) * shcrδ ≤ (min b.q_on b.q_total + 2) * shcrδ :=
    Nat.mul_le_mul_right shcrδ (Nat.succ_le_succ hc0)
  have hKcap_le : (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 := by
    simp only [AuthKindFuels.ofBudget]
    have : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
    have : min (b.q_ro + b.q_roRoot) b.q_total ≤ b.q_total := Nat.min_le_right _ _
    omega
  have hKcap_lt : (AuthKindFuels.ofBudget S b).K_cap < 2 ^ 192 := by
    have hNk_le : shcrNk0S S b n B_A ≤ shcrNmS S b n B_A :=
      le_trans (by unfold shcrNk0S; omega) (Nat.le_max_right _ _)
    have hNk_lt : shcrNk0S S b n B_A < 2 ^ 192 := lt_of_le_of_lt hNk_le hNm192
    unfold shcrNk0S at hNk_lt
    exact lt_of_le_of_lt (by omega) hNk_lt
  have hbKcap192 : bits (AuthKindFuels.ofBudget S b).K_cap ≤ 192 :=
    bits_le_of_lt_pow (by decide) hKcap_lt
  have hNk_le_Nm : shcrNkAt S b n B_A c0 c1 ≤ shcrNmS S b n B_A := by
    refine le_trans ?_ (Nat.le_max_right _ _)
    unfold shcrNkAt
    rw [Nat.succ_mul] at hc0_mul
    have : 2048 * c1 ≤ 2048 * b.q_total := Nat.mul_le_mul_left 2048 hc1
    omega
  have hbNk192 : bits (shcrNkAt S b n B_A c0 c1) ≤ 192 :=
    bits_le_of_lt_pow (by decide) (lt_of_le_of_lt hNk_le_Nm hNm192)
  have hNp_le_Nk : shcrNpS n ≤ shcrNkAt S b n B_A c0 c1 := by
    unfold shcrNpS shcrNkAt shcrNk0S
    have : n / 256 ≤ max (n / 256) B_A := Nat.le_max_left _ _
    omega
  have hbNp192 : bits (shcrNpS n) ≤ 192 :=
    le_trans (_root_.ReductionDsl.bits_mono hNp_le_Nk) hbNk192
  refine
    { hn := hNmLt
      hw1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
      hm := pqCap_mono
      hBp := by
        unfold shcrBpS shcrBkAt shcrBk0S
        have : n / 256 ≤ max (n / 256) B_A := Nat.le_max_left _ _
        omega
      hNp := hNp_le_Nk
      hδ := by unfold shcrδ; decide
      hBk := by
        unfold shcrBkAt shcrBmS
        rw [Nat.succ_mul] at hc0_mul
        omega
      hNk := by
        refine le_trans ?_ (Nat.le_max_right _ _)
        unfold shcrNkAt
        rw [Nat.succ_mul] at hc0_mul
        have : 2048 * c1 ≤ 2048 * b.q_total := Nat.mul_le_mul_left 2048 hc1
        omega
      hBN := Nat.le_max_left _ _
      hBk0 := by unfold shcrBkAt shcrBk0S; omega
      hCM := caps_unif_le w pqCap _ _ pbW 65536
        (fun x hx => pqCap_lt_of_kio' hw64 hKioFit x hx) hNmLt
      hL := fun k hk =>
        fits_mono (Nat.mul_le_mul_left (opFitsK * w) (Nat.succ_le_succ hk)) hKioFit
      hKio := le_rfl
      hBA := by
        unfold shcrBkAt shcrBk0S
        have : B_A ≤ max (n / 256) B_A := Nat.le_max_right _ _
        omega
      hBkNk := by unfold shcrBkAt shcrNkAt shcrBk0S shcrNk0S; omega
      hNid := by unfold shcrNkAt shcrNk0S; omega
      hNrecv := by unfold shcrNkAt shcrNk0S; omega
      hNopk := by unfold shcrNkAt shcrNk0S; omega
      hNnoopk := by unfold shcrNkAt shcrNk0S; omega
      hNso := by unfold shcrNkAt shcrNk0S; omega
      hNsno := by unfold shcrNkAt shcrNk0S; omega
      hKon := by
        have := AuthKindFuels.K_on_le_q_total S b
        unfold shcrNkAt shcrNk0S; omega
      hKon1 := by
        have := AuthKindFuels.K_on1_le_q_total S b
        unfold shcrNkAt shcrNk0S; omega
      hKro := by
        have := AuthKindFuels.K_ro_le_q_total S b
        unfold shcrNkAt shcrNk0S; omega
      hKcap := by unfold shcrNkAt shcrNk0S; omega
      hMon := by
        have : (AuthKindFuels.ofBudget S b).M_on ≤ b.q_total := Nat.min_le_right _ _
        unfold shcrNkAt shcrNk0S; omega
      hMoff := by
        have : (AuthKindFuels.ofBudget S b).M_off ≤ b.q_total := Nat.min_le_right _ _
        unfold shcrNkAt shcrNk0S; omega
      hMdh := by
        have : (AuthKindFuels.ofBudget S b).M_dh ≤ b.q_total :=
          le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
        unfold shcrNkAt shcrNk0S; omega
      hMsess := by
        have : (AuthKindFuels.ofBudget S b).M_sess ≤ b.q_total :=
          le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
        unfold shcrNkAt shcrNk0S; omega
      hAvlH := by unfold avlHeightCap shcrNkAt shcrNk0S; omega
      hAvl512 := by unfold avlHeightCap; omega
      hbAvl := by omega
      hbNp := by unfold shcrBkAt shcrBk0S; omega
      hbNk := by unfold shcrBkAt shcrBk0S; omega }

end ScheduleProofs

/-! ## §2. Hook Soundness, `Sat` of Clamped Inputs & `authCodec.qenc`, and `exprFitsW` of Clamping -/

section HookAndInputSat

theorem authPrim_smpSound (B_A : Nat) :
    (genIfHooks pqAuthPrimIface pqCap B_A).SmpSound sEnc :=
  genIfHooks_smpSound sEnc pqAuthPrimIface pqCap pqCap_sound B_A pqAtomicSamplers_sizeHonest

private def tyPBytesOnly : Ty pqAtomicSig → Bool
  | .base (.pbytes _) | .unit | .bool => true
  | .base _ | .nat | .list _ | .tbl _ => false
  | .opt t => tyPBytesOnly t
  | .prod a b | .sum a b => tyPBytesOnly a && tyPBytesOnly b

private theorem tyFits_of_layNoNat_pbytes {B : Nat} :
    ∀ {t : Ty pqAtomicSig} (L : Lay t),
      layNoNat L = true → tyPBytesOnly t = true → ∀ (v : t.denote),
        (layEnc sEnc L v).length ≤ B → t.Fits B v
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ => trivial
  | .base b, L, hn, hp, v, hlen => by
      cases L with
      | base _ fr =>
        change AtomicSort at b
        cases b with
        | pbytes m =>
          have hs : (layEnc sEnc (Lay.base (S := pqAtomicSig) (AtomicSort.pbytes m) fr) v).length =
              9 * v.length + 1 := by
            simpa [layEnc] using sEnc_pbytes_length m v
          have hblk : (v.length + m.val - 1) / m.val ≤ v.length := by
            have hm1 : 1 ≤ m.val := m.pos
            by_cases hm_eq : m.val = 1
            · rw [hm_eq]; omega
            · have hm2 : 2 ≤ m.val := by omega
              have hlt : v.length + m.val - 1 < m.val * v.length.succ := by
                calc v.length + m.val - 1 < 2 * v.length + m.val := by omega
                  _ ≤ m.val * v.length + m.val := Nat.add_le_add_right (Nat.mul_le_mul_right _ hm2) _
                  _ = m.val * v.length.succ := (Nat.mul_add_one _ _).symm
              exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)
          show (v.length + m.val - 1) / m.val ≤ B
          omega
        | _ => simp [tyPBytesOnly] at hp
      | tag _ => simp [layNoNat] at hn
  | .opt _, .opt _, _, _, none, _ => trivial
  | .opt _, .opt L, hn, hp, some a, hlen =>
      tyFits_of_layNoNat_pbytes L hn hp a (by simp only [layEnc, List.length_cons] at hlen; omega)
  | .opt _, .tag _, hn, _, _, _ => by simp [layNoNat] at hn
  | .prod _ _, .prod L M, hn, hp, v, hlen => by
      simp only [layNoNat, tyPBytesOnly, Bool.and_eq_true] at hn hp
      simp only [layEnc, List.length_append] at hlen
      exact ⟨tyFits_of_layNoNat_pbytes L hn.1 hp.1 v.1 (by omega),
        tyFits_of_layNoNat_pbytes M hn.2 hp.2 v.2 (by omega)⟩
  | .prod _ _, .tag _, hn, _, _, _ => by simp [layNoNat] at hn
  | .sum _ _, .sum L _, hn, hp, .inl x, hlen => by
      simp only [layNoNat, tyPBytesOnly, Bool.and_eq_true] at hn hp
      exact tyFits_of_layNoNat_pbytes L hn.1 hp.1 x (by simp only [layEnc, List.length_cons] at hlen; omega)
  | .sum _ _, .sum _ M, hn, hp, .inr y, hlen => by
      simp only [layNoNat, tyPBytesOnly, Bool.and_eq_true] at hn hp
      exact tyFits_of_layNoNat_pbytes M hn.2 hp.2 y (by simp only [layEnc, List.length_cons] at hlen; omega)
  | .sum _ _, .tag _, hn, _, _, _ => by simp [layNoNat] at hn
  | .nat, L, hn, _, _, _ => by cases L <;> simp [layNoNat] at hn
  | .list _, L, hn, _, _, _ => by cases L <;> simp [layNoNat] at hn
  | .tbl _, L, hn, _, _, _ => by cases L; simp [layNoNat] at hn

private theorem authPTag_cod_pbytesOnly (g : AuthPTag) :
    tyPBytesOnly (pqAuthPrimIface.cod g) = true := by
  rcases g with t | t <;> cases t <;> rfl

theorem authPrim_ansSound {B_A : Nat} (capG : AuthPTag → Nat) (hCap : ∀ g, capG g ≤ B_A) :
    (genIfHooks pqAuthPrimIface pqCap B_A).AnsSound sEnc
      (nativeAnsAG pqAuthPrimAnsBridge capG) :=
  genIfHooks_ansSound sEnc pqAuthPrimIface pqCap pqCap_sound B_A _ fun g _ y hy =>
    tyFits_of_layNoNat_pbytes (pqAuthPrimAnsBridge.codLay g) (pqAuthPrimAnsBridge.noNat g)
      (authPTag_cod_pbytesOnly g) y (le_trans hy (hCap g))

theorem auAuthPrimCapG_le_shcrBA (g : AuthPTag) :
    auAuthPrimCapG authAnsCap g ≤ shcrBA := by
  rcases g with t | t <;> cases t <;>
    simp [auAuthPrimCapG, PqQuerySerG.auPTagCapG, authAnsCap, shcrBA]

theorem shcrBA_le_pow24 : shcrBA ≤ 2 ^ 24 :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 23 ≤ 24)

private theorem pb_blocks_le_one {m : ℕ+} {bs : Bytes} (h : bs.length ≤ m.val) :
    (PB m : Ty pqAtomicSig).Fits 1 bs := by
  show (bs.length + m.val - 1) / m.val ≤ 1
  have := m.pos
  have hlt : bs.length + m.val - 1 < m.val * 2 := by omega
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)

private theorem sat_clamped_pair (k₁ k₂ : ℕ+) (n : Nat) (x : Bytes × Bytes) :
    Sat sEnc (.prod (PB k₁) (PB k₂))
      (Shp.unif pqCap (shcrBpS n) (shcrNpS n) (.prod (PB k₁) (PB k₂)))
      (clampFixedVal (.prod (PB k₁) (PB k₂)) x) := by
  refine sat_unif_of_fits (by unfold shcrBpS shcrNpS; omega) (.prod (PB k₁) (PB k₂)) _ ?_ ⟨trivial, trivial⟩
  exact ⟨le_trans (pb_blocks_le_one (List.length_take_le k₁ x.1)) (by unfold shcrBpS; omega),
    le_trans (pb_blocks_le_one (List.length_take_le k₂ x.2)) (by unfold shcrBpS; omega)⟩

theorem sat_clamped_shcr1 (n : Nat) (x : Bytes × Bytes) :
    Sat sEnc (.prod (PB 1568) (PB 3168))
      (Shp.unif pqCap (shcrBpS n) (shcrNpS n) (.prod (PB 1568) (PB 3168)))
      (clampFixedVal (.prod (PB 1568) (PB 3168)) x) :=
  sat_clamped_pair 1568 3168 n x

theorem sat_clamped_shcr2 (n : Nat) (y : Bytes × Bytes) :
    Sat sEnc (.prod (PB 32) (PB 1568))
      (Shp.unif pqCap (shcrBpS n) (shcrNpS n) (.prod (PB 32) (PB 1568)))
      (clampFixedVal (.prod (PB 32) (PB 1568)) y) :=
  sat_clamped_pair 32 1568 n y

private theorem pb_fits_shcrBp_len {m : ℕ+} (hm32 : 32 ≤ m.val) {n : Nat} {bs : Bytes}
    (hbs : bs.length ≤ n / 9) :
    (PB m : Ty pqAtomicSig).Fits (shcrBpS n) bs := by
  have h32 : (bs.length + 31) / 32 ≤ shcrBpS n := by
    unfold shcrBpS; omega
  show (bs.length + m.val - 1) / m.val ≤ shcrBpS n
  by_cases h0 : bs.length = 0
  · rw [h0]
    have := m.pos
    have hlt : 0 + m.val - 1 < m.val * 1 := by omega
    exact le_trans (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)) (Nat.zero_le _)
  · have hlt : bs.length + m.val - 1 < m.val * ((bs.length + 31) / 32 + 1) := by
      have hdiv : 32 * ((bs.length + 31) / 32) + (bs.length + 31) % 32 = bs.length + 31 :=
        Nat.div_add_mod _ _
      have hmod : (bs.length + 31) % 32 < 32 := Nat.mod_lt _ (by decide)
      have hmul : 32 * ((bs.length + 31) / 32) ≤ m.val * ((bs.length + 31) / 32) :=
        Nat.mul_le_mul_right _ hm32
      have hcomm : m.val * ((bs.length + 31) / 32 + 1) = m.val * ((bs.length + 31) / 32) + m.val :=
        Nat.mul_add_one m.val _
      omega
    exact le_trans (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)) h32

private theorem pb_fits_shcrBp {m : ℕ+} (hm32 : 32 ≤ m.val) {n : Nat} {bs : Bytes}
    (henc : (BitCodec.encode bs).length ≤ n) :
    (PB m : Ty pqAtomicSig).Fits (shcrBpS n) bs :=
  pb_fits_shcrBp_len hm32 (by have := bytes_encode_length bs; omega)

private def tyBpPB32 : Ty pqAtomicSig → Bool
  | .base (.pbytes m) => decide (32 ≤ m.val)
  | .base .pu32 | .unit | .bool => true
  | .base _ | .nat | .list _ | .tbl _ => false
  | .opt t => tyBpPB32 t
  | .prod a b | .sum a b => tyBpPB32 a && tyBpPB32 b

private theorem tyFits_shcrBp_of_layNoNat {n : Nat} :
    ∀ {t : Ty pqAtomicSig} (L : Lay t),
      layNoNat L = true → tyBpPB32 t = true → ∀ (v : t.denote),
        (layEnc sEnc L v).length ≤ n → t.Fits (shcrBpS n) v
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ => trivial
  | .base b, L, hn, hp, v, hlen => by
      cases L with
      | base _ fr =>
        change AtomicSort at b
        cases b with
        | pbytes m =>
          have hm32 : 32 ≤ m.val := of_decide_eq_true hp
          have hs : (layEnc sEnc (Lay.base (S := pqAtomicSig) (AtomicSort.pbytes m) fr) v).length =
              9 * v.length + 1 := by
            simpa [layEnc] using sEnc_pbytes_length m v
          exact pb_fits_shcrBp_len hm32 (by omega)
        | pu32 =>
          show (1 : Nat) ≤ shcrBpS n
          unfold shcrBpS; omega
        | _ => simp [tyBpPB32] at hp
      | tag _ => simp [layNoNat] at hn
  | .opt _, .opt _, _, _, none, _ => trivial
  | .opt _, .opt L, hn, hp, some a, hlen =>
      tyFits_shcrBp_of_layNoNat L hn hp a (by simp only [layEnc, List.length_cons] at hlen; omega)
  | .opt _, .tag _, hn, _, _, _ => by simp [layNoNat] at hn
  | .prod _ _, .prod L M, hn, hp, v, hlen => by
      simp only [layNoNat, tyBpPB32, Bool.and_eq_true] at hn hp
      simp only [layEnc, List.length_append] at hlen
      exact ⟨tyFits_shcrBp_of_layNoNat L hn.1 hp.1 v.1 (by omega),
        tyFits_shcrBp_of_layNoNat M hn.2 hp.2 v.2 (by omega)⟩
  | .prod _ _, .tag _, hn, _, _, _ => by simp [layNoNat] at hn
  | .sum _ _, .sum L _, hn, hp, .inl x, hlen => by
      simp only [layNoNat, tyBpPB32, Bool.and_eq_true] at hn hp
      exact tyFits_shcrBp_of_layNoNat L hn.1 hp.1 x (by simp only [layEnc, List.length_cons] at hlen; omega)
  | .sum _ _, .sum _ M, hn, hp, .inr y, hlen => by
      simp only [layNoNat, tyBpPB32, Bool.and_eq_true] at hn hp
      exact tyFits_shcrBp_of_layNoNat M hn.2 hp.2 y (by simp only [layEnc, List.length_cons] at hlen; omega)
  | .sum _ _, .tag _, hn, _, _, _ => by simp [layNoNat] at hn
  | .nat, L, hn, _, _, _ => by cases L <;> simp [layNoNat] at hn
  | .list _, L, hn, _, _, _ => by cases L <;> simp [layNoNat] at hn
  | .tbl _, L, hn, _, _, _ => by cases L; simp [layNoNat] at hn

private theorem fin_fits_shcrBp {N n : Nat} (hN : N ≤ 2 ^ 32) (u : Fin N) :
    (Ty.nat : Ty pqAtomicSig).Fits (shcrBpS n) u.val := by
  have hu : u.val < 2 ^ 32 := lt_of_lt_of_le u.isLt hN
  exact le_trans (bits_le_of_lt_pow (by decide) hu) (by unfold shcrBpS; omega)

private theorem fin_le_shcrNp {N n : Nat} (hN : N ≤ 2 ^ 32) (u : Fin N) :
    u.val ≤ shcrNpS n := by
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  have hu : u.val < 4294967296 := lt_of_lt_of_le u.isLt (h32 ▸ hN)
  unfold shcrNpS
  exact le_trans (Nat.le_of_lt hu) (Nat.le_add_left _ _)

private theorem natsLe_noNat_ty :
    ∀ {t : Ty pqAtomicSig} (L : Lay t),
      layNoNat L = true → ∀ (N : Nat) (v : t.denote), NatsLe N t v
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .base _, _, _, _, _ => trivial
  | .opt _, .opt _, _, _, none => trivial
  | .opt _, .opt L, hn, N, some a => natsLe_noNat_ty L hn N a
  | .opt _, .tag _, hn, _, _ => by simp [layNoNat] at hn
  | .prod _ _, .prod L M, hn, N, v => by
      simp only [layNoNat, Bool.and_eq_true] at hn
      exact ⟨natsLe_noNat_ty L hn.1 N v.1, natsLe_noNat_ty M hn.2 N v.2⟩
  | .prod _ _, .tag _, hn, _, _ => by simp [layNoNat] at hn
  | .sum _ _, .sum L _, hn, N, .inl x => by
      simp only [layNoNat, Bool.and_eq_true] at hn
      exact natsLe_noNat_ty L hn.1 N x
  | .sum _ _, .sum _ M, hn, N, .inr y => by
      simp only [layNoNat, Bool.and_eq_true] at hn
      exact natsLe_noNat_ty M hn.2 N y
  | .sum _ _, .tag _, hn, _, _ => by simp [layNoNat] at hn
  | .nat, L, hn, _, _ => by cases L <;> simp [layNoNat] at hn
  | .list _, L, hn, _, _ => by cases L <;> simp [layNoNat] at hn
  | .tbl _, L, hn, _, _ => by cases L; simp [layNoNat] at hn

private theorem authQ_natsLe_shcrNp {S : Setup} (hS : SetupFits32 S) (n : Nat) (q : AuthQuery S) :
    NatsLe (shcrNpS n) (authCodec S).Q ((authCodec S).qenc q) := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSo, hSno⟩ := hS
  change NatsLe (shcrNpS n) _root_.SignalPqxdh.Costed.authQT (authQenc q)
  cases q with
  | initPrin u => exact fin_le_shcrNp hId u
  | corruptIK u => exact fin_le_shcrNp hId u
  | genSPK u j => exact ⟨fin_le_shcrNp hId u, fin_le_shcrNp hRecv j⟩
  | genOPK u j o => exact ⟨fin_le_shcrNp hId u, fin_le_shcrNp hRecv j, fin_le_shcrNp hOpk o⟩
  | sendOPK u i bu m0 m1 =>
    exact ⟨fin_le_shcrNp hId u, fin_le_shcrNp hSo i,
      natsLe_noNat_ty bundleLay rfl _ (bundleV bu), trivial, trivial⟩
  | sendNoOPK u i bu m0 m1 =>
    exact ⟨fin_le_shcrNp hId u, fin_le_shcrNp hSno i,
      natsLe_noNat_ty bundleLay rfl _ (bundleV bu), trivial, trivial⟩
  | recvOPK k j o msg =>
    exact ⟨fin_le_shcrNp hId k, fin_le_shcrNp hRecv j, fin_le_shcrNp hOpk o,
      natsLe_noNat_ty preKeyMsgLay rfl _ (preKeyMsgV msg)⟩
  | recvNoOPK k j l msg =>
    exact ⟨fin_le_shcrNp hId k, fin_le_shcrNp hRecv j, fin_le_shcrNp hNoOpk l,
      natsLe_noNat_ty preKeyMsgLay rfl _ (preKeyMsgV msg)⟩
  | roQuery _ => trivial
  | roRootQuery _ _ => exact ⟨trivial, trivial⟩
  | revealDhSecrets => trivial
  | registerKey _ => trivial

local macro "peel_authQLay" h:ident : tactic => `(tactic| (
  dsimp only [authCodec, authQenc, authQLay] at $h:ident
  rw [Computational.Proofs.WordRAM.Native.DesTag.layEnc_tag] at $h:ident
  repeat first
    | rw [Computational.Proofs.WordRAM.Native.DesTag.tagPay_inr] at $h:ident
    | rw [Computational.Proofs.WordRAM.Native.DesTag.tagPay_inl] at $h:ident
    | rw [Computational.Proofs.WordRAM.Native.DesTag.tagPay_one] at $h:ident
  simp only [layEnc, pbPq_layEnc, List.length_append] at $h:ident))

/-- **`Sat sEnc (authCodec S).Q (Shp.unif pqCap (shcrBpS n) (shcrNpS n) (authCodec S).Q)`**
for every adversary query `q` with `((authGame S).encQ q).length ≤ n`. -/
theorem sat_authQ_of_encQ {S : Setup} (hS : SetupFits32 S) {n : Nat}
    (q : AuthQuery S) (hq : ((authGame S).encQ q).length ≤ n) :
    Sat sEnc (authCodec S).Q
      (Shp.unif pqCap (shcrBpS n) (shcrNpS n) (authCodec S).Q) ((authCodec S).qenc q) := by
  have ⟨hId, hRecv, hOpk, hNoOpk, hSo, hSno⟩ := hS
  have henc : (layEnc sEnc authQLay ((authCodec S).qenc q)).length ≤ n := by
    rw [← authQ_layEnc S q]; exact hq
  refine sat_unif_of_fits
    (by unfold shcrBpS shcrNpS; exact Nat.add_le_add_left (by decide : 65536 ≤ 4294967296) _)
    (authCodec S).Q ((authCodec S).qenc q) ?_ (authQ_natsLe_shcrNp hS n q)
  cases q with
  | initPrin u | corruptIK u => exact fin_fits_shcrBp hId u
  | genSPK u j => exact ⟨fin_fits_shcrBp hId u, fin_fits_shcrBp hRecv j⟩
  | genOPK u j o => exact ⟨fin_fits_shcrBp hId u, fin_fits_shcrBp hRecv j, fin_fits_shcrBp hOpk o⟩
  | sendOPK u i bu m0 m1 =>
    peel_authQLay henc
    exact ⟨fin_fits_shcrBp hId u, fin_fits_shcrBp hSo i,
      tyFits_shcrBp_of_layNoNat bundleLay rfl rfl (bundleV bu) (by clear hId hRecv hOpk hNoOpk hSo hSno hS; omega),
      pb_fits_shcrBp (bs := m0) (by decide) (by clear hId hRecv hOpk hNoOpk hSo hSno hS; omega),
      pb_fits_shcrBp (bs := m1) (by decide) (by clear hId hRecv hOpk hNoOpk hSo hSno hS; omega)⟩
  | sendNoOPK u i bu m0 m1 =>
    peel_authQLay henc
    exact ⟨fin_fits_shcrBp hId u, fin_fits_shcrBp hSno i,
      tyFits_shcrBp_of_layNoNat bundleLay rfl rfl (bundleV bu) (by clear hId hRecv hOpk hNoOpk hSo hSno hS; omega),
      pb_fits_shcrBp (bs := m0) (by decide) (by clear hId hRecv hOpk hNoOpk hSo hSno hS; omega),
      pb_fits_shcrBp (bs := m1) (by decide) (by clear hId hRecv hOpk hNoOpk hSo hSno hS; omega)⟩
  | recvOPK k j o msg =>
    peel_authQLay henc
    exact ⟨fin_fits_shcrBp hId k, fin_fits_shcrBp hRecv j, fin_fits_shcrBp hOpk o,
      tyFits_shcrBp_of_layNoNat preKeyMsgLay rfl rfl (preKeyMsgV msg)
        (by clear hId hRecv hOpk hNoOpk hSo hSno hS; omega)⟩
  | recvNoOPK k j l msg =>
    peel_authQLay henc
    exact ⟨fin_fits_shcrBp hId k, fin_fits_shcrBp hRecv j, fin_fits_shcrBp hNoOpk l,
      tyFits_shcrBp_of_layNoNat preKeyMsgLay rfl rfl (preKeyMsgV msg)
        (by clear hId hRecv hOpk hNoOpk hSo hSno hS; omega)⟩
  | roQuery sec =>
    peel_authQLay henc
    exact pb_fits_shcrBp (bs := sec) (by decide) (by clear hId hRecv hOpk hNoOpk hSo hSno hS; omega)
  | roRootQuery rk dh =>
    peel_authQLay henc
    exact ⟨pb_fits_shcrBp (bs := rk) (by decide) (by clear hId hRecv hOpk hNoOpk hSo hSno hS; omega),
      pb_fits_shcrBp (bs := dh) (by decide) (by clear hId hRecv hOpk hNoOpk hSo hSno hS; omega)⟩
  | revealDhSecrets => trivial
  | registerKey sk =>
    peel_authQLay henc
    exact pb_fits_shcrBp (by decide) (by clear hId hRecv hOpk hNoOpk hSo hSno hS; omega)

/-- Direct `PB 192` `Sat` extraction for `.roQuery sec` without reducing `Shp.unif` on `authQT`. -/
theorem sat_roQuery_of_encQ {S : Setup} {n : Nat}
    (sec : Bytes) (hq : ((authGame S).encQ (.roQuery sec)).length ≤ n) :
    Sat sEnc (PB 192) (Shp.unif pqCap (shcrBpS n) (shcrNpS n) (PB 192)) sec := by
  have henc : (layEnc sEnc authQLay ((authCodec S).qenc (.roQuery sec))).length ≤ n := by
    rw [← authQ_layEnc S (.roQuery sec)]; exact hq
  refine sat_unif_of_fits
    (by unfold shcrBpS shcrNpS; exact Nat.add_le_add_left (by decide : 65536 ≤ 4294967296) _)
    (PB 192) sec ?_ trivial
  peel_authQLay henc; exact pb_fits_shcrBp (bs := sec) (by decide) (by omega)

/-- Direct `.prod (PB 32) (PB 32)` `Sat` extraction for `.roRootQuery rk dh` without reducing
`Shp.unif` on `authQT`. -/
theorem sat_roRootQuery_of_encQ {S : Setup} {n : Nat}
    (rk dh : Bytes) (hq : ((authGame S).encQ (.roRootQuery rk dh)).length ≤ n) :
    Sat sEnc (.prod (PB 32) (PB 32))
      (Shp.unif pqCap (shcrBpS n) (shcrNpS n) (.prod (PB 32) (PB 32))) (rk, dh) := by
  have henc : (layEnc sEnc authQLay ((authCodec S).qenc (.roRootQuery rk dh))).length ≤ n := by
    rw [← authQ_layEnc S (.roRootQuery rk dh)]; exact hq
  refine sat_unif_of_fits
    (by unfold shcrBpS shcrNpS; exact Nat.add_le_add_left (by decide : 65536 ≤ 4294967296) _)
    (.prod (PB 32) (PB 32)) (rk, dh) ?_ ⟨trivial, trivial⟩
  peel_authQLay henc
  exact ⟨pb_fits_shcrBp (bs := rk) (by decide) (by omega),
    pb_fits_shcrBp (bs := dh) (by decide) (by omega)⟩

private theorem exprFitsW_pbytesTakeK {w : Nat} (hw64 : 64 ≤ w) (k : ℕ+) (hk : k.val ≤ 4096)
    {S : Setup} {b : QueryBudget} {n B_A : Nat}
    (hKio : Fits w (opFitsK * w * (shcrKioS S b n B_A + 1)))
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PB k)) (ρ : Env Γ)
    (he : exprFitsW w sEnc e ρ) (hlen : (BitCodec.encode (e.eval ρ)).length ≤ authNIO n) :
    exprFitsW w sEnc (@Expr.op pqAtomicSig pqAtomicOps Γ (.pbytesTakeK k k) e) ρ := by
  refine ⟨he, ?_, ?_⟩
  · show Fits w (@sEnc pqAtomicSig _ (.pbytes k) ((e.eval ρ).take k)).length
    rw [sEnc_pbytes_length]
    have ht : ((e.eval ρ).take k).length ≤ 4096 := le_trans (List.length_take_le _ _) hk
    have hlt64 : 9 * ((e.eval ρ).take k).length + 1 < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 9 ht) 1) (by decide)
    exact lt_of_lt_of_le hlt64 (Nat.pow_le_pow_right (by decide) hw64)
  · have hbe := bytes_encode_length (e.eval ρ)
    have hnio : authNIO n ≤ n + 1048576 := by
      have h18 : (2 : Nat) ^ 18 = 262144 := by decide
      have h20 : (2 : Nat) ^ 20 = 1048576 := by decide
      clear hKio he hlen hbe
      unfold authNIO; rw [h18, h20]; omega
    have h1 : (e.eval ρ).length ≤ (n + 1048576) / 9 := by
      clear hKio he; omega
    have hio : pqAtomicOps.ioW (.pbytesTakeK k k) (e.eval ρ) + 1 ≤ shcrKioS S b n B_A + 1 := by
      simp only [Ops.ioW, Ty.io, pqAtomicOps, _root_.ReductionDsl.atomicPureOps, pqAtomicSig,
        _root_.ReductionDsl.atomicSig, AtomicSort.io, AtomicPureOp.eval]
      have ht : ((e.eval ρ).take k).length ≤ 4096 := le_trans (List.length_take_le _ _) hk
      clear hKio he hlen hbe hnio
      unfold shcrKioS shcrBmS shcrBk0S
      have hnd : n / 256 ≤ max (n / 256) B_A := Nat.le_max_left _ _
      generalize (min b.q_on b.q_total + 2) * shcrδ = dterm
      generalize max (n / 256) B_A = mx at hnd ⊢
      omega
    exact fits_mono (Nat.mul_le_mul_left (opFitsK * w) hio) hKio

theorem valFitsW_pair_of_enc_authNIO {S : Setup} {b : QueryBudget} {w n B_A : Nat}
    (hw64 : 64 ≤ w) (hKio : Fits w (opFitsK * w * (shcrKioS S b n B_A + 1)))
    {k₁ k₂ : ℕ+} (xy : Bytes × Bytes)
    (hxy : (BitCodec.encode xy).length ≤ authNIO n) :
    ValFitsW w sEnc (.prod (PB k₁) (PB k₂) : Ty pqAtomicSig) xy := by
  have hnio : authNIO n ≤ n + 1048576 := by
    have h18 : (2 : Nat) ^ 18 = 262144 := by decide
    have h20 : (2 : Nat) ^ 20 = 1048576 := by decide
    clear hKio hxy
    unfold authNIO; rw [h18, h20]; omega
  have hdom : authNIO n ≤ opFitsK * w * (shcrKioS S b n B_A + 1) := by
    have hdiv : n ≤ 256 * (n / 256) + 255 := by
      have hd := Nat.div_add_mod n 256
      have hm := Nat.mod_lt n (by decide : 0 < 256)
      clear hKio hxy hnio; omega
    have h1 : authNIO n ≤ 256 * (n / 256) + 1048831 :=
      le_trans hnio (by clear hKio hxy hnio; omega)
    have h2 : 256 * (n / 256) + 1048831 ≤ 16 * 64 * (2048 * (n / 256 + 65536) + 1) := by
      calc 256 * (n / 256) + 1048831
          ≤ 2097152 * (n / 256) + 137438954496 :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide)
        _ = 16 * 64 * (2048 * (n / 256 + 65536) + 1) := by ring
    unfold opFitsK shcrKioS shcrBmS shcrBk0S
    have hbm : n / 256 + 65536 ≤ max (n / 256) B_A + 65536 +
        (min b.q_on b.q_total + 2) * shcrδ + 100000 :=
      le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 65536)
        (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    exact le_trans h1 (le_trans h2
      (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw64)
        (Nat.succ_le_succ (Nat.mul_le_mul_left 2048 hbm))))
  exact valFitsW_of_layNoNat (pbPairLay k₁ k₂) rfl xy
    (fits_mono (by rw [pbPair_layEnc]; exact le_trans hxy hdom) hKio)

private theorem exprFitsW_clampFixed_pair {S : Setup} {b : QueryBudget} {w n B_A : Nat}
    (hw64 : 64 ≤ w) (hKio : Fits w (opFitsK * w * (shcrKioS S b n B_A + 1)))
    {k₁ k₂ : ℕ+} (hk₁ : k₁.val ≤ 4096) (hk₂ : k₂.val ≤ 4096)
    {Γ : List (Ty pqAtomicSig)} (v : Var Γ (.prod (PB k₁) (PB k₂))) (ρ : Env Γ)
    (hx : (BitCodec.encode (ρ.get v)).length ≤ authNIO n) :
    exprFitsW w sEnc (clampFixedE (.prod (PB k₁) (PB k₂)) (.var v)) ρ := by
  have henc : (BitCodec.encode (ρ.get v).1).length + (BitCodec.encode (ρ.get v).2).length =
      (BitCodec.encode (ρ.get v)).length := by
    rw [← pbPair_layEnc k₁ k₂ (ρ.get v)]; simp [pbPairLay, layEnc, pbPq_layEnc]
  exact ⟨exprFitsW_pbytesTakeK hw64 k₁ hk₁ hKio (.fst (.var v)) ρ trivial
      (by change (BitCodec.encode (ρ.get v).1).length ≤ authNIO n; clear hKio; omega),
    exprFitsW_pbytesTakeK hw64 k₂ hk₂ hKio (.snd (.var v)) ρ trivial
      (by change (BitCodec.encode (ρ.get v).2).length ≤ authNIO n; clear hKio; omega)⟩

theorem exprFitsW_clampFixed_shcr1 {S : Setup} {b : QueryBudget} {w n B_A : Nat}
    (hw64 : 64 ≤ w) (hKio : Fits w (opFitsK * w * (shcrKioS S b n B_A + 1)))
    (x : Bytes × Bytes) (hx : (BitCodec.encode x).length ≤ authNIO n) :
    exprFitsW w sEnc (clampFixedE (.prod (PB 1568) (PB 3168)) (.var .zero)) (.cons x .nil) :=
  exprFitsW_clampFixed_pair hw64 hKio (by decide) (by decide) .zero (.cons x .nil) hx

theorem exprFitsW_clampFixed_shcr2 {S : Setup} {b : QueryBudget} {w n B_A : Nat}
    (hw64 : 64 ≤ w) (hKio : Fits w (opFitsK * w * (shcrKioS S b n B_A + 1)))
    {t₀ t₁ : Ty pqAtomicSig} (v₀ : t₀.denote) (v₁ : t₁.denote) (y : Bytes × Bytes)
    (hy : (BitCodec.encode y).length ≤ authNIO n) :
    exprFitsW w sEnc
      (clampFixedE (.prod (PB 32) (PB 1568)) (.var (.succ (.succ .zero))))
      (.cons v₀ (.cons v₁ (.cons y .nil))) :=
  exprFitsW_clampFixed_pair hw64 hKio (by decide) (by decide) (.succ (.succ .zero))
    (.cons (t := t₀) v₀ (.cons (t := t₁) v₁ (.cons (t := .prod (PB 32) (PB 1568)) y .nil))) hy

end HookAndInputSat

/-! ## §3. Non-Canonical `AuthPTag` Widening & Parameter-Free `compCheckSigAff` -/

section NonCanonWidening

/-- `canonAuthPTagQuery W` emits the bare query `inj t e` whenever `canonAuthPTag W t = t`. -/
theorem canonAuthPTagQuery_eq_of_canon {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (t : AuthPTag) (ht : canonAuthPTag W t = t) (e : Expr pqAtomicOps Γ t.dom) :
    canonAuthPTagQuery W inj t e = inj t e := by
  rcases t with t0 | t1
  · cases t0 with
    | sigSign m =>
      injection ht with ht'; injection ht' with hm; subst hm
      simp [canonAuthPTagQuery, widenSigDom]
    | sigVerify m =>
      injection ht with ht'; injection ht' with hm; subst hm
      simp [canonAuthPTagQuery, widenSigDom]
    | hkdfDerive96 m =>
      injection ht with ht'; injection ht' with hm; subst hm
      simp [canonAuthPTagQuery, widenPBE_self]
    | _ => rfl
  · cases t1 with
    | spqrInitSend p c =>
      injection ht with ht'; injection ht' with hp hc; subst hp; subst hc
      simp [canonAuthPTagQuery]
    | spqrInitRecv p c =>
      injection ht with ht'; injection ht' with hp hc; subst hp; subst hc
      simp [canonAuthPTagQuery, widenSpqrRecvDom]
    | deriveMsgKeys s =>
      injection ht with ht'; injection ht' with hs; subst hs
      simp [canonAuthPTagQuery, widenDmkDom]
    | aeadEnc a m c =>
      injection ht with ht'; injection ht' with ha hm hc; subst ha; subst hm; subst hc
      simp [canonAuthPTagQuery, widenAeadDom]
    | aeadDec a c m =>
      injection ht with ht'; injection ht' with ha hc hm; subst ha; subst hc; subst hm
      simp [canonAuthPTagQuery, widenAeadDom]
    | _ => rfl

/-- Tags whose input domain is already at canonical width (`widenAeadDom` is identity on
`.aeadEnc W.encA W.encM c` and `.aeadDec W.decA W.decC m`). -/
@[expose] def isDomCanonTag (W : CanonWidths) : AuthPTag → Bool
  | .inr (.aeadEnc a m _) => decide (a = W.encA ∧ m = W.encM)
  | .inr (.aeadDec a c _) => decide (a = W.decA ∧ c = W.decC)
  | t => decide (canonAuthPTag W t = t)

/-- Only tags whose domain is NOT already at canonical width need `AuthPTagArgLen N`. -/
@[expose] def NonCanonPTagArgLen (W : CanonWidths) (N : ℕ) (t : AuthPTag)
    (x : t.dom.denote) : Prop :=
  if isDomCanonTag W t then True else AuthPTagArgLen N t x

private theorem layEnc_opt_none_sEnc {t : Ty pqAtomicSig} (L : Lay t) :
    layEnc sEnc (.opt L) none = [false] := by
  simp only [layEnc]

private theorem layEnc_opt_some_sEnc {t : Ty pqAtomicSig} (L : Lay t) (v : t.denote) :
    layEnc sEnc (.opt L) (some v) = true :: layEnc sEnc L v := by
  simp only [layEnc]

private theorem compFitsW_canonAuthPTagQuery_aeadEnc_domCanon
    (W : CanonWidths) (capG : pqAuthPrimIface.Tag → ℕ)
    (hCap : ∀ t, capG (canonAuthPTag W t) ≤ capG t)
    {w : ℕ} (hCapRoom : ∀ t, WidenRoom w (capG (canonAuthPTag W t) / 9))
    {c : ℕ+} (hcRange : W.encC.val ≤ c.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (AuthPTag.dom (.inr (.aeadEnc W.encA W.encM c)))) (ρ : Env Γ)
    (hf : compFitsW (I := pqAuthPrimIface) w sEnc (nativeAnsAG pqAuthPrimAnsBridge capG)
      (.query (Sum.inr (.aeadEnc W.encA W.encM c) : AuthPTag) e) ρ) :
    compFitsW w sEnc (nativeAnsAG pqAuthPrimAnsBridge capG)
      (canonAuthPTagQuery W (fun t e' => Comp.query (I := pqAuthPrimIface) t e')
        (.inr (.aeadEnc W.encA W.encM c)) e) ρ := by
  dsimp only [canonAuthPTagQuery]
  have hwDom : CanonComp.widenAeadDom W.encA W.encM W.encA W.encM e = e := by
    simp [CanonComp.widenAeadDom]
  rw [hwDom]
  obtain ⟨he, hy⟩ := hf
  have hVal : ∀ y : Bytes,
      nativeAnsAG pqAuthPrimAnsBridge capG (.inr (.aeadEnc W.encA W.encM W.encC)) (e.eval ρ) y →
      ValFitsW (S := pqAtomicSig) w sEnc (PB W.encC) y := by
    intro y hly
    have hly1 : (layEnc sEnc (Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay
        (.aeadEnc W.encA W.encM W.encC)) y).length ≤
        capG (.inr (.aeadEnc W.encA W.encM W.encC)) := hly
    simp only [Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay,
      Computational.Proofs.WordRAM.Native.PqLay.pbLay, layEnc, sEnc_pbytes_length] at hly1
    have hly2 : nativeAnsAG pqAuthPrimAnsBridge capG (.inr (.aeadEnc W.encA W.encM c)) (e.eval ρ) y := by
      change (layEnc sEnc (Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay
        (.aeadEnc W.encA W.encM c)) y).length ≤ _
      simp only [Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay,
        Computational.Proofs.WordRAM.Native.PqLay.pbLay, layEnc, sEnc_pbytes_length]
      exact le_trans hly1 (hCap (.inr (.aeadEnc W.encA W.encM c)))
    have hvy : Fits w (sEnc (S := pqAtomicSig) (AtomicSort.pbytes c) y).length := hy y hly2
    show Fits w (sEnc (S := pqAtomicSig) (AtomicSort.pbytes W.encC) y).length
    rw [sEnc_pbytes_length] at hvy ⊢
    exact hvy
  split_ifs with hc
  · subst hc
    exact ⟨he, hVal⟩
  · refine ⟨⟨he, hVal⟩, fun y hgy => ⟨hVal y (gsupp_query_inr_subset _ _ _ hgy), ?_⟩⟩
    have hly : (layEnc sEnc (Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay
        (.aeadEnc W.encA W.encM W.encC)) y).length ≤
        capG (.inr (.aeadEnc W.encA W.encM W.encC)) :=
      gsupp_query_inr_subset (nativeAnsAG pqAuthPrimAnsBridge capG)
        (.inr (.aeadEnc W.encA W.encM W.encC)) (e.eval ρ) hgy
    simp only [Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay,
      Computational.Proofs.WordRAM.Native.PqLay.pbLay, layEnc, sEnc_pbytes_length] at hly
    have hd : (Expr.var (O := pqAtomicOps) (Γ := PB W.encC :: Γ) .zero).eval (.cons y ρ) = y := rfl
    have hct : canonAuthPTag W (.inr (.aeadEnc W.encA W.encM c)) =
        .inr (.aeadEnc W.encA W.encM W.encC) := rfl
    exact CanonSigDdhLeafOK.exprFitsW_widenPBE
      (hCapRoom (.inr (.aeadEnc W.encA W.encM c))) hcRange (.var .zero) (.cons y ρ)
      trivial (by rw [hd, hct]; omega)

private theorem compFitsW_canonAuthPTagQuery_aeadDec_domCanon
    (W : CanonWidths) (capG : pqAuthPrimIface.Tag → ℕ)
    (hCap : ∀ t, capG (canonAuthPTag W t) ≤ capG t)
    {w : ℕ} (hCapRoom : ∀ t, WidenRoom w (capG (canonAuthPTag W t) / 9))
    {m : ℕ+} (hmRange : W.decM.val ≤ m.val)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (AuthPTag.dom (.inr (.aeadDec W.decA W.decC m)))) (ρ : Env Γ)
    (hf : compFitsW (I := pqAuthPrimIface) w sEnc (nativeAnsAG pqAuthPrimAnsBridge capG)
      (.query (Sum.inr (.aeadDec W.decA W.decC m) : AuthPTag) e) ρ) :
    compFitsW w sEnc (nativeAnsAG pqAuthPrimAnsBridge capG)
      (canonAuthPTagQuery W (fun t e' => Comp.query (I := pqAuthPrimIface) t e')
        (.inr (.aeadDec W.decA W.decC m)) e) ρ := by
  dsimp only [canonAuthPTagQuery]
  have hwDom : CanonComp.widenAeadDom W.decA W.decC W.decA W.decC e = e := by
    simp [CanonComp.widenAeadDom]
  rw [hwDom]
  obtain ⟨he, hy⟩ := hf
  have hVal : ∀ y : Option Bytes,
      nativeAnsAG pqAuthPrimAnsBridge capG (.inr (.aeadDec W.decA W.decC W.decM)) (e.eval ρ) y →
      ValFitsW (S := pqAtomicSig) w sEnc (.opt (PB W.decM)) y := by
    intro y hly
    have hly1 : (layEnc sEnc (Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay
        (.aeadDec W.decA W.decC W.decM)) y).length ≤
        capG (.inr (.aeadDec W.decA W.decC W.decM)) := hly
    have hly2 : nativeAnsAG pqAuthPrimAnsBridge capG (.inr (.aeadDec W.decA W.decC m)) (e.eval ρ) y := by
      change (layEnc sEnc (Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay
        (.aeadDec W.decA W.decC m)) y).length ≤ _
      dsimp only [Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay] at hly1 ⊢
      rcases y with _ | bs
      · rw [layEnc_opt_none_sEnc] at hly1 ⊢
        exact le_trans hly1 (hCap (.inr (.aeadDec W.decA W.decC m)))
      · rw [layEnc_opt_some_sEnc] at hly1 ⊢
        simp only [Computational.Proofs.WordRAM.Native.PqLay.pbLay, layEnc, List.length_cons,
          sEnc_pbytes_length] at hly1 ⊢
        exact le_trans hly1 (hCap (.inr (.aeadDec W.decA W.decC m)))
    have hvy := hy y hly2
    rcases y with _ | bs
    · trivial
    · have hvy' : Fits w (sEnc (S := pqAtomicSig) (AtomicSort.pbytes m) bs).length := hvy
      show Fits w (sEnc (S := pqAtomicSig) (AtomicSort.pbytes W.decM) bs).length
      rw [sEnc_pbytes_length] at hvy' ⊢
      exact hvy'
  split_ifs with hm
  · subst hm
    exact ⟨he, hVal⟩
  · refine ⟨⟨he, hVal⟩, fun y hgy => ⟨hVal y (gsupp_query_inr_subset _ _ _ hgy), trivial, ?_⟩⟩
    have hly : (layEnc sEnc (Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay
        (.aeadDec W.decA W.decC W.decM)) y).length ≤
        capG (.inr (.aeadDec W.decA W.decC W.decM)) :=
      gsupp_query_inr_subset (nativeAnsAG pqAuthPrimAnsBridge capG)
        (.inr (.aeadDec W.decA W.decC W.decM)) (e.eval ρ) hgy
    rcases y with _ | bs
    · trivial
    · dsimp only [Computational.Proofs.WordRAM.Native.PqAnsBridge.fmTagLay] at hly
      rw [layEnc_opt_some_sEnc] at hly
      simp only [Computational.Proofs.WordRAM.Native.PqLay.pbLay, layEnc, List.length_cons,
        sEnc_pbytes_length] at hly
      let ρ' : Env (PB W.decM :: .opt (PB W.decM) :: Γ) :=
        .cons bs (.cons (t := .opt (PB W.decM)) (some bs) ρ)
      let v0 : Expr pqAtomicOps (PB W.decM :: .opt (PB W.decM) :: Γ) (PB W.decM) := .var .zero
      have hd : v0.eval ρ' = bs := rfl
      have hct : canonAuthPTag W (.inr (.aeadDec W.decA W.decC m)) =
          .inr (.aeadDec W.decA W.decC W.decM) := rfl
      exact CanonSigDdhLeafOK.exprFitsW_widenPBE
        (hCapRoom (.inr (.aeadDec W.decA W.decC m))) hmRange v0 ρ'
        trivial (by rw [hd, hct]; omega)

theorem compFitsW_canonAuthPrimReSamp_nonCanon (f : SampFn pqAuthPrimIface)
    (hfs : ∀ s x, support (f s x) ⊆ support (pqAuthPrimIface.smp.samp s x))
    (W : CanonWidths) (capG : pqAuthPrimIface.Tag → ℕ)
    (hCap : ∀ t, capG (canonAuthPTag W t) ≤ capG t)
    {w N : ℕ} (hN : WidenRoom w N)
    (hCapRoom : ∀ t, WidenRoom w (capG (canonAuthPTag W t) / 9))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (hR : QueriesIn (AuthPTagInRange W) c)
    (ρ : Env Γ)
    (hq : compQFit (nativeAnsAG pqAuthPrimAnsBridge capG) (NonCanonPTagArgLen W N) c ρ)
    (hc : compFitsW w sEnc (nativeAnsAG pqAuthPrimAnsBridge capG) c ρ) :
    compFitsW (I := reSampI pqAuthPrimIface f) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge f) capG)
      (reSampC f (canonAuthPrimC W c)) ρ := by
  rw [nativeAnsAG_reSamp_eq]
  refine compFitsW_reSampC f hfs w sEnc (nativeAnsAG pqAuthPrimAnsBridge capG) _ ρ ?_
  exact CompSim.fitsW_args
    (L := fun {Γ} {t} (c c' : Comp pqAtomicOps pqAuthPrimIface Γ t) =>
      (∀ ρ : Env Γ, gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG) (wireEval c' ρ) ⊆
        gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG) (wireEval c ρ)) ∧
      (∀ ρ : Env Γ, compQFit (nativeAnsAG pqAuthPrimAnsBridge capG) (NonCanonPTagArgLen W N) c ρ →
        compFitsW w sEnc (nativeAnsAG pqAuthPrimAnsBridge capG) c ρ →
        compFitsW w sEnc (nativeAnsAG pqAuthPrimAnsBridge capG) c' ρ))
    w sEnc _ _ (NonCanonPTagArgLen W N) (fun _ _ hl => hl.1) (fun _ _ hl => hl.2)
    (compSim_mapQueryComp_inL _ _
      (fun s e => ⟨fun ρ' y hy => (gsupp_coins_eq _ _).superset ((gsupp_coins_eq _ _).subset hy),
        fun _ _ hf => hf⟩)
      (fun g hg e =>
        ⟨fun ρ' => canonAuthPTagQuery_gsupp_raw pqAuthPrimAnsBridge W capG id
            (fun t e' => Comp.query (I := pqAuthPrimIface) t e')
            (fun t e' ρ'' y hy => gsupp_query_inr_subset (nativeAnsAG pqAuthPrimAnsBridge capG) t _ hy)
            (fun t e' ρ'' y hy => mem_gsupp_query (nativeAnsAG pqAuthPrimAnsBridge capG) t _ y hy)
            hCap g hg e ρ',
         fun ρ' hqg hf => by
            have hqg' : NonCanonPTagArgLen W N g (e.eval ρ') := hqg
            by_cases hdom : isDomCanonTag W g = true
            · by_cases hcan : canonAuthPTag W g = g
              · rw [canonAuthPTagQuery_eq_of_canon W _ g hcan e]
                exact hf
              · rcases g with t0 | t1
                · exact absurd (of_decide_eq_true hdom) hcan
                · cases t1 with
                  | aeadEnc a m c =>
                    have ⟨ha, hm⟩ := of_decide_eq_true hdom
                    subst ha; subst hm
                    exact compFitsW_canonAuthPTagQuery_aeadEnc_domCanon W capG hCap hCapRoom
                      hg.2.2 e ρ' hf
                  | aeadDec a c m =>
                    have ⟨ha, hc⟩ := of_decide_eq_true hdom
                    subst ha; subst hc
                    exact compFitsW_canonAuthPTagQuery_aeadDec_domCanon W capG hCap hCapRoom
                      hg.2.2 e ρ' hf
                  | _ => exact absurd (of_decide_eq_true hdom) hcan
            · have harg : AuthPTagArgLen N g (e.eval ρ') := by
                simpa [NonCanonPTagArgLen, hdom] using hqg'
              exact canonAuthPTagQuery_fitsW_raw pqAuthPrimAnsBridge W capG id hN
                (fun t e' => Comp.query (I := pqAuthPrimIface) t e')
                (fun t e' ρ'' he' hy => ⟨he', hy⟩)
                (fun t e' ρ'' hf' => hf')
                (fun t e' ρ'' y hy => gsupp_query_inr_subset (nativeAnsAG pqAuthPrimAnsBridge capG) t _ hy)
                hCap hCapRoom g hg e ρ' harg hf⟩)
      c hR) ρ hq hc

/-- Decidable check that every query tag in `c` has canonical input domain (`isDomCanonTag tightWidths g = true`). -/
@[expose] def allCanonTagsB :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthPrimIface Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => isDomCanonTag tightWidths g
  | _, _, .bind c k => allCanonTagsB c && allCanonTagsB k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
      allCanonTagsB c && allCanonTagsB d
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b
  | _, _, .mapM _ _ b | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      allCanonTagsB b

theorem compQFit_of_allCanonTagsB (A : AnsPred pqAuthPrimIface) (N : Nat)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    allCanonTagsB c = true → ∀ (ρ : Env Γ),
      compQFit A (NonCanonPTagArgLen tightWidths N) c ρ := by
  induction c with
  | ret _ | sample _ _ => intros; trivial
  | query g e =>
    intro h ρ
    dsimp only [allCanonTagsB] at h
    simp [compQFit, NonCanonPTagArgLen, h]
  | bind c k ihc ihk =>
    intro h ρ
    simp only [allCanonTagsB, Bool.and_eq_true] at h
    exact ⟨ihc h.1 ρ, fun x _ => ihk h.2 (.cons x ρ)⟩
  | ite b c d ihc ihd =>
    intro h ρ
    simp only [allCanonTagsB, Bool.and_eq_true] at h
    simp only [compQFit]
    split
    · exact ihc h.1 ρ
    · exact ihd h.2 ρ
  | caseOpt e n s ihn ihs =>
    intro h ρ
    simp only [allCanonTagsB, Bool.and_eq_true] at h
    simp only [compQFit]
    rcases e.eval ρ with _ | x
    · exact ihn h.1 ρ
    · exact ihs h.2 (.cons x ρ)
  | caseSum e l r ihl ihr =>
    intro h ρ
    simp only [allCanonTagsB, Bool.and_eq_true] at h
    simp only [compQFit]
    rcases e.eval ρ with x | y
    · exact ihl h.1 (.cons x ρ)
    · exact ihr h.2 (.cons y ρ)
  | iter _ _ b ihb =>
    intro h ρ _ _ a _
    exact ihb h (.cons a ρ)
  | findM _ _ b ihb | anyM _ _ b ihb | mapM _ _ b ihb | consumeFirstM _ _ b _ ihb =>
    intro h ρ x _
    exact ihb h (.cons x ρ)
  | foldM _ _ _ b ihb =>
    intro h ρ _ _ x _ acc _
    exact ihb h (.cons x (.cons acc ρ))

/-- Strips `liftAuthPrim1`'s `compRename dropShadow0` wrapper before checking `compQFit`. -/
theorem compQFit_liftAuthPrim1 (A : AnsPred pqAuthPrimIface)
    (Q : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop)
    {a r : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    (hc : compQFit A Q (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
      Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim c)
      (.cons (e.eval ρ) .nil)) :
    compQFit A Q (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.liftAuthPrim1 c e) ρ := by
  dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.liftAuthPrim1, compQFit]
  refine ⟨trivial, fun v hv => ?_⟩
  cases mem_gsupp_pure hv
  exact Eq.mpr (compQFit_rename A Q
    (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
      Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim c)
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.dropShadow0
    (.cons (e.eval ρ) .nil) (.cons (e.eval ρ) ρ)
    (fun u => by cases u with | zero => rfl | succ w => nomatch w)) hc

/-- Parameter-free affine byte-length shape `a * Bm + c` (`a ≤ 32 ∧ c ≤ 1` suffices for `32 * Bm + 1`). -/
inductive SigAff : Type where
  | top : SigAff
  | bot : SigAff
  | aff (a c : Nat) : SigAff
  | pair (l r : SigAff) : SigAff
  | opt (s : SigAff) : SigAff
  deriving DecidableEq

@[expose] def SigAff.join : SigAff → SigAff → SigAff
  | .bot, s => s
  | s, .bot => s
  | .aff a₁ c₁, .aff a₂ c₂ => .aff (max a₁ a₂) (max c₁ c₂)
  | .pair l₁ r₁, .pair l₂ r₂ => .pair (l₁.join l₂) (r₁.join r₂)
  | .opt s₁, .opt s₂ => .opt (s₁.join s₂)
  | _, _ => .top

@[expose] def SigAffOK (Bm : Nat) : SigAff → (t : Ty pqAtomicSig) → t.denote → Prop
  | .top, _, _ => True
  | .bot, _, _ => False
  | .aff a c, .base (.pbytes _), bs => bs.length ≤ a * Bm + c
  | .aff _ _, _, _ => False
  | .pair l r, .prod t₁ t₂, v => SigAffOK Bm l t₁ v.1 ∧ SigAffOK Bm r t₂ v.2
  | .pair _ _, _, _ => False
  | .opt _, .opt _, none => True
  | .opt s, .opt t, some v => SigAffOK Bm s t v
  | .opt _, _, _ => False

private theorem SigAff.join_comm : ∀ x y : SigAff, x.join y = y.join x
  | .bot, _ | _, .bot => by cases ‹SigAff› <;> rfl
  | .aff a₁ c₁, .aff a₂ c₂ => by simp [SigAff.join, Nat.max_comm]
  | .pair l₁ r₁, .pair l₂ r₂ => by simp [SigAff.join, SigAff.join_comm l₁ l₂, SigAff.join_comm r₁ r₂]
  | .opt s₁, .opt s₂ => by simp [SigAff.join, SigAff.join_comm s₁ s₂]
  | .top, .top | .top, .aff _ _ | .top, .pair _ _ | .top, .opt _
  | .aff _ _, .top | .aff _ _, .pair _ _ | .aff _ _, .opt _
  | .pair _ _, .top | .pair _ _, .aff _ _ | .pair _ _, .opt _
  | .opt _, .top | .opt _, .aff _ _ | .opt _, .pair _ _ => rfl

theorem SigAffOK_join_left (Bm : Nat) (x y : SigAff) :
    ∀ (t : Ty pqAtomicSig) (v : t.denote),
      SigAffOK Bm x t v → SigAffOK Bm (x.join y) t v := by
  induction x generalizing y with
  | bot => intros _ _ h; exact False.elim h
  | top => cases y <;> intros _ _ _ <;> trivial
  | aff a₁ c₁ =>
    cases y with
    | bot => intros t v h; exact h
    | aff a₂ c₂ =>
      intro t v h
      cases t with
      | base b =>
        change AtomicSort at b
        cases b with
        | pbytes m =>
          have hbs : v.length ≤ a₁ * Bm + c₁ := h
          have ha : a₁ * Bm ≤ max a₁ a₂ * Bm := Nat.mul_le_mul_right Bm (Nat.le_max_left _ _)
          have hc : c₁ ≤ max c₁ c₂ := Nat.le_max_left _ _
          show v.length ≤ max a₁ a₂ * Bm + max c₁ c₂; omega
        | _ => exact False.elim h
      | _ => exact False.elim h
    | _ => intros _ _ _; trivial
  | pair l₁ r₁ ihl ihr =>
    cases y with
    | bot => intros t v h; exact h
    | pair l₂ r₂ =>
      intro t v h
      cases t with
      | prod t₁ t₂ => exact ⟨ihl l₂ t₁ v.1 h.1, ihr r₂ t₂ v.2 h.2⟩
      | _ => exact False.elim h
    | _ => intros _ _ _; trivial
  | opt s₁ ihs =>
    cases y with
    | bot => intros t v h; exact h
    | opt s₂ =>
      intro t v h
      cases t with
      | opt t₀ => cases v with | none => trivial | some a => exact ihs s₂ t₀ a h
      | _ => exact False.elim h
    | _ => intros _ _ _; trivial

theorem SigAffOK_join_right (Bm : Nat) (x y : SigAff) (t : Ty pqAtomicSig) (v : t.denote)
    (h : SigAffOK Bm y t v) : SigAffOK Bm (x.join y) t v :=
  SigAff.join_comm x y ▸ SigAffOK_join_left Bm y x t v h

inductive EnvSigOK (Bm : Nat) : List SigAff → {Γ : List (Ty pqAtomicSig)} → Env Γ → Prop where
  | nil {ctx : List SigAff} : EnvSigOK Bm ctx .nil
  | nilCtx {Γ : List (Ty pqAtomicSig)} {ρ : Env Γ} : EnvSigOK Bm [] ρ
  | cons {s : SigAff} {ctx : List SigAff} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      {x : t.denote} {ρ : Env Γ} :
      SigAffOK Bm s t x → EnvSigOK Bm ctx ρ → EnvSigOK Bm (s :: ctx) (.cons x ρ)

@[expose] def varSigAff : List SigAff → {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Var Γ t → SigAff
  | [], _, _, _ => .top
  | s :: _, _, _, .zero => s
  | _ :: ctx, _, _, .succ v => varSigAff ctx v

theorem varSigAff_sound {Bm : Nat} {ctx : List SigAff} {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (v : Var Γ t) {ρ : Env Γ} (h : EnvSigOK Bm ctx ρ) :
    SigAffOK Bm (varSigAff ctx v) t (ρ.get v) := by
  induction h with
  | nil => nomatch v
  | nilCtx => trivial
  | cons hx _ ih =>
    cases v with
    | zero => exact hx
    | succ u => exact ih u

@[expose] def exprSigAffOp : AtomicPureOp → SigAff → SigAff
  | .pbytesCons _ _, .aff a c => .aff a (c + 1)
  | _, _ => .top

@[expose] def exprSigAff : List SigAff → {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → SigAff
  | ctx, _, _, .var v => varSigAff ctx v
  | ctx, _, _, .fst e => match exprSigAff ctx e with | .pair l _ => l | _ => .top
  | ctx, _, _, .snd e => match exprSigAff ctx e with | .pair _ r => r | _ => .top
  | ctx, _, _, .pair a b => .pair (exprSigAff ctx a) (exprSigAff ctx b)
  | _, _, _, .none => .opt .bot
  | ctx, _, _, .some e => .opt (exprSigAff ctx e)
  | ctx, _, _, .ite _ a b => (exprSigAff ctx a).join (exprSigAff ctx b)
  | ctx, _, _, .letE a b => exprSigAff (exprSigAff ctx a :: ctx) b
  | ctx, _, _, .op o e => exprSigAffOp o (exprSigAff ctx e)
  | _, _, _, _ => .top

theorem exprSigAff_sound {Bm : Nat} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    ∀ (ctx : List SigAff) (ρ : Env Γ),
      EnvSigOK Bm ctx ρ → SigAffOK Bm (exprSigAff ctx e) t (e.eval ρ) := by
  induction e with
  | var v => intro ctx ρ hρ; exact varSigAff_sound v hρ
  | fst e ihe =>
    intro ctx ρ hρ
    have ih := ihe ctx ρ hρ
    dsimp only [exprSigAff]
    cases h : exprSigAff ctx e with
    | pair l r => rw [h] at ih; exact ih.1
    | _ => trivial
  | snd e ihe =>
    intro ctx ρ hρ
    have ih := ihe ctx ρ hρ
    dsimp only [exprSigAff]
    cases h : exprSigAff ctx e with
    | pair l r => rw [h] at ih; exact ih.2
    | _ => trivial
  | pair a b iha ihb =>
    intro ctx ρ hρ
    exact ⟨iha ctx ρ hρ, ihb ctx ρ hρ⟩
  | none => intros; trivial
  | some e ihe =>
    intro ctx ρ hρ
    exact ihe ctx ρ hρ
  | ite c a b _ iha ihb =>
    intro ctx ρ hρ
    dsimp only [exprSigAff, Expr.eval]
    split
    · exact SigAffOK_join_left Bm _ _ _ _ (iha ctx ρ hρ)
    · exact SigAffOK_join_right Bm _ _ _ _ (ihb ctx ρ hρ)
  | letE a b iha ihb =>
    intro ctx ρ hρ
    exact ihb (exprSigAff ctx a :: ctx) (.cons (a.eval ρ) ρ) (.cons (iha ctx ρ hρ) hρ)
  | op o e ihe =>
    intro ctx ρ hρ
    cases o with
    | pbytesCons byte m =>
      have ih := ihe ctx ρ hρ
      dsimp only [exprSigAff, exprSigAffOp]
      cases h : exprSigAff ctx e with
      | aff a c =>
        rw [h] at ih
        have ih' : (e.eval ρ).length ≤ a * Bm + c := ih
        change (byte :: e.eval ρ).length ≤ a * Bm + (c + 1)
        simp only [List.length_cons]
        omega
      | _ => trivial
    | _ => dsimp only [exprSigAff, exprSigAffOp]; trivial
  | _ => intros; trivial

@[expose] def qNonCanonAffB (t : AuthPTag) (s : SigAff) : Bool :=
  if isDomCanonTag tightWidths t then true
  else match t, s with
    | .inl (.sigSign _), .pair _ (.pair (.aff a c) _) => decide (a ≤ 32 ∧ c ≤ 1)
    | .inl (.sigVerify _), .pair _ (.pair (.aff a c) _) => decide (a ≤ 32 ∧ c ≤ 1)
    | _, _ => false

theorem qNonCanonAffB_sound (Bm : Nat) (t : AuthPTag) (s : SigAff) (x : t.dom.denote)
    (h : qNonCanonAffB t s = true) (hs : SigAffOK Bm s t.dom x) :
    NonCanonPTagArgLen tightWidths (32 * Bm + 1) t x := by
  unfold qNonCanonAffB NonCanonPTagArgLen at *
  split_ifs at h ⊢ with hcan
  rcases t with t0 | t1
  · cases t0 with
    | sigSign m | sigVerify m =>
      rcases s with _ | _ | _ | ⟨_, _ | _ | _ | ⟨_ | _ | ⟨a, c⟩ | _ | _, _⟩ | _⟩ | _ <;> try cases h
      have ⟨ha, hc⟩ := of_decide_eq_true h
      have hm : x.2.1.length ≤ a * Bm + c := hs.2.1
      have : a * Bm ≤ 32 * Bm := Nat.mul_le_mul_right Bm ha
      show x.2.1.length ≤ 32 * Bm + 1; omega
    | _ => cases h
  · cases t1 <;> cases h

@[expose] def ansSigAff : AuthPTag → SigAff
  | .inl .x25519Base => .aff 1 0
  | _ => .top

/-- Output `SigAff` summary of `c` (used only when a continuation is NOT `allCanonTagsB`). -/
@[expose] def compSigAffOut : List SigAff →
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthPrimIface Γ t → SigAff
  | ctx, _, _, .ret e => exprSigAff ctx e
  | _, _, _, .sample _ _ => .top
  | _, _, _, .query g _ => ansSigAff g
  | ctx, _, _, .bind c k => compSigAffOut (compSigAffOut ctx c :: ctx) k
  | ctx, _, _, .ite _ c d => (compSigAffOut ctx c).join (compSigAffOut ctx d)
  | ctx, _, _, .caseOpt e n s =>
      let inner := match exprSigAff ctx e with | .opt u => u | _ => .top
      (compSigAffOut ctx n).join (compSigAffOut (inner :: ctx) s)
  | ctx, _, _, .caseSum _ l r =>
      (compSigAffOut (.top :: ctx) l).join (compSigAffOut (.top :: ctx) r)
  | _, _, _, .iter _ _ _ | _, _, _, .findM _ _ _ | _, _, _, .anyM _ _ _
  | _, _, _, .mapM _ _ _ | _, _, _, .consumeFirstM _ _ _ _ | _, _, _, .foldM _ _ _ _ => .top

theorem compSigAffOut_sound {Bm : Nat} (capG : AuthPTag → Nat)
    (hxBase : capG (.inl .x25519Base) / 9 ≤ Bm)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    ∀ (ctx : List SigAff) (ρ : Env Γ),
      EnvSigOK Bm ctx ρ →
      ∀ y ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG) (wireEval c ρ),
        SigAffOK Bm (compSigAffOut ctx c) t y := by
  have hAns : ∀ g x y, nativeAnsAG pqAuthPrimAnsBridge capG g x y →
      SigAffOK Bm (ansSigAff g) (pqAuthPrimIface.cod g) y := by
    intro g _ y hy
    rcases g with t0 | _
    · cases t0 with
      | x25519Base =>
        simp only [nativeAnsAG, pqAuthPrimAnsBridge,
          Computational.Proofs.WordRAM.Native.PqAnsBridge.pqAuthPrimCodLay,
          Computational.Proofs.WordRAM.Native.PqAnsBridge.authPTagLay,
          Computational.Proofs.WordRAM.Native.PqLay.ptagLay,
          Computational.Proofs.WordRAM.Native.PqLay.pbLay,
          layEnc, sEnc_pbytes_length] at hy
        show y.length ≤ 1 * Bm + 0
        omega
      | _ => trivial
    · trivial
  induction c with
  | ret e =>
    intro ctx ρ hρ y hy
    cases mem_gsupp_pure hy
    exact exprSigAff_sound e ctx ρ hρ
  | sample _ _ => intros; trivial
  | query g e =>
    intro ctx ρ _ y hy
    exact hAns g (e.eval ρ) y (gsupp_query_inr_subset _ g _ hy)
  | bind c₁ k ihc ihk =>
    intro ctx ρ hρ y hy
    obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
    exact ihk (compSigAffOut ctx c₁ :: ctx) (.cons x ρ) (.cons (ihc ctx ρ hρ x hx) hρ) y hyk
  | ite _ c₁ d ihc ihd =>
    intro ctx ρ hρ y hy
    dsimp only [compSigAffOut]
    simp only [wireEval] at hy
    split at hy
    · exact SigAffOK_join_left Bm _ _ _ y (ihc ctx ρ hρ y hy)
    · exact SigAffOK_join_right Bm _ _ _ y (ihd ctx ρ hρ y hy)
  | caseOpt e n s ihn ihs =>
    intro ctx ρ hρ y hy
    have he := exprSigAff_sound e ctx ρ hρ
    dsimp only [compSigAffOut]
    simp only [wireEval] at hy
    rcases hx : e.eval ρ with _ | x
    · simp only [hx] at hy
      exact SigAffOK_join_left Bm _ _ _ y (ihn ctx ρ hρ y hy)
    · simp only [hx] at hy
      have hInner : SigAffOK Bm (match exprSigAff ctx e with | .opt u => u | _ => .top) _ x := by
        rw [hx] at he
        cases hse : exprSigAff ctx e with
        | opt u => rw [hse] at he; exact he
        | _ => trivial
      exact SigAffOK_join_right Bm _ _ _ y (ihs _ (.cons x ρ) (.cons hInner hρ) y hy)
  | caseSum e l r ihl ihr =>
    intro ctx ρ hρ y hy
    dsimp only [compSigAffOut]
    simp only [wireEval] at hy
    rcases hx : e.eval ρ with x | x
    · simp only [hx] at hy
      exact SigAffOK_join_left Bm _ _ _ y (ihl (.top :: ctx) (.cons x ρ) (EnvSigOK.cons (s := .top) trivial hρ) y hy)
    · simp only [hx] at hy
      exact SigAffOK_join_right Bm _ _ _ y (ihr (.top :: ctx) (.cons x ρ) (EnvSigOK.cons (s := .top) trivial hρ) y hy)
  | _ => intros; trivial

/-- Type-directed `SigAff` extracted from `Sat sEnc t (Shp.unif pqCap B N t) v` (`B ≤ Bm`). -/
@[expose] def tySigAff : Ty pqAtomicSig → SigAff
  | .base (.pbytes m) => if m.val ≤ 32 then .aff 32 0 else .top
  | .prod a b => .pair (tySigAff a) (tySigAff b)
  | .opt a => .opt (tySigAff a)
  | _ => .top

theorem tySigAff_of_sat_unif {B N Bm : Nat} (hB : B ≤ Bm) (t : Ty pqAtomicSig) :
    ∀ (v : t.denote), Sat sEnc t (Shp.unif pqCap B N t) v → SigAffOK Bm (tySigAff t) t v := by
  induction t with
  | base b =>
    change AtomicSort at b
    cases b with
    | pbytes m =>
      intro bs hs
      dsimp only [tySigAff]
      split_ifs with hm
      · have hsz : (bs.length + m.val - 1) / m.val ≤ B := hs.1
        have hlen : bs.length ≤ m.val * B := by
          have hdiv := Nat.div_add_mod (bs.length + m.val - 1) m.val
          have hmod := Nat.mod_lt (bs.length + m.val - 1) m.pos
          have hmB : m.val * ((bs.length + m.val - 1) / m.val) ≤ m.val * B :=
            Nat.mul_le_mul_left m.val hsz
          omega
        show bs.length ≤ 32 * Bm + 0
        calc bs.length ≤ m.val * B := hlen
          _ ≤ 32 * B := Nat.mul_le_mul_right B hm
          _ ≤ 32 * Bm := Nat.mul_le_mul_left 32 hB
      · trivial
    | _ => intros; trivial
  | prod a b iha ihb =>
    intro v hs
    exact ⟨iha v.1 hs.1, ihb v.2 hs.2⟩
  | opt a iha =>
    intro v hs
    cases v with
    | none => trivial
    | some x => exact iha x hs
  | _ => intros; trivial

/-- Unrolled `dispatchAuthQ` split for `compQFit` (peels local `wk s1..s10` renamings once). -/
theorem compQFit_dispatchAuthQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ authQueryAtomicTy} (ρ : Env Γ)
    {c1 c2 : Comp pqAtomicOps I (.nat :: Γ) R}
    {c3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) R}
    {c4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) R}
    {c5 c6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) R}
    {c7 c8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) R}
    {c9 : Comp pqAtomicOps I (PB 192 :: Γ) R}
    {c10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) R}
    {c11 : Comp pqAtomicOps I (.unit :: Γ) R}
    {c12 : Comp pqAtomicOps I (PB 32 :: Γ) R}
    (h1 : ∀ p, qE.eval ρ = .inl p → compQFit A Q c1 (.cons p ρ))
    (h2 : ∀ p, qE.eval ρ = .inr (.inl p) → compQFit A Q c2 (.cons p ρ))
    (h3 : ∀ p, qE.eval ρ = .inr (.inr (.inl p)) → compQFit A Q c3 (.cons p ρ))
    (h4 : ∀ p, qE.eval ρ = .inr (.inr (.inr (.inl p))) → compQFit A Q c4 (.cons p ρ))
    (h5 : ∀ p, qE.eval ρ = .inr (.inr (.inr (.inr (.inl p)))) → compQFit A Q c5 (.cons p ρ))
    (h6 : ∀ p, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inl p))))) → compQFit A Q c6 (.cons p ρ))
    (h7 : ∀ p, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))) → compQFit A Q c7 (.cons p ρ))
    (h8 : ∀ p, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))) → compQFit A Q c8 (.cons p ρ))
    (h9 : ∀ p, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))) → compQFit A Q c9 (.cons p ρ))
    (h10 : ∀ p, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p))))))))) → compQFit A Q c10 (.cons p ρ))
    (h11 : ∀ p, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))))) → compQFit A Q c11 (.cons p ρ))
    (h12 : ∀ p, qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))))))) → compQFit A Q c12 (.cons p ρ)) :
    compQFit A Q (dispatchAuthQ qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12) ρ := by
  have hd0 : ∀ {t} (v : Var Γ t), ρ.get v = ρ.get v := fun _ => rfl
  have hdS : ∀ {Δ : List (Ty pqAtomicSig)} {Y : Ty pqAtomicSig} {y : Y.denote} {δ : Env Δ}
      {s : ∀ {t}, Var Γ t → Var Δ t},
      (∀ {t} (v : Var Γ t), δ.get (s v) = ρ.get v) →
      ∀ {t} (v : Var Γ t), (Env.cons y δ).get (Var.succ (s v)) = ρ.get v := by
    intro Δ Y y δ s hs t v; exact hs v
  have hLift : ∀ {Δ : List (Ty pqAtomicSig)} {X : Ty pqAtomicSig}
      (c : Comp pqAtomicOps I (X :: Γ) R) (p : X.denote) (δ : Env Δ)
      {s : ∀ {t}, Var Γ t → Var Δ t}
      (hs : ∀ {t} (v : Var Γ t), δ.get (s v) = ρ.get v)
      (ξ : ∀ {t}, Var (X :: Γ) t → Var (X :: Δ) t)
      (h0 : ξ Var.zero = Var.zero)
      (hS : ∀ {t} (v : Var Γ t), ξ (Var.succ v) = Var.succ (s v)),
      compQFit A Q c (.cons p ρ) → compQFit A Q (compRename ξ c) (.cons p δ) := by
    intro Δ X c p δ s hs ξ h0 hS hc
    exact Eq.mpr (compQFit_rename A Q c ξ (.cons p ρ) (.cons p δ) fun u => by
      cases u with
      | zero => rw [h0]; rfl
      | succ v => rw [hS]; exact hs v) hc
  dsimp only [dispatchAuthQ, compQFit, Expr.eval, Env.get, Expr.v0]
  rcases hq : qE.eval ρ with p | q1
  · exact h1 p hq
  rcases q1 with p | q2
  · exact hLift c2 p _ (hdS hd0) _ rfl (fun _ => rfl) (h2 p hq)
  rcases q2 with p | q3
  · exact hLift c3 p _ (hdS (hdS hd0)) _ rfl (fun _ => rfl) (h3 p hq)
  rcases q3 with p | q4
  · exact hLift c4 p _ (hdS (hdS (hdS hd0))) _ rfl (fun _ => rfl) (h4 p hq)
  rcases q4 with p | q5
  · exact hLift c5 p _ (hdS (hdS (hdS (hdS hd0)))) _ rfl (fun _ => rfl) (h5 p hq)
  rcases q5 with p | q6
  · exact hLift c6 p _ (hdS (hdS (hdS (hdS (hdS hd0))))) _ rfl (fun _ => rfl) (h6 p hq)
  rcases q6 with p | q7
  · exact hLift c7 p _ (hdS (hdS (hdS (hdS (hdS (hdS hd0)))))) _ rfl (fun _ => rfl) (h7 p hq)
  rcases q7 with p | q8
  · exact hLift c8 p _ (hdS (hdS (hdS (hdS (hdS (hdS (hdS hd0))))))) _ rfl (fun _ => rfl) (h8 p hq)
  rcases q8 with p | q9
  · exact hLift c9 p _ (hdS (hdS (hdS (hdS (hdS (hdS (hdS (hdS hd0)))))))) _ rfl (fun _ => rfl) (h9 p hq)
  rcases q9 with p | q10
  · exact hLift c10 p _ (hdS (hdS (hdS (hdS (hdS (hdS (hdS (hdS (hdS hd0))))))))) _ rfl (fun _ => rfl) (h10 p hq)
  rcases q10 with p | p
  · exact hLift c11 p _ (hdS (hdS (hdS (hdS (hdS (hdS (hdS (hdS (hdS (hdS hd0)))))))))) _ rfl (fun _ => rfl) (h11 p hq)
  · exact hLift c12 p _ (hdS (hdS (hdS (hdS (hdS (hdS (hdS (hdS (hdS (hdS hd0)))))))))) _ rfl (fun _ => rfl) (h12 p hq)

theorem widenRoom_32Bm_succ {w Bm : Nat} (hw64 : 64 ≤ w) (h1 : 1 ≤ Bm)
    (hKio : Fits w (opFitsK * w * (2048 * Bm + 1))) :
    WidenRoom w (32 * Bm + 1) := by
  have hdiv : (32 * Bm + 1 + 31) / 32 = Bm + 1 := by omega
  refine ⟨?_, ?_⟩
  · refine fits_mono ?_ hKio
    rw [hdiv]
    exact Nat.mul_le_mul_left (opFitsK * w) (by omega)
  · refine fits_mono ?_ hKio
    unfold opFitsK
    have hlin : 9 * (32 * Bm + 1) + 1 ≤ 16 * 64 * (2048 * Bm + 1) := by omega
    exact le_trans hlin (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hw64))

/-- Unrolled `dispatchAuthQ` evaluation on arm 9 (`roQuery`). -/
theorem wireEval_dispatchAuthQ_ro {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ authQueryAtomicTy} (ρ : Env Γ)
    {c1 : Comp pqAtomicOps I (.nat :: Γ) R}
    {c2 : Comp pqAtomicOps I (.nat :: Γ) R}
    {c3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) R}
    {c4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) R}
    {c5 c6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) R}
    {c7 c8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) R}
    {c9 : Comp pqAtomicOps I (PB 192 :: Γ) R}
    {c10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) R}
    {c11 : Comp pqAtomicOps I (.unit :: Γ) R}
    {c12 : Comp pqAtomicOps I (PB 32 :: Γ) R}
    {sec : (PB 192 : Ty pqAtomicSig).denote}
    (hq : qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl sec))))))))) :
    wireEval (dispatchAuthQ qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12) ρ =
      wireEval c9 (.cons sec ρ) := by
  dsimp only [dispatchAuthQ, wireEval, Expr.eval, Env.get, Expr.v0]
  rw [hq]
  dsimp only
  exact wireEval_rename c9 _ (.cons sec ρ) _ fun u => by
    cases u with
    | zero => rfl
    | succ v => rfl

/-- Unrolled `dispatchAuthQ` evaluation on arm 10 (`roRootQuery`). -/
theorem wireEval_dispatchAuthQ_roRoot {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    {qE : Expr pqAtomicOps Γ authQueryAtomicTy} (ρ : Env Γ)
    {c1 : Comp pqAtomicOps I (.nat :: Γ) R}
    {c2 : Comp pqAtomicOps I (.nat :: Γ) R}
    {c3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) R}
    {c4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) R}
    {c5 c6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) R}
    {c7 c8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) R}
    {c9 : Comp pqAtomicOps I (PB 192 :: Γ) R}
    {c10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) R}
    {c11 : Comp pqAtomicOps I (.unit :: Γ) R}
    {c12 : Comp pqAtomicOps I (PB 32 :: Γ) R}
    {inp : (Ty.prod (PB 32) (PB 32)).denote}
    (hq : qE.eval ρ = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl inp)))))))))) :
    wireEval (dispatchAuthQ qE c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12) ρ =
      wireEval c10 (.cons inp ρ) := by
  dsimp only [dispatchAuthQ, wireEval, Expr.eval, Env.get, Expr.v0]
  rw [hq]
  dsimp only
  exact wireEval_rename c10 _ (.cons inp ρ) _ fun u => by
    cases u with
    | zero => rfl
    | succ v => rfl

end NonCanonWidening

/-! ## §4. `(c0, c1)` State Invariant, Offline RO Preservation, and All 6 `canonAuShcrR2` `compFitsW`s -/

section StateInvAndFits

/-- Combined `(c0, c1)`-split `Shp.unif pqCap` + `ShcrRoBothInv` state invariant. -/
@[expose] def ShcrFitsStInv (S : Setup) (b : QueryBudget) (n B_A L_key c0 c1 : Nat)
    (s : shcrStTyA.denote) : Prop :=
  Sat sEnc shcrStTyA (Shp.unif pqCap (shcrBkAt n B_A c0) (shcrNkAt S b n B_A c0 c1) shcrStTyA) s ∧
  ShcrRoBothInv L_key (c0 + c1) (avlHStep (AuthKindFuels.ofBudget S b).K_cap (c0 + c1)) s

/-- Combined `(c0, c1)`-split paused payload + state invariant. -/
@[expose] def ShcrFitsPauseInv (S : Setup) (b : QueryBudget) (n B_A B_pt L_key c0 c1 : Nat)
    (pv : (embedTy pauseTy).denote) (s : shcrStTyA.denote) : Prop :=
  Sat sEnc (embedTy pauseTy)
    (Shp.unif pqCap (shcrBkAt n B_A c0) (shcrNkAt S b n B_A c0 c1) (embedTy pauseTy)) pv ∧
  Sat sEnc shcrStTyA
    (Shp.unif pqCap (shcrBkAt n B_A c0) (shcrNkAt S b n B_A c0 c1) shcrStTyA) s ∧
  ShcrPausePtOk B_pt pv ∧
  ShcrRoBothInv L_key (c0 + c1) (avlHStep (AuthKindFuels.ofBudget S b).K_cap (c0 + c1)) s

theorem sat_roBothAvl_of_inv {Bk Nk L_key m hBnd : Nat}
    (hBN : Bk ≤ Nk) (h1 : 1 ≤ Bk) (hW : (L_key + 31) / 32 ≤ Bk)
    (hm : m ≤ Nk) (hh : hBnd ≤ Nk) (hbNk : bits Nk ≤ Bk)
    {t : roBothAvlTy.denote} (ht : RoBothAvlInv L_key m hBnd t) :
    Sat sEnc roBothAvlTy (Shp.unif pqCap Bk Nk roBothAvlTy) t := by
  refine sat_unif_of_fits hBN roBothAvlTy t
    (roBothAvlInv_tyFits h1 hW
      (le_trans (_root_.ReductionDsl.bits_mono hm) hbNk)
      (le_trans (_root_.ReductionDsl.bits_mono hh) hbNk) ht) ?_
  obtain ⟨ht1, ht2⟩ := ht
  exact ⟨⟨le_trans ht1.1 hm, le_trans ht1.2.1 hm, fun _ => ⟨trivial, trivial, trivial, trivial⟩,
      fun i => ⟨le_trans (ht1.2.2.2 i).1 hm, le_trans (ht1.2.2.2 i).2.1 hm,
        le_trans (ht1.2.2.2 i).2.2 hh⟩⟩,
    ⟨le_trans ht2.1 hm, le_trans ht2.2.1 hm, fun _ => ⟨⟨trivial, trivial⟩, trivial, trivial⟩,
      fun i => ⟨le_trans (ht2.2.2.2 i).1 hm, le_trans (ht2.2.2.2 i).2.1 hm,
        le_trans (ht2.2.2.2 i).2.2 hh⟩⟩⟩

private theorem sat_drKey32 {Bk Nk : Nat} (hBN : Bk ≤ Nk) (h1 : 1 ≤ Bk)
    {dk : Bytes × Bytes × Bytes} (hdk : DrKeyBytes32 dk) :
    Sat sEnc (.prod (PB 32) (.prod (PB 32) (PB 32)))
      (Shp.unif pqCap Bk Nk (.prod (PB 32) (.prod (PB 32) (PB 32)))) dk := by
  refine sat_unif_of_fits hBN (.prod (PB 32) (.prod (PB 32) (PB 32))) dk ?_
    (show NatsLe Nk (.prod (PB 32) (.prod (PB 32) (PB 32))) dk from ⟨trivial, trivial, trivial⟩)
  exact ⟨le_trans (pb_blocks_le_one hdk.1) h1,
    le_trans (pb_blocks_le_one hdk.2.1) h1,
    le_trans (pb_blocks_le_one hdk.2.2) h1⟩

private theorem sat_pair32 {Bk Nk : Nat} (hBN : Bk ≤ Nk) (h1 : 1 ≤ Bk)
    {kp : Bytes × Bytes} (hkp : Pair32Bytes32 kp) :
    Sat sEnc (.prod (PB 32) (PB 32)) (Shp.unif pqCap Bk Nk (.prod (PB 32) (PB 32))) kp := by
  refine sat_unif_of_fits hBN (.prod (PB 32) (PB 32)) kp ?_
    (show NatsLe Nk (.prod (PB 32) (PB 32)) kp from ⟨trivial, trivial⟩)
  exact ⟨le_trans (pb_blocks_le_one hkp.1) h1, le_trans (pb_blocks_le_one hkp.2) h1⟩

private theorem sat_list_cons_step {Bp Np Bk Nk : Nat}
    (kT vT : Ty pqAtomicSig)
    (hBp : Bp ≤ Bk) (hNp : Np ≤ Nk + 2048)
    {xs : (Ty.list (.prod kT vT)).denote}
    (hOld0 : Sat sEnc (.list (.prod kT vT)) (Shp.unif pqCap Bk Nk (.list (.prod kT vT))) xs)
    {k : kT.denote} (hk : Sat sEnc kT (Shp.unif pqCap Bp Np kT) k)
    {v : vT.denote} (hv : Sat sEnc vT (Shp.unif pqCap Bk (Nk + 2048) vT) v) :
    Sat sEnc (.list (.prod kT vT)) (Shp.unif pqCap Bk (Nk + 2048) (.list (.prod kT vT)))
      ((k, v) :: xs) := by
  have hOldLen : xs.length ≤ Nk := hOld0.1
  have hOld : Sat sEnc (.list (.prod kT vT)) (Shp.unif pqCap Bk (Nk + 2048) (.list (.prod kT vT))) xs :=
    sat_mono sEnc _ _ _ xs (unif_mono pqCap pqCap_mono le_rfl (Nat.le_add_right Nk 2048) _) hOld0
  refine ⟨by change ((k, v) :: xs).length ≤ Nk + 2048; rw [List.length_cons]; omega, fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hmem
  · exact ⟨sat_mono sEnc kT _ _ k (unif_mono pqCap pqCap_mono hBp hNp kT) hk, hv⟩
  · exact hOld.2 x hmem

private theorem eval_liftExpr2_two {a b c : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (f : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps [a, b] c)
    {Γ : List (Ty pqAtomicSig)}
    (ea : Expr pqAtomicOps Γ (embedTy a)) (eb : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr2 f ea eb).eval ρ =
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr f).eval
        (.cons (ea.eval ρ) (.cons (eb.eval ρ) .nil)) := by
  dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr2, Expr.eval]
  have hr1 : (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename Var.succ ea).eval
      (.cons (eb.eval ρ) ρ) = ea.eval ρ :=
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval ea Var.succ ρ (.cons (eb.eval ρ) ρ) (fun _ => rfl)
  rw [hr1]
  exact Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval _ _
    (.cons (ea.eval ρ) (.cons (eb.eval ρ) .nil)) (.cons (ea.eval ρ) (.cons (eb.eval ρ) ρ))
    (fun v => by cases v with | zero => rfl | succ w => cases w with | zero => rfl | succ u => nomatch u)

private theorem sat_eval_baseSetRoCacheE {Bk Nk : Nat} {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ authBaseAtomicTy)
    (roE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roListAtomicTy)
    (ρ : Env Γ)
    (hb : Sat sEnc authBaseAtomicTy (Shp.unif pqCap Bk Nk authBaseAtomicTy) (stE.eval ρ))
    (hro : Sat sEnc _ (Shp.unif pqCap Bk Nk _) (roE.eval ρ)) :
    Sat sEnc authBaseAtomicTy (Shp.unif pqCap Bk Nk authBaseAtomicTy) ((baseSetRoCacheE stE roE).eval ρ) := by
  let b0 := stE.eval ρ
  have heq : (baseSetRoCacheE stE roE).eval ρ =
      (b0.1, b0.2.1, b0.2.2.1, b0.2.2.2.1, b0.2.2.2.2.1, b0.2.2.2.2.2.1, b0.2.2.2.2.2.2.1,
       b0.2.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2.2.2.2.1,
       b0.2.2.2.2.2.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       roE.eval ρ, b0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) := by
    dsimp only [baseSetRoCacheE]; rw [eval_liftExpr2_two]; rfl
  rw [heq]
  rcases hb with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, h16, h17⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hro, h16, h17⟩

private theorem sat_eval_baseSetRootRoCacheE {Bk Nk : Nat} {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ authBaseAtomicTy)
    (rtE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roRootListAtomicTy)
    (ρ : Env Γ)
    (hb : Sat sEnc authBaseAtomicTy (Shp.unif pqCap Bk Nk authBaseAtomicTy) (stE.eval ρ))
    (hrt : Sat sEnc _ (Shp.unif pqCap Bk Nk _) (rtE.eval ρ)) :
    Sat sEnc authBaseAtomicTy (Shp.unif pqCap Bk Nk authBaseAtomicTy) ((baseSetRootRoCacheE stE rtE).eval ρ) := by
  let b0 := stE.eval ρ
  have heq : (baseSetRootRoCacheE stE rtE).eval ρ =
      (b0.1, b0.2.1, b0.2.2.1, b0.2.2.2.1, b0.2.2.2.2.1, b0.2.2.2.2.2.1, b0.2.2.2.2.2.2.1,
       b0.2.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2.2.2.2.1,
       b0.2.2.2.2.2.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2.2.2.2.2.2.1, b0.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       b0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, rtE.eval ρ, b0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) := by
    dsimp only [baseSetRootRoCacheE]; rw [eval_liftExpr2_two]; rfl
  rw [heq]
  rcases hb with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, _, h17⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hrt, h17⟩

private theorem sat_of_eq_expl (t : Ty pqAtomicSig) (U : Shp t) {x y : t.denote}
    (h : x = y) (hy : Sat sEnc t U y) : Sat sEnc t U x := h ▸ hy

private theorem mem_gsupp_bind2_ret {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {t0 a b : Ty pqAtomicSig}
    {e0 : Expr pqAtomicOps Γ t0} {c1 : Comp pqAtomicOps I (t0 :: Γ) a}
    {ef : Expr pqAtomicOps (a :: t0 :: Γ) b} {ρ : Env Γ} {u0 : b.denote}
    (hv : u0 ∈ gsupp I A (wireEval (.bind (.ret e0) (.bind c1 (.ret ef))) ρ)) :
    ∃ out ∈ gsupp I A (wireEval c1 (.cons (e0.eval ρ) ρ)),
      u0 = ef.eval (.cons out (.cons (e0.eval ρ) ρ)) := by
  obtain ⟨p0, hp0, h1⟩ := mem_gsupp_bind hv
  obtain ⟨out, hout, hret⟩ := mem_gsupp_bind (mem_gsupp_pure hp0 ▸ h1)
  exact ⟨out, hout, mem_gsupp_pure hret⟩

private theorem sat_roArm_keepBk_core {Bp Np Bk Nk : Nat}
    {qT vT : Ty pqAtomicSig} (A : AnsPred pqAuthPrimIface)
    (hBp : Bp ≤ Bk) (hNp : Np ≤ Nk + 2048)
    (getCache : authBaseAtomicTy.denote → (Ty.list (.prod qT vT)).denote)
    (hGetSat : ∀ {B N b}, Sat sEnc authBaseAtomicTy (Shp.unif pqCap B N authBaseAtomicTy) b →
      Sat sEnc (.list (.prod qT vT)) (Shp.unif pqCap B N (.list (.prod qT vT))) (getCache b))
    (setCache : authBaseAtomicTy.denote → (Ty.list (.prod qT vT)).denote → authBaseAtomicTy.denote)
    (hSetSat : ∀ {B N b c}, Sat sEnc authBaseAtomicTy (Shp.unif pqCap B N authBaseAtomicTy) b →
      Sat sEnc (.list (.prod qT vT)) (Shp.unif pqCap B N (.list (.prod qT vT))) c →
      Sat sEnc authBaseAtomicTy (Shp.unif pqCap B N authBaseAtomicTy) (setCache b c))
    {Γ : List (Ty pqAtomicSig)}
    (armC : Comp pqAtomicOps aiAuthPrim.toIface (qT :: shcrStTyA :: Γ)
      (.prod authRespAtomicTy authBaseShadowStTy))
    (hStep : ∀ (q : qT.denote) (s : shcrStTyA.denote) (ρ : Env Γ)
        {u0 : (Ty.prod authRespAtomicTy authBaseShadowStTy).denote},
      u0 ∈ gsupp aiAuthPrim.toIface A (wireEval armC (.cons q (.cons s ρ))) →
      ∃ c', (c' = getCache s.1.1 ∨
        ∃ y : vT.denote, Sat sEnc vT (Shp.unif pqCap Bk (Nk + 2048) vT) y ∧ c' = (q, y) :: getCache s.1.1) ∧
        u0.2.1 = setCache s.1.1 c')
    {s : shcrStTyA.denote} (hs : Sat sEnc shcrStTyA (Shp.unif pqCap Bk Nk shcrStTyA) s)
    {q : qT.denote} (hq : Sat sEnc qT (Shp.unif pqCap Bp Np qT) q)
    (ρ : Env Γ) {v : (Ty.prod authRespAtomicTy shcrStTyA).denote}
    (hv : v ∈ gsupp pqAuthPrimIface A (wireEval
      (.bind armC (.ret (.pair (.fst .v0)
        (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))))
      (.cons q (.cons s ρ))))
    (hAvl' : Sat sEnc roBothAvlTy (Shp.unif pqCap Bk (Nk + 2048) roBothAvlTy) v.2.2) :
    Sat sEnc shcrStTyA (Shp.unif pqCap Bk (Nk + 2048) shcrStTyA) v.2 := by
  have hs1 : Sat sEnc (embedTy shcrStTy) (Shp.unif pqCap Bk Nk (embedTy shcrStTy)) s.1 := hs.1
  have hOld0 := hGetSat hs1.1
  have hs' : Sat sEnc (embedTy shcrStTy) (Shp.unif pqCap Bk (Nk + 2048) (embedTy shcrStTy)) s.1 :=
    sat_mono sEnc (embedTy shcrStTy) _ _ s.1
      (unif_mono pqCap pqCap_mono le_rfl (Nat.le_add_right Nk 2048) (embedTy shcrStTy)) hs1
  obtain ⟨u0, hu0, hv_ret⟩ := mem_gsupp_bind hv
  have hv21 : v.2.1 = (u0.2.1, s.1.2) := congrArg (fun z => z.2.1) (mem_gsupp_pure hv_ret)
  obtain ⟨c', hc', hu0_21⟩ := hStep q s ρ hu0
  have hcSat : Sat sEnc (.list (.prod qT vT)) (Shp.unif pqCap Bk (Nk + 2048) (.list (.prod qT vT))) c' := by
    rcases hc' with rfl | ⟨y, hy, rfl⟩
    · exact hGetSat hs'.1
    · exact sat_list_cons_step qT vT hBp hNp hOld0 hq hy
  have hbUpd : Sat sEnc authBaseAtomicTy (Shp.unif pqCap Bk (Nk + 2048) authBaseAtomicTy) u0.2.1 :=
    sat_of_eq_expl authBaseAtomicTy _ hu0_21 (hSetSat hs'.1 hcSat)
  exact ⟨sat_of_eq_expl (embedTy shcrStTy) _ hv21 ⟨hbUpd, hs'.2⟩, hAvl'⟩

private theorem eval_baseRoCacheE {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ authBaseAtomicTy) (ρ : Env Γ) :
    (baseRoCacheE stE).eval ρ = (stE.eval ρ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
  dsimp only [baseRoCacheE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr1, Expr.eval]
  rw [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval _ _
    (.cons (stE.eval ρ) .nil) _ (fun v => by cases v with | zero => rfl | succ w => nomatch w)]; rfl

private theorem eval_baseRootRoCacheE {Γ : List (Ty pqAtomicSig)}
    (stE : Expr pqAtomicOps Γ authBaseAtomicTy) (ρ : Env Γ) :
    (baseRootRoCacheE stE).eval ρ = (stE.eval ρ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
  dsimp only [baseRootRoCacheE,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.liftExpr1, Expr.eval]
  rw [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval _ _
    (.cons (stE.eval ρ) .nil) _ (fun v => by cases v with | zero => rfl | succ w => nomatch w)]; rfl

private theorem roShadowStepC_out_list {cap : Nat} (A : AnsPred aiAuthPrim.toIface)
    {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roListAtomicTy)
    (tblE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ) {out}
    (hout : out ∈ gsupp aiAuthPrim.toIface A (wireEval (roShadowStepC aiAuthPrim cap roListE tblE secE) ρ)) :
    out.2.1 = roListE.eval ρ ∨
      ∃ dk, DrKeyBytes32 dk ∧ out.2.1 = (secE.eval ρ, dk) :: roListE.eval ρ := by
  delta roShadowStepC at hout
  obtain ⟨_, hp, hout0⟩ := mem_gsupp_bind hout; rw [mem_gsupp_pure hp] at hout0
  obtain ⟨srch, _, hout1⟩ := mem_gsupp_bind hout0
  dsimp only [wireEval, Expr.eval, Expr.v0] at hout1
  simp only [Env.get] at hout1
  rcases hhit : srch.1 with _ | dk0 <;> rw [hhit] at hout1
  · obtain ⟨dk, hdk, hout2⟩ := mem_gsupp_bind hout1
    obtain ⟨_, _, hret⟩ := mem_gsupp_bind hout2
    exact Or.inr ⟨dk, Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mapSamp_drKey96_inv aiAuthPrim A _ hdk,
      congrArg (fun z => z.2.1) (mem_gsupp_pure hret)⟩
  · exact Or.inl (congrArg (fun z => z.2.1) (mem_gsupp_pure hout1))

private theorem roRootShadowStepC_out_list {cap : Nat} (A : AnsPred aiAuthPrim.toIface)
    {Γ : List (Ty pqAtomicSig)}
    (rootListE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roRootListAtomicTy)
    (tblE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roRootAvlTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ) {out}
    (hout : out ∈ gsupp aiAuthPrim.toIface A (wireEval (roRootShadowStepC aiAuthPrim cap rootListE tblE inpE) ρ)) :
    out.2.1 = rootListE.eval ρ ∨
      ∃ kp, Pair32Bytes32 kp ∧ out.2.1 = (inpE.eval ρ, kp) :: rootListE.eval ρ := by
  delta roRootShadowStepC at hout
  obtain ⟨_, hp, hout0⟩ := mem_gsupp_bind hout; rw [mem_gsupp_pure hp] at hout0
  obtain ⟨srch, _, hout1⟩ := mem_gsupp_bind hout0
  dsimp only [wireEval, Expr.eval, Expr.v0] at hout1
  simp only [Env.get] at hout1
  rcases hhit : srch.1 with _ | kp0 <;> rw [hhit] at hout1
  · obtain ⟨kp, hkp, hout2⟩ := mem_gsupp_bind hout1
    obtain ⟨_, _, hret⟩ := mem_gsupp_bind hout2
    obtain ⟨k1, hk1, hkp1⟩ := mem_gsupp_bind hkp
    obtain ⟨k2, hk2, hkp2⟩ := mem_gsupp_bind hkp1
    have hkp32 : Pair32Bytes32 kp := (mem_gsupp_pure hkp2).symm ▸
      ⟨Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mapSamp_bytes32_len aiAuthPrim A _ hk1,
       Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach.mapSamp_bytes32_len aiAuthPrim A _ hk2⟩
    exact Or.inr ⟨kp, hkp32, congrArg (fun z => z.2.1) (mem_gsupp_pure hret)⟩
  · exact Or.inl (congrArg (fun z => z.2.1) (mem_gsupp_pure hout1))

attribute [local irreducible] roShadowStepC baseRoCacheE baseSetRoCacheE aDrKeyAtomicE in
private theorem roBaseShadowArmC_step_sat {Bk Nk cap : Nat} (A : AnsPred aiAuthPrim.toIface)
    (hBN : Bk ≤ Nk + 2048) (h1 : 1 ≤ Bk) {Γ : List (Ty pqAtomicSig)}
    (sec : (PB 192 : Ty pqAtomicSig).denote) (s : shcrStTyA.denote) (ρ : Env Γ)
    {u0 : (Ty.prod authRespAtomicTy authBaseShadowStTy).denote}
    (hu0 : u0 ∈ gsupp aiAuthPrim.toIface A (wireEval
      (roBaseShadowArmC aiAuthPrim cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) (.cons sec (.cons s ρ)))) :
    ∃ ro', (ro' = s.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∨
        ∃ dk, Sat sEnc (.prod (PB 32) (.prod (PB 32) (PB 32)))
          (Shp.unif pqCap Bk (Nk + 2048) (.prod (PB 32) (.prod (PB 32) (PB 32)))) dk ∧
          ro' = (sec, dk) :: s.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∧
      u0.2.1 = (baseSetRoCacheE (.var (.succ .zero)) (.var .zero)).eval (.cons ro' (.cons s.1.1 .nil)) := by
  delta roBaseShadowArmC at hu0
  obtain ⟨out, hout, hu0_eq⟩ := mem_gsupp_bind2_ret hu0
  have hstep := roShadowStepC_out_list A (baseRoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0)
    (.cons ((s.1.1, s.2), sec) (.cons sec (.cons s ρ))) hout
  have hro : (baseRoCacheE (.fst (.fst .v0))).eval (.cons ((s.1.1, s.2), sec) (.cons sec (.cons s ρ))) =
      s.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := eval_baseRoCacheE _ _
  have hupd : u0.2.1 = (baseSetRoCacheE (.var (.succ .zero)) (.var .zero)).eval (.cons out.2.1 (.cons s.1.1 .nil)) := by
    refine (congrArg (fun z => z.2.1) hu0_eq).trans ?_
    change (baseSetRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0))).eval _ = _
    delta baseSetRoCacheE; rw [eval_liftExpr2_two, eval_liftExpr2_two]; rfl
  refine ⟨out.2.1, ?_, hupd⟩
  rcases hstep with hEq | ⟨dk, hdk, hEq⟩
  · exact Or.inl (hEq.trans hro)
  · exact Or.inr ⟨dk, sat_drKey32 hBN h1 hdk, hEq.trans (by rw [hro]; rfl)⟩

attribute [local irreducible] roRootShadowStepC baseRootRoCacheE baseSetRootRoCacheE aRootKdfAtomicE in
private theorem roRootBaseShadowArmC_step_sat {Bk Nk cap : Nat} (A : AnsPred aiAuthPrim.toIface)
    (hBN : Bk ≤ Nk + 2048) (h1 : 1 ≤ Bk) {Γ : List (Ty pqAtomicSig)}
    (inp : (Ty.prod (PB 32) (PB 32)).denote) (s : shcrStTyA.denote) (ρ : Env Γ)
    {u0 : (Ty.prod authRespAtomicTy authBaseShadowStTy).denote}
    (hu0 : u0 ∈ gsupp aiAuthPrim.toIface A (wireEval
      (roRootBaseShadowArmC aiAuthPrim cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0) (.cons inp (.cons s ρ)))) :
    ∃ rt', (rt' = s.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∨
        ∃ kp, Sat sEnc (.prod (PB 32) (PB 32))
          (Shp.unif pqCap Bk (Nk + 2048) (.prod (PB 32) (PB 32))) kp ∧
          rt' = (inp, kp) :: s.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∧
      u0.2.1 = (baseSetRootRoCacheE (.var (.succ .zero)) (.var .zero)).eval (.cons rt' (.cons s.1.1 .nil)) := by
  delta roRootBaseShadowArmC at hu0
  obtain ⟨out, hout, hu0_eq⟩ := mem_gsupp_bind2_ret hu0
  have hstep := roRootShadowStepC_out_list A (baseRootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0)
    (.cons ((s.1.1, s.2), inp) (.cons inp (.cons s ρ))) hout
  have hrt : (baseRootRoCacheE (.fst (.fst .v0))).eval (.cons ((s.1.1, s.2), inp) (.cons inp (.cons s ρ))) =
      s.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := eval_baseRootRoCacheE _ _
  have hupd : u0.2.1 = (baseSetRootRoCacheE (.var (.succ .zero)) (.var .zero)).eval (.cons out.2.1 (.cons s.1.1 .nil)) := by
    refine (congrArg (fun z => z.2.1) hu0_eq).trans ?_
    change (baseSetRootRoCacheE (.fst (.fst .v1)) (.fst (.snd .v0))).eval _ = _
    delta baseSetRootRoCacheE; rw [eval_liftExpr2_two, eval_liftExpr2_two]; rfl
  refine ⟨out.2.1, ?_, hupd⟩
  rcases hstep with hEq | ⟨kp, hkp, hEq⟩
  · exact Or.inl (hEq.trans hrt)
  · exact Or.inr ⟨kp, sat_pair32 hBN h1 hkp, hEq.trans (by rw [hrt]; rfl)⟩

attribute [local irreducible] roBaseShadowArmC baseSetRoCacheE in
/-- Offline `roBaseShadowArmC` (arm 9) preserves `Sat sEnc shcrStTyA (Shp.unif pqCap Bk (Nk + 2048))`
with **zero** increase in `Bk`! -/
theorem sat_roArm9_keepBk {Bp Np Bk Nk cap : Nat}
    (A : AnsPred pqAuthPrimIface)
    (hBp : Bp ≤ Bk) (hNp : Np ≤ Nk + 2048) (hBN : Bk ≤ Nk + 2048) (h1 : 1 ≤ Bk)
    {s : shcrStTyA.denote}
    (hs : Sat sEnc shcrStTyA (Shp.unif pqCap Bk Nk shcrStTyA) s)
    {sec : (PB 192 : Ty pqAtomicSig).denote}
    (hsec : Sat sEnc (PB 192) (Shp.unif pqCap Bp Np (PB 192)) sec)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ)
    {v : (Ty.prod authRespAtomicTy shcrStTyA).denote}
    (hv : v ∈ gsupp pqAuthPrimIface A (wireEval
      (.bind (roBaseShadowArmC aiAuthPrim cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0)
          (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))))
      (.cons sec (.cons s ρ))))
    (hAvl' : Sat sEnc roBothAvlTy (Shp.unif pqCap Bk (Nk + 2048) roBothAvlTy) v.2.2) :
    Sat sEnc shcrStTyA (Shp.unif pqCap Bk (Nk + 2048) shcrStTyA) v.2 :=
  sat_roArm_keepBk_core (qT := PB 192) (vT := .prod (PB 32) (.prod (PB 32) (PB 32))) A hBp hNp
    (fun b => b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun hb => hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun b c => (baseSetRoCacheE (.var (.succ .zero)) (.var .zero)).eval (.cons c (.cons b .nil)))
    (fun hb hc => sat_eval_baseSetRoCacheE (.var (.succ .zero)) (.var .zero) (.cons _ (.cons _ .nil)) hb hc)
    (roBaseShadowArmC aiAuthPrim cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
    (fun q s0 ρ0 _ hu0 => roBaseShadowArmC_step_sat A hBN h1 q s0 ρ0 hu0)
    hs hsec ρ hv hAvl'

attribute [local irreducible] roRootBaseShadowArmC baseSetRootRoCacheE in
/-- Offline `roRootBaseShadowArmC` (arm 10) preserves `Sat sEnc shcrStTyA (Shp.unif pqCap Bk (Nk + 2048))`
with **zero** increase in `Bk`! -/
theorem sat_roArm10_keepBk {Bp Np Bk Nk cap : Nat}
    (A : AnsPred pqAuthPrimIface)
    (hBp : Bp ≤ Bk) (hNp : Np ≤ Nk + 2048) (hBN : Bk ≤ Nk + 2048) (h1 : 1 ≤ Bk)
    {s : shcrStTyA.denote}
    (hs : Sat sEnc shcrStTyA (Shp.unif pqCap Bk Nk shcrStTyA) s)
    {inp : (Ty.prod (PB 32) (PB 32)).denote}
    (hinp : Sat sEnc (.prod (PB 32) (PB 32)) (Shp.unif pqCap Bp Np (.prod (PB 32) (PB 32))) inp)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ)
    {v : (Ty.prod authRespAtomicTy shcrStTyA).denote}
    (hv : v ∈ gsupp pqAuthPrimIface A (wireEval
      (.bind (roRootBaseShadowArmC aiAuthPrim cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0)
          (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))))
      (.cons inp (.cons s ρ))))
    (hAvl' : Sat sEnc roBothAvlTy (Shp.unif pqCap Bk (Nk + 2048) roBothAvlTy) v.2.2) :
    Sat sEnc shcrStTyA (Shp.unif pqCap Bk (Nk + 2048) shcrStTyA) v.2 :=
  sat_roArm_keepBk_core (qT := .prod (PB 32) (PB 32)) (vT := .prod (PB 32) (PB 32)) A hBp hNp
    (fun b => b.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun hb => hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun b c => (baseSetRootRoCacheE (.var (.succ .zero)) (.var .zero)).eval (.cons c (.cons b .nil)))
    (fun hb hc => sat_eval_baseSetRootRoCacheE (.var (.succ .zero)) (.var .zero) (.cons _ (.cons _ .nil)) hb hc)
    (roRootBaseShadowArmC aiAuthPrim cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
    (fun q s0 ρ0 _ hu0 => roRootBaseShadowArmC_step_sat A hBN h1 q s0 ρ0 hu0)
    hs hinp ρ hv hAvl'

/-- Raw `SOK` bundle for all 12 arms of `shcrKindHandlePreC` at `(Bk, Nk)`. -/
theorem shcrPre_sok {S : Setup} {b : QueryBudget} {w Bp Np Bk Nk Bm Nm Kio : Nat}
    {capG : AuthPTag → Nat} (hCap : ∀ g, capG g ≤ shcrBA)
    (hArm : AuthArmHyp w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio) :
    SOK w sEnc (nativeAnsAG pqAuthPrimAnsBridge capG)
      (.cons (Shp.unif pqCap Bk Nk shcrStTyA)
        (.cons (Shp.unif pqCap Bp Np (authCodec S).Q) .nil))
      (shcrKindHandlePreC S (AuthKindFuels.ofBudget S b))
      (Shp.unif pqCap (Bk + shcrδ) (Nk + shcrδ)
        (.sum (.prod (authCodec S).R shcrStTyA)
          (.prod (PB 1568) (.prod (embedTy pauseTy) shcrStTyA)))) := by
  have hH := pqOpHooks_pqCap_sound
  have hS := authPrim_smpSound shcrBA
  have hA := authPrim_ansSound capG hCap
  have hE : 16384 ≤ (16384 : Nat) := le_rfl
  have hE1 : 65536 * 16384 ≤ shcrδ := by unfold shcrδ; decide
  have hEδ : 131072 * 16384 ≤ shcrδ := by unfold shcrδ; decide
  exact sok_dispatchAuthQ (pqOpHooks pqCap) hH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ trivial
    (preCkC1 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hE1 hH hS hA _)
    (preCkC2 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hE1 hH hS hA _)
    (preCkC3 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hE1 hH hS hA _)
    (preCkC4 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hE1 hH hS hA _)
    (preCkC5 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hEδ hH hS hA _)
    (preCkC6 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hEδ hH hS hA _)
    (preCkC7 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hEδ hH hS hA _)
    (preCkC8 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hEδ hH hS hA _)
    (preCkC9 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hE1 hH hS hA _)
    (preCkC10 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hE1 hH hS hA _)
    (preCkC11 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hE1 hH hS hA _)
    (preCkC12 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hE1 hH hS hA _)

/-- Raw `SOK` bundle for all 12 arms of `shcrKindHandlePostC` at `(Bk, Nk)`. -/
theorem shcrPost_sok {S : Setup} {b : QueryBudget} {w Bp Np Bk Nk Bm Nm Kio : Nat}
    {capG : AuthPTag → Nat} (hCap : ∀ g, capG g ≤ shcrBA)
    (hArm : AuthArmHyp w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio) :
    SOK w sEnc (nativeAnsAG pqAuthPrimAnsBridge capG)
      (.cons (Shp.unif pqCap Bk Nk shcrStTyA)
        (.cons (Shp.unif pqCap Bp Np (authCodec S).Q) .nil))
      (shcrKindHandlePostC S (AuthKindFuels.ofBudget S b))
      (Shp.unif pqCap (Bk + shcrδ) (Nk + shcrδ) (.prod (authCodec S).R shcrStTyA)) := by
  have hH := pqOpHooks_pqCap_sound
  have hS := authPrim_smpSound shcrBA
  have hA := authPrim_ansSound capG hCap
  have hE : 16384 ≤ (16384 : Nat) := le_rfl
  have hE1 : 65536 * 16384 ≤ shcrδ := by unfold shcrδ; decide
  have hEδ : 131072 * 16384 ≤ shcrδ := by unfold shcrδ; decide
  exact sok_dispatchAuthQ (pqOpHooks pqCap) hH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ trivial
    (postC1 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hE1 hH hS hA _)
    (postC2 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hE1 hH hS hA _)
    (postC3 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hE1 hH hS hA _)
    (postC4 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hE1 hH hS hA _)
    (postC5 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hEδ hH hS hA _)
    (postC6 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hEδ hH hS hA _)
    (postC7 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hEδ hH hS hA _)
    (postC8 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hEδ hH hS hA _)
    (postC9 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hE1 hH hS hA _)
    (postC10 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hE1 hH hS hA _)
    (postC11 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hE1 hH hS hA _)
    (postC12 w pqCap shcrBA S b Bp Np Bk Nk shcrδ Bm Nm Kio sEnc _ hArm 16384 hE hE1 hH hS hA _)

/-- Canonical `capG` monotonicity across `canonAuthPTag tightWidths`. -/
theorem auAuthPrimCapG_canon_le (cap : Nat) (t : AuthPTag) :
    auAuthPrimCapG cap (canonAuthPTag tightWidths t) ≤ auAuthPrimCapG cap t := by
  rcases t with t0 | t1 <;> [cases t0; cases t1] <;> exact le_rfl

theorem pqBaseSampFn_sub (w : Nat) (hw0 : 0 < w) :
    ∀ s x, support (pqBaseSampFn w hw0 s x) ⊆ support (pqAuthPrimIface.smp.samp s x) :=
  fun s x => (OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s x)).subset

theorem authQueryShort_of_encQ {S : Setup} {n : Nat} (q : AuthQuery S)
    (hq : ((authGame S).encQ q).length ≤ n) :
    AuthQueryShort (n / 8) (n / 8) (n / 8) (shcrLKey n) q := by
  have hsr := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach.authQ_send_recv_short q hq
  have henc : (BitCodec.encode q).length ≤ n := hq
  cases q with
  | sendOPK u i bu m0 m1 =>
    obtain ⟨hm0, hm1⟩ := hsr.1 u i bu m0 m1 rfl
    exact ⟨by omega, by omega⟩
  | sendNoOPK u i bu m0 m1 =>
    obtain ⟨hm0, hm1⟩ := hsr.2.1 u i bu m0 m1 rfl
    exact ⟨by omega, by omega⟩
  | recvOPK u j o msg =>
    obtain ⟨hpq, hct⟩ := hsr.2.2.1 u j o msg rfl
    exact ⟨by omega, by omega⟩
  | recvNoOPK u j l msg =>
    obtain ⟨hpq, hct⟩ := hsr.2.2.2 u j l msg rfl
    exact ⟨by omega, by omega⟩
  | roQuery sec =>
    have hq0 : BitCodec.encode (AuthQuery.roQuery (S := S) sec) =
        BitCodec.encode (8 : ℕ) ++ BitCodec.encode sec := rfl
    rw [hq0, List.length_append] at henc
    have := bytes_encode_length sec
    unfold AuthQueryShort shcrLKey; omega
  | roRootQuery rk dh =>
    have hq0 : BitCodec.encode (AuthQuery.roRootQuery (S := S) rk dh) =
        BitCodec.encode (9 : ℕ) ++ BitCodec.encode rk ++ BitCodec.encode dh := rfl
    rw [hq0, List.length_append, List.length_append] at henc
    have := bytes_encode_length rk
    have := bytes_encode_length dh
    unfold AuthQueryShort shcrLKey; exact ⟨by omega, by omega⟩
  | _ => trivial

theorem envFitsW_cons {w : Nat} {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {v : t.denote} {ρ : Env Γ} (hv : ValFitsW w sEnc t v) (hρ : EnvFitsW w sEnc ρ) :
    EnvFitsW w sEnc (.cons v ρ) := ⟨hv, hρ⟩

theorem renClamp1_get (t₀ : Ty pqAtomicSig) (xc x : t₀.denote) :
    ∀ {u} (v : Var [t₀] u),
      (Env.cons xc (Env.cons x Env.nil)).get (renClamp1 v) = (Env.cons xc Env.nil).get v
  | _, .zero => rfl

theorem renClamp3_get (t₀ t₁ t₂ : Ty pqAtomicSig)
    (s : t₀.denote) (pv : t₁.denote) (yc y : t₂.denote) :
    ∀ {u} (v : Var [t₀, t₁, t₂] u),
      (Env.cons yc (Env.cons s (Env.cons pv (Env.cons y Env.nil)))).get (renClamp3 v) =
        (Env.cons s (Env.cons pv (Env.cons yc Env.nil))).get v
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ .zero) => rfl

theorem avlHStep_le_shcrNkAt (S : Setup) (b : QueryBudget) (n c0 c1 : Nat)
    (hAvl512 : avlHeightCap (AuthKindFuels.ofBudget S b).K_cap ≤ 512) :
    (c0 + (c1 + 1) ≤ shcrNkAt S b n shcrBA c0 (c1 + 1)) ∧
    (avlHStep (AuthKindFuels.ofBudget S b).K_cap (c0 + (c1 + 1)) ≤
      shcrNkAt S b n shcrBA c0 (c1 + 1)) := by
  have hstep : ∀ j, avlHStep (AuthKindFuels.ofBudget S b).K_cap j ≤ 1 + 1024 * j := by
    intro j; induction j with
    | zero => simp [avlHStep]
    | succ j ih => simp only [avlHStep]; omega
  have hj := hstep (c0 + (c1 + 1))
  have h1_le : 1 ≤ shcrNk0S S b n shcrBA := by
    unfold shcrNk0S
    exact le_trans (by decide : 1 ≤ 8589934592)
      (le_trans (Nat.le_add_left _ _)
        (le_trans (Nat.le_add_right _ _)
          (le_trans (Nat.le_add_right _ _)
            (le_trans (Nat.le_add_right _ _)
              (le_trans (Nat.le_add_right _ _)
                (le_trans (Nat.le_add_right _ _)
                  (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))))))
  have hc0_le : 1024 * c0 ≤ c0 * shcrδ := by
    rw [Nat.mul_comm 1024 c0]
    exact Nat.mul_le_mul_left c0 (by unfold shcrδ; decide)
  have hc1_le : 1024 * (c1 + 1) ≤ 2048 * (c1 + 1) :=
    Nat.mul_le_mul_right _ (by decide)
  have hlin : 1 + 1024 * (c0 + (c1 + 1)) ≤ shcrNkAt S b n shcrBA c0 (c1 + 1) := by
    unfold shcrNkAt
    calc 1 + 1024 * (c0 + (c1 + 1))
        = 1 + 1024 * c0 + 1024 * (c1 + 1) := by ring
      _ ≤ shcrNk0S S b n shcrBA + c0 * shcrδ + 2048 * (c1 + 1) :=
          Nat.add_le_add (Nat.add_le_add h1_le hc0_le) hc1_le
  exact ⟨le_trans (by omega) hlin, le_trans hj hlin⟩

theorem shcrLKey_blocks_le_shcrBkAt (n c0 : Nat) :
    (shcrLKey n + 31) / 32 ≤ shcrBkAt n shcrBA c0 := by
  have hl : (shcrLKey n + 31) / 32 ≤ n / 256 + 65536 := by
    unfold shcrLKey
    by_cases h : n / 8 ≤ 87411
    · rw [max_eq_right h]; omega
    · rw [max_eq_left (by omega)]; omega
  unfold shcrBkAt shcrBk0S
  exact le_trans hl (le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 65536) (Nat.le_add_right _ _))

end StateInvAndFits

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrFitsBase
