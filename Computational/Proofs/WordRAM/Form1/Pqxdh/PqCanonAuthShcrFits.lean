/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrFitsBase  -- proof-setup: allow-public-import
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

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrFits

open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrFitsBase (EnvSigOK isDomCanonTag NonCanonPTagArgLen ShcrFitsPauseInv ShcrFitsStInv SigAffOK allCanonTagsB compSigAffOut compSigAffOut_sound exprSigAff exprSigAff_sound qNonCanonAffB qNonCanonAffB_sound shcrδ auAuthPrimCapG_canon_le auAuthPrimCapG_le_shcrBA authPrim_ansSound authPrim_smpSound authQueryShort_of_encQ avlHStep_le_shcrNkAt compFitsW_canonAuthPrimReSamp_nonCanon compQFit_dispatchAuthQ compQFit_liftAuthPrim1 compQFit_of_allCanonTagsB envFitsW_cons exprFitsW_clampFixed_shcr1 exprFitsW_clampFixed_shcr2 pqBaseSampFn_sub renClamp1_get renClamp3_get sat_authQ_of_encQ sat_clamped_shcr1 sat_clamped_shcr2 sat_roArm10_keepBk sat_roArm9_keepBk sat_roBothAvl_of_inv sat_roQuery_of_encQ sat_roRootQuery_of_encQ shcrArmHyp_c0c1 shcrBA shcrBA_le_pow24 shcrBk0S shcrBkAt shcrBmS shcrBpS shcrKioS shcrKio_fitsW shcrLKey shcrLKey_blocks_le_shcrBkAt shcrNk0S shcrNkAt shcrNmS shcrNpS shcrPost_sok shcrPre_sok tySigAff tySigAff_of_sat_unif valFitsW_pair_of_enc_authNIO widenRoom_32Bm_succ wireEval_dispatchAuthQ_ro wireEval_dispatchAuthQ_roRoot)
open _root_.MainSecurity (BitCodec RAMWidthOK)
open _root_.ReductionDsl (Comp Env Expr PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup SetupFits32)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (pauseTy shcrStTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authSendQAtomicTy roBaseShadowArmC roBothAvlTy roRootBaseShadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (
  liftAuthPrim1 shcrAuth1KeyKindProgH shcrKindChDoneC shcrKindFinishC
  shcrKindHandlePostC shcrKindHandlePreC shcrKindInitC shcrKindResumeC shcrSendKC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_letE)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.NatRange (EnvSat Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqCap pqCap_mono pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif unif_mono)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK compFitsW_rename wireEval_rename)
open Computational.Proofs.WordRAM.Compile.ShcrBoundsAH (initSOKA)
open Computational.Proofs.WordRAM.Compile.ShcrPostSessAH (resumeArmSOKA)
open Computational.Proofs.WordRAM.Compile.ShcrAssemblyH (shcrStTyA)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Form1.KeyIndSigGdhHaltsClosed (pqOpHooks_pqCap_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange ansBridgeReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrAH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedE_eval
  clampFixedVal clampIn2 clampPhase1 clampPhase3 renClamp1 renClamp3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhDW (compQFit_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (RoBothAvlInv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthShcrDomShort (ShcrPausePtOk
  ShcrRoBothInv avlHStep shcrKindHandlePostC_ok shcrKindHandlePreC_ok shcrKindInitC_clamped_ok
  shcrKindResumeC_clamped_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf (widenRoom_of_ge64_le192)

/-! ## §1. `(c0, c1)`-Split `pqCap` Schedule & `AuthArmHyp` (Zero `n ≤ ramWireMax`) -/

section StateInvAndFits

private theorem shcr_sendTot_le (S : Setup) (b : QueryBudget) (n : Nat) :
    min b.q_total S.N_send_tot ≤ shcrNkAt S b n shcrBA 0 0 := by
  have : min b.q_total S.N_send_tot ≤ b.q_total := Nat.min_le_left _ _
  unfold shcrNkAt shcrNk0S; omega

private theorem shcr_lKey_bounds (n : Nat) :
    (32 + 4 * (auAuthPrimCapG authAnsCap (.inl .x25519) / 9) +
        auAuthPrimCapG authAnsCap (.inl .kemEncaps) / 9 ≤ shcrLKey n) ∧
    (32 + 4 * (auAuthPrimCapG authAnsCap (.inl .x25519) / 9) +
        auAuthPrimCapG authAnsCap (.inl .kemDecaps) / 9 ≤ shcrLKey n) ∧
    (32 ≤ shcrLKey n ∧ auAuthPrimCapG authAnsCap (.inl .x25519) / 9 ≤ shcrLKey n) ∧
    (32 + 4 * (auAuthPrimCapG authAnsCap (.inl .x25519) / 9) + 32 ≤ shcrLKey n) := by
  have h1 : auAuthPrimCapG authAnsCap (.inl .x25519) = 2 ^ 17 := rfl
  have h2 : auAuthPrimCapG authAnsCap (.inl .kemEncaps) = 2 ^ 18 := rfl
  have h3 : auAuthPrimCapG authAnsCap (.inl .kemDecaps) = 2 ^ 17 := rfl
  rw [h1, h2, h3]; unfold shcrLKey; refine ⟨by omega, by omega, ⟨by omega, by omega⟩, by omega⟩

private theorem canonAuShcr_fits_wrap {S : Setup} {b : QueryBudget} {w n : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (hR : QueriesIn (AuthPTagInRange tightWidths) c)
    (ρ : Env Γ)
    (hq : compQFit (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (NonCanonPTagArgLen tightWidths (32 * shcrBmS S b n shcrBA + 1)) c ρ)
    (hc : compFitsW w sEnc (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)) c ρ) :
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG authAnsCap))
      (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC (pqBaseSampFn w (by omega))
        (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPrimC tightWidths c)) ρ :=
  compFitsW_canonAuthPrimReSamp_nonCanon (pqBaseSampFn w (by omega))
    (pqBaseSampFn_sub w (by omega)) tightWidths (auAuthPrimCapG authAnsCap)
    (auAuthPrimCapG_canon_le authAnsCap)
    (widenRoom_32Bm_succ hw64 (by unfold shcrBmS shcrBk0S; omega)
      (shcrKio_fitsW (S := S) (b := b) (B_A := shcrBA) hw64 hw192 le_rfl hwOK))
    (fun _ => widenRoom_of_ge64_le192 hw64 hw192
      (le_trans (Nat.div_le_self _ 9) (le_trans (auAuthPrimCapG_le_shcrBA _) shcrBA_le_pow24)))
    c hR ρ hq hc

/-- **1. `init` state reachability (`ShcrFitsStInv` at `(0, 0)`)** on `canonAuShcrR2`. -/
theorem canonAuShcr_stInv_init {S : Setup} {b : QueryBudget} {w n : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hS : SetupFits32 S)
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n))
    (x : Bytes × Bytes)
    {v : Unit × shcrStTyA.denote}
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega)))
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG authAnsCap))
      (wireEval (canonAuShcrR2 S b w (by omega)).init (.cons x .nil))) :
    ShcrFitsStInv S b n shcrBA (shcrLKey n) 0 0 v.2 := by
  have hv_raw := CanonAuthLeafOK.gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w (by omega))
    (pqBaseSampFn_sub w (by omega)) tightWidths (auAuthPrimCapG authAnsCap)
    (auAuthPrimCapG_canon_le authAnsCap)
    (clampIn2 (shcrAuth1KeyKindProgH S b)).init
    (PqCanonClampIn.redQueriesIn2_clampIn2 (AuthPTagInRange tightWidths) (shcrAuth1KeyKindProgH S b) (shcrAH_inRange S b)).init (.cons x .nil) hv
  have hArm := shcrArmHyp_c0c1 hw64 hw192 hS le_rfl hwOK (Nat.zero_le _) (Nat.zero_le _)
  have hSok := initSOKA w pqCap shcrBA S b (shcrBpS n) (shcrNpS n)
    (shcrBkAt n shcrBA 0) (shcrNkAt S b n shcrBA 0 0) shcrδ
    (shcrBmS S b n shcrBA) (shcrNmS S b n shcrBA) (shcrKioS S b n shcrBA)
    sEnc (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
    hArm (shcr_sendTot_le S b n) pqOpHooks_pqCap_sound
  dsimp only [clampIn2, clampPhase1, PqCanonClampIn.needsClamp, ↓reduceIte,
    shcrAuth1KeyKindProgH, wireEval] at hv_raw
  obtain ⟨xc, hxc, hv_ren⟩ := mem_gsupp_bind hv_raw
  have hxc_eq : xc = clampFixedVal (.prod (PB 1568) (PB 3168)) x := by
    simpa [clampFixedE_eval, Expr.eval, Env.get] using mem_gsupp_pure hxc
  subst hxc_eq
  rw [wireEval_rename (shcrKindInitC S b) renClamp1
    (.cons (clampFixedVal (.prod (PB 1568) (PB 3168)) x) .nil)
    (.cons (clampFixedVal (.prod (PB 1568) (PB 3168)) x) (.cons x .nil))
    (renClamp1_get (.prod (PB 1568) (PB 3168)) _ x)] at hv_ren
  have hSat := (hSok (.cons _ .nil)
    (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc
      (sat_clamped_shcr1 n x) (show EnvSat sEnc .nil .nil from trivial))).2 v hv_ren
  have hDom := (shcrKindInitC_clamped_ok
    (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
    (n / 8) (n / 8) (n / 8) (shcrLKey n) S b
    (clampFixedE (.prod (PB 1568) (PB 3168)) (.var .zero)) renClamp1 x rfl).2 v hv_raw
  exact ⟨hSat.2, by simpa [avlHStep] using hDom⟩

/-- **2. `init` `compFitsW`** on `canonAuShcrR2` (zero `n ≤ ramWireMax`!). -/
theorem canonAuShcr_fitsInit {S : Setup} {b : QueryBudget} {w n : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hS : SetupFits32 S)
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n))
    (x : Bytes × Bytes) (hx : (BitCodec.encode x).length ≤ authNIO n) :
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG authAnsCap))
      (canonAuShcrR2 S b w (by omega)).init (.cons x .nil) := by
  have hKio := shcrKio_fitsW (S := S) (b := b) (B_A := shcrBA) hw64 hw192 le_rfl hwOK
  have hArm := shcrArmHyp_c0c1 hw64 hw192 hS (B_A := shcrBA) le_rfl hwOK (Nat.zero_le _) (Nat.zero_le _)
  refine canonAuShcr_fits_wrap hw64 hw192 hwOK (clampIn2 (shcrAuth1KeyKindProgH S b)).init
    (PqCanonClampIn.redQueriesIn2_clampIn2 (AuthPTagInRange tightWidths) (shcrAuth1KeyKindProgH S b) (shcrAH_inRange S b)).init
    (.cons x .nil) ?_ ?_
  · dsimp only [clampIn2, clampPhase1, PqCanonClampIn.needsClamp, ↓reduceIte, shcrAuth1KeyKindProgH, compQFit]
    refine ⟨trivial, fun xc hxc => ?_⟩
    cases mem_gsupp_pure hxc
    refine Eq.mpr (compQFit_rename _ _ (shcrKindInitC S b) renClamp1
      (.cons (clampFixedVal (.prod (PB 1568) (PB 3168)) x) .nil)
      (.cons (clampFixedVal (.prod (PB 1568) (PB 3168)) x) (.cons x .nil))
      (renClamp1_get (.prod (PB 1568) (PB 3168)) _ x)) ?_
    dsimp only [shcrKindInitC, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC]
    split_ifs <;> exact compQFit_of_allCanonTagsB _ _ _ rfl _
  · dsimp only [clampIn2, clampPhase1, PqCanonClampIn.needsClamp, ↓reduceIte, shcrAuth1KeyKindProgH]
    refine compFitsW_letE
      (envFitsW_cons (valFitsW_pair_of_enc_authNIO hw64 hKio x hx) (show EnvFitsW w sEnc .nil from trivial))
      (exprFitsW_clampFixed_shcr1 hw64 hKio x hx) fun _ => ?_
    rw [clampFixedE_eval]
    refine Eq.mpr (compFitsW_rename w sEnc _ (shcrKindInitC S b) renClamp1
      (.cons (clampFixedVal (.prod (PB 1568) (PB 3168)) x) .nil) _
      (renClamp1_get (.prod (PB 1568) (PB 3168)) _ x)) ?_
    exact (initSOKA w pqCap shcrBA S b (shcrBpS n) (shcrNpS n)
      (shcrBkAt n shcrBA 0) (shcrNkAt S b n shcrBA 0 0) shcrδ
      (shcrBmS S b n shcrBA) (shcrNmS S b n shcrBA) (shcrKioS S b n shcrBA)
      sEnc _ hArm (shcr_sendTot_le S b n) pqOpHooks_pqCap_sound _
      (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc
        (sat_clamped_shcr1 n x) (show EnvSat sEnc .nil .nil from trivial))).1

private theorem shcrPre_wireEval_ro (S : Setup) (F : AuthKindFuels)
    (s : shcrStTyA.denote) (sec : Bytes) :
    wireEval (shcrKindHandlePreC S F)
        (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil)) =
      wireEval (.bind
        (.bind (roBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0)
            (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))))
        (.ret (.inl .v0)))
        (.cons sec (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil))) := by
  dsimp only [shcrKindHandlePreC]
  exact wireEval_dispatchAuthQ_ro (qE := .var (.succ .zero))
    (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil)) rfl

private theorem shcrPre_wireEval_roRoot (S : Setup) (F : AuthKindFuels)
    (s : shcrStTyA.denote) (rk dh : Bytes) :
    wireEval (shcrKindHandlePreC S F)
        (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)) =
      wireEval (.bind
        (.bind (roRootBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0)
            (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))))
        (.ret (.inl .v0)))
        (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil))) := by
  dsimp only [shcrKindHandlePreC]
  exact wireEval_dispatchAuthQ_roRoot (qE := .var (.succ .zero))
    (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)) rfl

private theorem shcrPost_wireEval_ro (S : Setup) (F : AuthKindFuels)
    (s : shcrStTyA.denote) (sec : Bytes) :
    wireEval (shcrKindHandlePostC S F)
        (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil)) =
      wireEval (.bind (roBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0)
          (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))))
        (.cons sec (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil))) := by
  dsimp only [shcrKindHandlePostC]
  exact wireEval_dispatchAuthQ_ro (qE := .var (.succ .zero))
    (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil)) rfl

private theorem shcrPost_wireEval_roRoot (S : Setup) (F : AuthKindFuels)
    (s : shcrStTyA.denote) (rk dh : Bytes) :
    wireEval (shcrKindHandlePostC S F)
        (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)) =
      wireEval (.bind (roRootBaseShadowArmC aiAuthPrim F.K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0)
          (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0))))))
        (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil))) := by
  dsimp only [shcrKindHandlePostC]
  exact wireEval_dispatchAuthQ_roRoot (qE := .var (.succ .zero))
    (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)) rfl

private theorem shcrNkAt_step_c1 (S : Setup) (b : QueryBudget) (n c0 c1 : Nat) :
    shcrNkAt S b n shcrBA c0 c1 + 2048 ≤ shcrNkAt S b n shcrBA c0 (c1 + 1) ∧
    shcrNkAt S b n shcrBA c0 (c1 + 1) ≤ shcrNkAt S b n shcrBA c0 c1 + 2048 := by
  unfold shcrNkAt
  exact ⟨by omega, by omega⟩

private theorem shcr_stInv_ro_core {S : Setup} {b : QueryBudget} {w n c0 c1 : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hS : SetupFits32 S)
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n))
    (hc0 : c0 ≤ min b.q_on b.q_total + 1) (hc1 : c1 < b.q_total)
    {w0 : (authCodec S).R.denote × shcrStTyA.denote}
    (hDom0 : ShcrRoBothInv (shcrLKey n) (c0 + c1 + 1)
      (max 1 (avlHStep (AuthKindFuels.ofBudget S b).K_cap (c0 + c1)) +
        2 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) w0.2)
    (hKeep : Computational.Proofs.WordRAM.Compile.AuthArmPrelude.AuthArmHyp w pqCap shcrBA S b
        (shcrBpS n) (shcrNpS n) (shcrBkAt n shcrBA c0) (shcrNkAt S b n shcrBA c0 c1) shcrδ
        (shcrBmS S b n shcrBA) (shcrNmS S b n shcrBA) (shcrKioS S b n shcrBA) →
      Sat sEnc roBothAvlTy
        (Shp.unif pqCap (shcrBkAt n shcrBA c0) (shcrNkAt S b n shcrBA c0 c1 + 2048) roBothAvlTy) w0.2.2 →
      Sat sEnc shcrStTyA
        (Shp.unif pqCap (shcrBkAt n shcrBA c0) (shcrNkAt S b n shcrBA c0 c1 + 2048) shcrStTyA) w0.2) :
    ShcrFitsStInv S b n shcrBA (shcrLKey n) c0 (c1 + 1) w0.2 := by
  have hArm := shcrArmHyp_c0c1 hw64 hw192 hS (B_A := shcrBA) le_rfl hwOK hc0 (Nat.le_of_lt hc1)
  have hArmNext := shcrArmHyp_c0c1 hw64 hw192 hS (B_A := shcrBA) le_rfl hwOK hc0 hc1
  have ⟨hm_ub, hH_ub⟩ := avlHStep_le_shcrNkAt S b n c0 c1 hArm.hAvl512
  have ⟨hNk1, hNk2⟩ := shcrNkAt_step_c1 S b n c0 c1
  have hInv' : RoBothAvlInv (shcrLKey n) (c0 + (c1 + 1))
      (avlHStep (AuthKindFuels.ofBudget S b).K_cap (c0 + (c1 + 1))) w0.2.2 := by
    simpa [avlHStep, Nat.add_assoc] using hDom0.2
  have hAvl0 := sat_roBothAvl_of_inv hArmNext.hBkNk (by have := hArm.hBk0; omega)
    (shcrLKey_blocks_le_shcrBkAt n c0) hm_ub hH_ub hArmNext.hbNk hInv'
  have hSat0 := hKeep hArm (sat_mono sEnc roBothAvlTy _ _ w0.2.2
    (unif_mono pqCap pqCap_mono le_rfl hNk2 roBothAvlTy) hAvl0)
  exact ⟨sat_mono sEnc shcrStTyA _ _ w0.2 (unif_mono pqCap pqCap_mono le_rfl hNk1 shcrStTyA) hSat0,
    by simpa [avlHStep, Nat.add_assoc] using hDom0⟩

private theorem offline_authQ_cases {S : Setup} (t : AuthQuery S)
    (hk0 : ¬ (authGame S).kind t = 0) :
    (∃ sec, t = .roQuery sec) ∨ (∃ rk dh, t = .roRootQuery rk dh) := by
  cases t <;> first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, _, rfl⟩ | exact False.elim (hk0 rfl)

attribute [local irreducible] roBaseShadowArmC roRootBaseShadowArmC shcrKindHandlePreC in
/-- **3. `handlePre` `(c0, c1)` state & pause preservation** on `canonAuShcrR2`. -/
theorem canonAuShcr_stInv_pre {S : Setup} {b : QueryBudget} {w n c0 c1 : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hS : SetupFits32 S)
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n))
    (hc0 : c0 ≤ min b.q_on b.q_total + 1) (hc1 : c1 ≤ b.q_total)
    (s : shcrStTyA.denote) (t : AuthQuery S)
    (hc1_off : (authGame S).kind t ≠ 0 → c1 < b.q_total)
    (hs : ShcrFitsStInv S b n shcrBA (shcrLKey n) c0 c1 s)
    (ht : ((authGame S).encQ t).length ≤ n)
    {v : ((authCodec S).R.denote × shcrStTyA.denote) ⊕
      (Bytes × (embedTy pauseTy).denote × shcrStTyA.denote)}
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega)))
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG authAnsCap))
      (wireEval (canonAuShcrR2 S b w (by omega)).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    (∀ r s', v = .inl (r, s') →
      if (authGame S).kind t = 0 then ShcrFitsStInv S b n shcrBA (shcrLKey n) (c0 + 1) c1 s'
      else ShcrFitsStInv S b n shcrBA (shcrLKey n) c0 (c1 + 1) s') ∧
    (∀ pk' pv s', v = .inr (pk', pv, s') →
      (authGame S).kind t = 0 ∧
      ShcrFitsPauseInv S b n shcrBA (n / 8) (shcrLKey n) (c0 + 1) c1 pv s') := by
  have ⟨hLe, hLd, hLrt, _⟩ := shcr_lKey_bounds n
  have hv_raw := CanonAuthLeafOK.gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w (by omega))
    (pqBaseSampFn_sub w (by omega)) tightWidths (auAuthPrimCapG authAnsCap)
    (auAuthPrimCapG_canon_le authAnsCap)
    (clampIn2 (shcrAuth1KeyKindProgH S b)).handlePre
    (PqCanonClampIn.redQueriesIn2_clampIn2 (AuthPTagInRange tightWidths) (shcrAuth1KeyKindProgH S b) (shcrAH_inRange S b)).handlePre
    (.cons s (.cons ((authCodec S).qenc t) .nil)) hv
  have hDom := (shcrKindHandlePreC_ok (auAuthPrimCapG authAnsCap) (n / 8) (n / 8) (n / 8)
    (shcrLKey n) (c0 + c1) (avlHStep (AuthKindFuels.ofBudget S b).K_cap (c0 + c1))
    S (AuthKindFuels.ofBudget S b) hLe hLd hLrt s t hs.2 (authQueryShort_of_encQ t ht)).2 v hv_raw
  by_cases hk0 : (authGame S).kind t = 0
  · have hArm := shcrArmHyp_c0c1 hw64 hw192 hS (B_A := shcrBA) le_rfl hwOK hc0 hc1
    have hEnvSat := Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc hs.1
      (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc (sat_authQ_of_encQ hS t ht)
        (show EnvSat sEnc .nil .nil from trivial))
    have hSok := (shcrPre_sok auAuthPrimCapG_le_shcrBA hArm _ hEnvSat).2 v hv_raw
    have hBkLe : shcrBkAt n shcrBA c0 + shcrδ ≤ shcrBkAt n shcrBA (c0 + 1) := by unfold shcrBkAt; exact le_of_eq (by ring)
    have hNkLe : shcrNkAt S b n shcrBA c0 c1 + shcrδ ≤ shcrNkAt S b n shcrBA (c0 + 1) c1 := by unfold shcrNkAt; exact le_of_eq (by ring)
    refine ⟨fun r s' hv_eq => ?_, fun pk' pv s' hv_eq => ?_⟩
    · subst hv_eq; simp only [hk0, ↓reduceIte]
      exact ⟨sat_mono sEnc _ _ _ s' (unif_mono pqCap pqCap_mono hBkLe hNkLe _) hSok.2,
        by simpa [avlHStep, Nat.add_right_comm c0 1 c1] using hDom⟩
    · subst hv_eq
      exact ⟨hk0, sat_mono sEnc _ _ _ pv (unif_mono pqCap pqCap_mono hBkLe hNkLe _) hSok.2.1,
        sat_mono sEnc _ _ _ s' (unif_mono pqCap pqCap_mono hBkLe hNkLe _) hSok.2.2,
        hDom.1, hDom.2.mono le_rfl (by omega) (by simp only [avlHStep, Nat.add_right_comm c0 1 c1]; omega)⟩
  · rcases offline_authQ_cases t hk0 with ⟨sec, rfl⟩ | ⟨rk, dh, rfl⟩
    · change v ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (wireEval (shcrKindHandlePreC S (AuthKindFuels.ofBudget S b))
          (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil))) at hv_raw
      rw [shcrPre_wireEval_ro] at hv_raw
      obtain ⟨w0, hw0_mem, hv_ret⟩ := mem_gsupp_bind hv_raw
      have hv_eq : v = .inl w0 := mem_gsupp_pure hv_ret
      have hDom0 : ShcrRoBothInv (shcrLKey n) (c0 + c1 + 1)
          (max 1 (avlHStep (AuthKindFuels.ofBudget S b).K_cap (c0 + c1)) +
            2 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) w0.2 := by rw [hv_eq] at hDom; exact hDom
      have hInv := shcr_stInv_ro_core hw64 hw192 hS hwOK hc0 (hc1_off hk0) hDom0 fun hArm hAvl =>
        sat_roArm9_keepBk (Bp := shcrBpS n) (Np := shcrNpS n) (Bk := shcrBkAt n shcrBA c0)
          (Nk := shcrNkAt S b n shcrBA c0 c1) _ hArm.hBp (by have := hArm.hNp; omega)
          (by have := hArm.hBkNk; omega) (by have := hArm.hBk0; omega)
          hs.1 (sat_roQuery_of_encQ sec ht) (.cons _ .nil) hw0_mem hAvl
      exact ⟨fun r s' hve => by
          have hs' : w0.2 = s' := congrArg Prod.snd (Sum.inl.inj (hv_eq.symm.trans hve))
          rw [← hs']; exact hInv,
        fun _ _ _ hve => by rw [hv_eq] at hve; cases hve⟩
    · change v ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (wireEval (shcrKindHandlePreC S (AuthKindFuels.ofBudget S b))
          (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil))) at hv_raw
      rw [shcrPre_wireEval_roRoot] at hv_raw
      obtain ⟨w0, hw0_mem, hv_ret⟩ := mem_gsupp_bind hv_raw
      have hv_eq : v = .inl w0 := mem_gsupp_pure hv_ret
      have hDom0 : ShcrRoBothInv (shcrLKey n) (c0 + c1 + 1)
          (max 1 (avlHStep (AuthKindFuels.ofBudget S b).K_cap (c0 + c1)) +
            2 * avlHeightCap (AuthKindFuels.ofBudget S b).K_cap) w0.2 := by rw [hv_eq] at hDom; exact hDom
      have hInv := shcr_stInv_ro_core hw64 hw192 hS hwOK hc0 (hc1_off hk0) hDom0 fun hArm hAvl =>
        sat_roArm10_keepBk (Bp := shcrBpS n) (Np := shcrNpS n) (Bk := shcrBkAt n shcrBA c0)
          (Nk := shcrNkAt S b n shcrBA c0 c1) _ hArm.hBp (by have := hArm.hNp; omega)
          (by have := hArm.hBkNk; omega) (by have := hArm.hBk0; omega)
          hs.1 (sat_roRootQuery_of_encQ rk dh ht) (.cons _ .nil) hw0_mem hAvl
      exact ⟨fun r s' hve => by
          have hs' : w0.2 = s' := congrArg Prod.snd (Sum.inl.inj (hv_eq.symm.trans hve))
          rw [← hs']; exact hInv,
        fun _ _ _ hve => by rw [hv_eq] at hve; cases hve⟩

private def compOutFast {Γ : List (Ty pqAtomicSig)} (ctx : List PqCanonAuthShcrFitsBase.SigAff) :
    {a : Ty pqAtomicSig} → Comp pqAtomicOps pqAuthPrimIface Γ a → PqCanonAuthShcrFitsBase.SigAff
  | .bool, _ | .nat, _ | .unit, _ | .list _, _ | .tbl _, _ => .top
  | _, c => compSigAffOut ctx c

private theorem compOutFast_sound {Bm : Nat} (capG : AuthPTag → Nat)
    (hxBase : capG (.inl .x25519Base) / 9 ≤ Bm)
    {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ a) (ctx : List PqCanonAuthShcrFitsBase.SigAff)
    (ρ : Env Γ) (hρ : EnvSigOK Bm ctx ρ)
    {y : a.denote}
    (hy : y ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge capG) (wireEval c ρ)) :
    SigAffOK Bm (compOutFast ctx c) a y := by
  cases a with
  | bool | nat | unit | list _ | tbl _ => trivial
  | base _ | opt _ | prod _ _ | sum _ _ => exact compSigAffOut_sound capG hxBase c ctx ρ hρ y hy

private def compCheckLin : List PqCanonAuthShcrFitsBase.SigAff →
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthPrimIface Γ t → Bool
  | _, _, _, .ret _ | _, _, _, .sample _ _ => true
  | ctx, _, _, .query g e =>
      if isDomCanonTag tightWidths g then true else qNonCanonAffB g (exprSigAff ctx e)
  | ctx, _, _, .bind c₁ k =>
      compCheckLin ctx c₁ &&
        (if allCanonTagsB k then true else compCheckLin (compOutFast ctx c₁ :: ctx) k)
  | ctx, _, _, .ite _ c₁ d => compCheckLin ctx c₁ && compCheckLin ctx d
  | ctx, _, _, .caseOpt e n s =>
      let inner := match exprSigAff ctx e with | .opt u => u | _ => .top
      compCheckLin ctx n && compCheckLin (inner :: ctx) s
  | ctx, _, _, .caseSum _ l r =>
      compCheckLin (.top :: ctx) l && compCheckLin (.top :: ctx) r
  | _, _, _, .iter _ _ body | _, _, _, .findM _ _ body | _, _, _, .anyM _ _ body
  | _, _, _, .mapM _ _ body | _, _, _, .consumeFirstM _ _ body _ =>
      compCheckLin [.top] body
  | _, _, _, .foldM _ _ _ body => compCheckLin [.top, .top] body

private theorem envSigOK_singleton_top {Bm : Nat} {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    (x : a.denote) (ρ : Env Γ) :
    EnvSigOK Bm [.top] (.cons x ρ) :=
  EnvSigOK.cons (s := .top) trivial EnvSigOK.nilCtx

private theorem envSigOK_pair_top {Bm : Nat} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    EnvSigOK Bm [.top, .top] (.cons x (.cons y ρ)) :=
  EnvSigOK.cons (s := .top) trivial (EnvSigOK.cons (s := .top) trivial EnvSigOK.nilCtx)

private theorem compCheckLin_sound {Bm : Nat} (capG : AuthPTag → Nat)
    (hxBase : capG (.inl .x25519Base) / 9 ≤ Bm)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    ∀ (ctx : List PqCanonAuthShcrFitsBase.SigAff) (ρ : Env Γ),
      EnvSigOK Bm ctx ρ → compCheckLin ctx c = true →
      compQFit (nativeAnsAG pqAuthPrimAnsBridge capG)
        (NonCanonPTagArgLen tightWidths (32 * Bm + 1)) c ρ := by
  induction c with
  | ret _ | sample _ _ => intros; trivial
  | query g e =>
    intro ctx ρ hρ h
    unfold compCheckLin at h
    split_ifs at h with hcan
    · simp [compQFit, NonCanonPTagArgLen, hcan]
    · exact qNonCanonAffB_sound Bm g _ _ h (exprSigAff_sound e ctx ρ hρ)
  | bind c₁ k ihc ihk =>
    intro ctx ρ hρ h
    simp only [compCheckLin, Bool.and_eq_true] at h
    refine ⟨ihc ctx ρ hρ h.1, fun x hx => ?_⟩
    split_ifs at h with hk
    · exact compQFit_of_allCanonTagsB _ _ k hk (.cons x ρ)
    · exact ihk _ (.cons x ρ) (.cons (compOutFast_sound capG hxBase c₁ ctx ρ hρ hx) hρ) h.2
  | ite b c₁ d ihc ihd =>
    intro ctx ρ hρ h
    simp only [compCheckLin, Bool.and_eq_true] at h
    simp only [compQFit]
    split <;> [exact ihc ctx ρ hρ h.1; exact ihd ctx ρ hρ h.2]
  | caseOpt e n s ihn ihs =>
    intro ctx ρ hρ h
    simp only [compCheckLin, Bool.and_eq_true] at h
    have he := exprSigAff_sound e ctx ρ hρ
    simp only [compQFit]
    rcases hx : e.eval ρ with _ | x
    · exact ihn ctx ρ hρ h.1
    · have hInner : SigAffOK Bm (match exprSigAff ctx e with | .opt u => u | _ => .top) _ x := by
        rw [hx] at he
        cases hse : exprSigAff ctx e with
        | opt u => rw [hse] at he; exact he
        | _ => trivial
      exact ihs _ (.cons x ρ) (.cons hInner hρ) h.2
  | caseSum e l r ihl ihr =>
    intro ctx ρ hρ h
    simp only [compCheckLin, Bool.and_eq_true] at h
    simp only [compQFit]
    rcases e.eval ρ with x | y
    · exact ihl _ (.cons x ρ) (EnvSigOK.cons (s := .top) trivial hρ) h.1
    · exact ihr _ (.cons y ρ) (EnvSigOK.cons (s := .top) trivial hρ) h.2
  | iter _ _ body ih =>
    intro ctx ρ _ h _ _ a _
    exact ih [.top] (.cons a ρ) (envSigOK_singleton_top a ρ) h
  | findM _ _ body ih | anyM _ _ body ih | mapM _ _ body ih | consumeFirstM _ _ body _ ih =>
    intro ctx ρ _ h x _
    exact ih [.top] (.cons x ρ) (envSigOK_singleton_top x ρ) h
  | foldM _ _ _ body ih =>
    intro ctx ρ _ h _ _ x _ acc _
    exact ih [.top, .top] (.cons x (.cons acc ρ)) (envSigOK_pair_top x acc ρ) h

private theorem cqf_bind {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ a}
    {k : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b} {ρ : Env Γ}
    (hc : compQFit A Q c ρ)
    (hk : ∀ x ∈ gsupp pqAuthPrimIface A (wireEval c ρ), compQFit A Q k (.cons x ρ)) :
    compQFit A Q (.bind c k) ρ := ⟨hc, hk⟩

private theorem cqf_ret {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {ρ : Env Γ} :
    compQFit A Q (.ret e) ρ := trivial

private theorem cqf_caseOpt {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt a)}
    {n : Comp pqAtomicOps pqAuthPrimIface Γ b}
    {sm : Comp pqAtomicOps pqAuthPrimIface (a :: Γ) b} {ρ : Env Γ}
    (hn : compQFit A Q n ρ)
    (hs : ∀ x, compQFit A Q sm (.cons x ρ)) :
    compQFit A Q (.caseOpt e n sm) ρ := by
  simp only [compQFit]
  rcases e.eval ρ with _ | x
  · exact hn
  · exact hs x

private theorem cqf_sample32 {A : AnsPred pqAuthPrimIface} {N : Nat}
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ)} :
    compQFit A (NonCanonPTagArgLen tightWidths N)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim
        (_root_.ReductionDsl.Comp.sampleBytes32 (Γ := Γ))) ρ :=
  compQFit_of_allCanonTagsB _ _ _ rfl ρ

private theorem cqf_ite {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ .bool}
    {t f : Comp pqAtomicOps pqAuthPrimIface Γ b} {ρ : Env Γ}
    (ht : compQFit A Q t ρ) (hf : compQFit A Q f ρ) :
    compQFit A Q (.ite e t f) ρ := by
  simp only [compQFit]; split <;> [exact ht; exact hf]

private theorem cqf_caseOpt_head {A : AnsPred pqAuthPrimIface}
    {Q : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop}
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {n : Comp pqAtomicOps pqAuthPrimIface (.opt a :: Γ) b}
    {sm : Comp pqAtomicOps pqAuthPrimIface (a :: .opt a :: Γ) b}
    {val : (Ty.opt a).denote} {ρ : Env Γ}
    (hn : compQFit A Q n (.cons none ρ))
    (hs : ∀ x, val = some x → compQFit A Q sm (.cons x (.cons (some x) ρ))) :
    compQFit A Q (.caseOpt (.var .zero) n sm) (.cons val ρ) := by
  simp only [compQFit, Expr.eval, Env.get]
  rcases val with _ | x
  · exact hn
  · exact hs x rfl

private theorem mem_gsupp_pure_eq {A : AnsPred pqAuthPrimIface}
    {a : Ty pqAtomicSig} {x y : a.denote}
    (h : x ∈ gsupp pqAuthPrimIface A (pure y)) : x = y :=
  mem_gsupp_pure h

private theorem mem_gsupp_ite {A : AnsPred pqAuthPrimIface}
    {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    {b : Expr pqAtomicOps Γ .bool}
    {c d : Comp pqAtomicOps pqAuthPrimIface Γ a} {ρ : Env Γ} {v : a.denote}
    (hv : v ∈ gsupp pqAuthPrimIface A (wireEval (.ite b c d) ρ)) :
    (v ∈ gsupp pqAuthPrimIface A (wireEval c ρ)) ∨
    (v ∈ gsupp pqAuthPrimIface A (wireEval d ρ)) := by
  dsimp only [wireEval] at hv
  split at hv
  · exact Or.inl hv
  · exact Or.inr hv

private theorem mem_gsupp_caseOpt {A : AnsPred pqAuthPrimIface}
    {Γ : List (Ty pqAtomicSig)} {t a : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt t)}
    {n : Comp pqAtomicOps pqAuthPrimIface Γ a}
    {s : Comp pqAtomicOps pqAuthPrimIface (t :: Γ) a}
    {ρ : Env Γ} {v : a.denote}
    (hv : v ∈ gsupp pqAuthPrimIface A (wireEval (.caseOpt e n s) ρ)) :
    (v ∈ gsupp pqAuthPrimIface A (wireEval n ρ)) ∨
    (∃ u, v ∈ gsupp pqAuthPrimIface A (wireEval s (.cons u ρ))) := by
  dsimp only [wireEval] at hv
  cases h : e.eval ρ <;> rw [h] at hv
  · exact Or.inl hv
  · exact Or.inr ⟨_, hv⟩

private theorem compQFit_preCheckHC {A : AnsPred pqAuthPrimIface} {N : Nat}
    (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (stV : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy)
    (xV : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ]
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Δ)) :
    compQFit A (NonCanonPTagArgLen tightWidths N)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckHC S K opk stV xV)) ρ :=
  compQFit_of_allCanonTagsB _ _ _ (by cases opk <;> rfl) ρ

local macro "peel_preCheck_bu" hd:ident : tactic => `(tactic| (
  obtain ⟨bu, hbu, $hd:ident⟩ := mem_gsupp_bind $hd:ident
  have hbuEq := mem_gsupp_pure_eq hbu
  obtain ⟨_, _, $hd:ident⟩ := mem_gsupp_bind $hd:ident
  obtain ⟨_, _, $hd:ident⟩ := mem_gsupp_bind $hd:ident
  obtain ⟨_, _, $hd:ident⟩ := mem_gsupp_bind $hd:ident
  rcases mem_gsupp_ite $hd:ident with h0 | $hd:ident; · cases mem_gsupp_pure_eq h0
  rcases mem_gsupp_ite $hd:ident with h0 | $hd:ident; · cases mem_gsupp_pure_eq h0
  rcases mem_gsupp_caseOpt $hd:ident with h0 | ⟨_, $hd:ident⟩; · cases mem_gsupp_pure_eq h0
  obtain ⟨_, _, $hd:ident⟩ := mem_gsupp_bind $hd:ident
  obtain ⟨_, _, $hd:ident⟩ := mem_gsupp_bind $hd:ident
  rcases mem_gsupp_ite $hd:ident with h0 | $hd:ident; · cases mem_gsupp_pure_eq h0
  obtain ⟨_, _, $hd:ident⟩ := mem_gsupp_bind $hd:ident
  rcases mem_gsupp_ite $hd:ident with h0 | $hd:ident; · cases mem_gsupp_pure_eq h0
  exact (congrArg (fun z => z.2.1) (Option.some.inj (mem_gsupp_pure_eq $hd:ident))).trans hbuEq))

private theorem mem_gsupp_preCheckHC_bu {A : AnsPred pqAuthPrimIface}
    (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (stV : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy)
    (xV : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ]
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Δ))
    {d : (embedTy pauseTy).denote}
    (hd : some d ∈ gsupp pqAuthPrimIface A
      (wireEval (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckHC S K opk stV xV)) ρ)) :
    d.2.1 = ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v xV)).eval ρ).2.2.1 := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    _root_.ReductionDsl.Comp.letC, _root_.ReductionDsl.Comp.iteC, _root_.ReductionDsl.Comp.caseOptC,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapComp] at hd
  peel_preCheck_bu hd

private theorem compQFit_sigVerify33 {Bm : Nat} {A : AnsPred pqAuthPrimIface}
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (pqAuthPrimIface.dom (.inl (.sigVerify 33))))
    (ρ : Env Γ) (h : (e.eval ρ).2.1.length ≤ 32 * Bm + 1) :
    compQFit A (NonCanonPTagArgLen tightWidths (32 * Bm + 1))
      (Comp.query (I := pqAuthPrimIface) (.inl (.sigVerify 33)) e) ρ := by
  show NonCanonPTagArgLen tightWidths (32 * Bm + 1) (.inl (.sigVerify 33)) (e.eval ρ)
  dsimp only [NonCanonPTagArgLen, isDomCanonTag, tightWidths]; exact h

private theorem compQFit_checkSigsHC_top {Bm : Nat} {A : AnsPred pqAuthPrimIface}
    (S : Setup) (K : ℕ) {Γ₁ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (stV : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁
      (_root_.SignalPqxdh.Security.ReductionDsl.preKeyBundleTy :: Δ)]
    (bu : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.preKeyBundleTy).denote)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Δ))
    (hspk : bu.2.2.1.length ≤ 32 * Bm) :
    compQFit A (NonCanonPTagArgLen tightWidths (32 * Bm + 1))
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim
        (Γ := _root_.SignalPqxdh.Security.ReductionDsl.preKeyBundleTy :: Δ)
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.checkSigsHC S K stV
          (.zero : Var (_root_.SignalPqxdh.Security.ReductionDsl.preKeyBundleTy :: Δ)
            _root_.SignalPqxdh.Security.ReductionDsl.preKeyBundleTy)))
      (.cons bu ρ) := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.checkSigsHC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV, _root_.ReductionDsl.Comp.queryPrim,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapComp, Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim]
  refine cqf_bind (compQFit_of_allCanonTagsB _ _ _ rfl _) fun _ _ =>
    cqf_bind (compQFit_sigVerify33 _ _ (by change ((0x05 : UInt8) :: bu.2.2.1).length ≤ 32 * Bm + 1; simp only [List.length_cons]; omega))
      fun _ _ => compQFit_of_allCanonTagsB _ _ _ rfl _

private theorem compQFit_checkSigsC_top {Bm : Nat} {A : AnsPred pqAuthPrimIface}
    (S : Setup) (K : ℕ) {Γ₁ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (stV : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁
      (_root_.SignalPqxdh.Security.ReductionDsl.preKeyBundleTy :: Δ)]
    (bu : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.preKeyBundleTy).denote)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Δ))
    (hspk : bu.2.2.1.length ≤ 32 * Bm) :
    compQFit A (NonCanonPTagArgLen tightWidths (32 * Bm + 1))
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim
        (Γ := _root_.SignalPqxdh.Security.ReductionDsl.preKeyBundleTy :: Δ)
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.checkSigsC S K stV
          (.zero : Var (_root_.SignalPqxdh.Security.ReductionDsl.preKeyBundleTy :: Δ)
            _root_.SignalPqxdh.Security.ReductionDsl.preKeyBundleTy)))
      (.cons bu ρ) := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.checkSigsC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV, _root_.ReductionDsl.Comp.queryPrim,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapComp, Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim]
  refine cqf_bind (compQFit_of_allCanonTagsB _ _ _ rfl _) fun _ _ =>
    cqf_bind (compQFit_sigVerify33 _ _ (by change ((0x05 : UInt8) :: bu.2.2.1).length ≤ 32 * Bm + 1; simp only [List.length_cons]; omega))
      fun _ _ => compQFit_of_allCanonTagsB _ _ _ rfl _

private theorem compQFit_preCheckC {A : AnsPred pqAuthPrimIface} {N : Nat}
    (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (stV : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy)
    (xV : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ]
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Δ)) :
    compQFit A (NonCanonPTagArgLen tightWidths N)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckC S K opk stV xV)) ρ :=
  compQFit_of_allCanonTagsB _ _ _ (by cases opk <;> rfl) ρ

private theorem mem_gsupp_preCheckC_bu {A : AnsPred pqAuthPrimIface}
    (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (stV : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy)
    (xV : Var Γ₂ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ]
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Δ))
    {d : (embedTy pauseTy).denote}
    (hd : some d ∈ gsupp pqAuthPrimIface A
      (wireEval (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckC S K opk stV xV)) ρ)) :
    d.2.1 = ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr
      (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v xV)).eval ρ).2.2.1 := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    _root_.ReductionDsl.Comp.letC, _root_.ReductionDsl.Comp.iteC, _root_.ReductionDsl.Comp.caseOptC,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapComp] at hd
  peel_preCheck_bu hd

attribute [local irreducible] compQFit
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.checkSigsC in
private theorem compQFit_tryPauseC_lift {Bm : Nat} {A : AnsPred pqAuthPrimIface}
    (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ
      (embedTy (.prod shcrStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)))
    (ρ : Env Γ)
    (hSend : SigAffOK Bm (tySigAff authSendQAtomicTy) authSendQAtomicTy (e.eval ρ).2) :
    compQFit A (NonCanonPTagArgLen tightWidths (32 * Bm + 1))
      (liftAuthPrim1
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV
           (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.tryPauseC S K_on opk s x) fun p =>
         .ret (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.eCaseOpt
           (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v p) .noneE fun d =>
           .someE (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkB
             (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.pdBu
               (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v d)))
             (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v d)))) e) ρ := by
  have hspk : (e.eval ρ).2.2.2.1.2.2.1.length ≤ 32 * Bm := by
    have h1 : (e.eval ρ).2.2.2.1.2.2.1.length ≤ 32 * Bm + 0 := hSend.2.2.1.2.2.1
    omega
  refine compQFit_liftAuthPrim1 _ _ _ _ _ ?_
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.tryPauseC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    _root_.ReductionDsl.Comp.letC,
    _root_.ReductionDsl.Comp.iteC,
    _root_.ReductionDsl.Comp.caseOptC,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapComp]
  refine cqf_bind cqf_ret fun s _ => ?_
  refine cqf_bind cqf_ret fun x hx => ?_
  have hxEq : x = (e.eval ρ).2 := mem_gsupp_pure_eq hx
  refine cqf_bind ?_ fun p _ => cqf_ret
  refine cqf_ite cqf_ret ?_
  refine cqf_bind cqf_ret fun st _ => ?_
  refine cqf_bind (compQFit_preCheckC S K_on opk _ _ _) fun pc hpc => ?_
  refine cqf_caseOpt_head cqf_ret fun d hd => ?_
  subst hd
  have hbuEq := mem_gsupp_preCheckC_bu S K_on opk _ _ _ hpc
  refine cqf_bind cqf_ret fun bu hbu => ?_
  have hbuVal : bu = d.2.1 := mem_gsupp_pure_eq hbu
  refine cqf_bind (compQFit_checkSigsC_top S K_on _ bu _ ?_) fun ok _ => cqf_ret
  rw [hbuVal, hbuEq]
  change x.2.2.1.2.2.1.length ≤ 32 * Bm
  rw [hxEq]; exact hspk

private theorem compQFit_shcrFinishSendKC {A : AnsPred pqAuthPrimIface} {N : Nat}
    (K_on K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (st : Var Γ₁ _root_.SignalPqxdh.Security.ReductionDsl.authStateTy)
    (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (sc : Var Γ₄ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 1568)))
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₃ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₄ Δ]
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Δ)) :
    compQFit A (NonCanonPTagArgLen tightWidths N)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.shcrFinishSendKC
          K_on K_ro st d ks sc)) ρ :=
  compQFit_of_allCanonTagsB _ _ _ rfl ρ

private theorem compQFit_shcrFinC {A : AnsPred pqAuthPrimIface} {N : Nat}
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (s : Var Γ₁ shcrStTy)
    (sid : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ _root_.SignalPqxdh.LegacyCosted.sidT)
    (pqPk : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Δ (_root_.SignalPqxdh.LegacyCosted.B 1568))
    (sc : Var Γ₂ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 1568)))
    (out : Var Γ₃ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.FinTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₃ Δ]
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Δ)) :
    compQFit A (NonCanonPTagArgLen tightWidths N)
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlAuthPrim
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrFinC s sid pqPk sc out)) ρ :=
  compQFit_of_allCanonTagsB _ _ _ rfl ρ

attribute [local irreducible] compQFit
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.preCheckHC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.checkSigsHC
  Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.shcrFinishSendKC
  _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrFinC in
private theorem compQFit_shcrSendKC_lift {Bm : Nat} {A : AnsPred pqAuthPrimIface}
    (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ
      (embedTy (.prod shcrStTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sendQTy)))
    (ρ : Env Γ)
    (hSend : SigAffOK Bm (tySigAff authSendQAtomicTy) authSendQAtomicTy (e.eval ρ).2) :
    compQFit A (NonCanonPTagArgLen tightWidths (32 * Bm + 1))
      (liftAuthPrim1
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
         shcrSendKC S K_on K_ro opk s x) e) ρ := by
  have hspk : (e.eval ρ).2.2.2.1.2.2.1.length ≤ 32 * Bm := by
    have h1 : (e.eval ρ).2.2.2.1.2.2.1.length ≤ 32 * Bm + 0 := hSend.2.2.1.2.2.1
    omega
  refine compQFit_liftAuthPrim1 _ _ _ _ _ ?_
  dsimp only [shcrSendKC,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHsH.shcrSendKC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseOptV,
    _root_.ReductionDsl.Comp.letC,
    _root_.ReductionDsl.Comp.iteC,
    _root_.ReductionDsl.Comp.caseOptC,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapComp]
  refine cqf_bind cqf_ret fun s _ => ?_
  refine cqf_bind cqf_ret fun x hx => ?_
  have hxEq : x = (e.eval ρ).2 := mem_gsupp_pure_eq hx
  refine cqf_ite cqf_ret ?_
  refine cqf_bind cqf_ret fun st _ => ?_
  refine cqf_bind (compQFit_preCheckHC S K_on opk _ _ _) fun pc hpc => ?_
  refine cqf_caseOpt_head cqf_ret fun d hd => ?_
  subst hd
  have hbuEq := mem_gsupp_preCheckHC_bu S K_on opk _ _ _ hpc
  refine cqf_bind cqf_sample32 fun ekSk _ => ?_
  refine cqf_bind cqf_sample32 fun coins _ => ?_
  refine cqf_bind cqf_sample32 fun ephSk _ => ?_
  refine cqf_bind cqf_sample32 fun spqrCoins _ => ?_
  refine cqf_bind cqf_ret fun bu hbu => ?_
  have hbuVal : bu = d.2.1 := mem_gsupp_pure_eq hbu
  refine cqf_bind (compQFit_checkSigsHC_top S K_on _ bu _ ?_) fun ok _ => ?_
  · rw [hbuVal, hbuEq]
    change x.2.2.1.2.2.1.length ≤ 32 * Bm
    rw [hxEq]; exact hspk
  · refine cqf_ite cqf_ret ?_
    refine cqf_bind (by unfold compQFit; trivial) fun enc _ => ?_
    refine cqf_caseOpt_head cqf_ret fun sc _ => ?_
    refine cqf_bind cqf_ret fun ks _ => ?_
    refine cqf_bind (compQFit_shcrFinishSendKC K_on K_ro _ _ _ _ _) fun out _ =>
      compQFit_shcrFinC _ _ _ _ _ _

private theorem sat_send_arm5 {S : Setup} {Bp Np : Nat} {q : (authCodec S).Q.denote}
    {p : authSendQAtomicTy.denote}
    (hq : Sat sEnc (authCodec S).Q (Shp.unif pqCap Bp Np (authCodec S).Q) q)
    (hp : q = .inr (.inr (.inr (.inr (.inl p))))) :
    Sat sEnc authSendQAtomicTy (Shp.unif pqCap Bp Np authSendQAtomicTy) p := by
  subst hp; exact hq

private theorem sat_send_arm6 {S : Setup} {Bp Np : Nat} {q : (authCodec S).Q.denote}
    {p : authSendQAtomicTy.denote}
    (hq : Sat sEnc (authCodec S).Q (Shp.unif pqCap Bp Np (authCodec S).Q) q)
    (hp : q = .inr (.inr (.inr (.inr (.inr (.inl p)))))) :
    Sat sEnc authSendQAtomicTy (Shp.unif pqCap Bp Np authSendQAtomicTy) p := by
  subst hp; exact hq

attribute [local irreducible] compQFit in
private theorem shcrPre_compQFit {S : Setup} {b : QueryBudget} {n : Nat}
    (s : shcrStTyA.denote) (t : AuthQuery S)
    (hqSat : Sat sEnc (authCodec S).Q (Shp.unif pqCap (shcrBpS n) (shcrNpS n) (authCodec S).Q)
      ((authCodec S).qenc t))
    (hBpBm : shcrBpS n ≤ shcrBmS S b n shcrBA)
    (hxBase : auAuthPrimCapG authAnsCap (.inl .x25519Base) / 9 ≤ shcrBmS S b n shcrBA) :
    compQFit (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (NonCanonPTagArgLen tightWidths (32 * shcrBmS S b n shcrBA + 1)) (shcrKindHandlePreC S (AuthKindFuels.ofBudget S b))
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  dsimp only [shcrKindHandlePreC]
  refine compQFit_dispatchAuthQ _ _ (.cons s (.cons ((authCodec S).qenc t) .nil))
    (fun _ _ => compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl)
    (fun _ _ => compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl)
    (fun _ _ => cqf_bind (cqf_bind (compQFit_liftAuthPrim1 _ _ _ _ _
      (compCheckLin_sound _ hxBase _ [.top] _ (envSigOK_singleton_top _ .nil) rfl))
      (fun _ _ => cqf_ret)) (fun _ _ => cqf_ret))
    (fun _ _ => compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl)
    (fun p hp =>
      have hSendAff := tySigAff_of_sat_unif hBpBm authSendQAtomicTy p (sat_send_arm5 hqSat hp)
      cqf_bind (compQFit_tryPauseC_lift S _ true _ _ hSendAff) (fun _ _ => cqf_caseOpt
        (cqf_bind (cqf_bind (compQFit_shcrSendKC_lift S _ _ true _ _ hSendAff)
          (fun _ _ => compQFit_of_allCanonTagsB _ _ _ rfl _)) (fun _ _ => cqf_ret)) (fun _ => cqf_ret)))
    (fun p hp =>
      have hSendAff := tySigAff_of_sat_unif hBpBm authSendQAtomicTy p (sat_send_arm6 hqSat hp)
      cqf_bind (compQFit_tryPauseC_lift S _ false _ _ hSendAff) (fun _ _ => cqf_caseOpt
        (cqf_bind (cqf_bind (compQFit_shcrSendKC_lift S _ _ false _ _ hSendAff)
          (fun _ _ => compQFit_of_allCanonTagsB _ _ _ rfl _)) (fun _ _ => cqf_ret)) (fun _ => cqf_ret)))
    (fun _ _ => cqf_bind (cqf_bind (compQFit_liftAuthPrim1 _ _ _ _ _
        (compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl))
        (fun _ _ => compQFit_of_allCanonTagsB _ _ _ rfl _)) (fun _ _ => cqf_ret))
    (fun _ _ => cqf_bind (cqf_bind (compQFit_liftAuthPrim1 _ _ _ _ _
        (compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl))
        (fun _ _ => compQFit_of_allCanonTagsB _ _ _ rfl _)) (fun _ _ => cqf_ret))
    (fun _ _ => compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl)
    (fun _ _ => compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl)
    (fun _ _ => cqf_ret)
    (fun _ _ => compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl)

/-- **4. `handlePre` `compFitsW`** on `canonAuShcrR2` (zero `n ≤ ramWireMax`!). -/
theorem canonAuShcr_fitsPre {S : Setup} {b : QueryBudget} {w n c0 c1 : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hS : SetupFits32 S)
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n))
    (hc0 : c0 ≤ min b.q_on b.q_total + 1) (hc1 : c1 ≤ b.q_total)
    (s : shcrStTyA.denote) (t : AuthQuery S)
    (hs : ShcrFitsStInv S b n shcrBA (shcrLKey n) c0 c1 s)
    (ht : ((authGame S).encQ t).length ≤ n) :
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG authAnsCap))
      (canonAuShcrR2 S b w (by omega)).handlePre
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  have hArm := shcrArmHyp_c0c1 hw64 hw192 hS (B_A := shcrBA) le_rfl hwOK hc0 hc1
  have hqSat := sat_authQ_of_encQ hS t ht
  have hxBase : auAuthPrimCapG authAnsCap (.inl .x25519Base) / 9 ≤ shcrBmS S b n shcrBA := by
    have hc : auAuthPrimCapG authAnsCap (.inl .x25519Base) = 2 ^ 17 := rfl
    rw [hc]; unfold shcrBmS shcrBk0S; omega
  refine canonAuShcr_fits_wrap hw64 hw192 hwOK
    (shcrAuth1KeyKindProgH S b).handlePre (shcrAH_inRange S b).handlePre
    (.cons s (.cons ((authCodec S).qenc t) .nil))
    (shcrPre_compQFit s t hqSat (le_trans hArm.hBp (by have := hArm.hBk; omega)) hxBase)
    (shcrPre_sok auAuthPrimCapG_le_shcrBA hArm _
      (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc hs.1
        (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc hqSat
          (show EnvSat sEnc .nil .nil from trivial)))).1

/-- **5. `chDone` `compFitsW`** on `canonAuShcrR2`. -/
theorem canonAuShcr_fitsCD {S : Setup} {b : QueryBudget} {w n c0 c1 : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hS : SetupFits32 S)
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n))
    (hc0 : c0 ≤ min b.q_on b.q_total + 1) (hc1 : c1 ≤ b.q_total)
    (s : shcrStTyA.denote) (c : Bool)
    (hs : ShcrFitsStInv S b n shcrBA (shcrLKey n) c0 c1 s) :
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG authAnsCap))
      (canonAuShcrR2 S b w (by omega)).chDone (.cons s (.cons c .nil)) := by
  have hArm := shcrArmHyp_c0c1 hw64 hw192 hS (B_A := shcrBA) le_rfl hwOK hc0 hc1
  refine canonAuShcr_fits_wrap hw64 hw192 hwOK
    (shcrAuth1KeyKindProgH S b).chDone (shcrAH_inRange S b).chDone
    (.cons s (.cons c .nil)) (compQFit_of_allCanonTagsB _ _ _ rfl _) ?_
  have hSok : SOK w sEnc (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (.cons (Shp.unif pqCap (shcrBkAt n shcrBA c0) (shcrNkAt S b n shcrBA c0 c1) shcrStTyA)
        (.cons (Shp.unif pqCap (shcrBpS n) (shcrNpS n) .bool) .nil))
      (shcrKindChDoneC S (AuthKindFuels.ofBudget S b))
      (Shp.unif pqCap (shcrBkAt n shcrBA c0) (shcrNkAt S b n shcrBA c0 c1) (PB 1568)) :=
    Computational.Proofs.WordRAM.Compile.ShcrSyncAH.sok_dropShadow1
      (pqOpHooks pqCap) pqOpHooks_pqCap_sound
      (Computational.Proofs.WordRAM.Compile.NatRangeUnif.caps_of_le w _ _ _
        (unif_mono pqCap pqCap_mono (by have := hArm.hBk; omega) (by have := hArm.hNk; omega) _)
        (hArm.hCM _ (by decide)))
      (Computational.Proofs.WordRAM.Compile.ShcrBoundsAH.chDoneLegSOKA w pqCap S b
        (shcrBkAt n shcrBA c0) (shcrNkAt S b n shcrBA c0 c1) sEnc _ pqOpHooks_pqCap_sound ())
  exact (hSok (.cons s (.cons c .nil))
    (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc hs.1
      (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc
        (show Sat sEnc .bool (Shp.unif pqCap (shcrBpS n) (shcrNpS n) .bool) c from trivial)
        (show EnvSat sEnc .nil .nil from trivial)))).1

attribute [local irreducible] shcrKindResumeC in
/-- **6. `resume` `(c0 + 1, c1)` state preservation** on `canonAuShcrR2`. -/
theorem canonAuShcr_stInv_resume {S : Setup} {b : QueryBudget} {w n c0 c1 : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hS : SetupFits32 S)
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n))
    (hc0 : c0 ≤ min b.q_on b.q_total) (hc1 : c1 ≤ b.q_total)
    (s : shcrStTyA.denote) (pv : (embedTy pauseTy).denote) (y : Bytes × Bytes)
    (hp : ShcrFitsPauseInv S b n shcrBA (n / 8) (shcrLKey n) c0 c1 pv s)
    {v : (authCodec S).R.denote × shcrStTyA.denote}
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega)))
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG authAnsCap))
      (wireEval (canonAuShcrR2 S b w (by omega)).resume (.cons s (.cons pv (.cons y .nil))))) :
    ShcrFitsStInv S b n shcrBA (shcrLKey n) (c0 + 1) c1 v.2 := by
  have hv_raw := CanonAuthLeafOK.gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w (by omega))
    (pqBaseSampFn_sub w (by omega)) tightWidths (auAuthPrimCapG authAnsCap)
    (auAuthPrimCapG_canon_le authAnsCap)
    (clampIn2 (shcrAuth1KeyKindProgH S b)).resume
    (PqCanonClampIn.redQueriesIn2_clampIn2 (AuthPTagInRange tightWidths) (shcrAuth1KeyKindProgH S b) (shcrAH_inRange S b)).resume
    (.cons s (.cons pv (.cons y .nil))) hv
  have hArm := shcrArmHyp_c0c1 hw64 hw192 hS (B_A := shcrBA) le_rfl hwOK (Nat.le_succ_of_le hc0) hc1
  have ⟨_, _, hLrt, hL32⟩ := shcr_lKey_bounds n
  have hDom := (shcrKindResumeC_clamped_ok (auAuthPrimCapG authAnsCap)
    (n / 8) (n / 8) (n / 8) (shcrLKey n) 32 (c0 + c1)
    (avlHStep (AuthKindFuels.ofBudget S b).K_cap (c0 + c1))
    S (AuthKindFuels.ofBudget S b) hL32 hLrt
    (clampFixedE (.prod (PB 32) (PB 1568)) (.var (.succ (.succ .zero))))
    renClamp3 s pv y hp.2.2.2 hp.2.2.1
    (by rw [clampFixedE_eval]; exact List.length_take_le 32 y.1) rfl rfl rfl).2 v hv_raw
  dsimp only [clampIn2, clampPhase3, PqCanonClampIn.needsClamp, ↓reduceIte,
    shcrAuth1KeyKindProgH, wireEval] at hv_raw
  obtain ⟨yc, hyc, hv_ren⟩ := mem_gsupp_bind hv_raw
  have hyc_eq : yc = clampFixedVal (.prod (PB 32) (PB 1568)) y := by
    simpa [clampFixedE_eval, Expr.eval, Env.get] using mem_gsupp_pure hyc
  subst hyc_eq
  rw [wireEval_rename (shcrKindResumeC S (AuthKindFuels.ofBudget S b)) renClamp3
    (.cons s (.cons pv (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil)))
    (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) (.cons s (.cons pv (.cons y .nil))))
    (renClamp3_get shcrStTyA (embedTy pauseTy) (.prod (PB 32) (PB 1568)) s pv _ y)] at hv_ren
  have hSok := resumeArmSOKA w pqCap shcrBA S b (shcrBpS n) (shcrNpS n)
    (shcrBkAt n shcrBA c0) (shcrNkAt S b n shcrBA c0 c1) shcrδ
    (shcrBmS S b n shcrBA) (shcrNmS S b n shcrBA) (shcrKioS S b n shcrBA)
    sEnc (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
    hArm 16384 le_rfl (by unfold shcrδ; decide) pqOpHooks_pqCap_sound
    (authPrim_smpSound shcrBA) (authPrim_ansSound _ auAuthPrimCapG_le_shcrBA)
  have hSat := (hSok _ (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc hp.2.1
    (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc hp.1
      (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc (sat_clamped_shcr2 n y)
        (show EnvSat sEnc .nil .nil from trivial))))).2 v hv_ren
  have hBkLe : shcrBkAt n shcrBA c0 + shcrδ ≤ shcrBkAt n shcrBA (c0 + 1) := by unfold shcrBkAt; exact le_of_eq (by ring)
  have hNkLe : shcrNkAt S b n shcrBA c0 c1 + shcrδ ≤ shcrNkAt S b n shcrBA (c0 + 1) c1 := by unfold shcrNkAt; exact le_of_eq (by ring)
  exact ⟨sat_mono sEnc _ _ _ v.2 (unif_mono pqCap pqCap_mono hBkLe hNkLe _) hSat.2,
    by simpa [avlHStep, Nat.add_right_comm c0 1 c1] using hDom⟩

/-- **7. `resume` `compFitsW`** on `canonAuShcrR2` (zero `n ≤ ramWireMax`!). -/
theorem canonAuShcr_fitsRes {S : Setup} {b : QueryBudget} {w n c0 c1 : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hS : SetupFits32 S)
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n))
    (hc0 : c0 ≤ min b.q_on b.q_total + 1) (hc1 : c1 ≤ b.q_total)
    (s : shcrStTyA.denote) (pv : (embedTy pauseTy).denote) (y : Bytes × Bytes)
    (hp : ShcrFitsPauseInv S b n shcrBA (n / 8) (shcrLKey n) c0 c1 pv s)
    (hy : (BitCodec.encode y).length ≤ authNIO n) :
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG authAnsCap))
      (canonAuShcrR2 S b w (by omega)).resume (.cons s (.cons pv (.cons y .nil))) := by
  have hKio := shcrKio_fitsW (S := S) (b := b) (B_A := shcrBA) hw64 hw192 le_rfl hwOK
  have hArm := shcrArmHyp_c0c1 hw64 hw192 hS (B_A := shcrBA) le_rfl hwOK hc0 hc1
  have hBkBm : shcrBkAt n shcrBA c0 ≤ shcrBmS S b n shcrBA := by have := hArm.hBk; omega
  have hNkNm : shcrNkAt S b n shcrBA c0 c1 ≤ shcrNmS S b n shcrBA := by have := hArm.hNk; omega
  refine canonAuShcr_fits_wrap hw64 hw192 hwOK
    (clampIn2 (shcrAuth1KeyKindProgH S b)).resume
    (PqCanonClampIn.redQueriesIn2_clampIn2 (AuthPTagInRange tightWidths) (shcrAuth1KeyKindProgH S b) (shcrAH_inRange S b)).resume
    (.cons s (.cons pv (.cons y .nil))) ?_ ?_
  · dsimp only [clampIn2, clampPhase3, PqCanonClampIn.needsClamp, ↓reduceIte, shcrAuth1KeyKindProgH, compQFit]
    refine ⟨trivial, fun yc hyc => ?_⟩
    cases mem_gsupp_pure hyc
    refine Eq.mpr (compQFit_rename _ _ (shcrKindResumeC S (AuthKindFuels.ofBudget S b)) renClamp3
      (.cons s (.cons pv (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil)))
      (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) (.cons s (.cons pv (.cons y .nil))))
      (renClamp3_get shcrStTyA (embedTy pauseTy) (.prod (PB 32) (PB 1568)) s pv _ y)) ?_
    have hxBase : auAuthPrimCapG authAnsCap (.inl .x25519Base) / 9 ≤ shcrBmS S b n shcrBA := by
      have hc : auAuthPrimCapG authAnsCap (.inl .x25519Base) = 2 ^ 17 := rfl
      rw [hc]; unfold shcrBmS shcrBk0S; omega
    exact ⟨compQFit_liftAuthPrim1 _ _ _ _ _ (compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl),
      fun _ _ => compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl⟩
  · dsimp only [clampIn2, clampPhase3, PqCanonClampIn.needsClamp, ↓reduceIte, shcrAuth1KeyKindProgH]
    have hCapSt := Computational.Proofs.WordRAM.Compile.NatRangeUnif.caps_of_le w shcrStTyA
      (Shp.unif pqCap (shcrBkAt n shcrBA c0) (shcrNkAt S b n shcrBA c0 c1) shcrStTyA) _
      (unif_mono pqCap pqCap_mono hBkBm hNkNm shcrStTyA) (hArm.hCM shcrStTyA (by decide))
    have hCapPv := Computational.Proofs.WordRAM.Compile.NatRangeUnif.caps_of_le w (embedTy pauseTy)
      (Shp.unif pqCap (shcrBkAt n shcrBA c0) (shcrNkAt S b n shcrBA c0 c1) (embedTy pauseTy)) _
      (unif_mono pqCap pqCap_mono hBkBm hNkNm (embedTy pauseTy)) (hArm.hCM (embedTy pauseTy) (by decide))
    refine compFitsW_letE
      (envFitsW_cons (Computational.Proofs.WordRAM.Compile.NatRange.valFitsW_of_sat w (enc := sEnc) shcrStTyA _ s hCapSt hp.2.1)
        (envFitsW_cons (Computational.Proofs.WordRAM.Compile.NatRange.valFitsW_of_sat w (enc := sEnc) (embedTy pauseTy) _ pv hCapPv hp.1)
          (envFitsW_cons (valFitsW_pair_of_enc_authNIO hw64 hKio y hy) (show EnvFitsW w sEnc .nil from trivial))))
      (exprFitsW_clampFixed_shcr2 (t₀ := shcrStTyA) (t₁ := embedTy pauseTy) hw64 hKio s pv y hy) fun _ => ?_
    rw [clampFixedE_eval]
    refine Eq.mpr (compFitsW_rename w sEnc _ (shcrKindResumeC S (AuthKindFuels.ofBudget S b)) renClamp3
      (.cons s (.cons pv (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil))) _
      (renClamp3_get shcrStTyA (embedTy pauseTy) (.prod (PB 32) (PB 1568)) s pv _ y)) ?_
    exact (resumeArmSOKA w pqCap shcrBA S b (shcrBpS n) (shcrNpS n)
      (shcrBkAt n shcrBA c0) (shcrNkAt S b n shcrBA c0 c1) shcrδ
      (shcrBmS S b n shcrBA) (shcrNmS S b n shcrBA) (shcrKioS S b n shcrBA)
      sEnc _ hArm 16384 le_rfl (by unfold shcrδ; decide) pqOpHooks_pqCap_sound
      (authPrim_smpSound shcrBA) (authPrim_ansSound _ auAuthPrimCapG_le_shcrBA) _
      (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc hp.2.1
        (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc hp.1
          (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc (sat_clamped_shcr2 n y)
            (show EnvSat sEnc .nil .nil from trivial))))).1

attribute [local irreducible] roBaseShadowArmC roRootBaseShadowArmC shcrKindHandlePostC in
/-- **8. `handlePost` `(c0, c1)` state preservation** on `canonAuShcrR2`. -/
theorem canonAuShcr_stInv_post {S : Setup} {b : QueryBudget} {w n c0 c1 : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hS : SetupFits32 S)
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n))
    (hc0 : c0 ≤ min b.q_on b.q_total + 1) (hc1 : c1 ≤ b.q_total)
    (s : shcrStTyA.denote) (t : AuthQuery S)
    (hc1_off : (authGame S).kind t ≠ 0 → c1 < b.q_total)
    (hs : ShcrFitsStInv S b n shcrBA (shcrLKey n) c0 c1 s)
    (ht : ((authGame S).encQ t).length ≤ n)
    {v : (authCodec S).R.denote × shcrStTyA.denote}
    (hv : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w (by omega)))
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG authAnsCap))
      (wireEval (canonAuShcrR2 S b w (by omega)).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    if (authGame S).kind t = 0 then ShcrFitsStInv S b n shcrBA (shcrLKey n) (c0 + 1) c1 v.2
    else ShcrFitsStInv S b n shcrBA (shcrLKey n) c0 (c1 + 1) v.2 := by
  have ⟨hLe, hLd, hLrt, _⟩ := shcr_lKey_bounds n
  have hv_raw := CanonAuthLeafOK.gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w (by omega))
    (pqBaseSampFn_sub w (by omega)) tightWidths (auAuthPrimCapG authAnsCap)
    (auAuthPrimCapG_canon_le authAnsCap)
    (clampIn2 (shcrAuth1KeyKindProgH S b)).handlePost
    (PqCanonClampIn.redQueriesIn2_clampIn2 (AuthPTagInRange tightWidths) (shcrAuth1KeyKindProgH S b) (shcrAH_inRange S b)).handlePost
    (.cons s (.cons ((authCodec S).qenc t) .nil)) hv
  have hDom := (shcrKindHandlePostC_ok (auAuthPrimCapG authAnsCap) (n / 8) (n / 8) (n / 8)
    (shcrLKey n) (c0 + c1) (avlHStep (AuthKindFuels.ofBudget S b).K_cap (c0 + c1))
    S (AuthKindFuels.ofBudget S b) hLe hLd hLrt s t hs.2 (authQueryShort_of_encQ t ht)).2 v hv_raw
  by_cases hk0 : (authGame S).kind t = 0
  · simp only [hk0, ↓reduceIte]
    have hArm := shcrArmHyp_c0c1 hw64 hw192 hS (B_A := shcrBA) le_rfl hwOK hc0 hc1
    have hSok := (shcrPost_sok auAuthPrimCapG_le_shcrBA hArm _
      (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc hs.1
        (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc (sat_authQ_of_encQ hS t ht)
          (show EnvSat sEnc .nil .nil from trivial)))).2 v hv_raw
    have hBkLe : shcrBkAt n shcrBA c0 + shcrδ ≤ shcrBkAt n shcrBA (c0 + 1) := by unfold shcrBkAt; exact le_of_eq (by ring)
    have hNkLe : shcrNkAt S b n shcrBA c0 c1 + shcrδ ≤ shcrNkAt S b n shcrBA (c0 + 1) c1 := by unfold shcrNkAt; exact le_of_eq (by ring)
    exact ⟨sat_mono sEnc _ _ _ v.2 (unif_mono pqCap pqCap_mono hBkLe hNkLe _) hSok.2,
      by simpa [avlHStep, Nat.add_right_comm c0 1 c1] using hDom⟩
  · rcases offline_authQ_cases t hk0 with ⟨sec, rfl⟩ | ⟨rk, dh, rfl⟩
    · simp only [hk0, ↓reduceIte]
      change v ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (wireEval (shcrKindHandlePostC S (AuthKindFuels.ofBudget S b))
          (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil))) at hv_raw
      rw [shcrPost_wireEval_ro] at hv_raw
      exact shcr_stInv_ro_core hw64 hw192 hS hwOK hc0 (hc1_off hk0) hDom fun hArm hAvl =>
        sat_roArm9_keepBk (Bp := shcrBpS n) (Np := shcrNpS n) (Bk := shcrBkAt n shcrBA c0)
          (Nk := shcrNkAt S b n shcrBA c0 c1) _ hArm.hBp (by have := hArm.hNp; omega)
          (by have := hArm.hBkNk; omega) (by have := hArm.hBk0; omega)
          hs.1 (sat_roQuery_of_encQ sec ht) (.cons _ .nil) hv_raw hAvl
    · simp only [hk0, ↓reduceIte]
      change v ∈ gsupp pqAuthPrimIface (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (wireEval (shcrKindHandlePostC S (AuthKindFuels.ofBudget S b))
          (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil))) at hv_raw
      rw [shcrPost_wireEval_roRoot] at hv_raw
      exact shcr_stInv_ro_core hw64 hw192 hS hwOK hc0 (hc1_off hk0) hDom fun hArm hAvl =>
        sat_roArm10_keepBk (Bp := shcrBpS n) (Np := shcrNpS n) (Bk := shcrBkAt n shcrBA c0)
          (Nk := shcrNkAt S b n shcrBA c0 c1) _ hArm.hBp (by have := hArm.hNp; omega)
          (by have := hArm.hBkNk; omega) (by have := hArm.hBk0; omega)
          hs.1 (sat_roRootQuery_of_encQ rk dh ht) (.cons _ .nil) hv_raw hAvl

attribute [local irreducible] compQFit in
private theorem shcrPost_compQFit {S : Setup} {b : QueryBudget} {n : Nat}
    (s : shcrStTyA.denote) (t : AuthQuery S)
    (hqSat : Sat sEnc (authCodec S).Q (Shp.unif pqCap (shcrBpS n) (shcrNpS n) (authCodec S).Q)
      ((authCodec S).qenc t))
    (hBpBm : shcrBpS n ≤ shcrBmS S b n shcrBA)
    (hxBase : auAuthPrimCapG authAnsCap (.inl .x25519Base) / 9 ≤ shcrBmS S b n shcrBA) :
    compQFit (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (NonCanonPTagArgLen tightWidths (32 * shcrBmS S b n shcrBA + 1)) (shcrKindHandlePostC S (AuthKindFuels.ofBudget S b))
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  dsimp only [shcrKindHandlePostC]
  refine compQFit_dispatchAuthQ _ _ (.cons s (.cons ((authCodec S).qenc t) .nil))
    (fun _ _ => compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl)
    (fun _ _ => compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl)
    (fun _ _ => cqf_bind (compQFit_liftAuthPrim1 _ _ _ _ _
      (compCheckLin_sound _ hxBase _ [.top] _ (envSigOK_singleton_top _ .nil) rfl)) (fun _ _ => cqf_ret))
    (fun _ _ => compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl)
    (fun p hp => cqf_bind (compQFit_shcrSendKC_lift S _ _ true _ _
        (tySigAff_of_sat_unif hBpBm authSendQAtomicTy p (sat_send_arm5 hqSat hp)))
      (fun _ _ => compQFit_of_allCanonTagsB _ _ _ rfl _))
    (fun p hp => cqf_bind (compQFit_shcrSendKC_lift S _ _ false _ _
        (tySigAff_of_sat_unif hBpBm authSendQAtomicTy p (sat_send_arm6 hqSat hp)))
      (fun _ _ => compQFit_of_allCanonTagsB _ _ _ rfl _))
    (fun _ _ => cqf_bind (compQFit_liftAuthPrim1 _ _ _ _ _
        (compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl))
      (fun _ _ => compQFit_of_allCanonTagsB _ _ _ rfl _))
    (fun _ _ => cqf_bind (compQFit_liftAuthPrim1 _ _ _ _ _
        (compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl))
      (fun _ _ => compQFit_of_allCanonTagsB _ _ _ rfl _))
    (fun _ _ => compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl)
    (fun _ _ => compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl)
    (fun _ _ => cqf_ret)
    (fun _ _ => compCheckLin_sound _ hxBase _ [] _ EnvSigOK.nilCtx rfl)

/-- **9. `handlePost` `compFitsW`** on `canonAuShcrR2` (zero `n ≤ ramWireMax`!). -/
theorem canonAuShcr_fitsPost {S : Setup} {b : QueryBudget} {w n c0 c1 : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hS : SetupFits32 S)
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n))
    (hc0 : c0 ≤ min b.q_on b.q_total + 1) (hc1 : c1 ≤ b.q_total)
    (s : shcrStTyA.denote) (t : AuthQuery S)
    (hs : ShcrFitsStInv S b n shcrBA (shcrLKey n) c0 c1 s)
    (ht : ((authGame S).encQ t).length ≤ n) :
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG authAnsCap))
      (canonAuShcrR2 S b w (by omega)).handlePost
      (.cons s (.cons ((authCodec S).qenc t) .nil)) := by
  have hArm := shcrArmHyp_c0c1 hw64 hw192 hS (B_A := shcrBA) le_rfl hwOK hc0 hc1
  have hqSat := sat_authQ_of_encQ hS t ht
  have hxBase : auAuthPrimCapG authAnsCap (.inl .x25519Base) / 9 ≤ shcrBmS S b n shcrBA := by
    have hc : auAuthPrimCapG authAnsCap (.inl .x25519Base) = 2 ^ 17 := rfl
    rw [hc]; unfold shcrBmS shcrBk0S; omega
  refine canonAuShcr_fits_wrap hw64 hw192 hwOK
    (shcrAuth1KeyKindProgH S b).handlePost (shcrAH_inRange S b).handlePost
    (.cons s (.cons ((authCodec S).qenc t) .nil))
    (shcrPost_compQFit s t hqSat (le_trans hArm.hBp (by have := hArm.hBk; omega)) hxBase)
    (shcrPost_sok auAuthPrimCapG_le_shcrBA hArm _
      (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc hs.1
        (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc hqSat
          (show EnvSat sEnc .nil .nil from trivial)))).1

/-- **10. `finish` `compFitsW`** on `canonAuShcrR2` (zero `n ≤ ramWireMax`!). -/
theorem canonAuShcr_fitsFin {S : Setup} {b : QueryBudget} {w n c0 c1 : Nat}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hS : SetupFits32 S)
    (hwOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n)) (authNIO n))
    (hc0 : c0 ≤ min b.q_on b.q_total + 1) (hc1 : c1 ≤ b.q_total)
    (s : shcrStTyA.denote) (c : Bool) (y : Bytes × Bytes)
    (hs : ShcrFitsStInv S b n shcrBA (shcrLKey n) c0 c1 s)
    (hy : (BitCodec.encode y).length ≤ authNIO n) :
    compFitsW (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) w sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG authAnsCap))
      (canonAuShcrR2 S b w (by omega)).finish (.cons s (.cons c (.cons y .nil))) := by
  have hKio := shcrKio_fitsW (S := S) (b := b) (B_A := shcrBA) hw64 hw192 le_rfl hwOK
  have hArm := shcrArmHyp_c0c1 hw64 hw192 hS (B_A := shcrBA) le_rfl hwOK hc0 hc1
  have hBkBm : shcrBkAt n shcrBA c0 ≤ shcrBmS S b n shcrBA := by have := hArm.hBk; omega
  have hNkNm : shcrNkAt S b n shcrBA c0 c1 ≤ shcrNmS S b n shcrBA := by have := hArm.hNk; omega
  refine canonAuShcr_fits_wrap hw64 hw192 hwOK
    (clampIn2 (shcrAuth1KeyKindProgH S b)).finish
    (PqCanonClampIn.redQueriesIn2_clampIn2 (AuthPTagInRange tightWidths) (shcrAuth1KeyKindProgH S b) (shcrAH_inRange S b)).finish
    (.cons s (.cons c (.cons y .nil))) ?_ ?_
  · dsimp only [clampIn2, clampPhase3, PqCanonClampIn.needsClamp, ↓reduceIte, shcrAuth1KeyKindProgH, compQFit]
    refine ⟨trivial, fun yc hyc => ?_⟩
    cases mem_gsupp_pure hyc
    refine Eq.mpr (compQFit_rename _ _ (shcrKindFinishC S (AuthKindFuels.ofBudget S b)) renClamp3
      (.cons s (.cons c (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil)))
      (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) (.cons s (.cons c (.cons y .nil))))
      (renClamp3_get shcrStTyA .bool (.prod (PB 32) (PB 1568)) s c _ y))
      (compQFit_of_allCanonTagsB _ _ _ rfl _)
  · dsimp only [clampIn2, clampPhase3, PqCanonClampIn.needsClamp, ↓reduceIte, shcrAuth1KeyKindProgH]
    have hCapSt := Computational.Proofs.WordRAM.Compile.NatRangeUnif.caps_of_le w shcrStTyA
      (Shp.unif pqCap (shcrBkAt n shcrBA c0) (shcrNkAt S b n shcrBA c0 c1) shcrStTyA) _
      (unif_mono pqCap pqCap_mono hBkBm hNkNm shcrStTyA) (hArm.hCM shcrStTyA (by decide))
    refine compFitsW_letE
      (envFitsW_cons (Computational.Proofs.WordRAM.Compile.NatRange.valFitsW_of_sat w (enc := sEnc) shcrStTyA _ s hCapSt hs.1)
        (envFitsW_cons (show ValFitsW w sEnc .bool c from trivial)
          (envFitsW_cons (valFitsW_pair_of_enc_authNIO hw64 hKio y hy) (show EnvFitsW w sEnc .nil from trivial))))
      (exprFitsW_clampFixed_shcr2 (t₀ := shcrStTyA) (t₁ := .bool) hw64 hKio s c y hy) fun _ => ?_
    rw [clampFixedE_eval]
    refine Eq.mpr (compFitsW_rename w sEnc _ (shcrKindFinishC S (AuthKindFuels.ofBudget S b)) renClamp3
      (.cons s (.cons c (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil))) _
      (renClamp3_get shcrStTyA .bool (.prod (PB 32) (PB 1568)) s c _ y)) ?_
    have hSok : SOK w sEnc (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
        (.cons (Shp.unif pqCap (shcrBkAt n shcrBA c0) (shcrNkAt S b n shcrBA c0 c1) shcrStTyA)
          (.cons (Shp.unif pqCap (shcrBpS n) (shcrNpS n) .bool)
            (.cons (Shp.unif pqCap (shcrBpS n) (shcrNpS n) (.prod (PB 32) (PB 1568))) .nil)))
        (shcrKindFinishC S (AuthKindFuels.ofBudget S b))
        (Shp.unif pqCap (shcrBkAt n shcrBA c0 + shcrδ) (shcrNkAt S b n shcrBA c0 c1 + shcrδ) (PB 1568)) :=
      Computational.Proofs.WordRAM.Compile.ShcrSyncAH.sok_dropShadow1
        (pqOpHooks pqCap) pqOpHooks_pqCap_sound
        (Computational.Proofs.WordRAM.Compile.NatRangeUnif.caps_of_le w _ _ _
          (unif_mono pqCap pqCap_mono hBkBm hNkNm _) (hArm.hCM _ (by decide)))
        (Computational.Proofs.WordRAM.Compile.ShcrBoundsAH.finishLegSOKA w pqCap shcrBA S b
          (shcrBpS n) (shcrNpS n) (shcrBkAt n shcrBA c0) (shcrNkAt S b n shcrBA c0 c1) shcrδ
          (shcrBmS S b n shcrBA) (shcrNmS S b n shcrBA) (shcrKioS S b n shcrBA) sEnc _ hArm
          16384 le_rfl (by unfold shcrδ; decide) pqOpHooks_pqCap_sound
          (authPrim_smpSound shcrBA) (authPrim_ansSound _ auAuthPrimCapG_le_shcrBA) ())
    exact (hSok _ (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc hs.1
      (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc
        (show Sat sEnc .bool (Shp.unif pqCap (shcrBpS n) (shcrNpS n) .bool) c from trivial)
        (Computational.Proofs.WordRAM.Compile.NatRange.envSat_cons sEnc (sat_clamped_shcr2 n y)
          (show EnvSat sEnc .nil .nil from trivial))))).1

end StateInvAndFits

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrFits
