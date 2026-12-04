/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import Computational.Proofs.WordRAM.Session.OuterDFPrngPkg -- proof-setup: allow-public-import PrngVpInv, BucketHsOK, DFPkgPrng, and SessAdvUnliftSimHoles appear in exported signatures
import Computational.Proofs.WordRAM.Session.AutoSessOuterdfShiftedEngine
import Computational.Proofs.WordRAM.Session.OuterDFSimHCost

/-!
# Leaf `#58` (`SESS-ODF-8`): Stage-2 Bucket `B_prng_u` `DFPkgPrng` (`OuterDFPrngBucketPkg`)

**Not trusted.** Closes **leaf `#58` (`SESS-ODF-8`)** — the Stage-2 `(tL, par)`-bucket hybrid
PRF-PRNG `DeliverForge` reduction family
`(v1SessionRedsHaltedClamped …).B_prng_u tL par t` for all
`tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)`, `par : Bool`, and
`t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)` — both parametric in `(xDI, xDS, xDF)` and
specialized to `(outerDFXI ℓ q, outerDFXS ℓ n q, outerDFXF)`, with zero residual hypotheses,
zero `sorry`, and standard `[propext, Classical.choice, Quot.sound]` axioms:

1. **§1. Closed `(xDI, xDS, xDF)` ceilings for `B_prng_u`:**
   `prngBucketInitWork q = 3250000 * (q + 1) + 35000000`,
   `prngBucketStepWork ℓ n q = 489 * n + 120000 * ℓ + 205000000 * q + 161000000000`, `xDF = 0`.
2. **§2. `PrngBucketReach` & `ValFitsW`:** tracks `GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B0 (2 * j)
   (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6))`,
   `BucketHsOK (2 * q + 6) (j + 1)`, and `∀ e, winEp = some e → e < 2 ^ 60` at remaining fuel
   `k ≤ q` (`j := q - k`).
3. **§3. Two-point `HsPre → HsPost` send & receive engine combinators (`SendHooksStepSOK`,
   `RecvHooksStepSOK`) + unified step-`j` instances on `hooksPRNGBucketSplitPaperC`:**
   threads `BucketHsOK (2 * q + 6) (j + 1) → BucketHsOK (2 * q + 6) (j + 2)` across `vSendC`,
   `vRecvC`, `commitEC`, `deliverEC`, `injectEC`, and `deliverForgeEC` uniformly for both
   `gMain = false` (`ForgedHdr`) and `gMain = true` (`Main`).
4. **§4. 6-arm `prngBucketSplit_handle_core_sessOK` & `prngBucketSplit_kitSessTriple`:**
   handles `.tr`, `.ch` (`0` work), `.dl`, `.ij` (including `isHonestHdrPRNGBucketE` inside
   `winEp'`), `.cr` (`prngBucketRevealSplitC` + `cAfterCorrE`), and `.df`, with zero `RAMWidthOK`
   dependence inside `KitSessTriple`.
5. **§5. Parametric & ruled `DFPkgPrng` & `SessAdvUnliftSimHoles`:**
   `dfPkg_B_prng_u_at`, `dfPkg_B_prng_u`, `outerDFSimHoles_B_prng_u_at`, and
   `outerDFSimHoles_B_prng_u`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASort DHFun ckaHdrCtTy ckaHdrTy ckaOps ckaPsTy ckaRrTy ckaSMQ
  ckaSMQDF ckaSMR ckaSMRDF ckaSig)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (PRNGTag prngIface prngOps prngSMCodecDF)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (admissibleLastLeakGuesses boolEq healedByE isSomeE leN maxN maxOptE orE
  otherE pGet pSet posEpoch posIdx posSender posTy sendsInE)
open CryptoGames.SM.Engine (ConfigEC HooksC cAcceptE cAfterCorrE cChallContainsE cCompContainsE
  cCompInsertE cCompSetE cCorrAllowedPaperE cDeleteE cEpMgmtE cGsB cGsChall cGsComp cGsCorrs
  cGsEpoch cGsIdx cGsLeaks cGsMaxAcc cGsMk cGsSetStP cGsSetWin cGsSt cGsTL cGsTrans cGsTy cGsWin
  cInTransitE cMustBeCorrectE cRecMsg cRecPos cRecTy cRecordE cSafeChE cSafeInjE cTrivialE
  commitEC deliverEC deliverForgeEC esAbort esG esH esMk esSetAbort esSetG esSetH esTy hdrEqE
  injectEC vRecvC vRecvStep1C vSendC vSendStep1C vpId vpMk vpRoot vpSetVR vpSetVS vpTcur
  vpTcurNat vpTblTy vpVR vpVS vpΓ)
open CryptoGames.SM.Construction (Header bucketParPaperAuthCfgEC healEpoch
  hooksPRNGBucketSplitPaperC initPRNGBucketHybridEStateC isHonestHdrPRNGBucketE prngBucketEsTy
  prngBucketHsTy prngBucketRedEsTy prngBucketRevealSplitC prngVpTy
  redPRNGAuthDFPaperBucketSplitProg redPRNGAuthDFPaperBucketSplitProgGen)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8DFG PrngG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif Comp CostedReduction Env Expr IdKey Iface Ops PlainT Sig Ty
  UniformSamplerTag Var atomicFig8Ops atomicPureOps atomicSessionOps atomicSig fig8SmCodecDF
  lpubT prngTargetIface)

namespace Computational.Proofs.WordRAM.Session.OuterDFPrngBucketPkg

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters fSortCKA
  fig8CkaOpsShallow fig8SrcQDFT fig8SrcRDFT prngPureAuxBundle)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChallSimDFInst (outerDFBudgetOK_ruled)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48 sessSendMaxF8 sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal
  ckaDFCompilePureAuxRed_finish_sessOK ckaDFCompilePureAuxRed_handle_sessOK
  ckaDFCompilePureAuxRed_init_sessOK fig8SplitIn_sessOK_sessDynKit idKey_valFitsW sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaSrcSig)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK
  cInTransitE_sessOK eval_orE exprFitsW_cAcceptE exprFitsW_cChallContainsE
  exprFitsW_cCompContainsE exprFitsW_cCorrAllowedPaperE exprFitsW_cEpMgmtE
  exprFitsW_cMustBeCorrectE exprFitsW_cRecordE exprFitsW_cTrivialE exprFitsW_isSomeE
  exprFitsW_orE exprFitsW_otherE exprFitsW_pGet exprFitsW_pSet exprFitsW_sendsInE
  exprOps_false_cAcceptE exprOps_false_cChallContainsE exprOps_false_cCompContainsE
  exprOps_false_cCorrAllowedPaperE exprOps_false_cEpMgmtE exprOps_false_cMustBeCorrectE
  exprOps_false_cRecordE exprOps_false_cTrivialE gsOK_cAcceptE gs_valFitsW hdrEqE_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfShiftedEngine (ShiftedPolyQOK
  ShiftedPolyROK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK (RecvHooksStepSOK RecvOpSOK RecvOutPost
  deliverEC_step_sessOK deliverForgeEC_step_sessOK injectEC_step_sessOK
  esSetG_sessOK exprFitsW_cGsSetWin exprFitsW_cSafeInjE exprOps_false_cGsSetWin
  exprOps_false_cSafeInjE gsOK_cGsSetWin liftReE_isSomeE_ok liftReE_orE_det liftReE_orE_ok
  pureAux_ret_noOps)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (SendHooksStepSOK
  exprFitsW_cAfterCorrE vSendC_step_sessOK
  exprOps_false_cAfterCorrE gsOK_cAfterCorrE gsOK_cEpMgmtE gsOK_cRecordE)
open Computational.Proofs.WordRAM.Session.OuterDFPrngHooksSOK (BucketHsOK BucketRecvHooksSOK
  PrngVpInv PrngVpShape bucketHs_valFitsW bucketParPaperAuthCfgEC_injectFullE_sessOK
  dfSimPkg_B_prng_u_of_kitTriple initPRNGBucketHybridEStateC_sessOK isHonestHdrPRNGBucketE_sessOK
  prngAddrB prngBeqMOpCap prngBfsRecvOpCap_le_489n prngBfsSendOpCap prngBucketBstartRecv
  prngBucketBstartSend prngBucketSplitRecvHooksSOK_opCap prngBucketSplitSendHooksSOK_opCap
  prngHdrCtOK prngOpCerts_opCap prngOutMsgOK prngPqB prngPqB_add_addrB_le_sendMaxF8 prngRecOK
  prngSendCtOK prngSendMsgOK prngSrcIface prngVp_valFitsW psSameShapeAsPrngVp
  redPRNGBucketSplit_finish_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_bind_ok liftReC_ret_eq
  liftReE_and liftReE_bool liftReE_fst liftReE_ite liftReE_none liftReE_not liftReE_pair
  liftReE_snd liftReE_some liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (prngChalBnd_of_opCap
  shiftedBfsSendOpCap shiftedRsInitPost shiftedSsInitPost)
open Computational.Proofs.WordRAM.Session.OuterDFPrngPkg (PrngPsOK PrngQueryPayloadOK PrngRawOutOK
  PrngRrOK outerDFQinOf_imp_prngQueryPayloadOK pos_of_ge64
  prngBfsSendOpCap_le prngEngineWordFit prngFitsBytesHeads_of_slotHeadroom
  prngRawOutOK_imp_match_and_outBound prngRec_valFitsW prngRecvOpSOK_step prngVpInv_of_initShape)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_bind pureAux_caseOptC
  pureAux_caseSumC pureAux_iteC pureAux_of_noOps pureAux_op pureAux_ret)
open Computational.Proofs.WordRAM.Session.OuterDFSimHCost (outerDFHCost_B_prng_u)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (DFPkgPrng OuterDFBudgetOK outerDFParamsAt outerDFQinOf outerDF_qMaxFit)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFParams outerDFXF outerDFXI
  outerDFXS outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap prngChalAnsA_opCap
  prngSessQueryCode_opCap prng_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


/-! ## §1. Closed `(xDI, xDS, xDF)` Ceilings & Step-Arm Budget Inequalities (`#58`) -/

section CapsAndGuards

/-- Closed `init` extra dynamic work ceiling for Stage-2 bucket `B_prng_u`
(`560000 + 3250000 * (q + 1) + 32600006 ≤ 3250000 * (q + 1) + 35000000`). -/
@[expose] def prngBucketInitWork (q : ℕ) : ℕ := 3250000 * (q + 1) + 35000000

/-- Closed per-step extra dynamic work ceiling covering all 6 arms of
`redPRNGAuthDFPaperBucketSplitProgGen.handle` on `B_prng_u`. -/
@[expose] def prngBucketStepWork (ℓ n q : ℕ) : ℕ := 489 * n + 120000 * ℓ + 205000000 * q + 161000000000

private theorem fits_of_lt64 {w k : ℕ} (hw64 : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw64)

private theorem fits_mono {w a b : ℕ} (h : a ≤ b) (hb : Fits w b) : Fits w a := lt_of_le_of_lt h hb

theorem prngBucketInitWork_ge_dummy (q : ℕ) : 560000 ≤ prngBucketInitWork q := by
  dsimp only [prngBucketInitWork]; omega

theorem prngBucketCoreInit_work_le (q : ℕ) : (0 + 6 + 3100000 + max (4200000 + 2 * 6350000)
        (max (max (4200000 + 4200000) 4200000) (4200000 + max 4200000 ((q + 1) * 3250000 + 6))) +
      2 * (6300000 + 0 + 0 + 0)) + 0 ≤
      3250000 * (q + 1) + 33000000 := by
  omega

theorem prngBucketFullInit_work_le (q : ℕ) : 560000 + (3250000 * (q + 1) + 33000000) ≤ prngBucketInitWork q := by
  dsimp only [prngBucketInitWork]; omega

private theorem sub_succ_lt {k q : ℕ} (hk : k < q) : q - (k + 1) < q := by omega

private theorem sub_eq_sub_succ_add_one {k q : ℕ} (hk : k < q) : q - k = q - (k + 1) + 1 := by omega

private theorem env_get_zero {S : Sig} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    ρ.get .zero = envHd ρ := by
  cases ρ; rfl

private theorem env_get_succ {S : Sig} {a b : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) (v : Var Γ b) :
    ρ.get (.succ v) = (envTl ρ).get v := by
  cases ρ; rfl

private theorem env_get_auxVar_succ {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (a : Ty S₁) (Γ : List (Ty S₁)) (ρ : Env (mapCtx f auxT (a :: Γ))) :
    ρ.get (auxVar f auxT (a :: Γ)) = (envTl ρ).get (auxVar f auxT Γ) := by
  cases ρ; rfl

private theorem env_get_auxVar_nil {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (ρ : Env (mapCtx f auxT [])) : ρ.get (auxVar f auxT []) = envHd ρ := by
  cases ρ; rfl

/-- `prngBucketInitWork q ≤ outerDFXI ℓ q` (`> 224×` constant slack, `> 1,321×` `q`-slope slack). -/
theorem prngBucketInitWork_le_outerDFXI (ℓ q : ℕ) : prngBucketInitWork q ≤ outerDFXI ℓ q := by
  dsimp only [prngBucketInitWork, outerDFXI]; omega

/-- `prngBucketStepWork ℓ n q ≤ outerDFXS ℓ n q` (`111 * n` wire slack, `> 8.7×` `ℓ` slack,
`> 54×` constant slack, `> 21,400×` `q`-slope slack). -/
theorem prngBucketStepWork_le_outerDFXS (ℓ n q : ℕ) : prngBucketStepWork ℓ n q ≤ outerDFXS ℓ n q := by
  dsimp only [prngBucketStepWork, outerDFXS]; omega

theorem prngBucketStepWork_send_le (ℓ n q : ℕ) :
    (prngBucketBstartSend (q + 1) + max 65000 (120000 * ℓ + 330000000)) ≤ prngBucketStepWork ℓ n q := by
  have hmax : max 65000 (120000 * ℓ + 330000000) = 120000 * ℓ + 330000000 :=
    Nat.max_eq_right (Nat.le_trans (by norm_num) (Nat.le_add_left 330000000 (120000 * ℓ)))
  rw [hmax]
  dsimp only [prngBucketBstartSend, prngBucketStepWork]
  omega

theorem prngBucketStepWork_dl_le {j q : ℕ} (ℓ n : ℕ) (hj : j < q) : ((2 * j) * (3250000 + 45000000) +
      (prngBucketBstartRecv (q + 1) + (489 * n + 64000 * ℓ + 158100000000)) +
      0 + prngBeqMOpCap ℓ) ≤ prngBucketStepWork ℓ n q := by
  dsimp only [prngBucketBstartRecv, prngBeqMOpCap, prngBucketStepWork]
  omega

theorem prngBucketStepWork_ij_le {j q : ℕ} (ℓ n : ℕ) (hj : j < q) : ((2 * j) * (3250000 + 45000000) +
      (prngBucketBstartRecv (q + 1) + (489 * n + 64000 * ℓ + 158100000000)) + max 0 0 +
      3250000) ≤ prngBucketStepWork ℓ n q := by
  have hmax : max 0 0 = 0 := rfl
  rw [hmax]
  dsimp only [prngBucketBstartRecv, prngBucketStepWork]
  omega

theorem prngBucketStepWork_cr_le (ℓ n q : ℕ) : 4200000 ≤ prngBucketStepWork ℓ n q := by
  dsimp only [prngBucketStepWork]; omega

theorem prngBucketStepWork_df_le {j q : ℕ} (ℓ n : ℕ) (hj : j < q) :
    (2 * ((2 * j) * (3250000 + 45000000)) + 3250000 +
      (prngBucketBstartRecv (q + 1) + (489 * n + 64000 * ℓ + 158100000000)) + max 0 0) ≤
      prngBucketStepWork ℓ n q := by
  have hmax : max 0 0 = 0 := rfl
  rw [hmax]
  dsimp only [prngBucketBstartRecv, prngBucketStepWork]
  omega

private theorem fit_maxAccSkip_pair {w q : ℕ} (hw64 : 64 ≤ w) (hq : q < 2 ^ 40) :
    Fits w ((q + 1) * (maxForwardJumps + 1) + maxForwardJumps) ∧
    Fits w ((q + 1) * (maxForwardJumps + 1)) := by
  have h1 : maxForwardJumps + 1 ≤ 2 ^ 15 := by decide
  have h2 : maxForwardJumps ≤ 2 ^ 15 := by decide
  have hmul : (q + 1) * (maxForwardJumps + 1) ≤ 2 ^ 40 * 2 ^ 15 := Nat.mul_le_mul (Nat.succ_le_of_lt hq) h1
  exact ⟨fits_of_lt64 hw64 (lt_of_le_of_lt (Nat.add_le_add hmul h2) (by norm_num)),
    fits_of_lt64 hw64 (lt_of_le_of_lt hmul (by norm_num))⟩

private theorem fit_maxAccSkip_succ {w q : ℕ} (hw64 : 64 ≤ w) (hq : q < 2 ^ 40) :
    Fits w ((q + 1) * (maxForwardJumps + 1) + maxForwardJumps + 1) := by
  have h1 : maxForwardJumps + 1 ≤ 2 ^ 15 := by decide
  have hmul : (q + 1) * (maxForwardJumps + 1) ≤ 2 ^ 40 * 2 ^ 15 := Nat.mul_le_mul (Nat.succ_le_of_lt hq) h1
  have hadd : (q + 1) * (maxForwardJumps + 1) + maxForwardJumps + 1 ≤ 2 ^ 40 * 2 ^ 15 + 2 ^ 15 := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add hmul h1
  exact fits_of_lt64 hw64 (lt_of_le_of_lt hadd (by norm_num))

private theorem maxAcc_lt_pow60 {q : ℕ} (hq : q < 2 ^ 40) :
    2 * q + 6 < 2 ^ 60 ∧ (q + 1) * (maxForwardJumps + 1) < 2 ^ 60 := by
  have h1 : maxForwardJumps + 1 ≤ 2 ^ 15 := by decide
  have hmul : (q + 1) * (maxForwardJumps + 1) ≤ 2 ^ 40 * 2 ^ 15 := Nat.mul_le_mul (Nat.succ_le_of_lt hq) h1
  exact ⟨by omega, lt_of_le_of_lt hmul (by norm_num)⟩

private theorem idx_succ_le_maxAcc {j q : ℕ} (hj : j < q) : j + 1 ≤ (q + 1) * (maxForwardJumps + 1) :=
  Nat.le_trans (Nat.le_succ_of_le (Nat.succ_le_of_lt hj))
    (Nat.le_mul_of_pos_right (q + 1) (Nat.succ_pos maxForwardJumps))

private theorem mul_maxForwardJumps_le {j q : ℕ} (hj : j < q) : j * maxForwardJumps ≤ (q + 2) * 50000 :=
  Nat.mul_le_mul (by omega) (by decide : maxForwardJumps ≤ 50000)

private theorem sessOK_conseq_env {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Wd : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ} (h : SessOK w enc A Wd (fun ρ => P ρ ∧ EnvFitsW w enc ρ) cm Q B)
    (hQ : ∀ ρ y, P ρ → EnvFitsW w enc ρ → Q ρ y → Q' ρ y) (hB : B ≤ B') : SessOK w enc A Wd P cm Q' B' :=
  { fits := fun ρ hp hρ => h.fits ρ ⟨hp, hρ⟩ hρ
    post := fun ρ hp hρ y hy => hQ ρ y hp hρ (h.post ρ ⟨hp, hρ⟩ hρ y hy)
    dyn := fun ρ hp hρ => (h.dyn ρ ⟨hp, hρ⟩ hρ).trans hB }

end CapsAndGuards

/-! ## §2. `PrngBucketReach` & `ValFitsW` -/

section ReachabilityAndValFits

variable {ℓ : ℕ} {Pt : Type}

/-- Reachability invariant at remaining query fuel `k ≤ q` (`j := q - k` queries already run)
on the compiled bucket state `prngBucketRedEsTy × (IdentityKey × IdentityKey)`. -/
@[expose] def PrngBucketReach (ℓ q : ℕ) (Pt : Type) [SampleableType Pt]
    (idOf : Party → IdentityKey) (k : ℕ) (st : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (@prngBucketRedEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt
        Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))).denote ×
      (IdentityKey × IdentityKey)) : Prop :=
  let j := q - k
  k ≤ q ∧
  st.2 = (idOf .A, idOf .B) ∧
  GsOK (fSortCKA ℓ Pt) (2 * q + 6) j ((q + 1) * (maxForwardJumps + 1)) (2 * j)
    (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)) st.1.1.1 ∧
  BucketHsOK (2 * q + 6) (j + 1) st.1.1.2.1 ∧
  ∀ e, st.1.2 = some e → e < 2 ^ 60

/-- Discharges `KitSessTriple.reachVal` for `PrngBucketReach`. -/
theorem prngBucketReach_valFitsW [BitCodec Pt] [SampleableType Pt] {w q : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey) (k : ℕ) (st : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (@prngBucketRedEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt
        Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))).denote ×
      (IdentityKey × IdentityKey))
    (_hk : k ≤ q) (hR : PrngBucketReach ℓ q Pt idOf k st) : ValFitsW w (aEnc ℓ Pt)
      (.prod (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
        (@prngBucketRedEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256)
          Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
        (.prod IdKey IdKey))
      st := by
  obtain ⟨_, haux, hGs, hHs, hWin⟩ := hR
  have hmf : maxForwardJumps = 25000 := rfl
  have hj : q - k ≤ q := Nat.sub_le q k
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  refine ⟨⟨⟨gs_valFitsW hGs (fits_of_lt64 hw64 (by omega)) (fits_of_lt64 hw64 (by omega))
        (fits_of_lt64 hw64 (by rw [hmf]; omega))
        (fits_of_lt64 hw64 (by omega))
        (fun vp hvp => prngVp_valFitsW hw64 hPt768 (fits_of_lt64 hw64 (by omega))
          (fun ss hss => fits_mono (hss.trans (hj.trans (Nat.le_of_lt hq))) (fits_of_lt64 hw64 (by norm_num)))
          (fun _ rs ⟨hri, hlen, hmem⟩ =>
            ⟨fits_of_lt64 hw64 (lt_trans hri (by norm_num)),
             fits_of_lt64 hw64 (by
               have hmul : (q - k) * maxForwardJumps ≤ q * 25000 := by
                 rw [hmf]; exact Nat.mul_le_mul_right 25000 hj
               omega),
             fun e he => fits_of_lt64 hw64 (lt_trans (hmem e he) (by norm_num))⟩)
          vp hvp.toShape)
        (prngRec_valFitsW hw64 hℓ (by omega) hPt),
      bucketHs_valFitsW hw64 hPt768 (fits_of_lt64 hw64 (by omega)) (fits_of_lt64 hw64 (by omega)) st.1.1.2.1 hHs,
      trivial⟩,
    ?_⟩, ?_⟩
  · cases hw : st.1.2 with
    | none => trivial
    | some e => exact fits_of_lt64 hw64 (lt_trans (hWin e hw) (by norm_num))
  · rw [haux]
    exact ⟨idKey_valFitsW hw64 _, idKey_valFitsW hw64 _⟩

end ReachabilityAndValFits

/-! ## §3. Two-Point `HsPre → HsPost` Engine Combinators & Step-`j` Bucket Hook Instances -/

section StepEngineAndHooks

private theorem sessOK_le {S : Sig} {O : Ops S} {ι : Type} {TSpec : OracleSpec ι}
    {I : Iface S TSpec} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Wd : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (hB : B ≤ B') (h : SessOK w enc A Wd P cm Q B) : SessOK w enc A Wd P cm Q B' :=
  h <~ hB

@[simp] private theorem envHd_cons {S : Sig} {a : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) : envHd (.cons x ρ) = x := rfl

@[simp] private theorem envTl_cons {S : Sig} {a : Ty S} {Γ : List (Ty S)}
    (x : a.denote) (ρ : Env Γ) : envTl (.cons x ρ) = ρ := rfl

@[simp] private theorem mapVarAux_zero {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    {a : Ty S₁} {Γ : List (Ty S₁)} : mapVarAux f auxT (Var.zero : Var (a :: Γ) a) = .zero := rfl

@[simp] private theorem mapVarAux_succ {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    {a b : Ty S₁} {Γ : List (Ty S₁)} (v : Var Γ b) :
    mapVarAux f auxT (Var.succ v : Var (a :: Γ) b) = .succ (mapVarAux f auxT v) := rfl

@[simp] private theorem get_auxVar_cons {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    {a : Ty S₁} {Γ : List (Ty S₁)} (x : (mapTy f a).denote) (ρ : Env (mapCtx f auxT Γ)) :
    (Env.cons x ρ).get (auxVar f auxT (a :: Γ)) = ρ.get (auxVar f auxT Γ) := rfl

open Lean Meta Elab Tactic in
private meta def pauxExtractIAndAst : TacticM (Lean.Expr × Lean.Expr) := do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  if tgt.getAppNumArgs < 4 then
    throwError "paux: expected SessOK goal, got {tgt}"
  let cm := tgt.getArg! (tgt.getAppNumArgs - 3)
  return (cm.appFn!.appFn!.appFn!.appFn!.appArg!, cm.appArg!.appArg!)

open Lean Meta Elab Tactic in
local elab "paux_bind " m:term " , " qa:term : tactic => withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let cStx ← Term.exprToSyntax ast.appFn!.appArg!
  let kStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic|
    refine pureAux_bind (I := $iStx) (M := $m) (c := $cStx) (k := $kStx) (Qa := $qa) ?_ ?_))

open Lean Meta Elab Tactic in
local elab "paux_ite " m:term " , " qb:term : tactic => withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let bStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let cStx ← Term.exprToSyntax ast.appFn!.appArg!
  let dStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic|
    refine pureAux_iteC (I := $iStx) (M := $m) (b := $bStx) (c := $cStx) (d := $dStx)
      (Qb := $qb) ?_ ?_ ?_))

open Lean Meta Elab Tactic in
local elab "paux_caseOpt " m:term " , " qe:term " , " qa:term " , " hsome:term : tactic =>
    withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let eStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let nStx ← Term.exprToSyntax ast.appFn!.appArg!
  let sStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic|
    refine pureAux_caseOptC (I := $iStx) (M := $m) (e := $eStx) (n := $nStx) (s := $sStx)
      (Qe := $qe) (Qa := $qa) ?_ $hsome ?_ ?_))

open Lean Meta Elab Tactic in
local elab "paux_caseSum " m:term " , " qe:term " , " qa:term " , " qb:term " , "
    hinl:term " , " hinr:term : tactic => withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let eStx ← Term.exprToSyntax ast.appFn!.appFn!.appArg!
  let lStx ← Term.exprToSyntax ast.appFn!.appArg!
  let rStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic|
    refine pureAux_caseSumC (I := $iStx) (M := $m) (e := $eStx) (l := $lStx) (r := $rStx)
      (Qe := $qe) (Qa := $qa) (Qb := $qb) ?_ $hinl $hinr ?_ ?_))

open Lean Meta Elab Tactic in
local elab "paux_ret " m:term : tactic => withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let eStx ← Term.exprToSyntax ast.appArg!
  evalTactic (← `(tactic| refine pureAux_ret (I := $iStx) (M := $m) (e := $eStx) ?_))

open Lean Meta Elab Tactic in
local elab "paux_noOps " m:term : tactic => withMainContext do
  let (iExpr, ast) ← pauxExtractIAndAst
  let iStx ← Term.exprToSyntax iExpr
  let eStx ← Term.exprToSyntax ast
  evalTactic (← `(tactic| refine pureAux_of_noOps (I := $iStx) $m $eStx ?_ ?_ ?_))

local macro "es_no_ops" : tactic =>
  `(tactic| simp only [ExprOps, esMk, esG, esH, esAbort, esSetAbort, esSetH, esSetG, vpMk, vpId,
    vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, vpSetVS, vpSetVR, cGsB, cGsChall, cGsComp,
    cGsCorrs, cGsEpoch, cGsIdx, cGsLeaks, cGsMaxAcc, cGsMk, cGsSt, cGsTL, cGsTrans, cGsWin,
    cRecPos, posSender, posEpoch, posIdx, pGet, pSet, orE, boolEq, otherE, isSomeE, sendsInE,
    cSafeChE, healedByE, leN, maxN, maxOptE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Expr.v5, Expr.v6, Expr.v7, and_self, true_and, and_true])

section GenericStepEngine

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}
  {ckaInitA : KC → Γt} {ckaInitB : KC → Γt} {ckaSend : Γt → CCoins → Γt × T × Ibase}
  {ckaReceive : Γt → T → Γt × Ibase} {prngInit : KR → RSt} {prngUp : RSt → Ibase → RSt × Kbase}
  {fsInitSender : Kbase → SS} {fsInitReceiver : Kbase → RS}
  {fsSend : SS → Header T → Mty → SS × Ety}
  {fsReceive : RS → Header T → Ety → Option (RS × ℕ × Mty)}
  {eqT : T → T → Bool} {eqI : Ibase → Ibase → Bool} {eqM : Mty → Mty → Bool}
  {eqE : Ety → Ety → Bool} {lamI : Ibase} {defaultE : Ety}

local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "SrcOO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lamI defaultE

private theorem bucketSplitInitWrap_sessOK {I₁ : Iface SrcS (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle SrcS (atomicSig ℓ Pt) SrcOO
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    {esT : Ty SrcS} (initEs : Comp SrcOO I₁ [.unit] esT) {P : Env (mapCtx M.fSort auxT [.unit]) → Prop}
    {Q1 Q2 : (mapTy M.fSort esT).denote → Prop} {Bes B' : ℕ} (hEs : SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M initEs))
      (fun _ es => Q1 es ∧ Q2 es) Bes)
    (hB : Bes + 0 ≤ B') : SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M
          (.bind initEs (.ret (.pair .unit (.pair (.var .zero) (.none (t := .nat))))))))
      (fun _ y => Q1 y.2.1 ∧ Q2 y.2.1 ∧ y.2.2 = none) B' := by
  dsimp only [compilePureAuxComp, compilePureAuxExpr, mapTy]
  refine (liftReC_bind_ok (Bk := 0) hEs ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) hB
  rw [liftReC_ret_eq]
  exact (liftReE_pair (liftReE_unit _) (liftReE_pair (liftReE_var _ .zero) (liftReE_none _))).conseq (fun _ h => h)
    (fun ρ y hp hy => by
      rcases ρ with _ | ⟨es, _⟩
      have hesEq : y.2.1 = es := hy.2.1
      exact ⟨hesEq ▸ hp.2.1, hesEq ▸ hp.2.2, hy.2.2⟩)
    (Nat.zero_le 0)

end GenericStepEngine

local macro "eval_env_proj" : tactic =>
  `(tactic| simp only [esMk, esG, esH, esAbort, cGsSt, cGsEpoch, cGsIdx, cRecPos, posIdx, pGet,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
    compilePureAuxExpr, Expr.eval, mapVarAux, mapVarAux_zero, mapVarAux_succ, get_auxVar_cons,
    env_get_auxVar_succ, env_get_auxVar_nil, env_get_zero, env_get_succ,
    Env.get_cons_zero, Env.get_cons_succ, envHd_cons, envTl_cons])

local macro "eval_env_proj_at " h:ident : tactic =>
  `(tactic| simp only [esMk, esG, esH, esAbort, cGsSt, cGsEpoch, cGsIdx, cRecPos, posIdx, pGet,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
    compilePureAuxExpr, Expr.eval, mapVarAux, mapVarAux_zero, mapVarAux_succ, get_auxVar_cons,
    env_get_auxVar_succ, env_get_auxVar_nil, env_get_zero, env_get_succ,
    Env.get_cons_zero, Env.get_cons_succ, envHd_cons, envTl_cons] at $h:ident)

section PolymorphicBucketDispatcher

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety : Type}
  {ckaInitA : KC → Γt} {ckaInitB : KC → Γt} {ckaSend : Γt → CCoins → Γt × T × Ibase}
  {ckaReceive : Γt → T → Γt × Ibase} {prngInit : KR → RSt} {prngUp : RSt → Ibase → RSt × Kbase}
  {fsInitSender : Kbase → SS} {fsInitReceiver : Kbase → RS}
  {fsSend : SS → Header T → Mty → SS × Ety}
  {fsReceive : RS → Header T → Ety → Option (RS × ℕ × Mty)}
  {eqT : T → T → Bool} {eqI : Ibase → Ibase → Bool} {eqM : Mty → Mty → Bool}
  {eqE : Ety → Ety → Bool} {lamI : Ibase} {defaultE : Ety}
  {sKR : ProbComp KR} {sKC : ProbComp KC} {sCC : ProbComp CCoins}
  {sI : ProbComp Ibase} {sK : ProbComp Kbase}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + CryptoGames.PRFPRNG.spec RSt Ibase Kbase)}
  {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI
    (sessBaseIface ℓ Pt (CryptoGames.PRFPRNG.spec RSt Ibase Kbase) C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt (CryptoGames.PRFPRNG.spec RSt Ibase Kbase) C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (CryptoGames.PRFPRNG.spec RSt Ibase Kbase) C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt (CryptoGames.PRFPRNG.spec RSt Ibase Kbase) C K Dh encPt encT decT lam I w hw0))}

local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "SrcOO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lamI defaultE
local notation "SrcII" =>
  prngIface KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety sKR sKC sCC sI sK

-- Needed because the polymorphic 6-arm handle dispatcher elaborates ~220k heartbeats (> 200k).
set_option maxHeartbeats 400000 in
/-- Polymorphic 6-arm `SessOK` dispatcher for `(redPRNGAuthDFPaperBucketSplitProgGen …).handle`.
Elaborating over abstract `KC..Ety`, `SrcOO`, and `sKR..sK` avoids decompiling concrete primitive
operator bundles or running `SampleableType` synthesis inside `paux_caseSum` / `paux_bind`. -/
private theorem redPRNGAuthDFPaperBucketSplitProgGen_handle_sessOK {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle SrcS (atomicSig ℓ Pt) SrcOO
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) SrcII (withAtomicSmp I) auxT)
    (L B Δcka Δbucket qep maxSkip : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ)
    {epCap idxCap maxAccCap used : ℕ} {AuxOK : auxT.denote → Prop} {HsPre HsPost : (mapTy M.fSort
        (@prngBucketHsTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {VpPre VpMid VpPost :
      (mapTy M.fSort (@prngVpTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {MsgOK : (mapTy M.fSort (.base .msg)).denote → Prop} {CtOK HdrCtOK :
      (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T)
      (I := Ibase) (KR := KR) (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS)
      (M := Mty) (E := Ety))).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop} {RrOK :
      (mapTy M.fSort (ckaRrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {PsOK : (mapTy M.fSort (ckaPsTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {EqTPre : (mapTy M.fSort (.base .t)).denote → (mapTy M.fSort (.base .t)).denote → auxT.denote → Prop}
    {EqEPre : (mapTy M.fSort (.base .ct)).denote → (mapTy M.fSort (.base .ct)).denote → auxT.denote → Prop}
    {EqMPre : (mapTy M.fSort (.base .msg)).denote → (mapTy M.fSort (.base .msg)).denote → auxT.denote → Prop}
    {BstartSend BfsSend BdefE Breveal B_sr B_fr B_cm B_eqT B_eqE B_eqM B_inj BhonHdr Bstep : ℕ}
    (h1Fit : Fits w 1) (h2Fit : Fits w 2) (hLFit : Fits w L) (hL1Fit : Fits w (L + 1))
    (hEpFit : Fits w epCap) (hEp1Fit : Fits w (epCap + 1)) (hEpDFit : Fits w (epCap + (2 + Δcka)))
    (hQepFit : Fits w qep) (hQep1Fit : Fits w (qep + 1)) (hU1Fit : Fits w (used + 1)) (hU2Fit : Fits w (used + 2))
    (hIdx1Fit : Fits w (idxCap + 1)) (hMaxAccSkipFit : Fits w (maxAccCap + maxSkip + 1))
    (hQepCap : qep ≤ epCap) (hIdxMa : idxCap + 1 ≤ maxAccCap) (hVpTcur : ∀ v, VpPre v → v.2.2.2.2.2.2 ≤ idxCap)
    (hHdrEp : ∀ c, HdrCtOK c → c.1.1 < 2 ^ 60)
    (hRec : ∀ p ep idx m ct, ep ≤ epCap → idx ≤ idxCap + 1 → MsgOK m → CtOK ct → RecOK ((p, ep, idx), m, ct))
    (hSendHk : SendHooksStepSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M
      (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0)
      AuxOK HsPre HsPost (GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpPre RecOK)
      VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    (hRecvHk : RecvHooksStepSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M
      (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0)
      epCap idxCap maxAccCap used AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK
      B_sr B_fr B_cm)
    (hRecvOps : RecvOpSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M
      epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    (hInjFull : ∀ {Γ' : List (Ty SrcS)} (tE : Expr SrcOO Γ' .nat) {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (∀ ρ, P' ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ qep + 1 ∧
        (compilePureAuxExpr M tE).eval ρ ≤ epCap) →
      SessOK w enc A Wd P'
        (liftReE C K Dh encPt encT decT lam I hw0
          (compilePureAuxExpr M ((bucketParPaperAuthCfgEC Δbucket tL par).injectFullE tE)))
        (fun _ _ => True) B_inj)
    (hHonestHdr : ∀ {Γ' : List (Ty SrcS)}
      (hE : Expr SrcOO Γ' (@prngBucketHsTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
      (hdrE : Expr SrcOO Γ' (ckaHdrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
      {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (∀ ρ, P' ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) →
      ExprOps (fun _ => False) hE →
      ExprOps (fun _ => False) hdrE →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M hE) ρ ∧
        exprFitsW w enc (compilePureAuxExpr M hdrE) ρ) →
      SessOK w enc A Wd P'
        (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M (isHonestHdrPRNGBucketE hE hdrE)))
        (fun _ _ => True) BhonHdr)
    (hReveal : ∀ {Γ' : List (Ty SrcS)}
      (hE : Expr SrcOO Γ' (@prngBucketHsTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
      (ctxE : Expr SrcOO Γ' (cGsTy (@prngVpTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)))
      (pE : Expr SrcOO Γ' .bool)
      (vpE : Expr SrcOO Γ' (@prngVpTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
      {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧
        ExprOps (fun _ => False) pE ∧ ExprOps (fun _ => False) vpE) →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ')) ∧
        HsPre ((compilePureAuxExpr M hE).eval ρ) ∧
        GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK ((compilePureAuxExpr M ctxE).eval ρ) ∧
        VpPre ((compilePureAuxExpr M vpE).eval ρ) ∧
        exprFitsW w enc (compilePureAuxExpr M hE) ρ ∧
        exprFitsW w enc (compilePureAuxExpr M ctxE) ρ ∧
        exprFitsW w enc (compilePureAuxExpr M pE) ρ ∧
        exprFitsW w enc (compilePureAuxExpr M vpE) ρ) →
      SessOK w enc A Wd P'
        (liftReC C K Dh encPt encT decT lam I hw0
          (compilePureAuxComp M (prngBucketRevealSplitC tL par gMain hE ctxE pE vpE)))
        (fun _ y => HsPre y.2 ∧ ∀ ps, y.1 = some ps → PsOK ps) Breveal)
    (hRecvOut : ∀ es0 res,
      RecvOutPost (I := I) M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK es0 res →
      (∀ rr, res.1 = some rr → RrOK rr) ∧
      GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK res.2.1 ∧
      HsPost res.2.2.1)
    (hBtr : (BstartSend + max BdefE BfsSend) ≤ Bstep)
    (hBdl : (used * (B_eqT + B_eqE) + (B_sr + B_fr) + B_cm + B_eqM) ≤ Bstep)
    (hBij : (used * (B_eqT + B_eqE) + (B_sr + B_fr) + max B_cm B_inj + BhonHdr) ≤ Bstep) (hBcr : Breveal ≤ Bstep)
    (hBdf : (2 * (used * (B_eqT + B_eqE)) + B_eqT + (B_sr + B_fr) + max B_cm B_inj) ≤ Bstep) :
    let redEsT := @prngBucketRedEsTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
    let qdfT := ckaSMQDF KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
    let R := redPRNGAuthDFPaperBucketSplitProgGen (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lamI) (defaultE := defaultE)
      (sampKR := sKR) (sampKC := sKC) (sampCCoins := sCC) (sampI := sI) (sampK := sK)
      L B Δcka Δbucket qep maxSkip tL par gMain t0
    SessOK w enc A Wd
      (fun ρ : Env (mapCtx M.fSort auxT [redEsT, qdfT]) =>
        GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (envHd ρ).1.1 ∧
        HsPre (envHd ρ).1.2.1 ∧
        (∀ e, (envHd ρ).2 = some e → e < 2 ^ 60) ∧
        ShiftedPolyQOK M MsgOK HdrCtOK (envHd (envTl ρ)) ∧
        AuxOK (envHd (envTl (envTl ρ))))
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M R.handle))
      (fun _ y =>
        ShiftedPolyROK M CtOK RrOK PsOK y.1 ∧
        GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1.1 ∧
        HsPost y.2.1.2.1 ∧
        (∀ e, y.2.2 = some e → e < 2 ^ 60))
      Bstep := by
  intro redEsT qdfT R
  let hk : HooksC SrcOO SrcII (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs)
      (@prngBucketHsTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) :=
    hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0
  let cfg : ConfigEC SrcOO := bucketParPaperAuthCfgEC Δbucket tL par
  have hVpMono : ∀ v, VpPre v → VpPost v :=
    fun v hv => hSendHk.vpMid_post v (hSendHk.vpPre_mid v hv)
  have hMono0 : ∀ s, GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK s →
      GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK s :=
    fun _ hs => hs.mono le_rfl (Nat.le_succ _) le_rfl (Nat.le_add_right used 2) hVpMono
  have hMono1 : ∀ s, GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpPre RecOK s →
      GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK s :=
    fun _ hs => hs.mono le_rfl (Nat.le_succ _) le_rfl (Nat.le_succ (used + 1)) hVpMono
  have hHsMono : ∀ h, HsPre h → HsPost h := hSendHk.hs_mono
  dsimp only [R, redPRNGAuthDFPaperBucketSplitProgGen]
  refine sessOK_le (Nat.zero_add Bstep).le ?_
  paux_bind M, (fun ρ tup =>
    (ShiftedPolyQOK M MsgOK HdrCtOK tup.2.2 ∧ AuxOK (envHd (envTl (envTl ρ)))) ∧
    GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK tup.1.1 ∧
    HsPre tup.1.2.1 ∧
    (∀ e, tup.2.1 = some e → e < 2 ^ 60))
  · paux_ret M; paux_noOps M
    · es_no_ops
    · exact fun _ _ _ => ⟨trivial, trivial, trivial⟩
    · intro ρ hp _
      rcases ρ with _ | ⟨st, _ | ⟨qv, r⟩⟩
      simp only [envHd_cons, envTl_cons] at hp
      eval_env_proj
      exact ⟨⟨hp.2.2.2.1, hp.2.2.2.2⟩, hp.1, hp.2.1, hp.2.2.1⟩
  · refine sessOK_le (Nat.zero_add _).le ?_
    paux_caseSum M,
      (fun _ q0 => ShiftedPolyQOK M MsgOK HdrCtOK q0),
      (fun _ qb => ShiftedPolyQOK M MsgOK HdrCtOK (.inl qb)),
      (fun _ xdf => ShiftedPolyQOK M MsgOK HdrCtOK (.inr xdf)),
      (fun _ _ _ h => h), (fun _ _ _ h => h)
    · paux_noOps M; es_no_ops; exact fun _ _ _ => trivial
      intro ρ hp _; rcases ρ with _ | ⟨tup, _⟩; exact hp.2.1.1
    · refine sessOK_le (Nat.zero_add _).le ?_
      paux_caseSum M,
        (fun _ qb => ShiftedPolyQOK M MsgOK HdrCtOK (.inl qb)),
        (fun _ q4 => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl q4))),
        (fun _ p0 => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inr p0))),
        (fun _ _ _ h => h), (fun _ _ _ h => h)
      · paux_noOps M; es_no_ops; exact fun _ _ _ => trivial
        intro ρ hp _; rcases ρ with _ | ⟨_, _⟩; exact hp.2
      · refine sessOK_le (Nat.zero_add _).le ?_
        paux_caseSum M,
          (fun _ q4 => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl q4))),
          (fun _ q3 => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl (.inl q3)))),
          (fun _ xij => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl (.inr xij)))),
          (fun _ _ _ h => h), (fun _ _ _ h => h)
        · paux_noOps M; es_no_ops; exact fun _ _ _ => trivial
          intro ρ hp _; rcases ρ with _ | ⟨_, _⟩; exact hp.2
        · refine sessOK_le (Nat.zero_add _).le ?_
          paux_caseSum M,
            (fun _ q3 => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl (.inl q3)))),
            (fun _ q2 => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl (.inl (.inl q2))))),
            (fun _ xdl => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl (.inl (.inr xdl))))),
            (fun _ _ _ h => h), (fun _ _ _ h => h)
          · paux_noOps M; es_no_ops; exact fun _ _ _ => trivial
            intro ρ hp _; rcases ρ with _ | ⟨_, _⟩; exact hp.2
          · refine sessOK_le (Nat.zero_add _).le ?_
            paux_caseSum M,
              (fun _ q2 => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl (.inl (.inl q2))))),
              (fun _ xtr => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl (.inl (.inl (.inl xtr)))))),
              (fun _ xch => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl (.inl (.inl (.inr xch)))))),
              (fun _ _ _ h => h), (fun _ _ _ h => h)
            · paux_noOps M; es_no_ops; exact fun _ _ _ => trivial
              intro ρ hp _; rcases ρ with _ | ⟨_, _⟩; exact hp.2
            · -- **Arm 1: `.tr`** (`vSendC_step_sessOK` + `cEpMgmtE` + `cRecordE`)
              refine sessOK_le ((Nat.zero_add _).le.trans hBtr) ?_
              paux_bind M, (fun _ x => MsgOK x.2.1)
              · paux_ret M; paux_noOps M
                · es_no_ops
                · exact fun _ _ _ => trivial
                · intro ρ hp _; rcases ρ with _ | ⟨x, _⟩; exact hp.2
              · refine sessOK_le (Nat.zero_add _).le ?_
                paux_ite M, (fun _ _ => True)
                · paux_noOps M
                  · es_no_ops
                  · exact fun _ _ _ => exprFitsW_orE trivial trivial
                  · exact fun _ _ _ => trivial
                · refine sessOK_le (Nat.zero_le _) ?_
                  paux_ret M; paux_noOps M
                  · es_no_ops
                  · exact fun _ _ _ => ⟨trivial, trivial, trivial⟩
                  · intro ρ hp _
                    eval_env_proj
                    exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.1.1.1.1.2.2.1,
                      hHsMono _ hp.1.1.1.1.1.1.1.2.2.2.1,
                      hp.1.1.1.1.1.1.1.2.2.2.2⟩
                · refine sessOK_le (Nat.zero_add _).le ?_
                  paux_caseOpt M,
                    (fun _ o => ∀ s1, o = some s1 → GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpPre RecOK s1),
                    (fun _ s1 =>
                      GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpPre RecOK s1),
                    (fun _ _ _ h => h _ rfl)
                  · paux_noOps M
                    · exact exprOps_false_cEpMgmtE (2 + Δcka) qep trivial trivial (by es_no_ops)
                    · intro ρ hp _
                      exact exprFitsW_cEpMgmtE M (2 + Δcka) qep _ _ _ ρ trivial trivial (exprFitsW_isSomeE trivial)
                        (by eval_env_proj; exact hp.1.1.1.1.1.1.1.2.2.1)
                        h2Fit hQepFit hEp1Fit hEpDFit hU1Fit
                    · intro ρ hp _ s1 hs1
                      exact (gsOK_cEpMgmtE M (2 + Δcka) qep hQepCap
                        (esG (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
                        (.fst (.var .zero))
                        (isSomeE (.snd (.snd (.var .zero)))) ρ
                        (by eval_env_proj; exact hp.1.1.1.1.1.1.1.2.2.1) s1 hs1).1
                  · refine sessOK_le (Nat.zero_le _) ?_
                    paux_ret M; paux_noOps M
                    · es_no_ops
                    · exact fun _ _ _ => ⟨trivial, trivial, trivial⟩
                    · intro ρ hp _
                      eval_env_proj
                      exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.1.1.1.1.1.2.2.1,
                        hHsMono _ hp.1.1.1.1.1.1.1.1.2.2.2.1,
                        hp.1.1.1.1.1.1.1.1.2.2.2.2⟩
                  · refine sessOK_le (Nat.add_zero _).le ?_
                    paux_bind M, (fun _ y =>
                      HsPost y.2 ∧
                      ∀ st' hc, y.1 = some (st', hc) → VpPost st' ∧ CtOK hc)
                    · refine vSendC_step_sessOK (I := I) M hk
                        hSendHk h2Fit hEp1Fit
                        (esH (.fst Expr.v7))
                        Expr.v0
                        (.fst Expr.v1)
                        (pGet (cGsSt Expr.v0) (.fst Expr.v1))
                        (.fst (.snd Expr.v1))
                        .none
                        (.snd (.snd Expr.v1))
                        ?_
                        ⟨by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops,
                          by es_no_ops, by es_no_ops, by es_no_ops⟩
                      intro ρ hp _
                      refine ⟨?_, ?_, ?_, ?_, ?_,
                        trivial, trivial, trivial, exprFitsW_pGet trivial trivial,
                        trivial, trivial, trivial⟩
                      · eval_env_proj; exact hp.1.1.1.1.1.1.1.1.2.1.2
                      · eval_env_proj; exact hp.1.1.1.1.1.1.1.1.2.2.2.1
                      · eval_env_proj; exact hp.2
                      · eval_env_proj; exact hp.2.vpP (envHd (envTl ρ)).1
                      · eval_env_proj; exact hp.1.1.2
                    · refine sessOK_le (Nat.zero_add 0).le ?_
                      paux_caseOpt M, (fun ρ o => o = (envHd ρ).1),
                        (fun ρ sc => (envHd ρ).1 = some sc), (fun _ _ _ h => h.symm)
                      · paux_noOps M
                        · es_no_ops
                        · exact fun _ _ _ => trivial
                        · exact fun _ _ _ => by eval_env_proj
                      · paux_ret M; paux_noOps M
                        · es_no_ops
                        · exact fun _ _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
                        · intro ρ hp _
                          eval_env_proj
                          exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.1.1.1.1.1.1.1.2.2.1, hp.1.2.1,
                            hp.1.1.1.1.1.1.1.1.1.1.2.2.2.2⟩
                      · paux_ret M; paux_noOps M
                        · exact ⟨trivial, ⟨exprOps_false_cRecordE L (2 + Δcka) (by es_no_ops) (by es_no_ops)
                              (by es_no_ops) (by es_no_ops) (by es_no_ops),
                              trivial, trivial⟩,
                            trivial⟩
                        · intro ρ hp _
                          refine ⟨trivial, ⟨exprFitsW_cRecordE (ρ := ρ) (idxCap := idxCap) (maxAccCap := maxAccCap)
                                (VpOK := VpPre) (RecOK := RecOK)
                                M L (2 + Δcka) Expr.v2 (.fst Expr.v3) (.fst Expr.v0)
                                (.pair (.pair (.fst Expr.v3) (.pair (pGet (cGsEpoch Expr.v2) (.fst Expr.v3))
                                      (.add (pGet (cGsIdx Expr.v2) (.fst Expr.v3)) (.nat 1))))
                                  (.pair (.fst (.snd Expr.v3)) (.snd Expr.v0)))
                                (.bool false)
                                trivial trivial trivial
                              ⟨⟨trivial, exprFitsW_pGet trivial trivial,
                                ⟨exprFitsW_pGet trivial trivial, h1Fit, ?_⟩⟩,
                                trivial, trivial⟩
                              trivial ?_ hEpDFit hU2Fit,
                              trivial, trivial⟩,
                            trivial⟩
                          · eval_env_proj
                            exact fits_mono (Nat.succ_le_succ (hp.1.1.2.idxP (envHd (envTl (envTl (envTl ρ)))).1))
                              hIdx1Fit
                          · eval_env_proj; exact hp.1.1.2
                        · intro ρ hp _
                          refine ⟨?_, gsOK_cRecordE (ρ := ρ) (VpOK := VpPre) M L (2 + Δcka)
                              Expr.v2 (.fst Expr.v3) (.fst Expr.v0)
                              (.pair (.pair (.fst Expr.v3) (.pair (pGet (cGsEpoch Expr.v2) (.fst Expr.v3))
                                    (.add (pGet (cGsIdx Expr.v2) (.fst Expr.v3)) (.nat 1))))
                                (.pair (.fst (.snd Expr.v3)) (.snd Expr.v0)))
                              (.bool false) ?_
                              hVpMono (Nat.le_add_right _ 1) ?_ ?_ ?_ ?_ ?_,
                            by eval_env_proj; exact hp.1.2.1,
                            by eval_env_proj; exact hp.1.1.1.1.1.1.1.1.1.1.2.2.2.2⟩
                          · eval_env_proj
                            intro hc' hEq; cases Option.some.inj hEq
                            exact (hp.1.2.2 (envHd ρ).1 (envHd ρ).2 hp.2).2
                          · eval_env_proj; exact hp.1.1.2
                          · eval_env_proj; exact (hp.1.2.2 (envHd ρ).1 (envHd ρ).2 hp.2).1
                          · eval_env_proj
                            exact hRec _ _ _ _ _ (hp.1.1.2.epP (envHd (envTl (envTl (envTl ρ)))).1)
                              (Nat.succ_le_succ (hp.1.1.2.idxP (envHd (envTl (envTl (envTl ρ)))).1))
                              hp.1.1.1.1.2
                              (hp.1.2.2 (envHd ρ).1 (envHd ρ).2 hp.2).2
                          · eval_env_proj
                            exact hp.1.1.2.epP (envHd (envTl (envTl (envTl ρ)))).1
                          · eval_env_proj
                            exact Nat.succ_le_succ (hp.1.1.2.idxP (envHd (envTl (envTl (envTl ρ)))).1)
                          · eval_env_proj
                            exact Nat.le_trans
                              (Nat.succ_le_succ (hp.1.1.2.idxP (envHd (envTl (envTl (envTl ρ)))).1))
                              hIdxMa
            · -- **Arm 2: `.ch`** (`0` dynamic work!)
              refine sessOK_le (Nat.zero_le _) ?_
              paux_ret M; paux_noOps M
              · es_no_ops
              · exact fun _ _ _ => ⟨trivial, trivial, trivial⟩
              · intro ρ hp _
                eval_env_proj
                exact ⟨(fun _ h => nomatch h), hMono0 _ hp.1.1.1.1.1.2.2.1, hHsMono _ hp.1.1.1.1.1.2.2.2.1,
                  hp.1.1.1.1.1.2.2.2.2⟩
          · -- **Arm 3: `.dl`** (`deliverEC_step_sessOK`)
            refine sessOK_le ((Nat.add_zero _).le.trans hBdl) ?_
            paux_bind M, (fun ρ res =>
              RecvOutPost (I := I) M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK
                (envHd (envTl (envTl (envTl (envTl ρ))))).1 res)
            · exact deliverEC_step_sessOK (I := I) M hk L maxSkip cfg
                h2Fit hL1Fit hEpFit hMaxAccSkipFit hRecvHk hRecvOps
                (fun ρ hp => by
                  rcases ρ with _ | ⟨xdl, _ | ⟨q3, _ | ⟨q4, _ | ⟨qb, _ | ⟨tup, _ |
                    ⟨st0, _ | ⟨qv0, _ | ⟨aux, _⟩⟩⟩⟩⟩⟩⟩⟩
                  exact hp.1.1.1.1.2.1.2)
                (.fst Expr.v4) Expr.v0
                (esVal := fun ρ => (envHd (envTl (envTl (envTl (envTl ρ))))).1)
                trivial trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)
                (fun ρ hp _ => by
                  rcases ρ with _ | ⟨xdl, _ | ⟨q3, _ | ⟨q4, _ | ⟨qb, _ | ⟨tup, _⟩⟩⟩⟩⟩
                  exact ⟨rfl, hp.1.1.1.1.2.2.1, hp.1.1.1.1.2.2.2.1, hp.2⟩)
            · paux_ret M; paux_noOps M
              · es_no_ops
              · exact fun _ _ _ => ⟨trivial, trivial, trivial⟩
              · intro ρ hp _
                rcases ρ with _ | ⟨res, _ | ⟨xdl, _ | ⟨q3, _ | ⟨q4, _ | ⟨qb, _ | ⟨tup, _⟩⟩⟩⟩⟩⟩
                have hOut := hRecvOut _ _ hp.2
                exact ⟨hOut.1, hOut.2.1, hOut.2.2, hp.1.1.1.1.1.2.2.2.2⟩
        · -- **Arm 4: `.ij`** (`injectEC_step_sessOK` + `hHonestHdr` inside `winEp'`)
          refine sessOK_le hBij ?_
          paux_bind M, (fun ρ res =>
            RecvOutPost (I := I) M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK
              (envHd (envTl (envTl (envTl ρ)))).1 res)
          · exact injectEC_step_sessOK (I := I) M hk L (2 + Δcka) qep cfg
              h2Fit hL1Fit hEpFit hEpDFit hQep1Fit hRecvHk hRecvOps hInjFull
              (fun ρ hp => by
                eval_env_proj
                exact hp.1.1.1.2.1.2)
              (.fst Expr.v3) Expr.v0
              (esVal := fun ρ => (envHd (envTl (envTl (envTl ρ)))).1)
              trivial trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)
              (fun ρ hp _ => by
                eval_env_proj
                exact ⟨trivial, hp.1.1.1.2.2.1, hp.1.1.1.2.2.2.1, hp.2⟩)
          · paux_ret M
            apply SessOK.conseq
            swap
            · exact fun _ h => h
            · apply liftReE_pair
              · exact pureAux_of_noOps (w := w) (I := I) (enc := enc) M _ (by es_no_ops)
                  (fun _ _ _ => trivial)
                  (fun _ _ _ => rfl)
              · apply liftReE_pair
                · exact pureAux_of_noOps (w := w) (I := I) (enc := enc) M _ (by es_no_ops)
                    (fun _ _ _ => trivial)
                    (fun _ _ _ => rfl)
                · apply liftReE_ite (Bc := 0 + (0 + (0 + BhonHdr))) (Bbody := 0)
                    (Q := fun _ y => ∀ e, y = some e → e < 2 ^ 60)
                  · apply liftReE_and (Qa := fun _ _ => True) (Qb := fun _ _ => True)
                    · exact pureAux_of_noOps (w := w) (I := I) (enc := enc) M _ (by es_no_ops)
                        (fun _ _ _ => ⟨trivial, trivial⟩)
                        (fun _ _ _ => trivial)
                    · apply liftReE_orE_ok M (liftReE_bool _ gMain)
                      refine (liftReE_and (Qa := fun _ _ => True) (B₁ := 0) (B₂ := BhonHdr)
                        ?_ (liftReE_not (Qa := fun _ _ => True) ?_)).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) le_rfl
                      · exact pureAux_of_noOps (w := w) (I := I) (enc := enc) M _ (by es_no_ops)
                          (fun ρ hp _ => by
                            have hGs0 := hp.1.1.1.1.2.2.1
                            have hv := hGs0.vpP (envHd (envTl ρ)).1
                            refine ⟨trivial, exprFitsW_pGet trivial trivial, h1Fit, ?_⟩
                            dsimp only [vpTcurNat, vpTcur, esG, cGsSt, pGet,
                              Expr.v0, Expr.v1, Expr.v4, compilePureAuxExpr, Expr.eval, mapVarAux]
                            simp only [env_get_zero, env_get_succ, envHd_cons]
                            exact fits_mono (Nat.succ_le_succ (hVpTcur _ hv)) hIdx1Fit)
                          (fun _ _ _ => trivial)
                      · exact hHonestHdr (esH (.fst .v4)) (.fst (.snd .v1))
                          (fun ρ hp => by
                            eval_env_proj
                            exact hp.1.1.1.1.2.1.2)
                          (by es_no_ops) (by es_no_ops)
                          (fun _ _ _ => ⟨trivial, trivial⟩)
                  · exact pureAux_of_noOps (w := w) (I := I) (enc := enc) M _ (by es_no_ops)
                      (fun _ _ _ => trivial)
                      (fun ρ hp _ e he => by
                        eval_env_proj_at he
                        cases Option.some.inj he
                        exact hHdrEp (envHd (envTl ρ)).2 hp.1.2)
                  · exact pureAux_of_noOps (w := w) (I := I) (enc := enc) M _ (by es_no_ops)
                      (fun _ _ _ => trivial)
                      (fun ρ hp _ e he => by
                        eval_env_proj_at he
                        exact hp.1.1.1.1.2.2.2.2 e he)
            · intro ρ y hp hy
              rcases hy with ⟨hy1, hy21, hy22⟩
              have hOut := hRecvOut _ _ hp.2
              eval_env_proj_at hy1
              eval_env_proj_at hy21
              rw [← hy1, ← hy21]
              exact ⟨hOut.1, hOut.2.1, hOut.2.2, hy22⟩
            · omega
      · -- **Arm 5: `.cr`** (`cCorrAllowedPaperE` + `prngBucketRevealSplitC` + `cAfterCorrE`)
        refine sessOK_le ((Nat.zero_add _).le.trans hBcr) ?_
        paux_ite M, (fun _ _ => True)
        · paux_noOps M
          · exact ⟨trivial, trivial, trivial, trivial, exprOps_false_cCorrAllowedPaperE L trivial trivial⟩
          · exact fun ρ _ _ => exprFitsW_orE trivial (exprFitsW_orE trivial
              (exprFitsW_cCorrAllowedPaperE M L hLFit _ _ ρ trivial trivial))
          · exact fun _ _ _ => trivial
        · refine sessOK_le (Nat.zero_le _) ?_
          paux_ret M; paux_noOps M
          · es_no_ops
          · exact fun _ _ _ => ⟨trivial, trivial, trivial⟩
          · intro ρ hp _
            eval_env_proj
            exact ⟨(fun _ h => nomatch h), hMono0 _ hp.1.1.1.2.2.1, hHsMono _ hp.1.1.1.2.2.2.1, hp.1.1.1.2.2.2.2⟩
        · refine sessOK_le (Nat.add_zero _).le ?_
          paux_bind M, (fun _ y => HsPre y.2 ∧ ∀ ps, y.1 = some ps → PsOK ps)
          · exact hReveal (esH (.fst Expr.v2)) (esG (.fst Expr.v2)) Expr.v0
              (pGet (cGsSt (esG (.fst Expr.v2))) Expr.v0)
              ⟨by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops⟩
              (fun ρ hp _ => by
                eval_env_proj
                exact ⟨hp.1.1.1.2.1.2, hp.1.1.1.2.2.2.1, hp.1.1.1.2.2.1, hp.1.1.1.2.2.1.vpP (envHd ρ),
                  trivial, trivial, trivial, exprFitsW_pGet trivial trivial⟩)
          · refine sessOK_le (Nat.zero_add 0).le ?_
            paux_caseOpt M, (fun ρ o => o = (envHd ρ).1), (fun ρ ps => (envHd ρ).1 = some ps),
              (fun _ _ _ h => h.symm)
            · paux_noOps M
              · es_no_ops
              · exact fun _ _ _ => trivial
              · exact fun _ _ _ => by eval_env_proj
            · paux_ret M; paux_noOps M
              · es_no_ops
              · exact fun _ _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
              · intro ρ hp _
                eval_env_proj
                exact ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.1.1.2.2.1, hHsMono _ hp.1.2.1,
                  hp.1.1.1.1.1.2.2.2.2⟩
            · paux_ret M; paux_noOps M
              · exact ⟨trivial, ⟨exprOps_false_cAfterCorrE L trivial trivial, trivial, trivial⟩,
                  trivial⟩
              · intro ρ hp _
                exact ⟨trivial, ⟨exprFitsW_cAfterCorrE M L hLFit hU1Fit (esG (.fst Expr.v4)) Expr.v2 ρ
                    (by eval_env_proj; exact hp.1.1.1.1.1.2.2.1)
                    trivial trivial,
                    trivial, trivial⟩,
                  trivial⟩
              · intro ρ hp _
                refine ⟨?_, hMono1 _ (gsOK_cAfterCorrE M L (esG (.fst Expr.v4)) Expr.v2 _
                    (by eval_env_proj; exact hp.1.1.1.1.1.2.2.1)),
                  by eval_env_proj; exact hHsMono _ hp.1.2.1,
                  by eval_env_proj; exact hp.1.1.1.1.1.2.2.2.2⟩
                eval_env_proj
                intro ps' hEq; cases Option.some.inj hEq; exact hp.1.2.2 (envHd ρ) hp.2
    · -- **Arm 6: `.df`** (`deliverForgeEC_step_sessOK` + op-free `winEp'` tracker)
      refine sessOK_le ((Nat.add_zero _).le.trans hBdf) ?_
      paux_bind M, (fun ρ res =>
        RecvOutPost (I := I) M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK
          (envHd (envTl ρ)).1 res)
      · exact deliverForgeEC_step_sessOK (I := I) M hk L (2 + Δcka) qep cfg
          h2Fit hL1Fit hEpFit hEpDFit hQep1Fit hRecvHk hRecvOps hInjFull
          (fun ρ hp => by
            rcases ρ with _ | ⟨xdf, _ | ⟨tup, _ | ⟨st0, _ | ⟨qv0, _ | ⟨aux, _⟩⟩⟩⟩⟩
            exact hp.1.2.1.2)
          (.fst Expr.v1) Expr.v0
          (esVal := fun ρ => (envHd (envTl ρ)).1)
          trivial trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)
          (fun ρ hp _ => by
            rcases ρ with _ | ⟨xdf, _ | ⟨tup, _⟩⟩
            exact ⟨rfl, hp.1.2.2.1, hp.1.2.2.2.1, hp.2.1, hp.2.2⟩)
      · paux_ret M; paux_noOps M
        · es_no_ops
        · intro _ _ _
          refine ⟨trivial, trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, ?_⟩⟩
          split <;> exact trivial
        · intro ρ hp _
          rcases ρ with _ | ⟨res, _ | ⟨xdf, _ | ⟨tup, _⟩⟩⟩
          have hOut := hRecvOut _ _ hp.2
          refine ⟨hOut.1, hOut.2.1, hOut.2.2, ?_⟩
          intro e he
          eval_env_proj_at he
          split_ifs at he
          · cases Option.some.inj he
            exact hHdrEp xdf.2.2 hp.1.2.2
          · exact hp.1.1.2.2.2.2 e he

end PolymorphicBucketDispatcher

section ConcreteBucketHooks

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Step-`j` `SendHooksStepSOK` on `hooksPRNGBucketSplitPaperC (q + 1) B0 4 (qep_c + 1) tL par
gMain t0` advancing `BucketHsOK (2 * q + 6) (j + 1) → BucketHsOK (2 * q + 6) (j + 2)` and
`VpPre → VpPost := PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps)`. -/
theorem prngBucketSendHooksStep_step {qep_c t0 j : ℕ} {tL : Option ℕ} {par gMain : Bool}
    {CtxOK : (mapTy (fSortCKA ℓ Pt)
      (cGsTy (@prngVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))).denote → Prop}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hq : q < 2 ^ 40) (hj : j < q)
    (ht0 : Fits w t0) (htH : Fits w (healEpoch tL)) (htL : ∀ x, tL = some x → Fits w x ∧ Fits w 4 ∧ Fits w (x + 4))
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64))
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) (B0 : ℕ) (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B0) :
    SendHooksStepSOK (w := w) (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) (enc := aEnc ℓ Pt)
      (A := prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
        (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
      (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (hooksPRNGBucketSplitPaperC (q + 1) B0 4 (qep_c + 1) tL par gMain t0)
      (fun aux => aux = (idOf .A, idOf .B))
      (BucketHsOK (2 * q + 6) (j + 1))
      (BucketHsOK (2 * q + 6) (j + 2))
      CtxOK
      (PrngVpInv j j (j * maxForwardJumps))
      (PrngVpInv (j + 1) j (j * maxForwardJumps))
      (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
      (prngSendMsgOK ℓ) (prngSendCtOK ℓ (2 * q + 6)) (2 * q + 6)
      (prngBucketBstartSend (q + 1)) (120000 * ℓ + 330000000) 65000 := by
  have hHeads := prngFitsBytesHeads_of_slotHeadroom hSlot
  obtain ⟨hStart, hFs, hDef⟩ :=
    prngBucketSplitSendHooksSOK_opCap (n := n) (pos_of_ge64 hw64) hw64 hw192 hPt hfin
      idOf B0 (q + 1) B0 4 (qep_c + 1) (2 * q + 6) (j + 1) j j (j * maxForwardJumps)
      tL par gMain t0
      (fits_of_lt64 hw64 (by norm_num))
      (fits_of_lt64 hw64 (by omega))
      (fits_of_lt64 hw64 (by omega))
      ht0 htH htL hB0 hB (by omega) (by omega) hHeads
  have hjEp : j ≤ 2 * q + 6 :=
    Nat.le_trans (Nat.le_of_lt hj) (Nat.le_trans (Nat.le_mul_of_pos_left q (by decide)) (Nat.le_add_right _ 6))
  have hSkMono : j * maxForwardJumps ≤ (j + 1) * maxForwardJumps :=
    Nat.mul_le_mul_right maxForwardJumps (Nat.le_succ j)
  refine
    { hs_mono := fun _ hh => hh.mono le_rfl (Nat.le_succ _)
      vpPre_mid := fun _ hv => hv.mono (Nat.le_succ _) le_rfl le_rfl
      vpMid_post := fun _ hv => hv.mono le_rfl (Nat.le_succ _) hSkMono
      vpPre_tcur := fun _ hv => Nat.le_trans hv.tcur_le hjEp
      vpMid_tcur := fun _ hv => Nat.le_trans hv.tcur_le (Nat.succ_le_succ hjEp)
      startSend_ok := by
        intro Γ hE ctxE pE tE γvE σE rE s0E P hNo hPre
        exact hStart hE ctxE pE tE γvE σE rE s0E hNo fun ρ hp hρ =>
          let h := hPre ρ hp hρ
          ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      fsSend_ok := by
        intro Γ hE ctxE pE tE ssE hdrE mE pairE s1E P hNo hPre
        exact (hFs hE ctxE pE tE ssE hdrE mE pairE s1E ⟨hNo.1, hNo.2.2.2.2.1, hNo.2.2.2.2.2.1, hNo.2.2.2.2.2.2.1⟩
          fun ρ hp hρ =>
            let h := hPre ρ hp hρ
            ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
             h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
             h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩).conseq
          (fun _ h => h)
          (fun _ _ _ hy => ⟨hy.1, fun v' ct hEq =>
            let ⟨hvp, hct⟩ := hy.2 v' ct hEq
            ⟨hvp.mono le_rfl le_rfl hSkMono, hct⟩⟩)
          (prngBfsSendOpCap_le ℓ)
      defaultE_ok := hDef }

/-- Step-`j` `RecvHooksStepSOK` AND `BucketRecvHooksSOK` on
`hooksPRNGBucketSplitPaperC (q + 1) B0 4 (qep_c + 1) tL par gMain t0`, advancing
`BucketHsOK (2 * q + 6) (j + 1) → BucketHsOK (2 * q + 6) (j + 2)` and unifying `VpPost` to
`PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps)`. -/
theorem prngBucketRecvHooksStep_step {qep_c t0 j : ℕ} {tL : Option ℕ} {par gMain : Bool}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hq : q < 2 ^ 40) (hqep : qep_c ≤ q + 4) (hj : j < q)
    (ht0 : Fits w t0) (htH : Fits w (healEpoch tL)) (htL : ∀ x, tL = some x → Fits w x ∧ Fits w 4 ∧ Fits w (x + 4))
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64))
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    RecvHooksStepSOK (w := w) (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) (enc := aEnc ℓ Pt)
      (A := prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
        (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
      M (hooksPRNGBucketSplitPaperC (q + 1) B0 4 (qep_c + 1) tL par gMain t0)
      (2 * q + 6) j B0 (2 * j)
      (fun aux => aux = (idOf .A, idOf .B))
      (PrngVpInv j j (j * maxForwardJumps))
      (PrngVpInv (j + 1) j (j * maxForwardJumps))
      (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
      (BucketHsOK (2 * q + 6) (j + 1))
      (BucketHsOK (2 * q + 6) (j + 2))
      (prngRecOK ℓ (2 * q + 6)) (prngHdrCtOK ℓ n) (prngOutMsgOK ℓ n)
      (prngBucketBstartRecv (q + 1)) (489 * n + 64000 * ℓ + 158100000000) 0 ∧
    BucketRecvHooksSOK (ℓ := ℓ) (w := w) (n := n) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := pos_of_ge64 hw64)
      (A := prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
        (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
      idOf B0 (hooksPRNGBucketSplitPaperC (q + 1) B0 4 (qep_c + 1) tL par gMain t0)
      (2 * q + 6) B0 (j + 1) j j (j * maxForwardJumps)
      (prngBucketBstartRecv (q + 1)) (OuterDFPrngHooksSOK.prngBfsRecvOpCap ℓ w n) 0 4200000 := by
  have hLFit : Fits w (q + 1) := fits_of_lt64 hw64 (by omega)
  have hf1Fit : Fits w ((j + 1) + 1) := fits_of_lt64 hw64 (by omega)
  have hQep1Fit : Fits w ((qep_c + 1) + 1) := fits_of_lt64 hw64 (by omega)
  have hjEp : j ≤ 2 * q + 6 := by omega
  have hj1Ep : j + 1 ≤ 2 * q + 6 := by omega
  intro B0 M
  have ⟨hB0, hB⟩ := fit_maxAccSkip_pair (w := w) (q := q) hw64 hq
  have hHeads := prngFitsBytesHeads_of_slotHeadroom hSlot
  have raw := prngBucketSplitRecvHooksSOK_opCap (n := n) (pos_of_ge64 hw64) hw64 hw192 hPt hfin
    idOf B0 (q + 1) B0 4 (qep_c + 1) (2 * q + 6) B0 (j + 1) j j (j * maxForwardJumps)
    tL par gMain t0
    (fits_of_lt64 hw64 (by norm_num)) hLFit hf1Fit hQep1Fit ht0 htH htL hB0 hB hjEp le_rfl hHeads
  have hSkEq : j * maxForwardJumps + maxForwardJumps = (j + 1) * maxForwardJumps :=
    (Nat.succ_mul j maxForwardJumps).symm
  refine ⟨?_, raw⟩
  refine
    { hs_mono := fun _ hh => hh.mono le_rfl (Nat.le_succ _)
      vp_pre_mid := fun _ hv => hv.mono (Nat.le_succ _) le_rfl le_rfl
      vp_mid_post := fun _ hv =>
        hv.mono le_rfl (Nat.le_succ j) ( (Nat.le_add_right _ _).trans (Nat.le_of_eq hSkEq) )
      tcur_succ_le := fun _ hv => Nat.le_trans (Nat.succ_le_succ hv.tcur_le) hj1Ep
      startRecv_ok := by
        intro Γ' hE ctxE pE tE γE σE tnE P sVal cVal haux hh hctx _ ht hγ hσ htn hInv
        exact raw.startRecv_ok hE ctxE pE tE γE σE tnE haux hh (hctx <~T le_rfl) (ht <~T le_rfl) (hγ <~T le_rfl)
          (hσ <~T le_rfl)
          (htn <~T le_rfl)
          (fun ρ hp => ⟨(hInv ρ hp).1, (hInv ρ hp).2.2⟩)
      fsRecv_ok := by
        intro Γ' hE ctxE pE tE vE hdrE ctE recE P s1Val cVal haux hh _ _ _ hv hhdr hct _ hInv
        exact (raw.fsRecv_ok hE ctxE pE tE vE hdrE ctE recE haux hh hv hhdr hct hInv).conseq (fun _ h => h)
          (fun _ _ _ hy => ⟨hy.1, fun v' idx mOut hEq =>
            let ⟨hidx, hm, hvp⟩ := hy.2 v' idx mOut hEq
            ⟨hidx, hm, hvp.mono le_rfl (Nat.le_succ j) (Nat.le_of_eq hSkEq)⟩⟩)
          (prngBfsRecvOpCap_le_489n hw64)
      commit_ok := by
        intro Γ' hE s1E pE oldE newE P _ hh _ _ _ hnew
        exact (OuterDFPrngHooksSOK.prngCommitGen_sessOK idOf B0 hh hnew).conseq
          (fun _ h => h) (fun _ _ _ hy => ⟨hy.2, hy.1⟩) le_rfl }

end ConcreteBucketHooks

/-! ## §4. 6-Arm `prngBucketSplit_handle_core_sessOK` & `prngBucketSplit_kitSessTriple` (`#58`) -/

section BucketSplitHandleAndTriple

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sEnc" => aEnc ℓ Pt

omit [BitCodec Pt] [Inhabited Pt] in
private theorem recvOutPost_imp_bucket {idOf : Party → IdentityKey} {j : ℕ} (hq : q < 2 ^ 40)
    {es0 : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (@prngBucketEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))).denote}
    {res : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod (.opt (ckaRrTy (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
        (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
        (@prngBucketEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))).denote}
    (h : RecvOutPost (I := prngTargetIface ℓ Pt)
      (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
      (γvT := .base .γ) (svT := .opt (.base .sig)) (ssvT := .base .ss) (rsvT := .base .rs)
      (hsT := prngBucketHsTy)
      (2 * q + 6) j ((q + 1) * (maxForwardJumps + 1)) (2 * j)
      (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
      (BucketHsOK (2 * q + 6) (j + 2)) (prngRecOK ℓ (2 * q + 6)) (prngOutMsgOK ℓ n) es0 res) :
    (∀ rr, res.1 = some rr → PrngRrOK ℓ n rr) ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) ((q + 1) * (maxForwardJumps + 1)) (2 * (j + 1))
        (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
        (prngRecOK ℓ (2 * q + 6)) res.2.1 ∧
      BucketHsOK (2 * q + 6) (j + 2) res.2.2.1 := by
  have ⟨hEp60, hMa60⟩ := maxAcc_lt_pow60 hq
  refine ⟨fun rr hrr => ?_, h.1.mono le_rfl (Nat.le_succ j) le_rfl (Nat.mul_le_mul_left 2 (Nat.le_succ j))
      (fun _ hv => hv),
    h.2.1⟩
  rcases rr with ⟨⟩ | ⟨ep, i, mOut⟩
  · exact trivial
  · obtain ⟨hep, hi, hm⟩ := h.2.2.2.2.2 ep i mOut hrr
    exact ⟨lt_of_le_of_lt hep hEp60, lt_of_le_of_lt hi hMa60, fun m hmEq => (hm m hmEq).2⟩

omit [Inhabited Pt] in
/-- Unified 6-arm `SessOK` for `(redPRNGAuthDFPaperBucketSplitProg …).handle` at step `j < q`,
bounded uniformly by `prngBucketStepWork ℓ n q`. -/
theorem prngBucketSplit_handle_core_sessOK {qep_c t0 j : ℕ} {tL : Option ℕ} {par gMain : Bool}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40)
    (hqep : qep_c ≤ q + 4) (ht0 : t0 ≤ 2 * q + 8) (htH : healEpoch tL ≤ t0) (hj : j < q)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64))
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) (qVal : (fig8SrcQDFT ℓ Pt).denote) (hqPayload : PrngQueryPayloadOK ℓ n Pt qVal) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (prngSrcIface ℓ Pt) (Fig8DFG Pt ℓ)
        (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
        .unit .unit .bool .bool :=
      redPRNGAuthDFPaperBucketSplitProg (q + 1) B0 1 (qep_c + 1) maxForwardJumps tL par gMain t0
    SessOK (I := sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64))
      w (sEnc)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W
      (fun (ρ : Env [mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) prngBucketRedEsTy,
          fig8SrcQDFT ℓ Pt, .prod IdKey IdKey]) =>
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B0 (2 * j)
          (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)) (envHd ρ).1.1 ∧
        BucketHsOK (2 * q + 6) (j + 1) (envHd ρ).1.2.1 ∧
        (∀ e, (envHd ρ).2 = some e → e < 2 ^ 60) ∧
        envHd (envTl ρ) = qVal ∧
        envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64)
        (compilePureAuxComp M R.handle))
      (fun _ (y : ((fig8SrcRDFT ℓ Pt).prod
          (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) prngBucketRedEsTy)).denote) =>
        PrngRawOutOK ℓ n q Pt y.1 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) B0 (2 * (j + 1))
          (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
          (prngRecOK ℓ (2 * q + 6)) y.2.1.1 ∧
        BucketHsOK (2 * q + 6) (j + 2) y.2.1.2.1 ∧
        (∀ e, y.2.2 = some e → e < 2 ^ 60))
      (prngBucketStepWork ℓ n q) := by
  have h1Fit : Fits w 1 := fits_of_lt64 hw64 (by norm_num)
  have h2Fit : Fits w 2 := fits_of_lt64 hw64 (by norm_num)
  have hLFit : Fits w (q + 1) := fits_of_lt64 hw64 (by omega)
  have hL1Fit : Fits w (q + 1 + 1) := fits_of_lt64 hw64 (by omega)
  have hEpFit : Fits w (2 * q + 6) := fits_of_lt64 hw64 (by omega)
  have hEp1Fit : Fits w (2 * q + 6 + 1) := fits_of_lt64 hw64 (by omega)
  have hEpDFit : Fits w ((2 * q + 6) + (2 + 1)) := fits_of_lt64 hw64 (by omega)
  have hQepFit : Fits w (qep_c + 1) := fits_of_lt64 hw64 (by omega)
  have hQep1Fit : Fits w ((qep_c + 1) + 1) := fits_of_lt64 hw64 (by omega)
  have hU1Fit : Fits w (2 * j + 1) := fits_of_lt64 hw64 (by omega)
  have hU2Fit : Fits w (2 * j + 2) := fits_of_lt64 hw64 (by omega)
  have hIdx1Fit : Fits w (j + 1) := fits_of_lt64 hw64 (by omega)
  have ht0Fit : Fits w t0 := fits_of_lt64 hw64 (by omega)
  have htHFit : Fits w (healEpoch tL) := fits_of_lt64 hw64 (by omega)
  have htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w (3 + 1) ∧ Fits w (x + (3 + 1)) :=
    fun x hx => by
      rw [hx] at htH
      change x + 2 ≤ t0 at htH
      exact ⟨fits_of_lt64 hw64 (by omega), fits_of_lt64 hw64 (by norm_num), fits_of_lt64 hw64 (by omega)⟩
  have hQepCap : qep_c + 1 ≤ 2 * q + 6 := by omega
  have hjLe4 : j ≤ 2 * q + 4 := by omega
  have hjLt60 : j < 2 ^ 60 := by omega
  intro B0 M R
  have ⟨hB0, hB⟩ := fit_maxAccSkip_pair (w := w) (q := q) hw64 hq
  have hHeads := prngFitsBytesHeads_of_slotHeadroom hSlot
  have hops := prngOpCerts_opCap (n := n) (pos_of_ge64 hw64) hw64 hw192 hPt hfin idOf B0 B0 hB0 hB hHeads
  have hSendHk := prngBucketSendHooksStep_step (qep_c := qep_c) (t0 := t0) (j := j) (tL := tL)
    (par := par) (gMain := gMain)
    (CtxOK := GsOK M.fSort (2 * q + 6) j B0 (2 * j + 1)
      (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)))
    hw64 hw192 hq hj ht0Fit htHFit htLFit hSlot hPt hfin idOf B0 hB0 hB
  have ⟨hRecvHk, hBucketRecv⟩ := prngBucketRecvHooksStep_step (qep_c := qep_c) (t0 := t0) (j := j)
    (tL := tL) (par := par) (gMain := gMain) hw64 hw192 hq hqep hj ht0Fit htHFit htLFit hSlot hPt
    hfin idOf
  have hRecvOps := prngRecvOpSOK_step (n := n) hw64 hw192 hℓ hq hSlot hPt hfin idOf
  let Aop : AnsPred (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      (pos_of_ge64 hw64)) :=
    prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
  let Wdop := (sessDynKit hw64 hw192 RAMMacros.none hfin
    (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W
  have hInjFull : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
      (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      {P' : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ') → Prop},
      (∀ ρ, P' ρ → ρ.get (auxVar M.fSort (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B)) →
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w (sEnc) ρ → exprFitsW w (sEnc) (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ (qep_c + 1) + 1 ∧
        (compilePureAuxExpr M tE).eval ρ ≤ 2 * q + 6) →
      SessOK (I := sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
          (pos_of_ge64 hw64)) w (sEnc) Aop Wdop P'
        (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64)
          (compilePureAuxExpr M ((bucketParPaperAuthCfgEC (3 + 1) tL par).injectFullE tE)))
        (fun _ _ => True) 0 := by
    intro Γ' tE P' _ htNo htFit
    exact bucketParPaperAuthCfgEC_injectFullE_sessOK idOf B0 (3 + 1) tL par h2Fit htLFit
      (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M tE htNo
        (fun ρ hp hρ => (htFit ρ hp hρ).1) (fun _ _ _ => trivial))
  have hHonestHdr : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
      (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' prngBucketHsTy)
      (hdrE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ'
        (ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
          (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
      {P' : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ') → Prop},
      (∀ ρ, P' ρ → ρ.get (auxVar M.fSort (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B)) →
      ExprOps (fun _ => False) hE →
      ExprOps (fun _ => False) hdrE →
      (∀ ρ, P' ρ → EnvFitsW w (sEnc) ρ → exprFitsW w (sEnc) (compilePureAuxExpr M hE) ρ ∧
        exprFitsW w (sEnc) (compilePureAuxExpr M hdrE) ρ) →
      SessOK (I := sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
          (pos_of_ge64 hw64)) w (sEnc) Aop Wdop P'
        (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64)
          (compilePureAuxExpr M (isHonestHdrPRNGBucketE hE hdrE)))
        (fun _ _ => True) 3250000 := by
    intro Γ' hE hdrE P' hAux hhNo hhdrNo hFit
    exact isHonestHdrPRNGBucketE_sessOK (hw0 := pos_of_ge64 hw64) idOf B0 hAux
      (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M hE hhNo
        (fun ρ hp hρ => (hFit ρ hp hρ).1) (fun _ _ _ => trivial))
      (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M hdrE hhdrNo
        (fun ρ hp hρ => (hFit ρ hp hρ).2) (fun _ _ _ => trivial))
      hops.eqT
  have hReveal : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
      (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' prngBucketHsTy)
      (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (cGsTy prngVpTy))
      (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
      (vpE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' prngVpTy)
      {P' : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ') → Prop},
      (ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧
        ExprOps (fun _ => False) pE ∧ ExprOps (fun _ => False) vpE) →
      (∀ ρ, P' ρ → EnvFitsW w (sEnc) ρ → (ρ.get (auxVar M.fSort (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B)) ∧
        BucketHsOK (2 * q + 6) (j + 1) ((compilePureAuxExpr M hE).eval ρ) ∧
        GsOK M.fSort (2 * q + 6) j B0 (2 * j) (PrngVpInv j j (j * maxForwardJumps))
          (prngRecOK ℓ (2 * q + 6)) ((compilePureAuxExpr M ctxE).eval ρ) ∧
        PrngVpInv j j (j * maxForwardJumps) ((compilePureAuxExpr M vpE).eval ρ) ∧
        exprFitsW w (sEnc) (compilePureAuxExpr M hE) ρ ∧
        exprFitsW w (sEnc) (compilePureAuxExpr M ctxE) ρ ∧
        exprFitsW w (sEnc) (compilePureAuxExpr M pE) ρ ∧
        exprFitsW w (sEnc) (compilePureAuxExpr M vpE) ρ) →
      SessOK (I := sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
          (pos_of_ge64 hw64)) w (sEnc) Aop Wdop P'
        (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64)
          (compilePureAuxComp M (prngBucketRevealSplitC tL par gMain hE ctxE pE vpE)))
        (fun _ y => BucketHsOK (2 * q + 6) (j + 1) y.2 ∧ ∀ ps, y.1 = some ps → PrngPsOK ℓ q ps)
        4200000 := by
    intro Γ' hE ctxE pE vpE P' hNo hPre
    let P'' : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ') → Prop :=
      fun ρ => P' ρ ∧ EnvFitsW w (sEnc) ρ
    have hCall := hBucketRecv.reveal_ok (P := P'') hE ctxE pE vpE
      (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M hE hNo.1 (P := P'')
        (Q := fun _ h => BucketHsOK (2 * q + 6) (j + 1) h)
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.1)
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.1))
      (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M ctxE hNo.2.1 (P := P'')
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.1)
        (fun _ _ _ => trivial))
      (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M vpE hNo.2.2.2 (P := P'')
        (Q := fun _ vp => PrngVpInv j j (j * maxForwardJumps) vp)
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2)
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.1))
    refine sessOK_conseq_env hCall (fun _ _ _ _ ⟨hps, hhs⟩ => ⟨hhs, fun ps hEq => ?_⟩) le_rfl
    obtain ⟨vp, hvp, hsh⟩ := hps ps hEq
    have hvsEq : ps.2.2.1 = vp.2.2.1 := congrArg Prod.fst hsh.2
    have hvrEq : ps.2.2.2.1 = vp.2.2.2.1 := congrArg (fun x => x.2.1) hsh.2
    have htcEq : ps.2.2.2.2.2.2 = vp.2.2.2.2.2.2 := congrArg (fun x => x.2.2.2.2) hsh.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [htcEq]; exact hvp.tcur_le.trans hjLe4
    · intro k hk; rw [hvrEq]; rw [htcEq] at hk; exact hvp.vr_above k hk
    · intro ss hss; rw [hvsEq] at hss; exact lt_of_le_of_lt (hvp.vs_le ss hss) hjLt60
    · intro k _ rck ri sk hk
      rw [hvrEq] at hk
      have hr := hvp.vr_ok k (rck, (ri, sk)) hk
      exact ⟨hr.1, hr.2.2⟩
    · rw [htcEq, hvrEq]; exact hvp.sk_le.trans (mul_maxForwardJumps_le hj)
  have hMain := redPRNGAuthDFPaperBucketSplitProgGen_handle_sessOK
    (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) (enc := sEnc) (A := Aop) (Wd := Wdop)
    M (q + 1) B0 1 (3 + 1) (qep_c + 1) maxForwardJumps tL par gMain t0
    (RrOK := PrngRrOK ℓ n) (PsOK := PrngPsOK ℓ q)
    h1Fit h2Fit hLFit hL1Fit hEpFit hEp1Fit hEpDFit hQepFit hQep1Fit hU1Fit hU2Fit hIdx1Fit
    (fit_maxAccSkip_succ hw64 hq) hQepCap (idx_succ_le_maxAcc hj) (fun _ hv => hv.tcur_le) (fun _ hc => hc.1)
    (fun _ _ _ m ct _ _ hm hct => ⟨hm, hct⟩) hSendHk hRecvHk hRecvOps hInjFull hHonestHdr hReveal
    (fun es0 res hpost => recvOutPost_imp_bucket (idOf := idOf) (j := j) hq hpost)
    (prngBucketStepWork_send_le ℓ n q) (prngBucketStepWork_dl_le ℓ n hj) (prngBucketStepWork_ij_le ℓ n hj)
    (prngBucketStepWork_cr_le ℓ n q) (prngBucketStepWork_df_le ℓ n hj)
  dsimp only [R, redPRNGAuthDFPaperBucketSplitProg]
  refine hMain.conseq (fun ρ hp => ⟨hp.1, hp.2.1, hp.2.2.1, ?_, hp.2.2.2.2⟩)
    (fun _ y _ hy => ⟨?_, hy.2.1, hy.2.2.1, hy.2.2.2⟩) le_rfl
  · rw [hp.2.2.2.1]
    rcases qVal with (((((_ | _) | _) | _) | _) | _) <;> exact hqPayload
  · rcases y with ⟨(((((_ | _) | _) | _) | _) | _), _⟩ <;> exact hy.1

omit [Inhabited Pt] in
/-- **`KitSessTriple` for `compilePureAuxRed … (redPRNGAuthDFPaperBucketSplitProg …)`**, parametric
in `(xDI, xDS, xDF)` with explicit closed-form hypotheses `prngBucketInitWork q ≤ xDI`,
`prngBucketStepWork ℓ n q ≤ xDS`, `0 ≤ xDF` and **zero `RAMWidthOK` dependence** (only `hSlot`). -/
theorem prngBucketSplit_kitSessTriple {qep_c t0 xDI xDS xDF : ℕ} {tL : Option ℕ} {par gMain : Bool}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40)
    (hqep : qep_c ≤ q + 4) (ht0 : t0 ≤ 2 * q + 8) (htH : healEpoch tL ≤ t0)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64))
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) (hxDI : prngBucketInitWork q ≤ xDI) (hxDS : prngBucketStepWork ℓ n q ≤ xDS)
    (hxDF : 0 ≤ xDF) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let R := redPRNGAuthDFPaperBucketSplitProg (q + 1) B0 1 (qep_c + 1) maxForwardJumps tL par gMain t0
    KitSessTriple hw64 hw192 hfin
      (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
      (PrngBucketReach ℓ q Pt idOf)
      (outerDFQinOf Pt ℓ w n)
      (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
      q xDI xDS xDF := by
  have h2Fit : Fits w 2 := fits_of_lt64 hw64 (by norm_num)
  have hLFit : Fits w (q + 1) := fits_of_lt64 hw64 (by omega)
  have ht0Fit : Fits w t0 := fits_of_lt64 hw64 (by omega)
  have htHFit : Fits w (healEpoch tL) := fits_of_lt64 hw64 (by omega)
  have htL4 : ∀ x, tL = some x → Fits w x ∧ Fits w (3 + 1) ∧ Fits w (x + (3 + 1)) := fun x hx => by
    rw [hx] at htH
    change x + 2 ≤ t0 at htH
    exact ⟨fits_of_lt64 hw64 (by omega), fits_of_lt64 hw64 (by norm_num), fits_of_lt64 hw64 (by omega)⟩
  have htL3 : ∀ x, tL = some x → Fits w x ∧ Fits w (2 + 1) ∧ Fits w (x + (2 + 1)) := fun x hx => by
    rw [hx] at htH
    change x + 2 ≤ t0 at htH
    exact ⟨fits_of_lt64 hw64 (by omega), fits_of_lt64 hw64 (by norm_num), fits_of_lt64 hw64 (by omega)⟩
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  let cb := prngChalBnd_of_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (capChal := ckaPrngAnsCap) (pos_of_ge64 hw64) hw64 hw192
    (sessOpAnsCap ℓ) hfin hPt768
  have hcb : ∀ g x, (sessDynKit hw64 hw192 RAMMacros.none hfin
      (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W.q
      (.inr (.inr g)) x ≤ 4200000 := fun g x => (cb.ok g x).trans (by
        dsimp only [cb, prngChalBnd_of_opCap, ckaPrngAnsCap]; omega)
  intro B0 M R
  have ⟨hB0, hB⟩ := fit_maxAccSkip_pair (w := w) (q := q) hw64 hq
  have hHeads := prngFitsBytesHeads_of_slotHeadroom hSlot
  have hops := prngOpCerts_opCap (n := n) (pos_of_ge64 hw64) hw64 hw192 hPt hfin idOf B0 B0 hB0 hB hHeads
  refine
    { reachVal := fun k st hk hR => prngBucketReach_valFitsW hw64 hℓ hq hPt idOf k st hk hR, init := ?_, handle := ?_,
      fin := ?_ }
  · -- `init`: `560000 + (3250000 * (q + 1) + 33000000) ≤ prngBucketInitWork q ≤ xDI`
    have hInitEs := initPRNGBucketHybridEStateC_sessOK (hw0 := pos_of_ge64 hw64) hw64 idOf B0
      (q + 1) (3 + 1) tL par t0 h2Fit hLFit ht0Fit htHFit htL4
      (SsInitPost := shiftedSsInitPost) (RsInitPost := shiftedRsInitPost)
      (SsOK := fun ss => ss.2 ≤ 0)
      (RsOK := fun _ rs => rs.2.1 < 2 ^ 60 ∧ rs.2.2 = [])
      (RecOK := prngRecOK ℓ (2 * q + 6))
      0 0 B0
      (fun _ hss => Nat.le_of_eq hss)
      (fun rs hrs => ⟨by rw [hrs.1]; norm_num, hrs.2⟩)
      (Γ := [.unit]) (bE := .bool false)
      (P := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h)
      ((liftReE_bool _ false) <~T le_rfl)
      (BsBv256 := 6) le_rfl
      hops.lamI hops.ckaInitA hops.ckaInitB hops.prngUp hops.eqI hops.fsInitSender
      hops.fsInitReceiver
      (hcb .process) (hcb .challPrng) (hcb .challPrf) (hcb .corr)
    have hCoreInit : SessOK (I := sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt) (pos_of_ge64 hw64))
        w (sEnc)
        (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
        (sessDynKit hw64 hw192 RAMMacros.none hfin
          (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W
        (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
        (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64)
          (compilePureAuxComp M R.init))
        (fun _ y =>
          GsOK (fSortCKA ℓ Pt) 0 0 B0 0
            (PrngVpShape (fun ss => ss.2 ≤ 0) (fun _ rs => rs.2.1 < 2 ^ 60 ∧ rs.2.2 = []) 0)
            (prngRecOK ℓ (2 * q + 6)) y.2.1.1 ∧
          BucketHsOK 0 1 y.2.1.2.1 ∧
          y.2.2 = none)
        (3250000 * (q + 1) + 33000000) := by
      dsimp only [R, redPRNGAuthDFPaperBucketSplitProg, redPRNGAuthDFPaperBucketSplitProgGen]
      exact bucketSplitInitWrap_sessOK (I := prngTargetIface ℓ Pt) M _ hInitEs (prngBucketCoreInit_work_le q)
    have hFullInit := ckaDFCompilePureAuxRed_init_sessOK C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) idOf M.opMacro M.sampMacro M.queryMacro R
      (Pin := fun _ => True)
      (Qout := fun y => PrngBucketReach ℓ q Pt idOf q y.2)
      (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        hw64 hw192 RAMMacros.none idOf hfin _)
      hCoreInit
      (fun st hst => by
        refine ⟨le_rfl, rfl, ?_, ?_, fun e he => by rw [hst.2.2] at he; exact nomatch he⟩
        · dsimp only
          rw [Nat.sub_self]
          exact hst.1.mono (Nat.zero_le _) le_rfl le_rfl le_rfl (fun _ => prngVpInv_of_initShape)
        · dsimp only
          rw [Nat.sub_self]
          exact hst.2.1.mono (Nat.zero_le _) le_rfl)
    exact hFullInit <~ ((prngBucketFullInit_work_le q).trans hxDI)
  · -- `handle` at remaining fuel `k < q` (`j = q - (k + 1) < q`, `q - k = j + 1`)
    intro k hk qt hqt
    let j := q - (k + 1)
    have hj : j < q := sub_succ_lt hk
    have hj1 : q - k = j + 1 := sub_eq_sub_succ_add_one hk
    have hCoreH := prngBucketSplit_handle_core_sessOK (qep_c := qep_c) (t0 := t0) (j := j)
      (tL := tL) (par := par) (gMain := gMain)
      hw64 hw192 hℓ hq hqep ht0 htH hj hSlot hPt hfin idOf
      (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc qt))
      (outerDFQinOf_imp_prngQueryPayloadOK qt hqt)
    have hFullH := ckaDFCompilePureAuxRed_handle_sessOK C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) idOf M.opMacro M.sampMacro M.queryMacro R
      (Pst := fun st =>
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B0 (2 * j)
          (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)) st.1.1 ∧
        BucketHsOK (2 * q + 6) (j + 1) st.1.2.1 ∧
        (∀ e, st.2 = some e → e < 2 ^ 60))
      (q := (fig8SmCodecDF ℓ Pt).qenc qt)
      (Qc := fun _ y =>
        PrngRawOutOK ℓ n q Pt y.1 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) B0 (2 * (j + 1))
          (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
          (prngRecOK ℓ (2 * q + 6)) y.2.1.1 ∧
        BucketHsOK (2 * q + 6) (j + 2) y.2.1.2.1 ∧
        (∀ e, y.2.2 = some e → e < 2 ^ 60))
      (Qout := fun v => PrngBucketReach ℓ q Pt idOf k v.2 ∧
        (Fig8DFRMatch qt v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1))
      (hCoreH.conseq (fun ρ ⟨⟨hGs, hHs, hWin⟩, hqenc, haux⟩ => ⟨hGs, hHs, hWin, hqenc, haux⟩)
        (fun _ _ _ h => h) le_rfl)
      (fun _ r st' _ ⟨hOut, hGs', hHs', hWin'⟩ =>
        ⟨⟨Nat.le_of_lt hk, rfl, by dsimp only; rw [hj1]; exact hGs', by dsimp only; rw [hj1]; exact hHs', hWin'⟩,
          prngRawOutOK_imp_match_and_outBound hq hPt qt r hOut⟩)
    exact hFullH.conseq (fun ρ ⟨⟨_, haux, hGs, hHs, hWin⟩, hqenc⟩ => ⟨⟨hGs, hHs, hWin⟩, haux, hqenc⟩)
      (fun _ _ _ h => h)
      hxDS
  · -- `fin`: `0 ≤ xDF`
    intro k _
    have hCoreFin := redPRNGBucketSplit_finish_sessOK (hw0 := pos_of_ge64 hw64)
      (A := prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
        (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
      idOf B0 (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps t0 tL par gMain
      h2Fit hLFit ht0Fit htL3
    have hFullFin := ckaDFCompilePureAuxRed_finish_sessOK C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) idOf M.opMacro M.sampMacro M.queryMacro R
      (Pst := fun _ => True) (Qout := fun _ => True)
      (hCoreFin.conseq (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl)
    exact hFullFin.conseq (fun _ hR => ⟨trivial, hR.2.1⟩) (fun _ _ _ h => h) hxDF

end BucketSplitHandleAndTriple

end StepEngineAndHooks

/-! ## §5. Parametric & Ruled `DFPkgPrng` & `SessAdvUnliftSimHoles` (`#58`) -/

section Leaf58Exports

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q : ℕ}

private theorem ptLen_le_512_of_eq {Pt : Type} [BitCodec Pt]
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
  obtain ⟨k, hk, h⟩ := hPtF
  exact fun p => (h p).le.trans hk

/-- **Parametric `DFPkgPrng` for clamped `B_prng_u`** (`#58`, `SESS-ODF-8`) at arbitrary
`(xDI, xDS, xDF)` satisfying the closed bounds. -/
noncomputable def dfPkg_B_prng_u_at {xDI xDS xDF : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1))
    (par : Bool) (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (hxDI : prngBucketInitWork q ≤ xDI)
    (hxDS : prngBucketStepWork ℓ n q ≤ xDS) (hxDF : 0 ≤ xDF) :
    DFPkgPrng ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng_u
        tL par t) := by
  have hw0 := pos_of_ramWordWindow hWin
  have hfin : GsuppFiniteAll (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) :=
    prng_gsuppFiniteAll_opCap (capChal := ckaPrngAnsCap) (capMax := outerPrimCap ℓ) hLaw
      (sessOpAnsCap_le_primCap ℓ) (by dsimp only [ckaPrngAnsCap, outerPrimCap]; omega)
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
  have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have h512 := ptLen_le_512_of_eq hPtF
  exact dfSimPkg_B_prng_u_of_kitTriple C K idA idB Dh encPt encT decT lam hWin hℓ
    (outerDF_qMaxFit hWin hℓ hW) hfin (prngSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)
    ((prngBucketInitWork_ge_dummy q).trans hxDI) tL htL par t ht (fun qep_c hqep _ htc gMain t0 ht0_le htH_le => by
      have htc' := Finset.mem_Ico.1 htc
      exact ⟨PrngBucketReach ℓ q Pt (idsOf idA idB),
        prngBucketSplit_kitSessTriple (qep_c := qep_c) (t0 := t0) (tL := tL) (par := par)
          (gMain := gMain) hWin.1 hWin.2 hℓ (by omega) hqep (by omega) htH_le hSlot h512 hfin
          (idsOf idA idB) hxDI hxDS hxDF⟩)

/-- **`DFPkgPrng` for clamped `B_prng_u`** at `(outerDFXI ℓ q, outerDFXS ℓ n q, outerDFXF)`. -/
noncomputable def dfPkg_B_prng_u
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1))
    (par : Bool) (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) :
    DFPkgPrng ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng_u tL par t) :=
  dfPkg_B_prng_u_at hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam tL htL par t ht
    (prngBucketInitWork_le_outerDFXI ℓ q) (prngBucketStepWork_le_outerDFXS ℓ n q) (Nat.zero_le outerDFXF)

end Leaf58Exports

end Computational.Proofs.WordRAM.Session.OuterDFPrngBucketPkg

