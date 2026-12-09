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
PRF-PRNG `DeliverForge` reduction family `(v1SessionRedsHaltedClamped …).B_prng_u tL par t` —
both parametric in `(xDI, xDS, xDF)` and specialized to `(outerDFXI ℓ q, outerDFXS ℓ n q, outerDFXF)`.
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
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfShiftedEngine (ShiftedPolyQOK ShiftedPolyROK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK (RecvHooksStepSOK RecvOpSOK RecvOutPost
  deliverEC_step_sessOK deliverForgeEC_step_sessOK injectEC_step_sessOK
  esSetG_sessOK exprFitsW_cGsSetWin exprFitsW_cSafeInjE exprOps_false_cGsSetWin
  exprOps_false_cSafeInjE gsOK_cGsSetWin liftReE_isSomeE_ok liftReE_orE_det liftReE_orE_ok
  pureAux_ret_noOps)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (SendHooksStepSOK
  exprFitsW_cAfterCorrE vSendC_step_sessOK exprOps_false_cAfterCorrE gsOK_cAfterCorrE
  gsOK_cEpMgmtE gsOK_cRecordE)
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
  PrngRrOK outerDFQinOf_imp_prngQueryPayloadOK pos_of_ge64 prngBfsSendOpCap_le prngEngineWordFit
  prngFitsBytesHeads_of_slotHeadroom prngRawOutOK_imp_match_and_outBound prngRec_valFitsW
  prngRecvOpSOK_step prngVpInv_of_initShape)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_bind pureAux_caseOptC
  pureAux_caseSumC pureAux_iteC pureAux_of_noOps pureAux_op pureAux_ret)
open Computational.Proofs.WordRAM.Session.OuterDFSimHCost (outerDFHCost_B_prng_u)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (DFPkgPrng OuterDFBudgetOK
  outerDFParamsAt outerDFQinOf outerDF_qMaxFit)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFParams outerDFXF outerDFXI
  outerDFXS outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap prngChalAnsA_opCap
  prngSessQueryCode_opCap prng_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

/-! ## §1. Closed `(xDI, xDS, xDF)` Ceilings & Step-Arm Budget Inequalities (`#58`) -/

section CapsAndGuards

@[expose] def prngBucketInitWork (q : ℕ) : ℕ := 3250000 * (q + 1) + 35000000
@[expose] def prngBucketStepWork (ℓ n q : ℕ) : ℕ := 489 * n + 120000 * ℓ + 205000000 * q + 161000000000

private theorem fits_of_lt64 {w k : ℕ} (hw64 : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw64)

theorem prngBucketInitWork_ge_dummy (q : ℕ) : 560000 ≤ prngBucketInitWork q := by
  dsimp only [prngBucketInitWork]; omega

theorem prngBucketCoreInit_work_le (q : ℕ) : (0 + 6 + 3100000 + max (4200000 + 2 * 6350000)
      (max (max (4200000 + 4200000) 4200000) (4200000 + max 4200000 ((q + 1) * 3250000 + 6))) +
    2 * (6300000 + 0 + 0 + 0)) + 0 ≤ 3250000 * (q + 1) + 33000000 := by omega

theorem prngBucketFullInit_work_le (q : ℕ) : 560000 + (3250000 * (q + 1) + 33000000) ≤ prngBucketInitWork q := by
  dsimp only [prngBucketInitWork]; omega

theorem prngBucketInitWork_le_outerDFXI (ℓ q : ℕ) : prngBucketInitWork q ≤ outerDFXI ℓ q := by
  dsimp only [prngBucketInitWork, outerDFXI]; omega

theorem prngBucketStepWork_le_outerDFXS (ℓ n q : ℕ) : prngBucketStepWork ℓ n q ≤ outerDFXS ℓ n q := by
  dsimp only [prngBucketStepWork, outerDFXS]; omega

theorem prngBucketStepWork_send_le (ℓ n q : ℕ) :
    (prngBucketBstartSend (q + 1) + max 65000 (120000 * ℓ + 330000000)) ≤ prngBucketStepWork ℓ n q := by
  dsimp only [prngBucketBstartSend, prngBucketStepWork]; omega

theorem prngBucketStepWork_dl_le {j q : ℕ} (ℓ n : ℕ) (hj : j < q) : ((2 * j) * (3250000 + 45000000) +
    (prngBucketBstartRecv (q + 1) + (489 * n + 64000 * ℓ + 158100000000)) + 0 + prngBeqMOpCap ℓ) ≤
    prngBucketStepWork ℓ n q := by
  dsimp only [prngBucketBstartRecv, prngBeqMOpCap, prngBucketStepWork]; omega

theorem prngBucketStepWork_ij_le {j q : ℕ} (ℓ n : ℕ) (hj : j < q) : ((2 * j) * (3250000 + 45000000) +
    (prngBucketBstartRecv (q + 1) + (489 * n + 64000 * ℓ + 158100000000)) + max 0 0 + 3250000) ≤
    prngBucketStepWork ℓ n q := by
  dsimp only [prngBucketBstartRecv, prngBucketStepWork]; omega

theorem prngBucketStepWork_cr_le (ℓ n q : ℕ) : 4200000 ≤ prngBucketStepWork ℓ n q := by
  dsimp only [prngBucketStepWork]; omega

theorem prngBucketStepWork_df_le {j q : ℕ} (ℓ n : ℕ) (hj : j < q) :
    (2 * ((2 * j) * (3250000 + 45000000)) + 3250000 +
      (prngBucketBstartRecv (q + 1) + (489 * n + 64000 * ℓ + 158100000000)) + max 0 0) ≤
    prngBucketStepWork ℓ n q := by
  dsimp only [prngBucketBstartRecv, prngBucketStepWork]; omega

private theorem fit_maxAcc_all {w q : ℕ} (hw64 : 64 ≤ w) (hq : q < 2 ^ 40) :
    Fits w ((q + 1) * (maxForwardJumps + 1) + maxForwardJumps + 1) ∧
    Fits w ((q + 1) * (maxForwardJumps + 1) + maxForwardJumps) ∧
    Fits w ((q + 1) * (maxForwardJumps + 1)) := by
  have hmf : maxForwardJumps = 25000 := rfl
  exact ⟨fits_of_lt64 hw64 (by rw [hmf]; omega), fits_of_lt64 hw64 (by rw [hmf]; omega),
    fits_of_lt64 hw64 (by rw [hmf]; omega)⟩

private theorem sessOK_conseq_env {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Wd : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ} (h : SessOK w enc A Wd (fun ρ => P ρ ∧ EnvFitsW w enc ρ) cm Q B)
    (hQ : ∀ ρ y, P ρ → EnvFitsW w enc ρ → Q ρ y → Q' ρ y) (hB : B ≤ B') : SessOK w enc A Wd P cm Q' B' where
  fits ρ hp hρ := h.fits ρ ⟨hp, hρ⟩ hρ
  post ρ hp hρ y hy := hQ ρ y hp hρ (h.post ρ ⟨hp, hρ⟩ hρ y hy)
  dyn ρ hp hρ := (h.dyn ρ ⟨hp, hρ⟩ hρ).trans hB

end CapsAndGuards

/-! ## §2. `PrngBucketReach` & `ValFitsW` -/

section ReachabilityAndValFits

variable {ℓ : ℕ} {Pt : Type}

local notation "PBRedEsT" ℓ_:max Pt_:max =>
  @prngBucketRedEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt_) (BitVec 256) Pt_ Pt_
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ_) (ℕ × LibsignalCiphertextWithSalt32)

/-- Reachability invariant at remaining query fuel `k ≤ q` (`j := q - k` queries already run)
on the compiled bucket state `prngBucketRedEsTy × (IdentityKey × IdentityKey)`. -/
@[expose] def PrngBucketReach (ℓ q : ℕ) (Pt : Type) [SampleableType Pt]
    (idOf : Party → IdentityKey) (k : ℕ)
    (st : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (PBRedEsT ℓ Pt)).denote × (IdentityKey × IdentityKey)) : Prop :=
  let j := q - k
  k ≤ q ∧ st.2 = (idOf .A, idOf .B) ∧
  GsOK (fSortCKA ℓ Pt) (2 * q + 6) j ((q + 1) * (maxForwardJumps + 1)) (2 * j)
    (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)) st.1.1.1 ∧
  BucketHsOK (2 * q + 6) (j + 1) st.1.1.2.1 ∧ ∀ e, st.1.2 = some e → e < 2 ^ 60

/-- Discharges `KitSessTriple.reachVal` for `PrngBucketReach`. -/
theorem prngBucketReach_valFitsW [BitCodec Pt] [SampleableType Pt] {w q : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey) (k : ℕ)
    (st : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (PBRedEsT ℓ Pt)).denote × (IdentityKey × IdentityKey))
    (_hk : k ≤ q) (hR : PrngBucketReach ℓ q Pt idOf k st) :
    ValFitsW w (aEnc ℓ Pt) (.prod (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (PBRedEsT ℓ Pt)) (.prod IdKey IdKey)) st := by
  obtain ⟨_, haux, hGs, hHs, hWin⟩ := hR
  have hmf : maxForwardJumps = 25000 := rfl; have hj : q - k ≤ q := Nat.sub_le q k
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  refine ⟨⟨⟨gs_valFitsW hGs (fits_of_lt64 hw64 (by omega)) (fits_of_lt64 hw64 (by omega))
        (fits_of_lt64 hw64 (by rw [hmf]; omega)) (fits_of_lt64 hw64 (by omega))
        (fun vp hvp => prngVp_valFitsW hw64 hPt768 (fits_of_lt64 hw64 (by omega))
          (fun ss hss => OuterDFPrngOps.fits_mono (hss.trans (hj.trans (Nat.le_of_lt hq))) (fits_of_lt64 hw64 (by norm_num)))
          (fun _ rs ⟨hri, hlen, hmem⟩ =>
            ⟨fits_of_lt64 hw64 (lt_trans hri (by norm_num)),
             fits_of_lt64 hw64 (by have := Nat.mul_le_mul_right 25000 hj; rw [hmf] at hlen; omega),
             fun e he => fits_of_lt64 hw64 (lt_trans (hmem e he) (by norm_num))⟩)
          vp hvp.toShape)
        (prngRec_valFitsW hw64 hℓ (by omega) hPt),
      bucketHs_valFitsW hw64 hPt768 (fits_of_lt64 hw64 (by omega)) (fits_of_lt64 hw64 (by omega)) st.1.1.2.1 hHs,
      trivial⟩, ?_⟩, haux ▸ ⟨idKey_valFitsW hw64 _, idKey_valFitsW hw64 _⟩⟩
  cases hw : st.1.2 with
  | none => trivial
  | some e => exact fits_of_lt64 hw64 (lt_trans (hWin e hw) (by norm_num))

end ReachabilityAndValFits

/-! ## §3. Two-Point `HsPre → HsPost` Engine Combinators & Step-`j` Bucket Hook Instances -/

section StepEngineAndHooks

@[simp] private theorem env_get_zero {S : Sig} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    ρ.get .zero = envHd ρ := by cases ρ; rfl
@[simp] private theorem env_get_succ {S : Sig} {a b : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) (v : Var Γ b) :
    ρ.get (.succ v) = (envTl ρ).get v := by cases ρ; rfl
@[simp] private theorem env_get_auxVar_succ {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (a : Ty S₁) (Γ : List (Ty S₁)) (ρ : Env (mapCtx f auxT (a :: Γ))) :
    ρ.get (auxVar f auxT (a :: Γ)) = (envTl ρ).get (auxVar f auxT Γ) := by cases ρ; rfl
@[simp] private theorem env_get_auxVar_nil {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    (ρ : Env (mapCtx f auxT [])) : ρ.get (auxVar f auxT []) = envHd ρ := by cases ρ; rfl
@[simp] private theorem envHd_cons {S : Sig} {a : Ty S} {Γ : List (Ty S)} (x : a.denote) (ρ : Env Γ) : envHd (.cons x ρ) = x := rfl
@[simp] private theorem envTl_cons {S : Sig} {a : Ty S} {Γ : List (Ty S)} (x : a.denote) (ρ : Env Γ) : envTl (.cons x ρ) = ρ := rfl
@[simp] private theorem mapVarAux_zero {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    {a : Ty S₁} {Γ : List (Ty S₁)} : mapVarAux f auxT (Var.zero : Var (a :: Γ) a) = .zero := rfl
@[simp] private theorem mapVarAux_succ {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    {a b : Ty S₁} {Γ : List (Ty S₁)} (v : Var Γ b) : mapVarAux f auxT (Var.succ v : Var (a :: Γ) b) = .succ (mapVarAux f auxT v) := rfl
@[simp] private theorem get_auxVar_cons {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    {a : Ty S₁} {Γ : List (Ty S₁)} (x : (mapTy f a).denote) (ρ : Env (mapCtx f auxT Γ)) :
    (Env.cons x ρ).get (auxVar f auxT (a :: Γ)) = ρ.get (auxVar f auxT Γ) := rfl

open Lean Meta Elab Tactic in
private meta def pauxExtractIAndAst : TacticM (Lean.Expr × Lean.Expr) := do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  if tgt.getAppNumArgs < 4 then throwError "paux: expected SessOK goal, got {tgt}"
  let cm := tgt.getArg! (tgt.getAppNumArgs - 3)
  return (cm.appFn!.appFn!.appFn!.appFn!.appArg!, cm.appArg!.appArg!)

open Lean Meta Elab Tactic in
local elab "paux_bind " m:term " , " qa:term : tactic => withMainContext do
  let (iE, a) ← pauxExtractIAndAst
  evalTactic (← `(tactic| refine pureAux_bind (I := $(← Term.exprToSyntax iE)) (M := $m)
    (c := $(← Term.exprToSyntax a.appFn!.appArg!)) (k := $(← Term.exprToSyntax a.appArg!)) (Qa := $qa) ?_ ?_))

open Lean Meta Elab Tactic in
local elab "paux_ite " m:term " , " qb:term : tactic => withMainContext do
  let (iE, a) ← pauxExtractIAndAst
  evalTactic (← `(tactic| refine pureAux_iteC (I := $(← Term.exprToSyntax iE)) (M := $m)
    (b := $(← Term.exprToSyntax a.appFn!.appFn!.appArg!)) (c := $(← Term.exprToSyntax a.appFn!.appArg!))
    (d := $(← Term.exprToSyntax a.appArg!)) (Qb := $qb) ?_ ?_ ?_))

open Lean Meta Elab Tactic in
local elab "paux_caseOpt " m:term " , " qe:term " , " qa:term " , " hs:term : tactic => withMainContext do
  let (iE, a) ← pauxExtractIAndAst
  evalTactic (← `(tactic| refine pureAux_caseOptC (I := $(← Term.exprToSyntax iE)) (M := $m)
    (e := $(← Term.exprToSyntax a.appFn!.appFn!.appArg!)) (n := $(← Term.exprToSyntax a.appFn!.appArg!))
    (s := $(← Term.exprToSyntax a.appArg!)) (Qe := $qe) (Qa := $qa) ?_ $hs ?_ ?_))

open Lean Meta Elab Tactic in
local elab "paux_caseSum " m:term " , " qe:term " , " qa:term " , " qb:term " , " hl:term " , " hr:term : tactic => withMainContext do
  let (iE, a) ← pauxExtractIAndAst
  evalTactic (← `(tactic| refine pureAux_caseSumC (I := $(← Term.exprToSyntax iE)) (M := $m)
    (e := $(← Term.exprToSyntax a.appFn!.appFn!.appArg!)) (l := $(← Term.exprToSyntax a.appFn!.appArg!))
    (r := $(← Term.exprToSyntax a.appArg!)) (Qe := $qe) (Qa := $qa) (Qb := $qb) ?_ $hl $hr ?_ ?_))

open Lean Meta Elab Tactic in
local elab "paux_ret " m:term : tactic => withMainContext do
  let (iE, a) ← pauxExtractIAndAst
  evalTactic (← `(tactic| refine pureAux_ret (I := $(← Term.exprToSyntax iE)) (M := $m) (e := $(← Term.exprToSyntax a.appArg!)) ?_))

open Lean Meta Elab Tactic in
local elab "paux_noOps " m:term : tactic => withMainContext do
  let (iE, a) ← pauxExtractIAndAst
  evalTactic (← `(tactic| refine pureAux_of_noOps (I := $(← Term.exprToSyntax iE)) $m $(← Term.exprToSyntax a) ?_ ?_ ?_))

local macro "es_no_ops" : tactic =>
  `(tactic| simp only [ExprOps, esMk, esG, esH, esAbort, esSetAbort, esSetH, esSetG, vpMk, vpId,
    vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat, vpSetVS, vpSetVR, cGsB, cGsChall, cGsComp,
    cGsCorrs, cGsEpoch, cGsIdx, cGsLeaks, cGsMaxAcc, cGsMk, cGsSt, cGsTL, cGsTrans, cGsWin,
    cRecPos, posSender, posEpoch, posIdx, pGet, pSet, orE, boolEq, otherE, isSomeE, sendsInE,
    cSafeChE, healedByE, leN, maxN, maxOptE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Expr.v5, Expr.v6, Expr.v7, and_self, true_and, and_true])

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

local macro "paux_peel_sum " m:term " , " qe:term " , " ql:term " , " qr:term " , " prf:tacticSeq : tactic =>
  `(tactic| (refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
             paux_caseSum $m, $qe, $ql, $qr, (fun _ _ _ h => h), (fun _ _ _ h => h)
             · paux_noOps $m
               · es_no_ops
               · exact fun _ _ _ => trivial
               · $prf:tacticSeq))

local macro "paux_ret_noop " m:term " , " fits:term " , " post:term : tactic =>
  `(tactic| (paux_ret $m
             paux_noOps $m
             · es_no_ops
             · exact fun _ _ _ => $fits
             · intro ρ hp _; eval_env_proj; exact ($post) ρ hp))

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
  {sKR : ProbComp KR} {sKC : ProbComp KC} {sCC : ProbComp CCoins} {sI : ProbComp Ibase} {sK : ProbComp Kbase}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + CryptoGames.PRFPRNG.spec RSt Ibase Kbase)}
  {hw0 : 0 < w} {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt (CryptoGames.PRFPRNG.spec RSt Ibase Kbase) C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt (CryptoGames.PRFPRNG.spec RSt Ibase Kbase) C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (CryptoGames.PRFPRNG.spec RSt Ibase Kbase) C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt (CryptoGames.PRFPRNG.spec RSt Ibase Kbase) C K Dh encPt encT decT lam I w hw0))}

local notation "SrcS" => ckaSig KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety
local notation "SrcOO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lamI defaultE
local notation "SrcII" => prngIface KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety sKR sKC sCC sI sK

private theorem bucketSplitInitWrap_sessOK {I₁ : Iface SrcS (unifSpec + CryptoGames.PRFPRNG.spec RSt Ibase Kbase)}
    {auxT : Ty (atomicSig ℓ Pt)} (M : PureAuxBundle SrcS (atomicSig ℓ Pt) SrcOO
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)
    {esT : Ty SrcS} (initEs : Comp SrcOO I₁ [.unit] esT) {P : Env (mapCtx M.fSort auxT [.unit]) → Prop}
    {Q1 Q2 : (mapTy M.fSort esT).denote → Prop} {Bes B' : ℕ}
    (hEs : SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M initEs))
      (fun _ es => Q1 es ∧ Q2 es) Bes) (hB : Bes + 0 ≤ B') :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M
      (.bind initEs (.ret (.pair .unit (.pair (.var .zero) (.none (t := .nat))))))))
      (fun _ y => Q1 y.2.1 ∧ Q2 y.2.1 ∧ y.2.2 = none) B' := by
  dsimp only [compilePureAuxComp, compilePureAuxExpr, mapTy]
  refine (liftReC_bind_ok (Bk := 0) hEs ?_) <~ hB
  rw [liftReC_ret_eq]
  exact (liftReE_pair (liftReE_unit _) (liftReE_pair (liftReE_var _ .zero) (liftReE_none _))).conseq (fun _ h => h)
    (fun ρ y hp hy => by rcases ρ with _ | ⟨es, _⟩; exact ⟨hy.2.1 ▸ hp.2.1, hy.2.1 ▸ hp.2.2, hy.2.2⟩) (Nat.zero_le 0)

-- Needed because the polymorphic 6-arm handle dispatcher elaborates ~220k heartbeats (> 200k).
set_option maxHeartbeats 400000 in
private theorem redPRNGAuthDFPaperBucketSplitProgGen_handle_sessOK {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle SrcS (atomicSig ℓ Pt) SrcOO (atomicFig8Ops ℓ Pt C Dh encPt encT lam) SrcII (withAtomicSmp I) auxT)
    (L B Δcka Δbucket qep maxSkip : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ)
    {epCap idxCap maxAccCap used : ℕ} {AuxOK : auxT.denote → Prop}
    {HsPre HsPost : (mapTy M.fSort (@prngBucketHsTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {VpPre VpMid VpPost : (mapTy M.fSort (@prngVpTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {MsgOK : (mapTy M.fSort (.base .msg)).denote → Prop}
    {CtOK HdrCtOK : (mapTy M.fSort (ckaHdrCtTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
    {RecOK : (mapTy M.fSort (cRecTy (KC := KC) (Γ := Γt) (CCoins := CCoins) (T := T) (I := Ibase) (KR := KR)
      (RSt := RSt) (K := Kbase) (SS := SS) (RS := RS) (M := Mty) (E := Ety))).denote → Prop}
    {OutMsgOK : ℕ → ℕ → (mapTy M.fSort (.base .msg)).denote → Prop}
    {RrOK : (mapTy M.fSort (ckaRrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)).denote → Prop}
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
      (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0) AuxOK HsPre HsPost
      (GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpPre RecOK) VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    (hRecvHk : RecvHooksStepSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M
      (hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0) epCap idxCap maxAccCap used
      AuxOK VpPre VpMid VpPost HsPre HsPost RecOK HdrCtOK OutMsgOK B_sr B_fr B_cm)
    (hRecvOps : RecvOpSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M
      epCap maxAccCap AuxOK RecOK HdrCtOK OutMsgOK EqTPre EqEPre EqMPre B_eqT B_eqE B_eqM)
    (hInjFull : ∀ {Γ' : List (Ty SrcS)} (tE : Expr SrcOO Γ' .nat) {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (∀ ρ, P' ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) → ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ qep + 1 ∧ (compilePureAuxExpr M tE).eval ρ ≤ epCap) →
      SessOK w enc A Wd P' (liftReE C K Dh encPt encT decT lam I hw0
        (compilePureAuxExpr M ((bucketParPaperAuthCfgEC Δbucket tL par).injectFullE tE))) (fun _ _ => True) B_inj)
    (hHonestHdr : ∀ {Γ' : List (Ty SrcS)}
      (hE : Expr SrcOO Γ' (@prngBucketHsTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
      (hdrE : Expr SrcOO Γ' (ckaHdrTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
      {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (∀ ρ, P' ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ'))) → ExprOps (fun _ => False) hE → ExprOps (fun _ => False) hdrE →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M hE) ρ ∧ exprFitsW w enc (compilePureAuxExpr M hdrE) ρ) →
      SessOK w enc A Wd P' (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M (isHonestHdrPRNGBucketE hE hdrE)))
        (fun _ _ => True) BhonHdr)
    (hReveal : ∀ {Γ' : List (Ty SrcS)}
      (hE : Expr SrcOO Γ' (@prngBucketHsTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
      (ctxE : Expr SrcOO Γ' (cGsTy (@prngVpTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety)))
      (pE : Expr SrcOO Γ' .bool)
      (vpE : Expr SrcOO Γ' (@prngVpTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety))
      {P' : Env (mapCtx M.fSort auxT Γ') → Prop},
      (ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧ ExprOps (fun _ => False) pE ∧ ExprOps (fun _ => False) vpE) →
      (∀ ρ, P' ρ → EnvFitsW w enc ρ → AuxOK (ρ.get (auxVar M.fSort auxT Γ')) ∧ HsPre ((compilePureAuxExpr M hE).eval ρ) ∧
        GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK ((compilePureAuxExpr M ctxE).eval ρ) ∧
        VpPre ((compilePureAuxExpr M vpE).eval ρ) ∧ exprFitsW w enc (compilePureAuxExpr M hE) ρ ∧
        exprFitsW w enc (compilePureAuxExpr M ctxE) ρ ∧ exprFitsW w enc (compilePureAuxExpr M pE) ρ ∧
        exprFitsW w enc (compilePureAuxExpr M vpE) ρ) →
      SessOK w enc A Wd P' (liftReC C K Dh encPt encT decT lam I hw0
        (compilePureAuxComp M (prngBucketRevealSplitC tL par gMain hE ctxE pE vpE)))
        (fun _ y => HsPre y.2 ∧ ∀ ps, y.1 = some ps → PsOK ps) Breveal)
    (hRecvOut : ∀ es0 res, RecvOutPost (I := I) M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK es0 res →
      (∀ rr, res.1 = some rr → RrOK rr) ∧ GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK res.2.1 ∧ HsPost res.2.2.1)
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
        GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK (envHd ρ).1.1 ∧ HsPre (envHd ρ).1.2.1 ∧
        (∀ e, (envHd ρ).2 = some e → e < 2 ^ 60) ∧ ShiftedPolyQOK M MsgOK HdrCtOK (envHd (envTl ρ)) ∧
        AuxOK (envHd (envTl (envTl ρ))))
      (liftReC C K Dh encPt encT decT lam I hw0 (compilePureAuxComp M R.handle))
      (fun _ y => ShiftedPolyROK M CtOK RrOK PsOK y.1 ∧
        GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK y.2.1.1 ∧
        HsPost y.2.1.2.1 ∧ (∀ e, y.2.2 = some e → e < 2 ^ 60)) Bstep := by
  intro redEsT qdfT R
  let hk : HooksC SrcOO SrcII (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs)
      (@prngBucketHsTy KC Γt CCoins T Ibase KR RSt Kbase SS RS Mty Ety) :=
    hooksPRNGBucketSplitPaperC L B Δbucket qep tL par gMain t0
  let cfg : ConfigEC SrcOO := bucketParPaperAuthCfgEC Δbucket tL par
  have hVpMono : ∀ v, VpPre v → VpPost v := fun v hv => hSendHk.vpMid_post v (hSendHk.vpPre_mid v hv)
  have hMono0 : ∀ s, GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK s →
      GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK s :=
    fun _ hs => hs.mono le_rfl (Nat.le_succ _) le_rfl (Nat.le_add_right used 2) hVpMono
  have hMono1 : ∀ s, GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpPre RecOK s →
      GsOK M.fSort epCap (idxCap + 1) maxAccCap (used + 2) VpPost RecOK s :=
    fun _ hs => hs.mono le_rfl (Nat.le_succ _) le_rfl (Nat.le_succ (used + 1)) hVpMono
  have hHsMono := hSendHk.hs_mono
  dsimp only [R, redPRNGAuthDFPaperBucketSplitProgGen]
  refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bstep).le
  paux_bind M, (fun ρ tup => (ShiftedPolyQOK M MsgOK HdrCtOK tup.2.2 ∧ AuxOK (envHd (envTl (envTl ρ)))) ∧
    GsOK M.fSort epCap idxCap maxAccCap used VpPre RecOK tup.1.1 ∧ HsPre tup.1.2.1 ∧ (∀ e, tup.2.1 = some e → e < 2 ^ 60))
  · paux_ret_noop M, ⟨trivial, trivial, trivial⟩,
      (fun ρ hp => by rcases ρ with _ | ⟨st, _ | ⟨qv, r⟩⟩; dsimp only [envHd, envTl] at hp; exact ⟨⟨hp.2.2.2.1, hp.2.2.2.2⟩, hp.1, hp.2.1, hp.2.2.1⟩)
  · paux_peel_sum M, (fun _ q0 => ShiftedPolyQOK M MsgOK HdrCtOK q0),
      (fun _ qb => ShiftedPolyQOK M MsgOK HdrCtOK (.inl qb)), (fun _ xdf => ShiftedPolyQOK M MsgOK HdrCtOK (.inr xdf)),
      (intro ρ hp _; rcases ρ with _ | ⟨_, _⟩; exact hp.2.1.1)
    · paux_peel_sum M, (fun _ qb => ShiftedPolyQOK M MsgOK HdrCtOK (.inl qb)),
        (fun _ q4 => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl q4))), (fun _ p0 => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inr p0))),
        (intro ρ hp _; rcases ρ with _ | ⟨_, _⟩; exact hp.2)
      · paux_peel_sum M, (fun _ q4 => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl q4))),
          (fun _ q3 => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl (.inl q3)))), (fun _ xij => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl (.inr xij)))),
          (intro ρ hp _; rcases ρ with _ | ⟨_, _⟩; exact hp.2)
        · paux_peel_sum M, (fun _ q3 => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl (.inl q3)))),
            (fun _ q2 => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl (.inl (.inl q2))))),
            (fun _ xdl => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl (.inl (.inr xdl))))),
            (intro ρ hp _; rcases ρ with _ | ⟨_, _⟩; exact hp.2)
          · paux_peel_sum M, (fun _ q2 => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl (.inl (.inl q2))))),
              (fun _ xtr => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl (.inl (.inl (.inl xtr)))))),
              (fun _ xch => ShiftedPolyQOK M MsgOK HdrCtOK (.inl (.inl (.inl (.inl (.inr xch)))))),
              (intro ρ hp _; rcases ρ with _ | ⟨_, _⟩; exact hp.2)
            · -- Arm 1: `.tr`
              refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) ((Nat.zero_add _).le.trans hBtr)
              paux_bind M, (fun _ x => MsgOK x.2.1)
              · paux_ret_noop M, trivial, (fun ρ hp => by rcases ρ with _ | ⟨x, _⟩; exact hp.2)
              · refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
                paux_ite M, (fun _ _ => True)
                · paux_noOps M
                  · es_no_ops
                  · exact fun _ _ _ => exprFitsW_orE trivial trivial
                  · exact fun _ _ _ => trivial
                · refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _)
                  paux_ret_noop M, ⟨trivial, trivial, trivial⟩,
                    (fun _ hp => ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.1.1.1.1.2.2.1, hHsMono _ hp.1.1.1.1.1.1.1.2.2.2.1, hp.1.1.1.1.1.1.1.2.2.2.2⟩)
                · refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
                  paux_caseOpt M, (fun _ o => ∀ s1, o = some s1 → GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpPre RecOK s1),
                    (fun _ s1 => GsOK M.fSort epCap idxCap maxAccCap (used + 1) VpPre RecOK s1), (fun _ _ _ h => h _ rfl)
                  · paux_noOps M
                    · exact exprOps_false_cEpMgmtE (2 + Δcka) qep trivial trivial (by es_no_ops)
                    · exact fun ρ hp _ => exprFitsW_cEpMgmtE M (2 + Δcka) qep _ _ _ ρ trivial trivial (exprFitsW_isSomeE trivial)
                        (by eval_env_proj; exact hp.1.1.1.1.1.1.1.2.2.1) h2Fit hQepFit hEp1Fit hEpDFit hU1Fit
                    · exact fun ρ hp _ s1 hs1 => (gsOK_cEpMgmtE M (2 + Δcka) qep hQepCap
                        (esG (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.fst (.var .zero))
                        (isSomeE (.snd (.snd (.var .zero)))) ρ (by eval_env_proj; exact hp.1.1.1.1.1.1.1.2.2.1) s1 hs1).1
                  · refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _)
                    paux_ret_noop M, ⟨trivial, trivial, trivial⟩,
                      (fun _ hp => ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.1.1.1.1.1.2.2.1, hHsMono _ hp.1.1.1.1.1.1.1.1.2.2.2.1, hp.1.1.1.1.1.1.1.1.2.2.2.2⟩)
                  · refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le
                    paux_bind M, (fun _ y => HsPost y.2 ∧ ∀ st' hc, y.1 = some (st', hc) → VpPost st' ∧ CtOK hc)
                    · exact vSendC_step_sessOK (I := I) M hk hSendHk h2Fit hEp1Fit (esH (.fst Expr.v7)) Expr.v0
                        (.fst Expr.v1) (pGet (cGsSt Expr.v0) (.fst Expr.v1)) (.fst (.snd Expr.v1)) .none (.snd (.snd Expr.v1))
                        (fun ρ hp _ => by eval_env_proj; exact ⟨hp.1.1.1.1.1.1.1.1.2.1.2, hp.1.1.1.1.1.1.1.1.2.2.2.1, hp.2,
                          hp.2.vpP (envHd (envTl ρ)).1, hp.1.1.2, trivial, trivial, trivial, exprFitsW_pGet trivial trivial, trivial, trivial, trivial⟩)
                        ⟨by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops⟩
                    · refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add 0).le
                      paux_caseOpt M, (fun ρ o => o = (envHd ρ).1), (fun ρ sc => (envHd ρ).1 = some sc), (fun _ _ _ h => h.symm)
                      · paux_noOps M
                        · es_no_ops
                        · exact fun _ _ _ => trivial
                        · exact fun _ _ _ => by eval_env_proj
                      · paux_ret_noop M, ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩,
                          (fun _ hp => ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.1.1.1.1.1.1.1.2.2.1, hp.1.2.1, hp.1.1.1.1.1.1.1.1.1.1.2.2.2.2⟩)
                      · paux_ret M; paux_noOps M
                        · exact ⟨trivial, ⟨exprOps_false_cRecordE L (2 + Δcka) (by es_no_ops) (by es_no_ops) (by es_no_ops) (by es_no_ops) (by es_no_ops), trivial, trivial⟩, trivial⟩
                        · intro ρ hp _
                          exact ⟨trivial, ⟨exprFitsW_cRecordE (ρ := ρ) (idxCap := idxCap) (maxAccCap := maxAccCap) (VpOK := VpPre) (RecOK := RecOK)
                            M L (2 + Δcka) Expr.v2 (.fst Expr.v3) (.fst Expr.v0)
                            (.pair (.pair (.fst Expr.v3) (.pair (pGet (cGsEpoch Expr.v2) (.fst Expr.v3)) (.add (pGet (cGsIdx Expr.v2) (.fst Expr.v3)) (.nat 1))))
                              (.pair (.fst (.snd Expr.v3)) (.snd Expr.v0))) (.bool false) trivial trivial trivial
                            ⟨⟨trivial, exprFitsW_pGet trivial trivial, ⟨exprFitsW_pGet trivial trivial, h1Fit,
                              by eval_env_proj; exact lt_of_le_of_lt (Nat.succ_le_succ (hp.1.1.2.idxP (envHd (envTl (envTl (envTl ρ)))).1)) hIdx1Fit⟩⟩, trivial, trivial⟩
                            trivial (by eval_env_proj; exact hp.1.1.2) hEpDFit hU2Fit, trivial, trivial⟩, trivial⟩
                        · intro ρ hp _
                          have hidxS := Nat.succ_le_succ (hp.1.1.2.idxP (envHd (envTl (envTl (envTl ρ)))).1)
                          have hsc := hp.1.2.2 (envHd ρ).1 (envHd ρ).2 hp.2
                          exact ⟨by eval_env_proj; intro _ hEq; cases Option.some.inj hEq; exact hsc.2,
                            gsOK_cRecordE (ρ := ρ) (VpOK := VpPre) M L (2 + Δcka) Expr.v2 (.fst Expr.v3) (.fst Expr.v0)
                              (.pair (.pair (.fst Expr.v3) (.pair (pGet (cGsEpoch Expr.v2) (.fst Expr.v3)) (.add (pGet (cGsIdx Expr.v2) (.fst Expr.v3)) (.nat 1))))
                                (.pair (.fst (.snd Expr.v3)) (.snd Expr.v0))) (.bool false)
                              (by eval_env_proj; exact hp.1.1.2) hVpMono (Nat.le_add_right _ 1)
                              (by eval_env_proj; exact hsc.1)
                              (by eval_env_proj; exact hRec _ _ _ _ _ (hp.1.1.2.epP (envHd (envTl (envTl (envTl ρ)))).1) hidxS hp.1.1.1.1.2 hsc.2)
                              (by eval_env_proj; exact hp.1.1.2.epP (envHd (envTl (envTl (envTl ρ)))).1)
                              (by eval_env_proj; exact hidxS) (by eval_env_proj; exact hidxS.trans hIdxMa),
                            by eval_env_proj; exact hp.1.2.1, by eval_env_proj; exact hp.1.1.1.1.1.1.1.1.1.1.2.2.2.2⟩
            · -- Arm 2: `.ch`
              refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _)
              paux_ret_noop M, ⟨trivial, trivial, trivial⟩,
                (fun _ hp => ⟨(fun _ h => nomatch h), hMono0 _ hp.1.1.1.1.1.2.2.1, hHsMono _ hp.1.1.1.1.1.2.2.2.1, hp.1.1.1.1.1.2.2.2.2⟩)
          · -- Arm 3: `.dl`
            refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) ((Nat.add_zero _).le.trans hBdl)
            paux_bind M, (fun ρ res => RecvOutPost (I := I) M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK (envHd (envTl (envTl (envTl (envTl ρ))))).1 res)
            · exact deliverEC_step_sessOK (I := I) M hk L maxSkip cfg h2Fit hL1Fit hEpFit hMaxAccSkipFit hRecvHk hRecvOps
                (fun ρ hp => by eval_env_proj; exact hp.1.1.1.1.2.1.2) (.fst Expr.v4) Expr.v0
                (esVal := fun ρ => (envHd (envTl (envTl (envTl (envTl ρ))))).1) trivial trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)
                (fun ρ hp _ => by eval_env_proj; exact ⟨trivial, hp.1.1.1.1.2.2.1, hp.1.1.1.1.2.2.2.1, hp.2⟩)
            · paux_ret_noop M, ⟨trivial, trivial, trivial⟩,
                (fun _ hp => let hOut := hRecvOut _ _ hp.2; ⟨hOut.1, hOut.2.1, hOut.2.2, hp.1.1.1.1.1.2.2.2.2⟩)
        · -- Arm 4: `.ij`
          refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) hBij
          paux_bind M, (fun ρ res => RecvOutPost (I := I) M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK (envHd (envTl (envTl (envTl ρ)))).1 res)
          · exact injectEC_step_sessOK (I := I) M hk L (2 + Δcka) qep cfg h2Fit hL1Fit hEpFit hEpDFit hQep1Fit hRecvHk hRecvOps hInjFull
              (fun ρ hp => by eval_env_proj; exact hp.1.1.1.2.1.2) (.fst Expr.v3) Expr.v0
              (esVal := fun ρ => (envHd (envTl (envTl (envTl ρ)))).1) trivial trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)
              (fun ρ hp _ => by eval_env_proj; exact ⟨trivial, hp.1.1.1.2.2.1, hp.1.1.1.2.2.2.1, hp.2⟩)
          · paux_ret M
            apply SessOK.conseq
            swap
            · exact fun _ h => h
            · exact liftReE_pair (pureAux_of_noOps (w := w) (I := I) (enc := enc) M _ (by es_no_ops) (fun _ _ _ => trivial) (fun _ _ _ => rfl))
                (liftReE_pair (pureAux_of_noOps (w := w) (I := I) (enc := enc) M _ (by es_no_ops) (fun _ _ _ => trivial) (fun _ _ _ => rfl))
                  (liftReE_ite (Bc := 0 + (0 + (0 + BhonHdr))) (Bbody := 0) (Q := fun _ y => ∀ e, y = some e → e < 2 ^ 60)
                    (liftReE_and (Qa := fun _ _ => True) (Qb := fun _ _ => True)
                      (pureAux_of_noOps (w := w) (I := I) (enc := enc) M _ (by es_no_ops) (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial))
                      (liftReE_orE_ok M (liftReE_bool _ gMain)
                        ((liftReE_and (Qa := fun _ _ => True) (B₁ := 0) (B₂ := BhonHdr)
                          (pureAux_of_noOps (w := w) (I := I) (enc := enc) M _ (by es_no_ops)
                            (fun ρ hp _ => ⟨trivial, exprFitsW_pGet trivial trivial, h1Fit, by
                              dsimp only [vpTcurNat, vpTcur, esG, cGsSt, pGet, Expr.v0, Expr.v1, Expr.v4, compilePureAuxExpr, Expr.eval, mapVarAux]
                              simp only [env_get_zero, env_get_succ, envHd_cons]
                              exact lt_of_le_of_lt (Nat.succ_le_succ (hVpTcur _ (hp.1.1.1.1.2.2.1.vpP (envHd (envTl ρ)).1))) hIdx1Fit⟩)
                            (fun _ _ _ => trivial))
                          (liftReE_not (Qa := fun _ _ => True) (hHonestHdr (esH (.fst .v4)) (.fst (.snd .v1))
                            (fun ρ hp => by eval_env_proj; exact hp.1.1.1.1.2.1.2) (by es_no_ops) (by es_no_ops) (fun _ _ _ => ⟨trivial, trivial⟩)))) <~T le_rfl)))
                    (pureAux_of_noOps (w := w) (I := I) (enc := enc) M _ (by es_no_ops) (fun _ _ _ => trivial)
                      (fun ρ hp _ e he => by eval_env_proj_at he; cases Option.some.inj he; exact hHdrEp (envHd (envTl ρ)).2 hp.1.2))
                    (pureAux_of_noOps (w := w) (I := I) (enc := enc) M _ (by es_no_ops) (fun _ _ _ => trivial)
                      (fun ρ hp _ e he => by eval_env_proj_at he; exact hp.1.1.1.1.2.2.2.2 e he))))
            · rintro ρ y hp ⟨hy1, hy21, hy22⟩
              have hOut := hRecvOut _ _ hp.2; eval_env_proj_at hy1; eval_env_proj_at hy21
              rw [← hy1, ← hy21]; exact ⟨hOut.1, hOut.2.1, hOut.2.2, hy22⟩
            · clear * -; omega
      · -- Arm 5: `.cr`
        refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) ((Nat.zero_add _).le.trans hBcr)
        paux_ite M, (fun _ _ => True)
        · paux_noOps M
          · exact ⟨trivial, trivial, trivial, trivial, exprOps_false_cCorrAllowedPaperE L trivial trivial⟩
          · exact fun ρ _ _ => exprFitsW_orE trivial (exprFitsW_orE trivial (exprFitsW_cCorrAllowedPaperE M L hLFit _ _ ρ trivial trivial))
          · exact fun _ _ _ => trivial
        · refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _)
          paux_ret_noop M, ⟨trivial, trivial, trivial⟩,
            (fun _ hp => ⟨(fun _ h => nomatch h), hMono0 _ hp.1.1.1.2.2.1, hHsMono _ hp.1.1.1.2.2.2.1, hp.1.1.1.2.2.2.2⟩)
        · refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero _).le
          paux_bind M, (fun _ y => HsPre y.2 ∧ ∀ ps, y.1 = some ps → PsOK ps)
          · exact hReveal (esH (.fst Expr.v2)) (esG (.fst Expr.v2)) Expr.v0 (pGet (cGsSt (esG (.fst Expr.v2))) Expr.v0)
              ⟨by es_no_ops, by es_no_ops, by es_no_ops, by es_no_ops⟩
              (fun ρ hp _ => by eval_env_proj; exact ⟨hp.1.1.1.2.1.2, hp.1.1.1.2.2.2.1, hp.1.1.1.2.2.1, hp.1.1.1.2.2.1.vpP (envHd ρ),
                trivial, trivial, trivial, exprFitsW_pGet trivial trivial⟩)
          · refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add 0).le
            paux_caseOpt M, (fun ρ o => o = (envHd ρ).1), (fun ρ ps => (envHd ρ).1 = some ps), (fun _ _ _ h => h.symm)
            · paux_noOps M
              · es_no_ops
              · exact fun _ _ _ => trivial
              · exact fun _ _ _ => by eval_env_proj
            · paux_ret_noop M, ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩,
                (fun _ hp => ⟨(fun _ h => by cases h), hMono0 _ hp.1.1.1.1.1.2.2.1, hHsMono _ hp.1.2.1, hp.1.1.1.1.1.2.2.2.2⟩)
            · paux_ret M; paux_noOps M
              · exact ⟨trivial, ⟨exprOps_false_cAfterCorrE L trivial trivial, trivial, trivial⟩, trivial⟩
              · exact fun ρ hp _ => ⟨trivial, ⟨exprFitsW_cAfterCorrE M L hLFit hU1Fit (esG (.fst Expr.v4)) Expr.v2 ρ
                  (by eval_env_proj; exact hp.1.1.1.1.1.2.2.1) trivial trivial, trivial, trivial⟩, trivial⟩
              · exact fun ρ hp _ => ⟨by eval_env_proj; intro _ hEq; cases Option.some.inj hEq; exact hp.1.2.2 (envHd ρ) hp.2,
                  hMono1 _ (gsOK_cAfterCorrE M L (esG (.fst Expr.v4)) Expr.v2 _ (by eval_env_proj; exact hp.1.1.1.1.1.2.2.1)),
                  by eval_env_proj; exact hHsMono _ hp.1.2.1, by eval_env_proj; exact hp.1.1.1.1.1.2.2.2.2⟩
    · -- Arm 6: `.df`
      refine SessOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) ((Nat.add_zero _).le.trans hBdf)
      paux_bind M, (fun ρ res => RecvOutPost (I := I) M epCap idxCap maxAccCap used VpPost HsPost RecOK OutMsgOK (envHd (envTl ρ)).1 res)
      · exact deliverForgeEC_step_sessOK (I := I) M hk L (2 + Δcka) qep cfg h2Fit hL1Fit hEpFit hEpDFit hQep1Fit hRecvHk hRecvOps hInjFull
          (fun ρ hp => by eval_env_proj; exact hp.1.2.1.2) (.fst Expr.v1) Expr.v0
          (esVal := fun ρ => (envHd (envTl ρ)).1) trivial trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial)
          (fun ρ hp _ => by eval_env_proj; exact ⟨trivial, hp.1.2.2.1, hp.1.2.2.2.1, hp.2.1, hp.2.2⟩)
      · paux_ret M; paux_noOps M
        · es_no_ops
        · exact fun _ _ _ => ⟨trivial, trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, by split <;> exact trivial⟩⟩
        · intro ρ hp _; rcases ρ with _ | ⟨res, _ | ⟨xdf, _ | ⟨tup, _⟩⟩⟩
          have hOut := hRecvOut _ _ hp.2
          refine ⟨hOut.1, hOut.2.1, hOut.2.2, fun e he => ?_⟩
          eval_env_proj_at he; split_ifs at he
          · cases Option.some.inj he; exact hHdrEp xdf.2.2 hp.1.2.2
          · exact hp.1.1.2.2.2.2 e he

end PolymorphicBucketDispatcher

/-! ## §4. Step-`j` Bucket Hooks, 6-Arm `handle`, & `KitSessTriple` (`#58`) -/

section ConcreteBucket

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sEnc" => aEnc ℓ Pt
local notation "PrngA" => prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
  (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "PrngQC" hw64:max => prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
  (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "PrngReI" hw64:max => sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64)
local notation "PrngW" hw64:max hw192:max hfin:max =>
  Computational.Proofs.WordRAM.Session.AtomicT1.DynKit.W (sessDynKit hw64 hw192 RAMMacros.none hfin (PrngQC hw64))
local notation "B0_p" => (q + 1) * (maxForwardJumps + 1)
local notation "PrngM" idOf:max B0:max => prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))

theorem prngBucketSendHooksStep_step {qep_c t0 j : ℕ} {tL : Option ℕ} {par gMain : Bool}
    {CtxOK : (mapTy (fSortCKA ℓ Pt)
      (cGsTy (@prngVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))).denote → Prop}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hq : q < 2 ^ 40) (hj : j < q)
    (ht0 : Fits w t0) (htH : Fits w (healEpoch tL)) (htL : ∀ x, tL = some x → Fits w x ∧ Fits w 4 ∧ Fits w (x + 4))
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll (PrngReI hw64) PrngA)
    (idOf : Party → IdentityKey) (B0 : ℕ) (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B0) :
    SendHooksStepSOK (w := w) (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) (enc := sEnc)
      (A := PrngA) (Wd := PrngW hw64 hw192 hfin) (PrngM idOf B0)
      (hooksPRNGBucketSplitPaperC (q + 1) B0 4 (qep_c + 1) tL par gMain t0)
      (fun aux => aux = (idOf .A, idOf .B)) (BucketHsOK (2 * q + 6) (j + 1)) (BucketHsOK (2 * q + 6) (j + 2))
      CtxOK (PrngVpInv j j (j * maxForwardJumps)) (PrngVpInv (j + 1) j (j * maxForwardJumps))
      (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps)) (prngSendMsgOK ℓ) (prngSendCtOK ℓ (2 * q + 6)) (2 * q + 6)
      (prngBucketBstartSend (q + 1)) (120000 * ℓ + 330000000) 65000 := by
  obtain ⟨hStart, hFs, hDef⟩ := prngBucketSplitSendHooksSOK_opCap (n := n) (pos_of_ge64 hw64) hw64 hw192 hPt hfin
    idOf B0 (q + 1) B0 4 (qep_c + 1) (2 * q + 6) (j + 1) j j (j * maxForwardJumps) tL par gMain t0
    (fits_of_lt64 hw64 (by norm_num)) (fits_of_lt64 hw64 (by omega)) (fits_of_lt64 hw64 (by omega))
    ht0 htH htL hB0 hB (by omega) (by omega) (prngFitsBytesHeads_of_slotHeadroom hSlot)
  have hjEp : j ≤ 2 * q + 6 := by omega
  have hSkMono : j * maxForwardJumps ≤ (j + 1) * maxForwardJumps := Nat.mul_le_mul_right maxForwardJumps (Nat.le_succ j)
  exact
    { hs_mono := fun _ hh => hh.mono le_rfl (Nat.le_succ _)
      vpPre_mid := fun _ hv => hv.mono (Nat.le_succ _) le_rfl le_rfl
      vpMid_post := fun _ hv => hv.mono le_rfl (Nat.le_succ _) hSkMono
      vpPre_tcur := fun _ hv => hv.tcur_le.trans hjEp
      vpMid_tcur := fun _ hv => hv.tcur_le.trans (Nat.succ_le_succ hjEp)
      startSend_ok := fun hE ctxE pE tE γvE σE rE s0E _P hNo hPre => hStart hE ctxE pE tE γvE σE rE s0E hNo fun ρ hp hρ =>
        let h := hPre ρ hp hρ
        ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
         h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      fsSend_ok := fun hE ctxE pE tE ssE hdrE mE pairE s1E _P hNo hPre =>
        (hFs hE ctxE pE tE ssE hdrE mE pairE s1E ⟨hNo.1, hNo.2.2.2.2.1, hNo.2.2.2.2.2.1, hNo.2.2.2.2.2.2.1⟩ fun ρ hp hρ =>
          let h := hPre ρ hp hρ
          ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
           h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩).conseq
          (fun _ h => h) (fun _ _ _ hy => ⟨hy.1, fun v' ct hEq => let ⟨hvp, hct⟩ := hy.2 v' ct hEq; ⟨hvp.mono le_rfl le_rfl hSkMono, hct⟩⟩)
          (prngBfsSendOpCap_le ℓ)
      defaultE_ok := hDef }

theorem prngBucketRecvHooksStep_step {qep_c t0 j : ℕ} {tL : Option ℕ} {par gMain : Bool}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hq : q < 2 ^ 40) (hqep : qep_c ≤ q + 4) (hj : j < q)
    (ht0 : Fits w t0) (htH : Fits w (healEpoch tL)) (htL : ∀ x, tL = some x → Fits w x ∧ Fits w 4 ∧ Fits w (x + 4))
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll (PrngReI hw64) PrngA)
    (idOf : Party → IdentityKey) :
    let B0 := B0_p; let M := PrngM idOf B0
    RecvHooksStepSOK (w := w) (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) (enc := sEnc)
      (A := PrngA) (Wd := PrngW hw64 hw192 hfin) M (hooksPRNGBucketSplitPaperC (q + 1) B0 4 (qep_c + 1) tL par gMain t0)
      (2 * q + 6) j B0 (2 * j) (fun aux => aux = (idOf .A, idOf .B))
      (PrngVpInv j j (j * maxForwardJumps)) (PrngVpInv (j + 1) j (j * maxForwardJumps))
      (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps)) (BucketHsOK (2 * q + 6) (j + 1)) (BucketHsOK (2 * q + 6) (j + 2))
      (prngRecOK ℓ (2 * q + 6)) (prngHdrCtOK ℓ n) (prngOutMsgOK ℓ n)
      (prngBucketBstartRecv (q + 1)) (489 * n + 64000 * ℓ + 158100000000) 0 ∧
    BucketRecvHooksSOK (ℓ := ℓ) (w := w) (n := n) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := pos_of_ge64 hw64)
      (A := PrngA) (Wd := PrngW hw64 hw192 hfin) idOf B0 (hooksPRNGBucketSplitPaperC (q + 1) B0 4 (qep_c + 1) tL par gMain t0)
      (2 * q + 6) B0 (j + 1) j j (j * maxForwardJumps) (prngBucketBstartRecv (q + 1))
      (OuterDFPrngHooksSOK.prngBfsRecvOpCap ℓ w n) 0 4200000 := by
  intro B0 M; have ⟨_, hB0, hB⟩ := fit_maxAcc_all (q := q) hw64 hq
  have raw := prngBucketSplitRecvHooksSOK_opCap (n := n) (pos_of_ge64 hw64) hw64 hw192 hPt hfin
    idOf B0 (q + 1) B0 4 (qep_c + 1) (2 * q + 6) B0 (j + 1) j j (j * maxForwardJumps) tL par gMain t0
    (fits_of_lt64 hw64 (by norm_num)) (fits_of_lt64 hw64 (by omega)) (fits_of_lt64 hw64 (by omega))
    (fits_of_lt64 hw64 (by omega)) ht0 htH htL hB0 hB (by omega) le_rfl (prngFitsBytesHeads_of_slotHeadroom hSlot)
  have hSkEq : j * maxForwardJumps + maxForwardJumps = (j + 1) * maxForwardJumps := (Nat.succ_mul j maxForwardJumps).symm
  exact ⟨
    { hs_mono := fun _ hh => hh.mono le_rfl (Nat.le_succ _)
      vp_pre_mid := fun _ hv => hv.mono (Nat.le_succ _) le_rfl le_rfl
      vp_mid_post := fun _ hv => hv.mono le_rfl (Nat.le_succ j) ((Nat.le_add_right _ _).trans hSkEq.le)
      tcur_succ_le := fun _ hv => Nat.le_trans (Nat.succ_le_succ hv.tcur_le) (by omega)
      startRecv_ok := fun hE ctxE pE tE γE σE tnE _P _sVal _cVal haux hh hctx _ ht hγ hσ htn hInv =>
        raw.startRecv_ok hE ctxE pE tE γE σE tnE haux hh (hctx <~T le_rfl) (ht <~T le_rfl) (hγ <~T le_rfl)
          (hσ <~T le_rfl) (htn <~T le_rfl) (fun ρ hp => ⟨(hInv ρ hp).1, (hInv ρ hp).2.2⟩)
      fsRecv_ok := fun hE ctxE pE tE vE hdrE ctE recE _P _s1Val _cVal haux hh _ _ _ hv hhdr hct _ hInv =>
        (raw.fsRecv_ok hE ctxE pE tE vE hdrE ctE recE haux hh hv hhdr hct hInv).conseq (fun _ h => h)
          (fun _ _ _ hy => ⟨hy.1, fun v' idx mOut hEq => let ⟨hidx, hm, hvp⟩ := hy.2 v' idx mOut hEq;
            ⟨hidx, hm, hvp.mono le_rfl (Nat.le_succ j) hSkEq.le⟩⟩) (prngBfsRecvOpCap_le_489n hw64)
      commit_ok := fun hE s1E pE oldE newE _P _ hh _ _ _ hnew =>
        (OuterDFPrngHooksSOK.prngCommitGen_sessOK idOf B0 hh hnew).conseq (fun _ h => h) (fun _ _ _ hy => ⟨hy.2, hy.1⟩) le_rfl },
    raw⟩

theorem prngBucketSplit_handle_core_sessOK {qep_c t0 j : ℕ} {tL : Option ℕ} {par gMain : Bool}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40)
    (hqep : qep_c ≤ q + 4) (ht0 : t0 ≤ 2 * q + 8) (htH : healEpoch tL ≤ t0) (hj : j < q)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll (PrngReI hw64) PrngA)
    (idOf : Party → IdentityKey) (qVal : (fig8SrcQDFT ℓ Pt).denote) (hqPayload : PrngQueryPayloadOK ℓ n Pt qVal) :
    let B0 := B0_p; let M := PrngM idOf B0
    let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (prngSrcIface ℓ Pt) (Fig8DFG Pt ℓ)
        (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) .unit .unit .bool .bool :=
      redPRNGAuthDFPaperBucketSplitProg (q + 1) B0 1 (qep_c + 1) maxForwardJumps tL par gMain t0
    SessOK (I := PrngReI hw64) w sEnc PrngA (PrngW hw64 hw192 hfin)
      (fun (ρ : Env [mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) prngBucketRedEsTy, fig8SrcQDFT ℓ Pt, .prod IdKey IdKey]) =>
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B0 (2 * j) (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)) (envHd ρ).1.1 ∧
        BucketHsOK (2 * q + 6) (j + 1) (envHd ρ).1.2.1 ∧ (∀ e, (envHd ρ).2 = some e → e < 2 ^ 60) ∧
        envHd (envTl ρ) = qVal ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64) (compilePureAuxComp M R.handle))
      (fun _ (y : ((fig8SrcRDFT ℓ Pt).prod (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) prngBucketRedEsTy)).denote) =>
        PrngRawOutOK ℓ n q Pt y.1 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) B0 (2 * (j + 1)) (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
          (prngRecOK ℓ (2 * q + 6)) y.2.1.1 ∧
        BucketHsOK (2 * q + 6) (j + 2) y.2.1.2.1 ∧ (∀ e, y.2.2 = some e → e < 2 ^ 60))
      (prngBucketStepWork ℓ n q) := by
  intro B0 M R; have hmf : maxForwardJumps = 25000 := rfl
  have hB0lt : B0 < 2 ^ 60 := by clear * - hq hmf; dsimp only [B0]; rw [hmf]; omega
  have h2q6lt : 2 * q + 6 < 2 ^ 60 := by clear * - hq; omega
  have hF : ∀ k, k < 2 ^ 64 → Fits w k := fun _ hk => fits_of_lt64 hw64 hk
  have htLFit : ∀ x, tL = some x → Fits w x ∧ Fits w (3 + 1) ∧ Fits w (x + (3 + 1)) := fun x hx => by
    rw [hx] at htH; change x + 2 ≤ t0 at htH; exact ⟨hF _ (by omega), hF _ (by norm_num), hF _ (by omega)⟩
  have ⟨hB0S, hB0, hB⟩ := fit_maxAcc_all (q := q) hw64 hq
  have hops := prngOpCerts_opCap (n := n) (pos_of_ge64 hw64) hw64 hw192 hPt hfin idOf B0 B0 hB0 hB (prngFitsBytesHeads_of_slotHeadroom hSlot)
  have hSendHk := prngBucketSendHooksStep_step (qep_c := qep_c) (t0 := t0) (j := j) (tL := tL) (par := par) (gMain := gMain)
    (CtxOK := GsOK M.fSort (2 * q + 6) j B0 (2 * j + 1) (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)))
    hw64 hw192 hq hj (hF _ (by omega)) (hF _ (by omega)) htLFit hSlot hPt hfin idOf B0 hB0 hB
  have ⟨hRecvHk, hBucketRecv⟩ := prngBucketRecvHooksStep_step (qep_c := qep_c) (t0 := t0) (j := j) (tL := tL) (par := par) (gMain := gMain)
    hw64 hw192 hq hqep hj (hF _ (by omega)) (hF _ (by omega)) htLFit hSlot hPt hfin idOf
  have hMain := redPRNGAuthDFPaperBucketSplitProgGen_handle_sessOK
    (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) (enc := sEnc) (A := PrngA) (Wd := PrngW hw64 hw192 hfin)
    M (q + 1) B0 1 (3 + 1) (qep_c + 1) maxForwardJumps tL par gMain t0 (RrOK := PrngRrOK ℓ n) (PsOK := PrngPsOK ℓ q)
    (hF 1 (by norm_num)) (hF 2 (by norm_num)) (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega))
    (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega)) hB0S
    (by omega) (by rw [hmf]; omega) (fun _ hv => hv.tcur_le) (fun _ hc => hc.1) (fun _ _ _ m ct _ _ hm hct => ⟨hm, hct⟩)
    hSendHk hRecvHk (prngRecvOpSOK_step (n := n) hw64 hw192 hℓ hq hSlot hPt hfin idOf)
    (fun {Γ'} tE {P'} _ htNo htFit => bucketParPaperAuthCfgEC_injectFullE_sessOK idOf B0 (3 + 1) tL par (hF 2 (by norm_num)) htLFit
      (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M tE htNo (fun ρ hp hρ => (htFit ρ hp hρ).1) (fun _ _ _ => trivial)))
    (fun {Γ'} hE hdrE {P'} hAux hhNo hhdrNo hFit => isHonestHdrPRNGBucketE_sessOK (hw0 := pos_of_ge64 hw64) idOf B0 hAux
      (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M hE hhNo (fun ρ hp hρ => (hFit ρ hp hρ).1) (fun _ _ _ => trivial))
      (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M hdrE hhdrNo (fun ρ hp hρ => (hFit ρ hp hρ).2) (fun _ _ _ => trivial))
      hops.eqT)
    (fun {Γ'} hE ctxE pE vpE {P'} hNo hPre => sessOK_conseq_env (hBucketRecv.reveal_ok (P := fun ρ => P' ρ ∧ EnvFitsW w sEnc ρ) hE ctxE pE vpE
      (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M hE hNo.1 (Q := fun _ h => BucketHsOK (2 * q + 6) (j + 1) h)
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.1) (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.1))
      (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M ctxE hNo.2.1
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.1) (fun _ _ _ => trivial))
      (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M vpE hNo.2.2.2 (Q := fun _ vp => PrngVpInv j j (j * maxForwardJumps) vp)
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2) (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.1)))
      (fun _ _ _ _ ⟨hps, hhs⟩ => ⟨hhs, fun ps hEq => by
        obtain ⟨vp, hvp, hsh⟩ := hps ps hEq
        have hvsEq : ps.2.2.1 = vp.2.2.1 := congrArg Prod.fst hsh.2
        have hvrEq : ps.2.2.2.1 = vp.2.2.2.1 := congrArg (fun x => x.2.1) hsh.2
        have htcEq : ps.2.2.2.2.2.2 = vp.2.2.2.2.2.2 := congrArg (fun x => x.2.2.2.2) hsh.2
        exact ⟨htcEq ▸ hvp.tcur_le.trans (by omega : j ≤ 2 * q + 4), fun k hk => hvrEq ▸ hvp.vr_above k (htcEq ▸ hk),
          fun ss hss => lt_of_le_of_lt (hvp.vs_le ss (hvsEq ▸ hss)) (by omega : j < 2 ^ 60),
          fun k _ rck ri sk hk => let hr := hvp.vr_ok k (rck, (ri, sk)) (hvrEq ▸ hk); ⟨hr.1, hr.2.2⟩,
          htcEq ▸ hvrEq ▸ hvp.sk_le.trans (Nat.mul_le_mul (by omega) (by decide : maxForwardJumps ≤ 50000))⟩⟩) le_rfl)
    (fun _ res h => ⟨fun rr hrr => match rr with
        | .inl _ => trivial
        | .inr (ep, i, mOut) =>
          let ⟨hep, hi, hm⟩ := h.2.2.2.2.2 ep i mOut hrr
          ⟨lt_of_le_of_lt hep h2q6lt, lt_of_le_of_lt hi hB0lt, fun m hmEq => (hm m hmEq).2⟩,
      h.1.mono le_rfl (Nat.le_succ j) le_rfl (Nat.mul_le_mul_left 2 (Nat.le_succ j)) (fun _ hv => hv), h.2.1⟩)
    (prngBucketStepWork_send_le ℓ n q) (prngBucketStepWork_dl_le ℓ n hj) (prngBucketStepWork_ij_le ℓ n hj)
    (prngBucketStepWork_cr_le ℓ n q) (prngBucketStepWork_df_le ℓ n hj)
  dsimp only [R, redPRNGAuthDFPaperBucketSplitProg]
  refine hMain.conseq (fun ρ hp => ⟨hp.1, hp.2.1, hp.2.2.1, ?_, hp.2.2.2.2⟩) (fun _ y _ hy => ⟨?_, hy.2.1, hy.2.2.1, hy.2.2.2⟩) le_rfl
  · rw [hp.2.2.2.1]; rcases qVal with (((((_ | _) | _) | _) | _) | _) <;> exact hqPayload
  · rcases y with ⟨(((((_ | _) | _) | _) | _) | _), _⟩ <;> exact hy.1

theorem prngBucketSplit_kitSessTriple {qep_c t0 xDI xDS xDF : ℕ} {tL : Option ℕ} {par gMain : Bool}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40)
    (hqep : qep_c ≤ q + 4) (ht0 : t0 ≤ 2 * q + 8) (htH : healEpoch tL ≤ t0)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll (PrngReI hw64) PrngA)
    (idOf : Party → IdentityKey) (hxDI : prngBucketInitWork q ≤ xDI) (hxDS : prngBucketStepWork ℓ n q ≤ xDS)
    (hxDF : 0 ≤ xDF) :
    let B0 := B0_p; let M := PrngM idOf B0
    let R := redPRNGAuthDFPaperBucketSplitProg (q + 1) B0 1 (qep_c + 1) maxForwardJumps tL par gMain t0
    KitSessTriple hw64 hw192 hfin (PrngQC hw64) (compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
      (PrngBucketReach ℓ q Pt idOf) (outerDFQinOf Pt ℓ w n)
      (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r) q xDI xDS xDF := by
  intro B0 M R; have hF : ∀ k, k < 2 ^ 64 → Fits w k := fun _ hk => fits_of_lt64 hw64 hk
  have htL4 : ∀ x, tL = some x → Fits w x ∧ Fits w (3 + 1) ∧ Fits w (x + (3 + 1)) := fun x hx => by
    rw [hx] at htH; change x + 2 ≤ t0 at htH; exact ⟨hF _ (by omega), hF _ (by norm_num), hF _ (by omega)⟩
  have htL3 : ∀ x, tL = some x → Fits w x ∧ Fits w (2 + 1) ∧ Fits w (x + (2 + 1)) := fun x hx => by
    rw [hx] at htH; change x + 2 ≤ t0 at htH; exact ⟨hF _ (by omega), hF _ (by norm_num), hF _ (by omega)⟩
  have hcb : ∀ g x, (PrngW hw64 hw192 hfin).q (.inr (.inr g)) x ≤ 4200000 := fun g x =>
    ((prngChalBnd_of_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (capChal := ckaPrngAnsCap) (pos_of_ge64 hw64) hw64 hw192 (sessOpAnsCap ℓ) hfin (fun p => (hPt p).trans (by decide))).ok g x).trans
      (by dsimp only [prngChalBnd_of_opCap, ckaPrngAnsCap]; omega)
  have ⟨_, hB0, hB⟩ := fit_maxAcc_all (q := q) hw64 hq
  have hops := prngOpCerts_opCap (n := n) (pos_of_ge64 hw64) hw64 hw192 hPt hfin idOf B0 B0 hB0 hB (prngFitsBytesHeads_of_slotHeadroom hSlot)
  refine { reachVal := fun k st hk hR => prngBucketReach_valFitsW hw64 hℓ hq hPt idOf k st hk hR, init := ?_, handle := ?_, fin := ?_ }
  · have hInitEs := initPRNGBucketHybridEStateC_sessOK (hw0 := pos_of_ge64 hw64) hw64 idOf B0 (q + 1) (3 + 1) tL par t0
      (hF 2 (by norm_num)) (hF _ (by omega)) (hF _ (by omega)) (hF _ (by omega)) htL4
      (SsInitPost := shiftedSsInitPost) (RsInitPost := shiftedRsInitPost) (SsOK := fun ss => ss.2 ≤ 0)
      (RsOK := fun _ rs => rs.2.1 < 2 ^ 60 ∧ rs.2.2 = []) (RecOK := prngRecOK ℓ (2 * q + 6)) 0 0 B0
      (fun _ hss => Nat.le_of_eq hss) (fun rs hrs => ⟨by rw [hrs.1]; norm_num, hrs.2⟩)
      (Γ := [.unit]) (bE := .bool false) (P := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h) ((liftReE_bool _ false) <~T le_rfl)
      (BsBv256 := 6) le_rfl hops.lamI hops.ckaInitA hops.ckaInitB hops.prngUp hops.eqI hops.fsInitSender hops.fsInitReceiver
      (hcb .process) (hcb .challPrng) (hcb .challPrf) (hcb .corr)
    exact (ckaDFCompilePureAuxRed_init_sessOK C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64)
      idOf M.opMacro M.sampMacro M.queryMacro R (Pin := fun _ => True) (Qout := fun y => PrngBucketReach ℓ q Pt idOf q y.2)
      (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw64 hw192 RAMMacros.none idOf hfin _)
      (bucketSplitInitWrap_sessOK (I := prngTargetIface ℓ Pt) M _ hInitEs (prngBucketCoreInit_work_le q))
      (fun _ hst => ⟨le_rfl, rfl, by dsimp only; rw [Nat.sub_self]; exact hst.1.mono (Nat.zero_le _) le_rfl le_rfl le_rfl (fun _ => prngVpInv_of_initShape),
        by dsimp only; rw [Nat.sub_self]; exact hst.2.1.mono (Nat.zero_le _) le_rfl, fun _ he => by rw [hst.2.2] at he; exact nomatch he⟩)) <~
      ((prngBucketFullInit_work_le q).trans hxDI)
  · intro k hk qt hqt; let j := q - (k + 1); have hj : j < q := (by omega); have hj1 : q - k = j + 1 := (by omega)
    have hCoreH := prngBucketSplit_handle_core_sessOK (qep_c := qep_c) (t0 := t0) (j := j) (tL := tL) (par := par) (gMain := gMain)
      hw64 hw192 hℓ hq hqep ht0 htH hj hSlot hPt hfin idOf (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc qt)) (outerDFQinOf_imp_prngQueryPayloadOK qt hqt)
    exact (ckaDFCompilePureAuxRed_handle_sessOK C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64)
      idOf M.opMacro M.sampMacro M.queryMacro R
      (Pst := fun st => GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B0 (2 * j) (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)) st.1.1 ∧
        BucketHsOK (2 * q + 6) (j + 1) st.1.2.1 ∧ (∀ e, st.2 = some e → e < 2 ^ 60))
      (q := (fig8SmCodecDF ℓ Pt).qenc qt)
      (Qc := fun _ y => PrngRawOutOK ℓ n q Pt y.1 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) B0 (2 * (j + 1)) (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
          (prngRecOK ℓ (2 * q + 6)) y.2.1.1 ∧ BucketHsOK (2 * q + 6) (j + 2) y.2.1.2.1 ∧ (∀ e, y.2.2 = some e → e < 2 ^ 60))
      (Qout := fun v => PrngBucketReach ℓ q Pt idOf k v.2 ∧ (Fig8DFRMatch qt v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1))
      (hCoreH.conseq (fun _ ⟨⟨hGs, hHs, hWin⟩, hqenc, haux⟩ => ⟨hGs, hHs, hWin, hqenc, haux⟩) (fun _ _ _ h => h) le_rfl)
      (fun _ r _ _ ⟨hOut, hGs', hHs', hWin'⟩ =>
        ⟨⟨Nat.le_of_lt hk, rfl, by dsimp only; rw [hj1]; exact hGs', by dsimp only; rw [hj1]; exact hHs', hWin'⟩,
         prngRawOutOK_imp_match_and_outBound hq hPt qt r hOut⟩)).conseq
      (fun _ ⟨⟨_, haux, hGs, hHs, hWin⟩, hqenc⟩ => ⟨⟨hGs, hHs, hWin⟩, haux, hqenc⟩) (fun _ _ _ h => h) hxDS
  · intro _ _
    exact (ckaDFCompilePureAuxRed_finish_sessOK C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64)
      idOf M.opMacro M.sampMacro M.queryMacro R (Pst := fun _ => True) (Qout := fun _ => True)
      ((redPRNGBucketSplit_finish_sessOK (hw0 := pos_of_ge64 hw64) (A := PrngA) (Wd := PrngW hw64 hw192 hfin)
        idOf B0 (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps t0 tL par gMain
        (hF 2 (by norm_num)) (hF _ (by omega)) (hF _ (by omega)) htL3).conseq (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl)).conseq
      (fun _ hR => ⟨trivial, hR.2.1⟩) (fun _ _ _ h => h) hxDF

end ConcreteBucket

end StepEngineAndHooks

/-! ## §5. Parametric & Ruled `DFPkgPrng` (`#58`) -/

section Leaf58Exports

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}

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
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng_u tL par t) := by
  have hw0 := pos_of_ramWordWindow hWin
  have hfin : GsuppFiniteAll (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) :=
    prng_gsuppFiniteAll_opCap (capChal := ckaPrngAnsCap) (capMax := outerPrimCap ℓ) hLaw
      (sessOpAnsCap_le_primCap ℓ) (by dsimp only [ckaPrngAnsCap, outerPrimCap]; omega)
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p =>
    let ⟨k, hk, hlen⟩ := hPtF; (hlen p).le.trans hk
  exact dfSimPkg_B_prng_u_of_kitTriple C K idA idB Dh encPt encT decT lam hWin hℓ (outerDF_qMaxFit hWin hℓ hW) hfin
    (prngSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap) ((prngBucketInitWork_ge_dummy q).trans hxDI) tL htL par t ht
    (fun qep_c hqep _ htc gMain t0 ht0_le htH_le =>
      have htc' := Finset.mem_Ico.1 htc
      ⟨PrngBucketReach ℓ q Pt (idsOf idA idB),
        prngBucketSplit_kitSessTriple (qep_c := qep_c) (t0 := t0) (tL := tL) (par := par) (gMain := gMain)
          hWin.1 hWin.2 hℓ (by omega) hqep (by omega) htH_le (sessQueryMaxSlot_fits_headroom48 hWin hℓ hW)
          hPt512 hfin (idsOf idA idB) hxDI hxDS hxDF⟩)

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
