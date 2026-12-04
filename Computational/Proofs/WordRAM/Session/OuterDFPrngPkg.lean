/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFPrngHooksSOK -- proof-setup: allow-public-import PrngVpInv, prngRecOK, and dfSimPkg_B_prng* appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap -- proof-setup: allow-public-import prngChalAnsA_opCap and prngSessQueryCode_opCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK -- proof-setup: allow-public-import EngineWordFit and SendHooksSOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK -- proof-setup: allow-public-import RecvHooksSOK and RecvOpSOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.ChallSimDFInst -- proof-setup: allow-public-import OuterDFBudgetOK, outerDFParams, and SessAdvUnliftSimHoles appear in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK
import Computational.Proofs.WordRAM.Session.AutoSessOuterdfShiftedEngine
import Computational.Proofs.WordRAM.Session.OuterDFSimHCost

/-!
# Leaf `#55` (`SESS-ODF-5`): Shifted `B_prng` (`B_prng2` & `B_prng3`) `DFPkgPrng` (`OuterDFPrngPkg`)

**Not trusted.** Closes **leaf `#55` (`SESS-ODF-5`)** — both shifted PRF-PRNG `DeliverForge`
reductions `(v1SessionRedsHaltedClamped …).B_prng (some (t - 2)) t` (`t ∈ Ico 2 (qep + 3)`) and
`(v1SessionRedsHaltedClamped …).B_prng (some (t - 3)) t` (`t ∈ Ico 3 (qep + 3)`) — both
parametric in `(xDI, xDS, xDF)` and specialized to `(outerDFXI ℓ q, outerDFXS ℓ n q, outerDFXF)`,
with zero residual hypotheses, zero `sorry`, and standard `[propext, Classical.choice, Quot.sound]`
axioms:

1. **§1. Closed `(xDI, xDS, xDF)` ceilings, `FitsBytesHead` from `hSlot`, & `outerDFQinOf` payload
   extraction:** `prngShiftedInitWork = 30000000`, `prngShiftedStepWork ℓ n q = 489 * n +
   120000 * ℓ + 200000000 * q + 159000000000`, `prngFitsBytesHeads_of_slotHeadroom`,
   `prngEngineWordFit`, and `outerDFQinOf_imp_prngQueryPayloadOK`.
2. **§2. `PrngShiftedReach`, `ValFitsW`, & `PrngRawOutOK` → `Fig8DFRMatch ∧ Fig8DFROutBound`:**
   tracks `GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B0 (2 * j) (PrngVpInv j j (j * maxForwardJumps))
   (prngRecOK ℓ (2 * q + 6))` at remaining query fuel `k ≤ q` (`j := q - k`), discharging
   `KitSessTriple.reachVal` and `Fig8DFROutBound` across all 6 arms.
3. **§3. Unified-`VpPost` `SendHooksSOK`, `RecvHooksSOK`, & `RecvOpSOK` on `hooksPRNGC B0 moH`:**
   joins `prngSendHooksSOK_opCap` and `prngRecvHooksSOK_opCap` onto shared
   `VpPost := PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps)` and caps `B_eqE ≤ 45000000`.
4. **§4. Polymorphic `challEC_sessOK_fixed`, 6-arm `implECDFShiftedPaperGen_sessOK`, &
   `prngShifted_kitSessTriple`:** simultaneously covers `redPRNGAuthDFShiftedDir2PaperProg`
   (`authH = false, Δcka = 0, l = t - 1`) and `redPRNGAuthDFShiftedPaperProg`
   (`authH = true, Δcka = 1, l = t - 2`) with zero `RAMWidthOK` dependence inside `KitSessTriple`.
5. **§5. Parametric & ruled `DFPkgPrng` & `SessAdvUnliftSimHoles`:**
   `dfPkg_B_prng2_at`, `dfPkg_B_prng3_at`, `dfPkg_B_prng2`, `dfPkg_B_prng3`,
   `outerDFSimHoles_B_prng2_at`, `outerDFSimHoles_B_prng3_at`, `outerDFSimHoles_B_prng2`,
   and `outerDFSimHoles_B_prng3`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASort DHFun ckaHdrCtTy ckaOps ckaPsTy ckaRrTy ckaSMQ ckaSMQDF ckaSMR
  ckaSMRDF ckaSig)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (PRNGTag prngSMCodecDF)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (boolEq healedByE isSomeE leN maxN maxOptE orE otherE pGet pSet posEpoch
  posIdx posSender sendsInE)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy cCompContainsE cCompInsertE cCompSetE
  cEpMgmtE cGsB cGsChall cGsComp cGsCorrs cGsEpoch cGsIdx cGsLeaks cGsMaxAcc cGsMk cGsSt cGsTL
  cGsTrans cGsTy cGsWin cRecPos cRecTy cRecordE cSafeChE challEC corrECShiftedPaper deliverEC
  deliverForgeEC deliverForgeECB1 deliverForgeECGen esAbort esG esH esMk esSetAbort esTy
  implECDFShiftedPaperGen implECShiftedPaperGen injectEC injectECB1 injectECGen leakDoomE
  modeCfgEC transmitEC vpId vpMk vpRoot vpSetVS vpTcur vpTcurNat vpTblTy vpVR vpVS vpΓ)
open CryptoGames.SM.Construction (Header Mode healEpoch hooksPRNGC initPRNGEStateC prngEsTy
  prngHsTy prngVpTy redPRNGAuthDFShiftedDir2PaperProg redPRNGAuthDFShiftedPaperGenProg
  redPRNGAuthDFShiftedPaperProg)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8DFG PrngG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif Comp CostedReduction Env Expr IdKey Iface Ops PlainT
  Sig Ty UniformSamplerTag Var atomicFig8Ops atomicPureOps atomicSessionOps atomicSig
  fig8CtT fig8SmCodecDF fsRecvStT fsSendStT lctT lpubT prngTargetIface smRrT)

namespace Computational.Proofs.WordRAM.Session.OuterDFPrngPkg

open Computational.Proofs.WordRAM.Session.AutoSessOuterdfShiftedEngine (ShiftedPolyQOK
  ShiftedPolyROK implECDFShiftedPaperGen_sessOK)

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters fSortCKA
  fig8CkaOpsShallow fig8SrcQDFT fig8SrcRDFT prngPureAuxBundle)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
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
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxF8 sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom48 sessSendMaxF8 sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal adaptRDFVal
  ckaDFCompilePureAuxRed_finish_sessOK ckaDFCompilePureAuxRed_handle_sessOK
  ckaDFCompilePureAuxRed_init_sessOK fig8AdaptRDF_match_and_outBound
  fig8DFROutBound_arm0_of_ctLen fig8DFROutBound_arm1_accepted_none
  fig8DFROutBound_arm1_accepted_some fig8DFROutBound_arm1_rejected
  fig8DFROutBound_arm2_of_skippedSum fig8SplitIn_sessOK_sessDynKit idKey_valFitsW sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK (bv256_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaSrcSig)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK
  exprFitsW_cEpMgmtE exprFitsW_cRecordE exprFitsW_healedByE exprFitsW_isSomeE exprFitsW_leakDoomE
  exprFitsW_orE exprFitsW_pGet exprOps_false_cEpMgmtE exprOps_false_cRecordE
  exprOps_false_leakDoomE gs_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK (RecvHooksSOK RecvOpSOK RecvOutPost
  deliverEC_sessOK deliverForgeECB1_sessOK deliverForgeEC_sessOK injectECB1_sessOK injectEC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (SendHooksSOK
  corrECShiftedPaper_sessOK gsOK_cEpMgmtE gsOK_cRecordE transmitEC_sessOK vSendC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngHooksSOK (PrngVpInv PrngVpShape
  dfSimPkg_B_prng2_of_kitTriple dfSimPkg_B_prng3_of_kitTriple initPRNGEStateC_sessOK
  modeCfgEC_challOKE_sessOK modeCfgEC_injectFullE_sessOK prngAddrB prngBeqEOpCap prngBeqMOpCap
  prngBfsRecvOpCap prngBfsRecvOpCap_le_489n prngBfsSendOpCap prngCommitGen_sessOK prngEqEPre
  prngEqMPre prngHdrCtOK prngHdrCtOK_of_outerDFQin_df prngHdrCtOK_of_outerDFQin_dl
  prngHdrCtOK_of_outerDFQin_ij prngHs_valFitsW prngOpCerts_opCap prngOutMsgOK prngPqB
  prngPqB_add_addrB_le_sendMaxF8 prngRecOK prngRecvHooksSOK_opCap prngRecvOpSOK_opCap
  prngRevealC_sessOK prngSendCtOK prngSendHooksSOK_opCap prngSendMsgOK
  prngSendMsgOK_of_outerDFQin_ch prngSendMsgOK_of_outerDFQin_tr prngSerB prngShiftedBstartRecv
  prngShiftedBstartSend prngSkippedSum prngSkippedSum_zero_init prngSrcIface prngVp_valFitsW
  psSameShapeAsPrngVp redPRNGShifted_finish_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_bind_ok liftReC_ret_eq
  liftReE_bool liftReE_ite liftReE_not liftReE_pair liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead aEnc_plain_len optBytesLen
  valFitsW_bytes)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (prngChalBnd_of_opCap sessOpByteCap
  sessOpByteCap_eq shiftedBfsSendOpCap shiftedRsInitPost shiftedSsInitPost)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_bind pureAux_caseOptC
  pureAux_caseSumC pureAux_iteC pureAux_of_noOps pureAux_ret)
open Computational.Proofs.WordRAM.Session.OuterDFSimHCost (outerDFHCost_B_prng2
  outerDFHCost_B_prng3)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (DFPkgPrng OuterDFBudgetOK outerDFParamsAt outerDFQinOf outerDF_qMaxFit)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFParams outerDFXF outerDFXI
  outerDFXS outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap prngChalAnsA_opCap
  prngSessQueryCode_opCap prng_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


/-! ## §1. Closed `(xDI, xDS, xDF)` Ceilings, `FitsBytesHead` from `hSlot`, & `outerDFQinOf` -/

section CapsAndGuards

/-- Closed `init` extra dynamic work ceiling for shifted `B_prng` (`28,960,006 ≤ 30,000,000`). -/
@[expose] def prngShiftedInitWork : ℕ := 30000000

/-- Closed per-step extra dynamic work ceiling covering all 6 arms of `implECDFShiftedPaperGen`
on shifted `B_prng`. -/
@[expose] def prngShiftedStepWork (ℓ n q : ℕ) : ℕ := 489 * n + 120000 * ℓ + 200000000 * q + 159000000000

theorem pos_of_ge64 {w : ℕ} (hw64 : 64 ≤ w) : 0 < w := lt_of_lt_of_le (by decide) hw64

private theorem fits_of_lt64 {w k : ℕ} (hw64 : 64 ≤ w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw64)

private theorem fits_mono {w a b : ℕ} (h : a ≤ b) (hb : Fits w b) : Fits w a := lt_of_le_of_lt h hb

/-- Discharges `FitsBytesHead w ℓ byteCap` directly from the slot-headroom bound
`1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w`
(satisfied both on the outer slice via `sessQueryMaxSlot_fits_headroom48` AND unconditionally at
`w = 64, n = 2 ^ 20` across all `q ≤ 2 ^ 24`). -/
theorem fitsBytesHead_of_slotHeadroom {ℓ w n byteCap : ℕ}
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hb : byteCap ≤ 256 * n + 7600 * ℓ + 2 ^ 30) : FitsBytesHead w ℓ byteCap := by
  unfold FitsBytesHead
  show 16 * w * (byteCap + 2 * (ℓ / 32) + 256) < 2 ^ w
  have hinner : byteCap + 2 * (ℓ / 32) + 256 ≤ 64 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    dsimp only [sessQueryMaxSlot]; omega
  have hle : 16 * w * (byteCap + 2 * (ℓ / 32) + 256) ≤
      1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
    calc 16 * w * (byteCap + 2 * (ℓ / 32) + 256)
        ≤ 16 * w * (64 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)) := Nat.mul_le_mul_left (16 * w) hinner
      _ = 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by ring
  exact lt_of_le_of_lt hle hSlot

/-- Discharges all 4 `FitsBytesHead` hypotheses of `prngOpCerts_opCap` directly from `hSlot`
(with zero `RAMWidthOK` dependence). -/
theorem prngFitsBytesHeads_of_slotHeadroom {ℓ w n : ℕ}
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w) :
    FitsBytesHead w ℓ (max (sessOpByteCap ℓ + prngPqB ℓ + prngAddrB ℓ) (sessOpByteCap ℓ)) ∧
    FitsBytesHead w ℓ (2 * prngSerB ℓ n + 80) ∧
    FitsBytesHead w ℓ (2 * (prngSerB ℓ n + prngPqB ℓ + prngAddrB ℓ + 8)) ∧
    FitsBytesHead w ℓ (2 * (sessOpByteCap ℓ + prngSerB ℓ n)) := by
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  refine ⟨fitsBytesHead_of_slotHeadroom hSlot ?_, fitsBytesHead_of_slotHeadroom hSlot ?_,
    fitsBytesHead_of_slotHeadroom hSlot ?_,
    fitsBytesHead_of_slotHeadroom hSlot ?_⟩ <;>
    (dsimp only [prngPqB, prngAddrB, prngSerB, sessSendMaxF8, sessQueryMaxF8]
     try rw [hbc]
     omega)

/-- `prngBfsSendOpCap ℓ ≤ 120000 * ℓ + 330000000` (`n`-independent!). -/
theorem prngBfsSendOpCap_le (ℓ : ℕ) : prngBfsSendOpCap ℓ ≤ 120000 * ℓ + 330000000 := by
  dsimp only [prngBfsSendOpCap, shiftedBfsSendOpCap, prngPqB, prngAddrB, sessSendMaxF8]
  omega

/-- `prngBeqEOpCap ℓ ≤ 45000000` under `ℓ < 10 ^ 6` (eliminating `j * ℓ` cross-terms). -/
theorem prngBeqEOpCap_le {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) : prngBeqEOpCap ℓ ≤ 45000000 := by
  dsimp only [prngBeqEOpCap]; omega

/-- `prngShiftedInitWork ≤ outerDFXI ℓ q` (`> 286×` slack even at `ℓ = 0, q = 0`). -/
theorem prngShiftedInitWork_le_outerDFXI (ℓ q : ℕ) : prngShiftedInitWork ≤ outerDFXI ℓ q := by
  dsimp only [prngShiftedInitWork, outerDFXI]; omega

/-- `prngShiftedStepWork ℓ n q ≤ outerDFXS ℓ n q` (`111 * n` wire slack, `> 8.7×` `ℓ` slack,
`> 55×` constant slack, `> 21,900×` `q` slack). -/
theorem prngShiftedStepWork_le_outerDFXS (ℓ n q : ℕ) : prngShiftedStepWork ℓ n q ≤ outerDFXS ℓ n q := by
  dsimp only [prngShiftedStepWork, outerDFXS]; omega

theorem prngShiftedStepWork_send_le (ℓ n q : ℕ) : (prngShiftedBstartSend + max 65000 (120000 * ℓ + 330000000)) ≤
      prngShiftedStepWork ℓ n q := by
  have hmax : max 65000 (120000 * ℓ + 330000000) = 120000 * ℓ + 330000000 :=
    Nat.max_eq_right (Nat.le_trans (by norm_num) (Nat.le_add_left 330000000 (120000 * ℓ)))
  rw [hmax]
  dsimp only [prngShiftedBstartSend, prngShiftedStepWork]
  omega

theorem prngShiftedStepWork_chall_le (ℓ n q : ℕ) :
    (0 + (prngShiftedBstartSend + max 65000 (120000 * ℓ + 330000000))) ≤ prngShiftedStepWork ℓ n q := by
  rw [Nat.zero_add]
  exact prngShiftedStepWork_send_le ℓ n q

theorem prngShiftedStepWork_dl_le {j q : ℕ} (ℓ n : ℕ) (hj : j < q) : ((2 * j) * (3250000 + 45000000) +
      (prngShiftedBstartRecv + (489 * n + 64000 * ℓ + 158100000000)) +
      0 + prngBeqMOpCap ℓ) ≤ prngShiftedStepWork ℓ n q := by
  dsimp only [prngShiftedBstartRecv, prngBeqMOpCap, prngShiftedStepWork]
  omega

theorem prngShiftedStepWork_ij_le {j q : ℕ} (ℓ n : ℕ) (hj : j < q) : ((2 * j) * (3250000 + 45000000) +
      (prngShiftedBstartRecv + (489 * n + 64000 * ℓ + 158100000000)) + max 0 0) ≤
      prngShiftedStepWork ℓ n q := by
  have hmax : max 0 0 = 0 := rfl
  rw [hmax]
  dsimp only [prngShiftedBstartRecv, prngShiftedStepWork]
  omega

theorem prngShiftedStepWork_cr_le (ℓ n q : ℕ) : 0 ≤ prngShiftedStepWork ℓ n q := Nat.zero_le _

theorem prngShiftedStepWork_df_le {j q : ℕ} (ℓ n : ℕ) (hj : j < q) :
    (2 * ((2 * j) * (3250000 + 45000000)) + 3250000 +
      (prngShiftedBstartRecv + (489 * n + 64000 * ℓ + 158100000000)) + max 0 0) ≤
      prngShiftedStepWork ℓ n q := by
  have hmax : max 0 0 = 0 := rfl
  rw [hmax]
  dsimp only [prngShiftedBstartRecv, prngShiftedStepWork]
  omega

/-- `EngineWordFit` at `epCap = 2 * q + 6` for all `idxCap ≤ q + 1`, `usedCap ≤ 2 * q + 2`
whenever `64 ≤ w` and `q < 2 ^ 40`. -/
theorem prngEngineWordFit {w q Δ qep_c l tStar idxCap usedCap : ℕ} (hw64 : 64 ≤ w) (hq : q < 2 ^ 40) (hΔ : Δ ≤ 4)
    (hqep : qep_c ≤ q + 4) (hl : l ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6)
    (hidx : idxCap ≤ q + 1) (hused : usedCap ≤ 2 * q + 2) :
    EngineWordFit w (q + 1) Δ (qep_c + 1) maxForwardJumps l tStar
      (2 * q + 6) idxCap ((q + 1) * (maxForwardJumps + 1)) usedCap := by
  have hmf : maxForwardJumps = 25000 := rfl
  refine
    { fit2 := fits_of_lt64 hw64 (by norm_num), fitL1 := fits_of_lt64 hw64 (by omega),
      fitEpDelta := fits_of_lt64 hw64 (by omega)
      fitQep1 := fits_of_lt64 hw64 (by omega)
      fitMaxAccSkip := fits_of_lt64 hw64 (by rw [hmf]; omega)
      fitIdx1 := fits_of_lt64 hw64 (by omega)
      fitUsed1 := fits_of_lt64 hw64 (by omega)
      fitLShift := fits_of_lt64 hw64 (by omega)
      fitTStar := fits_of_lt64 hw64 (by omega) }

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

/-- Per-arm base query payload guard on `(fig8SrcQDFT ℓ Pt).denote`. -/
@[expose] def PrngBaseQOK (ℓ n : ℕ) (Pt : Type) :
    (Ty.sum (Ty.sum (Ty.sum (Ty.sum (.prod .bool (.prod (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
              (.opt (.base .bv256))))
            (.prod .bool (.prod (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
              (.prod (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT) (.opt (.base .bv256))))))
          (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt))))
        (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt))))
      .bool).denote → Prop
  | .inl (.inl (.inl (.inl (_, m, _)))) => prngSendMsgOK ℓ m
  | .inl (.inl (.inl (.inr (_, m0, m1, _)))) => prngSendMsgOK ℓ m0 ∧ prngSendMsgOK ℓ m1
  | .inl (.inl (.inr (_, c))) => prngHdrCtOK ℓ n c
  | .inl (.inr (_, c)) => prngHdrCtOK ℓ n c
  | .inr _ => True

/-- Full 6-arm query payload guard on `fig8SrcQDFT ℓ Pt`. -/
@[expose] def PrngQueryPayloadOK (ℓ n : ℕ) (Pt : Type) :
    (fig8SrcQDFT ℓ Pt).denote → Prop
  | .inl qBase => PrngBaseQOK ℓ n Pt qBase
  | .inr (_, c1, c2) => prngHdrCtOK ℓ n c1 ∧ prngHdrCtOK ℓ n c2

/-- Extracts `PrngQueryPayloadOK` directly from `outerDFQinOf Pt ℓ w n qt`. -/
theorem outerDFQinOf_imp_prngQueryPayloadOK {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ℓ w n : ℕ} (qt : (Fig8DFG Pt ℓ).Domain) (h : outerDFQinOf Pt ℓ w n qt) :
    PrngQueryPayloadOK ℓ n Pt (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc qt)) := by
  rcases qt with (((((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p) | ⟨p, c1, c2⟩)
  · exact prngSendMsgOK_of_outerDFQin_tr p m r h
  · exact prngSendMsgOK_of_outerDFQin_ch p m0 m1 r h
  · exact prngHdrCtOK_of_outerDFQin_dl p c h
  · exact prngHdrCtOK_of_outerDFQin_ij p c h
  · exact trivial
  · exact prngHdrCtOK_of_outerDFQin_df p c1 c2 h

end CapsAndGuards

/-! ## §2. `PrngShiftedReach`, `ValFitsW`, & `PrngRawOutOK` → `Fig8DFRMatch ∧ Fig8DFROutBound` -/

section ReachabilityAndValFits

variable {ℓ : ℕ} {Pt : Type}

/-- Receive result output invariant (`arm 1`). -/
@[expose] def PrngRrOK (ℓ n : ℕ) {Pt : Type} :
    (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote → Prop
  | .inl () => True
  | .inr (ep, (i, msg?)) =>
      ep < 2 ^ 60 ∧ i < 2 ^ 60 ∧
      ∀ m, msg? = some m → m.1.2.1.length + optBytesLen m.1.2.2.2 ≤ prngSerB ℓ n + 8

/-- Revealed party state output invariant (`arm 2`). -/
@[expose] def PrngPsOK (ℓ q : ℕ) {Pt : Type}
    (ps : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))).denote) : Prop :=
  ps.2.2.2.2.2.2 ≤ 2 * q + 4 ∧
  (∀ k > ps.2.2.2.2.2.2, ps.2.2.2.1 k = none) ∧
  (∀ ss, ps.2.2.1 = some ss → ss.2 < 2 ^ 60) ∧
  (∀ k ≤ ps.2.2.2.2.2.2, ∀ rck ri sk, ps.2.2.2.1 k = some (rck, (ri, sk)) → ri < 2 ^ 60 ∧ ∀ e ∈ sk, e.1 < 2 ^ 60) ∧
  prngSkippedSum ps.2.2.2.2.2.2 ps.2.2.2.1 ≤ (q + 2) * 50000

/-- Full 6-arm raw output invariant on `(fig8SrcRDFT ℓ Pt).denote`. -/
@[expose] def PrngRawOutOK (ℓ n q : ℕ) (Pt : Type) :
    (fig8SrcRDFT ℓ Pt).denote → Prop
  | .inl (.inl (.inl (.inl (.inl ct?)))) => ∀ hc, ct? = some hc → prngSendCtOK ℓ (2 * q + 6) hc
  | .inl (.inl (.inl (.inl (.inr ct?)))) => ∀ hc, ct? = some hc → prngSendCtOK ℓ (2 * q + 6) hc
  | .inl (.inl (.inl (.inr rr?))) => ∀ rr, rr? = some rr → PrngRrOK ℓ n rr
  | .inl (.inl (.inr rr?)) => ∀ rr, rr? = some rr → PrngRrOK ℓ n rr
  | .inl (.inr ps?) => ∀ ps, ps? = some ps → PrngPsOK ℓ q ps
  | .inr rr? => ∀ rr, rr? = some rr → PrngRrOK ℓ n rr

/-- Reachability invariant at remaining query fuel `k ≤ q` (`j := q - k` queries already run)
on the compiled state `prngEsTy × (IdentityKey × IdentityKey)`. -/
@[expose] def PrngShiftedReach (ℓ q : ℕ) (Pt : Type) [SampleableType Pt]
    (idOf : Party → IdentityKey) (k : ℕ) (st : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (@prngEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))).denote ×
      (IdentityKey × IdentityKey)) : Prop :=
  let j := q - k
  k ≤ q ∧
  st.2 = (idOf .A, idOf .B) ∧
  GsOK (fSortCKA ℓ Pt) (2 * q + 6) j ((q + 1) * (maxForwardJumps + 1)) (2 * j)
    (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)) st.1.1

/-- Converts initial `PrngVpShape` (`epCap = 0`) produced by `initPRNGEStateC_sessOK` into
`PrngVpInv 0 0 0`. -/
theorem prngVpInv_of_initShape [SampleableType Pt] {vp : (mapTy (fSortCKA ℓ Pt)
      (@prngVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))).denote}
    (h : PrngVpShape (fun ss => ss.2 ≤ 0) (fun _ rs => rs.2.1 < 2 ^ 60 ∧ rs.2.2 = []) 0 vp) :
    PrngVpInv 0 0 0 vp where
  vs_le := h.vs_ok
  vr_ok k rs hrs := by
    obtain ⟨h1, h2⟩ := h.vr_ok k rs hrs
    exact ⟨h1, by rw [h2]; exact Nat.zero_le _, fun _ he => by rw [h2] at he; nomatch he⟩
  vr_above := h.vr_above
  tcur_le := h.tcur_le
  sk_le := by
    have htc0 : vp.2.2.2.2.2.2 = 0 := Nat.eq_zero_of_le_zero h.tcur_le
    rw [htc0]
    cases h0 : vp.2.2.2.1 0 with
    | none =>
        have hr1 : List.range 1 = [0] := rfl
        dsimp only [prngSkippedSum]
        rw [hr1]
        simp only [List.map, h0, List.sum_cons, List.sum_nil, Nat.add_zero, le_rfl]
    | some rs0 =>
        rw [prngSkippedSum_zero_init h0 (h.vr_ok 0 rs0 h0).2]

section ValFitsHelpers

variable [BitCodec Pt]

private theorem pt_valFitsW {w : ℕ} (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (p : Pt) :
    ValFitsW w (aEnc ℓ Pt) (.base .pt) p := by
  change (BitCodec.encode p).length < 2 ^ w
  exact fits_of_lt64 hw64 (lt_of_le_of_lt (hPt p) (by norm_num))

private theorem bytes32_valFitsW {w : ℕ} (hw64 : 64 ≤ w) {cap : ℕ}
    (hcap : 9 * cap + 1 < 2 ^ 64) (bs : Bytes) (hbs : bs.length ≤ cap) :
    ValFitsW w (aEnc ℓ Pt) (.base (.bytes 32)) bs :=
  valFitsW_bytes 32 bs (fits_of_lt64 hw64 (by omega))

private theorem u32_valFitsW {w : ℕ} (hw64 : 64 ≤ w) (x : BitVec 32) : ValFitsW w (aEnc ℓ Pt) (.base .u32) x := by
  change (aEnc ℓ Pt .u32 x).length < 2 ^ w
  have : (aEnc ℓ Pt .u32 x).length = 32 := by change (List.ofFn _).length = 32; exact List.length_ofFn
  rw [this]; exact fits_of_lt64 hw64 (by norm_num)

private theorem u64_valFitsW {w : ℕ} (hw64 : 64 ≤ w) (x : BitVec 64) : ValFitsW w (aEnc ℓ Pt) (.base .u64) x := by
  change (aEnc ℓ Pt .u64 x).length < 2 ^ w
  have : (aEnc ℓ Pt .u64 x).length = 64 := by change (List.ofFn _).length = 64; exact List.length_ofFn
  rw [this]; exact fits_of_lt64 hw64 (by norm_num)

private theorem plain_valFitsW {w : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (pl : Plain ℓ) :
    ValFitsW w (aEnc ℓ Pt) PlainT pl := by
  change (aEnc ℓ Pt .plain pl).length < 2 ^ w
  rw [aEnc_plain_len]
  exact fits_of_lt64 hw64 (by omega)

/-- `ValFitsW` for `cRecTy` payload from `prngRecOK ℓ epCap` (`epCap < 2 ^ 60`). -/
theorem prngRec_valFitsW {w epCap : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hep60 : epCap + 1 < 2 ^ 60)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (r : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (cRecTy (KC := BitVec 256) (Γ := CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (CCoins := BitVec 256) (T := Pt) (I := Pt) (KR := BitVec 256) (RSt := BitVec 256)
        (K := BitVec 256) (SS := RatchetSenderState (BitVec 256))
        (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (M := LibsignalMsgPublicPart × Plain ℓ)
        (E := ℕ × LibsignalCiphertextWithSalt32))).denote)
    (hr : prngRecOK ℓ epCap r) : ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
        (.prod (.base .msg) (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
            (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
            (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))))
      r.2 := by
  obtain ⟨⟨hpq, haddr⟩, hep, hi, hct⟩ := hr
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  refine ⟨⟨⟨u32_valFitsW hw64 _, ?_, bv256_valFitsW hw64 _, ?_⟩, plain_valFitsW hw64 hℓ _⟩,
    ⟨fits_of_lt64 hw64 (lt_of_le_of_lt hep (lt_trans hep60 (by norm_num))), ?_⟩,
    fits_of_lt64 hw64 (lt_trans hi (by norm_num)),
    ⟨bytes32_valFitsW hw64 (cap := sessOpByteCap ℓ) (by rw [hbc]; omega) _ hct, u64_valFitsW hw64 _⟩,
    bv256_valFitsW hw64 _⟩
  · exact bytes32_valFitsW hw64 (cap := prngPqB ℓ)
      (by dsimp only [prngPqB, sessSendMaxF8]; omega) _ hpq
  · cases ha : r.2.1.1.2.2.2 with
    | none => trivial
    | some ad =>
        have had : ad.length ≤ prngAddrB ℓ := by
          dsimp only [optBytesLen] at haddr
          rw [ha] at haddr
          exact haddr
        exact bytes32_valFitsW hw64 (cap := prngAddrB ℓ) (by dsimp only [prngAddrB, sessSendMaxF8]; omega) ad had
  · cases r.2.2.1.2 with
    | none => trivial
    | some p => exact pt_valFitsW hw64 hPt p

/-- Discharges `KitSessTriple.reachVal` for `PrngShiftedReach`. -/
theorem prngShiftedReach_valFitsW {w q : ℕ} [SampleableType Pt] (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idOf : Party → IdentityKey) (k : ℕ)
    (st : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (@prngEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))).denote ×
      (IdentityKey × IdentityKey))
    (_hk : k ≤ q) (hR : PrngShiftedReach ℓ q Pt idOf k st) : ValFitsW w (aEnc ℓ Pt)
      (.prod (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
        (@prngEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
        (.prod IdKey IdKey))
      st := by
  obtain ⟨_, haux, hGs⟩ := hR
  have hmf : maxForwardJumps = 25000 := rfl
  have hj : q - k ≤ q := Nat.sub_le q k
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  refine ⟨⟨gs_valFitsW hGs (fits_of_lt64 hw64 (by omega)) (fits_of_lt64 hw64 (by omega))
      (fits_of_lt64 hw64 (by rw [hmf]; omega))
      (fits_of_lt64 hw64 (by omega))
      (fun vp hvp => prngVp_valFitsW hw64 hPt768 (fits_of_lt64 hw64 (by omega))
        (fun ss hss => fits_mono (hss.trans (hj.trans (Nat.le_of_lt hq))) (fits_of_lt64 hw64 (by norm_num)))
        (fun _ rs ⟨hri, hlen, hmem⟩ =>
          ⟨fits_of_lt64 hw64 (lt_trans hri (by norm_num)),
           fits_of_lt64 hw64 (by
             have hmul : (q - k) * maxForwardJumps ≤ q * 25000 := by rw [hmf]; exact Nat.mul_le_mul_right 25000 hj
             omega),
           fun e he => fits_of_lt64 hw64 (lt_trans (hmem e he) (by norm_num))⟩)
        vp hvp.toShape)
      (prngRec_valFitsW hw64 hℓ (by omega) hPt),
    prngHs_valFitsW hw64 hPt768 st.1.2.1, trivial⟩, ?_⟩
  rw [haux]
  exact ⟨idKey_valFitsW hw64 _, idKey_valFitsW hw64 _⟩

end ValFitsHelpers

/-- Discharges `Fig8DFRMatch ∧ Fig8DFROutBound` from `PrngRawOutOK`. -/
theorem prngRawOutOK_imp_match_and_outBound {w n q : ℕ} [BitCodec Pt] (hq : q < 2 ^ 40)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (qt : (Fig8DFG Pt ℓ).Domain) (r : (fig8SrcRDFT ℓ Pt).denote)
    (hr : PrngRawOutOK ℓ n q Pt r) : Fig8DFRMatch qt (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc qt)) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
        (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc qt)) := by
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  have hrr : ∀ rr : (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote, PrngRrOK ℓ n rr →
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr))) := by
    intro rr hok
    rcases rr with ⟨⟩ | ⟨ep, i, msg?⟩
    · exact fig8DFROutBound_arm1_rejected w n q
    · obtain ⟨hep, hi, hm⟩ := hok
      cases msg? with
      | none => exact fig8DFROutBound_arm1_accepted_none hep hi
      | some m =>
          rcases m with ⟨⟨pn, pqmsg, salt, addrs?⟩, pl⟩
          have hm' := hm _ rfl
          dsimp only [optBytesLen, prngSerB, sessQueryMaxF8] at hm'
          refine fig8DFROutBound_arm1_accepted_some hep hi ?_
          cases addrs? <;> dsimp only at hm' ⊢ <;> omega
  refine fig8AdaptRDF_match_and_outBound qt r ?_ ?_ ?_ ?_ ?_ ?_
  · intro ⟨⟨ep, t?⟩, i, ⟨ct, tag⟩, salt⟩ heq
    rw [heq] at hr
    obtain ⟨hep, hi, hct⟩ := hr _ rfl
    change ep ≤ 2 * q + 6 + 1 at hep
    change ct.length ≤ sessOpByteCap ℓ at hct
    exact fig8DFROutBound_arm0_of_ctLen t? (lt_of_le_of_lt hep (by omega)) hi hPt (by rw [hbc] at hct; omega)
  · intro ⟨⟨ep, t?⟩, i, ⟨ct, tag⟩, salt⟩ heq
    rw [heq] at hr
    obtain ⟨hep, hi, hct⟩ := hr _ rfl
    change ep ≤ 2 * q + 6 + 1 at hep
    change ct.length ≤ sessOpByteCap ℓ at hct
    exact fig8DFROutBound_arm0_of_ctLen t? (lt_of_le_of_lt hep (by omega)) hi hPt (by rw [hbc] at hct; omega)
  · intro rr heq; rw [heq] at hr; exact hrr rr (hr rr rfl)
  · intro rr heq; rw [heq] at hr; exact hrr rr (hr rr rfl)
  · intro ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩ heq
    rw [heq] at hr
    obtain ⟨htc, hab, hvs, hnat, hsum⟩ := hr _ rfl
    change tc ≤ 2 * q + 4 at htc
    change prngSkippedSum tc vrTbl ≤ (q + 2) * 50000 at hsum
    exact ⟨hab, fig8DFROutBound_arm2_of_skippedSum hPt hvs htc
      (lt_of_le_of_lt htc (show 2 * q + 4 < 2 ^ 60 by omega)) hnat hsum⟩
  · intro rr heq; rw [heq] at hr; exact hrr rr (hr rr rfl)

end ReachabilityAndValFits

/-! ## §3. Unified-`VpPost` `SendHooksSOK`, `RecvHooksSOK`, & `RecvOpSOK` on `hooksPRNGC` -/

section UnifiedHooksAndOps

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

-- Needed because SendHooksSOK.defaultE_ok unfolds prngPureAuxBundle.opMacro AST (> 8000 depth).
set_option maxRecDepth 100000 in
/-- Step-`j` `SendHooksSOK` on `hooksPRNGC B0 moH` with unified
`VpPost := PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps)` and `BfsSend := 120000 * ℓ +
330000000`. -/
theorem prngSendHooksSOK_step {j : ℕ} {CtxOK : (mapTy (fSortCKA ℓ Pt)
      (cGsTy (@prngVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))).denote → Prop}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hq : q < 2 ^ 40) (hj : j < q)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64))
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) (B0 : ℕ) (moH : Mode) (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B0)
    (htStar : Fits w moH.tStar) (htH : Fits w moH.tH) :
    SendHooksSOK (w := w) (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) (enc := aEnc ℓ Pt)
      (A := prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
        (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
      (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (hooksPRNGC B0 moH)
      (fun aux => aux = (idOf .A, idOf .B))
      (fun _ => True)
      CtxOK
      (PrngVpInv j j (j * maxForwardJumps))
      (PrngVpInv (j + 1) j (j * maxForwardJumps))
      (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
      (prngSendMsgOK ℓ) (prngSendCtOK ℓ (2 * q + 6)) (2 * q + 6)
      prngShiftedBstartSend (120000 * ℓ + 330000000) 65000 := by
  have hHeads := prngFitsBytesHeads_of_slotHeadroom hSlot
  obtain ⟨hvp1, hvp2, htc1, htc2, hStart, hFs, hDef⟩ :=
    prngSendHooksSOK_opCap (n := n) (pos_of_ge64 hw64) hw64 hw192 hPt hfin idOf B0 B0 moH
      (tcCap := j) (sendCap := j) (skCap := j * maxForwardJumps) (epCap := 2 * q + 6)
      (CtxOK := CtxOK)
      hB0 hB htStar htH (by omega) (by omega) hHeads
  have hSkMono : j * maxForwardJumps ≤ (j + 1) * maxForwardJumps :=
    Nat.mul_le_mul_right maxForwardJumps (Nat.le_succ j)
  refine
    { vpPre_mid := hvp1, vpMid_post := fun _ hv => (hvp2 _ hv).mono le_rfl le_rfl hSkMono, vpPre_tcur := htc1,
      vpMid_tcur := htc2
      startSend_ok := hStart
      fsSend_ok := by
        intro Γ hE ctxE pE tE ssE hdrE mE pairE s1E P hNo hPre
        exact (hFs hE ctxE pE tE ssE hdrE mE pairE s1E hNo hPre).conseq (fun _ h => h)
          (fun _ _ _ hy => ⟨hy.1, fun v' ct hEq =>
            let ⟨hvp, hct⟩ := hy.2 v' ct hEq
            ⟨hvp.mono le_rfl le_rfl hSkMono, hct⟩⟩)
          (prngBfsSendOpCap_le ℓ)
      defaultE_ok := hDef }

/-- Step-`j` `RecvHooksSOK` on `hooksPRNGC B0 moH` with unified
`VpPost := PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps)` and
`B_fr := 489 * n + 64000 * ℓ + 158100000000`. -/
theorem prngRecvHooksSOK_step {j : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hq : q < 2 ^ 40) (hj : j < q)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64))
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) (moH : Mode) (htStar : Fits w moH.tStar) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    RecvHooksSOK (w := w) (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) (enc := aEnc ℓ Pt)
      (A := prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
        (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
      M (hooksPRNGC B0 moH)
      (2 * q + 6) j B0 (2 * j)
      (fun aux => aux = (idOf .A, idOf .B))
      (PrngVpInv j j (j * maxForwardJumps))
      (PrngVpInv (j + 1) j (j * maxForwardJumps))
      (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
      (fun _ => True)
      (prngRecOK ℓ (2 * q + 6)) (prngHdrCtOK ℓ n) (prngOutMsgOK ℓ n)
      prngShiftedBstartRecv (489 * n + 64000 * ℓ + 158100000000) 0 := by
  intro B0 M
  have ⟨hB0, hB⟩ := fit_maxAccSkip_pair (w := w) (q := q) hw64 hq
  have hHeads := prngFitsBytesHeads_of_slotHeadroom hSlot
  have raw := prngRecvHooksSOK_opCap (n := n) (pos_of_ge64 hw64) hw64 hw192 hPt hfin idOf B0 B0 moH
    (tcCap := j) (sendCap := j) (skCap := j * maxForwardJumps)
    (epCap := 2 * q + 6) (idxCap := j) (maxAccCap := B0) (used := 2 * j)
    hB0 hB htStar (by omega) le_rfl hHeads
  have hSkEq : j * maxForwardJumps + maxForwardJumps = (j + 1) * maxForwardJumps :=
    (Nat.succ_mul j maxForwardJumps).symm
  refine
    { vp_pre_mid := raw.vp_pre_mid
      vp_mid_post := fun _ hv => (raw.vp_mid_post _ hv).mono le_rfl (Nat.le_succ j) (Nat.le_of_eq hSkEq)
      tcur_succ_le := raw.tcur_succ_le
      startRecv_ok := raw.startRecv_ok
      fsRecv_ok := by
        intro Γ' hE ctxE pE tE vE hdrE ctE recE P s1Val cVal haux hh hctx hp ht hv hhdr hct hrec hInv
        exact (raw.fsRecv_ok hE ctxE pE tE vE hdrE ctE recE haux hh hctx hp ht hv hhdr hct hrec hInv).conseq
          (fun _ h => h)
          (fun _ _ _ hy => ⟨hy.1, fun v' idx mOut hEq =>
            let ⟨hidx, hm, hvp⟩ := hy.2 v' idx mOut hEq
            ⟨hidx, hm, hvp.mono le_rfl (Nat.le_succ j) (Nat.le_of_eq hSkEq)⟩⟩)
          (prngBfsRecvOpCap_le_489n hw64)
      commit_ok := by
        intro Γ' hE _ _ _ newE P _ hh _ _ _ hnew
        exact (prngCommitGen_sessOK idOf B0 hh hnew).conseq
          (fun _ h => h) (fun _ _ _ hy => ⟨hy.2, hy.1⟩) le_rfl }

/-- Concrete `RecvOpSOK` on `prngPureAuxBundle` with `B_eqE` capped at `45000000` (`ℓ < 10 ^ 6`). -/
theorem prngRecvOpSOK_step (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64))
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    RecvOpSOK (w := w) (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) (enc := aEnc ℓ Pt)
      (A := prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
        (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
      M (2 * q + 6) B0
      (fun aux => aux = (idOf .A, idOf .B))
      (prngRecOK ℓ (2 * q + 6)) (prngHdrCtOK ℓ n) (prngOutMsgOK ℓ n)
      (fun _ _ aux => aux = (idOf .A, idOf .B))
      (fun c1 c2 aux => prngEqEPre ℓ n (c1, c2) ∧ aux = (idOf .A, idOf .B))
      (fun m1 m2 aux => prngEqMPre ℓ n (m1, m2) ∧ aux = (idOf .A, idOf .B))
      3250000 45000000 (prngBeqMOpCap ℓ) := by
  intro B0 M
  have ⟨hB0, hB⟩ := fit_maxAccSkip_pair (w := w) (q := q) hw64 hq
  have hHeads := prngFitsBytesHeads_of_slotHeadroom hSlot
  have raw := prngRecvOpSOK_opCap (pos_of_ge64 hw64) hw64 hw192 hPt hfin idOf B0 B0 (2 * q + 6) B0 hB0 hB hHeads
  exact { raw with
    heqE := raw.heqE <~ (prngBeqEOpCap_le hℓ) }

end UnifiedHooksAndOps

/-! ## §4. Polymorphic `challEC_sessOK_fixed`, 6-Arm `implECDFShiftedPaperGen_sessOK`, &
`prngShifted_kitSessTriple` -/

section ShiftedEngineTriple


section ConcreteShiftedTriple

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sEnc" => aEnc ℓ Pt

omit [BitCodec Pt] [Inhabited Pt] in
private theorem recvOutPost_imp_prng {idOf : Party → IdentityKey} {j : ℕ} (hq : q < 2 ^ 40)
    {es0 : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (@prngEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))).denote}
    {res : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod (.opt (ckaRrTy (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
        (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
        (@prngEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))).denote}
    (h : RecvOutPost (I := prngTargetIface ℓ Pt)
      (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
      (γvT := .base .γ) (svT := .opt (.base .sig)) (ssvT := .base .ss) (rsvT := .base .rs)
      (hsT := prngHsTy)
      (2 * q + 6) j ((q + 1) * (maxForwardJumps + 1)) (2 * j)
      (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
      (fun _ => True) (prngRecOK ℓ (2 * q + 6)) (prngOutMsgOK ℓ n) es0 res) :
    (∀ rr, res.1 = some rr → PrngRrOK ℓ n rr) ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) ((q + 1) * (maxForwardJumps + 1)) (2 * (j + 1))
        (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
        (prngRecOK ℓ (2 * q + 6)) res.2.1 := by
  have ⟨hEp60, hMa60⟩ := maxAcc_lt_pow60 hq
  refine ⟨fun rr hrr => ?_, h.1.mono le_rfl (Nat.le_succ j) le_rfl (Nat.mul_le_mul_left 2 (Nat.le_succ j))
      (fun _ hv => hv)⟩
  rcases rr with ⟨⟩ | ⟨ep, i, mOut⟩
  · exact trivial
  · obtain ⟨hep, hi, hm⟩ := h.2.2.2.2.2 ep i mOut hrr
    exact ⟨lt_of_le_of_lt hep hEp60, lt_of_le_of_lt hi hMa60, fun m hmEq => (hm m hmEq).2⟩

omit [Inhabited Pt] in
/-- Unified 6-arm `SessOK` for `(redPRNGAuthDFShiftedPaperGenProg …).handle` at step `j < q`,
bounded uniformly by `prngShiftedStepWork ℓ n q`. -/
theorem prngShifted_handle_core_sessOK {Δcka qep_c l tStar j : ℕ} {authH : Bool}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40) (hΔ : Δcka ≤ 2) (hqep : qep_c ≤ q + 4)
    (hl : l ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6) (hj : j < q)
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
      redPRNGAuthDFShiftedPaperGenProg (q + 1) B0 Δcka (qep_c + 1) maxForwardJumps l tStar authH
    SessOK (I := sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64))
      w (sEnc)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W
      (fun (ρ : Env [mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) prngEsTy,
          fig8SrcQDFT ℓ Pt, .prod IdKey IdKey]) =>
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B0 (2 * j)
          (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)) (envHd ρ).1 ∧
        envHd (envTl ρ) = qVal ∧
        envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64)
        (compilePureAuxComp M R.handle))
      (fun _ (y : ((fig8SrcRDFT ℓ Pt).prod
          (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) prngEsTy)).denote) =>
        PrngRawOutOK ℓ n q Pt y.1 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) B0 (2 * (j + 1))
          (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
          (prngRecOK ℓ (2 * q + 6)) y.2.1)
      (prngShiftedStepWork ℓ n q) := by
  have hEpFit : Fits w (2 * q + 6) := fits_of_lt64 hw64 (by omega)
  have hEp2Fit : Fits w (2 * q + 6 + 2) := fits_of_lt64 hw64 (by omega)
  have hEpDFit : Fits w (2 * q + 6 + (2 + Δcka)) := fits_of_lt64 hw64 (by omega)
  have hQep1Fit : Fits w ((qep_c + 1) + 1) := fits_of_lt64 hw64 (by omega)
  have htStarFit : Fits w tStar := fits_of_lt64 hw64 (by omega)
  have hQepCap : qep_c + 1 ≤ 2 * q + 6 := by omega
  have hlCap : l - 1 ≤ 2 * q + 6 := by omega
  have hjLe4 : j ≤ 2 * q + 4 := by omega
  have hjLt60 : j < 2 ^ 60 := by omega
  intro B0 M R
  let moH : Mode := ⟨authH, some (l - 1), tStar⟩
  let mo : Mode := ⟨true, some (l - 1), tStar⟩
  let cfg := modeCfgEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) mo
  let π := mo.policy
  let hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (prngSrcIface ℓ Pt)
      (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) prngHsTy :=
    hooksPRNGC B0 moH
  have htHF : Fits w moH.tH := by
    dsimp only [moH, Mode.tH, healEpoch]
    exact fits_of_lt64 hw64 (by omega)
  have hwf := prngEngineWordFit (w := w) (q := q) (Δ := 2 + Δcka) (qep_c := qep_c)
    (l := l) (tStar := tStar) (idxCap := j) (usedCap := 2 * j + 2)
    hw64 hq (by omega) hqep hl htStar (by omega) (by omega)
  have hwf1 := prngEngineWordFit (w := w) (q := q) (Δ := 2 + Δcka) (qep_c := qep_c)
    (l := l) (tStar := tStar) (idxCap := j) (usedCap := 2 * j + 1)
    hw64 hq (by omega) hqep hl htStar (by omega) (by omega)
  have ⟨hB0, hB⟩ := fit_maxAccSkip_pair (w := w) (q := q) hw64 hq
  have hSendHk := prngSendHooksSOK_step (n := n) (j := j)
    (CtxOK := GsOK M.fSort (2 * q + 6) j B0 (2 * j + 1)
      (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)))
    hw64 hw192 hq hj hSlot hPt hfin idOf B0 moH hB0 hB htStarFit htHF
  have hRecvHk := prngRecvHooksSOK_step (n := n) (j := j) hw64 hw192 hq hj hSlot hPt hfin idOf moH htStarFit
  have hRecvOps := prngRecvOpSOK_step (n := n) hw64 hw192 hℓ hq hSlot hPt hfin idOf
  have hPiTL : ∀ x, π.tL = some x → Fits w x := by
    intro x hx; cases Option.some.inj hx.symm; exact fits_mono hlCap hEpFit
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
          (compilePureAuxExpr M (cfg.injectFullE tE)))
        (fun _ _ => True) 0 := by
    intro Γ' tE P' _ htNo htFit
    exact modeCfgEC_injectFullE_sessOK idOf B0 mo htStarFit
      (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M tE htNo
        (fun ρ hp hρ => (htFit ρ hp hρ).1) (fun _ _ _ => trivial))
  have hChallOK : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
      (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      {P' : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ') → Prop},
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w (sEnc) ρ → exprFitsW w (sEnc) (compilePureAuxExpr M tE) ρ) →
      SessOK (I := sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
          (pos_of_ge64 hw64)) w (sEnc) Aop Wdop P'
        (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64)
          (compilePureAuxExpr M (cfg.challOKE tE)))
        (fun _ _ => True) 0 := by
    intro Γ' tE P' htNo htFit
    exact modeCfgEC_challOKE_sessOK idOf B0 mo htStarFit
      (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M tE htNo htFit (fun _ _ _ => trivial))
  have hChallMsg : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
      (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      (bE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
      (m0E m1E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (.base .msg)),
      ExprOps (fun _ => False) tE →
      ExprOps (fun _ => False) bE →
      ExprOps (fun _ => False) m0E →
      ExprOps (fun _ => False) m1E →
      ExprOps (fun _ => False) (cfg.challMsgE tE bE m0E m1E) ∧
      (∀ ρ, exprFitsW w (sEnc) (compilePureAuxExpr M bE) ρ → exprFitsW w (sEnc) (compilePureAuxExpr M m0E) ρ →
        exprFitsW w (sEnc) (compilePureAuxExpr M m1E) ρ →
        exprFitsW w (sEnc) (compilePureAuxExpr M (cfg.challMsgE tE bE m0E m1E)) ρ) ∧
      (∀ ρ, prngSendMsgOK ℓ ((compilePureAuxExpr M m0E).eval ρ) →
        prngSendMsgOK ℓ ((compilePureAuxExpr M m1E).eval ρ) →
        prngSendMsgOK ℓ ((compilePureAuxExpr M (cfg.challMsgE tE bE m0E m1E)).eval ρ)) := by
    intro Γ' tE bE m0E m1E _ hbNo hm0No hm1No
    refine ⟨⟨hbNo, hm1No, hm0No⟩, fun ρ hb hm0 hm1 => ?_, fun ρ hm0 hm1 => ?_⟩
    · dsimp only [cfg, modeCfgEC, compilePureAuxExpr, exprFitsW]
      refine ⟨hb, ?_⟩
      cases (compilePureAuxExpr M bE).eval ρ <;> assumption
    · dsimp only [cfg, modeCfgEC, compilePureAuxExpr, Expr.eval]
      cases (compilePureAuxExpr M bE).eval ρ <;> assumption
  have hReveal : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
      (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' prngHsTy)
      (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' (cGsTy prngVpTy))
      (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .bool)
      (vpE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' prngVpTy)
      {P' : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ') → Prop},
      (ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧
        ExprOps (fun _ => False) pE ∧ ExprOps (fun _ => False) vpE) →
      (∀ ρ, P' ρ → EnvFitsW w (sEnc) ρ → (ρ.get (auxVar M.fSort (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B)) ∧
        True ∧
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
          (compilePureAuxComp M (hk.reveal hE ctxE pE vpE)))
        (fun _ y => True ∧ ∀ ps, y.1 = some ps → PrngPsOK ℓ q ps) 0 := by
    intro Γ' hE ctxE pE vpE P' hNo hPre
    let P'' : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ') → Prop :=
      fun ρ => P' ρ ∧ EnvFitsW w (sEnc) ρ
    have hCall := prngRevealC_sessOK (hw0 := pos_of_ge64 hw64) (A := Aop) (Wd := Wdop) (P := P'')
      idOf B0 (ctxE := ctxE) (pE := pE)
      (Qh := fun _ _ => True)
      (Qvp := fun _ vp => PrngVpInv j j (j * maxForwardJumps) vp)
      (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M hE hNo.1 (P := P'')
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.1) (fun _ _ _ => trivial))
      (pureAux_of_noOps (I := prngTargetIface ℓ Pt) (enc := sEnc) M vpE hNo.2.2.2 (P := P'')
        (Q := fun _ vp => PrngVpInv j j (j * maxForwardJumps) vp)
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2)
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.1))
    refine sessOK_conseq_env hCall (fun _ _ _ _ ⟨hps, _⟩ => ⟨trivial, fun ps hEq => ?_⟩) le_rfl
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
  have hMain := implECDFShiftedPaperGen_sessOK (I := prngTargetIface ℓ Pt)
    (hw0 := pos_of_ge64 hw64) (enc := sEnc) (A := Aop) (Wd := Wdop)
    M (!authH) hk (q + 1) l (2 + Δcka) (qep_c + 1) maxForwardJumps tStar cfg π
    (RrOK := PrngRrOK ℓ n) (PsOK := PrngPsOK ℓ q)
    hwf hwf1 hwf.fit2 hwf.fitL1 hEpFit hEp2Fit hEpDFit hQep1Fit htStarFit
    (fit_maxAccSkip_succ hw64 hq) le_rfl hPiTL hQepCap hlCap (idx_succ_le_maxAcc hj)
    (fun _ _ _ m ct _ _ hm hct => ⟨hm, hct⟩) hSendHk hRecvHk hRecvOps hInjFull hChallOK hChallMsg hReveal
    (fun es0 res hpost =>
      let h := recvOutPost_imp_prng (es0 := es0) (res := res) hq hpost
      ⟨h.1, h.2, trivial⟩)
    (prngShiftedStepWork_send_le ℓ n q) (prngShiftedStepWork_chall_le ℓ n q) (prngShiftedStepWork_dl_le ℓ n hj)
    (prngShiftedStepWork_ij_le ℓ n hj) (prngShiftedStepWork_cr_le ℓ n q) (prngShiftedStepWork_df_le ℓ n hj)
  dsimp only [R, redPRNGAuthDFShiftedPaperGenProg]
  refine hMain.conseq (fun ρ hp => ⟨hp.2.2, hp.1, trivial, ?_⟩) (fun _ y _ hy => ⟨?_, hy.2.1⟩) le_rfl
  · rw [hp.2.1]
    rcases qVal with (((((_ | _) | _) | _) | _) | _) <;> exact hqPayload
  · rcases y with ⟨(((((_ | _) | _) | _) | _) | _), _⟩ <;> exact hy.1

omit [Inhabited Pt] in
-- Needed because compilePureAuxComp M R.init unfolds prngPureAuxBundle.opMacro AST (> 8000 depth).
set_option maxRecDepth 100000 in
/-- **`KitSessTriple` for `compilePureAuxRed … (redPRNGAuthDFShiftedPaperGenProg …)`**, parametric
in `(xDI, xDS, xDF)` with explicit closed-form hypotheses `prngShiftedInitWork ≤ xDI`,
`prngShiftedStepWork ℓ n q ≤ xDS`, `0 ≤ xDF`. Simultaneously closes BOTH `B_prng2`
(`redPRNGAuthDFShiftedDir2PaperProg`: `authH = false, Δcka = 0, l = t - 1`) and `B_prng3`
(`redPRNGAuthDFShiftedPaperProg`: `authH = true, Δcka = 1, l = t - 2`) with **zero `RAMWidthOK`
dependence** (only `hSlot`). -/
theorem prngShifted_kitSessTriple {Δcka qep_c l tStar xDI xDS xDF : ℕ} {authH : Bool}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40) (hΔ : Δcka ≤ 2) (hqep : qep_c ≤ q + 4)
    (hl : l ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ge64 hw64))
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) (hxDI : prngShiftedInitWork ≤ xDI) (hxDS : prngShiftedStepWork ℓ n q ≤ xDS)
    (hxDF : 0 ≤ xDF) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let M := prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let R := redPRNGAuthDFShiftedPaperGenProg (q + 1) B0 Δcka (qep_c + 1) maxForwardJumps l tStar authH
    KitSessTriple hw64 hw192 hfin
      (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
      (PrngShiftedReach ℓ q Pt idOf)
      (outerDFQinOf Pt ℓ w n)
      (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
      q xDI xDS xDF := by
  intro B0 M R
  have ⟨hB0, hB⟩ := fit_maxAccSkip_pair (w := w) (q := q) hw64 hq
  have hHeads := prngFitsBytesHeads_of_slotHeadroom hSlot
  have hops := prngOpCerts_opCap (n := n) (pos_of_ge64 hw64) hw64 hw192 hPt hfin idOf B0 B0 hB0 hB hHeads
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  let cb := prngChalBnd_of_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (capChal := ckaPrngAnsCap) (pos_of_ge64 hw64) hw64 hw192
    (sessOpAnsCap ℓ) hfin hPt768
  have hcb : ∀ g x, (sessDynKit hw64 hw192 RAMMacros.none hfin
      (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W.q
      (.inr (.inr g)) x ≤ 4200000 := fun g x => (cb.ok g x).trans (by
        dsimp only [cb, prngChalBnd_of_opCap, ckaPrngAnsCap]; omega)
  let moH : Mode := ⟨authH, some (l - 1), tStar⟩
  have htStarF : Fits w moH.tStar := by
    dsimp only [moH]
    exact fits_of_lt64 hw64 (by omega)
  have htHF : Fits w moH.tH := by
    dsimp only [moH, Mode.tH, healEpoch]
    exact fits_of_lt64 hw64 (by omega)
  refine
    { reachVal := fun k st hk hR => prngShiftedReach_valFitsW hw64 hℓ hq hPt idOf k st hk hR, init := ?_,
      handle := ?_
      fin := ?_ }
  · -- `init`: `560000 + 28400006 = 28960006 ≤ 30000000 ≤ xDI`
    have hInitEs := initPRNGEStateC_sessOK (hw0 := pos_of_ge64 hw64) hw64 idOf B0 moH htStarF htHF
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
      hops.lamI hops.ckaInitA hops.ckaInitB hops.prngUp hops.fsInitSender hops.fsInitReceiver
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
        (fun _ y => GsOK (fSortCKA ℓ Pt) 0 0 B0 0
          (PrngVpShape (fun ss => ss.2 ≤ 0) (fun _ rs => rs.2.1 < 2 ^ 60 ∧ rs.2.2 = []) 0)
          (prngRecOK ℓ (2 * q + 6)) y.2.1)
        28400006 := by
      dsimp only [R, redPRNGAuthDFShiftedPaperGenProg, compilePureAuxComp]
      refine (liftReC_bind_ok (Bk := 0) hInitEs ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by norm_num)
      rw [liftReC_ret_eq]
      exact (liftReE_pair (liftReE_unit _) (liftReE_var _ .zero)).conseq (fun _ h => h)
        (fun ρ y hp hy => by
          rcases ρ with _ | ⟨es, _⟩
          have hesEq : y.2 = es := hy.2
          exact hesEq ▸ hp.2)
        (Nat.zero_le 0)
    have hFullInit := ckaDFCompilePureAuxRed_init_sessOK C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) idOf M.opMacro M.sampMacro M.queryMacro R
      (Pin := fun _ => True)
      (Qout := fun y => PrngShiftedReach ℓ q Pt idOf q y.2)
      (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        hw64 hw192 RAMMacros.none idOf hfin _)
      hCoreInit
      (fun es hes => by
        refine ⟨le_rfl, rfl, ?_⟩
        dsimp only
        rw [Nat.sub_self]
        exact hes.mono (Nat.zero_le _) le_rfl le_rfl le_rfl (fun _ => prngVpInv_of_initShape))
    exact hFullInit <~
      ((by dsimp only [prngShiftedInitWork]; omega : 560000 + 28400006 ≤ prngShiftedInitWork).trans hxDI)
  · -- `handle` at remaining fuel `k < q` (`j = q - (k + 1) < q`, `q - k = j + 1`)
    intro k hk qt hqt
    let j := q - (k + 1)
    have hj : j < q := by omega
    have hj1 : q - k = j + 1 := by omega
    have hCoreH := prngShifted_handle_core_sessOK (Δcka := Δcka) (qep_c := qep_c)
      (l := l) (tStar := tStar) (j := j) (authH := authH)
      hw64 hw192 hℓ hq hΔ hqep hl htStar hj hSlot hPt hfin idOf
      (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc qt))
      (outerDFQinOf_imp_prngQueryPayloadOK qt hqt)
    have hFullH := ckaDFCompilePureAuxRed_handle_sessOK C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) idOf M.opMacro M.sampMacro M.queryMacro R
      (Pst := fun es =>
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B0 (2 * j)
          (PrngVpInv j j (j * maxForwardJumps)) (prngRecOK ℓ (2 * q + 6)) es.1)
      (q := (fig8SmCodecDF ℓ Pt).qenc qt)
      (Qc := fun _ y =>
        PrngRawOutOK ℓ n q Pt y.1 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) B0 (2 * (j + 1))
          (PrngVpInv (j + 1) (j + 1) ((j + 1) * maxForwardJumps))
          (prngRecOK ℓ (2 * q + 6)) y.2.1)
      (Qout := fun v => PrngShiftedReach ℓ q Pt idOf k v.2 ∧
        (Fig8DFRMatch qt v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1))
      hCoreH
      (fun _ r es' _ ⟨hOut, hGs'⟩ =>
        ⟨⟨Nat.le_of_lt hk, rfl, by dsimp only; rw [hj1]; exact hGs'⟩,
          prngRawOutOK_imp_match_and_outBound hq hPt qt r hOut⟩)
    exact hFullH.conseq (fun ρ ⟨⟨_, haux, hGs⟩, hqenc⟩ => ⟨hGs, haux, hqenc⟩) (fun _ _ _ h => h) hxDS
  · -- `fin`: `0 ≤ xDF`
    intro k _
    have hCoreFin := redPRNGShifted_finish_sessOK (hw0 := pos_of_ge64 hw64)
      (A := prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
        (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
      idOf B0 (q + 1) B0 Δcka (qep_c + 1) maxForwardJumps l tStar authH
      (fits_of_lt64 hw64 (by norm_num))
      (fits_of_lt64 hw64 (by omega))
      (fits_of_lt64 hw64 (by omega))
      ⟨fits_of_lt64 hw64 (by omega), fits_of_lt64 hw64 (by omega)⟩
    have hFullFin := ckaDFCompilePureAuxRed_finish_sessOK C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) idOf M.opMacro M.sampMacro M.queryMacro R
      (Pst := fun _ => True) (Qout := fun _ => True)
      (hCoreFin.conseq (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl)
    exact hFullFin.conseq (fun _ hR => ⟨trivial, hR.2.1⟩) (fun _ _ _ h => h) hxDF

end ConcreteShiftedTriple

end ShiftedEngineTriple

/-! ## §5. Parametric & Ruled `DFPkgPrng` & `SessAdvUnliftSimHoles` (`#55`) -/

section Leaf55Exports

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q : ℕ}

private theorem ptLen_le_512_of_eq {Pt : Type} [BitCodec Pt]
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
  obtain ⟨k, hk, h⟩ := hPtF
  exact fun p => (h p).le.trans hk

/-- **Parametric `DFPkgPrng` for clamped `B_prng2`** (`(some (t - 2), t)`, `t ∈ Ico 2 (qep + 3)`,
`#55`) at arbitrary `(xDI, xDS, xDF)` satisfying the closed bounds. -/
noncomputable def dfPkg_B_prng2_at {xDI xDS xDF : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (hxDI : prngShiftedInitWork ≤ xDI)
    (hxDS : prngShiftedStepWork ℓ n q ≤ xDS) (hxDF : 0 ≤ xDF) :
    DFPkgPrng ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng
        (some (t - 2)) t) := by
  have hw0 := pos_of_ramWordWindow hWin
  have hfin : GsuppFiniteAll (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) :=
    prng_gsuppFiniteAll_opCap (capChal := ckaPrngAnsCap) (capMax := outerPrimCap ℓ) hLaw
      (sessOpAnsCap_le_primCap ℓ) (by dsimp only [ckaPrngAnsCap, outerPrimCap]; omega)
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
  have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have h512 := ptLen_le_512_of_eq hPtF
  exact dfSimPkg_B_prng2_of_kitTriple C K idA idB Dh encPt encT decT lam hWin hℓ
    (outerDF_qMaxFit hWin hℓ hW) hfin (prngSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap) t ht
    (fun qep_c hqep _ hlt =>
      ⟨PrngShiftedReach ℓ q Pt (idsOf idA idB),
        prngShifted_kitSessTriple (Δcka := 0) (qep_c := qep_c) (l := t - 1) (tStar := t)
          (authH := false) hWin.1 hWin.2 hℓ (by omega) (by decide) hqep (by omega) (by omega)
          hSlot h512 hfin (idsOf idA idB) hxDI hxDS hxDF⟩)

/-- **Parametric `DFPkgPrng` for clamped `B_prng3`** (`(some (t - 3), t)`, `t ∈ Ico 3 (qep + 3)`,
`#55`) at arbitrary `(xDI, xDS, xDF)` satisfying the closed bounds. -/
noncomputable def dfPkg_B_prng3_at {xDI xDS xDF : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (hxDI : prngShiftedInitWork ≤ xDI)
    (hxDS : prngShiftedStepWork ℓ n q ≤ xDS) (hxDF : 0 ≤ xDF) :
    DFPkgPrng ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng
        (some (t - 3)) t) := by
  have hw0 := pos_of_ramWordWindow hWin
  have hfin : GsuppFiniteAll (sessReI ℓ w Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) :=
    prng_gsuppFiniteAll_opCap (capChal := ckaPrngAnsCap) (capMax := outerPrimCap ℓ) hLaw
      (sessOpAnsCap_le_primCap ℓ) (by dsimp only [ckaPrngAnsCap, outerPrimCap]; omega)
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
  have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have h512 := ptLen_le_512_of_eq hPtF
  exact dfSimPkg_B_prng3_of_kitTriple C K idA idB Dh encPt encT decT lam hWin hℓ
    (outerDF_qMaxFit hWin hℓ hW) hfin (prngSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap) t ht
    (fun qep_c hqep _ hlt =>
      ⟨PrngShiftedReach ℓ q Pt (idsOf idA idB),
        prngShifted_kitSessTriple (Δcka := 1) (qep_c := qep_c) (l := t - 2) (tStar := t)
          (authH := true) hWin.1 hWin.2 hℓ (by omega) (by decide) hqep (by omega) (by omega)
          hSlot h512 hfin (idsOf idA idB) hxDI hxDS hxDF⟩)

/-- **`DFPkgPrng` for clamped `B_prng2`** at `(outerDFXI ℓ q, outerDFXS ℓ n q, outerDFXF)`. -/
noncomputable def dfPkg_B_prng2
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) : DFPkgPrng ℓ w n hWin C K Dh encPt encT decT lam q
      (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng
        (some (t - 2)) t) :=
  dfPkg_B_prng2_at hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t ht
    (prngShiftedInitWork_le_outerDFXI ℓ q) (prngShiftedStepWork_le_outerDFXS ℓ n q) (Nat.zero_le outerDFXF)

/-- **`DFPkgPrng` for clamped `B_prng3`** at `(outerDFXI ℓ q, outerDFXS ℓ n q, outerDFXF)`. -/
noncomputable def dfPkg_B_prng3
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) : DFPkgPrng ℓ w n hWin C K Dh encPt encT decT lam q
      (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng
        (some (t - 3)) t) :=
  dfPkg_B_prng3_at hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t ht
    (prngShiftedInitWork_le_outerDFXI ℓ q) (prngShiftedStepWork_le_outerDFXS ℓ n q) (Nat.zero_le outerDFXF)

end Leaf55Exports

end Computational.Proofs.WordRAM.Session.OuterDFPrngPkg
