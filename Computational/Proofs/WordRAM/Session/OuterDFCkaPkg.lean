/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFCkaShiftedSOK  -- proof-setup: allow-public-import redCKAAuthDFShiftedPaperGenProg and ckaDFToFig8Adapters appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap  -- proof-setup: allow-public-import ckaChalAnsA_opCap and ckaSessQueryCode_opCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK  -- proof-setup: allow-public-import EngineWordFit appears in exported witness signatures
public import Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK  -- proof-setup: allow-public-import RecvHooksSOK/RecvOpSOK infrastructure used in shifted CKA package
public import Computational.Proofs.WordRAM.Session.ChallSimDFInst  -- proof-setup: allow-public-import OuterDFBudgetOK / outerDFParams / SessAdvUnliftSimHoles appear in exported signatures
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK
import Computational.Proofs.WordRAM.Session.AutoSessOuterdfShiftedEngine
import Computational.Proofs.WordRAM.Session.OuterDFSimHCost

/-!
# Leaf `#54` (`SESS-ODF-4`): Shifted `B_cka` (`B_cka2` & `B_cka3`) `DFPkgCka` & `SessAdvUnliftSimHoles` (`OuterDFCkaPkg`)

**Not trusted.** Closes **leaf `#54` (`SESS-ODF-4`)** — both shifted CKA `DeliverForge` reductions
`(v1SessionRedsHaltedClamped …).B_cka (some (t - 2)) t` (`t ∈ Ico 2 (qep + 3)`) and
`(v1SessionRedsHaltedClamped …).B_cka (some (t - 3)) t` (`t ∈ Ico 3 (qep + 3)`) — with zero
residual hypotheses, zero `sorry`, and standard `[propext, Classical.choice, Quot.sound]` axioms:

1. **§1. Caps, `EngineWordFit` (`epCap = 2 * q + 6`), & `outerDFQinOf` payload extraction:**
   `sendMsgCap ℓ`, `serCap ℓ n`, `shiftedBfsRecvOpCap_serCap_le` (`≤ 489 * n + …`),
   `shiftedEngineWordFit`, and `outerDFQinOf_imp_shiftedQueryPayloadOK`.
2. **§2. 3-stage `ShiftedVp` party invariant, `ShiftedReach`, & `ValFitsW`:**
   tracks `tc ≤ tcCap`, `ss.2 ≤ sends`, `vrTbl k = none` above `tc`, `< 2 ^ 60` message/skipped
   indices, and `vrSkippedSum vrTbl (tc + 1) ≤ skSteps * maxForwardJumps`, discharging
   `KitSessTriple.reachVal` via `gs_valFitsW`.
3. **§3. Zero-residual `ShiftedCkaOpCerts`, `SendHooksSOK`, `RecvHooksSOK`, & `RecvOpSOK`:**
   instantiates `shiftedCkaOpCerts_opCap` (including `fsReceive`) concretely on
   `ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap` and `ckaSessQueryCode_opCap`.
4. **§4. Unified 6-arm `implECDFShiftedPaperGen` `SessOK` & `KitSessTriple`:**
   proves `ckaShifted_kitSessTriple` for `redCKAAuthDFShiftedPaperGenProg` (simultaneously covering
   `redCKAAuthDFShiftedDir2PaperProg` at `Δcka = 0, tStarH = 0, l = t - 1` and
   `redCKAAuthDFShiftedPaperProg` at `Δcka = 1, tStarH = t, l = t - 2`) within
   `(outerDFXI ℓ q, outerDFXS ℓ n q, outerDFXF)`.
5. **§5. Clamped `DFPkgCka` & `SessAdvUnliftSimHoles`:**
   `dfPkg_B_cka2`, `dfPkg_B_cka3`, `outerDFSimHoles_B_cka2`, and `outerDFSimHoles_B_cka3`.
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
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (boolEq healedByE isSomeE leN maxN maxOptE orE otherE pGet pSet posEpoch
  posIdx posSender sendsInE)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy cCompContainsE cCompInsertE cCompSetE
  cEpMgmtE cGsB cGsChall cGsComp cGsCorrs cGsEpoch cGsIdx cGsLeaks cGsMaxAcc cGsMk cGsSt cGsTL
  cGsTrans cGsTy cGsWin cRecPos cRecTy cRecordE cSafeChE challEC corrECShiftedPaper deliverEC
  deliverForgeEC deliverForgeECB1 deliverForgeECGen esAbort esG esH esMk esSetAbort esTy
  implECDFShiftedPaperGen implECShiftedPaperGen injectEC injectECB1 injectECGen leakDoomE
  modeCfgEC transmitEC vpId vpMk vpRoot vpSetVS vpTcur vpTcurNat vpTblTy vpVR vpVS vpΓ)
open CryptoGames.SM.Construction (Header Mode ckaShiftedEsTy ckaShiftedHsTy ckaVpTy hooksCKAShiftedC
  initCKAShiftedEStateC redCKAAuthDFShiftedDir2PaperProg redCKAAuthDFShiftedPaperGenProg
  redCKAAuthDFShiftedPaperProg)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif CKATag Comp CostedReduction Env Expr IdKey Iface Ops PlainT
  Sig Ty UniformSamplerTag Var atomicFig8Ops atomicPureOps atomicSessionOps atomicSig ckaStT
  ckaTargetIface fig8CtT fig8CtV fig8SmCodecDF fsRecvStT fsSendStT lctT lctV lpubT lpubV smRrT)

namespace Computational.Proofs.WordRAM.Session.OuterDFCkaPkg

open Computational.Proofs.WordRAM.Session.AutoSessOuterdfShiftedEngine (ShiftedPolyQOK
  ShiftedPolyROK implECDFShiftedPaperGen_sessOK)

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.Fig8Atomic (lctOfV_lctV lpubOfV_lpubV)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaOpMacro
  ckaPureAuxBundle fig8CkaOpsShallow fig8SrcQDFT fig8SrcRDFT fSortCKA)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_party_len encode_prod_len
  encode_sum_inl_len encode_sum_inr_len)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc bytes_encode_length)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.ChallSimDFInst (outerDFBudgetOK_ruled)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFQueryFit sessQueryMaxF8
  sessQueryMaxSlot sessQueryMaxSlot_fits_headroom48 sessSendMaxF8 sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal adaptRDFVal
  ckaDFCompilePureAuxRed_handle_sessOK ckaDFCompilePureAuxRed_init_sessOK encode_lctOfV_len_eq
  encode_lpubOfV_len_eq fig8AdaptRDF_match_and_outBound fig8DFROutBound_arm0_of_ctLen
  fig8DFROutBound_arm1_accepted_none fig8DFROutBound_arm1_accepted_some
  fig8DFROutBound_arm1_rejected fig8DFROutBound_arm2_of_skippedSum fig8SplitIn_sessOK_sessDynKit
  idKey_valFitsW sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK (bv256_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaSrcSig ckaTagTightXQ
  dfSimPkg_B_cka2_of_kitTriple dfSimPkg_B_cka3_of_kitTriple)
open Computational.Proofs.WordRAM.Session.OuterDFCkaShiftedSOK (ShiftedCkaOpCerts ckaShiftedCommitC_sessOK
  ckaShiftedFsRecvC_sessOK ckaShiftedFsSendC_sessOK ckaShiftedRevealC_sessOK ckaShiftedSrcIface
  ckaShiftedStartRecvC_sessOK ckaShiftedStartSendC_sessOK compileCkaDF_shifted_finish_sessOK
  gsOK_of_initCkaShiftedEsPost initCKAShiftedEStateC_sessOK initCkaShiftedEsPost
   psSameShapeAsVp
  redCKAAuthDFShiftedPaperGenProg_init_sessOK shiftedStartRecvAnsPost shiftedStartSendAnsPost
  vpSameShape)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK
  exprFitsW_cEpMgmtE exprFitsW_cRecordE exprFitsW_healedByE exprFitsW_isSomeE exprFitsW_leakDoomE
  exprFitsW_orE exprFitsW_pGet exprOps_false_cEpMgmtE exprOps_false_cRecordE
  exprOps_false_leakDoomE gs_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK (RecvHooksSOK RecvOpSOK RecvOutPost
  deliverEC_sessOK deliverForgeECB1_sessOK deliverForgeEC_sessOK injectECB1_sessOK injectEC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (modeCfgEC_challOKE_sessOK
  modeCfgEC_injectFullE_sessOK SendHooksSOK
  corrECShiftedPaper_sessOK gsOK_cEpMgmtE gsOK_cRecordE transmitEC_sessOK vSendC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_bool liftReE_ite liftReE_not)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead aEnc_plain_len
  defaultEExpr_ok eqEExpr_ok eqMExpr_ok optBytesLen valFitsW_bytes)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (ckaSessQueryCode_opCap_chal_le
  primQueryBnd_cka_opCap sessOpByteCap sessOpByteCap_eq shiftedBfsRecvOpCap shiftedBfsSendOpCap
  shiftedCkaOpCerts_opCap shiftedFsRecvPost shiftedFsRecvPre shiftedFsSendPost shiftedFsSendPre
  shiftedRsInitPost shiftedSsInitPost)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_bind pureAux_caseOptC
  pureAux_caseSumC pureAux_iteC pureAux_of_noOps pureAux_ret)
open Computational.Proofs.WordRAM.Session.OuterDFSimHCost (outerDFHCost_B_cka2 outerDFHCost_B_cka3)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (DFPkgCka OuterDFBudgetOK outerDFQinOf)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFParams outerDFTD outerDFTS
  outerDFXF outerDFXI outerDFXS outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  ckaSessQueryCode_opCap cka_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


/-! ## §1. Caps, `EngineWordFit` (`epCap = 2 * q + 6`), & `outerDFQinOf` Payload Extraction -/

section CapsAndGuards

/-- Header `(pqmsg, addrs?)` byte-length cap on `.tr`/`.ch` queries (`sessSendMaxF8 ℓ = 36 * ℓ + 2 ^ 20`). -/
@[expose] def sendMsgCap (ℓ : ℕ) : ℕ := 4 * ℓ + 120000

/-- Wire ciphertext `ser` byte-length cap on `.dl`/`.ij`/`.df` queries
(`sessQueryMaxF8 ℓ n = 2 * n + 36 * ℓ + 2 ^ 22`). -/
@[expose] def serCap (ℓ n : ℕ) : ℕ := (2 * n + 36 * ℓ + 2 ^ 22) / 9

/-- Closed per-step dynamic work ceiling covering all 6 arms of `implECDFShiftedPaperGen`. -/
@[expose] def shiftedStepWork (ℓ n q : ℕ) : ℕ := 489 * n + 120000 * ℓ + 200000000 * q + 159100000000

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

/-- `shiftedBfsRecvOpCap ℓ w (serCap ℓ n) ≤ 489 * n + 65000 * ℓ + 158100000000` for `64 ≤ w`. -/
theorem shiftedBfsRecvOpCap_serCap_le {ℓ w n : ℕ} (hw64 : 64 ≤ w) :
    shiftedBfsRecvOpCap ℓ w (serCap ℓ n) ≤ 489 * n + 65000 * ℓ + 158100000000 := by
  have hdiv : (serCap ℓ n + 8) / w ≤ (serCap ℓ n + 8) / 64 := Nat.div_le_div_left hw64 (by decide)
  have h9 : 9 * serCap ℓ n ≤ 2 * n + 36 * ℓ + 4194304 := by dsimp only [serCap]; omega
  dsimp only [shiftedBfsRecvOpCap]
  have hmax : max 873 873 = 873 := rfl
  rw [hmax]
  omega

/-- `shiftedBfsSendOpCap ℓ (sendMsgCap ℓ) (sendMsgCap ℓ) ≤ 120000 * ℓ + 330000000`. -/
theorem shiftedBfsSendOpCap_sendMsgCap_le (ℓ : ℕ) :
    shiftedBfsSendOpCap ℓ (sendMsgCap ℓ) (sendMsgCap ℓ) ≤ 120000 * ℓ + 330000000 := by
  dsimp only [shiftedBfsSendOpCap, sendMsgCap]
  omega

/-- `shiftedStepWork ℓ n q ≤ outerDFXS ℓ n q` (`111 * n` wire slack, `> 8.7×` `ℓ` slack,
`> 55×` constant slack, `> 21,900×` `q` slack). -/
theorem shiftedStepWork_le_outerDFXS (ℓ n q : ℕ) : shiftedStepWork ℓ n q ≤ outerDFXS ℓ n q := by
  dsimp only [shiftedStepWork, outerDFXS]
  omega

/-- `58860006 ≤ outerDFXI ℓ q` (`> 145×` slack even at `ℓ = 0, q = 0`). -/
theorem shiftedInitWork_le_outerDFXI (ℓ q : ℕ) : 58860006 ≤ outerDFXI ℓ q := by
  dsimp only [outerDFXI]
  omega

theorem shiftedStepWork_send_le (ℓ n q : ℕ) :
    (70000000 + max 65000 (120000 * ℓ + 330000000)) ≤ shiftedStepWork ℓ n q := by
  have hmax : max 65000 (120000 * ℓ + 330000000) = 120000 * ℓ + 330000000 :=
    Nat.max_eq_right (Nat.le_trans (by norm_num) (Nat.le_add_left 330000000 (120000 * ℓ)))
  rw [hmax]
  dsimp only [shiftedStepWork]
  omega

theorem shiftedStepWork_chall_le (ℓ n q : ℕ) :
    (0 + (70000000 + max 65000 (120000 * ℓ + 330000000))) ≤ shiftedStepWork ℓ n q := by
  rw [Nat.zero_add]
  exact shiftedStepWork_send_le ℓ n q

theorem shiftedStepWork_dl_le {j q : ℕ} (ℓ n : ℕ) (hj : j < q) : ((2 * j) * (3250000 + 45000000) +
      (26000000 + (489 * n + 65000 * ℓ + 158100000000)) +
      1600000 + (220 * ℓ + 3000000)) ≤ shiftedStepWork ℓ n q := by
  dsimp only [shiftedStepWork]
  omega

theorem shiftedStepWork_ij_le {j q : ℕ} (ℓ n : ℕ) (hj : j < q) : ((2 * j) * (3250000 + 45000000) +
      (26000000 + (489 * n + 65000 * ℓ + 158100000000)) + max 1600000 0) ≤
      shiftedStepWork ℓ n q := by
  have hmax : max 1600000 0 = 1600000 := rfl
  rw [hmax]
  dsimp only [shiftedStepWork]
  omega

theorem shiftedStepWork_cr_le (ℓ n q : ℕ) : 800000 ≤ shiftedStepWork ℓ n q := by
  dsimp only [shiftedStepWork]
  omega

theorem shiftedStepWork_df_le {j q : ℕ} (ℓ n : ℕ) (hj : j < q) : (2 * ((2 * j) * (3250000 + 45000000)) + 3250000 +
      (26000000 + (489 * n + 65000 * ℓ + 158100000000)) + max 1600000 0) ≤
      shiftedStepWork ℓ n q := by
  have hmax : max 1600000 0 = 1600000 := rfl
  rw [hmax]
  dsimp only [shiftedStepWork]
  omega

/-- `EngineWordFit` at `epCap = 2 * q + 6` (covering `q = 0, qep_c = 4, t = 6` as well as all
`idxCap ≤ q + 1` and `usedCap ≤ 2 * q + 2` whenever `64 ≤ w` and `q < 2 ^ 40`). -/
theorem shiftedEngineWordFit {w q Δ qep_c l tStar idxCap usedCap : ℕ}
    (hw64 : 64 ≤ w) (hq : q < 2 ^ 40) (hΔ : Δ ≤ 4)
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

private theorem sessOK_conseq_env {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Wd : SiteD O I} {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ} (h : SessOK w enc A Wd (fun ρ => P ρ ∧ EnvFitsW w enc ρ) cm Q B)
    (hQ : ∀ ρ y, P ρ → EnvFitsW w enc ρ → Q ρ y → Q' ρ y) (hB : B ≤ B') : SessOK w enc A Wd P cm Q' B' :=
  { fits := fun ρ hp hρ => h.fits ρ ⟨hp, hρ⟩ hρ
    post := fun ρ hp hρ y hy => hQ ρ y hp hρ (h.post ρ ⟨hp, hρ⟩ hρ y hy)
    dyn := fun ρ hp hρ => (h.dyn ρ ⟨hp, hρ⟩ hρ).trans hB }

/-- Input message invariant on `.tr` and `.ch` queries. -/
@[expose] def ShiftedMsgOK (ℓ : ℕ) {Pt : Type}
    (m : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT).denote) : Prop :=
  m.1.2.1.length + optBytesLen m.1.2.2.2 ≤ sendMsgCap ℓ

/-- Input `(hdr, ct)` invariant on `.dl`, `.ij`, and `.df` queries. -/
@[expose] def ShiftedHdrCtOK (ℓ n : ℕ) {Pt : Type}
    (c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  c.1.1 < 2 ^ 60 ∧ c.2.1 < 2 ^ 60 ∧ c.2.2.1.1.length ≤ serCap ℓ n

private theorem lpubV_msgOK_of_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (pub : LibsignalMsgPublicPart) (m : Plain ℓ)
    (hlen : (BitCodec.encode pub).length ≤ sessSendMaxF8 ℓ) : ShiftedMsgOK ℓ (Pt := Pt) (lpubV pub, m) := by
  have heq : pub = ReductionDsl.lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV pub) :=
    (lpubOfV_lpubV (ℓ := ℓ) (Pt := Pt) pub).symm
  rw [heq] at hlen
  rcases pub with ⟨pn, pqmsg, salt, addrs?⟩
  change (BitCodec.encode (ReductionDsl.lpubOfV (ℓ := ℓ) (Pt := Pt)
    (pn, (pqmsg, (ReductionDsl.salt32V salt, addrs?))))).length ≤ sessSendMaxF8 ℓ at hlen
  rw [encode_lpubOfV_len_eq] at hlen
  dsimp only [ShiftedMsgOK, lpubV, optBytesLen, sendMsgCap, sessSendMaxF8] at hlen ⊢
  cases addrs? <;> dsimp only at hlen ⊢ <;> omega

private theorem fig8CtV_hdrCtOK_of_len {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    (c : CryptoGames.SM.Construction.Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (hnat : Ty.NatLeavesFit 60 (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtV c))
    (hlen : (BitCodec.encode c.2).length ≤ sessQueryMaxF8 ℓ n) : ShiftedHdrCtOK ℓ n (Pt := Pt) (fig8CtV c) := by
  rcases c with ⟨⟨ep, t?⟩, lc⟩
  have heq : lc = ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt) (lctV lc) := (lctOfV_lctV (ℓ := ℓ) (Pt := Pt) lc).symm
  rw [heq] at hlen
  rcases lc with ⟨i, ⟨⟨ct, tag⟩, salt⟩⟩
  change (BitCodec.encode (ReductionDsl.lctOfV (ℓ := ℓ) (Pt := Pt)
    (i, ((ct, tag), ReductionDsl.salt32V salt)))).length ≤ sessQueryMaxF8 ℓ n at hlen
  rw [encode_lctOfV_len_eq] at hlen
  dsimp only [Ty.NatLeavesFit, fig8CtV, lctV, ReductionDsl.wireSaltCtV] at hnat
  dsimp only [ShiftedHdrCtOK, fig8CtV, lctV, ReductionDsl.wireSaltCtV, serCap, sessQueryMaxF8] at hlen ⊢
  exact ⟨hnat.1.1, hnat.2.1, by omega⟩

/-- Per-arm payload guard on `(fig8SrcQDFT ℓ Pt).denote`. -/
@[expose] def ShiftedBaseQOK (ℓ n : ℕ) (Pt : Type) :
    (Ty.sum (Ty.sum (Ty.sum (Ty.sum (.prod .bool (.prod (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
              (.opt (.base .bv256))))
            (.prod .bool (.prod (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
              (.prod (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT) (.opt (.base .bv256))))))
          (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt))))
        (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt))))
      .bool).denote → Prop
  | .inl (.inl (.inl (.inl (_, m, _)))) => ShiftedMsgOK ℓ m
  | .inl (.inl (.inl (.inr (_, m0, m1, _)))) => ShiftedMsgOK ℓ m0 ∧ ShiftedMsgOK ℓ m1
  | .inl (.inl (.inr (_, c))) => ShiftedHdrCtOK ℓ n c
  | .inl (.inr (_, c)) => ShiftedHdrCtOK ℓ n c
  | .inr _ => True

/-- Full 6-arm payload guard on `fig8SrcQDFT ℓ Pt`. -/
@[expose] def ShiftedQueryPayloadOK (ℓ n : ℕ) (Pt : Type) :
    (fig8SrcQDFT ℓ Pt).denote → Prop
  | .inl qBase => ShiftedBaseQOK ℓ n Pt qBase
  | .inr (_, c1, c2) => ShiftedHdrCtOK ℓ n c1 ∧ ShiftedHdrCtOK ℓ n c2

private theorem encode_fst_le {α β : Type} [BitCodec α] [BitCodec β] (x : α × β) :
    (BitCodec.encode x.1).length ≤ (BitCodec.encode x).length := by
  rw [encode_prod_len]; omega

private theorem encode_snd_le {α β : Type} [BitCodec α] [BitCodec β] (x : α × β) :
    (BitCodec.encode x.2).length ≤ (BitCodec.encode x).length := by
  rw [encode_prod_len]; omega

/-- Extracts `ShiftedQueryPayloadOK` directly from `outerDFQinOf Pt ℓ w n qt`. -/
theorem outerDFQinOf_imp_shiftedQueryPayloadOK {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ℓ w n : ℕ} (qt : (Fig8DFG Pt ℓ).Domain) (h : outerDFQinOf Pt ℓ w n qt) :
    ShiftedQueryPayloadOK ℓ n Pt (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc qt)) := by
  obtain ⟨_, hfit, hnat60⟩ := h
  rcases qt with (((((⟨p, ⟨pub, m⟩, r⟩ | ⟨p, ⟨pub0, m0⟩, ⟨pub1, m1⟩, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) |
    p) | ⟨p, c1, c2⟩)
  · simp only [fig8DFQueryFit, encode_sum_inl_len, encode_prod_len, encode_party_len] at hfit
    exact lpubV_msgOK_of_len pub m (by omega)
  · simp only [fig8DFQueryFit, encode_sum_inl_len, encode_sum_inr_len, encode_prod_len, encode_party_len] at hfit
    exact ⟨lpubV_msgOK_of_len pub0 m0 (by omega), lpubV_msgOK_of_len pub1 m1 (by omega)⟩
  · simp only [fig8DFQueryFit, encode_sum_inl_len, encode_sum_inr_len] at hfit
    have hc : (BitCodec.encode c.2).length ≤ (BitCodec.encode (p, c)).length :=
      (encode_snd_le c).trans (encode_snd_le (p, c))
    dsimp only [natFieldsFit, fig8SmCodecDF, Ty.NatLeavesFit] at hnat60
    exact fig8CtV_hdrCtOK_of_len c hnat60.2 (by omega)
  · simp only [fig8DFQueryFit, encode_sum_inl_len, encode_sum_inr_len] at hfit
    have hc : (BitCodec.encode c.2).length ≤ (BitCodec.encode (p, c)).length :=
      (encode_snd_le c).trans (encode_snd_le (p, c))
    dsimp only [natFieldsFit, fig8SmCodecDF, Ty.NatLeavesFit] at hnat60
    exact fig8CtV_hdrCtOK_of_len c hnat60.2 (by omega)
  · trivial
  · simp only [fig8DFQueryFit, encode_sum_inr_len] at hfit
    have hc1 : (BitCodec.encode c1.2).length ≤ (BitCodec.encode (p, (c1, c2))).length :=
      (encode_snd_le c1).trans ((encode_fst_le (c1, c2)).trans (encode_snd_le (p, (c1, c2))))
    have hc2 : (BitCodec.encode c2.2).length ≤ (BitCodec.encode (p, (c1, c2))).length :=
      (encode_snd_le c2).trans ((encode_snd_le (c1, c2)).trans (encode_snd_le (p, (c1, c2))))
    dsimp only [natFieldsFit, fig8SmCodecDF, Ty.NatLeavesFit] at hnat60
    exact ⟨fig8CtV_hdrCtOK_of_len c1 hnat60.2.1 (by omega), fig8CtV_hdrCtOK_of_len c2 hnat60.2.2 (by omega)⟩

end CapsAndGuards

/-! ## §2. 3-Stage `ShiftedVp` Party Invariant, `ShiftedReach`, & `ValFitsW` -/

section ReachabilityAndValFits

variable {ℓ : ℕ} {Pt : Type}

/-- Skipped-key count at epoch `k` of a receiver table `vrTbl`. -/
@[expose] def vrSkippedAt
    (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) (k : ℕ) : ℕ :=
  match vrTbl k with
  | none => 0
  | some (_, (_, sk)) => sk.length

/-- Total skipped-key count across epochs `< N`. -/
@[expose] def vrSkippedSum
    (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) (N : ℕ) : ℕ :=
  ((List.range N).map (vrSkippedAt vrTbl)).sum

private theorem vrSkippedSum_succ (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) (N : ℕ) :
    vrSkippedSum vrTbl (N + 1) = vrSkippedSum vrTbl N + vrSkippedAt vrTbl N := by
  simp [vrSkippedSum, List.range_succ]

private theorem vrSkippedAt_le_sum
    (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) {k N : ℕ} (hk : k < N) :
    vrSkippedAt vrTbl k ≤ vrSkippedSum vrTbl N := by
  have haux : ∀ ks : List ℕ, k ∈ ks → vrSkippedAt vrTbl k ≤ (ks.map (vrSkippedAt vrTbl)).sum := by
    intro ks hmem
    induction ks with
    | nil => nomatch hmem
    | cons x tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact Nat.le_add_right _ _
        · exact (ih htl).trans (Nat.le_add_left _ _)
  exact haux (List.range N) (List.mem_range.mpr hk)

private theorem vrSkippedSum_update_le (vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)
    (N t0 extra : ℕ) (rs' : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote)
    (hgrow : rs'.2.2.length ≤ vrSkippedAt vrTbl t0 + extra) :
    vrSkippedSum (fun k => if k = t0 then some rs' else vrTbl k) N ≤
      vrSkippedSum vrTbl N + extra := by
  have haux : ∀ ks : List ℕ, ks.Nodup →
      (ks.map (vrSkippedAt (fun k => if k = t0 then some rs' else vrTbl k))).sum ≤
        (ks.map (vrSkippedAt vrTbl)).sum + (if t0 ∈ ks then extra else 0) := by
    intro ks hnd
    induction ks with
    | nil => simp
    | cons k tl ih =>
        rw [List.nodup_cons] at hnd
        have htl := ih hnd.2
        simp only [List.map_cons, List.sum_cons, List.mem_cons]
        by_cases hkt : k = t0
        · subst hkt
          have hnot : k ∉ tl := hnd.1
          simp only [↓reduceIte, hnot, true_or] at htl ⊢
          rcases rs' with ⟨rck, ri, sk⟩
          have hmap : List.map (vrSkippedAt fun k_1 => if k_1 = k then some (rck, ri, sk) else vrTbl k_1) tl =
              List.map (vrSkippedAt vrTbl) tl :=
            List.map_congr_left fun x hx => by
              have hxk : x ≠ k := fun h => hnot (h ▸ hx)
              simp [vrSkippedAt, hxk]
          rw [hmap]
          dsimp only [vrSkippedAt] at hgrow ⊢
          simp only [↓reduceIte]
          omega
        · have hneq : (t0 = k) = False := propext ⟨fun h => hkt h.symm, False.elim⟩
          simp only [vrSkippedAt, hkt, ↓reduceIte, hneq, false_or] at htl ⊢
          omega
  have h := haux (List.range N) List.nodup_range
  dsimp only [vrSkippedSum]
  split at h <;> omega

/-- 3-parameter virtual party invariant for both Send (`VpPre → VpMid → VpPost`) and Receive
(`VpPre → VpMid → VpPost`):
* `sends` bounds `ss.2` on active sender states;
* `tcCap` bounds `v.tc`;
* `skSteps` bounds `vrSkippedSum vrTbl (tc + 1) ≤ skSteps * maxForwardJumps`. -/
structure ShiftedVp (sends tcCap skSteps : ℕ)
    (v : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaVpTy).denote) : Prop where
  tc_le : v.2.2.2.2.2.2 ≤ tcCap
  vs_le : ∀ ss, v.2.2.1 = some ss → ss.2 ≤ sends
  vr_above : ∀ k > v.2.2.2.2.2.2, v.2.2.2.1 k = none
  vr_nat : ∀ k rs, v.2.2.2.1 k = some rs →
    rs.2.1 < 2 ^ 60 ∧ ∀ e ∈ rs.2.2, e.1 < 2 ^ 60
  vr_sum : vrSkippedSum v.2.2.2.1 (v.2.2.2.2.2.2 + 1) ≤ skSteps * maxForwardJumps

theorem ShiftedVp.mono {sends tcCap skSteps sends' tcCap' skSteps' : ℕ}
    {v : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaVpTy).denote}
    (hv : ShiftedVp sends tcCap skSteps v) (hs : sends ≤ sends') (ht : tcCap ≤ tcCap') (hsk : skSteps ≤ skSteps') :
    ShiftedVp sends' tcCap' skSteps' v where
  tc_le := hv.tc_le.trans ht
  vs_le ss hss := (hv.vs_le ss hss).trans hs
  vr_above := hv.vr_above
  vr_nat := hv.vr_nat
  vr_sum := hv.vr_sum.trans (Nat.mul_le_mul_right maxForwardJumps hsk)

theorem ShiftedVp.of_vpSameShape {sends tcCap skSteps : ℕ}
    {v v0 : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaVpTy).denote}
    (hv0 : ShiftedVp sends tcCap skSteps v0) (hsh : vpSameShape v v0) : ShiftedVp sends tcCap skSteps v := by
  obtain ⟨_, _, hvs, hvr, _, htc⟩ := hsh
  exact
    { tc_le := by rw [htc]; exact hv0.tc_le
      vs_le := fun ss h => by rw [hvs] at h; exact hv0.vs_le ss h
      vr_above := fun k hk => by rw [hvr]; rw [htc] at hk; exact hv0.vr_above k hk
      vr_nat := fun k rs h => by rw [hvr] at h; exact hv0.vr_nat k rs h
      vr_sum := by rw [hvr, htc]; exact hv0.vr_sum }

/-- Sent `(hdr, ct)` output invariant (`arm 0`). -/
@[expose] def ShiftedCtOK (ℓ : ℕ) {Pt : Type}
    (hc : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  hc.1.1 < 2 ^ 60 ∧ hc.2.1 < 2 ^ 60 ∧ hc.2.2.1.1.length ≤ sessOpByteCap ℓ

/-- In-transit record invariant (`cRecTy`). -/
@[expose] def ShiftedRecOK (ℓ : ℕ) {Pt : Type}
    (r : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) cRecTy).denote) : Prop :=
  ShiftedMsgOK ℓ r.2.1 ∧ ShiftedCtOK ℓ r.2.2

/-- Accepted decrypted message invariant (`arm 1`). -/
@[expose] def ShiftedOutMsgOK (ℓ n : ℕ) {Pt : Type}
    (m : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT).denote) : Prop :=
  m.1.2.1.length + optBytesLen m.1.2.2.2 ≤ serCap ℓ n + 8

/-- Receive result output invariant (`arm 1`). -/
@[expose] def ShiftedRrOK (ℓ n : ℕ) {Pt : Type} :
    (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote → Prop
  | .inl () => True
  | .inr (ep, (i, msg?)) =>
      ep < 2 ^ 60 ∧ i < 2 ^ 60 ∧ ∀ m, msg? = some m → ShiftedOutMsgOK ℓ n m

/-- Revealed party state output invariant (`arm 2`). -/
@[expose] def ShiftedPsOK (ℓ q : ℕ) {Pt : Type}
    (ps : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (CryptoGames.SM.Engine.vpTy (γvT := .base .γ) (svT := .base .sig) (ssvT := .base .ss)
        (vrT := .tbl (.opt (.base .rs))))).denote) : Prop :=
  ps.2.2.2.2.2.2 ≤ 2 * q + 4 ∧
  (∀ k > ps.2.2.2.2.2.2, ps.2.2.2.1 k = none) ∧
  (∀ ss, ps.2.2.1 = some ss → ss.2 < 2 ^ 60) ∧
  (∀ k ≤ ps.2.2.2.2.2.2, ∀ rck ri sk, ps.2.2.2.1 k = some (rck, (ri, sk)) → ri < 2 ^ 60 ∧ ∀ e ∈ sk, e.1 < 2 ^ 60) ∧
  vrSkippedSum ps.2.2.2.1 (ps.2.2.2.2.2.2 + 1) ≤ (q + 2) * 50000

/-- Full 6-arm raw output invariant on `(fig8SrcRDFT ℓ Pt).denote`. -/
@[expose] def ShiftedRawOutOK (ℓ n q : ℕ) (Pt : Type) :
    (fig8SrcRDFT ℓ Pt).denote → Prop
  | .inl (.inl (.inl (.inl (.inl ct?)))) => ∀ hc, ct? = some hc → ShiftedCtOK ℓ hc
  | .inl (.inl (.inl (.inl (.inr ct?)))) => ∀ hc, ct? = some hc → ShiftedCtOK ℓ hc
  | .inl (.inl (.inl (.inr rr?))) => ∀ rr, rr? = some rr → ShiftedRrOK ℓ n rr
  | .inl (.inl (.inr rr?)) => ∀ rr, rr? = some rr → ShiftedRrOK ℓ n rr
  | .inl (.inr ps?) => ∀ ps, ps? = some ps → ShiftedPsOK ℓ q ps
  | .inr rr? => ∀ rr, rr? = some rr → ShiftedRrOK ℓ n rr

/-- Reachability invariant at remaining query fuel `k ≤ q` (`j := q - k` queries already run)
on the compiled state `ckaShiftedEsTy × (IdentityKey × IdentityKey)`. -/
@[expose] def ShiftedReach (ℓ q : ℕ) (Pt : Type) (idOf : Party → IdentityKey) (k : ℕ)
    (st : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaShiftedEsTy).denote ×
      (IdentityKey × IdentityKey)) : Prop :=
  let j := q - k
  k ≤ q ∧
  st.2 = (idOf .A, idOf .B) ∧
  GsOK (fSortCKA ℓ Pt) (2 * q + 6) j ((q + 1) * (maxForwardJumps + 1)) (2 * j)
    (ShiftedVp j j j) (ShiftedRecOK ℓ) st.1.1

section ValFitsHelpers

variable [BitCodec Pt]

private theorem pt_valFitsW {w : ℕ} (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (p : Pt) :
    ValFitsW w (aEnc ℓ Pt) (.base .pt) p := by
  change (BitCodec.encode p).length < 2 ^ w
  exact fits_of_lt64 hw64 (lt_of_le_of_lt (hPt p) (by norm_num))

private theorem ckaSt_valFitsW {w : ℕ} (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (g : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote) :
    ValFitsW w (aEnc ℓ Pt) (ckaStT (ℓ := ℓ) (Pt := Pt)) g := by
  rcases g with p | bv
  · exact pt_valFitsW hw64 hPt p
  · exact bv256_valFitsW hw64 bv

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

private theorem shiftedVp_valFitsW {w q j : ℕ} (hw64 : 64 ≤ w) (hq : q < 2 ^ 40) (hj : j ≤ q)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (v : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaVpTy).denote)
    (hv : ShiftedVp j j j v) :
    ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaVpTy) v := by
  have hmf : maxForwardJumps = 25000 := rfl
  refine ⟨trivial, bv256_valFitsW hw64 v.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · cases hvs : v.2.2.1 with
    | none => trivial
    | some ss =>
        have hss := hv.vs_le ss hvs
        exact ⟨bv256_valFitsW hw64 ss.1,
          fits_mono (hss.trans (hj.trans (Nat.le_of_lt hq))) (fits_of_lt64 hw64 (by norm_num))⟩
  · intro k _
    by_cases hkt : k ≤ v.2.2.2.2.2.2
    · cases hvr : v.2.2.2.1 k with
      | none => trivial
      | some rs =>
          obtain ⟨hri, hsk⟩ := hv.vr_nat k rs hvr
          have hlen : rs.2.2.length ≤ j * maxForwardJumps := by
            have h1 := vrSkippedAt_le_sum v.2.2.2.1 (Nat.lt_succ_of_le hkt)
            dsimp only [vrSkippedAt] at h1
            rw [hvr] at h1
            exact h1.trans hv.vr_sum
          exact ⟨bv256_valFitsW hw64 rs.1, fits_of_lt64 hw64 (lt_trans hri (by norm_num)),
            fits_of_lt64 hw64 (by rw [hmf] at hlen; omega),
            fun e he => ⟨fits_of_lt64 hw64 (lt_trans (hsk e he) (by norm_num)), bv256_valFitsW hw64 e.2⟩⟩
    · rw [hv.vr_above k (Nat.lt_of_not_ge hkt)]; trivial
  · cases v.2.2.2.2.1 with
    | none => trivial
    | some g => exact ckaSt_valFitsW hw64 hPt g
  · cases v.2.2.2.2.2.1 with
    | none => trivial
    | some p => exact pt_valFitsW hw64 hPt p
  · exact fits_mono (hv.tc_le.trans (hj.trans (Nat.le_of_lt hq)))
      (fits_of_lt64 hw64 (by norm_num))

private theorem shiftedRec_valFitsW {w : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (r : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) cRecTy).denote)
    (hr : ShiftedRecOK ℓ r) : ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
        (.prod (.base .msg) (ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
            (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
            (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))))
      r.2 := by
  obtain ⟨hm, hep, hi, hct⟩ := hr
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  refine ⟨⟨⟨u32_valFitsW hw64 _, ?_, bv256_valFitsW hw64 _, ?_⟩, plain_valFitsW hw64 hℓ _⟩,
    ⟨fits_of_lt64 hw64 (lt_trans hep (by norm_num)), ?_⟩,
    fits_of_lt64 hw64 (lt_trans hi (by norm_num)),
    ⟨bytes32_valFitsW hw64 (cap := sessOpByteCap ℓ) (by rw [hbc]; omega) _ hct, u64_valFitsW hw64 _⟩,
    bv256_valFitsW hw64 _⟩
  · exact bytes32_valFitsW hw64 (cap := sendMsgCap ℓ)
      (by dsimp only [sendMsgCap]; omega) _ (le_trans (Nat.le_add_right _ _) hm)
  · cases ha : r.2.1.1.2.2.2 with
    | none => trivial
    | some ad =>
        have had : ad.length ≤ sendMsgCap ℓ := by
          dsimp only [ShiftedMsgOK, optBytesLen] at hm
          rw [ha] at hm
          dsimp only at hm
          omega
        exact bytes32_valFitsW hw64 (cap := sendMsgCap ℓ) (by dsimp only [sendMsgCap]; omega) ad had
  · cases r.2.2.1.2 with
    | none => trivial
    | some p => exact pt_valFitsW hw64 hPt p

private theorem shiftedHs_valFitsW {w : ℕ} (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hs : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaShiftedHsTy).denote) :
    ValFitsW w (aEnc ℓ Pt) (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaShiftedHsTy) hs := by
  refine ⟨fun k _ => ?_, ?_, ?_⟩
  · cases hs.1 k with
    | none => trivial
    | some ti => exact ⟨pt_valFitsW hw64 hPt ti.1, pt_valFitsW hw64 hPt ti.2⟩
  · cases hs.2.1 with
    | none => trivial
    | some g => exact ckaSt_valFitsW hw64 hPt g
  · cases hs.2.2 with
    | none => trivial
    | some g => exact ckaSt_valFitsW hw64 hPt g

/-- Discharges `KitSessTriple.reachVal` for `ShiftedReach`. -/
theorem shiftedReach_valFitsW {w q : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idOf : Party → IdentityKey) (k : ℕ)
    (st : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaShiftedEsTy).denote × (IdentityKey × IdentityKey))
    (_hk : k ≤ q) (hR : ShiftedReach ℓ q Pt idOf k st) : ValFitsW w (aEnc ℓ Pt)
      (.prod (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaShiftedEsTy) (.prod IdKey IdKey))
      st := by
  obtain ⟨_, haux, hGs⟩ := hR
  have hmf : maxForwardJumps = 25000 := rfl
  have hj : q - k ≤ q := Nat.sub_le q k
  refine ⟨⟨gs_valFitsW hGs (fits_of_lt64 hw64 (by omega)) (fits_of_lt64 hw64 (by omega))
      (fits_of_lt64 hw64 (by rw [hmf]; omega))
      (fits_of_lt64 hw64 (by omega))
      (shiftedVp_valFitsW hw64 hq hj hPt)
      (shiftedRec_valFitsW hw64 hℓ hPt),
    shiftedHs_valFitsW hw64 hPt st.1.2.1, trivial⟩, ?_⟩
  rw [haux]
  exact ⟨idKey_valFitsW hw64 _, idKey_valFitsW hw64 _⟩

end ValFitsHelpers

/-- Discharges `Fig8DFRMatch ∧ Fig8DFROutBound` from `ShiftedRawOutOK`. -/
theorem shiftedRawOutOK_imp_match_and_outBound {w n q : ℕ} [BitCodec Pt] (hq : q < 2 ^ 40)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (qt : (Fig8DFG Pt ℓ).Domain) (r : (fig8SrcRDFT ℓ Pt).denote)
    (hr : ShiftedRawOutOK ℓ n q Pt r) : Fig8DFRMatch qt (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc qt)) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
        (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc qt)) := by
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  have hrr : ∀ rr : (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)).denote, ShiftedRrOK ℓ n rr →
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
          dsimp only [ShiftedOutMsgOK, optBytesLen, serCap] at hm'
          refine fig8DFROutBound_arm1_accepted_some hep hi ?_
          cases addrs? <;> dsimp only at hm' ⊢ <;> omega
  refine fig8AdaptRDF_match_and_outBound qt r ?_ ?_ ?_ ?_ ?_ ?_
  · intro ⟨⟨ep, t?⟩, i, ⟨ct, tag⟩, salt⟩ heq
    rw [heq] at hr
    obtain ⟨hep, hi, hct⟩ := hr _ rfl
    change ct.length ≤ sessOpByteCap ℓ at hct
    exact fig8DFROutBound_arm0_of_ctLen t? hep hi hPt (by rw [hbc] at hct; omega)
  · intro ⟨⟨ep, t?⟩, i, ⟨ct, tag⟩, salt⟩ heq
    rw [heq] at hr
    obtain ⟨hep, hi, hct⟩ := hr _ rfl
    change ct.length ≤ sessOpByteCap ℓ at hct
    exact fig8DFROutBound_arm0_of_ctLen t? hep hi hPt (by rw [hbc] at hct; omega)
  · intro rr heq; rw [heq] at hr; exact hrr rr (hr rr rfl)
  · intro rr heq; rw [heq] at hr; exact hrr rr (hr rr rfl)
  · intro ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩ heq
    rw [heq] at hr
    obtain ⟨htc, hab, hvs, hnat, hsum⟩ := hr _ rfl
    change tc ≤ 2 * q + 4 at htc
    change vrSkippedSum vrTbl (tc + 1) ≤ (q + 2) * 50000 at hsum
    exact ⟨hab, fig8DFROutBound_arm2_of_skippedSum hPt hvs htc
      (Nat.lt_of_le_of_lt htc (show 2 * q + 4 < 2 ^ 60 by omega)) hnat hsum⟩
  · intro rr heq; rw [heq] at hr; exact hrr rr (hr rr rfl)

end ReachabilityAndValFits

/-! ## §3. Zero-Residual `ShiftedCkaOpCerts`, `SendHooksSOK`, `RecvHooksSOK`, & `RecvOpSOK` -/

section ConcreteHooksAndOps

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private theorem ckaOpCap_query_le_800000 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64))
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (g : CKATag) (x : ((ckaTargetIface ℓ Pt).dom g).denote) : (sessDynKit hw64 hw192 RAMMacros.none hfin
      (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W.q
      (.inr (.inr g)) x ≤ 800000 := by
  have h := ckaSessQueryCode_opCap_chal_le (Pt := Pt) C K Dh encPt encT decT lam
    (capChal := ckaPrngAnsCap) (pos_of_ge64 hw64) (sessOpAnsCap ℓ) g x
  have h8 : ckaTagTightXQ w ckaPrngAnsCap g ≤ 800000 := by
    cases g <;> { dsimp only [ckaTagTightXQ, ckaPrngAnsCap]; omega }
  exact h.trans h8

/-- Concrete zero-residual `ShiftedCkaOpCerts` instantiated at `B0 = B = (q + 1) * (maxForwardJumps + 1)`,
`pqB = addrB = sendMsgCap ℓ`, and `serB = serCap ℓ n`. -/
theorem shiftedCkaOpCerts_concrete (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64))
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) :
    let B := (q + 1) * (maxForwardJumps + 1)
    ShiftedCkaOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := pos_of_ge64 hw64)
      (A := ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
        (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
      idOf B B shiftedSsInitPost shiftedRsInitPost
      (shiftedFsSendPre (sendMsgCap ℓ) (sendMsgCap ℓ)) (shiftedFsSendPost (sessOpByteCap ℓ))
      (shiftedFsRecvPre (serCap ℓ n)) (shiftedFsRecvPost B B (serCap ℓ n))
      9500000 3200000 0 6350000 0 0
      (shiftedBfsSendOpCap ℓ (sendMsgCap ℓ) (sendMsgCap ℓ))
      (shiftedBfsRecvOpCap ℓ w (serCap ℓ n)) 3250000 3100000 := by
  intro B
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  have ⟨hB0, hB⟩ := fit_maxAccSkip_pair (w := w) (q := q) hw64 hq
  have hHS : FitsBytesHead w ℓ (max (sessOpByteCap ℓ + sendMsgCap ℓ + sendMsgCap ℓ) (sessOpByteCap ℓ)) :=
    fitsBytesHead_of_slotHeadroom hSlot (by dsimp only [sendMsgCap]; rw [hbc]; omega)
  have hHR : FitsBytesHead w ℓ (2 * serCap ℓ n + 80) :=
    fitsBytesHead_of_slotHeadroom hSlot (by dsimp only [serCap]; omega)
  exact shiftedCkaOpCerts_opCap (pos_of_ge64 hw64) hw64 hw192 hPt hfin idOf
    B B (sendMsgCap ℓ) (sendMsgCap ℓ) (serCap ℓ n) hB0 hB hHS hHR

/-- Concrete `SendHooksSOK` for `hooksCKAShiftedC B l tStarH` at step `j < q`. -/
theorem shiftedSendHooksSOK_concrete {l tStarH j : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40) (hl : l ≤ 2 * q + 6) (hj : j < q)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64))
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B ($ᵗ (BitVec 256))
    SendHooksSOK (w := w) (I := ckaTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) (enc := aEnc ℓ Pt)
      (A := ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
        (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
      M (hooksCKAShiftedC B l tStarH)
      (fun aux => aux = (idOf .A, idOf .B))
      (fun _ => True)
      (GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B (2 * j + 1) (ShiftedVp j j j) (ShiftedRecOK ℓ))
      (ShiftedVp j j j) (ShiftedVp j (j + 1) j) (ShiftedVp (j + 1) (j + 1) (j + 1))
      (ShiftedMsgOK ℓ) (ShiftedCtOK ℓ) (2 * q + 6)
      70000000 (120000 * ℓ + 330000000) 65000 := by
  intro B M
  have hOps := shiftedCkaOpCerts_concrete hw64 hw192 hℓ hq hSlot hPt hfin idOf
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  let qb := primQueryBnd_cka_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (pos_of_ge64 hw64) hw64 hw192 hfin hPt768
  have hWq := ckaOpCap_query_le_800000 (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw64 hw192 hfin
  have hBv : (sessDynKit hw64 hw192 RAMMacros.none hfin
      (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W.s
      (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6 := le_rfl
  refine
    { vpPre_mid := fun _ hv => hv.mono le_rfl (Nat.le_succ _) le_rfl
      vpMid_post := fun _ hv => hv.mono (Nat.le_succ _) le_rfl (Nat.le_succ _)
      vpPre_tcur := fun _ hv => Nat.le_trans hv.tc_le (show j ≤ 2 * q + 6 by omega)
      vpMid_tcur := fun _ hv => Nat.le_trans hv.tc_le (show j + 1 ≤ 2 * q + 6 + 1 by omega)
      startSend_ok := ?_
      fsSend_ok := ?_
      defaultE_ok := ?_ }
  · intro Γ hE ctxE pE tE γvE σE rE s0E P hNo hPre
    have hL2 : Fits w (l + 2) := fits_of_lt64 hw64 (by omega)
    have hEp1 : Fits w (2 * q + 6 + 1) := fits_of_lt64 hw64 (by omega)
    let P' : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop :=
      fun ρ => P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ
    have hCall := ckaShiftedStartSendC_sessOK (P := P') idOf B B l (2 * q + 6)
      hw64 hPt hL2 hEp1 hOps hBv (hWq .chall) (hWq .send) (hWq .sendBad) (hWq .corr)
      hE ctxE pE tE γvE σE rE
      (fun ρ hp => (hPre ρ hp.1 hp.2).1)
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M hE hNo.1 (P := P')
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.1) (fun _ _ _ => trivial))
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M pE hNo.2.2.1 (P := P')
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.1) (fun _ _ _ => trivial))
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M tE hNo.2.2.2.1 (P := P')
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.1)
        (fun ρ hp _ => by
          have h := hPre ρ hp.1 hp.2
          rw [h.2.2.2.2.1]
          exact Nat.succ_le_succ
            (Nat.le_trans h.2.2.2.1.tc_le (show j ≤ 2 * q + 5 by omega))))
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M γvE hNo.2.2.2.2.1 (P := P')
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.1) (fun _ _ _ => trivial))
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M σE hNo.2.2.2.2.2.1 (P := P')
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.1) (fun _ _ _ => trivial))
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M rE hNo.2.2.2.2.2.2 (P := P')
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2) (fun _ _ _ => trivial))
    refine sessOK_conseq_env hCall (fun ρ y hp hρ hpost => ?_) (by norm_num)
    have hs0 : ShiftedVp j j j ((compilePureAuxExpr M s0E).eval ρ) := (hPre ρ hp hρ).2.2.2.1
    refine ⟨trivial, fun γ' T' σ' ss hy1 => ?_⟩
    rw [hy1] at hpost
    dsimp only [shiftedStartSendAnsPost, shiftedSsInitPost] at hpost
    refine
      { tc_le := Nat.succ_le_succ hs0.tc_le
        vs_le := fun ss' hss => by
          cases Option.some.inj hss; rw [hpost]; exact Nat.zero_le _
        vr_above := fun k hk => hs0.vr_above k (lt_of_le_of_lt (Nat.le_succ _) hk)
        vr_nat := hs0.vr_nat
        vr_sum := by
          dsimp only
          rw [vrSkippedSum_succ]
          have hnone := hs0.vr_above (((compilePureAuxExpr M s0E).eval ρ).2.2.2.2.2.2 + 1) (Nat.lt_succ_self _)
          have h0 : vrSkippedAt ((compilePureAuxExpr M s0E).eval ρ).2.2.2.1
              (((compilePureAuxExpr M s0E).eval ρ).2.2.2.2.2.2 + 1) = 0 := by
            dsimp only [vrSkippedAt]; rw [hnone]
          rw [h0, Nat.add_zero]
          exact hs0.vr_sum }
  · intro Γ hE ctxE pE tE ssE hdrE mE pairE s1E P hNo hPre
    let P' : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop :=
      fun ρ => P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ
    have hCall := ckaShiftedFsSendC_sessOK (P := P') idOf B B hOps hE ctxE pE tE ssE hdrE mE pairE
      (fun ρ hp => (hPre ρ hp.1 hp.2).1)
      (Qh := fun _ _ => True)
      (Qss := fun ρ ss => ss = (compilePureAuxExpr M ssE).eval ρ ∧ ss.2 ≤ j)
      (Qhdr := fun ρ hdr => hdr = (compilePureAuxExpr M hdrE).eval ρ ∧ hdr.1 ≤ j + 1)
      (Qm := fun _ m => ShiftedMsgOK ℓ m)
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M hE hNo.1 (P := P')
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.1) (fun _ _ _ => trivial))
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M ssE hNo.2.2.2.2.1 (P := P')
        (Q := fun ρ ss => ss = (compilePureAuxExpr M ssE).eval ρ ∧ ss.2 ≤ j)
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.1)
        (fun ρ hp _ => by
          have h := hPre ρ hp.1 hp.2
          exact ⟨rfl, h.2.2.2.1.vs_le _ h.2.2.2.2.1⟩))
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M hdrE hNo.2.2.2.2.2.1 (P := P')
        (Q := fun ρ hdr => hdr = (compilePureAuxExpr M hdrE).eval ρ ∧ hdr.1 ≤ j + 1)
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (fun ρ hp _ => by
          have h := hPre ρ hp.1 hp.2
          exact ⟨rfl, by rw [h.2.2.2.2.2.2.1]; exact h.2.2.2.1.tc_le⟩))
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := aEnc ℓ Pt) M mE hNo.2.2.2.2.2.2.1 (P := P')
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2.1))
      (fun ρ ss hdr m _ ⟨_, hss⟩ ⟨_, _⟩ hm =>
        ⟨Nat.lt_of_le_of_lt (Nat.succ_le_succ hss) (show j + 1 < 2 ^ 60 by omega),
          le_trans (Nat.le_add_right _ _) hm, le_trans (Nat.le_add_left _ _) hm⟩)
    have hSendBnd := shiftedBfsSendOpCap_sendMsgCap_le ℓ
    refine sessOK_conseq_env hCall (fun ρ y hp hρ hy => ?_) (by omega)
    obtain ⟨⟨ss, hdr, m, out, ⟨_, hssLe⟩, ⟨_, _⟩, _, hPost, hy1⟩, _⟩ := hy
    have h := hPre ρ hp hρ
    have hs1 : ShiftedVp j (j + 1) j ((compilePureAuxExpr M s1E).eval ρ) := h.2.2.2.1
    refine ⟨trivial, fun v' ct hEq => ?_⟩
    rw [hy1] at hEq
    cases Option.some.inj hEq
    obtain ⟨hv'2, hct1, hctLen⟩ := hPost
    refine ⟨?_, ?_⟩
    · exact
        { tc_le := hs1.tc_le
          vs_le := fun ss' hss' => by
            cases Option.some.inj hss'; rw [hv'2]; exact Nat.succ_le_succ hssLe
          vr_above := hs1.vr_above
          vr_nat := hs1.vr_nat
          vr_sum := hs1.vr_sum.trans
            (Nat.mul_le_mul_right maxForwardJumps (Nat.le_succ j)) }
    · have hct1Lt : ct.1 < 2 ^ 60 := by
        rw [hct1]
        exact Nat.lt_of_le_of_lt (Nat.succ_le_succ hssLe) (show j + 1 < 2 ^ 60 by omega)
      exact ⟨Nat.lt_of_le_of_lt hs1.tc_le (show j + 1 < 2 ^ 60 by omega), hct1Lt, hctLen⟩
  · exact (defaultEExpr_ok (I := ckaTargetIface ℓ Pt) hw64 qb _).conseq
      (fun _ _ => trivial)
      (fun _ ct _ ⟨h1, h2⟩ ep hep _ => by
        refine ⟨Nat.lt_of_le_of_lt hep (show 2 * q + 6 + 1 < 2 ^ 60 by omega), by rw [h1]; norm_num, ?_⟩
        rw [h2]; simp)
      le_rfl

/-- Concrete `RecvHooksSOK` for `hooksCKAShiftedC B l tStarH` at step `j < q`. -/
theorem shiftedRecvHooksSOK_concrete {l tStarH j : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40)
    (hl : l ≤ 2 * q + 6) (htStarH : tStarH ≤ 2 * q + 6) (hj : j < q)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64))
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B ($ᵗ (BitVec 256))
    RecvHooksSOK (w := w) (I := ckaTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) (enc := aEnc ℓ Pt)
      (A := ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
        (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
      M (hooksCKAShiftedC B l tStarH)
      (2 * q + 6) j B (2 * j)
      (fun aux => aux = (idOf .A, idOf .B))
      (ShiftedVp j j j) (ShiftedVp j (j + 1) j) (ShiftedVp (j + 1) (j + 1) (j + 1))
      (fun _ => True) (ShiftedRecOK ℓ) (ShiftedHdrCtOK ℓ n)
      (fun _ _ m => ShiftedOutMsgOK ℓ n m)
      26000000 (489 * n + 65000 * ℓ + 158100000000) 1600000 := by
  intro B M
  have hOps := shiftedCkaOpCerts_concrete hw64 hw192 hℓ hq hSlot hPt hfin idOf
  have hWq := ckaOpCap_query_le_800000 (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw64 hw192 hfin
  have hL2 : Fits w (l + 2) := fits_of_lt64 hw64 (by omega)
  have hEp1 : Fits w (2 * q + 6 + 1) := fits_of_lt64 hw64 (by omega)
  have htSH : Fits w tStarH := fits_of_lt64 hw64 (by omega)
  have hRecvBnd := shiftedBfsRecvOpCap_serCap_le (ℓ := ℓ) (n := n) hw64
  refine
    { vp_pre_mid := fun _ hv => hv.mono le_rfl (Nat.le_succ _) le_rfl
      vp_mid_post := fun _ hv => hv.mono (Nat.le_succ _) le_rfl (Nat.le_succ _)
      tcur_succ_le := fun _ hv =>
        Nat.le_trans (Nat.succ_le_succ hv.tc_le) (show j + 1 ≤ 2 * q + 6 by omega)
      startRecv_ok := ?_
      fsRecv_ok := ?_
      commit_ok := ?_ }
  · intro Γ' hE ctxE pE tE γE σE tnE P sVal cVal haux hh _ _ ht hγ hσ htn hPre
    have hCall := ckaShiftedStartRecvC_sessOK (P := P) idOf B B tStarH htSH hOps hE ctxE pE tE γE σE tnE haux hh
      (ht <~T le_rfl)
      (hγ <~T le_rfl)
      (hσ <~T le_rfl)
      (htn <~T le_rfl)
    refine hCall.conseq (fun _ h => h) (fun ρ y hp hy => ?_) (by norm_num)
    obtain ⟨hsVal, _, hcEq⟩ := hPre ρ hp
    refine ⟨trivial, fun γ' σ' rs hy1 => ?_⟩
    have hrs := hy.1
    rw [hy1] at hrs
    dsimp only [shiftedStartRecvAnsPost, shiftedRsInitPost] at hrs
    refine
      { tc_le := by rw [hcEq]; exact Nat.succ_le_succ hsVal.tc_le, vs_le := hsVal.vs_le,
        vr_above := fun k hk => by
          have hkNe : k ≠ (cVal ρ).1.1 := Nat.ne_of_gt hk
          simp only [hkNe, ↓reduceIte]
          have hkgt : k > (sVal ρ).2.2.2.2.2.2 := lt_of_le_of_lt (by rw [hcEq]; exact Nat.le_succ _) hk
          exact hsVal.vr_above k hkgt
        vr_nat := fun k rs0 hk => by
          by_cases hkeq : k = (cVal ρ).1.1
          · simp only [hkeq, ↓reduceIte] at hk
            cases Option.some.inj hk
            exact ⟨by rw [hrs.1]; norm_num, fun _ he => by rw [hrs.2] at he; nomatch he⟩
          · simp only [hkeq, ↓reduceIte] at hk
            exact hsVal.vr_nat k rs0 hk
        vr_sum := by
          dsimp only
          rw [hcEq, vrSkippedSum_succ]
          have hsame : vrSkippedSum (fun k => if k = (sVal ρ).2.2.2.2.2.2 + 1 then some rs else (sVal ρ).2.2.2.1 k)
              ((sVal ρ).2.2.2.2.2.2 + 1) =
              vrSkippedSum (sVal ρ).2.2.2.1 ((sVal ρ).2.2.2.2.2.2 + 1) := by
            dsimp only [vrSkippedSum]
            congr 1
            refine List.map_congr_left fun k hk => ?_
            have hklt := List.mem_range.mp hk
            have hkne : k ≠ (sVal ρ).2.2.2.2.2.2 + 1 := by omega
            simp [vrSkippedAt, hkne]
          have hat : vrSkippedAt (fun k => if k = (sVal ρ).2.2.2.2.2.2 + 1 then some rs else (sVal ρ).2.2.2.1 k)
              ((sVal ρ).2.2.2.2.2.2 + 1) = 0 := by
            rcases rs with ⟨rck, ri, sk⟩
            dsimp only [vrSkippedAt] at hrs ⊢
            simp [hrs.2]
          rw [hsame, hat, Nat.add_zero]
          exact hsVal.vr_sum }
  · intro Γ' hE ctxE pE tE vE hdrE ctE recE P s1Val cVal haux hh _ _ _ hv hhdr hct _ hPre
    have hCall := ckaShiftedFsRecvC_sessOK (P := P) idOf B B hOps hE ctxE pE tE vE hdrE ctE recE haux
      (Qh := fun _ _ => True)
      (Qrs := fun ρ rs => (s1Val ρ).2.2.2.1 (cVal ρ).1.1 = some rs)
      (Qhdr := fun ρ hdr => hdr = (cVal ρ).1)
      (Qe := fun ρ e => e = (cVal ρ).2)
      hh hv hhdr hct
      (fun ρ rs hdr e hp hrs hhdrEq heEq => by
        obtain ⟨hs1, hc, _⟩ := hPre ρ hp
        obtain ⟨hri, hsk⟩ := hs1.vr_nat _ rs hrs
        rw [hhdrEq, heEq]
        exact ⟨hc.2.2, hc.2.1, hri, hsk⟩)
    refine hCall.conseq (fun _ h => h) (fun ρ y hp hy => ?_) (by omega)
    obtain ⟨⟨rs, hdr, e, out, hrs, _, _, hPost, hy1⟩, _⟩ := hy
    obtain ⟨hs1, _, ht0Le⟩ := hPre ρ hp
    refine ⟨trivial, fun v' idx mOut hEq => ?_⟩
    rw [hy1] at hEq
    cases Option.some.inj hEq
    rcases mOut with ⟨pub, pl⟩
    dsimp only [shiftedFsRecvPost] at hPost
    obtain ⟨hri', hsk', hlen', hidxB, _, hpub⟩ := hPost
    refine ⟨hidxB, hpub, ?_⟩
    exact
      { tc_le := hs1.tc_le, vs_le := fun ss hss => (hs1.vs_le ss hss).trans (Nat.le_succ j),
        vr_above := fun k hk => by
          have hkne : k ≠ (cVal ρ).1.1 := Nat.ne_of_gt (lt_of_le_of_lt ht0Le hk)
          simp only [hkne, ↓reduceIte]
          exact hs1.vr_above k hk
        vr_nat := fun k rs0 hk => by
          by_cases hkeq : k = (cVal ρ).1.1
          · simp only [hkeq, ↓reduceIte] at hk
            cases Option.some.inj hk
            exact ⟨hri', hsk'⟩
          · simp only [hkeq, ↓reduceIte] at hk
            exact hs1.vr_nat k rs0 hk
        vr_sum := by
          dsimp only
          have hgrow : v'.2.2.length ≤ vrSkippedAt (s1Val ρ).2.2.2.1 (cVal ρ).1.1 + maxForwardJumps := by
            rcases rs with ⟨rck, ri, sk⟩
            dsimp only [vrSkippedAt]
            rw [hrs]
            exact hlen'.trans (Nat.add_le_add_right (Nat.min_le_right _ _) _)
          have hupd := vrSkippedSum_update_le (s1Val ρ).2.2.2.1
            ((s1Val ρ).2.2.2.2.2.2 + 1) (cVal ρ).1.1 maxForwardJumps v' hgrow
          have hstep : (j + 1) * maxForwardJumps = j * maxForwardJumps + maxForwardJumps :=
            Nat.succ_mul j maxForwardJumps
          rw [hstep]
          exact hupd.trans (Nat.add_le_add_right hs1.vr_sum _) }
  · intro Γ' hE s1E pE oldE newE P _ hh _ hp hold hnew
    have hCall := ckaShiftedCommitC_sessOK (P := P) idOf B l (2 * q + 6)
      hw64 hPt hL2 hEp1 (hWq .receive) (hWq .corr) hE s1E pE oldE newE
      hh hp (hold <~T le_rfl) hnew
      (fun _ v _ hv => Nat.le_trans hv.tc_le (show j + 1 ≤ 2 * q + 6 by omega))
    exact hCall.conseq (fun _ h => h)
      (fun _ y _ hy => ⟨trivial, fun new' hEq =>
        let ⟨v0, hv0, hsh⟩ := hy new' hEq
        hv0.of_vpSameShape hsh⟩)
      (by norm_num)

/-- Concrete `RecvOpSOK` for `ckaPureAuxBundle` (`B_eqT = 3250000`, `B_eqE = 45000000`,
`B_eqM = 220 * ℓ + 3000000`). -/
theorem shiftedRecvOpSOK_concrete (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64))
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B ($ᵗ (BitVec 256))
    RecvOpSOK (w := w) (I := ckaTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) (enc := aEnc ℓ Pt)
      (A := ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
        (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
      M (2 * q + 6) B
      (fun aux => aux = (idOf .A, idOf .B))
      (ShiftedRecOK ℓ) (ShiftedHdrCtOK ℓ n) (fun _ _ m => ShiftedOutMsgOK ℓ n m)
      (fun _ _ aux => aux = (idOf .A, idOf .B))
      (fun c1 c2 _ => c1.2.1.1.length ≤ sessOpByteCap ℓ ∧ c2.2.1.1.length ≤ serCap ℓ n)
      (fun m1 m2 _ => ShiftedOutMsgOK ℓ n m1 ∧ ShiftedMsgOK ℓ m2)
      3250000 45000000 (220 * ℓ + 3000000) := by
  intro B M
  have hOps := shiftedCkaOpCerts_concrete hw64 hw192 hℓ hq hSlot hPt hfin idOf
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  let qb := primQueryBnd_cka_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (pos_of_ge64 hw64) hw64 hw192 hfin hPt768
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  have hHeadE : FitsBytesHead w ℓ (2 * max (sessOpByteCap ℓ) (serCap ℓ n)) :=
    fitsBytesHead_of_slotHeadroom hSlot (by dsimp only [serCap]; rw [hbc]; omega)
  have hHeadM : FitsBytesHead w ℓ (2 * max (serCap ℓ n + 8) (sendMsgCap ℓ)) :=
    fitsBytesHead_of_slotHeadroom hSlot (by dsimp only [serCap, sendMsgCap]; omega)
  refine
    { eqT_rec := fun _ _ _ _ _ haux _ _ _ _ => haux, eqT_hdr := fun _ _ _ _ _ haux _ _ _ _ => haux,
      eqE_rec := fun _ _ _ _ hr hc => ⟨hr.2.2.2, hc.2.2⟩
      eqM_out := fun _ _ _ _ _ _ _ _ hm hr => ⟨hm, hr.1⟩
      heqT := hOps.eqT
      heqE := (eqEExpr_ok (I := ckaTargetIface ℓ Pt) hw64 qb
        (mB := sessOpByteCap ℓ) (hB := max (sessOpByteCap ℓ) (serCap ℓ n))
        (fun ρ ⟨h1, h2⟩ => ⟨le_trans (Nat.min_le_left _ _) h1,
          le_trans h1 (le_max_left _ _), le_trans h2 (le_max_right _ _)⟩)
        hHeadE) <~T
        (by
          have hdiv : sessOpByteCap ℓ / w ≤ sessOpByteCap ℓ / 64 := Nat.div_le_div_left hw64 (by decide)
          rw [hbc] at hdiv ⊢
          omega)
      heqM := (eqMExpr_ok (I := ckaTargetIface ℓ Pt) hw64 qb
        (mB := sendMsgCap ℓ) (hB := max (serCap ℓ n + 8) (sendMsgCap ℓ))
        (fun ρ ⟨h1, h2⟩ => ⟨by
          have hm1 : min (envHd ρ).1.1.2.1.length (envHd ρ).2.1.2.1.length ≤
              (envHd ρ).2.1.2.1.length := Nat.min_le_right _ _
          have hm2 : min (optBytesLen (envHd ρ).1.1.2.2.2) (optBytesLen (envHd ρ).2.1.2.2.2) ≤
              optBytesLen (envHd ρ).2.1.2.2.2 := Nat.min_le_right _ _
          dsimp only [ShiftedMsgOK] at h2
          omega,
          (le_trans (Nat.le_add_right _ _) h1).trans (le_max_left _ _),
          (le_trans (Nat.le_add_right _ _) h2).trans (le_max_right _ _),
          (le_trans (Nat.le_add_left _ _) h1).trans (le_max_left _ _),
          (le_trans (Nat.le_add_left _ _) h2).trans (le_max_right _ _)⟩)
        hHeadM) <~T
        (by
          have hdiv : sendMsgCap ℓ / w ≤ sendMsgCap ℓ / 64 := Nat.div_le_div_left hw64 (by decide)
          dsimp only [sendMsgCap] at hdiv ⊢
          omega) }

end ConcreteHooksAndOps

/-! ## §4. Unified 6-Arm `implECDFShiftedPaperGen` `SessOK` & `KitSessTriple` -/

section ShiftedEngineTriple

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sEnc" => aEnc ℓ Pt

omit [BitCodec Pt] [Inhabited Pt] in
private theorem recvOutPost_imp_shifted {idOf : Party → IdentityKey} {j : ℕ} (hq : q < 2 ^ 40)
    {es0 : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaShiftedEsTy).denote}
    {res : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod (.opt (CryptoGames.CKA.ckaRrTy (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
        (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
        ckaShiftedEsTy)).denote}
    (h : RecvOutPost (I := ckaTargetIface ℓ Pt)
      (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
      (γvT := .opt (.base .γ)) (svT := .base .sig) (ssvT := .base .ss) (rsvT := .base .rs)
      (hsT := ckaShiftedHsTy)
      (2 * q + 6) j ((q + 1) * (maxForwardJumps + 1)) (2 * j)
      (ShiftedVp (j + 1) (j + 1) (j + 1)) (fun _ => True) (ShiftedRecOK ℓ)
      (fun _ _ m => ShiftedOutMsgOK ℓ n m) es0 res) :
    (∀ rr, res.1 = some rr → ShiftedRrOK ℓ n rr) ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) ((q + 1) * (maxForwardJumps + 1)) (2 * (j + 1))
        (ShiftedVp (j + 1) (j + 1) (j + 1)) (ShiftedRecOK ℓ) res.2.1 := by
  have ⟨hEp60, hMa60⟩ := maxAcc_lt_pow60 hq
  refine ⟨fun rr hrr => ?_, h.1.mono le_rfl (Nat.le_succ j) le_rfl (Nat.mul_le_mul_left 2 (Nat.le_succ j))
      (fun _ hv => hv)⟩
  rcases rr with ⟨⟩ | ⟨ep, i, mOut⟩
  · trivial
  · obtain ⟨hep, hi, hm⟩ := h.2.2.2.2.2 ep i mOut hrr
    exact ⟨Nat.lt_of_le_of_lt hep hEp60, Nat.lt_of_le_of_lt hi hMa60, hm⟩


/-- Unified 6-arm `SessOK` for `(redCKAAuthDFShiftedPaperGenProg …).handle` at step `j < q`,
bounded uniformly by `shiftedStepWork ℓ n q`. -/
theorem ckaShifted_handle_core_sessOK {Δcka qep_c l tStarH tStar j : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40) (hΔ : Δcka ≤ 2) (hqep : qep_c ≤ q + 4)
    (hl : l ≤ 2 * q + 6) (htStarH : tStarH ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6) (hj : j < q)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64))
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) (qVal : (fig8SrcQDFT ℓ Pt).denote)
    (hqPayload : ShiftedQueryPayloadOK ℓ n Pt qVal) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B ($ᵗ (BitVec 256))
    let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B)
        (ckaShiftedSrcIface ℓ Pt) (Fig8DFG Pt ℓ)
        (CryptoGames.CKA.ckaSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
          (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
        .unit .unit .bool .bool :=
      redCKAAuthDFShiftedPaperGenProg (q + 1) B Δcka (qep_c + 1) maxForwardJumps l tStarH tStar
    SessOK (I := sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64))
      w (sEnc)
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W
      (fun (ρ : Env [mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaShiftedEsTy,
          fig8SrcQDFT ℓ Pt, .prod IdKey IdKey]) =>
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B (2 * j) (ShiftedVp j j j) (ShiftedRecOK ℓ) (envHd ρ).1 ∧
        envHd (envTl ρ) = qVal ∧
        envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64) (compilePureAuxComp M R.handle))
      (fun _ (y : ((fig8SrcRDFT ℓ Pt).prod
          (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaShiftedEsTy)).denote) =>
        ShiftedRawOutOK ℓ n q Pt y.1 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) B (2 * (j + 1))
          (ShiftedVp (j + 1) (j + 1) (j + 1)) (ShiftedRecOK ℓ) y.2.1)
      (shiftedStepWork ℓ n q) := by
  have hL2Fit : Fits w (l + 2) := fits_of_lt64 hw64 (by omega)
  have hEp1Fit : Fits w (2 * q + 6 + 1) := fits_of_lt64 hw64 (by omega)
  have hEpFit : Fits w (2 * q + 6) := fits_of_lt64 hw64 (by omega)
  have hEp2Fit : Fits w (2 * q + 6 + 2) := fits_of_lt64 hw64 (by omega)
  have hEpDFit : Fits w (2 * q + 6 + (2 + Δcka)) := fits_of_lt64 hw64 (by omega)
  have hQep1Fit : Fits w ((qep_c + 1) + 1) := fits_of_lt64 hw64 (by omega)
  have htStarFit : Fits w tStar := fits_of_lt64 hw64 (by omega)
  have hQepCap : qep_c + 1 ≤ 2 * q + 6 := by omega
  have hlCap : l - 1 ≤ 2 * q + 6 := by omega
  have hjLeCap : j ≤ 2 * q + 6 := by omega
  have hjLe4 : j ≤ 2 * q + 4 := by omega
  have hjLt60 : j < 2 ^ 60 := by omega
  intro B M R
  have hwf := shiftedEngineWordFit (w := w) (q := q) (Δ := 2 + Δcka) (qep_c := qep_c)
    (l := l) (tStar := tStar) (idxCap := j) (usedCap := 2 * j + 2)
    hw64 hq (by omega) hqep hl htStar (by omega) (by omega)
  have hwf1 := shiftedEngineWordFit (w := w) (q := q) (Δ := 2 + Δcka) (qep_c := qep_c)
    (l := l) (tStar := tStar) (idxCap := j) (usedCap := 2 * j + 1)
    hw64 hq (by omega) hqep hl htStar (by omega) (by omega)
  have hSendHk := shiftedSendHooksSOK_concrete (n := n) (l := l) (tStarH := tStarH) (j := j)
    hw64 hw192 hℓ hq hl hj hSlot hPt hfin idOf
  have hRecvHk := shiftedRecvHooksSOK_concrete (n := n) (l := l) (tStarH := tStarH) (j := j)
    hw64 hw192 hℓ hq hl htStarH hj hSlot hPt hfin idOf
  have hRecvOps := shiftedRecvOpSOK_concrete (n := n) hw64 hw192 hℓ hq hSlot hPt hfin idOf
  have hWqCr := ckaOpCap_query_le_800000 (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw64 hw192 hfin .corr
  let mo : Mode := ⟨true, some (l - 1), tStar⟩
  let cfg := modeCfgEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B) mo
  let π := mo.policy
  let hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B) (ckaShiftedSrcIface ℓ Pt)
      (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) ckaShiftedHsTy :=
    hooksCKAShiftedC B l tStarH
  have hPiTL : ∀ x, π.tL = some x → Fits w x := by
    intro x hx; cases Option.some.inj hx.symm; exact fits_mono hlCap hEpFit
  let Aop : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      (pos_of_ge64 hw64)) :=
    ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
  let Wdop := (sessDynKit hw64 hw192 RAMMacros.none hfin
    (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W
  have hInjFull : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
      (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B) Γ' .nat)
      {P' : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ') → Prop},
      (∀ ρ, P' ρ → ρ.get (auxVar M.fSort (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B)) →
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w (sEnc) ρ → exprFitsW w (sEnc) (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ (qep_c + 1) + 1 ∧
        (compilePureAuxExpr M tE).eval ρ ≤ 2 * q + 6) →
      SessOK (I := sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
          (pos_of_ge64 hw64)) w (sEnc) Aop Wdop P'
        (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64)
          (compilePureAuxExpr M (cfg.injectFullE tE)))
        (fun _ _ => True) 0 := by
    intro Γ' tE P' _ htNo htFit
    exact modeCfgEC_injectFullE_sessOK (I := ckaTargetIface ℓ Pt) M mo htStarFit
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := sEnc) (Q := fun _ _ => True)
        M tE htNo (fun ρ hp hρ => (htFit ρ hp hρ).1) (fun _ _ _ => trivial))
  have hChallOK : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
      (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B) Γ' .nat)
      {P' : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ') → Prop},
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w (sEnc) ρ → exprFitsW w (sEnc) (compilePureAuxExpr M tE) ρ) →
      SessOK (I := sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
          (pos_of_ge64 hw64)) w (sEnc) Aop Wdop P'
        (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64)
          (compilePureAuxExpr M (cfg.challOKE tE)))
        (fun _ _ => True) 0 := by
    intro Γ' tE P' htNo htFit
    exact modeCfgEC_challOKE_sessOK (I := ckaTargetIface ℓ Pt) M mo htStarFit
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := sEnc) (Q := fun _ _ => True)
        M tE htNo htFit (fun _ _ _ => trivial))
  have hChallMsg : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
      (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B) Γ' .nat)
      (bE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B) Γ' .bool)
      (m0E m1E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B) Γ' (.base .msg)),
      ExprOps (fun _ => False) tE →
      ExprOps (fun _ => False) bE →
      ExprOps (fun _ => False) m0E →
      ExprOps (fun _ => False) m1E →
      ExprOps (fun _ => False) (cfg.challMsgE tE bE m0E m1E) ∧
      (∀ ρ, exprFitsW w (sEnc) (compilePureAuxExpr M bE) ρ → exprFitsW w (sEnc) (compilePureAuxExpr M m0E) ρ →
        exprFitsW w (sEnc) (compilePureAuxExpr M m1E) ρ →
        exprFitsW w (sEnc) (compilePureAuxExpr M (cfg.challMsgE tE bE m0E m1E)) ρ) ∧
      (∀ ρ, ShiftedMsgOK ℓ ((compilePureAuxExpr M m0E).eval ρ) →
        ShiftedMsgOK ℓ ((compilePureAuxExpr M m1E).eval ρ) →
        ShiftedMsgOK ℓ ((compilePureAuxExpr M (cfg.challMsgE tE bE m0E m1E)).eval ρ)) := by
    intro Γ' tE bE m0E m1E _ hbNo hm0No hm1No
    refine ⟨⟨hbNo, hm1No, hm0No⟩, fun ρ hb hm0 hm1 => ?_, fun ρ hm0 hm1 => ?_⟩
    · dsimp only [cfg, modeCfgEC, compilePureAuxExpr, exprFitsW]
      refine ⟨hb, ?_⟩
      cases (compilePureAuxExpr M bE).eval ρ <;> assumption
    · dsimp only [cfg, modeCfgEC, compilePureAuxExpr, Expr.eval]
      cases (compilePureAuxExpr M bE).eval ρ <;> assumption
  have hReveal : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
      (hE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B) Γ' ckaShiftedHsTy)
      (ctxE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B) Γ' (cGsTy ckaVpTy))
      (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B) Γ' .bool)
      (vpE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B) Γ' ckaVpTy)
      {P' : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ') → Prop},
      (ExprOps (fun _ => False) hE ∧ ExprOps (fun _ => False) ctxE ∧
        ExprOps (fun _ => False) pE ∧ ExprOps (fun _ => False) vpE) →
      (∀ ρ, P' ρ → EnvFitsW w (sEnc) ρ → (ρ.get (auxVar M.fSort (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B)) ∧
        True ∧
        GsOK M.fSort (2 * q + 6) j B (2 * j) (ShiftedVp j j j) (ShiftedRecOK ℓ)
          ((compilePureAuxExpr M ctxE).eval ρ) ∧
        ShiftedVp j j j ((compilePureAuxExpr M vpE).eval ρ) ∧
        exprFitsW w (sEnc) (compilePureAuxExpr M hE) ρ ∧
        exprFitsW w (sEnc) (compilePureAuxExpr M ctxE) ρ ∧
        exprFitsW w (sEnc) (compilePureAuxExpr M pE) ρ ∧
        exprFitsW w (sEnc) (compilePureAuxExpr M vpE) ρ) →
      SessOK (I := sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
          (pos_of_ge64 hw64)) w (sEnc) Aop Wdop P'
        (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64)
          (compilePureAuxComp M (hk.reveal hE ctxE pE vpE)))
        (fun _ y => True ∧ ∀ ps, y.1 = some ps → ShiftedPsOK ℓ q ps) 800000 := by
    intro Γ' hE ctxE pE vpE P' hNo hPre
    let P'' : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ') → Prop :=
      fun ρ => P' ρ ∧ EnvFitsW w (sEnc) ρ
    have hCall := ckaShiftedRevealC_sessOK (hw0 := pos_of_ge64 hw64) (A := Aop) (P := P'') idOf B l (2 * q + 6)
      hw64 hPt (fits_mono (Nat.le_add_right l 2) hL2Fit) hEp1Fit hWqCr hE ctxE pE vpE
      (Qh := fun _ _ => True)
      (Qvp := fun _ vp => ShiftedVp j j j vp)
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := sEnc) M hE hNo.1 (P := P'')
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.1) (fun _ _ _ => trivial))
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := sEnc) M pE hNo.2.2.1 (P := P'')
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.1) (fun _ _ _ => trivial))
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (enc := sEnc) M vpE hNo.2.2.2 (P := P'')
        (Q := fun _ vp => ShiftedVp j j j vp)
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.2.2.2.2)
        (fun ρ hp _ => (hPre ρ hp.1 hp.2).2.2.2.1))
      (fun _ vp _ hvp => Nat.le_trans hvp.tc_le hjLeCap)
    refine sessOK_conseq_env hCall (fun _ _ _ _ ⟨hps, _⟩ => ⟨trivial, fun ps hEq => ?_⟩) (by norm_num)
    obtain ⟨vp, hvp, ⟨_, _, hvs, hvr, _, htc⟩⟩ := hps ps hEq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [htc]; exact Nat.le_trans hvp.tc_le hjLe4
    · intro k hk; rw [hvr]; rw [htc] at hk; exact hvp.vr_above k hk
    · intro ss hss; rw [hvs] at hss; exact Nat.lt_of_le_of_lt (hvp.vs_le ss hss) hjLt60
    · intro k _ rck ri sk hk; rw [hvr] at hk; exact hvp.vr_nat k (rck, (ri, sk)) hk
    · rw [hvr, htc]; exact Nat.le_trans hvp.vr_sum (mul_maxForwardJumps_le hj)
  have hMain := implECDFShiftedPaperGen_sessOK (I := ckaTargetIface ℓ Pt)
    (hw0 := pos_of_ge64 hw64) (enc := sEnc) (A := Aop) (Wd := Wdop)
    M (decide (Δcka = 0)) hk (q + 1) l (2 + Δcka) (qep_c + 1) maxForwardJumps tStar cfg π
    (RrOK := ShiftedRrOK ℓ n) (PsOK := ShiftedPsOK ℓ q)
    hwf hwf1 hwf.fit2 hwf.fitL1 hEpFit hEp2Fit hEpDFit hQep1Fit htStarFit
    (fit_maxAccSkip_succ hw64 hq) le_rfl hPiTL hQepCap hlCap (idx_succ_le_maxAcc hj)
    (fun _ _ _ _ _ _ _ hm hct => ⟨hm, hct⟩) hSendHk hRecvHk hRecvOps hInjFull hChallOK hChallMsg hReveal
    (fun es0 res hpost =>
      let h := recvOutPost_imp_shifted (es0 := es0) (res := res) hq hpost
      ⟨h.1, h.2, trivial⟩)
    (shiftedStepWork_send_le ℓ n q) (shiftedStepWork_chall_le ℓ n q) (shiftedStepWork_dl_le ℓ n hj)
    (shiftedStepWork_ij_le ℓ n hj) (shiftedStepWork_cr_le ℓ n q) (shiftedStepWork_df_le ℓ n hj)
  dsimp only [R, redCKAAuthDFShiftedPaperGenProg]
  refine hMain.conseq (fun ρ hp => ⟨hp.2.2, hp.1, trivial, ?_⟩) (fun _ y _ hy => ⟨?_, hy.2.1⟩) le_rfl
  · rw [hp.2.1]
    rcases qVal with (((((_ | _) | _) | _) | _) | _) <;> exact hqPayload
  · rcases y with ⟨(((((_ | _) | _) | _) | _) | _), _⟩ <;> exact hy.1

/-- **`KitSessTriple` for `compilePureAuxRed … (redCKAAuthDFShiftedPaperGenProg …)`** at
`(outerDFXI ℓ q, outerDFXS ℓ n q, outerDFXF)`. Simultaneously closes BOTH `B_cka2`
(`redCKAAuthDFShiftedDir2PaperProg`: `Δcka = 0, tStarH = 0, l = t - 1`) and `B_cka3`
(`redCKAAuthDFShiftedPaperProg`: `Δcka = 1, tStarH = t, l = t - 2`) with **zero `RAMWidthOK`
dependence** (only `hSlot`), so it holds across all `q ≤ 2 ^ 24` at Regime A (`w = 64, n = 2 ^ 20`)
and all `q ≤ 2 ^ 30` at Regime B (`w = 192, n = 2 ^ 130`). -/
theorem ckaShifted_kitSessTriple {Δcka qep_c l tStarH tStar : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hq : q < 2 ^ 40) (hΔ : Δcka ≤ 2) (hqep : qep_c ≤ q + 4)
    (hl : l ≤ 2 * q + 6) (htStarH : tStarH ≤ 2 * q + 6) (htStar : tStar ≤ 2 * q + 6)
    (hSlot : 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) < 2 ^ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hfin : GsuppFiniteAll
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ge64 hw64))
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap))
    (idOf : Party → IdentityKey) :
    let B := (q + 1) * (maxForwardJumps + 1)
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B ($ᵗ (BitVec 256))
    let R := redCKAAuthDFShiftedPaperGenProg (q + 1) B Δcka (qep_c + 1) maxForwardJumps l tStarH tStar
    KitSessTriple hw64 hw192 hfin
      (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
      (ShiftedReach ℓ q Pt idOf)
      (outerDFQinOf Pt ℓ w n)
      (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
      q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF := by
  intro B M R
  have hOps := shiftedCkaOpCerts_concrete hw64 hw192 hℓ hq hSlot hPt hfin idOf
  have hWqCr := ckaOpCap_query_le_800000 (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw64 hw192 hfin .corr
  have hBv : (sessDynKit hw64 hw192 RAMMacros.none hfin
      (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W.s
      (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ 6 := le_rfl
  refine
    { reachVal := fun k st hk hR => shiftedReach_valFitsW hw64 hℓ hq hPt idOf k st hk hR, init := ?_, handle := ?_,
      fin := ?_ }
  · -- `init`: `560000 + 58300006 = 58860006 ≤ outerDFXI ℓ q`
    have hInitEs := initCKAShiftedEStateC_sessOK (Γ := [.unit]) idOf B B l hw64 hPt hOps hBv hWqCr (.bool false)
      (P := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h)
      ((liftReE_bool _ false) <~T le_rfl)
    have hCoreInit := redCKAAuthDFShiftedPaperGenProg_init_sessOK (L := q + 1) (B := B)
      (Δcka := Δcka) (qep := qep_c + 1) (maxSkip := maxForwardJumps) (l := l) (tStarH := tStarH)
      (tStar := tStar) idOf hInitEs
    have hFullInit := ckaDFCompilePureAuxRed_init_sessOK C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) idOf M.opMacro M.sampMacro M.queryMacro R
      (Pin := fun _ => True)
      (Qout := fun y => ShiftedReach ℓ q Pt idOf q y.2)
      (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
        hw64 hw192 RAMMacros.none idOf hfin _)
      hCoreInit
      (fun es hes => by
        refine ⟨le_rfl, rfl, ?_⟩
        rw [Nat.sub_self]
        exact gsOK_of_initCkaShiftedEsPost hes
          (fun v hvs htc ⟨rs, hvr, hrs⟩ =>
            { tc_le := by rw [htc]
              vs_le := fun _ h => by rw [hvs] at h; nomatch h
              vr_above := fun k hk => by
                rw [htc] at hk
                have hne : (k == 0) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hk)
                rw [hvr k, hne]
                rfl
              vr_nat := fun k rs0 hk => by
                rw [hvr k] at hk
                by_cases hk0 : k = 0
                · simp only [hk0, beq_self_eq_true, ↓reduceIte] at hk
                  cases Option.some.inj hk
                  exact ⟨by rw [hrs.1]; norm_num, fun _ he => by rw [hrs.2] at he; nomatch he⟩
                · have hne : (k == 0) = false := beq_eq_false_iff_ne.mpr hk0
                  rw [hne] at hk; nomatch hk
              vr_sum := by
                rw [htc]
                dsimp only [vrSkippedSum, List.range, List.range.loop, List.map, List.sum]
                rcases rs with ⟨rck, ri, sk⟩
                have h0 := hvr 0
                have hsk : sk = [] := hrs.2
                dsimp only [vrSkippedAt]
                simp only [beq_self_eq_true, ↓reduceIte] at h0
                rw [h0]
                dsimp only [List.foldr]
                rw [hsk]
                exact Nat.zero_le _ })
          (fun v ⟨ss, hvs, hss⟩ htc hvr =>
            { tc_le := by rw [htc]
              vs_le := fun ss' h => by rw [hvs] at h; cases Option.some.inj h; rw [hss]
              vr_above := fun k _ => hvr k
              vr_nat := fun k _ hk => by rw [hvr k] at hk; nomatch hk
              vr_sum := by
                rw [htc]
                dsimp only [vrSkippedSum, List.range, List.range.loop, List.map, List.sum, vrSkippedAt]
                rw [hvr 0]
                exact le_rfl }))
    exact hFullInit <~
      ((by
        omega : 560000 + (0 + (6 + 2 * 800000 + (6 * (0 + 3100000 + 6350000) + 2 * 0 + 2 * 0))) ≤
        58860006).trans (shiftedInitWork_le_outerDFXI ℓ q))
  · -- `handle` at remaining fuel `k < q` (`j = q - (k + 1) < q`, `q - k = j + 1`)
    intro k hk qt hqt
    let j := q - (k + 1)
    have hj : j < q := by omega
    have hj1 : q - k = j + 1 := by omega
    have hCoreH := ckaShifted_handle_core_sessOK (Δcka := Δcka) (qep_c := qep_c)
      (l := l) (tStarH := tStarH) (tStar := tStar) (j := j)
      hw64 hw192 hℓ hq hΔ hqep hl htStarH htStar hj hSlot hPt hfin idOf
      (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc qt))
      (outerDFQinOf_imp_shiftedQueryPayloadOK qt hqt)
    have hFullH := ckaDFCompilePureAuxRed_handle_sessOK C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) (hw0 := pos_of_ge64 hw64) idOf M.opMacro M.sampMacro M.queryMacro R
      (Pst := fun es =>
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) j B (2 * j) (ShiftedVp j j j) (ShiftedRecOK ℓ) es.1)
      (q := (fig8SmCodecDF ℓ Pt).qenc qt)
      (Qc := fun _ y =>
        ShiftedRawOutOK ℓ n q Pt y.1 ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 6) (j + 1) B (2 * (j + 1))
          (ShiftedVp (j + 1) (j + 1) (j + 1)) (ShiftedRecOK ℓ) y.2.1)
      (Qout := fun v => ShiftedReach ℓ q Pt idOf k v.2 ∧
        (Fig8DFRMatch qt v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1))
      hCoreH
      (fun _ r es' _ ⟨hOut, hGs'⟩ =>
        ⟨⟨Nat.le_of_lt hk, rfl, by dsimp only; rw [hj1]; exact hGs'⟩,
          shiftedRawOutOK_imp_match_and_outBound hq hPt qt r hOut⟩)
    exact hFullH.conseq (fun ρ ⟨⟨_, haux, hGs⟩, hqenc⟩ => ⟨hGs, haux, hqenc⟩) (fun _ _ _ h => h)
      (shiftedStepWork_le_outerDFXS ℓ n q)
  · -- `fin`: `0 ≤ outerDFXF`
    intro k _
    have hFin := compileCkaDF_shifted_finish_sessOK (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := pos_of_ge64 hw64)
      (A := ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin
        (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ge64 hw64) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
      idOf B (q + 1) B Δcka (qep_c + 1) maxForwardJumps l tStarH tStar
      (fits_of_lt64 hw64 (by norm_num))
      (fits_of_lt64 hw64 (by omega))
      (fits_of_lt64 hw64 (by omega))
      (fits_of_lt64 hw64 (by omega))
      (fits_of_lt64 hw64 (by omega))
      (Pst := fun _ => True)
    exact hFin.conseq (fun ρ hR => ⟨trivial, hR.2.1⟩) (fun _ _ _ h => h) (Nat.zero_le outerDFXF)

end ShiftedEngineTriple

/-! ## §5. Clamped `DFPkgCka` & `SessAdvUnliftSimHoles` (`#54` CLOSED) -/

section Leaf54Exports

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q : ℕ}

private theorem ptLen_le_512_of_eq {Pt : Type} [BitCodec Pt]
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
  obtain ⟨k, hk, h⟩ := hPtF
  exact fun p => (h p).le.trans hk

/-- **`DFPkgCka` for clamped `B_cka2`** (`(some (t - 2), t)`, `t ∈ Ico 2 (qep + 3)`, `#54`). -/
noncomputable def dfPkg_B_cka2
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) : DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q
      (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka
        (some (t - 2)) t) := by
  have hw0 := pos_of_ge64 hWin.1
  have hfin : GsuppFiniteAll (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) :=
    cka_gsuppFiniteAll_opCap (capChal := ckaPrngAnsCap) (capMax := outerPrimCap ℓ) hLaw
      (sessOpAnsCap_le_primCap ℓ) (by dsimp only [ckaPrngAnsCap, outerPrimCap]; omega)
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)
  have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have h512 := ptLen_le_512_of_eq hPtF
  exact dfSimPkg_B_cka2_of_kitTriple C K idA idB Dh encPt encT decT lam hWin hℓ hW hfin
    (ckaSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap) t ht (fun qep_c hqep _ hlt =>
      ⟨ShiftedReach ℓ q Pt (idsOf idA idB),
        ckaShifted_kitSessTriple (Δcka := 0) (qep_c := qep_c) (l := t - 1) (tStarH := 0)
          (tStar := t) hWin.1 hWin.2 hℓ (by omega) (by decide) hqep (by omega) (by omega)
          (by omega) hSlot h512 hfin (idsOf idA idB)⟩)

/-- **`DFPkgCka` for clamped `B_cka3`** (`(some (t - 3), t)`, `t ∈ Ico 3 (qep + 3)`, `#54`). -/
noncomputable def dfPkg_B_cka3
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) : DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q
      (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka
        (some (t - 3)) t) := by
  have hw0 := pos_of_ge64 hWin.1
  have hfin : GsuppFiniteAll (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) :=
    cka_gsuppFiniteAll_opCap (capChal := ckaPrngAnsCap) (capMax := outerPrimCap ℓ) hLaw
      (sessOpAnsCap_le_primCap ℓ) (by dsimp only [ckaPrngAnsCap, outerPrimCap]; omega)
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)
  have hSlot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have h512 := ptLen_le_512_of_eq hPtF
  exact dfSimPkg_B_cka3_of_kitTriple C K idA idB Dh encPt encT decT lam hWin hℓ hW hfin
    (ckaSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap) t ht (fun qep_c hqep _ hlt =>
      ⟨ShiftedReach ℓ q Pt (idsOf idA idB),
        ckaShifted_kitSessTriple (Δcka := 1) (qep_c := qep_c) (l := t - 2) (tStarH := t)
          (tStar := t) hWin.1 hWin.2 hℓ (by omega) (by decide) hqep (by omega) (by omega)
          (by omega) hSlot h512 hfin (idsOf idA idB)⟩)

end Leaf54Exports

end Computational.Proofs.WordRAM.Session.OuterDFCkaPkg
