/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst  -- proof-setup: allow-public-import DFPkgCka, OuterDFBudgetOK, outerDFParamsAt, outerDFParams, and SessAdvUnliftSimHoles appear in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.WordRAM.Session.ChallSimDFInst
import Computational.Proofs.WordRAM.Session.ChallSimPkgInst
import Computational.Proofs.WordRAM.Session.OuterDFCkaSendWitness
import Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.WordRAM.Session.OuterDFSimHCost

/-!
# `#57` (`SESS-ODF-7`, `B_cka_u`) Zero-Residual Concrete Instantiation (`OuterDFCkaUPkg`)

**Not trusted.** Closes leaf **`#57` (`SESS-ODF-7`, `B_cka_u`)** with **zero residual assumptions**
(satisfying SAUD-6 Check-9):

1. **Zero-residual `CkaOpCerts` & `StartRecvOpCerts`**: instantiated concretely via
   `OuterDFCkaSendWitness.ckaOpCerts_opCap` on `ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap`
   and `ckaSessQueryCode_opCap`.
2. **Complete `init`, 6-arm `handle`, and `finish` `SessOK` assembly** on
   `redCKAAuthDFPaperBucketAtomicProg` (`compileCkaDFAtomic` over
   `redCKAAuthDFPaperBucketProgGen (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps tL par`), uniting:
   * `initCKAEStateC_gsOK_sessOK` + `redCKAAuthDFPaperBucketProgGen_init_sessOK` (`≤ 64,000,000`),
   * `sendHooksSOK_of_certs` (`OuterDFCkaSendWitness`) + `recvHooksSOK_of_certs` +
     `recvOpSOK_of_certs` + `deliverEC_sessOK` / `injectEC_sessOK` / `deliverForgeEC_sessOK`
     (`OuterDFEngineRecvSOK`) + `ckaRevealC_sessOK` (`OuterDFCkaHooksSOK`) wired into
     `redCKAAuthDFPaperBucketProgGen_handle_sessOK` (`OuterDFEngineSendSOK`),
   * `compileCkaDF_bucket_finish_sessOK` (`0` dynamic work).
3. **Top-level exports**:
   * `B_cka_u_pkg` / `B_cka_u_pkg_ruled` (`DFPkgCka`),
   * `B_cka_u_unliftSimHoles` / `B_cka_u_unliftSimHoles_ruled` (`SessAdvUnliftSimHoles` directly on
     `(OuterDFSliceInst.outerDFParams …).B_cka_u tL par`).

LEAVES: #57 SESS-ODF-7 (`B_cka_u`) — no `sorry`, no axioms beyond `[propext, Classical.choice, Quot.sound]`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASort DHFun ckaHdrCtTy ckaPsTy ckaRrTy ckaSMCodecDF)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (Mode bucketParPaperAuthCfgEC ckaCommitC ckaEsTy ckaFsRecvC
  ckaHsTy ckaRevealC ckaVpTy healEpoch hooksCKABucketParPaperC initCKAEStateC
  redCKAAuthDFPaperBucketProgGen)
open CryptoGames.SM.Engine (cGsTy cRecTy deliverEC deliverForgeEC esG esH injectEC vpMk)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif CKATag Comp CostedReduction Env Expr IdKey Iface PlainT PtT Ty
  UniformSamplerTag Var atomicFig8Ops atomicPureOps atomicSessionOps atomicSig boolToParty ckaStT
  ckaTargetIface fig8CtOfV fig8CtT fig8CtV fig8SmCodecDF fsRecvStT fsSendStT lctOfV lctT lctV
  lpubOfV lpubT lpubV partyToBool)

namespace Computational.Proofs.WordRAM.Session.OuterDFCkaUPkg

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar guardRed mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaOpMacro
  ckaPureAuxBundle compileCkaDFAtomic fSortCKA fig8CkaOpsShallow fig8SplitIn fig8SrcRDFT)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (redCKAAuthDFPaperBucketAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampSessionCostedReductionFamily_of_gt
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductions dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChallSimDFInst (outerDFBudgetOK_ruled)
open Computational.Proofs.WordRAM.Session.ChallSimPkgInst (regimeA_hW regimeB_hW)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8CtOfV_fig8CtV lpubOfV_lpubV)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFQueryFit sessQueryMaxF8
  sessSendMaxF8 sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal adaptRDFVal
  ckaDFCompilePureAuxRed_handle_sessOK ckaDFCompilePureAuxRed_init_sessOK encode_lctOfV_len_eq
  encode_lpubOfV_len_eq fig8AdaptRDF_match_and_outBound fig8DFROutBound_arm0_of_ctLen
  fig8DFROutBound_arm1_accepted_none fig8DFROutBound_arm1_accepted_some
  fig8DFROutBound_arm1_rejected fig8DFROutBound_arm2_of_skippedSum fig8SplitIn_sessOK_sessDynKit
  sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK (CkaOpCerts ckaCommitC_sessOK
  ckaFsRecvC_sessOK ckaRevealC_sessOK liftReC_ckaSamp_kc liftReC_ckaSamp_kr liftReE_ckaOp
  psSameShapeAsVp vpSameShape)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaSrcSig ckaTagTightXQ)
open Computational.Proofs.WordRAM.Session.OuterDFCkaSendWitness (ckaBfsRecvOpCap
  ckaBfsRecvOpCap_le_of_queryMaxF8 ckaBfsSendOpCap ckaBstartSendOpCap ckaBucketVpInv ckaFsRecvPost
  ckaFsRecvPre ckaFsSendPost ckaFsSendPre ckaOpCerts_opCap ckaRsInitPost
  ckaSessQueryCode_opCap_chal_le ckaSendCtOK ckaSendMsgOK ckaSsInitPost fitsBytesHead_of_ramWidthOK
  primQueryBnd_cka_opCap sendHooksSOK_of_certs sessOpByteCap sessOpByteCap_eq sessSendByteCap)
open Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket (admissibleLastLeakGuesses_some_add_le
  bucketParPaperAuthCfgEC_injectFullE_sessOK ckaSrcIface compileCkaDF_bucket_finish_sessOK
  fits_small hooksCKABucketParPaperC_startRecv_sessOK isNoOpE liftReE_compilePureAuxExpr_noOp
  redCKAAuthDFPaperBucketProgGen_init_sessOK startRecvAnsPost)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg Fig8DFROutBound dummyFig8SmDFRed_dfSimPkg valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit GsOK gsOK_init)
open Computational.Proofs.WordRAM.Session.OuterDFEngineRecvSOK (RecvHooksSOK RecvOpSOK
  deliverEC_sessOK deliverForgeEC_sessOK injectEC_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFEngineSendSOK (SendHooksSOK ckaDFQueryTy
  redCKAAuthDFPaperBucketProgGen_handle_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_bind_ok liftReC_ite
  liftReC_ret_eq liftReE_bool liftReE_fst liftReE_nat liftReE_nil liftReE_none liftReE_pair
  liftReE_snd liftReE_some liftReE_tconst liftReE_unit liftReE_var)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimQueryBnd eqEExpr_ok
  eqMExpr_ok eqPtExpr_ok fits_const_le fits_mono optBytesLen)
open Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK (pureAux_of_noOps)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (v1SessionRedsHaltedClamped_B_cka_u_redOps)
open Computational.Proofs.WordRAM.Session.OuterDFSimHCost (outerDFHCost_B_cka_u)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (DFPkgCka OuterDFBudgetOK
  outerDFInst_B_cka_u outerDFParamsAt outerDFQinOf outerDFQinOf_hQin outerDF_qMaxFit)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFParams outerDFTD outerDFTS
  outerDFXF outerDFXI outerDFXS outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  ckaSessQueryCode_opCap cka_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


/-! ## §1. Budgets, Arithmetic Slack, & Word-Fit Helpers -/

/-- Closed `init` dynamic work ceiling for `B_cka_u` (`64,000,000 ≤ outerDFXI ℓ q`). -/
@[expose] def ckaUXInit : ℕ := 64000000

/-- Closed per-query `handle` dynamic work ceiling for `B_cka_u`
(`500 * n + 200,000 * ℓ + 200,000,000 * (q + 2) + 160,000,000,000 ≤ outerDFXS ℓ n q`). -/
@[expose] def ckaUXStep (ℓ n q : ℕ) : ℕ := 500 * n + 200000 * ℓ + 200000000 * (q + 2) + 160000000000

/-- `ckaUXInit ≤ outerDFXI ℓ q` (`> 134×` margin even at `ℓ = q = 0`). -/
theorem ckaUXInit_le_outerDFXI (ℓ q : ℕ) : ckaUXInit ≤ outerDFXI ℓ q := by
  dsimp only [ckaUXInit, outerDFXI]
  have h0 : 64000000 ≤ 2 ^ 32 * (0 + 2) := by norm_num
  exact h0.trans ((Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_add_left _ _))

/-- `ckaUXStep ℓ n q ≤ outerDFXS ℓ n q` (`100 * n` wire slack, `> 5×` `ℓ` slack, `> 21×` `q` slack). -/
theorem ckaUXStep_le_outerDFXS (ℓ n q : ℕ) : ckaUXStep ℓ n q ≤ outerDFXS ℓ n q := by
  dsimp only [ckaUXStep, outerDFXS]
  have hn : 500 * n ≤ 600 * n := Nat.mul_le_mul_right n (by decide)
  have hℓ : 200000 * ℓ ≤ 2 ^ 20 * ℓ := Nat.mul_le_mul_right ℓ (by norm_num)
  have hq : 200000000 * (q + 2) + 160000000000 ≤ 2 ^ 42 * (q + 2) := by
    have hpow : (2 : ℕ) ^ 42 = 4398046511104 := by norm_num
    rw [hpow]; omega
  rw [Nat.add_assoc (500 * n + 200000 * ℓ)]
  exact Nat.add_le_add (Nat.add_le_add hn hℓ) hq

private theorem ckaU_handle_budget_le_aux {ℓ n q k Bfr : ℕ} (hk : k < q)
    (hBfr : Bfr ≤ 489 * n + 64000 * ℓ + 158100000000) : max (max (max
          (max (ckaBstartSendOpCap + max 65000 (ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ)))
            (2 * k * (3250000 + 44000000) + (25550000 + Bfr) + 1550000 + 310000000))
          (2 * k * (3250000 + 44000000) + (25550000 + Bfr) + max 1550000 0))
        (0 + (0 + 0) + 800000))
      (2 * (2 * k * (3250000 + 44000000)) + 3250000 + (25550000 + Bfr) + max 1550000 0) ≤
    ckaUXStep ℓ n q := by
  have hm0 : max 1550000 0 = 1550000 := by decide
  rw [hm0]
  dsimp only [ckaUXStep, ckaBstartSendOpCap, ckaBfsSendOpCap, sessSendByteCap]
  refine Nat.max_le.2 ⟨Nat.max_le.2 ⟨Nat.max_le.2 ⟨Nat.max_le.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · refine (Nat.add_le_add_left (Nat.max_le.2 ⟨?_, le_rfl⟩) _).trans ?_
    · omega
    · omega
  · omega
  · omega
  · omega
  · omega

private theorem ckaU_handle_budget_le {ℓ w n q k : ℕ} (hw64 : 64 ≤ w) (hk : k < q) :
    let serB := sessQueryMaxF8 ℓ n / 9
    max
      (max (max (max (ckaBstartSendOpCap + max 65000 (ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ)))
            (2 * k * (3250000 + 44000000) + (25550000 + ckaBfsRecvOpCap ℓ w serB) + 1550000 + 310000000))
          (2 * k * (3250000 + 44000000) + (25550000 + ckaBfsRecvOpCap ℓ w serB) + max 1550000 0))
        (0 + (0 + 0) + 800000))
      (2 * (2 * k * (3250000 + 44000000)) + 3250000 + (25550000 + ckaBfsRecvOpCap ℓ w serB) + max 1550000 0) ≤
    ckaUXStep ℓ n q :=
  ckaU_handle_budget_le_aux hk
    (ckaBfsRecvOpCap_le_of_queryMaxF8 (ℓ := ℓ) (w := w) (serB := sessQueryMaxF8 ℓ n / 9) (n := n)
      hw64 (by
        dsimp only [sessQueryMaxF8]
        have : (2 : ℕ) ^ 22 = 4194304 := by norm_num
        omega))

private theorem engineWordFit_cka_u {w q qep_c k : ℕ} (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hqep : qep_c ≤ q + 4) (hk : k < q) : EngineWordFit w (q + 1) (2 + 1) (qep_c + 1) maxForwardJumps 0 0
      (2 * q + 4) k ((q + 1) * (maxForwardJumps + 1)) (2 * k + 2) := by
  have hmf : maxForwardJumps = 25000 := rfl
  refine
    { fit2 := fits_const_le hw64 (by norm_num), fitL1 := fits_const_le hw64 (by omega),
      fitEpDelta := fits_const_le hw64 (by omega)
      fitQep1 := fits_const_le hw64 (by omega)
      fitMaxAccSkip := fits_const_le hw64 (by rw [hmf]; omega)
      fitIdx1 := fits_const_le hw64 (by omega)
      fitUsed1 := fits_const_le hw64 (by omega)
      fitLShift := fits_const_le hw64 (by norm_num)
      fitTStar := fits_const_le hw64 (by norm_num) }

private theorem sendHooksSOK_mono_post {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI
      (Computational.Proofs.WordRAM.Session.Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI
        (Computational.Proofs.WordRAM.Session.Fig8Compile.sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {B0 : ℕ} {idOf : Party → IdentityKey} {I₁ : ReductionDsl.Iface (ckaSrcSig ℓ Pt) (unifSpec + W)}
    (M : PureAuxBundle (ckaSrcSig ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) (.prod IdKey IdKey))
    (hk : CryptoGames.SM.Engine.HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) I₁
      (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) ckaHsTy)
    {AuxOK HsOK CtxOK VpPre VpMid VpPost VpPost' MsgOK CtOK} {epCap BstartSend BfsSend BdefE : ℕ}
    (h : SendHooksSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      AuxOK HsOK CtxOK VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    (hImp : ∀ v, VpPost v → VpPost' v) : SendHooksSOK (I := I) (hw0 := hw0) (enc := enc) (A := A) (Wd := Wd) M hk
      AuxOK HsOK CtxOK VpPre VpMid VpPost' MsgOK CtOK epCap BstartSend BfsSend BdefE where
  vpPre_mid := h.vpPre_mid
  vpMid_post v hv := hImp v (h.vpMid_post v hv)
  vpPre_tcur := h.vpPre_tcur
  vpMid_tcur := h.vpMid_tcur
  startSend_ok := h.startSend_ok
  fsSend_ok {Γ} hE ctxE pE tE ssE hdrE mE pairE s1E {P} hNo hPre :=
    (h.fsSend_ok (Γ := Γ) hE ctxE pE tE ssE hdrE mE pairE s1E (P := P) hNo hPre).conseq (fun _ hp => hp)
      (fun _ _ _ ⟨hHs, hPost⟩ =>
        ⟨hHs, fun v' ct hEq => ⟨hImp _ (hPost v' ct hEq).1, (hPost v' ct hEq).2⟩⟩)
      le_rfl
  defaultE_ok := h.defaultE_ok

/-! ## §2. Payload, Record, Output, & Query Invariants -/

/-- Incoming header+ciphertext wire invariant (`ep < 2 ^ 60`, `idx < 2 ^ 60`, `wire.length ≤ serB`). -/
private def ckaHdrCtOK {ℓ : ℕ} {Pt : Type} (serB : ℕ)
    (hc : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  hc.1.1 < 2 ^ 60 ∧ hc.2.1 < 2 ^ 60 ∧ hc.2.2.1.1.length ≤ serB

/-- `inTransit` record invariant: recorded by `.tr` with bounded `(pq, addr)` and wire ciphertext. -/
private def ckaRecOK (ℓ : ℕ) {Pt : Type}
    (r : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (cRecTy (KC := BitVec 256) (Γ := CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (CCoins := BitVec 256) (T := Pt) (I := Pt) (KR := BitVec 256) (RSt := BitVec 256)
        (K := BitVec 256) (SS := RatchetSenderState (BitVec 256))
        (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (M := LibsignalMsgPublicPart × Plain ℓ)
        (E := ℕ × LibsignalCiphertextWithSalt32))).denote) : Prop :=
  ckaSendMsgOK (sessSendByteCap ℓ) (sessSendByteCap ℓ) r.2.1 ∧
  ckaSendCtOK (sessOpByteCap ℓ) r.2.2

/-- Accepted message header byte-sum invariant from `fsReceive`. -/
private def ckaOutMsgOK {ℓ : ℕ} {Pt : Type} (serB : ℕ) (_t' _i' : ℕ)
    (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) : Prop :=
  m.1.2.1.length + optBytesLen m.1.2.2.2 ≤ serB + 8

/-- Receive-handler output invariant (`deliverEC`, `injectEC`, `deliverForgeEC`). -/
private def ckaRrOK {ℓ : ℕ} {Pt : Type} (epCap maxAccCap serB : ℕ) :
    (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (ckaRrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ)
        (ℕ × LibsignalCiphertextWithSalt32))).denote → Prop
  | .inl () => True
  | .inr (t', i', mOut) =>
      t' ≤ epCap ∧ i' ≤ maxAccCap ∧ ∀ m', mOut = some m' → ckaOutMsgOK serB t' i' m'

/-- Revealed party-state invariant from `ckaRevealC`. -/
private def ckaPsOK {ℓ : ℕ} {Pt : Type} (q : ℕ)
    (ps : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ)
        (ℕ × LibsignalCiphertextWithSalt32))).denote) : Prop :=
  ∃ vp, ckaBucketVpInv q q (q * 25000) vp ∧ psSameShapeAsVp ps vp

/-- Source-level 6-arm query invariant implied by `outerDFQinOf Pt ℓ w n`. -/
private def ckaDFQueryOK (ℓ n : ℕ) {Pt : Type} :
    (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (ckaDFQueryTy ℓ Pt)).denote → Prop
  | .inl (.inl (.inl (.inl (.inl x)))) =>
      ckaSendMsgOK (sessSendByteCap ℓ) (sessSendByteCap ℓ) x.2.1
  | .inl (.inl (.inl (.inl (.inr _)))) => True
  | .inl (.inl (.inl (.inr x))) => ckaHdrCtOK (sessQueryMaxF8 ℓ n / 9) x.2
  | .inl (.inl (.inr x)) => ckaHdrCtOK (sessQueryMaxF8 ℓ n / 9) x.2
  | .inl (.inr _) => True
  | .inr x =>
      ckaHdrCtOK (sessQueryMaxF8 ℓ n / 9) x.2.1 ∧
      ckaHdrCtOK (sessQueryMaxF8 ℓ n / 9) x.2.2

private theorem encode_sum_inl_len {α β : Type} [BitCodec α] [BitCodec β] (a : α) :
    (BitCodec.encode (Sum.inl a : α ⊕ β)).length = (BitCodec.encode a).length + 1 := by
  simp [BitCodec.encode]

private theorem encode_sum_inr_len {α β : Type} [BitCodec α] [BitCodec β] (b : β) :
    (BitCodec.encode (Sum.inr b : α ⊕ β)).length = (BitCodec.encode b).length + 1 := by
  simp [BitCodec.encode]

private theorem encode_prod_len {α β : Type} [BitCodec α] [BitCodec β] (a : α) (b : β) :
    (BitCodec.encode (a, b)).length = (BitCodec.encode a).length + (BitCodec.encode b).length := by
  simp [BitCodec.encode]

private theorem ckaHdrCtOK_of_fig8Ct {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {B : ℕ}
    (c : CryptoGames.Ratchet.LibsignalSim.Fig8C Pt)
    (h60 : natFieldsFit 60 (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtV (ℓ := ℓ) (Pt := Pt)) c)
    (hlen : (BitCodec.encode c).length ≤ B) :
    ckaHdrCtOK (ℓ := ℓ) (Pt := Pt) (B / 9) (fig8CtV (ℓ := ℓ) (Pt := Pt) c) := by
  rcases c with ⟨⟨ep, t?⟩, lct⟩
  have hEq : fig8CtOfV (ℓ := ℓ) (Pt := Pt) (fig8CtV ((ep, t?), lct)) = ((ep, t?), lct) :=
    fig8CtOfV_fig8CtV ((ep, t?), lct)
  generalize hv : lctV (ℓ := ℓ) (Pt := Pt) lct = lv
  rcases lv with ⟨(idx : ℕ), ⟨(ct : Bytes), tag⟩, salt⟩
  have hlctEq : lctOfV (ℓ := ℓ) (Pt := Pt) (idx, ((ct, tag), salt)) = lct := by
    have h2 : lctOfV (ℓ := ℓ) (Pt := Pt) (lctV lct) = lct := congrArg Prod.snd hEq
    rw [hv] at h2; exact h2
  have hcLen : (BitCodec.encode ((ep, t?), lct)).length =
      (BitCodec.encode (ep, t?)).length + (BitCodec.encode lct).length :=
    encode_prod_len (ep, t?) lct
  have hlctLen : (BitCodec.encode lct).length = (BitCodec.encode idx).length + (9 * ct.length + 1) + 320 := by
    rw [← hlctEq]; exact encode_lctOfV_len_eq idx ct tag salt
  dsimp only [fig8CtV, natFieldsFit] at h60 ⊢
  rw [hv] at h60 ⊢
  refine ⟨h60.1.1, h60.2.1, ?_⟩
  dsimp only
  omega

/-- `outerDFQinOf Pt ℓ w n t` implies `ckaDFQueryOK ℓ n (adaptQDFVal (qenc t))`. -/
private theorem ckaDFQueryOK_of_outerDFQinOf {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (t : (Fig8DFG Pt ℓ).Domain) (ht : outerDFQinOf Pt ℓ w n t) :
    ckaDFQueryOK ℓ n (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc t)) := by
  obtain ⟨_, hfit, h60⟩ := ht
  rcases t with (((((⟨p, ⟨pub, plain⟩, r⟩ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _) | ⟨p, c1, c2⟩)
  · -- `.tr`
    dsimp only [fig8DFQueryFit] at hfit
    simp only [encode_sum_inl_len, encode_prod_len] at hfit
    have hpubEq : lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV pub) = pub := lpubOfV_lpubV pub
    generalize hv : lpubV (ℓ := ℓ) (Pt := Pt) pub = pv
    rcases pv with ⟨pn, (pq : Bytes), salt, (addrs? : Option Bytes)⟩
    have h1 : lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pq, (salt, addrs?))) = pub := by rw [← hv]; exact hpubEq
    change ckaSendMsgOK (sessSendByteCap ℓ) (sessSendByteCap ℓ) (lpubV pub, plain)
    rw [hv]
    dsimp only [ckaSendMsgOK, sessSendByteCap, sessSendMaxF8] at hfit ⊢
    have hpow : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    rw [hpow, ← h1] at hfit
    cases addrs? with
    | none =>
      have hpLen := encode_lpubOfV_len_eq (ℓ := ℓ) (Pt := Pt) pn pq salt none
      dsimp only [optBytesLen] at hpLen hfit ⊢
      rw [hpLen] at hfit; omega
    | some ad =>
      have hpLen := encode_lpubOfV_len_eq (ℓ := ℓ) (Pt := Pt) pn pq salt (some ad)
      dsimp only [optBytesLen] at hpLen hfit ⊢
      rw [hpLen] at hfit; omega
  · trivial
  · -- `.dl`
    dsimp only [fig8DFQueryFit] at hfit
    simp only [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len] at hfit
    exact ckaHdrCtOK_of_fig8Ct c h60.2 (by omega)
  · -- `.ij`
    dsimp only [fig8DFQueryFit] at hfit
    simp only [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len] at hfit
    exact ckaHdrCtOK_of_fig8Ct c h60.2 (by omega)
  · trivial
  · -- `.df`
    dsimp only [fig8DFQueryFit] at hfit
    simp only [encode_sum_inr_len, encode_prod_len] at hfit
    exact ⟨ckaHdrCtOK_of_fig8Ct c1 h60.2.1 (by omega), ckaHdrCtOK_of_fig8Ct c2 h60.2.2 (by omega)⟩

private theorem outBound_of_handle_out {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (t : (Fig8DFG Pt ℓ).Domain) (r : (fig8SrcRDFT ℓ Pt).denote) (hout :
      let B0 := (q + 1) * (maxForwardJumps + 1)
      let serB := sessQueryMaxF8 ℓ n / 9
      match r with
      | .inl (.inl (.inl (.inl (.inl ct?)))) => ∀ hc, ct? = some hc → ckaSendCtOK (sessOpByteCap ℓ) hc
      | .inl (.inl (.inl (.inl (.inr ct?)))) => ct? = none
      | .inl (.inl (.inl (.inr rr?))) => ∀ rr, rr? = some rr → ckaRrOK (2 * q + 4) B0 serB rr
      | .inl (.inl (.inr rr?)) => ∀ rr, rr? = some rr → ckaRrOK (2 * q + 4) B0 serB rr
      | .inl (.inr ps?) => ∀ ps, ps? = some ps → ckaPsOK q ps
      | .inr rr? => ∀ rr, rr? = some rr → ckaRrOK (2 * q + 4) B0 serB rr) :
    Fig8DFRMatch t (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc t)) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
        (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc t)) := by
  have hmf : maxForwardJumps = 25000 := rfl
  have hbc := sessOpByteCap_eq ℓ
  have h32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have h60 : (2 : ℕ) ^ 60 = 1152921504606846976 := by norm_num
  have hq32' : 2 * (q + 1) + 25002 < 4294967296 := by rwa [h32] at hq32
  have hrrBound : ∀ rr, ckaRrOK (2 * q + 4) ((q + 1) * (maxForwardJumps + 1)) (sessQueryMaxF8 ℓ n / 9) rr →
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr))) := by
    intro rr hrr
    rcases rr with ⟨⟩ | ⟨(ep : ℕ), (i : ℕ), mOut⟩
    · exact fig8DFROutBound_arm1_rejected w n q
    · obtain ⟨hep, hi, hm⟩ := hrr
      have hep' : (ep : ℕ) ≤ 2 * q + 4 := hep
      have hi' : (i : ℕ) ≤ (q + 1) * 25001 := by rw [hmf] at hi; exact hi
      have hep60 : ep < 2 ^ 60 := by rw [h60]; omega
      have hi60 : i < 2 ^ 60 := by rw [h60]; nlinarith
      cases mOut with
      | none => exact fig8DFROutBound_arm1_accepted_none hep60 hi60
      | some pm =>
        rcases pm with ⟨⟨pn, (pq : Bytes), salt, (addrs? : Option Bytes)⟩, m⟩
        have hmOK := hm ((pn, (pq, (salt, addrs?))), m) rfl
        refine fig8DFROutBound_arm1_accepted_some hep60 hi60 ?_
        dsimp only [ckaOutMsgOK, sessQueryMaxF8] at hmOK
        have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
        have h25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
        rw [h22] at hmOK; rw [h25]
        cases addrs? with
        | none => dsimp only [optBytesLen] at hmOK ⊢; omega
        | some ad => dsimp only [optBytesLen] at hmOK ⊢; omega
  refine fig8AdaptRDF_match_and_outBound t r ?_ ?_ ?_ ?_ ?_ ?_
  · intro hc hr
    rw [hr] at hout
    rcases hc with ⟨⟨(ep : ℕ), t?⟩, (i : ℕ), ⟨(ct : Bytes), tag⟩, salt⟩
    have hout0 := hout _ rfl
    dsimp only [ckaSendCtOK] at hout0
    obtain ⟨hep, hi, hct⟩ := hout0
    exact fig8DFROutBound_arm0_of_ctLen t? hep hi hPt (by
      rw [hbc] at hct
      have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
      rw [h26]; omega)
  · intro hc hr
    rw [hr] at hout
    cases hout
  · intro rr hr; rw [hr] at hout; exact hrrBound rr (hout rr rfl)
  · intro rr hr; rw [hr] at hout; exact hrrBound rr (hout rr rfl)
  · intro ps hr
    rw [hr] at hout
    obtain ⟨vp, hvp, hsh⟩ := hout ps rfl
    rcases ps with ⟨p, rk, vs?, vrTbl, γv, cur?, (tc : ℕ)⟩
    rcases vp with ⟨vp_p, vp_rk, vp_vs, vp_vr, vp_γ, vp_cur, (vp_tc : ℕ)⟩
    dsimp only [psSameShapeAsVp] at hsh
    obtain ⟨_, _, hvsEq, hvrEq, _, htcEq⟩ := hsh
    subst hvsEq; subst hvrEq; subst htcEq
    dsimp only [ckaBucketVpInv] at hvp
    have htcLe : (tc : ℕ) ≤ q := hvp.1
    refine ⟨hvp.2.2.1, fig8DFROutBound_arm2_of_skippedSum hPt ?_ ?_ ?_ hvp.2.2.2.1 ?_⟩
    · intro ss hss
      have hle : (ss.2 : ℕ) ≤ q := hvp.2.1 ss hss
      exact Nat.lt_of_le_of_lt hle (by rw [h60]; omega)
    · exact htcLe.trans (by omega)
    · exact Nat.lt_of_le_of_lt htcLe (by rw [h60]; omega)
    · exact hvp.2.2.2.2.trans (Nat.mul_le_mul (Nat.le_add_right q 2) (by decide))
  · intro rr hr; rw [hr] at hout; exact hrrBound rr (hout rr rfl)

private theorem hQ_of_outBound {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    {α Y : Type} {P' : α → Prop} {Q : α → Y → Prop} {G : Y → Prop} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (t : (Fig8DFG Pt ℓ).Domain)
    (fst : Y → (fig8SrcRDFT ℓ Pt).denote) (mk : (fig8SrcRDFT ℓ Pt).denote → Y → Y) (hmk : ∀ y, mk (fst y) y = y)
    (hg : ∀ ρ y, Q ρ y → G y) (h1 : ∀ ρ y ct?, Q ρ (mk (.inl (.inl (.inl (.inl (.inl ct?))))) y) →
      ∀ hc, ct? = some hc → ckaSendCtOK (sessOpByteCap ℓ) hc)
    (h2 : ∀ ρ y ct?, Q ρ (mk (.inl (.inl (.inl (.inl (.inr ct?))))) y) → ct? = none)
    (h3 : ∀ ρ y rr?, Q ρ (mk (.inl (.inl (.inl (.inr rr?)))) y) →
      ∀ rr, rr? = some rr → ckaRrOK (2 * q + 4) ((q + 1) * (maxForwardJumps + 1)) (sessQueryMaxF8 ℓ n / 9) rr)
    (h4 : ∀ ρ y rr?, Q ρ (mk (.inl (.inl (.inr rr?))) y) →
      ∀ rr, rr? = some rr → ckaRrOK (2 * q + 4) ((q + 1) * (maxForwardJumps + 1)) (sessQueryMaxF8 ℓ n / 9) rr)
    (h5 : ∀ ρ y ps?, Q ρ (mk (.inl (.inr ps?)) y) → ∀ ps, ps? = some ps → ckaPsOK q ps)
    (h6 : ∀ ρ y rr?, Q ρ (mk (.inr rr?) y) →
      ∀ rr, rr? = some rr → ckaRrOK (2 * q + 4) ((q + 1) * (maxForwardJumps + 1)) (sessQueryMaxF8 ℓ n / 9) rr) :
    ∀ ρ y, P' ρ → Q ρ y →
      (Fig8DFRMatch t (adaptRDFVal (fst y) ((fig8SmCodecDF ℓ Pt).qenc t)) ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
          (adaptRDFVal (fst y) ((fig8SmCodecDF ℓ Pt).qenc t))) ∧
      G y := by
  intro ρ y _ hq
  refine ⟨?_, hg ρ y hq⟩
  have hq' : Q ρ (mk (fst y) y) := Eq.mp (congrArg (Q ρ) (hmk y).symm) hq
  exact outBound_of_handle_out (w := w) (n := n) hq32 hPt t (fst y) (by
    generalize fst y = r at hq' ⊢
    rcases r with ((((ct? | ct?) | rr?) | rr?) | ps?) | rr?
    · exact h1 ρ y ct? hq'
    · exact h2 ρ y ct? hq'
    · exact h3 ρ y rr? hq'
    · exact h4 ρ y rr? hq'
    · exact h5 ρ y ps? hq'
    · exact h6 ρ y rr? hq')

/-! ## §3. `init`, `RecvHooksSOK`, & `RecvOpSOK` over Opaque `{A} {Wd}` -/

private theorem sum_map_update_le : ∀ (ks : List ℕ) (_ : ks.Nodup) (f : ℕ → ℕ) (t0 newVal d : ℕ),
      newVal ≤ f t0 + d →
      (ks.map fun j => if j = t0 then newVal else f j).sum ≤ (ks.map f).sum + d
  | [], _, _, _, _, _, _ => by simp
  | j :: tl, hnd, f, t0, newVal, d, hle => by
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hj : j = t0
      · subst hj
        have hEq : (tl.map fun x => if x = j then newVal else f x) = tl.map f :=
          List.map_congr_left fun x hx => by
            have hne : x ≠ j := fun h => hnd.1 (h ▸ hx)
            simp [hne]
        simp only [↓reduceIte, hEq]
        omega
      · simp only [hj, ↓reduceIte]
        have ih := sum_map_update_le tl hnd.2 f t0 newVal d hle
        omega

-- 400k heartbeats (cap 4M): `initCKAEStateC` pairs 15 `cGsTy` state fields with `mkPartiesE`.
set_option maxHeartbeats 400000 in
/-- `initCKAEStateC` establishes `GsOK` at `(epCap, 0, maxAccCap, 0)` directly via `gsOK_init`. -/
private theorem initCKAEStateC_gsOK_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
    (idOf : Party → IdentityKey) (B0 B epCap maxAccCap : ℕ) (hw64 : 64 ≤ w) (mo : Mode)
    {FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI BsBv256 : ℕ}
    (hOps : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B
      ckaSsInitPost ckaRsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR
      BfsSend BfsRecv BeqT BlamI)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.unit]) → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.unit]) =
        (idOf .A, idOf .B)) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaSrcIface ℓ Pt)
        [.unit] ckaEsTy := initCKAEStateC mo (.bool false)
    SessOK w (aEnc ℓ Pt) A Wd P
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M c))
      (fun _ es =>
        GsOK (fSortCKA ℓ Pt) epCap 0 maxAccCap 0 (ckaBucketVpInv 0 0 0) (ckaRecOK ℓ) es.1)
      (2 * BsBv256 + (BinitA + BinitB) +
        (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR)) := by
  intro M c
  have h0 : Fits w 0 := fits_small hw64 (by norm_num)
  dsimp only [c, initCKAEStateC, compilePureAuxComp]
  refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True) (Bc := 0)
    (Bk := 2 * BsBv256 + (BinitA + BinitB) + (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR))
    (by
      rw [liftReC_ret_eq]
      exact (liftReE_bool P false) <~T le_rfl)
    ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (Nat.zero_add _).le
  refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True) (Bc := BsBv256)
    (Bk := (BsBv256 + (BinitA + BinitB)) + (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR))
    (liftReC_ckaSamp_kr (idOf := idOf) (B0 := B0) (Γ := [.bool, .unit])
      (P := fun ρ' => P (envTl ρ') ∧ True) (Bs := BsBv256) (A := A) (Wd := Wd) hw64 hBv)
    ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
  refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Bc := BsBv256 + (BinitA + BinitB))
    (Bk := 6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR)
    ((liftReC_ite (I := ckaTargetIface ℓ Pt) (Bb := 0) (Bbody := BsBv256 + (BinitA + BinitB))
      (liftReE_bool _ mo.tL.isNone)
      (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True)
        (Qb := fun _ _ => True) (Bc := BsBv256) (Bk := BinitA + BinitB)
        (liftReC_ckaSamp_kc (idOf := idOf) (B0 := B0) (Γ := [(.base .kr), .bool, .unit])
          (Bs := BsBv256) (A := A) (Wd := Wd) hw64 hBv)
        (by
          rw [liftReC_ret_eq]
          let Γkc : List (Ty (ckaSrcSig ℓ Pt)) := [(.base .kc), (.base .kr), .bool, .unit]
          have hAuxKC : ∀ ρ : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γkc),
              (((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ true = mo.tL.isNone) ∧ True →
              ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γkc) =
                (idOf .A, idOf .B) := by
            intro ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩; exact haux r h.1.1.1.1
          have hA := liftReE_ckaOp .ckaInitA hOps.ckaInitA (Γ := Γkc) (a := .var .zero)
            ((liftReE_var _ _) <~T le_rfl) hAuxKC
          have hB := liftReE_ckaOp .ckaInitB hOps.ckaInitB (Γ := Γkc) (a := .var .zero)
            ((liftReE_var _ _) <~T le_rfl) hAuxKC
          exact (liftReE_pair (liftReE_some hA) (liftReE_some hB)).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by omega)))
      (by
        rw [liftReC_ret_eq]
        exact (liftReE_pair (liftReE_none _) (liftReE_none _)).conseq (fun _ hp => hp) (fun _ _ _ _ => trivial) (by omega))) <~ (by omega))
    ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
  rw [liftReC_ret_eq]
  let Γp : List (Ty (ckaSrcSig ℓ Pt)) := [(.prod (.opt (.base .γ)) (.opt (.base .γ))), (.base .kr), .bool, .unit]
  have hAuxP : ∀ ρ : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γp),
      ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True →
      ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γp) =
        (idOf .A, idOf .B) := by
    intro ρ h; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩; exact haux r h.1.1.1
  let ePrngInit :=
    Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γp) CKAOp.prngInit (.var (.succ .zero))
  let eLam := Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γp) CKAOp.lamI .unit
  let eOut :=
    Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γp) CKAOp.prngUp (.pair ePrngInit eLam)
  have hPrngInit := (liftReE_ckaOp .prngInit hOps.prngInit (Γ := Γp) (a := .var (.succ .zero))
    ((liftReE_var _ _) <~T le_rfl) hAuxP) <~T (Nat.zero_add BprngInit).le
  have hLam := (liftReE_ckaOp .lamI hOps.lamI (Γ := Γp) (a := .unit)
    ((liftReE_unit _) <~T le_rfl) hAuxP) <~T (Nat.zero_add BlamI).le
  have hOut := (liftReE_ckaOp .prngUp hOps.prngUp (Γ := Γp) (a := .pair ePrngInit eLam)
    ((liftReE_pair hPrngInit hLam) <~T le_rfl) hAuxP) <~T le_rfl
  have hSS := liftReE_ckaOp .fsInitSender hOps.fsInitSender (Γ := Γp) (a := .snd eOut)
    ((liftReE_snd hOut) <~T le_rfl) hAuxP
  have hRS := liftReE_ckaOp .fsInitReceiver hOps.fsInitReceiver (Γ := Γp) (a := .snd eOut)
    ((liftReE_snd hOut) <~T le_rfl) hAuxP
  have hMk : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True)
      (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr M
          (CryptoGames.SM.Engine.mkPartiesE (.fst (.var .zero)) (.snd (.var .zero)) (.fst eOut)
            (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsInitSender (.snd eOut))
            (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsInitReceiver (.snd eOut)))))
      (fun _ p => ckaBucketVpInv 0 0 0 p.1 ∧ ckaBucketVpInv 0 0 0 p.2)
      (3 * (BprngInit + BlamI + BprngUp) + BfsInitS + BfsInitR) := by
    dsimp only [CryptoGames.SM.Engine.mkPartiesE, compilePureAuxExpr]
    let argMkT : Ty (ckaSrcSig ℓ Pt) :=
      .prod (.opt (.base .γ)) (.prod (.opt (.base .γ)) (.prod (.base .sig) (.prod (.base .ss) (.base .rs))))
    refine (OuterDFPrngLiftE.liftReE_letE (Be := 3 * (BprngInit + BlamI + BprngUp) + BfsInitS + BfsInitR) (Bb := 0)
      (Qa := fun _ (y : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) argMkT).denote) =>
        ckaSsInitPost y.2.2.2.1 ∧ ckaRsInitPost y.2.2.2.2)
      ((liftReE_pair (liftReE_fst (liftReE_var _ _)) (liftReE_pair (liftReE_snd (liftReE_var _ _))
          (liftReE_pair (liftReE_fst hOut) (liftReE_pair hSS hRS)))).conseq
        (fun _ h => h)
        (fun _ _ _ hy => And.intro hy.2.2.2.1 hy.2.2.2.2) (by omega))
      ?_).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by omega)
    let eMkBody : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (argMkT :: Γp)
        (.prod ckaVpTy ckaVpTy) :=
      .pair
        (vpMk (.bool false) (.fst (.snd (.snd (.var .zero)))) .none
          (.tset (.tconst .none) (.nat 0) (.some (.snd (.snd (.snd (.snd (.var .zero)))))))
          (.fst (.var .zero)) .none (.nat 0))
        (vpMk (.bool true) (.fst (.snd (.snd (.var .zero))))
          (.some (.fst (.snd (.snd (.snd (.var .zero)))))) (.tconst .none)
          (.fst (.snd (.var .zero))) .none (.nat 0))
    refine SessOK.conseq
      (liftReE_compilePureAuxExpr_noOp (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) M eMkBody
        (by simp [eMkBody, vpMk, isNoOpE])
        (fun _ _ _ => by simp [eMkBody, vpMk, compilePureAuxExpr, exprFitsW, h0]))
      (fun _ h => h)
      (fun ρ y hp hy => by
        rcases ρ with _ | ⟨⟨γA, γB, σ, ssB, rsA⟩, r⟩
        obtain ⟨hss0, hrs0, hrsSk⟩ := hp.2
        change ssB.2 = 0 at hss0
        change rsA.2.1 = 0 at hrs0
        change rsA.2.2 = [] at hrsSk
        dsimp only [eMkBody, vpMk, compilePureAuxExpr, Expr.eval, Env.get,
          Computational.Proofs.ReductionDsl.MacroLift.mapVarAux] at hy
        rw [hy]
        refine ⟨?_, ?_⟩
        · show ckaBucketVpInv 0 0 0 _
          dsimp only [ckaBucketVpInv]
          refine ⟨le_rfl, (fun _ h => nomatch h), (fun k hk => ?_), (fun k hk rck ri sk hvr => ?_), ?_⟩
          · have hne : (k : ℕ) ≠ 0 := Nat.ne_of_gt hk
            simp only [hne, ↓reduceIte]
          · have hk0 : (k : ℕ) = 0 := Nat.eq_zero_of_le_zero hk
            subst hk0
            simp only [↓reduceIte, Option.some.injEq] at hvr
            rcases rsA with ⟨rck0, ri0, sk0⟩
            dsimp only at hrs0 hrsSk
            cases hvr
            exact ⟨by rw [hrs0]; norm_num, fun e he => by rw [hrsSk] at he; cases he⟩
          · simp [hrsSk]
        · show ckaBucketVpInv 0 0 0 _
          dsimp only [ckaBucketVpInv]
          exact ⟨le_rfl, (fun ss' hss' => by cases Option.some.inj hss'; exact Nat.le_of_eq hss0),
            (fun _ _ => rfl),
            (fun _ _ _ _ _ h => nomatch h),
            by simp⟩)
      le_rfl
  refine (liftReE_pair (liftReE_pair (liftReE_pair (liftReE_fst hMk) (liftReE_snd hMk))
      (liftReE_pair (liftReE_var _ _) (liftReE_pair (liftReE_bool _ false)
          (liftReE_pair (liftReE_pair (liftReE_nat _ 0 h0) (liftReE_nat _ 0 h0))
            (liftReE_pair (liftReE_pair (liftReE_nat _ 0 h0) (liftReE_nat _ 0 h0)) (liftReE_pair (liftReE_none _)
                (liftReE_pair (liftReE_nil _) (liftReE_pair (liftReE_nil _) (liftReE_pair
                      (liftReE_pair (liftReE_tconst (liftReE_tconst (liftReE_bool _ false)))
                        (liftReE_tconst (liftReE_tconst (liftReE_bool _ false))))
                      (liftReE_pair (liftReE_pair (liftReE_tconst (liftReE_nat _ 0 h0))
                          (liftReE_tconst (liftReE_nat _ 0 h0)))
                        (liftReE_pair (liftReE_nil _) (liftReE_nil _))))))))))))
    (liftReE_pair (liftReE_tconst (liftReE_none _)) (liftReE_bool _ false))).conseq (fun _ h => h) ?_ (by omega)
  intro ρ y _ hy
  rcases hy with ⟨⟨⟨⟨p1, hp1, hp1Eq⟩, ⟨p2, hp2, hp2Eq⟩⟩,
    ⟨hb, hwin, ⟨hep1, hep2⟩, ⟨hix1, hix2⟩, htL, htr, hch, ⟨hcA, hcB⟩, ⟨hmaA, hmaB⟩, hlk, hcr⟩⟩,
    _⟩
  have hA : ckaBucketVpInv 0 0 0 y.1.1.1 := by rw [hp1Eq]; exact hp1.1
  have hB : ckaBucketVpInv 0 0 0 y.1.1.2 := by rw [hp2Eq]; exact hp2.2
  rcases y with ⟨⟨⟨vA, vB⟩, b, win, ⟨epA, epB⟩, ⟨ixA, ixB⟩, tLv, tr, ch, ⟨cpA, cpB⟩, ⟨maA, maB⟩, lk, cr⟩, hs⟩
  dsimp only at hwin hep1 hep2 hix1 hix2 htL htr hch hcA hcB hmaA hmaB hlk hcr hA hB ⊢
  subst hwin; subst hep1; subst hep2; subst hix1; subst hix2; subst htL
  subst htr; subst hch; subst hlk; subst hcr
  rcases hcA with ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
  rcases hcB with ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
  rcases hmaA with ⟨_, rfl, rfl⟩
  rcases hmaB with ⟨_, rfl, rfl⟩
  exact gsOK_init vA vB b hA hB


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ι : Type} {T : OracleSpec ι}

local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sEnc" => aEnc ℓ Pt

/-- Generic `RecvHooksSOK` constructor over opaque `{A} {Wd}` for `hooksCKABucketParPaperC B0 1 4 tL par`. -/
private theorem recvHooksSOK_of_certs
 {hw0 : 0 < w}
 {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
 (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (idOf : Party → IdentityKey) (B0 : ℕ) (tL : Option ℕ) (par : Bool)
 (epCap idxCap used k pqB addrB serB BfsRecv : ℕ)
 (hOps : CkaOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
 (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := A) (Wd := Wd)
 idOf B0 B0 ckaSsInitPost ckaRsInitPost
 (ckaFsSendPre pqB addrB) (ckaFsSendPost (sessOpByteCap ℓ))
 (ckaFsRecvPre serB) (ckaFsRecvPost B0 B0 serB)
 6360000 0 9500000 3200000 0 6350000 0 0
 (ckaBfsSendOpCap ℓ pqB addrB) BfsRecv 3250000 3100000)
 (hQR : ∀ x, Wd.q (.inr (.inr .receive)) x ≤ 750000)
 (hQCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ 800000)
 (hTH : Fits w (healEpoch tL + 1))
 (htL4 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 4))
 (htcEp : k + 1 ≤ epCap) :
    RecvHooksSOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := A) (Wd := Wd)
      (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
      (hooksCKABucketParPaperC B0 1 4 tL par)
      epCap idxCap B0 used
      (fun aux => aux = (idOf .A, idOf .B))
      (ckaBucketVpInv k k (k * 25000))
      (ckaBucketVpInv (k + 1) k (k * 25000))
      (ckaBucketVpInv (k + 1) (k + 1) ((k + 1) * 25000))
      (fun _ => True)
      (ckaRecOK ℓ)
      (ckaHdrCtOK serB)
      (ckaOutMsgOK serB)
      25550000 BfsRecv 1550000 := by
  have h4 : Fits w 4 := fits_const_le hw64 (by norm_num)
  refine
    { vp_pre_mid := fun _ hv => hv.mono (Nat.le_succ _) le_rfl le_rfl
      vp_mid_post := fun _ hv => hv.mono le_rfl (Nat.le_succ _) (by omega)
      tcur_succ_le := fun _ hv => Nat.le_trans (Nat.succ_le_succ hv.1) htcEp
      startRecv_ok := ?_
      fsRecv_ok := ?_
      commit_ok := ?_ }
  · intro Γ' hE ctxE pE tE γE σE tnE P sVal cVal haux hh _ _ ht hγ hσ htn hPre
    have hCore := hooksCKABucketParPaperC_startRecv_sessOK (hw0 := hw0) (Ac := A) (Wdc := Wd)
      idOf B0 B0 1 4 hw64 h4 tL htL4 par hOps.toStartRecv
      hE ctxE pE tE γE σE tnE haux hh
      (ht <~T le_rfl)
      (hγ <~T le_rfl)
      (hσ <~T le_rfl)
      (htn <~T le_rfl)
    refine hCore.conseq (fun _ h => h) ?_ (by omega)
    intro ρ y hp ⟨hy, _⟩
    obtain ⟨hs0, _, hcEq⟩ := hPre ρ hp
    refine ⟨trivial, fun γ' σ' rs hEq => ?_⟩
    rw [hEq] at hy
    obtain ⟨hrs0, hrsSk⟩ : rs.2.1 = 0 ∧ rs.2.2 = [] := hy
    rcases hsEq : sVal ρ with ⟨s_id, s_rk, s_vs, vrTbl, s_γ, s_cur, tc⟩
    rw [hsEq] at hs0 hcEq
    dsimp only [ckaPureAuxBundle] at vrTbl tc rs hs0 hcEq ⊢
    rw [hcEq]
    dsimp only [ckaBucketVpInv] at hs0 ⊢
    have hNoneSucc : vrTbl (tc + 1) = none := hs0.2.2.1 (tc + 1) (Nat.lt_succ_self tc)
    refine ⟨Nat.succ_le_succ hs0.1, hs0.2.1,
      fun j hj => by
        have hne : j ≠ tc + 1 := Nat.ne_of_gt hj
        simp only [hne, ↓reduceIte]
        exact hs0.2.2.1 j (Nat.lt_of_succ_lt hj),
      fun j hj rck ri sk hvr => ?_, ?_⟩
    · split_ifs at hvr with hjEq
      · cases Option.some.inj hvr
        dsimp only at hrs0 hrsSk
        exact ⟨by rw [hrs0]; norm_num, fun e he => by rw [hrsSk] at he; cases he⟩
      · exact hs0.2.2.2.1 j (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hj hjEq)) rck ri sk hvr
    · rw [List.range_succ, List.map_append, List.sum_append]
      refine (Nat.add_le_add
        (le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun j hj => by
          rw [List.mem_range] at hj
          have hne : j ≠ tc + 1 := Nat.ne_of_lt hj
          simp only [hne, ↓reduceIte]))) hs0.2.2.2.2)
        (by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eq_self, ↓reduceIte,
            hrsSk, List.length_nil, Nat.add_zero]
          exact le_rfl)).trans (Nat.add_zero _).le
  · intro Γ' hE ctxE pE tE vE hdrE ctE recE P s1Val cVal haux hh _ _ _ hv hhdr hct _ hPre
    have hCore := ckaFsRecvC_sessOK (A := A) (Wd := Wd) (hw0 := hw0)
      idOf B0 B0 hOps hE ctxE pE tE vE hdrE ctE recE haux hh hv hhdr hct
      (fun ρ rs hdr ct hp hrs hhdrEq hctEq => by
        obtain ⟨hs1, hcOK, hcLe⟩ := hPre ρ hp
        rcases rs with ⟨rck, ri, sk⟩
        have hvrNat := hs1.2.2.2.1 (cVal ρ).1.1 hcLe rck ri sk hrs
        rw [hctEq]
        exact ⟨hcOK.2.2, hcOK.2.1, hvrNat.1, hvrNat.2⟩)
    refine hCore.conseq (fun _ h => h) ?_ (by omega)
    intro ρ y hp ⟨⟨rs, hdr, ct, out, hrs, _, _, hPost, hOutEq⟩, _⟩
    obtain ⟨hs1, _, hcLe⟩ := hPre ρ hp
    refine ⟨trivial, fun v' idx mOut hEq => ?_⟩
    cases Option.some.inj (hEq.symm.trans hOutEq)
    rcases mOut with ⟨pub, plain⟩
    dsimp only [ckaFsRecvPost] at hPost
    obtain ⟨hri60, hsk60, hskLen, hidxB, _, hpubLen⟩ := hPost
    refine ⟨hidxB, hpubLen, ?_⟩
    rcases hs1Eq : s1Val ρ with ⟨s_id, s_rk, s_vs, vrTbl, s_γ, s_cur, tc⟩
    rw [hs1Eq] at hs1 hcLe hrs
    dsimp only [ckaPureAuxBundle] at vrTbl tc v' rs cVal hs1 hcLe hrs ⊢
    dsimp only [ckaBucketVpInv] at hs1 ⊢
    refine ⟨hs1.1, fun ss hss => Nat.le_trans (hs1.2.1 ss hss) (Nat.le_succ k),
      fun j hj => by
        have hne : j ≠ (cVal ρ).1.1 := Nat.ne_of_gt (Nat.lt_of_le_of_lt hcLe hj)
        simp only [hne, ↓reduceIte]
        exact hs1.2.2.1 j hj,
      fun j hj rck' ri' sk' hvr => ?_, ?_⟩
    · split_ifs at hvr with hjEq
      · cases Option.some.inj hvr
        exact ⟨hri60, hsk60⟩
      · exact hs1.2.2.2.1 j hj rck' ri' sk' hvr
    · have hmf : maxForwardJumps = 25000 := rfl
      rw [hmf] at hskLen
      let t0 : ℕ := (cVal ρ).1.1
      let f : ℕ → ℕ := fun j =>
        match vrTbl j with | none => 0 | some (_, _, sk) => sk.length
      have hft0 : f t0 = rs.2.2.length := by dsimp only [f, t0]; rw [hrs]
      have hupd := sum_map_update_le (List.range (tc + 1)) List.nodup_range f t0
        v'.2.2.length 25000 (by rw [hft0]; have := Nat.min_le_right B0 rs.2.2.length; omega)
      have hsumLe : (List.map f (List.range (tc + 1))).sum ≤ k * 25000 :=
        le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun _ _ => rfl))) hs1.2.2.2.2
      refine le_trans (Nat.le_of_eq (congrArg List.sum
        (List.map_congr_left (g := fun j => if j = t0 then v'.2.2.length else f j)
          fun _ _ => by split_ifs <;> rfl))) ?_
      exact hupd.trans ((Nat.add_le_add_right hsumLe 25000).trans (by omega))
  · intro Γ' hE s1E pE oldE newE P _ hh _ hp hold hnew
    have hCore := ckaCommitC_sessOK (A := A) (Wd := Wd) (hw0 := hw0)
      idOf B0 1 ⟨true, tL, 0⟩ hw64 hPt hTH hQR hQCr hE s1E pE oldE newE hh hp
      (hold <~T le_rfl) hnew
    refine hCore.conseq (fun _ h => h) ?_ (by omega)
    intro ρ y _ ⟨h1, _⟩
    refine ⟨trivial, fun new' hEq => ?_⟩
    obtain ⟨v0, hv0, hsh⟩ := h1 new' hEq
    rcases new' with ⟨p1, rk1, vs1, vr1, γ1, cur1, tc1⟩
    rcases v0 with ⟨p0, rk0, vs0, vr0, γ0, cur0, tc0⟩
    dsimp only [vpSameShape] at hsh
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hsh
    exact hv0

/-- Generic `RecvOpSOK` constructor over opaque `{A} {Wd}` with short-circuit `eqE` and `eqM`. -/
private theorem recvOpSOK_of_certs {n : ℕ}
 {hw0 : 0 < w}
 {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
 (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
 (idOf : Party → IdentityKey) (B0 epCap : ℕ)
 (qb : PrimQueryBnd C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 Wd)
 (hPtEq : qb.qPtEq ≤ 3250000)
 (hHeadE : FitsBytesHead w ℓ (2 * max (sessOpByteCap ℓ) (sessQueryMaxF8 ℓ n / 9)))
 (hHeadM : FitsBytesHead w ℓ (2 * max (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9 + 8))) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let serB := sessQueryMaxF8 ℓ n / 9
    RecvOpSOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := A) (Wd := Wd) M epCap B0
      (fun aux => aux = (idOf .A, idOf .B))
      (ckaRecOK ℓ)
      (ckaHdrCtOK serB)
      (ckaOutMsgOK serB)
      (fun _ _ aux => aux = (idOf .A, idOf .B))
      (fun e1 e2 aux => aux = (idOf .A, idOf .B) ∧ e1.2.1.1.length ≤ sessOpByteCap ℓ ∧ e2.2.1.1.length ≤ serB)
      (fun m1 m2 aux => aux = (idOf .A, idOf .B) ∧ m1.1.2.1.length + optBytesLen m1.1.2.2.2 ≤ serB + 8 ∧
        m2.1.2.1.length ≤ sessSendByteCap ℓ ∧ optBytesLen m2.1.2.2.2 ≤ sessSendByteCap ℓ)
      3250000 44000000 310000000 := by
  intro M serB
  have hbc := sessOpByteCap_eq ℓ
  refine
    { eqT_rec := fun _ _ _ _ _ haux _ _ _ _ => haux, eqT_hdr := fun _ _ _ _ _ haux _ _ _ _ => haux,
      eqE_rec := fun r c _ haux hr hc => ⟨haux, hr.2.2.2, hc.2.2⟩
      eqM_out := fun _ _ _ r _ haux _ _ hm hr => ⟨haux, hm, hr.1.1, hr.1.2⟩
      heqT := (eqPtExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) qb _) <~T hPtEq
      heqE := ?_
      heqM := ?_ }
  · refine (eqEExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
      hw64 qb (mB := sessOpByteCap ℓ) (hB := max (sessOpByteCap ℓ) serB)
      (fun ρ hp => ⟨(Nat.min_le_left _ _).trans hp.2.1,
        hp.2.1.trans (le_max_left _ _), hp.2.2.trans (le_max_right _ _)⟩)
      hHeadE) <~T ?_
    have hdiv : sessOpByteCap ℓ / w ≤ sessOpByteCap ℓ / 64 := Nat.div_le_div_left hw64 (by decide)
    have hm := Nat.mul_le_mul_left 1377 hdiv
    rw [hbc] at hm ⊢
    omega
  · refine (eqMExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd)
      hw64 qb (mB := 2 * sessSendByteCap ℓ) (hB := max (sessSendByteCap ℓ) (serB + 8))
      (fun ρ hp => by
        obtain ⟨_, hm1, hm2pq, hm2ad⟩ := hp
        exact ⟨Nat.add_le_add ((Nat.min_le_right _ _).trans hm2pq)
            ((Nat.min_le_right _ _).trans hm2ad) |>.trans (by omega),
          (Nat.le_add_right _ _).trans (hm1.trans (le_max_right _ _)),
          hm2pq.trans (le_max_left _ _),
          (Nat.le_add_left _ _).trans (hm1.trans (le_max_right _ _)),
          hm2ad.trans (le_max_left _ _)⟩)
      hHeadM) <~T ?_
    have hdiv : 2 * sessSendByteCap ℓ / w ≤ 2 * sessSendByteCap ℓ / 64 := Nat.div_le_div_left hw64 (by decide)
    have hm := Nat.mul_le_mul_left 1377 hdiv
    dsimp only [sessSendByteCap] at hm ⊢
    omega

/-! ## §4. Core `DFSimPkg` for `redCKAAuthDFPaperBucketAtomicProg` -/

private theorem sessOK_with_valFitsW {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
 {I : ReductionDsl.Iface S T}
 {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
 {Γ : List (Ty S)} {t : Ty S}
 {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
 (h : SessOK w enc A W P cm Q B) :
    SessOK w enc A W P cm (fun ρ y => Q ρ y ∧ ValFitsW w enc t y) B where
  fits := h.fits
  post ρ hp hρ y hy := ⟨h.post ρ hp hρ y hy, h.valFitsW hp hρ hy⟩
  dyn := h.dyn

private theorem sessOK_of_and_envFitsW {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
 {I : ReductionDsl.Iface S T}
 {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
 {Γ : List (Ty S)} {t : Ty S}
 {P : Env Γ → Prop} {cm : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
 (h : SessOK w enc A W (fun ρ => P ρ ∧ EnvFitsW w enc ρ) cm Q B) :
    SessOK w enc A W P cm Q B where
  fits ρ hp hρ := h.fits ρ ⟨hp, hρ⟩ hρ
  post ρ hp hρ y hy := h.post ρ ⟨hp, hρ⟩ hρ y hy
  dyn ρ hp hρ := h.dyn ρ ⟨hp, hρ⟩ hρ

private theorem sessOK_cast_cm {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
 {I : ReductionDsl.Iface S T}
 {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
 {Γ : List (Ty S)} {t : Ty S}
 {P : Env Γ → Prop} {cm₁ cm₂ : Comp O I Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
 (hEq : cm₁ = cm₂) (h : SessOK w enc A W P cm₁ Q B) :
    SessOK w enc A W P cm₂ Q B :=
  Eq.mp (congrArg (fun cm => SessOK w enc A W P cm Q B) hEq) h

end AutoVars


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {qep : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem kitLiftC_eq_liftReC_local
 {ιW : Type} {W : OracleSpec ιW}
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (I : Iface (sSig) (unifSpec + W)) (hw0 : 0 < w)
 {Γ : List (Ty (sSig))} {t : Ty (sSig)}
 (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t) :
    Computational.Proofs.WordRAM.Session.KitLiftRe.kitLiftC C K Dh encPt encT decT lam I hw0 c =
      liftReC C K Dh encPt encT decT lam I hw0 c :=
  rfl

omit [BitCodec Pt] in
private theorem ckaPureAux_comp_eta {B0 : ℕ}
 (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
 {Γ : List (Ty (ckaSrcSig ℓ Pt))} {t : Ty (ckaSrcSig ℓ Pt)}
 (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaSrcIface ℓ Pt) Γ t) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    compilePureAuxComp M c = compilePureAuxComp ⟨fSortCKA ℓ Pt, M.opMacro, M.sampMacro, M.queryMacro⟩ c :=
  rfl

omit [BitCodec Pt] in
private theorem ckaPureAuxRed_handle_eta {B0 : ℕ}
 (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
 (ad : Computational.Proofs.ReductionDsl.PureAuxMacroLift.PureAuxAdapters (fSortCKA ℓ Pt)
 (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
 (ckaSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
 (BitVec 256) (BitVec 256) (BitVec 256)
 (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
 (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
 (fig8SmCodecDF ℓ Pt) (.prod IdKey IdKey)
 .unit .unit .bool .bool .unit .unit .bool .bool)
 (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
 (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    (compilePureAuxRed ⟨fSortCKA ℓ Pt, M.opMacro, M.sampMacro, M.queryMacro⟩ ad R).handle =
      (compilePureAuxRed M ad R).handle :=
  rfl

private theorem kitLiftC_ckaPureAux_comp_eq {B0 : ℕ}
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (hw0 : 0 < w) (idOf : Party → IdentityKey)
 {Γ : List (Ty (ckaSrcSig ℓ Pt))} {t : Ty (ckaSrcSig ℓ Pt)}
 (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaSrcIface ℓ Pt) Γ t) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M c) =
      Computational.Proofs.WordRAM.Session.KitLiftRe.kitLiftC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
        (compilePureAuxComp ⟨fSortCKA ℓ Pt, M.opMacro, M.sampMacro, M.queryMacro⟩ c) :=
  (congrArg (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)
    (ckaPureAux_comp_eta C Dh encPt encT idOf lam c)).trans
    (kitLiftC_eq_liftReC_local C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 _).symm

private theorem kitLiftC_ckaPureAuxRed_handle_eq {B0 : ℕ}
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (hw0 : 0 < w) (idOf : Party → IdentityKey)
 (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
 (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    Computational.Proofs.WordRAM.Session.KitLiftRe.kitLiftC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
      (compilePureAuxRed ⟨fSortCKA ℓ Pt, M.opMacro, M.sampMacro, M.queryMacro⟩
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).handle =
    liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
      (compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).handle :=
  (kitLiftC_eq_liftReC_local C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 _).trans
    (congrArg (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)
      (ckaPureAuxRed_handle_eta C Dh encPt encT idOf lam (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R))

private theorem ckaDFHandle_liftReC {B0 Bc : ℕ}
 (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (hw0 : 0 < w) (idOf : Party → IdentityKey)
 {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
 {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
 (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
 (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ)
 (ckaSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
 (BitVec 256) (BitVec 256) (BitVec 256)
 (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
 (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
 .unit .unit .bool .bool)
 {Pst : (mapTy (fSortCKA ℓ Pt) R.σ).denote → Prop}
 {q : ((fig8SmCodecDF ℓ Pt).Q).denote}
 {Qc : (mapTy (fSortCKA ℓ Pt) R.σ).denote →
 (fig8SrcRDFT ℓ Pt).denote × (mapTy (fSortCKA ℓ Pt) R.σ).denote → Prop}
 {Qout : ((fig8SmCodecDF ℓ Pt).R).denote ×
 ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) → Prop}
 (hcore :
 let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
 SOKw A Wd
 (fun ρ => Pst (envHd ρ) ∧ envHd (envTl ρ) = adaptQDFVal q ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
 (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M R.handle))
 (fun ρ y => Qc (envHd ρ) y) Bc)
 (hpost : ∀ s r s', Pst s → Qc s (r, s') → Qout (adaptRDFVal r q, (s', (idOf .A, idOf .B)))) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let R' := compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    SOKw A Wd
      (fun ρ => Pst (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from envHd ρ).1 ∧
        (show (mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey) from
          envHd ρ).2 = (idOf .A, idOf .B) ∧ envHd (envTl ρ) = q)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 R'.handle)
      (fun _ y => Qout (show ((fig8SmCodecDF ℓ Pt).R).denote ×
          ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) from y)) Bc := by
  intro M R'
  exact sessOK_cast_cm (kitLiftC_ckaPureAuxRed_handle_eq C K Dh encPt encT decT lam hw0 idOf R)
    (ckaDFCompilePureAuxRed_handle_sessOK C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      (w := w) (hw0 := hw0) (A := A) (Wd := Wd) idOf M.opMacro M.sampMacro M.queryMacro R
      (sessOK_cast_cm (kitLiftC_ckaPureAux_comp_eq C K Dh encPt encT decT lam hw0 idOf R.handle) hcore)
      hpost)

omit [BitCodec Pt] in
private theorem B_cka_u_clamped_le_eq
 {q : ℕ}
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (hq : qep ≤ q + 4) (tL : Option ℕ) (par : Bool) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par =
    redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep + 1) q tL par :=
  (congrArg (fun F : CryptoVerification.E2E.SessionCostedReductionFamily Pt ℓ =>
      (F C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par)
    (v1SessionRedsHaltedClamped_eq (Pt := Pt) ℓ)).trans
    ((congrArg (fun S : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam =>
        S.B_cka_u tL par)
      (clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq)).trans
      (congrArg (fun S : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam =>
          S.B_cka_u tL par)
        (v1SessionRedsHaltedRaw_eq (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)))

omit [BitCodec Pt] in
private theorem B_cka_u_clamped_gt_active_eq
 {q : ℕ}
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (hq : q + 4 < qep) (tL : Option ℕ)
 (hc : tL ∈ admissibleLastLeakGuesses 4 (((q + 4) + 1) + 1)) (par : Bool) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par =
    redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam ((q + 4) + 1) q
      tL par := by
  have h1 := congrArg (fun F : CryptoVerification.E2E.SessionCostedReductionFamily Pt ℓ =>
      (F C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par)
    (v1SessionRedsHaltedClamped_eq (Pt := Pt) ℓ)
  have h2 := congrArg (fun S : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam =>
      S.B_cka_u tL par)
    (clampSessionCostedReductionFamily_of_gt ℓ
      (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ) C K idA idB Dh encPt encT decT lam hq)
  have h3 : (clampSessionCostedReductions (q + 4)
      (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        (q + 4) q)).B_cka_u tL par =
      (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        (q + 4) q).B_cka_u tL par := by
    dsimp only [clampSessionCostedReductions]
    simp only [hc, ↓reduceIte]
  exact h1.trans (h2.trans (h3.trans (congrArg
    (fun S : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam =>
      S.B_cka_u tL par)
    (v1SessionRedsHaltedRaw_eq (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q))))

omit [BitCodec Pt] in
private theorem B_cka_u_clamped_gt_dummy_eq
 {q : ℕ}
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (hq : q + 4 < qep) (tL : Option ℕ)
 (hc : tL ∉ admissibleLastLeakGuesses 4 (((q + 4) + 1) + 1)) (par : Bool) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par =
    dummyFig8SmDFRed ℓ C Dh encPt encT lam (ckaTargetIface ℓ Pt) := by
  have h1 := congrArg (fun F : CryptoVerification.E2E.SessionCostedReductionFamily Pt ℓ =>
      (F C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par)
    (v1SessionRedsHaltedClamped_eq (Pt := Pt) ℓ)
  have h2 := congrArg (fun S : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam =>
      S.B_cka_u tL par)
    (clampSessionCostedReductionFamily_of_gt ℓ
      (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ) C K idA idB Dh encPt encT decT lam hq)
  have h3 : (clampSessionCostedReductions (q + 4)
      (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        (q + 4) q)).B_cka_u tL par =
      dummyFig8SmDFRed ℓ C Dh encPt encT lam (ckaTargetIface ℓ Pt) := by
    dsimp only [clampSessionCostedReductions]
    simp only [hc, ↓reduceIte]
  exact h1.trans (h2.trans h3)

end AutoVars


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {n : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "lRE" => liftReE C K Dh encPt encT decT lam
local notation "lRC" => liftReC C K Dh encPt encT decT lam
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sEnc" => aEnc ℓ Pt

/-- Per-step `handle` `SessOK` over opaque `{A} {Wd}` so Lean elaborates the 6-arm CKA engine
stitch without unfolding concrete `Ans`/`sessDynKit` terms. -/
private theorem raw_B_cka_u_handle_sessOK {qep_c xDS : ℕ}
 {hw0 : 0 < w}
 {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
 (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (idOf : Party → IdentityKey) (hqep_c : qep_c ≤ q + 4)
 (tL : Option ℕ) (htL4 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 4))
 (hTH : Fits w (healEpoch tL + 1)) (par : Bool)
 (hxDS : ckaUXStep ℓ n q ≤ xDS)
 (hHeadEqE : FitsBytesHead w ℓ (2 * max (sessOpByteCap ℓ) (sessQueryMaxF8 ℓ n / 9)))
 (hHeadEqM : FitsBytesHead w ℓ (2 * max (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9 + 8)))
 (hCkaOps : CkaOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
 (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := A) (Wd := Wd)
 idOf ((q + 1) * (maxForwardJumps + 1)) ((q + 1) * (maxForwardJumps + 1))
 ckaSsInitPost ckaRsInitPost
 (ckaFsSendPre (sessSendByteCap ℓ) (sessSendByteCap ℓ)) (ckaFsSendPost (sessOpByteCap ℓ))
 (ckaFsRecvPre (sessQueryMaxF8 ℓ n / 9))
 (ckaFsRecvPost ((q + 1) * (maxForwardJumps + 1)) ((q + 1) * (maxForwardJumps + 1)) (sessQueryMaxF8 ℓ n / 9))
 6360000 0 9500000 3200000 0 6350000 0 0
 (ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ))
 (ckaBfsRecvOpCap ℓ w (sessQueryMaxF8 ℓ n / 9)) 3250000 3100000)
 (qb : PrimQueryBnd C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 Wd)
 (hBv : Wd.s (.base .bv256) () ≤ 6)
 (hPtEq : qb.qPtEq ≤ 3250000)
 (hQCh : ∀ x, Wd.q (.inr (.inr .chall)) x ≤ 750000)
 (hQS : ∀ x, Wd.q (.inr (.inr .send)) x ≤ 750000)
 (hQSB : ∀ x, Wd.q (.inr (.inr .sendBad)) x ≤ 750000)
 (hQR : ∀ x, Wd.q (.inr (.inr .receive)) x ≤ 750000)
 (hQCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ 800000)
 (m : ℕ) (hm : m < q) (t : (Fig8DFG Pt ℓ).Domain) (ht : outerDFQinOf Pt ℓ w n t) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool :=
      redCKAAuthDFPaperBucketProgGen (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps tL par
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let R' := compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    let Reach : ℕ → R'.σ.denote → Prop := fun m st =>
      ValFitsW w (sEnc) R'.σ st ∧
      st.2 = (idOf .A, idOf .B) ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 4) (q - m) B0 (2 * (q - m))
        (ckaBucketVpInv (q - m) (q - m) ((q - m) * 25000)) (ckaRecOK ℓ) st.1.1.1
    SOKw A Wd (fun ρ => Reach (m + 1) (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodecDF ℓ Pt).qenc t)
      (lRC (ckaTargetIface ℓ Pt) hw0 R'.handle)
      (fun _ v => Reach m v.2 ∧ Fig8DFRMatch t v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1)
      xDS := by
  intro B0 R M R' Reach
  let serB := sessQueryMaxF8 ℓ n / 9
  have hmf : maxForwardJumps = 25000 := rfl
  let k := q - (m + 1)
  have hk : k < q := by omega
  have hqm : q - m = k + 1 := by omega
  have hFit := engineWordFit_cka_u hw64 hq32 hqep_c hk
  have hSendHk := sendHooksSOK_mono_post (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc)
    (A := A) (Wd := Wd) (VpPost' := ckaBucketVpInv (k + 1) (k + 1) ((k + 1) * 25000))
    M (hooksCKABucketParPaperC B0 1 4 tL par)
    (sendHooksSOK_of_certs (RecOK := ckaRecOK ℓ) hw64 hPt idOf B0 B0 1 4 tL par
      (2 * q + 4) k B0 (2 * k + 1) k k (k * 25000)
      (sessSendByteCap ℓ) (sessSendByteCap ℓ) serB
      hCkaOps qb hBv hQCh hQS hQSB hQCr hTH (by omega) (by omega) (by omega))
    (fun _ hv => ckaBucketVpInv.mono le_rfl le_rfl (Nat.mul_le_mul_right 25000 (Nat.le_succ k)) hv)
  have hRecvHk := recvHooksSOK_of_certs hw64 hPt idOf B0 tL par
    (2 * q + 4) k (2 * k) k (sessSendByteCap ℓ) (sessSendByteCap ℓ) serB
    (ckaBfsRecvOpCap ℓ w serB) hCkaOps hQR hQCr hTH htL4 (by omega)
  have hRecvOps := recvOpSOK_of_certs (A := A) (n := n) hw64 hℓ idOf B0 (2 * q + 4) qb hPtEq hHeadEqE hHeadEqM
  have hInjFull : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
      (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ' .nat)
      {P' : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop},
      (∀ ρ, P' ρ → (ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B))) →
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w (sEnc) ρ → exprFitsW w (sEnc) (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ (qep_c + 1) + 1 ∧
        (compilePureAuxExpr M tE).eval ρ ≤ 2 * q + 4) →
      SOKw A Wd P'
        (lRE (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr M ((bucketParPaperAuthCfgEC 4 tL par).injectFullE tE)))
        (fun _ _ => True) 0 := by
    intro Γ' tE P' _ htNo htFit
    exact (bucketParPaperAuthCfgEC_injectFullE_sessOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0)
      (A := A) (Wd := Wd) idOf B0 M hw64 4
      (fits_const_le hw64 (by norm_num)) tL htL4 par
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc)
        (A := A) (Wd := Wd) M tE (P := P') (Q := fun _ _ => True)
        htNo (fun ρ hp hρ => (htFit ρ hp hρ).1) (fun _ _ _ => trivial))) <~T le_rfl
  have hvpPostMono : ∀ v, ckaBucketVpInv (ℓ := ℓ) (Pt := Pt) k k (k * 25000) v →
      ckaBucketVpInv (ℓ := ℓ) (Pt := Pt) (k + 1) (k + 1) ((k + 1) * 25000) v :=
    fun _ hv => ckaBucketVpInv.mono (Nat.le_succ _) (Nat.le_succ _) (by omega) hv
  have hCoreH := redCKAAuthDFPaperBucketProgGen_handle_sessOK (A := A) (Wd := Wd) (hw0 := hw0)
    idOf (B0 := B0) (L := q + 1) (B := B0) (Δcka := 1) (Δbucket := 4)
    (qep := qep_c + 1) (maxSkip := maxForwardJumps)
    (epCap := 2 * q + 4) (idxCap := k) (maxAccCap := B0) (used := 2 * k)
    tL par (Qquery := ckaDFQueryOK ℓ n) (HsOK := fun _ => True)
    (RrOK := ckaRrOK (2 * q + 4) B0 serB) (PsOK := ckaPsOK q)
    hFit (by omega) (by dsimp only [B0]; rw [hmf]; omega) hvpPostMono
    (fun _ _ _ m ct _ _ hm hct => ⟨hm, hct⟩) (fun x hx _ => hx) hSendHk (fun {Γ'} hE ctxE pE vpE {P0} hNo hPr => by
      let P' := fun ρ => P0 ρ ∧ EnvFitsW w (sEnc) ρ
      have hh := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc)
        (A := A) (Wd := Wd) M hE (P := P') (Q := fun _ _ => True)
        hNo.1 (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.1) (fun _ _ _ => trivial)
      have hp := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc)
        (A := A) (Wd := Wd) M pE (P := P') (Q := fun _ _ => True)
        hNo.2.2.1 (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2.2.1) (fun _ _ _ => trivial)
      have hvp := pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc)
        (A := A) (Wd := Wd) M vpE (P := P')
        (Q := fun _ vp => ckaBucketVpInv k k (k * 25000) vp)
        hNo.2.2.2 (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2.2.2)
        (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.1)
      have hRev := ckaRevealC_sessOK (A := A) (Wd := Wd) (hw0 := hw0)
        idOf B0 hw64 hPt hQCr hE ctxE pE vpE hh hp hvp
      exact sessOK_of_and_envFitsW (hRev.conseq (fun _ h => h)
        (fun _ _ _ ho => ⟨trivial, fun ps hps =>
          let ⟨vp, hvp0, hsh⟩ := ho.1 ps hps
          ⟨vp, ckaBucketVpInv.mono (by omega) (by omega) (Nat.mul_le_mul_right _ (by omega)) hvp0, hsh⟩⟩)
        le_rfl))
    (fun {Γ'} esE xE {P0} hesNo hxNo hPr => by
      let P' := fun ρ => P0 ρ ∧ EnvFitsW w (sEnc) ρ
      have hD := deliverEC_sessOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := A) (Wd := Wd)
        M (hooksCKABucketParPaperC B0 1 4 tL par) (q + 1) maxForwardJumps
        (bucketParPaperAuthCfgEC 4 tL par) hFit.fit2 hFit.fitL1
        (fits_mono (by omega) hFit.fitEpDelta)
        (fits_mono (by omega) hFit.fitMaxAccSkip)
        hRecvHk hRecvOps (P := P')
        (fun ρ hp => (hPr ρ hp.1 hp.2).1)
        esE xE (esVal := fun ρ => (compilePureAuxExpr M esE).eval ρ)
        hesNo hxNo
        (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.1)
        (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2)
        (fun ρ hp _ => ⟨rfl, (hPr ρ hp.1 hp.2).2.1, trivial, (hPr ρ hp.1 hp.2).2.2.2.1⟩)
      exact sessOK_of_and_envFitsW (hD.conseq (fun _ h => h)
        (fun _ _ _ ho =>
          ⟨fun rr hrr => by
            rcases rr with ⟨⟩ | ⟨t', i', mOut⟩
            · trivial
            · exact ho.2.2.2.2.2 t' i' mOut hrr,
           ho.1.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ hv => hv), trivial⟩)
        le_rfl))
    (fun {Γ'} esE xE {P0} hesNo hxNo hPr => by
      let P' := fun ρ => P0 ρ ∧ EnvFitsW w (sEnc) ρ
      have hI := injectEC_sessOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := A) (Wd := Wd)
        M (hooksCKABucketParPaperC B0 1 4 tL par) (q + 1) (2 + 1) (qep_c + 1)
        (bucketParPaperAuthCfgEC 4 tL par) hFit.fit2 hFit.fitL1
        (fits_mono (by omega) hFit.fitEpDelta)
        (fits_mono (by omega) hFit.fitEpDelta)
        (fits_mono (by omega) hFit.fitQep1)
        hRecvHk hRecvOps hInjFull (P := P')
        (fun ρ hp => (hPr ρ hp.1 hp.2).1)
        esE xE (esVal := fun ρ => (compilePureAuxExpr M esE).eval ρ)
        hesNo hxNo
        (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.1)
        (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2)
        (fun ρ hp _ => ⟨rfl, (hPr ρ hp.1 hp.2).2.1, trivial, (hPr ρ hp.1 hp.2).2.2.2.1⟩)
      exact sessOK_of_and_envFitsW (hI.conseq (fun _ h => h)
        (fun _ _ _ ho =>
          ⟨fun rr hrr => by
            rcases rr with ⟨⟩ | ⟨t', i', mOut⟩
            · trivial
            · exact ho.2.2.2.2.2 t' i' mOut hrr,
           ho.1.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ hv => hv), trivial⟩)
        le_rfl))
    (fun {Γ'} esE xE {P0} hesNo hxNo hPr => by
      let P' := fun ρ => P0 ρ ∧ EnvFitsW w (sEnc) ρ
      have hDF := deliverForgeEC_sessOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := A) (Wd := Wd)
        M (hooksCKABucketParPaperC B0 1 4 tL par) (q + 1) (2 + 1) (qep_c + 1)
        (bucketParPaperAuthCfgEC 4 tL par) hFit.fit2 hFit.fitL1
        (fits_mono (by omega) hFit.fitEpDelta)
        (fits_mono (by omega) hFit.fitEpDelta)
        (fits_mono (by omega) hFit.fitQep1)
        hRecvHk hRecvOps hInjFull (P := P')
        (fun ρ hp => (hPr ρ hp.1 hp.2).1)
        esE xE (esVal := fun ρ => (compilePureAuxExpr M esE).eval ρ)
        hesNo hxNo
        (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.1)
        (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2)
        (fun ρ hp _ => ⟨rfl, (hPr ρ hp.1 hp.2).2.1, trivial,
          (hPr ρ hp.1 hp.2).2.2.2.1.1, (hPr ρ hp.1 hp.2).2.2.2.1.2⟩)
      exact sessOK_of_and_envFitsW (hDF.conseq (fun _ h => h)
        (fun _ _ _ ho =>
          ⟨fun rr hrr => by
            rcases rr with ⟨⟩ | ⟨t', i', mOut⟩
            · trivial
            · exact ho.2.2.2.2.2 t' i' mOut hrr,
           ho.1.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ hv => hv), trivial⟩)
        le_rfl))
    (P := fun ρ =>
      GsOK (fSortCKA ℓ Pt) (2 * q + 4) k B0 (2 * k) (ckaBucketVpInv k k (k * 25000)) (ckaRecOK ℓ) (envHd ρ).1.1 ∧
      envHd (envTl ρ) = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc t) ∧
      envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
    (fun ρ ⟨hGs, hqEq, haux⟩ => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩
      exact ⟨haux, hGs, trivial,
        Eq.mp (congrArg (ckaDFQueryOK ℓ n) hqEq.symm) (ckaDFQueryOK_of_outerDFQinOf t ht)⟩)
  have hCoreH0 := hCoreH.conseq (fun _ h => h)
    (hQ_of_outBound (w := w) (n := n) (G := fun y => GsOK (fSortCKA ℓ Pt) (2 * q + 4) (k + 1) B0 (2 * k + 2)
        (ckaBucketVpInv (k + 1) (k + 1) ((k + 1) * 25000)) (ckaRecOK ℓ) y.2.1.1)
      hq32 hPt t Prod.fst (fun r y => (r, y.2)) (fun _ => rfl)
      (fun _ _ hp => hp.2.1)
      (fun _ _ _ hp => hp.1) (fun _ _ _ hp => hp.1) (fun _ _ _ hp => hp.1)
      (fun _ _ _ hp => hp.1) (fun _ _ _ hp => hp.1) (fun _ _ _ hp => hp.1))
    le_rfl
  have hHandleLift := ckaDFHandle_liftReC C K Dh encPt encT decT lam hw0 idOf R
    (Pst := fun st1 => GsOK (fSortCKA ℓ Pt) (2 * q + 4) k B0 (2 * k)
      (ckaBucketVpInv k k (k * 25000)) (ckaRecOK ℓ) st1.1.1)
    (q := (fig8SmCodecDF ℓ Pt).qenc t)
    (Qc := fun _ y =>
      (Fig8DFRMatch t (adaptRDFVal y.1 ((fig8SmCodecDF ℓ Pt).qenc t)) ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q
          (adaptRDFVal y.1 ((fig8SmCodecDF ℓ Pt).qenc t))) ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 4) (k + 1) B0 (2 * k + 2)
        (ckaBucketVpInv (k + 1) (k + 1) ((k + 1) * 25000)) (ckaRecOK ℓ) y.2.1.1)
    (Qout := fun y =>
      y.2.2 = (idOf .A, idOf .B) ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 4) (k + 1) B0 (2 * k + 2)
        (ckaBucketVpInv (k + 1) (k + 1) ((k + 1) * 25000)) (ckaRecOK ℓ) y.2.1.1.1 ∧
      Fig8DFRMatch t y.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q y.1)
    hCoreH0
    (fun _ _ _ _ ⟨hob, hGs'⟩ => ⟨rfl, hGs', hob.1, hob.2⟩)
  refine (sessOK_with_valFitsW hHandleLift).conseq (fun _ ⟨hR, hqEq⟩ => ⟨hR.2.2, hR.2.1, hqEq⟩)
    (fun _ v _ ⟨⟨haux, hGs', hmOut, hobOut⟩, hvFit⟩ => by
      refine ⟨⟨hvFit.2, haux, ?_⟩, hmOut, hobOut⟩
      rw [hqm, Nat.mul_add]
      exact hGs')
    ((ckaU_handle_budget_le hw64 hk).trans hxDS)

private theorem raw_B_cka_u_init_sessOK {qep_c xDI : ℕ}
 {hw0 : 0 < w}
 {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
 (hw64 : 64 ≤ w) (idOf : Party → IdentityKey) (tL : Option ℕ) (par : Bool)
 (hxDI : ckaUXInit ≤ xDI)
 (hCkaOps : CkaOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
 (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := A) (Wd := Wd)
 idOf ((q + 1) * (maxForwardJumps + 1)) ((q + 1) * (maxForwardJumps + 1))
 ckaSsInitPost ckaRsInitPost
 (ckaFsSendPre (sessSendByteCap ℓ) (sessSendByteCap ℓ)) (ckaFsSendPost (sessOpByteCap ℓ))
 (ckaFsRecvPre (sessQueryMaxF8 ℓ n / 9))
 (ckaFsRecvPost ((q + 1) * (maxForwardJumps + 1)) ((q + 1) * (maxForwardJumps + 1)) (sessQueryMaxF8 ℓ n / 9))
 6360000 0 9500000 3200000 0 6350000 0 0
 (ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ))
 (ckaBfsRecvOpCap ℓ w (sessQueryMaxF8 ℓ n / 9)) 3250000 3100000)
 (hBv : Wd.s (.base .bv256) () ≤ 6)
 (hSplit : SOKw A Wd (fun _ => True) (lRE (ckaTargetIface ℓ Pt) hw0 (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam))
 (fun _ y => y = ((), (idOf .A, idOf .B))) 560000) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool :=
      redCKAAuthDFPaperBucketProgGen (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps tL par
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let R' := compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    let Reach : ℕ → R'.σ.denote → Prop := fun m st =>
      ValFitsW w (sEnc) R'.σ st ∧
      st.2 = (idOf .A, idOf .B) ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 4) (q - m) B0 (2 * (q - m))
        (ckaBucketVpInv (q - m) (q - m) ((q - m) * 25000)) (ckaRecOK ℓ) st.1.1.1
    SOKw A Wd (fun _ => True) (lRC (ckaTargetIface ℓ Pt) hw0 R'.init)
      (fun _ v => Reach q v.2) xDI := by
  intro B0 R M R' Reach
  have hInitCore := redCKAAuthDFPaperBucketProgGen_init_sessOK (hw0 := hw0) (A := A) (Wd := Wd)
    (B0 := B0) (L := q + 1) (B := B0) (Δcka := 1) (Δbucket := 4)
    (qep := qep_c + 1) (maxSkip := maxForwardJumps) idOf tL par
    (initCKAEStateC_gsOK_sessOK (BsBv256 := 6) idOf B0 B0 (2 * q + 4) B0 hw64 ⟨true, tL, 0⟩
      hCkaOps hBv (fun _ h => h))
  have hInitLift := ckaDFCompilePureAuxRed_init_sessOK C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt) idOf M.opMacro M.sampMacro M.queryMacro R (Pin := fun _ => True)
    (Qout := fun y => y.2.2 = (idOf .A, idOf .B) ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 4) 0 B0 0 (ckaBucketVpInv 0 0 0) (ckaRecOK ℓ) y.2.1.1.1)
    hSplit
    (hInitCore.conseq (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h) (fun _ _ _ h => h) le_rfl)
    (fun _ h => ⟨rfl, h.1⟩)
  refine (sessOK_with_valFitsW hInitLift).conseq (fun _ h => h) ?_ ?_
  · intro _ y _ ⟨⟨haux, hgs⟩, hv⟩
    refine ⟨hv.2, haux, ?_⟩
    rw [Nat.sub_self]
    exact hgs
  · exact (show 560000 + (2 * 6 + (6360000 + 0) + (6 * (0 + 3100000 + 6350000) + 2 * 0 + 2 * 0)) ≤
      ckaUXInit by dsimp only [ckaUXInit]; norm_num).trans hxDI

private theorem raw_B_cka_u_fin_sessOK {qep_c xDF : ℕ}
 {hw0 : 0 < w}
 {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
 {Wd : SiteD (aSessOps)
 (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
 (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (_hqep_c : qep_c ≤ q + 4)
 (idOf : Party → IdentityKey) (tL : Option ℕ)
 (htL3 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + (2 + 1))) (par : Bool)
 (m : ℕ) (_hm : m ≤ q) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool :=
      redCKAAuthDFPaperBucketProgGen (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps tL par
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let R' := compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    let Reach : ℕ → R'.σ.denote → Prop := fun m st =>
      ValFitsW w (sEnc) R'.σ st ∧
      st.2 = (idOf .A, idOf .B) ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 4) (q - m) B0 (2 * (q - m))
        (ckaBucketVpInv (q - m) (q - m) ((q - m) * 25000)) (ckaRecOK ℓ) st.1.1.1
    SOKw A Wd (fun ρ => Reach m (envHd ρ)) (lRC (ckaTargetIface ℓ Pt) hw0 R'.finish)
      (fun _ _ => True) xDF := by
  intro B0 R M R' Reach
  exact (compileCkaDF_bucket_finish_sessOK (hw0 := hw0) (A := A) (Wd := Wd)
    (B0 := B0) (L := q + 1) (B := B0) (Δcka := 1) (Δbucket := 4)
    (qep := qep_c + 1) (maxSkip := maxForwardJumps) idOf tL par hw64
    (fits_const_le hw64 (by omega)) (fits_const_le hw64 (by norm_num)) htL3
    (fun st1 => GsOK (fSortCKA ℓ Pt) (2 * q + 4) (q - m) B0 (2 * (q - m))
      (ckaBucketVpInv (q - m) (q - m) ((q - m) * 25000)) (ckaRecOK ℓ) st1.1.1)).conseq
    (fun _ hR => ⟨hR.2.2, hR.2.1⟩) (fun _ _ _ _ => trivial) (Nat.zero_le xDF)

private theorem primQueryBnd_cka_opCap_qPtEq_le [Inhabited Pt]
 (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 {A : AnsPred (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)}
 (hfin : GsuppFiniteAll (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0) A)
 (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    (primQueryBnd_cka_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 hw64 hw192 hfin hPt768).qPtEq ≤ 3250000 := by
  dsimp only [primQueryBnd_cka_opCap, OuterDFCkaSendWitness.primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
  omega

end AutoVars


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {n : ℕ} {q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

local notation "sEnc" => aEnc ℓ Pt

private theorem raw_B_cka_u_init_sessOK_opCap [Inhabited Pt]
 {qep_ref qep_c xDI : ℕ}
 (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep_ref q n) n)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (hfin : GsuppFiniteAll (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
 (pos_of_ramWordWindow hWin))
 (ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap))
 (tL : Option ℕ) (par : Bool) (hxDI : ckaUXInit ≤ xDI) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let qc := ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      ckaPrngAnsCap
    let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool :=
      redCKAAuthDFPaperBucketProgGen (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps tL par
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let R' := compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    let Reach : ℕ → R'.σ.denote → Prop := fun m st =>
      ValFitsW w (sEnc) R'.σ st ∧
      st.2 = (idOf .A, idOf .B) ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 4) (q - m) B0 (2 * (q - m))
        (ckaBucketVpInv (q - m) (q - m) ((q - m) * 25000)) (ckaRecOK ℓ) st.1.1.1
    SessOK (I := sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)
      w (sEnc) (ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W
      (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 R'.init)
      (fun _ v => Reach q v.2) xDI := by
  intro hw0 idOf B0 qc R M R' Reach
  have hmf : maxForwardJumps = 25000 := rfl
  have hbc := sessOpByteCap_eq ℓ
  have hB0Fit : Fits w (B0 + maxForwardJumps) := fits_const_le hWin.1 (by dsimp only [B0]; rw [hmf]; omega)
  have hBFit : Fits w B0 := fits_const_le hWin.1 (by dsimp only [B0]; rw [hmf]; omega)
  have hHeadSend : FitsBytesHead w ℓ
      (max (sessOpByteCap ℓ + sessSendByteCap ℓ + sessSendByteCap ℓ) (sessOpByteCap ℓ)) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by
      dsimp only [sessSendByteCap]; rw [hbc]
      have : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
      omega)
  have hHeadRecv : FitsBytesHead w ℓ (2 * (sessQueryMaxF8 ℓ n / 9) + 80) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by
      dsimp only [sessQueryMaxF8]
      have : (2 : ℕ) ^ 22 = 4194304 := by norm_num
      have : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
      omega)
  have hCkaOps := ckaOpCerts_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 hWin.1 hWin.2 hPt hfin idOf B0 B0
    (sessSendByteCap ℓ) (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9) hB0Fit hBFit hHeadSend hHeadRecv
  exact raw_B_cka_u_init_sessOK (n := n) (qep_c := qep_c) hWin.1 idOf tL par hxDI hCkaOps le_rfl
    (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      hWin.1 hWin.2 RAMMacros.none idOf hfin qc)

private theorem raw_B_cka_u_handle_sessOK_opCap [Inhabited Pt]
 {qep_ref qep_c xDS : ℕ}
 (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep_ref q n) n)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (hfin : GsuppFiniteAll (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
 (pos_of_ramWordWindow hWin))
 (ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap))
 (hqep_c : qep_c ≤ q + 4)
 (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep_c + 1 + 1)) (par : Bool)
 (hxDS : ckaUXStep ℓ n q ≤ xDS)
 (m : ℕ) (hm : m < q) (t : (Fig8DFG Pt ℓ).Domain) (ht : outerDFQinOf Pt ℓ w n t) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let idOf := idsOf idA idB
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let qc := ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      ckaPrngAnsCap
    let R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool :=
      redCKAAuthDFPaperBucketProgGen (q + 1) B0 1 4 (qep_c + 1) maxForwardJumps tL par
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    let R' := compilePureAuxRed M (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
    let Reach : ℕ → R'.σ.denote → Prop := fun m st =>
      ValFitsW w (sEnc) R'.σ st ∧
      st.2 = (idOf .A, idOf .B) ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 4) (q - m) B0 (2 * (q - m))
        (ckaBucketVpInv (q - m) (q - m) ((q - m) * 25000)) (ckaRecOK ℓ) st.1.1.1
    SessOK (I := sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)
      w (sEnc) (ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W
      (fun ρ => Reach (m + 1) (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodecDF ℓ Pt).qenc t)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 R'.handle)
      (fun _ v => Reach m v.2 ∧ Fig8DFRMatch t v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1)
      xDS := by
  intro hw0 idOf B0 qc R M R' Reach
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hmf : maxForwardJumps = 25000 := rfl
  have hbc := sessOpByteCap_eq ℓ
  have hB0Fit : Fits w (B0 + maxForwardJumps) := fits_const_le hw64 (by dsimp only [B0]; rw [hmf]; omega)
  have hBFit : Fits w B0 := fits_const_le hw64 (by dsimp only [B0]; rw [hmf]; omega)
  have hHeadSend : FitsBytesHead w ℓ
      (max (sessOpByteCap ℓ + sessSendByteCap ℓ + sessSendByteCap ℓ) (sessOpByteCap ℓ)) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by
      dsimp only [sessSendByteCap]; rw [hbc]
      have : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
      omega)
  have hHeadRecv : FitsBytesHead w ℓ (2 * (sessQueryMaxF8 ℓ n / 9) + 80) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by
      dsimp only [sessQueryMaxF8]
      have : (2 : ℕ) ^ 22 = 4194304 := by norm_num
      have : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
      omega)
  have hHeadEqE : FitsBytesHead w ℓ (2 * max (sessOpByteCap ℓ) (sessQueryMaxF8 ℓ n / 9)) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by
      dsimp only [sessQueryMaxF8]; rw [hbc]
      have : (2 : ℕ) ^ 22 = 4194304 := by norm_num
      have : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
      omega)
  have hHeadEqM : FitsBytesHead w ℓ (2 * max (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9 + 8)) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by
      dsimp only [sessQueryMaxF8, sessSendByteCap]
      have : (2 : ℕ) ^ 22 = 4194304 := by norm_num
      have : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
      omega)
  have hCkaOps := ckaOpCerts_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 hw64 hw192 hPt hfin idOf B0 B0
    (sessSendByteCap ℓ) (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9) hB0Fit hBFit hHeadSend hHeadRecv
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 :=
    fun p => (hPt p).trans (by decide)
  have hPtEq := primQueryBnd_cka_opCap_qPtEq_le hw0 hw64 hw192 hfin hPt768
  have hQCh : ∀ x, (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.q (.inr (.inr .chall)) x ≤ 750000 :=
    fun x => (ckaSessQueryCode_opCap_chal_le C K Dh encPt encT decT lam hw0 (sessOpAnsCap ℓ)
      .chall x).trans (by dsimp only [ckaTagTightXQ, ckaPrngAnsCap]; omega)
  have hQS : ∀ x, (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.q (.inr (.inr .send)) x ≤ 750000 :=
    fun x => (ckaSessQueryCode_opCap_chal_le C K Dh encPt encT decT lam hw0 (sessOpAnsCap ℓ)
      .send x).trans (by dsimp only [ckaTagTightXQ, ckaPrngAnsCap]; omega)
  have hQSB : ∀ x, (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.q (.inr (.inr .sendBad)) x ≤ 750000 :=
    fun x => (ckaSessQueryCode_opCap_chal_le C K Dh encPt encT decT lam hw0 (sessOpAnsCap ℓ)
      .sendBad x).trans (by dsimp only [ckaTagTightXQ, ckaPrngAnsCap]; omega)
  have hQR : ∀ x, (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.q (.inr (.inr .receive)) x ≤ 750000 :=
    fun x => (ckaSessQueryCode_opCap_chal_le C K Dh encPt encT decT lam hw0 (sessOpAnsCap ℓ)
      .receive x).trans (by dsimp only [ckaTagTightXQ, ckaPrngAnsCap]; omega)
  have hQCr : ∀ x, (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W.q (.inr (.inr .corr)) x ≤ 800000 :=
    fun x => (ckaSessQueryCode_opCap_chal_le C K Dh encPt encT decT lam hw0 (sessOpAnsCap ℓ)
      .corr x).trans (by dsimp only [ckaTagTightXQ, ckaPrngAnsCap]; omega)
  have htL_le : ∀ l, tL = some l → l + 4 ≤ qep_c + 2 := fun l hl => by
    subst hl; exact admissibleLastLeakGuesses_some_add_le htL
  have htL4 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 4) := fun l hl => by
    have h := htL_le l hl
    exact ⟨fits_const_le hw64 (by omega), fits_const_le hw64 (by omega)⟩
  have hTH : Fits w (healEpoch tL + 1) := by
    cases hs : tL with
    | none => exact fits_const_le hw64 (by dsimp only [healEpoch]; norm_num)
    | some l =>
      have h := htL_le l hs
      exact fits_const_le hw64 (by dsimp only [healEpoch]; omega)
  exact raw_B_cka_u_handle_sessOK hw64 hℓ hq32 hPt idOf hqep_c tL htL4 hTH par hxDS hHeadEqE hHeadEqM hCkaOps
    (primQueryBnd_cka_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 hw64 hw192 hfin hPt768)
    le_rfl hPtEq hQCh hQS hQSB hQR hQCr m hm t ht

/-- Closed `Nonempty (DFSimPkg …)` theorem for active `redCKAAuthDFPaperBucketAtomicProg`
(`qep_c ≤ q + 4` and `tL ∈ admissibleLastLeakGuesses 4 (qep_c + 1 + 1)`), checked as a `Prop`
theorem over opaque `SessOK` certificates to avoid kernel zeta-expansion. -/
private theorem raw_B_cka_u_nonempty_dfSimPkg [Inhabited Pt]
 {qep_ref qep_c xDI xDS xDF : ℕ}
 (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep_ref q n) n)
 (hLaw : LawfulBitCodec Pt)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (hqep_c : qep_c ≤ q + 4)
 (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep_c + 1 + 1)) (par : Bool)
 (hxDI : ckaUXInit ≤ xDI) (hxDS : ckaUXStep ℓ n q ≤ xDS) :
    Nonempty (DFSimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (ckaSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      (outerDFQinOf Pt ℓ w n) q xDI xDS xDF
      (redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam
        (qep_c + 1) q tL par)) := by
  have hfin : GsuppFiniteAll (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
        (pos_of_ramWordWindow hWin))
      (ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap) :=
    cka_gsuppFiniteAll_opCap (capChal := ckaPrngAnsCap) (capMax := outerPrimCap ℓ) hLaw
      (sessOpAnsCap_le_primCap ℓ) (by dsimp only [ckaPrngAnsCap, outerPrimCap]; omega)
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin))
  have hQinVal : ∀ t : (Fig8DFG Pt ℓ).Domain, outerDFQinOf Pt ℓ w n t →
      ValFitsW w (sEnc) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t) := by
    intro t ht
    obtain ⟨hnf, hlen⟩ := outerDFQinOf_hQin t ht
    exact valFitsW_qenc_of_natFieldsFit_and_fits t hnf (lt_of_le_of_lt hlen (outerDF_qMaxFit hWin hℓ hW))
  have htL3 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + (2 + 1)) := fun l hl => by
    subst hl
    have h := admissibleLastLeakGuesses_some_add_le htL
    exact ⟨fits_const_le hWin.1 (by omega), fits_const_le hWin.1 (by omega)⟩
  have hActEq : redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep_c + 1) q tL par =
      compilePureAuxRed
        (ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam
          ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
        (redCKAAuthDFPaperBucketProgGen (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4
          (qep_c + 1) maxForwardJumps tL par :
          CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam
            ((q + 1) * (maxForwardJumps + 1))) (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _
            .unit .unit .bool .bool) :=
    Computational.Proofs.ReductionDsl.MacroLift.guardRed_pos hℓ
      (compilePureAuxRed (ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam
          ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
        (redCKAAuthDFPaperBucketProgGen (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4
          (qep_c + 1) maxForwardJumps tL par :
          CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idsOf idA idB) lam
            ((q + 1) * (maxForwardJumps + 1))) (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ) _
            .unit .unit .bool .bool))
      .unit (.inl .none) (.bool false)
  have hOpsR' : RedOps (fun o => Computational.Proofs.WordRAM.Session.Fig8ExtCode.fig8UnliftedOpB o = true)
      (compilePureAuxRed (ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam
          ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256)))
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam)
        (redCKAAuthDFPaperBucketProgGen (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4
          (qep_c + 1) maxForwardJumps tL par)) :=
    Eq.mp (congrArg (RedOps (fun o => Computational.Proofs.WordRAM.Session.Fig8ExtCode.fig8UnliftedOpB o = true))
        ((B_cka_u_clamped_le_eq C K idA idB Dh encPt encT decT lam hqep_c tL par).trans hActEq))
      (v1SessionRedsHaltedClamped_B_cka_u_redOps (Pt := Pt) (ℓ := ℓ) (qep := qep_c)
        (q := q) C K idA idB Dh encPt encT decT lam tL par)
  exact ⟨cast (congrArg
      (DFSimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
        (ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
        (ckaSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
        (outerDFQinOf Pt ℓ w n) q xDI xDS xDF)
      hActEq.symm)
    (DFSimPkg.of_sessOK hWin.1 hWin.2 hfin
      (ckaSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      _ hOpsR'
      (fun m st =>
        ValFitsW w (sEnc) _ st ∧
        st.2 = ((idsOf idA idB) .A, (idsOf idA idB) .B) ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 4) (q - m) ((q + 1) * (maxForwardJumps + 1)) (2 * (q - m))
          (ckaBucketVpInv (q - m) (q - m) ((q - m) * 25000)) (ckaRecOK ℓ) st.1.1.1)
      hQinVal (fun _ _ _ hR => hR.1)
      (raw_B_cka_u_init_sessOK_opCap hWin hℓ hq32 hW hPt C K idA idB Dh encPt encT decT lam hfin tL par hxDI)
      (raw_B_cka_u_handle_sessOK_opCap hWin hℓ hq32 hW hPt C K idA idB Dh encPt encT decT lam
        hfin hqep_c tL htL par hxDS)
      (raw_B_cka_u_fin_sessOK (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (hw0 := pos_of_ramWordWindow hWin)
        (A := ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
        (Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
          (ckaSessQueryCode_opCap w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)).W)
        (xDF := xDF) hWin.1 hq32 hqep_c (idsOf idA idB) tL htL3 par))⟩

/-! ## §5. Clamped `B_cka_u_pkg` & `B_cka_u_unliftSimHoles` Exports (`#57` `SESS-ODF-7`) -/

private theorem B_cka_u_nonempty_pkg [Inhabited Pt]
 {qep xDI xDS xDF : ℕ}
 (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
 (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
 (hLaw : LawfulBitCodec Pt)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
 (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
 (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
 (hxDI : ckaUXInit ≤ xDI) (hxDS : ckaUXStep ℓ n q ≤ xDS) :
    Nonempty (DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).B_cka_u tL par)) := by
  by_cases hq : qep ≤ q + 4
  · obtain ⟨pkg⟩ := raw_B_cka_u_nonempty_dfSimPkg (xDF := xDF)
      hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT lam hq tL htL par hxDI hxDS
    exact ⟨cast (congrArg (DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF)
        (B_cka_u_clamped_le_eq C K idA idB Dh encPt encT decT lam hq tL par).symm) pkg⟩
  · by_cases hc : tL ∈ admissibleLastLeakGuesses 4 (((q + 4) + 1) + 1)
    · obtain ⟨pkg⟩ := raw_B_cka_u_nonempty_dfSimPkg (xDF := xDF)
        hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT lam le_rfl tL hc par hxDI hxDS
      exact ⟨cast (congrArg (DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF)
          (B_cka_u_clamped_gt_active_eq C K idA idB Dh encPt encT decT lam
            (Nat.lt_of_not_ge hq) tL hc par).symm) pkg⟩
    · have hw0 : 0 < w := pos_of_ramWordWindow hWin
      have hfin : GsuppFiniteAll (sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0)
          (ckaChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) :=
        cka_gsuppFiniteAll_opCap (capChal := ckaPrngAnsCap) (capMax := outerPrimCap ℓ) hLaw
          (sessOpAnsCap_le_primCap ℓ) (by dsimp only [ckaPrngAnsCap, outerPrimCap]; omega)
          (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)
      exact ⟨cast (congrArg (DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF)
          (B_cka_u_clamped_gt_dummy_eq C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq) tL hc par).symm)
        ((dummyFig8SmDFRed_dfSimPkg hWin.1 hWin.2 C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) n q hfin
          (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap)
          (outerDFQinOf Pt ℓ w n)
          (fun t ht => by
            obtain ⟨hnf, hlen⟩ := outerDFQinOf_hQin t ht
            exact valFitsW_qenc_of_natFieldsFit_and_fits t hnf
              (lt_of_le_of_lt hlen (outerDF_qMaxFit hWin hℓ hW)))
          q).mono_bounds (Nat.zero_le xDI) (Nat.zero_le xDS) (Nat.zero_le xDF))⟩

end AutoVars

/-- **Parametric `#57` (`SESS-ODF-7`, `B_cka_u`) `DFPkgCka`** on `v1SessionRedsHaltedClamped`
at any `(xDI, xDS, xDF)` with `ckaUXInit ≤ xDI` and `ckaUXStep ℓ n q ≤ xDS`, with **zero**
residual assumptions. -/
@[local irreducible] noncomputable def B_cka_u_pkg {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n qep q xDI xDS xDF : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (hxDI : ckaUXInit ≤ xDI) (hxDS : ckaUXStep ℓ n q ≤ xDS) :
    DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par) :=
  Classical.choice
    (B_cka_u_nonempty_pkg hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT lam tL htL par hxDI hxDS)

/-- **Specialized `B_cka_u` `DFPkgCka`** at the concrete `OuterDF` constants
(`xDI := outerDFXI ℓ q`, `xDS := outerDFXS ℓ n q`, `xDF := outerDFXF`), directly pluggable into
`OuterDFSimPkgs.B_cka_u`. -/
noncomputable def B_cka_u_pkg_ruled {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool) :
    DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par) :=
  B_cka_u_pkg hWin hℓ hq32 hW hLaw hPt C K idA idB Dh encPt encT decT lam tL htL par
    (ckaUXInit_le_outerDFXI ℓ q) (ckaUXStep_le_outerDFXS ℓ n q)

/-- **Parametric `SessAdvUnliftSimHoles` for `#57` (`SESS-ODF-7`, `B_cka_u`)** at any
`(tD, tS, xDI, xDS, xDF)` satisfying `OuterDFBudgetOK ℓ w n q tD tS xDI xDS xDF Δ`,
`ckaUXInit ≤ xDI`, and `ckaUXStep ℓ n q ≤ xDS`. -/
theorem B_cka_u_unliftSimHoles {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q tD tS xDI xDS xDF Δ : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hBdg : OuterDFBudgetOK ℓ w n q tD tS xDI xDS xDF Δ) (hxDI : ckaUXInit ≤ xDI) (hxDS : ckaUXStep ℓ n q ≤ xDS)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool) :
    SessAdvUnliftSimHoles (fun _ _ => True) (ckaWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ)) w q
      (sessionClassesAbs Pt ℓ w n q).df
      ((outerDFParamsAt ℓ w (pos_of_ramWordWindow hWin) n extraTbl
        C K idA idB Dh encPt encT decT lam qep q tD tS xDI xDS xDF).B_cka_u tL par)
      (fig8ToSessOps K decT ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
          q).B_cka_u tL par)) := by
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hlen⟩ := hPtF
    exact fun p => (hlen p).trans_le hk
  exact outerDFInst_B_cka_u hWin hℓ hW hLaw hPtF hBdg extraTbl C K idA idB Dh encPt encT decT lam tL htL par
    (B_cka_u_pkg hWin hℓ hq32 hW hLaw hPt512 C K idA idB Dh encPt encT decT lam tL htL par hxDI hxDS)
    (outerDFHCost_B_cka_u hWin hW C K idA idB Dh encPt encT decT lam tL htL par)

end Computational.Proofs.WordRAM.Session.OuterDFCkaUPkg

