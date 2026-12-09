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
(satisfying SAUD-6 Check-9): `B_cka_u_pkg`, `B_cka_u_pkg_ruled`, and `B_cka_u_unliftSimHoles`.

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
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg Fig8DFROutBound
  dummyFig8SmDFRed_dfSimPkg valFitsW_qenc_of_natFieldsFit_and_fits)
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
  have hpow : (2 : ℕ) ^ 42 = 4398046511104 := by norm_num
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  rw [hpow, h20]; omega

private theorem ckaU_handle_budget_le_aux {ℓ n q k Bfr : ℕ} (hk : k < q)
    (hBfr : Bfr ≤ 489 * n + 64000 * ℓ + 158100000000) :
    max (max (max (max (ckaBstartSendOpCap + max 65000 (ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ)))
            (2 * k * (3250000 + 44000000) + (25550000 + Bfr) + 1550000 + 310000000))
          (2 * k * (3250000 + 44000000) + (25550000 + Bfr) + max 1550000 0))
        (0 + (0 + 0) + 800000))
      (2 * (2 * k * (3250000 + 44000000)) + 3250000 + (25550000 + Bfr) + max 1550000 0) ≤
    ckaUXStep ℓ n q := by
  have hm0 : max 1550000 0 = 1550000 := by decide
  rw [hm0]; dsimp only [ckaUXStep, ckaBstartSendOpCap, ckaBfsSendOpCap, sessSendByteCap]
  refine Nat.max_le.2 ⟨Nat.max_le.2 ⟨Nat.max_le.2 ⟨Nat.max_le.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact (Nat.add_le_add_left (Nat.max_le.2 ⟨by omega, le_rfl⟩) _).trans (by omega)
  all_goals omega

private theorem ckaU_handle_budget_le {ℓ w n q k : ℕ} (hw64 : 64 ≤ w) (hk : k < q) :
    let serB := sessQueryMaxF8 ℓ n / 9
    max (max (max (max (ckaBstartSendOpCap + max 65000 (ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ)))
            (2 * k * (3250000 + 44000000) + (25550000 + ckaBfsRecvOpCap ℓ w serB) + 1550000 + 310000000))
          (2 * k * (3250000 + 44000000) + (25550000 + ckaBfsRecvOpCap ℓ w serB) + max 1550000 0))
        (0 + (0 + 0) + 800000))
      (2 * (2 * k * (3250000 + 44000000)) + 3250000 + (25550000 + ckaBfsRecvOpCap ℓ w serB) + max 1550000 0) ≤
    ckaUXStep ℓ n q :=
  ckaU_handle_budget_le_aux hk (ckaBfsRecvOpCap_le_of_queryMaxF8 hw64 (Nat.mul_div_le (sessQueryMaxF8 ℓ n) 9))

private theorem engineWordFit_cka_u {w q qep_c k : ℕ} (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hqep : qep_c ≤ q + 4) (hk : k < q) :
    EngineWordFit w (q + 1) (2 + 1) (qep_c + 1) maxForwardJumps 0 0
      (2 * q + 4) k ((q + 1) * (maxForwardJumps + 1)) (2 * k + 2) := by
  have hmf : maxForwardJumps = 25000 := rfl
  exact
    { fit2 := fits_const_le hw64 (by norm_num)
      fitL1 := fits_const_le hw64 (by omega)
      fitEpDelta := fits_const_le hw64 (by omega)
      fitQep1 := fits_const_le hw64 (by omega)
      fitMaxAccSkip := fits_const_le hw64 (by rw [hmf]; omega)
      fitIdx1 := fits_const_le hw64 (by omega)
      fitUsed1 := fits_const_le hw64 (by omega)
      fitLShift := fits_const_le hw64 (by norm_num)
      fitTStar := fits_const_le hw64 (by norm_num) }

/-! ## §2. Payload, Record, Output, & Query Invariants -/

private def ckaHdrCtOK {ℓ : ℕ} {Pt : Type} (serB : ℕ)
    (hc : (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  hc.1.1 < 2 ^ 60 ∧ hc.2.1 < 2 ^ 60 ∧ hc.2.2.1.1.length ≤ serB

private def ckaRecOK (ℓ : ℕ) {Pt : Type}
    (r : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (cRecTy (KC := BitVec 256) (Γ := CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (CCoins := BitVec 256) (T := Pt) (I := Pt) (KR := BitVec 256) (RSt := BitVec 256)
        (K := BitVec 256) (SS := RatchetSenderState (BitVec 256))
        (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (M := LibsignalMsgPublicPart × Plain ℓ) (E := ℕ × LibsignalCiphertextWithSalt32))).denote) : Prop :=
  ckaSendMsgOK (sessSendByteCap ℓ) (sessSendByteCap ℓ) r.2.1 ∧ ckaSendCtOK (sessOpByteCap ℓ) r.2.2

private def ckaOutMsgOK {ℓ : ℕ} {Pt : Type} (serB : ℕ) (_t' _i' : ℕ)
    (m : (lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ) : Prop :=
  m.1.2.1.length + optBytesLen m.1.2.2.2 ≤ serB + 8

private def ckaRrOK {ℓ : ℕ} {Pt : Type} (epCap maxAccCap serB : ℕ) :
    (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (ckaRrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))).denote → Prop
  | .inl () => True
  | .inr (t', i', mOut) => t' ≤ epCap ∧ i' ≤ maxAccCap ∧ ∀ m', mOut = some m' → ckaOutMsgOK serB t' i' m'

private def ckaPsOK {ℓ : ℕ} {Pt : Type} (q : ℕ)
    (ps : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt)
      (ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))).denote) : Prop :=
  ∃ vp, ckaBucketVpInv q q (q * 25000) vp ∧ psSameShapeAsVp ps vp

private def ckaDFQueryOK (ℓ n : ℕ) {Pt : Type} :
    (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (ckaDFQueryTy ℓ Pt)).denote → Prop
  | .inl (.inl (.inl (.inl (.inl x)))) => ckaSendMsgOK (sessSendByteCap ℓ) (sessSendByteCap ℓ) x.2.1
  | .inl (.inl (.inl (.inl (.inr _)))) => True
  | .inl (.inl (.inl (.inr x))) => ckaHdrCtOK (sessQueryMaxF8 ℓ n / 9) x.2
  | .inl (.inl (.inr x)) => ckaHdrCtOK (sessQueryMaxF8 ℓ n / 9) x.2
  | .inl (.inr _) => True
  | .inr x => ckaHdrCtOK (sessQueryMaxF8 ℓ n / 9) x.2.1 ∧ ckaHdrCtOK (sessQueryMaxF8 ℓ n / 9) x.2.2

private theorem ckaHdrCtOK_of_fig8Ct {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {B : ℕ}
    (c : CryptoGames.Ratchet.LibsignalSim.Fig8C Pt)
    (h60 : natFieldsFit 60 (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtV (ℓ := ℓ) (Pt := Pt)) c)
    (hlen : (BitCodec.encode c).length ≤ B) :
    ckaHdrCtOK (ℓ := ℓ) (Pt := Pt) (B / 9) (fig8CtV (ℓ := ℓ) (Pt := Pt) c) := by
  rcases c with ⟨⟨ep, t?⟩, lct⟩
  have h2 : lctOfV (ℓ := ℓ) (Pt := Pt) (lctV lct) = lct := congrArg Prod.snd (fig8CtOfV_fig8CtV ((ep, t?), lct))
  generalize hv : lctV (ℓ := ℓ) (Pt := Pt) lct = lv at h2
  rcases lv with ⟨(idx : ℕ), ⟨(ct : Bytes), tag⟩, salt⟩
  have hlctLen : (BitCodec.encode lct).length = (BitCodec.encode idx).length + (9 * ct.length + 1) + 320 := by
    rw [← h2]; exact encode_lctOfV_len_eq idx ct tag salt
  change (BitCodec.encode (ep, t?) ++ BitCodec.encode lct).length ≤ B at hlen
  rw [List.length_append, hlctLen] at hlen
  dsimp only [fig8CtV, natFieldsFit] at h60 ⊢; rw [hv] at h60 ⊢
  exact ⟨h60.1.1, h60.2.1, by dsimp only; omega⟩

private theorem ckaDFQueryOK_of_outerDFQinOf {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (t : (Fig8DFG Pt ℓ).Domain) (ht : outerDFQinOf Pt ℓ w n t) :
    ckaDFQueryOK ℓ n (adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc t)) := by
  obtain ⟨_, hfit, h60⟩ := ht
  rcases t with (((((⟨p, ⟨pub, plain⟩, r⟩ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _) | ⟨p, c1, c2⟩)
  · have hlen : (false :: false :: false :: false :: false :: (BitCodec.encode p ++ ((BitCodec.encode pub ++ BitCodec.encode plain) ++ BitCodec.encode r))).length ≤ sessSendMaxF8 ℓ := hfit
    simp only [List.length_cons, List.length_append, sessSendMaxF8] at hlen
    have hpubEq := lpubOfV_lpubV (ℓ := ℓ) (Pt := Pt) pub
    generalize hv : lpubV (ℓ := ℓ) (Pt := Pt) pub = pv at hpubEq
    rcases pv with ⟨pn, (pq : Bytes), salt, (addrs? : Option Bytes)⟩
    change ckaSendMsgOK (sessSendByteCap ℓ) (sessSendByteCap ℓ) (lpubV pub, plain)
    rw [hv]; dsimp only [ckaSendMsgOK, sessSendByteCap]
    have hpow : (2 : ℕ) ^ 20 = 1048576 := by norm_num
    have hpLen := encode_lpubOfV_len_eq (ℓ := ℓ) (Pt := Pt) pn pq salt addrs?
    rw [hpubEq] at hpLen; rw [hpow, hpLen] at hlen
    cases addrs? <;> (dsimp only [optBytesLen] at hlen ⊢; omega)
  · trivial
  · have hlen : (false :: false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ sessQueryMaxF8 ℓ n := hfit
    simp only [List.length_cons, List.length_append] at hlen
    exact ckaHdrCtOK_of_fig8Ct c h60.2 (by omega)
  · have hlen : (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ sessQueryMaxF8 ℓ n := hfit
    simp only [List.length_cons, List.length_append] at hlen
    exact ckaHdrCtOK_of_fig8Ct c h60.2 (by omega)
  · trivial
  · have hlen : (true :: (BitCodec.encode p ++ (BitCodec.encode c1 ++ BitCodec.encode c2))).length ≤ sessQueryMaxF8 ℓ n := hfit
    simp only [List.length_cons, List.length_append] at hlen
    exact ⟨ckaHdrCtOK_of_fig8Ct c1 h60.2.1 (by omega), ckaHdrCtOK_of_fig8Ct c2 h60.2.2 (by omega)⟩

private theorem outBound_of_handle_out {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (t : (Fig8DFG Pt ℓ).Domain) (r : (fig8SrcRDFT ℓ Pt).denote) (hout :
      let B0 := (q + 1) * (maxForwardJumps + 1); let serB := sessQueryMaxF8 ℓ n / 9
      match r with
      | .inl (.inl (.inl (.inl (.inl ct?)))) => ∀ hc, ct? = some hc → ckaSendCtOK (sessOpByteCap ℓ) hc
      | .inl (.inl (.inl (.inl (.inr ct?)))) => ct? = none
      | .inl (.inl (.inl (.inr rr?))) | .inl (.inl (.inr rr?)) | .inr rr? =>
          ∀ rr, rr? = some rr → ckaRrOK (2 * q + 4) B0 serB rr
      | .inl (.inr ps?) => ∀ ps, ps? = some ps → ckaPsOK q ps) :
    Fig8DFRMatch t (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc t)) ∧
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (adaptRDFVal r ((fig8SmCodecDF ℓ Pt).qenc t)) := by
  have hmf : maxForwardJumps = 25000 := rfl
  have hbc := sessOpByteCap_eq ℓ
  have h32 : (2 : ℕ) ^ 32 = 4294967296 := by norm_num
  have h60 : (2 : ℕ) ^ 60 = 1152921504606846976 := by norm_num
  have hq32' : 2 * (q + 1) + 25002 < 4294967296 := by rwa [h32] at hq32
  have hrrBound : ∀ rr, ckaRrOK (2 * q + 4) ((q + 1) * (maxForwardJumps + 1)) (sessQueryMaxF8 ℓ n / 9) rr →
      Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr))) := by
    rintro (⟨⟩ | ⟨(ep : ℕ), (i : ℕ), mOut⟩) hrr
    · exact fig8DFROutBound_arm1_rejected w n q
    · dsimp only [ckaRrOK] at hrr; obtain ⟨hep, hi, hm⟩ := hrr
      have hep' : (ep : ℕ) ≤ 2 * q + 4 := hep
      have hi' : (i : ℕ) ≤ (q + 1) * 25001 := by rwa [hmf] at hi
      have hep60 : ep < 2 ^ 60 := by rw [h60]; omega
      have hi60 : i < 2 ^ 60 := by rw [h60]; nlinarith
      cases mOut with
      | none => exact fig8DFROutBound_arm1_accepted_none hep60 hi60
      | some pm =>
        rcases pm with ⟨⟨pn, (pq : Bytes), salt, (addrs? : Option Bytes)⟩, m⟩
        have hmOK := hm _ rfl
        refine fig8DFROutBound_arm1_accepted_some hep60 hi60 ?_
        dsimp only [ckaOutMsgOK, sessQueryMaxF8] at hmOK
        have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
        have h25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
        rw [h22] at hmOK; rw [h25]
        cases addrs? <;> (dsimp only [optBytesLen] at hmOK ⊢; omega)
  refine fig8AdaptRDF_match_and_outBound t r ?_ ?_ ?_ ?_ ?_ ?_
  · intro hc hr; rw [hr] at hout; rcases hc with ⟨⟨ep, t?⟩, i, ⟨ct, tag⟩, salt⟩
    obtain ⟨hep, hi, hct⟩ := hout _ rfl
    dsimp only at hct
    exact fig8DFROutBound_arm0_of_ctLen t? hep hi hPt (by
      rw [hbc] at hct; have h26 : (2 : ℕ) ^ 26 = 67108864 := (by norm_num); rw [h26]; omega)
  · intro hc hr; rw [hr] at hout; cases hout
  · intro rr hr; rw [hr] at hout; exact hrrBound rr (hout rr rfl)
  · intro rr hr; rw [hr] at hout; exact hrrBound rr (hout rr rfl)
  · intro ps hr; rw [hr] at hout; obtain ⟨vp, hvp, hsh⟩ := hout ps rfl
    rcases ps with ⟨p, rk, vs?, vrTbl, γv, cur?, (tc : ℕ)⟩
    rcases vp with ⟨_, _, _, _, _, _, _⟩
    obtain ⟨_, _, rfl, rfl, _, rfl⟩ := hsh
    dsimp only [ckaBucketVpInv] at hvp
    have htcLe : (tc : ℕ) ≤ q := hvp.1
    refine ⟨hvp.2.2.1, fig8DFROutBound_arm2_of_skippedSum hPt
      (fun ss hss => Nat.lt_of_le_of_lt (show (ss.2 : ℕ) ≤ q from hvp.2.1 ss hss) (by rw [h60]; omega))
      (htcLe.trans (by omega)) (Nat.lt_of_le_of_lt htcLe (by rw [h60]; omega))
      hvp.2.2.2.1 (hvp.2.2.2.2.trans (Nat.mul_le_mul (Nat.le_add_right q 2) (by decide)))⟩
  · intro rr hr; rw [hr] at hout; exact hrrBound rr (hout rr rfl)

private theorem sum_map_update_le : ∀ (ks : List ℕ) (_ : ks.Nodup) (f : ℕ → ℕ) (t0 newVal d : ℕ),
    newVal ≤ f t0 + d → (ks.map fun j => if j = t0 then newVal else f j).sum ≤ (ks.map f).sum + d
  | [], _, _, _, _, _, _ => by simp
  | j :: tl, hnd, f, t0, newVal, d, hle => by
      rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
      by_cases hj : j = t0
      · subst hj
        have hEq : (tl.map fun x => if x = j then newVal else f x) = tl.map f :=
          List.map_congr_left fun x hx => by simp [show x ≠ j from fun h => hnd.1 (h ▸ hx)]
        simp only [↓reduceIte, hEq]; omega
      · simp only [hj, ↓reduceIte]; have ih := sum_map_update_le tl hnd.2 f t0 newVal d hle; omega

/-! ## §3. Core `SessOK`, `DFSimPkg`, & Clamped `B_cka_u` Assembly -/

section Core

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sEnc" => aEnc ℓ Pt
local notation "lRE" => liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
local notation "lRC" => liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
local notation "ckaReI" => sessReI ℓ w Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
local notation "ckaA" => ckaChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "ckaQC" hw0:max => ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "ckaM" idOf:max B0:max => ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation "ckaAd" idOf:max => ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
local notation "B0_u" => (q + 1) * (maxForwardJumps + 1)

private abbrev ckaProg (idOf : Party → IdentityKey) (q qep_c : ℕ) (tL : Option ℕ) (par : Bool) :
    CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam ((q + 1) * (maxForwardJumps + 1)))
      (ckaSrcIface ℓ Pt) (Fig8DFG Pt ℓ)
      (CryptoGames.CKA.ckaSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool :=
  redCKAAuthDFPaperBucketProgGen (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4 (qep_c + 1) maxForwardJumps tL par

private def ckaUReach (idOf : Party → IdentityKey) (qep_c : ℕ) (tL : Option ℕ) (par : Bool)
    (m : ℕ) (st : (compilePureAuxRed (ckaM idOf B0_u) (ckaAd idOf)
      (ckaProg (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        idOf q qep_c tL par)).σ.denote) : Prop :=
  ValFitsW w sEnc _ st ∧ st.2 = (idOf .A, idOf .B) ∧
    GsOK (fSortCKA ℓ Pt) (2 * q + 4) (q - m) B0_u (2 * (q - m))
      (ckaBucketVpInv (q - m) (q - m) ((q - m) * 25000)) (ckaRecOK ℓ) st.1.1.1

private theorem sendHooksSOK_mono_post {hw0 : 0 < w}
    {A : AnsPred (ckaReI hw0)} {Wd : SiteD aSessOps (ckaReI hw0)}
    {B0 : ℕ} {idOf : Party → IdentityKey} {I₁ : Iface (ckaSrcSig ℓ Pt) (unifSpec + CkaG Pt)}
    (M : PureAuxBundle (ckaSrcSig ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp (ckaTargetIface ℓ Pt)) (.prod IdKey IdKey))
    (hk : CryptoGames.SM.Engine.HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) I₁
      (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) ckaHsTy)
    {AuxOK HsOK CtxOK VpPre VpMid VpPost VpPost' MsgOK CtOK} {epCap BstartSend BfsSend BdefE : ℕ}
    (h : SendHooksSOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := A) (Wd := Wd) M hk
      AuxOK HsOK CtxOK VpPre VpMid VpPost MsgOK CtOK epCap BstartSend BfsSend BdefE)
    (hImp : ∀ v, VpPost v → VpPost' v) :
    SendHooksSOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := A) (Wd := Wd) M hk
      AuxOK HsOK CtxOK VpPre VpMid VpPost' MsgOK CtOK epCap BstartSend BfsSend BdefE where
  vpPre_mid := h.vpPre_mid; vpMid_post v hv := hImp v (h.vpMid_post v hv)
  vpPre_tcur := h.vpPre_tcur; vpMid_tcur := h.vpMid_tcur
  startSend_ok := h.startSend_ok; defaultE_ok := h.defaultE_ok
  fsSend_ok {_Γ} hE ctxE pE tE ssE hdrE mE pairE s1E {P} hNo hPre :=
    (h.fsSend_ok hE ctxE pE tE ssE hdrE mE pairE s1E (P := P) hNo hPre).conseq (fun _ hp => hp)
      (fun _ _ _ ⟨hHs, hPost⟩ => ⟨hHs, fun v' ct hEq => ⟨hImp _ (hPost v' ct hEq).1, (hPost v' ct hEq).2⟩⟩) le_rfl

private theorem sessOK_with_valFitsW {hw0 : 0 < w} {A : AnsPred (ckaReI hw0)} {Wd : SiteD aSessOps (ckaReI hw0)}
    {Γ t P cm Q B} (h : SOKw A Wd (Γ := Γ) (t := t) P cm Q B) :
    SOKw A Wd P cm (fun ρ y => Q ρ y ∧ ValFitsW w sEnc t y) B where
  fits := h.fits; post ρ hp hρ y hy := ⟨h.post ρ hp hρ y hy, h.valFitsW hp hρ hy⟩; dyn := h.dyn

private theorem sessOK_of_and_envFitsW {hw0 : 0 < w} {A : AnsPred (ckaReI hw0)} {Wd : SiteD aSessOps (ckaReI hw0)}
    {Γ t P cm Q B} (h : SOKw A Wd (Γ := Γ) (t := t) (fun ρ => P ρ ∧ EnvFitsW w sEnc ρ) cm Q B) :
    SOKw A Wd P cm Q B where
  fits ρ hp hρ := h.fits ρ ⟨hp, hρ⟩ hρ; post ρ hp hρ y hy := h.post ρ ⟨hp, hρ⟩ hρ y hy
  dyn ρ hp hρ := h.dyn ρ ⟨hp, hρ⟩ hρ

-- 400k heartbeats (cap 4M): `initCKAEStateC` pairs 15 `cGsTy` state fields with `mkPartiesE`.
set_option maxHeartbeats 400000 in
private theorem initCKAEStateC_gsOK_sessOK {hw0 : 0 < w}
    {A : AnsPred (ckaReI hw0)} {Wd : SiteD aSessOps (ckaReI hw0)}
    (idOf : Party → IdentityKey) (B0 B epCap maxAccCap : ℕ) (hw64 : 64 ≤ w) (mo : Mode)
    {FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI BsBv256 : ℕ}
    (hOps : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B ckaSsInitPost ckaRsInitPost
      FsSendPre FsSendPost FsRecvPre FsRecvPost BinitA BinitB BckaSend BckaRecv BprngInit BprngUp
      BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.unit]) → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.unit]) =
        (idOf .A, idOf .B)) :
    SOKw A Wd P (lRC hw0 (compilePureAuxComp (ckaM idOf B0) (initCKAEStateC mo (.bool false))))
      (fun _ es => GsOK (fSortCKA ℓ Pt) epCap 0 maxAccCap 0 (ckaBucketVpInv 0 0 0) (ckaRecOK ℓ) es.1)
      (2 * BsBv256 + (BinitA + BinitB) + (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR)) := by
  let M := ckaM idOf B0; have h0 : Fits w 0 := fits_small hw64 (by norm_num)
  dsimp only [initCKAEStateC, compilePureAuxComp]
  refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True) (Bc := 0)
    (Bk := 2 * BsBv256 + (BinitA + BinitB) + (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR))
    (by rw [liftReC_ret_eq]; exact (liftReE_bool P false) <~T le_rfl) ?_) <~ (Nat.zero_add _).le
  refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True) (Bc := BsBv256)
    (Bk := (BsBv256 + (BinitA + BinitB)) + (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR))
    (liftReC_ckaSamp_kr (idOf := idOf) (B0 := B0) (Γ := [.bool, .unit])
      (P := fun ρ' => P (envTl ρ') ∧ True) (Bs := BsBv256) (A := A) (Wd := Wd) hw64 hBv) ?_) <~ (by omega)
  refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Bc := BsBv256 + (BinitA + BinitB))
    (Bk := 6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR)
    ((liftReC_ite (I := ckaTargetIface ℓ Pt) (Bb := 0) (Bbody := BsBv256 + (BinitA + BinitB))
      (liftReE_bool _ mo.tL.isNone)
      (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True) (Qb := fun _ _ => True)
        (Bc := BsBv256) (Bk := BinitA + BinitB)
        (liftReC_ckaSamp_kc (idOf := idOf) (B0 := B0) (Γ := [.base .kr, .bool, .unit])
          (Bs := BsBv256) (A := A) (Wd := Wd) hw64 hBv)
        (by
          rw [liftReC_ret_eq]
          let Γkc : List (Ty (ckaSrcSig ℓ Pt)) := [.base .kc, .base .kr, .bool, .unit]
          have hAuxKC : ∀ ρ : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γkc),
              (((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ true = mo.tL.isNone) ∧ True →
              ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γkc) = (idOf .A, idOf .B) :=
            fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩; exact haux r h.1.1.1.1
          exact (liftReE_pair
            (liftReE_some (liftReE_ckaOp .ckaInitA hOps.ckaInitA (Γ := Γkc) (a := .var .zero) ((liftReE_var _ _) <~T le_rfl) hAuxKC))
            (liftReE_some (liftReE_ckaOp .ckaInitB hOps.ckaInitB (Γ := Γkc) (a := .var .zero) ((liftReE_var _ _) <~T le_rfl) hAuxKC))) <~T (by omega)))
      (by rw [liftReC_ret_eq]; exact (liftReE_pair (liftReE_none _) (liftReE_none _)) <~T (by omega))) <~ (by omega)) ?_) <~ (by omega)
  rw [liftReC_ret_eq]
  let Γp : List (Ty (ckaSrcSig ℓ Pt)) := [.prod (.opt (.base .γ)) (.opt (.base .γ)), .base .kr, .bool, .unit]
  have hAuxP : ∀ ρ : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γp),
      ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True →
      ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γp) = (idOf .A, idOf .B) :=
    fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩; exact haux r h.1.1.1
  let eOut : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γp (.prod (.base .sig) (.base .k)) :=
    Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.prngUp
      (.pair (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.prngInit (.var (.succ .zero)))
        (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.lamI .unit))
  have hOut := (liftReE_ckaOp .prngUp hOps.prngUp (Γ := Γp)
    (a := .pair (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.prngInit (.var (.succ .zero)))
      (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.lamI .unit))
    ((liftReE_pair
      ((liftReE_ckaOp .prngInit hOps.prngInit (Γ := Γp) (a := .var (.succ .zero)) ((liftReE_var _ _) <~T le_rfl) hAuxP) <~T (Nat.zero_add _).le)
      ((liftReE_ckaOp .lamI hOps.lamI (Γ := Γp) (a := .unit) ((liftReE_unit _) <~T le_rfl) hAuxP) <~T (Nat.zero_add _).le)) <~T le_rfl) hAuxP) <~T le_rfl
  have hSS := liftReE_ckaOp .fsInitSender hOps.fsInitSender (Γ := Γp) (a := .snd eOut) ((liftReE_snd hOut) <~T le_rfl) hAuxP
  have hRS := liftReE_ckaOp .fsInitReceiver hOps.fsInitReceiver (Γ := Γp) (a := .snd eOut) ((liftReE_snd hOut) <~T le_rfl) hAuxP
  have hMk : SOKw A Wd (fun ρ => ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True)
      (lRE hw0 (compilePureAuxExpr M (CryptoGames.SM.Engine.mkPartiesE (.fst (.var .zero)) (.snd (.var .zero)) (.fst eOut)
        (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsInitSender (.snd eOut))
        (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsInitReceiver (.snd eOut)))))
      (fun _ p => ckaBucketVpInv 0 0 0 p.1 ∧ ckaBucketVpInv 0 0 0 p.2)
      (3 * (BprngInit + BlamI + BprngUp) + BfsInitS + BfsInitR) := by
    dsimp only [CryptoGames.SM.Engine.mkPartiesE, compilePureAuxExpr]
    let argMkT : Ty (ckaSrcSig ℓ Pt) := .prod (.opt (.base .γ)) (.prod (.opt (.base .γ)) (.prod (.base .sig) (.prod (.base .ss) (.base .rs))))
    refine (OuterDFPrngLiftE.liftReE_letE (Be := 3 * (BprngInit + BlamI + BprngUp) + BfsInitS + BfsInitR) (Bb := 0)
      (Qa := fun _ (y : (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) argMkT).denote) =>
        ckaSsInitPost y.2.2.2.1 ∧ ckaRsInitPost y.2.2.2.2)
      ((liftReE_pair (liftReE_fst (liftReE_var _ _)) (liftReE_pair (liftReE_snd (liftReE_var _ _))
        (liftReE_pair (liftReE_fst hOut) (liftReE_pair hSS hRS)))).conseq (fun _ h => h)
        (fun _ _ _ hy => ⟨hy.2.2.2.1, hy.2.2.2.2⟩) (by omega)) ?_) <~ (by omega)
    let eMkBody : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (argMkT :: Γp) (.prod ckaVpTy ckaVpTy) :=
      .pair (vpMk (.bool false) (.fst (.snd (.snd (.var .zero)))) .none
          (.tset (.tconst .none) (.nat 0) (.some (.snd (.snd (.snd (.snd (.var .zero))))))) (.fst (.var .zero)) .none (.nat 0))
        (vpMk (.bool true) (.fst (.snd (.snd (.var .zero)))) (.some (.fst (.snd (.snd (.snd (.var .zero))))))
          (.tconst .none) (.fst (.snd (.var .zero))) .none (.nat 0))
    refine (liftReE_compilePureAuxExpr_noOp (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) M eMkBody
      (by simp [eMkBody, vpMk, isNoOpE]) (fun _ _ _ => by simp [eMkBody, vpMk, compilePureAuxExpr, exprFitsW, h0])).conseq
      (fun _ h => h) (fun ρ y hp hy => by
        rcases ρ with _ | ⟨⟨γA, γB, σ, ssB, rsA⟩, _⟩
        obtain ⟨hss0, hrs0, hrsSk⟩ := hp.2
        rcases rsA with ⟨rck0, ri0, sk0⟩
        change ssB.2 = 0 at hss0; change ri0 = 0 at hrs0; change sk0 = [] at hrsSk
        dsimp only [eMkBody, vpMk, compilePureAuxExpr, Expr.eval, Env.get,
          Computational.Proofs.ReductionDsl.MacroLift.mapVarAux] at hy; rw [hy]
        refine ⟨⟨le_rfl, (fun _ h => nomatch h), (fun k hk => by simp [Nat.ne_of_gt hk]),
          (fun k hk rck ri sk hvr => by
            have hk0 := Nat.eq_zero_of_le_zero hk; subst hk0; simp only [↓reduceIte, Option.some.injEq] at hvr
            cases hvr; exact ⟨by rw [hrs0]; norm_num, fun _ he => by rw [hrsSk] at he; cases he⟩),
          by simp [hrsSk]⟩,
          ⟨le_rfl, (fun ss' hss' => by cases Option.some.inj hss'; exact Nat.le_of_eq hss0),
            (fun _ _ => rfl), (fun _ _ _ _ _ h => nomatch h), by simp⟩⟩) le_rfl
  refine (liftReE_pair (liftReE_pair (liftReE_pair (liftReE_fst hMk) (liftReE_snd hMk))
      (liftReE_pair (liftReE_var _ _) (liftReE_pair (liftReE_bool _ false)
        (liftReE_pair (liftReE_pair (liftReE_nat _ 0 h0) (liftReE_nat _ 0 h0))
          (liftReE_pair (liftReE_pair (liftReE_nat _ 0 h0) (liftReE_nat _ 0 h0)) (liftReE_pair (liftReE_none _)
            (liftReE_pair (liftReE_nil _) (liftReE_pair (liftReE_nil _) (liftReE_pair
              (liftReE_pair (liftReE_tconst (liftReE_tconst (liftReE_bool _ false))) (liftReE_tconst (liftReE_tconst (liftReE_bool _ false))))
              (liftReE_pair (liftReE_pair (liftReE_tconst (liftReE_nat _ 0 h0)) (liftReE_tconst (liftReE_nat _ 0 h0)))
                (liftReE_pair (liftReE_nil _) (liftReE_nil _))))))))))))
    (liftReE_pair (liftReE_tconst (liftReE_none _)) (liftReE_bool _ false))).conseq (fun _ h => h) ?_ (by omega)
  intro _ y _ hy
  rcases hy with ⟨⟨⟨⟨_, hp1, hp1Eq⟩, ⟨_, hp2, hp2Eq⟩⟩,
    ⟨_, hwin, ⟨hep1, hep2⟩, ⟨hix1, hix2⟩, htL, htr, hch, ⟨hcA, hcB⟩, ⟨hmaA, hmaB⟩, hlk, hcr⟩⟩, _⟩
  have hA : ckaBucketVpInv 0 0 0 y.1.1.1 := by rw [hp1Eq]; exact hp1.1
  have hB : ckaBucketVpInv 0 0 0 y.1.1.2 := by rw [hp2Eq]; exact hp2.2
  rcases y with ⟨⟨⟨vA, vB⟩, b, win, ⟨epA, epB⟩, ⟨ixA, ixB⟩, tLv, tr, ch, ⟨cpA, cpB⟩, ⟨maA, maB⟩, lk, cr⟩, hs⟩
  dsimp only at hwin hep1 hep2 hix1 hix2 htL htr hch hcA hcB hmaA hmaB hlk hcr hA hB ⊢
  subst hwin hep1 hep2 hix1 hix2 htL htr hch hlk hcr
  rcases hcA with ⟨_, ⟨_, rfl, rfl⟩, rfl⟩; rcases hcB with ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
  rcases hmaA with ⟨_, rfl, rfl⟩; rcases hmaB with ⟨_, rfl, rfl⟩
  exact gsOK_init vA vB b hA hB

private theorem recvHooksSOK_of_certs {hw0 : 0 < w}
    {A : AnsPred (ckaReI hw0)} {Wd : SiteD aSessOps (ckaReI hw0)}
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey) (B0 : ℕ) (tL : Option ℕ) (par : Bool)
    (epCap idxCap used k pqB addrB serB BfsRecv : ℕ)
    (hOps : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B0 ckaSsInitPost ckaRsInitPost
      (ckaFsSendPre pqB addrB) (ckaFsSendPost (sessOpByteCap ℓ))
      (ckaFsRecvPre serB) (ckaFsRecvPost B0 B0 serB)
      6360000 0 9500000 3200000 0 6350000 0 0 (ckaBfsSendOpCap ℓ pqB addrB) BfsRecv 3250000 3100000)
    (hQR : ∀ x, Wd.q (.inr (.inr .receive)) x ≤ 750000) (hQCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ 800000)
    (hTH : Fits w (healEpoch tL + 1)) (htL4 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 4))
    (htcEp : k + 1 ≤ epCap) :
    RecvHooksSOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := A) (Wd := Wd)
      (ckaM idOf B0) (hooksCKABucketParPaperC B0 1 4 tL par) epCap idxCap B0 used
      (fun aux => aux = (idOf .A, idOf .B)) (ckaBucketVpInv k k (k * 25000))
      (ckaBucketVpInv (k + 1) k (k * 25000)) (ckaBucketVpInv (k + 1) (k + 1) ((k + 1) * 25000))
      (fun _ => True) (ckaRecOK ℓ) (ckaHdrCtOK serB) (ckaOutMsgOK serB) 25550000 BfsRecv 1550000 := by
  have h4 : Fits w 4 := fits_const_le hw64 (by norm_num)
  refine
    { vp_pre_mid := fun _ hv => hv.mono (Nat.le_succ _) le_rfl le_rfl
      vp_mid_post := fun _ hv => hv.mono le_rfl (Nat.le_succ _) (by omega)
      tcur_succ_le := fun _ hv => Nat.le_trans (Nat.succ_le_succ hv.1) htcEp
      startRecv_ok := ?_, fsRecv_ok := ?_, commit_ok := ?_ }
  · intro Γ' hE ctxE pE tE γE σE tnE P sVal cVal haux hh _ _ ht hγ hσ htn hPre
    refine (hooksCKABucketParPaperC_startRecv_sessOK (hw0 := hw0) (Ac := A) (Wdc := Wd) idOf B0 B0 1 4 hw64 h4 tL htL4 par
      hOps.toStartRecv hE ctxE pE tE γE σE tnE haux hh (ht <~T le_rfl) (hγ <~T le_rfl) (hσ <~T le_rfl) (htn <~T le_rfl)).conseq
      (fun _ h => h) ?_ (by omega)
    intro ρ y hp ⟨hy, _⟩; obtain ⟨hs0, _, hcEq⟩ := hPre ρ hp
    refine ⟨trivial, fun γ' σ' rs hEq => ?_⟩
    rw [hEq] at hy; rcases rs with ⟨rck0, ri0, sk0⟩
    obtain ⟨hrs0, hrsSk⟩ : ri0 = 0 ∧ sk0 = [] := hy
    rcases hsEq : sVal ρ with ⟨_, _, _, vrTbl, _, _, tc⟩
    rw [hsEq] at hs0 hcEq; dsimp only [ckaPureAuxBundle] at vrTbl tc hs0 hcEq ⊢; rw [hcEq]
    dsimp only [ckaBucketVpInv] at hs0 ⊢
    refine ⟨Nat.succ_le_succ hs0.1, hs0.2.1, fun j hj => by simp [Nat.ne_of_gt hj]; exact hs0.2.2.1 j (Nat.lt_of_succ_lt hj),
      fun j hj rck ri sk hvr => ?_, ?_⟩
    · split_ifs at hvr with hjEq
      · cases Option.some.inj hvr; exact ⟨by rw [hrs0]; norm_num, fun _ he => by rw [hrsSk] at he; cases he⟩
      · exact hs0.2.2.2.1 j (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hj hjEq)) rck ri sk hvr
    · rw [List.range_succ, List.map_append, List.sum_append]
      exact (Nat.add_le_add (le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun j hj => by
          rw [List.mem_range] at hj; simp [Nat.ne_of_lt hj]))) hs0.2.2.2.2)
        (by simp [hrsSk])).trans (Nat.add_zero _).le
  · intro Γ' hE ctxE pE tE vE hdrE ctE recE P s1Val cVal haux hh _ _ _ hv hhdr hct _ hPre
    refine (ckaFsRecvC_sessOK (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B0 hOps hE ctxE pE tE vE hdrE ctE recE haux hh hv hhdr hct
      (fun ρ rs hdr ct hp hrs _ hctEq => by
        obtain ⟨hs1, hcOK, hcLe⟩ := hPre ρ hp; rcases rs with ⟨rck, ri, sk⟩
        have hvrNat := hs1.2.2.2.1 (cVal ρ).1.1 hcLe rck ri sk hrs
        rw [hctEq]; exact ⟨hcOK.2.2, hcOK.2.1, hvrNat.1, hvrNat.2⟩)).conseq (fun _ h => h) ?_ (by omega)
    intro ρ y hp ⟨⟨rs, hdr, ct, out, hrs, _, _, hPost, hOutEq⟩, _⟩; obtain ⟨hs1, _, hcLe⟩ := hPre ρ hp
    refine ⟨trivial, fun v' idx mOut hEq => ?_⟩
    cases Option.some.inj (hEq.symm.trans hOutEq); rcases mOut with ⟨pub, plain⟩
    obtain ⟨hri60, hsk60, hskLen, hidxB, _, hpubLen⟩ := hPost
    refine ⟨hidxB, hpubLen, ?_⟩
    rcases hs1Eq : s1Val ρ with ⟨_, _, _, vrTbl, _, _, tc⟩
    rw [hs1Eq] at hs1 hcLe hrs; dsimp only [ckaPureAuxBundle] at vrTbl tc v' rs cVal hs1 hcLe hrs ⊢
    dsimp only [ckaBucketVpInv] at hs1 ⊢
    refine ⟨hs1.1, fun ss hss => Nat.le_trans (hs1.2.1 ss hss) (Nat.le_succ k),
      fun j hj => by simp [Nat.ne_of_gt (Nat.lt_of_le_of_lt hcLe hj)]; exact hs1.2.2.1 j hj,
      fun j hj rck' ri' sk' hvr => ?_, ?_⟩
    · split_ifs at hvr; · cases Option.some.inj hvr; exact ⟨hri60, hsk60⟩
      · exact hs1.2.2.2.1 j hj rck' ri' sk' hvr
    · have hmf : maxForwardJumps = 25000 := rfl; rw [hmf] at hskLen
      let t0 : ℕ := (cVal ρ).1.1; let f : ℕ → ℕ := fun j => match vrTbl j with | none => 0 | some (_, _, sk) => sk.length
      have hupd := sum_map_update_le (List.range (tc + 1)) List.nodup_range f t0 v'.2.2.length 25000
        (by dsimp only [f, t0]; rw [hrs]; rcases rs with ⟨rck0, ri0, sk0⟩; dsimp only at hskLen ⊢
            have := Nat.min_le_right B0 sk0.length; omega)
      have hsumLe : (List.map f (List.range (tc + 1))).sum ≤ k * 25000 :=
        le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun _ _ => rfl))) hs1.2.2.2.2
      exact (le_trans (Nat.le_of_eq (congrArg List.sum
        (List.map_congr_left (g := fun j => if j = t0 then v'.2.2.length else f j) fun _ _ => by split_ifs <;> rfl))) hupd).trans
        ((Nat.add_le_add_right hsumLe 25000).trans (by omega))
  · intro Γ' hE s1E pE oldE newE P _ hh _ hp hold hnew
    refine (ckaCommitC_sessOK (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 1 ⟨true, tL, 0⟩ hw64 hPt hTH hQR hQCr
      hE s1E pE oldE newE hh hp (hold <~T le_rfl) hnew).conseq (fun _ h => h) ?_ (by omega)
    intro ρ y _ ⟨h1, _⟩
    refine ⟨trivial, fun new' hEq => ?_⟩
    obtain ⟨v0, hv0, hsh⟩ := h1 new' hEq
    rcases new' with ⟨_, _, _, _, _, _, _⟩; rcases v0 with ⟨_, _, _, _, _, _, _⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hsh; exact hv0

private theorem recvOpSOK_of_certs {hw0 : 0 < w}
    {A : AnsPred (ckaReI hw0)} {Wd : SiteD aSessOps (ckaReI hw0)}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (idOf : Party → IdentityKey) (B0 epCap : ℕ)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 Wd) (hPtEq : qb.qPtEq ≤ 3250000)
    (hHeadE : FitsBytesHead w ℓ (2 * max (sessOpByteCap ℓ) (sessQueryMaxF8 ℓ n / 9)))
    (hHeadM : FitsBytesHead w ℓ (2 * max (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9 + 8))) :
    let serB := sessQueryMaxF8 ℓ n / 9
    RecvOpSOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := A) (Wd := Wd) (ckaM idOf B0) epCap B0
      (fun aux => aux = (idOf .A, idOf .B)) (ckaRecOK ℓ) (ckaHdrCtOK serB) (ckaOutMsgOK serB)
      (fun _ _ aux => aux = (idOf .A, idOf .B))
      (fun e1 e2 aux => aux = (idOf .A, idOf .B) ∧ e1.2.1.1.length ≤ sessOpByteCap ℓ ∧ e2.2.1.1.length ≤ serB)
      (fun m1 m2 aux => aux = (idOf .A, idOf .B) ∧ m1.1.2.1.length + optBytesLen m1.1.2.2.2 ≤ serB + 8 ∧
        m2.1.2.1.length ≤ sessSendByteCap ℓ ∧ optBytesLen m2.1.2.2.2 ≤ sessSendByteCap ℓ)
      3250000 44000000 310000000 := by
  intro serB; have hbc := sessOpByteCap_eq ℓ
  refine
    { eqT_rec := fun _ _ _ _ _ h _ _ _ _ => h
      eqT_hdr := fun _ _ _ _ _ h _ _ _ _ => h
      eqE_rec := fun _ _ _ h hr hc => ⟨h, hr.2.2.2, hc.2.2⟩
      eqM_out := fun _ _ _ _ _ h _ _ hm hr => ⟨h, hm, hr.1.1, hr.1.2⟩
      heqT := (eqPtExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) qb _) <~T hPtEq
      heqE := (eqEExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) hw64 qb
        (mB := sessOpByteCap ℓ) (hB := max (sessOpByteCap ℓ) serB)
        (fun _ hp => ⟨(Nat.min_le_left _ _).trans hp.2.1, hp.2.1.trans (le_max_left _ _), hp.2.2.trans (le_max_right _ _)⟩) hHeadE) <~T
        (by have := Nat.mul_le_mul_left 1377 (Nat.div_le_div_left hw64 (by decide : 0 < 64) (a := sessOpByteCap ℓ)); rw [hbc] at this ⊢; omega)
      heqM := (eqMExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) hw64 qb
        (mB := 2 * sessSendByteCap ℓ) (hB := max (sessSendByteCap ℓ) (serB + 8))
        (fun _ ⟨_, hm1, hm2pq, hm2ad⟩ =>
          ⟨(Nat.add_le_add ((Nat.min_le_right _ _).trans hm2pq) ((Nat.min_le_right _ _).trans hm2ad)).trans (by omega),
           (Nat.le_add_right _ _).trans (hm1.trans (le_max_right _ _)), hm2pq.trans (le_max_left _ _),
           (Nat.le_add_left _ _).trans (hm1.trans (le_max_right _ _)), hm2ad.trans (le_max_left _ _)⟩) hHeadM) <~T
        (by have := Nat.mul_le_mul_left 1377 (Nat.div_le_div_left hw64 (by decide : 0 < 64) (a := 2 * sessSendByteCap ℓ))
            dsimp only [sessSendByteCap] at this ⊢; omega) }

private theorem raw_B_cka_u_handle_sessOK [Inhabited Pt] {qep_ref qep_c xDS : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep_ref q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idA idB : IdentityKey)
    (hfin : GsuppFiniteAll (ckaReI (pos_of_ramWordWindow hWin)) ckaA)
    (hqep_c : qep_c ≤ q + 4) (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep_c + 1 + 1))
    (par : Bool) (hxDS : ckaUXStep ℓ n q ≤ xDS)
    (m : ℕ) (hm : m < q) (t : (Fig8DFG Pt ℓ).Domain) (ht : outerDFQinOf Pt ℓ w n t) :
    let hw0 := pos_of_ramWordWindow hWin
    let R' := compilePureAuxRed (ckaM (idsOf idA idB) B0_u) (ckaAd (idsOf idA idB)) (ckaProg (idsOf idA idB) q qep_c tL par)
    SessOK (I := ckaReI hw0) w sEnc ckaA (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin (ckaQC hw0)).W
      (fun ρ => ckaUReach (w := w) (q := q) (idsOf idA idB) qep_c tL par (m + 1) (envHd ρ) ∧
        envHd (envTl ρ) = (fig8SmCodecDF ℓ Pt).qenc t)
      (lRC hw0 R'.handle)
      (fun _ v => ckaUReach (w := w) (q := q) (idsOf idA idB) qep_c tL par m v.2 ∧
        Fig8DFRMatch t v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) xDS := by
  intro hw0 R'
  let idOf := idsOf idA idB; let serB := sessQueryMaxF8 ℓ n / 9
  let A : AnsPred (ckaReI hw0) := ckaA; let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin (ckaQC hw0)).W
  have hmf : maxForwardJumps = 25000 := rfl; have hbc := sessOpByteCap_eq ℓ
  have h22 : (2 : ℕ) ^ 22 = 4194304 := (by norm_num); have h30 : (2 : ℕ) ^ 30 = 1073741824 := (by norm_num)
  have hHeadSend : FitsBytesHead w ℓ (max (sessOpByteCap ℓ + sessSendByteCap ℓ + sessSendByteCap ℓ) (sessOpByteCap ℓ)) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by dsimp only [sessSendByteCap]; rw [hbc]; omega)
  have hHeadRecv : FitsBytesHead w ℓ (2 * serB + 80) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by dsimp only [serB, sessQueryMaxF8]; omega)
  have hHeadEqE : FitsBytesHead w ℓ (2 * max (sessOpByteCap ℓ) serB) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by dsimp only [serB, sessQueryMaxF8]; rw [hbc]; omega)
  have hHeadEqM : FitsBytesHead w ℓ (2 * max (sessSendByteCap ℓ) (serB + 8)) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by dsimp only [serB, sessQueryMaxF8, sessSendByteCap]; omega)
  have hCkaOps := ckaOpCerts_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    hw0 hWin.1 hWin.2 hPt hfin idOf B0_u B0_u (sessSendByteCap ℓ) (sessSendByteCap ℓ) serB
    (fits_const_le hWin.1 (by rw [hmf]; omega)) (fits_const_le hWin.1 (by rw [hmf]; omega)) hHeadSend hHeadRecv
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  let qb := primQueryBnd_cka_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 hWin.1 hWin.2 hfin hPt768
  have hPtEq : qb.qPtEq ≤ 3250000 := by
    have := hWin.2; dsimp only [qb, primQueryBnd_cka_opCap, OuterDFCkaSendWitness.primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega
  have hQTag : ∀ g x, Wd.q (.inr (.inr g)) x ≤ match g with | .corr => 800000 | _ => 750000 := fun g x =>
    (ckaSessQueryCode_opCap_chal_le C K Dh encPt encT decT lam hw0 (sessOpAnsCap ℓ) g x).trans
      (by have := hWin.2; cases g <;> (dsimp only [ckaTagTightXQ, ckaPrngAnsCap]; omega))
  have htL_le : ∀ l, tL = some l → l + 4 ≤ qep_c + 2 := fun l hl => admissibleLastLeakGuesses_some_add_le (hl ▸ htL)
  have htL4 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + 4) := fun l hl =>
    have := htL_le l hl; ⟨fits_const_le hWin.1 (by omega), fits_const_le hWin.1 (by omega)⟩
  have hTH : Fits w (healEpoch tL + 1) := by
    cases hs : tL with
    | none => exact fits_const_le hWin.1 (by dsimp only [healEpoch]; norm_num)
    | some l => have := htL_le l hs; exact fits_const_le hWin.1 (by dsimp only [healEpoch]; omega)
  let k := q - (m + 1); have hk : k < q := (by omega); have hqm : q - m = k + 1 := (by omega)
  let M := ckaM idOf B0_u; let R := ckaProg (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf q qep_c tL par
  have hFit := engineWordFit_cka_u hWin.1 hq32 hqep_c hk
  have hSendHk := sendHooksSOK_mono_post (VpPost' := ckaBucketVpInv (k + 1) (k + 1) ((k + 1) * 25000))
    M (hooksCKABucketParPaperC B0_u 1 4 tL par)
    (sendHooksSOK_of_certs (RecOK := ckaRecOK ℓ) hWin.1 hPt idOf B0_u B0_u 1 4 tL par (2 * q + 4) k B0_u (2 * k + 1)
      k k (k * 25000) (sessSendByteCap ℓ) (sessSendByteCap ℓ) serB hCkaOps qb le_rfl
      (hQTag .chall) (hQTag .send) (hQTag .sendBad) (hQTag .corr) hTH (by omega) (by omega) (by omega))
    (fun _ hv => ckaBucketVpInv.mono le_rfl le_rfl (Nat.mul_le_mul_right 25000 (Nat.le_succ k)) hv)
  have hRecvHk := recvHooksSOK_of_certs hWin.1 hPt idOf B0_u tL par (2 * q + 4) k (2 * k) k
    (sessSendByteCap ℓ) (sessSendByteCap ℓ) serB (ckaBfsRecvOpCap ℓ w serB) hCkaOps (hQTag .receive) (hQTag .corr) hTH htL4 (by omega)
  have hRecvOps := recvOpSOK_of_certs (A := A) (n := n) hWin.1 hℓ idOf B0_u (2 * q + 4) qb hPtEq hHeadEqE hHeadEqM
  have hInjFull : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))}
      (tE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_u) Γ' .nat)
      {P' : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop},
      (∀ ρ, P' ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') = (idOf .A, idOf .B)) →
      ExprOps (fun _ => False) tE →
      (∀ ρ, P' ρ → EnvFitsW w sEnc ρ → exprFitsW w sEnc (compilePureAuxExpr M tE) ρ ∧
        (compilePureAuxExpr M tE).eval ρ ≤ (qep_c + 1) + 1 ∧ (compilePureAuxExpr M tE).eval ρ ≤ 2 * q + 4) →
      SOKw A Wd P' (lRE hw0 (compilePureAuxExpr M ((bucketParPaperAuthCfgEC 4 tL par).injectFullE tE))) (fun _ _ => True) 0 :=
    fun tE _ _ htNo htFit =>
      (bucketParPaperAuthCfgEC_injectFullE_sessOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) idOf B0_u M
        hWin.1 4 (fits_const_le hWin.1 (by norm_num)) tL htL4 par
        (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := A) (Wd := Wd) M tE
          (Q := fun _ _ => True) htNo (fun ρ hp hρ => (htFit ρ hp hρ).1) (fun _ _ _ => trivial))).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero 0).le
  let rrOutT := mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod (.opt (ckaRrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))) ckaEsTy)
  have hRrPost : ∀ {Γ' : List (Ty (ckaSrcSig ℓ Pt))} {P0 : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → Prop}
      {cm : Comp aSessOps (ckaReI hw0) (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') rrOutT}
      {esVal : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ') → (mapTy (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) ckaEsTy).denote} {B},
      SOKw A Wd (fun ρ => P0 ρ ∧ EnvFitsW w sEnc ρ) cm
        (fun ρ ho => OuterDFEngineRecvSOK.RecvOutPost (I := ckaTargetIface ℓ Pt) (hsT := ckaHsTy) M
          (2 * q + 4) k B0_u (2 * k)
          (ckaBucketVpInv (k + 1) (k + 1) ((k + 1) * 25000)) (fun _ => True) (ckaRecOK ℓ) (ckaOutMsgOK serB) (esVal ρ) ho) B →
      SOKw A Wd P0 cm (fun _ ho => (∀ rr, ho.1 = some rr → ckaRrOK (2 * q + 4) B0_u serB rr) ∧
        GsOK (fSortCKA ℓ Pt) (2 * q + 4) (k + 1) B0_u (2 * k + 2)
          (ckaBucketVpInv (k + 1) (k + 1) ((k + 1) * 25000)) (ckaRecOK ℓ) ho.2.1 ∧ True) B :=
    fun h => sessOK_of_and_envFitsW (h.conseq (fun _ h => h) (fun _ _ _ ho => by
      dsimp only [OuterDFEngineRecvSOK.RecvOutPost] at ho
      exact ⟨fun rr hrr => match rr with | .inl _ => trivial | .inr (t', i', mOut) => ho.2.2.2.2.2 t' i' mOut hrr,
        ho.1.mono le_rfl (Nat.le_succ _) le_rfl (by omega) (fun _ hv => hv), trivial⟩) le_rfl)
  have hCoreH := redCKAAuthDFPaperBucketProgGen_handle_sessOK (A := A) (Wd := Wd) (hw0 := hw0)
    idOf (B0 := B0_u) (L := q + 1) (B := B0_u) (Δcka := 1) (Δbucket := 4) (qep := qep_c + 1) (maxSkip := maxForwardJumps)
    (epCap := 2 * q + 4) (idxCap := k) (maxAccCap := B0_u) (used := 2 * k) tL par
    (Qquery := ckaDFQueryOK ℓ n) (HsOK := fun _ => True) (RrOK := ckaRrOK (2 * q + 4) B0_u serB) (PsOK := ckaPsOK q)
    hFit (by omega) (by rw [hmf]; omega)
    (fun _ hv => ckaBucketVpInv.mono (Nat.le_succ _) (Nat.le_succ _) (by omega) hv)
    (fun _ _ _ m ct _ _ hm hct => ⟨hm, hct⟩) (fun x hx _ => hx) hSendHk
    (fun {Γ'} hE ctxE pE vpE {P0} hNo hPr => sessOK_of_and_envFitsW ((ckaRevealC_sessOK (A := A) (Wd := Wd) (hw0 := hw0)
      idOf B0_u hWin.1 hPt (hQTag .corr) hE ctxE pE vpE
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := A) (Wd := Wd) M hE
        (P := fun ρ => P0 ρ ∧ EnvFitsW w sEnc ρ) (Q := fun _ _ => True) hNo.1 (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.1) (fun _ _ _ => trivial))
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := A) (Wd := Wd) M pE
        (P := fun ρ => P0 ρ ∧ EnvFitsW w sEnc ρ) (Q := fun _ _ => True) hNo.2.2.1 (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2.2.1) (fun _ _ _ => trivial))
      (pureAux_of_noOps (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := A) (Wd := Wd) M vpE
        (P := fun ρ => P0 ρ ∧ EnvFitsW w sEnc ρ) (Q := fun _ vp => ckaBucketVpInv k k (k * 25000) vp)
        hNo.2.2.2 (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2.2.2) (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.1))).conseq
      (fun _ h => h) (fun _ _ _ ho => ⟨trivial, fun ps hps =>
        let ⟨vp, hvp0, hsh⟩ := ho.1 ps hps; ⟨vp, ckaBucketVpInv.mono (by omega) (by omega) (Nat.mul_le_mul_right _ (by omega)) hvp0, hsh⟩⟩) le_rfl))
    (fun {Γ'} esE xE {P0} hesNo hxNo hPr => hRrPost (deliverEC_sessOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := A) (Wd := Wd)
      M (hooksCKABucketParPaperC B0_u 1 4 tL par) (q + 1) maxForwardJumps (bucketParPaperAuthCfgEC 4 tL par)
      hFit.fit2 hFit.fitL1 (fits_mono (by omega) hFit.fitEpDelta) (fits_mono (by omega) hFit.fitMaxAccSkip)
      hRecvHk hRecvOps (P := fun ρ => P0 ρ ∧ EnvFitsW w sEnc ρ) (fun ρ hp => (hPr ρ hp.1 hp.2).1)
      esE xE (esVal := fun ρ => (compilePureAuxExpr M esE).eval ρ) hesNo hxNo
      (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.1) (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2)
      (fun ρ hp _ => ⟨rfl, (hPr ρ hp.1 hp.2).2.1, trivial, (hPr ρ hp.1 hp.2).2.2.2.1⟩)))
    (fun {Γ'} esE xE {P0} hesNo hxNo hPr => hRrPost (injectEC_sessOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := A) (Wd := Wd)
      M (hooksCKABucketParPaperC B0_u 1 4 tL par) (q + 1) (2 + 1) (qep_c + 1) (bucketParPaperAuthCfgEC 4 tL par)
      hFit.fit2 hFit.fitL1 (fits_mono (by omega) hFit.fitEpDelta) (fits_mono (by omega) hFit.fitEpDelta)
      (fits_mono (by omega) hFit.fitQep1) hRecvHk hRecvOps hInjFull (P := fun ρ => P0 ρ ∧ EnvFitsW w sEnc ρ)
      (fun ρ hp => (hPr ρ hp.1 hp.2).1) esE xE (esVal := fun ρ => (compilePureAuxExpr M esE).eval ρ) hesNo hxNo
      (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.1) (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2)
      (fun ρ hp _ => ⟨rfl, (hPr ρ hp.1 hp.2).2.1, trivial, (hPr ρ hp.1 hp.2).2.2.2.1⟩)))
    (fun {Γ'} esE xE {P0} hesNo hxNo hPr => hRrPost (deliverForgeEC_sessOK (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (enc := sEnc) (A := A) (Wd := Wd)
      M (hooksCKABucketParPaperC B0_u 1 4 tL par) (q + 1) (2 + 1) (qep_c + 1) (bucketParPaperAuthCfgEC 4 tL par)
      hFit.fit2 hFit.fitL1 (fits_mono (by omega) hFit.fitEpDelta) (fits_mono (by omega) hFit.fitEpDelta)
      (fits_mono (by omega) hFit.fitQep1) hRecvHk hRecvOps hInjFull (P := fun ρ => P0 ρ ∧ EnvFitsW w sEnc ρ)
      (fun ρ hp => (hPr ρ hp.1 hp.2).1) esE xE (esVal := fun ρ => (compilePureAuxExpr M esE).eval ρ) hesNo hxNo
      (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.1) (fun ρ hp _ => (hPr ρ hp.1 hp.2).2.2.2.2.2)
      (fun ρ hp _ => ⟨rfl, (hPr ρ hp.1 hp.2).2.1, trivial, (hPr ρ hp.1 hp.2).2.2.2.1.1, (hPr ρ hp.1 hp.2).2.2.2.1.2⟩)))
    (P := fun ρ => GsOK (fSortCKA ℓ Pt) (2 * q + 4) k B0_u (2 * k) (ckaBucketVpInv k k (k * 25000)) (ckaRecOK ℓ) (envHd ρ).1.1 ∧
      envHd (envTl ρ) = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc t) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
    (fun ρ ⟨hGs, hqEq, haux⟩ => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
      exact ⟨haux, hGs, trivial, Eq.mp (congrArg (ckaDFQueryOK ℓ n) hqEq.symm) (ckaDFQueryOK_of_outerDFQinOf t ht)⟩)
  have hHandleLift := ckaDFCompilePureAuxRed_handle_sessOK C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
    (w := w) (hw0 := hw0) (A := A) (Wd := Wd) idOf M.opMacro M.sampMacro M.queryMacro R
    (Pst := fun st1 => GsOK (fSortCKA ℓ Pt) (2 * q + 4) k B0_u (2 * k) (ckaBucketVpInv k k (k * 25000)) (ckaRecOK ℓ) st1.1.1)
    (q := (fig8SmCodecDF ℓ Pt).qenc t)
    (Qc := fun _ y => (Fig8DFRMatch t (adaptRDFVal y.1 ((fig8SmCodecDF ℓ Pt).qenc t)) ∧
        Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (adaptRDFVal y.1 ((fig8SmCodecDF ℓ Pt).qenc t))) ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 4) (k + 1) B0_u (2 * k + 2) (ckaBucketVpInv (k + 1) (k + 1) ((k + 1) * 25000)) (ckaRecOK ℓ) y.2.1.1)
    (Qout := fun y => y.2.2 = (idOf .A, idOf .B) ∧
      GsOK (fSortCKA ℓ Pt) (2 * q + 4) (k + 1) B0_u (2 * k + 2) (ckaBucketVpInv (k + 1) (k + 1) ((k + 1) * 25000)) (ckaRecOK ℓ) y.2.1.1.1 ∧
      Fig8DFRMatch t y.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q y.1)
    (hCoreH.conseq (fun _ h => h) (fun _ y _ hq => ⟨outBound_of_handle_out (w := w) (n := n) hq32 hPt t y.1
      (by rcases y with ⟨(((((_ | _) | _) | _) | _) | _), _⟩ <;> exact hq.1), hq.2.1⟩) le_rfl)
    (fun _ _ _ _ ⟨hob, hGs'⟩ => ⟨rfl, hGs', hob.1, hob.2⟩)
  exact (sessOK_with_valFitsW hHandleLift).conseq (fun _ ⟨hR, hqEq⟩ => ⟨hR.2.2, hR.2.1, hqEq⟩)
    (fun _ v _ ⟨⟨haux, hGs', hmOut, hobOut⟩, hvFit⟩ =>
      ⟨⟨hvFit.2, haux, by dsimp only; rw [hqm]; exact hGs'.mono le_rfl le_rfl le_rfl (by omega) (fun _ h => h)⟩, hmOut, hobOut⟩)
    ((ckaU_handle_budget_le hWin.1 hk).trans hxDS)

private theorem raw_B_cka_u_init_sessOK [Inhabited Pt] {qep_ref qep_c xDI : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep_ref q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idA idB : IdentityKey)
    (hfin : GsuppFiniteAll (ckaReI (pos_of_ramWordWindow hWin)) ckaA)
    (tL : Option ℕ) (par : Bool) (hxDI : ckaUXInit ≤ xDI) :
    let hw0 := pos_of_ramWordWindow hWin
    let R' := compilePureAuxRed (ckaM (idsOf idA idB) B0_u) (ckaAd (idsOf idA idB)) (ckaProg (idsOf idA idB) q qep_c tL par)
    SessOK (I := ckaReI hw0) w sEnc ckaA (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin (ckaQC hw0)).W
      (fun _ => True) (lRC hw0 R'.init) (fun _ v => ckaUReach (w := w) (q := q) (idsOf idA idB) qep_c tL par q v.2) xDI := by
  intro hw0 R'; let idOf := idsOf idA idB; let M := ckaM idOf B0_u
  let A : AnsPred (ckaReI hw0) := ckaA; let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin (ckaQC hw0)).W
  let R := ckaProg (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf q qep_c tL par
  have hmf : maxForwardJumps = 25000 := rfl; have hbc := sessOpByteCap_eq ℓ
  have h22 : (2 : ℕ) ^ 22 = 4194304 := (by norm_num); have h30 : (2 : ℕ) ^ 30 = 1073741824 := (by norm_num)
  have hHeadSend : FitsBytesHead w ℓ (max (sessOpByteCap ℓ + sessSendByteCap ℓ + sessSendByteCap ℓ) (sessOpByteCap ℓ)) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by dsimp only [sessSendByteCap]; rw [hbc]; omega)
  have hHeadRecv : FitsBytesHead w ℓ (2 * (sessQueryMaxF8 ℓ n / 9) + 80) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by dsimp only [sessQueryMaxF8]; omega)
  have hCkaOps := ckaOpCerts_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    hw0 hWin.1 hWin.2 hPt hfin idOf B0_u B0_u (sessSendByteCap ℓ) (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9)
    (fits_const_le hWin.1 (by rw [hmf]; omega)) (fits_const_le hWin.1 (by rw [hmf]; omega)) hHeadSend hHeadRecv
  have hInitCore := redCKAAuthDFPaperBucketProgGen_init_sessOK (hw0 := hw0) (A := A) (Wd := Wd)
    (B0 := B0_u) (L := q + 1) (B := B0_u) (Δcka := 1) (Δbucket := 4) (qep := qep_c + 1) (maxSkip := maxForwardJumps) idOf tL par
    (initCKAEStateC_gsOK_sessOK (BsBv256 := 6) idOf B0_u B0_u (2 * q + 4) B0_u hWin.1 ⟨true, tL, 0⟩ hCkaOps le_rfl (fun _ h => h))
  have hInitLift := ckaDFCompilePureAuxRed_init_sessOK C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
    idOf M.opMacro M.sampMacro M.queryMacro R (Pin := fun _ => True)
    (Qout := fun y => y.2.2 = (idOf .A, idOf .B) ∧ GsOK (fSortCKA ℓ Pt) (2 * q + 4) 0 B0_u 0 (ckaBucketVpInv 0 0 0) (ckaRecOK ℓ) y.2.1.1.1)
    (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hWin.1 hWin.2 RAMMacros.none idOf hfin (ckaQC hw0))
    (hInitCore.conseq (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h) (fun _ _ _ h => h) le_rfl) (fun _ h => ⟨rfl, h.1⟩)
  exact (sessOK_with_valFitsW hInitLift).conseq (fun _ h => h)
    (fun _ y _ ⟨⟨haux, hgs⟩, hv⟩ => ⟨hv.2, haux, by dsimp only; rw [Nat.sub_self]; exact hgs⟩)
    ((show 560000 + (2 * 6 + (6360000 + 0) + (6 * (0 + 3100000 + 6350000) + 2 * 0 + 2 * 0)) ≤ ckaUXInit by
      dsimp only [ckaUXInit]; norm_num).trans hxDI)

private theorem raw_B_cka_u_fin_sessOK {qep_c xDF : ℕ} {hw0 : 0 < w}
    {A : AnsPred (ckaReI hw0)} {Wd : SiteD aSessOps (ckaReI hw0)}
    (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (idOf : Party → IdentityKey) (tL : Option ℕ)
    (htL3 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + (2 + 1))) (par : Bool) (m : ℕ) :
    let R' := compilePureAuxRed (ckaM idOf B0_u) (ckaAd idOf) (ckaProg idOf q qep_c tL par)
    SOKw A Wd (fun ρ => ckaUReach (w := w) (q := q) idOf qep_c tL par m (envHd ρ)) (lRC hw0 R'.finish) (fun _ _ => True) xDF :=
  (compileCkaDF_bucket_finish_sessOK (hw0 := hw0) (A := A) (Wd := Wd) (B0 := B0_u) (L := q + 1) (B := B0_u)
    (Δcka := 1) (Δbucket := 4) (qep := qep_c + 1) (maxSkip := maxForwardJumps) idOf tL par hw64
    (fits_const_le hw64 (by omega)) (fits_const_le hw64 (by norm_num)) htL3
    (fun st1 => GsOK (fSortCKA ℓ Pt) (2 * q + 4) (q - m) B0_u (2 * (q - m))
      (ckaBucketVpInv (q - m) (q - m) ((q - m) * 25000)) (ckaRecOK ℓ) st1.1.1)).conseq
    (fun _ hR => ⟨hR.2.2, hR.2.1⟩) (fun _ _ _ _ => trivial) (Nat.zero_le xDF)

omit [BitCodec Pt] in
private theorem B_cka_u_clamped_le_eq {qep : ℕ} (idA idB : IdentityKey) (hq : qep ≤ q + 4) (tL : Option ℕ) (par : Bool) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par =
    redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep + 1) q tL par :=
  (congrArg (fun F : CryptoVerification.E2E.SessionCostedReductionFamily Pt ℓ =>
      (F C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par) (v1SessionRedsHaltedClamped_eq (Pt := Pt) ℓ)).trans
    ((congrArg (fun S : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam =>
        S.B_cka_u tL par) (clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq)).trans
      (congrArg (fun S : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam =>
          S.B_cka_u tL par) (v1SessionRedsHaltedRaw_eq (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)))

omit [BitCodec Pt] in
private theorem B_cka_u_clamped_gt_active_eq {qep : ℕ} (idA idB : IdentityKey) (hq : q + 4 < qep) (tL : Option ℕ)
    (hc : tL ∈ admissibleLastLeakGuesses 4 (((q + 4) + 1) + 1)) (par : Bool) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par =
    redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam ((q + 4) + 1) q tL par := by
  have h1 := congrArg (fun F : CryptoVerification.E2E.SessionCostedReductionFamily Pt ℓ =>
      (F C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par) (v1SessionRedsHaltedClamped_eq (Pt := Pt) ℓ)
  have h2 := congrArg (fun S : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam =>
      S.B_cka_u tL par) (clampSessionCostedReductionFamily_of_gt ℓ
        (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ) C K idA idB Dh encPt encT decT lam hq)
  have h3 : (clampSessionCostedReductions (q + 4)
      (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q)).B_cka_u tL par =
      (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q).B_cka_u tL par := by
    dsimp only [clampSessionCostedReductions]; simp only [hc, ↓reduceIte]
  exact h1.trans (h2.trans (h3.trans (congrArg
    (fun S : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam => S.B_cka_u tL par)
    (v1SessionRedsHaltedRaw_eq (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q))))

omit [BitCodec Pt] in
private theorem B_cka_u_clamped_gt_dummy_eq {qep : ℕ} (idA idB : IdentityKey) (hq : q + 4 < qep) (tL : Option ℕ)
    (hc : tL ∉ admissibleLastLeakGuesses 4 (((q + 4) + 1) + 1)) (par : Bool) :
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par =
    dummyFig8SmDFRed ℓ C Dh encPt encT lam (ckaTargetIface ℓ Pt) := by
  have h1 := congrArg (fun F : CryptoVerification.E2E.SessionCostedReductionFamily Pt ℓ =>
      (F C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par) (v1SessionRedsHaltedClamped_eq (Pt := Pt) ℓ)
  have h2 := congrArg (fun S : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam =>
      S.B_cka_u tL par) (clampSessionCostedReductionFamily_of_gt ℓ
        (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ) C K idA idB Dh encPt encT decT lam hq)
  have h3 : (clampSessionCostedReductions (q + 4)
      (CryptoVerification.E2E.v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q)).B_cka_u tL par =
      dummyFig8SmDFRed ℓ C Dh encPt encT lam (ckaTargetIface ℓ Pt) := by
    dsimp only [clampSessionCostedReductions]; simp only [hc, ↓reduceIte]
  exact h1.trans (h2.trans h3)

private theorem cka_hfin [Inhabited Pt] (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) :
    GsuppFiniteAll (ckaReI (pos_of_ramWordWindow hWin)) ckaA :=
  cka_gsuppFiniteAll_opCap (capChal := ckaPrngAnsCap) (capMax := outerPrimCap ℓ) hLaw
    (sessOpAnsCap_le_primCap ℓ) (by dsimp only [ckaPrngAnsCap, outerPrimCap]; omega)
    (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin))

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem cka_hQinVal {qep_ref : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep_ref q n) n) (t : (Fig8DFG Pt ℓ).Domain) (ht : outerDFQinOf Pt ℓ w n t) :
    ValFitsW w sEnc (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t) :=
  let ⟨hnf, hlen⟩ := outerDFQinOf_hQin t ht
  valFitsW_qenc_of_natFieldsFit_and_fits t hnf (lt_of_le_of_lt hlen (outerDF_qMaxFit hWin hℓ hW))

private theorem raw_B_cka_u_nonempty_dfSimPkg [Inhabited Pt] {qep_ref qep_c xDI xDS xDF : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep_ref q n) n) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idA idB : IdentityKey)
    (hqep_c : qep_c ≤ q + 4) (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep_c + 1 + 1))
    (par : Bool) (hxDI : ckaUXInit ≤ xDI) (hxDS : ckaUXStep ℓ n q ≤ xDS) :
    Nonempty (DFSimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      ckaA (ckaQC (pos_of_ramWordWindow hWin)) (outerDFQinOf Pt ℓ w n) q xDI xDS xDF
      (redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep_c + 1) q tL par)) := by
  have hw0 := pos_of_ramWordWindow hWin
  have hfin : GsuppFiniteAll (ckaReI hw0) ckaA :=
    cka_hfin (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin hLaw
  have htL3 : ∀ l, tL = some l → Fits w l ∧ Fits w (l + (2 + 1)) := fun l hl =>
    have := admissibleLastLeakGuesses_some_add_le (hl ▸ htL)
    ⟨fits_const_le hWin.1 (by omega), fits_const_le hWin.1 (by omega)⟩
  have hActEq : redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT (idsOf idA idB) lam (qep_c + 1) q tL par =
      compilePureAuxRed (ckaM (idsOf idA idB) B0_u) (ckaAd (idsOf idA idB)) (ckaProg (idsOf idA idB) q qep_c tL par) :=
    Computational.Proofs.ReductionDsl.MacroLift.guardRed_pos hℓ
      (compilePureAuxRed (ckaM (idsOf idA idB) B0_u) (ckaAd (idsOf idA idB)) (ckaProg (idsOf idA idB) q qep_c tL par))
      .unit (.inl .none) (.bool false)
  have hOpsR' : RedOps (fun o => Computational.Proofs.WordRAM.Session.Fig8ExtCode.fig8UnliftedOpB o = true)
      (compilePureAuxRed (ckaM (idsOf idA idB) B0_u) (ckaAd (idsOf idA idB)) (ckaProg (idsOf idA idB) q qep_c tL par)) :=
    Eq.mp (congrArg (RedOps _) ((B_cka_u_clamped_le_eq idA idB hqep_c tL par).trans hActEq))
      (v1SessionRedsHaltedClamped_B_cka_u_redOps (Pt := Pt) (ℓ := ℓ) (qep := qep_c) (q := q) C K idA idB Dh encPt encT decT lam tL par)
  exact ⟨cast (congrArg (DFSimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n q
        ckaA (ckaQC hw0) (outerDFQinOf Pt ℓ w n) q xDI xDS xDF) hActEq.symm)
    (DFSimPkg.of_sessOK hWin.1 hWin.2 hfin (ckaQC hw0) _ hOpsR' (ckaUReach (idsOf idA idB) qep_c tL par)
      (cka_hQinVal hWin hℓ hW) (fun _ _ _ hR => hR.1)
      (raw_B_cka_u_init_sessOK (qep_c := qep_c) hWin hℓ hq32 hW hPt idA idB hfin tL par hxDI)
      (raw_B_cka_u_handle_sessOK hWin hℓ hq32 hW hPt idA idB hfin hqep_c tL htL par hxDS)
      (fun m _ => raw_B_cka_u_fin_sessOK (xDF := xDF) hWin.1 hq32 (idsOf idA idB) tL htL3 par m))⟩

private theorem B_cka_u_nonempty_pkg [Inhabited Pt] {qep xDI xDS xDF : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (idA idB : IdentityKey)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (hxDI : ckaUXInit ≤ xDI) (hxDS : ckaUXStep ℓ n q ≤ xDS) :
    Nonempty (DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par)) := by
  by_cases hq : qep ≤ q + 4
  · obtain ⟨pkg⟩ := raw_B_cka_u_nonempty_dfSimPkg (xDF := xDF) hWin hℓ hq32 hW hLaw hPt idA idB hq tL htL par hxDI hxDS
    exact ⟨cast (congrArg (DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF)
      (B_cka_u_clamped_le_eq idA idB hq tL par).symm) pkg⟩
  · by_cases hc : tL ∈ admissibleLastLeakGuesses 4 (((q + 4) + 1) + 1)
    · obtain ⟨pkg⟩ := raw_B_cka_u_nonempty_dfSimPkg (xDF := xDF) hWin hℓ hq32 hW hLaw hPt idA idB le_rfl tL hc par hxDI hxDS
      exact ⟨cast (congrArg (DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF)
        (B_cka_u_clamped_gt_active_eq idA idB (Nat.lt_of_not_ge hq) tL hc par).symm) pkg⟩
    · exact ⟨cast (congrArg (DFPkgCka ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF)
        (B_cka_u_clamped_gt_dummy_eq idA idB (Nat.lt_of_not_ge hq) tL hc par).symm)
        ((dummyFig8SmDFRed_dfSimPkg hWin.1 hWin.2 C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) n q
          (cka_hfin (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin hLaw)
          (ckaQC (pos_of_ramWordWindow hWin)) (outerDFQinOf Pt ℓ w n) (cka_hQinVal hWin hℓ hW) q).mono_bounds
          (Nat.zero_le xDI) (Nat.zero_le xDS) (Nat.zero_le xDF))⟩

end Core

/-! ## §4. Clamped `B_cka_u_pkg` & `B_cka_u_unliftSimHoles` Exports (`#57` `SESS-ODF-7`) -/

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
    (B_cka_u_nonempty_pkg (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      hWin hℓ hq32 hW hLaw hPt idA idB tL htL par hxDI hxDS)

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
  obtain ⟨k, hk, hlen⟩ := hPtF
  exact outerDFInst_B_cka_u hWin hℓ hW hLaw ⟨k, hk, hlen⟩ hBdg extraTbl C K idA idB Dh encPt encT decT lam tL htL par
    (B_cka_u_pkg hWin hℓ hq32 hW hLaw (fun p => (hlen p).trans_le hk) C K idA idB Dh encPt encT decT lam tL htL par hxDI hxDS)
    (outerDFHCost_B_cka_u hWin hW C K idA idB Dh encPt encT decT lam tL htL par)

end Computational.Proofs.WordRAM.Session.OuterDFCkaUPkg
