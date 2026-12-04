/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8SimResidualInst  -- proof-setup: allow-public-import Fig8SimPkg, SessAdvUnliftSimHoles, and ckaCertAns appear in exported signatures
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK
import Computational.Proofs.WordRAM.Session.ChallSimPkgInst
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK
import Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers
import Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK
import Computational.Proofs.WordRAM.Session.Fig8PhaseCost
import Computational.Proofs.WordRAM.Session.Fig8SimHCost
import Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK
import Computational.Proofs.WordRAM.Session.OuterDFCkaSendWitness
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks

/-!
# Zero-Residual `Fig8SimPkg` & `SessAdvUnliftSimHoles` for CKA (`#42`, `#43`, `#44`) (`Fig8SimCkaInst`)

**Not trusted.** Instantiates `Fig8CkaEngineHandlers` + `OuterDFCkaHooksSOK` + `Fig8CkaOpLift` +
`Fig8CkaFsRecvLift` + `Fig8CkaAdaptersSOK` against the **REAL** `ckaCertAns`
(`ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap`) and **REAL** `ckaQC`
(`ckaSessQueryCode_opCap w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap`) to flip all three CKA Figure-8
leaves with **zero residual hypotheses**:

* **`#42` (`redCKAAuth tL`)**: `redCKAAuth_fig8SimPkg` &
  `redCKAAuth_sessAdvUnliftSimHoles`
* **`#43` (`redCKAPriv tL i`)**: `redCKAPriv_fig8SimPkg` &
  `redCKAPriv_sessAdvUnliftSimHoles`
* **`#44` (`redCKAPrivU tL i`)**: `redCKAPrivU_fig8SimPkg` &
  `redCKAPrivU_sessAdvUnliftSimHoles`

Key design points:
* **Zero `< 2 ^ 60` wire-counter assumptions:** `CkaOpCerts.fsSend` and `CkaOpCerts.fsReceive` are
  instantiated via `Fig8CkaOpLift.fsSendExpr_sessOK` and `Fig8CkaFsRecvLift.fsRecvExpr_sessOK`
  (requiring only `Fits w`), while `SessOK.withValFitsW` supplies `ValFitsW w (aEnc ℓ Pt)` (`< 2 ^ w
  ≤ 2 ^ 192`) on every output arm of `(fig8SmCodec ℓ Pt).R` and on every reachable state `R'.σ`.
* **Genuine Regime A (`w = 64, n = 2 ^ 20, q = 100 ≤ 2 ^ 24`) & Regime B (`w = 192, n = 2 ^ 130,
  q = 2 ^ 30`, zero `n ≤ ramWireMax` assumption) witnesses** (`real_cka_witness_regimeA`,
  `real_cka_witness_regimeB`) with machine-checked `RAMWordWindow`, `RAMWidthOK`, `≥ 4×` non-wire
  step slack, and inhabited `Fig8SimPkg` + `SessAdvUnliftSimHoles` across `#42`, `#43`, `#44`.

LEAVES: #42 (`redCKAAuth`), #43 (`redCKAPriv`), #44 (`redCKAPrivU`).
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun ckaHdrCtTy ckaHdrTy ckaPsTy ckaSMQ ckaSMR)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey currentVersion maxForwardJumps)
open CryptoGames.Ratchet (chainKeySeed messageKeySeed)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  dummyKey)
open CryptoGames.SM (admissibleLastLeakGuesses boolEq isSomeE leN optNatEqE orE pGet validGuessE)
open CryptoGames.SM.Construction (Mode bucketAuthCfgEC ckaBucketEsTy ckaCommitC ckaEsTy ckaFsRecvC
  ckaFsSendC ckaHsTy ckaRevealC ckaStartRecvAnsE ckaStartRecvBucketAnsE ckaStartRecvC
  ckaStartRecvUAnsE ckaStartSendC ckaStartSendUC ckaUEsTy ckaUHsTy ckaVpTy healEpoch hooksCKABucketC
  hooksCKAC hooksCKAUC initCKAEStateC redCKAAuthBucketProg redCKAPrivProg redCKAPrivUProg)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy cAfterCorrE cAuthOKE cCanonE cCorrAllowedE
  cEpMgmtE cGsB cGsEpoch cGsIdx cGsSt cGsTy cGsWin cRecTy cRecordE deliverEC esAbort esG esH esMk
  esTy implEC injectEC modeCfgEC optNatLit privOutC privValidE realPartyE transmitEC vSendC vpΓ
  vpRoot vpSetΓ vpTcurNat vpTy vpVR vpVS)
open CryptoVerification.E2E (Bytes idsOf vecU8 v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (CkaG Fig8G gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicUnifBase B BV128 BV256 CKATag Comp
  CostedReduction Env Expr IdKey Iface Ops PK PlainT PtT Sig Ty U8 U32 U64 UniformSamplerTag Var
  atomicFig8Ops atomicPureOps atomicSessionOps atomicSig ckaStOfV ckaStT ckaTargetIface fig8CtT
  fig8HdrT fig8SmCodec fsRecvStOfV fsRecvStT fsSendStOfV fsSendStT lctOfV lctT lpubOfV lpubT
  signalHdrT signalParsedT smRrT toLEBytes wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.Fig8SimCkaInst

open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr aeadEncExpr appAux chainGenExpr
  fsRecvExpr fsSendExpr lPubOfExpr opPtEncPk opPure opSym optBytesEqExpr pkLitExpr
  toLEBytes8_length unitsPowExpr)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro ckaPureAuxBundle
  ckaSampMacro ckaToFig8Adapters compileCkaAtomic fSortCKA fig8CkaOpsShallow fig8SrcQT fig8SrcRT)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len encode_plain_len)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (encode_ckaStOfV_len_le encode_fsRecvStOfV_len_le encode_fsSendStOfV_len_eq encode_lctOfV_len_eq encode_lpubOfV_len_eq encode_nat_len_le_of_lt_pow encode_optRecv_list_len_eq encode_opt_pt_len_le fig8SmRTSer_bits_arm0_some_le_of_lct fig8SmRTSer_bits_arm2_some_eq fig8SplitIn_sessOK_sessDynKit)
open Computational.Proofs.WordRAM.Session.ChallSimPkgInst (regimeA_hW regimeB_hW)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (exprOps_ckaOpMacro exprOps_fig8AdaptQ
  exprOps_fig8AdaptR exprOps_fig8SplitIn redOps_compilePureAuxRed sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK (adaptQVal adaptRVal ckaCompilePureAuxRed_finish_sessOK ckaCompilePureAuxRed_handle_sessOK ckaCompilePureAuxRed_init_sessOK fig8AdaptR_match_and_outBound fig8ROutBound_arm1_rejected)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers (CES CPS CRR CSMQ CSMR CVP EsInv
  InvMono VpInv cpaC_bind cpaC_caseOpt cpaC_caseSum cpaC_ite_u cpaC_let cpaC_let_conseq cpaC_ret cpaE_pair
  challEC_sessOK corrEC_sessOK deliverEC_sessOK esMk_sessOK esSetAbort_esInv implEC_sessOK
  injectEC_sessOK modeCfgEC_challMsgE_sessOK modeCfgEC_challOKE_sessOK modeCfgEC_injectFullE_sessOK
  transmitEC_sessOK vSendC_sessOK validGuessE_optNatLit_sessOK vrCostSum)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK (CGs CHdrCt CM CRec CgsInv EngineFits
  Fig8CkaSig RecInv cAfterCorrE_sessOK cCorrAllowedE_sessOK cEpMgmtE_sessOK cRecordE_sessOK cpaC
  cpaE exprFitsW_optNatLit_cpa exprFitsW_pGet_eval fits_small_of_hw64 liftReE_cpa_noOp mkCkaBundle)
open Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift (aeadDecExpr_fits fsRecvExpr_fits sessOK_by_env)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (aeadEncExpr_fits fsSendExpr_fits bits_le_of_fits chainGenExpr_sessOK
  fits_opIo_small fits_u32OfNat_ioW grpTag lPubOfExpr_sessOK optPtBitsLe ptEncTag pureOpSite
  srkExpr_sessOK symTag unitsPowExpr_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (Fig8SimPkg.of_sessOK
  dummyFig8SmRed_fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8SmRTSer
  fig8SmRTSer_bits_arm1)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen signalMsgParse_eval_sum_le)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8RedParamsInst fig8XF fig8XI
  fig8XS)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound Fig8SimPkg
  fig8_valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka (ckaCertAns)
open Computational.Proofs.WordRAM.Session.Fig8SimHCost (fig8SimHCost_redCKAAuth
  fig8SimHCost_redCKAPriv fig8SimHCost_redCKAPrivU)
open Computational.Proofs.WordRAM.Session.Fig8SimResidualInst (fig8SimInst_redCKAPriv fig8SimInst_redCKAPrivU)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxF8 sessSendMaxF8 sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.OuterDFCkaHooksSOK (CkaOpCerts bv256_valFitsW
  ckaCommitC_sessOK ckaFsRecvC_sessOK ckaFsSendC_sessOK ckaRevealC_sessOK ckaStartSendC_sessOK
  initCKAEStateC_sessOK initCkaEsPost liftReC_ckaQuery liftReC_ckaSamp_ccoins liftReC_ckaSamp_kc
  liftReC_ckaSamp_kr liftReE_ckaOp liftReE_ckaOp_rel psSameShapeAsVp startSendAnsPost vpSameShape)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK (compilePureAuxExpr_hasNoOps
  cpaCompBud cpaCompSafe cpaComp_ok_aux cpaExprBud cpaExprSafe cpaExpr_ok_aux env_get_auxVar_tl
  get_auxVar_cons liftReE_of_hasNoOps)
open Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts (ckaQueryCert_gen ckaSrcSig
  ckaTagTightXQ)
open Computational.Proofs.WordRAM.Session.OuterDFCkaSendWitness (ckaBfsRecvOpCap
  ckaBfsRecvOpCap_le_of_queryMaxF8 ckaBfsSendOpCap ckaBstartSendOpCap ckaRsInitPost
  ckaSessQueryCode_opCap_chal_le ckaSsInitPost fitsBytesHead_of_ramWidthOK primAnsOk_cka_opCap
  primQueryBnd_cka_opCap primQueryBnd_of_sessDynKit_opCap sessOpByteCap sessOpByteCap_eq
  sessSendByteCap)
open Computational.Proofs.WordRAM.Session.OuterDFCkaUBucket (StartRecvOpCerts cAuthOKE_sessOK
  ckaSrcIface isNoOpE liftReE_compilePureAuxExpr_noOp startRecvAnsPost)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimAnsOk PrimQueryBnd
  ckaInitAExpr_ok ckaInitBExpr_ok ckaRecvExpr_ok ckaSendExpr_ok eqPtExpr_ok fitsBytesHead_bytes
  fitsBytesHead_io fits_const_le fits_mono fsInitRecvExpr_ok fsInitSendExpr_ok lamIExpr_ok
  prngInitExpr_ok prngUpExpr_ok)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  ckaSessQueryCode_opCap cka_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

/-! ## §1. `SessOK.withValFitsW`, Word-Fit Headroom, & `Fig8ROutBound` without `< 2 ^ 60` -/

local macro "pure_io_omega" : tactic => `(tactic|
  (dsimp only [atomicPureOps, compSz, Ops.ioW, AtomicPureOp.cost, AtomicPureOp.dom,
    AtomicPureOp.cod, AtomicPureOp.eval, Ty.io, atomicSig, ReductionDsl.AtomicSort.io,
    List.length_cons, List.length_nil];
   (try simp only [PNat.val_ofNat, List.length_replicate]); omega))

section ValFitsAndOutBounds

theorem _root_.Computational.Proofs.WordRAM.Session.Fig8LiftSOK.SessOK.withValFitsW
    {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : SessOK w enc A W P cm Q B) :
    SessOK w enc A W P cm (fun ρ y => Q ρ y ∧ ValFitsW w enc t y) B where
  fits := h.fits
  post ρ hp hρ y hy := ⟨h.post ρ hp hρ y hy, h.valFitsW hp hρ hy⟩
  dyn := h.dyn

private theorem add_div_le_div_add {a b w : ℕ} (hw0 : 0 < w) : a / w + b / w ≤ (a + b) / w :=
  (Nat.le_div_iff_mul_le hw0).mpr (by rw [Nat.add_mul]; exact Nat.add_le_add (Nat.div_mul_le_self a w) (Nat.div_mul_le_self b w))

private theorem fits_of_le_pow50_q {ℓ w n qep q X : ℕ} (hw64 : 64 ≤ w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hX : X ≤ 2 ^ 50 * (q + 2)) : Fits w X := by
  have hHead := sessionRAMTimeMax_fits_headroom64 hw64 hW; unfold Fits at hHead ⊢; omega

private theorem optPtBitsLe_of_hPt {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (o : Option Pt) : optPtBitsLe 512 o := by
  cases o with | none => trivial | some p => exact hPt p

private theorem admissible_some_le {Δ N l : ℕ} (h : some l ∈ admissibleLastLeakGuesses Δ N) : l + Δ ≤ N + 1 := by
  simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
    reduceCtorEq, Option.some.injEq, false_or] at h
  rcases h with ⟨_, _, rfl⟩; omega

private theorem ckaQOk_of_fig8QinOf {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (t : (Fig8G Pt ℓ).Domain) (ht : fig8QinOf Pt ℓ w n t) :
    ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) ∧
    (match (adaptQVal ((fig8SmCodec ℓ Pt).qenc t) : (fig8SrcQT ℓ Pt).denote) with
     | .inl (.inl (.inl (.inl x))) => (x.2.1.1.2.1.length ≤ sessSendByteCap ℓ ∧ optBytesLen x.2.1.1.2.2.2 ≤ sessSendByteCap ℓ) ∧ True
     | .inl (.inl (.inl (.inr x))) =>
         (x.2.1.1.2.1.length ≤ sessSendByteCap ℓ ∧ optBytesLen x.2.1.1.2.2.2 ≤ sessSendByteCap ℓ) ∧
         (x.2.2.1.1.2.1.length ≤ sessSendByteCap ℓ ∧ optBytesLen x.2.2.1.1.2.2.2 ≤ sessSendByteCap ℓ) ∧ True
     | .inl (.inl (.inr x)) | .inl (.inr x) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9
     | .inr _ => True) := by
  have hQ := fig8QinOf_hQin t ht; have hHead := sessionRAMTimeMax_fits_headroom64 hw64 hW
  have hFitLen : Fits w (BitCodec.encode t).length := by
    have hl : (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n := hQ.2; dsimp only [sessQueryMaxF8] at hl
    have : 1 ≤ (w + 1) * (q + 3) := by nlinarith
    have : 2 * n ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by nlinarith
    have : 36 * ℓ + 2 ^ 22 ≤ 36 * 10 ^ 6 + 2 ^ 22 := Nat.add_le_add_right (Nat.mul_le_mul_left 36 (le_of_lt hℓ)) _
    have : 36 * 10 ^ 6 + 2 ^ 22 < 2 ^ 50 := by decide
    have : 2 ^ 50 ≤ 2 ^ 50 * (q + 2) := Nat.le_mul_of_pos_right _ (by omega)
    exact lt_of_le_of_lt hl (lt_trans (by linarith [Nat.zero_le (2 ^ 48 * (q + 2) ^ 2)]) hHead)
  have hMsgCap : ∀ m : LibsignalMsgPublicPart × Plain ℓ, (BitCodec.encode m).length ≤ sessSendMaxF8 ℓ →
      let ⟨⟨_, pq, _, addr?⟩, _⟩ := m; pq.length ≤ sessSendByteCap ℓ ∧ optBytesLen addr? ≤ sessSendByteCap ℓ := by
    rintro ⟨⟨pn, pq, salt, addr?⟩, pl⟩ hm
    have hsub : (BitCodec.encode pq).length + (BitCodec.encode addr?).length ≤
        ((BitCodec.encode pn ++ (BitCodec.encode pq ++ (BitCodec.encode salt ++ BitCodec.encode addr?))) ++ BitCodec.encode pl).length := by
      simp only [List.length_append]; omega
    change _ ≤ (BitCodec.encode ((⟨pn, pq, salt, addr?⟩, pl) : LibsignalMsgPublicPart × Plain ℓ)).length at hsub
    rw [encode_bytes_length pq] at hsub
    have h20 : (2 ^ 20 : ℕ) = 1048576 := rfl
    dsimp only [sessSendMaxF8, sessSendByteCap] at hm ⊢; rw [h20] at hm
    cases addr? with
    | none => dsimp only [optBytesLen] at hm ⊢; omega
    | some ad => rw [encode_option_some_len, encode_bytes_length ad] at hsub; dsimp only [optBytesLen] at hm ⊢; omega
  have hCtCap : ∀ c : (ℕ × Option Pt) × (ℕ × LibsignalCiphertextWithSalt32),
      (BitCodec.encode c).length ≤ sessQueryMaxF8 ℓ n → c.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9 := by
    rintro ⟨⟨ep, t?⟩, ⟨idx, ⟨ser, tag⟩, salt⟩⟩ hc
    have hser : 9 * ser.length + 1 ≤
        ((BitCodec.encode ep ++ BitCodec.encode t?) ++ (BitCodec.encode idx ++ ((BitCodec.encode ser ++ BitCodec.encode tag) ++ BitCodec.encode salt))).length := by
      simp only [List.length_append]; rw [encode_bytes_length ser]; omega
    change _ ≤ (BitCodec.encode ((⟨ep, t?⟩, ⟨idx, ⟨ser, tag⟩, salt⟩) : (ℕ × Option Pt) × (ℕ × LibsignalCiphertextWithSalt32))).length at hser
    dsimp only; exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  refine ⟨fig8_valFitsW_qenc_of_natFieldsFit_and_fits t hQ.1 hFitLen, ?_⟩
  rcases ht with ⟨_, hfit⟩
  rcases t with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · have hlen : (false :: false :: false :: false :: (BitCodec.encode p ++ (BitCodec.encode m ++ BitCodec.encode r))).length ≤ sessSendMaxF8 ℓ := hfit
    simp only [List.length_cons, List.length_append] at hlen; exact ⟨hMsgCap m (by omega), trivial⟩
  · have hlen : (false :: false :: false :: true :: (BitCodec.encode p ++ (BitCodec.encode m0 ++ (BitCodec.encode m1 ++ BitCodec.encode r)))).length ≤ sessSendMaxF8 ℓ := hfit
    simp only [List.length_cons, List.length_append] at hlen; exact ⟨hMsgCap m0 (by omega), hMsgCap m1 (by omega), trivial⟩
  · have hlen : (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ sessQueryMaxF8 ℓ n := hfit
    simp only [List.length_cons, List.length_append] at hlen; exact ⟨optPtBitsLe_of_hPt hPt c.1.2, hCtCap c (by omega)⟩
  · have hlen : (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ sessQueryMaxF8 ℓ n := hfit
    simp only [List.length_cons, List.length_append] at hlen; exact ⟨optPtBitsLe_of_hPt hPt c.1.2, hCtCap c (by omega)⟩
  · exact trivial

private theorem fig8ROutBound_arm0_of_valFitsW {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hc : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) (hvf : ValFitsW w (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) hc)
    (hlen : hc.2.2.1.1.length ≤ sessOpByteCap ℓ) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some hc)) := by
  rcases hc with ⟨⟨ep, t?⟩, ⟨idx, ⟨ct, tag⟩, salt⟩⟩
  dsimp only at hvf hlen
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hidxBits : (BitCodec.encode idx).length ≤ 388 := encode_nat_len_le_of_lt_pow (lt_of_lt_of_le hvf.2.1 hpow)
  have hlct : (BitCodec.encode (lctOfV (ℓ := ℓ) (Pt := Pt) (idx, ((ct, tag), salt)))).length ≤ 9 * ct.length + 709 := by rw [encode_lctOfV_len_eq]; omega
  have harm0 := fig8SmRTSer_bits_arm0_some_le_of_lct (ℓ := ℓ) w t? (lt_of_lt_of_le hvf.1.1 hpow) hPt hlct
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  dsimp only [Fig8ROutBound] at harm0 hlen ⊢; rw [hbc] at hlen; have h26 : (2 ^ 26 : ℕ) = 67108864 := rfl; omega

private theorem fig8ROutBound_arm1_of_valFitsW {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192) (rr : CRR ℓ Pt)
    (hvf : ValFitsW w (aEnc ℓ Pt) (smRrT (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)) rr)
    (hmsg : ∀ ep idx mo m', rr = .inr (ep, idx, mo) → mo = some m' →
      m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ sessQueryMaxF8 ℓ n / 9 + 8) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr))) := by
  rcases rr with ⟨⟩ | ⟨ep, idx, mo⟩
  · exact fig8ROutBound_arm1_rejected w n q
  · have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    have hepBits : (BitCodec.encode ep).length ≤ 388 := encode_nat_len_le_of_lt_pow (lt_of_lt_of_le hvf.1 hpow)
    have hidxBits : (BitCodec.encode idx).length ≤ 388 := encode_nat_len_le_of_lt_pow (lt_of_lt_of_le hvf.2.1 hpow)
    have h26 : (2 ^ 26 : ℕ) = 67108864 := rfl
    cases mo with
    | none =>
        dsimp only [Fig8ROutBound]; rw [fig8SmRTSer_bits_arm1]
        change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++ [false]))).length ≤ _
        simp only [List.length_cons, List.length_append, List.length_nil]; omega
    | some m' =>
        rcases m' with ⟨⟨pn, pq, salt, addr?⟩, pl⟩
        have hsum := hmsg ep idx _ _ rfl rfl
        have hwlen : 9 * (sessQueryMaxF8 ℓ n / 9) ≤ 2 * n + 36 * ℓ + 2 ^ 22 := Nat.mul_div_le (sessQueryMaxF8 ℓ n) 9
        dsimp only [Fig8ROutBound]; rw [fig8SmRTSer_bits_arm1]
        change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++
            (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pq, (salt, addr?)))) ++ BitCodec.encode pl))))).length ≤ _
        simp only [List.length_cons, List.length_append]; rw [encode_lpubOfV_len_eq, encode_plain_len]
        have h22 : (2 ^ 22 : ℕ) = 4194304 := rfl
        cases addr? <;> (dsimp only [optBytesLen] at hsum ⊢; omega)

private theorem fig8ROutBound_arm2_of_valFitsW {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (st : CPS ℓ Pt)
    (hvf : ValFitsW w (aEnc ℓ Pt)
      (.prod .bool (.prod (.base .bv256) (.prod (.opt (fsSendStT (ℓ := ℓ) (Pt := Pt)))
        (.prod (.tbl (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))))
          (.prod (ckaStT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt (.base .pt)) .nat)))))) st)
    (htc : st.2.2.2.2.2.2 ≤ q)
    (hsk : vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) st.2.2.2.2.2.2 st.2.2.2.1 ≤ q * maxForwardJumps) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some st))) := by
  change Bool × BitVec 256 × Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote ×
    (ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) × (ckaStT (ℓ := ℓ) (Pt := Pt)).denote × Option Pt × ℕ at st
  rcases st with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
  have htc' : (tc : ℕ) ≤ q := htc
  have hsk' : vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) tc vrTbl ≤ q * maxForwardJumps := hsk
  have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have htcFit : Fits w tc := hvf.2.2.2.2.2.2
  have htcBits : (BitCodec.encode tc).length ≤ 388 := encode_nat_len_le_of_lt_pow (lt_of_lt_of_le htcFit hpow)
  have hvsLen : (BitCodec.encode (vs?.map fsSendStOfV)).length ≤ 645 := by
    cases vs? with
    | none => rw [Option.map_none, encode_option_none_len]; omega
    | some ss =>
        rcases ss with ⟨ck, idx⟩
        have hi : (BitCodec.encode idx).length ≤ 388 := encode_nat_len_le_of_lt_pow (lt_of_lt_of_le hvf.2.2.1.2 hpow)
        rw [Option.map_some, encode_option_some_len, encode_fsSendStOfV_len_eq]; omega
  have hvrLen : (BitCodec.encode (((List.range (tc + 1)).map vrTbl).map (Option.map fsRecvStOfV))).length ≤
      1 + 647 * (tc + 1) + 645 * vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) tc vrTbl := by
    rw [encode_optRecv_list_len_eq]
    have haux : ∀ ks : List ℕ, (∀ j ∈ ks, j ≤ tc) →
        (((ks.map vrTbl).map (Option.map fsRecvStOfV)).map fun o => 1 + (BitCodec.encode o).length).sum ≤
          647 * ks.length + 645 * (ks.map fun e => match vrTbl e with | none => 0 | some r => r.2.2.length).sum := by
      intro ks hks; induction ks with
      | nil => simp
      | cons j tl ih =>
          have htl := ih (fun x hx => hks x (List.mem_cons_of_mem _ hx))
          have hjVf : ValFitsW w (aEnc ℓ Pt) (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) (vrTbl j) := hvf.2.2.2.1 j (lt_of_le_of_lt (hks j List.mem_cons_self) htcFit)
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          cases hget : vrTbl j with
          | none => simp only [Option.map_none]; rw [encode_option_none_len]; omega
          | some rs =>
              rcases rs with ⟨rck, ri, sk⟩; rw [hget] at hjVf
              have hrec := encode_fsRecvStOfV_len_le (ℓ := ℓ) (Pt := Pt) rck ri sk
                (lt_of_lt_of_le hjVf.2.1 hpow) (fun e he => lt_of_lt_of_le (hjVf.2.2.2 e he).1 hpow)
              simp only [Option.map_some]; rw [encode_option_some_len]; omega
    have h := haux (List.range (tc + 1)) (fun j hj => by rw [List.mem_range] at hj; omega)
    have hvceq : ((List.range (tc + 1)).map fun e => match vrTbl e with | none => 0 | some r => r.2.2.length).sum =
        vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) tc vrTbl := by
      unfold vrCostSum; congr 1; refine List.map_congr_left fun e _ => ?_; cases vrTbl e <;> rfl
    rw [List.length_range, hvceq] at h; omega
  have hcka : (BitCodec.encode (ckaStOfV γv)).length ≤ 513 := (encode_ckaStOfV_len_le (ℓ := ℓ) hPt γv).trans (by norm_num)
  have hcur : (BitCodec.encode cur?).length ≤ 513 := encode_opt_pt_len_le hPt cur?
  have hmf : maxForwardJumps = 25000 := rfl; rw [hmf] at hsk'
  dsimp only [Fig8ROutBound]; rw [fig8SmRTSer_bits_arm2_some_eq]
  have := Nat.mul_le_mul_left 647 (Nat.add_le_add_right htc' 1); have := Nat.mul_le_mul_left 645 hsk'
  have h28 : (2 ^ 28 : ℕ) = 268435456 := rfl; omega

end ValFitsAndOutBounds

/-! ## §2. `Fits`-Based `CkaOpCerts` (`ckaOpCerts_fits`) & Pure Site Weights -/

section CkaOpCertsFits

private def ckaFsSendPreW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w pqB addrB : ℕ)
    (x : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) : Prop :=
  Fits w (x.1.2 + 1) ∧ optPtBitsLe 512 x.2.1.2 ∧ x.2.2.1.2.1.length ≤ pqB ∧ optBytesLen x.2.2.1.2.2.2 ≤ addrB

private def ckaFsSendPostW {ℓ : ℕ} {Pt : Type} (capRaw : ℕ)
    (x : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))
    (res : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  res.1.2 = x.1.2 + 1 ∧ res.2.1 = x.1.2 + 1 ∧ res.2.2.1.1.length ≤ capRaw

private def ckaFsRecvPreW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w B0 wLen : ℕ)
    (x : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  Fits w (x.1.2.1 + maxForwardJumps + 1) ∧ Fits w (B0 + maxForwardJumps) ∧ x.2.2.2.1.1.length ≤ wLen ∧ optPtBitsLe 512 x.2.1.2

private def ckaFsRecvPostW {ℓ : ℕ} {Pt : Type} (B0 B wLen : ℕ)
    (x : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)
    (res : Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))) : Prop :=
  ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
    rs'.2.1 ≤ x.1.2.1 + maxForwardJumps + 1 ∧ rs'.2.2.length ≤ min B0 x.1.2.2.length + maxForwardJumps ∧
    i' ≤ B ∧ pub.2.1.length + optBytesLen pub.2.2.2 ≤ wLen + 8

private theorem vecU8_dummyKey_bytes_len : (vecU8 dummyKey.bytes).length = 32 := by
  have htu : ∀ l : List (BitVec 8), (CryptoVerification.E2E.toU8 l).length = l.length := fun l => by
    induction l with | nil => rfl | cons _ _ _ => simp [CryptoVerification.E2E.toU8]
  rw [vecU8, htu]; exact dummyKey.bytes.toList_length

private structure PureOpBnds (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (f : (p : AtomicPureOp) → (AtomicPureOp.dom ℓ Pt p).denote → ℕ) where
  pbytes32 : ∀ bs : List UInt8, bs.length = 32 → f (.pbytesLit 32 bs) () ≤ 95000
  pkOf32 : ∀ bs : List UInt8, bs.length = 32 → f .pkOfPbytes bs ≤ 60000
  litC : f (.bytesLit 1 [chainKeySeed]) () ≤ 8000
  litM : f (.bytesLit 1 [messageKeySeed]) () ≤ 8000
  u32Lit0 : f (.u32Lit 0#32) () ≤ 5000
  u8LitVer : f (.u8Lit currentVersion) () ≤ 5000
  u32OfNat : ∀ n : ℕ, ReductionDsl.bits n ≤ w → w ≤ 192 → f .u32OfNat n ≤ 10000
  bLen : ∀ (rawCap : ℕ) (raw : List (BitVec 8)), raw.length ≤ rawCap → f (.bytesLen 32) raw ≤ 1377 * (rawCap / 32 + rawCap / 256) + 20000
  bTake : ∀ (rawCap m : ℕ) (raw : List (BitVec 8)), m ≤ rawCap → raw.length ≤ rawCap → f (.bytesTake 32) (m, raw) ≤ 1377 * (2 * (rawCap / 32) + rawCap / 256) + 60000
  bDrop : ∀ (rawCap m : ℕ) (raw : List (BitVec 8)), m = raw.length - 8 → raw.length ≤ rawCap → f (.bytesDrop 32) (m, raw) ≤ 1377 * (rawCap / 32 + rawCap / 256) + 60000
  bTakeK : ∀ bs : List (BitVec 8), bs.length ≤ 8 → f (.bytesTakeK 32 8) bs ≤ 62000
  toU64 : ∀ bs : List (BitVec 8), bs.length ≤ 8 → f .bytesToU64Le bs ≤ 17000
  bvEq : ∀ p, f .bv256Eq p ≤ 10000
  lit8 : f (.bytesLit 8 (List.replicate 8 0#8)) () ≤ 28000
  app0 : ∀ (wLen : ℕ) (ser : List (BitVec 8)), ser.length ≤ wLen → f .bytesAppend8 (ser, List.replicate 8 0#8) ≤ 1377 * (2 * (wLen / 32)) + 16000
  parse : ∀ (wLen : ℕ) (ser : List (BitVec 8)), ser.length ≤ wLen → f .signalMsgParse (ser ++ List.replicate 8 0#8) ≤ 1377 * (ℓ / 32) + 1377 * (2 * (wLen / 32)) + 66000
  u64Le : ∀ tag, f .u64LeBytes tag ≤ 16000
  appTag : ∀ (wLen : ℕ) (ser : List (BitVec 8)) (tag : BitVec 64), ser.length ≤ wLen → f .bytesAppend8 (ser, toLEBytes 8 tag) ≤ 1377 * (2 * (wLen / 32)) + 16000
  u8Eq : ∀ p, f .u8Eq p ≤ 8000
  pkEq : ∀ p, f .pkEq p ≤ 12000
  u32Eq : ∀ p, f .u32Eq p ≤ 8000
  bytesEq : ∀ a b : List (BitVec 8), 0 < w → f (.bytesEq 32 32) (a, b) ≤ 1377 * 65 + 1377 * (a.length / w)

private theorem bits_div256_le {m cap : ℕ} (hm : m ≤ cap) : ReductionDsl.bits m / 256 ≤ cap / 256 + 1 := by
  have hb : ReductionDsl.bits m ≤ cap + 1 := Nat.add_le_add_right ((Nat.log_le_self 2 m).trans hm) 1
  have := Nat.div_le_div_right (c := 256) hb; omega

private theorem pureOpBnds_of_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (f : (p : AtomicPureOp) → (AtomicPureOp.dom ℓ Pt p).denote → ℕ)
    (hf : ∀ p x, f p x ≤ 1377 * (atomicPureOps ℓ Pt).cost p + 1377 * compSz ℓ Pt w p x) :
    PureOpBnds ℓ w Pt f where
  pbytes32 bs hbs := (hf (.pbytesLit 32 bs) ()).trans (by
    have hc : (atomicPureOps ℓ Pt).cost (.pbytesLit 32 bs) = 64 := by dsimp only [atomicPureOps, AtomicPureOp.cost]; simp only [PNat.val_ofNat, hbs]
    have hs : compSz ℓ Pt w (.pbytesLit 32 bs) () = 3 := by change 1 + ((bs.length + 31) / 32 + 1) = 3; rw [hbs]
    rw [hc, hs]; omega)
  pkOf32 bs hbs := (hf .pkOfPbytes bs).trans (by
    have hs : compSz ℓ Pt w .pkOfPbytes bs = 4 := by change ((bs.length + 31) / 32 + 1) + 2 = 4; rw [hbs]
    rw [show (atomicPureOps ℓ Pt).cost .pkOfPbytes = 33 from rfl, hs]; omega)
  litC := (hf (.bytesLit 1 [chainKeySeed]) ()).trans (by pure_io_omega)
  litM := (hf (.bytesLit 1 [messageKeySeed]) ()).trans (by pure_io_omega)
  u32Lit0 := (hf (.u32Lit 0#32) ()).trans (by pure_io_omega)
  u8LitVer := (hf (.u8Lit currentVersion) ()).trans (by pure_io_omega)
  u32OfNat n hb hw192 := (hf .u32OfNat n).trans (by
    have hdiv : ReductionDsl.bits n / 256 = 0 := by omega
    rw [show (atomicPureOps ℓ Pt).cost .u32OfNat = 1 from rfl, show compSz ℓ Pt w .u32OfNat n = ReductionDsl.bits n / 256 + 2 from rfl, hdiv]; omega)
  bLen rawCap raw hraw := (hf (.bytesLen 32) raw).trans (by
    have := bits_div256_le hraw
    rw [show (atomicPureOps ℓ Pt).cost (.bytesLen 32) = 8 from rfl,
      show compSz ℓ Pt w (.bytesLen 32) raw = ((raw.length + 31) / 32 + 1) + (ReductionDsl.bits raw.length / 256 + 1) from rfl]; omega)
  bTake rawCap m raw hm hraw := (hf (.bytesTake 32) (m, raw)).trans (by
    have := (List.length_take_le' m raw).trans hraw; have := bits_div256_le hm
    rw [show (atomicPureOps ℓ Pt).cost (.bytesTake 32) = 33 from rfl,
      show compSz ℓ Pt w (.bytesTake 32) (m, raw) = (1 + (ReductionDsl.bits m / 256 + 1) + ((raw.length + 31) / 32 + 1)) + (((raw.take m).length + 31) / 32 + 1) from rfl]; omega)
  bDrop rawCap m raw hmEq hraw := (hf (.bytesDrop 32) (m, raw)).trans (by
    have : (raw.drop m).length ≤ 8 := by rw [List.length_drop, hmEq]; omega
    have := bits_div256_le (show m ≤ rawCap by omega)
    rw [show (atomicPureOps ℓ Pt).cost (.bytesDrop 32) = 33 from rfl,
      show compSz ℓ Pt w (.bytesDrop 32) (m, raw) = (1 + (ReductionDsl.bits m / 256 + 1) + ((raw.length + 31) / 32 + 1)) + (((raw.drop m).length + 31) / 32 + 1) from rfl]; omega)
  bTakeK bs _ := (hf (.bytesTakeK 32 8) bs).trans (by
    have := List.length_take_le 8 bs
    rw [show (atomicPureOps ℓ Pt).cost (.bytesTakeK 32 8) = 40 from rfl,
      show compSz ℓ Pt w (.bytesTakeK 32 8) bs = ((bs.length + 31) / 32 + 1) + (((bs.take 8).length + 31) / 32 + 1) from rfl]; omega)
  toU64 bs hbs := (hf .bytesToU64Le bs).trans (by
    rw [show (atomicPureOps ℓ Pt).cost .bytesToU64Le = 8 from rfl, show compSz ℓ Pt w .bytesToU64Le bs = ((bs.length + 31) / 32 + 1) + 1 from rfl]; omega)
  bvEq p := (hf .bv256Eq p).trans (by pure_io_omega)
  lit8 := (hf (.bytesLit 8 (List.replicate 8 0#8)) ()).trans (by pure_io_omega)
  app0 wLen ser hser := (hf .bytesAppend8 (ser, List.replicate 8 0#8)).trans (by
    have htk : (List.replicate 8 (0#8 : BitVec 8)).take 8 = List.replicate 8 0#8 := by decide
    rw [show (atomicPureOps ℓ Pt).cost .bytesAppend8 = 2 from rfl,
      show compSz ℓ Pt w .bytesAppend8 (ser, List.replicate 8 0#8) = (1 + ((ser.length + 31) / 32 + 1) + (((List.replicate 8 (0#8 : BitVec 8)).length + 31) / 32 + 1)) + (((ser ++ (List.replicate 8 (0#8 : BitVec 8)).take 8).length + 31) / 32 + 1) from rfl,
      htk, List.length_append, List.length_replicate]; omega)
  parse wLen ser hser := (hf .signalMsgParse (ser ++ List.replicate 8 0#8)).trans (by
    let body := ser ++ List.replicate 8 0#8
    have hbl : body.length ≤ wLen + 8 := by dsimp only [body]; rw [List.length_append, List.length_replicate]; omega
    have hioLe : (atomicPureOps ℓ Pt).ioW .signalMsgParse body ≤ 2 * (wLen / 32) + 25 := by
      change ((body.length + 31) / 32 + 1) + ReductionDsl.Ty.io (.opt signalParsedT) (AtomicPureOp.eval ℓ Pt .signalMsgParse body) ≤ _
      generalize hpm : AtomicPureOp.eval ℓ Pt .signalMsgParse body = parsed
      cases parsed with
      | none => change _ + 1 ≤ _; omega
      | some v' =>
          rcases v' with ⟨⟨v8, pk, u1, u2⟩, ct, pq, ad?⟩
          have hs := signalMsgParse_eval_sum_le ℓ Pt body hpm
          have hdiv1 : ct.length / 32 + pq.length / 32 ≤ (ct.length + pq.length) / 32 := add_div_le_div_add (by decide)
          cases ad? with
          | none =>
              have hdiv2 : (ct.length + pq.length) / 32 ≤ (wLen + 8) / 32 := Nat.div_le_div_right (by dsimp only [optBytesLen] at hs; omega)
              change _ + (1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((ct.length + 31) / 32 + 1) + (1 + ((pq.length + 31) / 32 + 1) + 1)))) ≤ _; omega
          | some a =>
              have hdiv2 : (ct.length + pq.length) / 32 + a.length / 32 ≤ (ct.length + pq.length + a.length) / 32 := add_div_le_div_add (by decide)
              have hdiv3 : (ct.length + pq.length + a.length) / 32 ≤ (wLen + 8) / 32 := Nat.div_le_div_right (by dsimp only [optBytesLen] at hs; omega)
              change _ + (1 + (1 + (1 + 1 + (1 + 2 + (1 + 1 + 1))) + (1 + ((ct.length + 31) / 32 + 1) + (1 + ((pq.length + 31) / 32 + 1) + (1 + ((a.length + 31) / 32 + 1)))))) ≤ _; omega
    rw [show (atomicPureOps ℓ Pt).cost .signalMsgParse = ℓ / 32 + 18 from rfl, show compSz ℓ Pt w .signalMsgParse body = (atomicPureOps ℓ Pt).ioW .signalMsgParse body from rfl]; omega)
  u64Le tag := (hf .u64LeBytes tag).trans (by
    rw [show (atomicPureOps ℓ Pt).cost .u64LeBytes = 8 from rfl,
      show compSz ℓ Pt w .u64LeBytes tag = 1 + (((toLEBytes 8 tag).length + 31) / 32 + 1) from rfl, toLEBytes8_length tag]; omega)
  appTag wLen ser tag hser := (hf .bytesAppend8 (ser, toLEBytes 8 tag)).trans (by
    have hl := toLEBytes8_length tag; have htk : (toLEBytes 8 tag).take 8 = toLEBytes 8 tag := List.take_of_length_le (le_of_eq hl)
    rw [show (atomicPureOps ℓ Pt).cost .bytesAppend8 = 2 from rfl,
      show compSz ℓ Pt w .bytesAppend8 (ser, toLEBytes 8 tag) = (1 + ((ser.length + 31) / 32 + 1) + (((toLEBytes 8 tag).length + 31) / 32 + 1)) + (((ser ++ (toLEBytes 8 tag).take 8).length + 31) / 32 + 1) from rfl,
      htk, List.length_append, hl]; omega)
  u8Eq p := (hf .u8Eq p).trans (by pure_io_omega)
  pkEq p := (hf .pkEq p).trans (by pure_io_omega)
  u32Eq p := (hf .u32Eq p).trans (by pure_io_omega)
  bytesEq a b _ := (hf (.bytesEq 32 32) (a, b)).trans (by
    have hc : (atomicPureOps ℓ Pt).cost (.bytesEq 32 32) = 64 := by dsimp only [atomicPureOps, AtomicPureOp.cost]; simp only [PNat.val_ofNat]
    have hd : min a.length b.length / w ≤ a.length / w := Nat.div_le_div_right (Nat.min_le_left _ _)
    rw [hc, show compSz ℓ Pt w (.bytesEq 32 32) (a, b) = min a.length b.length / w + 1 from rfl]; omega)

private theorem ckaFsSend_budget_le (qHmac1 qDerive qAesEnc qPtEnc qSigEncSlope qSigEncBase rawCap pqB addrB BfsSend : ℕ)
    (h : (2 * qHmac1 + 16000) + (qDerive + qAesEnc + max 155000 qPtEnc + 20000 +
      (qSigEncSlope * (rawCap + pqB + addrB) + qSigEncBase) + 1377 * (5 * (rawCap / 32) + 4 * (rawCap / 256)) + 239000) ≤ BfsSend) :
    8000 + 8000 + 2 * qHmac1 + (5000 + qDerive + qAesEnc + 5000 + max (95000 + 60000) qPtEnc + 10000 +
      (qSigEncSlope * (rawCap + pqB + addrB) + qSigEncBase) + (1377 * (rawCap / 32 + rawCap / 256) + 20000) +
      (1377 * (2 * (rawCap / 32) + rawCap / 256) + 60000) + (1377 * (rawCap / 32 + rawCap / 256) + 20000) +
      (1377 * (rawCap / 32 + rawCap / 256) + 60000) + 62000 + 17000) ≤ BfsSend := by
  have : 95000 + 60000 = 155000 := rfl; rw [this]; linarith

private theorem ckaFsRecv_joint_arith {w wLen ser8Len ctLen pqLen adLen qMacSlope qMacBase qAesDecSlope qAesDecBase vMac vPq vAd vDec : ℕ}
    (hw0 : 0 < w) (hwlen8 : ser8Len ≤ wLen + 8) (hsum : ctLen + pqLen + adLen ≤ wLen + 8)
    (hmac : vMac ≤ qMacSlope * (ser8Len + adLen) + qMacBase) (hpq : vPq ≤ 1377 * 65 + 1377 * (pqLen / w))
    (had : vAd ≤ 1377 * 65 + 1377 * (adLen / w)) (hdec : vDec ≤ qAesDecSlope * ctLen + qAesDecBase) :
    vMac + vPq + vAd + vDec ≤ 1377 * ((wLen + 8) / w) + (qMacSlope + max qMacSlope qAesDecSlope) * (wLen + 8) + qMacBase + qAesDecBase + 200000 := by
  have := Nat.mul_le_mul_left 1377 ((add_div_le_div_add hw0).trans (Nat.div_le_div_right (show pqLen + adLen ≤ wLen + 8 by omega)))
  have hs1 : qMacSlope * ser8Len ≤ qMacSlope * (wLen + 8) := Nat.mul_le_mul_left _ hwlen8
  have hs2 : qMacSlope * adLen + qAesDecSlope * ctLen ≤ max qMacSlope qAesDecSlope * (wLen + 8) :=
    (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left _ _)) (Nat.mul_le_mul_right _ (le_max_right _ _))).trans
      (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega))
  rw [Nat.mul_add] at hmac; rw [Nat.add_mul]; omega

private theorem ckaFsRecv_budget_le (ℓ wLen qHmac1 qDerive qPtEnc bJoint BfsRecv : ℕ)
    (h : 318000 + 1377 * (2 * (ℓ / 32)) + 1377 * (10 * (wLen / 32)) +
      25001 * (2 * qHmac1 + 16000) + qDerive + max 155000 qPtEnc + bJoint ≤ BfsRecv) :
    (28000 + (1377 * (2 * (wLen / 32)) + 16000) + (1377 * (ℓ / 32) + 1377 * (2 * (wLen / 32)) + 66000)) +
      (maxForwardJumps + 1) * (8000 + 8000 + 2 * qHmac1) +
      (10000 + 28000 + (1377 * (2 * (wLen / 32)) + 16000) + (1377 * (ℓ / 32) + 1377 * (2 * (wLen / 32)) + 66000) +
        5000 + qDerive + 16000 + (1377 * (2 * (wLen / 32)) + 16000) + 8000 + 5000 + 12000 +
        max (95000 + 60000) qPtEnc + 2 * 8000 + 10000 + bJoint) ≤ BfsRecv := by
  have h1 : maxForwardJumps = 25000 := rfl; have h2 : 95000 + 60000 = 155000 := rfl; rw [h1, h2]; linarith

private theorem ckaOpMacro_fsSend_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (idOf : Party → IdentityKey) (B0 : ℕ) : ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .fsSend = fsSendExpr ℓ Pt C Dh encPt encT lam := rfl

private theorem ckaOpMacro_fsRecv_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (idOf : Party → IdentityKey) (B0 B : ℕ) : ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 (.fsReceive B) = fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B := rfl

section OpCertsPrim
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
    (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}

section IrredSendRecv
attribute [local irreducible] fsSendExpr fsRecvExpr

set_option maxRecDepth 1024 in
private theorem ckaFsSend_fits_of_prim (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (idOf : Party → IdentityKey)
    (B0 rawCap pqB addrB BfsSend : ℕ)
    (pa : PrimAnsOk C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 A rawCap rawCap)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 Wd)
    (hHeadSend : FitsBytesHead w ℓ (max (rawCap + pqB + addrB) rawCap))
    (hbFsSend : (2 * qb.qHmac1 + 16000) + (qb.qDerive + qb.qAesEnc + max 155000 qb.qPtEnc + 20000 +
      (qb.qSigEncSlope * (rawCap + pqB + addrB) + qb.qSigEncBase) + 1377 * (5 * (rawCap / 32) + 4 * (rawCap / 256)) + 239000) ≤ BfsSend) :
    SessOK w (aEnc ℓ Pt) A Wd (fun ρ => ckaFsSendPreW w pqB addrB (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
      (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 .fsSend))
      (fun ρ y => ckaFsSendPostW rawCap (envHd ρ) y) BfsSend := by
  rw [ckaOpMacro_fsSend_eq]
  have hp := pureOpBnds_of_le (w := w) (fun p x => Wd.f (pureOpSite C K Dh encPt encT decT lam p) x) qb.ok_pure
  have hRawHead : FitsBytesHead w ℓ rawCap := fits_mono (Nat.mul_le_mul_left (16 * w) (Nat.add_le_add_right (Nat.add_le_add_right (le_max_right _ _) _) _)) hHeadSend
  have hRawFits : Fits w (9 * rawCap + 1) := fitsBytesHead_bytes hw64 hRawHead (Nat.le_add_right _ _)
  have hIoBytes : Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) + (w + 1) + ((rawCap + 31) / 32 + 1) + 4)) := by
    rw [show 1 + ((rawCap + 31) / 32 + 1) + (w + 1) + ((rawCap + 31) / 32 + 1) + 4 = (1 + ((rawCap + 31) / 32 + 1) + (w + 1) + ((rawCap + 31) / 32 + 1) + 3) + 1 from Nat.succ_eq_add_one _]
    exact fitsBytesHead_io hRawHead (by clear pa qb hHeadSend hRawHead hRawFits hbFsSend hp; omega)
  exact (fsSendExpr_fits (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) hw64 (ptCap := 512) (pqCap := pqB) (adCap := addrB)
    (ctCap := rawCap) (rawCap := rawCap) hRawFits hRawFits hIoBytes (bLitC := 8000) (bLitM := 8000) (bHmac := qb.qHmac1) (bU32Lit := 5000)
    (bDerive := qb.qDerive) (bAesEnc := qb.qAesEnc) (bPkLit := 95000) (bPkOf := 60000) (bPtEnc := qb.qPtEnc) (bU8Lit := 5000) (bU32OfNat := 10000)
    (bSigEnc := qb.qSigEncSlope * (rawCap + pqB + addrB) + qb.qSigEncBase)
    (bBLen := 1377 * (rawCap / 32 + rawCap / 256) + 20000) (bBTake := 1377 * (2 * (rawCap / 32) + rawCap / 256) + 60000)
    (bBDrop := 1377 * (rawCap / 32 + rawCap / 256) + 60000) (bBTakeK := 62000) (bToU64 := 17000)
    hp.litC hp.litM (fun k s hs => qb.ok_hmac1 k s (le_of_eq hs)) hp.u32Lit0 qb.ok_derive qb.ok_aesEnc pa.aesEnc_len
    (hp.pbytes32 (vecU8 dummyKey.bytes) vecU8_dummyKey_bytes_len) (hp.pkOf32 (vecU8 dummyKey.bytes) vecU8_dummyKey_bytes_len)
    (fun p _ => qb.ok_ptEnc p) hp.u8LitVer (fun n hn => hp.u32OfNat n (bits_le_of_fits hw0 hn) hw192)
    (fun hdr ct pq ad? idS idR mk hct hpq had => by
      have hadEq : Computational.Proofs.WordRAM.Session.OuterDFPrngOps.optBytesLen ad? = optBytesLen ad? := by cases ad? <;> rfl
      refine (qb.ok_sigEnc hdr ct pq ad? idS idR mk).trans ?_; rw [hadEq]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hct hpq) had)) _)
    pa.sigEnc_len (hp.bLen rawCap) (hp.bTake rawCap) (hp.bDrop rawCap) hp.bTakeK hp.toU64).conseq
    (fun _ h => h.1) (fun _ _ _ hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩) (ckaFsSend_budget_le _ _ _ _ _ _ _ _ _ _ hbFsSend)

set_option maxRecDepth 1024 in
private theorem ckaFsRecv_fits_of_prim (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (idOf : Party → IdentityKey) (B0 B wLen BfsRecv : ℕ)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 Wd)
    (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B) (hHeadRecv : FitsBytesHead w ℓ (2 * wLen + 80))
    (hbFsRecv : 318000 + 1377 * (2 * (ℓ / 32)) + 1377 * (10 * (wLen / 32)) +
      25001 * (2 * qb.qHmac1 + 16000) + qb.qDerive + max 155000 qb.qPtEnc +
      (1377 * ((wLen + 8) / w) + (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (wLen + 8) + qb.qMacBase + qb.qAesDecBase + 200000) ≤ BfsRecv) :
    SessOK w (aEnc ℓ Pt) A Wd (fun ρ => ckaFsRecvPreW w B0 wLen (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
      (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 (.fsReceive B)))
      (fun ρ y => ckaFsRecvPostW B0 B wLen (envHd ρ) y) BfsRecv := by
  rw [ckaOpMacro_fsRecv_eq]
  have hp := pureOpBnds_of_le (w := w) (fun p x => Wd.f (pureOpSite C K Dh encPt encT decT lam p) x) qb.ok_pure
  have hB00 : Fits w B0 := fits_mono (Nat.le_add_right B0 maxForwardJumps) hB0
  have hB01 : Fits w (B0 + 1) := fits_mono (Nat.add_le_add_left (by decide : 1 ≤ maxForwardJumps) B0) hB0
  have hℓFit : Fits w (8 * ℓ) := fits_const_le hw64 (show 8 * ℓ < 2 ^ 64 by clear qb hHeadRecv hbFsRecv hB0 hB hB00 hB01 hp; omega)
  have hWLenHead : FitsBytesHead w ℓ (wLen + 8) := fits_mono (Nat.mul_le_mul_left (16 * w) (Nat.add_le_add_right (Nat.add_le_add_right (by omega) _) _)) hHeadRecv
  let bJoint := 1377 * ((wLen + 8) / w) + (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (wLen + 8) + qb.qMacBase + qb.qAesDecBase + 200000
  exact (fsRecvExpr_fits (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) hw64 B0 B hB00 hB01 hB (ptCap := 512) (wLen := wLen)
    hℓFit (fitsBytesHead_bytes hw64 hWLenHead (Nat.le_add_right _ _))
    (fitsBytesHead_io hHeadRecv (by clear bJoint qb hHeadRecv hbFsRecv hp; omega))
    (fitsBytesHead_io hHeadRecv (by clear bJoint qb hHeadRecv hbFsRecv hp; omega))
    (fitsBytesHead_io hHeadRecv (by clear bJoint qb hHeadRecv hbFsRecv hp; omega))
    (bLitC := 8000) (bLitM := 8000) (bHmac := qb.qHmac1) (bBvEq := 10000) (bLit8 := 28000)
    (bApp0 := 1377 * (2 * (wLen / 32)) + 16000) (bParse := 1377 * (ℓ / 32) + 1377 * (2 * (wLen / 32)) + 66000)
    (bU32Lit := 5000) (bDerive := qb.qDerive) (bU64Le := 16000) (bAppTag := 1377 * (2 * (wLen / 32)) + 16000)
    (bPkLit := 95000) (bPkOf := 60000) (bPtEnc := qb.qPtEnc) (bU8Lit := 5000) (bU8Eq := 8000) (bPkEq := 12000) (bU32Eq := 8000) (bU32OfNat := 10000) (bJoint := bJoint)
    hp.litC hp.litM (fun k s hs => qb.ok_hmac1 k s (le_of_eq hs)) hp.bvEq hp.lit8 (hp.app0 wLen) (hp.parse wLen)
    hp.u32Lit0 qb.ok_derive hp.u64Le (hp.appTag wLen) (hp.pbytes32 (vecU8 dummyKey.bytes) vecU8_dummyKey_bytes_len)
    (hp.pkOf32 (vecU8 dummyKey.bytes) vecU8_dummyKey_bytes_len) (fun p _ => qb.ok_ptEnc p)
    hp.u8LitVer hp.u8Eq hp.pkEq hp.u32Eq (fun n hn => hp.u32OfNat n (bits_le_of_fits hw0 hn) hw192)
    (fun ser tag ct pqP adP? pqPub adPub? idS idR macKey encKey iv hser hsum _ _ => by
      have hwlen8 : (ser ++ toLEBytes 8 tag).length ≤ wLen + 8 := by rw [List.length_append, toLEBytes8_length]; exact Nat.add_le_add_right hser 8
      have hmac : Wd.q (symTag C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) .signalMsgVerifyMac) (ser ++ toLEBytes 8 tag, adP?, idS, idR, macKey) ≤
          qb.qMacSlope * ((ser ++ toLEBytes 8 tag).length + optBytesLen adP?) + qb.qMacBase := by
        have h0 := qb.ok_mac (ser ++ toLEBytes 8 tag) adP? idS idR macKey
        have : Computational.Proofs.WordRAM.Session.OuterDFPrngOps.optBytesLen adP? = optBytesLen adP? := by cases adP? <;> rfl
        rwa [this] at h0
      have had : (Option.elim adP? 0 fun a => Option.elim adPub? 0 fun b => Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (a, b)) ≤
          1377 * 65 + 1377 * (optBytesLen adP? / w) := by
        cases adP? with | none => exact Nat.zero_le _ | some a => cases adPub? with | none => exact Nat.zero_le _ | some b => exact hp.bytesEq a b hw0
      exact ckaFsRecv_joint_arith hw0 hwlen8 (hsum.trans (Nat.add_le_add_right hser 8)) hmac (hp.bytesEq pqP pqPub hw0) had (qb.ok_aesDec encKey iv ct))).conseq
    (fun _ h => h.1) (fun _ _ hp0 hy rs' i' pub m hEq => let ⟨h1, h2, h3, h4⟩ := hy rs' i' pub m hEq; ⟨h1, h2, h3, h4.trans (Nat.add_le_add_right hp0.1.2.2.1 8)⟩)
    (ckaFsRecv_budget_le ℓ wLen qb.qHmac1 qb.qDerive qb.qPtEnc bJoint BfsRecv hbFsRecv)

end IrredSendRecv

set_option maxRecDepth 1024 in
private theorem ckaOpCerts_fits_of_prim (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (idOf : Party → IdentityKey) (B0 B rawCap pqB addrB wLen : ℕ)
    (pa : PrimAnsOk C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 A rawCap rawCap)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 Wd)
    (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B)
    (hHeadSend : FitsBytesHead w ℓ (max (rawCap + pqB + addrB) rawCap)) (hHeadRecv : FitsBytesHead w ℓ (2 * wLen + 80))
    {BinitA BckaSend BckaRecv BprngUp BfsSend BfsRecv BeqT BlamI : ℕ}
    (hbInitA : qb.qPtBase + qb.qPtDh ≤ BinitA) (hbSend : max (qb.qPtBase + 2 * qb.qPtDh) (2 * qb.qPtBase + qb.qPtDh) ≤ BckaSend)
    (hbRecv : max qb.qPtBase qb.qPtDh ≤ BckaRecv) (hbPrngUp : qb.qExtractPrf + qb.qRootExpand ≤ BprngUp)
    (hbFsSend : (2 * qb.qHmac1 + 16000) + (qb.qDerive + qb.qAesEnc + max 155000 qb.qPtEnc + 20000 +
      (qb.qSigEncSlope * (rawCap + pqB + addrB) + qb.qSigEncBase) + 1377 * (5 * (rawCap / 32) + 4 * (rawCap / 256)) + 239000) ≤ BfsSend)
    (hbFsRecv : 318000 + 1377 * (2 * (ℓ / 32)) + 1377 * (10 * (wLen / 32)) +
      25001 * (2 * qb.qHmac1 + 16000) + qb.qDerive + max 155000 qb.qPtEnc +
      (1377 * ((wLen + 8) / w) + (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (wLen + 8) + qb.qMacBase + qb.qAesDecBase + 200000) ≤ BfsRecv)
    (hbEqT : qb.qPtEq ≤ BeqT) (hbLamI : qb.qPtLam ≤ BlamI) :
    CkaOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (A := A) (Wd := Wd)
      idOf B0 B ckaSsInitPost ckaRsInitPost (ckaFsSendPreW w pqB addrB) (ckaFsSendPostW rawCap) (ckaFsRecvPreW w B0 wLen) (ckaFsRecvPostW B0 B wLen)
      BinitA 0 BckaSend BckaRecv 0 BprngUp 0 0 BfsSend BfsRecv BeqT BlamI :=
  { ckaInitA := (ckaInitAExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) hw64 hPt768 qb (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) hbInitA
    ckaInitB := ckaInitBExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
    ckaSend := (ckaSendExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) hw64 hPt768 qb (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) hbSend
    ckaReceive := (ckaRecvExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) hw64 hPt768 qb (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) hbRecv
    prngInit := prngInitExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
    prngUp := (prngUpExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) hw64 qb (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) hbPrngUp
    fsInitSender := fsInitSendExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) hw64 (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
    fsInitReceiver := fsInitRecvExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) hw64 (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
    fsSend := ckaFsSend_fits_of_prim hw64 hw192 idOf B0 rawCap pqB addrB BfsSend pa qb hHeadSend hbFsSend
    fsReceive := ckaFsRecv_fits_of_prim hw64 hw192 hℓ idOf B0 B wLen BfsRecv qb hB0 hB hHeadRecv hbFsRecv
    eqT := (eqPtExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) qb (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) hbEqT
    lamI := (lamIExpr_ok (I := ckaTargetIface ℓ Pt) (hw0 := hw0) hw64 hPt768 qb (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) hbLamI }

end OpCertsPrim

section CkaOpCertsConcrete
local instance {Pt : Type} [Zero Pt] : Inhabited Pt := ⟨0⟩

set_option maxRecDepth 1024 in
private theorem ckaOpCerts_fits {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)) (ckaCertAns C K Dh encPt encT decT lam))
    (idOf : Party → IdentityKey) (B0 B pqB addrB wLen : ℕ)
    (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B)
    (hHeadSend : FitsBytesHead w ℓ (max (sessOpByteCap ℓ + pqB + addrB) (sessOpByteCap ℓ))) (hHeadRecv : FitsBytesHead w ℓ (2 * wLen + 80)) :
    CkaOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0)
      (A := ckaCertAns C K Dh encPt encT decT lam) (Wd := (sessDynKit hw64 hw192 RAMMacros.none hfin (ckaQC C K Dh encPt encT decT lam w hw0)).W)
      idOf B0 B ckaSsInitPost ckaRsInitPost (ckaFsSendPreW w pqB addrB) (ckaFsSendPostW (sessOpByteCap ℓ))
      (ckaFsRecvPreW w B0 wLen) (ckaFsRecvPostW B0 B wLen)
      6360000 0 9500000 3200000 0 6350000 0 0 (ckaBfsSendOpCap ℓ pqB addrB) (ckaBfsRecvOpCap ℓ w wLen) 3250000 3100000 := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by norm_num)
  have hbc : sessOpByteCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  refine ckaOpCerts_fits_of_prim hw64 hw192 hℓ hPt768 idOf B0 B (sessOpByteCap ℓ) pqB addrB wLen
    (primAnsOk_cka_opCap (ℓ := ℓ) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0)
    (primQueryBnd_cka_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hw64 hw192 hfin hPt768)
    hB0 hB hHeadSend hHeadRecv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [ckaBfsSendOpCap, ckaBfsRecvOpCap, primQueryBnd_cka_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; (try rw [hbc]); omega)

end CkaOpCertsConcrete
end CkaOpCertsFits

/-! ## §3. Unique `RedCKA` Hook & Sampler Certificates (`startRecv` / `hooksCKAUC` / `privOutC`) -/

section UniqueHooksAndFinish

open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_bind_ok liftReC_caseOpt
  liftReC_ite liftReC_ret_eq liftReC_sample_bool_unit liftReC_sample_bv256_unit liftReE_and
  liftReE_bool liftReE_callPureMacroAux liftReE_caseOpt liftReE_eqN liftReE_fst liftReE_ite
  liftReE_letE liftReE_lt liftReE_nat liftReE_nil liftReE_none liftReE_not liftReE_pair liftReE_snd
  liftReE_some liftReE_tconst liftReE_tget liftReE_tset liftReE_unit liftReE_var)

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
    (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}

local notation "CSOK" => SessOK w (aEnc ℓ Pt) A Wd
local notation "EnvC" Γ:max => Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)
local notation:max "OO_c" idOf:max B0:max => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0
local notation:max "MB_c" idOf:max B0:max => ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
local notation:max "cE_u" idOf:max B0:max e:max => liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e)
local notation:max "cC_u" idOf:max B0:max c:max => liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) c)

private theorem liftReC_ckaSamp_bit {idOf : Party → IdentityKey} {B0 : ℕ}
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} {P : EnvC Γ → Prop} {Bs : ℕ} (hBs : Wd.s UniformSamplerTag.bool () ≤ Bs) :
    CSOK P (cC_u idOf B0 (Comp.sample (O := OO_c idOf B0) (I := ckaSrcIface ℓ Pt) (Γ := Γ) .bit .unit)) (fun _ _ => True) Bs := by
  dsimp only [compilePureAuxComp, callMacroAux, ckaPureAuxBundle, ckaSampMacro, Comp.renameM, Expr.renameM]
  exact (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Bc := 0) (Bk := Bs)
    (by rw [liftReC_ret_eq]; exact (liftReE_unit P).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (liftReC_sample_bool_unit (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (fun _ _ => hBs))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add Bs).le

private theorem cka_sok_le {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {cm : Comp _ _ Γ t} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : CSOK P cm Q B) (hB : B ≤ B') : CSOK P cm Q B' := h.conseq (fun _ h => h) (fun _ _ _ h => h) hB

private def ckaOpB (BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BeqT BlamI : ℕ) : CKAOp → ℕ
  | .ckaInitA => BinitA | .ckaInitB => BinitB | .ckaSend => BckaSend | .ckaReceive => BckaRecv
  | .prngInit => BprngInit | .prngUp => BprngUp | .eqT => BeqT | .lamI => BlamI | _ => 0
private def ckaOpP : CKAOp → Prop | .ckaInitA | .ckaInitB | .ckaSend | .ckaReceive | .prngInit | .prngUp | .eqT | .lamI => True | _ => False
private def ckaSrOpP : CKAOp → Prop | .eqT | .ckaReceive | .prngUp => True | _ => False
private def ckaQryB (BqCh BqS BqSB BqR BqCr : ℕ) : CryptoGames.CKA.CKATag → ℕ
  | .chall => BqCh | .send => BqS | .sendBad => BqSB | .receive => BqR | .corr => BqCr
private def ckaSmpB (BsBv256 : ℕ) : CKASamp → ℕ | .k | .ccoins | .kr | .kc => BsBv256 | _ => 0
private def ckaSmpP : CKASamp → Prop | .k | .ccoins | .kr | .kc => True | _ => False

private theorem ckaSrOpCert {idOf : Party → IdentityKey} {B0 : ℕ} {RsInitPost} {BeqT BckaRecv BprngUp BfsInitR : ℕ}
    (hOps : StartRecvOpCerts (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 RsInitPost BeqT BckaRecv BprngUp BfsInitR) :
    ∀ o, ckaSrOpP o → CSOK (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).opMacro o))
      (fun _ _ => True) (ckaOpB 0 0 0 BckaRecv 0 BprngUp BeqT 0 o) := fun o ho => by
  cases o with | eqT => exact hOps.eqT | ckaReceive => exact hOps.ckaReceive | prngUp => exact hOps.prngUp | _ => exact False.elim ho

private theorem ckaAllOpCert {idOf : Party → IdentityKey} {B0 B : ℕ} {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI : ℕ}
    (hOps : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI) :
    ∀ o, ckaOpP o → CSOK (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).opMacro o))
      (fun _ _ => True) (ckaOpB BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BeqT BlamI o) := fun o ho => by
  cases o with
  | ckaInitA => exact hOps.ckaInitA | ckaInitB => exact hOps.ckaInitB | ckaSend => exact hOps.ckaSend
  | ckaReceive => exact hOps.ckaReceive | prngInit => exact hOps.prngInit | prngUp => exact hOps.prngUp
  | eqT => exact hOps.eqT | lamI => exact hOps.lamI | _ => exact False.elim ho

private theorem ckaSmpCert {idOf : Party → IdentityKey} {B0 : ℕ} (hw64 : 64 ≤ w) {BsBv256 : ℕ}
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256) :
    ∀ s, ckaSmpP s → CSOK (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).sampMacro s))
      (fun _ _ => True) (ckaSmpB BsBv256 s) := fun s hs => by
  cases s with
  | k | ccoins | kr | kc =>
    exact (liftReC_sample_bv256_unit (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (fun _ _ => hBv) (fun x => bv256_valFitsW hw64 x)).conseq
      (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
  | _ => exact False.elim hs

private theorem ckaStartRecvCore_sessOK (idOf : Party → IdentityKey) (B0 : ℕ) {hsT : Ty (ckaSrcSig ℓ Pt)}
    {RsInitPost} {BeqT BckaRecv BprngUp BfsInitR : ℕ}
    (hOps : StartRecvOpCerts (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 RsInitPost BeqT BckaRecv BprngUp BfsInitR)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr (OO_c idOf B0) Γ hsT) (tE : Expr (OO_c idOf B0) Γ .nat) (γvE : Expr (OO_c idOf B0) Γ (.opt (.base .γ)))
    (σE : Expr (OO_c idOf B0) Γ (.base .sig)) (tnE : Expr (OO_c idOf B0) Γ (.base .t))
    {P : EnvC Γ → Prop} (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : CSOK P (cE_u idOf B0 hE) (fun _ _ => True) 0) (ht : CSOK P (cE_u idOf B0 tE) (fun _ _ => True) 0)
    (hγ : CSOK P (cE_u idOf B0 γvE) (fun _ _ => True) 0) (hσ : CSOK P (cE_u idOf B0 σE) (fun _ _ => True) 0)
    (htn : CSOK P (cE_u idOf B0 tnE) (fun _ _ => True) 0)
    (eTbl : Expr (OO_c idOf B0) (.prod hsT (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t)))) :: Γ) (.tbl (.opt (.prod (.base .t) (.base .i)))))
    (eCond : Expr (OO_c idOf B0) (.prod hsT (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t)))) :: Γ) .bool)
    (eKEpoch : Expr (OO_c idOf B0) ((.base .i) :: .prod hsT (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t)))) :: Γ) (.base .k))
    (hTbl : CSOK (fun ρ => P (envTl ρ) ∧ True) (cE_u idOf B0 eTbl) (fun _ _ => True) 0)
    (hCond : CSOK (fun ρ => (P (envTl ρ) ∧ True) ∧ True) (cE_u idOf B0 eCond) (fun _ _ => True) 0)
    (hKEpoch : CSOK (fun ρ => (P (envTl (envTl ρ)) ∧ True) ∧ True) (cE_u idOf B0 eKEpoch) (fun _ _ => True) BprngUp) :
    let argsSR : Ty (ckaSrcSig ℓ Pt) := .prod hsT (.prod .nat (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .t))))
    let eBody : Expr (OO_c idOf B0) (argsSR :: Γ) (.opt (.opt (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .rs))))) :=
      .caseOpt (.caseOpt (.tget eTbl (.fst (.snd .v0))) .none
          (.ite (Expr.op (O := OO_c idOf B0) CKAOp.eqT (.pair (.fst .v0) (.snd (.snd (.snd (.snd .v1)))))) (.some (.snd .v0)) .none))
        (.ite eCond (.caseOpt (.fst (.snd (.snd .v0))) .none
            (let eKOut : Expr (OO_c idOf B0) ((.base .γ) :: argsSR :: Γ) (.prod (.base .γ) (.base .i)) :=
               Expr.op (O := OO_c idOf B0) CKAOp.ckaReceive (.pair .v0 (.snd (.snd (.snd (.snd .v1)))))
             let ePOut : Expr (OO_c idOf B0) ((.base .γ) :: argsSR :: Γ) (.prod (.base .sig) (.base .k)) :=
               Expr.op (O := OO_c idOf B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v1)))) (.snd eKOut))
             .some (.some (.pair (.some (.fst eKOut)) (.pair (.fst ePOut) (Expr.op (O := OO_c idOf B0) CKAOp.fsInitReceiver (.snd ePOut)))))))
          (.some .none))
        (let ePOut : Expr (OO_c idOf B0) ((.base .i) :: argsSR :: Γ) (.prod (.base .sig) (.base .k)) :=
           Expr.op (O := OO_c idOf B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v1)))) .v0)
         let eγ' : Expr (OO_c idOf B0) ((.base .i) :: argsSR :: Γ) (.opt (.base .γ)) :=
           .caseOpt (.fst (.snd (.snd .v1))) .none (.some (.fst (Expr.op (O := OO_c idOf B0) CKAOp.ckaReceive (.pair .v0 (.snd (.snd (.snd (.snd .v2))))))))
         .some (.some (.pair eγ' (.pair (.fst ePOut) (Expr.op (O := OO_c idOf B0) CKAOp.fsInitReceiver eKEpoch)))))
    CSOK P (cE_u idOf B0 (.letE (.pair hE (.pair tE (.pair γvE (.pair σE tnE)))) eBody))
      (fun _ y => startRecvAnsPost RsInitPost y) (BeqT + (3 * BckaRecv + 2 * BprngUp + BfsInitR)) := by
  intro argsSR eBody; have hSr := ckaSrOpCert hOps
  have hArgs := (liftReE_pair hh (liftReE_pair ht (liftReE_pair hγ (liftReE_pair hσ htn)))).conseq (B' := 0) (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  dsimp only [eBody, Expr.v0, Expr.v1, Expr.v2, compilePureAuxExpr]
  refine (liftReE_letE hArgs ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  refine liftReE_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Be := BeqT) (Bbody := 3 * BckaRecv + 2 * BprngUp + BfsInitR) ?_ (fun _ _ _ _ => trivial) ?_ ?_
  · refine (liftReE_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Q := fun _ _ => True) (Be := 0) (Bbody := BeqT)
      ((liftReE_tget hTbl (liftReE_fst (liftReE_snd (liftReE_var (I := ckaTargetIface ℓ Pt) _ _)))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (fun _ _ _ _ => trivial) ((liftReE_none _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_le _)) ?_).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add BeqT).le
    exact (cpaExpr_ok_aux (I := ckaTargetIface ℓ Pt) (MB_c idOf B0) (· = (idOf .A, idOf .B)) _ _ hSr
      (.ite (Expr.op (O := OO_c idOf B0) CKAOp.eqT (.pair (.fst (.var .zero)) (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))) (.some (.snd (.var .zero))) .none)
      _ (fun ρ h => env_get_auxVar_tl ρ ▸ env_get_auxVar_tl (envTl ρ) ▸ haux _ h.1.1) (by simp [cpaExprSafe, ckaSrOpP])).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [cpaExprBud, ckaOpB]; omega)
  · refine (liftReE_ite (Q := fun _ y => startRecvAnsPost RsInitPost y) (Bc := 0) (Bbody := 3 * BckaRecv + 2 * BprngUp + BfsInitR) hCond ?_
      ((liftReE_some (liftReE_none _)).conseq (fun _ h => h) (fun _ _ _ ⟨_, hx, hy⟩ => by rw [hy, hx]; trivial) (Nat.zero_le _))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
    refine (liftReE_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True) (Q := fun _ y => startRecvAnsPost RsInitPost y)
      (Be := 0) (Bbody := 3 * BckaRecv + 2 * BprngUp + BfsInitR)
      ((liftReE_fst (liftReE_snd (liftReE_snd (liftReE_var _ _)))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (fun _ _ _ _ => trivial) ((liftReE_none _).conseq (fun _ h => h) (fun _ _ _ hy => by rw [hy]; trivial) (Nat.zero_le _)) ?_).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
    have hAuxK : ∀ ρ : EnvC ((.base .γ) :: argsSR :: Γ), ((P (envTl (envTl ρ)) ∧ True) ∧ True) ∧ True →
        ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) ((.base .γ) :: argsSR :: Γ)) = (idOf .A, idOf .B) :=
      fun ρ h => env_get_auxVar_tl ρ ▸ env_get_auxVar_tl (envTl ρ) ▸ haux _ h.1.1.1
    let eKOut : Expr (OO_c idOf B0) ((.base .γ) :: argsSR :: Γ) (.prod (.base .γ) (.base .i)) := Expr.op (O := OO_c idOf B0) CKAOp.ckaReceive (.pair (.var .zero) (.snd (.snd (.snd (.snd (.var (.succ .zero)))))))
    let ePOut : Expr (OO_c idOf B0) ((.base .γ) :: argsSR :: Γ) (.prod (.base .sig) (.base .k)) := Expr.op (O := OO_c idOf B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd (.var (.succ .zero)))))) (.snd eKOut))
    have hRs := liftReE_ckaOp .fsInitReceiver hOps.fsInitReceiver (Γ := (.base .γ) :: argsSR :: Γ) (a := .snd ePOut)
      (cpaExpr_ok_aux (I := ckaTargetIface ℓ Pt) (MB_c idOf B0) (· = (idOf .A, idOf .B)) _ _ hSr (.snd ePOut) _ hAuxK ⟨trivial, trivial, trivial, trivial, trivial⟩) hAuxK
    exact (liftReE_some (liftReE_some (liftReE_pair (cpaExpr_ok_aux (I := ckaTargetIface ℓ Pt) (MB_c idOf B0) (· = (idOf .A, idOf .B)) _ _ hSr (.some (.fst eKOut)) _ hAuxK ⟨trivial, trivial, trivial⟩)
      (liftReE_pair (cpaExpr_ok_aux (I := ckaTargetIface ℓ Pt) (MB_c idOf B0) (· = (idOf .A, idOf .B)) _ _ hSr (.fst ePOut) _ hAuxK ⟨trivial, trivial, trivial, trivial, trivial⟩) hRs)))).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, ⟨⟨_, _, _⟩, h1, hEq1⟩, hEq2⟩ => by rw [hEq2, hEq1]; exact h1.2.2) (by dsimp only [eKOut, ePOut, cpaExprBud, ckaOpB]; omega)
  · have hAuxI : ∀ ρ : EnvC ((.base .i) :: argsSR :: Γ), (P (envTl (envTl ρ)) ∧ True) ∧ True →
        ρ.get (auxVar (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) ((.base .i) :: argsSR :: Γ)) = (idOf .A, idOf .B) :=
      fun ρ h => env_get_auxVar_tl ρ ▸ env_get_auxVar_tl (envTl ρ) ▸ haux _ h.1.1
    let ePOut : Expr (OO_c idOf B0) ((.base .i) :: argsSR :: Γ) (.prod (.base .sig) (.base .k)) := Expr.op (O := OO_c idOf B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd (.var (.succ .zero)))))) (.var .zero))
    let eγ' : Expr (OO_c idOf B0) ((.base .i) :: argsSR :: Γ) (.opt (.base .γ)) :=
      .caseOpt (.fst (.snd (.snd (.var (.succ .zero))))) .none (.some (.fst (Expr.op (O := OO_c idOf B0) CKAOp.ckaReceive (.pair (.var .zero) (.snd (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))))))
    exact (liftReE_some (liftReE_some (liftReE_pair (cpaExpr_ok_aux (I := ckaTargetIface ℓ Pt) (MB_c idOf B0) (· = (idOf .A, idOf .B)) _ _ hSr eγ' _ hAuxI ⟨trivial, trivial, trivial, trivial, trivial⟩)
      (liftReE_pair (cpaExpr_ok_aux (I := ckaTargetIface ℓ Pt) (MB_c idOf B0) (· = (idOf .A, idOf .B)) _ _ hSr (.fst ePOut) _ hAuxI ⟨trivial, trivial, trivial⟩)
        (liftReE_ckaOp .fsInitReceiver hOps.fsInitReceiver (Γ := (.base .i) :: argsSR :: Γ) (a := eKEpoch) hKEpoch hAuxI))))).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, ⟨⟨_, _, _⟩, h1, hEq1⟩, hEq2⟩ => by rw [hEq2, hEq1]; exact h1.2.2) (by dsimp only [eγ', ePOut, cpaExprBud, ckaOpB]; omega)

private theorem ckaStartRecvBucketAnsE_sessOK (idOf : Party → IdentityKey) (B0 Δcka : ℕ) (tL : Option ℕ)
    (hΔ : Fits w (2 + Δcka)) (htL : ∀ l, tL = some l → Fits w (l + (2 + Δcka)))
    {RsInitPost} {BeqT BckaRecv BprngUp BfsInitR : ℕ}
    (hOps : StartRecvOpCerts (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 RsInitPost BeqT BckaRecv BprngUp BfsInitR)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (OO_c idOf B0) Γ ckaHsTy) (tE : Expr (OO_c idOf B0) Γ .nat)
    (γvE : Expr (OO_c idOf B0) Γ (.opt (.base .γ))) (σE : Expr (OO_c idOf B0) Γ (.base .sig)) (tnE : Expr (OO_c idOf B0) Γ (.base .t))
    {P : EnvC Γ → Prop} (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : CSOK P (cE_u idOf B0 hE) (fun _ _ => True) 0) (ht : CSOK P (cE_u idOf B0 tE) (fun _ _ => True) 0)
    (hγ : CSOK P (cE_u idOf B0 γvE) (fun _ _ => True) 0) (hσ : CSOK P (cE_u idOf B0 σE) (fun _ _ => True) 0) (htn : CSOK P (cE_u idOf B0 tnE) (fun _ _ => True) 0) :
    CSOK P (cE_u idOf B0 (ckaStartRecvBucketAnsE Δcka tL hE tE γvE σE tnE))
      (fun _ y => startRecvAnsPost RsInitPost y) (BeqT + (3 * BckaRecv + 2 * BprngUp + BfsInitR)) := by
  dsimp only [ckaStartRecvBucketAnsE]
  refine ckaStartRecvCore_sessOK idOf B0 hOps hE tE γvE σE tnE haux hh ht hγ hσ htn
    (.fst .v0) (validGuessE (2 + Δcka) (optNatLit tL) (.fst (.snd .v0)))
    (.snd (Expr.op (O := OO_c idOf B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v1)))) .v0)))
    ((liftReE_fst (liftReE_var _ _)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (validGuessE_optNatLit_sessOK (Pt := Pt) (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := ckaSrcIface ℓ Pt)
      (sMac := (MB_c idOf B0).sampMacro) (qMac := (MB_c idOf B0).queryMacro) (2 + Δcka) tL hΔ htL (t := .fst (.snd .v0))
      ((liftReE_fst (liftReE_snd (liftReE_var (I := ckaTargetIface ℓ Pt) _ _))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
    (by
      apply cka_sok_le
      · cpa_aux_expr (· = (idOf .A, idOf .B)) _ _ (ckaSrOpCert hOps)
        · intro ρ h; exact env_get_auxVar_tl ρ ▸ env_get_auxVar_tl (envTl ρ) ▸ haux _ h.1.1
        · simp [cpaExprSafe, ckaSrOpP, Expr.v0, Expr.v1]
      · dsimp only [cpaExprBud, ckaOpB, Expr.v0, Expr.v1]; omega)

private theorem ckaStartRecvAnsE_sessOK (idOf : Party → IdentityKey) (B0 : ℕ) (mo : Mode) (htStar : Fits w mo.tStar)
    {RsInitPost} {BeqT BckaRecv BprngUp BfsInitR : ℕ}
    (hOps : StartRecvOpCerts (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 RsInitPost BeqT BckaRecv BprngUp BfsInitR)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (OO_c idOf B0) Γ ckaHsTy) (tE : Expr (OO_c idOf B0) Γ .nat)
    (γvE : Expr (OO_c idOf B0) Γ (.opt (.base .γ))) (σE : Expr (OO_c idOf B0) Γ (.base .sig)) (tnE : Expr (OO_c idOf B0) Γ (.base .t))
    {P : EnvC Γ → Prop} (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : CSOK P (cE_u idOf B0 hE) (fun _ _ => True) 0) (ht : CSOK P (cE_u idOf B0 tE) (fun _ _ => True) 0)
    (hγ : CSOK P (cE_u idOf B0 γvE) (fun _ _ => True) 0) (hσ : CSOK P (cE_u idOf B0 σE) (fun _ _ => True) 0) (htn : CSOK P (cE_u idOf B0 tnE) (fun _ _ => True) 0) :
    CSOK P (cE_u idOf B0 (ckaStartRecvAnsE mo hE tE γvE σE tnE))
      (fun _ y => startRecvAnsPost RsInitPost y) (BeqT + (3 * BckaRecv + 2 * BprngUp + BfsInitR)) := by
  dsimp only [ckaStartRecvAnsE]
  refine ckaStartRecvCore_sessOK idOf B0 hOps hE tE γvE σE tnE haux hh ht hγ hσ htn
    (.fst .v0) (.and (.bool mo.auth) (.eqN (.fst (.snd .v0)) (.nat mo.tStar)))
    (.snd (Expr.op (O := OO_c idOf B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v1)))) .v0)))
    ((liftReE_fst (liftReE_var _ _)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (by
      apply cka_sok_le
      · cpa_aux_expr (· = (idOf .A, idOf .B)) _ _ (ckaSrOpCert hOps)
        · intro ρ h; exact env_get_auxVar_tl ρ ▸ haux _ h.1.1
        · simp [cpaExprSafe, Expr.v0, htStar]
      · dsimp only [cpaExprBud, ckaOpB, Expr.v0]; omega)
    (by
      apply cka_sok_le
      · cpa_aux_expr (· = (idOf .A, idOf .B)) _ _ (ckaSrOpCert hOps)
        · intro ρ h; exact env_get_auxVar_tl ρ ▸ env_get_auxVar_tl (envTl ρ) ▸ haux _ h.1.1
        · simp [cpaExprSafe, ckaSrOpP, Expr.v0, Expr.v1]
      · dsimp only [cpaExprBud, ckaOpB, Expr.v0, Expr.v1]; omega)

private theorem ckaStartRecvUAnsE_sessOK (idOf : Party → IdentityKey) (B0 : ℕ) (mo : Mode) (htStar : Fits w mo.tStar)
    {RsInitPost} {BeqT BckaRecv BprngUp BfsInitR : ℕ}
    (hOps : StartRecvOpCerts (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 RsInitPost BeqT BckaRecv BprngUp BfsInitR)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (OO_c idOf B0) Γ ckaUHsTy) (tE : Expr (OO_c idOf B0) Γ .nat)
    (γvE : Expr (OO_c idOf B0) Γ (.opt (.base .γ))) (σE : Expr (OO_c idOf B0) Γ (.base .sig)) (tnE : Expr (OO_c idOf B0) Γ (.base .t))
    {P : EnvC Γ → Prop} (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : CSOK P (cE_u idOf B0 hE) (fun _ _ => True) 0) (ht : CSOK P (cE_u idOf B0 tE) (fun _ _ => True) 0)
    (hγ : CSOK P (cE_u idOf B0 γvE) (fun _ _ => True) 0) (hσ : CSOK P (cE_u idOf B0 σE) (fun _ _ => True) 0) (htn : CSOK P (cE_u idOf B0 tnE) (fun _ _ => True) 0) :
    CSOK P (cE_u idOf B0 (ckaStartRecvUAnsE mo hE tE γvE σE tnE))
      (fun _ y => startRecvAnsPost RsInitPost y) (BeqT + (3 * BckaRecv + 2 * BprngUp + BfsInitR)) := by
  dsimp only [ckaStartRecvUAnsE]
  refine ckaStartRecvCore_sessOK idOf B0 hOps hE tE γvE σE tnE haux hh ht hγ hσ htn
    (.fst (.fst .v0)) (.and (.bool mo.auth) (.eqN (.fst (.snd .v0)) (.nat mo.tStar)))
    (.ite (.eqN (.fst (.snd .v1)) (.nat mo.tStar))
      (.caseOpt (.snd (.fst .v1)) (.snd (Expr.op (O := OO_c idOf B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v1)))) .v0))) .v0)
      (.snd (Expr.op (O := OO_c idOf B0) CKAOp.prngUp (.pair (.fst (.snd (.snd (.snd .v1)))) .v0))))
    ((liftReE_fst (liftReE_fst (liftReE_var _ _))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    (by
      apply cka_sok_le
      · cpa_aux_expr (· = (idOf .A, idOf .B)) _ _ (ckaSrOpCert hOps)
        · intro ρ h; exact env_get_auxVar_tl ρ ▸ haux _ h.1.1
        · simp [cpaExprSafe, Expr.v0, htStar]
      · dsimp only [cpaExprBud, ckaOpB, Expr.v0]; omega)
    (by
      apply cka_sok_le
      · cpa_aux_expr (· = (idOf .A, idOf .B)) _ _ (ckaSrOpCert hOps)
        · intro ρ h; exact env_get_auxVar_tl ρ ▸ env_get_auxVar_tl (envTl ρ) ▸ haux _ h.1.1
        · simp [cpaExprSafe, ckaSrOpP, Expr.v0, Expr.v1, htStar]
      · dsimp only [cpaExprBud, ckaOpB, Expr.v0, Expr.v1]; omega)

local macro "cka_aux_expr_ok " idOf:ident hOp:ident hAux:ident : tactic => `(tactic|
  (cpa_aux_expr (· = ($idOf .A, $idOf .B)) _ _ $hOp
   · exact $hAux
   · dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, cpaExprSafe, ckaOpP]; repeat constructor))

set_option maxHeartbeats 400000 in
private theorem ckaStartSendUC_sessOK (idOf : Party → IdentityKey) (B0 B Δcka : ℕ) (mo : Mode)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hTH : Fits w (mo.tH + Δcka)) (hTH0 : Fits w mo.tH) (htStar : Fits w mo.tStar)
    {SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost}
    {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI BsBv256 BqCh BqS BqSB BqCr : ℕ}
    (hOps : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B SsInitPost RsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    (hWCh : ∀ x, Wd.q (.inr (.inr .chall)) x ≤ BqCh) (hWS : ∀ x, Wd.q (.inr (.inr .send)) x ≤ BqS)
    (hWSB : ∀ x, Wd.q (.inr (.inr .sendBad)) x ≤ BqSB) (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))}
    (hE : Expr (OO_c idOf B0) Γ ckaUHsTy) (ctxE : Expr (OO_c idOf B0) Γ (cGsTy ckaVpTy)) (pE : Expr (OO_c idOf B0) Γ .bool)
    (tE : Expr (OO_c idOf B0) Γ .nat) (γvE : Expr (OO_c idOf B0) Γ (.opt (.base .γ))) (σE : Expr (OO_c idOf B0) Γ (.base .sig))
    (rE : Expr (OO_c idOf B0) Γ (.opt (.base .ccoins)))
    {P : EnvC Γ → Prop} (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B))
    (hh : CSOK P (cE_u idOf B0 hE) (fun _ _ => True) 0) (hp : CSOK P (cE_u idOf B0 pE) (fun _ _ => True) 0)
    (ht : CSOK P (cE_u idOf B0 tE) (fun _ _ => True) 0) (hγ : CSOK P (cE_u idOf B0 γvE) (fun _ _ => True) 0)
    (hσ : CSOK P (cE_u idOf B0 σE) (fun _ _ => True) 0) (hr : CSOK P (cE_u idOf B0 rE) (fun _ _ => True) 0) :
    CSOK P (cC_u idOf B0 (ckaStartSendUC Δcka mo hE ctxE pE tE γvE σE rE)) (fun _ y => startSendAnsPost SsInitPost y.1)
      (max (max (max BqCh BqS) BqSB + (BsBv256 + BprngUp + BqCr + BprngUp + BfsInitS))
        (BsBv256 + (BsBv256 + (BckaSend + BprngUp) + (6 * BckaSend + BprngUp + BfsInitS)))) := by
  have hOp := ckaAllOpCert hOps; have hSmp := ckaSmpCert (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) hw64 hBv
  have hQry : ∀ g, g ≠ .receive → CSOK (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).queryMacro g))
      (fun _ _ => True) (ckaQryB BqCh BqS BqSB 0 BqCr g) := fun g hg => by
    cases g with
    | chall => exact (ckaQueryCert_gen (hw0 := hw0) hw64 hPt (A := A) (Wd := Wd) [] _ 512 0 le_rfl hWCh).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
    | send => exact (ckaQueryCert_gen (hw0 := hw0) hw64 hPt (A := A) (Wd := Wd) [] _ 512 0 le_rfl hWS).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
    | sendBad => exact (ckaQueryCert_gen (hw0 := hw0) hw64 hPt (A := A) (Wd := Wd) [] _ 512 0 le_rfl hWSB).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
    | receive => exact False.elim (hg rfl)
    | corr => exact (ckaQueryCert_gen (hw0 := hw0) hw64 hPt (A := A) (Wd := Wd) [] _ 512 0 le_rfl hWCr).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
  dsimp only [ckaStartSendUC]; apply cka_sok_le
  · cpa_bind_u
    · cpa_ret; exact (liftReE_pair hh (liftReE_pair hp (liftReE_pair ht (liftReE_pair hγ (liftReE_pair hσ hr))))).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
    · cpa_caseOpt_u
      · cpa_aux_expr (· = (idOf .A, idOf .B)) _ _ hOp
        · intro ρ h; simp only [get_auxVar_cons]; exact haux _ h.1
        · trivial
      · cpa_bind_u
        · cpa_aux_comp (· = (idOf .A, idOf .B)) _ _ _ _ _ _ hOp hQry hSmp
          · intro ρ h; simp only [get_auxVar_cons]; exact haux _ h.1
          · exact ⟨trivial, ⟨⟨trivial, hTH0⟩, ⟨(by intro h; cases h), trivial⟩, ⟨(by intro h; cases h), trivial⟩⟩, ⟨(by intro h; cases h), trivial, trivial⟩⟩
        · cpa_caseOpt_u
          · cpa_aux_expr (· = (idOf .A, idOf .B)) _ _ hOp
            · intro ρ h; simp only [get_auxVar_cons]; exact haux _ h.1.1
            · trivial
          · cpa_ret; apply SessOK.conseq (hP := fun _ h => h)
            · apply liftReE_pair (liftReE_none _)
              cpa_aux_expr (· = (idOf .A, idOf .B)) _ _ hOp
              · intro ρ h; simp only [get_auxVar_cons]; exact haux _ h.1.1
              · dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, cpaExprSafe, ckaOpP]; repeat constructor
            · exact fun _ _ _ hy => by rw [hy.1]; trivial
            · exact le_rfl
          · cpa_bind_u
            · cpa_aux_comp (· = (idOf .A, idOf .B)) _ _ _ _ _ _ hOp hQry hSmp
              · intro ρ h; simp only [get_auxVar_cons]; exact haux _ h.1.1
              · exact ⟨⟨trivial, htStar⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨⟨trivial, trivial, trivial⟩, trivial⟩⟩
            · cpa_ite_u
              · cpa_aux_expr (· = (idOf .A, idOf .B)) _ _ hOp
                · intro ρ h; simp only [get_auxVar_cons]; exact haux _ h.1.1.1
                · exact ⟨trivial, hTH⟩
              · cpa_bind_u
                · cpa_aux_comp (· = (idOf .A, idOf .B)) _ _ _ _ _ _ hOp hQry hSmp
                  · intro ρ h; simp only [get_auxVar_cons]; exact haux _ h.1.1.1
                  · exact ⟨(by intro h; cases h), trivial⟩
                · cpa_caseOpt_u
                  · cpa_aux_expr (· = (idOf .A, idOf .B)) _ _ hOp
                    · intro ρ h; simp only [get_auxVar_cons]; exact haux _ h.1.1.1.1
                    · trivial
                  · cpa_ret; apply SessOK.conseq (hP := fun _ h => h)
                    · apply liftReE_pair (liftReE_none _)
                      cpa_aux_expr (· = (idOf .A, idOf .B)) _ _ hOp
                      · intro ρ h; simp only [get_auxVar_cons]; exact haux _ h.1.1.1.1
                      · dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, cpaExprSafe, ckaOpP]; repeat constructor
                    · exact fun _ _ _ hy => by rw [hy.1]; trivial
                    · exact le_rfl
                  · cpa_ret; name_P Pcur
                    have hA6 : ∀ ρ, Pcur ρ → ρ.get (auxVar _ _ _) = (idOf .A, idOf .B) := fun ρ h => by simp only [get_auxVar_cons]; exact haux _ h.1.1.1.1
                    apply SessOK.conseq (hP := fun _ h => h)
                    · apply liftReE_pair
                      · apply liftReE_some; apply liftReE_pair; · cka_aux_expr_ok idOf hOp hA6
                        apply liftReE_pair; · cka_aux_expr_ok idOf hOp hA6
                        apply liftReE_pair; · cka_aux_expr_ok idOf hOp hA6
                        exact liftReE_ckaOp (P := Pcur) .fsInitSender hOps.fsInitSender (by cka_aux_expr_ok idOf hOp hA6) hA6
                      · cka_aux_expr_ok idOf hOp hA6
                    · exact fun _ _ _ hy => by rcases hy.1 with ⟨⟨_, _, _, ss⟩, h1, hEq⟩; rw [hEq]; exact h1.2.2.2
                    · exact le_rfl
              · cpa_ret; name_P Pcur
                have hA4 : ∀ ρ, Pcur ρ → ρ.get (auxVar _ _ _) = (idOf .A, idOf .B) := fun ρ h => by simp only [get_auxVar_cons]; exact haux _ h.1.1.1
                apply SessOK.conseq (hP := fun _ h => h)
                · apply liftReE_pair
                  · apply liftReE_some; apply liftReE_pair (liftReE_none _)
                    apply liftReE_pair; · cka_aux_expr_ok idOf hOp hA4
                    apply liftReE_pair; · cka_aux_expr_ok idOf hOp hA4
                    exact liftReE_ckaOp (P := Pcur) .fsInitSender hOps.fsInitSender (by cka_aux_expr_ok idOf hOp hA4) hA4
                  · cka_aux_expr_ok idOf hOp hA4
                · exact fun _ _ _ hy => by rcases hy.1 with ⟨⟨_, _, _, ss⟩, h1, hEq⟩; rw [hEq]; exact h1.2.2.2
                · exact le_rfl
      · cpa_bind_u
        · cpa_aux_comp (· = (idOf .A, idOf .B)) _ _ _ _ _ _ hOp hQry hSmp
          · intro ρ h; simp only [get_auxVar_cons]; exact haux _ h.1
          · exact ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
        · cpa_bind_u
          · cpa_aux_comp (· = (idOf .A, idOf .B)) _ _ _ _ _ _ hOp hQry hSmp
            · intro ρ h; simp only [get_auxVar_cons]; exact haux _ h.1.1
            · exact ⟨⟨trivial, htStar⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩⟩
          · cpa_ret; name_P Pcur
            have hA4s : ∀ ρ, Pcur ρ → ρ.get (auxVar _ _ _) = (idOf .A, idOf .B) := fun ρ h => by simp only [get_auxVar_cons]; exact haux _ h.1.1.1
            apply SessOK.conseq (hP := fun _ h => h)
            · apply liftReE_pair
              · apply liftReE_some; apply liftReE_pair; · cka_aux_expr_ok idOf hOp hA4s
                apply liftReE_pair; · cka_aux_expr_ok idOf hOp hA4s
                apply liftReE_pair; · cka_aux_expr_ok idOf hOp hA4s
                exact liftReE_ckaOp (P := Pcur) .fsInitSender hOps.fsInitSender (by cka_aux_expr_ok idOf hOp hA4s) hA4s
              · cka_aux_expr_ok idOf hOp hA4s
            · exact fun _ _ _ hy => by rcases hy.1 with ⟨⟨_, _, _, ss⟩, h1, hEq⟩; rw [hEq]; exact h1.2.2.2
            · exact le_rfl
  · dsimp only [cpaCompBud, cpaExprBud, ckaOpB, ckaQryB, ckaSmpB, leN, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]; omega

private theorem hooksCKAUC_commit_sessOK (idOf : Party → IdentityKey) (B0 B Δcka : ℕ) (mo : Mode)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hTH : Fits w (mo.tH + Δcka))
    {BqR BqCr : ℕ} (hWR : ∀ x, Wd.q (.inr (.inr .receive)) x ≤ BqR) (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (OO_c idOf B0) Γ ckaUHsTy) (ctxE : Expr (OO_c idOf B0) Γ (cGsTy ckaVpTy))
    (pE : Expr (OO_c idOf B0) Γ .bool) (oldE newE : Expr (OO_c idOf B0) Γ ckaVpTy) {P : EnvC Γ → Prop} {Qnew}
    (hh : CSOK P (cE_u idOf B0 hE) (fun _ _ => True) 0) (hp : CSOK P (cE_u idOf B0 pE) (fun _ _ => True) 0)
    (hold : CSOK P (cE_u idOf B0 oldE) (fun _ _ => True) 0) (hnew : CSOK P (cE_u idOf B0 newE) Qnew 0) :
    CSOK P (cC_u idOf B0 ((hooksCKAUC B Δcka mo).commit hE ctxE pE oldE newE))
      (fun ρ y => ∀ v, y.1 = some v → ∃ v0, Qnew ρ v0 ∧ vpSameShape v v0) (BqR + BqCr) := by
  have hQry : ∀ g, g = .receive ∨ g = .corr → CSOK (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).queryMacro g))
      (fun _ _ => True) (ckaQryB 0 0 0 BqR BqCr g) := by
    rintro g (rfl | rfl)
    · exact (ckaQueryCert_gen (hw0 := hw0) hw64 hPt (A := A) (Wd := Wd) [] _ 512 0 le_rfl hWR).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
    · exact (ckaQueryCert_gen (hw0 := hw0) hw64 hPt (A := A) (Wd := Wd) [] _ 512 0 le_rfl hWCr).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
  dsimp only [hooksCKAUC]; apply cka_sok_le
  · cpa_bind_a (fun ρ v => Qnew ρ v.2.2.2)
    · cpa_ret; exact (liftReE_pair hh (liftReE_pair hp (liftReE_pair hold hnew))).conseq (fun _ h => h) (fun _ _ _ h => h.2.2.2) le_rfl
    · cpa_ite_u
      · cpa_triv_expr (fun _ => 0) (fun _ => False) (fun _ h => False.elim h); exact ⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩
      · cpa_bind_u
        · cpa_triv_comp (fun _ => 0) (ckaQryB 0 0 0 BqR BqCr) (fun _ => 0) (fun _ => False) (fun g => g = .receive ∨ g = .corr) (fun _ => False) (fun _ h => False.elim h) hQry (fun _ h => False.elim h)
          exact ⟨Or.inl rfl, trivial⟩
        · cpa_caseOpt_u
          · exact (liftReE_var _ _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
          · cpa_ret; cpa_noOp
            · intro _ _ _; exact ⟨trivial, trivial⟩
            · intro ρ _ _; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; intro _ h; cases h
          · cpa_ite_u
            · cpa_triv_expr (fun _ => 0) (fun _ => False) (fun _ h => False.elim h); exact ⟨trivial, hTH⟩
            · cpa_bind_u
              · cpa_triv_comp (fun _ => 0) (ckaQryB 0 0 0 BqR BqCr) (fun _ => 0) (fun _ => False) (fun g => g = .receive ∨ g = .corr) (fun _ => False) (fun _ h => False.elim h) hQry (fun _ h => False.elim h)
                exact ⟨Or.inr rfl, trivial⟩
              · cpa_caseOpt_u
                · exact (liftReE_var _ _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
                · cpa_ret; cpa_noOp
                  · intro _ _ _; exact ⟨trivial, trivial⟩
                  · intro ρ _ _; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; intro _ h; cases h
                · cpa_ret; cpa_noOp
                  · intro _ _ _; simp [vpSetΓ, CryptoGames.SM.Engine.vpMk, CryptoGames.SM.Engine.vpId, vpRoot, vpVS, vpVR, CryptoGames.SM.Engine.vpTcur, vpTcurNat, Expr.v0, Expr.v4, compilePureAuxExpr, exprFitsW]
                  · intro ρ hP _ v hv; rcases ρ with _ | ⟨γ', _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, new0⟩, _⟩⟩⟩⟩⟩; cases Option.some.inj hv; exact ⟨new0, hP.1.1.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · cpa_ret; cpa_noOp
              · intro _ _ _; exact ⟨trivial, trivial⟩
              · intro ρ hP _ v hv; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, new0⟩, _⟩⟩⟩; cases Option.some.inj hv; exact ⟨new0, hP.1.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cpa_ret; cpa_noOp
        · intro _ _ _; exact ⟨trivial, trivial⟩
        · intro ρ hP _ v hv; rcases ρ with _ | ⟨⟨_, _, _, new0⟩, _⟩; cases Option.some.inj hv; exact ⟨new0, hP.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [cpaCompBud, cpaExprBud, ckaQryB, vpTcurNat, CryptoGames.SM.Engine.vpTcur, isSomeE, vpΓ, leN, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4]; omega

private theorem hooksCKAUC_reveal_sessOK (idOf : Party → IdentityKey) (B0 B Δcka : ℕ) (mo : Mode)
    (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {BqCr : ℕ} (hWCr : ∀ x, Wd.q (.inr (.inr .corr)) x ≤ BqCr)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (hE : Expr (OO_c idOf B0) Γ ckaUHsTy) (ctxE : Expr (OO_c idOf B0) Γ (cGsTy ckaVpTy))
    (pE : Expr (OO_c idOf B0) Γ .bool) (vpE : Expr (OO_c idOf B0) Γ ckaVpTy) {P : EnvC Γ → Prop} {Qvp}
    (hh : CSOK P (cE_u idOf B0 hE) (fun _ _ => True) 0) (hp : CSOK P (cE_u idOf B0 pE) (fun _ _ => True) 0) (hvp : CSOK P (cE_u idOf B0 vpE) Qvp 0) :
    CSOK P (cC_u idOf B0 ((hooksCKAUC B Δcka mo).reveal hE ctxE pE vpE))
      (fun ρ y => ∀ ps, y.1 = some ps → ∃ vp, Qvp ρ vp ∧ psSameShapeAsVp ps vp) BqCr := by
  have hQCr : ∀ g, g = .corr → CSOK (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 ((MB_c idOf B0).queryMacro g)) (fun _ _ => True) BqCr := by
    rintro _ rfl; exact (ckaQueryCert_gen (hw0 := hw0) hw64 hPt (A := A) (Wd := Wd) [] _ 512 0 le_rfl hWCr).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl
  dsimp only [hooksCKAUC]; apply cka_sok_le
  · cpa_bind_a (fun ρ v => Qvp ρ v.2.2)
    · cpa_ret; exact (liftReE_pair hh (liftReE_pair hp hvp)).conseq (fun _ h => h) (fun _ _ _ h => h.2.2) le_rfl
    · cpa_caseOpt_u
      · cpa_triv_expr (fun _ => 0) (fun _ => False) (fun _ h => False.elim h); trivial
      · cpa_bind_u
        · cpa_triv_comp (fun _ => 0) (fun _ => BqCr) (fun _ => 0) (fun _ => False) (· = .corr) (fun _ => False) (fun _ h => False.elim h) hQCr (fun _ h => False.elim h)
          exact ⟨rfl, trivial⟩
        · cpa_caseOpt_u
          · exact (liftReE_var _ _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
          · cpa_ret; cpa_noOp
            · intro _ _ _; exact ⟨trivial, trivial⟩
            · intro ρ _ _; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; intro _ h; cases h
          · cpa_ret; cpa_noOp
            · intro _ _ _; simp [realPartyE, CryptoGames.SM.Engine.vpMk, CryptoGames.SM.Engine.vpId, vpRoot, vpVS, vpVR, CryptoGames.SM.Engine.vpTcur, vpTcurNat, Expr.v0, Expr.v2, compilePureAuxExpr, exprFitsW]
            · intro ρ hP _ ps hps; rcases ρ with _ | ⟨γ, _ | ⟨_, _ | ⟨⟨_, _, vp0⟩, _⟩⟩⟩; cases Option.some.inj hps; exact ⟨vp0, hP.1.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cpa_ret; cpa_noOp
        · intro _ _ _; simp [realPartyE, CryptoGames.SM.Engine.vpMk, CryptoGames.SM.Engine.vpId, vpRoot, vpVS, vpVR, CryptoGames.SM.Engine.vpTcur, vpTcurNat, Expr.v0, Expr.v1, compilePureAuxExpr, exprFitsW]
        · intro ρ hP _ ps hps; rcases ρ with _ | ⟨γ, _ | ⟨⟨_, _, vp0⟩, _⟩⟩; cases Option.some.inj hps; exact ⟨vp0, hP.2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · dsimp only [cpaCompBud, cpaExprBud, vpΓ, Expr.v0, Expr.v1, Expr.v2]; omega

private theorem redCKAAuthBucketProg_finish_sessOK {B0 L B Δcka qep maxSkip : ℕ} (idOf : Party → IdentityKey) (tL : Option ℕ)
    (hw64 : 64 ≤ w) (hL : Fits w L) (hΔ : Fits w (2 + Δcka)) (htL : ∀ l, tL = some l → Fits w l ∧ Fits w (l + (2 + Δcka)))
    (P : EnvC [ckaBucketEsTy, .bool] → Prop) :
    let R : CostedReduction (OO_c idOf B0) (ckaSrcIface ℓ Pt) _ _ .unit .unit .bool .bool := redCKAAuthBucketProg L B Δcka qep maxSkip tL
    CSOK P (cC_u idOf B0 R.finish) (fun _ _ => True) 0 := by
  intro R; dsimp only [R, redCKAAuthBucketProg]; apply cka_sok_le
  · cpa_bind_u
    · cpa_ret; cpa_triv_expr (fun _ => 0) (fun _ => False) (fun _ h => False.elim h); exact ⟨trivial, trivial⟩
    · cpa_caseOpt_u
      · cpa_triv_expr (fun _ => 0) (fun _ => False) (fun _ h => False.elim h); trivial
      · cpa_ret; exact (liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
      · cpa_ret
        exact (liftReE_and (liftReE_and (liftReE_not (liftReE_snd (liftReE_snd (liftReE_fst (liftReE_var _ _)))))
          (liftReE_fst (liftReE_snd (liftReE_snd (liftReE_fst (liftReE_fst (liftReE_var _ _)))))))
          (cAuthOKE_sessOK (I := ckaTargetIface ℓ Pt) (A := A) (Wd := Wd) (Γ := [.nat, ckaBucketEsTy, ckaBucketEsTy, .bool]) (MB_c idOf B0) hw64 L (2 + Δcka) hL hΔ tL htL
            (.var .zero) (esG (.fst (.var (.succ .zero)))) (by trivial) (by trivial) _
            (fun _ _ _ => by simp only [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => by simp only [esG, compilePureAuxExpr, exprFitsW]))).conseq
          (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  · dsimp only [cpaExprBud, Expr.v0, Expr.v1]; omega

private theorem privOutC_finish_sessOK {B0 L Δ : ℕ} {hsT : Ty (ckaSrcSig ℓ Pt)} (idOf : Party → IdentityKey) (π : Policy)
    (hL : Fits w L) (hΔ : Fits w Δ) (htStar : Fits w π.tStar) (htL : ∀ l, π.tL = some l → Fits w l ∧ Fits w (l + Δ))
    {BsBit : ℕ} (hBit : Wd.s UniformSamplerTag.bool () ≤ BsBit) (P : EnvC [esTy ckaVpTy hsT, .bool] → Prop) :
    CSOK P (cC_u idOf B0 (privOutC L Δ π (fun {_} => Comp.sample (O := OO_c idOf B0) (I := ckaSrcIface ℓ Pt) CKASamp.bit .unit)
      (cGsB (esG (.var .zero))) (.var (.succ .zero)) (.var .zero))) (fun _ _ => True) BsBit := by
  let Mb := mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := B0) (I := ckaTargetIface ℓ Pt) (I₁ := ckaSrcIface ℓ Pt)
    (MB_c idOf B0).sampMacro (MB_c idOf B0).queryMacro
  exact (Fig8CkaEngineSOK.privOutC_sessOK (I := ckaTargetIface ℓ Pt) (I₁ := ckaSrcIface ℓ Pt)
    (sMac := (MB_c idOf B0).sampMacro) (qMac := (MB_c idOf B0).queryMacro) (vpT := ckaVpTy) (hsT := hsT)
    L Δ π (fun {_} => Comp.sample (O := OO_c idOf B0) (I := ckaSrcIface ℓ Pt) CKASamp.bit .unit)
    hL hΔ htStar (fun l hl => (htL l hl).2) (Γ := [esTy ckaVpTy hsT, .bool]) (P := P) (Bb := 0) (Bb' := 0) (Bes := 0) (Bdraw := BsBit)
    (liftReE_cpa_noOp Mb (cGsB (esG (.var .zero))) rfl (fun _ _ _ => by simp [cGsB, esG, compilePureAuxExpr, exprFitsW]) (fun _ _ _ => trivial))
    (liftReE_cpa_noOp Mb (.var (.succ .zero)) rfl (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => trivial))
    (liftReE_cpa_noOp Mb (.var .zero) rfl (fun _ _ _ => by simp [compilePureAuxExpr, exprFitsW]) (fun _ _ _ => trivial))
    (liftReC_ckaSamp_bit hBit)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

end UniqueHooksAndFinish

/-! ## §4. Closed Core `Fig8SimPkg`s for `#42` (`redCKAAuthBucketProg`), `#43` (`redCKAPrivProg`), `#44` (`redCKAPrivUProg`) -/

section CorePackages

open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_bind_ok liftReC_caseOpt
  liftReC_ite liftReC_ret_eq liftReC_sample_bool_unit liftReC_sample_bv256_unit liftReE_and
  liftReE_bool liftReE_callPureMacroAux liftReE_caseOpt liftReE_eqN liftReE_fst liftReE_ite
  liftReE_letE liftReE_lt liftReE_nat liftReE_nil liftReE_none liftReE_not liftReE_pair liftReE_snd
  liftReE_some liftReE_tconst liftReE_tget liftReE_tset liftReE_unit liftReE_var)

private def ckaStepBudget (ℓ n q : ℕ) : ℕ := 489 * n + 200000 * ℓ + 2 ^ 38 * (q + 2)
private theorem ckaStepBudget_le_fig8XS (ℓ n q : ℕ) : ckaStepBudget ℓ n q ≤ fig8XS ℓ n q := by dsimp only [ckaStepBudget, fig8XS]; norm_num; linarith
private theorem ckaInitPriv_le_fig8XI (ℓ q : ℕ) : 63620018 ≤ fig8XI ℓ q := by dsimp only [fig8XI]; norm_num; linarith
private theorem ckaInitAuth_le_fig8XI (ℓ q : ℕ) : 63620012 ≤ fig8XI ℓ q := (by norm_num : 63620012 ≤ 63620018).trans (ckaInitPriv_le_fig8XI ℓ q)
private theorem ckaFinPriv_le_fig8XF : 6 ≤ fig8XF := by dsimp only [fig8XF]; norm_num
private theorem ckaFinAuth_le_fig8XF : 0 ≤ fig8XF := Nat.zero_le _

section WithParams

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
local instance : Inhabited Pt := ⟨0⟩

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem ckaMono (hsT : Ty (Fig8CkaSig ℓ Pt)) :
    InvMono (ℓ := ℓ) (Pt := Pt) (γvT := .opt (.base .γ)) (svT := .base .sig) (ssvT := .base .ss) (rsvT := .base .rs) (hsT := hsT)
      (fun _ _ => True) (fun _ _ => True) (fun k ss => ss.2 ≤ k) (fun k rs => rs.2.1 ≤ k * (maxForwardJumps + 1)) (fun _ _ => True) where
  γ_mono _ _ h := h; sv_mono _ _ h := h; ssv_mono hk _ h := h.trans hk; rsv_mono hk _ h := h.trans (Nat.mul_le_mul_right _ hk); hs_mono _ _ h := h

private def ckaMsgOK (m : CM ℓ Pt) : Prop := m.1.2.1.length ≤ sessSendByteCap ℓ ∧ optBytesLen m.1.2.2.2 ≤ sessSendByteCap ℓ
private def ckaCtOK (ct : (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop := ct.2.1.1.length ≤ sessOpByteCap ℓ
private def ckaRrMsgOK (B0 wLen : ℕ) (im : ℕ × CM ℓ Pt) : Prop := im.1 ≤ B0 ∧ im.2.1.2.1.length + optBytesLen im.2.1.2.2.2 ≤ wLen + 8
private def ckaPsOK (q : ℕ) (ps : CPS ℓ Pt) : Prop :=
  ps.2.2.2.2.2.2 ≤ q ∧ (∀ j > ps.2.2.2.2.2.2, ps.2.2.2.1 j = none) ∧
  vrCostSum (fun rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote => rs.2.2.length) ps.2.2.2.2.2.2 ps.2.2.2.1 ≤ q * maxForwardJumps

private theorem initCKAEStateC_esInv_sessOK
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
        (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}
    (idOf : Party → IdentityKey) (B0 B qep' : ℕ) (hw64 : 64 ≤ w) (mo : Mode)
    {FsSendPre FsSendPost FsRecvPre FsRecvPost} {BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI BsBv256 : ℕ}
    (hOps : CkaOpCerts (A := A) (Wd := Wd) (hw0 := hw0) idOf B0 B ckaSsInitPost ckaRsInitPost FsSendPre FsSendPost FsRecvPre FsRecvPost
      BinitA BinitB BckaSend BckaRecv BprngInit BprngUp BfsInitS BfsInitR BfsSend BfsRecv BeqT BlamI)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ BsBv256)
    {Γ : List (Ty (ckaSrcSig ℓ Pt))} (bE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    {P : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (haux : ∀ ρ, P ρ → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) = (idOf .A, idOf .B)) {Bb : ℕ}
    (hb : SessOK w (aEnc ℓ Pt) A Wd P (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
      (compilePureAuxExpr (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) bE)) (fun _ _ => True) Bb) :
    let M := ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))
    SessOK w (aEnc ℓ Pt) A Wd P (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp M (initCKAEStateC mo bE)))
      (fun _ es => EsInv (ℓ := ℓ) (Pt := Pt) (γvT := .opt (.base .γ)) (svT := .base .sig) (ssvT := .base .ss) (rsvT := .base .rs) (hsT := ckaHsTy)
        (fun _ _ => True) (fun _ _ => True) (fun k ss => ss.2 ≤ k) (fun k rs => rs.2.1 ≤ k * (maxForwardJumps + 1))
        (fun rs => rs.2.2.length) (fun _ _ => True) 0 maxForwardJumps qep' 0 (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0 es)
      (Bb + (2 * BsBv256 + (BinitA + BinitB) + (6 * (BprngInit + BlamI + BprngUp) + 2 * BfsInitS + 2 * BfsInitR))) := by
  intro M; have h0 : Fits w 0 := fits_small_of_hw64 hw64 (by norm_num)
  have hOp := ckaAllOpCert hOps; have hSmp := ckaSmpCert (A := A) (Wd := Wd) (idOf := idOf) (B0 := B0) hw64 hBv
  have hNoQ : ∀ g : CryptoGames.CKA.CKATag, False → SessOK w (aEnc ℓ Pt) A Wd (fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B))
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (M.queryMacro g)) (fun _ _ => True) 0 := fun _ h => False.elim h
  dsimp only [initCKAEStateC]; apply cka_sok_le
  · cpa_bind_u
    · cpa_ret; exact hb
    · cpa_bind_u
      · cpa_aux_comp (· = (idOf .A, idOf .B)) _ (fun _ => 0) _ _ (fun _ => False) _ hOp hNoQ hSmp
        · intro ρ h; exact env_get_auxVar_tl ρ ▸ haux _ h.1
        · exact ⟨trivial, trivial⟩
      · cpa_bind_u
        · cpa_aux_comp (· = (idOf .A, idOf .B)) _ (fun _ => 0) _ _ (fun _ => False) _ hOp hNoQ hSmp
          · intro ρ h; exact env_get_auxVar_tl ρ ▸ env_get_auxVar_tl (envTl ρ) ▸ haux _ h.1.1
          · exact ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩, ⟨trivial, trivial⟩⟩
        · cpa_ret
          let Γp : List (Ty (ckaSrcSig ℓ Pt)) := (.prod (.opt (.base .γ)) (.opt (.base .γ))) :: (.base .kr) :: .bool :: Γ
          have hAuxP : ∀ ρ : Env (mapCtx (S₁ := ckaSrcSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γp),
              ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True → ρ.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γp) = (idOf .A, idOf .B) :=
            fun ρ h => env_get_auxVar_tl ρ ▸ env_get_auxVar_tl (envTl ρ) ▸ env_get_auxVar_tl (envTl (envTl ρ)) ▸ haux _ h.1.1.1
          let eOut := Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (Γ := Γp) CKAOp.prngUp
            (.pair (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.prngInit (.var (.succ .zero)))
              (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.lamI .unit))
          have hOut := cpaExpr_ok_aux (I := ckaTargetIface ℓ Pt) M (· = (idOf .A, idOf .B)) _ _ hOp eOut _ hAuxP ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
          have hSS := liftReE_ckaOp .fsInitSender hOps.fsInitSender (Γ := Γp) (a := .snd eOut) ((liftReE_snd hOut).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hAuxP
          have hRS := liftReE_ckaOp .fsInitReceiver hOps.fsInitReceiver (Γ := Γp) (a := .snd eOut) ((liftReE_snd hOut).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hAuxP
          let vpOK0 := VpInv (ℓ := ℓ) (Pt := Pt) (γvT := .opt (.base .γ)) (svT := .base .sig) (ssvT := .base .ss) (rsvT := .base .rs)
            (fun _ _ => True) (fun _ _ => True) (fun k ss => ss.2 ≤ k) (fun k rs => rs.2.1 ≤ k * (maxForwardJumps + 1)) (fun rs => rs.2.2.length) 0 maxForwardJumps 512 0
          have hMk : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => ((P (envTl (envTl (envTl ρ))) ∧ True) ∧ True) ∧ True)
              (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr M (CryptoGames.SM.Engine.mkPartiesE
                (.fst (.var .zero)) (.snd (.var .zero)) (.fst eOut)
                (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsInitSender (.snd eOut))
                (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) CKAOp.fsInitReceiver (.snd eOut)))))
              (fun _ (p : CVP ℓ Pt (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) × CVP ℓ Pt (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs)) => vpOK0 p.1 ∧ vpOK0 p.2)
              (3 * (BprngInit + BlamI + BprngUp) + BfsInitS + BfsInitR) := by
            dsimp only [CryptoGames.SM.Engine.mkPartiesE]; apply cka_sok_le
            · apply liftReE_letE ((liftReE_pair (liftReE_fst (liftReE_var _ _)) (liftReE_pair (liftReE_snd (liftReE_var _ _)) (liftReE_pair (liftReE_fst hOut) (liftReE_pair hSS hRS)))).conseq (fun _ h => h) (fun _ _ _ hy => And.intro hy.2.2.2.1 hy.2.2.2.2) le_rfl)
              apply liftReE_of_hasNoOps; · exact compilePureAuxExpr_hasNoOps M _ rfl
              · intro _ _ _; simp [CryptoGames.SM.Engine.vpMk, compilePureAuxExpr, exprFitsW, Expr.v0, h0]
              · intro ρ hp _; rcases ρ with _ | ⟨⟨γA, γB, σ, ssB, rsA⟩, _⟩; obtain ⟨hss0, hrs0, hrsSk⟩ := hp.2; simp only [Fig8LiftSOK.envHd_cons] at hss0 hrs0 hrsSk
                change vpOK0 (false, σ, none, (fun j => if j = 0 then some rsA else none), γA, none, 0) ∧ vpOK0 (true, σ, some ssB, (fun _ => none), γB, none, 0)
                dsimp only [vpOK0, VpInv]
                refine ⟨⟨le_rfl, trivial, fun j hj => by simp [Nat.ne_of_gt hj], trivial, trivial, (fun _ h => by cases h),
                  (fun j hj rs hget => by have hj0 := Nat.eq_zero_of_le_zero hj; subst hj0; simp at hget; subst hget; simp [hrs0]),
                  by dsimp only [vrCostSum, List.range, List.range.loop, List.map, List.sum]; simp [hrsSk]⟩,
                  ⟨le_rfl, trivial, fun _ _ => rfl, trivial, trivial, (fun ss hget => by injection hget with hget; subst hget; exact Nat.le_of_eq hss0),
                    (fun _ _ _ h => by cases h), by dsimp only [vrCostSum, List.range, List.range.loop, List.map, List.sum]; simp⟩⟩
            · dsimp only [eOut, cpaExprBud, ckaOpB]; omega
          apply SessOK.conseq (hP := fun _ h => h)
          · apply liftReE_pair
            · apply liftReE_pair (liftReE_pair (liftReE_fst hMk) (liftReE_snd hMk))
              apply liftReE_of_hasNoOps (Q := fun ρ y => y = (envHd (envTl (envTl ρ)), false, (0, 0), (0, 0), none, [], [], ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], []))
              · exact compilePureAuxExpr_hasNoOps M _ rfl
              · intro _ _ _; simp [compilePureAuxExpr, exprFitsW, Expr.v2, h0]
              · intro ρ _ _; rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; rfl
            · apply liftReE_of_hasNoOps (Q := fun _ _ => True); · exact compilePureAuxExpr_hasNoOps M _ rfl
              · intro _ _ _; dsimp only [compilePureAuxExpr, exprFitsW]; exact ⟨trivial, trivial⟩
              · intro _ _ _; trivial
          · rintro _ ⟨⟨⟨p1, p2⟩, rest⟩, _, _⟩ _ ⟨⟨⟨⟨_, hp1, hp1Eq⟩, ⟨_, hp2, hp2Eq⟩⟩, hrest⟩, _⟩
            dsimp only at hp1Eq hp2Eq hrest; rw [hp1Eq, hp2Eq, hrest]
            exact ⟨⟨hp1.1, hp2.2, Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, (fun _ h => by cases h), le_rfl, (fun _ h => by cases h), le_rfl, (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩), le_rfl, (fun _ h => by cases h), le_rfl, (fun _ h => by cases h)⟩, trivial⟩
          · exact le_rfl
  · dsimp only [cpaCompBud, cpaExprBud, ckaOpB, ckaSmpB, Expr.v0]; omega

section IdOfRetag

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private def retagEvalExpr {S₁ : Sig} {Op : Type} {dom cod : Op → Ty S₁}
    {ev1 ev2 : (o : Op) → (dom o).denote → (cod o).denote} {cost1 cost2 sz1 sz2 : Op → ℕ} :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁}, Expr ⟨Op, dom, cod, ev1, cost1, sz1⟩ Γ t → Expr ⟨Op, dom, cod, ev2, cost2, sz2⟩ Γ t
  | _, _, .var v => .var v | _, _, .unit => .unit | _, _, .bool b => .bool b | _, _, .nat n => .nat n | _, _, .none => .none | _, _, .nil => .nil
  | _, _, .add a b => .add (retagEvalExpr a) (retagEvalExpr b) | _, _, .sub a b => .sub (retagEvalExpr a) (retagEvalExpr b)
  | _, _, .mulK k a => .mulK k (retagEvalExpr a) | _, _, .divK k a => .divK k (retagEvalExpr a) | _, _, .modK k a => .modK k (retagEvalExpr a)
  | _, _, .lt a b => .lt (retagEvalExpr a) (retagEvalExpr b) | _, _, .eqN a b => .eqN (retagEvalExpr a) (retagEvalExpr b)
  | _, _, .not a => .not (retagEvalExpr a) | _, _, .and a b => .and (retagEvalExpr a) (retagEvalExpr b)
  | _, _, .ite c a b => .ite (retagEvalExpr c) (retagEvalExpr a) (retagEvalExpr b) | _, _, .pair a b => .pair (retagEvalExpr a) (retagEvalExpr b)
  | _, _, .fst a => .fst (retagEvalExpr a) | _, _, .snd a => .snd (retagEvalExpr a) | _, _, .inl a => .inl (retagEvalExpr a)
  | _, _, .inr a => .inr (retagEvalExpr a) | _, _, .some a => .some (retagEvalExpr a)
  | _, _, .caseOpt e n s => .caseOpt (retagEvalExpr e) (retagEvalExpr n) (retagEvalExpr s) | _, _, .caseSum e l r => .caseSum (retagEvalExpr e) (retagEvalExpr l) (retagEvalExpr r)
  | _, _, .letE e b => .letE (retagEvalExpr e) (retagEvalExpr b) | _, _, .op o a => Expr.op (O := ⟨Op, dom, cod, ev2, cost2, sz2⟩) o (retagEvalExpr a)
  | _, _, .cons x l => .cons (retagEvalExpr x) (retagEvalExpr l) | _, _, .len l => .len (retagEvalExpr l) | _, _, .take m l => .take (retagEvalExpr m) (retagEvalExpr l)
  | _, _, .appendL K0 a b => .appendL K0 (retagEvalExpr a) (retagEvalExpr b) | _, _, .findB K0 l p => .findB K0 (retagEvalExpr l) (retagEvalExpr p)
  | _, _, .anyB K0 l p => .anyB K0 (retagEvalExpr l) (retagEvalExpr p) | _, _, .mapB K0 l g => .mapB K0 (retagEvalExpr l) (retagEvalExpr g)
  | _, _, .foldrB K0 l z g => .foldrB K0 (retagEvalExpr l) (retagEvalExpr z) (retagEvalExpr g)
  | _, _, .tconst a => .tconst (retagEvalExpr a) | _, _, .tget m i => .tget (retagEvalExpr m) (retagEvalExpr i) | _, _, .tset m i a => .tset (retagEvalExpr m) (retagEvalExpr i) (retagEvalExpr a)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem compilePureAuxExpr_retagEvalExpr {S₁ S₂ : Sig} {Op : Type} {dom cod : Op → Ty S₁}
    {ev1 ev2 : (o : Op) → (dom o).denote → (cod o).denote} {cost1 cost2 sz1 sz2 : Op → ℕ}
    {O' : Ops S₂} {ε : Type} {W : OracleSpec ε} {I₁ : Iface S₁ W} {I₂ : Iface S₂ W} {auxT : Ty S₂}
    (fS : S₁.Base → Ty S₂) (op1 op2 : (o : Op) → Expr O' [mapTy fS (dom o), auxT] (mapTy fS (cod o)))
    (sMac : (s : I₁.smp.Samp) → Comp O' I₂ [mapTy fS (I₁.smp.sDom s), auxT] (mapTy fS (I₁.smp.sTy s)))
    (qMac : (g : I₁.Tag) → Comp O' I₂ [mapTy fS (I₁.dom g), auxT] (mapTy fS (I₁.cod g))) (hop : ∀ o, op2 o = op1 o)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr ⟨Op, dom, cod, ev1, cost1, sz1⟩ Γ t) :
    compilePureAuxExpr (I₁ := I₁) (I₂ := I₂) { fSort := fS, opMacro := op2, sampMacro := sMac, queryMacro := qMac }
        (retagEvalExpr (ev2 := ev2) (cost2 := cost2) (sz2 := sz2) e) =
      compilePureAuxExpr (I₁ := I₁) (I₂ := I₂) { fSort := fS, opMacro := op1, sampMacro := sMac, queryMacro := qMac } e := by
  induction e with
  | op _ _ ih => simp only [retagEvalExpr, compilePureAuxExpr, hop, ih]
  | _ => simp only [retagEvalExpr, compilePureAuxExpr, *]

omit [BitCodec Pt] [SampleableType Pt] in
private def retagCkaExpr {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} {B0 : ℕ}
    (id1 id2 : Party → IdentityKey) {Γ : List (Ty (ckaSrcSig ℓ Pt))} {t : Ty (ckaSrcSig ℓ Pt)}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT id1 lam B0) Γ t) : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT id2 lam B0) Γ t :=
  retagEvalExpr e

omit [BitCodec Pt] in
private theorem compilePureAuxExpr_retagCkaExpr {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} {B0 : ℕ}
    (id1 id2 : Party → IdentityKey) {Γ : List (Ty (ckaSrcSig ℓ Pt))} {t : Ty (ckaSrcSig ℓ Pt)}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT id1 lam B0) Γ t) :
    compilePureAuxExpr (ckaPureAuxBundle ℓ Pt C Dh encPt encT id2 lam B0 ($ᵗ (BitVec 256))) (retagCkaExpr id1 id2 e) =
      compilePureAuxExpr (ckaPureAuxBundle ℓ Pt C Dh encPt encT id1 lam B0 ($ᵗ (BitVec 256))) e :=
  compilePureAuxExpr_retagEvalExpr (fSortCKA ℓ Pt) _ _ _ _ (fun o => by cases o <;> rfl) e

omit [BitCodec Pt] in
private def retagCkaComp {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} {B0 : ℕ}
    (id1 id2 : Party → IdentityKey) :
    ∀ {Γ : List (Ty (ckaSrcSig ℓ Pt))} {t : Ty (ckaSrcSig ℓ Pt)},
      Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT id1 lam B0) (ckaSrcIface ℓ Pt) Γ t →
      Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT id2 lam B0) (ckaSrcIface ℓ Pt) Γ t
  | _, _, .ret e => .ret (retagCkaExpr id1 id2 e) | _, _, .bind c k => .bind (retagCkaComp id1 id2 c) (retagCkaComp id1 id2 k)
  | _, _, .ite b c d => .ite (retagCkaExpr id1 id2 b) (retagCkaComp id1 id2 c) (retagCkaComp id1 id2 d)
  | _, _, .caseOpt e n s => .caseOpt (retagCkaExpr id1 id2 e) (retagCkaComp id1 id2 n) (retagCkaComp id1 id2 s)
  | _, _, .caseSum e l r => .caseSum (retagCkaExpr id1 id2 e) (retagCkaComp id1 id2 l) (retagCkaComp id1 id2 r)
  | _, _, .sample s e => .sample s (retagCkaExpr id1 id2 e) | _, _, .query g e => .query g (retagCkaExpr id1 id2 e)
  | _, _, .iter n e b => .iter n (retagCkaExpr id1 id2 e) (retagCkaComp id1 id2 b)
  | _, _, .findM K0 l p => .findM K0 (retagCkaExpr id1 id2 l) (retagCkaComp id1 id2 p)
  | _, _, .anyM K0 l p => .anyM K0 (retagCkaExpr id1 id2 l) (retagCkaComp id1 id2 p)
  | _, _, .mapM K0 l f => .mapM K0 (retagCkaExpr id1 id2 l) (retagCkaComp id1 id2 f)
  | _, _, .consumeFirstM K0 l p mk => .consumeFirstM K0 (retagCkaExpr id1 id2 l) (retagCkaComp id1 id2 p) (retagCkaExpr id1 id2 mk)
  | _, _, .foldM K0 l z f => .foldM K0 (retagCkaExpr id1 id2 l) (retagCkaExpr id1 id2 z) (retagCkaComp id1 id2 f)

omit [BitCodec Pt] in
private theorem compilePureAuxComp_retagCkaComp {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} {B0 : ℕ}
    (id1 id2 : Party → IdentityKey) :
    ∀ {Γ : List (Ty (ckaSrcSig ℓ Pt))} {t : Ty (ckaSrcSig ℓ Pt)} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT id1 lam B0) (ckaSrcIface ℓ Pt) Γ t),
      compilePureAuxComp (ckaPureAuxBundle ℓ Pt C Dh encPt encT id2 lam B0 ($ᵗ (BitVec 256))) (retagCkaComp id1 id2 c) =
      compilePureAuxComp (ckaPureAuxBundle ℓ Pt C Dh encPt encT id1 lam B0 ($ᵗ (BitVec 256))) c
  | _, _, .ret e => by dsimp only [retagCkaComp, compilePureAuxComp]; rw [compilePureAuxExpr_retagCkaExpr id1 id2 e]
  | _, _, .bind c k => by dsimp only [retagCkaComp, compilePureAuxComp]; rw [compilePureAuxComp_retagCkaComp id1 id2 c, compilePureAuxComp_retagCkaComp id1 id2 k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by dsimp only [retagCkaComp, compilePureAuxComp]; rw [compilePureAuxExpr_retagCkaExpr id1 id2 b, compilePureAuxComp_retagCkaComp id1 id2 c, compilePureAuxComp_retagCkaComp id1 id2 d]
  | _, _, .sample _ e | _, _, .query _ e => by dsimp only [retagCkaComp, compilePureAuxComp, ckaPureAuxBundle]; rw [compilePureAuxExpr_retagCkaExpr id1 id2 e]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by dsimp only [retagCkaComp, compilePureAuxComp]; rw [compilePureAuxExpr_retagCkaExpr id1 id2 e, compilePureAuxComp_retagCkaComp id1 id2 b]
  | _, _, .consumeFirstM _ l p mk => by dsimp only [retagCkaComp, compilePureAuxComp]; rw [compilePureAuxExpr_retagCkaExpr id1 id2 l, compilePureAuxComp_retagCkaComp id1 id2 p, compilePureAuxExpr_retagCkaExpr id1 id2 mk]
  | _, _, .foldM _ l z f => by dsimp only [retagCkaComp, compilePureAuxComp]; rw [compilePureAuxExpr_retagCkaExpr id1 id2 l, compilePureAuxExpr_retagCkaExpr id1 id2 z, compilePureAuxComp_retagCkaComp id1 id2 f]

end IdOfRetag

section ConcreteBundle

section PureSiteBnds

variable {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
  (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
    (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (by omega))) (ckaCertAns C K Dh encPt encT decT lam))

private noncomputable abbrev ckaKW := (sessDynKit hw64 hw192 RAMMacros.none hfin (ckaQC C K Dh encPt encT decT lam w (by omega))).W

set_option maxRecDepth 1024 in
private theorem cka_pure_lit_eq_le :
    (ckaKW hw64 hw192 hfin).f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 32 [])) () ≤ 60000 ∧
    (ckaKW hw64 hw192 hfin).f (pureOpSite C K Dh encPt encT decT lam (.u64Lit 0#64)) () ≤ 20000 ∧
    (ckaKW hw64 hw192 hfin).f (pureOpSite C K Dh encPt encT decT lam (.bv256Lit 0#256)) () ≤ 20000 ∧
    (∀ p, (ckaKW hw64 hw192 hfin).f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ 20000) ∧
    (∀ p, (ckaKW hw64 hw192 hfin).f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ 20000) ∧
    (∀ p, (ckaKW hw64 hw192 hfin).f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ 20000) ∧
    (∀ p, (ckaKW hw64 hw192 hfin).f (pureOpSite C K Dh encPt encT decT lam .plainEq) p ≤ 130 * ℓ + 20000) := by
  refine ⟨?_, ?_, ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · change 1377 * (atomicPureOps ℓ Pt).cost (.bytesLit 32 []) + 1377 * compSz ℓ Pt w (.bytesLit 32 []) () ≤ 60000; pure_io_omega
  · change 1377 * (atomicPureOps ℓ Pt).cost (.u64Lit 0#64) + 1377 * compSz ℓ Pt w (.u64Lit 0#64) () ≤ 20000; pure_io_omega
  · change 1377 * (atomicPureOps ℓ Pt).cost (.bv256Lit 0#256) + 1377 * compSz ℓ Pt w (.bv256Lit 0#256) () ≤ 20000; pure_io_omega
  · change 1377 * (atomicPureOps ℓ Pt).cost .u64Eq + 1377 * compSz ℓ Pt w .u64Eq p ≤ 20000; pure_io_omega
  · change 1377 * (atomicPureOps ℓ Pt).cost .bv256Eq + 1377 * compSz ℓ Pt w .bv256Eq p ≤ 20000; pure_io_omega
  · change 1377 * (atomicPureOps ℓ Pt).cost .u32Eq + 1377 * compSz ℓ Pt w .u32Eq p ≤ 20000; pure_io_omega
  · change 1377 * (atomicPureOps ℓ Pt).cost .plainEq + 1377 * compSz ℓ Pt w .plainEq p ≤ 130 * ℓ + 20000; pure_io_omega

set_option maxRecDepth 1024 in
private theorem cka_pure_bytesEq_left_le (hℓ : ℓ < 10 ^ 6) (x y : List (BitVec 8)) (hx : x.length ≤ sessOpByteCap ℓ) :
    (ckaKW hw64 hw192 hfin).f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ 45000000 := by
  change 1377 * (atomicPureOps ℓ Pt).cost (.bytesEq 32 32) + 1377 * (min x.length y.length / w + 1) ≤ 45000000
  have hbc := sessOpByteCap_eq ℓ; have := (Nat.div_le_div_right (Nat.min_le_left x.length y.length)).trans (Nat.div_le_div_left hw64 (by decide))
  dsimp only [atomicPureOps, AtomicPureOp.cost]; simp only [PNat.val_ofNat]; rw [hbc] at hx; omega

set_option maxRecDepth 1024 in
private theorem cka_pure_bytesEq_right_le (hℓ : ℓ < 10 ^ 6) (x y : List (BitVec 8)) (hy : y.length ≤ sessSendByteCap ℓ) :
    (ckaKW hw64 hw192 hfin).f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ 95000000 := by
  change 1377 * (atomicPureOps ℓ Pt).cost (.bytesEq 32 32) + 1377 * (min x.length y.length / w + 1) ≤ 95000000
  dsimp only [sessSendByteCap, sessSendMaxF8] at hy
  have := (Nat.div_le_div_right (Nat.min_le_right x.length y.length)).trans (Nat.div_le_div_left hw64 (by decide))
  dsimp only [atomicPureOps, AtomicPureOp.cost]; simp only [PNat.val_ofNat]; omega

set_option maxRecDepth 1024 in
private theorem cka_chal_q_le :
    (∀ x, (ckaKW hw64 hw192 hfin).q (.inr (.inr .chall)) x ≤ 46000000) ∧
    (∀ x, (ckaKW hw64 hw192 hfin).q (.inr (.inr .send)) x ≤ 46000000) ∧
    (∀ x, (ckaKW hw64 hw192 hfin).q (.inr (.inr .sendBad)) x ≤ 46000000) ∧
    (∀ x, (ckaKW hw64 hw192 hfin).q (.inr (.inr .receive)) x ≤ 5000000) ∧
    (∀ x, (ckaKW hw64 hw192 hfin).q (.inr (.inr .corr)) x ≤ 50000000) := by
  have h := fun t x => ckaSessQueryCode_opCap_chal_le (ℓ := ℓ) (Pt := Pt) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam (by omega : 0 < w) (sessOpAnsCap ℓ) t x
  refine ⟨fun x => (h .chall x).trans ?_, fun x => (h .send x).trans ?_, fun x => (h .sendBad x).trans ?_, fun x => (h .receive x).trans ?_, fun x => (h .corr x).trans ?_⟩ <;>
    (dsimp only [ckaTagTightXQ, ckaPrngAnsCap]; omega)

end PureSiteBnds

private theorem cka_engineFits_of_hW (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {qep' ke : ℕ} (hqep' : qep' ≤ q + 5) (hke : ke < q) (π : Policy) (htStar : π.tStar ≤ qep' + 2) (htL : ∀ l, π.tL = some l → l + 3 ≤ qep' + 3) :
    EngineFits w (q + 1) 3 qep' ke maxForwardJumps ((q + 1) * (maxForwardJumps + 1)) π where
  hw64 := hWin.1
  hL := fits_of_le_pow50_q hWin.1 hW (by have : 2 ≤ 2 ^ 50 := (by decide); nlinarith)
  hk := fits_of_le_pow50_q hWin.1 hW (by have : 2 ≤ 2 ^ 50 := (by decide); nlinarith)
  hEpΔ := fits_of_le_pow50_q hWin.1 hW (by have : 10 ≤ 2 ^ 50 := (by decide); nlinarith)
  hMaxAcc := fits_of_le_pow50_q hWin.1 hW (by have hmf : maxForwardJumps = 25000 := rfl; rw [hmf]; have : 50002 ≤ 2 ^ 50 := (by decide); nlinarith)
  htStar := fits_of_le_pow50_q hWin.1 hW (by have : 10 ≤ 2 ^ 50 := (by decide); nlinarith)
  htL l hl := fits_of_le_pow50_q hWin.1 hW (by have := htL l hl; have : 10 ≤ 2 ^ 50 := (by decide); nlinarith)

private theorem cka_fits_io_bundle (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let B0 := (q + 1) * (maxForwardJumps + 1); let wLen := sessQueryMaxF8 ℓ n / 9
    let rawCap := sessOpByteCap ℓ; let mCap := sessSendByteCap ℓ; let mOutCap := wLen + 8
    Fits w B0 ∧ Fits w (B0 + maxForwardJumps) ∧ FitsBytesHead w ℓ (max (rawCap + mCap + mCap) rawCap) ∧ FitsBytesHead w ℓ (2 * wLen + 80) ∧
    Fits w (opFitsK * w * (1 + ((rawCap + 31) / 32 + 1) + ((wLen + 31) / 32 + 1) + 2)) ∧
    Fits w (opFitsK * w * (1 + 2 * (ℓ / 32 + 1) + 2)) ∧
    Fits w (opFitsK * w * (1 + ((mOutCap + 31) / 32 + 1) + ((mCap + 31) / 32 + 1) + 2)) := by
  have hmf : maxForwardJumps = 25000 := rfl; have hbc := sessOpByteCap_eq ℓ
  refine ⟨fits_of_le_pow50_q hWin.1 hW (by rw [hmf]; have : 25001 ≤ 2 ^ 50 := (by decide); nlinarith),
    fits_of_le_pow50_q hWin.1 hW (by rw [hmf]; have : 50001 ≤ 2 ^ 50 := (by decide); nlinarith),
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by dsimp only [sessSendByteCap, sessSendMaxF8]; rw [hbc]; omega),
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by dsimp only [sessQueryMaxF8]; omega),
    fitsBytesHead_io (fitsBytesHead_of_ramWidthOK hWin hℓ hW (byteCap := sessOpByteCap ℓ + sessQueryMaxF8 ℓ n / 9) (by dsimp only [sessQueryMaxF8]; rw [hbc]; omega)) (by omega),
    fitsBytesHead_io (fitsBytesHead_of_ramWidthOK hWin hℓ hW (byteCap := 0) (by positivity)) (by omega),
    fitsBytesHead_io (fitsBytesHead_of_ramWidthOK hWin hℓ hW (byteCap := sessQueryMaxF8 ℓ n / 9 + sessSendByteCap ℓ) (by dsimp only [sessQueryMaxF8, sessSendByteCap, sessSendMaxF8]; omega)) (by omega)⟩

private theorem cka_step_arith_le {ke : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hke : ke < q) :
    let Bsend := ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ)
    let Brecv := ckaBfsRecvOpCap ℓ w (sessQueryMaxF8 ℓ n / 9)
    let Btr := 110000000 + max (60000 + 20000 + 20000) Bsend
    let Bdl := ke * (3250000 + 45000000 + 20000 + 20000) + 25550000 + Brecv + 55000000 + (20000 + 95000000 + 20000 + 95000000 + (130 * ℓ + 20000))
    let Bij := ke * (3250000 + 45000000 + 20000 + 20000) + 25550000 + Brecv + 55000000
    max Btr (max Btr (max Bdl (max Bij 50000000))) ≤ ckaStepBudget ℓ n q := by
  have h38 : (2 ^ 38 : ℕ) = 274877906944 := rfl
  have hSend : ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ) ≤ 119000 * ℓ + 324000000 := by dsimp only [ckaBfsSendOpCap, sessSendByteCap, sessSendMaxF8]; omega
  have hRecv : ckaBfsRecvOpCap ℓ w (sessQueryMaxF8 ℓ n / 9) ≤ 489 * n + 64000 * ℓ + 158100000000 :=
    ckaBfsRecvOpCap_le_of_queryMaxF8 hw64 (Nat.mul_div_le (sessQueryMaxF8 ℓ n) 9)
  have hkeq : ke * 48290000 ≤ q * 48290000 := Nat.mul_le_mul_right _ (le_of_lt hke)
  have hM : max (60000 + 20000 + 20000) (ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ)) ≤ 119000 * ℓ + 324000000 := max_le (by omega) hSend
  dsimp only [ckaStepBudget]; rw [h38]
  refine max_le (by linarith) (max_le (by linarith) (max_le ?_ (max_le ?_ (by linarith))))
  · change ke * 48290000 + 25550000 + ckaBfsRecvOpCap ℓ w (sessQueryMaxF8 ℓ n / 9) + 55000000 + (20000 + 95000000 + 20000 + 95000000 + (130 * ℓ + 20000)) ≤ _; linarith
  · change ke * 48290000 + 25550000 + ckaBfsRecvOpCap ℓ w (sessQueryMaxF8 ℓ n / 9) + 55000000 ≤ _; linarith

@[reducible] private def ckaVpInv (ke : ℕ) :=
  VpInv (ℓ := ℓ) (Pt := Pt) (γvT := .opt (.base .γ)) (svT := .base .sig) (ssvT := .base .ss) (rsvT := .base .rs)
    (fun _ _ => True) (fun _ _ => True) (fun k (ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) => ss.2 ≤ k)
    (fun k (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => rs.2.1 ≤ k * (maxForwardJumps + 1)) (fun (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => rs.2.2.length) 0 maxForwardJumps 512 ke

@[reducible] private def ckaEsInv (hsT : Ty (Fig8CkaSig ℓ Pt)) (qep' ke B0 : ℕ) :=
  EsInv (ℓ := ℓ) (Pt := Pt) (γvT := .opt (.base .γ)) (svT := .base .sig) (ssvT := .base .ss) (rsvT := .base .rs) (hsT := hsT)
    (fun _ _ => True) (fun _ _ => True) (fun k (ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) => ss.2 ≤ k)
    (fun k (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => rs.2.1 ≤ k * (maxForwardJumps + 1)) (fun (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => rs.2.2.length)
    (fun _ _ => True) 0 maxForwardJumps qep' ke (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0

@[reducible] private def ckaMB {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} (idOf : Party → IdentityKey) (B0 : ℕ) :=
  mkCkaBundle (ℓ := ℓ) (Pt := Pt) (W := CkaG Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) (B0 := B0)
    (I := ckaTargetIface ℓ Pt) (I₁ := ckaSrcIface ℓ Pt)
    (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).sampMacro
    (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).queryMacro

@[reducible] private def ckaAnsRe (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (hw0 : 0 < w) :
    AnsPred (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)) := ckaCertAns C K Dh encPt encT decT lam

@[reducible] private noncomputable def ckaW {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hWin : RAMWordWindow w) (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin))) (ckaCertAns C K Dh encPt encT decT lam)) :=
  (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin (ckaQC (ℓ := ℓ) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))).W

@[reducible] private def ckaCpaE {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} (decT : PublicKey → Option Pt) {lam : Pt}
    (hw0 : 0 < w) (idOf : Party → IdentityKey) (B0 : ℕ) {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {u : Ty (Fig8CkaSig ℓ Pt)}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γh u) :=
  liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxExpr (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) e)

@[reducible] private def ckaCpaC {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} (decT : PublicKey → Option Pt) {lam : Pt}
    (hw0 : 0 < w) (idOf : Party → IdentityKey) (B0 : ℕ) {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {u : Ty (Fig8CkaSig ℓ Pt)}
    (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaSrcIface ℓ Pt) Γh u) :=
  liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0 (compilePureAuxComp (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) c)

section HookCallbacks

variable {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
  (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
    (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin))) (ckaCertAns C K Dh encPt encT decT lam))
  (idOf : Party → IdentityKey)

local notation "B0_cka" => (q + 1) * (maxForwardJumps + 1)
local notation "A_cka" => ckaAnsRe C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)
local notation "W_cka" => ckaW hWin hfin
local notation "SOK_c" => SessOK w (aEnc ℓ Pt) A_cka W_cka
local notation "E_cka" => Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_cka)
local notation "cE_cka" => ckaCpaE K decT (pos_of_ramWordWindow hWin) idOf B0_cka
local notation "cC_cka" => ckaCpaC K decT (pos_of_ramWordWindow hWin) idOf B0_cka
local notation "Env_c" Γ:max => Env (mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)

private theorem hook_retag_arg {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : Env_c Γh → Prop} (ρ₀ : Env_c Γh)
    (idOf' : Party → IdentityKey) {u : Ty (Fig8CkaSig ℓ Pt)} (e : E_cka Γh u) {Qe : Env_c Γh → (mapTy (fSortCKA ℓ Pt) u).denote → Prop}
    (he : SOK_c Ph (cE_cka e) Qe 0) :
    SOK_c (fun ρ => Ph ρ ∧ ρ = ρ₀) (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      (compilePureAuxExpr (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf' lam B0_cka ($ᵗ (BitVec 256))) (retagCkaExpr idOf idOf' e))) Qe 0 := by
  unfold ckaCpaE at he; rw [← compilePureAuxExpr_retagCkaExpr idOf idOf' e] at he; exact he.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl

private theorem hook_retag_arg_true {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : Env_c Γh → Prop} (ρ₀ : Env_c Γh)
    (idOf' : Party → IdentityKey) {u : Ty (Fig8CkaSig ℓ Pt)} (e : E_cka Γh u) {Qe : Env_c Γh → (mapTy (fSortCKA ℓ Pt) u).denote → Prop}
    (he : SOK_c Ph (cE_cka e) Qe 0) :
    SOK_c (fun ρ => Ph ρ ∧ ρ = ρ₀) (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      (compilePureAuxExpr (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf' lam B0_cka ($ᵗ (BitVec 256))) (retagCkaExpr idOf idOf' e))) (fun _ _ => True) 0 :=
  (hook_retag_arg hWin hfin idOf ρ₀ idOf' e he).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

include hℓ hW hPt

private theorem hook_startSendC_cb (mo : Mode) (hTH : Fits w (mo.tH + 1)) (hTH0 : Fits w mo.tH) (ke : ℕ)
    {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {qep' : ℕ} {Ph : Env_c Γh → Prop}
    (hE : E_cka Γh ckaHsTy) (ctxE : E_cka Γh (cGsTy ckaVpTy)) (pE : E_cka Γh .bool) (tE : E_cka Γh .nat)
    (γE : E_cka Γh (.opt (.base .γ))) (σE : E_cka Γh (.base .sig)) (rE : E_cka Γh (.opt (.base .ccoins)))
    (hh : SOK_c Ph (cE_cka hE) (fun _ _ => True) 0) (_ : SOK_c Ph (cE_cka ctxE) (fun _ gv => CgsInv (ckaVpInv ke) qep' (ke + 1) (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_cka gv) 0)
    (hp : SOK_c Ph (cE_cka pE) (fun _ _ => True) 0) (ht : SOK_c Ph (cE_cka tE) (fun _ tv => tv ≤ ke + 1) 0)
    (hγ : SOK_c Ph (cE_cka γE) (fun _ _ => True) 0) (hσ : SOK_c Ph (cE_cka σE) (fun _ _ => True) 0) (hr : SOK_c Ph (cE_cka rE) (fun _ _ => True) 0) :
    SOK_c Ph (cC_cka ((hooksCKAC B0_cka 1 mo).startSend hE ctxE pE tE γE σE rE))
      (fun _ y => True ∧ ∀ γ' T' σ' (ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote), y.1 = some (γ', T', σ', ss) → (BitCodec.encode T').length ≤ 512 ∧ True ∧ True ∧ ss.2 ≤ ke) 110000000 := by
  have hio := cka_fits_io_bundle (qep := qep) hWin hℓ hW; have hcq := cka_chal_q_le hWin.1 hWin.2 hfin
  refine sessOK_by_env fun ρ₀ _ => ?_
  let aux := ρ₀.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γh); let idOf' : Party → IdentityKey := fun p => match p with | .A => aux.1 | .B => aux.2
  have hOps' := ckaOpCerts_fits (pos_of_ramWordWindow hWin) hWin.1 hWin.2 hℓ hPt hfin idOf' B0_cka B0_cka (sessSendByteCap ℓ) (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9) hio.2.1 hio.1 hio.2.2.1 hio.2.2.2.1
  have hretag : retagCkaComp idOf idOf' ((hooksCKAC B0_cka 1 mo).startSend hE ctxE pE tE γE σE rE) =
      (hooksCKAC B0_cka 1 mo).startSend (retagCkaExpr idOf idOf' hE) (retagCkaExpr idOf idOf' ctxE) (retagCkaExpr idOf idOf' pE) (retagCkaExpr idOf idOf' tE) (retagCkaExpr idOf idOf' γE) (retagCkaExpr idOf idOf' σE) (retagCkaExpr idOf idOf' rE) := by
    rcases mo with ⟨auth, tL, _⟩; cases auth <;> cases tL <;> rfl
  dsimp only [ckaCpaC]; rw [← compilePureAuxComp_retagCkaComp idOf idOf', hretag]
  exact (ckaStartSendC_sessOK idOf' B0_cka B0_cka 1 mo hWin.1 hPt hTH hTH0 hOps' (BsBv256 := 6) le_rfl hcq.1 hcq.2.1 hcq.2.2.1 hcq.2.2.2.2
    _ (retagCkaExpr idOf idOf' ctxE) _ _ _ _ _ (fun _ ⟨_, hEq⟩ => by subst hEq; rfl) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' hE hh) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' pE hp)
    (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' tE ht) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' γE hγ) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' σE hσ) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' rE hr)).conseq
    (fun _ h => h) (fun _ y _ hpost => ⟨trivial, fun _ T' _ ss hy => by rw [hy] at hpost; exact ⟨hPt T', trivial, trivial, by rw [hpost]; exact Nat.zero_le ke⟩⟩) (by omega)

private theorem hook_startSendUC_cb (mo : Mode) (hTH : Fits w (mo.tH + 1)) (hTH0 : Fits w mo.tH) (htStar : Fits w mo.tStar) (ke : ℕ)
    {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {qep' : ℕ} {Ph : Env_c Γh → Prop}
    (hE : E_cka Γh ckaUHsTy) (ctxE : E_cka Γh (cGsTy ckaVpTy)) (pE : E_cka Γh .bool) (tE : E_cka Γh .nat)
    (γE : E_cka Γh (.opt (.base .γ))) (σE : E_cka Γh (.base .sig)) (rE : E_cka Γh (.opt (.base .ccoins)))
    (hh : SOK_c Ph (cE_cka hE) (fun _ _ => True) 0) (_ : SOK_c Ph (cE_cka ctxE) (fun _ gv => CgsInv (ckaVpInv ke) qep' (ke + 1) (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_cka gv) 0)
    (hp : SOK_c Ph (cE_cka pE) (fun _ _ => True) 0) (ht : SOK_c Ph (cE_cka tE) (fun _ tv => tv ≤ ke + 1) 0)
    (hγ : SOK_c Ph (cE_cka γE) (fun _ _ => True) 0) (hσ : SOK_c Ph (cE_cka σE) (fun _ _ => True) 0) (hr : SOK_c Ph (cE_cka rE) (fun _ _ => True) 0) :
    SOK_c Ph (cC_cka ((hooksCKAUC B0_cka 1 mo).startSend hE ctxE pE tE γE σE rE))
      (fun _ y => True ∧ ∀ γ' T' σ' (ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote), y.1 = some (γ', T', σ', ss) → (BitCodec.encode T').length ≤ 512 ∧ True ∧ True ∧ ss.2 ≤ ke) 110000000 := by
  have hio := cka_fits_io_bundle (qep := qep) hWin hℓ hW; have hcq := cka_chal_q_le hWin.1 hWin.2 hfin
  refine sessOK_by_env fun ρ₀ _ => ?_
  let aux := ρ₀.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γh); let idOf' : Party → IdentityKey := fun p => match p with | .A => aux.1 | .B => aux.2
  have hOps' := ckaOpCerts_fits (pos_of_ramWordWindow hWin) hWin.1 hWin.2 hℓ hPt hfin idOf' B0_cka B0_cka (sessSendByteCap ℓ) (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9) hio.2.1 hio.1 hio.2.2.1 hio.2.2.2.1
  have hretag : retagCkaComp idOf idOf' ((hooksCKAUC B0_cka 1 mo).startSend hE ctxE pE tE γE σE rE) =
      (hooksCKAUC B0_cka 1 mo).startSend (retagCkaExpr idOf idOf' hE) (retagCkaExpr idOf idOf' ctxE) (retagCkaExpr idOf idOf' pE) (retagCkaExpr idOf idOf' tE) (retagCkaExpr idOf idOf' γE) (retagCkaExpr idOf idOf' σE) (retagCkaExpr idOf idOf' rE) := by
    rcases mo with ⟨auth, tL, _⟩; cases auth <;> cases tL <;> rfl
  dsimp only [ckaCpaC]; rw [← compilePureAuxComp_retagCkaComp idOf idOf', hretag]
  exact (ckaStartSendUC_sessOK idOf' B0_cka B0_cka 1 mo hWin.1 hPt hTH hTH0 htStar hOps' (BsBv256 := 6) le_rfl hcq.1 hcq.2.1 hcq.2.2.1 hcq.2.2.2.2
    _ (retagCkaExpr idOf idOf' ctxE) _ _ _ _ _ (fun _ ⟨_, hEq⟩ => by subst hEq; rfl) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' hE hh) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' pE hp)
    (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' tE ht) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' γE hγ) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' σE hσ) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' rE hr)).conseq
    (fun _ h => h) (fun _ y _ hpost => ⟨trivial, fun _ T' _ ss hy => by rw [hy] at hpost; exact ⟨hPt T', trivial, trivial, by rw [hpost]; exact Nat.zero_le ke⟩⟩) (by omega)

private theorem hook_fsSend_cb {hsT : Ty (Fig8CkaSig ℓ Pt)} {ke : ℕ} (hke : ke < q) {pairOK : Option (CM ℓ Pt × CM ℓ Pt) → Prop}
    {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {qep' : ℕ} {Ph : Env_c Γh → Prop}
    (hE : E_cka Γh hsT) (ctxE : E_cka Γh (cGsTy ckaVpTy)) (pE : E_cka Γh .bool) (tE : E_cka Γh .nat) (ssE : E_cka Γh (.base .ss))
    (hdrE : E_cka Γh (.prod .nat (.opt (.base .t)))) (mE : E_cka Γh (.base .msg)) (pairE : E_cka Γh (.opt (.prod (.base .msg) (.base .msg))))
    (hh : SOK_c Ph (cE_cka hE) (fun _ _ => True) 0) (_ : SOK_c Ph (cE_cka ctxE) (fun _ gv => CgsInv (ckaVpInv ke) qep' (ke + 1) (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_cka gv) 0)
    (_ : SOK_c Ph (cE_cka pE) (fun _ _ => True) 0) (_ : SOK_c Ph (cE_cka tE) (fun _ tv => tv ≤ ke + 1) 0)
    (hss : SOK_c Ph (cE_cka ssE) (fun _ (ssv : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) => ssv.2 ≤ ke) 0)
    (hhdr : SOK_c Ph (cE_cka hdrE) (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ ke + 1 ∧ optPtBitsLe 512 hd.2) 0)
    (hm : SOK_c Ph (cE_cka mE) (fun _ mv => ckaMsgOK mv) 0) (_ : SOK_c Ph (cE_cka pairE) (fun _ pv => pairOK pv) 0) :
    SOK_c Ph (cC_cka (.ret (.pair (.some (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_cka) CKAOp.fsSend (.pair ssE (.pair hdrE mE)))) hE)))
      (fun _ y => True ∧ ∀ (v' : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) ct, y.1 = some (v', ct) → v'.2 ≤ ke + 1 ∧ ckaCtOK ct)
      (ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ)) := by
  have hio := cka_fits_io_bundle (qep := qep) hWin hℓ hW
  have hFitKe1 : Fits w (ke + 1) := fits_of_le_pow50_q hWin.1 hW (by have : 2 ≤ 2 ^ 50 := (by decide); nlinarith)
  refine sessOK_by_env fun ρ₀ _ => ?_
  let aux := ρ₀.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γh); let idOf' : Party → IdentityKey := fun p => match p with | .A => aux.1 | .B => aux.2
  have hOps' := ckaOpCerts_fits (pos_of_ramWordWindow hWin) hWin.1 hWin.2 hℓ hPt hfin idOf' B0_cka B0_cka (sessSendByteCap ℓ) (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9) hio.2.1 hio.1 hio.2.2.1 hio.2.2.2.1
  dsimp only [ckaCpaC]; rw [← compilePureAuxComp_retagCkaComp idOf idOf']; dsimp only [retagCkaComp, retagCkaExpr, compilePureAuxComp]; rw [liftReC_ret_eq]
  have hOp := liftReE_ckaOp_rel .fsSend hOps'.fsSend (a := .pair (retagCkaExpr idOf idOf' ssE) (.pair (retagCkaExpr idOf idOf' hdrE) (retagCkaExpr idOf idOf' mE)))
    (liftReE_pair (hook_retag_arg hWin hfin idOf ρ₀ idOf' ssE hss) (liftReE_pair (hook_retag_arg hWin hfin idOf ρ₀ idOf' hdrE hhdr) (hook_retag_arg hWin hfin idOf ρ₀ idOf' mE hm)))
    (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨lt_of_le_of_lt (Nat.add_le_add_right h1 1) hFitKe1, h2.2, h3.1, h3.2⟩) (fun _ ⟨_, hEq⟩ => by subst hEq; rfl)
  exact (liftReE_pair (liftReE_some hOp) (hook_retag_arg hWin hfin idOf ρ₀ idOf' hE hh)).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨_, ⟨⟨_, _, _⟩, ⟨hss0, _, _⟩, hPost⟩, hyEq⟩, _⟩ => ⟨trivial, fun _ _ hy => by rw [hyEq] at hy; cases Option.some.inj hy; exact ⟨by rw [hPost.1]; exact Nat.add_le_add_right hss0 1, hPost.2.2⟩⟩) (by omega)

private theorem hook_startRecv_raw_cb {hsT : Ty (Fig8CkaSig ℓ Pt)} (ke : ℕ) {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : Env_c Γh → Prop}
    (hE : E_cka Γh hsT) (ansE : E_cka Γh (.opt (.opt (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .rs))))))
    (hh : SOK_c Ph (cE_cka hE) (fun _ _ => True) 0)
    (hans : ∀ (ρ₀ : Env_c Γh) (idOf' : Party → IdentityKey),
      (∀ ρ, ρ = ρ₀ → ρ.get (auxVar (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γh) = (idOf' .A, idOf' .B)) →
      StartRecvOpCerts (I := ckaTargetIface ℓ Pt) (A := ckaCertAns C K Dh encPt encT decT lam) (Wd := W_cka) (hw0 := pos_of_ramWordWindow hWin) idOf' B0_cka ckaRsInitPost 3250000 3200000 6350000 0 →
      SOK_c (fun ρ => Ph ρ ∧ ρ = ρ₀) (liftReE C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (compilePureAuxExpr (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf' lam B0_cka ($ᵗ (BitVec 256))) (retagCkaExpr idOf idOf' ansE))) (fun _ o => startRecvAnsPost ckaRsInitPost o) 25550000) :
    SOK_c Ph (cC_cka (.ret (.pair ansE hE)))
      (fun _ y => True ∧ ∀ inner γ' σ' (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote), y.1 = some inner → inner = some (γ', σ', rs) → True ∧ True ∧ rs.2.1 ≤ ke * (maxForwardJumps + 1) ∧ rs.2.2.length = 0) 25550000 := by
  have hio := cka_fits_io_bundle (qep := qep) hWin hℓ hW; refine sessOK_by_env fun ρ₀ _ => ?_
  let aux : IdentityKey × IdentityKey := ρ₀.get (auxVar (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γh)
  let idOf' : Party → IdentityKey := fun p => match p with | .A => aux.1 | .B => aux.2
  have hOps' := ckaOpCerts_fits (pos_of_ramWordWindow hWin) hWin.1 hWin.2 hℓ hPt hfin idOf' B0_cka B0_cka (sessSendByteCap ℓ) (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9) hio.2.1 hio.1 hio.2.2.1 hio.2.2.2.1
  let srOps : StartRecvOpCerts (I := ckaTargetIface ℓ Pt) (A := ckaCertAns C K Dh encPt encT decT lam) (Wd := W_cka) (hw0 := pos_of_ramWordWindow hWin) idOf' B0_cka ckaRsInitPost 3250000 3200000 6350000 0 :=
    { eqT := hOps'.eqT, ckaReceive := hOps'.ckaReceive, prngUp := hOps'.prngUp, fsInitReceiver := hOps'.fsInitReceiver }
  dsimp only [ckaCpaC, compilePureAuxComp]; rw [liftReC_ret_eq, ← compilePureAuxExpr_retagCkaExpr idOf idOf']; dsimp only [retagCkaExpr]
  exact (liftReE_pair (hans ρ₀ idOf' (fun _ hEq => by subst hEq; rfl) srOps) (hook_retag_arg hWin hfin idOf ρ₀ idOf' hE hh)).conseq (fun _ h => h)
    (fun _ _ _ ⟨hpost, _⟩ => ⟨trivial, fun _ _ _ _ hy1 hy2 => by rw [hy1, hy2] at hpost; exact ⟨trivial, trivial, by rw [hpost.1]; exact Nat.zero_le _, by simp [hpost.2]⟩⟩) (by omega)

private theorem hook_startRecv_cb (mo : Mode) (htStar : Fits w mo.tStar) (ke : ℕ) {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {qep' : ℕ} {Ph : Env_c Γh → Prop}
    (hE : E_cka Γh ckaHsTy) (ctxE : E_cka Γh (cGsTy ckaVpTy)) (pE : E_cka Γh .bool) (tE : E_cka Γh .nat) (γE : E_cka Γh (.opt (.base .γ))) (σE : E_cka Γh (.base .sig)) (tnE : E_cka Γh (.base .t))
    (hh : SOK_c Ph (cE_cka hE) (fun _ _ => True) 0) (_ : SOK_c Ph (cE_cka ctxE) (fun _ gv => CgsInv (ckaVpInv ke) qep' ke (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_cka gv) 0)
    (_ : SOK_c Ph (cE_cka pE) (fun _ _ => True) 0) (ht : SOK_c Ph (cE_cka tE) (fun _ tv => tv ≤ ke + 1) 0) (hγ : SOK_c Ph (cE_cka γE) (fun _ _ => True) 0) (hσ : SOK_c Ph (cE_cka σE) (fun _ _ => True) 0) (htn : SOK_c Ph (cE_cka tnE) (fun _ tnv => (BitCodec.encode tnv).length ≤ 512) 0) :
    SOK_c Ph (cC_cka ((hooksCKAC B0_cka 1 mo).startRecv hE ctxE pE tE γE σE tnE))
      (fun _ y => True ∧ ∀ inner γ' σ' (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote), y.1 = some inner → inner = some (γ', σ', rs) → True ∧ True ∧ rs.2.1 ≤ ke * (maxForwardJumps + 1) ∧ rs.2.2.length = 0) 25550000 :=
  hook_startRecv_raw_cb hWin hℓ hW hPt hfin idOf ke hE _ hh fun ρ₀ idOf' hAux srOps =>
    ckaStartRecvAnsE_sessOK idOf' B0_cka mo htStar srOps _ _ _ _ _ (fun _ ⟨_, hEq⟩ => hAux _ hEq)
      (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' hE hh) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' tE ht) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' γE hγ) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' σE hσ) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' tnE htn)

private theorem hook_startRecvBucket_cb (tL : Option ℕ) (htL : ∀ l, tL = some l → Fits w (l + 3)) (ke : ℕ) {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {qep' : ℕ} {Ph : Env_c Γh → Prop}
    (hE : E_cka Γh ckaHsTy) (ctxE : E_cka Γh (cGsTy ckaVpTy)) (pE : E_cka Γh .bool) (tE : E_cka Γh .nat) (γE : E_cka Γh (.opt (.base .γ))) (σE : E_cka Γh (.base .sig)) (tnE : E_cka Γh (.base .t))
    (hh : SOK_c Ph (cE_cka hE) (fun _ _ => True) 0) (_ : SOK_c Ph (cE_cka ctxE) (fun _ gv => CgsInv (ckaVpInv ke) qep' ke (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_cka gv) 0)
    (_ : SOK_c Ph (cE_cka pE) (fun _ _ => True) 0) (ht : SOK_c Ph (cE_cka tE) (fun _ tv => tv ≤ ke + 1) 0) (hγ : SOK_c Ph (cE_cka γE) (fun _ _ => True) 0) (hσ : SOK_c Ph (cE_cka σE) (fun _ _ => True) 0) (htn : SOK_c Ph (cE_cka tnE) (fun _ tnv => (BitCodec.encode tnv).length ≤ 512) 0) :
    SOK_c Ph (cC_cka ((hooksCKABucketC B0_cka 1 tL).startRecv hE ctxE pE tE γE σE tnE))
      (fun _ y => True ∧ ∀ inner γ' σ' (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote), y.1 = some inner → inner = some (γ', σ', rs) → True ∧ True ∧ rs.2.1 ≤ ke * (maxForwardJumps + 1) ∧ rs.2.2.length = 0) 25550000 :=
  hook_startRecv_raw_cb hWin hℓ hW hPt hfin idOf ke hE _ hh fun ρ₀ idOf' hAux srOps => by
    have hretag : retagCkaExpr idOf idOf' (ckaStartRecvBucketAnsE 1 tL hE tE γE σE tnE) = ckaStartRecvBucketAnsE 1 tL (retagCkaExpr idOf idOf' hE) (retagCkaExpr idOf idOf' tE) (retagCkaExpr idOf idOf' γE) (retagCkaExpr idOf idOf' σE) (retagCkaExpr idOf idOf' tnE) := by cases tL <;> rfl
    rw [hretag]
    exact ckaStartRecvBucketAnsE_sessOK idOf' B0_cka 1 tL (fits_small_of_hw64 hWin.1 (by norm_num)) htL srOps _ _ _ _ _ (fun _ ⟨_, hEq⟩ => hAux _ hEq)
      (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' hE hh) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' tE ht) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' γE hγ) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' σE hσ) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' tnE htn)

private theorem hook_startRecvU_cb (mo : Mode) (htStar : Fits w mo.tStar) (ke : ℕ) {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {qep' : ℕ} {Ph : Env_c Γh → Prop}
    (hE : E_cka Γh ckaUHsTy) (ctxE : E_cka Γh (cGsTy ckaVpTy)) (pE : E_cka Γh .bool) (tE : E_cka Γh .nat) (γE : E_cka Γh (.opt (.base .γ))) (σE : E_cka Γh (.base .sig)) (tnE : E_cka Γh (.base .t))
    (hh : SOK_c Ph (cE_cka hE) (fun _ _ => True) 0) (_ : SOK_c Ph (cE_cka ctxE) (fun _ gv => CgsInv (ckaVpInv ke) qep' ke (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_cka gv) 0)
    (_ : SOK_c Ph (cE_cka pE) (fun _ _ => True) 0) (ht : SOK_c Ph (cE_cka tE) (fun _ tv => tv ≤ ke + 1) 0) (hγ : SOK_c Ph (cE_cka γE) (fun _ _ => True) 0) (hσ : SOK_c Ph (cE_cka σE) (fun _ _ => True) 0) (htn : SOK_c Ph (cE_cka tnE) (fun _ tnv => (BitCodec.encode tnv).length ≤ 512) 0) :
    SOK_c Ph (cC_cka ((hooksCKAUC B0_cka 1 mo).startRecv hE ctxE pE tE γE σE tnE))
      (fun _ y => True ∧ ∀ inner γ' σ' (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote), y.1 = some inner → inner = some (γ', σ', rs) → True ∧ True ∧ rs.2.1 ≤ ke * (maxForwardJumps + 1) ∧ rs.2.2.length = 0) 25550000 :=
  hook_startRecv_raw_cb hWin hℓ hW hPt hfin idOf ke hE _ hh fun ρ₀ idOf' hAux srOps =>
    ckaStartRecvUAnsE_sessOK idOf' B0_cka mo htStar srOps _ _ _ _ _ (fun _ ⟨_, hEq⟩ => hAux _ hEq)
      (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' hE hh) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' tE ht) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' γE hγ) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' σE hσ) (hook_retag_arg_true hWin hfin idOf ρ₀ idOf' tnE htn)

private theorem hook_fsRecv_cb {hsT : Ty (Fig8CkaSig ℓ Pt)} {ke : ℕ} (hke : ke < q) {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {qep' : ℕ} {Ph : Env_c Γh → Prop}
    (hE : E_cka Γh hsT) (ctxE : E_cka Γh (cGsTy ckaVpTy)) (pE : E_cka Γh .bool) (tE : E_cka Γh .nat) (rsE : E_cka Γh (.base .rs))
    (hdrE : E_cka Γh (.prod .nat (.opt (.base .t)))) (eE : E_cka Γh (.base .ct)) (recE : E_cka Γh (.opt cRecTy))
    (hh : SOK_c Ph (cE_cka hE) (fun _ _ => True) 0) (_ : SOK_c Ph (cE_cka ctxE) (fun _ gv => CgsInv (ckaVpInv ke) qep' ke (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_cka gv) 0)
    (_ : SOK_c Ph (cE_cka pE) (fun _ _ => True) 0) (_ : SOK_c Ph (cE_cka tE) (fun _ tv => tv ≤ ke + 1) 0)
    (hrs : SOK_c Ph (cE_cka rsE) (fun _ (rsv : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => rsv.2.1 ≤ ke * (maxForwardJumps + 1)) 0)
    (hhdr : SOK_c Ph (cE_cka hdrE) (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ ke + 1 ∧ optPtBitsLe 512 hd.2) 0)
    (he : SOK_c Ph (cE_cka eE) (fun _ (ev : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => ev.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9) 0)
    (_ : SOK_c Ph (cE_cka recE) (fun _ (ro : Option (CRec ℓ Pt)) => ∀ r1, ro = some r1 → RecInv qep' ke (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 r1) 0) :
    let MB := ckaMB (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf B0_cka
    SOK_c Ph (cC_cka (.ret (.pair (.some (Expr.op (O := fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_cka) (CKAOp.fsReceive B0_cka) (.pair rsE (.pair hdrE eE)))) hE)))
      (fun ρh y => True ∧ ∀ inner (v' : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) idx mOut, y.1 = some inner → inner = some (v', idx, mOut) →
        v'.2.1 ≤ (ke + 1) * (maxForwardJumps + 1) ∧ v'.2.2.length ≤ ((compilePureAuxExpr MB rsE).eval ρh).2.2.length + maxForwardJumps ∧ ckaRrMsgOK B0_cka (sessQueryMaxF8 ℓ n / 9) (idx, mOut))
      (ckaBfsRecvOpCap ℓ w (sessQueryMaxF8 ℓ n / 9)) := by
  have hio := cka_fits_io_bundle (qep := qep) hWin hℓ hW
  have hFitRsv : Fits w (ke * (maxForwardJumps + 1) + maxForwardJumps + 1) := fits_of_le_pow50_q hWin.1 hW (by have hmf : maxForwardJumps = 25000 := rfl; rw [hmf]; have : 50002 ≤ 2 ^ 50 := (by decide); nlinarith)
  have hrsEq := Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynSessOK.sessOK_liftReE_zero_with_eval (ckaTargetIface ℓ Pt) (fun _ => rfl) (pos_of_ramWordWindow hWin) hfin (fun _ _ => Nat.succ_pos _) (fun _ _ => Nat.succ_pos _) hrs
  refine sessOK_by_env fun ρ₀ _ => ?_
  let aux := ρ₀.get (auxVar (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γh); let idOf' : Party → IdentityKey := fun p => match p with | .A => aux.1 | .B => aux.2
  have hOps' := ckaOpCerts_fits (pos_of_ramWordWindow hWin) hWin.1 hWin.2 hℓ hPt hfin idOf' B0_cka B0_cka (sessSendByteCap ℓ) (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9) hio.2.1 hio.1 hio.2.2.1 hio.2.2.2.1
  dsimp only [ckaCpaC]; rw [← compilePureAuxComp_retagCkaComp idOf idOf']; dsimp only [retagCkaComp, retagCkaExpr, compilePureAuxComp]; rw [liftReC_ret_eq]
  have hOp := liftReE_ckaOp_rel (.fsReceive B0_cka) hOps'.fsReceive (a := .pair (retagCkaExpr idOf idOf' rsE) (.pair (retagCkaExpr idOf idOf' hdrE) (retagCkaExpr idOf idOf' eE)))
    (liftReE_pair (hook_retag_arg hWin hfin idOf ρ₀ idOf' rsE hrsEq) (liftReE_pair (hook_retag_arg hWin hfin idOf ρ₀ idOf' hdrE hhdr) (hook_retag_arg hWin hfin idOf ρ₀ idOf' eE he)))
    (fun _ _ _ ⟨⟨hrs0, _⟩, hhdr0, he0⟩ => ⟨lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hrs0 maxForwardJumps) 1) hFitRsv, hio.2.1, he0, hhdr0.2⟩) (fun _ ⟨_, hEq⟩ => by subst hEq; rfl)
  exact (liftReE_pair (liftReE_some hOp) (hook_retag_arg hWin hfin idOf ρ₀ idOf' hE hh)).conseq (fun _ h => h)
    (fun _ _ _ ⟨⟨_, ⟨⟨rs, _, _⟩, ⟨⟨hrs0, hrsEval⟩, _, _⟩, hPost⟩, hyEq⟩, _⟩ => ⟨trivial, fun _ v' idx mOut hy1 hy2 => by
      rw [hyEq] at hy1; cases Option.some.inj hy1; have hp := hPost v' idx mOut.1 mOut.2 (by rw [hy2])
      refine ⟨?_, ?_, hp.2.2.1, hp.2.2.2⟩
      · rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]; exact hp.1.trans (Nat.add_le_add_right (Nat.add_le_add_right hrs0 maxForwardJumps) 1)
      · have hmin := Nat.min_le_right B0_cka rs.2.2.length; have hlen := hp.2.1; dsimp only at hrsEval; rw [hrsEval] at hmin hlen; exact hlen.trans (Nat.add_le_add_right hmin _)⟩) (by omega)

end HookCallbacks

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem vpInv_of_sameShape {ke : ℕ} {v v0 : CVP ℓ Pt (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs)}
    (hv0 : ckaVpInv (ke + 1) v0) (hsh : vpSameShape (ℓ := ℓ) (Pt := Pt) v v0) : ckaVpInv (ke + 1) v := by
  rcases hsh with ⟨_, _, hvs, hvr, hcur, htc⟩; dsimp only [ckaVpInv, VpInv] at hv0 ⊢; rw [htc, hvs, hvr, hcur]
  exact ⟨hv0.1, hv0.2.1, hv0.2.2.1, trivial, hv0.2.2.2.2.1, hv0.2.2.2.2.2.1, hv0.2.2.2.2.2.2.1, hv0.2.2.2.2.2.2.2⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem ckaPsOK_of_sameShape {ke : ℕ} (hke : ke < q) {ps : CPS ℓ Pt} {vp : CVP ℓ Pt (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs)}
    (hvp : ckaVpInv ke vp) (hsh : psSameShapeAsVp (ℓ := ℓ) (Pt := Pt) ps vp) : ckaPsOK q ps := by
  rcases hsh with ⟨_, _, _, hvr, _, htc⟩; dsimp only [ckaVpInv, VpInv] at hvp; dsimp only [ckaPsOK]; rw [htc, hvr]
  exact ⟨hvp.1.trans (le_of_lt hke), hvp.2.2.1, by have := hvp.2.2.2.2.2.2.2; have := Nat.mul_le_mul_right maxForwardJumps (le_of_lt hke); omega⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem implEC_out_to_adaptRVal (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (t : (Fig8G Pt ℓ).Domain) (r : CSMR ℓ Pt) (hvf : ValFitsW w (aEnc ℓ Pt) (fig8SrcRT ℓ Pt) r)
    (htr : ∀ hc, r = .inl (.inl (.inl (.inl (some hc)))) → hc.1.1 ≤ q ∧ optPtBitsLe 512 hc.1.2 ∧ ckaCtOK hc.2)
    (hch : ∀ hc, r = .inl (.inl (.inl (.inr (some hc)))) → hc.1.1 ≤ q ∧ optPtBitsLe 512 hc.1.2 ∧ ckaCtOK hc.2)
    (hdl : ∀ rr t' i' mo', r = .inl (.inl (.inr (some rr))) → rr = .inr (t', i', mo') → t' ≤ q ∧ i' ≤ (q + 1) * (maxForwardJumps + 1) ∧ ∀ m', mo' = some m' → ckaRrMsgOK ((q + 1) * (maxForwardJumps + 1)) (sessQueryMaxF8 ℓ n / 9) (i', m'))
    (hij : ∀ rr t' i' mo', r = .inl (.inr (some rr)) → rr = .inr (t', i', mo') → t' ≤ q ∧ i' ≤ (q + 1) * (maxForwardJumps + 1) ∧ ∀ m', mo' = some m' → ckaRrMsgOK ((q + 1) * (maxForwardJumps + 1)) (sessQueryMaxF8 ℓ n / 9) (i', m'))
    (hcr : ∀ st, r = .inr (some st) → ckaPsOK q st) :
    Fig8RMatch t (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)) ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (adaptRVal r ((fig8SmCodec ℓ Pt).qenc t)) :=
  fig8AdaptR_match_and_outBound t r
    (fun hc hr => fig8ROutBound_arm0_of_valFitsW hw192 hPt hc (by rw [hr] at hvf; exact hvf) (htr hc hr).2.2)
    (fun hc hr => fig8ROutBound_arm0_of_valFitsW hw192 hPt hc (by rw [hr] at hvf; exact hvf) (hch hc hr).2.2)
    (fun rr hr => fig8ROutBound_arm1_of_valFitsW hw192 rr (by rw [hr] at hvf; exact hvf) fun ep idx mo m' hrr hm => ((hdl rr ep idx mo hr hrr).2.2 m' hm).2)
    (fun rr hr => fig8ROutBound_arm1_of_valFitsW hw192 rr (by rw [hr] at hvf; exact hvf) fun ep idx mo m' hrr hm => ((hij rr ep idx mo hr hrr).2.2 m' hm).2)
    (fun st hr => ⟨(hcr st hr).2.1, fig8ROutBound_arm2_of_valFitsW hw192 hPt st (by rw [hr] at hvf; exact hvf) (hcr st hr).1 (hcr st hr).2.2⟩)

private theorem cpaE_noOp {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}
    {idOf : Party → IdentityKey} {B0 : ℕ}
    (M : PureAuxBundle (Fig8CkaSig ℓ Pt) (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (ckaSrcIface ℓ Pt) (withAtomicSmp (ckaTargetIface ℓ Pt)) (.prod IdKey IdKey))
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)}
    {P : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ) → Prop}
    {Q : Env (mapCtx M.fSort (.prod IdKey IdKey) Γ) → (mapTy M.fSort t).denote → Prop}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t)
    (hno : Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK.exprHasNoOps e = true)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr M e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((compilePureAuxExpr M e).eval ρ)) :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE (K := K) (decT := decT) (hw0 := hw0) M e) Q 0 :=
  liftReE_cpa_noOp (K := K) (decT := decT) M e hno hfits hpost

section PrivPkgs

variable {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
  (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
    (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin))) (ckaCertAns C K Dh encPt encT decT lam))
  (idOf : Party → IdentityKey)

local notation "B0_p" => (q + 1) * (maxForwardJumps + 1)
local notation "SOK_p" => SessOK w (aEnc ℓ Pt) (ckaAnsRe C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)) (ckaW hWin hfin)
local notation "cE_p" => ckaCpaE K decT (pos_of_ramWordWindow hWin) idOf B0_p
local notation "cC_p" => ckaCpaC K decT (pos_of_ramWordWindow hWin) idOf B0_p
local notation "E_p" => Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_p)
local notation "Env_p" Γ:max => Env (mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)

include hℓ hW hPt in
private noncomputable def ckaPrivProg_fig8SimPkg {qep' : ℕ} (hqep' : qep' ≤ q + 5) (i : ℕ) (hi : i ≤ qep' + 1)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 i) {hsT : Ty (Fig8CkaSig ℓ Pt)}
    (hooks : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_p) (ckaSrcIface ℓ Pt) (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) hsT)
    (initRet : E_p [ckaEsTy, .bool, .unit] (.prod .unit (esTy ckaVpTy hsT)))
    (Rsrc : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_p) (ckaSrcIface ℓ Pt)
      (CryptoGames.SM.spec (CryptoGames.SM.Construction.PartyState (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (CryptoGames.SM.Construction.Header Pt × (ℕ × LibsignalCiphertextWithSalt32)))
      (CryptoGames.CKA.ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) .unit .unit .bool .bool)
    (hRsrc : Rsrc = let mo : Mode := ⟨false, tL, i⟩; { σ := esTy ckaVpTy hsT, init := .bind (.sample (I := ckaSrcIface ℓ Pt) CKASamp.bit .unit) (.bind (initCKAEStateC mo (.var .zero)) (.ret initRet)), handle := implEC hooks (q + 1) 3 qep' maxForwardJumps (modeCfgEC _ mo) mo.policy (.var .zero) (.var (.succ .zero)), finish := privOutC (q + 1) 3 mo.policy (.sample (I := ckaSrcIface ℓ Pt) CKASamp.bit .unit) (cGsB (esG (.var .zero))) (.var (.succ .zero)) (.var .zero) })
    (hInitRet : SOK_p (fun (ρ : Env_p [ckaEsTy, .bool, .unit]) => (envHd (envTl (envTl (envTl ρ))) = (idOf .A, idOf .B) ∧ True) ∧ ckaEsInv ckaHsTy qep' 0 B0_p (envHd ρ)) (cE_p initRet) (fun _ (y : PUnit × _) => ckaEsInv hsT qep' 0 B0_p y.2) 0)
    (hStartSend : ∀ ke {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : Env_p Γh → Prop} (hE : E_p Γh hsT) (ctxE : E_p Γh (cGsTy ckaVpTy)) (pE : E_p Γh .bool) (tE : E_p Γh .nat) (γE : E_p Γh (.opt (.base .γ))) (σE : E_p Γh (.base .sig)) (rE : E_p Γh (.opt (.base .ccoins))),
      SOK_p Ph (cE_p hE) (fun _ _ => True) 0 → SOK_p Ph (cE_p ctxE) (fun _ gv => CgsInv (ckaVpInv ke) qep' (ke + 1) (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_p gv) 0 →
      SOK_p Ph (cE_p pE) (fun _ _ => True) 0 → SOK_p Ph (cE_p tE) (fun _ tv => tv ≤ ke + 1) 0 → SOK_p Ph (cE_p γE) (fun _ _ => True) 0 → SOK_p Ph (cE_p σE) (fun _ _ => True) 0 → SOK_p Ph (cE_p rE) (fun _ _ => True) 0 →
      SOK_p Ph (cC_p (hooks.startSend hE ctxE pE tE γE σE rE)) (fun _ y => True ∧ ∀ γ' (T' : Pt) σ' (ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote), y.1 = some (γ', T', σ', ss) → (BitCodec.encode T').length ≤ 512 ∧ True ∧ True ∧ ss.2 ≤ ke) 110000000)
    (hFsSend : ∀ {ke} (_ : ke < q) {pairOK : Option (CM ℓ Pt × CM ℓ Pt) → Prop} {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : Env_p Γh → Prop}
      (hE : E_p Γh hsT) (ctxE : E_p Γh (cGsTy ckaVpTy)) (pE : E_p Γh .bool) (tE : E_p Γh .nat) (ssE : E_p Γh (.base .ss)) (hdrE : E_p Γh (.prod .nat (.opt (.base .t)))) (mE : E_p Γh (.base .msg)) (pairE : E_p Γh (.opt (.prod (.base .msg) (.base .msg)))),
      SOK_p Ph (cE_p hE) (fun _ _ => True) 0 → SOK_p Ph (cE_p ctxE) (fun _ gv => CgsInv (ckaVpInv ke) qep' (ke + 1) (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_p gv) 0 →
      SOK_p Ph (cE_p pE) (fun _ _ => True) 0 → SOK_p Ph (cE_p tE) (fun _ tv => tv ≤ ke + 1) 0 → SOK_p Ph (cE_p ssE) (fun _ (ssv : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) => ssv.2 ≤ ke) 0 →
      SOK_p Ph (cE_p hdrE) (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ ke + 1 ∧ optPtBitsLe 512 hd.2) 0 → SOK_p Ph (cE_p mE) (fun _ mv => ckaMsgOK mv) 0 → SOK_p Ph (cE_p pairE) (fun _ pv => pairOK pv) 0 →
      SOK_p Ph (cC_p (hooks.fsSend hE ctxE pE tE ssE hdrE mE pairE)) (fun _ y => True ∧ ∀ (v' : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) ct, y.1 = some (v', ct) → v'.2 ≤ ke + 1 ∧ ckaCtOK ct) (ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ)))
    (hStartRecv : ∀ ke {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : Env_p Γh → Prop} (hE : E_p Γh hsT) (ctxE : E_p Γh (cGsTy ckaVpTy)) (pE : E_p Γh .bool) (tE : E_p Γh .nat) (γE : E_p Γh (.opt (.base .γ))) (σE : E_p Γh (.base .sig)) (tnE : E_p Γh (.base .t)),
      SOK_p Ph (cE_p hE) (fun _ _ => True) 0 → SOK_p Ph (cE_p ctxE) (fun _ gv => CgsInv (ckaVpInv ke) qep' ke (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_p gv) 0 →
      SOK_p Ph (cE_p pE) (fun _ _ => True) 0 → SOK_p Ph (cE_p tE) (fun _ tv => tv ≤ ke + 1) 0 → SOK_p Ph (cE_p γE) (fun _ _ => True) 0 → SOK_p Ph (cE_p σE) (fun _ _ => True) 0 → SOK_p Ph (cE_p tnE) (fun _ tnv => (BitCodec.encode tnv).length ≤ 512) 0 →
      SOK_p Ph (cC_p (hooks.startRecv hE ctxE pE tE γE σE tnE)) (fun _ (y : Option _ × _) => True ∧ ∀ inner γ' σ' (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote), y.1 = some inner → inner = some (γ', σ', rs) → True ∧ True ∧ rs.2.1 ≤ ke * (maxForwardJumps + 1) ∧ rs.2.2.length = 0) 25550000)
    (hFsRecv : ∀ {ke} (_ : ke < q) {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : Env_p Γh → Prop}
      (hE : E_p Γh hsT) (ctxE : E_p Γh (cGsTy ckaVpTy)) (pE : E_p Γh .bool) (tE : E_p Γh .nat) (rsE : E_p Γh (.base .rs)) (hdrE : E_p Γh (.prod .nat (.opt (.base .t)))) (eE : E_p Γh (.base .ct)) (recE : E_p Γh (.opt cRecTy)),
      SOK_p Ph (cE_p hE) (fun _ _ => True) 0 → SOK_p Ph (cE_p ctxE) (fun _ gv => CgsInv (ckaVpInv ke) qep' ke (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_p gv) 0 →
      SOK_p Ph (cE_p pE) (fun _ _ => True) 0 → SOK_p Ph (cE_p tE) (fun _ tv => tv ≤ ke + 1) 0 → SOK_p Ph (cE_p rsE) (fun _ (rsv : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => rsv.2.1 ≤ ke * (maxForwardJumps + 1)) 0 →
      SOK_p Ph (cE_p hdrE) (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ ke + 1 ∧ optPtBitsLe 512 hd.2) 0 → SOK_p Ph (cE_p eE) (fun _ (ev : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => ev.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9) 0 →
      SOK_p Ph (cE_p recE) (fun _ (ro : Option (CRec ℓ Pt)) => ∀ r1, ro = some r1 → RecInv qep' ke (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 r1) 0 →
      SOK_p Ph (cC_p (hooks.fsRecv hE ctxE pE tE rsE hdrE eE recE))
        (fun ρh (y : Option _ × _) => True ∧ ∀ inner (v' : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) idx mOut, y.1 = some inner → inner = some (v', idx, mOut) →
          v'.2.1 ≤ (ke + 1) * (maxForwardJumps + 1) ∧ v'.2.2.length ≤ ((compilePureAuxExpr (ckaMB (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf B0_p) rsE).eval ρh).2.2.length + maxForwardJumps ∧ ckaRrMsgOK B0_p (sessQueryMaxF8 ℓ n / 9) (idx, mOut)) (ckaBfsRecvOpCap ℓ w (sessQueryMaxF8 ℓ n / 9)))
    (hCommit : ∀ ke {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : Env_p Γh → Prop} (hE : E_p Γh hsT) (ctxE : E_p Γh (cGsTy ckaVpTy)) (pE : E_p Γh .bool) (oldE newE : E_p Γh ckaVpTy),
      SOK_p Ph (cE_p hE) (fun _ _ => True) 0 → SOK_p Ph (cE_p ctxE) (fun _ gv => CgsInv (ckaVpInv (ke + 1)) qep' (ke + 1) (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_p gv) 0 →
      SOK_p Ph (cE_p pE) (fun _ _ => True) 0 → SOK_p Ph (cE_p oldE) (fun _ v => ckaVpInv ke v) 0 → SOK_p Ph (cE_p newE) (fun _ v => ckaVpInv (ke + 1) v) 0 →
      SOK_p Ph (cC_p (hooks.commit hE ctxE pE oldE newE)) (fun _ y => True ∧ ∀ new', y.1 = some new' → ckaVpInv (ke + 1) new') 55000000)
    (hReveal : ∀ {ke} (_ : ke < q) {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : Env_p Γh → Prop} (hE : E_p Γh hsT) (ctxE : E_p Γh (cGsTy ckaVpTy)) (pE : E_p Γh .bool) (vpE : E_p Γh ckaVpTy),
      SOK_p Ph (cE_p hE) (fun _ _ => True) 0 → SOK_p Ph (cE_p ctxE) (fun _ gv => CgsInv (ckaVpInv ke) qep' ke (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_p gv) 0 →
      SOK_p Ph (cE_p pE) (fun _ _ => True) 0 → SOK_p Ph (cE_p vpE) (fun _ v => ckaVpInv ke v) 0 →
      SOK_p Ph (cC_p (hooks.reveal hE ctxE pE vpE)) (fun _ (y : Option _ × _) => True ∧ ∀ st, y.1 = some st → ckaPsOK q st) 50000000) :
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0_p Rsrc) := by
  subst hRsrc; let B0 := B0_p; let mo : Mode := ⟨false, tL, i⟩
  let Rsrc : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaSrcIface ℓ Pt)
      (CryptoGames.SM.spec (CryptoGames.SM.Construction.PartyState (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (CryptoGames.SM.Construction.Header Pt × (ℕ × LibsignalCiphertextWithSalt32)))
      (CryptoGames.CKA.ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) .unit .unit .bool .bool :=
    { σ := esTy ckaVpTy hsT, init := .bind (.sample (I := ckaSrcIface ℓ Pt) CKASamp.bit .unit) (.bind (initCKAEStateC mo (.var .zero)) (.ret initRet)), handle := implEC hooks (q + 1) 3 qep' maxForwardJumps (modeCfgEC _ mo) mo.policy (.var .zero) (.var (.succ .zero)), finish := privOutC (q + 1) 3 mo.policy (.sample (I := ckaSrcIface ℓ Pt) CKASamp.bit .unit) (cGsB (esG (.var .zero))) (.var (.succ .zero)) (.var .zero) }
  have hw0 : 0 < w := pos_of_ramWordWindow hWin; let qc := ckaQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0
  refine Fig8SimPkg.guardRed (ℓ < 10 ^ 6) _ (fun _ => ?_) (fun h => absurd hℓ h)
  · have hQin := fun t ht => ckaQOk_of_fig8QinOf hWin.1 hℓ hW hPt t ht; have hio := cka_fits_io_bundle (qep := qep) hWin hℓ hW
    have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by norm_num)
    have hOpsId := ckaOpCerts_fits hw0 hWin.1 hWin.2 hℓ hPt hfin idOf B0 B0 (sessSendByteCap ℓ) (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9) hio.2.1 hio.1 hio.2.2.1 hio.2.2.2.1
    have htlBnd : ∀ l, tL = some l → l + 3 ≤ qep' + 3 := fun l hl => by have := admissible_some_le (hl ▸ htL); omega
    have htStar : Fits w mo.policy.tStar := fits_of_le_pow50_q hWin.1 hW (by dsimp only [mo, Mode.policy]; have : 10 ≤ 2 ^ 50 := (by decide); nlinarith)
    let ReachCore : ℕ → CES ℓ Pt (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) hsT → Prop := fun krem s => ckaEsInv hsT qep' (q - krem) B0 s
    let Rcomp := compilePureAuxRed (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) Rsrc
    let Reach : ℕ → Rcomp.σ.denote → Prop := fun krem st => ReachCore krem st.1 ∧ st.2 = (idOf .A, idOf .B) ∧ ValFitsW w (aEnc ℓ Pt) Rcomp.σ st
    refine (Fig8SimPkg.of_sessOK (n := n) (q := q) (qFuel := q) hWin.1 hWin.2 hfin qc Rcomp
      (redOps_compilePureAuxRed _ _ Rsrc (exprOps_ckaOpMacro idOf B0) (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial) (exprOps_fig8SplitIn idOf) trivial exprOps_fig8AdaptQ exprOps_fig8AdaptR trivial trivial)
      Reach (fun t ht => (hQin t ht).1) (fun _ _ _ hR => hR.2.2) ?_ ?_ ?_).mono_bounds (ckaInitPriv_le_fig8XI ℓ q) (ckaStepBudget_le_fig8XS ℓ n q) ckaFinPriv_le_fig8XF
    · refine (ckaCompilePureAuxRed_init_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := ckaTargetIface ℓ Pt) idOf _ _ _ Rsrc
        (Bsplit := 560000) (Bc := 6 + 63060012) (Qc := fun y => ReachCore q y.2) (Qout := fun y => ReachCore q y.2.1 ∧ y.2.2 = (idOf .A, idOf .B))
        (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hWin.1 hWin.2 RAMMacros.none idOf hfin qc) ?_ (fun _ hs => ⟨hs, rfl⟩)).withValFitsW.conseq
        (fun _ h => h) (fun _ _ _ ⟨⟨h1, h2⟩, hvf⟩ => ⟨h1, h2, hvf.2⟩) le_rfl
      dsimp only [Rsrc, compilePureAuxComp]
      have hsamp := liftReC_ckaSamp_bit (A := ckaAnsRe C K Dh encPt encT decT lam hw0) (Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W) (idOf := idOf) (B0 := B0) (Γ := [.unit]) (P := fun ρ => envHd (envTl ρ) = (idOf .A, idOf .B)) (Bs := 6) le_rfl
      dsimp only [ckaPureAuxBundle, compilePureAuxComp] at hsamp
      refine liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Bc := 6) (Bk := 63060012) hsamp ?_
      refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Bc := 0 + 63060012) (Bk := 0)
        (initCKAEStateC_esInv_sessOK (Γ := [.bool, .unit]) idOf B0 B0 qep' hWin.1 mo hOpsId (BsBv256 := 6) le_rfl (.var .zero)
          (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact h.1) ((liftReE_var _ _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)) ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
      rw [liftReC_ret_eq]; exact hInitRet.conseq (fun _ h => h) (fun _ _ _ hy => by dsimp only [ReachCore]; rw [Nat.sub_self]; exact hy) le_rfl
    · intro krem hkrem t ht; let ke := q - (krem + 1); have hke : ke < q := (by omega); have hkeEq : q - krem = ke + 1 := by omega
      have hf := cka_engineFits_of_hW hWin hW hqep' hke mo.policy (by dsimp only [mo, Mode.policy]; omega) (fun l hl => htlBnd l hl)
      let hqb := primQueryBnd_cka_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hWin.1 hWin.2 hfin hPt768
      have hPtEq : ∀ p1 p2 : Pt, (BitCodec.encode p1).length ≤ 512 → (BitCodec.encode p2).length ≤ 512 → (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W.q (grpTag C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) .ptEq) (p1, p2) ≤ 3250000 :=
        fun p1 p2 _ _ => (hqb.ok_ptEq (p1, p2)).trans (by have := hWin.2; dsimp only [hqb, primQueryBnd_cka_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega)
      have hLit := cka_pure_lit_eq_le hWin.1 hWin.2 hfin
      let MB := ckaMB (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf B0
      refine (ckaCompilePureAuxRed_handle_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := ckaTargetIface ℓ Pt) idOf _ _ _ Rsrc
        (Bc := ckaStepBudget ℓ n q) (Pst := fun s => ReachCore (krem + 1) s) (q := (fig8SmCodec ℓ Pt).qenc t)
        (Qc := fun _ y => ReachCore krem y.2 ∧ Fig8RMatch t (adaptRVal y.1 ((fig8SmCodec ℓ Pt).qenc t)) ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (adaptRVal y.1 ((fig8SmCodec ℓ Pt).qenc t)))
        (Qout := fun y => ReachCore krem y.2.1 ∧ y.2.2 = (idOf .A, idOf .B) ∧ Fig8RMatch t y.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q y.1)
        ?_ (fun _ _ _ _ hqc => ⟨hqc.1, rfl, hqc.2.1, hqc.2.2⟩)).withValFitsW.conseq (fun _ ⟨⟨h1, h2, _⟩, hqEq⟩ => ⟨h1, h2, hqEq⟩) (fun _ _ _ ⟨⟨h1, h2, hm, hob⟩, hvf⟩ => ⟨⟨h1, h2, hvf.2⟩, hm, hob⟩) le_rfl
      let Bsend := ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ); let Brecv := ckaBfsRecvOpCap ℓ w (sessQueryMaxF8 ℓ n / 9)
      let Btr := 110000000 + max (60000 + 20000 + 20000) Bsend
      let Bdl := ke * (3250000 + 45000000 + 20000 + 20000) + 25550000 + Brecv + 55000000 + (20000 + 95000000 + 20000 + 95000000 + (130 * ℓ + 20000))
      let Bij := ke * (3250000 + 45000000 + 20000 + 20000) + 25550000 + Brecv + 55000000
      let qTy : Ty (Fig8CkaSig ℓ Pt) := (CryptoGames.CKA.ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).Q
      let Phdl : Env (mapCtx MB.fSort (.prod IdKey IdKey) [Rsrc.σ, qTy]) → Prop := fun ρ => ReachCore (krem + 1) (envHd ρ) ∧ envHd (envTl ρ) = adaptQVal ((fig8SmCodec ℓ Pt).qenc t) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B)
      have himpl := implEC_sessOK (I := ckaTargetIface ℓ Pt) (I₁ := ckaSrcIface ℓ Pt) (sMac := MB.sampMacro) (qMac := MB.queryMacro)
        (γvT := .opt (.base .γ)) (svT := .base .sig) (ssvT := .base .ss) (rsvT := .base .rs) (γOK := fun _ _ => True) (svOK := fun _ _ => True)
        (ssvOK := fun k (ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) => ss.2 ≤ k) (rsvOK := fun k (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => rs.2.1 ≤ k * (maxForwardJumps + 1))
        (rsvCost := fun (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) => rs.2.2.length) (hsOK := fun _ _ => True) (rsvInit := 0) (rsvStep := maxForwardJumps)
        hooks (q + 1) 3 qep' maxForwardJumps (modeCfgEC _ mo) mo.policy (k := ke) (rawCap := sessOpByteCap ℓ) (mCap := sessSendByteCap ℓ)
        (ptCap := 512) (wPtCap := 512) (wLen := sessQueryMaxF8 ℓ n / 9) (Bmax := B0) (Btr := Btr) (Bch := Btr) (Bdl := Bdl) (Bij := Bij) (Bcr := 50000000)
        (rOK := fun _ => True) (mOK := ckaMsgOK) (ctOK := ckaCtOK) (rrMsgOK := ckaRrMsgOK B0 (sessQueryMaxF8 ℓ n / 9)) (psOK := ckaPsOK q)
        (fun _ _ hes hx => (transmitEC_sessOK (I := ckaTargetIface ℓ Pt) (sMac := MB.sampMacro) (qMac := MB.queryMacro) (ckaMono hsT) hooks hf (hsMid := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial) hLit.1 hLit.2.1 hLit.2.2.1 (pairOK := fun _ => True) trivial (Nat.zero_le _) (fun _ hm => hm) (fun _ hc => hc) (hStartSend ke) (hFsSend hke) hes hx).conseq (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Btr, Bsend]; clear * -; omega))
        (fun _ _ hes hx => (challEC_sessOK (I := ckaTargetIface ℓ Pt) (sMac := MB.sampMacro) (qMac := MB.queryMacro) (ckaMono hsT) hooks (modeCfgEC _ mo) hf (hsMid := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial) hLit.1 hLit.2.1 hLit.2.2.1 (pairOK := fun _ => True) (fun _ _ _ _ => trivial) (Nat.zero_le _) (fun _ hm => hm) (fun _ hc => hc) (fun _ he => modeCfgEC_challOKE_sessOK mo htStar he) (fun _ _ _ _ hb hm0 hm1 => modeCfgEC_challMsgE_sessOK mo hb hm0 hm1) (hStartSend ke) (hFsSend hke) hes hx).conseq (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Btr, Bsend]; clear * -; omega))
        (fun _ _ hes hx => (deliverEC_sessOK (I := ckaTargetIface ℓ Pt) (sMac := MB.sampMacro) (qMac := MB.queryMacro) (ckaMono hsT) hooks (modeCfgEC _ mo) hf (by have : B0 = (q + 1) * (maxForwardJumps + 1) := rfl; nlinarith) hio.2.2.2.2.1 hio.2.2.2.2.2.1 hio.2.2.2.2.2.2 hPtEq (fun x y hx' _ => cka_pure_bytesEq_left_le hWin.1 hWin.2 hfin hℓ x y hx') hLit.2.2.2.1 hLit.2.2.2.2.1 hLit.2.2.2.2.2.1 (fun x y _ hy' => cka_pure_bytesEq_right_le hWin.1 hWin.2 hfin hℓ x y hy') hLit.2.2.2.2.1 (fun x y _ hy' => cka_pure_bytesEq_right_le hWin.1 hWin.2 hfin hℓ x y hy') hLit.2.2.2.2.2.2 (fun _ _ hrr => ⟨hrr.1, (Nat.le_add_right _ _).trans hrr.2, (Nat.le_add_left _ _).trans hrr.2⟩) (hStartRecv ke) (hFsRecv hke) (hCommit ke) hes hx).conseq (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bdl, Brecv]; clear * -; omega))
        (fun _ _ hes hx => (injectEC_sessOK (I := ckaTargetIface ℓ Pt) (sMac := MB.sampMacro) (qMac := MB.queryMacro) (ckaMono hsT) hooks (modeCfgEC _ mo) hf hio.2.2.2.2.1 hPtEq (fun x y hx' _ => cka_pure_bytesEq_left_le hWin.1 hWin.2 hfin hℓ x y hx') hLit.2.2.2.1 hLit.2.2.2.2.1 (fun _ _ hrr => ⟨hrr.1, (Nat.le_add_right _ _).trans hrr.2, (Nat.le_add_left _ _).trans hrr.2⟩) (fun _ he => modeCfgEC_injectFullE_sessOK mo htStar he) (hStartRecv ke) (hFsRecv hke) (hCommit ke) hes hx).conseq (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bij, Brecv]; clear * -; omega))
        (fun _ _ hes hx => (corrEC_sessOK (I := ckaTargetIface ℓ Pt) (sMac := MB.sampMacro) (qMac := MB.queryMacro) (ckaMono hsT) hooks hf (hReveal hke) hes hx).conseq (fun _ h => h) (fun _ _ _ h => h) (by clear * -; omega))
        (Bes := 0) (Bq := 0) (es := .var .zero) (q := .var (.succ .zero))
        (cpaE_noOp MB (Γ := [Rsrc.σ, qTy]) (P := Phdl) (.var .zero) rfl (fun _ _ _ => trivial) (fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact hP.1))
        (cpaE_noOp MB (Γ := [Rsrc.σ, qTy]) (P := Phdl) (.var (.succ .zero)) rfl (fun _ _ _ => trivial) (fun ρ hP _ => by rcases ρ with _ | ⟨_, _ | ⟨qv, _⟩⟩; have hqv : qv = adaptQVal ((fig8SmCodec ℓ Pt).qenc t) := hP.2.1; subst hqv; exact (hQin t ht).2))
      refine himpl.withValFitsW.conseq (fun _ h => h) (fun _ y _ ⟨⟨hes', htr, hch, hdl, hij, hcr⟩, hvf⟩ => ?_) ((Nat.zero_add _).le.trans (cka_step_arith_le (w := w) (n := n) (q := q) hWin.1 hℓ hke))
      exact ⟨by dsimp only [ReachCore]; rw [hkeEq]; exact hes', implEC_out_to_adaptRVal hWin.2 hPt t y.1 hvf.1 (fun hc hr => ⟨(htr hc hr).1.trans hke, (htr hc hr).2.1, (htr hc hr).2.2⟩) (fun hc hr => ⟨(hch hc hr).1.trans hke, (hch hc hr).2.1, (hch hc hr).2.2⟩) (fun rr t' i' mo' hr hrr => ⟨(hdl rr t' i' mo' hr hrr).1.trans hke, (hdl rr t' i' mo' hr hrr).2.1, (hdl rr t' i' mo' hr hrr).2.2⟩) (fun rr t' i' mo' hr hrr => ⟨(hij rr t' i' mo' hr hrr).1.trans hke, (hij rr t' i' mo' hr hrr).2.1, (hij rr t' i' mo' hr hrr).2.2⟩) hcr⟩
    · intro krem _
      exact (ckaCompilePureAuxRed_finish_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := ckaTargetIface ℓ Pt) idOf _ _ _ Rsrc (Bc := 6) (Pst := fun s => ReachCore krem s) (Qout := fun _ => True)
        (privOutC_finish_sessOK idOf mo.policy (fits_of_le_pow50_q hWin.1 hW (by have : 2 ≤ 2 ^ 50 := (by decide); nlinarith)) (fits_small_of_hw64 hWin.1 (by norm_num)) htStar
          (fun l hl => by have := htlBnd l hl; have : 10 ≤ 2 ^ 50 := (by decide); exact ⟨fits_of_le_pow50_q hWin.1 hW (by nlinarith), fits_of_le_pow50_q hWin.1 hW (by nlinarith)⟩) le_rfl _)).conseq
        (fun _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩) (fun _ _ _ _ => trivial) le_rfl

end PrivPkgs

private theorem cka_priv_mode_fits (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {qep' : ℕ} (hqep' : qep' ≤ q + 5) (i : ℕ) (hi : i ≤ qep' + 1) (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 i) :
    let mo : Mode := ⟨false, tL, i⟩; Fits w mo.tH ∧ Fits w (mo.tH + 1) ∧ Fits w mo.tStar := by
  intro mo; have htlBnd : ∀ l, tL = some l → l + 3 ≤ qep' + 3 := fun l hl => by have := admissible_some_le (hl ▸ htL); omega
  have h10 : 10 ≤ 2 ^ 50 := by decide
  refine ⟨fits_of_le_pow50_q hWin.1 hW ?_, fits_of_le_pow50_q hWin.1 hW ?_, fits_of_le_pow50_q hWin.1 hW (by dsimp only [mo]; nlinarith)⟩
  · dsimp only [mo, Mode.tH, healEpoch]; cases htl : tL with | none => simp | some l => have := htlBnd l htl; simp only; nlinarith
  · dsimp only [mo, Mode.tH, healEpoch]; cases htl : tL with | none => simp only; nlinarith | some l => have := htlBnd l htl; simp only; nlinarith

private theorem cka_hfin {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt) :
    GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin))) (ckaCertAns C K Dh encPt encT decT lam) :=
  cka_gsuppFiniteAll_opCap (capMax := 18 * ℓ + 2 ^ 23) hLawfulPt (sessOpAnsCap_le_primCap ℓ) (by dsimp only [ckaPrngAnsCap]; omega) (sessReSampFn _ _ _ _ _ _ _ _ _ _ _ _ _)

private noncomputable def redCKAPrivProg_fig8SimPkg {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey) {qep' : ℕ} (hqep' : qep' ≤ q + 5) (i : ℕ) (hi : i ≤ qep' + 1) (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 i) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 (redCKAPrivProg (q + 1) B0 1 qep' maxForwardJumps tL i)) := by
  intro B0; let mo : Mode := ⟨false, tL, i⟩
  obtain ⟨hTH0, hTH, htStar⟩ := cka_priv_mode_fits hWin hW hqep' i hi tL htL
  have hfin : GsuppFiniteAll _ _ := cka_hfin (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin hLawfulPt
  have hcq := cka_chal_q_le hWin.1 hWin.2 hfin
  exact ckaPrivProg_fig8SimPkg hWin hℓ hW hPt hfin idOf hqep' i hi tL htL (hsT := ckaHsTy) (hooksCKAC B0 1 mo) (.pair .unit (.var .zero))
    (redCKAPrivProg (q + 1) B0 1 qep' maxForwardJumps tL i) rfl
    ((liftReE_pair (liftReE_unit _) (liftReE_var _ .zero)).conseq (fun _ h => h) (fun ρ _ hp hy => by rcases ρ with _ | ⟨_, _⟩; rw [hy.2]; exact hp.2) le_rfl)
    (fun ke => hook_startSendC_cb hWin hℓ hW hPt hfin idOf mo hTH hTH0 ke) (fun hke => hook_fsSend_cb hWin hℓ hW hPt hfin idOf hke)
    (fun ke => hook_startRecv_cb hWin hℓ hW hPt hfin idOf mo htStar ke) (fun hke => hook_fsRecv_cb hWin hℓ hW hPt hfin idOf hke)
    (fun _ {_} {_} hE ctxE pE oldE newE hh _ hp hold hnew =>
      (ckaCommitC_sessOK idOf B0 1 mo hWin.1 hPt hTH hcq.2.2.2.1 hcq.2.2.2.2 hE ctxE pE oldE newE hh hp (hold.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hnew).conseq (fun _ h => h)
        (fun _ _ _ ⟨hv, _⟩ => ⟨trivial, fun new' hn => by obtain ⟨v0, hv0, hsh⟩ := hv new' hn; exact vpInv_of_sameShape hv0 hsh⟩) (show _ ≤ 55000000 by omega))
    (fun {_} hke {_} {_} hE ctxE pE vpE hh _ hp hvp =>
      (ckaRevealC_sessOK idOf B0 hWin.1 hPt hcq.2.2.2.2 hE ctxE pE vpE hh hp hvp).conseq (fun _ h => h)
        (fun _ _ _ ⟨hps, _⟩ => ⟨trivial, fun st hst => by obtain ⟨vp0, hvp0, hsh⟩ := hps st hst; exact ckaPsOK_of_sameShape hke hvp0 hsh⟩) (show _ ≤ 50000000 by omega))

private noncomputable def redCKAPrivUProg_fig8SimPkg {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey) {qep' : ℕ} (hqep' : qep' ≤ q + 5) (i : ℕ) (hi : i ≤ qep' + 1) (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 i) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 (redCKAPrivUProg (q + 1) B0 1 qep' maxForwardJumps tL i)) := by
  intro B0; let mo : Mode := ⟨false, tL, i⟩
  obtain ⟨hTH0, hTH, htStar⟩ := cka_priv_mode_fits hWin hW hqep' i hi tL htL
  have hfin : GsuppFiniteAll _ _ := cka_hfin (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin hLawfulPt
  have hcq := cka_chal_q_le hWin.1 hWin.2 hfin
  exact ckaPrivProg_fig8SimPkg hWin hℓ hW hPt hfin idOf hqep' i hi tL htL (hsT := ckaUHsTy) (hooksCKAUC B0 1 mo)
    (.pair .unit (.pair (esG (.var .zero)) (.pair (.pair (esH (.var .zero)) .none) (esAbort (.var .zero)))))
    (redCKAPrivUProg (q + 1) B0 1 qep' maxForwardJumps tL i) rfl
    ((liftReE_pair (liftReE_unit _) (liftReE_pair (liftReE_fst (liftReE_var _ .zero)) (liftReE_pair (liftReE_pair (liftReE_fst (liftReE_snd (liftReE_var _ .zero))) (liftReE_none _)) (liftReE_snd (liftReE_snd (liftReE_var _ .zero)))))).conseq (fun _ h => h)
      (fun ρ _ hp hy => by rcases ρ with _ | ⟨_, _⟩; rcases hy with ⟨_, ⟨_, rfl, hg⟩, _⟩; dsimp only [ckaEsInv, EsInv]; rw [hg]; exact ⟨hp.2.1, trivial⟩) (by omega))
    (fun ke => hook_startSendUC_cb hWin hℓ hW hPt hfin idOf mo hTH hTH0 htStar ke) (fun hke => hook_fsSend_cb hWin hℓ hW hPt hfin idOf hke)
    (fun ke => hook_startRecvU_cb hWin hℓ hW hPt hfin idOf mo htStar ke) (fun hke => hook_fsRecv_cb hWin hℓ hW hPt hfin idOf hke)
    (fun _ {_} {_} hE ctxE pE oldE newE hh _ hp hold hnew =>
      (hooksCKAUC_commit_sessOK idOf B0 B0 1 mo hWin.1 hPt hTH hcq.2.2.2.1 hcq.2.2.2.2 hE ctxE pE oldE newE hh hp (hold.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hnew).conseq (fun _ h => h)
        (fun _ _ _ hv => ⟨trivial, fun new' hn => by obtain ⟨v0, hv0, hsh⟩ := hv new' hn; exact vpInv_of_sameShape hv0 hsh⟩) (show _ ≤ 55000000 by omega))
    (fun {_} hke {_} {_} hE ctxE pE vpE hh _ hp hvp =>
      (hooksCKAUC_reveal_sessOK idOf B0 B0 1 mo hWin.1 hPt hcq.2.2.2.2 hE ctxE pE vpE hh hp hvp).conseq (fun _ h => h)
        (fun _ _ _ hps => ⟨trivial, fun st hst => by obtain ⟨vp0, hvp0, hsh⟩ := hps st hst; exact ckaPsOK_of_sameShape hke hvp0 hsh⟩) (show _ ≤ 50000000 by omega))

private noncomputable def bktE {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (idOf : Party → IdentityKey) (B0 : ℕ) {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)} (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t) :=
  cpaE (ℓ := ℓ) (Pt := Pt) (W := CkaG Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (I₁ := ckaSrcIface ℓ Pt) (ckaMB (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf B0) e

private noncomputable def bktC {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (idOf : Party → IdentityKey) (B0 : ℕ) {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaSrcIface ℓ Pt) Γ t) :=
  cpaC (ℓ := ℓ) (Pt := Pt) (W := CkaG Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := ckaTargetIface ℓ Pt) (hw0 := hw0) (I₁ := ckaSrcIface ℓ Pt) (ckaMB (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf B0) c

section BktCombinators
variable {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}
  {idOf : Party → IdentityKey} {B0 : ℕ}

local notation "BSOK" => SessOK w (aEnc ℓ Pt) A Wd
local notation "BE" => bktE (K := K) (decT := decT) hw0 idOf B0
local notation "BC" => bktC (K := K) (decT := decT) hw0 idOf B0
local notation "EnvB" Γ:max => Env (mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)
local notation "MB_b" => ckaMB (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf B0
local notation "OO_b" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0

private theorem bktE_of_cpaE {Γ t} {P : EnvB Γ → Prop} {Q : EnvB Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B} {e : Expr OO_b Γ t} (h : BSOK P (cpaE (hw0 := hw0) MB_b e) Q B) : BSOK P (BE e) Q B := h
private theorem bktC_of_cpaC {Γ t} {P : EnvB Γ → Prop} {Q : EnvB Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B} {c : Comp OO_b (ckaSrcIface ℓ Pt) Γ t} (h : BSOK P (cpaC (hw0 := hw0) MB_b c) Q B) : BSOK P (BC c) Q B := h
private theorem bkt_noOp {Γ t} {P : EnvB Γ → Prop} {Q : EnvB Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} (e : Expr OO_b Γ t)
    (hno : Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK.exprHasNoOps e = true)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MB_b e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((compilePureAuxExpr MB_b e).eval ρ)) : BSOK P (BE e) Q 0 := liftReE_cpa_noOp MB_b e hno hfits hpost
private theorem bkt_ret {Γ t} {P : EnvB Γ → Prop} {Q : EnvB Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B} {e : Expr OO_b Γ t} (he : BSOK P (BE e) Q B) : BSOK P (BC (.ret e)) Q B := cpaC_ret (M := MB_b) he
private theorem bkt_ret_conseq {Γ t} {P : EnvB Γ → Prop} {Qe Q : EnvB Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B B'} {e : Expr OO_b Γ t} (he : BSOK P (BE e) Qe B) (hQ : ∀ ρ y, P ρ → Qe ρ y → Q ρ y) (hB : B ≤ B') : BSOK P (BC (.ret e)) Q B' := (bkt_ret he).conseq (fun _ h => h) hQ hB
private theorem bkt_pair {Γ ta tb} {P : EnvB Γ → Prop} {Qa : EnvB Γ → (mapTy (fSortCKA ℓ Pt) ta).denote → Prop} {Qb : EnvB Γ → (mapTy (fSortCKA ℓ Pt) tb).denote → Prop} {Ba Bb} {a : Expr OO_b Γ ta} {b : Expr OO_b Γ tb}
    (ha : BSOK P (BE a) Qa Ba) (hb : BSOK P (BE b) Qb Bb) : BSOK P (BE (.pair a b)) (fun ρ (z : (mapTy (fSortCKA ℓ Pt) ta).denote × (mapTy (fSortCKA ℓ Pt) tb).denote) => Qa ρ z.1 ∧ Qb ρ z.2) (Ba + Bb) := cpaE_pair (M := MB_b) ha hb
private theorem bkt_let_conseq {Γ a b} {P : EnvB Γ → Prop} {Qa : EnvB Γ → (mapTy (fSortCKA ℓ Pt) a).denote → Prop} {Q : EnvB Γ → (mapTy (fSortCKA ℓ Pt) b).denote → Prop} {Ba Bb B'} {arg : Expr OO_b Γ a} {cb : Comp OO_b (ckaSrcIface ℓ Pt) (a :: Γ) b}
    (ha : BSOK P (BE arg) Qa Ba) (hB : Ba + Bb ≤ B') (hb : BSOK (fun (ρ' : EnvB (a :: Γ)) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (BC cb) (fun (ρ' : EnvB (a :: Γ)) y => Q (envTl ρ') y) Bb) : BSOK P (BC (.bind (.ret arg) cb)) Q B' := cpaC_let_conseq (M := MB_b) ha hB hb
private theorem bkt_bind_conseq {Γ a b} {P : EnvB Γ → Prop} {Qa : EnvB Γ → (mapTy (fSortCKA ℓ Pt) a).denote → Prop} {Q : EnvB Γ → (mapTy (fSortCKA ℓ Pt) b).denote → Prop} {Ba Bb B'} {c : Comp OO_b (ckaSrcIface ℓ Pt) Γ a} {k : Comp OO_b (ckaSrcIface ℓ Pt) (a :: Γ) b}
    (hc : BSOK P (BC c) Qa Ba) (hB : Ba + Bb ≤ B') (hk : BSOK (fun (ρ' : EnvB (a :: Γ)) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (BC k) (fun (ρ' : EnvB (a :: Γ)) y => Q (envTl ρ') y) Bb) : BSOK P (BC (.bind c k)) Q B' := (cpaC_bind (M := MB_b) hc hk).conseq (fun _ h => h) (fun _ _ _ h => h) hB
private theorem bkt_ite_u_conseq {Γ t} {P : EnvB Γ → Prop} {Q : EnvB Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {Bb Bbody B'} {b : Expr OO_b Γ .bool} {ct cf : Comp OO_b (ckaSrcIface ℓ Pt) Γ t}
    (hb : BSOK P (BE b) (fun _ _ => True) Bb) (hB : Bb + Bbody ≤ B') (ht : BSOK P (BC ct) Q Bbody) (hf : BSOK P (BC cf) Q Bbody) : BSOK P (BC (.ite b ct cf)) Q B' := (cpaC_ite_u (M := MB_b) hb ht hf).conseq (fun _ h => h) (fun _ _ _ h => h) hB
private theorem bkt_caseSum_zero {Γ a b t} {P : EnvB Γ → Prop} (Qe : EnvB Γ → (mapTy (fSortCKA ℓ Pt) a).denote ⊕ (mapTy (fSortCKA ℓ Pt) b).denote → Prop)
    (Qa : EnvB Γ → (mapTy (fSortCKA ℓ Pt) a).denote → Prop) (Qb : EnvB Γ → (mapTy (fSortCKA ℓ Pt) b).denote → Prop) {Q : EnvB Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {Bbody}
    {e : Expr OO_b Γ (.sum a b)} {cl : Comp OO_b (ckaSrcIface ℓ Pt) (a :: Γ) t} {cr : Comp OO_b (ckaSrcIface ℓ Pt) (b :: Γ) t}
    (he : BSOK P (BE e) Qe 0) (hInl : ∀ ρ x, P ρ → Qe ρ (.inl x) → Qa ρ x) (hInr : ∀ ρ y, P ρ → Qe ρ (.inr y) → Qb ρ y)
    (hl : BSOK (fun (ρ' : EnvB (a :: Γ)) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (BC cl) (fun (ρ' : EnvB (a :: Γ)) z => Q (envTl ρ') z) Bbody)
    (hr : BSOK (fun (ρ' : EnvB (b :: Γ)) => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) (BC cr) (fun (ρ' : EnvB (b :: Γ)) z => Q (envTl ρ') z) Bbody) : BSOK P (BC (.caseSum e cl cr)) Q Bbody :=
  (cpaC_caseSum (M := MB_b) (Be := 0) (Bbody := Bbody) he hInl hInr hl hr).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bbody).le
private theorem bkt_caseOpt_zero {Γ a t} {P : EnvB Γ → Prop} (Qe : EnvB Γ → Option (mapTy (fSortCKA ℓ Pt) a).denote → Prop)
    (Qa : EnvB Γ → (mapTy (fSortCKA ℓ Pt) a).denote → Prop) {Q : EnvB Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {Bbody}
    {e : Expr OO_b Γ (.opt a)} {cn : Comp OO_b (ckaSrcIface ℓ Pt) Γ t} {cs : Comp OO_b (ckaSrcIface ℓ Pt) (a :: Γ) t}
    (he : BSOK P (BE e) Qe 0) (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x) (hn : BSOK (fun ρ => P ρ ∧ Qe ρ none) (BC cn) Q Bbody)
    (hs : BSOK (fun (ρ' : EnvB (a :: Γ)) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (BC cs) (fun (ρ' : EnvB (a :: Γ)) y => Q (envTl ρ') y) Bbody) : BSOK P (BC (.caseOpt e cn cs)) Q Bbody :=
  (cpaC_caseOpt (M := MB_b) (Be := 0) (Bbody := Bbody) he hSome hn hs).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bbody).le
private theorem cpaMB_noOp {Γ t} {P : EnvB Γ → Prop} {Q : EnvB Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} (e : Expr OO_b Γ t)
    (hno : Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK.exprHasNoOps e = true)
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MB_b e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((compilePureAuxExpr MB_b e).eval ρ)) : BSOK P (cpaE (hw0 := hw0) MB_b e) Q 0 := liftReE_cpa_noOp MB_b e hno hfits hpost
private theorem exprFitsW_orE_of_fits {Γ} {a b : Expr OO_b Γ .bool} {ρ : EnvB Γ}
    (ha : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MB_b a) ρ) (hb : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MB_b b) ρ) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MB_b (orE a b)) ρ := by
  dsimp only [orE, compilePureAuxExpr, exprFitsW]; refine ⟨ha, ?_⟩; cases (compilePureAuxExpr MB_b a).eval ρ <;> [exact hb; exact trivial]
private theorem exprFitsW_ite_of_fits {Γ t} {c : Expr OO_b Γ .bool} {a b : Expr OO_b Γ t} {ρ : EnvB Γ}
    (hc : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MB_b c) ρ) (ha : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MB_b a) ρ) (hb : exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MB_b b) ρ) :
    exprFitsW w (aEnc ℓ Pt) (compilePureAuxExpr MB_b (.ite c a b)) ρ := by
  dsimp only [compilePureAuxExpr, exprFitsW]; refine ⟨hc, ?_⟩; cases (compilePureAuxExpr MB_b c).eval ρ <;> [exact hb; exact ha]
end BktCombinators

section BktArmHelpers

private abbrev bktHdrCtTy : Ty (Fig8CkaSig ℓ Pt) := ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
private abbrev bktPsTy : Ty (Fig8CkaSig ℓ Pt) := ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
private abbrev bktQArm0Ty : Ty (Fig8CkaSig ℓ Pt) := .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
private abbrev bktQArm1Ty : Ty (Fig8CkaSig ℓ Pt) := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
private abbrev bktQArm23Ty : Ty (Fig8CkaSig ℓ Pt) := .prod .bool bktHdrCtTy
private abbrev bktQLLL_Ty : Ty (Fig8CkaSig ℓ Pt) := .sum bktQArm0Ty bktQArm1Ty
private abbrev bktQLL_Ty : Ty (Fig8CkaSig ℓ Pt) := .sum bktQLLL_Ty bktQArm23Ty
private abbrev bktQInlTy : Ty (Fig8CkaSig ℓ Pt) := .sum bktQLL_Ty bktQArm23Ty
private abbrev bktQTy : Ty (Fig8CkaSig ℓ Pt) := .sum bktQInlTy .bool
private abbrev bktTupTy : Ty (Fig8CkaSig ℓ Pt) := .prod ckaEsTy (.prod (.opt .nat) bktQTy)
private abbrev bktROutTy : Ty (Fig8CkaSig ℓ Pt) :=
  .prod (CryptoGames.CKA.ckaSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).R ckaBucketEsTy

private def bktPostOut (qep' ke : ℕ) (y : CSMR ℓ Pt × (mapTy (fSortCKA ℓ Pt) (ckaBucketEsTy : Ty (Fig8CkaSig ℓ Pt))).denote) : Prop :=
  ckaEsInv ckaHsTy qep' (ke + 1) ((q + 1) * (maxForwardJumps + 1)) y.2.1 ∧
    (∀ hc, y.1 = .inl (.inl (.inl (.inl (some hc)))) → hc.1.1 ≤ q ∧ optPtBitsLe 512 hc.1.2 ∧ ckaCtOK hc.2) ∧
    (∀ hc, y.1 = .inl (.inl (.inl (.inr (some hc)))) → hc.1.1 ≤ q ∧ optPtBitsLe 512 hc.1.2 ∧ ckaCtOK hc.2) ∧
    (∀ rr t' i' mo', y.1 = .inl (.inl (.inr (some rr))) → rr = .inr (t', i', mo') → t' ≤ q ∧ i' ≤ (q + 1) * (maxForwardJumps + 1) ∧ ∀ m', mo' = some m' → ckaRrMsgOK ((q + 1) * (maxForwardJumps + 1)) (sessQueryMaxF8 ℓ n / 9) (i', m')) ∧
    (∀ rr t' i' mo', y.1 = .inl (.inr (some rr)) → rr = .inr (t', i', mo') → t' ≤ q ∧ i' ≤ (q + 1) * (maxForwardJumps + 1) ∧ ∀ m', mo' = some m' → ckaRrMsgOK ((q + 1) * (maxForwardJumps + 1)) (sessQueryMaxF8 ℓ n / 9) (i', m')) ∧
    (∀ st, y.1 = .inr (some st) → ckaPsOK q st)

private theorem bkt_mo_tH_fits (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {qep' : ℕ} (hqep' : qep' ≤ q + 5) (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 (qep' + 1)) :
    let mo : Mode := ⟨true, tL, 0⟩
    (∀ l, tL = some l → l + 3 ≤ qep' + 3) ∧ (∀ l, tL = some l → Fits w l ∧ Fits w (l + 3)) ∧ Fits w mo.tH ∧ Fits w (mo.tH + 1) := by
  intro mo; have htlBnd : ∀ l, tL = some l → l + 3 ≤ qep' + 3 := fun l hl => by have := admissible_some_le (hl ▸ htL); omega
  have h10 : 10 ≤ 2 ^ 50 := by decide
  refine ⟨htlBnd, fun l hl => by have := htlBnd l hl; exact ⟨fits_of_le_pow50_q hWin.1 hW (by nlinarith), fits_of_le_pow50_q hWin.1 hW (by nlinarith)⟩,
    fits_of_le_pow50_q hWin.1 hW ?_, fits_of_le_pow50_q hWin.1 hW ?_⟩
  · dsimp only [mo, Mode.tH, healEpoch]; cases htl : tL with | none => simp | some l => have := htlBnd l htl; simp only; nlinarith
  · dsimp only [mo, Mode.tH, healEpoch]; cases htl : tL with | none => simp only; nlinarith | some l => have := htlBnd l htl; simp only; nlinarith

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem ckaVpInv_mono {ke ke' : ℕ} (h : ke ≤ ke') {v : (mapTy (fSortCKA ℓ Pt) ckaVpTy).denote} (hv : ckaVpInv ke v) : ckaVpInv ke' v :=
  hv.mono h (fun _ hx => hx) (fun _ hx => hx) (fun _ hx => hx.trans h) (fun _ hx => hx.trans (Nat.mul_le_mul_right _ h))

section BktArmCtx

variable {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
  (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
    (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin))) (ckaCertAns C K Dh encPt encT decT lam))
  (idOf : Party → IdentityKey) {qep' : ℕ} (hqep' : qep' ≤ q + 5) (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 (qep' + 1)) {ke : ℕ} (hke : ke < q)

local notation "B0_k" => (q + 1) * (maxForwardJumps + 1)
local notation "hw0_k" => pos_of_ramWordWindow hWin
local notation "qc_k" => ckaQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0_k
local notation "SOK_k" => SessOK w (aEnc ℓ Pt) (ckaAnsRe C K Dh encPt encT decT lam hw0_k) (ckaW hWin hfin)
local notation "MB_k" => ckaMB (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf B0_k
local notation "BC_k" => bktC (K := K) (decT := decT) hw0_k idOf B0_k
local notation "E_k" => Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0_k)
local notation "Env_k" Γ:max => Env (mapCtx (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) Γ)

include hPt in
private theorem bkt_ptEq_le (p1 p2 : Pt) (_ : (BitCodec.encode p1).length ≤ 512) (_ : (BitCodec.encode p2).length ≤ 512) :
    (ckaW hWin hfin).q (grpTag C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) .ptEq) (p1, p2) ≤ 3250000 := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by norm_num)
  exact ((primQueryBnd_cka_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0_k hWin.1 hWin.2 hfin hPt768).ok_ptEq (p1, p2)).trans
    (by have := hWin.2; dsimp only [primQueryBnd_cka_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; omega)

include hW hPt hqep' htL in
private theorem bkt_commit_cb {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : Env_k Γh → Prop}
    (hE : E_k Γh ckaHsTy) (ctxE : E_k Γh (cGsTy ckaVpTy)) (pE : E_k Γh .bool) (oldE newE : E_k Γh ckaVpTy)
    (hh : SOK_k Ph (cpaE (hw0 := hw0_k) MB_k hE) (fun _ _ => True) 0)
    (_ : SOK_k Ph (cpaE (hw0 := hw0_k) MB_k ctxE) (fun _ gv => CgsInv (ckaVpInv (ke + 1)) qep' (ke + 1) (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_k gv) 0)
    (hp : SOK_k Ph (cpaE (hw0 := hw0_k) MB_k pE) (fun _ _ => True) 0)
    (hold : SOK_k Ph (cpaE (hw0 := hw0_k) MB_k oldE) (fun _ v => ckaVpInv ke v) 0)
    (hnew : SOK_k Ph (cpaE (hw0 := hw0_k) MB_k newE) (fun _ v => ckaVpInv (ke + 1) v) 0) :
    SOK_k Ph (cpaC (hw0 := hw0_k) MB_k ((hooksCKABucketC B0_k 1 tL).commit hE ctxE pE oldE newE))
      (fun _ y => True ∧ ∀ new', y.1 = some new' → ckaVpInv (ke + 1) new') 55000000 := by
  have hcq := cka_chal_q_le hWin.1 hWin.2 hfin
  obtain ⟨_, _, _, hTH⟩ := bkt_mo_tH_fits hWin hW hqep' tL htL
  exact (ckaCommitC_sessOK idOf B0_k 1 ⟨true, tL, 0⟩ hWin.1 hPt hTH hcq.2.2.2.1 hcq.2.2.2.2 hE ctxE pE oldE newE hh hp
    (hold.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) hnew).conseq (fun _ h => h)
    (fun _ _ _ ⟨hv, _⟩ => ⟨trivial, fun new' hn => by obtain ⟨v0, hv0, hsh⟩ := hv new' hn; exact vpInv_of_sameShape hv0 hsh⟩) (show _ ≤ 55000000 by omega)

include hℓ hW hPt hqep' htL hke in
set_option maxRecDepth 1024 in
private theorem bkt_vSendC_sessOK :
    let Γ_tr0 : List (Ty (Fig8CkaSig ℓ Pt)) := [bktQArm0Ty, bktQArm0Ty, bktQLLL_Ty, bktQLL_Ty, bktQInlTy, bktTupTy, ckaBucketEsTy, bktQTy]
    let Γ_tr1 : List (Ty (Fig8CkaSig ℓ Pt)) := cGsTy ckaVpTy :: Γ_tr0
    let es0E1 : E_k Γ_tr1 ckaEsTy := .fst (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    let p0E1 : E_k Γ_tr1 .bool := .fst (.var (.succ .zero))
    let m0E1 : E_k Γ_tr1 (.base .msg) := .fst (.snd (.var (.succ .zero)))
    let r0E1 : E_k Γ_tr1 (.opt (.base .ccoins)) := .snd (.snd (.var (.succ .zero)))
    ∀ {Ptr1 : Env_k Γ_tr1 → Prop}, (∀ ρ', Ptr1 ρ' → ckaMsgOK (envHd (envTl ρ')).2.1) →
      (∀ ρ', Ptr1 ρ' → CgsInv (ckaVpInv ke) qep' (ke + 1) (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_k (envHd ρ')) →
    SOK_k Ptr1 (BC_k (vSendC (hooksCKABucketC B0_k 1 tL) (esH es0E1) (.var .zero) p0E1 (pGet (cGsSt (.var .zero)) p0E1) m0E1 .none r0E1))
      (fun _ (yh : Option ((mapTy (fSortCKA ℓ Pt) ckaVpTy).denote × CHdrCt ℓ Pt) × (mapTy (fSortCKA ℓ Pt) ckaHsTy).denote) =>
        True ∧ ∀ vp' (ct : CHdrCt ℓ Pt), yh.1 = some (vp', ct) → ckaVpInv (ke + 1) vp' ∧ ct.1.1 ≤ ke + 1 ∧ optPtBitsLe 512 ct.1.2 ∧ ckaCtOK ct.2)
      (110000000 + max (60000 + 20000 + 20000) (ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ))) := by
  intro Γ_tr0 Γ_tr1 es0E1 p0E1 m0E1 r0E1 Ptr1 hPm hPs1
  let mo : Mode := ⟨true, tL, 0⟩; obtain ⟨htlBnd, _, hTH0, hTH⟩ := bkt_mo_tH_fits hWin hW hqep' tL htL
  have hf := cka_engineFits_of_hW hWin hW hqep' hke mo.policy (by dsimp only [mo, Mode.policy]; omega) (fun l hl => htlBnd l hl)
  have hLit := cka_pure_lit_eq_le hWin.1 hWin.2 hfin
  exact bktC_of_cpaC ((vSendC_sessOK (I := ckaTargetIface ℓ Pt) (I₁ := ckaSrcIface ℓ Pt) (sMac := (MB_k).sampMacro) (qMac := (MB_k).queryMacro)
    (ckaMono ckaHsTy) (hooksCKABucketC B0_k 1 tL) hf.hw64 hf.hk (hsMid := fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial)
    hLit.1 hLit.2.1 hLit.2.2.1 (rOK := fun _ => True) (mOK := ckaMsgOK) (pairOK := fun _ => True) (ctOK := ckaCtOK) (Nat.zero_le _)
    (hook_startSendC_cb hWin hℓ hW hPt hfin idOf mo hTH hTH0 ke) (hook_fsSend_cb hWin hℓ hW hPt hfin idOf hke)
    (h := esH es0E1) (ctx := .var .zero) (p := p0E1) (s := pGet (cGsSt (.var .zero)) p0E1) (m := m0E1) (pair := .none) (r := r0E1)
    (cpaMB_noOp _ rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (cpaMB_noOp _ rfl (fun _ _ _ => trivial) (fun ρ' hP _ => by have := hPs1 ρ' hP; rcases ρ' with _ | ⟨_, _⟩; exact this))
    (cpaMB_noOp _ rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (cpaMB_noOp _ rfl (fun _ _ _ => exprFitsW_pGet_eval _ _ _ trivial trivial) (fun ρ' hP _ => by have hs1 := hPs1 ρ' hP; rcases ρ' with _ | ⟨⟨⟨vA, vB⟩, _⟩, _ | ⟨⟨pb, _⟩, _⟩⟩; change Bool at pb; cases pb <;> [exact hs1.1; exact hs1.2.1]))
    (cpaMB_noOp _ rfl (fun _ _ _ => trivial) (fun ρ' hP _ => by have := hPm ρ' hP; rcases ρ' with _ | ⟨_, _ | ⟨⟨_, m0, _⟩, _⟩⟩; exact this))
    (cpaMB_noOp _ rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)) (cpaMB_noOp _ rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))

include hW hqep' tL htL hke in
set_option maxRecDepth 1024 in
private theorem bkt_cRecordE_sessOK :
    let Γ_tr0 : List (Ty (Fig8CkaSig ℓ Pt)) := [bktQArm0Ty, bktQArm0Ty, bktQLLL_Ty, bktQLL_Ty, bktQInlTy, bktTupTy, ckaBucketEsTy, bktQTy]
    let Γ_tr1 : List (Ty (Fig8CkaSig ℓ Pt)) := cGsTy ckaVpTy :: Γ_tr0
    let Γ_tr3 : List (Ty (Fig8CkaSig ℓ Pt)) := .prod ckaVpTy bktHdrCtTy :: .prod (.opt (.prod ckaVpTy bktHdrCtTy)) ckaHsTy :: Γ_tr1
    let s1E3 : E_k Γ_tr3 (cGsTy ckaVpTy) := .var (.succ (.succ .zero))
    let p0E3 : E_k Γ_tr3 .bool := .fst (.var (.succ (.succ (.succ .zero))))
    let m0E3 : E_k Γ_tr3 (.base .msg) := .fst (.snd (.var (.succ (.succ (.succ .zero)))))
    let st'E : E_k Γ_tr3 ckaVpTy := .fst (.var .zero); let ctE : E_k Γ_tr3 bktHdrCtTy := .snd (.var .zero)
    let recE : E_k Γ_tr3 _ := .pair (.pair p0E3 (.pair (pGet (cGsEpoch s1E3) p0E3) (.add (pGet (cGsIdx s1E3) p0E3) (.nat 1)))) (.pair m0E3 ctE)
    ∀ {Ptr3 : Env_k Γ_tr3 → Prop}, (∀ ρ3, Ptr3 ρ3 → ckaVpInv (ke + 1) (envHd ρ3).1) →
      (∀ ρ3, Ptr3 ρ3 → let ct : CHdrCt ℓ Pt := (envHd ρ3).2; ct.1.1 ≤ ke + 1 ∧ optPtBitsLe 512 ct.1.2 ∧ ckaCtOK ct.2) →
      (∀ ρ3, Ptr3 ρ3 → let s1 : (mapTy (fSortCKA ℓ Pt) (cGsTy ckaVpTy)).denote := envHd (envTl (envTl ρ3))
        CgsInv (ckaVpInv ke) qep' (ke + 1) (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_k s1 ∧ s1.2.2.2.2.1.1 ≤ ke ∧ s1.2.2.2.2.1.2 ≤ ke ∧
          s1.2.2.2.2.2.2.1.length ≤ ke ∧ (∀ r ∈ s1.2.2.2.2.2.2.1, RecInv qep' ke (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 r) ∧ s1.2.2.2.2.2.2.2.1.length ≤ ke) →
      (∀ ρ3, Ptr3 ρ3 → ckaMsgOK (envHd (envTl (envTl (envTl ρ3)))).2.1) →
    SOK_k Ptr3 (cpaE (hw0 := hw0_k) MB_k (cRecordE (q + 1) 3 s1E3 p0E3 st'E recE (.bool false)))
      (fun _ g' => CgsInv (ckaVpInv (ke + 1)) qep' (ke + 1) (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_k g') 0 := by
  intro Γ_tr0 Γ_tr1 Γ_tr3 s1E3 p0E3 m0E3 st'E ctE recE Ptr3 hst hct0 hs10 hm00
  let mo : Mode := ⟨true, tL, 0⟩; obtain ⟨htlBnd, _, _, _⟩ := bkt_mo_tH_fits hWin hW hqep' tL htL
  have hf := cka_engineFits_of_hW hWin hW hqep' hke mo.policy (by dsimp only [mo, Mode.policy]; omega) (fun l hl => htlBnd l hl)
  have h1Fit : Fits w 1 := fits_small_of_hw64 hWin.1 (by norm_num)
  have hRecE : SOK_k Ptr3 (cpaE (hw0 := hw0_k) MB_k recE) (fun _ rv => RecInv qep' (ke + 1) (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 rv) 0 :=
    cpaMB_noOp recE rfl
      (fun ρ3 hP _ => by
        have hs1 := hs10 ρ3 hP; rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨s1, _ | ⟨⟨pb, _⟩, _⟩⟩⟩⟩
        refine ⟨⟨trivial, exprFitsW_pGet_eval _ _ _ trivial trivial, exprFitsW_pGet_eval _ _ _ trivial trivial, h1Fit, ?_⟩, trivial, trivial⟩
        change Bool at pb; cases pb <;> [exact lt_of_le_of_lt (Nat.add_le_add_right hs1.2.1 1) hf.hk; exact lt_of_le_of_lt (Nat.add_le_add_right hs1.2.2.1 1) hf.hk])
      (fun ρ3 hP _ => by
        have hs1 := hs10 ρ3 hP; have hm0 := hm00 ρ3 hP; have hct := hct0 ρ3 hP
        rcases ρ3 with _ | ⟨⟨_, ct⟩, _ | ⟨_, _ | ⟨s1, _ | ⟨⟨pb, m0, _⟩, _⟩⟩⟩⟩; change Bool at pb
        refine ⟨by cases pb <;> [exact hs1.1.2.2.1; exact hs1.1.2.2.2.1], by cases pb <;> [exact Nat.succ_le_succ hs1.2.1; exact Nat.succ_le_succ hs1.2.2.1], hm0.1, hm0.2, hct.2.1, hct.2.2⟩)
  exact (cRecordE_sessOK (vpOK := ckaVpInv (ke + 1)) (L := q + 1) (Δ := 3) (qep := qep') (k := ke) (rawCap := sessOpByteCap ℓ) (mCap := sessSendByteCap ℓ) (ptCap := 512) (Bmax := B0_k) hf.hk hf.hEpΔ
    (cpaMB_noOp s1E3 rfl (fun _ _ _ => trivial) (fun ρ3 hP _ => by have hs1 := hs10 ρ3 hP; rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨s1, _⟩⟩⟩; exact ⟨hs1.1.mono_vp (fun _ hv => ckaVpInv_mono (Nat.le_succ ke) hv) le_rfl, hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2⟩))
    (cpaMB_noOp p0E3 rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
    (cpaMB_noOp st'E rfl (fun _ _ _ => trivial) (fun ρ3 hP _ => by have := hst ρ3 hP; rcases ρ3 with _ | ⟨⟨_, _⟩, _⟩; exact this))
    hRecE (cpaMB_noOp (.bool false) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))).conseq (fun _ h => h) (fun _ _ _ h => h) le_rfl

include hℓ hW hPt hqep' htL hke in
set_option maxRecDepth 1024 in
private theorem bkt_deliverEC_sessOK :
    let Γ_dl : List (Ty (Fig8CkaSig ℓ Pt)) := [bktQArm23Ty, bktQLL_Ty, bktQInlTy, bktTupTy, ckaBucketEsTy, bktQTy]
    let esE : E_k Γ_dl ckaEsTy := .fst (.var (.succ (.succ (.succ .zero))))
    let argE : E_k Γ_dl bktQArm23Ty := .var .zero
    ∀ {Pdl : Env_k Γ_dl → Prop}, (∀ ρ', Pdl ρ' → ckaEsInv ckaHsTy qep' ke B0_k (envHd (envTl (envTl (envTl ρ')))).1) →
      (∀ ρ', Pdl ρ' → let x : (mapTy (fSortCKA ℓ Pt) bktQArm23Ty).denote := envHd ρ'; optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9) →
    SOK_k Pdl (BC_k (deliverEC (hooksCKABucketC B0_k 1 tL) (q + 1) maxForwardJumps (bucketAuthCfgEC 1 tL) esE argE))
      (fun _ y => ckaEsInv ckaHsTy qep' (ke + 1) B0_k y.2 ∧ ∀ rr, y.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') → t' ≤ ke + 1 ∧ i' ≤ B0_k ∧ ∀ m', mo' = some m' → ckaRrMsgOK B0_k (sessQueryMaxF8 ℓ n / 9) (i', m'))
      (ke * (3250000 + 45000000 + 20000 + 20000) + 25550000 + ckaBfsRecvOpCap ℓ w (sessQueryMaxF8 ℓ n / 9) + 55000000 + (20000 + 95000000 + 20000 + 95000000 + (130 * ℓ + 20000))) := by
  intro Γ_dl esE argE Pdl hes harg; have hio := cka_fits_io_bundle (qep := qep) hWin hℓ hW
  let mo : Mode := ⟨true, tL, 0⟩; obtain ⟨htlBnd, htlFits, _, _⟩ := bkt_mo_tH_fits hWin hW hqep' tL htL
  have hf := cka_engineFits_of_hW hWin hW hqep' hke mo.policy (by dsimp only [mo, Mode.policy]; omega) (fun l hl => htlBnd l hl)
  have hLit := cka_pure_lit_eq_le hWin.1 hWin.2 hfin
  exact bktC_of_cpaC ((deliverEC_sessOK (I := ckaTargetIface ℓ Pt) (I₁ := ckaSrcIface ℓ Pt) (sMac := (MB_k).sampMacro) (qMac := (MB_k).queryMacro)
    (ckaMono ckaHsTy) (hooksCKABucketC B0_k 1 tL) (bucketAuthCfgEC 1 tL) hf (by have : B0_k = (q + 1) * (maxForwardJumps + 1) := rfl; nlinarith)
    hio.2.2.2.2.1 hio.2.2.2.2.2.1 hio.2.2.2.2.2.2 (bkt_ptEq_le hWin hPt hfin)
    (fun x y hx' _ => cka_pure_bytesEq_left_le hWin.1 hWin.2 hfin hℓ x y hx') hLit.2.2.2.1 hLit.2.2.2.2.1 hLit.2.2.2.2.2.1
    (fun x y _ hy' => cka_pure_bytesEq_right_le hWin.1 hWin.2 hfin hℓ x y hy') hLit.2.2.2.2.1
    (fun x y _ hy' => cka_pure_bytesEq_right_le hWin.1 hWin.2 hfin hℓ x y hy') hLit.2.2.2.2.2.2
    (rrMsgOK := ckaRrMsgOK B0_k (sessQueryMaxF8 ℓ n / 9)) (fun _ _ hrr => ⟨hrr.1, (Nat.le_add_right _ _).trans hrr.2, (Nat.le_add_left _ _).trans hrr.2⟩)
    (hook_startRecvBucket_cb hWin hℓ hW hPt hfin idOf tL (fun l hl => (htlFits l hl).2) ke)
    (hook_fsRecv_cb hWin hℓ hW hPt hfin idOf hke) (bkt_commit_cb hWin hW hPt hfin idOf hqep' tL htL) (Bes := 0) (Barg := 0) (es := esE) (arg := argE)
    (cpaMB_noOp _ rfl (fun _ _ _ => trivial) (fun ρ' hP _ => by have := hes ρ' hP; rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact this))
    (cpaMB_noOp _ rfl (fun _ _ _ => trivial) (fun ρ' hP _ => by have := harg ρ' hP; rcases ρ' with _ | ⟨_, _⟩; exact this))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))

include hℓ hW hPt hqep' htL hke in
set_option maxRecDepth 1024 in
private theorem bkt_injectEC_sessOK :
    let Γ_ij : List (Ty (Fig8CkaSig ℓ Pt)) := [bktQArm23Ty, bktQInlTy, bktTupTy, ckaBucketEsTy, bktQTy]
    let esE : E_k Γ_ij ckaEsTy := .fst (.var (.succ (.succ .zero))); let argE : E_k Γ_ij bktQArm23Ty := .var .zero
    ∀ {Pij : Env_k Γ_ij → Prop}, (∀ ρ', Pij ρ' → ckaEsInv ckaHsTy qep' ke B0_k (envHd (envTl (envTl ρ'))).1) →
      (∀ ρ', Pij ρ' → let x : (mapTy (fSortCKA ℓ Pt) bktQArm23Ty).denote := envHd ρ'; optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9) →
    SOK_k Pij (BC_k (injectEC (hooksCKABucketC B0_k 1 tL) (q + 1) 3 qep' (bucketAuthCfgEC 1 tL) esE argE))
      (fun _ y => ckaEsInv ckaHsTy qep' (ke + 1) B0_k y.2 ∧ ∀ rr, y.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') → t' ≤ ke + 1 ∧ i' ≤ B0_k ∧ ∀ m', mo' = some m' → ckaRrMsgOK B0_k (sessQueryMaxF8 ℓ n / 9) (i', m'))
      (ke * (3250000 + 45000000 + 20000 + 20000) + 25550000 + ckaBfsRecvOpCap ℓ w (sessQueryMaxF8 ℓ n / 9) + 55000000) := by
  intro Γ_ij esE argE Pij hes harg; have hio := cka_fits_io_bundle (qep := qep) hWin hℓ hW
  let mo : Mode := ⟨true, tL, 0⟩; obtain ⟨htlBnd, htlFits, _, _⟩ := bkt_mo_tH_fits hWin hW hqep' tL htL
  have hf := cka_engineFits_of_hW hWin hW hqep' hke mo.policy (by dsimp only [mo, Mode.policy]; omega) (fun l hl => htlBnd l hl)
  have hLit := cka_pure_lit_eq_le hWin.1 hWin.2 hfin
  exact bktC_of_cpaC ((injectEC_sessOK (I := ckaTargetIface ℓ Pt) (I₁ := ckaSrcIface ℓ Pt) (sMac := (MB_k).sampMacro) (qMac := (MB_k).queryMacro)
    (ckaMono ckaHsTy) (hooksCKABucketC B0_k 1 tL) (bucketAuthCfgEC 1 tL) hf hio.2.2.2.2.1 (bkt_ptEq_le hWin hPt hfin)
    (fun x y hx' _ => cka_pure_bytesEq_left_le hWin.1 hWin.2 hfin hℓ x y hx') hLit.2.2.2.1 hLit.2.2.2.2.1
    (rrMsgOK := ckaRrMsgOK B0_k (sessQueryMaxF8 ℓ n / 9)) (fun _ _ hrr => ⟨hrr.1, (Nat.le_add_right _ _).trans hrr.2, (Nat.le_add_left _ _).trans hrr.2⟩)
    (fun _ he => validGuessE_optNatLit_sessOK (I := ckaTargetIface ℓ Pt) (I₁ := ckaSrcIface ℓ Pt) (sMac := (MB_k).sampMacro) (qMac := (MB_k).queryMacro) 3 tL hf.fits_Δ (fun l hl => (htlFits l hl).2) he)
    (hook_startRecvBucket_cb hWin hℓ hW hPt hfin idOf tL (fun l hl => (htlFits l hl).2) ke)
    (hook_fsRecv_cb hWin hℓ hW hPt hfin idOf hke) (bkt_commit_cb hWin hW hPt hfin idOf hqep' tL htL) (Bes := 0) (Barg := 0) (es := esE) (arg := argE)
    (cpaMB_noOp _ rfl (fun _ _ _ => trivial) (fun ρ' hP _ => by have := hes ρ' hP; rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact this))
    (cpaMB_noOp _ rfl (fun _ _ _ => trivial) (fun ρ' hP _ => by have := harg ρ' hP; rcases ρ' with _ | ⟨_, _⟩; exact this))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))

include hW hqep' tL htL hke in
set_option maxRecDepth 1024 in
private theorem bkt_cAfterCorrE_sessOK :
    let Γ_cr0 : List (Ty (Fig8CkaSig ℓ Pt)) := [.bool, bktTupTy, ckaBucketEsTy, bktQTy]
    let Γ_cr2 : List (Ty (Fig8CkaSig ℓ Pt)) := bktPsTy :: .prod (.opt bktPsTy) ckaHsTy :: Γ_cr0
    let es0E2 : E_k Γ_cr2 ckaEsTy := .fst (.var (.succ (.succ (.succ .zero)))); let p0E2 : E_k Γ_cr2 .bool := .var (.succ (.succ .zero))
    ∀ {Pcr2 : Env_k Γ_cr2 → Prop}, (∀ ρ', Pcr2 ρ' → CgsInv (ckaVpInv ke) qep' ke (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_k (envHd (envTl (envTl (envTl ρ')))).1.1) →
    SOK_k Pcr2 (cpaE (hw0 := hw0_k) MB_k (cAfterCorrE (q + 1) (esG es0E2) p0E2))
      (fun _ g' => CgsInv (ckaVpInv (ke + 1)) qep' (ke + 1) (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_k g') 0 := by
  intro Γ_cr0 Γ_cr2 es0E2 p0E2 Pcr2 hs0
  let mo : Mode := ⟨true, tL, 0⟩; obtain ⟨htlBnd, _, _, _⟩ := bkt_mo_tH_fits hWin hW hqep' tL htL
  have hf := cka_engineFits_of_hW hWin hW hqep' hke mo.policy (by dsimp only [mo, Mode.policy]; omega) (fun l hl => htlBnd l hl)
  exact (cAfterCorrE_sessOK (vpOK := ckaVpInv ke) (L := q + 1) (qep := qep') (k := ke) (rawCap := sessOpByteCap ℓ) (mCap := sessSendByteCap ℓ) (ptCap := 512) (Bmax := B0_k) hf.fits_L hf.hk
    (cpaMB_noOp (esG es0E2) rfl (fun _ _ _ => trivial) (fun ρ' hP _ => by have := hs0 ρ' hP; rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact this))
    (cpaMB_noOp p0E2 rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))).conseq (fun _ h => h) (fun _ _ _ hg' => hg'.mono_vp (fun _ hv => ckaVpInv_mono (Nat.le_succ ke) hv) le_rfl) (by omega)

include hW hPt hqep' tL htL hke in
set_option maxRecDepth 1024 in
private theorem bkt_arm4_cr_sessOK {Bmax5 : ℕ} (hBcrLe : 50000000 ≤ Bmax5) :
    let Γ_cr0 : List (Ty (Fig8CkaSig ℓ Pt)) := [.bool, bktTupTy, ckaBucketEsTy, bktQTy]
    let es0E : E_k Γ_cr0 ckaEsTy := .fst (.var (.succ .zero)); let win0E : E_k Γ_cr0 (.opt .nat) := .fst (.snd (.var (.succ .zero)))
    let s0E : E_k Γ_cr0 (cGsTy ckaVpTy) := esG es0E; let p0E : E_k Γ_cr0 .bool := .var .zero
    ∀ {Pcr0 : Env_k Γ_cr0 → Prop}, (∀ ρ', Pcr0 ρ' → ckaEsInv ckaHsTy qep' ke B0_k (envHd (envTl ρ')).1) →
    SOK_k Pcr0 (BC_k (.ite (orE (esAbort es0E) (orE (cGsWin s0E) (.not (cCorrAllowedE (q + 1) s0E p0E)))) (.ret (.pair (.inr .none) (.pair es0E win0E)))
      (.bind (ckaRevealC (esH es0E) s0E p0E (pGet (cGsSt s0E) p0E)) (.caseOpt (.fst (.var .zero))
        (.ret (.pair (.inr .none) (.pair (esMk (esG (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)) (.bool true)) (.fst (.snd (.var (.succ (.succ .zero))))))))
        (.ret (.pair (.inr (.some (.var .zero))) (.pair (esMk (cAfterCorrE (q + 1) (esG (.fst (.var (.succ (.succ (.succ .zero)))))) (.var (.succ (.succ .zero)))) (.snd (.var (.succ .zero))) (esAbort (.fst (.var (.succ (.succ (.succ .zero))))))) (.fst (.snd (.var (.succ (.succ (.succ .zero)))))))))))))
      (fun (_ : Env_k Γ_cr0) (y : (mapTy (fSortCKA ℓ Pt) bktROutTy).denote) => bktPostOut (n := n) (q := q) qep' ke y) Bmax5 := by
  intro Γ_cr0 es0E win0E s0E p0E Pcr0 hes0; have hcq := cka_chal_q_le hWin.1 hWin.2 hfin
  let mo : Mode := ⟨true, tL, 0⟩; obtain ⟨htlBnd, _, _, _⟩ := bkt_mo_tH_fits hWin hW hqep' tL htL
  have hf := cka_engineFits_of_hW hWin hW hqep' hke mo.policy (by dsimp only [mo, Mode.policy]; omega) (fun l hl => htlBnd l hl)
  refine bkt_ite_u_conseq (Bb := 0) (Bbody := 50000000) ?_ ((Nat.zero_add 50000000).le.trans hBcrLe)
    (bkt_ret_conseq (bkt_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ' hP _ => by have he := hes0 ρ' hP; rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact ⟨he.mono (ckaMono ckaHsTy) (Nat.le_succ ke), fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩)) (fun _ _ _ h => h) (Nat.zero_le _)) ?_
  · dsimp only [bktE, cpaE, ckaMB, mkCkaBundle, orE, compilePureAuxExpr]
    exact (liftReE_ite (Qc := fun _ _ => True) (Q := fun _ _ => True) (Bc := 0) (Bbody := 0)
      (cpaMB_noOp (esAbort es0E) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)) ((liftReE_bool (fun _ => True) true).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
      ((liftReE_ite (Qc := fun _ _ => True) (Q := fun _ _ => True) (Bc := 0) (Bbody := 0)
        (cpaMB_noOp (cGsWin s0E) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)) ((liftReE_bool (fun _ => True) true).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)
        ((liftReE_not ((cCorrAllowedE_sessOK (q + 1) hf.fits_L (cpaMB_noOp (P := fun _ => True) s0E rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)) (cpaMB_noOp (P := fun _ => True) p0E rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)).conseq (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  · have hRev : SOK_k Pcr0 (BC_k (ckaRevealC (esH es0E) s0E p0E (pGet (cGsSt s0E) p0E))) (fun _ (yh : Option (CPS ℓ Pt) × (mapTy (fSortCKA ℓ Pt) ckaHsTy).denote) => ∀ ps, yh.1 = some ps → ckaPsOK q ps) 50000000 :=
      bktC_of_cpaC ((ckaRevealC_sessOK idOf B0_k hWin.1 hPt hcq.2.2.2.2 (esH es0E) s0E p0E (pGet (cGsSt s0E) p0E)
        (cpaMB_noOp (P := Pcr0) (Q := fun _ _ => True) (esH es0E) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        (cpaMB_noOp (P := Pcr0) p0E rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        (cpaMB_noOp (P := Pcr0) (Q := fun _ v => ckaVpInv ke v) (pGet (cGsSt s0E) p0E) rfl (fun _ _ _ => exprFitsW_pGet_eval _ _ _ trivial trivial)
          (fun ρ' hP _ => by have he := hes0 ρ' hP; rcases ρ' with _ | ⟨pb, _ | ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩⟩; change Bool at pb; cases pb <;> [exact he.1.1; exact he.1.2.1]))).conseq
        (fun _ h => h) (fun _ _ _ ⟨hps, _⟩ ps hpsEq => by obtain ⟨vp0, hvp0, hsh⟩ := hps ps hpsEq; exact ckaPsOK_of_sameShape hke hvp0 hsh) (by omega))
    refine bkt_bind_conseq (Ba := 50000000) (Bb := 0) hRev (Nat.add_zero 50000000).le ?_
    refine bkt_caseOpt_zero (ℓ := ℓ) (Pt := Pt) (a := bktPsTy) (fun _ (o : Option (CPS ℓ Pt)) => ∀ st, o = some st → ckaPsOK q st) (fun _ (st : CPS ℓ Pt) => ckaPsOK q st)
      (bkt_noOp _ rfl (fun _ _ _ => trivial) (fun ρ' hP _ st hEq => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hP.2 st hEq)) (fun _ _ _ h => h _ rfl)
      (bkt_ret (bkt_noOp _ rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩) (fun ρ' hP _ => by have he := (hes0 (envTl ρ') hP.1.1).mono (ckaMono ckaHsTy) (Nat.le_succ ke); rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact ⟨⟨he.1, trivial⟩, fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩))) ?_
    let Γ_cr2 : List (Ty (Fig8CkaSig ℓ Pt)) := bktPsTy :: .prod (.opt bktPsTy) ckaHsTy :: Γ_cr0
    let es0E2 : E_k Γ_cr2 ckaEsTy := .fst (.var (.succ (.succ (.succ .zero)))); let win0E2 : E_k Γ_cr2 (.opt .nat) := .fst (.snd (.var (.succ (.succ (.succ .zero)))))
    exact bkt_ret_conseq (bkt_pair (bkt_noOp (Q := fun _ (o : CSMR ℓ Pt) => ∃ st, o = .inr (some st) ∧ ckaPsOK q st) (.inr (.some (.var .zero))) rfl (fun _ _ _ => trivial) (fun ρ' hP _ => by rcases ρ' with _ | ⟨stOut, _⟩; exact ⟨stOut, rfl, hP.2⟩))
      (bkt_pair (bktE_of_cpaE (esMk_sessOK (bkt_cAfterCorrE_sessOK hWin hW hfin idOf hqep' tL htL hke (fun ρ' hP => (hes0 (envTl (envTl ρ')) hP.1.1).1))
        (cpaMB_noOp (Q := fun _ _ => True) (.snd (.var (.succ .zero))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)) (cpaMB_noOp (Q := fun _ _ => True) (esAbort es0E2) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))))
        (bkt_noOp (Q := fun _ _ => True) win0E2 rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))))
      (fun _ ⟨o, es', _⟩ _ ⟨⟨st, hEq0, hst⟩, ⟨hes1, _, _⟩, _⟩ => by dsimp only at hEq0; subst hEq0; exact ⟨⟨hes1, trivial⟩, fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ hEq => by cases hEq; exact hst⟩) (by omega)

include hℓ hW hPt hqep' htL hke in
set_option maxRecDepth 1024 in
private theorem bkt_handle_sessOK (t : (Fig8G Pt ℓ).Domain) (ht : fig8QinOf Pt ℓ w n t) :
    SOK_k (fun (ρ : Env_k [ckaBucketEsTy, bktQTy]) => ckaEsInv ckaHsTy qep' ke B0_k (envHd ρ).1 ∧ envHd (envTl ρ) = adaptQVal ((fig8SmCodec ℓ Pt).qenc t) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
      (BC_k (redCKAAuthBucketProg (q + 1) B0_k 1 qep' maxForwardJumps tL).handle)
      (fun (_ : Env_k [ckaBucketEsTy, bktQTy]) (y : (mapTy (fSortCKA ℓ Pt) bktROutTy).denote) => bktPostOut (n := n) (q := q) qep' ke y) (ckaStepBudget ℓ n q) := by
  have hQin := ckaQOk_of_fig8QinOf hWin.1 hℓ hW hPt t ht
  let mo : Mode := ⟨true, tL, 0⟩; obtain ⟨htlBnd, _, _, _⟩ := bkt_mo_tH_fits hWin hW hqep' tL htL
  have hf := cka_engineFits_of_hW hWin hW hqep' hke mo.policy (by dsimp only [mo, Mode.policy]; omega) (fun l hl => htlBnd l hl)
  let Bsend := ckaBfsSendOpCap ℓ (sessSendByteCap ℓ) (sessSendByteCap ℓ); let Brecv := ckaBfsRecvOpCap ℓ w (sessQueryMaxF8 ℓ n / 9)
  let Btr := 110000000 + max (60000 + 20000 + 20000) Bsend
  let Bdl := ke * (3250000 + 45000000 + 20000 + 20000) + 25550000 + Brecv + 55000000 + (20000 + 95000000 + 20000 + 95000000 + (130 * ℓ + 20000))
  let Bij := ke * (3250000 + 45000000 + 20000 + 20000) + 25550000 + Brecv + 55000000
  let Bmax5 := max Btr (max Btr (max Bdl (max Bij 50000000)))
  have hBmax5 : Bmax5 ≤ ckaStepBudget ℓ n q := cka_step_arith_le (w := w) (n := n) (q := q) hWin.1 hℓ hke
  dsimp only [redCKAAuthBucketProg]
  refine bkt_let_conseq (ℓ := ℓ) (Pt := Pt) (a := bktTupTy) (Ba := 0) (Bb := Bmax5) (Qa := fun _ tup => ckaEsInv ckaHsTy qep' ke B0_k tup.1 ∧ tup.2.2 = adaptQVal ((fig8SmCodec ℓ Pt).qenc t))
    (bkt_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ hP _ => by rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; exact ⟨hP.1, hP.2.1⟩)) ((Nat.zero_add Bmax5).le.trans hBmax5) ?_
  have hQarm := hQin.2
  refine bkt_caseSum_zero (ℓ := ℓ) (Pt := Pt) (a := bktQInlTy) (b := .bool) (fun _ q0 => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = q0) (fun _ qL => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl qL) (fun _ _ => True)
    (bkt_noOp _ rfl (fun _ _ _ => trivial) (fun ρ hP _ => by rcases ρ with _ | ⟨⟨_, _, _⟩, _⟩; exact hP.2.2.symm)) (fun _ _ _ h => h) (fun _ _ _ _ => trivial) ?_ ?_
  · refine bkt_caseSum_zero (ℓ := ℓ) (Pt := Pt) (a := bktQLL_Ty) (b := bktQArm23Ty) (fun _ qL => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl qL) (fun _ qLL => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl qLL))
      (fun _ x => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9) (bkt_noOp _ rfl (fun _ _ _ => trivial) (fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact hP.2)) (fun _ _ _ h => h) (fun _ _ _ h => by dsimp only at hQarm; rw [h] at hQarm; exact hQarm) ?_ ?_
    · refine bkt_caseSum_zero (ℓ := ℓ) (Pt := Pt) (a := bktQLLL_Ty) (b := bktQArm23Ty) (fun _ qLL => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl qLL)) (fun _ qLLL => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl (.inl qLLL)))
        (fun _ x => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n / 9) (bkt_noOp _ rfl (fun _ _ _ => trivial) (fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact hP.2)) (fun _ _ _ h => h) (fun _ _ _ h => by dsimp only at hQarm; rw [h] at hQarm; exact hQarm) ?_ ?_
      · refine bkt_caseSum_zero (ℓ := ℓ) (Pt := Pt) (a := bktQArm0Ty) (b := bktQArm1Ty) (fun _ qLLL => adaptQVal ((fig8SmCodec ℓ Pt).qenc t) = .inl (.inl (.inl qLLL))) (fun _ x => ckaMsgOK x.2.1) (fun _ _ => True)
          (bkt_noOp _ rfl (fun _ _ _ => trivial) (fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact hP.2)) (fun _ _ _ h => by dsimp only at hQarm; rw [h] at hQarm; exact hQarm.1) (fun _ _ _ _ => trivial) ?_ ?_
        · refine bkt_let_conseq (ℓ := ℓ) (Pt := Pt) (a := bktQArm0Ty) (Ba := 0) (Bb := Btr) (Qa := fun _ x => ckaMsgOK x.2.1)
            (bkt_noOp _ rfl (fun _ _ _ => trivial) (fun ρ hP _ => by rcases ρ with _ | ⟨_, _⟩; exact hP.2)) ((Nat.zero_add Btr).le.trans (le_max_left _ _)) ?_
          let Γ_tr0 : List (Ty (Fig8CkaSig ℓ Pt)) := [bktQArm0Ty, bktQArm0Ty, bktQLLL_Ty, bktQLL_Ty, bktQInlTy, bktTupTy, ckaBucketEsTy, bktQTy]
          let es0E : E_k Γ_tr0 ckaEsTy := .fst (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
          let win0E : E_k Γ_tr0 (.opt .nat) := .fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
          let p0E : E_k Γ_tr0 .bool := .fst (.var .zero); let r0E : E_k Γ_tr0 (.opt (.base .ccoins)) := .snd (.snd (.var .zero))
          have hRetNone0 : ∀ {Px : Env_k Γ_tr0 → Prop}, (∀ ρ', Px ρ' → ckaEsInv ckaHsTy qep' ke B0_k ((compilePureAuxExpr MB_k es0E).eval ρ')) →
              SOK_k Px (BC_k (.ret (t := bktROutTy) (.pair (.inl (.inl (.inl (.inl .none)))) (.pair es0E win0E)))) (fun (_ : Env _) (y : (mapTy (fSortCKA ℓ Pt) bktROutTy).denote) => bktPostOut (n := n) (q := q) qep' ke y) Btr := fun hPx =>
            bkt_ret_conseq (bkt_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ' hP _ => ⟨(hPx ρ' hP).mono (ckaMono ckaHsTy) (Nat.le_succ ke), fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩)) (fun _ _ _ h => h) (Nat.zero_le _)
          refine bkt_ite_u_conseq (Bb := 0) (Bbody := Btr) (bkt_noOp _ rfl (fun _ _ _ => exprFitsW_orE_of_fits trivial trivial) (fun _ _ _ => trivial)) (Nat.zero_add Btr).le
            (hRetNone0 fun ρ' hP => by rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩⟩; exact hP.1.1.1.1.1.2.1) ?_
          refine bkt_caseOpt_zero (ℓ := ℓ) (Pt := Pt) (a := cGsTy ckaVpTy) _
            (fun _ (s1 : (mapTy (fSortCKA ℓ Pt) (cGsTy ckaVpTy)).denote) => CgsInv (ckaVpInv ke) qep' (ke + 1) (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 B0_k s1 ∧ s1.2.2.2.2.1.1 ≤ ke ∧ s1.2.2.2.2.1.2 ≤ ke ∧ s1.2.2.2.2.2.2.1.length ≤ ke ∧ (∀ r ∈ s1.2.2.2.2.2.2.1, RecInv qep' ke (sessOpByteCap ℓ) (sessSendByteCap ℓ) 512 r) ∧ s1.2.2.2.2.2.2.2.1.length ≤ ke ∧ s1.2.2.2.2.2.2.2.2.2.2.2.length ≤ ke)
            (bktE_of_cpaE (cEpMgmtE_sessOK (vpOK := ckaVpInv ke) (Δ := 3) (qep := qep') (k := ke) (rawCap := sessOpByteCap ℓ) (mCap := sessSendByteCap ℓ) (ptCap := 512) (Bmax := B0_k) hf.hw64 hf.hk hf.hEpΔ (s := esG es0E) (p := p0E) (bad := isSomeE r0E)
              (cpaMB_noOp _ rfl (fun _ _ _ => trivial) (fun ρ' hP _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩⟩; exact hP.1.1.1.1.1.2.1.1))
              (cpaMB_noOp _ rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
              (cpaMB_noOp _ rfl (fun ρ' _ _ => by rcases ρ' with _ | ⟨⟨_, _, r0⟩, _⟩; refine ⟨trivial, ?_⟩; cases r0 <;> exact trivial) (fun _ _ _ => trivial)))) (fun _ _ _ h => h _ rfl)
            (hRetNone0 fun ρ' hP => by rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩⟩; exact hP.1.1.1.1.1.1.2.1) ?_
          refine bkt_bind_conseq (Ba := Btr) (Bb := 0) (bkt_vSendC_sessOK hWin hℓ hW hPt hfin idOf hqep' tL htL hke (fun _ hP => hP.1.2) (fun _ hP => hP.2.1)) (Nat.add_zero Btr).le ?_
          refine bkt_caseOpt_zero (ℓ := ℓ) (Pt := Pt) (a := .prod ckaVpTy bktHdrCtTy)
            (fun _ res => ∀ vp' (ct : CHdrCt ℓ Pt), res = some (vp', ct) → ckaVpInv (ke + 1) vp' ∧ ct.1.1 ≤ ke + 1 ∧ optPtBitsLe 512 ct.1.2 ∧ ckaCtOK ct.2)
            (fun _ p => ckaVpInv (ke + 1) p.1 ∧ p.2.1.1 ≤ ke + 1 ∧ optPtBitsLe 512 p.2.1.2 ∧ ckaCtOK p.2.2)
            (bkt_noOp _ rfl (fun _ _ _ => trivial) (fun ρ' hP _ vp' ct hEq => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hP.2.2 vp' ct hEq)) (fun _ x _ h => h x.1 x.2 rfl)
            (bkt_ret (bkt_noOp _ rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial, trivial⟩, trivial⟩) (fun ρ' hP _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩⟩⟩⟩; have hes0 := hP.1.1.1.1.1.1.1.1.2.1.mono (ckaMono ckaHsTy) (Nat.le_succ ke); exact ⟨⟨hes0.1, trivial⟩, fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩))) ?_
          let Γ_tr3 : List (Ty (Fig8CkaSig ℓ Pt)) := .prod ckaVpTy bktHdrCtTy :: .prod (.opt (.prod ckaVpTy bktHdrCtTy)) ckaHsTy :: cGsTy ckaVpTy :: Γ_tr0
          let es0E3 : E_k Γ_tr3 ckaEsTy := .fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
          let win0E3 : E_k Γ_tr3 (.opt .nat) := .fst (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
          exact bkt_ret_conseq (bkt_pair (bkt_noOp (Q := fun _ (o : CSMR ℓ Pt) => ∃ hc, o = .inl (.inl (.inl (.inl (some hc)))) ∧ hc.1.1 ≤ q ∧ optPtBitsLe 512 hc.1.2 ∧ ckaCtOK hc.2) (.inl (.inl (.inl (.inl (.some (.snd (.var .zero))))))) rfl (fun _ _ _ => trivial) (fun ρ3 hP _ => by rcases ρ3 with _ | ⟨⟨_, ct⟩, _⟩; exact ⟨ct, rfl, hP.2.2.1.trans hke, hP.2.2.2.1, hP.2.2.2.2⟩))
            (bkt_pair (bktE_of_cpaE (esMk_sessOK (bkt_cRecordE_sessOK hWin hW hfin idOf hqep' tL htL hke (fun _ hP => hP.2.1) (fun _ hP => hP.2.2) (fun _ hP => let hs1 := hP.1.1.2; ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2.1, hs1.2.2.2.2.2.1⟩) (fun _ hP => hP.1.1.1.2))
              (cpaMB_noOp (Q := fun _ _ => True) (.snd (.var (.succ .zero))) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)) (cpaMB_noOp (Q := fun _ _ => True) (esAbort es0E3) rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))))
              (bkt_noOp (Q := fun _ _ => True) win0E3 rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))))
            (fun _ ⟨o, es', _⟩ _ ⟨⟨ct, hEq0, hct⟩, ⟨hes1, _, _⟩, _⟩ => by dsimp only at hEq0; subst hEq0; exact ⟨⟨hes1, trivial⟩, fun _ hEq => by cases hEq; exact hct, fun _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩) (by omega)
        · exact bkt_ret_conseq (bkt_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ' hP _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩; exact ⟨hP.1.1.1.1.2.1.mono (ckaMono ckaHsTy) (Nat.le_succ ke), fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩)) (fun _ _ _ h => h) (Nat.zero_le _)
      · refine bkt_bind_conseq (Ba := Bdl) (Bb := 0) (bkt_deliverEC_sessOK hWin hℓ hW hPt hfin idOf hqep' tL htL hke (fun _ hP => hP.1.1.1.2.1) (fun _ hP => hP.2)) ((Nat.add_zero Bdl).le.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) ?_
        exact bkt_ret (bkt_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩) (fun ρ' hP _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hP.2.1, fun _ h => (by cases h), fun _ h => (by cases h), fun rr t' i' mo' hEq hrr => by injection hEq with h1; injection h1 with h2; injection h2 with h3; have hd := hP.2.2 rr h3 t' i' mo' hrr; exact ⟨hd.1.trans hke, hd.2.1, hd.2.2⟩, fun _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩))
    · refine bkt_bind_conseq (Ba := Bij) (Bb := 0) (bkt_injectEC_sessOK hWin hℓ hW hPt hfin idOf hqep' tL htL hke (fun _ hP => hP.1.1.2.1) (fun _ hP => hP.2)) ((Nat.add_zero Bij).le.trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))) ?_
      exact bkt_ret (bkt_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial, exprFitsW_ite_of_fits ⟨trivial, trivial⟩ trivial trivial⟩) (fun ρ' hP _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hP.2.1, fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun rr t' i' mo' hEq hrr => by injection hEq with h1; injection h1 with h2; have hd := hP.2.2 rr h2 t' i' mo' hrr; exact ⟨hd.1.trans hke, hd.2.1, hd.2.2⟩, fun _ h => (by cases h)⟩))
  · exact bkt_arm4_cr_sessOK hWin hW hPt hfin idOf hqep' tL htL hke ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) (fun _ hP => hP.1.2.1)

end BktArmCtx
end BktArmHelpers

set_option maxRecDepth 1024 in
private noncomputable def redCKAAuthBucketProg_fig8SimPkg {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey) {qep' : ℕ} (hqep' : qep' ≤ q + 5) (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 (qep' + 1)) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 (redCKAAuthBucketProg (q + 1) B0 1 qep' maxForwardJumps tL)) := by
  intro B0; have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hfin : GsuppFiniteAll _ _ := cka_hfin (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hWin hLawfulPt
  let qc := ckaQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0
  let Rsrc : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (ckaSrcIface ℓ Pt) _ _ .unit .unit .bool .bool := redCKAAuthBucketProg (q + 1) B0 1 qep' maxForwardJumps tL
  refine Fig8SimPkg.guardRed (ℓ < 10 ^ 6) _ (fun _ => ?_) (fun h => absurd hℓ h)
  · have hQin := fun t ht => ckaQOk_of_fig8QinOf hWin.1 hℓ hW hPt t ht; have hio := cka_fits_io_bundle (qep := qep) hWin hℓ hW
    have hOpsId := ckaOpCerts_fits hw0 hWin.1 hWin.2 hℓ hPt hfin idOf B0 B0 (sessSendByteCap ℓ) (sessSendByteCap ℓ) (sessQueryMaxF8 ℓ n / 9) hio.2.1 hio.1 hio.2.2.1 hio.2.2.2.1
    let mo : Mode := ⟨true, tL, 0⟩; obtain ⟨_, htlFits, _, _⟩ := bkt_mo_tH_fits hWin hW hqep' tL htL
    let ReachCore : ℕ → (mapTy (fSortCKA ℓ Pt) ckaBucketEsTy).denote → Prop := fun krem st => ckaEsInv ckaHsTy qep' (q - krem) B0 st.1
    let Rcomp := compilePureAuxRed (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) Rsrc
    let Reach : ℕ → Rcomp.σ.denote → Prop := fun krem st => ReachCore krem st.1 ∧ st.2 = (idOf .A, idOf .B) ∧ ValFitsW w (aEnc ℓ Pt) Rcomp.σ st
    refine (Fig8SimPkg.of_sessOK (n := n) (q := q) (qFuel := q) hWin.1 hWin.2 hfin qc Rcomp
      (redOps_compilePureAuxRed _ _ Rsrc (exprOps_ckaOpMacro idOf B0) (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial) (exprOps_fig8SplitIn idOf) trivial exprOps_fig8AdaptQ exprOps_fig8AdaptR trivial trivial)
      Reach (fun t ht => (hQin t ht).1) (fun _ _ _ hR => hR.2.2) ?_ ?_ ?_).mono_bounds (ckaInitAuth_le_fig8XI ℓ q) (ckaStepBudget_le_fig8XS ℓ n q) ckaFinAuth_le_fig8XF
    · refine (ckaCompilePureAuxRed_init_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := ckaTargetIface ℓ Pt) idOf _ _ _ Rsrc
        (Bsplit := 560000) (Bc := 63060012) (Qc := fun y => ReachCore q y.2) (Qout := fun y => ReachCore q y.2.1 ∧ y.2.2 = (idOf .A, idOf .B))
        (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hWin.1 hWin.2 RAMMacros.none idOf hfin qc) ?_ (fun _ hs => ⟨hs, rfl⟩)).withValFitsW.conseq (fun _ h => h) (fun _ _ _ ⟨⟨h1, h2⟩, hvf⟩ => ⟨h1, h2, hvf.2⟩) le_rfl
      dsimp only [Rsrc, redCKAAuthBucketProg, compilePureAuxComp]
      refine (liftReC_bind_ok (I := ckaTargetIface ℓ Pt) (Bc := 0 + 63060012) (Bk := 0)
        (initCKAEStateC_esInv_sessOK (Γ := [.unit]) idOf B0 B0 qep' hWin.1 mo hOpsId (BsBv256 := 6) le_rfl (.bool false) (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h) ((liftReE_bool _ false).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)) ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
      rw [liftReC_ret_eq]; exact (liftReE_pair (liftReE_unit _) (liftReE_pair (liftReE_var _ .zero) (liftReE_none _))).conseq (fun _ h => h) (fun ρ _ hp hy => by rcases ρ with _ | ⟨_, _⟩; rcases hy with ⟨_, hesEq, _⟩; dsimp only [ReachCore, ckaEsInv]; rw [Nat.sub_self, hesEq]; exact hp.2) (by omega)
    · intro krem hkrem t ht; let ke := q - (krem + 1); have hke : ke < q := (by omega); have hkeEq : q - krem = ke + 1 := by omega
      let MB := ckaMB (ℓ := ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf B0
      refine (ckaCompilePureAuxRed_handle_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := ckaTargetIface ℓ Pt) idOf _ _ _ Rsrc
        (Bc := ckaStepBudget ℓ n q) (Pst := fun s => ReachCore (krem + 1) s) (q := (fig8SmCodec ℓ Pt).qenc t)
        (Qc := fun _ y => ReachCore krem y.2 ∧ Fig8RMatch t (adaptRVal y.1 ((fig8SmCodec ℓ Pt).qenc t)) ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (adaptRVal y.1 ((fig8SmCodec ℓ Pt).qenc t)))
        (Qout := fun y => ReachCore krem y.2.1 ∧ y.2.2 = (idOf .A, idOf .B) ∧ Fig8RMatch t y.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q y.1)
        ?_ (fun _ _ _ _ hqc => ⟨hqc.1, rfl, hqc.2.1, hqc.2.2⟩)).withValFitsW.conseq (fun _ ⟨⟨h1, h2, _⟩, hqEq⟩ => ⟨h1, h2, hqEq⟩) (fun _ _ _ ⟨⟨h1, h2, hm, hob⟩, hvf⟩ => ⟨⟨h1, h2, hvf.2⟩, hm, hob⟩) le_rfl
      have hCore : SessOK w (aEnc ℓ Pt) (ckaAnsRe C K Dh encPt encT decT lam hw0) (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc).W
          (fun (ρ : Env [mapTy MB.fSort Rsrc.σ, fig8SrcQT ℓ Pt, .prod IdKey IdKey]) => ckaEsInv ckaHsTy qep' ke B0 (envHd ρ).1 ∧ envHd (envTl ρ) = adaptQVal ((fig8SmCodec ℓ Pt).qenc t) ∧ envHd (envTl (envTl ρ)) = (idOf .A, idOf .B))
          (cpaC (hw0 := hw0) MB Rsrc.handle) (fun _ y => bktPostOut (n := n) (q := q) qep' ke y) (ckaStepBudget ℓ n q) :=
        bkt_handle_sessOK hWin hℓ hW hPt hfin idOf hqep' tL htL hke t ht
      exact hCore.withValFitsW.conseq (fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩) (fun _ y _ ⟨hp, hvf⟩ => ⟨by dsimp only [ReachCore]; rw [hkeEq]; exact hp.1, implEC_out_to_adaptRVal hWin.2 hPt t y.1 hvf.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2⟩) le_rfl
    · intro krem _
      exact (ckaCompilePureAuxRed_finish_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := ckaTargetIface ℓ Pt) idOf _ _ _ Rsrc (Bc := 0) (Pst := fun s => ReachCore krem s) (Qout := fun _ => True)
        (redCKAAuthBucketProg_finish_sessOK idOf tL hWin.1 (fits_of_le_pow50_q hWin.1 hW (by have : 2 ≤ 2 ^ 50 := (by decide); nlinarith)) (fits_small_of_hw64 hWin.1 (by norm_num)) htlFits _)).conseq
        (fun _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩) (fun _ _ _ _ => trivial) le_rfl

end ConcreteBundle
end WithParams
end CorePackages

/-! ## §5. Clamped Zero-Residual `Fig8SimPkg` Witnesses -/

public section


private noncomputable def dummy_cka_fig8SimPkg {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let _ : Inhabited Pt := ⟨0⟩
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      (Computational.Proofs.SessionCostedHalt.dummyFig8SmRed ℓ C Dh encPt encT lam
        (withAtomicSmp (ckaTargetIface ℓ Pt))) := by
  let _ : Inhabited Pt := ⟨0⟩
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hfin : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
        (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))
      (ckaCertAns C K Dh encPt encT decT lam) :=
    cka_gsuppFiniteAll_opCap (capMax := 18 * ℓ + 2 ^ 23) hLawfulPt (sessOpAnsCap_le_primCap ℓ)
      (by dsimp only [ckaPrngAnsCap]; omega) (sessReSampFn _ _ _ _ _ _ _ _ _ _ _ _ _)
  exact (dummyFig8SmRed_fig8SimPkg hWin.1 hWin.2 C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt) n q hfin (ckaQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0)
    (fig8QinOf Pt ℓ w n) (fun t ht => (ckaQOk_of_fig8QinOf hWin.1 hℓ hW hPt t ht).1) q).mono_bounds
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)

/-- **`#42` (`redCKAAuth tL`) ZERO-RESIDUAL `Fig8SimPkg`** directly at `fig8XI` / `fig8XS` / `fig8XF`
on the REAL `ckaCertAns` and REAL `ckaQC`, valid across all `w` in `RAMWordWindow` (including
`w = 192`). Slots verbatim into `Fig8SimPkgs.redCKAAuth`! -/
noncomputable def redCKAAuth_fig8SimPkg {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1)) :
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAAuth tL) := by
  have hNonempty : Nonempty (Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAAuth tL)) := by
    refine Computational.Proofs.WordRAM.Session.Fig8PhaseCost.clamped_fig8_cases
      ℓ C K idA idB Dh encPt encT decT lam qep q
      (fun R => Nonempty (Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
        (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
        (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF (R.redCKAAuth tL)))
      (fun hq => ⟨redCKAAuthBucketProg_fig8SimPkg hWin hℓ hW hLawfulPt hPt (idsOf idA idB)
        (by omega) tL htL⟩)
      (fun _ => ?_)
    dsimp only [clampFig8CostedReds]
    exact ⟨Fig8SimPkg.ite _
      (fun hc => redCKAAuthBucketProg_fig8SimPkg hWin hℓ hW hLawfulPt hPt (idsOf idA idB)
        le_rfl tL hc)
      (fun _ => dummy_cka_fig8SimPkg hWin hℓ hW hLawfulPt hPt C K Dh encPt encT decT lam)⟩
  exact Classical.choice hNonempty

/-- **`#43` (`redCKAPriv tL i`) ZERO-RESIDUAL `Fig8SimPkg`** directly at `fig8XI` / `fig8XS` / `fig8XF`
on the REAL `ckaCertAns` and REAL `ckaQC`, valid across all `w` in `RAMWordWindow` (including
`w = 192`). Slots verbatim into `Fig8SimPkgs.redCKAPriv`! -/
noncomputable def redCKAPriv_fig8SimPkg {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPriv tL i) := by
  have hNonempty : Nonempty (Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPriv tL i)) := by
    refine Computational.Proofs.WordRAM.Session.Fig8PhaseCost.clamped_fig8_cases
      ℓ C K idA idB Dh encPt encT decT lam qep q
      (fun R => Nonempty (Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
        (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
        (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF (R.redCKAPriv tL i)))
      (fun hq => ⟨redCKAPrivProg_fig8SimPkg hWin hℓ hW hLawfulPt hPt (idsOf idA idB)
        (by omega) i (by omega) tL htL⟩)
      (fun _ => ?_)
    dsimp only [clampFig8CostedReds]
    exact ⟨Fig8SimPkg.ite _
      (fun hc => redCKAPrivProg_fig8SimPkg hWin hℓ hW hLawfulPt hPt (idsOf idA idB)
        le_rfl i (by omega) tL htL)
      (fun _ => dummy_cka_fig8SimPkg hWin hℓ hW hLawfulPt hPt C K Dh encPt encT decT lam)⟩
  exact Classical.choice hNonempty

/-- **`#44` (`redCKAPrivU tL i`) ZERO-RESIDUAL `Fig8SimPkg`** directly at `fig8XI` / `fig8XS` / `fig8XF`
on the REAL `ckaCertAns` and REAL `ckaQC`, valid across all `w` in `RAMWordWindow` (including
`w = 192`). Slots verbatim into `Fig8SimPkgs.redCKAPrivU`! -/
noncomputable def redCKAPrivU_fig8SimPkg {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPrivU tL i) := by
  have hNonempty : Nonempty (Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
      (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redCKAPrivU tL i)) := by
    refine Computational.Proofs.WordRAM.Session.Fig8PhaseCost.clamped_fig8_cases
      ℓ C K idA idB Dh encPt encT decT lam qep q
      (fun R => Nonempty (Fig8SimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin) n q (ckaCertAns C K Dh encPt encT decT lam)
        (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
        (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF (R.redCKAPrivU tL i)))
      (fun hq => ⟨redCKAPrivUProg_fig8SimPkg hWin hℓ hW hLawfulPt hPt (idsOf idA idB)
        (by omega) i (by omega) tL htL⟩)
      (fun _ => ?_)
    dsimp only [clampFig8CostedReds]
    exact ⟨Fig8SimPkg.ite _
      (fun hc => redCKAPrivUProg_fig8SimPkg hWin hℓ hW hLawfulPt hPt (idsOf idA idB)
        le_rfl i (by omega) tL htL)
      (fun _ => dummy_cka_fig8SimPkg hWin hℓ hW hLawfulPt hPt C K Dh encPt encT decT lam)⟩
  exact Classical.choice hNonempty

end

end Computational.Proofs.WordRAM.Session.Fig8SimCkaInst
