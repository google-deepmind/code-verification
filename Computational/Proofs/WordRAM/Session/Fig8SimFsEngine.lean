/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.RedFS  -- proof-setup: allow-public-import hooksFSC, implUniEC, redFSPrivUniProg, redFSPrivUniCoinProg, and redFsPolUni appear in exported certs
public import Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers  -- proof-setup: allow-public-import EsInv, VpInv, InvMono, CSMQ, CSMR, CRR, CPS, CHdrCt, CM appear in exported certs
public import Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK  -- proof-setup: allow-public-import FsHsInv, FsEs, FsVp, FsHs, FsPs, FsSS, FsRS, FsMsg, FsHdrCt appear in exported certs
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fig8XI, fig8XS, fig8XF, and fsQC appear in exported certs
public import Computational.Proofs.WordRAM.Session.Fig8SimFsMacroA  -- proof-setup: allow-public-import fsTrRawCap, fsMCap, fsWLen, fsMOutCap, FsChalMsgOK, and fsCertAnsRe appear in exported certs
public import Computational.Proofs.WordRAM.Session.Fig8SimFsMacroB  -- proof-setup: allow-public-import FsTrPre, FsChPre, and FsDlIjPre appear in exported FsMacroCerts
import Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK
import Computational.Proofs.WordRAM.Session.Fig8CkaLiftE
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap

/-!
# FS Privacy Engine Invariants, Hook Certs, & Handler `SessOK` Suite (`Session/Fig8SimFsEngine`, SC3)

**Not trusted.** Part 3 of the modular `#48` (`redFSPriv`) / `#49` (`redFSPrivCoin`) simulation
suite (zero dependency on `Fig8SimFsExtEpoch` / `Fig8SimFsQinClamp` so it compiles in parallel):
- `§1` Concrete `fsB0`, `FsVpInvCore`, `FsEsInv`, `fsInvMono`, `vrSkSum = vrCostSum`, and word-fit
  helpers from `RAMWordWindow w` + `2 * (q + 1) + 25002 < 2 ^ 32` + `RAMWidthOK`.
- `§2` Parametric `FsMacroCerts` bundle (keeping `A` and `Wd` as plain variables during handler
  elaboration so compilation stays `< 30s` and `< 8G`) + `vRecvC_eq_sessOK` /
  `deliverEC_eq_sessOK` / `injectEC_eq_sessOK` (threading `rsv = eval rsE` at `.var .zero`).
- `§3` `hooksFSC` hook wrappers and 5-arm `SM/Engine` handler certs (`transmitEC`, `challEC`,
  `deliverEC`, `injectEC` on `FsEsInv`; `corrEC` parameterized by `{ExtVp}`; `implUniEC` dispatcher;
  `init` and `finish` for `redFSPrivUniProg` & `redFSPrivUniCoinProg`).
- `§4` Concrete instantiation at `fsCertAnsRe` and `(sessDynKit ...).W` (`≤ fig8XI ℓ q`,
  `≤ fig8XS ℓ n q`, `≤ fig8XF`).
-/

public section

set_option autoImplicit false

open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun ckaHdrCtTy ckaHdrTy ckaPsTy ckaSMQ ckaSMR)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag fsaeadHeaderAdIface)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (isSomeE orE otherE pGet posEpoch posIdx posTy sendsInE)
open CryptoGames.SM.Construction (Mode fsCommitC fsFsRecvC fsFsSendC fsRevealC fsStartRecvC
  fsStartSendC hooksFSC implUniEC initFSEStateC redFSPrivUniCoinProg redFSPrivUniProg redFsPolUni)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy cAfterCorrE cChallContainsE cCorrAllowedE cGsSt
  cGsTy cGsWin cInTransitE cMustBeCorrectE cRecMsg cRecPos cRecTy cSafeInjE challEC commitEC
  corrDoomE corrEC deliverEC esAbort esG esH esMk esSetAbort esSetG esSetH esTy implEC injectEC
  leakDoomE modeCfgEC transmitEC vRecvC vpId vpTblTy vpTcurNat vpVR)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (BV256 Comp CostedReduction Env Expr IdKey Iface PlainT PtT Ty
  atomicFig8Ops atomicSessionOps atomicSig ckaStT fig8HdrT fsRecvStOfV fsRecvStT fsSendStT
  fsaeadHeaderIface lctT lpubT)

namespace Computational.Proofs.WordRAM.Session.Fig8SimFsEngine

open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow fsPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred opFitsK)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers (deliverEC_eq_sessOK injectEC_eq_sessOK CES CPS CRR CSMQ CSMR CVP EsInv
  EsInv.mono InvMono VpInv cpaMB_and₀ cpaMB_bind₀ cpaMB_bool₀ cpaMB_caseOpt₀ cpaMB_caseSum₀
  cpaMB_inl₀ cpaMB_inr₀ cpaMB_iteE_u₀ cpaMB_ite₀ cpaMB_ite_u₀ cpaMB_let₀ cpaMB_noOp₀
  cpaMB_noOp_eq₀ cpaMB_none₀ cpaMB_not₀ cpaMB_orE₀ cpaMB_pair₀ cpaMB_ret₀ cpaMB_some₀ cpaMB_unit₀
  challEC_sessOK commitEC_sessOK esMk_sessOK esSetAbort_esInv esSetAbort_sessOK esSetG_sessOK
  esSetH_sessOK
  exposeGoalP modeCfgEC_challMsgE_sessOK modeCfgEC_challOKE_sessOK modeCfgEC_injectFullE_sessOK
  sessOK_conseqQE₀ sessOK_conseqQ₀ sessOK_leE₀ sessOK_le₀ transmitEC_sessOK vRecvStep1C_sessOK
  vpSetVR_sessOK vrCostSum vrCostSum_tset_le)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK (CGs CHdrCt CM CRec CgsInv CgsInv.init
  CgsInv.mono_vp EngineFits Fig8CkaSig RecInv cAfterCorrE_sessOK cChallContainsE_sessOK
  cCorrAllowedE_sessOK cGsSetWin_sessOK cInTransitE_sessOK cMustBeCorrectE_sessOK cpaC cpaE
  cpaE_orE_eq cSafeInjE_sessOK cTrivialE_sessOK corrDoomE_sessOK exprFitsW_pGet_eval
  exprFitsW_sendsInE fits_small_of_hw64 leakDoomE_sessOK mkCkaBundle)
open Computational.Proofs.WordRAM.Session.Fig8CkaFsRecvLift (eqMExpr_sessOK_asym)
open Computational.Proofs.WordRAM.Session.Fig8CkaLiftE (liftReE_bool liftReE_caseOpt)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (grpTag optPtBitsLe pureOpSite)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK (FsCGs FsEs FsEsSrcTy FsHs FsHsInv
  FsHsInv.mono FsHsSrcTy FsLct FsMsg FsPs FsRS FsRevealVpPre FsSS FsSig FsVp FsVpInv FsVpSrcTy
  FsΓ fsCommitC_sessOK fsFsRecvC_sessOK fsFsSendC_sessOK fsRevealC_priv_sessOK fsRootBranchBudget
  fsStartRecvC_priv_sessOK fsStartSendC_sessOK initFSEStateC_sessOK redFSPrivUniCoin_finish_sessOK
  redFSPrivUni_finish_sessOK vrSkSum)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsCertAns_gsuppFiniteAll fsReI)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8XF fig8XI fig8XS fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound)
open Computational.Proofs.WordRAM.Session.Fig8SimFsMacroA (FsChalMsgOK fig8ROutBound_arm0_fsPriv
  fig8ROutBound_arm1_fsPriv fig8ROutBound_arm2_fsPriv fsCertAnsRe fsChalMsgOK_bounds fsEngineFits
  fsLocalRawCap fsLocalRawCap_le_trRawCap fsMCap fsMOutCap fsRecMsgOK_of_wLen fsTrRawCap fsWLen
  fs_bytesEq_mCap_le fs_bytesEq_trRaw_le fs_opMacro_ckaInitA_sessOK fs_opMacro_ckaInitB_sessOK
  fs_opMacro_ckaReceive_sessOK fs_opMacro_ckaSend_sessOK fs_opMacro_fsInitReceiver_sessOK
  fs_opMacro_fsInitSender_sessOK fs_opMacro_fsSend_sessOK fs_opMacro_lamI_sessOK
  fs_opMacro_prngInit_sessOK fs_opMacro_prngUp_sessOK fs_ptEq_le fs_pure_small_bounds
  two_fsMCap_le_fsWLen)
open Computational.Proofs.WordRAM.Session.Fig8SimFsMacroB (FsChPre FsDlIjPre FsTrPre
  fs_opMacro_fsRecv_sessOK fs_query_ch_sessOK fs_query_cr_sessOK fs_query_cs_sessOK
  fs_query_dl_sessOK fs_query_ij_sessOK fs_query_tr_sessOK fs_sampMacro_bit_sessOK
  fs_sampMacro_bv_sessOK fs_sampMacro_i_sessOK)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead fitsBytesHead_io
  fits_const_le)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (fitsBytesHead_of_ramWidthOK)

/-! ## §1. Concrete `fsB0`, Invariants (`FsEsInv`), & Word-Fit Lemmas -/

/-- Canonical `B0` skip-key cap `(q + 1) * (maxForwardJumps + 1)` (kept semi-opaque so `omega`
never unfolds `25001 * (q + 1)` unless requested via `fsB0_eq`). -/
def fsB0 (q : ℕ) : ℕ := (q + 1) * (maxForwardJumps + 1)

theorem fsB0_eq (q : ℕ) : fsB0 q = (q + 1) * (maxForwardJumps + 1) := by
  unfold fsB0
  rfl

theorem fsB0_le_fsCapNat {q : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    fsB0 q ≤ fsCapNat := by
  rw [fsB0_eq]
  dsimp only [fsCapNat, maxForwardJumps]
  omega

theorem fits_fsB0 {w q : ℕ} (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    Fits w (fsB0 q) ∧ Fits w (fsB0 q + maxForwardJumps) := by
  rw [fsB0_eq]
  exact ⟨fits_const_le hw64 (by dsimp only [maxForwardJumps]; omega),
    fits_const_le hw64 (by dsimp only [maxForwardJumps]; omega)⟩

theorem fits_fsStep_bounds {w q k : ℕ} (hw64 : 64 ≤ w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk : k ≤ q) :
    Fits w (q + 1) ∧ Fits w (q + 1 + 1) ∧ Fits w 0 ∧
    Fits w (2 * k + 2) ∧
    Fits w (fsCapNat + (2 * k + 1) + 1) ∧
    Fits w (fsCapNat + (2 * k + 1) * (maxForwardJumps + 1)) ∧
    Fits w ((2 * k + 1) * (maxForwardJumps + 1)) := by
  refine ⟨fits_const_le hw64 (by omega),
    fits_const_le hw64 (by omega),
    fits_const_le hw64 (by norm_num),
    fits_const_le hw64 (by omega),
    fits_const_le hw64 (by dsimp only [fsCapNat]; omega),
    fits_const_le hw64 (by dsimp only [fsCapNat, maxForwardJumps]; omega),
    fits_const_le hw64 (by dsimp only [maxForwardJumps]; omega)⟩

theorem fits_fsEpoch_bounds {w q qep' i : ℕ} (hw64 : 64 ≤ w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) :
    Fits w i ∧ (∀ l ≤ qep' + 1, Fits w (l + (2 + 1))) :=
  ⟨fits_const_le hw64 (by omega), fun _ hl => fits_const_le hw64 (by omega)⟩

theorem fits_fsRecv_io {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (opFitsK * w * (1 + ((fsTrRawCap ℓ + 31) / 32 + 1) + ((fsWLen ℓ n + 31) / 32 + 1) + 2)) ∧
    Fits w (opFitsK * w * (1 + 2 * (ℓ / 32 + 1) + 2)) ∧
    Fits w (opFitsK * w * (1 + ((fsMOutCap ℓ n + 31) / 32 + 1) + ((fsMCap ℓ + 31) / 32 + 1) + 2)) := by
  have h1 : FitsBytesHead w ℓ (fsTrRawCap ℓ + fsWLen ℓ n + 128) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by dsimp only [fsTrRawCap, fsWLen]; omega)
  have h2 : FitsBytesHead w ℓ (fsMOutCap ℓ n + fsMCap ℓ + 128) :=
    fitsBytesHead_of_ramWidthOK hWin hℓ hW (by dsimp only [fsMOutCap, fsMCap]; omega)
  exact ⟨fitsBytesHead_io h1 (by omega),
    fitsBytesHead_io h2 (by omega),
    fitsBytesHead_io h2 (by omega)⟩

@[expose] def fsΓOK {Pt : Type} [BitCodec Pt] (_k : ℕ) (g : FsΓ Pt) : Prop :=
  match g with
  | .inl p => (BitCodec.encode p).length ≤ 512
  | .inr _ => True

@[expose, reducible] def fsSvOK (_k : ℕ) (_σ : BitVec 256) : Prop := True

@[expose, reducible] def fsSsvOK (k : ℕ) (ssv : Option FsSS) : Prop :=
  ∀ ss, ssv = some ss → ss.2 ≤ 2 * k

@[expose, reducible] def fsRsvOK (k : ℕ) (rsv : Option FsRS) : Prop :=
  ∀ rs, rsv = some rs → rs.2.1 ≤ (2 * k) * (maxForwardJumps + 1)

@[expose] def fsRsvCost : Option FsRS → ℕ
  | none => 0
  | some (_, (_, sk)) => sk.length

@[expose, reducible] def fsHsOK {Pt : Type} [BitCodec Pt]
    (ℓ q n i k : ℕ) (hv : FsHs ℓ Pt) : Prop :=
  FsHsInv q (2 * k) i (fsTrRawCap ℓ) 512 fsCapNat (fsB0 q) (fsAnsCap ℓ q n .cr) hv

@[expose, reducible] def fsHsMid {Pt : Type} [BitCodec Pt]
    (ℓ q n i k : ℕ) (hv : FsHs ℓ Pt) : Prop :=
  FsHsInv q (2 * k + 1) i (fsTrRawCap ℓ) 512 fsCapNat (fsB0 q) (fsAnsCap ℓ q n .cr) hv

/-- Step-indexed `EsInv` for `redFSPriv` / `redFSPrivCoin` (`hsOK` uses `q` for `fsTrans` epochs
so `hdr.1 ≤ k + 1 ≤ q + 1` holds for all `k ≤ q`, while `CgsInv` uses `qep'`). -/
@[expose, reducible] def FsEsInv {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (qep' q n i k : ℕ) (ev : FsEs ℓ Pt) : Prop :=
  EsInv (ℓ := ℓ) (Pt := Pt) (γvT := .base .γ) (svT := .base .sig)
    (ssvT := .opt (.base .ss)) (rsvT := .opt (.base .rs)) (hsT := FsHsSrcTy ℓ Pt)
    fsΓOK fsSvOK fsSsvOK fsRsvOK fsRsvCost (fsHsOK ℓ q n i)
    0 maxForwardJumps qep' k (fsTrRawCap ℓ) (fsMCap ℓ) 512 fsCapNat ev

theorem fsInvMono {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ q n i : ℕ) :
    InvMono (ℓ := ℓ) (Pt := Pt) (γvT := .base .γ) (svT := .base .sig)
      (ssvT := .opt (.base .ss)) (rsvT := .opt (.base .rs)) (hsT := FsHsSrcTy ℓ Pt)
      fsΓOK fsSvOK fsSsvOK fsRsvOK (fsHsOK ℓ q n i) where
  γ_mono _ _ h := h
  sv_mono _ _ h := h
  ssv_mono hk _ h ss hss := le_trans (h ss hss) (Nat.mul_le_mul_left 2 hk)
  rsv_mono hk _ h rs hrs :=
    le_trans (h rs hrs) (Nat.mul_le_mul_right (maxForwardJumps + 1) (Nat.mul_le_mul_left 2 hk))
  hs_mono hk _ h := FsHsInv.mono (Nat.mul_le_mul_left 2 hk) h

theorem vrSkSum_eq_vrCostSum {Pt : Type} (vp : FsVp 0 Pt) :
    vrSkSum vp = vrCostSum fsRsvCost vp.2.2.2.2.2.2 vp.2.2.2.1 := by
  dsimp only [vrSkSum, vrCostSum]
  congr 1
  refine List.map_congr_left fun ep _ => ?_
  cases vp.2.2.2.1 ep with
  | none => rfl
  | some o =>
      cases o with
      | none => rfl
      | some rs =>
          rcases rs with ⟨_, _, _⟩
          rfl

theorem fsVpInv_zero_imp {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {i : ℕ} {vp : FsVp ℓ Pt}
    (h : FsVpInv 0 i 512 vp) :
    VpInv (ℓ := ℓ) (Pt := Pt) (γvT := .base .γ) (svT := .base .sig)
      (ssvT := .opt (.base .ss)) (rsvT := .opt (.base .rs))
      fsΓOK fsSvOK fsSsvOK fsRsvOK fsRsvCost 0 maxForwardJumps 512 0 vp ∧
    (∀ ep, vp.2.2.2.1 ep = some none → ep = i) := by
  rcases vp with ⟨id0, rt0, vs0, vr0, γ0, cur0, tc0⟩
  obtain ⟨hvs, hvrGt, hExt, hvrLoc, hsk, hγ, hcur, htc⟩ := h
  refine ⟨⟨htc, hcur, hvrGt, hγ, trivial,
    fun o ho ss hss => hvs o ss ho hss,
    fun j _ rsv hrsv rs hrs => ?_,
    ?_⟩, hExt⟩
  · subst hrs
    exact hvrLoc j rs hrsv
  · rw [← vrSkSum_eq_vrCostSum (id0, rt0, vs0, vr0, γ0, cur0, tc0)]
    exact hsk

@[expose] def fsMOK {ℓ : ℕ} {Pt : Type} (mv : CM ℓ Pt) : Prop :=
  mv.1.2.1.length ≤ fsMCap ℓ ∧ optBytesLen mv.1.2.2.2 ≤ fsMCap ℓ

@[expose] def fsPairOK {ℓ : ℕ} {Pt : Type} (pv : Option (CM ℓ Pt × CM ℓ Pt)) : Prop :=
  ∀ mp, pv = some mp → fsMOK mp.1 ∧ fsMOK mp.2

@[expose] def fsCtOKL (ℓ k : ℕ) (ct : FsLct) : Prop :=
  ct.1 ≤ fsCapNat + (2 * k + 1) + 1 ∧ ct.2.1.1.length ≤ fsTrRawCap ℓ

@[expose] def fsRrMsgOK {Pt : Type} (ℓ n : ℕ) (im : ℕ × CM ℓ Pt) : Prop :=
  im.1 ≤ fsCapNat ∧ FsChalMsgOK ℓ n im.2

/-! ## §3. Parametric `FsMacroCerts` & `SM/Engine` Handler / Phase Proofs -/

/-- Bundle of concrete numeric macro certificates for `fsPureAuxBundle` at `B0 := fsB0 q`,
abstracting `A` and `Wd` as plain variables so engine handler elaboration stays ultra-fast. -/
structure FsMacroCerts (ℓ w n q : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (hw0 : 0 < w)
    (A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)) : Prop where
  ptEq_le : ∀ p1 p2 : Pt,
    Wd.q (grpTag C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) .ptEq) (p1, p2) ≤ 3250000
  u64Eq_le : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ 10000
  bv256Eq_le : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ 10000
  u32Eq_le : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ 10000
  plainEq_le : ∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .plainEq) p ≤ 200 * ℓ + 20000
  bytesLit_le : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 32 [])) () ≤ 50000
  u64Lit_le : Wd.f (pureOpSite C K Dh encPt encT decT lam (.u64Lit 0#64)) () ≤ 50000
  bv256Lit_le : Wd.f (pureOpSite C K Dh encPt encT decT lam (.bv256Lit 0#256)) () ≤ 50000
  bytesEq_trRaw_le : ∀ x y : List (BitVec 8), x.length ≤ fsTrRawCap ℓ →
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ 200000000
  bytesEq_mCap_le : ∀ x y : List (BitVec 8), y.length ≤ fsMCap ℓ →
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ 100000000
  ckaInitA_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.ckaInitA))
    (fun _ (g : FsΓ Pt) => match g with | .inl p => (BitCodec.encode p).length ≤ 512 | .inr _ => True)
    6300000
  ckaInitB_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.ckaInitB))
    (fun _ (g : FsΓ Pt) => match g with | .inl p => (BitCodec.encode p).length ≤ 512 | .inr _ => True)
    0
  ckaSend_ok : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ : Env [.prod ckaStT BV256, .prod IdKey IdKey] =>
      match (envHd ρ).1 with | .inl p => (BitCodec.encode p).length ≤ 512 | .inr _ => True)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.ckaSend))
    (fun _ (y : FsΓ Pt × Pt × Pt) =>
      (match y.1 with | .inl p => (BitCodec.encode p).length ≤ 512 | .inr _ => True) ∧
      (BitCodec.encode y.2.1).length ≤ 512 ∧ (BitCodec.encode y.2.2).length ≤ 512)
    9500000
  ckaReceive_ok : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ : Env [.prod ckaStT PtT, .prod IdKey IdKey] =>
      (match (envHd ρ).1 with | .inl p => (BitCodec.encode p).length ≤ 512 | .inr _ => True) ∧
      (BitCodec.encode (envHd ρ).2).length ≤ 512)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.ckaReceive))
    (fun _ (y : FsΓ Pt × Pt) =>
      (match y.1 with | .inl p => (BitCodec.encode p).length ≤ 512 | .inr _ => True) ∧
      (BitCodec.encode y.2).length ≤ 512)
    3200000
  prngInit_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.prngInit))
    (fun _ _ => True) 0
  prngUp_ok : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ : Env [.prod BV256 PtT, .prod IdKey IdKey] =>
      (BitCodec.encode (envHd ρ).2).length ≤ 512)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.prngUp))
    (fun _ _ => True) 6350000
  fsInitS_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.fsInitSender))
    (fun _ (s : FsSS) => s.2 = 0) 0
  fsInitR_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.fsInitReceiver))
    (fun _ (rs : FsRS) => rs = (rs.1, (0, []))) 0
  lamI_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.lamI))
    (fun _ (ik : Pt) => (BitCodec.encode ik).length ≤ 512) 3100000
  fsSend_ok : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ : Env [.prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)), .prod IdKey IdKey] =>
      let (ss, hdr, pub, _) := envHd ρ
      Fits w (ss.2 + 1) ∧ optPtBitsLe 512 hdr.2 ∧
      pub.2.1.length ≤ fsMCap ℓ ∧ optBytesLen pub.2.2.2 ≤ fsMCap ℓ)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro CKAOp.fsSend))
    (fun ρ (res : FsSS × FsLct) =>
      res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧
      res.2.2.1.1.length ≤ fsLocalRawCap ℓ)
    (120000 * ℓ + 800000000)
  fsRecv_ok : SessOK w (aEnc ℓ Pt) A Wd
    (fun ρ : Env [.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] =>
      let (rs, hdr, (_, wsc)) := envHd ρ
      Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (fsB0 q + maxForwardJumps) ∧
      wsc.1.1.length ≤ fsWLen ℓ n ∧ optPtBitsLe 512 hdr.2)
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).opMacro (.fsReceive (fsB0 q))))
    (fun ρ (res : Option (FsRS × ℕ × FsMsg ℓ)) => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
      rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
      rs'.2.2.length ≤ min (fsB0 q) (envHd ρ).1.2.2.length + maxForwardJumps ∧
      i' ≤ fsB0 q ∧
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
    (495 * n + 80000 * ℓ + 160000000000)
  samp_bit_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).sampMacro CKASamp.bit))
    (fun _ _ => True) 6
  samp_kr_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).sampMacro CKASamp.kr))
    (fun _ _ => True) 6
  samp_kc_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).sampMacro CKASamp.kc))
    (fun _ _ => True) 6
  samp_ccoins_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).sampMacro CKASamp.ccoins))
    (fun _ _ => True) 6
  samp_k_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).sampMacro CKASamp.k))
    (fun _ _ => True) 6
  samp_i_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).sampMacro CKASamp.i))
    (fun _ (ir : Pt) => (BitCodec.encode ir).length ≤ 512) 160000
  qry_cs_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).queryMacro FSHdrTag.cs))
    (fun _ (y : Option FsSS) => ∀ ss, y = some ss → ss.2 ≤ fsCapNat) 300000
  qry_cr_ok : SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).queryMacro FSHdrTag.cr))
    (fun _ (y : Option (FsSS × FsRS)) => ∀ ss rs, y = some (ss, rs) →
      ss.2 ≤ fsCapNat ∧ rs.2.1 ≤ fsCapNat ∧
      (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ fsAnsCap ℓ q n .cr)
    (23000000000 * (q + 3) + 2000)
  qry_tr_ok : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsTrPre ℓ (envHd ρ))
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).queryMacro FSHdrTag.tr))
    (fun _ (y : Option FsLct) => ∀ ct, y = some ct →
      ct.1 ≤ fsCapNat ∧ ct.2.1.1.length ≤ fsTrRawCap ℓ)
    (10000 * ℓ + 2600000000)
  qry_ch_ok : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsChPre ℓ (envHd ρ))
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).queryMacro FSHdrTag.ch))
    (fun _ (y : Option FsLct) => ∀ ct, y = some ct →
      ct.1 ≤ fsCapNat ∧ ct.2.1.1.length ≤ fsTrRawCap ℓ)
    (16000 * ℓ + 2800000000)
  qry_dl_ok : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsDlIjPre ℓ n (envHd ρ))
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).queryMacro FSHdrTag.dl))
    (fun _ (y : Option (Unit ⊕ (ℕ × Option (FsMsg ℓ)))) => ∀ idx mo', y = some (.inr (idx, mo')) →
      idx ≤ fsCapNat ∧ ∀ m, mo' = some m → FsChalMsgOK ℓ n m)
    (340 * n + 10000 * ℓ + 3000000000)
  qry_ij_ok : SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsDlIjPre ℓ n (envHd ρ))
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).queryMacro FSHdrTag.ij))
    (fun _ (y : Option (Unit ⊕ (ℕ × Option (FsMsg ℓ)))) => ∀ idx mo', y = some (.inr (idx, mo')) →
      idx ≤ fsCapNat ∧ ∀ m, mo' = some m → FsChalMsgOK ℓ n m)
    (340 * n + 10000 * ℓ + 3000000000)

@[expose, reducible] def fsSMac (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (q : ℕ) :=
  (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).sampMacro

@[expose, reducible] def fsQMac (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (q : ℕ) :=
  (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))).queryMacro

section EngineParametric

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {hw0 : 0 < w}
  {A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}

local notation "OO" => fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam (fsB0 q)
local notation "II" =>
  fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
local notation "MB" => fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (fsB0 q) ($ᵗ (BitVec 256))
local notation "fsSMac0" => fsSMac ℓ Pt C Dh encPt encT idOf lam q
local notation "fsQMac0" => fsQMac ℓ Pt C Dh encPt encT idOf lam q
local notation "MB₀" =>
  mkCkaBundle (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt) (I₁ := II)
    fsSMac0 fsQMac0

local notation:max "FsEnv" G:arg => Env (mapCtx (S₁ := Fig8CkaSig ℓ Pt) (fSortCKA ℓ Pt) (Ty.prod IdKey IdKey) G)
local notation:max "sokE" P:arg e:arg Q:arg B:arg =>
  SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB₀ e) Q B
local notation:max "sokC" P:arg c:arg Q:arg B:arg =>
  SessOK w (aEnc ℓ Pt) A Wd P (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB₀ c) Q B
local notation:max "FsCgs" qep':arg k:arg =>
  CgsInv (VpInv (γvT := Ty.base CryptoGames.CKA.CKASort.γ) (svT := Ty.base CryptoGames.CKA.CKASort.sig)
    (ssvT := Ty.opt (Ty.base CryptoGames.CKA.CKASort.ss)) (rsvT := Ty.opt (Ty.base CryptoGames.CKA.CKASort.rs))
    fsΓOK fsSvOK fsSsvOK fsRsvOK fsRsvCost 0 maxForwardJumps 512 k)
    qep' k (fsTrRawCap ℓ) (fsMCap ℓ) 512 fsCapNat
local notation:max "FsCgsL" qep':arg k1:arg k2:arg =>
  CgsInv (VpInv (γvT := Ty.base CryptoGames.CKA.CKASort.γ) (svT := Ty.base CryptoGames.CKA.CKASort.sig)
    (ssvT := Ty.opt (Ty.base CryptoGames.CKA.CKASort.ss)) (rsvT := Ty.opt (Ty.base CryptoGames.CKA.CKASort.rs))
    fsΓOK fsSvOK fsSsvOK fsRsvOK fsRsvCost 0 maxForwardJumps 512 k1)
    qep' k2 (fsTrRawCap ℓ) (fsMCap ℓ) 512 fsCapNat

private theorem sessOK_cpaE_mb {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)}
    {P : FsEnv Γ → Prop} {Q : FsEnv Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B : ℕ} {e : Expr OO Γ t} :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB e) Q B ↔
    sokE P e Q B := Iff.rfl

private theorem sessOK_cpaC_mb {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {t : Ty (Fig8CkaSig ℓ Pt)}
    {P : FsEnv Γ → Prop} {Q : FsEnv Γ → (mapTy (fSortCKA ℓ Pt) t).denote → Prop} {B : ℕ} {c : Comp OO II Γ t} :
    SessOK w (aEnc ℓ Pt) A Wd P (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB c) Q B ↔
    sokC P c Q B := Iff.rfl

local notation "cpaMB_noOp" => cpaMB_noOp₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
local notation "cpaMB_noOp_eq" => cpaMB_noOp_eq₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
local notation "sessOK_le" => sessOK_le₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
local notation "sessOK_conseqQ" => sessOK_conseqQ₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
local notation "cpaMB_some" => cpaMB_some₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
local notation "cpaMB_none" => cpaMB_none₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
local notation "cpaMB_not" => cpaMB_not₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
local notation "cpaMB_orE" => cpaMB_orE₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
local notation "cpaMB_ret" => cpaMB_ret₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
local notation "cpaMB_bind" => cpaMB_bind₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
local notation "cpaMB_ite_u" => cpaMB_ite_u₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
local notation "cpaMB_caseOpt" => cpaMB_caseOpt₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
local notation "cpaMB_caseSum" => cpaMB_caseSum₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
local notation "cpaMB_pair" => cpaMB_pair₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
local notation "cpaMB_let" => cpaMB_let₀ (ℓ := ℓ) (w := w) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (idOf := idOf) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
local notation:max "mbTriv" e:arg hno:arg hfit:arg => cpaMB_noOp e hno hfit (fun _ _ _ => trivial)
local notation:max "mbVar" e:arg hpost:arg => cpaMB_noOp e rfl (fun _ _ _ => trivial) hpost

/-- **`initFSEStateC`** `SessOK` (`≤ 40000000 * (q + 2)`). -/
theorem initFSEStateC_fs_sessOK (hWin : RAMWordWindow w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {P : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.unit]) → Prop} :
    SessOK w (aEnc ℓ Pt) A Wd P
      (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB
        (initFSEStateC (q + 1) ⟨false, none, i⟩ 0 (.bool false : Expr OO [.unit] .bool)))
      (fun _ (es : FsEs ℓ Pt) =>
        FsEsInv qep' q n i 0 es ∧
        (∀ ep, es.1.1.1.2.2.2.1 ep = some none → ep = i) ∧
        (∀ ep, es.1.1.2.2.2.2.1 ep = some none → ep = i))
      (40000000 * (q + 2)) := by
  have hs := fits_fsStep_bounds hWin.1 hq32 (Nat.zero_le q)
  have hep := fits_fsEpoch_bounds hWin.1 hq32 hqep hi
  refine (initFSEStateC_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := A) (Wd := Wd)
    (qep := q) (trRawCap := fsTrRawCap ℓ) (ptCap := 512) (natCap := fsCapNat)
    (crBits := fsAnsCap ℓ q n .cr) hWin.1 (q + 1) ⟨false, none, i⟩ 0 hs.1 hs.2.1 hs.2.2.1 hep.1 hs.2.2.1
    (fun p1 p2 _ _ => mc.ptEq_le p1 p2)
    mc.samp_kr_ok mc.samp_kc_ok mc.lamI_ok mc.prngInit_ok mc.prngUp_ok
    mc.samp_i_ok mc.samp_k_ok mc.ckaInitA_ok mc.ckaInitB_ok mc.fsInitS_ok mc.fsInitR_ok
    (Γ := [.unit]) (P := P)
    (sessOK_cpaE_mb.mpr (mbTriv (.bool false : Expr OO [.unit] .bool) rfl (fun _ _ _ => trivial)))).conseq
    (fun _ h => h)
    (fun _ es _ ⟨⟨_, _, b0, hes1, hvA, hvB⟩, hhs, _⟩ => by
      obtain ⟨hvA', heA⟩ := fsVpInv_zero_imp (ℓ := ℓ) hvA
      obtain ⟨hvB', heB⟩ := fsVpInv_zero_imp (ℓ := ℓ) hvB
      exact ⟨⟨by rw [hes1]; exact CgsInv.init b0 hvA' hvB' qep' (fsTrRawCap ℓ) (fsMCap ℓ) 512 fsCapNat, hhs⟩,
        by rw [hes1]; exact heA, by rw [hes1]; exact heB⟩)
    (by clear! A Wd P; dsimp only [fsRootBranchBudget]; omega)

private theorem fsStartSend_hook_ok (hWin : RAMWordWindow w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i k : ℕ}
    (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hk : k ≤ q)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : FsEnv Γh → Prop}
    (hE : Expr OO Γh (FsHsSrcTy ℓ Pt)) (ctxE : Expr OO Γh (cGsTy (FsVpSrcTy ℓ Pt)))
    (pE : Expr OO Γh .bool) (tE : Expr OO Γh .nat)
    (γE : Expr OO Γh (.base .γ)) (σE : Expr OO Γh (.base .sig)) (rE : Expr OO Γh (.opt (.base .ccoins)))
    (hh : sokE Ph hE (fun _ hv => fsHsOK ℓ q n i k hv) 0)
    (_hctx : sokE Ph ctxE (fun _ gv => FsCgsL qep' k (k + 1) gv) 0)
    (_hp : sokE Ph pE (fun _ _ => True) 0) (ht : sokE Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hγ : sokE Ph γE (fun _ γv => fsΓOK k γv) 0) (hσ : sokE Ph σE (fun _ σv => fsSvOK k σv) 0)
    (hr : sokE Ph rE (fun _ _ => True) 0) :
    sokC Ph ((hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0).startSend hE ctxE pE tE γE σE rE)
      (fun _ (y : Option (FsΓ Pt × Pt × BitVec 256 × Option FsSS) × FsHs ℓ Pt) =>
        fsHsMid ℓ q n i k y.2 ∧
        ∀ γ' T' σ' ss, y.1 = some (γ', T', σ', ss) →
          (BitCodec.encode T').length ≤ 512 ∧ fsΓOK (k + 1) γ' ∧ fsSvOK (k + 1) σ' ∧ fsSsvOK k ss)
      (62000000 * (q + 1) + 51000000) := by
  have hs := fits_fsStep_bounds hWin.1 hq32 hk
  have hep := fits_fsEpoch_bounds hWin.1 hq32 hqep hi
  exact sessOK_cpaC_mb.mp
    ((fsStartSendC_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := A) (Wd := Wd)
      (qep := q) (k := 2 * k) (trRawCap := fsTrRawCap ℓ) (ptCap := 512) (natCap := fsCapNat)
      (crBits := fsAnsCap ℓ q n .cr) (q + 1) ⟨false, none, i⟩ 0 hs.1 hs.2.1 hs.2.2.1 hep.1 hs.2.2.1 hs.2.2.2.1
      (fun p1 p2 _ _ => mc.ptEq_le p1 p2) mc.ckaSend_ok mc.prngUp_ok mc.fsInitS_ok
      mc.samp_ccoins_ok mc.samp_i_ok mc.samp_k_ok (ctxE := ctxE) (pE := pE)
      (sessOK_cpaE_mb.mpr hh) ((sessOK_cpaE_mb.mpr ht).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (sessOK_cpaE_mb.mpr hγ) (sessOK_cpaE_mb.mpr hσ) (sessOK_cpaE_mb.mpr hr)).conseq
      (fun _ h => h)
      (fun _ y _ ⟨hh', hg⟩ => ⟨hh', fun γ' T' σ' ss hEq => by
        obtain ⟨h1, h2, h3⟩ := hg γ' T' σ' ss hEq
        exact ⟨h2, h1, trivial, fun ss0 hs0 => by rw [h3 ss0 hs0]; exact Nat.zero_le _⟩⟩)
      (by clear! A Wd; dsimp only [fsRootBranchBudget]; omega))

private theorem fsFsSend_hook_ok (hWin : RAMWordWindow w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i k : ℕ}
    (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hk : k ≤ q)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : FsEnv Γh → Prop}
    (hE : Expr OO Γh (FsHsSrcTy ℓ Pt)) (ctxE : Expr OO Γh (cGsTy (FsVpSrcTy ℓ Pt)))
    (pE : Expr OO Γh .bool) (tE : Expr OO Γh .nat) (ssE : Expr OO Γh (.opt (.base .ss)))
    (hdrE : Expr OO Γh (ckaHdrTy _ _ _ _ _ _ _ _ _ _ _ _)) (mE : Expr OO Γh (.base .msg))
    (pairE : Expr OO Γh (.opt (.prod (.base .msg) (.base .msg))))
    (hh : sokE Ph hE (fun _ hv => fsHsMid ℓ q n i k hv) 0)
    (hctx : sokE Ph ctxE (fun _ gv => FsCgsL qep' k (k + 1) gv) 0)
    (hp : sokE Ph pE (fun _ _ => True) 0) (_ht : sokE Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hss : sokE Ph ssE (fun _ ssv => fsSsvOK k ssv) 0)
    (hhdr : sokE Ph hdrE (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe 512 hd.2) 0)
    (hm : sokE Ph mE (fun _ mv => fsMOK mv) 0) (hpair : sokE Ph pairE (fun _ pv => fsPairOK pv) 0) :
    sokC Ph ((hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0).fsSend hE ctxE pE tE ssE hdrE mE pairE)
      (fun _ (y : Option (Option FsSS × FsLct) × FsHs ℓ Pt) =>
        fsHsOK ℓ q n i (k + 1) y.2 ∧
        ∀ v' ct, y.1 = some (v', ct) → fsSsvOK (k + 1) v' ∧ fsCtOKL ℓ k ct)
      (240000 * ℓ + 2800300000) := by
  have hs := fits_fsStep_bounds hWin.1 hq32 hk
  have hep := fits_fsEpoch_bounds hWin.1 hq32 hqep hi
  exact sessOK_cpaC_mb.mp
    ((fsFsSendC_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := A) (Wd := Wd)
      1 (fits_const_le hWin.1 (by norm_num)) (qep := q) (k := 2 * k + 1) (tStar := i)
      (trRawCap := fsTrRawCap ℓ) (localRawCap := fsLocalRawCap ℓ)
      (pqCap := fsMCap ℓ) (adCap := fsMCap ℓ) (ptCap := 512) (natCap := fsCapNat)
      (crBits := fsAnsCap ℓ q n .cr) (fsLocalRawCap_le_trRawCap ℓ) hs.2.2.2.1 hs.2.2.2.2.1
      (mc.qry_cs_ok.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      mc.qry_tr_ok mc.qry_ch_ok mc.fsSend_ok (tE := tE) (sessOK_cpaE_mb.mpr hh)
      ((sessOK_cpaE_mb.mpr hctx).conseq (fun _ h => h) (fun _ gv _ hgv l hl => hep.2 l (hgv.2.2.2.2.2.2.1 l hl)) le_rfl)
      (sessOK_cpaE_mb.mpr hp)
      ((sessOK_cpaE_mb.mpr hss).conseq (fun _ h => h) (fun _ ssv _ hssv ss hEq => le_trans (hssv ss hEq) (Nat.le_succ _)) le_rfl)
      ((sessOK_cpaE_mb.mpr hhdr).conseq (fun _ h => h) (fun _ hd _ ⟨h1, h2⟩ => ⟨le_trans h1 (Nat.add_le_add_right hk 1), h2⟩) le_rfl)
      (sessOK_cpaE_mb.mpr hm)
      ((sessOK_cpaE_mb.mpr hpair).conseq (fun _ h => h)
        (fun _ pv _ hpv => ⟨fun _ _ _ _ hp2 hm1 hm2 => ⟨hp2, hm1, hm2⟩,
          fun mp hmp _ _ hp2 => let ⟨hm0, hm1⟩ := hpv mp hmp; ⟨hp2, hm0.1, hm0.2, hm1.1, hm1.2⟩⟩) le_rfl)).conseq
      (fun _ h => h)
      (fun _ y _ ⟨hh', hy⟩ => ⟨by simpa [fsHsOK, Nat.mul_add] using hh',
        fun v' ct hEq => by
          obtain ⟨h1, h2, h3⟩ := hy v' ct hEq
          exact ⟨fun ss' hs' => by simpa [Nat.mul_add] using h1 ss' hs', ⟨h2, h3⟩⟩⟩)
      (by clear! A Wd; omega))

/-- **`transmitEC`** `SessOK` on `FsEsInv` (`≤ 240000 * ℓ + 2900000000 * (q + 2)`). -/
theorem transmitEC_fs_esInv_sessOK (hWin : RAMWordWindow w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i k : ℕ}
    (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hk : k ≤ q)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {es : Expr OO Γ (FsEsSrcTy ℓ Pt)}
    {arg : Expr OO Γ (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins))))}
    (hes : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB es)
      (fun _ ev => FsEsInv qep' q n i k ev) 0)
    (harg : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB arg)
      (fun _ (av : Bool × CM ℓ Pt × Option (BitVec 256)) => fsMOK av.2.1 ∧ True) 0) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB
        (transmitEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
          (q + 1) (2 + 1) qep' (redFsPolUni 1 i) es arg))
      (fun _ (out : Option (CHdrCt ℓ Pt) × FsEs ℓ Pt) =>
        FsEsInv qep' q n i (k + 1) out.2 ∧
        ∀ hc, out.1 = some hc →
          hc.1.1 ≤ k + 1 ∧ optPtBitsLe 512 hc.1.2 ∧ fsCtOKL ℓ k hc.2)
      (240000 * ℓ + 2900000000 * (q + 2)) := by
  have hMain := transmitEC_sessOK
    (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II)
    (sMac := fsSMac0) (qMac := fsQMac0) (fsInvMono ℓ q n i)
    (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0) (fsEngineFits hWin.1 hq32 hqep hi hk)
    (hsMid := fsHsMid ℓ q n i k)
    (fun _ h => FsHsInv.mono (by omega : 2 * k ≤ 2 * k + 1) h)
    (fun _ h => FsHsInv.mono (by omega : 2 * k + 1 ≤ 2 * (k + 1)) h)
    mc.bytesLit_le mc.u64Lit_le mc.bv256Lit_le
    (rOK := fun _ => True) (mOK := fsMOK) (pairOK := fsPairOK) (ctOK := fsCtOKL ℓ k)
    (fun _ h => by cases h) ⟨Nat.zero_le _, Nat.zero_le _⟩ (fun _ h => h) (fun _ h => h.2)
    (BstartSend := 62000000 * (q + 1) + 51000000) (BfsSend := 240000 * ℓ + 2800300000)
    (fun hE ctxE pE tE γE σE rE hh hctx hp ht hγ hσ hr =>
      fsStartSend_hook_ok hWin hq32 hqep hi hk mc hE ctxE pE tE γE σE rE hh hctx hp ht hγ hσ hr)
    (fun hE ctxE pE tE ssE hdrE mE pairE hh hctx hp ht hss hhdr hm hpair =>
      fsFsSend_hook_ok hWin hq32 hqep hi hk mc hE ctxE pE tE ssE hdrE mE pairE hh hctx hp ht hss hhdr hm hpair)
    (sessOK_cpaE_mb.mp hes) (sessOK_cpaE_mb.mp harg)
  exact sessOK_cpaC_mb.mpr (hMain.conseq (fun _ h => h) (fun _ _ _ h => h) (by clear! A Wd P; omega))

/-- **`challEC`** `SessOK` on `FsEsInv` (`≤ 240000 * ℓ + 2900000000 * (q + 2)`). -/
theorem challEC_fs_esInv_sessOK (hWin : RAMWordWindow w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i k : ℕ}
    (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hk : k ≤ q)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {es : Expr OO Γ (FsEsSrcTy ℓ Pt)}
    {arg : Expr OO Γ (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))}
    (hes : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB es)
      (fun _ ev => FsEsInv qep' q n i k ev) 0)
    (harg : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB arg)
      (fun _ (av : Bool × CM ℓ Pt × CM ℓ Pt × Option (BitVec 256)) =>
        fsMOK av.2.1 ∧ fsMOK av.2.2.1 ∧ True) 0) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB
        (challEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
          (q + 1) (2 + 1) qep' (modeCfgEC OO ⟨false, none, i⟩) (redFsPolUni 1 i) es arg))
      (fun _ (out : Option (CHdrCt ℓ Pt) × FsEs ℓ Pt) =>
        FsEsInv qep' q n i (k + 1) out.2 ∧
        ∀ hc, out.1 = some hc →
          hc.1.1 ≤ k + 1 ∧ optPtBitsLe 512 hc.1.2 ∧ fsCtOKL ℓ k hc.2)
      (240000 * ℓ + 2900000000 * (q + 2)) := by
  have hep := fits_fsEpoch_bounds hWin.1 hq32 hqep hi
  have hMain := challEC_sessOK
    (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II)
    (sMac := fsSMac0) (qMac := fsQMac0) (fsInvMono ℓ q n i)
    (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0) (modeCfgEC OO ⟨false, none, i⟩)
    (fsEngineFits hWin.1 hq32 hqep hi hk) (hsMid := fsHsMid ℓ q n i k)
    (fun _ h => FsHsInv.mono (by omega : 2 * k ≤ 2 * k + 1) h)
    (fun _ h => FsHsInv.mono (by omega : 2 * k + 1 ≤ 2 * (k + 1)) h)
    mc.bytesLit_le mc.u64Lit_le mc.bv256Lit_le
    (rOK := fun _ => True) (mOK := fsMOK) (pairOK := fsPairOK) (ctOK := fsCtOKL ℓ k)
    (fun _ _ h0 h1 _ hs => by injection hs with hs; subst hs; exact ⟨h0, h1⟩)
    ⟨Nat.zero_le _, Nat.zero_le _⟩ (fun _ h => h) (fun _ h => h.2)
    (fun _ he => modeCfgEC_challOKE_sessOK (W := FsG Pt ℓ) (idOf := idOf) (B0 := fsB0 q)
      (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II)
      (sMac := fsSMac0) (qMac := fsQMac0) ⟨false, none, i⟩ hep.1 he)
    (fun e _ _ _ hb hm0 hm1 => (modeCfgEC_challMsgE_sessOK (W := FsG Pt ℓ) (idOf := idOf) (B0 := fsB0 q)
      (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II)
      (sMac := fsSMac0) (qMac := fsQMac0) ⟨false, none, i⟩ (e := e) hb hm0 hm1).conseq
      (fun _ h => h) (fun _ _ _ h => h) le_rfl)
    (BstartSend := 62000000 * (q + 1) + 51000000) (BfsSend := 240000 * ℓ + 2800300000)
    (fun hE ctxE pE tE γE σE rE hh hctx hp ht hγ hσ hr =>
      fsStartSend_hook_ok hWin hq32 hqep hi hk mc hE ctxE pE tE γE σE rE hh hctx hp ht hγ hσ hr)
    (fun hE ctxE pE tE ssE hdrE mE pairE hh hctx hp ht hss hhdr hm hpair =>
      fsFsSend_hook_ok hWin hq32 hqep hi hk mc hE ctxE pE tE ssE hdrE mE pairE hh hctx hp ht hss hhdr hm hpair)
    (sessOK_cpaE_mb.mp hes) (sessOK_cpaE_mb.mp harg)
  exact sessOK_cpaC_mb.mpr (hMain.conseq (fun _ h => h) (fun _ _ _ h => h) (by clear! A Wd P; omega))

private theorem fsStartRecv_hook_ok (hWin : RAMWordWindow w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i k : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : FsEnv Γh → Prop}
    (hE : Expr OO Γh (FsHsSrcTy ℓ Pt)) (ctxE : Expr OO Γh (cGsTy (FsVpSrcTy ℓ Pt)))
    (pE : Expr OO Γh .bool) (tE : Expr OO Γh .nat)
    (γE : Expr OO Γh (.base .γ)) (σE : Expr OO Γh (.base .sig)) (tnE : Expr OO Γh (.base .t))
    (hh : sokE Ph hE (fun _ hv => fsHsOK ℓ q n i k hv) 0)
    (_hctx : sokE Ph ctxE (fun _ gv => FsCgs qep' k gv) 0)
    (_hp : sokE Ph pE (fun _ _ => True) 0) (ht : sokE Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hγ : sokE Ph γE (fun _ γv => fsΓOK k γv) 0) (hσ : sokE Ph σE (fun _ σv => fsSvOK k σv) 0)
    (htn : sokE Ph tnE (fun _ tnv => (BitCodec.encode tnv).length ≤ 512) 0) :
    sokC Ph ((hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0).startRecv hE ctxE pE tE γE σE tnE)
      (fun _ (y : Option (Option (FsΓ Pt × BitVec 256 × Option FsRS)) × FsHs ℓ Pt) =>
        fsHsOK ℓ q n i k y.2 ∧
        ∀ inner γ' σ' rsv, y.1 = some inner → inner = some (γ', σ', rsv) →
          fsΓOK k γ' ∧ fsSvOK k σ' ∧ fsRsvOK k rsv ∧ fsRsvCost rsv = 0)
      6450000 := by
  have hep := fits_fsEpoch_bounds hWin.1 hq32 hqep hi
  exact sessOK_cpaC_mb.mp
    ((fsStartRecvC_priv_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := A) (Wd := Wd)
      (qep := q) (k := 2 * k) (trRawCap := fsTrRawCap ℓ) (ptCap₁ := 512) (ptCap₂ := 512)
      (natCap := fsCapNat) (crBits := fsAnsCap ℓ q n .cr) (q + 1) none i 0 hep.1
      (fun p1 p2 _ _ => mc.ptEq_le p1 p2) mc.ckaReceive_ok mc.fsInitR_ok (ctxE := ctxE) (pE := pE)
      (sessOK_cpaE_mb.mpr hh) ((sessOK_cpaE_mb.mpr ht).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
      (sessOK_cpaE_mb.mpr hγ) (sessOK_cpaE_mb.mpr hσ) (sessOK_cpaE_mb.mpr htn)).conseq
      (fun _ h => h)
      (fun _ y _ ⟨_, _, hh', hg⟩ => ⟨hh', fun inner γ' σ' rsv h1 h2 => by
        obtain ⟨hγ', _, hrs⟩ := hg γ' σ' rsv (by rw [h1, h2])
        refine ⟨hγ', trivial, fun rs hr => by rw [(hrs rs hr).1]; exact Nat.zero_le _, ?_⟩
        cases rsv with
        | none => rfl
        | some rs => rcases rs with ⟨_, _, sk⟩; have hsk : sk = [] := (hrs _ rfl).2; dsimp only [fsRsvCost]; rw [hsk]; rfl⟩)
      (by omega))

private theorem fsFsRecv_hook_ok (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {qep : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i k : ℕ} (hk : k ≤ q)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : FsEnv Γh → Prop}
    (hE : Expr OO Γh (FsHsSrcTy ℓ Pt)) (ctxE : Expr OO Γh (cGsTy (FsVpSrcTy ℓ Pt)))
    (pE : Expr OO Γh .bool) (tE : Expr OO Γh .nat) (rsE : Expr OO Γh (.opt (.base .rs)))
    (hdrE : Expr OO Γh (ckaHdrTy _ _ _ _ _ _ _ _ _ _ _ _)) (eE : Expr OO Γh (.base .ct))
    (recE : Expr OO Γh (.opt cRecTy))
    (hh : sokE Ph hE (fun _ hv => fsHsOK ℓ q n i k hv) 0)
    (_hctx : sokE Ph ctxE (fun _ gv => FsCgs qep' k gv) 0)
    (_hp : sokE Ph pE (fun _ _ => True) 0) (_ht : sokE Ph tE (fun _ tv => tv ≤ k + 1) 0)
    (hrs : sokE Ph rsE (fun ρh rsv => rsv = (compilePureAuxExpr MB₀ rsE).eval ρh ∧ fsRsvOK k rsv) 0)
    (hhdr : sokE Ph hdrE (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe 512 hd.2) 0)
    (he : sokE Ph eE (fun _ (ev : FsLct) => ev.2.1.1.length ≤ fsWLen ℓ n) 0)
    (hrec : sokE Ph recE (fun _ (ro : Option (CRec ℓ Pt)) => ∀ r1, ro = some r1 → RecInv qep' k (fsTrRawCap ℓ) (fsMCap ℓ) 512 r1) 0) :
    sokC Ph ((hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0).fsRecv hE ctxE pE tE rsE hdrE eE recE)
      (fun ρh (y : Option (Option (Option FsRS × ℕ × CM ℓ Pt)) × FsHs ℓ Pt) =>
        fsHsOK ℓ q n i (k + 1) y.2 ∧
        ∀ inner v' idx mOut, y.1 = some inner → inner = some (v', idx, mOut) →
          fsRsvOK (k + 1) v' ∧ fsRsvCost v' ≤ fsRsvCost ((compilePureAuxExpr MB₀ rsE).eval ρh) + maxForwardJumps ∧
          fsRrMsgOK ℓ n (idx, mOut))
      (495 * n + 80000 * ℓ + 813080000 * q + 160000000000) := by
  have hs := fits_fsStep_bounds hWin.1 hq32 hk
  have hb0 := fits_fsB0 hWin.1 hq32
  have hio := fits_fsRecv_io hWin hℓ hW
  exact sessOK_cpaC_mb.mp
    ((fsFsRecvC_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := A) (Wd := Wd)
      hWin.1 (q + 1) (fsB0 q) hs.1 (qep := q) (k := 2 * k) (tStar := i) (trRawCap := fsTrRawCap ℓ)
      (wLen := fsWLen ℓ n) (mCap := fsMCap ℓ) (ptCap₁ := 512) (ptCap₂ := 512) (natCap := fsCapNat)
      (crBits := fsAnsCap ℓ q n .cr) hio.1 hb0.2 hs.2.2.2.2.2.1 hs.2.2.2.2.2.2 (fsB0_le_fsCapNat hq32)
      (two_fsMCap_le_fsWLen ℓ n) (ChalMsgOK := FsChalMsgOK ℓ n) (fun m hm => fsRecMsgOK_of_wLen m hm)
      (fun p1 p2 _ _ => mc.ptEq_le p1 p2) (fun x y hx _ => mc.bytesEq_trRaw_le x y hx)
      mc.u64Eq_le mc.bv256Eq_le mc.qry_ij_ok mc.qry_dl_ok mc.fsRecv_ok
      (ctxE := ctxE) (pE := pE) (tE := tE) (sessOK_cpaE_mb.mpr hh) (sessOK_cpaE_mb.mpr hrs)
      (fun _ rs _ ⟨_, hr⟩ => hr rs rfl)
      ((sessOK_cpaE_mb.mpr hhdr).conseq (fun _ h => h) (fun _ _ _ h => h.2) le_rfl)
      ((sessOK_cpaE_mb.mpr he).conseq (fun _ h => h) (fun _ _ _ h => ⟨h, fun _ hp => ⟨⟨hp, h⟩, ⟨hp, h⟩⟩⟩) le_rfl)
      ((sessOK_cpaE_mb.mpr hrec).conseq (fun _ h => h)
        (fun _ ro _ hro r hr => ⟨(hro r hr).2.2.1, (hro r hr).2.2.2.1⟩) le_rfl)).conseq
      (fun _ h => h)
      (fun _ y _ ⟨rsv0, ⟨hrEq, hrOK⟩, hh', hy⟩ =>
        ⟨FsHsInv.mono (by omega : 2 * k + 1 ≤ 2 * (k + 1)) hh',
         fun inner v' idx mOut h1 h2 => by
           obtain ⟨hidx, hm, _, hsome⟩ := hy v' idx mOut (by rw [h1, h2])
           refine ⟨fun rs' hv' => ?_, ?_, ⟨hidx, hm⟩⟩
           · obtain ⟨rs, hrs0, hle1, _⟩ := hsome rs' hv'
             have hrsBound := hrOK rs hrs0
             calc rs'.2.1 ≤ rs.2.1 + maxForwardJumps + 1 := hle1
               _ ≤ (2 * k) * (maxForwardJumps + 1) + (maxForwardJumps + 1) := by omega
               _ = (2 * k + 1) * (maxForwardJumps + 1) := by ring
               _ ≤ (2 * (k + 1)) * (maxForwardJumps + 1) := Nat.mul_le_mul_right _ (by omega)
           · rw [← hrEq]
             cases v' with
             | none => exact Nat.zero_le _
             | some rs' =>
                 obtain ⟨rs, hrs0, _, hsk⟩ := hsome rs' rfl; subst hrs0
                 rcases rs' with ⟨_, _, sk'⟩; rcases rs with ⟨_, _, sk⟩
                 dsimp only [fsRsvCost] at hsk ⊢
                 have hmLe : min (fsB0 q) sk.length ≤ sk.length := Nat.min_le_right _ _; omega⟩)
      (by clear! A Wd; omega))

private theorem fsCommit_hook_ok {i k : ℕ} {Γh : List (Ty (Fig8CkaSig ℓ Pt))} {Ph : FsEnv Γh → Prop}
    {Qvp : FsVp ℓ Pt → Prop}
    (hE : Expr OO Γh (FsHsSrcTy ℓ Pt)) (ctxE : Expr OO Γh (cGsTy (FsVpSrcTy ℓ Pt)))
    (pE : Expr OO Γh .bool) (oldE newE : Expr OO Γh (FsVpSrcTy ℓ Pt))
    (hh : sokE Ph hE (fun _ hv => fsHsOK ℓ q n i (k + 1) hv) 0)
    (hnew : sokE Ph newE (fun _ v => Qvp v) 0) :
    sokC Ph ((hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0).commit hE ctxE pE oldE newE)
      (fun _ (y : Option (FsVp ℓ Pt) × FsHs ℓ Pt) =>
        fsHsOK ℓ q n i (k + 1) y.2 ∧ ∀ new', y.1 = some new' → Qvp new') 0 :=
  sessOK_cpaC_mb.mp
    ((fsCommitC_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := A) (Wd := Wd)
      (ctxE := ctxE) (pE := pE) (oldE := oldE)
      (sessOK_cpaE_mb.mpr hh) (sessOK_cpaE_mb.mpr hnew)).conseq
      (fun _ h => h) (fun _ _ _ ⟨⟨_, hEq, hvp⟩, hh'⟩ => ⟨hh', fun _ hn => by rw [hEq] at hn; cases hn; exact hvp⟩) le_rfl)

/-- **`deliverEC`** `SessOK` on `FsEsInv` (`≤ 495 * n + 81000 * ℓ + 85000000000 * (q + 2)`). -/
theorem deliverEC_fs_esInv_sessOK (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {qep : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i k : ℕ}
    (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hk : k ≤ q)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {es : Expr OO Γ (FsEsSrcTy ℓ Pt)}
    {arg : Expr OO Γ (.prod .bool (ckaHdrCtTy _ _ _ _ _ _ _ _ _ _ _ _))}
    (hes : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB es)
      (fun _ ev => FsEsInv qep' q n i k ev) 0)
    (harg : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB arg)
      (fun _ (av : Bool × CHdrCt ℓ Pt) => optPtBitsLe 512 av.2.1.2 ∧ av.2.2.2.1.1.length ≤ fsWLen ℓ n) 0) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB
        (deliverEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
          (q + 1) maxForwardJumps (modeCfgEC OO ⟨false, none, i⟩) es arg))
      (fun _ (out : Option (CRR ℓ Pt) × FsEs ℓ Pt) =>
        FsEsInv qep' q n i (k + 1) out.2 ∧
        ∀ rr, out.1 = some rr →
          ∀ t' i' mo', rr = .inr (t', i', mo') →
            t' ≤ k + 1 ∧ i' ≤ fsCapNat ∧ (∀ m', mo' = some m' → fsRrMsgOK ℓ n (i', m')))
      (495 * n + 81000 * ℓ + 85000000000 * (q + 2)) := by
  have hio := fits_fsRecv_io hWin hℓ hW
  have hMain := deliverEC_eq_sessOK
    (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II)
    (sMac := fsSMac0) (qMac := fsQMac0) (fsInvMono ℓ q n i)
    (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0) (modeCfgEC OO ⟨false, none, i⟩)
    (fsEngineFits hWin.1 hq32 hqep hi hk) (le_trans hk (by dsimp only [fsCapNat]; omega)) hio.1 hio.2.1 hio.2.2
    (wPtCap := 512) (wLen := fsWLen ℓ n) (mOutCap := fsMOutCap ℓ n)
    (fun p1 p2 _ _ => mc.ptEq_le p1 p2) (fun x y hx _ => mc.bytesEq_trRaw_le x y hx)
    mc.u64Eq_le mc.bv256Eq_le mc.u32Eq_le (fun x y _ hy => mc.bytesEq_mCap_le x y hy)
    mc.bv256Eq_le (fun x y _ hy => mc.bytesEq_mCap_le x y hy) mc.plainEq_le
    (rrMsgOK := fsRrMsgOK ℓ n) (fun _ mOut h => ⟨h.1, fsChalMsgOK_bounds mOut h.2⟩)
    (BstartRecv := 6450000) (BfsRecv := 495 * n + 80000 * ℓ + 813080000 * q + 160000000000) (Bcommit := 0)
    (fun hE ctxE pE tE γE σE tnE hh hctx hp ht hγ hσ htn =>
      fsStartRecv_hook_ok hWin hq32 hqep hi mc hE ctxE pE tE γE σE tnE hh hctx hp ht hγ hσ htn)
    (fun hE ctxE pE tE rsE hdrE eE recE hh hctx hp ht hrs hhdr he hrec =>
      fsFsRecv_hook_ok hWin hℓ hW hq32 hk mc hE ctxE pE tE rsE hdrE eE recE hh hctx hp ht hrs hhdr he hrec)
    (fun hE ctxE pE oldE newE hh _ _ _ hnew => fsCommit_hook_ok hE ctxE pE oldE newE hh hnew)
    (sessOK_cpaE_mb.mp hes) (sessOK_cpaE_mb.mp harg)
  exact sessOK_cpaC_mb.mpr (hMain.conseq (fun _ h => h) (fun _ _ _ h => h) (by clear! A Wd P; omega))

/-- **`injectEC`** `SessOK` on `FsEsInv` (`≤ 495 * n + 81000 * ℓ + 85000000000 * (q + 2)`). -/
theorem injectEC_fs_esInv_sessOK (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {qep : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i k : ℕ}
    (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hk : k ≤ q)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {es : Expr OO Γ (FsEsSrcTy ℓ Pt)}
    {arg : Expr OO Γ (.prod .bool (ckaHdrCtTy _ _ _ _ _ _ _ _ _ _ _ _))}
    (hes : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB es)
      (fun _ ev => FsEsInv qep' q n i k ev) 0)
    (harg : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB arg)
      (fun _ (av : Bool × CHdrCt ℓ Pt) => optPtBitsLe 512 av.2.1.2 ∧ av.2.2.2.1.1.length ≤ fsWLen ℓ n) 0) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB
        (injectEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
          (q + 1) (2 + 1) qep' (modeCfgEC OO ⟨false, none, i⟩) es arg))
      (fun _ (out : Option (CRR ℓ Pt) × FsEs ℓ Pt) =>
        FsEsInv qep' q n i (k + 1) out.2 ∧
        ∀ rr, out.1 = some rr →
          ∀ t' i' mo', rr = .inr (t', i', mo') →
            t' ≤ k + 1 ∧ i' ≤ fsCapNat ∧ (∀ m', mo' = some m' → fsRrMsgOK ℓ n (i', m')))
      (495 * n + 81000 * ℓ + 85000000000 * (q + 2)) := by
  have hep := fits_fsEpoch_bounds hWin.1 hq32 hqep hi
  have hMain := injectEC_eq_sessOK
    (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II)
    (sMac := fsSMac0) (qMac := fsQMac0) (fsInvMono ℓ q n i)
    (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0) (modeCfgEC OO ⟨false, none, i⟩)
    (fsEngineFits hWin.1 hq32 hqep hi hk) (fits_fsRecv_io hWin hℓ hW).1
    (wPtCap := 512) (wLen := fsWLen ℓ n) (mOutCap := fsMOutCap ℓ n)
    (fun p1 p2 _ _ => mc.ptEq_le p1 p2) (fun x y hx _ => mc.bytesEq_trRaw_le x y hx)
    mc.u64Eq_le mc.bv256Eq_le (rrMsgOK := fsRrMsgOK ℓ n) (fun _ mOut h => ⟨h.1, fsChalMsgOK_bounds mOut h.2⟩)
    (fun _ he => modeCfgEC_injectFullE_sessOK (W := FsG Pt ℓ) (idOf := idOf) (B0 := fsB0 q)
      (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II)
      (sMac := fsSMac0) (qMac := fsQMac0) ⟨false, none, i⟩ hep.1 he)
    (BstartRecv := 6450000) (BfsRecv := 495 * n + 80000 * ℓ + 813080000 * q + 160000000000) (Bcommit := 0)
    (fun hE ctxE pE tE γE σE tnE hh hctx hp ht hγ hσ htn =>
      fsStartRecv_hook_ok hWin hq32 hqep hi mc hE ctxE pE tE γE σE tnE hh hctx hp ht hγ hσ htn)
    (fun hE ctxE pE tE rsE hdrE eE recE hh hctx hp ht hrs hhdr he hrec =>
      fsFsRecv_hook_ok hWin hℓ hW hq32 hk mc hE ctxE pE tE rsE hdrE eE recE hh hctx hp ht hrs hhdr he hrec)
    (fun hE ctxE pE oldE newE hh _ _ _ hnew => fsCommit_hook_ok hE ctxE pE oldE newE hh hnew)
    (sessOK_cpaE_mb.mp hes) (sessOK_cpaE_mb.mp harg)
  exact sessOK_cpaC_mb.mpr (hMain.conseq (fun _ h => h) (fun _ _ _ h => h) (by clear! A Wd P; omega))

private theorem corrEC_hk_sessOK (hWin : RAMWordWindow w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    {qep' i k Breveal : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hk : k ≤ q)
    {ExtVp : FsVp ℓ Pt → Prop} {psOutOK : FsPs Pt → Prop}
    (hkC : HooksC OO II (.base .γ) (.base .sig) (.opt (.base .ss)) (.opt (.base .rs)) (FsHsSrcTy ℓ Pt))
    (hReveal : ∀ {Γr : List (Ty (Fig8CkaSig ℓ Pt))} {Pr : FsEnv Γr → Prop}
        (hE : Expr OO Γr (FsHsSrcTy ℓ Pt)) (ctxE : Expr OO Γr (cGsTy (FsVpSrcTy ℓ Pt)))
        (pE : Expr OO Γr .bool) (vpE : Expr OO Γr (FsVpSrcTy ℓ Pt)),
      sokE Pr hE (fun _ hv => fsHsOK ℓ q n i k hv) 0 →
      sokE Pr vpE (fun _ vp => VpInv fsΓOK fsSvOK fsSsvOK fsRsvOK fsRsvCost 0 maxForwardJumps 512 k vp ∧ ExtVp vp) 0 →
      sokC Pr (hkC.reveal hE ctxE pE vpE)
        (fun _ (y : Option (FsPs Pt) × FsHs ℓ Pt) => fsHsOK ℓ q n i (k + 1) y.2 ∧ ∀ st, y.1 = some st → psOutOK st) Breveal)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {P : FsEnv Γ → Prop}
    {es : Expr OO Γ (FsEsSrcTy ℓ Pt)} {p : Expr OO Γ .bool}
    (hes : sokE P es (fun _ (ev : FsEs ℓ Pt) => FsEsInv qep' q n i k ev ∧ ExtVp ev.1.1.1 ∧ ExtVp ev.1.1.2) 0)
    (hp : sokE P p (fun _ _ => True) 0) :
    sokC P (corrEC hkC (q + 1) (redFsPolUni 1 i) es p)
      (fun _ (out : Option (FsPs Pt) × FsEs ℓ Pt) =>
        (FsEsInv qep' q n i (k + 1) out.2 ∧ ExtVp out.2.1.1.1 ∧ ExtVp out.2.1.1.2) ∧
        ∀ st, out.1 = some st → psOutOK st) Breveal := by
  have hf := fsEngineFits hWin.1 hq32 hqep hi hk
  have hMono := fsInvMono (Pt := Pt) ℓ q n i
  let tupTy : Ty (Fig8CkaSig ℓ Pt) := .prod (FsEsSrcTy ℓ Pt) .bool
  let es0E : Expr OO (tupTy :: Γ) (FsEsSrcTy ℓ Pt) := .fst (Expr.var (Γ := tupTy :: Γ) .zero)
  let s0E : Expr OO (tupTy :: Γ) (cGsTy (FsVpSrcTy ℓ Pt)) := esG es0E
  let p0E : Expr OO (tupTy :: Γ) .bool := .snd (Expr.var (Γ := tupTy :: Γ) .zero)
  dsimp only [corrEC]
  refine sessOK_le (Nat.zero_add Breveal).le (cpaMB_let (Bb := Breveal) (cpaMB_pair hes hp) ?_)
  refine exposeGoalP ?_; intro P1
  have hRef : sokE P1 (orE (esAbort es0E) (orE (cGsWin s0E) (.not (cCorrAllowedE (q + 1) s0E p0E)))) (fun _ _ => True) 0 :=
    (cpaMB_orE (mbTriv (esAbort es0E) rfl (fun _ _ _ => trivial))
      (cpaMB_orE (mbTriv (cGsWin s0E) rfl (fun _ _ _ => trivial))
        (cpaMB_not (cCorrAllowedE_sessOK (W := FsG Pt ℓ) (idOf := idOf) (B0 := fsB0 q)
          (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II)
          (sMac := fsSMac0) (qMac := fsQMac0) (q + 1) hf.fits_L (Γ := tupTy :: Γ) (P := P1) (s := s0E) (p := p0E)
          (mbTriv s0E rfl (fun _ _ _ => trivial)) (mbTriv p0E rfl (fun _ _ _ => trivial)))))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hesRef : sokE P1 es0E (fun _ (e : FsEs ℓ Pt) => FsEsInv qep' q n i (k + 1) e ∧ ExtVp e.1.1.1 ∧ ExtVp e.1.1.2) 0 :=
    mbVar es0E fun ρ' hP _ => by
      rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact ⟨hP.2.1.1.mono hMono (Nat.le_succ k), hP.2.1.2⟩
  refine sessOK_le (Nat.zero_add Breveal).le
    (cpaMB_ite_u (Bbody := Breveal) hRef
      (sessOK_conseqQ (Nat.zero_le _) (fun _ ⟨_, _⟩ _ ⟨ho, hes'⟩ => ⟨hes', fun _ h => by rw [ho] at h; cases h⟩)
        (cpaMB_ret (cpaMB_pair (cpaMB_none (ckaPsTy _ _ _ _ _ _ _ _ _ _ _ _) (P := P1)) hesRef))) ?_)
  have hAfter := cAfterCorrE_sessOK (W := FsG Pt ℓ) (idOf := idOf) (B0 := fsB0 q)
    (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
    (vpOK := VpInv fsΓOK fsSvOK fsSsvOK fsRsvOK fsRsvCost 0 maxForwardJumps 512 k)
    (L := q + 1) (qep := qep') (k := k) (rawCap := fsTrRawCap ℓ) (mCap := fsMCap ℓ)
    (ptCap := 512) (Bmax := fsCapNat) hf.fits_L hf.hk (Γ := tupTy :: Γ) (P := P1) (s := s0E) (p := p0E)
    (mbVar s0E fun ρ' hP _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hP.2.1.1.1)
    (mbTriv p0E rfl (fun _ _ _ => trivial))
  have hDoom : sokE P1 (orE (leakDoomE (q + 1) (redFsPolUni 1 i) s0E (cAfterCorrE (q + 1) s0E p0E))
      (corrDoomE (redFsPolUni 1 i) s0E p0E)) (fun _ _ => True) 0 :=
    (cpaMB_orE
      (leakDoomE_sessOK (W := FsG Pt ℓ) (idOf := idOf) (B0 := fsB0 q)
        (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
        (q + 1) (redFsPolUni 1 i) hf.fits_L hf.htStar hf.fits_tL (Γ := tupTy :: Γ) (P := P1)
        (g := s0E) (g' := cAfterCorrE (q + 1) s0E p0E)
        (mbTriv s0E rfl (fun _ _ _ => trivial)) (hAfter.conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega : 0 + 0 ≤ 0)))
      (corrDoomE_sessOK (W := FsG Pt ℓ) (idOf := idOf) (B0 := fsB0 q)
        (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
        (redFsPolUni 1 i) hf.htStar hf.fits_tL (Γ := tupTy :: Γ) (P := P1) (g := s0E) (p := p0E)
        (mbTriv s0E rfl (fun _ _ _ => trivial)) (mbTriv p0E rfl (fun _ _ _ => trivial)))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  refine sessOK_le (Nat.zero_add Breveal).le (cpaMB_ite_u (Bbody := Breveal) hDoom ?_ ?_)
  · have hesDoom : sokE P1 (esSetAbort es0E (.bool true))
        (fun _ (e : FsEs ℓ Pt) => FsEsInv qep' q n i (k + 1) e ∧ ExtVp e.1.1.1 ∧ ExtVp e.1.1.2) 0 :=
      (esSetAbort_sessOK (W := FsG Pt ℓ) (idOf := idOf) (B0 := fsB0 q)
        (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
        (vpT := FsVpSrcTy ℓ Pt) (hsT := FsHsSrcTy ℓ Pt)
        (Qes := fun _ (gh : FsCGs ℓ Pt × FsHs ℓ Pt) => (FsCgs qep' (k + 1) gh.1 ∧ fsHsOK ℓ q n i (k + 1) gh.2) ∧ ExtVp gh.1.1.1 ∧ ExtVp gh.1.1.2)
        hesRef (mbTriv (.bool true : Expr OO (tupTy :: Γ) .bool) rfl (fun _ _ _ => trivial))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)
    exact (cpaMB_ret (cpaMB_pair (cpaMB_none (ckaPsTy _ _ _ _ _ _ _ _ _ _ _ _) (P := P1)) hesDoom)).conseq
      (fun _ h => h) (fun _ ⟨_, _⟩ _ ⟨ho, hes'⟩ => ⟨hes', fun _ h => by rw [ho] at h; cases h⟩) (by omega)
  · have hRevealCall := hReveal (Γr := tupTy :: Γ) (Pr := P1) (esH es0E) s0E p0E (pGet (cGsSt s0E) p0E)
      (mbVar (esH es0E) fun ρ' hP _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hP.2.1.1.2)
      (cpaMB_noOp (pGet (cGsSt s0E) p0E) rfl (fun _ _ _ => exprFitsW_pGet_eval _ _ _ trivial trivial) fun ρ' hP _ => by
        rcases ρ' with _ | ⟨⟨_, p0⟩, _⟩; obtain ⟨hes0, heA, heB⟩ := hP.2.1
        cases p0; exact ⟨hes0.1.1, heA⟩; exact ⟨hes0.1.2.1, heB⟩)
    refine sessOK_le (Nat.add_zero Breveal).le (cpaMB_bind (Bb := 0) hRevealCall ?_)
    let rvResTy : Ty (Fig8CkaSig ℓ Pt) := .prod (.opt (ckaPsTy _ _ _ _ _ _ _ _ _ _ _ _)) (FsHsSrcTy ℓ Pt)
    let Γ2 : List (Ty (Fig8CkaSig ℓ Pt)) := rvResTy :: tupTy :: Γ
    refine sessOK_le le_rfl (cpaMB_caseOpt (Bbody := 0) (Qa := fun _ st => psOutOK st)
      (cpaMB_noOp_eq (.fst (Expr.var (Γ := Γ2) .zero)) rfl (fun _ _ _ => trivial))
      (fun ρ2 st hP hEq => by rcases ρ2 with _ | ⟨⟨_, _⟩, _⟩; exact hP.2.2 st hEq.symm) ?_ ?_)
    · refine exposeGoalP ?_; intro P2n
      have hg2 : sokE P2n (esG (.fst (Expr.var (Γ := Γ2) (.succ .zero))))
          (fun _ (g : FsCGs ℓ Pt) => FsCgs qep' (k + 1) g ∧ ExtVp g.1.1 ∧ ExtVp g.1.2) 0 :=
        mbVar _ fun ρ2 hP _ => by
          rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; obtain ⟨hes0, heA, heB⟩ := hP.1.1.2.1
          exact ⟨(hes0.mono hMono (Nat.le_succ k)).1, heA, heB⟩
      have hh2 : sokE P2n (.snd (Expr.var (Γ := Γ2) .zero)) (fun _ hv => fsHsOK ℓ q n i (k + 1) hv) 0 :=
        mbVar _ fun ρ2 hP _ => by rcases ρ2 with _ | ⟨⟨_, _⟩, _⟩; exact hP.1.2.1
      have hab2 : sokE P2n (.bool true : Expr OO Γ2 .bool) (fun _ (_ : Bool) => True) 0 :=
        mbTriv _ rfl (fun _ _ _ => trivial)
      exact (cpaMB_ret (cpaMB_pair (cpaMB_none (ckaPsTy _ _ _ _ _ _ _ _ _ _ _ _) (P := P2n))
        (esMk_sessOK (W := FsG Pt ℓ) (idOf := idOf) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt)
          (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
          (vpT := FsVpSrcTy ℓ Pt) (hsT := FsHsSrcTy ℓ Pt) hg2 hh2 hab2))).conseq
        (fun _ h => h) (fun _ ⟨_, _⟩ _ ⟨ho, ⟨hg, heA, heB⟩, hh', _⟩ => ⟨⟨⟨hg, hh'⟩, heA, heB⟩, fun _ h => by rw [ho] at h; cases h⟩) (by omega)
    · refine exposeGoalP ?_; intro P3
      let Γ3 : List (Ty (Fig8CkaSig ℓ Pt)) := ckaPsTy _ _ _ _ _ _ _ _ _ _ _ _ :: Γ2
      let es3E : Expr OO Γ3 (FsEsSrcTy ℓ Pt) := .fst (Expr.var (Γ := Γ3) (.succ (.succ .zero)))
      let p3E : Expr OO Γ3 .bool := .snd (Expr.var (Γ := Γ3) (.succ (.succ .zero)))
      have hAfterWk : sokE P3 (cAfterCorrE (q + 1) (esG es3E) p3E)
          (fun _ g1 => FsCgs qep' (k + 1) g1 ∧ ExtVp g1.1.1 ∧ ExtVp g1.1.2) 0 :=
        (cAfterCorrE_sessOK (W := FsG Pt ℓ) (idOf := idOf) (B0 := fsB0 q)
          (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
          (vpOK := fun v => VpInv fsΓOK fsSvOK fsSsvOK fsRsvOK fsRsvCost 0 maxForwardJumps 512 (k + 1) v ∧ ExtVp v)
          (L := q + 1) (qep := qep') (k := k) (rawCap := fsTrRawCap ℓ) (mCap := fsMCap ℓ)
          (ptCap := 512) (Bmax := fsCapNat) hf.fits_L hf.hk (Γ := Γ3) (P := P3) (s := esG es3E) (p := p3E)
          (mbVar (esG es3E) fun ρ3 hP _ => by
            have hev : (compilePureAuxExpr MB₀ (esG es3E)).eval ρ3 = (envHd (envTl (envTl ρ3))).1.1 := by
              cases ρ3 with | cons _ ρ2 => cases ρ2 with | cons _ ρ1 => cases ρ1; rfl
            rw [hev]; obtain ⟨hes0, heA, heB⟩ := hP.1.1.2.1
            have hcg := hes0.1.mono_vp (fun _ hv => hv.mono (Nat.le_succ k)
              (fun _ => hMono.γ_mono (Nat.le_succ k)) (fun _ => hMono.sv_mono (Nat.le_succ k))
              (fun _ => hMono.ssv_mono (Nat.le_succ k)) (fun _ => hMono.rsv_mono (Nat.le_succ k))) le_rfl
            exact ⟨⟨hcg.1, heA⟩, ⟨hcg.2.1, heB⟩, hcg.2.2⟩)
          (mbTriv p3E rfl (fun _ _ _ => trivial))).conseq
          (fun _ h => h) (fun _ _ _ hg1 => ⟨hg1.mono_vp (fun _ h => h.1) le_rfl, hg1.1.2, hg1.2.1.2⟩) (by omega)
      have hst3 : sokE P3 (Expr.var (Γ := Γ3) .zero) (fun _ st => psOutOK st) 0 :=
        mbVar _ fun ρ3 hP _ => by rcases ρ3 with _ | ⟨_, _⟩; exact hP.2
      have hh3 : sokE P3 (.snd (Expr.var (Γ := Γ3) (.succ .zero))) (fun _ hv => fsHsOK ℓ q n i (k + 1) hv) 0 :=
        mbVar _ fun ρ3 hP _ => by rcases ρ3 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hP.1.2.1
      have hab3 : sokE P3 (esAbort es3E) (fun _ (_ : Bool) => True) 0 :=
        mbTriv _ rfl (fun _ _ _ => trivial)
      exact sessOK_conseqQ (by omega)
        (fun _ ⟨_, _⟩ _ ⟨⟨_, hst, hoEq⟩, ⟨hg1, heA, heB⟩, hh1, _⟩ =>
          ⟨⟨⟨hg1, hh1⟩, heA, heB⟩, fun _ hEq => by rw [hoEq] at hEq; cases hEq; exact hst⟩)
        (cpaMB_ret (cpaMB_pair (cpaMB_some hst3)
          (esMk_sessOK (W := FsG Pt ℓ) (idOf := idOf) (B0 := fsB0 q) (I := fsaeadHeaderIface ℓ Pt)
            (hw0 := hw0) (A := A) (Wd := Wd) (I₁ := II) (sMac := fsSMac0) (qMac := fsQMac0)
            (vpT := FsVpSrcTy ℓ Pt) (hsT := FsHsSrcTy ℓ Pt) hAfterWk hh3 hab3)))

/-- **`corrEC`** `SessOK` parameterized by `{ExtVp : FsVp ℓ Pt → Prop}`
(`≤ 35000000000 * (q + 2)`), preserving both `FsEsInv` and `ExtVp` while establishing
`Fig8ROutBound` Arm 2 directly via `fsRevealC_priv_sessOK` + `fig8ROutBound_arm2_fsPriv`! -/
theorem corrEC_fs_sessOK (hWin : RAMWordWindow w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {qep' i k : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hk : k ≤ q)
    {ExtVp : FsVp ℓ Pt → Prop}
    (hExtVp : ∀ vp, ExtVp vp → ∀ ep, vp.2.2.2.1 ep = some none → ep = i)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {es : Expr OO Γ (FsEsSrcTy ℓ Pt)} {p : Expr OO Γ .bool}
    (hes : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB es)
      (fun _ (ev : FsEs ℓ Pt) => FsEsInv qep' q n i k ev ∧ ExtVp ev.1.1.1 ∧ ExtVp ev.1.1.2) 0)
    (hp : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB p)
      (fun _ _ => True) 0) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB
        (corrEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
          (q + 1) (redFsPolUni 1 i) es p))
      (fun _ (out : Option (FsPs Pt) × FsEs ℓ Pt) =>
        (FsEsInv qep' q n i (k + 1) out.2 ∧ ExtVp out.2.1.1.1 ∧ ExtVp out.2.1.1.2) ∧
        ∀ st, out.1 = some st →
          (∀ m > st.2.2.2.2.2.2, st.2.2.2.1 m = none) ∧
          Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some st))))
      (35000000000 * (q + 2)) := by
  have hs := fits_fsStep_bounds hWin.1 hq32 hk
  have hep := fits_fsEpoch_bounds hWin.1 hq32 hqep hi
  let Breveal : ℕ := 300000 + (23000000000 * (q + 3) + 2000)
  have hMain := corrEC_hk_sessOK hWin hq32 hqep hi hk (Breveal := Breveal) (ExtVp := ExtVp)
    (psOutOK := fun st => (∀ m > st.2.2.2.2.2.2, st.2.2.2.1 m = none) ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some st))))
    (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
    (fun hE ctxE pE vpE hh hvp => sessOK_cpaC_mb.mp
      ((fsRevealC_priv_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := A) (Wd := Wd)
        (qep := q) (k := 2 * k) (k_vp := k) (trRawCap := fsTrRawCap ℓ) (ptCap := 512)
        (natCap := fsCapNat) (crBits := fsAnsCap ℓ q n .cr)
        (q + 1) none i hs.1 hs.2.1 hep.1 (Nat.lt_succ_of_le hk) mc.qry_cs_ok mc.qry_cr_ok
        (ctxE := ctxE) (pE := pE) (sessOK_cpaE_mb.mpr hh)
        ((sessOK_cpaE_mb.mpr hvp).conseq (fun _ h => h)
          (fun _ vp _ ⟨hvp0, hex⟩ => by
            rcases vp with ⟨id0, rt0, vs0, vr0, γ0, cur0, tc0⟩
            obtain ⟨htc, _, hvrGt, _, _, hvs, _, hsum⟩ := hvp0
            refine ⟨fun o ss ho hs0 => hvs o ho ss hs0, hvrGt,
              hExtVp (id0, rt0, vs0, vr0, γ0, cur0, tc0) hex, ?_, htc⟩
            rw [vrSkSum_eq_vrCostSum (id0, rt0, vs0, vr0, γ0, cur0, tc0)]; simpa using hsum) le_rfl)).conseq
        (fun _ h => h)
        (fun _ y _ ⟨hh', hps⟩ => ⟨FsHsInv.mono (by omega : 2 * k ≤ 2 * (k + 1)) hh',
          fun st hEq => by
            have hst := hps st hEq; rw [fsB0_eq q] at hst
            exact fig8ROutBound_arm2_fsPriv hWin.2 hq32 hk hPt st hst⟩)
        (by dsimp only [Breveal]; omega)))
    (sessOK_cpaE_mb.mp hes) (sessOK_cpaE_mb.mp hp)
  exact sessOK_cpaC_mb.mpr (hMain.conseq (fun _ h => h) (fun _ _ _ h => h) (by clear! A Wd P; dsimp only [Breveal]; omega))

private theorem implEC_hk_sessOK
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) {qep' i k : ℕ} (hk : k ≤ q)
    {EsFull EsNext : FsEs ℓ Pt → Prop}
    (hkC : HooksC OO II (.base .γ) (.base .sig) (.opt (.base .ss)) (.opt (.base .rs)) (FsHsSrcTy ℓ Pt))
    (cfg : ConfigEC OO)
    (hTr : ∀ {Γx : List (Ty (Fig8CkaSig ℓ Pt))} {Px : FsEnv Γx → Prop}
        (esE : Expr OO Γx (FsEsSrcTy ℓ Pt)) (xE : Expr OO Γx (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins))))),
      sokE Px esE (fun _ ev => EsFull ev) 0 →
      sokE Px xE (fun _ (av : Bool × CM ℓ Pt × Option (BitVec 256)) => fsMOK av.2.1 ∧ True) 0 →
      sokC Px (transmitEC hkC (q + 1) (2 + 1) qep' (redFsPolUni 1 i) esE xE)
        (fun _ (out : Option (CHdrCt ℓ Pt) × FsEs ℓ Pt) =>
          EsNext out.2 ∧ ∀ hc, out.1 = some hc → hc.1.1 ≤ k + 1 ∧ optPtBitsLe 512 hc.1.2 ∧ fsCtOKL ℓ k hc.2)
        (240000 * ℓ + 2900000000 * (q + 2)))
    (hCh : ∀ {Γx : List (Ty (Fig8CkaSig ℓ Pt))} {Px : FsEnv Γx → Prop}
        (esE : Expr OO Γx (FsEsSrcTy ℓ Pt)) (xE : Expr OO Γx (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))),
      sokE Px esE (fun _ ev => EsFull ev) 0 →
      sokE Px xE (fun _ (av : Bool × CM ℓ Pt × CM ℓ Pt × Option (BitVec 256)) => fsMOK av.2.1 ∧ fsMOK av.2.2.1 ∧ True) 0 →
      sokC Px (challEC hkC (q + 1) (2 + 1) qep' cfg (redFsPolUni 1 i) esE xE)
        (fun _ (out : Option (CHdrCt ℓ Pt) × FsEs ℓ Pt) =>
          EsNext out.2 ∧ ∀ hc, out.1 = some hc → hc.1.1 ≤ k + 1 ∧ optPtBitsLe 512 hc.1.2 ∧ fsCtOKL ℓ k hc.2)
        (240000 * ℓ + 2900000000 * (q + 2)))
    (hDl : ∀ {Γx : List (Ty (Fig8CkaSig ℓ Pt))} {Px : FsEnv Γx → Prop}
        (esE : Expr OO Γx (FsEsSrcTy ℓ Pt)) (xE : Expr OO Γx (.prod .bool (ckaHdrCtTy _ _ _ _ _ _ _ _ _ _ _ _))),
      sokE Px esE (fun _ ev => EsFull ev) 0 →
      sokE Px xE (fun _ (av : Bool × CHdrCt ℓ Pt) => optPtBitsLe 512 av.2.1.2 ∧ av.2.2.2.1.1.length ≤ fsWLen ℓ n) 0 →
      sokC Px (deliverEC hkC (q + 1) maxForwardJumps cfg esE xE)
        (fun _ (out : Option (CRR ℓ Pt) × FsEs ℓ Pt) =>
          EsNext out.2 ∧ ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
            t' ≤ k + 1 ∧ i' ≤ fsCapNat ∧ (∀ m', mo' = some m' → fsRrMsgOK ℓ n (i', m')))
        (495 * n + 81000 * ℓ + 85000000000 * (q + 2)))
    (hIj : ∀ {Γx : List (Ty (Fig8CkaSig ℓ Pt))} {Px : FsEnv Γx → Prop}
        (esE : Expr OO Γx (FsEsSrcTy ℓ Pt)) (xE : Expr OO Γx (.prod .bool (ckaHdrCtTy _ _ _ _ _ _ _ _ _ _ _ _))),
      sokE Px esE (fun _ ev => EsFull ev) 0 →
      sokE Px xE (fun _ (av : Bool × CHdrCt ℓ Pt) => optPtBitsLe 512 av.2.1.2 ∧ av.2.2.2.1.1.length ≤ fsWLen ℓ n) 0 →
      sokC Px (injectEC hkC (q + 1) (2 + 1) qep' cfg esE xE)
        (fun _ (out : Option (CRR ℓ Pt) × FsEs ℓ Pt) =>
          EsNext out.2 ∧ ∀ rr, out.1 = some rr → ∀ t' i' mo', rr = .inr (t', i', mo') →
            t' ≤ k + 1 ∧ i' ≤ fsCapNat ∧ (∀ m', mo' = some m' → fsRrMsgOK ℓ n (i', m')))
        (495 * n + 81000 * ℓ + 85000000000 * (q + 2)))
    (hCr : ∀ {Γx : List (Ty (Fig8CkaSig ℓ Pt))} {Px : FsEnv Γx → Prop}
        (esE : Expr OO Γx (FsEsSrcTy ℓ Pt)) (pE : Expr OO Γx .bool),
      sokE Px esE (fun _ ev => EsFull ev) 0 → sokE Px pE (fun _ _ => True) 0 →
      sokC Px (corrEC hkC (q + 1) (redFsPolUni 1 i) esE pE)
        (fun _ (out : Option (FsPs Pt) × FsEs ℓ Pt) =>
          EsNext out.2 ∧ ∀ st, out.1 = some st →
            (∀ m > st.2.2.2.2.2.2, st.2.2.2.1 m = none) ∧
            Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some st))))
        (35000000000 * (q + 2)))
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))} {P : FsEnv Γ → Prop}
    {es : Expr OO Γ (FsEsSrcTy ℓ Pt)} {qE : Expr OO Γ (ckaSMQ _ _ _ _ _ _ _ _ _ _ _ _)}
    (hes : sokE P es (fun _ ev => EsFull ev) 0)
    (hq : sokE P qE (fun _ (qv : CSMQ ℓ Pt) =>
      match qv with
      | .inl (.inl (.inl (.inl x))) => fsMOK x.2.1 ∧ True
      | .inl (.inl (.inl (.inr x))) => fsMOK x.2.1 ∧ fsMOK x.2.2.1 ∧ True
      | .inl (.inl (.inr x)) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fsWLen ℓ n
      | .inl (.inr x) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fsWLen ℓ n
      | .inr _ => True) 0) :
    sokC P (implEC hkC (q + 1) (2 + 1) qep' maxForwardJumps cfg (redFsPolUni 1 i) es qE)
      (fun _ (out : CSMR ℓ Pt × FsEs ℓ Pt) =>
        EsNext out.2 ∧
        (∀ hc, out.1 = .inl (.inl (.inl (.inl (some hc)))) → Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some hc))) ∧
        (∀ hc, out.1 = .inl (.inl (.inl (.inr (some hc)))) → Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some hc))) ∧
        (∀ rr, out.1 = .inl (.inl (.inr (some rr))) → Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr)))) ∧
        (∀ rr, out.1 = .inl (.inr (some rr)) → Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr)))) ∧
        (∀ st, out.1 = .inr (some st) →
          (∀ m > st.2.2.2.2.2.2, st.2.2.2.1 m = none) ∧
          Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some st)))))
      (fig8XS ℓ n q) := by
  let Bmax5 : ℕ := fig8XS ℓ n q
  have hBtr : 240000 * ℓ + 2900000000 * (q + 2) + 0 ≤ Bmax5 := by
    rw [Nat.add_zero]; dsimp only [Bmax5, fig8XS]
    exact le_trans (Nat.add_le_add (Nat.mul_le_mul_right ℓ (by decide : 240000 ≤ 2 ^ 20))
      (Nat.mul_le_mul_right (q + 2) (by decide : 2900000000 ≤ 2 ^ 42))) (Nat.add_le_add_right (Nat.le_add_left _ (600 * n)) _)
  have hBdl : 495 * n + 81000 * ℓ + 85000000000 * (q + 2) + 0 ≤ Bmax5 := by
    rw [Nat.add_zero]; dsimp only [Bmax5, fig8XS]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right n (by decide : 495 ≤ 600))
      (Nat.mul_le_mul_right ℓ (by decide : 81000 ≤ 2 ^ 20))) (Nat.mul_le_mul_right (q + 2) (by decide : 85000000000 ≤ 2 ^ 42))
  have hBcr : 35000000000 * (q + 2) + 0 ≤ Bmax5 := by
    rw [Nat.add_zero]; dsimp only [Bmax5, fig8XS]
    exact le_trans (Nat.mul_le_mul_right (q + 2) (by decide : 35000000000 ≤ 2 ^ 42)) (Nat.le_add_left _ _)
  dsimp only [implEC]
  refine sessOK_le (Nat.zero_add Bmax5).le (cpaMB_let (Bb := Bmax5) (cpaMB_pair hes hq) ?_)
  let tTr : Ty (Fig8CkaSig ℓ Pt) := .prod .bool (.prod (.base .msg) (.opt (.base .ccoins)))
  let tCh : Ty (Fig8CkaSig ℓ Pt) := .prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins))))
  let tDl : Ty (Fig8CkaSig ℓ Pt) := .prod .bool (ckaHdrCtTy _ _ _ _ _ _ _ _ _ _ _ _)
  let tS3 : Ty (Fig8CkaSig ℓ Pt) := .sum tTr tCh
  let tS2 : Ty (Fig8CkaSig ℓ Pt) := .sum tS3 tDl
  let tS1 : Ty (Fig8CkaSig ℓ Pt) := .sum tS2 tDl
  let tupTy : Ty (Fig8CkaSig ℓ Pt) := .prod (FsEsSrcTy ℓ Pt) (ckaSMQ _ _ _ _ _ _ _ _ _ _ _ _)
  let Qa4 {Γz : List (Ty (Fig8CkaSig ℓ Pt))} : FsEnv Γz → (Bool × CM ℓ Pt × Option (BitVec 256)) → Prop := fun _ x => fsMOK x.2.1 ∧ True
  let Qb4 {Γz : List (Ty (Fig8CkaSig ℓ Pt))} : FsEnv Γz → (Bool × CM ℓ Pt × CM ℓ Pt × Option (BitVec 256)) → Prop := fun _ x => fsMOK x.2.1 ∧ fsMOK x.2.2.1 ∧ True
  let Qb3 {Γz : List (Ty (Fig8CkaSig ℓ Pt))} : FsEnv Γz → (Bool × CHdrCt ℓ Pt) → Prop := fun _ x => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fsWLen ℓ n
  let Qa3 {Γz : List (Ty (Fig8CkaSig ℓ Pt))} : FsEnv Γz → _ → Prop := fun ρ s => match s with | Sum.inl x => Qa4 ρ x | Sum.inr y => Qb4 ρ y
  let Qa2 {Γz : List (Ty (Fig8CkaSig ℓ Pt))} : FsEnv Γz → _ → Prop := fun ρ s => match s with | Sum.inl x => Qa3 ρ x | Sum.inr y => Qb3 ρ y
  let Qa1 {Γz : List (Ty (Fig8CkaSig ℓ Pt))} : FsEnv Γz → _ → Prop := fun ρ s => match s with | Sum.inl x => Qa2 ρ x | Sum.inr y => Qb3 ρ y
  refine sessOK_le (Nat.zero_add Bmax5).le (cpaMB_caseSum (Bbody := Bmax5) Qa1 (fun _ (_ : Bool) => True)
    (mbVar (.snd (Expr.var (Γ := tupTy :: Γ) .zero)) fun ρ1 hP _ => by
      rcases ρ1 with _ | ⟨⟨_, q0⟩, _⟩; rcases q0 with (((x | x) | x) | x) | x <;> exact hP.2.2) ?_ ?_)
  · refine sessOK_le (Nat.zero_add Bmax5).le (cpaMB_caseSum (Bbody := Bmax5) Qa2 Qb3
      (mbVar (.var .zero) fun ρ2 hP _ => by
        rcases ρ2 with _ | ⟨x, _⟩; rcases x with ((x | x) | x) | x <;> exact hP.2) ?_ ?_)
    · refine sessOK_le (Nat.zero_add Bmax5).le (cpaMB_caseSum (Bbody := Bmax5) Qa3 Qb3
        (mbVar (.var .zero) fun ρ3 hP _ => by
          rcases ρ3 with _ | ⟨x, _⟩; rcases x with (x | x) | x <;> exact hP.2) ?_ ?_)
      · refine sessOK_le (Nat.zero_add Bmax5).le (cpaMB_caseSum (Bbody := Bmax5) Qa4 Qb4
          (mbVar (.var .zero) fun ρ4 hP _ => by
            rcases ρ4 with _ | ⟨x, _⟩; rcases x with x | x <;> exact hP.2) ?_ ?_)
        · refine exposeGoalP ?_; intro P5
          refine sessOK_le hBtr (cpaMB_bind (Bb := 0)
            (hTr (Γx := tTr :: tS3 :: tS2 :: tS1 :: tupTy :: Γ) (Px := P5)
              (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.var .zero)
              (mbVar _ fun ρ5 hP _ => by rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩; exact hP.1.1.1.1.2.1)
              (mbVar _ fun ρ5 hP _ => by rcases ρ5 with _ | ⟨_, _⟩; exact hP.2)) ?_)
          exact cpaMB_ret (cpaMB_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ6 hP _ => by
            rcases ρ6 with _ | ⟨⟨_, _⟩, _⟩
            exact ⟨hP.2.1,
              (fun hc hEq => by cases hEq; obtain ⟨h1, _, h2, h3⟩ := hP.2.2 hc rfl; exact fig8ROutBound_arm0_fsPriv hq32 hk hPt hc h1 h2 h3),
              (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩)
        · refine exposeGoalP ?_; intro P5
          refine sessOK_le hBtr (cpaMB_bind (Bb := 0)
            (hCh (Γx := tCh :: tS3 :: tS2 :: tS1 :: tupTy :: Γ) (Px := P5)
              (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.var .zero)
              (mbVar _ fun ρ5 hP _ => by rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩; exact hP.1.1.1.1.2.1)
              (mbVar _ fun ρ5 hP _ => by rcases ρ5 with _ | ⟨_, _⟩; exact hP.2)) ?_)
          exact cpaMB_ret (cpaMB_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ6 hP _ => by
            rcases ρ6 with _ | ⟨⟨_, _⟩, _⟩
            exact ⟨hP.2.1, (fun _ h => by cases h),
              (fun hc hEq => by cases hEq; obtain ⟨h1, _, h2, h3⟩ := hP.2.2 hc rfl; exact fig8ROutBound_arm0_fsPriv hq32 hk hPt hc h1 h2 h3),
              (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩)
      · refine exposeGoalP ?_; intro P4
        refine sessOK_le hBdl (cpaMB_bind (Bb := 0)
          (hDl (Γx := tDl :: tS2 :: tS1 :: tupTy :: Γ) (Px := P4)
            (.fst (.var (.succ (.succ (.succ .zero))))) (.var .zero)
            (mbVar _ fun ρ4 hP _ => by rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact hP.1.1.1.2.1)
            (mbVar _ fun ρ4 hP _ => by rcases ρ4 with _ | ⟨_, _⟩; exact hP.2)) ?_)
        exact cpaMB_ret (cpaMB_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ5 hP _ => by
          rcases ρ5 with _ | ⟨⟨_, _⟩, _⟩
          exact ⟨hP.2.1, (fun _ h => by cases h), (fun _ h => by cases h),
            (fun rr hEq => by cases hEq; exact fig8ROutBound_arm1_fsPriv hℓ hq32 hk rr fun t' i' mo' hr =>
              let ⟨h1, h2, h3⟩ := hP.2.2 rr rfl t' i' mo' hr; ⟨h1, h2, fun m' hm => (h3 m' hm).2⟩),
            (fun _ h => by cases h), (fun _ h => by cases h)⟩)
    · refine exposeGoalP ?_; intro P3
      refine sessOK_le hBdl (cpaMB_bind (Bb := 0)
        (hIj (Γx := tDl :: tS1 :: tupTy :: Γ) (Px := P3)
          (.fst (.var (.succ (.succ .zero)))) (.var .zero)
          (mbVar _ fun ρ3 hP _ => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact hP.1.1.2.1)
          (mbVar _ fun ρ3 hP _ => by rcases ρ3 with _ | ⟨_, _⟩; exact hP.2)) ?_)
      exact cpaMB_ret (cpaMB_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ4 hP _ => by
        rcases ρ4 with _ | ⟨⟨_, _⟩, _⟩
        exact ⟨hP.2.1, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
          (fun rr hEq => by cases hEq; exact fig8ROutBound_arm1_fsPriv hℓ hq32 hk rr fun t' i' mo' hr =>
            let ⟨h1, h2, h3⟩ := hP.2.2 rr rfl t' i' mo' hr; ⟨h1, h2, fun m' hm => (h3 m' hm).2⟩),
          (fun _ h => by cases h)⟩)
  · refine exposeGoalP ?_; intro P2
    refine sessOK_le hBcr (cpaMB_bind (Bb := 0)
      (hCr (Γx := .bool :: tupTy :: Γ) (Px := P2) (.fst (.var (.succ .zero))) (.var .zero)
        (mbVar _ fun ρ2 hP _ => by rcases ρ2 with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hP.1.2.1)
        (mbTriv _ rfl (fun _ _ _ => trivial))) ?_)
    exact cpaMB_ret (cpaMB_noOp _ rfl (fun _ _ _ => ⟨trivial, trivial⟩) fun ρ3 hP _ => by
      rcases ρ3 with _ | ⟨⟨_, _⟩, _⟩
      exact ⟨hP.2.1, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
        (fun _ h => by cases h), (fun st hEq => by cases hEq; exact hP.2.2 st rfl)⟩)

/-- **Self-contained 5-arm `implUniEC` dispatcher** (`≤ fig8XS ℓ n q`): takes `FsEsInv ∧ ExtVp` on
input (used by the `.corrupt` arm) and proves `FsEsInv (k + 1)` + all 5 output bounds across every
arm. Pairs directly via `SessOK.and_post` with `Fig8SimFsExtEpoch.implUniEC_handle_extEpoch_post`! -/
theorem implUniEC_fs_esInv_sessOK (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {qep : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {qep' i k : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2) (hk : k ≤ q)
    {ExtVp : FsVp ℓ Pt → Prop}
    (hExtVp : ∀ vp, ExtVp vp → ∀ ep, vp.2.2.2.1 ep = some none → ep = i)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    {es : Expr OO Γ (FsEsSrcTy ℓ Pt)}
    {qE : Expr OO Γ (ckaSMQ _ _ _ _ _ _ _ _ _ _ _ _)}
    (hes : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB es)
      (fun _ (ev : FsEs ℓ Pt) => FsEsInv qep' q n i k ev ∧ ExtVp ev.1.1.1 ∧ ExtVp ev.1.1.2) 0)
    (hq : SessOK w (aEnc ℓ Pt) A Wd P (cpaE (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB qE)
      (fun _ (qv : CSMQ ℓ Pt) =>
        match qv with
        | .inl (.inl (.inl (.inl x))) => fsMOK x.2.1 ∧ True
        | .inl (.inl (.inl (.inr x))) => fsMOK x.2.1 ∧ fsMOK x.2.2.1 ∧ True
        | .inl (.inl (.inr x)) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fsWLen ℓ n
        | .inl (.inr x) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ fsWLen ℓ n
        | .inr _ => True) 0) :
    SessOK w (aEnc ℓ Pt) A Wd P
      (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB
        (implUniEC (q + 1) (fsB0 q) 1 qep' maxForwardJumps i es qE))
      (fun _ (out : CSMR ℓ Pt × FsEs ℓ Pt) =>
        FsEsInv qep' q n i (k + 1) out.2 ∧
        (∀ hc, out.1 = .inl (.inl (.inl (.inl (some hc)))) →
          Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some hc))) ∧
        (∀ hc, out.1 = .inl (.inl (.inl (.inr (some hc)))) →
          Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some hc))) ∧
        (∀ rr, out.1 = .inl (.inl (.inr (some rr))) →
          Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr)))) ∧
        (∀ rr, out.1 = .inl (.inr (some rr)) →
          Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr)))) ∧
        (∀ st, out.1 = .inr (some st) →
          (∀ m > st.2.2.2.2.2.2, st.2.2.2.1 m = none) ∧
          Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some st)))))
      (fig8XS ℓ n q) := by
  rw [show implUniEC (q + 1) (fsB0 q) 1 qep' maxForwardJumps i es qE =
    implEC (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0) (q + 1) (2 + 1) qep' maxForwardJumps
      (modeCfgEC OO ⟨false, none, i⟩) (redFsPolUni 1 i) es qE from rfl]
  exact sessOK_cpaC_mb.mpr
    (implEC_hk_sessOK hq32 hℓ hPt hk
      (EsFull := fun ev => FsEsInv qep' q n i k ev ∧ ExtVp ev.1.1.1 ∧ ExtVp ev.1.1.2)
      (EsNext := FsEsInv qep' q n i (k + 1))
      (hooksFSC (q + 1) (fsB0 q) 1 ⟨false, none, i⟩ 0)
      (modeCfgEC OO ⟨false, none, i⟩)
      (fun esE xE hesE hxE =>
        sessOK_cpaC_mb.mp (transmitEC_fs_esInv_sessOK hWin hq32 hqep hi hk mc
          ((sessOK_cpaE_mb.mpr hesE).conseq (fun _ h => h) (fun _ _ _ h => h.1) le_rfl)
          (sessOK_cpaE_mb.mpr hxE)))
      (fun esE xE hesE hxE =>
        sessOK_cpaC_mb.mp (challEC_fs_esInv_sessOK hWin hq32 hqep hi hk mc
          ((sessOK_cpaE_mb.mpr hesE).conseq (fun _ h => h) (fun _ _ _ h => h.1) le_rfl)
          (sessOK_cpaE_mb.mpr hxE)))
      (fun esE xE hesE hxE =>
        sessOK_cpaC_mb.mp (deliverEC_fs_esInv_sessOK hWin hℓ hW hq32 hqep hi hk mc
          ((sessOK_cpaE_mb.mpr hesE).conseq (fun _ h => h) (fun _ _ _ h => h.1) le_rfl)
          (sessOK_cpaE_mb.mpr hxE)))
      (fun esE xE hesE hxE =>
        sessOK_cpaC_mb.mp (injectEC_fs_esInv_sessOK hWin hℓ hW hq32 hqep hi hk mc
          ((sessOK_cpaE_mb.mpr hesE).conseq (fun _ h => h) (fun _ _ _ h => h.1) le_rfl)
          (sessOK_cpaE_mb.mpr hxE)))
      (fun esE pE hesE hpE =>
        (sessOK_cpaC_mb.mp (corrEC_fs_sessOK hWin hq32 hPt hqep hi hk hExtVp mc
          (sessOK_cpaE_mb.mpr hesE) (sessOK_cpaE_mb.mpr hpE))).conseq
          (fun _ h => h) (fun _ _ _ ⟨h1, h2⟩ => ⟨h1.1, h2⟩) le_rfl)
      (sessOK_cpaE_mb.mp hes) (sessOK_cpaE_mb.mp hq))

/-- **`(redFSPrivUniProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i).init`** (`≤ fig8XI ℓ q - 560000`). -/
theorem redFSPrivUni_init_fs_sessOK (hWin : RAMWordWindow w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {P : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.unit]) → Prop} :
    SessOK w (aEnc ℓ Pt) A Wd P
      (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB
        ((redFSPrivUniProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i :
          CostedReduction OO II _ _ .unit .unit .bool .bool).init))
      (fun _ (y : Unit × FsEs ℓ Pt) =>
        FsEsInv qep' q n i 0 y.2 ∧
        (∀ ep, y.2.1.1.1.2.2.2.1 ep = some none → ep = i) ∧
        (∀ ep, y.2.1.1.2.2.2.2.1 ep = some none → ep = i))
      (fig8XI ℓ q - 560000) := by
  rw [show ((redFSPrivUniProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i :
      CostedReduction OO II _ _ .unit .unit .bool .bool).init) =
    .bind (initFSEStateC (q + 1) ⟨false, none, i⟩ 0 (.bool false))
      (.ret (.pair .unit (.var .zero))) from rfl]
  have hCore := sessOK_cpaC_mb.mp (initFSEStateC_fs_sessOK hWin hq32 hqep hi mc (P := P))
  have hB : 40000000 * (q + 2) + 0 ≤ fig8XI ℓ q - 560000 := by
    rw [Nat.add_zero]
    dsimp only [fig8XI]
    have hq2 : 40000000 * (q + 2) + 560000 ≤ 2 ^ 32 * (q + 2) := by
      have h1 : 40000000 * (q + 2) + 560000 ≤ 41000000 * (q + 2) := by omega
      exact le_trans h1 (Nat.mul_le_mul_right (q + 2) (by decide : 41000000 ≤ 2 ^ 32))
    exact Nat.le_sub_of_add_le (le_trans hq2 (Nat.le_add_left _ _))
  refine sessOK_cpaC_mb.mpr ?_
  refine sessOK_le hB
    (cpaMB_bind 0 hCore ?_)
  exact cpaMB_ret
    (cpaMB_noOp
      (.pair .unit (.var .zero)) rfl
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ' hP _ => by rcases ρ' with _ | ⟨es, _⟩; exact hP.2))

/-- **`(redFSPrivUniCoinProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i).init`** (`≤ fig8XI ℓ q - 560000`). -/
theorem redFSPrivUniCoin_init_fs_sessOK (hWin : RAMWordWindow w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {P : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [.unit]) → Prop} :
    SessOK w (aEnc ℓ Pt) A Wd P
      (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB
        ((redFSPrivUniCoinProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i :
          CostedReduction OO II _ _ .unit .unit .bool .bool).init))
      (fun _ (y : Unit × FsEs ℓ Pt) =>
        FsEsInv qep' q n i 0 y.2 ∧
        (∀ ep, y.2.1.1.1.2.2.2.1 ep = some none → ep = i) ∧
        (∀ ep, y.2.1.1.2.2.2.2.1 ep = some none → ep = i))
      (fig8XI ℓ q - 560000) :=
  redFSPrivUni_init_fs_sessOK hWin hq32 hqep hi mc

/-- **`(redFSPrivUniProg ...).finish`** (`≤ fig8XF`). -/
theorem redFSPrivUni_finish_fs_sessOK (hWin : RAMWordWindow w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) {qep' i : ℕ} (hqep : qep' ≤ q + 5) (hi : i < qep' + 2)
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {P : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [FsEsSrcTy ℓ Pt, .bool]) → Prop} :
    SessOK w (aEnc ℓ Pt) A Wd P
      (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB
        ((redFSPrivUniProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i :
          CostedReduction OO II _ _ .unit .unit .bool .bool).finish))
      (fun _ _ => True) fig8XF :=
  (redFSPrivUni_finish_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := A) (Wd := Wd)
    (q + 1) (fsB0 q) 1 qep' maxForwardJumps i
    (fits_const_le hWin.1 (by omega))
    (fits_const_le hWin.1 (by omega))
    mc.samp_bit_ok (P := P)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [fig8XF]; norm_num)

/-- **`(redFSPrivUniCoinProg ...).finish`** (`≤ fig8XF`). -/
theorem redFSPrivUniCoin_finish_fs_sessOK
    {qep' i : ℕ}
    (mc : FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam hw0 A Wd)
    {P : Env (mapCtx (S₁ := FsSig ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey) [FsEsSrcTy ℓ Pt, .bool]) → Prop} :
    SessOK w (aEnc ℓ Pt) A Wd P
      (cpaC (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) MB
        ((redFSPrivUniCoinProg (q + 1) (fsB0 q) 1 qep' maxForwardJumps i :
          CostedReduction OO II _ _ .unit .unit .bool .bool).finish))
      (fun _ _ => True) fig8XF :=
  (redFSPrivUniCoin_finish_sessOK (idOf := idOf) (B0 := fsB0 q) (hw0 := hw0) (A := A) (Wd := Wd)
    (q + 1) (fsB0 q) 1 qep' maxForwardJumps i
    mc.samp_bit_ok (P := P)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [fig8XF]; norm_num)

end EngineParametric

/-! ## §4. Concrete `FsMacroCerts` Instantiation at `fsCertAnsRe` & `(sessDynKit ...).W` -/

theorem fsCertAnsRe_gsuppFiniteAll {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)) :=
  fsCertAns_gsuppFiniteAll hLaw w n q _

theorem fsMacroCerts_of_slice {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    FsMacroCerts ℓ w n q Pt C K Dh encPt encT decT idOf lam (pos_of_ramWordWindow hWin)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W := by
  have hsm := fs_pure_small_bounds (n := n) (q := q) hWin hPt hfin
  have hb0 := fits_fsB0 hWin.1 hq32
  refine
    { ptEq_le := fs_ptEq_le hWin hPt hfin
      u64Eq_le := hsm.1
      bv256Eq_le := hsm.2.1
      u32Eq_le := hsm.2.2.1
      plainEq_le := hsm.2.2.2.1
      bytesLit_le := hsm.2.2.2.2.1
      u64Lit_le := hsm.2.2.2.2.2.1
      bv256Lit_le := hsm.2.2.2.2.2.2
      bytesEq_trRaw_le := fs_bytesEq_trRaw_le hWin hℓ hPt hfin
      bytesEq_mCap_le := fs_bytesEq_mCap_le hWin hℓ hPt hfin
      ckaInitA_ok := fs_opMacro_ckaInitA_sessOK hWin hPt hfin
      ckaInitB_ok := fs_opMacro_ckaInitB_sessOK hWin hPt hfin
      ckaSend_ok := fs_opMacro_ckaSend_sessOK hWin hPt hfin
      ckaReceive_ok := fs_opMacro_ckaReceive_sessOK hWin hPt hfin
      prngInit_ok := fs_opMacro_prngInit_sessOK hWin hfin
      prngUp_ok := fs_opMacro_prngUp_sessOK hWin hPt hfin
      fsInitS_ok := fs_opMacro_fsInitSender_sessOK hWin hfin
      fsInitR_ok := fs_opMacro_fsInitReceiver_sessOK hWin hfin
      lamI_ok := fs_opMacro_lamI_sessOK hWin hPt hfin
      fsSend_ok := fs_opMacro_fsSend_sessOK hWin hℓ hW hPt hfin
      fsRecv_ok := fs_opMacro_fsRecv_sessOK hWin hℓ hW hb0.2 hb0.1 hPt hfin
      samp_bit_ok := fs_sampMacro_bit_sessOK hWin hLaw hPt
      samp_kr_ok := fs_sampMacro_bv_sessOK hWin hLaw hPt .kr (by decide)
      samp_kc_ok := fs_sampMacro_bv_sessOK hWin hLaw hPt .kc (by decide)
      samp_ccoins_ok := fs_sampMacro_bv_sessOK hWin hLaw hPt .ccoins (by decide)
      samp_k_ok := fs_sampMacro_bv_sessOK hWin hLaw hPt .k (by decide)
      samp_i_ok := fs_sampMacro_i_sessOK hWin hLaw hPt
      qry_cs_ok := fs_query_cs_sessOK hWin hfin
      qry_cr_ok := fs_query_cr_sessOK hWin hfin
      qry_tr_ok := fs_query_tr_sessOK hWin hfin
      qry_ch_ok := fs_query_ch_sessOK hWin hfin
      qry_dl_ok := fs_query_dl_sessOK hWin hfin
      qry_ij_ok := fs_query_ij_sessOK hWin hfin }

end Computational.Proofs.WordRAM.Session.Fig8SimFsEngine
