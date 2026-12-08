/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto  -- proof-setup: allow-public-import parseRecvAtomicC, knownSeedDecryptAtomicFastC, parseOutT, and kDecOutT appear in exported ParseRecvDFSpec, KnownSeedDFSpec, and theorem signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecvBase  -- proof-setup: allow-public-import dfStepHaltedC, dfRecvHookC, dfStepShp, dfStepShpAmb, WireSnapMkPubDFSessOK, and DFReach appear in exported theorem and spec signatures
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.OuterDFSimBridge
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionWalker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `SessOK` for `simDeliverForge` Halted Receive / DeliverForge Arm & Full `dfStepHaltedC` (`OuterDFSimDFSOKRecv`)

**Not trusted.** Completes the per-step `SessOK` verification of `(v1SessionRedsHaltedClamped …).simDeliverForge`:

* **§1 Crypto Interface Specifications & Challenger Query Weight Helpers**:
  `pq_len_le_3600000_of_sat`, `ParseRecvDFSpec`, `KnownSeedDFSpec`, `chalDom_dl_ij_df_weight_le`,
  `chalDom_df_probe_weight_le`, and `rr_bounds_of_dfAnsShp_dl_ij`.
* **§2 Receive Guards, `fwdOnAcceptFinishE`, & `fwdOnAcceptC`**:
  `fwdRefuseE_sessOK` (extracting the honest-wire invariant `b = false → isDel = true → w.length ≤ L_honest ℓ`),
  `fwdEvictedE_sessOK`, `fwdSaltEqE_sessOK`, `fwdScAmbE_sessOK`, `fwdNewGuardRejectE_sessOK`,
  `fwdOnAcceptFinishE_sessOK`, and `fwdOnAcceptC_sessOK`.
* **§3 Forward-Secrecy / DeliverForge Sub-Computations**:
  `fwdInTE_sessOK`, `fwdProbeC_sessOK`, `fwdEvalCKSC_sessOK`, `fwdResync_afterDl_sessOK`,
  `fwdResyncC_sessOK`, `fwdAnswerC_sessOK`, `fwdEvictC_sessOK`, and `fwdHookC_sessOK`.
* **§4 Existing/New Epoch Branches, `dfRecvHookC`, Halted Recv Arm, & Full `dfStepHaltedC_sessOK`**:
  `fwdRecvSameC_sessOK`, `fwdRecvNewC_sessOK`, `dfRecvHookC_sessOK`, `smRTFitsTS_df_recv_arm`,
  `dfStepHaltedC_recv_sessOK`, `classifySmQEH_df_sessOK`, and `dfStepHaltedC_sessOK`
  (`≤ outerSessXS ℓ n q = 940 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)`).
-/

public section

set_option autoImplicit false

open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (orE pGet pSet posTy)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK)
open ReductionDsl (B BV256 BV512 Comp Env Expr GhostStT Iface Ops PK PlainT PtT SMTagDF Sig Ty U32
  U64 Var atomicSessionOps atomicSig bits e2eSessionCodec fig8CtT fig8HdrT fig8SmIfaceDF lctT
  liftRen lpubT recvResultDec recvResultT smQT smQenc smRT smRrT wireSaltCtT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecv

open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
  (findRevHonestIdxE kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (classifySmQEH
  dfClassTH dfHaltedT dfRecvArgTH dfSendArgTH dfSendStepHaltedC dfStepHaltedC smRRecvPackEH
  wkTop1CompH)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfFwdEvictInT
  dfFwdInT dfRecvInT dfRecvNewInT dfRecvOutT dfRecvSameInT dfStepT fwdAccRrE fwdAmbCondE
  fwdAnswerC fwdEvalCKSC fwdEvictC fwdEvictedE fwdHonestCE fwdHookC fwdInTE fwdMkCE
  fwdNewGuardRejectE fwdNoneOutE fwdOnAcceptC fwdOnAcceptFinishE fwdOrElseOptE fwdProbeC
  fwdRecvDispatchC fwdRecvNewC fwdRecvSameC fwdRefuseE fwdRejOutE fwdResyncC fwdSaltEqE
  fwdScAcceptUpdateE fwdScAmbE singletonWk)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (simDeliverForgeSendCorrSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (injOKAtomicE isZeroPtOptAtomicE
  kDecOutT knownSeedDecryptAtomicFastC lctSaltEqOfLctAtomicE parseOutT parseRecvAtomicC
  toWireAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (defaultMcAtomicE eqFig8CAtomicE
  keptEvalAtomicE keptRecvAtomicE sameWireFig8AtomicE sentEvalAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT sentEntryT
  simBaseT simFullT simMirT simRecT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (anyChainKeyNoneE eLet
  findChainIdxE getChainDE ghostAcceptC ghostRejectsE mAcceptE mChallContainsE mEpoch mInTransitE
  mInWinE mSafeInjE mSetWin mTrivialE mWin modifyChainAcceptC pushChainE scBase scKept scMk scSent
  scSetBase scSnaps srecPos ssAmb ssChains ssHonest ssMir ssMk ssPn ssPq ssSetAmb ssSetMirWin
  ssStopped ssUnackA)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed liftC qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bits_le_of_fits)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC isSamplePt noSamp
  noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfTightChalWeight)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (smRTFitsTS)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj RawSnapsWF dfAnsShp
  honestBytesShp honestFig8CtShp keptShp listCap natCap outerPrimCap outerSessTS outerSessXS
  simBaseShp simFullShp simMirShp skCap spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFQuerySuite DFReach dfReachShp
  dfReachShp_mono kemTrackReachShp liftSessReC_chalQuery_sessOK liftSessReE_caseOpt_sessOK
  liftSessReE_fst_sessOK liftSessReE_ite_sessOK liftSessReE_letE_sessOK liftSessReE_pair_sessOK
  liftSessReE_snd_sessOK liftSessReE_some_sessOK smRTFitsTS_of_arms_lt1M)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_caseSum_qFree liftSessReC_ite_qFree liftSessReE liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux (encode_opt_recvResult_len_le toWireAtomicE_wire_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (exprFitsW_of_noGrowE exprWork_of_noOpE fits_of_le_outerSessXS len_le_of_sat_bytes32 liftSessReC_caseSum_qFree_sessOK liftSessReE_and_sessOK liftSessReE_anyB_sessOK liftSessReE_findB_sessOK liftSessReE_inr_sessOK liftSessReE_orE_sessOK listCap_mono natCap_mono noGrowE noOpE noOpE_of_noGrowE noOp_fits_sessOK pure_mem_gsupp_poly qFree_of_noOpE sat_bv256 sat_bytes32_of_len_le sat_ex_mono sat_keptShp_mono sat_optPt sat_pk sat_plain sat_pt768 sat_simBaseShpAmb_of_simBaseShp sat_simBaseShp_succ_of_simBaseShpAmb sat_simFullShpAmb_of_simFullShp sat_simFullShp_succ_of_simFullShpAmb sat_u64 sessOK_of_envFitsW simBaseShpAmb simFullShpAmb singletonWk_renComp_sessOK wireBytesShp wireFig8CtShp wireFig8CtShp_mono wkTop1CompH_sessOK)
open Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine (reSampC_renameM)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimRecv (anyChainKeyNoneE_sessOK findChainIdxE_sessOK getChainDE_sessOK ghostAcceptC_sessOK ghostChainShp ghostRejectsE_sessOK mAcceptE_sessOK mChallContainsE_sessOK mInTransitE_sessOK mInWinE_sessOK mSafeInjE_sessOK mTrivialE_sessOK modifyChainAcceptC_sessOK pushChainE_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecvBase (defaultMcPlain_df_sessOK dfStepShp dfStepShpAmb eqFig8CAtomicE_df_sessOK findRevHonestIdxE_df_sessOK fwdHonestCE_df_sessOK fwdMkCE_pred_sessOK fwdOrElseOptE_sessOK injOKAtomicE_df_sessOK isZeroPtOptAtomicE_df_sessOK kemOnDeliverPostAtomicE_df_sessOK keptEvalAtomicE_df_sessOK keptRecvAtomicE_df_sessOK lctSaltEqOfLctAtomicE_df_sessOK noGrow_sessOK sameWireFig8AtomicE_df_sessOK sat_dfStepShpAmb_of_dfStepShp sat_dfStepShp_succ_of_dfStepShpAmb sentEvalAtomicE_df_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend (WireSnapMkPubDFSessOK
  dfStepHaltedC_corr_sessOK
  dfStepHaltedC_send_sessOK liftSessReC_caseOpt_sessOK liftSessReC_ite_sessOK
  liftSessReE_not_sessOK)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


private theorem fits64 {w n : ℕ} (hw64 : 64 ≤ w) (hn : n < 2 ^ 64) : Fits w n :=
  lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hw64)

private theorem ng {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {Q : Env Γ → t.denote → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : noGrowE e = true := by rfl)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 e) Q 0 :=
  noGrow_sessOK e he hpost

private theorem ngT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : noGrowE e = true := by rfl) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 e) (fun _ _ => True) 0 :=
  noGrow_sessOK e he (fun _ _ _ => trivial)

private theorem ngRet {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {Q : Env Γ → t.denote → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : noGrowE e = true := by rfl)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P (.ret e) Q 0 :=
  SessOK.ret A _ (fun ρ _ _ => exprFitsW_of_noGrowE w (aEnc ℓ Pt) _ he ρ) hpost
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpE _ _ (noOpE_of_noGrowE e he) ρ))

private theorem fits_hon400 {w ℓ : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) :
    Fits w (400 * L_honest ℓ + 2 ^ 31) :=
  fits64 hw64 (by dsimp only [L_honest]; omega)

private theorem fits_w100 {w W_cap : ℕ} (h : Fits w (400 * W_cap + 2 ^ 31)) :
    Fits w (100 * W_cap + 2 ^ 30) :=
  fits_mono (by omega) h

private theorem fits_q_bounds {w q j : ℕ} (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) :
    Fits w (q + 1) ∧ Fits w (natCap (j + 1) + 3) ∧ Fits w (50000 * q + maxForwardJumps) ∧
      50000 * q + maxForwardJumps ≤ skCap q ∧ 2 ^ 32 ≤ natCap (j + 1) := by
  have hmfj : maxForwardJumps = 25000 := rfl
  refine ⟨fits64 hw64 (by omega), fits64 hw64 (by dsimp only [natCap]; omega),
    fits64 hw64 (by rw [hmfj]; omega), by rw [hmfj]; dsimp only [skCap]; omega,
    by dsimp only [natCap]; omega⟩

private abbrev dfRecvPost {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (q j : ℕ) (out : (dfRecvOutT ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
    ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
  Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q (j + 1)) out.2 ∧
  RawSnapsWF out.2.1.2.2.2

/-! ## §1. Crypto Interface Specifications & Challenger Query Weight Helpers -/

section CryptoSpecsAndChalWeights


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {S : Sig} {ι : Type} {T : OracleSpec ι}
  {I : Iface S T}

local notation "sSig" => atomicSig ℓ Pt

private theorem dropSamplePtC_eq_recv {O : Ops (sSig)} {J : Iface (sSig) T} {Γ : List (Ty (sSig))} {t : Ty (sSig)}
    {c₁ c₂ : Comp O (withAtomicSmp J) Γ t} (hc : c₁ = c₂)
    (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true) :
    dropSamplePtC c₁ h₁ = dropSamplePtC c₂ h₂ := by subst hc; rfl

private theorem dropSamplePtC_renameM_recv {O : Ops (sSig)} {J : Iface (sSig) T} :
    ∀ {Γ Δ : List (Ty (sSig))} {t : Ty (sSig)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t)
      (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ
  | _, _, _, _, .ret _, _, _ | _, _, _, _, .query _ _, _, _ => rfl
  | _, _, _, _, .sample s _, h, _ => by rcases s with _ | _ | (_ | _ | _ | _) <;> [rfl; rfl; rfl; rfl; rfl; exact nomatch h]
  | _, _, _, ξ, .bind c k, _, _ => congrArg₂ Comp.bind (dropSamplePtC_renameM_recv ξ c _ _) (dropSamplePtC_renameM_recv (liftRen ξ) k _ _)
  | _, _, _, ξ, .ite b c d, _, _ => congrArg₂ (Comp.ite (b.renameM ξ)) (dropSamplePtC_renameM_recv ξ c _ _) (dropSamplePtC_renameM_recv ξ d _ _)
  | _, _, _, ξ, .caseOpt e n s, _, _ => congrArg₂ (Comp.caseOpt (e.renameM ξ)) (dropSamplePtC_renameM_recv ξ n _ _) (dropSamplePtC_renameM_recv (liftRen ξ) s _ _)
  | _, _, _, ξ, .caseSum e l r, _, _ => congrArg₂ (Comp.caseSum (e.renameM ξ)) (dropSamplePtC_renameM_recv (liftRen ξ) l _ _) (dropSamplePtC_renameM_recv (liftRen ξ) r _ _)
  | _, _, _, ξ, .iter n e body, _, _ => congrArg (Comp.iter n (e.renameM ξ)) (dropSamplePtC_renameM_recv (liftRen ξ) body _ _)
  | _, _, _, ξ, .findM K l p, _, _ => congrArg (Comp.findM K (l.renameM ξ)) (dropSamplePtC_renameM_recv (liftRen ξ) p _ _)
  | _, _, _, ξ, .anyM K l p, _, _ => congrArg (Comp.anyM K (l.renameM ξ)) (dropSamplePtC_renameM_recv (liftRen ξ) p _ _)
  | _, _, _, ξ, .mapM K l f, _, _ => congrArg (Comp.mapM K (l.renameM ξ)) (dropSamplePtC_renameM_recv (liftRen ξ) f _ _)
  | _, _, _, ξ, .consumeFirstM K l p mk, _, _ => congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ))) (dropSamplePtC_renameM_recv (liftRen ξ) p _ _)
  | _, _, _, ξ, .foldM K l z f, _, _ => congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (dropSamplePtC_renameM_recv (liftRen (liftRen ξ)) f _ _)

private theorem noSamp_renameM_recv {O : Ops S} {J : Iface S T} (bad : J.smp.Samp → Bool)
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O J Γ t) :
    noSamp bad (c.renameM ξ) = noSamp bad c := by
  induction c generalizing Δ <;> simp_all only [noSamp, Comp.renameM]

end AutoVars

section AutoVars


variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt


/-- Branch-sensitive compositional `SessOK` rule for `liftSessReC … (.ite b c d)`
(unconditional in `qFree b`), propagating `Qb ρ true` to `c` and `Qb ρ false` to `d`! -/
theorem liftSessReC_ite_u_sessOK {w : ℕ} [DecidableEq Pt] [Zero Pt]
 [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
 {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
 {I : Iface (sSig) (unifSpec + W)} {hw0 : 0 < w}
 {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
 {WD : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
 (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
 (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
 {Γ : List (Ty (sSig))} {t : Ty (sSig)}
 {P : Env Γ → Prop}
 {b : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool}
 {c d : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t}
 {Qb : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop} {Bb Bbody : ℕ}
 (hb : SessOK w (sEnc) A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 b) Qb Bb)
 (hc : SessOK w (sEnc) A WD (fun ρ => P ρ ∧ Qb ρ true) (liftSessReC C K Dh encPt encT decT lam I hw0 c) Q Bbody)
 (hd : SessOK w (sEnc) A WD (fun ρ => P ρ ∧ Qb ρ false) (liftSessReC C K Dh encPt encT decT lam I hw0 d) Q Bbody) :
    SessOK w (sEnc) A WD P
      (liftSessReC C K Dh encPt encT decT lam I hw0 (.ite b c d)) Q (Bb + Bbody) := by
  by_cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) b = true
  · rw [liftSessReC_ite_qFree C K Dh encPt encT decT lam I hw0 b c d hq]
    rw [liftSessReE_of_qFree C K Dh encPt encT decT lam I hw0 b hq] at hb
    refine SessOK.ite (fun ρ hp hρ => ⟨hb.fits ρ hp hρ, hb.dyn ρ hp hρ⟩)
      (sessOK_of_envFitsW (hc.conseq (fun ρ ⟨⟨hp, hbt⟩, hρ⟩ => ⟨hp, hbt ▸ hb.post ρ hp hρ (b.eval ρ) (pure_mem_gsupp_poly _)⟩) (fun _ _ _ h => h) le_rfl))
      (sessOK_of_envFitsW (hd.conseq (fun ρ ⟨⟨hp, hbf⟩, hρ⟩ => ⟨hp, hbf ▸ hb.post ρ hp hρ (b.eval ρ) (pure_mem_gsupp_poly _)⟩) (fun _ _ _ h => h) le_rfl))
  · have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) b = false := Bool.eq_false_iff.mpr hq
    let ξ : ∀ ⦃u⦄, Var Γ u → Var (.bool :: Γ) u := fun ⦃_⦄ v => .succ v
    let J0 := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    let lc : Comp _ J0 Γ t := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c
    let ld : Comp _ J0 Γ t := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) d
    have hnsc : noSamp (J := J0) isSamplePt (lc.renameM ξ) = true := (noSamp_renameM_recv (J := J0) isSamplePt ξ lc).trans (noSamplePt_liftC W I _ c)
    have hnsd : noSamp (J := J0) isSamplePt (ld.renameM ξ) = true := (noSamp_renameM_recv (J := J0) isSamplePt ξ ld).trans (noSamplePt_liftC W I _ d)
    have heq : liftSessReC C K Dh encPt encT decT lam I hw0 (.ite b c d) =
        .bind (liftSessReE C K Dh encPt encT decT lam I hw0 b)
          (.ite (.var .zero) ((liftSessReC C K Dh encPt encT decT lam I hw0 c).renameM ξ)
            ((liftSessReC C K Dh encPt encT decT lam I hw0 d).renameM ξ)) := by
      dsimp only [liftSessReE, liftSessReC]
      rw [dropSamplePtC_eq_recv (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (c₁ := liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (.ite b c d))
        (c₂ := .bind (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (.ret b)) (.ite (.var .zero) (lc.renameM ξ) (ld.renameM ξ)))
        (by dsimp only [lc, ld, liftC, Comp.wk1, ξ]; rw [hqf]; rfl) (noSamplePt_liftC W I _ (.ite b c d))
        (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I _ (.ret b), Bool.and_eq_true_iff.mpr ⟨hnsc, hnsd⟩⟩)]
      dsimp only [dropSamplePtC, reSampC]
      congr 1; congr 1
      · rw [dropSamplePtC_renameM_recv (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) ξ lc (noSamplePt_liftC W I _ c) hnsc, reSampC_renameM]
      · rw [dropSamplePtC_renameM_recv (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) ξ ld (noSamplePt_liftC W I _ d) hnsd, reSampC_renameM]
    rw [heq]
    let O_sess := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
    have hren : ∀ (bv : Bool) {k : Comp O_sess (withAtomicSmp I) Γ t},
        SessOK w (sEnc) A WD (fun ρ => P ρ ∧ Qb ρ bv) (liftSessReC C K Dh encPt encT decT lam I hw0 k) Q Bbody →
        SessOK w (sEnc) A WD (fun ρ' : Env (.bool :: Γ) => (P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) ∧ (Expr.var (O := O_sess) .zero).eval ρ' = bv)
          ((liftSessReC C K Dh encPt encT decT lam I hw0 k).renameM ξ) (fun ρ' y => Q (envTl ρ') y) Bbody :=
      fun bv {_} hk => hk.renameM ξ fun ρ' hp' hρ' => by
        rcases ρ' with (_ | ⟨vb, ρ₀⟩); have hvb : vb = bv := hp'.2; subst hvb
        exact ⟨ρ₀, ⟨hp'.1.1, hp'.1.2⟩, hρ'.2, fun _ _ => rfl, fun _ hy => hy⟩
    exact (SessOK.bind hb (SessOK.ite (b := .var .zero) (Bb := 0) (fun _ _ _ => ⟨trivial, Nat.zero_le _⟩) (hren true hc) (hren false hd))) <~ (by omega)

@[expose] def ParseRecvDFSpec {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    (idA idB : IdentityKey) (W_cap Bparse : ℕ) : Prop :=
  ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (pqE wE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32)),
    noGrowE qBE = true → noGrowE pqE = true → noGrowE wE = true →
    (∀ ρ, P ρ → Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (pqE.eval ρ) ∧
      (wE.eval ρ).length ≤ W_cap) →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (parseRecvAtomicC (fig8SmIfaceDF ℓ Pt) idA idB (2 ^ 32) qBE pqE wE))
      (fun ρ y => ∀ parsed, y = some parsed →
        Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) parsed.1 ∧
        parsed.2.1 ≤ 2 ^ 32 ∧
        Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) parsed.2.2.2.1 ∧
        parsed.2.2.2.2.1 ≤ 2 ^ 32 ∧
        parsed.2.2.2.2.2.1.1.length ≤ (wE.eval ρ).length)
      Bparse

/-- Interface specification for `knownSeedDecryptAtomicFastC idA idB Ls Kc B_cap (fig8SmIfaceDF ℓ Pt)`
on honest-wire inputs (`w.length ≤ L_honest ℓ` and `c'.2.2.1.1.length ≤ L_honest ℓ`, instantiated
from `OuterDFSimCryptoSOK.knownSeedDecryptAtomicFastC_sessOK` in `OuterDFSimDFSOK.lean`). -/
@[expose] def KnownSeedDFSpec {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {hw0 : 0 < w}
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    (idA idB : IdentityKey) (Ls Kc B_cap q j Bkdec : ℕ) : Prop :=
  ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (snapsE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.list (snapT ℓ Pt)))
    (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (tE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .nat)
    (wE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (B 32))
    (c'E : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))),
    noGrowE snapsE = true → noGrowE qBE = true → noGrowE tE = true →
    noGrowE wE = true → noGrowE c'E = true →
    (∀ ρ, P ρ → Sat (aEnc ℓ Pt) (.list (snapT ℓ Pt))
        (listCap q j, ((), (natCap j, (2 ^ 25, 2 ^ 25)))) (snapsE.eval ρ) ∧
      RawSnapsWF (snapsE.eval ρ) ∧
      (wE.eval ρ).length ≤ L_honest ℓ ∧
      (c'E.eval ρ).2.2.1.1.length ≤ L_honest ℓ) →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (knownSeedDecryptAtomicFastC idA idB Ls Kc B_cap (fig8SmIfaceDF ℓ Pt) snapsE qBE tE wE c'E))
      (fun _ y => ∀ decOpt out, y = some decOpt → decOpt = some out → out.1 ≤ B_cap ∧ out.2.1 ≤ B_cap)
      Bkdec

/-- Domain serialization weight bound for `.dl` / `.ij` challenger queries under `Fits w nc`. -/
theorem chalDom_dl_ij_df_weight_le {ℓ w W_cap nc : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hnc : Fits w nc) :
    97 * (24 + tyDomBits ((fig8SmIfaceDF ℓ Pt).dom .dl) ((), wireFig8CtShp W_cap nc)) ≤
      873 * W_cap + 200000 := by
  have hb : bits nc ≤ 192 := (bits_le_of_fits (by omega) hnc).trans hw192
  dsimp only [fig8SmIfaceDF, fig8CtT, fig8HdrT, lctT, wireSaltCtT,
    wireFig8CtShp, wireBytesShp, PtT, B, U64, BV256, tyDomBits]
  linarith

/-- Domain serialization weight bound for `SMTagDF.df` probe queries on two honest ciphertexts
(`0 * n` dynamic work!). -/
theorem chalDom_df_probe_weight_le {ℓ w nc₁ nc₂ : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hnc₁ : Fits w nc₁) (hnc₂ : Fits w nc₂) :
    97 * (24 + tyDomBits ((fig8SmIfaceDF ℓ Pt).dom .df) ((), (honestFig8CtShp ℓ nc₁, honestFig8CtShp ℓ nc₂))) ≤
      1746 * L_honest ℓ + 400000 := by
  have hb₁ : bits nc₁ ≤ 192 := (bits_le_of_fits (by omega) hnc₁).trans hw192
  have hb₂ : bits nc₂ ≤ 192 := (bits_le_of_fits (by omega) hnc₂).trans hw192
  dsimp only [fig8SmIfaceDF, fig8CtT, fig8HdrT, lctT, wireSaltCtT,
    honestFig8CtShp, honestBytesShp, PtT, B, U64, BV256, tyDomBits]
  linarith

/-- Extracts `.nat` leaf bounds `≤ natCap (j + 1)` from `.dl`/`.ij` `dfAnsShp` answers. -/
theorem rr_bounds_of_dfAnsShp_dl_ij {ℓ j : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (capTag : SMTagDF → ℕ) (g₀ : SMTagDF) (hg : g₀ = .dl ∨ g₀ = .ij) (y : ((fig8SmIfaceDF ℓ Pt).cod g₀).denote)
    (hs : Sat (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod g₀)
      (dfAnsShp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (outerPrimCap ℓ) capTag fig8CapNat (.inr (.inr g₀))) y) :
    match g₀ with
    | .dl | .ij => ∀ rr, y = some (.inr rr) → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1)
    | _ => True := by
  have hcap : fig8CapNat ≤ natCap (j + 1) := by
    dsimp only [fig8CapNat, natCap]
    exact (Nat.sub_le (2 ^ 60) 1).trans (Nat.le_add_right _ _)
  rcases hg with rfl | rfl
  · intro rr hy
    rw [hy] at hs
    exact ⟨hs.1.trans hcap, hs.2.1.trans hcap⟩
  · intro rr hy
    rw [hy] at hs
    exact ⟨hs.1.trans hcap, hs.2.1.trans hcap⟩


end AutoVars

end CryptoSpecsAndChalWeights

/-! ## §2. Receive Guards, `fwdOnAcceptFinishE`, & `fwdOnAcceptC` -/

section GuardsAndOnAccept


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfReFn" => sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
local notation "lDFE" => liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- **`fwdRefuseE_sessOK`:** `SessOK` for `fwdRefuseE C K Dh encPt encT decT lam Lq sE qBE wE isDelE`
extracting the crucial honest-wire invariant `b = false → isDelE.eval ρ = true → (wE.eval ρ).length ≤ L_honest ℓ`! -/
theorem fwdRefuseE_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (Lq q j W_cap : ℕ)
 (hLq : Fits w Lq) (hnc3 : Fits w (natCap j + 3)) (hWio : Fits w (100 * W_cap + 2 ^ 30))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {sE : Expr (aSessOps) Γ (simBaseT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 {wE : Expr (aSessOps) Γ (B 32)}
 {isDelE : Expr (aSessOps) Γ .bool}
 (hngS : noGrowE sE = true) (hngQ : noGrowE qBE = true)
 (hngW : noGrowE wE = true) (hngD : noGrowE isDelE = true)
 (hpre : ∀ ρ, P ρ → SatE (simMirT ℓ Pt) (simMirShp ℓ q j) (sE.eval ρ).1 ∧ (wE.eval ρ).length ≤ W_cap) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (fwdRefuseE C K Dh encPt encT decT lam Lq sE qBE wE isDelE))
      (fun ρ b => b = false → isDelE.eval ρ = true → (wE.eval ρ).length ≤ L_honest ℓ)
      (Lq * (300 * ℓ + 2 ^ 28) + 873 * W_cap + 2 ^ 21) := by
  have hw0 : 0 < w := by omega
  let IDF := fig8SmIfaceDF ℓ Pt
  dsimp only [fwdRefuseE, eLet]
  let tupT := Ty.prod (simBaseT ℓ Pt) (.prod .bool (.prod (B (ℓ := ℓ) (Pt := Pt) 32) .bool))
  have htup := ng (hw0 := hw0) (A := A) (qc := qc) (P := P)
    (Q := fun ρ (x : tupT.denote) => x = (sE.eval ρ, (qBE.eval ρ, (wE.eval ρ, isDelE.eval ρ))) ∧
      SatE (simMirT ℓ Pt) (simMirShp ℓ q j) x.1.1 ∧ x.2.2.1.length ≤ W_cap)
    (.pair sE (.pair qBE (.pair wE isDelE))) (by simp only [noGrowE, hngS, hngQ, hngW, hngD, Bool.and_self])
    (fun ρ hp _ => ⟨rfl, (hpre ρ hp).1, (hpre ρ hp).2⟩)
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ ((envHd ρ₁) = (sE.eval (envTl ρ₁), (qBE.eval (envTl ρ₁), (wE.eval (envTl ρ₁), isDelE.eval (envTl ρ₁)))) ∧
       SatE (simMirT ℓ Pt) (simMirShp ℓ q j) (envHd ρ₁).1.1 ∧ (envHd ρ₁).2.2.1.length ≤ W_cap)
  have hinTrOpt := mInTransitE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (I := IDF) (A := A) (qc := qc) hw64 hw192 hℓ Lq q j W_cap hLq hWio
    (P := P1) (sE := ssMir (.fst .v0)) (qE := .not (.fst (.snd .v0))) (wE := .fst (.snd (.snd .v0))) (Qw := fun ρ₁ w0 => w0 = (envHd ρ₁).2.2.1)
    (ng _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.1)
    (ngT _ rfl) (ng _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact ⟨hp₁.2.2.2, rfl⟩)
  have hinTrNone := (liftSessReE_caseOpt_sessOK
    (Qa := fun (ρ₁ : Env (tupT :: Γ)) (_ : (simRecT ℓ Pt).denote) => (envHd ρ₁).2.2.1.length ≤ L_honest ℓ)
    (Q := fun (ρ₁ : Env (tupT :: Γ)) (b : Bool) => b = false → (envHd ρ₁).2.2.1.length ≤ L_honest ℓ)
    (hinTrOpt.conseq (fun _ h => h) (fun ρ₁ res _ h r hr => by
      obtain ⟨hrSat, wv, hwEq, hrEq⟩ := h r hr; have hlen := len_le_of_sat_bytes32 hrSat.2.2; rw [hrEq, hwEq] at hlen; exact hlen) le_rfl)
    (ng (.bool true) rfl (fun _ _ _ h => nomatch h)) (ng (.bool false) rfl (fun ρ₂ hp₂ _ _ => hp₂.2))) <~ (by omega : _ ≤ Lq * (150 * ℓ + 2 ^ 27))
  have hinTrSome := (liftSessReE_caseOpt_sessOK (Qa := fun (_ : Env (tupT :: Γ)) (_ : (simRecT ℓ Pt).denote) => True)
    (Q := fun (_ : Env (tupT :: Γ)) (_ : Bool) => True) (hinTrOpt.conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
    (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.bool false) rfl (fun _ _ _ => trivial))
    (ng (hw0 := hw0) (A := A) (qc := qc) (P := fun ρ₂ => P1 (envTl ρ₂) ∧ True) (.bool true) rfl (fun _ _ _ => trivial))).conseq (B' := Lq * (150 * ℓ + 2 ^ 27)) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hdInTrNone := (liftSessReE_and_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (Q := fun ρ₁ b => b = (envHd ρ₁).2.2.2)
      (.snd (.snd (.snd .v0))) rfl (fun ρ₁ _ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); rfl)) hinTrNone).conseq
    (Q' := fun (ρ₁ : Env (tupT :: Γ)) b => b = false → (envHd ρ₁).2.2.2 = true → (envHd ρ₁).2.2.1.length ≤ L_honest ℓ)
    (fun _ h => h) (fun _ _ _ ⟨x, y, hbEq, hxEq, hyImp⟩ hb hd => by rw [hbEq, hxEq, hd] at hb; cases y; exact hyImp rfl; simp at hb) (Nat.zero_add _).le
  have hsafe := mSafeInjE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := IDF)
    (A := A) (WD := WD16 hw0 qc) q j hnc3 (P := P1) (sE := ssMir (.fst .v0)) (ng _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.1)
  have hinj := injOKAtomicE_df_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite W_cap (P := P1) (wE := .fst (.snd (.snd .v0)))
    (ng _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.2)
  have hrightInj := (liftSessReE_and_sessOK (ngT (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.not (.snd (.snd (.snd .v0)))) rfl)
    (liftSessReE_orE_sessOK (liftSessReE_orE_sessOK hinTrSome (liftSessReE_not_sessOK (Q := fun _ _ => True) hsafe))
      (liftSessReE_not_sessOK (Q := fun _ _ => True) hinj))) <~T le_rfl
  have hmidOr := (liftSessReE_orE_sessOK hdInTrNone hrightInj).conseq
    (Q' := fun (ρ₁ : Env (tupT :: Γ)) b => b = false → (envHd ρ₁).2.2.2 = true → (envHd ρ₁).2.2.1.length ≤ L_honest ℓ)
    (fun _ h => h) (fun _ _ _ h hb hd => by rcases h with ⟨hbt, _⟩ | ⟨h1, _⟩; rw [hbt] at hb; cases hb; exact h1 rfl hd) le_rfl
  have hbody := (liftSessReE_orE_sessOK (ngT (hw0 := hw0) (A := A) (qc := qc) (P := P1) (orE (ssStopped (.fst .v0)) (mWin (ssMir (.fst .v0)))) rfl) hmidOr).conseq
    (B' := Lq * (300 * ℓ + 2 ^ 28) + 873 * W_cap + 2 ^ 21)
    (Q' := fun (ρ₁ : Env (tupT :: Γ)) b => b = false → isDelE.eval (envTl ρ₁) = true → (wE.eval (envTl ρ₁)).length ≤ L_honest ℓ)
    (fun _ h => h) (fun ρ₁ _ hp₁ h hb hd => by
      rcases h with ⟨hbt, _⟩ | ⟨_, h2⟩
      · rw [hbt] at hb; cases hb
      · have hEq := hp₁.2.1; have hlen := h2 hb (by rw [hEq]; exact hd); rw [hEq] at hlen; exact hlen)
    (by have hLqSum : Lq * (150 * ℓ + 2 ^ 27) + Lq * (150 * ℓ + 2 ^ 27) ≤ Lq * (300 * ℓ + 2 ^ 28) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left Lq (by have : (2 : ℕ) ^ 27 + 2 ^ 27 ≤ 2 ^ 28 := (by norm_num); linarith)
        have : (2 : ℕ) ^ 20 ≤ 2 ^ 21 := by norm_num
        linarith)
  exact (liftSessReE_letE_sessOK (Qb := fun ρ b => b = false → isDelE.eval ρ = true → (wE.eval ρ).length ≤ L_honest ℓ) htup hbody).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

/-- `SessOK` for `fwdEvictedE C K Dh encPt encT decT lam honestCE sE qBE` (`0` work). -/
theorem fwdEvictedE_sessOK
 (hw64 : 64 ≤ w)
 {A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega)))}
 {qc : QueryCode
 (dfBaseI)}
 (q j : ℕ) (hnc1 : Fits w (natCap j + 1))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {honestCE : Expr (aSessOps) Γ
 (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
 {sE : Expr (aSessOps) Γ (simBaseT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 (hngH : noGrowE honestCE = true) (hngS : noGrowE sE = true) (hngQ : noGrowE qBE = true)
 (hmSat : ∀ ρ, P ρ → SatE (simMirT ℓ Pt) (simMirShp ℓ q j) (sE.eval ρ).1) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (fwdEvictedE C K Dh encPt encT decT lam honestCE sE qBE))
      (fun _ _ => True) 0 := by
  have hw0 : 0 < w := by omega
  dsimp only [fwdEvictedE, eLet]
  let tupT := Ty.prod (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) (.prod (simBaseT ℓ Pt) .bool)
  have htup := ng (hw0 := hw0) (A := A) (qc := qc) (P := P) (Q := fun _ (x : tupT.denote) => SatE (simMirT ℓ Pt) (simMirShp ℓ q j) x.2.1.1)
    (.pair honestCE (.pair sE qBE)) (by simp only [noGrowE, hngH, hngS, hngQ, Bool.and_self]) (fun ρ hp _ => hmSat ρ hp)
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ => P (envTl ρ₁) ∧ SatE (simMirT ℓ Pt) (simMirShp ℓ q j) (envHd ρ₁).2.1.1
  let bodyE : Expr (aSessOps) (tupT :: Γ) .bool :=
    .caseOpt (.fst .v0) (.bool false) (.not (.eqN (.fst (.fst .v0)) (.add (pGet (mEpoch (ssMir (.fst (.snd .v1)))) (.snd (.snd .v1))) (.nat 1))))
  have hbody : SOKw A (WD16 hw0 qc) P1 (lDFE hw0 bodyE) (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A _ (fun ρ₁ hp₁ _ => ?_) (fun _ _ _ => trivial) (fun ρ₁ _ _ => le_of_eq (exprWork_of_noOpE _ bodyE rfl ρ₁))
    rcases ρ₁ with (_ | ⟨⟨hc, sb, qb⟩, ρ₀⟩)
    dsimp only [bodyE, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero]
    refine ⟨trivial, ?_⟩
    cases hc with
    | none => trivial
    | some c0 =>
        have hfitP := exprFitsW_of_noGrowE w (sEnc) (pGet (mEpoch (ssMir (.fst (.snd (.v1 : Expr (aSessOps) (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) tupT))))) (.snd (.snd .v1))) rfl (.cons c0 (.cons (some c0, sb, qb) ρ₀))
        have hepLe : (if qb = true then sb.1.2.2.1.2 else sb.1.2.2.1.1) ≤ natCap j := by cases qb <;> [exact hp₁.2.2.2.1.1; exact hp₁.2.2.2.1.2]
        exact ⟨trivial, hfitP, fits64 hw64 (by norm_num), fits_mono (Nat.add_le_add_right hepLe 1) hnc1⟩
  exact (liftSessReE_letE_sessOK (Qb := fun _ _ => True) htup hbody) <~T (by omega)

/-- `SessOK` for `fwdSaltEqE C K Dh encPt encT decT lam honestCE lctE` (`≤ 16000`). -/
theorem fwdSaltEqE_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 {A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega)))}
 {qc : QueryCode
 (dfBaseI)}
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {honestCE : Expr (aSessOps) Γ
 (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
 {lctE : Expr (aSessOps) Γ (lctT (ℓ := ℓ) (Pt := Pt))}
 (hngH : noGrowE honestCE = true) (hngL : noGrowE lctE = true) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (fwdSaltEqE C K Dh encPt encT decT lam honestCE lctE))
      (fun _ _ => True) 16000 := by
  have hw0 : 0 < w := by omega
  dsimp only [fwdSaltEqE, eLet]
  let tupT := Ty.prod (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))) (lctT (ℓ := ℓ) (Pt := Pt))
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ => P (envTl ρ₁) ∧ True
  let P2 : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) → Prop := fun ρ₂ => P1 (envTl ρ₂) ∧ True
  exact (liftSessReE_letE_sessOK (Qb := fun _ _ => True)
    (ngT (hw0 := hw0) (A := A) (qc := qc) (P := P) (.pair honestCE lctE) (by simp only [noGrowE, hngH, hngL, Bool.and_self]))
    (liftSessReE_caseOpt_sessOK (Qa := fun (_ : Env (tupT :: Γ)) (_ : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) => True)
      (Q := fun (_ : Env (tupT :: Γ)) (_ : Bool) => True)
      (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.fst .v0) rfl (fun _ _ _ _ _ => trivial))
      ((ngT (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.bool false) rfl) <~ (Nat.zero_le 16000))
      ((lctSaltEqOfLctAtomicE_df_sessOK hw64 hw192 (ngT (hw0 := hw0) (A := A) (qc := qc) (P := P2) .v0 rfl)
        (ngT (hw0 := hw0) (A := A) (qc := qc) (P := P2) (.snd .v1) rfl)).conseq (B' := 16000) (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)))) <~T (by omega)

/-- `SessOK` for `fwdScAmbE C K Dh encPt encT decT lam sCE qBE`: increments `ssAmb` by at most `1`,
sending `simFullShp ℓ q j` to `simFullShpAmb ℓ q j (natCap (j + 1))` in `0` work. -/
theorem fwdScAmbE_sessOK
 (hw64 : 64 ≤ w)
 {A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega)))}
 {qc : QueryCode
 (dfBaseI)}
 (q j : ℕ) (hncFit : Fits w (natCap (j + 1)))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {sCE : Expr (aSessOps) Γ (simFullT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 (hsC : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) sCE)
 (fun _ sC => SatE (simFullT ℓ Pt) (simFullShp ℓ q j) sC ∧ RawSnapsWF sC.2.2.2) 0)
 (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) 0) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (fwdScAmbE C K Dh encPt encT decT lam sCE qBE))
      (fun _ sC' =>
        SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) sC' ∧
        RawSnapsWF sC'.2.2.2) 0 := by
  have hw0 : 0 < w := by omega
  have hncStep : natCap j + 1 ≤ natCap (j + 1) := by dsimp only [natCap]; linarith
  dsimp only [fwdScAmbE, fwdAmbCondE, eLet]
  let tTop := Ty.prod (simFullT ℓ Pt) .bool
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (SatE (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₁).1 ∧ RawSnapsWF (envHd ρ₁).1.2.2.2) ∧ True
  have hcond : SOKw A (WD16 hw0 qc) P1 (lDFE hw0 (.letE (.pair (scBase (.fst .v0)) (.snd .v0))
        (orE (mInWinE (ssMir (.fst .v0)) (.snd .v0)) (.and (.not (.snd .v0)) (anyChainKeyNoneE (pGet (ssChains (.fst .v0)) (.snd .v0)))))))
      (fun _ _ => True) 0 := by
    let tSub := Ty.prod (simBaseT ℓ Pt) .bool
    let Psub : Env (tSub :: tTop :: Γ) → Prop := fun ρs => P1 (envTl ρs) ∧ True
    exact (liftSessReE_letE_sessOK (Qb := fun _ _ => True) (ngT (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.pair (scBase (.fst .v0)) (.snd .v0)) rfl)
      ((liftSessReE_orE_sessOK (mInWinE_sessOK hw64 (ngT (hw0 := hw0) (A := A) (qc := qc) (P := Psub) (ssMir (.fst .v0)) rfl)
          (ngT (hw0 := hw0) (A := A) (qc := qc) (P := Psub) (.snd .v0) rfl))
        (liftSessReE_and_sessOK (ngT (hw0 := hw0) (A := A) (qc := qc) (P := Psub) (.not (.snd .v0)) rfl)
          (anyChainKeyNoneE_sessOK hw64 (ngT (hw0 := hw0) (A := A) (qc := qc) (P := Psub) (pGet (ssChains (.fst .v0)) (.snd .v0)) rfl)))) <~T le_rfl)) <~T (by omega)
  have hadd1 : SOKw A (WD16 hw0 qc) P1 (lDFE hw0 (.add (ssAmb (scBase (.fst .v0))) (.nat 1))) (fun _ a' => a' ≤ natCap (j + 1)) 0 := by
    let addE : Expr (aSessOps) (tTop :: Γ) .nat := .add (ssAmb (scBase (.fst .v0))) (.nat 1)
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A _ (fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨sC, _⟩, _⟩); exact ⟨trivial, fits64 hw64 (by norm_num), fits_mono ((Nat.add_le_add_right hp₁.2.1.1.1.2.2.2.2.2.2.1 1).trans hncStep) hncFit⟩)
      (fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨sC, _⟩, _⟩); exact (Nat.add_le_add_right hp₁.2.1.1.1.2.2.2.2.2.2.1 1).trans hncStep)
      (fun ρ₁ _ _ => le_of_eq (exprWork_of_noOpE _ addE rfl ρ₁))
  have hsetAmb : SOKw A (WD16 hw0 qc) P1 (lDFE hw0 (scSetBase (.fst .v0) (ssSetAmb (scBase (.fst .v0)) (.add (ssAmb (scBase (.fst .v0))) (.nat 1)))))
      (fun _ sC' => SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) sC' ∧ RawSnapsWF sC'.2.2.2) 0 := by
    dsimp only [scSetBase, ssSetAmb, eLet]
    have hss := liftSessReE_letE_sessOK (Qb := fun (_ : Env (tTop :: Γ)) b' => SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) b')
      (liftSessReE_pair_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (Q := fun _ b => SatE (simBaseT ℓ Pt) (simBaseShp ℓ q j) b)
        (scBase (.fst .v0)) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨sC, _⟩, _⟩); exact hp₁.2.1.1.1) hadd1)
      (ng (hw0 := hw0) (A := A) (qc := qc)
        (P := fun ρ₂ : Env (.prod (simBaseT ℓ Pt) .nat :: tTop :: Γ) => P1 (envTl ρ₂) ∧ SatE (simBaseT ℓ Pt) (simBaseShp ℓ q j) (envHd ρ₂).1 ∧ (envHd ρ₂).2 ≤ natCap (j + 1))
        (Q := fun _ b' => SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) b')
        (ssMk (ssMir (.fst .v0)) (ssPq (.fst .v0)) (ssPn (.fst .v0)) (ssUnackA (.fst .v0)) (ssHonest (.fst .v0)) (ssChains (.fst .v0)) (.snd .v0) (ssStopped (.fst .v0)))
        rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨⟨b, a'⟩, _⟩); exact ⟨hp₂.2.1.1, hp₂.2.1.2.1, hp₂.2.1.2.2.1, trivial, hp₂.2.1.2.2.2.2.1, hp₂.2.1.2.2.2.2.2.1, hp₂.2.2, trivial⟩)
    exact (liftSessReE_letE_sessOK (Qb := fun (_ : Env (tTop :: Γ)) sC' => SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) sC' ∧ RawSnapsWF sC'.2.2.2)
      (liftSessReE_pair_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (Q := fun _ sC => SatE (simFullT ℓ Pt) (simFullShp ℓ q j) sC ∧ RawSnapsWF sC.2.2.2)
        (.fst .v0) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.1) hss)
      (ng (hw0 := hw0) (A := A) (qc := qc)
        (P := fun ρ₂ : Env (.prod (simFullT ℓ Pt) (simBaseT ℓ Pt) :: tTop :: Γ) =>
          P1 (envTl ρ₂) ∧ (SatE (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₂).1 ∧ RawSnapsWF (envHd ρ₂).1.2.2.2) ∧ SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₂).2)
        (Q := fun _ sC' => SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) sC' ∧ RawSnapsWF sC'.2.2.2)
        (scMk (.snd .v0) (scKept (.fst .v0)) (scSent (.fst .v0)) (scSnaps (.fst .v0)))
        rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨⟨sC, b'⟩, _⟩); exact ⟨⟨hp₂.2.2, hp₂.2.1.1.2⟩, hp₂.2.1.2⟩)) <~ (by omega)
  exact (liftSessReE_letE_sessOK (Qb := fun (_ : Env Γ) sC' => SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) sC' ∧ RawSnapsWF sC'.2.2.2)
    (liftSessReE_pair_sessOK hsC hqB)
    (liftSessReE_ite_sessOK hcond hsetAmb (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.fst .v0) rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨_, _⟩); exact ⟨sat_simFullShpAmb_of_simFullShp hp₁.2.1.1, hp₁.2.1.2⟩))) <~ (by omega)

/-- `SessOK` for `fwdNewGuardRejectE C K Dh encPt encT decT lam sE qBE iE` (`0` work). -/
theorem fwdNewGuardRejectE_sessOK
 (hw64 : 64 ≤ w)
 {A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega)))}
 {qc : QueryCode
 (dfBaseI)}
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {sE : Expr (aSessOps) Γ (simBaseT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 {iE : Expr (aSessOps) Γ .nat}
 (hngS : noGrowE sE = true) (hngQ : noGrowE qBE = true) (hngI : noGrowE iE = true) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (fwdNewGuardRejectE C K Dh encPt encT decT lam sE qBE iE))
      (fun _ _ => True) 0 := by
  have hw0 : 0 < w := by omega
  dsimp only [fwdNewGuardRejectE, eLet]
  let tupT := Ty.prod (simBaseT ℓ Pt) (.prod .bool .nat)
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ => P (envTl ρ₁) ∧ True
  have hlt1 : SOKw A (WD16 hw0 qc) P1 (lDFE hw0 (.lt (.nat 25000) (.sub (.snd (.snd .v0)) (.nat 1)))) (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A _ (fun _ _ _ => ⟨fits64 hw64 (by norm_num), trivial, fits64 hw64 (by norm_num)⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
  have hlt2 : SOKw A (WD16 hw0 qc) P1 (lDFE hw0 (.not (.lt (.snd (.snd .v0)) (.nat (2 ^ 32))))) (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    exact SessOK.ret A _ (fun _ _ _ => ⟨trivial, fits64 hw64 (by norm_num)⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
  exact (liftSessReE_letE_sessOK (Qb := fun _ _ => True)
    (ngT (hw0 := hw0) (A := A) (qc := qc) (P := P) (.pair sE (.pair qBE iE)) (by dsimp only [noGrowE]; simp [hngS, hngQ, hngI]))
    ((liftSessReE_orE_sessOK (liftSessReE_orE_sessOK (mInWinE_sessOK hw64
        (ngT (hw0 := hw0) (A := A) (qc := qc) (P := P1) (ssMir (.fst .v0)) rfl)
        (ngT (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.fst (.snd .v0)) rfl)) hlt1) hlt2) <~T le_rfl)) <~T (by omega)

/-- `SessOK` for `fwdOnAcceptFinishE C K Dh encPt encT decT lam qep Lq sE csE qBE wE isDelE tE iE mE pq'E`. -/
theorem fwdOnAcceptFinishE_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 {A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega)))}
 {qc : QueryCode
 (dfBaseI)}
 (qep Lq q j W_cap : ℕ)
 (hLq1 : Fits w (Lq + 1)) (hqep : Fits w (qep + 1))
 (hnc3 : Fits w (natCap (j + 1) + 3)) (hWio : Fits w (100 * W_cap + 2 ^ 30))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {sE : Expr (aSessOps) Γ (simBaseT ℓ Pt)}
 {csE : Expr (aSessOps) Γ (.list (ghostChainT ℓ Pt))}
 {qBE : Expr (aSessOps) Γ .bool}
 {wE : Expr (aSessOps) Γ (B 32)}
 {isDelE : Expr (aSessOps) Γ .bool}
 {tE iE : Expr (aSessOps) Γ .nat}
 {mE : Expr (aSessOps) Γ (PlainT (ℓ := ℓ) (Pt := Pt))}
 {pq'E : Expr (aSessOps) Γ (B 32)}
 (hs : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) sE)
 (fun _ s => SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) s) 0)
 (hcs : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) csE)
 (fun _ cs =>
 SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) cs) 0)
 (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) 0)
 (hw : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) wE) (fun _ w0 => w0.length ≤ W_cap) 0)
 (hd : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) isDelE) (fun _ _ => True) 0)
 (ht : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) tE) (fun _ t => t ≤ natCap (j + 1)) 0)
 (hi : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) iE) (fun _ i => i ≤ natCap (j + 1)) 0)
 {Bm : ℕ}
 (hm : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) mE) (fun _ m => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m) Bm)
 (hpq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pq'E)
 (fun _ pq => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq) 0) :
    SOKw A (WD16 (by omega) qc) P
      (lDFE (by omega) (fwdOnAcceptFinishE C K Dh encPt encT decT lam qep Lq sE csE qBE wE isDelE tE iE mE pq'E))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) out.2)
      (Bm + Lq * (150 * ℓ + 2 ^ 27) + 2 ^ 20) := by
  have hw0 : 0 < w := by omega
  let IDF := fig8SmIfaceDF ℓ Pt
  have hLq : Fits w Lq := fits_mono (Nat.le_succ Lq) hLq1
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  let tOut := Ty.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt)
  let postB : tOut.denote → Prop := fun out =>
    SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
      ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
    SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) out.2
  dsimp only [fwdOnAcceptFinishE, eLet]
  let tupT := Ty.prod (simBaseT ℓ Pt) (.prod (.list (ghostChainT ℓ Pt))
    (.prod .bool (.prod (B 32) (.prod .bool (.prod .nat (.prod .nat
      (.prod (PlainT (ℓ := ℓ) (Pt := Pt)) (B 32))))))))
  have harg := liftSessReE_pair_sessOK hs
    (liftSessReE_pair_sessOK hcs (liftSessReE_pair_sessOK hqB (liftSessReE_pair_sessOK hw
          (liftSessReE_pair_sessOK hd (liftSessReE_pair_sessOK ht
              (liftSessReE_pair_sessOK hi (liftSessReE_pair_sessOK hm hpq)))))))
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₁).1 ∧
      SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) (envHd ρ₁).2.1 ∧
      True ∧
      (envHd ρ₁).2.2.2.1.length ≤ W_cap ∧
      True ∧
      (envHd ρ₁).2.2.2.2.2.1 ≤ natCap (j + 1) ∧
      (envHd ρ₁).2.2.2.2.2.2.1 ≤ natCap (j + 1) ∧
      SatE PlainT (ℓ / 32 + 1, 8 * ℓ) (envHd ρ₁).2.2.2.2.2.2.2.1 ∧
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₁).2.2.2.2.2.2.2.2
  -- Helper assembling `mkS' x mirE` whenever `mirE` evaluates to `simMirShp ℓ q (j + 1)`
  have hmkS : ∀ {Δ : List (Ty (sSig))} {P' : Env Δ → Prop} (xE : Expr (aSessOps) Δ tupT)
      (mirE : Expr (aSessOps) Δ (simMirT ℓ Pt)),
      noGrowE xE = true →
      (∀ ρ', P' ρ' → SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) (xE.eval ρ').1 ∧
        SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) (xE.eval ρ').2.1 ∧
        SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (xE.eval ρ').2.2.2.2.2.2.2.2) →
      SOKw A (WD16 hw0 qc) P' (lDFE hw0 mirE) (fun _ mir => SatE (simMirT ℓ Pt) (simMirShp ℓ q (j + 1)) mir) 0 →
      SOKw A (WD16 hw0 qc) P' (lDFE hw0 (ssMk mirE (pSet (ssPq (.fst xE)) (.fst (.snd (.snd xE)))
              (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd xE))))))))) (ssPn (.fst xE))
            (.and (ssUnackA (.fst xE)) (.fst (.snd (.snd xE)))) (ssHonest (.fst xE))
            (pSet (ssChains (.fst xE)) (.fst (.snd (.snd xE))) (.fst (.snd xE))) (ssAmb (.fst xE)) (ssStopped (.fst xE))))
        (fun _ s' => SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) s') 0 := by
    intro Δ P' xE mirE hngX hxSat hmir
    dsimp only [ssMk]
    let restBaseT : Ty (sSig) := .prod (.prod (B 32) (B 32)) (.prod (.prod U32 U32) (.prod .bool (.prod (.list (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))))
        (.prod (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt))) (.prod .nat .bool)))))
    have hrest := ng (hw0 := hw0) (A := A) (qc := qc) (P := P') (Q := fun _ r => SatE restBaseT (simBaseShp ℓ q (j + 1)).2 r)
      (.pair (pSet (ssPq (.fst xE)) (.fst (.snd (.snd xE))) (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd xE)))))))))
        (.pair (ssPn (.fst xE)) (.pair (.and (ssUnackA (.fst xE)) (.fst (.snd (.snd xE))))
          (.pair (ssHonest (.fst xE)) (.pair (pSet (ssChains (.fst xE)) (.fst (.snd (.snd xE))) (.fst (.snd xE))) (.pair (ssAmb (.fst xE)) (ssStopped (.fst xE))))))))
      (by simp only [pSet, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped, Expr.v0, noGrowE, hngX, Bool.and_self])
      fun ρ' hp' _ => by
        obtain ⟨hs0, hcs0, hpq0⟩ := hxSat ρ' hp'
        have hs1 := sat_simBaseShp_succ_of_simBaseShpAmb hs0
        exact ⟨by show SatE (.prod (B 32) (B 32)) _ (if (xE.eval ρ').2.2.1 = true then _ else _); cases (xE.eval ρ').2.2.1 <;> [exact ⟨hpq0, hs1.2.1.2⟩; exact ⟨hs1.2.1.1, hpq0⟩],
          hs1.2.2.1, trivial, hs1.2.2.2.2.1,
          by show SatE (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt))) _ (if (xE.eval ρ').2.2.1 = true then _ else _); cases (xE.eval ρ').2.2.1 <;> [exact ⟨hcs0, hs1.2.2.2.2.2.1.2⟩; exact ⟨hs1.2.2.2.2.2.1.1, hcs0⟩],
          hs1.2.2.2.2.2.2.1, trivial⟩
    exact (liftSessReE_pair_sessOK hmir hrest) <~ (by omega)
  have hinTr := mInTransitE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (I := IDF) (A := A) (qc := qc) hw64 hw192 hℓ Lq q j W_cap hLq hWio
    (P := P1) (sE := ssMir (.fst .v0)) (qE := .not (.fst (.snd (.snd .v0)))) (wE := .fst (.snd (.snd (.snd .v0)))) (Qw := fun _ _ => True)
    (ng _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨_, _⟩, _⟩); exact hp₁.2.1.1)
    (ngT _ rfl) (ng _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨_, _, _, _, _⟩, _⟩); exact ⟨hp₁.2.2.2.2.1, trivial⟩)
  let P2r : Env (simRecT ℓ Pt :: tupT :: Γ) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧ SatE (simRecT ℓ Pt) (((), (natCap j, natCap j)), ((ℓ / 32 + 1, 8 * ℓ), honestBytesShp ℓ)) (envHd ρ₂)
  have hmOptDel : SOKw A (WD16 hw0 qc) P2r (lDFE hw0
        (.ite (mChallContainsE Lq (ssMir (.fst .v1)) (srecPos .v0)) .none (.some (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))))))
      (fun _ om => SatE (.opt PlainT) (ℓ / 32 + 1, 8 * ℓ) om) 0 :=
    (liftSessReE_ite_sessOK (mChallContainsE_sessOK Lq hLq (P := P2r) (ngT (hw0 := hw0) (A := A) (qc := qc) (P := P2r) (ssMir (.fst .v1)) rfl)
        (ngT (hw0 := hw0) (A := A) (qc := qc) (P := P2r) (srecPos .v0) rfl))
      (ng .none rfl (fun _ _ _ => trivial))
      (ng (.some (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))))) rfl fun ρ₂ hp₂ _ => by
        rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.2.2.2.2.2.2.2.1)) <~ (by omega)
  have hrrDel : SOKw A (WD16 hw0 qc) P2r (lDFE hw0 (fwdAccRrE C K Dh encPt encT decT lam (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))
          (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))
          (.ite (mChallContainsE Lq (ssMir (.fst .v1)) (srecPos .v0)) .none (.some (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))))))))
      (fun _ rr? => SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) rr?) 0 := by
    dsimp only [fwdAccRrE]
    exact (liftSessReE_some_sessOK (liftSessReE_inr_sessOK (t₁ := .unit)
        (liftSessReE_pair_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (P := P2r) (Q := fun _ t => t ≤ natCap (j + 1)) (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.2.2.2.2.2.1)
          (liftSessReE_pair_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (P := P2r) (Q := fun _ i => i ≤ natCap (j + 1)) (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))) rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.2.2.2.2.2.2.1) hmOptDel)))).conseq
      (fun _ h => h) (fun _ y _ ⟨_, hy, p, hx, hp⟩ => by subst hy; subst hx; exact hp) (by omega)
  have hthenDel := (liftSessReE_caseOpt_sessOK
    (Qa := fun (_ : Env (tupT :: Γ)) r => SatE (simRecT ℓ Pt) (((), (natCap j, natCap j)), ((ℓ / 32 + 1, 8 * ℓ), honestBytesShp ℓ)) r)
    (Q := fun (_ : Env (tupT :: Γ)) out => postB out)
    (hinTr.conseq (fun _ h => h) (fun _ _ _ h r hr => (h r hr).1) le_rfl)
    (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.pair .none (.fst .v0)) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨_, _⟩, _⟩); exact ⟨trivial, sat_simBaseShp_succ_of_simBaseShpAmb hp₁.2.1⟩)
    ((liftSessReE_pair_sessOK hrrDel (hmkS (P' := P2r) .v1 (mAcceptE Lq (ssMir (.fst .v1)) (.fst (.snd (.snd .v1))) (srecPos .v0)) rfl
      (fun ρ₂ hp₂ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact ⟨hp₂.1.2.1, hp₂.1.2.2.1, hp₂.1.2.2.2.2.2.2.2.2.2⟩)
      ((mAcceptE_sessOK (A := A) (WD := WD16 hw0 qc) Lq q j (j + 1) (Nat.le_succ j) hLq1 (P := P2r) (sE := ssMir (.fst .v1)) (pE := .fst (.snd (.snd .v1))) (posE := srecPos .v0)
        (ng _ rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.1.1) (ngT _ rfl)
        (ng _ rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨r, _⟩); exact ⟨trivial, hp₂.2.1.2.1.trans hncLe, hp₂.2.1.2.2.trans hncLe⟩)) <~ (by omega)))).conseq (B' := 0) (fun _ h => h) (fun _ _ _ h => h) (by omega))).conseq (B' := Lq * (150 * ℓ + 2 ^ 27) + 2 ^ 20) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hltQep : SOKw A (WD16 hw0 qc) P1 (lDFE hw0 (.lt (.nat (qep + 1)) (.fst (.snd (.snd (.snd (.snd (.snd .v0)))))))) (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]; exact SessOK.ret A _ (fun _ _ _ => ⟨hqep, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_rfl)
  let posInjE : Expr (aSessOps) (tupT :: Γ) posTy :=
    .pair (.not (.fst (.snd (.snd .v0)))) (.pair (.fst (.snd (.snd (.snd (.snd (.snd .v0)))))) (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))
  have hposInj : SOKw A (WD16 hw0 qc) P1 (lDFE hw0 posInjE) (fun _ p => SatE posTy ((), (natCap (j + 1), natCap (j + 1))) p) 0 :=
    ng _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact ⟨trivial, hp₁.2.2.2.2.2.2.1, hp₁.2.2.2.2.2.2.2.1⟩
  have htrivThen := (liftSessReE_pair_sessOK
    (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (Q := fun _ rr? => SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) rr?)
      (fwdAccRrE C K Dh encPt encT decT lam (.fst (.snd (.snd (.snd (.snd (.snd .v0))))))
      (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) (.some (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))))) rfl
      fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact ⟨hp₁.2.2.2.2.2.2.1, hp₁.2.2.2.2.2.2.2.1, hp₁.2.2.2.2.2.2.2.2.1⟩)
    (hmkS (P' := P1) .v0 (mAcceptE Lq (ssMir (.fst .v0)) (.fst (.snd (.snd .v0))) posInjE) rfl
      (fun ρ₁ hp₁ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact ⟨hp₁.2.1, hp₁.2.2.1, hp₁.2.2.2.2.2.2.2.2.2⟩)
      ((mAcceptE_sessOK (A := A) (WD := WD16 hw0 qc) Lq q j (j + 1) (Nat.le_succ j) hLq1 (P := P1) (sE := ssMir (.fst .v0)) (pE := .fst (.snd (.snd .v0))) (posE := posInjE)
        (ng _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.1.1) (ngT _ rfl) hposInj) <~ (by omega)))).conseq (B' := 0) (Q' := fun _ out => postB out) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have htrivElse : SOKw A (WD16 hw0 qc) P1 (lDFE hw0 (.pair (.some (.inl .unit)) (ssSetMirWin (.fst .v0)))) (fun _ out => postB out) 0 :=
    ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.pair (.some (.inl .unit)) (ssSetMirWin (.fst .v0))) rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨sb, _⟩, _⟩); have hs1 := sat_simBaseShp_succ_of_simBaseShpAmb hp₁.2.1
      dsimp only [ssSetMirWin, mSetWin, ssMk, ssMir, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped, eLet, Expr.v0, Expr.eval, Env.get_cons_zero]
      exact ⟨trivial, ⟨trivial, trivial, hs1.1.2.2⟩, hs1.2⟩
  have htrivIte := (liftSessReE_ite_sessOK
    (mTrivialE_sessOK (A := A) (WD := WD16 hw0 qc) Lq q j hLq (fits_mono (Nat.add_le_add_right hncLe 3) hnc3) (P := P1) (sE := ssMir (.fst .v0)) (posE := posInjE)
      (ng _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.1.1) (hposInj <~T le_rfl))
    htrivThen htrivElse).conseq (B' := 0) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have helseDel := (liftSessReE_ite_sessOK hltQep
    (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.pair (.some (.inl .unit)) (.fst .v0)) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact ⟨trivial, sat_simBaseShp_succ_of_simBaseShpAmb hp₁.2.1⟩)
    htrivIte).conseq (B' := Lq * (150 * ℓ + 2 ^ 27) + 2 ^ 20) (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_le _)
  have hbody := (liftSessReE_ite_sessOK (ngT (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.fst (.snd (.snd (.snd (.snd .v0))))) rfl) hthenDel helseDel).conseq
    (B' := Lq * (150 * ℓ + 2 ^ 27) + 2 ^ 20) (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  exact (liftSessReE_letE_sessOK (Qb := fun _ out => postB out) harg hbody).conseq (fun _ h => h) (fun _ _ _ h => h) (by linarith)

/-- `SessOK` for `fwdOnAcceptC C K Dh encPt encT decT lam qep Lq sE ci?E pkE qBE wE isDelE tE iE mE pq'E`. -/
theorem fwdOnAcceptC_sessOK
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
 {A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega)))}
 {qc : QueryCode
 (dfBaseI)}
 (qep Lq q j W_cap : ℕ)
 (hLq1 : Fits w (Lq + 1)) (hqep : Fits w (qep + 1))
 (hnc3 : Fits w (natCap (j + 1) + 3)) (hWio : Fits w (100 * W_cap + 2 ^ 30))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {sE : Expr (aSessOps) Γ (simBaseT ℓ Pt)}
 {ci?E : Expr (aSessOps) Γ (.opt .nat)}
 {pkE : Expr (aSessOps) Γ PK}
 {qBE : Expr (aSessOps) Γ .bool}
 {wE : Expr (aSessOps) Γ (B 32)}
 {isDelE : Expr (aSessOps) Γ .bool}
 {tE iE : Expr (aSessOps) Γ .nat}
 {mE : Expr (aSessOps) Γ (PlainT (ℓ := ℓ) (Pt := Pt))}
 {pq'E : Expr (aSessOps) Γ (B 32)}
 {Bm : ℕ}
 (hs : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) sE)
 (fun _ s => SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) s) 0)
 (hci : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) ci?E) (fun _ _ => True) 0)
 (hpk : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pkE) (fun _ _ => True) 0)
 (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) 0)
 (hw : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) wE) (fun _ w0 => w0.length ≤ W_cap) 0)
 (hd : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) isDelE) (fun _ _ => True) 0)
 (ht : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) tE) (fun _ t => t ≤ natCap (j + 1)) 0)
 (hi : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) iE) (fun _ i => i ≤ natCap (j + 1)) 0)
 (hm : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) mE) (fun _ m => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m) Bm)
 (hpq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pq'E)
 (fun _ pq => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq) 0) :
    SOKw A (WD16 (by omega) qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq sE ci?E pkE qBE wE isDelE tE iE mE pq'E))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) out.2)
      (Bm + Lq * (150 * ℓ + 2 ^ 27) + 2 ^ 20) := by
  have hw0 : 0 < w := by omega
  let IDF := fig8SmIfaceDF ℓ Pt
  have hnc1 : Fits w (natCap (j + 1) + 1) := fits_mono (by omega) hnc3
  have h0fit : Fits w 0 := fits_mono (by omega) hnc1
  dsimp only [fwdOnAcceptC]
  rw [liftSessReC_bind, liftSessReC_bind]
  let tupT := Ty.prod (simBaseT ℓ Pt) (.prod (.opt .nat) (.prod PK
    (.prod .bool (.prod (B 32) (.prod .bool (.prod .nat (.prod .nat
      (.prod (PlainT (ℓ := ℓ) (Pt := Pt)) (B 32)))))))))
  have harg := liftSessReE_pair_sessOK hs
    (liftSessReE_pair_sessOK hci (liftSessReE_pair_sessOK hpk (liftSessReE_pair_sessOK hqB
          (liftSessReE_pair_sessOK hw (liftSessReE_pair_sessOK hd (liftSessReE_pair_sessOK ht
                (liftSessReE_pair_sessOK hi (liftSessReE_pair_sessOK hm hpq))))))))
  let P0 : Env (tupT :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧ SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₀).1 ∧ True ∧ True ∧ True ∧
      (envHd ρ₀).2.2.2.2.1.length ≤ W_cap ∧
      True ∧
      (envHd ρ₀).2.2.2.2.2.2.1 ≤ natCap (j + 1) ∧
      (envHd ρ₀).2.2.2.2.2.2.2.1 ≤ natCap (j + 1) ∧
      SatE PlainT (ℓ / 32 + 1, 8 * ℓ) (envHd ρ₀).2.2.2.2.2.2.2.2.1 ∧
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₀).2.2.2.2.2.2.2.2.2
  have hcsGet : ∀ {Δ : List (Ty (sSig))} {P' : Env Δ → Prop} (xE : Expr (aSessOps) Δ tupT), noGrowE xE = true →
      (∀ ρ', P' ρ' → SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) (xE.eval ρ').1) →
      SOKw A (WD16 hw0 qc) P' (lDFE hw0 (pGet (ssChains (.fst xE)) (.fst (.snd (.snd (.snd xE))))))
        (fun _ cs => SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) cs) 0 :=
    fun xE hngX hxSat => ng _ (by dsimp only [pGet, ssChains, eLet, Expr.v0, noGrowE]; simp [hngX]) fun ρ' hp' _ => by
      have hs1 := sat_simBaseShp_succ_of_simBaseShpAmb (hxSat ρ' hp')
      show SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) (if (xE.eval ρ').2.2.2.1 = true then _ else _)
      cases (xE.eval ρ').2.2.2.1 <;> [exact hs1.2.2.2.2.2.1.1; exact hs1.2.2.2.2.2.1.2]
  have hnoneCi : SOKw A (WD16 hw0 qc) P0 (liftSessReC C K Dh encPt encT decT lam IDF hw0 (.bind (ghostAcceptC IDF
            (.pair (.some (.fst (.snd (.snd .v0)))) (.pair (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) (.pair (.nat 0) .nil)))
            (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))))
          (.ret (pushChainE (pGet (ssChains (.fst .v1)) (.fst (.snd (.snd (.snd .v1))))) .v0))))
      (fun _ cs' => SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) cs') 0 := by
    rw [liftSessReC_bind]
    have hg0 : SOKw A (WD16 hw0 qc) P0 (lDFE hw0 (.pair (.some (.fst (.snd (.snd .v0)))) (.pair (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) (.pair (.nat 0) .nil))))
        (fun _ g => SatE (ghostChainT ℓ Pt) (ghostChainShp (natCap (j + 1))) g) 0 := by
      rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
      exact SessOK.ret A _ (fun _ _ _ => ⟨trivial, trivial, h0fit, trivial⟩)
        (fun ρ₀ hp₀ _ => by rcases ρ₀ with (_ | ⟨x, _⟩); exact ⟨sat_pk _, hp₀.2.2.2.2.2.2.2.1, Nat.zero_le _, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩) (fun _ _ _ => le_rfl)
    let Ppush : Env (ghostChainT ℓ Pt :: tupT :: Γ) → Prop := fun ρp => P0 (envTl ρp) ∧ SatE (ghostChainT ℓ Pt) (ghostChainShp (natCap (j + 1))) (envHd ρp)
    exact (SessOK.bind (ghostAcceptC_sessOK hw64 (natCap (j + 1)) hnc1 hg0
        (ng (hw0 := hw0) (A := A) (qc := qc) (P := P0) (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))) rfl fun ρ₀ hp₀ _ => by rcases ρ₀ with (_ | ⟨_, _⟩); exact hp₀.2.2.2.2.2.2.2.2.1))
      (pushChainE_sessOK hw64 (natCap (j + 1)) (P := Ppush)
        (hcsGet .v1 rfl fun ρp hpp => by rcases ρp with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hpp.1.2.1)
        (ng .v0 rfl fun ρp hpp _ => by rcases ρp with (_ | ⟨_, _⟩); exact hpp.2))) <~ (by omega)
  let PsomeCi : Env (.nat :: tupT :: Γ) → Prop := fun ρs => P0 (envTl ρs) ∧ True
  have hchains := liftSessReC_caseOpt_sessOK (Qa := fun (_ : Env (tupT :: Γ)) (_ : ℕ) => True)
    (Q := fun (_ : Env (tupT :: Γ)) cs' => SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) cs')
    (ng (hw0 := hw0) (A := A) (qc := qc) (P := P0) (.fst (.snd .v0)) rfl (fun _ _ _ _ _ => trivial)) hnoneCi
    ((modifyChainAcceptC_sessOK hw64 (natCap (j + 1)) hnc1 (P := PsomeCi)
      (hcsGet .v1 rfl fun ρs hps => by rcases ρs with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hps.1.2.1) (ngT .v0 rfl)
      (ng (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))) rfl fun ρs hps _ => by rcases ρs with (_ | ⟨_, _ | ⟨⟨_, _, _, _, _, _, _, _, _⟩, _⟩⟩); exact hps.1.2.2.2.2.2.2.2.2.1)) <~ (by omega : _ ≤ 0))
  let P1 : Env (.list (ghostChainT ℓ Pt) :: tupT :: Γ) → Prop := fun ρ₁ => P0 (envTl ρ₁) ∧ SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) (envHd ρ₁)
  have hfin := fwdOnAcceptFinishE_sessOK (A := A) (qc := qc) hw64 hw192 hℓ qep Lq q j W_cap hLq1 hqep hnc3 hWio (P := P1) (Bm := 0)
    (ng (.fst .v1) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.2.1)
    (ng .v0 rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2)
    (ngT (.fst (.snd (.snd (.snd .v1)))) rfl)
    (ng (.fst (.snd (.snd (.snd (.snd .v1))))) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.2.2.2.2.2.1)
    (ngT (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) rfl)
    (ng (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.2.2.2.2.2.2.2.1)
    (ng (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.2.2.2.2.2.2.2.2.1)
    (ng (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))))) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.2.2.2.2.2.2.2.2.2.1)
    (ng (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))))) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.2.2.2.2.2.2.2.2.2.2)
  exact (SessOK.bind harg (SessOK.bind hchains hfin)) <~ (by linarith)

end AutoVars

end GuardsAndOnAccept

/-! ## §3. Forward-Secrecy / DeliverForge Sub-Computations -/

section FwdSubComps


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt}

local notation "dfBaseI" => sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfReFn" => sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
local notation "lDFE" => liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "lDFC" => liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

/-- `simFullShpAmb` generalization of `fwdScAcceptUpdateE_df_sessOK`: since `fwdScAcceptUpdateE`
ignores `scBase sC` and `(simFullShpAmb ℓ q j (natCap (j + 1))).2 = (simFullShp ℓ q j).2`,
it accepts `sC` of shape `simFullShpAmb ℓ q j (natCap (j + 1))` directly! -/
theorem fwdScAcceptUpdateE_amb_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey) (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (T q j wLen : ℕ)
 (hTMfjFit : Fits w (T + maxForwardJumps))
 (hnc1 : Fits w (natCap (j + 1) + 1))
 (hTSk : T + maxForwardJumps ≤ skCap q)
 (hWio : Fits w (400 * wLen + 2 ^ 31))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {sCE : Expr (aSessOps) Γ (simFullT ℓ Pt)}
 {base'E : Expr (aSessOps) Γ (simBaseT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 {cE : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {BsC Bb' BqB Bc : ℕ}
 (hsC : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) sCE)
 (fun _ sC =>
 SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) sC ∧
 RawSnapsWF sC.2.2.2) BsC)
 (hb' : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) base'E)
 (fun _ b => SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) b) Bb')
 (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) BqB)
 (hc : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) cE) (fun _ c => c.2.2.1.1.length ≤ wLen) Bc) :
    SOKw A (WD16 (by omega) qc) P
      (lDFE (by omega) (fwdScAcceptUpdateE C K idA idB Dh encPt encT decT lam T sCE base'E qBE cE))
      (fun _ sC' =>
        SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) sC' ∧ RawSnapsWF sC'.2.2.2)
      (BsC + Bb' + BqB + Bc + 2271 * wLen + 13000 * ℓ + 2 ^ 37) := by
  have hw0 : 0 < w := by omega
  let IDF := fig8SmIfaceDF ℓ Pt
  dsimp only [fwdScAcceptUpdateE, eLet]
  have harg := liftSessReE_pair_sessOK hsC (liftSessReE_pair_sessOK hb' (liftSessReE_pair_sessOK hqB hc))
  let tTop := Ty.prod (simFullT ℓ Pt) (.prod (simBaseT ℓ Pt) (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt))))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧
      (SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₁).1 ∧ RawSnapsWF (envHd ρ₁).1.2.2.2) ∧
      SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) (envHd ρ₁).2.1 ∧
      True ∧ (envHd ρ₁).2.2.2.2.2.1.1.length ≤ wLen
  have hk0 : SOKw A (WD16 hw0 qc) P1 (lDFE hw0 (pGet (scKept (.fst .v0)) (.fst (.snd (.snd .v0)))))
      (fun _ k => SatE (keptT ℓ Pt) (keptShp q j) k) 0 :=
    ng _ rfl fun ρ₁ hp₁ _ => by
      rcases ρ₁ with (_ | ⟨⟨sC, _, qb, _⟩, _⟩)
      show SatE (keptT ℓ Pt) (keptShp q j) (if qb = true then sC.2.1.2 else sC.2.1.1)
      cases qb <;> [exact hp₁.2.1.1.2.1.1; exact hp₁.2.1.1.2.1.2]
  have hkr := keptRecvAtomicE_df_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite T q j wLen hTMfjFit hnc1 hTSk hWio hk0
    (ng (.snd (.snd (.snd .v0))) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.2.2)
  have hkeptPair : SOKw A (WD16 hw0 qc) P1 (lDFE hw0 (pSet (scKept (.fst .v0)) (.fst (.snd (.snd .v0)))
          (keptRecvAtomicE idA idB T (pGet (scKept (.fst .v0)) (.fst (.snd (.snd .v0)))) (.snd (.snd (.snd .v0))))))
      (fun _ kp => SatE (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (keptShp q (j + 1), keptShp q (j + 1)) kp)
      (2271 * wLen + 13000 * ℓ + 2 ^ 37) := by
    dsimp only [pSet, eLet]
    exact (liftSessReE_letE_sessOK (Qb := fun (_ : Env (tTop :: Γ)) kp => SatE (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (keptShp q (j + 1), keptShp q (j + 1)) kp)
      (liftSessReE_pair_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (Q := fun _ kp => SatE (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (keptShp q j, keptShp q j) kp)
          (scKept (.fst .v0)) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨_, _⟩, _⟩); exact hp₁.2.1.1.2.1)
        (liftSessReE_pair_sessOK (ngT (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.fst (.snd (.snd .v0))) rfl) hkr))
      (ng (hw0 := hw0) (A := A) (qc := qc)
        (P := fun ρ₂ : Env (.prod (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (.prod .bool (keptT ℓ Pt)) :: tTop :: Γ) =>
          P1 (envTl ρ₂) ∧ SatE (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (keptShp q j, keptShp q j) (envHd ρ₂).1 ∧ True ∧ SatE (keptT ℓ Pt) (keptShp q (j + 1)) (envHd ρ₂).2.2)
        (Q := fun _ kp => SatE (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (keptShp q (j + 1), keptShp q (j + 1)) kp)
        (.ite (.fst (.snd .v0)) (.pair (.fst (.fst .v0)) (.snd (.snd .v0))) (.pair (.snd (.snd .v0)) (.snd (.fst .v0)))) rfl fun ρ₂ hp₂ _ => by
          rcases ρ₂ with (_ | ⟨⟨kpOld, qb, kNew⟩, _⟩); simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
          cases qb <;> [exact ⟨hp₂.2.2.2, sat_keptShp_mono (Nat.le_succ j) hp₂.2.1.2⟩; exact ⟨sat_keptShp_mono (Nat.le_succ j) hp₂.2.1.1, hp₂.2.2.2⟩])) <~ (by linarith)
  dsimp only [scMk]
  exact (liftSessReE_letE_sessOK (Qb := fun (_ : Env Γ) sC' => SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) sC' ∧ RawSnapsWF sC'.2.2.2)
    harg ((liftSessReE_pair_sessOK
      (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (Q := fun _ b => SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) b) (.fst (.snd .v0)) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.1)
      (liftSessReE_pair_sessOK hkeptPair (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (Q := fun _ tl => SatE (.prod (.list (sentEntryT ℓ Pt)) (.list (snapT ℓ Pt))) (simFullShp ℓ q (j + 1)).2.2 tl ∧ RawSnapsWF tl.2)
        (.pair (scSent (.fst .v0)) (scSnaps (.fst .v0))) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨_, _⟩, _⟩); exact ⟨(sat_simFullShp_succ_of_simFullShpAmb hp₁.2.1.1).2.2, hp₁.2.1.2⟩))).conseq
      (Q' := fun (_ : Env (tTop :: Γ)) sC' => SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) sC' ∧ RawSnapsWF sC'.2.2.2)
      (fun _ h => h) (fun _ _ _ ⟨hbSat, hkSat, htlSat, hwf⟩ => ⟨⟨hbSat, hkSat, htlSat⟩, hwf⟩) le_rfl)) <~ (by linarith)

/-- `SessOK` for `fwdInTE C K Dh encPt encT decT lam Lq sE qBE c'E`
(`≤ Bs + Bq + Bc + Lq * (300 * ℓ + 2 ^ 29) + 100 * W_cap + 2 ^ 20`). -/
theorem fwdInTE_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (Lq q j W_cap : ℕ)
 (hLq : Fits w Lq) (hWio : Fits w (400 * W_cap + 2 ^ 31))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {sE : Expr (aSessOps) Γ (simBaseT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 {c'E : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {Bs Bq Bc : ℕ}
 (hs : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) sE)
 (fun _ s => SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) s) Bs)
 (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) Bq)
 (hc' : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) c'E) (fun _ c' => c'.2.2.1.1.length ≤ W_cap) Bc) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (fwdInTE C K Dh encPt encT decT lam Lq sE qBE c'E))
      (fun _ _ => True)
      (Bs + Bq + Bc + Lq * (300 * ℓ + 2 ^ 29) + 100 * W_cap + 2 ^ 20) := by
  have hw0 : 0 < w := by omega
  let IDF := fig8SmIfaceDF ℓ Pt
  have hW100 : Fits w (100 * W_cap + 2 ^ 30) := fits_mono (by have : (2 : ℕ) ^ 30 ≤ 2 ^ 31 := (by norm_num); linarith) hWio
  have hW8 : Fits w (100 * (W_cap + 8) + 2 ^ 30) := fits_mono (by have : 800 + (2 : ℕ) ^ 30 ≤ 2 ^ 31 := (by norm_num); linarith) hWio
  dsimp only [fwdInTE, eLet]
  let tupT := Ty.prod (simBaseT ℓ Pt) (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt)))
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₁).1 ∧ True ∧ (envHd ρ₁).2.2.2.2.1.1.length ≤ W_cap
  let honElemT := Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))
  let Pany : Env (honElemT :: tupT :: Γ) → Prop := fun ρa => P1 (envTl ρa) ∧ (envHd ρa).2.2.2.1.1.length ≤ L_honest ℓ
  have hany := liftSessReE_anyB_sessOK Lq Lq hLq
    (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (Q := fun _ (xs : List honElemT.denote) => (xs.take Lq).length ≤ Lq ∧ ∀ p : honElemT.denote, p ∈ xs.take Lq → p.2.2.2.1.1.length ≤ L_honest ℓ)
      (ssHonest (.fst .v0)) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨s, _⟩, _⟩); exact ⟨List.length_take_le Lq _, fun p hp => len_le_of_sat_bytes32 (hp₁.2.1.2.2.2.2.1.2 p (List.mem_of_mem_take hp)).2.2.2.1.1⟩)
    (eqFig8CAtomicE_df_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite W_cap hW100 (P := Pany) (c1 := .snd .v0) (c2 := .snd (.snd .v1))
      (ng _ rfl fun ρa hpa _ => by rcases ρa with (_ | ⟨⟨_, _⟩, _⟩); exact hpa.2)
      (ng _ rfl fun ρa hpa _ => by rcases ρa with (_ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩); exact hpa.1.2.2.2))
  have hinTr := mInTransitE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := IDF) (A := A) (qc := qc)
    hw64 hw192 hℓ Lq q j (W_cap + 8) hLq hW8 (P := P1) (sE := ssMir (.fst .v0)) (qE := .not (.fst (.snd .v0))) (wE := toWireAtomicE (.snd (.snd .v0))) (Qw := fun _ _ => True)
    (ng _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.1.1) (ngT _ rfl)
    ((toWireAtomicE_wire_sessOK (A := A) (qc := qc) hw64 hw192 W_cap hWio (P := P1) (cE := .snd (.snd .v0))
      (ng _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨_, _, _⟩, _⟩); exact hp₁.2.2.2)).conseq (fun _ h => h) (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl)
  have hcaseOpt := liftSessReE_caseOpt_sessOK (Qa := fun (_ : Env (tupT :: Γ)) (_ : (simRecT ℓ Pt).denote) => True) (Q := fun (_ : Env (tupT :: Γ)) (_ : Bool) => True)
    (hinTr.conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
    (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.bool false) rfl (fun _ _ _ => trivial))
    (ng (hw0 := hw0) (A := A) (qc := qc) (P := fun ρ₂ => P1 (envTl ρ₂) ∧ True) (.bool true) rfl (fun _ _ _ => trivial))
  exact (liftSessReE_letE_sessOK (Qb := fun _ _ => True) (liftSessReE_pair_sessOK hs (liftSessReE_pair_sessOK hqB hc'))
    ((liftSessReE_and_sessOK hany hcaseOpt) <~T (by
      have hLqSum : Lq * (0 + 0 + 150 * ℓ + 2 ^ 28) + Lq * (150 * ℓ + 2 ^ 27) ≤ Lq * (300 * ℓ + 2 ^ 29) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left Lq (by have : (2 : ℕ) ^ 28 + 2 ^ 27 ≤ 2 ^ 29 := (by norm_num); linarith)
      have : (40000 : ℕ) ≤ 2 ^ 20 := by norm_num
      linarith : _ ≤ Lq * (300 * ℓ + 2 ^ 29) + 100 * W_cap + 2 ^ 20))) <~T (by linarith)

/-- `SessOK` for `fwdProbeC C K Dh encPt encT decT lam Lq qBE c'E exE` on honest-wire inputs
(`0 * n` dynamic work!). -/
theorem fwdProbeC_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (capTag : SMTagDF → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (Lq q j : ℕ)
 (hLq : Fits w Lq) (hncFit : Fits w (natCap (j + 1)))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {qBE : Expr (aSessOps) Γ .bool}
 {c'E : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {exE : Expr (aSessOps) Γ
 (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
 (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) 0)
 (hc' : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) c'E) (fun _ c' => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt))
 (honestFig8CtShp ℓ (natCap (j + 1))) c') 0)
 (hex : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) exE) (fun _ ex => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))
 (listCap q j, honestFig8CtShp ℓ (natCap j)) ex) 0) :
    SOKw A (WD16 (by omega) qc) P (lDFC (by omega) (fwdProbeC C K Dh encPt encT decT lam Lq qBE c'E exE))
      (fun _ ex' => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))
        (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1))) ex')
      (Lq * (150 * ℓ + 2 ^ 28) + 1746 * L_honest ℓ + dfTightChalWeight w capTag .df + 2 ^ 20) := by
  have hw0 : 0 < w := by omega
  let IDF := fig8SmIfaceDF ℓ Pt
  have hncjFit : Fits w (natCap j) := fits_mono (natCap_mono (Nat.le_succ j)) hncFit
  have hHonIo : Fits w (100 * L_honest ℓ + 2 ^ 30) := fits_w100 (fits_hon400 hw64 hℓ)
  dsimp only [fwdProbeC]; rw [liftSessReC_bind]
  let tupT := Ty.prod .bool (.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))))
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ True ∧ SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) (envHd ρ₁).2.1 ∧
      SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) (envHd ρ₁).2.2
  let Pfind : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) → Prop := fun ρf =>
    P1 (envTl ρf) ∧ SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) (envHd ρf)
  have hfind := (liftSessReE_findB_sessOK Lq Lq hLq
    (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (Q := fun _ (xs : List (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) => (xs.take Lq).length ≤ Lq ∧ ∀ c0 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote, c0 ∈ xs.take Lq → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)
      (.snd (.snd .v0)) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact ⟨List.length_take_le Lq _, fun c0 hc0 => hp₁.2.2.2.2 c0 (List.mem_of_mem_take hc0)⟩)
    ((sameWireFig8AtomicE_df_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite (L_honest ℓ) hHonIo (P := Pfind) (c1 := .v0) (c2 := .fst (.snd .v1))
      (ng _ rfl fun ρf hpf _ => by rcases ρf with (_ | ⟨_, _⟩); exact len_le_of_sat_bytes32 hpf.2.2.2.1.1)
      (ng _ rfl fun ρf hpf _ => by rcases ρf with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact len_le_of_sat_bytes32 hpf.1.2.2.1.2.2.1.1)) <~ (by have : (2 : ℕ) ^ 27 + 2 ^ 21 ≤ 2 ^ 28 := (by norm_num); linarith : _ ≤ 150 * ℓ + 2 ^ 28))).conseq
    (B' := Lq * (150 * ℓ + 2 ^ 28)) (Q' := fun (_ : Env (tupT :: Γ)) res => ∀ c0, res = some c0 → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)
    (fun _ h => h) (fun _ _ _ h c0 hc0 => (h c0 hc0).1) (Nat.zero_add _).le
  let exShp1 : Shp (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) := (listCap q (j + 1), honestFig8CtShp (Pt := Pt) ℓ (natCap (j + 1)))
  let BqDf := 1746 * L_honest ℓ + dfTightChalWeight w capTag .df + 2 ^ 20
  let Psome : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) → Prop := fun ρ₂ => P1 (envTl ρ₂) ∧ SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) (envHd ρ₂)
  have hsome : SOKw A (WD16 hw0 qc) Psome (lDFC hw0 (.bind (Comp.query (I := IDF) SMTagDF.df (.pair (.fst .v1) (.pair .v0 (.fst (.snd .v1))))) (.ret (.snd (.snd .v2)))))
      (fun _ ex' => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) exShp1 ex') BqDf := by
    rw [liftSessReC_bind]
    have hdomLe := chalDom_df_probe_weight_le (ℓ := ℓ) (Pt := Pt) hw64 hw192 hncjFit hncFit
    exact (SessOK.bind ((liftSessReC_chalQuery_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .df ((), (honestFig8CtShp ℓ (natCap j), honestFig8CtShp ℓ (natCap (j + 1)))) rfl
        (ngRet (hw0 := hw0) (A := A) (qc := qc) (P := Psome) (.pair (.fst .v1) (.pair .v0 (.fst (.snd .v1)))) rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩); exact ⟨trivial, hp₂.2, hp₂.1.2.2.1⟩)) <~T le_rfl)
      (ng (hw0 := hw0) (A := A) (qc := qc) (P := fun ρ₃ : Env (IDF.cod .df :: fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) => Psome (envTl ρ₃) ∧ True) (.snd (.snd .v2)) rfl fun ρ₃ hp₃ _ => by
        rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩⟩); exact sat_ex_mono (Nat.le_succ j) hp₃.1.1.2.2.2)) <~
      (by dsimp only [BqDf]; have : (400000 : ℕ) ≤ 2 ^ 20 := (by norm_num); linarith)
  exact (SessOK.bind (liftSessReE_pair_sessOK hqB (liftSessReE_pair_sessOK hc' hex))
    (liftSessReC_caseOpt_sessOK (Qa := fun (_ : Env (tupT :: Γ)) c0 => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c0)
      (Q := fun (_ : Env (tupT :: Γ)) ex' => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) exShp1 ex') hfind
      ((ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.snd (.snd .v0)) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨_, _, _⟩, _⟩); exact sat_ex_mono (Nat.le_succ j) hp₁.2.2.2) <~ (Nat.zero_le BqDf))
      hsome)) <~ (by dsimp only [BqDf]; exact le_of_eq (by ring))

/-- `SessOK` for `fwdEvalCKSC C K idA idB Dh encPt encT decT lam Lq T Kc B_cap sCE qBE wE cE c'E`
on honest-wire inputs (`0 * n` dynamic work!). -/
theorem fwdEvalCKSC_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey) (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (Lq T Kc B_cap q j Bkdec : ℕ)
 (hLq : Fits w Lq)
 (hTMfjFit : Fits w (T + maxForwardJumps))
 (hB : Fits w B_cap) (hBnc : B_cap ≤ natCap (j + 1))
 (hnc1 : Fits w (natCap (j + 1) + 1))
 (hTSk : T + maxForwardJumps ≤ skCap q)
 (hkdec : KnownSeedDFSpec (hw0 := by omega) A qc idA idB Lq Kc B_cap q j Bkdec)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {sCE : Expr (aSessOps) Γ (simFullT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 {wE : Expr (aSessOps) Γ (B 32)}
 {cE c'E : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 (hsC : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) sCE)
 (fun _ sC =>
 SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) sC ∧
 RawSnapsWF sC.2.2.2) 0)
 (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) 0)
 (hw : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) wE) (fun _ w0 => w0.length ≤ L_honest ℓ) 0)
 (hc : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) cE) (fun _ c => c.2.2.1.1.length ≤ L_honest ℓ) 0)
 (hc' : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) c'E)
 (fun _ c' => c'.1.1 ≤ natCap (j + 1) ∧ c'.2.2.1.1.length ≤ L_honest ℓ) 0) :
    SOKw A (WD16 (by omega) qc) P
      (lDFC (by omega) (fwdEvalCKSC C K idA idB Dh encPt encT decT lam Lq T Kc B_cap sCE qBE wE cE c'E))
      (fun _ res =>
        ∀ inner r, res = some inner → inner = some r →
          r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
      (Lq * (150 * ℓ + 2 ^ 28) + 60000 * ℓ + 2 ^ 39 + Bkdec) := by
  have hw0 : 0 < w := by omega
  have hncFit : Fits w (natCap (j + 1)) := fits_mono (Nat.le_succ _) hnc1
  have hHon400 := fits_hon400 hw64 hℓ
  have hHon100 := fits_w100 hHon400
  dsimp only [fwdEvalCKSC]; rw [liftSessReC_bind]
  let tupT := Ty.prod (simFullT ℓ Pt) (.prod .bool (.prod (B 32) (.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (fig8CtT (ℓ := ℓ) (Pt := Pt)))))
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₁).1 ∧ RawSnapsWF (envHd ρ₁).1.2.2.2) ∧
      True ∧ (envHd ρ₁).2.2.1.length ≤ L_honest ℓ ∧ (envHd ρ₁).2.2.2.1.2.2.1.1.length ≤ L_honest ℓ ∧
      ((envHd ρ₁).2.2.2.2.1.1 ≤ natCap (j + 1) ∧ (envHd ρ₁).2.2.2.2.2.2.1.1.length ≤ L_honest ℓ)
  let innerP : (Ty.opt (kDecOutT ℓ Pt)).denote → Prop := fun inner => ∀ r, inner = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1)
  have hpred := fwdOrElseOptE_sessOK (Qx := fun (_ : Env (tupT :: Γ)) => innerP)
    ((keptEvalAtomicE_df_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite T B_cap q j (natCap (j + 1)) (L_honest ℓ)
      hTMfjFit hB hnc1 hTSk hBnc hHon400 (P := P1) (kE := pGet (scKept (.fst .v0)) (.fst (.snd .v0))) (cE := .snd (.snd (.snd (.snd .v0))))
      (ng _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨_, qb, _⟩, _⟩); cases qb <;> [exact hp₁.2.1.1.2.1.1; exact hp₁.2.1.1.2.1.2])
      (ng _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.2.2.2)).conseq
      (fun _ h => h) (fun _ _ _ h inner hi r hr => ⟨(h inner r hi hr).1, (h inner r hi hr).2.trans hBnc⟩) le_rfl)
    ((sentEvalAtomicE_df_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite Lq B_cap q j (natCap (j + 1)) (L_honest ℓ) (L_honest ℓ)
      hLq hB hncFit hHon100 hHon400 (P := P1) (sentE := scSent (.fst .v0)) (cE := .fst (.snd (.snd (.snd .v0)))) (c'E := .snd (.snd (.snd (.snd .v0))))
      (ng _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.1.1.2.2.1)
      (ng _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.2.2.1)
      (ng _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.2.2.2)).conseq
      (fun _ h => h) (fun _ _ _ h inner hi r hr => ⟨(h inner r hi hr).1, (h inner r hi hr).2.trans hBnc⟩) le_rfl)
  have hkdecCall := (hkdec (P := P1) (scSnaps (.fst .v0)) (.fst (.snd .v0)) (.fst (.fst (.fst (.snd (.snd (.snd .v0)))))) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd (.snd .v0))))
    rfl rfl rfl rfl rfl fun ρ₁ hp₁ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact ⟨hp₁.2.1.1.2.2.2, hp₁.2.1.2, hp₁.2.2.2.1, hp₁.2.2.2.2.2.2⟩).conseq
    (Q' := fun _ res => ∀ inner r, res = some inner → inner = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
    (fun _ h => h) (fun _ _ _ h inner r hi hr => ⟨(h inner r hi hr).1.trans hBnc, (h inner r hi hr).2.trans hBnc⟩) le_rfl
  exact (SessOK.bind (liftSessReE_pair_sessOK hsC (liftSessReE_pair_sessOK hqB (liftSessReE_pair_sessOK hw (liftSessReE_pair_sessOK hc hc'))))
    (liftSessReC_caseOpt_sessOK (Qa := fun (_ : Env (tupT :: Γ)) inner => innerP inner)
      (Q := fun (_ : Env (tupT :: Γ)) res => ∀ inner r, res = some inner → inner = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
      hpred hkdecCall
      ((ng (hw0 := hw0) (A := A) (qc := qc) (P := fun ρ₂ : Env (.opt (kDecOutT ℓ Pt) :: tupT :: Γ) => P1 (envTl ρ₂) ∧ innerP (envHd ρ₂))
        (.some .v0) rfl fun ρ₂ hp₂ _ inner r hi hr => by rcases ρ₂ with (_ | ⟨_, _⟩); injection hi with hi'; rw [← hi'] at hr; exact hp₂.2 r hr) <~ (Nat.zero_le Bkdec)))) <~
    (by dsimp only [L_honest]; have : 2271 * 6 + 13000 + (2271 * 6 + 13000) ≤ (60000 : ℕ) := (by norm_num); have : 2271 * 2 ^ 22 + 2 ^ 37 + (2271 * 2 ^ 22 + 2 ^ 37) ≤ (2 : ℕ) ^ 39 := (by norm_num); linarith)

/-- Post-`.dl`-query continuation of `fwdResyncC`. -/
private theorem fwdResync_afterDl_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey) (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (qep Lq T q j : ℕ)
 (hLq1 : Fits w (Lq + 1)) (hqep : Fits w (qep + 1))
 (hTMfjFit : Fits w (T + maxForwardJumps)) (hTSk : T + maxForwardJumps ≤ skCap q)
 (hnc3 : Fits w (natCap (j + 1) + 3))
 {Γ : List (Ty (sSig))} :
    let IDF := fig8SmIfaceDF ℓ Pt
    let tupT := Ty.prod (dfStepT ℓ Pt) (.prod .bool (.prod (B 32) (.prod (.opt .nat) (.prod PK (.prod (B 32)
        (.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (.opt (kDecOutT ℓ Pt))))))))
    let st0 {Δ} (x : Expr (aSessOps) Δ tupT) := Expr.fst x
    let q0 {Δ} (x : Expr (aSessOps) Δ tupT) := Expr.fst (.snd x)
    let w0 {Δ} (x : Expr (aSessOps) Δ tupT) := Expr.fst (.snd (.snd x))
    let ci0 {Δ} (x : Expr (aSessOps) Δ tupT) := Expr.fst (.snd (.snd (.snd x)))
    let pk0 {Δ} (x : Expr (aSessOps) Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd x))))
    let pq0 {Δ} (x : Expr (aSessOps) Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd x)))))
    let c0 {Δ} (x : Expr (aSessOps) Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd x))))))
    SOKw A (WD16 (by omega) qc)
      (fun ρd : Env (IDF.cod .dl :: kDecOutT ℓ Pt :: tupT :: Γ) =>
        (SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (envHd (envTl (envTl ρd))).1 ∧
         RawSnapsWF (envHd (envTl (envTl ρd))).1.1.2.2.2 ∧
         (envHd (envTl (envTl ρd))).2.2.1.length ≤ L_honest ℓ ∧
         SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd (envTl (envTl ρd))).2.2.2.2.2.1 ∧
         SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j))
           (envHd (envTl (envTl ρd))).2.2.2.2.2.2.1) ∧
        ((envHd (envTl ρd)).1 ≤ natCap (j + 1) ∧ (envHd (envTl ρd)).2.1 ≤ natCap (j + 1)))
      (liftSessReC C K Dh encPt encT decT lam IDF (by
          omega) (.caseOpt .v0
          (.ret (fwdRejOutE C K Dh encPt encT decT lam (st0 .v2)))
          (.caseSum .v0 (.ret (fwdRejOutE C K Dh encPt encT decT lam (st0 .v4))) (.bind
              (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq
                (scBase (.fst (st0 .v4))) (ci0 .v4) (pk0 .v4) (q0 .v4) (w0 .v4) (.bool true)
                (.fst .v3) (.fst (.snd .v3)) (.snd (.snd (.snd .v3))) (pq0 .v4))
              (.ret (.pair (.fst .v0) (.pair (fwdScAcceptUpdateE C K idA idB Dh encPt encT decT lam T
                      (.fst (st0 .v5)) (.snd .v0) (q0 .v5) (c0 .v5))
                    (.snd (st0 .v5)))))))))
      (fun _ out => dfRecvPost q j out)
      (Lq * (150 * ℓ + 2 ^ 27) + 40000 * ℓ + 2 ^ 38) := by
  intro IDF tupT st0 q0 w0 ci0 pk0 pq0 c0
  have hw0 : 0 < w := by omega
  have hnc1 : Fits w (natCap (j + 1) + 1) := fits_mono (by omega) hnc3
  have hHon400 := fits_hon400 hw64 hℓ
  have hHon100 := fits_w100 hHon400
  let chalRrT := smRrT (ℓ := ℓ) (Pt := Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))
  let Pd : Env (IDF.cod .dl :: kDecOutT ℓ Pt :: tupT :: Γ) → Prop := fun ρd =>
    (SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (envHd (envTl (envTl ρd))).1 ∧
     RawSnapsWF (envHd (envTl (envTl ρd))).1.1.2.2.2 ∧ (envHd (envTl (envTl ρd))).2.2.1.length ≤ L_honest ℓ ∧
     SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd (envTl (envTl ρd))).2.2.2.2.2.1 ∧
     SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) (envHd (envTl (envTl ρd))).2.2.2.2.2.2.1) ∧
    ((envHd (envTl ρd)).1 ≤ natCap (j + 1) ∧ (envHd (envTl ρd)).2.1 ≤ natCap (j + 1))
  let Btot := Lq * (150 * ℓ + 2 ^ 27) + 40000 * ℓ + 2 ^ 38
  let Psum : Env (chalRrT :: IDF.cod .dl :: kDecOutT ℓ Pt :: tupT :: Γ) → Prop := fun ρs => Pd (envTl ρs) ∧ True
  let accT := Ty.prod .nat (.prod .nat (.opt (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))))
  let Pinr : Env (accT :: chalRrT :: IDF.cod .dl :: kDecOutT ℓ Pt :: tupT :: Γ) → Prop := fun ρr => Psum (envTl ρr) ∧ True
  let accOutT := Ty.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt)
  let Ppost : Env (accOutT :: accT :: chalRrT :: IDF.cod .dl :: kDecOutT ℓ Pt :: tupT :: Γ) → Prop := fun ρp =>
    Pinr (envTl ρp) ∧ SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) (envHd ρp).1 ∧
      SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) (envHd ρp).2
  have hinrSum : SOKw A (WD16 hw0 qc) Pinr (lDFC hw0 (.bind
          (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq (scBase (.fst (st0 .v4))) (ci0 .v4) (pk0 .v4) (q0 .v4) (w0 .v4) (.bool true)
            (.fst .v3) (.fst (.snd .v3)) (.snd (.snd (.snd .v3))) (pq0 .v4))
          (.ret (.pair (.fst .v0) (.pair (fwdScAcceptUpdateE C K idA idB Dh encPt encT decT lam T (.fst (st0 .v5)) (.snd .v0) (q0 .v5) (c0 .v5)) (.snd (st0 .v5)))))))
      (fun _ out => dfRecvPost q j out) Btot := by
    rw [liftSessReC_bind]
    have honAcc := fwdOnAcceptC_sessOK (A := A) (qc := qc) hw64 hw192 hℓ qep Lq q j (L_honest ℓ) hLq1 hqep hnc3 hHon100 (P := Pinr) (Bm := 0)
      (ng (scBase (.fst (st0 .v4))) rfl fun ρr hpr _ => by rcases ρr with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩⟩⟩⟩); exact hpr.1.1.1.1.1.1)
      (ngT (ci0 .v4) rfl) (ngT (pk0 .v4) rfl) (ngT (q0 .v4) rfl)
      (ng (w0 .v4) rfl fun ρr hpr _ => by rcases ρr with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩⟩⟩⟩); exact hpr.1.1.1.2.2.1)
      (ngT (.bool true) rfl)
      (ng (.fst .v3) rfl fun ρr hpr _ => by rcases ρr with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩); exact hpr.1.1.2.1)
      (ng (.fst (.snd .v3)) rfl fun ρr hpr _ => by rcases ρr with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩⟩⟩); exact hpr.1.1.2.2)
      (ng (.snd (.snd (.snd .v3))) rfl fun ρr _ _ => by rcases ρr with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨r, _⟩⟩⟩⟩); exact sat_plain r.2.2.2)
      (ng (pq0 .v4) rfl fun ρr hpr _ => by rcases ρr with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _, _, _, _⟩, _⟩⟩⟩⟩⟩); exact hpr.1.1.1.2.2.2.1)
    have hretPost := (liftSessReE_pair_sessOK
      (ng (hw0 := hw0) (A := A) (qc := qc) (P := Ppost) (Q := fun _ rr? => SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) rr?)
        (.fst .v0) rfl fun ρp hpp _ => by rcases ρp with (_ | ⟨⟨_, _⟩, _⟩); exact hpp.2.1)
      (liftSessReE_pair_sessOK
        (fwdScAcceptUpdateE_amb_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite T q j (L_honest ℓ) hTMfjFit hnc1 hTSk hHon400 (P := Ppost)
          (sCE := .fst (st0 .v5)) (base'E := .snd .v0) (qBE := q0 .v5) (cE := c0 .v5)
          (ng _ rfl fun ρp hpp _ => by rcases ρp with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩⟩⟩⟩⟩); exact ⟨hpp.1.1.1.1.1.1, hpp.1.1.1.1.2.1⟩)
          (ng _ rfl fun ρp hpp _ => by rcases ρp with (_ | ⟨⟨_, _⟩, _⟩); exact hpp.2.2) (ngT _ rfl)
          (ng _ rfl fun ρp hpp _ => by rcases ρp with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _, _, _, _, _⟩, _⟩⟩⟩⟩⟩⟩); exact len_le_of_sat_bytes32 hpp.1.1.1.1.2.2.2.2.2.2.1.1))
        (ng (hw0 := hw0) (A := A) (qc := qc) (P := Ppost) (Q := fun _ ex => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1))) ex)
          (.snd (st0 .v5)) rfl fun ρp hpp _ => by rcases ρp with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩⟩⟩⟩⟩); exact sat_ex_mono (Nat.le_succ j) hpp.1.1.1.1.1.2))).conseq
      (Q' := fun _ out => dfRecvPost q j out) (fun _ h => h) (fun _ _ _ ⟨hrrSat, ⟨hsCSat, hwf⟩, hexSat⟩ => ⟨hrrSat, ⟨hsCSat, hexSat⟩, hwf⟩) le_rfl
    exact (SessOK.bind honAcc hretPost) <~ (by dsimp only [Btot, L_honest]; have : 2271 * 6 + 13000 ≤ (40000 : ℕ) := (by norm_num); have : 2 ^ 20 + 2271 * 2 ^ 22 + 2 ^ 37 ≤ (2 : ℕ) ^ 38 := (by norm_num); linarith)
  exact (liftSessReC_caseOpt_sessOK (Qa := fun _ (_ : chalRrT.denote) => True) (Q := fun _ out => dfRecvPost q j out)
    (ng (hw0 := hw0) (A := A) (qc := qc) (P := Pd) .v0 rfl fun _ _ _ _ _ => trivial)
    ((ng (hw0 := hw0) (A := A) (qc := qc) (P := Pd) (fwdRejOutE C K Dh encPt encT decT lam (st0 .v2)) rfl fun ρd hpd _ => by
        rcases ρd with (_ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩); exact ⟨trivial, sat_dfStepShp_succ_of_dfStepShpAmb hpd.1.1, hpd.1.2.1⟩) <~ (Nat.zero_le Btot))
    ((liftSessReC_caseSum_qFree_sessOK (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Q := fun (_ : Env (chalRrT :: IDF.cod .dl :: kDecOutT ℓ Pt :: tupT :: Γ)) out => dfRecvPost q j out)
      rfl (ng (hw0 := hw0) (A := A) (qc := qc) (P := Psum) .v0 rfl fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
      ((ng (hw0 := hw0) (A := A) (qc := qc) (P := fun ρl : Env (.unit :: chalRrT :: IDF.cod .dl :: kDecOutT ℓ Pt :: tupT :: Γ) => Psum (envTl ρl) ∧ True)
        (fwdRejOutE C K Dh encPt encT decT lam (st0 .v4)) rfl fun ρl hpl _ => by
          rcases ρl with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩); exact ⟨trivial, sat_dfStepShp_succ_of_dfStepShpAmb hpl.1.1.1.1, hpl.1.1.1.2.1⟩) <~ (Nat.zero_le Btot))
      hinrSum) <~ (Nat.zero_add _).le)) <~ (Nat.zero_add _).le

/-- `SessOK` for `fwdResyncC C K idA idB Dh encPt encT decT lam qep Lq T stE qBE wE ci?E pkE pq'E cE rE`
(`0 * n` dynamic work!). -/
theorem fwdResyncC_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (qep Lq T q j : ℕ)
 (hLq1 : Fits w (Lq + 1)) (hqep : Fits w (qep + 1))
 (hTMfjFit : Fits w (T + maxForwardJumps)) (hTSk : T + maxForwardJumps ≤ skCap q)
 (hnc3 : Fits w (natCap (j + 1) + 3))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {stE : Expr (aSessOps) Γ (dfStepT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 {wE : Expr (aSessOps) Γ (B 32)}
 {ci?E : Expr (aSessOps) Γ (.opt .nat)}
 {pkE : Expr (aSessOps) Γ PK}
 {pq'E : Expr (aSessOps) Γ (B 32)}
 {cE : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {rE : Expr (aSessOps) Γ (.opt (kDecOutT ℓ Pt))}
 (hst : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) stE)
 (fun _ st =>
 SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) st ∧
 RawSnapsWF st.1.2.2.2) 0)
 (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) 0)
 (hw : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) wE) (fun _ w0 => w0.length ≤ L_honest ℓ) 0)
 (hci : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) ci?E) (fun _ _ => True) 0)
 (hpk : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pkE) (fun _ _ => True) 0)
 (hpq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pq'E)
 (fun _ pq => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq) 0)
 (hc : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) cE)
 (fun _ c => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c) 0)
 (hr : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) rE)
 (fun _ r? => ∀ r, r? = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1)) 0) :
    SOKw A (WD16 (by omega) qc) P
      (lDFC (by omega) (fwdResyncC C K idA idB Dh encPt encT decT lam qep Lq T stE qBE wE ci?E pkE pq'E cE rE))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (dfStepT ℓ Pt) (dfStepShp ℓ q (j + 1)) out.2 ∧
        RawSnapsWF out.2.1.2.2.2)
      (Lq * (150 * ℓ + 2 ^ 27) + 50000 * ℓ + dfTightChalWeight w capTag .dl + 2 ^ 38 + 2 ^ 33) := by
  have hw0 : 0 < w := by omega
  let IDF := fig8SmIfaceDF ℓ Pt
  have hncjFit : Fits w (natCap j) := fits_mono ((natCap_mono (Nat.le_add_right j 1)).trans (Nat.le_add_right _ 3)) hnc3
  dsimp only [fwdResyncC]; rw [liftSessReC_bind]
  let tupT := Ty.prod (dfStepT ℓ Pt) (.prod .bool (.prod (B 32) (.prod (.opt .nat) (.prod PK (.prod (B 32) (.prod (fig8CtT (ℓ := ℓ) (Pt := Pt)) (.opt (kDecOutT ℓ Pt))))))))
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₁).1 ∧ RawSnapsWF (envHd ρ₁).1.1.2.2.2) ∧
      True ∧ (envHd ρ₁).2.2.1.length ≤ L_honest ℓ ∧ True ∧ True ∧
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₁).2.2.2.2.2.1 ∧
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) (envHd ρ₁).2.2.2.2.2.2.1 ∧
      (∀ r, (envHd ρ₁).2.2.2.2.2.2.2 = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
  let Bres := Lq * (150 * ℓ + 2 ^ 27) + 50000 * ℓ + dfTightChalWeight w capTag .dl + 2 ^ 38 + 2 ^ 33
  let Pr : Env (kDecOutT ℓ Pt :: tupT :: Γ) → Prop := fun ρ₂ => P1 (envTl ρ₂) ∧ ((envHd ρ₂).1 ≤ natCap (j + 1) ∧ (envHd ρ₂).2.1 ≤ natCap (j + 1))
  have hsomeR : SOKw A (WD16 hw0 qc) Pr (lDFC hw0 (.bind
          (Comp.query (I := IDF) SMTagDF.dl (.pair (.fst (.snd .v1)) (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))))
          (.caseOpt .v0 (.ret (fwdRejOutE C K Dh encPt encT decT lam (.fst .v2))) (.caseSum .v0 (.ret (fwdRejOutE C K Dh encPt encT decT lam (.fst .v4)))
              (.bind (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq (scBase (.fst (.fst .v4))) (.fst (.snd (.snd (.snd .v4))))
                  (.fst (.snd (.snd (.snd (.snd .v4))))) (.fst (.snd .v4)) (.fst (.snd (.snd .v4))) (.bool true)
                  (.fst .v3) (.fst (.snd .v3)) (.snd (.snd (.snd .v3))) (.fst (.snd (.snd (.snd (.snd (.snd .v4)))))))
                (.ret (.pair (.fst .v0) (.pair (fwdScAcceptUpdateE C K idA idB Dh encPt encT decT lam T
                        (.fst (.fst .v5)) (.snd .v0) (.fst (.snd .v5)) (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v5))))))))
                      (.snd (.fst .v5))))))))))
      (fun _ out => dfRecvPost q j out) Bres := by
    rw [liftSessReC_bind]
    have hdomLe := chalDom_dl_ij_df_weight_le (ℓ := ℓ) (Pt := Pt) (W_cap := L_honest ℓ) hw64 hw192 hncjFit
    exact (SessOK.bind ((liftSessReC_chalQuery_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .dl ((), wireFig8CtShp (L_honest ℓ) (natCap j)) rfl
        (ngRet (hw0 := hw0) (A := A) (qc := qc) (P := Pr) (.pair (.fst (.snd .v1)) (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))) rfl fun ρ₂ hp₂ _ => by
          rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨_, _, _, _, _, _, _, _⟩, _⟩⟩); exact ⟨trivial, hp₂.1.2.2.2.2.2.2.2.1⟩)) <~T le_rfl)
      ((fwdResync_afterDl_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite qep Lq T q j hLq1 hqep hTMfjFit hTSk hnc3 (Γ := Γ)).conseq
        (fun ρd ⟨hpr, _⟩ => by rcases ρd with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact ⟨⟨hpr.1.2.1.1, hpr.1.2.1.2, hpr.1.2.2.2.1, hpr.1.2.2.2.2.2.2.1, hpr.1.2.2.2.2.2.2.2.1⟩, hpr.2⟩)
        (fun _ _ _ h => h) le_rfl)) <~
      (by dsimp only [Bres, L_honest] at hdomLe ⊢; have : 873 * 6 + 40000 ≤ (50000 : ℕ) := (by norm_num); have : 873 * 2 ^ 22 + 200000 ≤ (2 : ℕ) ^ 33 := (by norm_num); linarith)
  exact (SessOK.bind (liftSessReE_pair_sessOK hst (liftSessReE_pair_sessOK hqB (liftSessReE_pair_sessOK hw (liftSessReE_pair_sessOK hci
        (liftSessReE_pair_sessOK hpk (liftSessReE_pair_sessOK hpq (liftSessReE_pair_sessOK hc hr)))))))
    (liftSessReC_caseOpt_sessOK (Qa := fun _ (r : (kDecOutT ℓ Pt).denote) => r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1)) (Q := fun _ out => dfRecvPost q j out)
      (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.2.2.2.2.2.2)
      ((ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (fwdRejOutE C K Dh encPt encT decT lam (.fst .v0)) rfl fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨_, _⟩); exact ⟨trivial, sat_dfStepShp_succ_of_dfStepShpAmb hp₁.2.1.1, hp₁.2.1.2⟩) <~ (Nat.zero_le Bres))
      hsomeR)) <~ (by dsimp only [Bres]; omega)

/-- Post-`.dl`/`.ij`-query continuation of `fwdAnswerC`. -/
private theorem fwdAnswer_afterChal_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey) (capTag : SMTagDF → ℕ)
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (qep Lq T q j W_cap : ℕ)
 (hLq1 : Fits w (Lq + 1)) (hqep : Fits w (qep + 1))
 (hTMfjFit : Fits w (T + maxForwardJumps)) (hTSk : T + maxForwardJumps ≤ skCap q)
 (hnc3 : Fits w (natCap (j + 1) + 3)) (hWio : Fits w (400 * W_cap + 2 ^ 31))
 {Γ : List (Ty (sSig))} :
    let IDF := fig8SmIfaceDF ℓ Pt
    let tupT := Ty.prod (dfStepT ℓ Pt) (.prod .bool (.prod (B 32)
      (.prod .bool (.prod (.opt .nat) (.prod PK (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))))))))
    let st0 {Δ} (x : Expr (aSessOps) Δ tupT) := Expr.fst x
    let q0 {Δ} (x : Expr (aSessOps) Δ tupT) := Expr.fst (.snd x)
    let w0 {Δ} (x : Expr (aSessOps) Δ tupT) := Expr.fst (.snd (.snd x))
    let isDel0 {Δ} (x : Expr (aSessOps) Δ tupT) := Expr.fst (.snd (.snd (.snd x)))
    let ci0 {Δ} (x : Expr (aSessOps) Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd x))))
    let pk0 {Δ} (x : Expr (aSessOps) Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd x)))))
    let pq0 {Δ} (x : Expr (aSessOps) Δ tupT) := Expr.fst (.snd (.snd (.snd (.snd (.snd (.snd x))))))
    let c'0 {Δ} (x : Expr (aSessOps) Δ tupT) := Expr.snd (.snd (.snd (.snd (.snd (.snd (.snd x))))))
    let chalRrT := smRrT (ℓ := ℓ) (Pt := Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))
    SOKw A (WD16 (by omega) qc)
      (fun ρc : Env (.opt chalRrT :: tupT :: Γ) =>
        (SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (envHd (envTl ρc)).1 ∧
         RawSnapsWF (envHd (envTl ρc)).1.1.2.2.2 ∧ (envHd (envTl ρc)).2.2.1.length ≤ W_cap ∧
         SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd (envTl ρc)).2.2.2.2.2.2.1 ∧
         (envHd (envTl ρc)).2.2.2.2.2.2.2.2.2.1.1.length ≤ W_cap) ∧
        (∀ rr, envHd ρc = some (.inr rr) → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1)))
      (liftSessReC C K Dh encPt encT decT lam IDF (by
          omega) (.caseOpt .v0
          (.ret (fwdRejOutE C K Dh encPt encT decT lam (st0 .v1)))
          (.caseSum .v0 (.ret (fwdRejOutE C K Dh encPt encT decT lam (st0 .v3))) (.bind
              (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq (scBase (.fst (st0 .v3))) (ci0 .v3) (pk0 .v3) (q0 .v3) (w0 .v3) (isDel0 .v3)
                (.fst .v0) (.fst (.snd .v0)) (.caseOpt (.snd (.snd .v0)) (.snd (.fst (defaultMcAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))) (.snd .v0)) (pq0 .v3))
              (.ret (.pair (.fst .v0) (.pair (fwdScAcceptUpdateE C K idA idB Dh encPt encT decT lam T (.fst (st0 .v4)) (.snd .v0) (q0 .v4) (c'0 .v4)) (.snd (st0 .v4)))))))))
      (fun _ out => dfRecvPost q j out)
      (Lq * (150 * ℓ + 2 ^ 27) + 2271 * W_cap + 14000 * ℓ + 2 ^ 37 + 2 ^ 21) := by
  intro IDF tupT st0 q0 w0 isDel0 ci0 pk0 pq0 c'0 chalRrT
  have hw0 : 0 < w := by omega
  have hnc1 : Fits w (natCap (j + 1) + 1) := fits_mono (by omega) hnc3
  have hW100 := fits_w100 hWio
  let Pc : Env (.opt chalRrT :: tupT :: Γ) → Prop := fun ρc =>
    (SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (envHd (envTl ρc)).1 ∧
     RawSnapsWF (envHd (envTl ρc)).1.1.2.2.2 ∧ (envHd (envTl ρc)).2.2.1.length ≤ W_cap ∧
     SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd (envTl ρc)).2.2.2.2.2.2.1 ∧
     (envHd (envTl ρc)).2.2.2.2.2.2.2.2.2.1.1.length ≤ W_cap) ∧
    (∀ rr, envHd ρc = some (.inr rr) → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1))
  let Btot := Lq * (150 * ℓ + 2 ^ 27) + 2271 * W_cap + 14000 * ℓ + 2 ^ 37 + 2 ^ 21
  let Psum : Env (chalRrT :: .opt chalRrT :: tupT :: Γ) → Prop := fun ρs =>
    Pc (envTl ρs) ∧ (∀ rr, envHd ρs = .inr rr → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1))
  let accT := Ty.prod .nat (.prod .nat (.opt (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))))
  let Pinr : Env (accT :: chalRrT :: .opt chalRrT :: tupT :: Γ) → Prop := fun ρr =>
    Psum (envTl ρr) ∧ ((envHd ρr).1 ≤ natCap (j + 1) ∧ (envHd ρr).2.1 ≤ natCap (j + 1))
  let accOutT := Ty.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt)
  let Ppost : Env (accOutT :: accT :: chalRrT :: .opt chalRrT :: tupT :: Γ) → Prop := fun ρp =>
    Pinr (envTl ρp) ∧ SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) (envHd ρp).1 ∧
      SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) (envHd ρp).2
  have hinrSum : SOKw A (WD16 hw0 qc) Pinr (lDFC hw0 (.bind
          (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq (scBase (.fst (st0 .v3))) (ci0 .v3) (pk0 .v3) (q0 .v3) (w0 .v3) (isDel0 .v3)
            (.fst .v0) (.fst (.snd .v0)) (.caseOpt (.snd (.snd .v0)) (.snd (.fst (defaultMcAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)))) (.snd .v0)) (pq0 .v3))
          (.ret (.pair (.fst .v0) (.pair (fwdScAcceptUpdateE C K idA idB Dh encPt encT decT lam T (.fst (st0 .v4)) (.snd .v0) (q0 .v4) (c'0 .v4)) (.snd (st0 .v4)))))))
      (fun _ out => dfRecvPost q j out) Btot := by
    rw [liftSessReC_bind]
    have hmAns := (liftSessReE_caseOpt_sessOK (Qa := fun (_ : Env _) (_ : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote) => True)
      (Q := fun (_ : Env _) m => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m)
      (ng (hw0 := hw0) (A := A) (qc := qc) (P := Pinr) (.snd (.snd .v0)) rfl fun _ _ _ _ _ => trivial) (defaultMcPlain_df_sessOK hw64 hw192 hℓ)
      ((ng (hw0 := hw0) (A := A) (qc := qc) (.snd .v0) rfl fun ρm _ _ => by rcases ρm with (_ | ⟨pm, _⟩); exact sat_plain pm.2) <~ (Nat.zero_le _))) <~ (Nat.zero_add _).le
    have honAcc := fwdOnAcceptC_sessOK (A := A) (qc := qc) hw64 hw192 hℓ qep Lq q j W_cap hLq1 hqep hnc3 hW100 (P := Pinr) (Bm := 100 * ℓ + 100000)
      (ng (scBase (.fst (st0 .v3))) rfl fun ρr hpr _ => by rcases ρr with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩⟩⟩); exact hpr.1.1.1.1.1.1)
      (ngT (ci0 .v3) rfl) (ngT (pk0 .v3) rfl) (ngT (q0 .v3) rfl)
      (ng (w0 .v3) rfl fun ρr hpr _ => by rcases ρr with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩⟩⟩); exact hpr.1.1.1.2.2.1)
      (ngT (isDel0 .v3) rfl)
      (ng (.fst .v0) rfl fun ρr hpr _ => by rcases ρr with (_ | ⟨⟨_, _⟩, _⟩); exact hpr.2.1)
      (ng (.fst (.snd .v0)) rfl fun ρr hpr _ => by rcases ρr with (_ | ⟨⟨_, _, _⟩, _⟩); exact hpr.2.2)
      hmAns
      (ng (pq0 .v3) rfl fun ρr hpr _ => by rcases ρr with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _, _, _, _, _⟩, _⟩⟩⟩⟩); exact hpr.1.1.1.2.2.2.1)
    have hretPost := (liftSessReE_pair_sessOK
      (ng (hw0 := hw0) (A := A) (qc := qc) (P := Ppost) (Q := fun _ rr? => SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) rr?)
        (.fst .v0) rfl fun ρp hpp _ => by rcases ρp with (_ | ⟨⟨_, _⟩, _⟩); exact hpp.2.1)
      (liftSessReE_pair_sessOK
        (fwdScAcceptUpdateE_amb_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite T q j W_cap hTMfjFit hnc1 hTSk hWio (P := Ppost)
          (sCE := .fst (st0 .v4)) (base'E := .snd .v0) (qBE := q0 .v4) (cE := c'0 .v4)
          (ng _ rfl fun ρp hpp _ => by rcases ρp with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩⟩⟩⟩); exact ⟨hpp.1.1.1.1.1.1, hpp.1.1.1.1.2.1⟩)
          (ng _ rfl fun ρp hpp _ => by rcases ρp with (_ | ⟨⟨_, _⟩, _⟩); exact hpp.2.2) (ngT _ rfl)
          (ng _ rfl fun ρp hpp _ => by rcases ρp with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _, _, _, _, _⟩, _⟩⟩⟩⟩⟩); exact hpp.1.1.1.1.2.2.2.2))
        (ng (hw0 := hw0) (A := A) (qc := qc) (P := Ppost) (Q := fun _ ex => SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1))) ex)
          (.snd (st0 .v4)) rfl fun ρp hpp _ => by rcases ρp with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩⟩⟩⟩); exact sat_ex_mono (Nat.le_succ j) hpp.1.1.1.1.1.2))).conseq
      (Q' := fun _ out => dfRecvPost q j out) (fun _ h => h) (fun _ _ _ ⟨hrrSat, ⟨hsCSat, hwf⟩, hexSat⟩ => ⟨hrrSat, ⟨hsCSat, hexSat⟩, hwf⟩) le_rfl
    exact (SessOK.bind honAcc hretPost) <~ (by dsimp only [Btot]; have : 100000 + (2 : ℕ) ^ 20 ≤ 2 ^ 21 := (by norm_num); linarith)
  exact (liftSessReC_caseOpt_sessOK
    (Qa := fun _ (s : chalRrT.denote) => ∀ rr, s = .inr rr → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1)) (Q := fun _ out => dfRecvPost q j out)
    (ng (hw0 := hw0) (A := A) (qc := qc) (P := Pc) .v0 rfl fun ρc hpc _ s hs rr hrr => by rcases ρc with (_ | ⟨_, _⟩); exact hpc.2 rr (hs.trans (congrArg some hrr)))
    ((ng (hw0 := hw0) (A := A) (qc := qc) (P := Pc) (fwdRejOutE C K Dh encPt encT decT lam (st0 .v1)) rfl fun ρc hpc _ => by
        rcases ρc with (_ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩); exact ⟨trivial, sat_dfStepShp_succ_of_dfStepShpAmb hpc.1.1, hpc.1.2.1⟩) <~ (Nat.zero_le Btot))
    ((liftSessReC_caseSum_qFree_sessOK (Qa := fun _ _ => True)
      (Qb := fun _ (rr : accT.denote) => rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1))
      (Q := fun (_ : Env (chalRrT :: .opt chalRrT :: tupT :: Γ)) out => dfRecvPost q j out) rfl
      (ng (hw0 := hw0) (A := A) (qc := qc) (P := Psum) .v0 rfl fun ρs hps _ => by rcases ρs with (_ | ⟨_, _⟩); exact ⟨fun _ _ => trivial, fun rr hrr => hps.2 rr hrr⟩)
      ((ng (hw0 := hw0) (A := A) (qc := qc) (P := fun ρl : Env (.unit :: chalRrT :: .opt chalRrT :: tupT :: Γ) => Psum (envTl ρl) ∧ True)
        (fwdRejOutE C K Dh encPt encT decT lam (st0 .v3)) rfl fun ρl hpl _ => by
          rcases ρl with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩); exact ⟨trivial, sat_dfStepShp_succ_of_dfStepShpAmb hpl.1.1.1.1, hpl.1.1.1.2.1⟩) <~ (Nat.zero_le Btot))
      hinrSum) <~ (Nat.zero_add _).le)) <~ (Nat.zero_add _).le

/-- `SessOK` for `fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T
stE qBE wE isDelE ci?E pkE pq'E c'E`. -/
theorem fwdAnswerC_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (qep Lq T q j W_cap : ℕ)
 (hLq1 : Fits w (Lq + 1)) (hqep : Fits w (qep + 1))
 (hTMfjFit : Fits w (T + maxForwardJumps)) (hTSk : T + maxForwardJumps ≤ skCap q)
 (hnc3 : Fits w (natCap (j + 1) + 3)) (hWio : Fits w (400 * W_cap + 2 ^ 31))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {stE : Expr (aSessOps) Γ (dfStepT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 {wE : Expr (aSessOps) Γ (B 32)}
 {isDelE : Expr (aSessOps) Γ .bool}
 {ci?E : Expr (aSessOps) Γ (.opt .nat)}
 {pkE : Expr (aSessOps) Γ PK}
 {pq'E : Expr (aSessOps) Γ (B 32)}
 {c'E : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 (hst : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) stE)
 (fun _ st =>
 SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) st ∧
 RawSnapsWF st.1.2.2.2) 0)
 (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) 0)
 (hw : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) wE) (fun _ w0 => w0.length ≤ W_cap) 0)
 (hd : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) isDelE) (fun _ _ => True) 0)
 (hci : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) ci?E) (fun _ _ => True) 0)
 (hpk : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pkE) (fun _ _ => True) 0)
 (hpq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pq'E)
 (fun _ pq => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq) 0)
 (hc' : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) c'E) (fun _ c' => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt))
 (wireFig8CtShp W_cap (natCap (j + 1))) c') 0) :
    SOKw A (WD16 (by omega) qc) P
      (lDFC (by
          omega) (fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T
          stE qBE wE isDelE ci?E pkE pq'E c'E))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (dfStepT ℓ Pt) (dfStepShp ℓ q (j + 1)) out.2 ∧
        RawSnapsWF out.2.1.2.2.2)
      (Lq * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 14000 * ℓ +
        max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij) + 2 ^ 38) := by
  have hw0 : 0 < w := by omega
  let IDF := fig8SmIfaceDF ℓ Pt
  have hLq : Fits w Lq := fits_mono (Nat.le_succ Lq) hLq1
  have hncFit : Fits w (natCap (j + 1)) := fits_mono (by omega) hnc3
  dsimp only [fwdAnswerC]; rw [liftSessReC_bind, liftSessReC_bind]
  let tupT := Ty.prod (dfStepT ℓ Pt) (.prod .bool (.prod (B 32) (.prod .bool (.prod (.opt .nat) (.prod PK (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))))))))
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₁).1 ∧ RawSnapsWF (envHd ρ₁).1.1.2.2.2) ∧
      True ∧ (envHd ρ₁).2.2.1.length ≤ W_cap ∧ True ∧ True ∧ True ∧
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₁).2.2.2.2.2.2.1 ∧
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) (envHd ρ₁).2.2.2.2.2.2.2
  have hdomLe := chalDom_dl_ij_df_weight_le (ℓ := ℓ) (Pt := Pt) (W_cap := W_cap) hw64 hw192 hncFit
  let chalB := 873 * W_cap + 200000 + max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)
  have hqDl : SOKw A (WD16 hw0 qc) P1 (lDFC hw0 (Comp.query (I := IDF) .dl (.pair (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))))
      (fun _ y => ∀ rr, y = some (.inr rr) → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1)) chalB :=
    (liftSessReC_chalQuery_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .dl ((), wireFig8CtShp W_cap (natCap (j + 1))) rfl
      (ngRet (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.pair (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))) rfl fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨⟨_, _, _, _, _, _, _, _⟩, _⟩); exact ⟨trivial, hp₁.2.2.2.2.2.2.2.2⟩)).conseq
      (fun _ h => h) (fun _ y _ hy => rr_bounds_of_dfAnsShp_dl_ij (j := j) capTag .dl (Or.inl rfl) y hy)
      (by dsimp only [chalB]; have := le_max_left (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij); linarith)
  have hqIj : SOKw A (WD16 hw0 qc) P1 (lDFC hw0 (Comp.query (I := IDF) .ij (.pair (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))))))
      (fun _ y => ∀ rr, y = some (.inr rr) → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1)) chalB := by
    have hdomEq : tyDomBits (IDF.dom .ij) ((), wireFig8CtShp W_cap (natCap (j + 1))) = tyDomBits (IDF.dom .dl) ((), wireFig8CtShp W_cap (natCap (j + 1))) := rfl
    exact (liftSessReC_chalQuery_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .ij ((), wireFig8CtShp W_cap (natCap (j + 1))) rfl
      (ngRet (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.pair (.fst (.snd .v0)) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))) rfl fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨⟨_, _, _, _, _, _, _, _⟩, _⟩); exact ⟨trivial, hp₁.2.2.2.2.2.2.2.2⟩)).conseq
      (fun _ h => h) (fun _ y _ hy => rr_bounds_of_dfAnsShp_dl_ij (j := j) capTag .ij (Or.inr rfl) y hy)
      (by dsimp only [chalB]; rw [hdomEq]; have := le_max_right (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij); linarith)
  have hiteQ := liftSessReC_ite_sessOK
    (fwdInTE_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite Lq q j W_cap hLq hWio (P := P1)
      (ng (scBase (.fst (.fst .v0))) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.1.1.1.1) (ngT (.fst (.snd .v0)) rfl)
      (ng (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact len_le_of_sat_bytes32 hp₁.2.2.2.2.2.2.2.2.2.2.1.1))
    hqDl hqIj
  have hafter := (fwdAnswer_afterChal_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite qep Lq T q j W_cap hLq1 hqep hTMfjFit hTSk hnc3 hWio (Γ := Γ)).conseq
    (P' := fun ρc : Env (IDF.cod .dl :: tupT :: Γ) => P1 (envTl ρc) ∧ (∀ rr, envHd ρc = some (.inr rr) → rr.1 ≤ natCap (j + 1) ∧ rr.2.1 ≤ natCap (j + 1)))
    (fun ρc hpc => by rcases ρc with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact ⟨⟨hpc.1.2.1.1, hpc.1.2.1.2, hpc.1.2.2.2.1, hpc.1.2.2.2.2.2.2.2.1, len_le_of_sat_bytes32 hpc.1.2.2.2.2.2.2.2.2.2.2.1.1⟩, hpc.2⟩)
    (fun _ _ _ h => h) le_rfl
  exact (SessOK.bind (liftSessReE_pair_sessOK hst (liftSessReE_pair_sessOK hqB (liftSessReE_pair_sessOK hw (liftSessReE_pair_sessOK hd
        (liftSessReE_pair_sessOK hci (liftSessReE_pair_sessOK hpk (liftSessReE_pair_sessOK hpq hc'))))))) (SessOK.bind hiteQ hafter)) <~
    (by dsimp only [chalB]
        have hLqSum : Lq * (300 * ℓ + 2 ^ 29) + Lq * (150 * ℓ + 2 ^ 27) ≤ Lq * (450 * ℓ + 2 ^ 30) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left Lq (by have : (2 : ℕ) ^ 29 + 2 ^ 27 ≤ 2 ^ 30 := (by norm_num); linarith)
        have : 2 ^ 20 + 200000 + 2 ^ 37 + 2 ^ 21 ≤ (2 : ℕ) ^ 38 := (by norm_num); linarith)

/-- `SessOK` for `fwdEvictC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE pkE pq'E c'E`. -/
theorem fwdEvictC_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (qep q j W_cap Bkdec : ℕ)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
 (hqep : Fits w (qep + 1)) (hWio : Fits w (400 * W_cap + 2 ^ 31))
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {stE : Expr (aSessOps) Γ (dfStepT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 {wE : Expr (aSessOps) Γ (B 32)}
 {isDelE : Expr (aSessOps) Γ .bool}
 {pkE : Expr (aSessOps) Γ PK}
 {pq'E : Expr (aSessOps) Γ (B 32)}
 {c'E : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 (hst : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) stE)
 (fun _ st =>
 SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) st ∧
 RawSnapsWF st.1.2.2.2) 0)
 (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) 0)
 (hw : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) wE) (fun _ w0 => w0.length ≤ W_cap) 0)
 (hngD : noGrowE isDelE = true)
 (hpk : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pkE) (fun _ _ => True) 0)
 (hpq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pq'E)
 (fun _ pq => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq) 0)
 (hc' : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) c'E)
 (fun ρ c' =>
 SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c' ∧
 (isDelE.eval ρ = true → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c')) 0) :
    SOKw A (WD16 (by omega) qc) P
      (lDFC (by omega) (fwdEvictC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE pkE pq'E c'E))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (dfStepT ℓ Pt) (dfStepShp ℓ q (j + 1)) out.2 ∧
        RawSnapsWF out.2.1.2.2.2)
      (q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 120000 * ℓ +
        max (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij))
          (dfTightChalWeight w capTag .df) + Bkdec + 2 ^ 40) := by
  have hw0 : 0 < w := by omega
  let IDF := fig8SmIfaceDF ℓ Pt
  obtain ⟨hq1Fit, hnc3, hTMfjFit, hTSk, _⟩ := fits_q_bounds hw64 hq32 hj
  have hqFit : Fits w q := fits_mono (Nat.le_succ q) hq1Fit
  have hncFit : Fits w (natCap (j + 1)) := fits_mono (by omega) hnc3
  have hncj3 : Fits w (natCap j + 3) := fits_mono (Nat.add_le_add_right (natCap_mono (Nat.le_succ j)) 3) hnc3
  dsimp only [fwdEvictC]; rw [liftSessReC_bind]
  let tupT := dfFwdEvictInT ℓ Pt
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₁).1 ∧ RawSnapsWF (envHd ρ₁).1.1.2.2.2) ∧
      True ∧ (envHd ρ₁).2.2.1.length ≤ W_cap ∧ (envHd ρ₁).2.2.2.1 = isDelE.eval (envTl ρ₁) ∧ True ∧
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₁).2.2.2.2.2.1 ∧
      (SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) (envHd ρ₁).2.2.2.2.2.2 ∧
       (isDelE.eval (envTl ρ₁) = true → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) (envHd ρ₁).2.2.2.2.2.2))
  let chalMax := max (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)) (dfTightChalWeight w capTag .df)
  let Btot := q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 120000 * ℓ + chalMax + Bkdec + 2 ^ 40
  have hcond : SOKw A (WD16 hw0 qc) P1 (lDFE hw0 (.and (.fst (.snd (.snd (.snd .v0)))) (.not (mSafeInjE (ssMir (scBase (.fst (.fst .v0))))))))
      (fun ρ₁ v => v = true → (envHd ρ₁).2.2.2.1 = true) 0 :=
    (liftSessReE_and_sessOK (ng (Q := fun (ρ₁ : Env (tupT :: Γ)) b => b = (envHd ρ₁).2.2.2.1) (.fst (.snd (.snd (.snd .v0)))) rfl fun ρ₁ _ _ => by rcases ρ₁ with (_ | ⟨⟨_, _, _, _, _⟩, _⟩); rfl)
      (liftSessReE_not_sessOK (Q := fun _ _ => True) (mSafeInjE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := IDF)
        (A := A) (WD := WD16 hw0 qc) q j hncj3 (P := P1) (sE := ssMir (scBase (.fst (.fst .v0))))
        (ng _ rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩); exact hp₁.2.1.1.1.1.1)))).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, _, hvEq, hxEq, _⟩ hv => by rw [hvEq] at hv; exact hxEq.symm.trans ((Bool.and_eq_true _ _).mp hv).1) (by omega)
  let Pthen : Env (tupT :: Γ) → Prop := fun ρ₁ => P1 ρ₁ ∧ (true = true → (envHd ρ₁).2.2.2.1 = true)
  have hthen : SOKw A (WD16 hw0 qc) Pthen (lDFC hw0 (.bind (fwdProbeC C K Dh encPt encT decT lam q (.fst (.snd .v0))
          (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))) (.snd (.fst .v0))) (.ret (fwdRejOutE C K Dh encPt encT decT lam (.pair (.fst (.fst .v1)) .v0)))))
      (fun _ out => dfRecvPost q j out) Btot := by
    rw [liftSessReC_bind]
    exact (SessOK.bind
      (fwdProbeC_sessOK hw64 hw192 hPt hℓ capTag hcapTag A qc hSuite q q j hqFit hncFit (P := Pthen) (ngT (.fst (.snd .v0)) rfl)
        (ng (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))) rfl fun ρ₁ ⟨hp₁, hct⟩ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.2.2.2.2.2.2 (hp₁.2.2.2.2.1.symm.trans (hct rfl)))
        (ng (.snd (.fst .v0)) rfl fun ρ₁ ⟨hp₁, _⟩ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.1.1.2))
      (ng (hw0 := hw0) (A := A) (qc := qc) (P := fun ρ₂ : Env (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: tupT :: Γ) =>
          Pthen (envTl ρ₂) ∧ SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1))) (envHd ρ₂))
        (fwdRejOutE C K Dh encPt encT decT lam (.pair (.fst (.fst .v1)) .v0)) rfl fun ρ₂ hp₂ _ => by
          rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact ⟨trivial, ⟨sat_simFullShp_succ_of_simFullShpAmb hp₂.1.1.2.1.1.1, hp₂.2⟩, hp₂.1.1.2.1.2⟩)) <~
      (by dsimp only [Btot, chalMax, L_honest]
          have hqLe : q * (150 * ℓ + 2 ^ 28) ≤ q * (450 * ℓ + 2 ^ 30) := Nat.mul_le_mul_left q (by have : (2 : ℕ) ^ 28 ≤ 2 ^ 30 := (by norm_num); linarith)
          have := le_max_right (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)) (dfTightChalWeight w capTag .df)
          have : 1746 * 6 ≤ (120000 : ℕ) := (by norm_num); have : 1746 * 2 ^ 22 + 2 ^ 20 ≤ (2 : ℕ) ^ 40 := (by norm_num); linarith)
  let Pelse : Env (tupT :: Γ) → Prop := fun ρ₁ => P1 ρ₁ ∧ (false = true → (envHd ρ₁).2.2.2.1 = true)
  have helse := (fwdAnswerC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite qep q (50000 * q) q j W_cap hq1Fit hqep hTMfjFit hTSk hnc3 hWio (P := Pelse)
    (ng (.fst .v0) rfl fun ρ₁ ⟨hp₁, _⟩ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.1) (ngT (.fst (.snd .v0)) rfl)
    (ng (.fst (.snd (.snd .v0))) rfl fun ρ₁ ⟨hp₁, _⟩ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.2.1)
    (ngT (.fst (.snd (.snd (.snd .v0)))) rfl) (ngT .none rfl) (ngT (.fst (.snd (.snd (.snd (.snd .v0))))) rfl)
    (ng (.fst (.snd (.snd (.snd (.snd (.snd .v0)))))) rfl fun ρ₁ ⟨hp₁, _⟩ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.2.2.2.2.1)
    (ng (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))) rfl fun ρ₁ ⟨hp₁, _⟩ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.2.2.2.2.2.1)) <~
    (by dsimp only [Btot, chalMax]; have := le_max_left (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)) (dfTightChalWeight w capTag .df); have : (2 : ℕ) ^ 38 ≤ 2 ^ 40 := (by norm_num); linarith : _ ≤ Btot)
  exact (SessOK.bind (liftSessReE_pair_sessOK hst (liftSessReE_pair_sessOK hqB (liftSessReE_pair_sessOK hw
      (liftSessReE_pair_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (Q := fun ρ d => d = isDelE.eval ρ) isDelE hngD fun _ _ _ => rfl)
        (liftSessReE_pair_sessOK hpk (liftSessReE_pair_sessOK hpq hc'))))))
    (liftSessReC_ite_u_sessOK hcond hthen helse)) <~ (by dsimp only [Btot]; exact le_of_eq (by ring))

/-- `SessOK` for `fwdHookC C K idA idB Dh encPt encT decT lam qep q
stE qBE wE isDelE ci?E pkE pq'E honestCE c'E`. -/
theorem fwdHookC_sessOK [Inhabited Pt]
 (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
 (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
 (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
 (A : AnsPred (reSampI (dfBaseI) (dfReFn (by omega))))
 (qc : QueryCode (dfBaseI))
 (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
 (qep q j W_cap Bkdec : ℕ)
 (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
 (hqep : Fits w (qep + 1)) (hWio : Fits w (400 * W_cap + 2 ^ 31))
 (hkdec : KnownSeedDFSpec (hw0 := by omega) A qc idA idB q (25001 * q + 25000) (2 ^ 32) q j Bkdec)
 {Γ : List (Ty (sSig))} {P : Env Γ → Prop}
 {stE : Expr (aSessOps) Γ (dfStepT ℓ Pt)}
 {qBE : Expr (aSessOps) Γ .bool}
 {wE : Expr (aSessOps) Γ (B 32)}
 {isDelE : Expr (aSessOps) Γ .bool}
 {ci?E : Expr (aSessOps) Γ (.opt .nat)}
 {pkE : Expr (aSessOps) Γ PK}
 {pq'E : Expr (aSessOps) Γ (B 32)}
 {honestCE : Expr (aSessOps) Γ
 (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
 {c'E : Expr (aSessOps) Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
 {Bc' : ℕ}
 (hst : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) stE)
 (fun _ st =>
 SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) st ∧
 RawSnapsWF st.1.2.2.2) 0)
 (hqB : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qBE) (fun _ _ => True) 0)
 (hw : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) wE)
 (fun ρ w0 => w0.length ≤ W_cap ∧ (isDelE.eval ρ = true → w0.length ≤ L_honest ℓ)) 0)
 (hngD : noGrowE isDelE = true)
 (hci : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) ci?E) (fun _ _ => True) 0)
 (hpk : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pkE) (fun _ _ => True) 0)
 (hpq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pq'E)
 (fun _ pq => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq) 0)
 (hhon : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) honestCE) (fun _ hc? => ∀ c, hc? = some c →
 SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c) 0)
 (hc' : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) c'E)
 (fun ρ c' =>
 SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c' ∧
 (isDelE.eval ρ = true → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c')) Bc') :
    SOKw A (WD16 (by omega) qc) P
      (lDFC (by
          omega) (fwdHookC C K idA idB Dh encPt encT decT lam qep q
          stE qBE wE isDelE ci?E pkE pq'E honestCE c'E))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (dfStepT ℓ Pt) (dfStepShp ℓ q (j + 1)) out.2 ∧
        RawSnapsWF out.2.1.2.2.2)
      (Bc' + q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 120000 * ℓ +
        max (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij))
          (dfTightChalWeight w capTag .df) + Bkdec + 2 ^ 40) := by
  have hw0 : 0 < w := by omega
  let IDF := fig8SmIfaceDF ℓ Pt
  obtain ⟨hq1Fit, hnc3, hTMfjFit, hTSk, h232Le⟩ := fits_q_bounds hw64 hq32 hj
  have hqFit : Fits w q := fits_mono (Nat.le_succ q) hq1Fit
  have h232Fit : Fits w (2 ^ 32) := fits64 hw64 (by norm_num)
  have hnc1 : Fits w (natCap (j + 1) + 1) := fits_mono (by omega) hnc3
  have hncFit : Fits w (natCap (j + 1)) := fits_mono (by omega) hnc3
  have hncj3 : Fits w (natCap j + 3) := fits_mono (Nat.add_le_add_right (natCap_mono (Nat.le_succ j)) 3) hnc3
  have hW100 := fits_w100 hWio
  dsimp only [fwdHookC]; rw [liftSessReC_bind]
  let tupT := dfFwdInT ℓ Pt
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (SatE (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) (envHd ρ₁).1 ∧ RawSnapsWF (envHd ρ₁).1.1.2.2.2) ∧
      True ∧ ((envHd ρ₁).2.2.1.length ≤ W_cap ∧ (isDelE.eval (envTl ρ₁) = true → (envHd ρ₁).2.2.1.length ≤ L_honest ℓ)) ∧
      (envHd ρ₁).2.2.2.1 = isDelE.eval (envTl ρ₁) ∧ True ∧ True ∧
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₁).2.2.2.2.2.2.1 ∧
      (∀ c, (envHd ρ₁).2.2.2.2.2.2.2.1 = some c → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c) ∧
      (SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) (envHd ρ₁).2.2.2.2.2.2.2.2 ∧
       (isDelE.eval (envTl ρ₁) = true → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) (envHd ρ₁).2.2.2.2.2.2.2.2))
  let chalMax := max (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)) (dfTightChalWeight w capTag .df)
  let Btot := q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 120000 * ℓ + chalMax + Bkdec + 2 ^ 40
  let Bsub := q * (150 * ℓ + 2 ^ 28) + 50000 * ℓ + chalMax + 2 ^ 38 + 2 ^ 34
  let Bbody := q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 119000 * ℓ + chalMax + Bkdec + (2 ^ 39 + 2 ^ 38 + 2 ^ 35)
  have hnoneHc := (fwdAnswerC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite qep q (50000 * q) q j W_cap hq1Fit hqep hTMfjFit hTSk hnc3 hWio (P := P1)
    (ng (.fst .v0) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.1) (ngT (.fst (.snd .v0)) rfl)
    (ng (.fst (.snd (.snd .v0))) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.2.1.1)
    (ngT (.fst (.snd (.snd (.snd .v0)))) rfl) (ngT (.fst (.snd (.snd (.snd (.snd .v0))))) rfl) (ngT (.fst (.snd (.snd (.snd (.snd (.snd .v0)))))) rfl)
    (ng (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.2.2.2.2.2.1)
    (ng (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.2.2.2.2.2.2.2.1)) <~
    (by dsimp only [Btot, chalMax]; have := le_max_left (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)) (dfTightChalWeight w capTag .df); have : (2 : ℕ) ^ 38 ≤ 2 ^ 40 := (by norm_num); linarith : _ ≤ Btot)
  let Psome : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) → Prop := fun ρ₂ => P1 (envTl ρ₂) ∧ SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) (envHd ρ₂)
  have hcondSome : SOKw A (WD16 hw0 qc) Psome (lDFE hw0
        (.and (.not (eqFig8CAtomicE .v0 (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))))))
          (.and (.fst (.snd (.snd (.snd .v1)))) (.not (mSafeInjE (ssMir (scBase (.fst (.fst .v1)))))))))
      (fun ρ₂ v => v = true → (envHd (envTl ρ₂)).2.2.2.1 = true) (150 * ℓ + 2 ^ 28) :=
    (liftSessReE_and_sessOK
      (liftSessReE_not_sessOK (Q := fun _ _ => True) (eqFig8CAtomicE_df_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite W_cap hW100 (P := Psome)
        (c1 := .v0) (c2 := .snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))))
        (ng _ rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _⟩); exact len_le_of_sat_bytes32 hp₂.2.2.2.1.1)
        (ng _ rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact len_le_of_sat_bytes32 hp₂.1.2.2.2.2.2.2.2.2.2.1.2.2.1.1)))
      (liftSessReE_and_sessOK
        (ng (Q := fun (ρ₂ : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ)) b => b = (envHd (envTl ρ₂)).2.2.2.1) (.fst (.snd (.snd (.snd .v1)))) rfl fun ρ₂ _ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨_, _, _, _, _⟩, _⟩⟩); rfl)
        (liftSessReE_not_sessOK (Q := fun _ _ => True) (mSafeInjE_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := IDF)
          (A := A) (WD := WD16 hw0 qc) q j hncj3 (P := Psome) (sE := ssMir (scBase (.fst (.fst .v1))))
          (ng _ rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩⟩); exact hp₂.1.2.1.1.1.1.1))))).conseq
      (fun _ h => h) (fun _ _ _ ⟨_, _, hvEq, _, ⟨_, _, hbEq, hdEq, _⟩⟩ hv => by rw [hvEq] at hv; have hbTrue := ((Bool.and_eq_true _ _).mp hv).2; rw [hbEq] at hbTrue; exact hdEq.symm.trans ((Bool.and_eq_true _ _).mp hbTrue).1) (by omega)
  let Pthen : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) → Prop := fun ρ₂ => Psome ρ₂ ∧ (true = true → (envHd (envTl ρ₂)).2.2.2.1 = true)
  have hdThen : ∀ ρ₂, Pthen ρ₂ → isDelE.eval (envTl (envTl ρ₂)) = true := fun ρ₂ ⟨hp₂, hct⟩ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₂.1.2.2.2.2.1.symm.trans (hct rfl)
  let Pkres : Env (.opt (.opt (kDecOutT ℓ Pt)) :: fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) → Prop := fun ρ₃ =>
    Pthen (envTl ρ₃) ∧ (∀ inner r, envHd ρ₃ = some inner → inner = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
  have hprobeK : SOKw A (WD16 hw0 qc) Pkres (lDFC hw0 (.bind (fwdProbeC C K Dh encPt encT decT lam q (.fst (.snd .v2))
          (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))) (.snd (.fst .v2))) (.ret (fwdRejOutE C K Dh encPt encT decT lam (.pair (.fst (.fst .v3)) .v0)))))
      (fun _ out => dfRecvPost q j out) Bsub := by
    rw [liftSessReC_bind]
    exact (SessOK.bind
      (fwdProbeC_sessOK hw64 hw192 hPt hℓ capTag hcapTag A qc hSuite q q j hqFit hncFit (P := Pkres) (ngT (.fst (.snd .v2)) rfl)
        (ng (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))) rfl fun ρ₃ hp₃ _ => by have hdT := hdThen (envTl ρ₃) hp₃.1; rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _, _, _, _, _, _⟩, _⟩⟩⟩); exact hp₃.1.1.1.2.2.2.2.2.2.2.2.2.2 hdT)
        (ng (.snd (.fst .v2)) rfl fun ρ₃ hp₃ _ => by rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩⟩); exact hp₃.1.1.1.2.1.1.2))
      (ng (hw0 := hw0) (A := A) (qc := qc) (P := fun ρ₄ : Env (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: .opt (.opt (kDecOutT ℓ Pt)) :: fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) =>
          Pkres (envTl ρ₄) ∧ SatE (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q (j + 1), honestFig8CtShp ℓ (natCap (j + 1))) (envHd ρ₄))
        (fwdRejOutE C K Dh encPt encT decT lam (.pair (.fst (.fst .v3)) .v0)) rfl fun ρ₄ hp₄ _ => by
          rcases ρ₄ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩⟩⟩); exact ⟨trivial, ⟨sat_simFullShp_succ_of_simFullShpAmb hp₄.1.1.1.1.2.1.1.1, hp₄.2⟩, hp₄.1.1.1.1.2.1.2⟩)) <~
      (by dsimp only [Bsub, chalMax, L_honest]; have := le_max_right (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)) (dfTightChalWeight w capTag .df)
          have : 1746 * 6 ≤ (50000 : ℕ) := (by norm_num); have : 1746 * 2 ^ 22 + 2 ^ 20 ≤ (2 : ℕ) ^ 34 := (by norm_num); linarith)
  have hresyncK := (fwdResyncC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite qep q (50000 * q) q j hq1Fit hqep hTMfjFit hTSk hnc3
    (P := fun ρ₄ : Env (.opt (kDecOutT ℓ Pt) :: .opt (.opt (kDecOutT ℓ Pt)) :: fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) =>
      Pkres (envTl ρ₄) ∧ (∀ r, envHd ρ₄ = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1)))
    (ng (.fst .v3) rfl fun ρ₄ hp₄ _ => by rcases ρ₄ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩); exact hp₄.1.1.1.1.2.1) (ngT (.fst (.snd .v3)) rfl)
    (ng (.fst (.snd (.snd .v3))) rfl fun ρ₄ hp₄ _ => by have hdT := hdThen (envTl (envTl ρ₄)) hp₄.1.1; rcases ρ₄ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩⟩⟩); exact hp₄.1.1.1.1.2.2.2.1.2 hdT)
    (ngT (.fst (.snd (.snd (.snd (.snd .v3))))) rfl) (ngT (.fst (.snd (.snd (.snd (.snd (.snd .v3)))))) rfl)
    (ng (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v3))))))) rfl fun ρ₄ hp₄ _ => by rcases ρ₄ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _, _, _, _, _, _⟩, _⟩⟩⟩⟩); exact hp₄.1.1.1.1.2.2.2.2.2.2.2.1)
    (ng .v2 rfl fun ρ₄ hp₄ _ => by rcases ρ₄ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact hp₄.1.1.1.2)
    (ng .v0 rfl fun ρ₄ hp₄ _ => by rcases ρ₄ with (_ | ⟨_, _⟩); exact hp₄.2)) <~
    (by dsimp only [Bsub, chalMax]
        have hqLe : q * (150 * ℓ + 2 ^ 27) ≤ q * (150 * ℓ + 2 ^ 28) := Nat.mul_le_mul_left q (by have : (2 : ℕ) ^ 27 ≤ 2 ^ 28 := (by norm_num); linarith)
        have := (le_max_left (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)).trans (le_max_left _ (dfTightChalWeight w capTag .df))
        have : (2 : ℕ) ^ 33 ≤ 2 ^ 34 := (by norm_num); linarith : _ ≤ Bsub)
  have hthenSome : SOKw A (WD16 hw0 qc) Pthen (lDFC hw0 (.bind
          (fwdEvalCKSC C K idA idB Dh encPt encT decT lam q (50000 * q) (25001 * q + 25000) (2 ^ 32)
            (.fst (.fst .v1)) (.fst (.snd .v1)) (.fst (.snd (.snd .v1))) .v0 (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))))
          (.caseOpt .v0 (.bind (fwdProbeC C K Dh encPt encT decT lam q (.fst (.snd .v2)) (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))) (.snd (.fst .v2)))
              (.ret (fwdRejOutE C K Dh encPt encT decT lam (.pair (.fst (.fst .v3)) .v0))))
            (fwdResyncC C K idA idB Dh encPt encT decT lam qep q (50000 * q) (.fst .v3) (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))
              (.fst (.snd (.snd (.snd (.snd .v3))))) (.fst (.snd (.snd (.snd (.snd (.snd .v3)))))) (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v3))))))) .v2 .v0))))
      (fun _ out => dfRecvPost q j out) Bbody := by
    rw [liftSessReC_bind]
    exact (SessOK.bind
      (fwdEvalCKSC_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite q (50000 * q) (25001 * q + 25000) (2 ^ 32) q j Bkdec hqFit hTMfjFit h232Fit h232Le hnc1 hTSk hkdec (P := Pthen)
        (ng (.fst (.fst .v1)) rfl fun ρ₂ ⟨hp₂, _⟩ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩); exact ⟨hp₂.1.2.1.1.1, hp₂.1.2.1.2⟩) (ngT (.fst (.snd .v1)) rfl)
        (ng (.fst (.snd (.snd .v1))) rfl fun ρ₂ hp₂ _ => by have hdT := hdThen ρ₂ hp₂; rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩); exact hp₂.1.1.2.2.2.1.2 hdT)
        (ng .v0 rfl fun ρ₂ ⟨hp₂, _⟩ _ => by rcases ρ₂ with (_ | ⟨_, _⟩); exact len_le_of_sat_bytes32 hp₂.2.2.2.1.1)
        (ng (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))) rfl fun ρ₂ hp₂ _ => by
          have hdT := hdThen ρ₂ hp₂; rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨_, _, _, _, _, _, _, _, _⟩, _⟩⟩); have hcHon := hp₂.1.1.2.2.2.2.2.2.2.2.2.2 hdT; exact ⟨hcHon.1.1, len_le_of_sat_bytes32 hcHon.2.2.1.1⟩))
      (liftSessReC_caseOpt_sessOK (Qa := fun _ (inner : (Ty.opt (kDecOutT ℓ Pt)).denote) => ∀ r, inner = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1)) (Q := fun _ out => dfRecvPost q j out)
        (ng (hw0 := hw0) (A := A) (qc := qc) (P := Pkres) .v0 rfl fun ρ₃ hp₃ _ inner hi r hr => by rcases ρ₃ with (_ | ⟨_, _⟩); exact hp₃.2 inner r hi hr)
        hprobeK hresyncK)) <~
      (by dsimp only [Bbody, Bsub]
          have hqSum : q * (150 * ℓ + 2 ^ 28) + q * (150 * ℓ + 2 ^ 28) ≤ q * (450 * ℓ + 2 ^ 30) := by
            rw [← Nat.mul_add]; exact Nat.mul_le_mul_left q (by have : (2 : ℕ) ^ 28 + 2 ^ 28 ≤ 2 ^ 30 := (by norm_num); linarith)
          have : (2 : ℕ) ^ 34 ≤ 2 ^ 35 := (by norm_num); linarith)
  have helseSome := (fwdAnswerC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite qep q (50000 * q) q j W_cap hq1Fit hqep hTMfjFit hTSk hnc3 hWio
    (P := fun ρ₂ : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tupT :: Γ) => Psome ρ₂ ∧ (false = true → (envHd (envTl ρ₂)).2.2.2.1 = true))
    (ng (.fst .v1) rfl fun ρ₂ ⟨hp₂, _⟩ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩); exact hp₂.1.2.1) (ngT (.fst (.snd .v1)) rfl)
    (ng (.fst (.snd (.snd .v1))) rfl fun ρ₂ ⟨hp₂, _⟩ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨_, _, _, _⟩, _⟩⟩); exact hp₂.1.2.2.2.1.1)
    (ngT (.fst (.snd (.snd (.snd .v1)))) rfl) (ngT (.fst (.snd (.snd (.snd (.snd .v1))))) rfl) (ngT (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) rfl)
    (ng (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))) rfl fun ρ₂ ⟨hp₂, _⟩ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨_, _, _, _, _, _, _, _⟩, _⟩⟩); exact hp₂.1.2.2.2.2.2.2.2.1)
    (ng (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))) rfl fun ρ₂ ⟨hp₂, _⟩ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨⟨_, _, _, _, _, _, _, _, _⟩, _⟩⟩); exact hp₂.1.2.2.2.2.2.2.2.2.2.1)) <~
    (by dsimp only [Bbody, chalMax]; have := le_max_left (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)) (dfTightChalWeight w capTag .df); linarith : _ ≤ Bbody)
  exact (SessOK.bind (liftSessReE_pair_sessOK hst (liftSessReE_pair_sessOK hqB (liftSessReE_pair_sessOK hw
      (liftSessReE_pair_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (Q := fun ρ d => d = isDelE.eval ρ) isDelE hngD fun _ _ _ => rfl)
        (liftSessReE_pair_sessOK hci (liftSessReE_pair_sessOK hpk (liftSessReE_pair_sessOK hpq (liftSessReE_pair_sessOK hhon hc'))))))))
    (liftSessReC_caseOpt_sessOK (Qa := fun _ (c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)
      (Q := fun _ out => dfRecvPost q j out)
      (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2.2.2.2.2.2.2.2.1)
      hnoneHc
      ((liftSessReC_ite_u_sessOK hcondSome hthenSome helseSome) <~
        (by dsimp only [Btot, Bbody]; have : 2 ^ 28 + (2 ^ 39 + 2 ^ 38 + 2 ^ 35) ≤ (2 : ℕ) ^ 40 := (by norm_num); linarith : _ ≤ Btot)))) <~
    (by dsimp only [Btot]; exact le_of_eq (by ring))

end AutoVars

end FwdSubComps


/-! ## §4. Existing/New Epoch Branches, `dfRecvHookC`, Halted Recv Arm, & Full `dfStepHaltedC_sessOK` -/

section BranchesAndFullStep

/-- Input invariant on `dfRecvSameInT ℓ Pt` entering `fwdRecvSameC`. -/
@[expose] def PaRecvSame {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (q j W_cap : ℕ)
    (x : (dfRecvSameInT ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧
  RawSnapsWF x.1.1.2.2.2 ∧
  x.2.2.1.length ≤ W_cap ∧
  (x.2.2.2.1 = true → x.2.2.1.length ≤ L_honest ℓ) ∧
  Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.1.1 ∧
  x.2.2.2.2.1.2.1 ≤ 2 ^ 32 ∧
  Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) x.2.2.2.2.1.2.2.2.1 ∧
  x.2.2.2.2.1.2.2.2.2.1 ≤ 2 ^ 32 ∧
  x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
  (∀ c, x.2.2.2.2.2.1 = some c → Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)

/-- Input invariant on `dfRecvNewInT ℓ Pt` entering `fwdRecvNewC`. -/
@[expose] def PaRecvNew {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (q j W_cap : ℕ)
    (x : (dfRecvNewInT ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧
  RawSnapsWF x.1.1.2.2.2 ∧
  x.2.2.1.length ≤ W_cap ∧
  (x.2.2.2.1 = true → x.2.2.1.length ≤ L_honest ℓ) ∧
  Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) x.2.2.2.2.1.1 ∧
  x.2.2.2.2.1.2.1 ≤ 2 ^ 32 ∧
  Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) x.2.2.2.2.1.2.2.2.1 ∧
  x.2.2.2.2.1.2.2.2.2.1 ≤ 2 ^ 32 ∧
  x.2.2.2.2.1.2.2.2.2.2.1.1.length ≤ x.2.2.1.length ∧
  (∀ c, x.2.2.2.2.2 = some c → Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)

/-- `SessOK` for `fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q`. -/
theorem fwdRecvSameC_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc) (qep q j W_cap Bkdec : ℕ)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) (hqep : Fits w (qep + 1)) (hLhLe : L_honest ℓ ≤ W_cap)
    (hWio : Fits w (400 * W_cap + 2 ^ 31))
    (hkdec : KnownSeedDFSpec (hw0 := by omega) A qc idA idB q (25001 * q + 25000) (2 ^ 32) q j Bkdec) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [dfRecvSameInT ℓ Pt] => PaRecvSame q j W_cap (envHd ρ))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q))
      (fun _ out =>
        Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q (j + 1)) out.2 ∧
        RawSnapsWF out.2.1.2.2.2)
      (q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 120000 * ℓ +
        max (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij))
          (dfTightChalWeight w capTag .df) + Bkdec + 2 ^ 40 + 2 ^ 22) := by
  have hw0 : 0 < w := by omega
  let IDF := fig8SmIfaceDF ℓ Pt
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  have h232Le : 2 ^ 32 ≤ natCap (j + 1) := by dsimp only [natCap]; omega
  let P0 : Env [dfRecvSameInT ℓ Pt] → Prop := fun ρ => PaRecvSame q j W_cap (envHd ρ)
  let chalMax := max (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)) (dfTightChalWeight w capTag .df)
  let Bsame := q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 120000 * ℓ + chalMax + Bkdec + 2 ^ 40 + 2 ^ 22
  dsimp only [fwdRecvSameC]
  have hg0 := getChainDE_sessOK hw64 (natCap j) (P := P0)
    (ng (hw0 := hw0) (A := A) (qc := qc) (pGet (ssChains (scBase (.fst (.fst .v0)))) (.fst (.snd .v0))) rfl fun ρ hp _ => by
      rcases ρ with (_ | ⟨x, _⟩); have hch := hp.1.1.1.2.2.2.2.2.1
      dsimp only [pGet, ssChains, scBase, Expr.eval, Expr.v0, Env.get_cons_zero]
      change Sat (aEnc ℓ Pt) (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j)) (if (x.2.1 : Bool) = true then x.1.1.1.2.2.2.2.2.1.2 else x.1.1.1.2.2.2.2.2.1.1)
      by_cases hb : (x.2.1 : Bool) = true
      · simp only [hb, ↓reduceIte]; exact hch.2
      · simp only [hb]; exact hch.1)
    (ngT (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))) rfl)
  let isDelSameE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [dfRecvSameInT ℓ Pt] .bool := .fst (.snd (.snd (.snd .v0)))
  have hc'0 := fwdMkCE_pred_sessOK (A := A) (qc := qc) hw64 hw192 (P := P0)
    (Qc := fun ρ c' => Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) c' ∧
      (isDelSameE.eval ρ = true → Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c'))
    (Qt := fun _ t => t ≤ natCap (j + 1)) (QT := fun _ T? => Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) T?)
    (Qlct := fun ρ lct => lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ (envHd ρ).2.2.1.length)
    (ng (.fst (.snd (.snd (.snd (.snd (.snd .v0)))))) rfl fun ρ hp _ c hc => by
      rcases ρ with (_ | ⟨⟨_, _, _, _, _, _, _⟩, _⟩); have hcSat := hp.2.2.2.2.2.2.2.2.2 c hc
      exact ⟨sat_mono (aEnc ℓ Pt) _ _ _ c (wireFig8CtShp_mono hLhLe hncLe) hcSat,
        fun _ => sat_mono (aEnc ℓ Pt) _ _ _ c (wireFig8CtShp_mono le_rfl hncLe) hcSat⟩)
    ((liftSessReE_fst_sessOK (Q₁ := fun _ t => t ≤ natCap (j + 1))
      (liftSessReE_snd_sessOK (Q₂ := fun _ (p : (Ty.prod .nat (.prod .nat (.list .nat))).denote) => p.1 ≤ natCap (j + 1))
        (hg0 <~ (by omega : _ ≤ 0)) fun _ _ hg => hg.2.1.trans hncLe) fun _ _ hp => hp) <~ le_rfl)
    (ng (.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))))) rfl fun ρ hp _ => by rcases ρ with (_ | ⟨⟨_, _, _, _, ⟨_, _, _, _, _⟩, _⟩, _⟩); exact hp.2.2.2.2.2.2.1)
    (ng (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))))) rfl fun ρ hp _ => by rcases ρ with (_ | ⟨⟨_, _, _, _, ⟨_, _, _, _, _⟩, _⟩, _⟩); exact ⟨hp.2.2.2.2.2.2.2.1.trans h232Le, hp.2.2.2.2.2.2.2.2.1⟩)
    fun ρ t T? lct hp ht hT ⟨hl1, hl2⟩ => by
      rcases ρ with (_ | ⟨x, _⟩)
      exact ⟨⟨⟨ht, hT⟩, hl1, ⟨sat_bytes32_of_len_le (hl2.trans hp.2.2.1), sat_u64 _⟩, sat_bv256 _⟩,
        fun hd => ⟨⟨ht, hT⟩, hl1, ⟨sat_bytes32_of_len_le (hl2.trans (hp.2.2.2.1 hd)), sat_u64 _⟩, sat_bv256 _⟩⟩
  have hhook := (fwdHookC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite qep q j W_cap Bkdec hq32 hj hqep hWio hkdec (P := P0)
    (ng (.fst .v0) rfl fun ρ hp _ => by rcases ρ with (_ | ⟨_, _⟩); exact ⟨sat_dfStepShpAmb_of_dfStepShp hp.1, hp.2.1⟩) (ngT (.fst (.snd .v0)) rfl)
    (ng (.fst (.snd (.snd .v0))) rfl fun ρ hp _ => by rcases ρ with (_ | ⟨_, _⟩); exact ⟨hp.2.2.1, hp.2.2.2.1⟩) rfl
    (ngT (.some (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) rfl) (ngT (.fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0)))))))) rfl)
    (ng (.fst (.fst (.snd (.snd (.snd (.snd .v0)))))) rfl fun ρ hp _ => by rcases ρ with (_ | ⟨_, _⟩); exact hp.2.2.2.2.1)
    (ng (.fst (.snd (.snd (.snd (.snd (.snd .v0)))))) rfl fun ρ hp _ => by rcases ρ with (_ | ⟨_, _⟩); exact hp.2.2.2.2.2.2.2.2.2) hc'0) <~
    (by dsimp only [Bsame, chalMax]; have : (16000 : ℕ) ≤ 2 ^ 22 := (by norm_num); linarith : _ ≤ Bsame)
  exact (liftSessReC_ite_sessOK
    ((ghostRejectsE_sessOK hw64 (hg0 <~T le_rfl) (ngT (.fst (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))) rfl)) <~ (by omega : _ ≤ 0))
    ((ng (hw0 := hw0) (A := A) (qc := qc) (P := P0) (fwdRejOutE C K Dh encPt encT decT lam (.fst .v0)) rfl fun ρ hp _ => by
      rcases ρ with (_ | ⟨_, _⟩); exact ⟨trivial, sat_dfStepShp_succ_of_dfStepShpAmb (sat_dfStepShpAmb_of_dfStepShp hp.1), hp.2.1⟩) <~ (Nat.zero_le Bsame))
    hhook) <~ (Nat.zero_add _).le

/-- `SessOK` for `fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q`. -/
theorem fwdRecvNewC_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc) (qep q j W_cap Bkdec : ℕ)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) (hqep : Fits w (qep + 1)) (hLhLe : L_honest ℓ ≤ W_cap)
    (hWio : Fits w (400 * W_cap + 2 ^ 31))
    (hkdec : KnownSeedDFSpec (hw0 := by omega) A qc idA idB q (25001 * q + 25000) (2 ^ 32) q j Bkdec) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [dfRecvNewInT ℓ Pt] => PaRecvNew q j W_cap (envHd ρ))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q))
      (fun _ out =>
        Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q (j + 1)) out.2 ∧
        RawSnapsWF out.2.1.2.2.2)
      (q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 120000 * ℓ +
        max (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij))
          (dfTightChalWeight w capTag .df) + Bkdec + 2 ^ 40 + 2 ^ 22) := by
  have hw0 : 0 < w := by omega
  let IDF := fig8SmIfaceDF ℓ Pt
  obtain ⟨_, hnc3, _, _, h232Le⟩ := fits_q_bounds hw64 hq32 hj
  have h1fit : Fits w 1 := fits64 hw64 (by norm_num)
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  have hncStep : natCap j + 1 ≤ natCap (j + 1) := by dsimp only [natCap]; linarith
  have hncFit : Fits w (natCap (j + 1)) := fits_mono (by omega) hnc3
  have hncj1 : Fits w (natCap j + 1) := fits_mono hncStep hncFit
  let P0 : Env [dfRecvNewInT ℓ Pt] → Prop := fun ρ => PaRecvNew q j W_cap (envHd ρ)
  let chalMax := max (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)) (dfTightChalWeight w capTag .df)
  let Bcore := q * (450 * ℓ + 2 ^ 30) + 3244 * W_cap + 120000 * ℓ + chalMax + Bkdec + 2 ^ 40 + 16000
  dsimp only [fwdRecvNewC]
  have hstAmb : ∀ {Δ} {P' : Env Δ → Prop} (xE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Δ (dfRecvNewInT ℓ Pt)),
      noGrowE xE = true → (∀ ρ', P' ρ' → Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q j) (xE.eval ρ').1 ∧ RawSnapsWF (xE.eval ρ').1.1.2.2.2) →
      SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P'
        (liftSessReE C K Dh encPt encT decT lam IDF hw0 (.pair (fwdScAmbE C K Dh encPt encT decT lam (.fst (.fst xE)) (.fst (.snd xE))) (.snd (.fst xE))))
        (fun _ st' => Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShpAmb ℓ q j (natCap (j + 1))) st' ∧ RawSnapsWF st'.1.2.2.2) 0 := fun xE hngX hxSat =>
    (liftSessReE_pair_sessOK
      (fwdScAmbE_sessOK (A := A) (qc := qc) hw64 q j hncFit (P := _) (ng (.fst (.fst xE)) hngX fun ρ' hp' _ => ⟨(hxSat ρ' hp').1.1, (hxSat ρ' hp').2⟩) (ngT (.fst (.snd xE)) hngX))
      (ng (hw0 := hw0) (A := A) (qc := qc) (Q := fun _ ex => Sat (aEnc ℓ Pt) (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))) (listCap q j, honestFig8CtShp ℓ (natCap j)) ex)
        (.snd (.fst xE)) hngX fun ρ' hp' _ => (hxSat ρ' hp').1.2)).conseq (fun _ h => h) (fun _ _ _ ⟨⟨hsC, hwf⟩, hexS⟩ => ⟨⟨hsC, hexS⟩, hwf⟩) (by omega)
  have hrejPlain : ∀ B', SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P0
      (liftSessReC C K Dh encPt encT decT lam IDF hw0 (.ret (fwdRejOutE C K Dh encPt encT decT lam (.fst .v0)))) (fun _ out => dfRecvPost q j out) B' := fun B' =>
    (ng (hw0 := hw0) (A := A) (qc := qc) (P := P0) (fwdRejOutE C K Dh encPt encT decT lam (.fst .v0)) rfl fun ρ hp _ => by
      rcases ρ with (_ | ⟨_, _⟩); exact ⟨trivial, sat_dfStepShp_succ_of_dfStepShpAmb (sat_dfStepShpAmb_of_dfStepShp hp.1), hp.2.1⟩) <~ (Nat.zero_le B')
  have hrejAmb : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P0
      (liftSessReC C K Dh encPt encT decT lam IDF hw0 (.ret (fwdRejOutE C K Dh encPt encT decT lam
          (.pair (fwdScAmbE C K Dh encPt encT decT lam (.fst (.fst .v0)) (.fst (.snd .v0))) (.snd (.fst .v0)))))) (fun _ out => dfRecvPost q j out) Bcore :=
    (liftSessReE_pair_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (P := P0) (.some (.inl .unit))
        (Q := fun _ rr? => Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) rr?) rfl fun _ _ _ => trivial)
      (hstAmb (P' := P0) .v0 rfl fun ρ hp => by rcases ρ with (_ | ⟨_, _⟩); exact ⟨hp.1, hp.2.1⟩)).conseq (B' := Bcore)
      (fun _ h => h) (fun _ _ _ ⟨hrr, hstS, hwf⟩ => ⟨hrr, sat_dfStepShp_succ_of_dfStepShpAmb hstS, hwf⟩) (Nat.zero_le Bcore)
  let PsomeT : Env (PtT (ℓ := ℓ) (Pt := Pt) :: [dfRecvNewInT ℓ Pt]) → Prop := fun ρT => P0 (envTl ρT) ∧ True
  let nextEpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (PtT (ℓ := ℓ) (Pt := Pt) :: [dfRecvNewInT ℓ Pt]) .nat :=
    .add (pGet (mEpoch (ssMir (scBase (.fst (.fst .v1))))) (.fst (.snd .v1))) (.nat 1)
  have hnextEp : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) PsomeT (liftSessReE C K Dh encPt encT decT lam IDF hw0 nextEpE) (fun _ ep => ep ≤ natCap (j + 1)) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A _ (fun ρT hpT _ => ?_) (fun ρT hpT _ => ?_) (fun ρT _ _ => le_of_eq (exprWork_of_noOpE _ nextEpE rfl ρT))
    · have hp := hpT.1; rcases ρT with (_ | ⟨T, _ | ⟨x, _⟩⟩)
      have hepLe : (if x.2.1 = true then x.1.1.1.1.2.2.1.2 else x.1.1.1.1.2.2.1.1) ≤ natCap j := by cases x.2.1 <;> [exact hp.1.1.1.1.2.2.1.1; exact hp.1.1.1.1.2.2.1.2]
      exact ⟨exprFitsW_of_noGrowE w (aEnc ℓ Pt) _ (rfl : noGrowE (pGet (mEpoch (ssMir (scBase (.fst (.fst (.v1 : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (PtT (ℓ := ℓ) (Pt := Pt) :: [dfRecvNewInT ℓ Pt]) (dfRecvNewInT ℓ Pt))))))) (.fst (.snd .v1))) = true) (.cons T (.cons x .nil)),
        h1fit, fits_mono ((Nat.add_le_add_right hepLe 1).trans hncStep) hncFit⟩
    · have hp := hpT.1; rcases ρT with (_ | ⟨_, _ | ⟨x, _⟩⟩)
      have hepLe : (if x.2.1 = true then x.1.1.1.1.2.2.1.2 else x.1.1.1.1.2.2.1.1) ≤ natCap j := by cases x.2.1 <;> [exact hp.1.1.1.1.2.2.1.1; exact hp.1.1.1.1.2.2.1.2]
      exact (Nat.add_le_add_right hepLe 1).trans hncStep
  let isDelNewE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (PtT (ℓ := ℓ) (Pt := Pt) :: [dfRecvNewInT ℓ Pt]) .bool := .fst (.snd (.snd (.snd .v1)))
  have hT768 : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) PsomeT (liftSessReE C K Dh encPt encT decT lam IDF hw0 (.some .v0)) (fun _ T? => Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) T?) 0 :=
    ng (.some .v0) rfl fun ρT _ _ => by rcases ρT with (_ | ⟨T, _⟩); exact sat_pt768 (ℓ := ℓ) hPt T
  have hlctS : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) PsomeT (liftSessReE C K Dh encPt encT decT lam IDF hw0 (.snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1))))))))))
      (fun ρT lct => lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ (envHd (envTl ρT)).2.2.1.length) 0 :=
    ng _ rfl fun ρT hpT _ => by have hp := hpT.1; rcases ρT with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact ⟨hp.2.2.2.2.2.2.2.1.trans h232Le, hp.2.2.2.2.2.2.2.2.1⟩
  have hmkCPost : ∀ ρT t T? lct, PsomeT ρT → t ≤ natCap (j + 1) → Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) T? →
      (lct.1 ≤ natCap (j + 1) ∧ lct.2.1.1.length ≤ (envHd (envTl ρT)).2.2.1.length) →
      Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap (natCap (j + 1))) ((t, T?), lct) ∧
      (isDelNewE.eval ρT = true → Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) ((t, T?), lct)) :=
    fun ρT _ _ _ hpT ht hT ⟨hl1, hl2⟩ => by
      have hp := hpT.1; rcases ρT with (_ | ⟨_, _ | ⟨x, _⟩⟩)
      exact ⟨⟨⟨ht, hT⟩, hl1, ⟨sat_bytes32_of_len_le (hl2.trans hp.2.2.1), sat_u64 _⟩, sat_bv256 _⟩,
        fun hd => ⟨⟨ht, hT⟩, hl1, ⟨sat_bytes32_of_len_le (hl2.trans (hp.2.2.2.1 hd)), sat_u64 _⟩, sat_bv256 _⟩⟩
  have hstAmb1 := hstAmb (P' := PsomeT) .v1 rfl fun ρT hpT => by have hp := hpT.1; rcases ρT with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact ⟨hp.1, hp.2.1⟩
  have hevict := (fwdEvictC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite qep q j W_cap Bkdec hq32 hj hqep hWio (P := PsomeT)
    hstAmb1 (ngT (.fst (.snd .v1)) rfl) (ng (.fst (.snd (.snd .v1))) rfl fun ρT hpT _ => by have hp := hpT.1; rcases ρT with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp.2.2.1) rfl
    (ngT (.fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1)))))))) rfl)
    (ng (.fst (.fst (.snd (.snd (.snd (.snd .v1)))))) rfl fun ρT hpT _ => by have hp := hpT.1; rcases ρT with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp.2.2.2.2.1)
    ((liftSessReE_pair_sessOK (liftSessReE_pair_sessOK hnextEp hT768) hlctS).conseq (fun _ h => h) (fun ρT _ hpT ⟨⟨hep, hT⟩, hl⟩ => hmkCPost ρT _ _ _ hpT hep hT hl) (by omega))) <~
    (by dsimp only [Bcore, chalMax]; linarith : _ ≤ Bcore)
  have hhook := (fwdHookC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite qep q j W_cap Bkdec hq32 hj hqep hWio hkdec (P := PsomeT)
    hstAmb1 (ngT (.fst (.snd .v1)) rfl) (ng (.fst (.snd (.snd .v1))) rfl fun ρT hpT _ => by have hp := hpT.1; rcases ρT with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact ⟨hp.2.2.1, hp.2.2.2.1⟩) rfl
    (ngT .none rfl) (ngT (.fst (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v1)))))))) rfl)
    (ng (.fst (.fst (.snd (.snd (.snd (.snd .v1)))))) rfl fun ρT hpT _ => by have hp := hpT.1; rcases ρT with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp.2.2.2.2.1)
    (ng (.snd (.snd (.snd (.snd (.snd .v1))))) rfl fun ρT hpT _ => by have hp := hpT.1; rcases ρT with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp.2.2.2.2.2.2.2.2.2)
    (fwdMkCE_pred_sessOK (A := A) (qc := qc) hw64 hw192 (P := PsomeT)
      (ng (.snd (.snd (.snd (.snd (.snd .v1))))) rfl fun ρT hpT _ c hc => by
        have hp := hpT.1; rcases ρT with (_ | ⟨_, _ | ⟨_, _⟩⟩); have hcSat := hp.2.2.2.2.2.2.2.2.2 c hc
        exact ⟨sat_mono (aEnc ℓ Pt) _ _ _ c (wireFig8CtShp_mono hLhLe hncLe) hcSat,
          fun _ => sat_mono (aEnc ℓ Pt) _ _ _ c (wireFig8CtShp_mono le_rfl hncLe) hcSat⟩)
      hnextEp hT768 hlctS hmkCPost)) <~ (by dsimp only [Bcore, chalMax]; linarith : _ ≤ Bcore)
  have hcaseT := (liftSessReC_caseOpt_sessOK (a := PtT (ℓ := ℓ) (Pt := Pt)) (Qa := fun (_ : Env [dfRecvNewInT ℓ Pt]) (_ : Pt) => True) (Q := fun _ out => dfRecvPost q j out)
    (ng (hw0 := hw0) (A := A) (qc := qc) (P := P0) (.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))))) rfl fun _ _ _ _ _ => trivial) hrejAmb
    ((liftSessReC_ite_sessOK (fwdEvictedE_sessOK (A := A) (qc := qc) hw64 q j hncj1 (P := PsomeT)
        (honestCE := .snd (.snd (.snd (.snd (.snd .v1))))) (sE := scBase (.fst (.fst .v1))) (qBE := .fst (.snd .v1)) rfl rfl rfl
        fun ρT hpT => by rcases ρT with (_ | ⟨_, _ | ⟨⟨⟨_, _⟩, _⟩, _⟩⟩); exact hpT.1.1.1.1.1) hevict hhook) <~ (Nat.zero_add _).le)) <~ (Nat.zero_add _).le
  exact (liftSessReC_ite_sessOK
    ((liftSessReE_and_sessOK (fwdEvictedE_sessOK (A := A) (qc := qc) hw64 q j hncj1 (P := P0)
        (honestCE := .snd (.snd (.snd (.snd (.snd .v0))))) (sE := scBase (.fst (.fst .v0))) (qBE := .fst (.snd .v0)) rfl rfl rfl
        fun ρ hp => by rcases ρ with (_ | ⟨⟨⟨_, _⟩, _⟩, _⟩); exact hp.1.1.1.1)
      (fwdSaltEqE_sessOK (A := A) (qc := qc) hw64 hw192 (P := P0) (honestCE := .snd (.snd (.snd (.snd (.snd .v0)))))
        (lctE := .snd (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))))) rfl rfl)) <~T (by omega : _ ≤ 16000))
    (hrejPlain (2 ^ 20 + Bcore))
    (liftSessReC_ite_sessOK ((isZeroPtOptAtomicE_df_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite (P := P0)
        (ngT (.fst (.snd (.snd (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))))) rfl)) <~T (by omega : _ ≤ 2 ^ 20))
      (hrejPlain Bcore)
      ((liftSessReC_ite_sessOK (fwdNewGuardRejectE_sessOK (A := A) (qc := qc) hw64 (P := P0) (sE := scBase (.fst (.fst .v0))) (qBE := .fst (.snd .v0))
          (iE := .fst (.snd (.fst (.snd (.snd (.snd (.snd .v0))))))) rfl rfl rfl) hrejAmb hcaseT) <~ (Nat.zero_add _).le))) <~
    (by dsimp only [Bcore, chalMax]; have : 16000 + (2 : ℕ) ^ 20 + 16000 ≤ 2 ^ 22 := (by norm_num); linarith)

/-- `SessOK` for `dfRecvHookC C K idA idB Dh encPt encT decT lam qep q` (`fwdRecvDispatchC`). -/
theorem dfRecvHookC_sessOK {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc) (qep q j W_cap Bparse Bkdec : ℕ)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) (hqep : Fits w (qep + 1)) (hLhLe : L_honest ℓ ≤ W_cap)
    (hWio : Fits w (400 * W_cap + 2 ^ 31)) (hparse : ParseRecvDFSpec (hw0 := by omega) A qc idA idB W_cap Bparse)
    (hkdec : KnownSeedDFSpec (hw0 := by omega) A qc idA idB q (25001 * q + 25000) (2 ^ 32) q j Bkdec) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [dfRecvInT ℓ Pt] =>
        Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q j) (envHd ρ).1 ∧
        RawSnapsWF (envHd ρ).1.1.2.2.2 ∧
        (envHd ρ).2.2.1.length ≤ W_cap)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q))
      (fun _ out =>
        Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q (j + 1)) out.2 ∧
        RawSnapsWF out.2.1.2.2.2)
      (q * (900 * ℓ + 2 ^ 31) + 4117 * W_cap + 120000 * ℓ +
        max (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij))
          (dfTightChalWeight w capTag .df) + Bparse + Bkdec + 2 ^ 40 + 2 ^ 24) := by
  have hw0 : 0 < w := by omega
  let IDF := fig8SmIfaceDF ℓ Pt
  let AOps := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
  obtain ⟨hq1Fit, hnc3, _, _, _⟩ := fits_q_bounds hw64 hq32 hj
  have hqFit : Fits w q := fits_mono (Nat.le_succ q) hq1Fit
  have hncj3 : Fits w (natCap j + 3) := fits_mono (Nat.add_le_add_right (natCap_mono (Nat.le_succ j)) 3) hnc3
  have hW100 := fits_w100 hWio
  let P0 : Env [dfRecvInT ℓ Pt] → Prop := fun ρ => Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q j) (envHd ρ).1 ∧ RawSnapsWF (envHd ρ).1.1.2.2.2 ∧ (envHd ρ).2.2.1.length ≤ W_cap
  let chalMax := max (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)) (dfTightChalWeight w capTag .df)
  let Bbr := q * (600 * ℓ + 2 ^ 30 + 2 ^ 27) + 3244 * W_cap + 120000 * ℓ + chalMax + Bkdec + 2 ^ 40 + 2 ^ 22
  dsimp only [dfRecvHookC, fwdRecvDispatchC]
  let w0E : Expr AOps [dfRecvInT ℓ Pt] (B 32) := .fst (.snd (.snd .v0))
  let isDel0E : Expr AOps [dfRecvInT ℓ Pt] .bool := .snd (.snd (.snd .v0))
  let PrefFalse : Env [dfRecvInT ℓ Pt] → Prop := fun ρ => P0 ρ ∧ ((envHd ρ).2.2.2 = true → (envHd ρ).2.2.1.length ≤ L_honest ℓ)
  let parsedP : Env [dfRecvInT ℓ Pt] → (parseOutT ℓ Pt).denote → Prop := fun ρ parsed =>
    Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) parsed.1 ∧ parsed.2.1 ≤ 2 ^ 32 ∧
    Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) parsed.2.2.2.1 ∧ parsed.2.2.2.2.1 ≤ 2 ^ 32 ∧ parsed.2.2.2.2.2.1.1.length ≤ (envHd ρ).2.2.1.length
  have hparseCall : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) PrefFalse
      (liftSessReC C K Dh encPt encT decT lam IDF hw0 (parseRecvAtomicC IDF idA idB (2 ^ 32) (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst (.fst .v0)))) (.fst (.snd .v0))) w0E))
      (fun ρ y => ∀ parsed, y = some parsed → parsedP ρ parsed) Bparse :=
    (hparse (P := PrefFalse) (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst (.fst .v0)))) (.fst (.snd .v0))) w0E rfl rfl rfl fun ρ ⟨hp, _⟩ => by
      rcases ρ with (_ | ⟨⟨st, qB, w0, isD⟩, _⟩); exact ⟨by cases qB <;> [exact hp.1.1.1.2.1.1; exact hp.1.1.1.2.1.2], hp.2.2⟩).conseq
      (fun _ h => h) (fun ρ _ _ h parsed hp => by rcases ρ with (_ | ⟨_, _⟩); exact h parsed hp) le_rfl
  let PparsedOpt : Env (.opt (parseOutT ℓ Pt) :: [dfRecvInT ℓ Pt]) → Prop := fun ρ₁ => PrefFalse (envTl ρ₁) ∧ (∀ parsed, envHd ρ₁ = some parsed → parsedP (envTl ρ₁) parsed)
  let PsomeP : Env (parseOutT ℓ Pt :: .opt (parseOutT ℓ Pt) :: [dfRecvInT ℓ Pt]) → Prop := fun ρ₂ => PparsedOpt (envTl ρ₂) ∧ parsedP (envTl (envTl ρ₂)) (envHd ρ₂)
  have hnewBranch : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) PsomeP
      (liftSessReC C K Dh encPt encT decT lam IDF hw0 (.bind (.ret (t := dfRecvNewInT ℓ Pt)
            (.pair (.fst .v2) (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2))) (.pair (.snd (.snd (.snd .v2))) (.pair .v0
                (fwdHonestCE C K Dh encPt encT decT lam q (scBase (.fst (.fst .v2))) (.fst (.snd .v2)) (.fst (.snd (.snd .v2))))))))))
          (renComp singletonWk (fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q)))) (fun _ out => dfRecvPost q j out) Bbr := by
    rw [liftSessReC_bind]
    have hnewArg : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) PsomeP (liftSessReE C K Dh encPt encT decT lam IDF hw0
          (.pair (.fst .v2) (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2))) (.pair (.snd (.snd (.snd .v2))) (.pair .v0
            (fwdHonestCE C K Dh encPt encT decT lam q (scBase (.fst (.fst .v2))) (.fst (.snd .v2)) (.fst (.snd (.snd .v2))))))))))
        (fun _ x => PaRecvNew q j W_cap x) (q * (150 * ℓ + 2 ^ 27)) :=
      (liftSessReE_pair_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (P := PsomeP) (Q := fun _ st => Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q j) st ∧ RawSnapsWF st.1.2.2.2) (.fst .v2) rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact ⟨hp₂.1.1.1.1, hp₂.1.1.1.2.1⟩)
        (liftSessReE_pair_sessOK (ngT (.fst (.snd .v2)) rfl)
          (liftSessReE_pair_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (P := PsomeP) (Q := fun (ρ₂ : Env (parseOutT ℓ Pt :: .opt (parseOutT ℓ Pt) :: [dfRecvInT ℓ Pt])) (wv : List (BitVec 8)) => wv.length ≤ W_cap ∧ ((envHd (envTl (envTl ρ₂))).2.2.2 = true → wv.length ≤ L_honest ℓ) ∧ wv = (envHd (envTl (envTl ρ₂))).2.2.1) (.fst (.snd (.snd .v2))) rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact ⟨hp₂.1.1.1.2.2, hp₂.1.1.2, rfl⟩)
            (liftSessReE_pair_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (P := PsomeP) (Q := fun (ρ₂ : Env (parseOutT ℓ Pt :: .opt (parseOutT ℓ Pt) :: [dfRecvInT ℓ Pt])) d => d = (envHd (envTl (envTl ρ₂))).2.2.2) (.snd (.snd (.snd .v2))) rfl fun ρ₂ _ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); rfl)
              (liftSessReE_pair_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (P := PsomeP) (Q := fun ρ₂ par => parsedP (envTl (envTl ρ₂)) par) .v0 rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact hp₂.2)
                (fwdHonestCE_df_sessOK (A := A) (qc := qc) hw64 hw192 hℓ q q j W_cap hqFit hW100 (P := PsomeP)
                  (ng (scBase (.fst (.fst .v2))) rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact hp₂.1.1.1.1.1.1) (ngT (.fst (.snd .v2)) rfl)
                  (ng (.fst (.snd (.snd .v2))) rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact hp₂.1.1.1.2.2))))))).conseq
        (fun _ h => h) (fun ρ₂ _ _ h => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); rcases h with ⟨⟨hstS, hwf⟩, _, ⟨hwL, hdHon, hwEq⟩, hdEq, hpar, hhc⟩; exact ⟨hstS, hwf, hwL, fun hd => hdHon (hdEq.symm.trans hd), hpar.1, hpar.2.1, hpar.2.2.1, hpar.2.2.2.1, by rw [hwEq]; exact hpar.2.2.2.2, hhc⟩) (by linarith)
    exact (SessOK.bind hnewArg (singletonWk_renComp_sessOK (Pa := PaRecvNew q j W_cap) (Qa := fun _ out => dfRecvPost q j out)
      (P := fun ρn : Env (dfRecvNewInT ℓ Pt :: parseOutT ℓ Pt :: .opt (parseOutT ℓ Pt) :: [dfRecvInT ℓ Pt]) => PsomeP (envTl ρn) ∧ PaRecvNew q j W_cap (envHd ρn))
      (fwdRecvNewC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite qep q j W_cap Bkdec hq32 hj hqep hLhLe hWio hkdec) fun _ h => h.2)) <~
      (by dsimp only [Bbr, chalMax]; have : q * (150 * ℓ + 2 ^ 27) + q * (450 * ℓ + 2 ^ 30) = q * (600 * ℓ + 2 ^ 30 + 2 ^ 27) := (by ring); linarith)
  let Psame0 : Env (.nat :: parseOutT ℓ Pt :: .opt (parseOutT ℓ Pt) :: [dfRecvInT ℓ Pt]) → Prop := fun ρ₃ => PsomeP (envTl ρ₃) ∧ True
  have hsameBranch : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) Psame0
      (liftSessReC C K Dh encPt encT decT lam IDF hw0 (.bind (.ret (t := dfRecvSameInT ℓ Pt)
            (.pair (.fst .v3) (.pair (.fst (.snd .v3)) (.pair (.fst (.snd (.snd .v3))) (.pair (.snd (.snd (.snd .v3))) (.pair .v1 (.pair
                (fwdHonestCE C K Dh encPt encT decT lam q (scBase (.fst (.fst .v3))) (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))) .v0)))))))
          (renComp singletonWk (fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q)))) (fun _ out => dfRecvPost q j out) Bbr := by
    rw [liftSessReC_bind]
    have hsameArg : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) Psame0 (liftSessReE C K Dh encPt encT decT lam IDF hw0
          (.pair (.fst .v3) (.pair (.fst (.snd .v3)) (.pair (.fst (.snd (.snd .v3))) (.pair (.snd (.snd (.snd .v3))) (.pair .v1 (.pair
            (fwdHonestCE C K Dh encPt encT decT lam q (scBase (.fst (.fst .v3))) (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))) .v0)))))))
        (fun _ x => PaRecvSame q j W_cap x) (q * (150 * ℓ + 2 ^ 27)) :=
      (liftSessReE_pair_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (P := Psame0) (Q := fun _ st => Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q j) st ∧ RawSnapsWF st.1.2.2.2) (.fst .v3) rfl fun ρ₃ hp₃ _ => by rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩); exact ⟨hp₃.1.1.1.1.1, hp₃.1.1.1.1.2.1⟩)
        (liftSessReE_pair_sessOK (ngT (.fst (.snd .v3)) rfl)
          (liftSessReE_pair_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (P := Psame0) (Q := fun (ρ₃ : Env (.nat :: parseOutT ℓ Pt :: .opt (parseOutT ℓ Pt) :: [dfRecvInT ℓ Pt])) (wv : List (BitVec 8)) => wv.length ≤ W_cap ∧ ((envHd (envTl (envTl (envTl ρ₃)))).2.2.2 = true → wv.length ≤ L_honest ℓ) ∧ wv = (envHd (envTl (envTl (envTl ρ₃)))).2.2.1) (.fst (.snd (.snd .v3))) rfl fun ρ₃ hp₃ _ => by rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩); exact ⟨hp₃.1.1.1.1.2.2, hp₃.1.1.1.2, rfl⟩)
            (liftSessReE_pair_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (P := Psame0) (Q := fun (ρ₃ : Env (.nat :: parseOutT ℓ Pt :: .opt (parseOutT ℓ Pt) :: [dfRecvInT ℓ Pt])) d => d = (envHd (envTl (envTl (envTl ρ₃)))).2.2.2) (.snd (.snd (.snd .v3))) rfl fun ρ₃ _ _ => by rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩); rfl)
              (liftSessReE_pair_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (P := Psame0) (Q := fun ρ₃ par => parsedP (envTl (envTl (envTl ρ₃))) par) .v1 rfl fun ρ₃ hp₃ _ => by rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩); exact hp₃.1.2)
                (liftSessReE_pair_sessOK (fwdHonestCE_df_sessOK (A := A) (qc := qc) hw64 hw192 hℓ q q j W_cap hqFit hW100 (P := Psame0)
                    (ng (scBase (.fst (.fst .v3))) rfl fun ρ₃ hp₃ _ => by rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩); exact hp₃.1.1.1.1.1.1.1) (ngT (.fst (.snd .v3)) rfl)
                    (ng (.fst (.snd (.snd .v3))) rfl fun ρ₃ hp₃ _ => by rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩); exact hp₃.1.1.1.1.2.2))
                  (ngT .v0 rfl))))))).conseq
        (fun _ h => h) (fun ρ₃ _ _ h => by rcases ρ₃ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩); rcases h with ⟨⟨hstS, hwf⟩, _, ⟨hwL, hdHon, hwEq⟩, hdEq, hpar, hhc, _⟩; exact ⟨hstS, hwf, hwL, fun hd => hdHon (hdEq.symm.trans hd), hpar.1, hpar.2.1, hpar.2.2.1, hpar.2.2.2.1, by rw [hwEq]; exact hpar.2.2.2.2, hhc⟩) (by linarith)
    exact (SessOK.bind hsameArg (singletonWk_renComp_sessOK (Pa := PaRecvSame q j W_cap) (Qa := fun _ out => dfRecvPost q j out)
      (P := fun ρs : Env (dfRecvSameInT ℓ Pt :: .nat :: parseOutT ℓ Pt :: .opt (parseOutT ℓ Pt) :: [dfRecvInT ℓ Pt]) => Psame0 (envTl ρs) ∧ PaRecvSame q j W_cap (envHd ρs))
      (fwdRecvSameC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite qep q j W_cap Bkdec hq32 hj hqep hLhLe hWio hkdec) fun _ h => h.2)) <~
      (by dsimp only [Bbr, chalMax]; have : q * (150 * ℓ + 2 ^ 27) + q * (450 * ℓ + 2 ^ 30) = q * (600 * ℓ + 2 ^ 30 + 2 ^ 27) := (by ring); linarith)
  have hrefElse : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc)
      (fun ρ => P0 ρ ∧ (false = false → isDel0E.eval ρ = true → (w0E.eval ρ).length ≤ L_honest ℓ))
      (liftSessReC C K Dh encPt encT decT lam IDF hw0 (.bind (parseRecvAtomicC IDF idA idB (2 ^ 32) (.fst (.snd .v0)) (pGet (ssPq (scBase (.fst (.fst .v0)))) (.fst (.snd .v0))) w0E)
          (.caseOpt .v0 (.ret (fwdRejOutE C K Dh encPt encT decT lam (.fst .v1))) (.caseOpt (findChainIdxE (pGet (ssChains (scBase (.fst (.fst .v2)))) (.fst (.snd .v2))) (.fst (.snd (.snd .v0))))
              (.bind (.ret (t := dfRecvNewInT ℓ Pt) (.pair (.fst .v2) (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2))) (.pair (.snd (.snd (.snd .v2))) (.pair .v0 (fwdHonestCE C K Dh encPt encT decT lam q (scBase (.fst (.fst .v2))) (.fst (.snd .v2)) (.fst (.snd (.snd .v2))))))))))
                (renComp singletonWk (fwdRecvNewC C K idA idB Dh encPt encT decT lam qep q)))
              (.bind (.ret (t := dfRecvSameInT ℓ Pt) (.pair (.fst .v3) (.pair (.fst (.snd .v3)) (.pair (.fst (.snd (.snd .v3))) (.pair (.snd (.snd (.snd .v3))) (.pair .v1 (.pair (fwdHonestCE C K Dh encPt encT decT lam q (scBase (.fst (.fst .v3))) (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))) .v0)))))))
                (renComp singletonWk (fwdRecvSameC C K idA idB Dh encPt encT decT lam qep q)))))))
      (fun _ out => dfRecvPost q j out) (Bparse + (80000 + Bbr)) := by
    rw [liftSessReC_bind]
    have hcaseP := (liftSessReC_caseOpt_sessOK (Qa := fun ρ₁ parsed => parsedP (envTl ρ₁) parsed) (Q := fun _ out => dfRecvPost q j out)
      (ng (hw0 := hw0) (A := A) (qc := qc) (P := PparsedOpt) .v0 rfl fun ρ₁ hp₁ _ parsed hp => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2 parsed hp)
      ((ng (hw0 := hw0) (A := A) (qc := qc) (P := PparsedOpt) (fwdRejOutE C K Dh encPt encT decT lam (.fst .v1)) rfl fun ρ₁ hp₁ _ => by
        rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact ⟨trivial, sat_dfStepShp_succ_of_dfStepShpAmb (sat_dfStepShpAmb_of_dfStepShp hp₁.1.1.1), hp₁.1.1.2.1⟩) <~ (Nat.zero_le _))
      (liftSessReC_caseOpt_sessOK (a := .nat) (Qa := fun _ (_ : ℕ) => True) (Q := fun _ out => dfRecvPost q j out)
        ((findChainIdxE_sessOK (I := IDF) (A := A) (qc := qc) hw64 hw192 (P := PsomeP)
          (csE := pGet (ssChains (scBase (.fst (.fst .v2)))) (.fst (.snd .v2))) (rkE := .fst (.snd (.snd .v0))) (ngT _ rfl) (ngT _ rfl)).conseq
          (Q' := fun _ opt => ∀ ci : ℕ, opt = some ci → True) (B' := 80000) (fun _ h => h) (fun _ _ _ _ _ _ => trivial) (by omega))
        hnewBranch hsameBranch)) <~ (Nat.zero_add _).le
    exact (SessOK.bind hparseCall hcaseP).conseq (fun ρ ⟨hp, himp⟩ => by rcases ρ with (_ | ⟨_, _⟩); exact ⟨hp, himp rfl⟩) (fun _ _ _ h => h) le_rfl
  exact (liftSessReC_ite_u_sessOK
    (fwdRefuseE_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite q q j W_cap hqFit hncj3 hW100 (P := P0) (sE := scBase (.fst (.fst .v0))) (qBE := .fst (.snd .v0)) (wE := w0E) (isDelE := isDel0E)
      rfl rfl rfl rfl fun ρ hp => by rcases ρ with (_ | ⟨_, _⟩); exact ⟨hp.1.1.1.1, hp.2.2⟩)
    ((ng (hw0 := hw0) (A := A) (qc := qc) (P := fun ρ => P0 ρ ∧ (true = false → isDel0E.eval ρ = true → (w0E.eval ρ).length ≤ L_honest ℓ))
      (fwdNoneOutE C K Dh encPt encT decT lam (.fst .v0)) rfl fun ρ ⟨hp, _⟩ _ => by
        rcases ρ with (_ | ⟨_, _⟩); exact ⟨trivial, sat_dfStepShp_succ_of_dfStepShpAmb (sat_dfStepShpAmb_of_dfStepShp hp.1), hp.2.1⟩) <~ (Nat.zero_le _))
    hrefElse) <~
    (by dsimp only [Bbr, chalMax]
        have hqMul : q * (300 * ℓ + 2 ^ 28) + q * (600 * ℓ + 2 ^ 30 + 2 ^ 27) ≤ q * (900 * ℓ + 2 ^ 31) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left q (by have : (2 : ℕ) ^ 28 + 2 ^ 30 + 2 ^ 27 ≤ 2 ^ 31 := (by norm_num); linarith)
        have : (2 : ℕ) ^ 21 + 80000 + 2 ^ 22 ≤ 2 ^ 24 := (by norm_num); linarith)

/-! ### Phase Output Fit (`smRTFitsTS_df_recv_arm`), Halted Recv Arm, & Full `dfStepHaltedC_sessOK` -/

/-- `smRTFitsTS ℓ Pt (outerSessTS ℓ) inp (none, (rr?, none))` for any `rr?` satisfying
`Sat (aEnc ℓ Pt) (.opt recvResultT) ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) rr?`
at `ℓ < 10 ^ 6` and `j < q` (`2 * (q + 1) + 25002 < 2 ^ 32`). -/
theorem smRTFitsTS_df_recv_arm {ℓ q j : ℕ} {Pt : Type} [BitCodec Pt]
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) (inp : (SessG ℓ).Domain)
    (rr? : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).denote)
    (hrr : Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
      ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) rr?) :
    smRTFitsTS ℓ Pt (outerSessTS ℓ) inp (none, (rr?, none)) :=
  smRTFitsTS_of_arms_lt1M hℓ inp (none, (rr?, none))
    (by change ([false] : List Bool).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17; simp only [List.length_cons, List.length_nil]; omega)
    (encode_opt_recvResult_len_le (by dsimp only [natCap]; omega) rr? hrr)
    (by change ([false] : List Bool).length ≤ 2 ^ 25 + 8; simp only [List.length_cons, List.length_nil]; norm_num)

/-- **`SessOK` certificate for the halted `Deliver`/`Inject` (`Recv`) arm of `dfStepHaltedC`**
(`≤ outerSessXS ℓ n q = 940 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)`). -/
theorem dfStepHaltedC_recv_sessOK {ℓ w n qep₀ qep q k Bparse Bkdec : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep₀ q n) n) (hqep : Fits w (qep + 1))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hCapRecv : capTag .dl ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ij ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧
      capTag .df ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (hparse : ParseRecvDFSpec (hw0 := by omega) A qc idA idB (L_inj ℓ n) Bparse)
    (hkdec : KnownSeedDFSpec (hw0 := by omega) A qc idA idB q (25001 * q + 25000) (2 ^ 32) q (q - k) Bkdec)
    (hCryptoBnd : Bparse + Bkdec ≤ 1800 * L_inj ℓ n + 2 ^ 40 * (q + 2)) (inp : (SessG ℓ).Domain) :
    let Γ_recv : List (Ty (atomicSig ℓ Pt)) :=
      [dfRecvArgTH ℓ Pt, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env Γ_recv =>
        DFReach ℓ q k (envHd (envTl (envTl ρ))) ∧ (envHd ρ).2.1.length ≤ L_inj ℓ n)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by
              omega) (.bind (.ret (findRevHonestIdxE q
              (ssHonest (scBase (.fst (.fst (.var (.succ (.succ .zero)))))))
              (.fst (.var .zero))
              (.fst (.snd (.var .zero)))))
          (.bind (.bind (.ret (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero))))
              (wkTop1CompH (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q)))
            (.ret (.pair (smRRecvPackEH (.fst (.var .zero))) (.pair (.snd (.var .zero))
                  (.ite (.snd (.snd (.var (.succ (.succ .zero))))) (kemOnDeliverPostAtomicE q
                      (.fst (.var (.succ (.succ .zero))))
                      (.var (.succ .zero))
                      (.fst (.var .zero))
                      (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
                    (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))))))
      (fun _ v => DFReach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (outerSessXS ℓ n q) := by
  intro Γ_recv
  have hw0 : 0 < w := by omega
  let IDF := fig8SmIfaceDF ℓ Pt
  let j := q - k
  have hj : j < q := by dsimp only [j]; omega
  have hjEq : q - (k - 1) = j + 1 := by dsimp only [j]; omega
  have hq1Fit : Fits w (q + 1) := fits64 hw64 (by omega)
  have hLhLe : L_honest ℓ ≤ L_inj ℓ n := Nat.le_add_left _ _
  have hWio : Fits w (400 * L_inj ℓ n + 2 ^ 31) := fits_of_le_outerSessXS hw64 hℓ hW (by
    dsimp only [L_inj, L_honest, outerSessXS]; have : n / 9 ≤ n := Nat.div_le_self n 9
    have : 2400 * ℓ ≤ 2 ^ 20 * ℓ := Nat.mul_le_mul_right ℓ (by norm_num)
    have : 400 * (2 : ℕ) ^ 22 + 2 ^ 31 ≤ 2 ^ 42 * 2 := by norm_num
    have : (2 : ℕ) ^ 42 * 2 ≤ 2 ^ 42 * (q + 2) := Nat.mul_le_mul_left (2 ^ 42) (Nat.le_add_left 2 q); linarith)
  have hW100 := fits_w100 hWio
  let P0 : Env Γ_recv → Prop := fun ρ => DFReach ℓ q k (envHd (envTl (envTl ρ))) ∧ (envHd ρ).2.1.length ≤ L_inj ℓ n
  have hfind := findRevHonestIdxE_df_sessOK hw64 hw192 hℓ q q j (L_inj ℓ n) hq1Fit hW100 (A := A) (qc := qc) (P := P0)
    (honestE := ssHonest (scBase (.fst (.fst (.var (.succ (.succ .zero))))))) (qBE := .fst (.var .zero)) (wE := .fst (.snd (.var .zero))) rfl rfl rfl
    fun ρ ⟨hR, hwL⟩ => by dsimp only [Γ_recv] at ρ hR hwL; rcases ρ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact ⟨hR.1.1.1.1.2.2.2.2.1, hwL⟩
  let P1 : Env (.opt .nat :: Γ_recv) → Prop := fun ρ₁ => P0 (envTl ρ₁) ∧ True
  have hhookBind : SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P1
      (liftSessReC C K Dh encPt encT decT lam IDF hw0 (.bind (.ret (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero)))) (wkTop1CompH (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q))))
      (fun _ out => dfRecvPost q j out)
      (q * (900 * ℓ + 2 ^ 31) + 4117 * L_inj ℓ n + 120000 * ℓ + max (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)) (dfTightChalWeight w capTag .df) + Bparse + Bkdec + 2 ^ 40 + 2 ^ 24) := by
    rw [liftSessReC_bind]
    exact (SessOK.bind
      (ng (hw0 := hw0) (A := A) (qc := qc) (P := P1) (Q := fun _ (x : (dfRecvInT ℓ Pt).denote) => Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧ RawSnapsWF x.1.1.2.2.2 ∧ x.2.2.1.length ≤ L_inj ℓ n)
        (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero))) rfl fun ρ₁ hp₁ _ => by
          dsimp only [P1, P0, Γ_recv] at ρ₁ hp₁; rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩); exact ⟨hp₁.1.1.1.1, hp₁.1.1.2, hp₁.1.2⟩)
      (wkTop1CompH_sessOK (a := dfRecvInT ℓ Pt) (t := dfRecvOutT ℓ Pt) (Qa := fun _ out => dfRecvPost q j out)
        (Pa := fun x => Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q j) x.1 ∧ RawSnapsWF x.1.1.2.2.2 ∧ x.2.2.1.length ≤ L_inj ℓ n)
        (P := fun ρh : Env (dfRecvInT ℓ Pt :: .opt .nat :: Γ_recv) => P1 (envTl ρh) ∧ Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q j) (envHd ρh).1 ∧ RawSnapsWF (envHd ρh).1.1.2.2.2 ∧ (envHd ρh).2.2.1.length ≤ L_inj ℓ n)
        (dfRecvHookC_sessOK hw64 hw192 hPt hℓ idA idB capTag hcapTag A qc hSuite qep q j (L_inj ℓ n) Bparse Bkdec hq32 hj hqep hLhLe hWio hparse hkdec) fun _ h => h.2)) <~ (Nat.zero_add _).le
  let P2 : Env (dfRecvOutT ℓ Pt :: .opt .nat :: Γ_recv) → Prop := fun ρ₂ => P1 (envTl ρ₂) ∧ dfRecvPost q j (envHd ρ₂)
  have htrIte := (liftSessReE_ite_sessOK (Q := fun (_ : Env (dfRecvOutT ℓ Pt :: .opt .nat :: Γ_recv)) tr' => Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) tr')
    (ngT (hw0 := hw0) (A := A) (qc := qc) (P := P2) (.snd (.snd (.var (.succ (.succ .zero))))) rfl)
    ((kemOnDeliverPostAtomicE_df_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite q q j hq1Fit (P := P2)
      (qBE := .fst (.var (.succ (.succ .zero)))) (jOptE := .var (.succ .zero)) (rrOptE := .fst (.var .zero)) (trE := .snd (.var (.succ (.succ (.succ (.succ .zero))))))
      (ngT _ rfl) (ngT _ rfl) (ngT _ rfl) (ng _ rfl fun ρ₂ hp₂ _ => by dsimp only [P2, P1, P0, Γ_recv] at ρ₂ hp₂; rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩); exact hp₂.1.1.1.1.2)) <~ (by omega : _ ≤ 2 ^ 34))
    ((ng (hw0 := hw0) (A := A) (qc := qc) (P := P2) (.snd (.var (.succ (.succ (.succ (.succ .zero)))))) rfl fun ρ₂ hp₂ _ => by
      dsimp only [P2, P1, P0, Γ_recv] at ρ₂ hp₂; rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨hst, _⟩⟩⟩⟩⟩)
      exact sat_mono (aEnc ℓ Pt) (kemTrackT ℓ Pt) _ _ hst.2 (dfReachShp_mono (ℓ := ℓ) (q := q) (Pt := Pt) (Nat.le_succ j)).2 hp₂.1.1.1.1.2) <~ (Nat.zero_le _))) <~ (Nat.zero_add _).le
  have hpackAll := (liftSessReE_pair_sessOK
    (ng (hw0 := hw0) (A := A) (qc := qc) (P := P2) (Q := fun _ out1 => smRTFitsTS ℓ Pt (outerSessTS ℓ) inp out1) (smRRecvPackEH (.fst (.var .zero))) rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨out, _⟩); exact smRTFitsTS_df_recv_arm hℓ hq32 hj inp out.1 hp₂.2.1)
    (liftSessReE_pair_sessOK (ng (hw0 := hw0) (A := A) (qc := qc) (P := P2) (Q := fun _ df' => Sat (aEnc ℓ Pt) (dfStepT ℓ Pt) (dfStepShp ℓ q (j + 1)) df' ∧ RawSnapsWF df'.1.2.2.2) (.snd (.var .zero)) rfl fun ρ₂ hp₂ _ => by rcases ρ₂ with (_ | ⟨_, _⟩); exact ⟨hp₂.2.2.1, hp₂.2.2.2⟩) htrIte)).conseq
    (Q' := fun _ (v : _ × _) => DFReach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1) (B' := 2 ^ 34) (fun _ h => h)
    (fun _ _ _ ⟨hTS, ⟨hdfS, hwf⟩, htrS⟩ => ⟨⟨by dsimp only [dfReachShp]; rw [hjEq]; exact ⟨hdfS, htrS⟩, hwf⟩, hTS⟩) (by omega)
  rw [liftSessReC_bind, liftSessReC_bind]
  refine (SessOK.bind hfind (SessOK.bind hhookBind hpackAll)) <~ ?_
  have hchal1 : ∀ c : ℕ, c ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 → 68 * c + w + 6000 ≤ 136 * n + 3264 * ℓ + 2 ^ 32 := fun c hc => by
    have := Nat.mul_le_mul_left 68 hc; have : w + 6000 ≤ 6192 := (by omega); have : 68 * ((2 : ℕ) ^ 25 + 2 ^ 16) + 6192 ≤ 2 ^ 32 := (by norm_num); linarith
  have hchalMax : max (max (dfTightChalWeight w capTag .dl) (dfTightChalWeight w capTag .ij)) (dfTightChalWeight w capTag .df) ≤ 136 * n + 3264 * ℓ + 2 ^ 32 :=
    max_le (max_le (hchal1 _ hCapRecv.1) (hchal1 _ hCapRecv.2.1)) (hchal1 _ hCapRecv.2.2)
  have hqLoop : q * (150 * ℓ + 2 ^ 27) + q * (900 * ℓ + 2 ^ 31) ≤ 2 ^ 32 * (q + 2) := by
    rw [← Nat.mul_add]
    exact (Nat.mul_le_mul_left q (by have : 1050 * 10 ^ 6 + (2 : ℕ) ^ 27 + 2 ^ 31 ≤ 2 ^ 32 := (by norm_num); linarith : _ ≤ 2 ^ 32)).trans ((Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left (2 ^ 32) (Nat.le_add_right q 2)))
  have hLinj5917 : 5917 * L_inj ℓ n ≤ 658 * n + 35502 * ℓ + 5917 * 2 ^ 22 := by
    dsimp only [L_inj, L_honest]; have hdiv9 : 9 * (n / 9) ≤ n := Nat.mul_div_le n 9
    have : 5917 * (n / 9) ≤ 658 * n := (Nat.mul_le_mul_right (n / 9) (by norm_num : 5917 ≤ 9 * 658)).trans (by nlinarith)
    linarith
  have hℓTot : 35502 * ℓ + 120000 * ℓ + 3264 * ℓ ≤ 2 ^ 20 * ℓ := by have := Nat.mul_le_mul_right ℓ (by norm_num : 158766 ≤ (2 : ℕ) ^ 20); linarith
  have hcConst : (2 : ℕ) ^ 20 + 5917 * 2 ^ 22 + 2 ^ 32 + 2 ^ 40 + 2 ^ 24 + 2 ^ 34 ≤ 2 ^ 40 * 2 := by norm_num
  have hcQ : (2 : ℕ) ^ 40 * 2 ≤ 2 ^ 40 * (q + 2) := Nat.mul_le_mul_left (2 ^ 40) (Nat.le_add_left 2 q)
  have hqTot : 2 ^ 32 * (q + 2) + 2 ^ 40 * (q + 2) + 2 ^ 40 * (q + 2) ≤ 2 ^ 42 * (q + 2) := by
    have : 2 ^ 32 * (q + 2) + 2 ^ 40 * (q + 2) + 2 ^ 40 * (q + 2) = ((2 : ℕ) ^ 32 + 2 ^ 40 + 2 ^ 40) * (q + 2) := by ring
    rw [this]; exact Nat.mul_le_mul_right (q + 2) (by norm_num)
  dsimp only [outerSessXS]; linarith

/-- `SessOK` for `classifySmQEH (.var (.succ .zero))` on `Env [dfHaltedT ℓ Pt, smQT ℓ Pt]`:
`0` dynamic work, extracting `recvArg.2.1.length ≤ L_inj ℓ n` on the Deliver/Inject arm from
`Q_sess ℓ n inp`. -/
theorem classifySmQEH_df_sessOK {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))}
    {P : Env [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
    (inp : (SessG ℓ).Domain) (hqIn : Q_sess ℓ n inp)
    (hqEq : ∀ ρ, P ρ → envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 (classifySmQEH (.var (.succ .zero))))
      (fun _ cls =>
        (∀ sarg, cls = .inl sarg → True) ∧
        (∀ rhs, cls = .inr rhs →
          (∀ rarg : (dfRecvArgTH ℓ Pt).denote, rhs = .inl rarg → rarg.2.1.length ≤ L_inj ℓ n) ∧
          (∀ b : Bool, rhs = .inr b → True))) 0 :=
  noGrow_sessOK (classifySmQEH (.var (.succ .zero))) rfl fun ρ hp _ => by
    refine ⟨fun _ _ => trivial, fun rhs hrhs => ⟨fun rarg hrarg => ?_, fun _ _ => trivial⟩⟩
    have hq := hqEq ρ hp; rcases ρ with (_ | ⟨st, _ | ⟨qv, _⟩⟩); dsimp only [envHd, envTl, e2eSessionCodec] at hq; subst hq
    dsimp only [Q_sess] at hqIn
    rcases inp with ((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨p, c⟩) | ⟨p, c⟩) | _)
    · cases hrhs
    · cases hrhs
    · cases hrhs; cases hrarg
      have henc : (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hqIn
      simp only [List.length_cons, List.length_append] at henc
      have hcLen : (BitCodec.encode c).length = 9 * c.length + 1 := aEnc_bytes_length ℓ Pt 32 c
      dsimp only [Expr.eval, Env.get_cons_zero]
      exact ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)).trans (Nat.le_add_right _ _)
    · cases hrhs; cases hrarg
      have henc : (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ n := hqIn
      simp only [List.length_cons, List.length_append] at henc
      have hcLen : (BitCodec.encode c).length = 9 * c.length + 1 := aEnc_bytes_length ℓ Pt 32 c
      dsimp only [Expr.eval, Env.get_cons_zero]
      exact ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)).trans (Nat.le_add_right _ _)
    · cases hrhs; cases hrarg

/-- **Master per-step `SessOK` certificate for `dfStepHaltedC`** (`(v1SessionRedsHaltedClamped …).simDeliverForge.handle`):
for any `0 < k ≤ q` and `Q_sess ℓ n inp`, `dfStepHaltedC` transitions `DFReach ℓ q k` to
`DFReach ℓ q (k - 1)` with `smRTFitsTS ℓ Pt (outerSessTS ℓ) inp` in dynamic work
`≤ outerSessXS ℓ n q = 940 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)`. -/
theorem dfStepHaltedC_sessOK {ℓ w n qep₀ qep q k Bparse Bkdec : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep₀ q n) n) (hqep : Fits w (qep + 1))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hCapSend : capTag .tr ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ch ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hCapRecv : capTag .dl ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ij ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧
      capTag .df ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hCapCr : capTag .cr ≤ 2 ^ 28 * (q + 2)) (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (hMkPub : WireSnapMkPubDFSessOK C K Dh encPt encT decT lam w (by omega) A qc)
    (hparse : ParseRecvDFSpec (hw0 := by omega) A qc idA idB (L_inj ℓ n) Bparse)
    (hkdec : KnownSeedDFSpec (hw0 := by omega) A qc idA idB q (25001 * q + 25000) (2 ^ 32) q (q - k) Bkdec)
    (hCryptoBnd : Bparse + Bkdec ≤ 1800 * L_inj ℓ n + 2 ^ 40 * (q + 2))
    (inp : (SessG ℓ).Domain) (hqIn : Q_sess ℓ n inp) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] =>
        DFReach ℓ q k (envHd ρ) ∧ envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q))
      (fun _ v => DFReach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (outerSessXS ℓ n q) := by
  have hw0 : 0 < w := by omega
  let Ptop : Env [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop := fun ρ => DFReach ℓ q k (envHd ρ) ∧ envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp
  let Qout : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) (dfHaltedT ℓ Pt)).denote → Prop := fun v => DFReach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1
  dsimp only [dfStepHaltedC]
  let Prhs : Env [.sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop := fun ρ₁ =>
    Ptop (envTl ρ₁) ∧ ((∀ rarg : (dfRecvArgTH ℓ Pt).denote, envHd ρ₁ = .inl rarg → rarg.2.1.length ≤ L_inj ℓ n) ∧ (∀ b : Bool, envHd ρ₁ = .inr b → True))
  have hrhs := (liftSessReC_caseSum_qFree_sessOK (a := dfRecvArgTH ℓ Pt) (b := .bool)
    (Qa := fun _ (rarg : (dfRecvArgTH ℓ Pt).denote) => rarg.2.1.length ≤ L_inj ℓ n) (Qb := fun _ (_ : Bool) => True) (Q := fun _ v => Qout v) rfl
    (ng (hw0 := hw0) (A := A) (qc := qc) (P := Prhs) (.var .zero) rfl fun ρ₁ hp₁ _ => by rcases ρ₁ with (_ | ⟨_, _⟩); exact hp₁.2)
    ((dfStepHaltedC_recv_sessOK hw64 hw192 hPt hℓ hq32 hk0 hkq hW hqep idA idB capTag hcapTag hCapRecv A qc hSuite hparse hkdec hCryptoBnd inp).conseq
      (P' := fun ρ₂ : Env [dfRecvArgTH ℓ Pt, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] => Prhs (envTl ρ₂) ∧ (envHd ρ₂).2.1.length ≤ L_inj ℓ n)
      (fun ρ₂ hp₂ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact ⟨hp₂.1.1.1, hp₂.2⟩) (fun _ _ _ h => h) le_rfl)
    ((dfStepHaltedC_corr_sessOK hw64 hw192 hPt hℓ hq32 hk0 hkq idA idB qep capTag hcapTag hCapCr A qc hSuite inp).conseq
      (P' := fun ρ₂ : Env [.bool, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] => Prhs (envTl ρ₂) ∧ True) (B' := outerSessXS ℓ n q)
      (fun ρ₂ hp₂ => by rcases ρ₂ with (_ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩); exact hp₂.1.1.1) (fun _ _ _ h => h)
      (by dsimp only [outerSessXS]; have := Nat.mul_le_mul_right (q + 2) (by norm_num : 3 * (2 : ℕ) ^ 40 ≤ 2 ^ 42); linarith))) <~ (Nat.zero_add _).le
  exact (liftSessReC_caseSum_qFree_sessOK (a := dfSendArgTH ℓ Pt) (b := .sum (dfRecvArgTH ℓ Pt) .bool)
    (Qa := fun _ (_ : (dfSendArgTH ℓ Pt).denote) => True)
    (Qb := fun _ rhs => (∀ rarg : (dfRecvArgTH ℓ Pt).denote, rhs = .inl rarg → rarg.2.1.length ≤ L_inj ℓ n) ∧ (∀ b : Bool, rhs = .inr b → True))
    (Q := fun _ v => Qout v) rfl
    (classifySmQEH_df_sessOK (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (A := A) (qc := qc) hw0 inp hqIn (P := Ptop) fun _ h => h.2)
    ((dfStepHaltedC_send_sessOK hw64 hw192 hPt hℓ hq32 hk0 hkq (fits_mono (Nat.le_succ qep) hqep) idA idB capTag hcapTag hCapSend A qc hSuite hMkPub inp).conseq
      (P' := fun ρ₁ : Env [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] => Ptop (envTl ρ₁) ∧ True) (B' := outerSessXS ℓ n q)
      (fun ρ₁ hp₁ => by rcases ρ₁ with (_ | ⟨_, _ | ⟨_, _⟩⟩); exact hp₁.1.1) (fun _ _ _ h => h)
      (by dsimp only [outerSessXS]; have := Nat.mul_le_mul_right ℓ (by norm_num : (2 : ℕ) ^ 19 ≤ 2 ^ 20); have := Nat.mul_le_mul_right (q + 2) (by norm_num : (2 : ℕ) ^ 41 ≤ 2 ^ 42); linarith))
    hrhs) <~ (Nat.zero_add _).le

/-- `k < q` (`k + 1 → k`) specialization of `dfStepHaltedC_sessOK` matching `OuterSimPkg.of_sessOK`'s
`hHandle` field directly. -/
theorem dfStepHaltedC_sessOK_succ {ℓ w n qep₀ qep q k Bparse Bkdec : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk : k < q) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep₀ q n) n)
    (hqep : Fits w (qep + 1)) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hCapSend : capTag .tr ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ch ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hCapRecv : capTag .dl ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ij ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧
      capTag .df ≤ 2 * n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hCapCr : capTag .cr ≤ 2 ^ 28 * (q + 2)) (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w (by omega))))
    (qc : QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (hMkPub : WireSnapMkPubDFSessOK C K Dh encPt encT decT lam w (by omega) A qc)
    (hparse : ParseRecvDFSpec (hw0 := by omega) A qc idA idB (L_inj ℓ n) Bparse)
    (hkdec : KnownSeedDFSpec (hw0 := by omega) A qc idA idB q (25001 * q + 25000) (2 ^ 32) q (q - (k + 1)) Bkdec)
    (hCryptoBnd : Bparse + Bkdec ≤ 1800 * L_inj ℓ n + 2 ^ 40 * (q + 2))
    (inp : (SessG ℓ).Domain) (hqIn : Q_sess ℓ n inp) :
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) (by omega) qc)
      (fun ρ : Env [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] =>
        DFReach ℓ q (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = (e2eSessionCodec ℓ Pt).qenc inp)
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) (by omega)
        (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q))
      (fun _ v => DFReach ℓ q k v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (outerSessXS ℓ n q) :=
  dfStepHaltedC_sessOK (k := k + 1) hw64 hw192 hPt hℓ hq32 (Nat.succ_pos k) (Nat.succ_le_of_lt hk)
    hW hqep idA idB capTag hcapTag hCapSend hCapRecv hCapCr A qc hSuite hMkPub hparse hkdec
    hCryptoBnd inp hqIn

end BranchesAndFullStep

end Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKRecv
