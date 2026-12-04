/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFReachWFFs  -- proof-setup: allow-public-import re-exports OuterDFMultiFsCoreFit, DslRedWFit, and OuterDFDslFitHoles
import Computational.Proofs.WordRAM.Session.OuterDFReachWFRouter
import Computational.Proofs.WordRAM.Session.OuterDFReachWFSem
import Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.OuterDFCongrW
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperTMinusSim
import Computational.Proofs.ReductionDsl.SM.DeliverForgeShifted
import Computational.Proofs.ReductionDsl.SM.DeliverForge
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.ReductionDsl.SM.Engine
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsEval
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesAdapters

/-!
# Unconditional Stage-2 Multi-Session FS-AEAD `DslRedWFit` & `OuterDFDslFitHoles` (`OuterDFReachWFFsCore`)

**Not trusted.** Discharges `OuterDFMultiFsCoreFit` (`b1_fit`, `b2_fit`, `unshifted_fit`,
`bucket_fit`) unconditionally under the standard WordRAM Session hypotheses (`RAMWordWindow`,
`hq32`, `RAMWidthOK`, `hPt`), yielding unconditional `v1SessionRedsHaltedClamped_B_fs_dslRedWFit`,
`v1SessionRedsHaltedClamped_B_fs_u_dslRedWFit`, and `v1SessionRedsHaltedClamped_outerDFDslFitHoles`
(closing all 10 fields of `OuterDFDslFitHoles` with zero residual hypotheses):

* **§1 Guarded multi-session router challenger & `compileFsMultiDFAtomic` combinator**: connects
  `OuterDFReachWFRouter.routerQueryMacro_step_raw` and `sharedWF_fs` to `MultiFsAnsWF` via
  `routerGuardedImpl`, reducing `DslRedWFit` on `compileFsMultiDFAtomic` to challenger-free
  `MemWFRed` on shallow multi-session programs.
* **§2 Challenger-free `MemWFRun` step invariant for costed multi-session SM engine & hooks**:
  proves `MultiHooksOk` for both `hooksFSMultiC` and `hooksFSMultiDFBucketPaperModeC` and steps
  `MultiGsInv` across `redFSAuthDFShiftedPaperMultiGenProg`, `redFSAuthDFPaperMultiProg`, and
  `redFSAuthDFPaperMultiBucketModeProg`.
* **§3 Unconditional `outerDFMultiFsCoreFit` & `v1SessionRedsHaltedClamped_outerDFDslFitHoles`**.
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface GameCodec CostedReduction handlerImpl
  FSAEADTag atomicFig8Ops atomicSamplers fsaeadHeaderIface fig8SmCodecDF
  lpubV lpubOfV lctV lctOfV fsSendStV fsSendStOfV fsRrEnc fsRrDec)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun CKASort CKAOp CKASamp ckaSig ckaOps ckaSchemeOps ckaPsDec ckaSMCodec
  ckaSMCodecDF)
open CryptoGames.PRFPRNG (prngSig prngOps prngSMCodecDF FSHdrTag fsaeadHeaderAdIface)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState ReceiveResult)
open CryptoGames.SM (RecvResult smRrDec partyDec pGet pSet posEpoch posIdx)
open CryptoGames.SM.Engine (Policy ConfigEC HooksC vpMk vpId vpRoot vpVS vpVR vpΓ vpTcur
  vpTcurNat vpSetVS vpSetVR cRecPos cRecMsg cRecCt cGsTy cGsMk cGsSt cGsB cGsWin cGsEpoch cGsIdx
  cGsTL cGsTrans cGsChall cGsComp cGsMaxAcc cGsLeaks cGsCorrs cGsSetWin cGsSetStP cGsInitE esTy
  esG esH esAbort esMk esSetG esSetH esSetAbort mkPartiesE realPartyE modeCfgEC cSafeChE cLeakE
  cEpMgmtE cRecordE cInTransitE cDeleteE cAcceptE cAfterCorrE vSendStep1C vSendC vRecvStep1C vRecvC
  commitEC transmitEC challEC deliverEC injectEC corrECPaper implECPaper implECDFPaper
  deliverForgeEC cAfterCorrShiftedE injectECB1 deliverForgeECB1 injectECGen deliverForgeECGen
  corrECShiftedPaper implECShiftedPaperGen implECDFShiftedPaperGen)
open CryptoGames.SM.Construction (Header Mode bucketParPaperAuthCfgEC fsaeadMultiHeaderAdIface fsMultiVpTy fsMultiHsTy
  fsMultiEsTy fsMultiDFBucketHsTy fsMultiDFBucketEsTy fsMultiDFBucketRedEsTy rangeListC
  rangeListC_eval foldr_update_apply unliftMultiEntryE unliftMultiVRE fsMultiStartSendC
  fsMultiStartRecvC fsMultiFsSendC fsMultiFsRecvC fsMultiCommitC fsMultiRevealC hooksFSMultiC
  initFSMultiEStateC redFSAuthDFPaperMultiProg unliftMultiDFEntryE unliftMultiDFVRE
  fsMultiDFBucketFsSendC fsMultiDFBucketCommitC fsMultiDFBucketRevealC
  fsMultiDFBucketPaperStartSendC fsMultiDFBucketPaperStartRecvC
  fsMultiDFBucketPaperMainStartRecvC fsMultiDFBucketPaperModeStartRecvC
  fsMultiDFBucketPaperFsRecvC fsMultiDFBucketForgedHdrRevealC fsMultiDFBucketModeRevealC
  hooksFSMultiDFBucketPaperModeC initFSMultiDFBucketPaperEStateC bucketModeHandleDFPaperC
  redFSAuthDFPaperMultiBucketModeProg redFSAuthDFPaperMultiBucketModeProgGen)
open CryptoGames.Ratchet (rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32 lPubOf)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (FsG Fig8DFG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)

namespace Computational.Proofs.WordRAM.Session.OuterDFReachWFFsCore

open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxRed
  compilePureAuxComp_queries_le)
open Computational.Proofs.ReductionDsl.Fig8Atomic (dhSchemeFb fsAtomicB RSReachB)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (lpubOfV_lpubV lpubV_lpubOfV lctOfV_lctV
  lctV_lctOfV fsSendStOfV_fsSendStV fsSendStV_fsSendStOfV fsRecvStOfV_fsRecvStV
  fsRecvStV_fsRecvStOfV fsRrDec_fsRrEnc)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  redFSAuthDFShiftedPaperMultiGenProg redFSAuthDFShiftedPaperMultiProg
  redFSAuthDFShiftedDir2PaperMultiProg)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaDFToFig8Adapters)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (envId1 envFst2 evalEnvMap
  substQueryComp_eval substQueryRed stateT_run_lift comp_renameM_queries routerStTy
  initRouterStExpr routerQueryMacro toFsTag fsaeadMultiAtomicIface fsMultiPureAuxBundle
  compileFsMultiDFAtomic)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsEval (dslRouterImpl)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (ckaCoinBranchDFRed)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrOfQ fsHdrAnsBack)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fsAnsCap sharedWF_fs sharedWF_df
  sharedWF_df_dflt sessQueryMaxF8 sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (ImplWFit WFits)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit OuterDFDslFitHoles)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec (dfQueryFit optRsSkipCount
  sharedWF_df_default sharedWF_df_tr_of_len sharedWF_df_ch_of_fs_len
  sharedWF_df_dl_some sharedWF_df_ij_some sharedWF_df_df_some sharedWF_df_cr_some)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFSem (support_simulateQ_implWFit
  dfQueryFit_dl_ser_le dfQueryFit_ij_ser_le dfQueryFit_df_ser_le
  encode_some_msg_len_of_lPubOf encode_some_lct_len_of_ser_le encode_some_default_lct_le
  fsAtomicB_send_wf_bounds fsAtomicB_receive_wf_bounds)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFRouter (RouterStInv RouterRawAns
  routerQueryMacro_eval_same routerQueryMacro_step_raw)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFFs (OuterDFMultiFsCoreFit
  dslRedWFit_ckaCoinBranchDFRed dslRedWFit_compilePureAuxRed_fsMulti
  dslRedWFit_compileFsMultiDFAtomic_of_subst
  v1SessionRedsHaltedClamped_B_fs_dslRedWFit_of_core
  v1SessionRedsHaltedClamped_B_fs_u_dslRedWFit_of_core
  v1SessionRedsHaltedClamped_outerDFDslFitHoles_of_core)

/-! ## 1. Guarded Multi-Session Router Challenger & `compileFsMultiDFAtomic` Combinator -/

section RouterBridge

/-- Multi-session FS-AEAD answer predicate guaranteed by `dslRouterImpl` + `sharedWF_fs`. -/
def MultiFsAnsWF {Pt : Type} (ℓ n : ℕ) :
    (fq : (FsG Pt ℓ).Domain) → (FsG Pt ℓ).Range fq → Prop
  | .inl (.inl (.inl (.inl (.inl _)))), ans =>
      ∀ e, ans = some e → e.1 < 2 ^ 60 ∧ (BitCodec.encode (some e)).length ≤ 48 * ℓ + 2 ^ 25
  | .inl (.inl (.inl (.inl (.inr _)))), ans =>
      ∀ e, ans = some e → e.1 < 2 ^ 60 ∧ (BitCodec.encode (some e)).length ≤ 48 * ℓ + 2 ^ 25
  | .inl (.inl (.inl (.inr ()))), ans =>
      ∀ ss, ans = some ss → ss.lastIndex < 2 ^ 60
  | .inl (.inl (.inr ())), _ => True
  | .inl (.inr (_, eIn)), ans =>
      9 * eIn.2.1.1.length ≤ sessQueryMaxF8 ℓ n →
      ∀ i optPm, ans = some (.accepted i optPm) → i < 2 ^ 60 ∧
        (∀ pm, optPm = some pm → (BitCodec.encode (some pm)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
  | .inr (_, eIn), ans =>
      9 * eIn.2.1.1.length ≤ sessQueryMaxF8 ℓ n →
      ∀ i optPm, ans = some (.accepted i optPm) → i < 2 ^ 60 ∧
        (∀ pm, optPm = some pm → (BitCodec.encode (some pm)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)

private def fsRangeDefault {Pt : Type} {ℓ : ℕ} :
    (fq : (FsG Pt ℓ).Domain) → (FsG Pt ℓ).Range fq
  | .inl (.inl (.inl (.inl (.inl _)))) => none
  | .inl (.inl (.inl (.inl (.inr _)))) => none
  | .inl (.inl (.inl (.inr ()))) => none
  | .inl (.inl (.inr ())) => none
  | .inl (.inr _) => none
  | .inr _ => none

private theorem multiFsAnsWF_default {Pt : Type} (ℓ n : ℕ) (fq : (FsG Pt ℓ).Domain) :
    MultiFsAnsWF ℓ n fq (fsRangeDefault fq) := by
  rcases fq with (((((_ | _) | ⟨⟩) | ⟨⟩) | _) | _)
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · exact trivial
  · intro _ _ _ h; cases h
  · intro _ _ _ h; cases h

/-- Any external `sharedWF_fs` answer on session `sIdx = j` satisfies `MultiFsAnsWF`. -/
private theorem sharedWF_fs_imp_multiFsAnsWF {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    {ℓ w n q : ℕ} {fq : (FsG Pt ℓ).Domain} {ans : (FsG Pt ℓ).Range fq} (hFs : sharedWF_fs Pt ℓ w n q fq ans) :
    MultiFsAnsWF ℓ n fq ans := by
  have h58_60 : (2 : ℕ) ^ 58 < 2 ^ 60 := Nat.pow_lt_pow_right (by decide) (by decide)
  rcases fq with (((((⟨hdr, pub, m⟩ | ⟨hdr, ⟨pub0, m0⟩, ⟨pub1, m1⟩⟩) | ⟨⟩) | ⟨⟩) |
    ⟨hdr, eIn⟩) | ⟨hdr, eIn⟩)
  · intro e he; subst he
    have hLen := hFs.2.1
    dsimp only [fsHdrOfQ, fsAnsCap] at hLen
    have hFs' := hFs
    rw [show (pub, m) = (lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV pub), m) from by simp] at hFs'
    have hNat := hFs'.2.2 .tr (hdr, (lpubV pub, m)) rfl
    dsimp only [fsHdrAnsBack, Option.map, lctV, NatLeavesLt] at hNat
    exact ⟨lt_trans hNat.1 h58_60, hLen⟩
  · intro e he; subst he
    have hLen := hFs.2.1
    dsimp only [fsHdrOfQ, fsAnsCap] at hLen
    have hFs' := hFs
    rw [show ((pub0, m0), (pub1, m1)) = ((lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV pub0), m0),
       (lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV pub1), m1)) from by simp] at hFs'
    have hNat := hFs'.2.2 .ch (hdr, ((lpubV pub0, m0), (lpubV pub1, m1))) rfl
    dsimp only [fsHdrAnsBack, Option.map, lctV, NatLeavesLt] at hNat
    exact ⟨lt_trans hNat.1 h58_60, hLen⟩
  · intro ss hss; subst hss
    have hNat := hFs.2.2 .cs () rfl
    dsimp only [fsHdrAnsBack, Option.map, fsSendStV, NatLeavesLt] at hNat
    exact lt_trans hNat.2 h58_60
  · exact trivial
  · intro _ i optPm hacc; subst hacc
    have hLen := hFs.2.1
    dsimp only [fsHdrOfQ, fsAnsCap] at hLen
    have hFs' := hFs
    rw [show eIn = lctOfV (ℓ := ℓ) (Pt := Pt) (lctV eIn) from by simp] at hFs'
    have hNat := hFs'.2.2 .dl (hdr, lctV eIn) rfl
    dsimp only [fsHdrAnsBack, Option.map, fsRrEnc, NatLeavesLt] at hNat
    refine ⟨lt_trans hNat.1 h58_60, fun pm hpm => ?_⟩
    subst hpm
    change (true :: (true :: (BitCodec.encode i ++ BitCodec.encode (some pm)))).length ≤ _ at hLen
    simp only [List.length_cons, List.length_append] at hLen
    omega
  · intro _ i optPm hacc; subst hacc
    have hLen := hFs.2.1
    dsimp only [fsHdrOfQ, fsAnsCap] at hLen
    have hFs' := hFs
    rw [show eIn = lctOfV (ℓ := ℓ) (Pt := Pt) (lctV eIn) from by simp] at hFs'
    have hNat := hFs'.2.2 .ij (hdr, lctV eIn) rfl
    dsimp only [fsHdrAnsBack, Option.map, fsRrEnc, NatLeavesLt] at hNat
    refine ⟨lt_trans hNat.1 h58_60, fun pm hpm => ?_⟩
    subst hpm
    change (true :: (true :: (BitCodec.encode i ++ BitCodec.encode (some pm)))).length ≤ _ at hLen
    simp only [List.length_cons, List.length_append] at hLen
    omega

/-- One query to `dslRouterImpl` simulated against an `ImplWFit (sharedWF_fs Pt ℓ w n q)` challenger
produces a `MultiFsAnsWF` answer and advances `RouterStInv` from `u` to `u + 1`. -/
private theorem dslRouterImpl_step_wfit {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (stage la : Bool) (j qR sIdx : ℕ) (fq : (FsG Pt ℓ).Domain)
    {σ : Type} {impl : QueryImpl (unifSpec + FsG Pt ℓ) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit (sharedWF_fs Pt ℓ w n q) impl Inv) {u : ℕ} (hu60 : (u + 1) * (maxForwardJumps + 1) < 2 ^ 60)
    {rSt : (routerStTy ℓ Pt).denote} (hrSt : RouterStInv ℓ Pt u rSt) {s : σ} (hs : Inv s)
    {out : ((FsG Pt ℓ).Range fq × (routerStTy ℓ Pt).denote) × σ} (hout : out ∈ support ((simulateQ impl
      ((dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR (.inr ⟨sIdx, fq⟩)).run rSt)).run s)) :
    MultiFsAnsWF ℓ n fq out.1.1 ∧ RouterStInv ℓ Pt (u + 1) out.1.2 ∧ Inv out.2 := by
  have hu1_60 : u + 1 < 2 ^ 60 := by
    have hpos : 1 ≤ maxForwardJumps + 1 := Nat.succ_pos _
    have hmul := Nat.mul_le_mul_left (u + 1) hpos
    rw [Nat.mul_one] at hmul
    exact lt_of_le_of_lt hmul hu60
  by_cases hEq : sIdx = j
  · subst sIdx
    have hSame : ∀ (fq0 : (FsG Pt ℓ).Domain), (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR
          (.inr ⟨j, fq0⟩)).run rSt =
        (query (spec := unifSpec + FsG Pt ℓ) (.inr fq0) >>= fun res => pure (res, rSt)) := by
      intro fq0
      rcases fq0 with (((((⟨hdr, pub, m⟩ | ⟨hdr, ⟨pub0, m0⟩, ⟨pub1, m1⟩⟩) | ⟨⟩) | ⟨⟩) |
        ⟨hdr, c⟩) | ⟨hdr, c⟩)
      · dsimp only [dslRouterImpl, FsG, StateT.run_mk]
        erw [routerQueryMacro_eval_same]
        dsimp only [toFsTag, fsaeadHeaderIface]
        rw [lpubOfV_lpubV]
        simp only [map_bind, bind_map_left, map_pure]
        refine bind_congr fun res => ?_
        cases res <;> simp [Prod.map, lctOfV_lctV]
      · dsimp only [dslRouterImpl, FsG, StateT.run_mk]
        erw [routerQueryMacro_eval_same]
        dsimp only [toFsTag, fsaeadHeaderIface]
        rw [lpubOfV_lpubV, lpubOfV_lpubV]
        simp only [map_bind, bind_map_left, map_pure]
        refine bind_congr fun res => ?_
        cases res <;> simp [Prod.map, lctOfV_lctV]
      · dsimp only [dslRouterImpl, FsG, StateT.run_mk]
        erw [routerQueryMacro_eval_same]
        dsimp only [toFsTag, fsaeadHeaderIface]
        simp only [map_bind, bind_map_left, map_pure]
        refine bind_congr fun res => ?_
        cases res <;> simp [Prod.map, fsSendStOfV_fsSendStV]
      · dsimp only [dslRouterImpl, FsG, StateT.run_mk]
        erw [routerQueryMacro_eval_same]
        dsimp only [toFsTag, fsaeadHeaderIface]
        simp only [map_bind, bind_map_left, map_pure]
        refine bind_congr fun res => ?_
        rcases res with _ | ⟨_, _⟩ <;>
          simp [Prod.map, fsSendStOfV_fsSendStV, fsRecvStOfV_fsRecvStV]
      · dsimp only [dslRouterImpl, FsG, StateT.run_mk]
        erw [routerQueryMacro_eval_same]
        dsimp only [toFsTag, fsaeadHeaderIface]
        rw [lctOfV_lctV]
        simp only [map_bind, bind_map_left, map_pure]
        refine bind_congr fun res => ?_
        rcases res with _ | val
        · rfl
        · simp only [Prod.map, Option.map, id_eq]
          rw [fsRrDec_fsRrEnc _ _
            (fun (pm : LibsignalMsgPublicPart × Plain ℓ) => by rcases pm with ⟨_, _⟩; simp)]; rfl
      · dsimp only [dslRouterImpl, FsG, StateT.run_mk]
        erw [routerQueryMacro_eval_same]
        dsimp only [toFsTag, fsaeadHeaderIface]
        rw [lctOfV_lctV]
        simp only [map_bind, bind_map_left, map_pure]
        refine bind_congr fun res => ?_
        rcases res with _ | val
        · rfl
        · simp only [Prod.map, Option.map, id_eq]
          rw [fsRrDec_fsRrEnc _ _
            (fun (pm : LibsignalMsgPublicPart × Plain ℓ) => by rcases pm with ⟨_, _⟩; simp)]; rfl
    erw [hSame fq, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hout
    obtain ⟨⟨ans, s'⟩, hans, hPure⟩ := hout
    erw [simulateQ_query] at hans
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map] at hans
    erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hPure
    subst hPure
    obtain ⟨hFs, hs'⟩ := hFit.chal_fit fq s hs (ans, s') hans
    exact ⟨sharedWF_fs_imp_multiFsAnsWF hFs, hrSt.mono (Nat.le_succ u), hs'⟩
  · obtain ⟨hout1, hs'⟩ := support_simulateQ_implWFit hFit _ s hs out hout
    suffices ∀ (fq0 : (FsG Pt ℓ).Domain) (o0 : (FsG Pt ℓ).Range fq0 × (routerStTy ℓ Pt).denote),
        o0 ∈ support ((dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR (.inr ⟨sIdx, fq0⟩)).run rSt) →
        MultiFsAnsWF ℓ n fq0 o0.1 ∧ RouterStInv ℓ Pt (u + 1) o0.2 from
      ⟨(this fq out.1 hout1).1, (this fq out.1 hout1).2, hs'⟩
    intro fq0 o0 ho0
    rcases fq0 with (((((⟨hdr, pub, m⟩ | ⟨hdr, ⟨pub0, m0⟩, ⟨pub1, m1⟩⟩) | ⟨⟩) | ⟨⟩) |
      ⟨hdr, c⟩) | ⟨hdr, c⟩)
    · dsimp only [dslRouterImpl, FsG, StateT.run_mk] at ho0
      erw [support_map, Set.mem_image] at ho0
      obtain ⟨⟨optCv, rSt'⟩, hy, hEqOut⟩ := ho0
      obtain ⟨hR', hRaw⟩ := routerQueryMacro_step_raw C Dh encPt encT idOf lam stage la j qR sIdx u
        hEq .tr (hdr, (lpubV pub, m)) hrSt hy
      dsimp only [toFsTag, RouterRawAns] at hRaw
      rw [← hEqOut]
      refine ⟨fun e he => ?_, hR'⟩
      cases optCv with
      | none => cases he
      | some cv =>
        dsimp only [Prod.map, Option.map] at he
        injection he with he; subst he
        obtain ⟨hIdx, hSer⟩ := hRaw cv rfl
        have hIdx60 : (lctOfV (ℓ := ℓ) (Pt := Pt) cv).1 < 2 ^ 60 := lt_of_le_of_lt hIdx hu1_60
        exact ⟨hIdx60, encode_some_lct_len_of_ser_le hIdx60 hSer⟩
    · dsimp only [dslRouterImpl, FsG, StateT.run_mk] at ho0
      erw [support_map, Set.mem_image] at ho0
      obtain ⟨⟨optCv, rSt'⟩, hy, hEqOut⟩ := ho0
      obtain ⟨hR', hRaw⟩ := routerQueryMacro_step_raw C Dh encPt encT idOf lam stage la j qR sIdx u
        hEq .ch (hdr, ((lpubV pub0, m0), (lpubV pub1, m1))) hrSt hy
      dsimp only [toFsTag, RouterRawAns] at hRaw
      rw [← hEqOut]
      refine ⟨fun e he => ?_, hR'⟩
      cases optCv with
      | none => cases he
      | some cv =>
        dsimp only [Prod.map, Option.map] at he
        injection he with he; subst he
        obtain ⟨hIdx, hSer⟩ := hRaw cv rfl
        have hIdx60 : (lctOfV (ℓ := ℓ) (Pt := Pt) cv).1 < 2 ^ 60 := lt_of_le_of_lt hIdx hu1_60
        exact ⟨hIdx60, encode_some_lct_len_of_ser_le hIdx60 hSer⟩
    · dsimp only [dslRouterImpl, FsG, StateT.run_mk] at ho0
      erw [support_map, Set.mem_image] at ho0
      obtain ⟨⟨optSv, rSt'⟩, hy, hEqOut⟩ := ho0
      obtain ⟨hR', hRaw⟩ := routerQueryMacro_step_raw C Dh encPt encT idOf lam stage la j qR sIdx u
        hEq .cs () hrSt hy
      dsimp only [toFsTag, RouterRawAns] at hRaw
      rw [← hEqOut]
      refine ⟨fun ss hss => ?_, hR'⟩
      cases optSv with
      | none => cases hss
      | some sv =>
        dsimp only [Prod.map, Option.map] at hss
        injection hss with hss; subst hss
        exact lt_of_le_of_lt (hRaw sv rfl) (lt_of_lt_of_le (Nat.lt_succ_self u) (Nat.le_of_lt hu1_60))
    · dsimp only [dslRouterImpl, FsG, StateT.run_mk] at ho0
      erw [support_map, Set.mem_image] at ho0
      obtain ⟨⟨optSR, rSt'⟩, hy, hEqOut⟩ := ho0
      obtain ⟨hR', _⟩ := routerQueryMacro_step_raw C Dh encPt encT idOf lam stage la j qR sIdx u hEq .cr () hrSt hy
      rw [← hEqOut]; exact ⟨trivial, hR'⟩
    · dsimp only [dslRouterImpl, FsG, StateT.run_mk] at ho0
      erw [support_map, Set.mem_image] at ho0
      obtain ⟨⟨optRr, rSt'⟩, hy, hEqOut⟩ := ho0
      obtain ⟨hR', hRaw⟩ := routerQueryMacro_step_raw C Dh encPt encT idOf lam stage la j qR sIdx u
        hEq .dl (hdr, lctV c) hrSt hy
      dsimp only [toFsTag, RouterRawAns] at hRaw
      rw [← hEqOut]
      refine ⟨fun hser i optPm hacc => ?_, hR'⟩
      dsimp only [Prod.map] at hacc
      obtain ⟨hi, hPub⟩ := hRaw i optPm hacc
      refine ⟨lt_of_le_of_lt hi hu60, fun pm hpm => ?_⟩
      have hp := hPub pm hpm
      rw [lctOfV_lctV] at hp
      rcases pm with ⟨pub, m⟩
      dsimp only at hp
      exact encode_some_msg_len_of_lPubOf m hp hser
    · dsimp only [dslRouterImpl, FsG, StateT.run_mk] at ho0
      erw [support_map, Set.mem_image] at ho0
      obtain ⟨⟨optRr, rSt'⟩, hy, hEqOut⟩ := ho0
      obtain ⟨hR', hRaw⟩ := routerQueryMacro_step_raw C Dh encPt encT idOf lam stage la j qR sIdx u
        hEq .ij (hdr, lctV c) hrSt hy
      dsimp only [toFsTag, RouterRawAns] at hRaw
      rw [← hEqOut]
      refine ⟨fun hser i optPm hacc => ?_, hR'⟩
      dsimp only [Prod.map] at hacc
      obtain ⟨hi, hPub⟩ := hRaw i optPm hacc
      refine ⟨lt_of_le_of_lt hi hu60, fun pm hpm => ?_⟩
      have hp := hPub pm hpm
      rw [lctOfV_lctV] at hp
      rcases pm with ⟨pub, m⟩
      dsimp only at hp
      exact encode_some_msg_len_of_lPubOf m hp hser

/-- Guarded stateful multi-session challenger composing `dslRouterImpl` with `impl` up to `2 * q`
queries (returning `none` past `2 * q`), satisfying `ImplWFit MultiFsAnsWF`. -/
private noncomputable def routerGuardedImpl {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (stage la : Bool) (j qR q : ℕ) {σ : Type}
    (impl : QueryImpl (unifSpec + FsG Pt ℓ) (StateT σ ProbComp)) :
    QueryImpl (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ))
      (StateT (((routerStTy ℓ Pt).denote × ℕ) × σ) ProbComp)
  | .inl u => StateT.mk fun ⟨ru, s⟩ =>
      (fun p => (p.1, (ru, p.2))) <$> (impl (.inl u)).run s
  | .inr ⟨sIdx, fq⟩ => StateT.mk fun ⟨⟨rSt, u⟩, s⟩ =>
      if u < 2 * q then
        (fun p => (p.1.1, ((p.1.2, u + 1), p.2))) <$>
          (simulateQ impl ((dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR
              (.inr ⟨sIdx, fq⟩)).run rSt)).run s
      else
        pure (fsRangeDefault fq, ((rSt, u), s))

private theorem routerGuardedImpl_wfit {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (stage la : Bool) (j qR : ℕ) {σ : Type}
    {impl : QueryImpl (unifSpec + FsG Pt ℓ) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit (sharedWF_fs Pt ℓ w n q) impl Inv) :
    ImplWFit (fun (⟨_, fq⟩ : (OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).Domain) ans =>
        MultiFsAnsWF ℓ n fq ans)
      (routerGuardedImpl C Dh encPt encT idOf lam stage la j qR q impl)
      (fun ⟨⟨rSt, u⟩, s⟩ => u ≤ 2 * q ∧ RouterStInv ℓ Pt u rSt ∧ Inv s) where
  coin_inv u := fun ⟨⟨rSt, cnt⟩, s⟩ ⟨hcnt, hrSt, hs⟩ p hp => by
    dsimp only [routerGuardedImpl, StateT.run_mk] at hp
    rw [support_map, Set.mem_image] at hp
    obtain ⟨q0, hq0, rfl⟩ := hp
    exact ⟨hcnt, hrSt, hFit.coin_inv u s hs q0 hq0⟩
  chal_fit := fun ⟨sIdx, fq⟩ ⟨⟨rSt, cnt⟩, s⟩ ⟨hcnt, hrSt, hs⟩ p hp => by
    dsimp only [routerGuardedImpl, StateT.run_mk] at hp
    split_ifs at hp with hlt
    · rw [support_map, Set.mem_image] at hp
      obtain ⟨out, hout, rfl⟩ := hp
      have hu60 : (cnt + 1) * (maxForwardJumps + 1) < 2 ^ 60 := by
        have hmj : maxForwardJumps = 25000 := rfl
        rw [hmj]
        have h1 : cnt + 1 ≤ 2 ^ 32 := by omega
        have h2 : (25001 : ℕ) ≤ 2 ^ 15 := by decide
        calc (cnt + 1) * 25001 ≤ 2 ^ 32 * 2 ^ 15 := Nat.mul_le_mul h1 h2
          _ < 2 ^ 60 := by decide
      obtain ⟨hM, hR', hs'⟩ := dslRouterImpl_step_wfit C Dh encPt encT idOf lam
        stage la j qR sIdx fq hFit hu60 hrSt hs hout
      exact ⟨hM, ⟨by omega, hR', hs'⟩⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨multiFsAnsWF_default ℓ n fq, ⟨hcnt, hrSt, hs⟩⟩

/-- Below the `2 * q` query ceiling, `routerGuardedImpl` agrees with `simulateQ impl ∘ dslRouterImpl`
and increments `u` by at most `b`. -/
private theorem support_simulateQ_routerGuardedImpl {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (stage la : Bool) (j qR q : ℕ) {σ α : Type}
    (impl : QueryImpl (unifSpec + FsG Pt ℓ) (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)) α) :
    ∀ {b u : ℕ}, oa.IsQueryBoundP (fun qy => qy.isRight = true) b → u + b ≤ 2 * q →
      ∀ (rSt : (routerStTy ℓ Pt).denote) (s : σ)
      {out : (α × (routerStTy ℓ Pt).denote) × σ},
      out ∈ support ((simulateQ impl
        ((simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR) oa).run rSt)).run s) →
      ∃ u', u' ≤ u + b ∧
        (out.1.1, ((out.1.2, u'), out.2)) ∈ support
          ((simulateQ (routerGuardedImpl C Dh encPt encT idOf lam stage la j qR q impl) oa).run
            ((rSt, u), s)) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro b u _ _ rSt s out hout
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout ⊢
    subst hout
    exact ⟨u, Nat.le_add_right u b, rfl⟩
  | query_bind qy k ih =>
    intro b u hb hub rSt s out hout
    rw [isQueryBoundP_query_bind_iff] at hb
    rcases qy with n | ⟨sIdx, fq⟩
    · have hkB : ∀ v, (k v).IsQueryBoundP (fun qy => qy.isRight = true) b := fun v => by
        simpa using hb.2 v
      have hInl : (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR (.inl n)).run rSt =
          ((fsaeadHeaderIface ℓ Pt).fwdU n >>= fun v => pure (v, rSt)) := StateT.run_lift _ _
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, hInl, bind_assoc, pure_bind] at hout
      erw [mem_support_bind_iff] at hout
      obtain ⟨⟨v, s1⟩, hv, hout⟩ := hout
      erw [simulateQ_query] at hv
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map] at hv
      obtain ⟨u', hu', hmem⟩ := ih v (hkB v) hub rSt s1 hout
      refine ⟨u', hu', ?_⟩
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      dsimp only [routerGuardedImpl, StateT.run_mk]
      simp only [bind_map_left, mem_support_bind_iff]
      exact ⟨(v, s1), hv, hmem⟩
    · have hbPos : 0 < b := hb.1.resolve_left (by simp)
      have hkB : ∀ v, (k v).IsQueryBoundP (fun qy => qy.isRight = true) (b - 1) := fun v => by simpa using hb.2 v
      have huLt : u < 2 * q := by omega
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, mem_support_bind_iff] at hout
      obtain ⟨⟨⟨ans, rSt1⟩, s1⟩, hstep, hout⟩ := hout
      have hub' : (u + 1) + (b - 1) ≤ 2 * q := by omega
      obtain ⟨u', hu', hmem⟩ := ih ans (hkB ans) hub' rSt1 s1 hout
      refine ⟨u', by omega, ?_⟩
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      dsimp only [routerGuardedImpl, StateT.run_mk]
      simp only [huLt, ↓reduceIte, bind_map_left, mem_support_bind_iff]
      exact ⟨((ans, rSt1), s1), hstep, hmem⟩

/-- Challenger-free well-formed execution trace predicate on `OracleComp (unifSpec + W) α`:
`MemWFRun WF_W oa x` holds iff `oa` can return `x` when uniform queries receive arbitrary coins
and `W` queries receive answers satisfying `WF_W`. -/
@[expose] def MemWFRun {ιW : Type} {W : OracleSpec ιW}
    (WF_W : ∀ t : W.Domain, W.Range t → Prop) {α : Type} (oa : OracleComp (unifSpec + W) α) (x : α) : Prop :=
  OracleComp.construct
    (C := fun _ => Prop)
    (fun a => x = a) (fun q _ r => match q with
      | .inl _ => ∃ u, r u
      | .inr t => ∃ y, WF_W t y ∧ r y)
    oa

@[simp] theorem memWFRun_pure {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} (a x : α) : MemWFRun WF_W (pure a) x ↔ x = a := by
  simp [MemWFRun]

@[simp] theorem memWFRun_coin_bind {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} (u : ℕ)
    (k : unifSpec.Range u → OracleComp (unifSpec + W) α) (x : α) :
    MemWFRun WF_W (liftM ((unifSpec + W).query (.inl u)) >>= k) x ↔
      ∃ v, MemWFRun WF_W (k v) x := by
  simp [MemWFRun, construct_query_bind]

@[simp] theorem memWFRun_chal_bind {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} (t : W.Domain)
    (k : W.Range t → OracleComp (unifSpec + W) α) (x : α) :
    MemWFRun WF_W (liftM ((unifSpec + W).query (.inr t)) >>= k) x ↔
      ∃ y, WF_W t y ∧ MemWFRun WF_W (k y) x := by
  simp [MemWFRun, construct_query_bind]

theorem memWFRun_bind {ιW α β : Type} {W : OracleSpec ιW} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    (oa : OracleComp (unifSpec + W) α) (k : α → OracleComp (unifSpec + W) β) (z : β) :
    MemWFRun WF_W (oa >>= k) z ↔ ∃ x, MemWFRun WF_W oa x ∧ MemWFRun WF_W (k x) z := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    simp only [pure_bind, memWFRun_pure]
    exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  | query_bind q r ih =>
    rw [bind_assoc]
    rcases q with u | t
    · simp only [MemWFRun, construct_query_bind] at ih ⊢
      simp only [ih]
      exact ⟨fun ⟨v, x, h1, h2⟩ => ⟨x, ⟨v, h1⟩, h2⟩, fun ⟨x, ⟨v, h1⟩, h2⟩ => ⟨v, x, h1, h2⟩⟩
    · simp only [MemWFRun, construct_query_bind] at ih ⊢
      simp only [ih]
      exact ⟨fun ⟨y, hy, x, h1, h2⟩ => ⟨x, ⟨y, hy, h1⟩, h2⟩, fun ⟨x, ⟨y, hy, h1⟩, h2⟩ => ⟨y, hy, x, h1, h2⟩⟩

theorem memWFRun_map {ιW α β : Type} {W : OracleSpec ιW} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    (f : α → β) (oa : OracleComp (unifSpec + W) α) (y : β) :
    MemWFRun WF_W (f <$> oa) y ↔ ∃ x, MemWFRun WF_W oa x ∧ f x = y := by
  rw [map_eq_bind_pure_comp, memWFRun_bind]
  exact exists_congr fun x => and_congr_right fun _ =>
    by simp only [Function.comp_apply, memWFRun_pure, eq_comm]

theorem memWFRun_chal_query {ιW : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} (t : W.Domain) (y : W.Range t) :
    MemWFRun WF_W (liftM (OracleSpec.query (spec := unifSpec + W) (.inr t))) y ↔ WF_W t y := by
  have h := memWFRun_chal_bind (WF_W := WF_W) t pure y
  rw [bind_pure] at h
  simp only [h, memWFRun_pure, exists_eq_right']

private theorem memWFRun_ite_elim {ιW α : Type} {W : OracleSpec ιW} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {p : Prop} [inst : Decidable p] {a b : OracleComp (unifSpec + W) α} {x : α} {R : Prop}
    (h : MemWFRun WF_W (@ite _ p inst a b) x) (ht : p → MemWFRun WF_W a x → R)
    (hf : ¬ p → MemWFRun WF_W b x → R) : R := by
  cases inst with
  | isTrue hp => exact ht hp h
  | isFalse hp => exact hf hp h

private theorem eq_ite_elim {α : Type} {p : Prop} [inst : Decidable p] {a b x : α} {R : Prop}
    (h : @ite α p inst a b = x) (ht : p → a = x → R) (hf : ¬ p → b = x → R) : R := by
  cases inst with
  | isTrue hp => exact ht hp h
  | isFalse hp => exact hf hp h

private theorem memWFRun_decide_ite_elim {ιW α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {p : Prop} [inst : Decidable p]
    {a b : OracleComp (unifSpec + W) α} {x : α} {R : Prop}
    (h : MemWFRun WF_W (if (@decide p inst) = true then a else b) x) (ht : p → MemWFRun WF_W a x → R)
    (hf : ¬ p → MemWFRun WF_W b x → R) : R := by
  cases inst with
  | isTrue hp => exact ht hp h
  | isFalse hp => exact hf hp h

private theorem ite_true_eq_true {α : Type} (a b : α) : (if true = true then a else b) = a := rfl

private theorem ite_false_eq_true {α : Type} (a b : α) : (if false = true then a else b) = b := rfl

private theorem ite_eq_update_of_iff {α : Type} {p : Prop} [inst : Decidable p]
    (f : ℕ → α) (a : ℕ) (v : α) (i : ℕ) (hp : p ↔ i = a) : @ite α p inst v (f i) = Function.update f a v i := by
  cases inst with
  | isTrue h =>
    change v = Function.update f a v i
    rw [hp.mp h, Function.update_self]
  | isFalse h => exact (Function.update_of_ne (fun hia => h (hp.mpr hia)) v f).symm

private theorem encode_ite_le {α : Type} [BitCodec α] {p : Prop} [inst : Decidable p]
    {a b : α} {K : ℕ} (ha : (BitCodec.encode a).length ≤ K) (hb : (BitCodec.encode b).length ≤ K) :
    (BitCodec.encode (@ite α p inst a b)).length ≤ K := by
  cases inst
  · exact hb
  · exact ha

theorem memWFRun_of_simulateQ_implWFit {ιW σ α : Type} {W : OracleSpec ιW}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WF_W impl Inv) (oa : OracleComp (unifSpec + W) α) :
    ∀ (s : σ), Inv s → ∀ p ∈ support ((simulateQ impl oa).run s),
      MemWFRun WF_W oa p.1 ∧ Inv p.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs p hp
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp; exact ⟨by simp [MemWFRun], hs⟩
  | query_bind q k ih =>
    intro s hs p hp
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, mem_support_bind_iff] at hp
    obtain ⟨z, hz, hpk⟩ := hp
    rw [MemWFRun, construct_query_bind]
    rcases q with u | t
    · obtain ⟨hM, hs'⟩ := ih z.1 z.2 (hFit.coin_inv u s hs z hz) p hpk
      exact ⟨⟨z.1, hM⟩, hs'⟩
    · obtain ⟨hWF, hs1⟩ := hFit.chal_fit t s hs z hz
      obtain ⟨hM, hs'⟩ := ih z.1 z.2 hs1 p hpk
      exact ⟨⟨z.1, hWF, hM⟩, hs'⟩

/-- Challenger-free `DslRedWFit` witness via `MemWFRun`. -/
structure MemWFRed {S : Sig} {O : Ops S} {ιW κ : Type}
    {W : OracleSpec ιW} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {I : Iface S (unifSpec + W)} {Cd : GameCodec S G} (WF_W : ∀ t : W.Domain, W.Range t → Prop)
    (WF_G : ∀ t : G.Domain, G.Range t → Prop) (Q_in : G.Domain → Prop) (qF : ℕ)
    (R : CostedReduction O I G Cd .unit .unit .bool .bool) : Prop where
  default_fit : ∀ t : G.Domain, WF_G t default
  step_fit : ∃ InvR : ℕ → R.σ.denote → Prop,
    (∀ p, MemWFRun WF_W (R.init.eval (.cons () .nil)) p → InvR qF p.2) ∧
    (∀ k, k < qF → ∀ t, Q_in t → ∀ sR, InvR (k + 1) sR →
      ∀ p, MemWFRun WF_W ((R.impl (.inr t)).run sR) p → WF_G t p.1 ∧ InvR k p.2)

theorem MemWFRed.toDslRedWFit {S : Sig} {O : Ops S} {ιW κ : Type}
    {W : OracleSpec ιW} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {I : Iface S (unifSpec + W)} {Cd : GameCodec S G} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
    {WF_G : ∀ t : G.Domain, G.Range t → Prop} {Q_in : G.Domain → Prop} {qF : ℕ}
    {R : CostedReduction O I G Cd .unit .unit .bool .bool} (h : MemWFRed WF_W WF_G Q_in qF R) :
    DslRedWFit WF_W WF_G Q_in qF R := by
  obtain ⟨InvR, hInit, hStep⟩ := h.step_fit
  refine DslRedWFit.of_stateInv h.default_fit InvR ?_ ?_
  · intro _ _ _ hFit s₀ hs₀ q hq
    obtain ⟨hM, hs'⟩ := memWFRun_of_simulateQ_implWFit hFit _ s₀ hs₀ q hq
    exact ⟨hInit q.1 hM, hs'⟩
  · intro _ _ _ hFit k hk t ht sR s hsR hs q hq
    obtain ⟨hM, hs'⟩ := memWFRun_of_simulateQ_implWFit hFit _ s hs q hq
    obtain ⟨hWF, hInv'⟩ := hStep k hk t ht sR hsR q.1 hM
    exact ⟨hWF, hInv', hs'⟩

private theorem dslRedWFit_substQueryRed_router {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (stage la : Bool) (j qep qR B0 : ℕ)
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop} (R_mid : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (fsaeadMultiAtomicIface ℓ Pt qep qR B0)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hMidInitQ : R_mid.init.queries (fun _ => 1) (fun _ => 0) = 0)
    (hMidHandleQ : R_mid.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2) (hFitMid : DslRedWFit
      (fun (⟨_, fq⟩ : (OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).Domain) ans =>
        MultiFsAnsWF ℓ n fq ans)
      (sharedWF_df Pt ℓ w n q) Q_in q R_mid) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) Q_in q
      (substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam)
        (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
        R_mid) := by
  have hLiftSample : ∀ {α : Type} (p : ProbComp α) (r : (routerStTy ℓ Pt).denote),
      (simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR)
        ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).liftP p)).run r =
        ((fsaeadHeaderIface ℓ Pt).liftP p >>= fun x => pure (x, r)) := by
    intro α p r
    induction p using OracleComp.inductionOn with
    | pure a =>
      simp only [Iface.liftP, simulateQ_pure, StateT.run_pure, pure_bind]
    | query_bind n k ih =>
      dsimp only [Iface.liftP]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      have hstep : (simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR)
          ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).fwdU n)).run r =
          ((fsaeadHeaderIface ℓ Pt).fwdU n >>= fun u => pure (u, r)) := by
        dsimp only [fsaeadMultiAtomicIface]
        erw [simulateQ_query]
        exact stateT_run_lift ((fsaeadHeaderIface ℓ Pt).fwdU n) r
      rw [hstep]
      simp only [bind_assoc, pure_bind]
      exact bind_congr fun u => ih u
  have hSampSubst : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp) {Δ}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ _) (ρ : Env Δ)
      (r : (routerStTy ℓ Pt).denote),
      ((Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        (I := fsaeadHeaderIface ℓ Pt) s e).eval ρ >>= fun x => pure (x, r)) =
      (simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR)
        ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).liftP ((atomicSamplers ℓ Pt).samp s (e.eval ρ)))).run r :=
    fun s {_} e ρ r => (hLiftSample ((atomicSamplers ℓ Pt).samp s (e.eval ρ)) r).symm
  have hQuerySubst : ∀ (g : FSHdrTag) (sx : ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).dom g).denote)
      (r : (routerStTy ℓ Pt).denote),
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
        (.cons sx (.cons r .nil)) =
        ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).dec g sx <$>
          dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR
            ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).enc g sx)).run r := by
    intro g ⟨sIdx, x⟩ r
    cases g with
    | tr =>
      rcases x with ⟨hdr, pv, m⟩
      conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
        stage la j qR .tr).eval _)]
      dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, dslRouterImpl]
      simp only [StateT.run_map, StateT.run_mk, Functor.map_map, lpubV_lpubOfV]
      congr 1; funext ⟨optC, r'⟩
      cases optC <;> simp [Prod.map, lctV_lctOfV]
    | ch =>
      rcases x with ⟨hdr, ⟨pv0, m0⟩, ⟨pv1, m1⟩⟩
      conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
        stage la j qR .ch).eval _)]
      dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, dslRouterImpl]
      simp only [StateT.run_map, StateT.run_mk, Functor.map_map, lpubV_lpubOfV]
      congr 1; funext ⟨optC, r'⟩
      cases optC <;> simp [Prod.map, lctV_lctOfV]
    | cs =>
      rcases x with ⟨⟩
      conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
        stage la j qR .cs).eval _)]
      dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, dslRouterImpl]
      simp only [StateT.run_map, StateT.run_mk, Functor.map_map]
      congr 1; funext ⟨optS, r'⟩
      cases optS <;> simp [Prod.map, fsSendStV_fsSendStOfV]
    | cr =>
      rcases x with ⟨⟩
      conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
        stage la j qR .cr).eval _)]
      dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, dslRouterImpl]
      simp only [StateT.run_map, StateT.run_mk, Functor.map_map]
      congr 1; funext ⟨optSR, r'⟩
      rcases optSR with _ | ⟨_, _⟩ <;>
        simp [Prod.map, fsSendStV_fsSendStOfV, fsRecvStV_fsRecvStOfV]
    | dl =>
      rcases x with ⟨hdr, cv⟩
      conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
        stage la j qR .dl).eval _)]
      dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, dslRouterImpl]
      simp only [StateT.run_map, StateT.run_mk, Functor.map_map, lctV_lctOfV]
      congr 1; funext ⟨optR, r'⟩
      rcases optR with _ | (_ | ⟨_, _ | ⟨_, _⟩⟩) <;>
        simp [Prod.map, fsRrEnc, fsRrDec, lpubV_lpubOfV]
    | ij =>
      rcases x with ⟨hdr, cv⟩
      conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
        stage la j qR .ij).eval _)]
      dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, dslRouterImpl]
      simp only [StateT.run_map, StateT.run_mk, Functor.map_map, lctV_lctOfV]
      congr 1; funext ⟨optR, r'⟩
      rcases optR with _ | (_ | ⟨_, _ | ⟨_, _⟩⟩) <;>
        simp [Prod.map, fsRrEnc, fsRrDec, lpubV_lpubOfV]
  refine ⟨sharedWF_df_default ℓ w n q, fun {σ} impl Inv hFit => ?_⟩
  obtain ⟨InvM, hCoinM, hInitM, hStepM⟩ :=
    hFitMid.step_fit (routerGuardedImpl_wfit hq32 C Dh encPt encT idOf lam stage la j qR hFit)
  refine ⟨fun k sr s => ∃ u, u ≤ 2 * (q - k) ∧ RouterStInv ℓ Pt u sr.2 ∧ InvM k sr.1 ((sr.2, u), s), ?_, ?_, ?_⟩
  · intro k uCoin ⟨sM, rSt⟩ s ⟨vCoin, s'⟩ ⟨u, hu, hrSt, hInvM⟩ hs hmem
    refine ⟨u, hu, hrSt, hCoinM k uCoin sM ((rSt, u), s) (vCoin, ((rSt, u), s')) hInvM ⟨by omega, hrSt, hs⟩ ?_⟩
    simp only [simulateQ_spec_query] at hmem ⊢
    dsimp only [routerGuardedImpl, StateT.run_mk]
    rw [support_map, Set.mem_image]
    exact ⟨(vCoin, s'), hmem, rfl⟩
  · intro s₀ hs₀ ⟨⟨⟨⟩, sM, rSt⟩, s'⟩ hp
    have hInitEq : (substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam)
        (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
        R_mid).init.eval (.cons () .nil) =
        ((simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR)
          (R_mid.init.eval (.cons () .nil))).run
          ((initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])).eval (.cons () .nil)) >>=
          fun p => pure (p.1.1, p.1.2, p.2)) := by
      dsimp only [substQueryRed, Comp.eval, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
      rw [substQueryComp_eval (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
        (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR)
        hSampSubst hQuerySubst envId1 (initRouterStExpr ℓ Pt C Dh encPt encT lam)
        R_mid.init (.cons () .nil)]
      simp only [evalEnvMap, envId1, Expr.eval, Env.get_cons_zero]
    have hp' : (((), sM, rSt), s') ∈ support ((simulateQ impl
        ((simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR)
          (R_mid.init.eval (.cons () .nil))).run
          ((initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])).eval (.cons () .nil)) >>=
          fun p => pure (p.1.1, p.1.2, p.2))).run s₀) :=
      Eq.mp (congrArg (fun m => (((), sM, rSt), s') ∈ support ((simulateQ impl m).run s₀)) hInitEq) hp
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp'
    obtain ⟨⟨⟨⟨⟨⟩, sM0⟩, rSt0⟩, s1⟩, hrun, hEq⟩ := hp'
    injection hEq with hp1 hs1; injection hp1 with _ hp2; injection hp2 with hM1 hR1
    subst hM1 hR1 hs1
    have hqbInit : (R_mid.init.eval (.cons () .nil)).IsQueryBoundP (fun qy => qy.isRight = true) 0 := by
      rw [← hMidInitQ]
      exact Comp.queryBound_eval (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        (fun qy => qy.isRight = true) (fun _ => 1) (fun _ => 0)
        (fun g ⟨_, x⟩ h => by cases g <;> simp [fsaeadMultiAtomicIface, fsaeadHeaderIface] at h ⊢)
        (fun _ => by dsimp only [fsaeadMultiAtomicIface]; simp) R_mid.init (.cons () .nil)
    obtain ⟨u', hu', hguard⟩ := support_simulateQ_routerGuardedImpl C Dh encPt encT idOf lam
      stage la j qR q impl _ (u := 0) hqbInit (by omega) _ s₀ hrun
    have hrInit := RouterStInv.init ℓ Pt C Dh encPt encT lam
    obtain ⟨hInvM', ⟨_, hrSt', hs'⟩⟩ :=
      hInitM ((_, 0), s₀) ⟨by omega, hrInit, hs₀⟩ (((), sM), ((rSt, u'), s')) hguard
    exact ⟨⟨u', by omega, hrSt', hInvM'⟩, hs'⟩
  · intro k hk t ht ⟨sM, rSt⟩ s ⟨u, hu, hrSt, hInvM⟩ hs ⟨⟨ans, sM', rSt'⟩, s'⟩ hq
    have hStepEq : ((substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam)
        (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
        R_mid).impl (.inr t)).run (sM, rSt) =
        ((simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR)
          ((R_mid.impl (.inr t)).run sM)).run rSt >>=
          fun vr => pure (vr.1.1, vr.1.2, vr.2)) := by
      dsimp only [CostedReduction.impl, substQueryRed, handlerImpl, StateT.run_mk,
        Comp.eval, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
      rw [bind_assoc, substQueryComp_eval
        (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
          (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
        (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR)
        hSampSubst hQuerySubst envFst2 (.snd (.var .zero)) R_mid.handle
        (.cons (sM, rSt) (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))]
      simp only [evalEnvMap, envFst2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ,
        simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
    have hq' : ((ans, sM', rSt'), s') ∈ support ((simulateQ impl
        ((simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR)
          ((R_mid.impl (.inr t)).run sM)).run rSt >>=
          fun vr => pure (vr.1.1, vr.1.2, vr.2))).run s) :=
      Eq.mp (congrArg (fun m => ((ans, sM', rSt'), s') ∈ support ((simulateQ impl m).run s)) hStepEq) hq
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hq'
    obtain ⟨⟨⟨⟨ans0, sM0⟩, rSt0⟩, s1⟩, hrun, hEq⟩ := hq'
    injection hEq with hp1 hs1; injection hp1 with ha1 hp2; injection hp2 with hM1 hR1
    subst ha1 hM1 hR1 hs1
    have hqbStep : ((R_mid.impl (.inr t)).run sM).IsQueryBoundP (fun qy => qy.isRight = true) 2 := by
      dsimp only [CostedReduction.impl, handlerImpl, StateT.run_mk]
      refine IsQueryBoundP.mono ?_ hMidHandleQ
      rw [← Nat.add_zero (R_mid.handle.queries (fun _ => 1) (fun _ => 0))]
      refine isQueryBoundP_bind
        (Comp.queryBound_eval (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
          (fun qy => qy.isRight = true) (fun _ => 1) (fun _ => 0)
          (fun g ⟨_, x⟩ h => by
            cases g <;> simp [fsaeadMultiAtomicIface, fsaeadHeaderIface] at h ⊢)
          (fun _ => by dsimp only [fsaeadMultiAtomicIface]; simp)
          R_mid.handle (.cons sM (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil)))
        (fun _ _ => by simp)
    obtain ⟨u', hu', hguard⟩ := support_simulateQ_routerGuardedImpl C Dh encPt encT idOf lam
      stage la j qR q impl _ (u := u) hqbStep (by omega) rSt s hrun
    obtain ⟨hWF, hInvM', ⟨_, hrSt', hs'⟩⟩ :=
      hStepM k hk t ht sM ((rSt, u), s) hInvM ⟨by omega, hrSt, hs⟩ ((ans, sM'), ((rSt', u'), s')) hguard
    exact ⟨hWF, ⟨u', by omega, hrSt', hInvM'⟩, hs'⟩

/-- Full `DslRedWFit` compiler theorem for `compileFsMultiDFAtomic` from challenger-free `MemWFRed`
on the shallow multi-session reduction `R` (on the active `ℓ < 10 ^ 6` branch). -/
theorem dslRedWFit_compileFsMultiDFAtomic {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (stage la : Bool) (j qep qR B0 : ℕ)
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop} (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (Fig8DFG Pt ℓ)
      (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hInitQ : R.init.queries (fun _ => 1) (fun _ => 0) = 0)
    (hHandleQ : R.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2) (hFitShallow : ℓ < 10 ^ 6 → DslRedWFit
        (fun (⟨_, fq⟩ : (OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).Domain) ans =>
          MultiFsAnsWF ℓ n fq ans)
        (sharedWF_df Pt ℓ w n q) Q_in q R) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) Q_in q
      (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R) := by
  refine dslRedWFit_compileFsMultiDFAtomic_of_subst C Dh encPt encT idOf lam stage la j qep qR B0 R
    fun hGuard => ?_
  let R_mid := compilePureAuxRed (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
    (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R
  have hMidInitQ : R_mid.init.queries (fun _ => 1) (fun _ => 0) = 0 := by
    have hle := compilePureAuxComp_queries_le
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
      (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun s => by cases s <;> rfl) (fun g => by cases g <;> rfl) R.init
    rw [hInitQ] at hle
    dsimp only [R_mid, compilePureAuxRed, Comp.queries]
    rw [comp_renameM_queries]
    omega
  have hMidHandleQ : R_mid.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
    have hle := compilePureAuxComp_queries_le
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
      (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun s => by cases s <;> rfl) (fun g => by cases g <;> rfl) R.handle
    dsimp only [R_mid, compilePureAuxRed, Comp.queries]
    rw [comp_renameM_queries]
    omega
  exact dslRedWFit_substQueryRed_router hq32 C Dh encPt encT idOf lam stage la j qep qR B0 R_mid
    hMidInitQ hMidHandleQ
    (dslRedWFit_compilePureAuxRed_fsMulti C Dh encPt encT idOf lam qep qR B0 R (hFitShallow hGuard.1))

end RouterBridge

/-! ## 2. Challenger-Free `MemWFRun` Step Invariant for Costed Multi-Session Engine & Hooks -/

section MultiShallowEngine

private abbrev mVpTy (ℓ : ℕ) (Pt : Type) :=
  fsMultiVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev mVpDen (ℓ : ℕ) (Pt : Type) : Type := (mVpTy ℓ Pt).denote

private abbrev mGsDen (ℓ : ℕ) (Pt : Type) : Type := (cGsTy (mVpTy ℓ Pt)).denote

private abbrev mRecTy (ℓ : ℕ) (Pt : Type) :=
  @CryptoGames.SM.Engine.cRecTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev mIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

private abbrev WF_M (ℓ n : ℕ) {Pt : Type} :
    (t : (OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).Domain) →
      (OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).Range t → Prop :=
  fun ⟨_, fq⟩ ans => MultiFsAnsWF ℓ n fq ans

private def unliftRsEntry :
    Option (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ) →
      Option (RatchetReceiverState (BitVec 256) (BitVec 256))
  | some (.inl rs) => some rs
  | _ => none

/-- Encoded multi-session virtual-party invariant after at most `m` SM steps. -/
private structure MultiVPInv {ℓ : ℕ} {Pt : Type} (m : ℕ) (vp : mVpDen ℓ Pt) : Prop where
  tcur_le : (vp.2.2.2.2.2.2 : ℕ) ≤ m
  vr_gt_none : ∀ ep : ℕ, (vp.2.2.2.2.2.2 : ℕ) < ep → vp.2.2.2.1 ep = none
  vs_le : ∀ ss, vp.2.2.1 = some (.inl ss) → ss.lastIndex ≤ m
  vr_reach : ∀ ep rs, vp.2.2.2.1 ep = some (.inl rs) → RSReachB maxForwardJumps m rs
  sk_sum_le :
    (((List.range (vp.2.2.2.2.2.2 + 1)).map (fun ep => unliftRsEntry (vp.2.2.2.1 ep))).map
      optRsSkipCount).sum ≤ m * maxForwardJumps

private theorem MultiVPInv.mono {ℓ : ℕ} {Pt : Type} {m₁ m₂ : ℕ} {vp : mVpDen ℓ Pt}
    (hm : m₁ ≤ m₂) (h : MultiVPInv m₁ vp) : MultiVPInv m₂ vp where
  tcur_le := le_trans h.tcur_le hm
  vr_gt_none := h.vr_gt_none
  vs_le ss hss := le_trans (h.vs_le ss hss) hm
  vr_reach ep rs hrs := (h.vr_reach ep rs hrs).mono hm
  sk_sum_le := le_trans h.sk_sum_le (Nat.mul_le_mul_right maxForwardJumps hm)

/-- Encoded multi-session game-state invariant (`MultiVPInv` on both parties + transit msg cap). -/
private structure MultiGsInv (ℓ n m : ℕ) {Pt : Type} (g : mGsDen ℓ Pt) : Prop where
  stA : MultiVPInv m g.1.1
  stB : MultiVPInv m g.1.2
  trans_ok : ∀ r ∈ g.2.2.2.2.2.2.1, (BitCodec.encode (some r.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25

private theorem MultiGsInv.mono {ℓ n m₁ m₂ : ℕ} {Pt : Type} {g : mGsDen ℓ Pt}
    (hm : m₁ ≤ m₂) (h : MultiGsInv ℓ n m₁ g) : MultiGsInv ℓ n m₂ g :=
  ⟨h.stA.mono hm, h.stB.mono hm, h.trans_ok⟩

private theorem dfQueryFit_tr_msg_len_le {Pt : Type} [BitCodec Pt] [SampleableType Pt] {ℓ n : ℕ}
    {P : Party} {pm : LibsignalMsgPublicPart × Plain ℓ} {r : Option (BitVec 256)}
    (h : dfQueryFit Pt ℓ n (.inl (.inl (.inl (.inl (.inl (P, pm, r))))))) :
    (BitCodec.encode (some pm)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  have h1 := h.1
  change (false :: (false :: (false :: (false :: (false ::
    (BitCodec.encode P ++ (BitCodec.encode pm ++ BitCodec.encode r))))))).length ≤ _ at h1
  change (true :: BitCodec.encode pm).length ≤ _
  simp only [List.length_cons, List.length_append] at h1 ⊢
  unfold sessQueryMaxF8 at h1
  omega

private theorem dfQueryFit_ch_msg_len_le {Pt : Type} [BitCodec Pt] [SampleableType Pt] {ℓ n : ℕ}
    {P : Party} {m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ} {r : Option (BitVec 256)}
    (h : dfQueryFit Pt ℓ n (.inl (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))) :
    (BitCodec.encode (some m₀)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 ∧
    (BitCodec.encode (some m₁)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  have h1 := h.1
  change (false :: (false :: (false :: (false :: (true ::
    (BitCodec.encode P ++ (BitCodec.encode m₀ ++ (BitCodec.encode m₁ ++ BitCodec.encode r)))))))).length ≤ _ at h1
  simp only [List.length_cons, List.length_append] at h1
  unfold sessQueryMaxF8 at h1
  refine ⟨?_, ?_⟩
  · change (true :: BitCodec.encode m₀).length ≤ _
    simp only [List.length_cons]; omega
  · change (true :: BitCodec.encode m₁).length ≤ _
    simp only [List.length_cons]; omega

private theorem list_sum_map_update_le {α : Type} [DecidableEq α] {β : Type}
    (g : β → ℕ) (f : α → β) (t : α) (val' : β) (K : ℕ) (hK : g val' ≤ g (f t) + K) : ∀ {l : List α}, l.Nodup →
      ((l.map (Function.update f t val')).map g).sum ≤ ((l.map f).map g).sum + K
  | [], _ => by simp
  | a :: tl, hnd => by
      obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hat : a = t
      · subst hat
        have hEq : tl.map (Function.update f a val') = tl.map f :=
          List.map_congr_left fun x hx => Function.update_of_ne (by rintro rfl; exact ha hx) val' f
        rw [Function.update_self, hEq]
        omega
      · rw [Function.update_of_ne hat]
        have ih := list_sum_map_update_le g f t val' K hK htl
        omega

private theorem foldr_filter_mem {α : Type} (P : α → List α → Bool) : ∀ (xs : List α) {x : α},
      x ∈ xs.foldr (fun r0 acc => if P r0 acc then r0 :: acc else acc) [] → x ∈ xs
  | [], _, hx => nomatch hx
  | r0 :: tl, x, hx => by
      simp only [List.foldr_cons] at hx
      split_ifs at hx with hP
      · rcases List.mem_cons.mp hx with rfl | htl
        · exact List.Mem.head _
        · exact List.Mem.tail _ (foldr_filter_mem P tl htl)
      · exact List.Mem.tail _ (foldr_filter_mem P tl hx)

private theorem pGet_st_inv {ℓ n m : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {B0 : ℕ} {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ} {sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTy ℓ Pt))}
    {pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool} {ρ : Env Γ}
    (hg : MultiGsInv ℓ n m (sE.eval ρ)) : MultiVPInv m ((pGet (cGsSt sE) pE).eval ρ) := by
  dsimp only [pGet, cGsSt, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
  by_cases hp : pE.eval ρ = true <;> simp only [hp, ↓reduceIte]
  · exact hg.stB
  · exact hg.stA

private theorem cLeakE_st_trans {ℓ B0 : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ} (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTy ℓ Pt)))
    (lE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat) (ρ : Env Γ) :
    ((cLeakE sE lE).eval ρ).1 = (sE.eval ρ).1 ∧
    ((cLeakE sE lE).eval ρ).2.2.2.2.2.2.1 = (sE.eval ρ).2.2.2.2.2.2.1 := by
  dsimp only [cLeakE, cGsMk, cGsSt, cGsTrans, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
  exact ⟨rfl, rfl⟩

private theorem ite_cLeakE_st_trans {p : Prop} [inst : Decidable p]
    {ℓ B0 : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ} (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTy ℓ Pt)))
    (lE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .nat) (ρ' : Env Γ)
    {s0 : mGsDen ℓ Pt} (hs : sE.eval ρ' = s0) : (@ite _ p inst ((cLeakE sE lE).eval ρ') s0).1 = s0.1 ∧
    (@ite _ p inst ((cLeakE sE lE).eval ρ') s0).2.2.2.2.2.2.1 = s0.2.2.2.2.2.2.1 := by
  cases inst
  · exact ⟨rfl, rfl⟩
  · rw [← hs]; exact cLeakE_st_trans sE lE ρ'

private theorem cEpMgmtE_preserves {ℓ n m : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {B0 Δ qepE : ℕ} {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ} {sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTy ℓ Pt))}
    {pE badE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool} {ρ : Env Γ} {g1 : mGsDen ℓ Pt}
    (heq : (cEpMgmtE Δ qepE sE pE badE).eval ρ = some g1) (hg : MultiGsInv ℓ n m (sE.eval ρ)) :
    MultiGsInv ℓ n m g1 := by
  have hSame : g1.1 = (sE.eval ρ).1 ∧ g1.2.2.2.2.2.2.1 = (sE.eval ρ).2.2.2.2.2.2.1 := by
    dsimp only [cEpMgmtE, cGsMk, cGsSt, cGsTrans, Expr.v0, Expr.v1, Expr.eval,
      Env.get_cons_zero, Env.get_cons_succ] at heq
    refine eq_ite_elim heq (fun _ heq => ?_) (fun _ heq => ?_)
    · refine eq_ite_elim heq (fun _ heq => by cases heq) (fun _ heq => ?_)
      injection heq with heq; subst heq
      exact ite_cLeakE_st_trans _ _ _ rfl
    · refine eq_ite_elim heq (fun _ heq => by cases heq) (fun _ heq => ?_)
      injection heq with heq; subst heq
      exact ⟨rfl, rfl⟩
  exact ⟨hSame.1 ▸ hg.stA, hSame.1 ▸ hg.stB, hSame.2 ▸ hg.trans_ok⟩

attribute [local irreducible] cEpMgmtE

private theorem cRecordE_preserves {ℓ n m : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {B0 L Δ : ℕ} {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ} {sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTy ℓ Pt))}
    {pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool}
    {stE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mVpTy ℓ Pt)}
    {rE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mRecTy ℓ Pt)}
    {chE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool} {ρ : Env Γ}
    (hg : MultiGsInv ℓ n m (sE.eval ρ)) (hst : MultiVPInv m (stE.eval ρ))
    (hr : (BitCodec.encode (some (rE.eval ρ).2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) :
    MultiGsInv ℓ n m ((cRecordE L Δ sE pE stE rE chE).eval ρ) := by
  dsimp only [cRecordE, cGsMk, cGsSt, cGsTrans, pSet, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hp : pE.eval ρ = true <;> simp only [hp, ↓reduceIte]
    · exact hg.stA
    · exact hst
  · by_cases hp : pE.eval ρ = true <;> simp only [hp, ↓reduceIte]
    · exact hst
    · exact hg.stB
  · intro r hmem
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact hr
    · exact hg.trans_ok r htl

attribute [local irreducible] cRecordE

private theorem cInTransitE_msg_len {ℓ n m : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {B0 L : ℕ} {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ} {sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTy ℓ Pt))}
    {qE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool}
    {cE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ _} {ρ : Env Γ} {r1}
    (hfind : (cInTransitE L sE qE cE).eval ρ = some r1) (hg : MultiGsInv ℓ n m (sE.eval ρ)) :
    (BitCodec.encode (some r1.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  dsimp only [cInTransitE, cGsTrans, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hfind
  exact hg.trans_ok r1 (List.mem_of_mem_take (List.mem_of_find?_eq_some hfind))

attribute [local irreducible] cInTransitE

private theorem cDeleteE_preserves {ℓ n m : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {B0 : ℕ} (L : ℕ) {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ} (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTy ℓ Pt)))
    (posE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ _) (ρ : Env Γ)
    (hg : MultiGsInv ℓ n m (sE.eval ρ)) : MultiGsInv ℓ n m ((cDeleteE L sE posE).eval ρ) := by
  dsimp only [cDeleteE, cGsMk, cGsSt, cGsTrans,
    Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
  exact ⟨hg.stA, hg.stB, fun r hmem =>
    hg.trans_ok r (List.mem_of_mem_take (foldr_filter_mem _ _ hmem))⟩

attribute [local irreducible] cDeleteE

private theorem cAcceptE_preserves {ℓ n m : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {B0 : ℕ} (L : ℕ) {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ} (sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTy ℓ Pt)))
    (pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool)
    (stE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mVpTy ℓ Pt))
    (posE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ _) (ρ : Env Γ)
    (hg : MultiGsInv ℓ n m (sE.eval ρ)) (hst : MultiVPInv m (stE.eval ρ)) :
    MultiGsInv ℓ n m ((cAcceptE L sE pE stE posE).eval ρ) := by
  have hd := cDeleteE_preserves L sE posE ρ hg
  dsimp only [cAcceptE, cGsMk, cGsSt, cGsTrans, pSet, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
  refine ⟨?_, ?_, hd.trans_ok⟩
  · by_cases hp : pE.eval ρ = true <;> simp only [hp, ↓reduceIte]
    · exact hd.stA
    · exact hst
  · by_cases hp : pE.eval ρ = true <;> simp only [hp, ↓reduceIte]
    · exact hst
    · exact hd.stB

attribute [local irreducible] cAcceptE

private theorem cGsSetStP_preserves {ℓ n m : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {B0 : ℕ} {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ} {sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTy ℓ Pt))}
    {pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool}
    {stE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (mVpTy ℓ Pt)} {ρ : Env Γ}
    (hg : MultiGsInv ℓ n m (sE.eval ρ)) (hst : MultiVPInv m (stE.eval ρ)) :
    MultiGsInv ℓ n m ((cGsSetStP sE pE stE).eval ρ) := by
  dsimp only [cGsSetStP, cGsMk, cGsSt, cGsTrans, pSet, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
  refine ⟨?_, ?_, hg.trans_ok⟩
  · by_cases hp : pE.eval ρ = true <;> simp only [hp, ↓reduceIte]
    · exact hg.stA
    · exact hst
  · by_cases hp : pE.eval ρ = true <;> simp only [hp, ↓reduceIte]
    · exact hst
    · exact hg.stB

attribute [local irreducible] cGsSetStP

private theorem cGsSetWin_preserves {ℓ n m : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {B0 : ℕ} {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ} {sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTy ℓ Pt))}
    {wE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool} {ρ : Env Γ}
    (hg : MultiGsInv ℓ n m (sE.eval ρ)) : MultiGsInv ℓ n m ((cGsSetWin sE wE).eval ρ) := by
  dsimp only [cGsSetWin, cGsMk, cGsSt, cGsTrans, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
  exact ⟨hg.stA, hg.stB, hg.trans_ok⟩

attribute [local irreducible] cGsSetWin

private theorem ite_cGsSetWin_preserves {p : Prop} [inst : Decidable p]
    {ℓ n m B0 : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ} {sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTy ℓ Pt))}
    {wE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool} {ρ' : Env Γ}
    {s0 : mGsDen ℓ Pt} (hs : sE.eval ρ' = s0) (hg : MultiGsInv ℓ n m s0) :
    MultiGsInv ℓ n m (@ite _ p inst ((cGsSetWin sE wE).eval ρ') s0) := by
  cases inst
  · exact hg
  · exact cGsSetWin_preserves (hs ▸ hg)

private theorem cAfterCorrE_preserves {ℓ n m : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {B0 L : ℕ} {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ} {sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTy ℓ Pt))}
    {pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool} {ρ : Env Γ}
    (hg : MultiGsInv ℓ n m (sE.eval ρ)) : MultiGsInv ℓ n m ((cAfterCorrE L sE pE).eval ρ) := by
  dsimp only [cAfterCorrE, cLeakE, cGsMk, cGsSt, cGsTrans, Expr.v0, Expr.v1, Expr.v2,
    Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
  exact ⟨hg.stA, hg.stB, hg.trans_ok⟩

attribute [local irreducible] cAfterCorrE

private theorem cAfterCorrShiftedE_preserves {ℓ n m : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {B0 L l : ℕ} {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ} {sE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (cGsTy (mVpTy ℓ Pt))}
    {pE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool} {ρ : Env Γ}
    (hg : MultiGsInv ℓ n m (sE.eval ρ)) : MultiGsInv ℓ n m ((cAfterCorrShiftedE L l sE pE).eval ρ) := by
  dsimp only [cAfterCorrShiftedE, cLeakE, cGsMk, cGsSt, cGsTrans, Expr.v0, Expr.v1, Expr.v2,
    Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
  exact ⟨hg.stA, hg.stB, hg.trans_ok⟩

attribute [local irreducible] cLeakE
attribute [local irreducible] cAfterCorrShiftedE

/-- Structural `MemWFRun` contract satisfied by both `hooksFSMultiC` and
`hooksFSMultiDFBucketPaperModeC`. -/
private structure MultiHooksOk {ℓ B0 : ℕ} (w n q : ℕ) {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    (hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT) : Prop where
  startSend_ok : ∀ {Γ'} {hE ctxE pE tE γE σE rE} {ρ : Env Γ'} {out},
    MemWFRun (WF_M ℓ n) ((hk.startSend hE ctxE pE tE γE σE rE).eval ρ) out →
    ∀ γ' T' σ' ssv, out.1 = some (γ', T', σ', ssv) → ∀ ss, ssv = .inl ss → ss.lastIndex = 0
  startRecv_ok : ∀ {Γ'} {hE ctxE pE tE γE σE tnE} {ρ : Env Γ'} {out},
    MemWFRun (WF_M ℓ n) ((hk.startRecv hE ctxE pE tE γE σE tnE).eval ρ) out →
    ∀ γ' σ' rsv, out.1 = some (some (γ', σ', rsv)) →
      ∀ rs, rsv = .inl rs → RSReachB maxForwardJumps 0 rs ∧ rs.skippedKeys = []
  fsSend_ok : ∀ {m : ℕ}, m + 1 ≤ q →
    ∀ {Γ'} {hE ctxE pE tE ssvE hdrE mE pairE} {ρ : Env Γ'} {out},
    MemWFRun (WF_M ℓ n) ((hk.fsSend hE ctxE pE tE ssvE hdrE mE pairE).eval ρ) out →
    (∀ ss, ssvE.eval ρ = .inl ss → ss.lastIndex ≤ m) → ∀ ssv' ct, out.1 = some (ssv', ct) →
      (∀ ss', ssv' = .inl ss' → ss'.lastIndex ≤ m + 1) ∧
      ct.1 < 2 ^ 60 ∧
      (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25
  fsRecv_ok : ∀ {m : ℕ}, m + 1 ≤ q →
    ∀ {Γ'} {hE ctxE pE tE rsvE hdrE eE recE} {ρ : Env Γ'} {out},
    MemWFRun (WF_M ℓ n) ((hk.fsRecv hE ctxE pE tE rsvE hdrE eE recE).eval ρ) out →
    (∀ rs, rsvE.eval ρ = .inl rs → RSReachB maxForwardJumps m rs) →
    9 * (eE.eval ρ).2.1.1.length ≤ sessQueryMaxF8 ℓ n →
    (∀ r, recE.eval ρ = some r → (BitCodec.encode (some r.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) →
    ∀ rsv' idx mOut, out.1 = some (some (rsv', idx, mOut)) →
      (∀ rs', rsv' = .inl rs' → RSReachB maxForwardJumps (m + 1) rs' ∧
        ∃ rs, rsvE.eval ρ = .inl rs ∧ rs'.skippedKeys.length ≤ rs.skippedKeys.length + maxForwardJumps) ∧
      idx < 2 ^ 60 ∧
      (BitCodec.encode (some mOut)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25
  commit_ok : ∀ {Γ'} {hE ctxE pE oldE newE} {ρ : Env Γ'} {out},
    MemWFRun (WF_M ℓ n) ((hk.commit hE ctxE pE oldE newE).eval ρ) out →
    ∀ new', out.1 = some new' → new' = newE.eval ρ
  reveal_ok : ∀ {m : ℕ}, m < q →
    ∀ {Γ'} {hE ctxE pE vpE} {ρ : Env Γ'} {out},
    MemWFRun (WF_M ℓ n) ((hk.reveal hE ctxE pE vpE).eval ρ) out →
    MultiVPInv m (vpE.eval ρ) →
    ∀ ps P, out.1 = some ps → sharedWF_df Pt ℓ w n q (.inl (.inr P)) (some (ckaPsDec ps))

private theorem vSendStep1C_wf {ℓ w n q B0 m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (hOk : MultiHooksOk w n q hk) {Γ'} {hE ctxE pE sE rE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n) ((vSendStep1C hk hE ctxE pE sE rE).eval ρ) out) {s1} (hEq : out.1 = some s1)
    (hs0 : MultiVPInv m (sE.eval ρ)) : (s1.2.2.2.2.2.2 : ℕ) ≤ m + 1 ∧
    (∀ ep : ℕ, (s1.2.2.2.2.2.2 : ℕ) < ep → s1.2.2.2.1 ep = none) ∧
    (∀ ss, s1.2.2.1 = some (.inl ss) → ss.lastIndex ≤ m) ∧
    (∀ ep rs, s1.2.2.2.1 ep = some (.inl rs) → RSReachB maxForwardJumps m rs) ∧
    (((List.range (s1.2.2.2.2.2.2 + 1)).map (fun ep => unliftRsEntry (s1.2.2.2.1 ep))).map
      optRsSkipCount).sum ≤ m * maxForwardJumps := by
  dsimp only [vSendStep1C, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
  rw [pure_bind] at hmem
  split_ifs at hmem
  · rw [memWFRun_bind] at hmem
    obtain ⟨step, hStart, hmem⟩ := hmem
    rcases hst1 : step.1 with _ | ⟨γ', T', σ', ssv⟩
    · rw [hst1] at hmem
      dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_pure] at hmem
      subst hmem; cases hEq
    · rw [hst1] at hmem
      dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_pure] at hmem
      subst hmem
      injection hEq with hs1; subst hs1
      have hss0 := hOk.startSend_ok hStart γ' T' σ' ssv hst1
      dsimp only [vpMk, vpId, vpVR, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
      refine ⟨Nat.add_le_add_right hs0.tcur_le 1, fun (ep : ℕ) hep => hs0.vr_gt_none ep (Nat.lt_of_succ_lt hep),
        fun ss hss => ?_,
        hs0.vr_reach,
        ?_⟩
      · injection hss with hss; rw [hss0 ss hss]; exact Nat.zero_le m
      · rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
        have hNone := hs0.vr_gt_none ((sE.eval ρ).2.2.2.2.2.2 + 1) (Nat.lt_succ_self _)
        simp only [List.map_cons, List.map_nil, hNone, unliftRsEntry, optRsSkipCount,
          List.sum_cons, List.sum_nil, Nat.add_zero]
        exact hs0.sk_sum_le
  · rw [memWFRun_pure] at hmem
    subst hmem
    injection hEq with hs1; subst hs1
    exact ⟨le_trans hs0.tcur_le (Nat.le_succ m), hs0.vr_gt_none, hs0.vs_le, hs0.vr_reach, hs0.sk_sum_le⟩

attribute [local irreducible] vSendStep1C

private theorem vSendC_wf {ℓ w n q B0 m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hmq : m + 1 ≤ q)
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (hOk : MultiHooksOk w n q hk) {Γ'} {hE ctxE pE sE mE pairE rE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n) ((vSendC hk hE ctxE pE sE mE pairE rE).eval ρ) out)
    {st' hdr ct} (hEq : out.1 = some (st', hdr, ct)) (hs0 : MultiVPInv m (sE.eval ρ)) : MultiVPInv (m + 1) st' ∧
    hdr.1 < 2 ^ 60 ∧
    ct.1 < 2 ^ 60 ∧
    (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25 := by
  dsimp only [vSendC, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
  rw [pure_bind, memWFRun_bind] at hmem
  obtain ⟨step1, hStep1, hmem⟩ := hmem
  rcases hs1Eq : step1.1 with _ | s1
  · rw [hs1Eq] at hmem
    dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [memWFRun_pure] at hmem
    subst hmem; cases hEq
  · obtain ⟨htcur, hvrNone, hvsLe, hvrReach, hskSum⟩ := vSendStep1C_wf hOk hStep1 hs1Eq hs0
    have hhdr60 : (s1.2.2.2.2.2.2 : ℕ) < 2 ^ 60 := lt_of_le_of_lt htcur (by show m + 1 < 2 ^ 60; omega)
    rw [hs1Eq] at hmem
    dsimp only [Comp.eval, vpVS, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
      Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rcases hvs1 : s1.2.2.1 with _ | v
    · rw [hvs1] at hmem
      dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_pure] at hmem
      subst hmem
      dsimp only [vpTcur, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hEq
      injection hEq with hTup; rcases Prod.mk.inj hTup with ⟨rfl, hHc⟩
      rcases Prod.mk.inj hHc with ⟨rfl, rfl⟩
      refine ⟨⟨htcur, hvrNone, (fun ss hss => by rw [hvs1] at hss; cases hss),
        fun ep rs hrs => (hvrReach ep rs hrs).mono (Nat.le_succ m),
        le_trans hskSum (Nat.mul_le_mul_right _ (Nat.le_succ m))⟩,
        hhdr60, (by show (0 : ℕ) < 2 ^ 60; decide), encode_some_default_lct_le ℓ n⟩
    · rw [hvs1, memWFRun_bind] at hmem
      obtain ⟨fsOut, hFsSend, hmem⟩ := hmem
      rcases hfsEq : fsOut.1 with _ | ⟨v', ctOut⟩
      · rw [hfsEq] at hmem
        dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem
        subst hmem; cases hEq
      · rw [hfsEq] at hmem
        dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
          Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem
        subst hmem
        dsimp only [vpTcur, vpTcurNat, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
          Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hEq
        injection hEq with hTup; rcases Prod.mk.inj hTup with ⟨rfl, hHc⟩
        rcases Prod.mk.inj hHc with ⟨rfl, rfl⟩
        obtain ⟨hvs', hct60, hctLen⟩ := hOk.fsSend_ok hmq hFsSend
          (fun ss hss => hvsLe ss (hvs1.trans (congrArg some hss))) v' ctOut hfsEq
        dsimp only [vpSetVS, vpMk, vpId, vpRoot, vpVR, vpΓ, vpTcur, vpTcurNat,
          Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
        refine ⟨⟨htcur, hvrNone, fun ss' hss' => by injection hss' with hss'; exact hvs' ss' hss',
          fun ep rs hrs => (hvrReach ep rs hrs).mono (Nat.le_succ m),
          le_trans hskSum (Nat.mul_le_mul_right _ (Nat.le_succ m))⟩,
          hhdr60, hct60, hctLen⟩

attribute [local irreducible] vSendC

private theorem vRecvStep1C_wf {ℓ w n q B0 m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (hOk : MultiHooksOk w n q hk) {Γ'} {hE ctxE pE sE cE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n) ((vRecvStep1C hk hE ctxE pE sE cE).eval ρ) out) {s1} (hEq : out.1 = some (some s1))
    (hs0 : MultiVPInv m (sE.eval ρ)) (ht0Le : ((cE.eval ρ).1.1 : ℕ) ≤ ((sE.eval ρ).2.2.2.2.2.2 : ℕ) + 1) :
    ((cE.eval ρ).1.1 : ℕ) ≤ (s1.2.2.2.2.2.2 : ℕ) ∧ (s1.2.2.2.2.2.2 : ℕ) ≤ m + 1 ∧
    (∀ ep : ℕ, (s1.2.2.2.2.2.2 : ℕ) < ep → s1.2.2.2.1 ep = none) ∧
    (∀ ss, s1.2.2.1 = some (.inl ss) → ss.lastIndex ≤ m) ∧
    (∀ ep rs, s1.2.2.2.1 ep = some (.inl rs) → RSReachB maxForwardJumps m rs) ∧
    (((List.range (s1.2.2.2.2.2.2 + 1)).map (fun ep => unliftRsEntry (s1.2.2.2.1 ep))).map
      optRsSkipCount).sum ≤ m * maxForwardJumps := by
  dsimp only [vRecvStep1C, vpTcurNat, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
  rw [pure_bind] at hmem
  refine memWFRun_decide_ite_elim hmem (fun htEq hmem => ?_) (fun htEq hmem => ?_)
  · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at htEq hmem
    rcases hTn : (cE.eval ρ).1.2 with _ | Tn
    · rw [hTn] at hmem
      dsimp only [Comp.eval, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_pure] at hmem
      subst hmem; cases hEq
    · rw [hTn, memWFRun_bind] at hmem
      obtain ⟨srOut, hStartR, hmem⟩ := hmem
      rcases hsr1 : srOut.1 with _ | (_ | ⟨γ', σ', rsv⟩)
      · rw [hsr1] at hmem
        dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem
        subst hmem; cases hEq
      · rw [hsr1] at hmem
        dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem
        subst hmem; cases hEq
      · rw [hsr1] at hmem
        dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem
        subst hmem
        injection hEq with hOpt; injection hOpt with hs1; subst hs1
        have hsrOk := hOk.startRecv_ok hStartR γ' σ' rsv hsr1
        dsimp only [vpMk, vpId, vpVS, vpVR, vpTcur, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
          Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
        refine ⟨le_rfl, htEq ▸ Nat.add_le_add_right hs0.tcur_le 1,
          fun ep hep => by
            erw [ite_eq_update_of_iff (sE.eval ρ).2.2.2.1 (cE.eval ρ).1.1 (some rsv) ep Iff.rfl]
            rw [Function.update_of_ne (ne_of_gt hep)]
            have hep' : (sE.eval ρ).2.2.2.2.2.2 + 1 < ep := htEq ▸ hep
            exact hs0.vr_gt_none ep (Nat.lt_of_succ_lt hep'),
          hs0.vs_le,
          fun ep rs hrs => ?_,
          ?_⟩
        · erw [ite_eq_update_of_iff (sE.eval ρ).2.2.2.1 (cE.eval ρ).1.1 (some rsv) ep Iff.rfl] at hrs
          by_cases hep : ep = (cE.eval ρ).1.1
          · subst hep
            rw [Function.update_self] at hrs
            injection hrs with hrs
            exact ((hsrOk rs hrs).1).mono (Nat.zero_le m)
          · rw [Function.update_of_ne hep] at hrs
            exact hs0.vr_reach ep rs hrs
        · have hMap : (List.range ((cE.eval ρ).1.1 + 1)).map
              (fun ep => unliftRsEntry (if ep = (cE.eval ρ).1.1 then some rsv else (sE.eval ρ).2.2.2.1 ep)) =
              (List.range ((cE.eval ρ).1.1 + 1)).map
                (fun ep => unliftRsEntry (Function.update (sE.eval ρ).2.2.2.1 (cE.eval ρ).1.1 (some rsv) ep)) :=
            List.map_congr_left fun ep _ =>
              congrArg unliftRsEntry
                (ite_eq_update_of_iff (sE.eval ρ).2.2.2.1 (cE.eval ρ).1.1 (some rsv) ep Iff.rfl)
          erw [hMap]
          rw [htEq, List.range_succ, List.map_append, List.map_append, List.sum_append]
          have hPre : (List.range ((sE.eval ρ).2.2.2.2.2.2 + 1)).map (fun ep => unliftRsEntry
                  (Function.update (sE.eval ρ).2.2.2.1 ((sE.eval ρ).2.2.2.2.2.2 + 1) (some rsv) ep)) =
              (List.range ((sE.eval ρ).2.2.2.2.2.2 + 1)).map (fun ep => unliftRsEntry ((sE.eval ρ).2.2.2.1 ep)) :=
            List.map_congr_left fun ep hep => by
              rw [List.mem_range] at hep
              rw [Function.update_of_ne (Nat.ne_of_lt hep)]
          have hZero : optRsSkipCount (unliftRsEntry (some rsv)) = 0 := by
            rcases rsv with rs | _
            · simp [unliftRsEntry, optRsSkipCount, (hsrOk rs rfl).2]
            · rfl
          simp only [hPre, List.map_cons, List.map_nil, Function.update_self, hZero,
            List.sum_cons, List.sum_nil, Nat.add_zero]
          exact hs0.sk_sum_le
  · dsimp only [Comp.eval, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at htEq hmem
    rw [memWFRun_pure] at hmem
    subst hmem
    injection hEq with hOpt; injection hOpt with hs1; subst hs1
    exact ⟨Nat.le_of_lt_succ (lt_of_le_of_ne ht0Le htEq),
      le_trans hs0.tcur_le (Nat.le_succ m), hs0.vr_gt_none, hs0.vs_le,
      hs0.vr_reach, hs0.sk_sum_le⟩

attribute [local irreducible] vRecvStep1C

private theorem vRecvC_wf {ℓ w n q B0 m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hmq : m + 1 ≤ q)
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (hOk : MultiHooksOk w n q hk) {Γ'} {hE ctxE pE sE cE recE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n) ((vRecvC hk hE ctxE pE sE cE recE).eval ρ) out)
    {st' t' idx mOut} (hEq : out.1 = some (some (st', t', idx, mOut))) (hs0 : MultiVPInv m (sE.eval ρ))
    (hser : 9 * (cE.eval ρ).2.2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    (hrec : ∀ r, recE.eval ρ = some r → (BitCodec.encode (some r.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) :
    MultiVPInv (m + 1) st' ∧
    t' < 2 ^ 60 ∧
    idx < 2 ^ 60 ∧
    (BitCodec.encode (some mOut)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  dsimp only [vRecvC, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    Expr.v6, Expr.v7, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
  rw [pure_bind] at hmem
  split_ifs at hmem with hbad
  · rw [memWFRun_pure] at hmem
    subst hmem; cases hEq
  · have ht0Le : ((cE.eval ρ).1.1 : ℕ) ≤ ((sE.eval ρ).2.2.2.2.2.2 : ℕ) + 1 := by
      by_contra hgt
      have hlt : decide (((sE.eval ρ).2.2.2.2.2.2 : ℕ) + 1 < ((cE.eval ρ).1.1 : ℕ)) = true :=
        decide_eq_true (Nat.lt_of_not_ge hgt)
      apply hbad
      dsimp only [CryptoGames.SM.orE, vpId, vpTcurNat, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
      erw [hlt]
      split_ifs <;> rfl
    rw [memWFRun_bind] at hmem
    obtain ⟨step1, hStep1, hmem⟩ := hmem
    rcases hs1Eq : step1.1 with _ | (_ | s1)
    · rw [hs1Eq] at hmem
      dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_pure] at hmem
      subst hmem; cases hEq
    · rw [hs1Eq] at hmem
      dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_pure] at hmem
      subst hmem; cases hEq
    · obtain ⟨ht0S1, htcurS1, hvrNoneS1, hvsLeS1, hvrReachS1, hskSumS1⟩ :=
        vRecvStep1C_wf hOk hStep1 hs1Eq hs0 ht0Le
      dsimp only [Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at ht0S1
      rw [hs1Eq] at hmem
      dsimp only [Comp.eval, vpVR, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
        Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rcases hv1 : s1.2.2.2.1 (cE.eval ρ).1.1 with _ | v
      · rw [hv1] at hmem
        dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem
        subst hmem; cases hEq
      · rw [hv1, memWFRun_bind] at hmem
        obtain ⟨frOut, hFsRecv, hmem⟩ := hmem
        rcases hfrEq : frOut.1 with _ | (_ | ⟨v', idx0, m0⟩)
        · rw [hfrEq] at hmem
          dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem
          subst hmem; cases hEq
        · rw [hfrEq] at hmem
          dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
            Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem
          subst hmem; cases hEq
        · rw [hfrEq] at hmem
          dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
            Expr.v6, Expr.v7, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem
          subst hmem
          injection hEq with hOpt; injection hOpt with hTup
          rcases Prod.mk.inj hTup with ⟨rfl, hRest⟩
          rcases Prod.mk.inj hRest with ⟨rfl, hRest2⟩
          rcases Prod.mk.inj hRest2 with ⟨rfl, rfl⟩
          obtain ⟨hvr', hidx60, hmLen⟩ := hOk.fsRecv_ok hmq hFsRecv
            (fun rs hrs => hvrReachS1 (cE.eval ρ).1.1 rs (hv1.trans (congrArg some hrs)))
            hser hrec v' idx0 m0 hfrEq
          dsimp only [vpSetVR, vpMk, vpId, vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat,
            Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7,
            Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
          have htset : (fun i => if i = (cE.eval ρ).1.1 then some v' else s1.2.2.2.1 i) =
              Function.update s1.2.2.2.1 (cE.eval ρ).1.1 (some v') :=
            funext fun i => ite_eq_update_of_iff _ _ _ i Iff.rfl
          erw [htset]
          have ht0_60 : ((cE.eval ρ).1.1 : ℕ) < 2 ^ 60 :=
            lt_of_le_of_lt (le_trans ht0S1 htcurS1) (by show m + 1 < 2 ^ 60; omega)
          refine ⟨⟨htcurS1,
            fun ep hep => by
              dsimp only at hep ⊢
              rw [Function.update_of_ne (ne_of_gt (lt_of_le_of_lt ht0S1 hep))]
              exact hvrNoneS1 ep hep,
            fun ss hss => le_trans (hvsLeS1 ss hss) (Nat.le_succ m),
            fun ep rs' hrs' => ?_,
            ?_⟩, ht0_60, hidx60, hmLen⟩
          · dsimp only at hrs'
            by_cases hep : ep = (cE.eval ρ).1.1
            · subst hep
              rw [Function.update_self] at hrs'
              injection hrs' with hrs'
              exact (hvr' rs' hrs').1
            · rw [Function.update_of_ne hep] at hrs'
              exact (hvrReachS1 ep rs' hrs').mono (Nat.le_succ m)
          · dsimp only
            have hUpd : ((List.range (s1.2.2.2.2.2.2 + 1)).map
                (fun ep => unliftRsEntry (Function.update s1.2.2.2.1 (cE.eval ρ).1.1 (some v') ep))) =
                (List.range (s1.2.2.2.2.2.2 + 1)).map
                  (Function.update (fun ep => unliftRsEntry (s1.2.2.2.1 ep))
                    (cE.eval ρ).1.1 (unliftRsEntry (some v'))) :=
              List.map_congr_left fun ep _ => by
                by_cases hep : ep = (cE.eval ρ).1.1
                · subst hep; rw [Function.update_self, Function.update_self]
                · rw [Function.update_of_ne hep, Function.update_of_ne hep]
            rw [hUpd]
            have hK : optRsSkipCount (unliftRsEntry (some v')) ≤
                optRsSkipCount (unliftRsEntry (s1.2.2.2.1 (cE.eval ρ).1.1)) + maxForwardJumps := by
              rcases v' with rs' | _
              · obtain ⟨_, rs, hvEq, hskLe⟩ := hvr' rs' rfl
                have hvEq' : v = .inl rs := hvEq
                rw [hv1, hvEq']
                exact hskLe
              · exact Nat.zero_le _
            have hSum := list_sum_map_update_le optRsSkipCount
              (fun ep => unliftRsEntry (s1.2.2.2.1 ep)) (cE.eval ρ).1.1
              (unliftRsEntry (some v')) maxForwardJumps hK
              (l := List.range (s1.2.2.2.2.2.2 + 1)) List.nodup_range
            calc (((List.range (s1.2.2.2.2.2.2 + 1)).map (Function.update (fun ep => unliftRsEntry (s1.2.2.2.1 ep))
                      (cE.eval ρ).1.1 (unliftRsEntry (some v')))).map optRsSkipCount).sum
                ≤ m * maxForwardJumps + maxForwardJumps := Nat.le_trans hSum (Nat.add_le_add_right hskSumS1 _)
              _ = (m + 1) * maxForwardJumps := (Nat.succ_mul m maxForwardJumps).symm

attribute [local irreducible] vRecvC

private theorem commitEC_wf {ℓ w n q B0 m L : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (hOk : MultiHooksOk w n q hk) {Γ'} {esE sE pE oldE newE posE} {ρ : Env Γ'} {out}
    (hmem : MemWFRun (WF_M ℓ n) ((commitEC hk L esE sE pE oldE newE posE).eval ρ) out)
    (hg : MultiGsInv ℓ n (m + 1) (sE.eval ρ)) (hnew : MultiVPInv (m + 1) (newE.eval ρ))
    (hesG : MultiGsInv ℓ n (m + 1) (esE.eval ρ).1) : MultiGsInv ℓ n (m + 1) out.2.1 ∧
    ∀ s_acc, out.1 = some s_acc → MultiGsInv ℓ n (m + 1) s_acc := by
  dsimp only [commitEC, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
  rw [pure_bind, memWFRun_bind] at hmem
  obtain ⟨cRes, hcMem, hmem⟩ := hmem
  rcases hcEq : cRes.1 with _ | new'
  · rw [hcEq] at hmem
    dsimp only [Comp.eval, esMk, esG, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [memWFRun_pure] at hmem
    subst hmem
    exact ⟨hesG, fun _ h => by cases h⟩
  · have hnewEq := hOk.commit_ok hcMem new' hcEq
    rw [hcEq] at hmem
    dsimp only [Comp.eval, esMk, esG, esAbort, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [memWFRun_pure] at hmem
    subst hmem
    refine ⟨hesG, fun s_acc hs => ?_⟩
    injection hs with hs; subst hs
    have hAcc := cAcceptE_preserves L sE pE newE posE ρ hg hnew
    have hnew' : MultiVPInv (m + 1) new' := hnewEq ▸ hnew
    exact cGsSetStP_preserves hAcc hnew'

attribute [local irreducible] commitEC

private theorem transmitEC_wf {ℓ w n qep q B0 m L Δ qepE : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hmq : m + 1 ≤ q)
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (hOk : MultiHooksOk w n q hk) (π : Policy) {Γ'} {esE argE} {ρ : Env Γ'}
    {out} (hmem : MemWFRun (WF_M ℓ n) ((transmitEC hk L Δ qepE π esE argE).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1)
    {q_tr : Party × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256)}
    (hq_tr : (argE.eval ρ).2.1 = q_tr.2.1)
    (hmSent : (BitCodec.encode (some q_tr.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) :
    sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inl (.inl q_tr))))) out.1 ∧
    MultiGsInv ℓ n (m + 1) out.2.1 := by
  have hesNext := hes.mono (Nat.le_succ m)
  dsimp only [transmitEC, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
  rw [pure_bind] at hmem
  split_ifs at hmem
  · rw [memWFRun_pure] at hmem
    subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
  · rcases hep : (cEpMgmtE Δ qepE (esG (.fst (.var .zero))) (.fst (.snd (.var .zero)))
        (CryptoGames.SM.isSomeE (.snd (.snd (.snd (.var .zero)))))).eval
        (Env.cons (esE.eval ρ, argE.eval ρ) ρ) with _ | s1
    · rw [hep] at hmem
      dsimp only [Comp.eval, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_pure] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · have hs1 := cEpMgmtE_preserves hep hes
      rw [hep] at hmem; dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      split_ifs at hmem
      · dsimp only [Comp.eval, esSetAbort, esMk, esG, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · rw [memWFRun_bind] at hmem
        obtain ⟨vsOut, hVs, hmem⟩ := hmem
        rcases hvsEq : vsOut.1 with _ | ⟨st', hdr, ct⟩
        · rw [hvsEq] at hmem
          dsimp only [Comp.eval, esMk, esG, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem
          subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
        · obtain ⟨hst', hhdr60, hct60, hctLen⟩ := vSendC_wf hq32 hmq hOk hVs hvsEq (pGet_st_inv hs1)
          rw [hvsEq] at hmem
          dsimp only [Comp.eval, esMk, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem
          subst hmem
          refine ⟨sharedWF_df_tr_of_len hWin hℓ hq32 hW hPt q_tr hdr hhdr60 ct hct60 hctLen, ?_⟩
          exact cRecordE_preserves (hs1.mono (Nat.le_succ m)) hst'
            (by dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]; rw [hq_tr]; exact hmSent)

attribute [local irreducible] transmitEC

private theorem challEC_wf {ℓ w n qep q B0 m L Δ qepE : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hmq : m + 1 ≤ q)
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (hOk : MultiHooksOk w n q hk) (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    (hCfgMsg : ∀ {Γ''} (eE : Expr _ Γ'' .nat) (bE : Expr _ Γ'' .bool)
      (m0E m1E : Expr _ Γ'' (.base CKASort.msg)) (ρ' : Env Γ''),
      (cfg.challMsgE eE bE m0E m1E).eval ρ' = m0E.eval ρ' ∨
      (cfg.challMsgE eE bE m0E m1E).eval ρ' = m1E.eval ρ')
    (π : Policy) {Γ'} {esE argE} {ρ : Env Γ'}
    {out} (hmem : MemWFRun (WF_M ℓ n) ((challEC hk L Δ qepE cfg π esE argE).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1)
    {q_ch : Party × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) × Option (BitVec 256)}
    (hq0 : (argE.eval ρ).2.1 = q_ch.2.1) (hq1 : (argE.eval ρ).2.2.1 = q_ch.2.2.1)
    (hm0 : (BitCodec.encode (some q_ch.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
    (hm1 : (BitCodec.encode (some q_ch.2.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) :
    sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inl (.inr q_ch))))) out.1 ∧
    MultiGsInv ℓ n (m + 1) out.2.1 := by
  have hesNext := hes.mono (Nat.le_succ m)
  dsimp only [challEC, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
  rw [pure_bind] at hmem
  split_ifs at hmem
  · rw [memWFRun_pure] at hmem
    subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
  · rcases hep : (cEpMgmtE Δ qepE (esG (.fst (.var .zero))) (.fst (.snd (.var .zero)))
        (CryptoGames.SM.isSomeE (.snd (.snd (.snd (.snd (.var .zero))))))).eval
        (Env.cons (esE.eval ρ, argE.eval ρ) ρ) with _ | s1
    · rw [hep] at hmem
      dsimp only [Comp.eval, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_pure] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · have hs1 := cEpMgmtE_preserves hep hes
      rw [hep] at hmem; dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      split_ifs at hmem
      · rw [memWFRun_pure] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · dsimp only [Comp.eval, esSetAbort, esMk, esG, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · rw [memWFRun_bind] at hmem
        obtain ⟨vsOut, hVs, hmem⟩ := hmem
        rcases hvsEq : vsOut.1 with _ | ⟨st', hdr, ct⟩
        · rw [hvsEq] at hmem
          dsimp only [Comp.eval, esMk, esG, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem
          subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
        · obtain ⟨hst', hhdr60, hct60, hctLen⟩ := vSendC_wf hq32 hmq hOk hVs hvsEq (pGet_st_inv hs1)
          rw [hvsEq] at hmem
          dsimp only [Comp.eval, esMk, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem
          subst hmem
          refine ⟨sharedWF_df_ch_of_fs_len hWin hℓ hq32 hW hPt q_ch hdr hhdr60 ct hct60 hctLen, ?_⟩
          refine cRecordE_preserves (hs1.mono (Nat.le_succ m)) hst' ?_
          dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
          rcases hCfgMsg _ _ _ _ _ with hEqM | hEqM
          · rw [hEqM]; dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]; rw [hq0]; exact hm0
          · rw [hEqM]; dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]; rw [hq1]; exact hm1

attribute [local irreducible] challEC

private theorem deliverEC_wf {ℓ w n qep q B0 m L : ℕ} (maxSkip : ℕ) {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hmq : m + 1 ≤ q)
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (hOk : MultiHooksOk w n q hk) (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    {Γ'} {esE argE} {ρ : Env Γ'}
    {out} (hmem : MemWFRun (WF_M ℓ n) ((deliverEC hk L maxSkip cfg esE argE).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1) {q_dl : Party × Fig8C Pt}
    (hser : 9 * (argE.eval ρ).2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n) :
    sharedWF_df Pt ℓ w n q (.inl (.inl (.inl (.inr q_dl)))) (out.1.map smRrDec) ∧
    MultiGsInv ℓ n (m + 1) out.2.1 := by
  have hesNext := hes.mono (Nat.le_succ m)
  dsimp only [deliverEC, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    Expr.v6, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
  rw [pure_bind] at hmem
  split_ifs at hmem
  · rw [memWFRun_pure] at hmem
    subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
  · rcases hit : (cInTransitE L (esG (.fst (.var .zero))) (CryptoGames.SM.otherE (.fst (.snd (.var .zero))))
        (.snd (.snd (.var .zero)))).eval (Env.cons (esE.eval ρ, argE.eval ρ) ρ) with _ | r1
    · rw [hit] at hmem
      dsimp only [Comp.eval, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_pure] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · have hr1Len := cInTransitE_msg_len hit hes
      rw [hit, memWFRun_bind] at hmem
      obtain ⟨vrOut, hVr, hmem⟩ := hmem
      rcases hvrEq : vrOut.1 with _ | (_ | ⟨st', t', i', m'⟩)
      · rw [hvrEq] at hmem
        dsimp only [Comp.eval, esMk, esG, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · rw [hvrEq] at hmem
        dsimp only [Comp.eval, esMk, esG, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem
        subst hmem
        refine ⟨sharedWF_df_dl_some hWin hℓ hq32 hW hPt q_dl .rejected trivial,
          ite_cGsSetWin_preserves rfl hesNext⟩
      · obtain ⟨hst', ht60, hi60, hmLen⟩ := vRecvC_wf hq32 hmq hOk hVr hvrEq
          (pGet_st_inv hes) hser
          (fun r hr => by injection hr with hr; subst hr; exact hr1Len)
        rw [hvrEq, memWFRun_bind] at hmem
        obtain ⟨accOut, hCommit, hmem⟩ := hmem
        have ⟨hesAcc, hsAccFn⟩ := commitEC_wf hOk hCommit hesNext hst' hesNext
        rcases haccEq : accOut.1 with _ | s_acc
        · rw [haccEq] at hmem
          dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem
          subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesAcc⟩
        · have hsAcc := hsAccFn s_acc haccEq
          rw [haccEq] at hmem
          dsimp only [Comp.eval, esSetG, esMk, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
            Expr.v4, Expr.v5, Expr.v6, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem
          subst hmem
          refine ⟨sharedWF_df_dl_some hWin hℓ hq32 hW hPt q_dl _
            ⟨ht60, hi60, encode_ite_le (Nat.le_of_lt (by change 1 < _; omega)) hmLen⟩,
            ite_cGsSetWin_preserves rfl hsAcc⟩

attribute [local irreducible] deliverEC

private theorem ite_bool_eq_true {α : Type} (b : Bool) (x y : α) :
    (if b = true then x else y) = cond b x y := by cases b <;> rfl

private theorem injectECGen_wf {ℓ w n qep q B0 m L Δ qepE tStar : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hmq : m + 1 ≤ q) (b1 : Bool)
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (hOk : MultiHooksOk w n q hk) (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    {Γ'} {esE argE} {ρ : Env Γ'}
    {out} (hmem : MemWFRun (WF_M ℓ n) ((injectECGen b1 hk L Δ qepE tStar cfg esE argE).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1) {q_ij : Party × Fig8C Pt}
    (hser : 9 * (argE.eval ρ).2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n) :
    sharedWF_df Pt ℓ w n q (.inl (.inl (.inr q_ij))) (out.1.map smRrDec) ∧
    MultiGsInv ℓ n (m + 1) out.2.1 := by
  have hesNext := hes.mono (Nat.le_succ m)
  dsimp only [injectECGen] at hmem
  rw [ite_bool_eq_true] at hmem
  cases b1 <;> (
    dsimp only [cond, injectEC, injectECB1, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
      Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind] at hmem
    refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
    · rw [memWFRun_pure] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · rw [memWFRun_bind] at hmem
      obtain ⟨vrOut, hVr, hmem⟩ := hmem
      rcases hvrEq : vrOut.1 with _ | (_ | ⟨st', t', i', m'⟩)
      · rw [hvrEq] at hmem
        dsimp only [Comp.eval, esMk, esG, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · rw [hvrEq] at hmem
        dsimp only [Comp.eval, esSetH, esMk, esG, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem
        subst hmem
        exact ⟨sharedWF_df_ij_some hWin hℓ hq32 hW hPt q_ij .rejected trivial, hesNext⟩
      · obtain ⟨hst', ht60, hi60, hmLen⟩ := vRecvC_wf hq32 hmq hOk hVr hvrEq
          (pGet_st_inv hes) hser (fun _ h => by cases h)
        rw [hvrEq] at hmem
        dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
        · dsimp only [Comp.eval, esSetH, esMk, esG, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
            Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem
          subst hmem
          exact ⟨sharedWF_df_ij_some hWin hℓ hq32 hW hPt q_ij .rejected trivial, hesNext⟩
        · refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
          · rw [memWFRun_bind] at hmem
            obtain ⟨accOut, hCommit, hmem⟩ := hmem
            have ⟨hesAcc, hsAccFn⟩ := commitEC_wf hOk hCommit hesNext hst' hesNext
            rcases haccEq : accOut.1 with _ | s_acc
            · rw [haccEq] at hmem
              dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
              rw [memWFRun_pure] at hmem
              subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesAcc⟩
            · have hsAcc := hsAccFn s_acc haccEq
              rw [haccEq] at hmem
              dsimp only [Comp.eval, esSetG, esMk, Expr.v0, Expr.v1, Expr.v2,
                Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
              rw [memWFRun_pure] at hmem
              subst hmem
              exact ⟨sharedWF_df_ij_some hWin hℓ hq32 hW hPt q_ij _ ⟨ht60, hi60, hmLen⟩, hsAcc⟩
          · dsimp only [Comp.eval, esSetG, esSetH, esMk, esG, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
              Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
            rw [memWFRun_pure] at hmem
            subst hmem
            exact ⟨sharedWF_df_ij_some hWin hℓ hq32 hW hPt q_ij .rejected trivial,
              ite_cGsSetWin_preserves rfl hesNext⟩
  )

private theorem injectEC_wf {ℓ w n qep q B0 m L Δ qepE : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hmq : m + 1 ≤ q)
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (hOk : MultiHooksOk w n q hk) (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    {Γ'} {esE argE} {ρ : Env Γ'}
    {out} (hmem : MemWFRun (WF_M ℓ n) ((injectEC hk L Δ qepE cfg esE argE).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1) {q_ij : Party × Fig8C Pt}
    (hser : 9 * (argE.eval ρ).2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n) :
    sharedWF_df Pt ℓ w n q (.inl (.inl (.inr q_ij))) (out.1.map smRrDec) ∧
    MultiGsInv ℓ n (m + 1) out.2.1 :=
  injectECGen_wf hWin hℓ hq32 hW hPt hmq false (tStar := 0) hOk cfg hmem hes hser

attribute [local irreducible] injectEC injectECB1

set_option maxHeartbeats 400000 in
private theorem deliverForgeECGen_wf {ℓ w n qep q B0 m L Δ qepE tStar : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hmq : m + 1 ≤ q) (b1 : Bool)
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (hOk : MultiHooksOk w n q hk) (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    {Γ'} {esE argE} {ρ : Env Γ'} {out} (hmem : MemWFRun (WF_M ℓ n)
      ((deliverForgeECGen b1 hk L Δ qepE tStar cfg esE argE).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1) {q_df : Party × Fig8C Pt × Fig8C Pt}
    (hser : 9 * (argE.eval ρ).2.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n) :
    sharedWF_df Pt ℓ w n q (.inr q_df) (out.1.map smRrDec) ∧
    MultiGsInv ℓ n (m + 1) out.2.1 := by
  have hesNext := hes.mono (Nat.le_succ m)
  dsimp only [deliverForgeECGen] at hmem
  rw [ite_bool_eq_true] at hmem
  cases b1 <;> (
    dsimp only [cond, deliverForgeEC, deliverForgeECB1, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind] at hmem
    refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
    · rw [memWFRun_pure] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · rcases hit : (cInTransitE L (esG (.fst (.var .zero))) (CryptoGames.SM.otherE (.fst (.snd (.var .zero))))
          (.fst (.snd (.snd (.var .zero))))).eval (Env.cons (esE.eval ρ, argE.eval ρ) ρ) with _ | r1
      · rw [hit] at hmem
        dsimp only [Comp.eval, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · rw [hit] at hmem
        dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
        · rw [memWFRun_pure] at hmem
          subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
        · rw [memWFRun_bind] at hmem
          obtain ⟨vrOut, hVr, hmem⟩ := hmem
          rcases hvrEq : vrOut.1 with _ | (_ | ⟨st', t', i', m'⟩)
          · rw [hvrEq] at hmem
            dsimp only [Comp.eval, esMk, esG, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
            rw [memWFRun_pure] at hmem
            subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
          · rw [hvrEq] at hmem
            dsimp only [Comp.eval, esSetH, esMk, esG, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
              Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
            rw [memWFRun_pure] at hmem
            subst hmem
            exact ⟨sharedWF_df_df_some hWin hℓ hq32 hW hPt q_df .rejected trivial, hesNext⟩
          · obtain ⟨hst', ht60, hi60, hmLen⟩ := vRecvC_wf hq32 hmq hOk hVr hvrEq
              (pGet_st_inv hes) hser (fun _ h => by cases h)
            rw [hvrEq] at hmem
            dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
              Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
            refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
            · dsimp only [Comp.eval, esSetH, esMk, esG, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
                Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
              rw [memWFRun_pure] at hmem
              subst hmem
              exact ⟨sharedWF_df_df_some hWin hℓ hq32 hW hPt q_df .rejected trivial, hesNext⟩
            · refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
              · rw [memWFRun_bind] at hmem
                obtain ⟨accOut, hCommit, hmem⟩ := hmem
                have ⟨hesAcc, hsAccFn⟩ := commitEC_wf hOk hCommit hesNext hst' hesNext
                rcases haccEq : accOut.1 with _ | s_acc
                · rw [haccEq] at hmem
                  dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
                  rw [memWFRun_pure] at hmem
                  subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesAcc⟩
                · have hsAcc := hsAccFn s_acc haccEq
                  rw [haccEq] at hmem
                  dsimp only [Comp.eval, esSetG, esMk, Expr.v0, Expr.v1, Expr.v2,
                    Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
                  rw [memWFRun_pure] at hmem
                  subst hmem
                  exact ⟨sharedWF_df_df_some hWin hℓ hq32 hW hPt q_df _ ⟨ht60, hi60, hmLen⟩, hsAcc⟩
              · dsimp only [Comp.eval, esSetG, esSetH, esMk, esG, Expr.v0, Expr.v1, Expr.v2,
                  Expr.v3, Expr.v4, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
                rw [memWFRun_pure] at hmem
                subst hmem
                exact ⟨sharedWF_df_df_some hWin hℓ hq32 hW hPt q_df .rejected trivial,
                  ite_cGsSetWin_preserves rfl hesNext⟩
  )

private theorem deliverForgeEC_wf {ℓ w n qep q B0 m L Δ qepE : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hmq : m + 1 ≤ q)
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (hOk : MultiHooksOk w n q hk) (cfg : ConfigEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0))
    {Γ'} {esE argE} {ρ : Env Γ'}
    {out} (hmem : MemWFRun (WF_M ℓ n) ((deliverForgeEC hk L Δ qepE cfg esE argE).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1) {q_df : Party × Fig8C Pt × Fig8C Pt}
    (hser : 9 * (argE.eval ρ).2.2.2.2.1.1.length ≤ sessQueryMaxF8 ℓ n) :
    sharedWF_df Pt ℓ w n q (.inr q_df) (out.1.map smRrDec) ∧
    MultiGsInv ℓ n (m + 1) out.2.1 :=
  deliverForgeECGen_wf hWin hℓ hq32 hW hPt hmq false (tStar := 0) hOk cfg hmem hes hser

attribute [local irreducible] deliverForgeEC deliverForgeECB1

private theorem corrECBoth_wf {ℓ w n q B0 m L l : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hmq : m < q) (shifted : Bool)
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (hOk : MultiHooksOk w n q hk) (π : Policy) {Γ'} {esE pE} {ρ : Env Γ'} {out} (hmem : MemWFRun (WF_M ℓ n)
      (((if shifted then corrECShiftedPaper hk L l π esE pE else corrECPaper hk L π esE pE)).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1) (P : Party) :
    sharedWF_df Pt ℓ w n q (.inl (.inr P)) (out.1.map ckaPsDec) ∧ MultiGsInv ℓ n (m + 1) out.2.1 := by
  have hesNext := hes.mono (Nat.le_succ m)
  rw [ite_bool_eq_true] at hmem
  cases shifted <;> (
    dsimp only [cond, corrECPaper, corrECShiftedPaper, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval,
      Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind] at hmem
    split_ifs at hmem
    · rw [memWFRun_pure] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · dsimp only [Comp.eval, esSetAbort, esMk, esG, Expr.v0, Expr.eval,
        Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_pure] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · rw [memWFRun_bind] at hmem
      obtain ⟨revOut, hRev, hmem⟩ := hmem
      rcases hrevEq : revOut.1 with _ | ps
      · rw [hrevEq] at hmem
        dsimp only [Comp.eval, esMk, esG, Expr.v0, Expr.v1, Expr.eval,
          Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · have hCr := hOk.reveal_ok hmq hRev (pGet_st_inv hes) ps P hrevEq
        rw [hrevEq] at hmem
        dsimp only [Comp.eval, esMk, Expr.v0, Expr.v1, Expr.v2, Expr.eval,
          Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem
        subst hmem
        exact ⟨hCr, by first | exact cAfterCorrE_preserves hesNext | exact cAfterCorrShiftedE_preserves hesNext⟩
  )

private theorem corrECPaper_wf {ℓ w n q B0 m L : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hmq : m < q)
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (hOk : MultiHooksOk w n q hk) (π : Policy) {Γ'} {esE pE} {ρ : Env Γ'}
    {out} (hmem : MemWFRun (WF_M ℓ n) ((corrECPaper hk L π esE pE).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1) (P : Party) :
    sharedWF_df Pt ℓ w n q (.inl (.inr P)) (out.1.map ckaPsDec) ∧
    MultiGsInv ℓ n (m + 1) out.2.1 :=
  corrECBoth_wf hmq false (l := 0) hOk π hmem hes P

private theorem corrECShiftedPaper_wf {ℓ w n q B0 m L l : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hmq : m < q)
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (hOk : MultiHooksOk w n q hk) (π : Policy) {Γ'} {esE pE} {ρ : Env Γ'}
    {out} (hmem : MemWFRun (WF_M ℓ n) ((corrECShiftedPaper hk L l π esE pE).eval ρ) out)
    (hes : MultiGsInv ℓ n m (esE.eval ρ).1) (P : Party) :
    sharedWF_df Pt ℓ w n q (.inl (.inr P)) (out.1.map ckaPsDec) ∧
    MultiGsInv ℓ n (m + 1) out.2.1 :=
  corrECBoth_wf hmq true hOk π hmem hes P

attribute [local irreducible] corrECPaper corrECShiftedPaper

private theorem implECDFPaper_wf {ℓ w n qep q B0 m L Δ qepE : ℕ} (maxSkip : ℕ) {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hmq : m + 1 ≤ q)
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (hOk : MultiHooksOk w n q hk) (mo : Mode) (t : (Fig8DFG Pt ℓ).Domain) (ht : dfQueryFit Pt ℓ n t)
    (es0 : (esTy (mVpTy ℓ Pt) hsT).denote) (hes : MultiGsInv ℓ n m es0.1) {out} (hmem : MemWFRun (WF_M ℓ n)
      ((implECDFPaper hk L Δ qepE maxSkip
        (modeCfgEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) mo) mo.policy
        (.var .zero) (.var (.succ .zero))).eval
        (.cons es0 (.cons ((prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).qenc t) .nil))) out) :
    sharedWF_df Pt ℓ w n q t
      ((prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).rdec t out.1) ∧
    MultiGsInv ℓ n (m + 1) out.2.1 := by
  have hCfgMsg : ∀ {Γ''} (eE : Expr _ Γ'' .nat) (bE : Expr _ Γ'' .bool)
      (m0E m1E : Expr _ Γ'' (.base CKASort.msg)) (ρ' : Env Γ''),
      ((modeCfgEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) mo).challMsgE eE bE m0E m1E).eval ρ' =
        m0E.eval ρ' ∨
      ((modeCfgEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) mo).challMsgE eE bE m0E m1E).eval ρ' =
        m1E.eval ρ' := fun _ bE _ _ ρ' => by
    dsimp only [modeCfgEC, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
    by_cases hb : bE.eval ρ' = true <;> simp [hb]
  rcases t with (((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · dsimp only [implECDFPaper, implECPaper, prngSMCodecDF, ckaSMCodecDF, ckaSMCodec,
      Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨p1, hp1, hmem⟩ := hmem
    rw [pure_bind, memWFRun_bind] at hp1
    obtain ⟨p0, hp0, hp1⟩ := hp1
    rw [memWFRun_pure] at hp1 hmem
    subst hp1; subst hmem
    exact transmitEC_wf hWin hℓ hq32 hW hPt hmq hOk mo.policy hp0 hes rfl (dfQueryFit_tr_msg_len_le ht)
  · obtain ⟨hm0, hm1⟩ := dfQueryFit_ch_msg_len_le ht
    dsimp only [implECDFPaper, implECPaper, prngSMCodecDF, ckaSMCodecDF, ckaSMCodec,
      Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨p1, hp1, hmem⟩ := hmem
    rw [pure_bind, memWFRun_bind] at hp1
    obtain ⟨p0, hp0, hp1⟩ := hp1
    rw [memWFRun_pure] at hp1 hmem
    subst hp1; subst hmem
    exact challEC_wf hWin hℓ hq32 hW hPt hmq hOk _ hCfgMsg mo.policy hp0 hes rfl rfl hm0 hm1
  · dsimp only [implECDFPaper, implECPaper, prngSMCodecDF, ckaSMCodecDF, ckaSMCodec,
      Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨p1, hp1, hmem⟩ := hmem
    rw [pure_bind, memWFRun_bind] at hp1
    obtain ⟨p0, hp0, hp1⟩ := hp1
    rw [memWFRun_pure] at hp1 hmem
    subst hp1; subst hmem
    exact deliverEC_wf maxSkip hWin hℓ hq32 hW hPt hmq hOk _ hp0 hes (dfQueryFit_dl_ser_le ht)
  · dsimp only [implECDFPaper, implECPaper, prngSMCodecDF, ckaSMCodecDF, ckaSMCodec,
      Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨p1, hp1, hmem⟩ := hmem
    rw [pure_bind, memWFRun_bind] at hp1
    obtain ⟨p0, hp0, hp1⟩ := hp1
    rw [memWFRun_pure] at hp1 hmem
    subst hp1; subst hmem
    exact injectEC_wf hWin hℓ hq32 hW hPt hmq hOk _ hp0 hes (dfQueryFit_ij_ser_le ht)
  · dsimp only [implECDFPaper, implECPaper, prngSMCodecDF, ckaSMCodecDF, ckaSMCodec,
      Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨p1, hp1, hmem⟩ := hmem
    rw [pure_bind, memWFRun_bind] at hp1
    obtain ⟨p0, hp0, hp1⟩ := hp1
    rw [memWFRun_pure] at hp1 hmem
    subst hp1; subst hmem
    exact corrECPaper_wf (Nat.lt_of_succ_le hmq) hOk mo.policy hp0 hes P
  · dsimp only [implECDFPaper, prngSMCodecDF, ckaSMCodecDF, Comp.eval,
      Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨p0, hp0, hmem⟩ := hmem
    rw [memWFRun_pure] at hmem
    subst hmem
    exact deliverForgeEC_wf hWin hℓ hq32 hW hPt hmq hOk _ hp0 hes (dfQueryFit_df_ser_le ht)

private theorem implECDFShiftedPaperGen_wf {ℓ w n qep q B0 m L l Δ qepE tStar : ℕ}
    (b1 : Bool) (maxSkip : ℕ) {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hmq : m + 1 ≤ q)
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} {hsT : Ty _}
    {hk : HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
      (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) hsT}
    (hOk : MultiHooksOk w n q hk) (mo' : Mode) (t : (Fig8DFG Pt ℓ).Domain) (ht : dfQueryFit Pt ℓ n t)
    (es0 : (esTy (mVpTy ℓ Pt) hsT).denote) (hes : MultiGsInv ℓ n m es0.1) {out} (hmem : MemWFRun (WF_M ℓ n)
      ((implECDFShiftedPaperGen b1 hk L l Δ qepE maxSkip tStar
        (modeCfgEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) mo') mo'.policy
        (.var .zero) (.var (.succ .zero))).eval
        (.cons es0 (.cons ((prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).qenc t) .nil))) out) :
    sharedWF_df Pt ℓ w n q t
      ((prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).rdec t out.1) ∧
    MultiGsInv ℓ n (m + 1) out.2.1 := by
  have hCfgMsg : ∀ {Γ''} (eE : Expr _ Γ'' .nat) (bE : Expr _ Γ'' .bool)
      (m0E m1E : Expr _ Γ'' (.base CKASort.msg)) (ρ' : Env Γ''),
      ((modeCfgEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) mo').challMsgE eE bE m0E m1E).eval ρ' =
        m0E.eval ρ' ∨
      ((modeCfgEC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) mo').challMsgE eE bE m0E m1E).eval ρ' =
        m1E.eval ρ' := fun _ bE _ _ ρ' => by
    dsimp only [modeCfgEC, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
    by_cases hb : bE.eval ρ' = true <;> simp [hb]
  rcases t with (((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · dsimp only [implECDFShiftedPaperGen, implECShiftedPaperGen, prngSMCodecDF, ckaSMCodecDF,
      ckaSMCodec, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨p1, hp1, hmem⟩ := hmem
    rw [pure_bind, memWFRun_bind] at hp1
    obtain ⟨p0, hp0, hp1⟩ := hp1
    rw [memWFRun_pure] at hp1 hmem
    subst hp1; subst hmem
    exact transmitEC_wf hWin hℓ hq32 hW hPt hmq hOk mo'.policy hp0 hes rfl (dfQueryFit_tr_msg_len_le ht)
  · obtain ⟨hm0, hm1⟩ := dfQueryFit_ch_msg_len_le ht
    dsimp only [implECDFShiftedPaperGen, implECShiftedPaperGen, prngSMCodecDF, ckaSMCodecDF,
      ckaSMCodec, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨p1, hp1, hmem⟩ := hmem
    rw [pure_bind, memWFRun_bind] at hp1
    obtain ⟨p0, hp0, hp1⟩ := hp1
    rw [memWFRun_pure] at hp1 hmem
    subst hp1; subst hmem
    exact challEC_wf hWin hℓ hq32 hW hPt hmq hOk _ hCfgMsg mo'.policy hp0 hes rfl rfl hm0 hm1
  · dsimp only [implECDFShiftedPaperGen, implECShiftedPaperGen, prngSMCodecDF, ckaSMCodecDF,
      ckaSMCodec, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨p1, hp1, hmem⟩ := hmem
    rw [pure_bind, memWFRun_bind] at hp1
    obtain ⟨p0, hp0, hp1⟩ := hp1
    rw [memWFRun_pure] at hp1 hmem
    subst hp1; subst hmem
    exact deliverEC_wf maxSkip hWin hℓ hq32 hW hPt hmq hOk _ hp0 hes (dfQueryFit_dl_ser_le ht)
  · dsimp only [implECDFShiftedPaperGen, implECShiftedPaperGen, prngSMCodecDF, ckaSMCodecDF,
      ckaSMCodec, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨p1, hp1, hmem⟩ := hmem
    rw [pure_bind, memWFRun_bind] at hp1
    obtain ⟨p0, hp0, hp1⟩ := hp1
    rw [memWFRun_pure] at hp1 hmem
    subst hp1; subst hmem
    exact injectECGen_wf hWin hℓ hq32 hW hPt hmq b1 hOk _ hp0 hes (dfQueryFit_ij_ser_le ht)
  · dsimp only [implECDFShiftedPaperGen, implECShiftedPaperGen, prngSMCodecDF, ckaSMCodecDF,
      ckaSMCodec, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨p1, hp1, hmem⟩ := hmem
    rw [pure_bind, memWFRun_bind] at hp1
    obtain ⟨p0, hp0, hp1⟩ := hp1
    rw [memWFRun_pure] at hp1 hmem
    subst hp1; subst hmem
    exact corrECShiftedPaper_wf (Nat.lt_of_succ_le hmq) hOk mo'.policy hp0 hes P
  · dsimp only [implECDFShiftedPaperGen, prngSMCodecDF, ckaSMCodecDF, Comp.eval,
      Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨p0, hp0, hmem⟩ := hmem
    rw [memWFRun_pure] at hmem
    subst hmem
    exact deliverForgeECGen_wf hWin hℓ hq32 hW hPt hmq b1 hOk _ hp0 hes (dfQueryFit_df_ser_le ht)

/-! ### `MemWFRun` Query Helpers & Hook Instances (`hooksFSMultiC`, `hooksFSMultiDFBucketPaperModeC`) -/

private theorem memWFRun_query_tr {ℓ n : ℕ} {Pt : Type}
    {sIdx : ℕ} {arg : Header Pt × (LibsignalMsgPublicPart × Plain ℓ)} {y} (h : MemWFRun (WF_M ℓ n (Pt := Pt))
      ((fun x => x) <$> liftM (OracleSpec.query
        (spec := unifSpec + OracleSpec.sigma (fun _ : ℕ =>
          CryptoGames.FSAEAD.spec (RatchetSenderState (BitVec 256))
            (RatchetReceiverState (BitVec 256) (BitVec 256)) (Header Pt)
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
        (.inr ⟨sIdx, .inl (.inl (.inl (.inl (.inl arg))))⟩))) y) :
    ∀ ct, y = some ct → ct.1 < 2 ^ 60 ∧ (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25 := by
  erw [memWFRun_map] at h
  obtain ⟨ans, hQ, rfl⟩ := h
  exact (memWFRun_chal_query (WF_W := WF_M ℓ n (Pt := Pt)) ⟨sIdx, .inl (.inl (.inl (.inl (.inl arg))))⟩ ans).mp hQ

private theorem memWFRun_query_ch {ℓ n : ℕ} {Pt : Type} {sIdx : ℕ}
    {arg : Header Pt × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ)} {y}
    (h : MemWFRun (WF_M ℓ n (Pt := Pt)) ((fun x => x) <$> liftM (OracleSpec.query
        (spec := unifSpec + OracleSpec.sigma (fun _ : ℕ =>
          CryptoGames.FSAEAD.spec (RatchetSenderState (BitVec 256))
            (RatchetReceiverState (BitVec 256) (BitVec 256)) (Header Pt)
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
        (.inr ⟨sIdx, .inl (.inl (.inl (.inl (.inr arg))))⟩))) y) :
    ∀ ct, y = some ct → ct.1 < 2 ^ 60 ∧ (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25 := by
  erw [memWFRun_map] at h
  obtain ⟨ans, hQ, rfl⟩ := h
  exact (memWFRun_chal_query (WF_W := WF_M ℓ n (Pt := Pt)) ⟨sIdx, .inl (.inl (.inl (.inl (.inr arg))))⟩ ans).mp hQ

private theorem memWFRun_query_cs {ℓ n : ℕ} {Pt : Type} {sIdx : ℕ} {u : PUnit} {y}
    (h : MemWFRun (WF_M ℓ n (Pt := Pt)) ((fun x => x) <$> liftM (OracleSpec.query
        (spec := unifSpec + OracleSpec.sigma (fun _ : ℕ =>
          CryptoGames.FSAEAD.spec (RatchetSenderState (BitVec 256))
            (RatchetReceiverState (BitVec 256) (BitVec 256)) (Header Pt)
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
        (.inr ⟨sIdx, .inl (.inl (.inl (.inr u)))⟩))) y) :
    ∀ ss, y = some ss → ss.lastIndex < 2 ^ 60 := by
  rcases u with ⟨⟩
  erw [memWFRun_map] at h
  obtain ⟨ans, hQ, rfl⟩ := h
  exact (memWFRun_chal_query (WF_W := WF_M ℓ n (Pt := Pt)) ⟨sIdx, .inl (.inl (.inl (.inr ())))⟩ ans).mp hQ

private theorem memWFRun_query_dl {ℓ n : ℕ} {Pt : Type}
    {sIdx : ℕ} {hdr : Header Pt} {eIn : ℕ × LibsignalCiphertextWithSalt32}
    (hser : 9 * eIn.2.1.1.length ≤ sessQueryMaxF8 ℓ n) {y} (h : MemWFRun (WF_M ℓ n (Pt := Pt))
      (Option.map CryptoGames.PRFPRNG.fsHdrRrEnc <$> liftM (OracleSpec.query
        (spec := unifSpec + OracleSpec.sigma (fun _ : ℕ =>
          CryptoGames.FSAEAD.spec (RatchetSenderState (BitVec 256))
            (RatchetReceiverState (BitVec 256) (BitVec 256)) (Header Pt)
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
        (.inr ⟨sIdx, .inl (.inr (hdr, eIn))⟩))) y) :
    ∀ msgIdx mo', y = some (.inr (msgIdx, mo')) → msgIdx < 2 ^ 60 ∧
      (∀ m, mo' = some m → (BitCodec.encode (some m)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) := by
  erw [memWFRun_map] at h
  obtain ⟨ans, hQ, hDec⟩ := h
  have hQ' := (memWFRun_chal_query (WF_W := WF_M ℓ n (Pt := Pt)) ⟨sIdx, .inl (.inr (hdr, eIn))⟩ ans).mp hQ
  intro msgIdx mo' hy
  rw [← hDec] at hy
  rcases ans with _ | (_ | ⟨i0, optPm⟩)
  · cases hy
  · cases hy
  · dsimp only [Option.map, CryptoGames.PRFPRNG.fsHdrRrEnc] at hy
    injection hy with hSum; injection hSum with hP
    rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
    exact hQ' hser i0 optPm rfl

private theorem memWFRun_query_ij {ℓ n : ℕ} {Pt : Type}
    {sIdx : ℕ} {hdr : Header Pt} {eIn : ℕ × LibsignalCiphertextWithSalt32}
    (hser : 9 * eIn.2.1.1.length ≤ sessQueryMaxF8 ℓ n) {y} (h : MemWFRun (WF_M ℓ n (Pt := Pt))
      (Option.map CryptoGames.PRFPRNG.fsHdrRrEnc <$> liftM (OracleSpec.query
        (spec := unifSpec + OracleSpec.sigma (fun _ : ℕ =>
          CryptoGames.FSAEAD.spec (RatchetSenderState (BitVec 256))
            (RatchetReceiverState (BitVec 256) (BitVec 256)) (Header Pt)
            (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
        (.inr ⟨sIdx, .inr (hdr, eIn)⟩))) y) :
    ∀ msgIdx mo', y = some (.inr (msgIdx, mo')) → msgIdx < 2 ^ 60 ∧
      (∀ m, mo' = some m → (BitCodec.encode (some m)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) := by
  erw [memWFRun_map] at h
  obtain ⟨ans, hQ, hDec⟩ := h
  have hQ' := (memWFRun_chal_query (WF_W := WF_M ℓ n (Pt := Pt)) ⟨sIdx, .inr (hdr, eIn)⟩ ans).mp hQ
  intro msgIdx mo' hy
  rw [← hDec] at hy
  rcases ans with _ | (_ | ⟨i0, optPm⟩)
  · cases hy
  · cases hy
  · dsimp only [Option.map, CryptoGames.PRFPRNG.fsHdrRrEnc] at hy
    injection hy with hSum; injection hSum with hP
    rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
    exact hQ' hser i0 optPm rfl

private theorem fsAtomicB_initReceiver_ok {ℓ B0 : ℕ} {Pt : Type}
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (k : BitVec 256) :
    RSReachB maxForwardJumps 0 ((fsAtomicB C ℓ encT idOf B0).initReceiver k) ∧
    ((fsAtomicB C ℓ encT idOf B0).initReceiver k).skippedKeys = [] :=
  ⟨⟨⟨Nat.zero_le _, fun _ hp => nomatch hp⟩, Nat.zero_le _⟩, rfl⟩

private theorem unliftMultiVRE_eq_of_vpInv {ℓ B0 m : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} (q : ℕ) (hmq : m < q) {Γ}
    {vRE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ _}
    {rngE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ _} {ρ : Env Γ}
    {vp : mVpDen ℓ Pt} (hvp : MultiVPInv m vp) (hvR : vRE.eval ρ = vp.2.2.2.1)
    (hRng : rngE.eval ρ = (List.range (q + 1)).reverse) :
    (unliftMultiVRE (q + 1) vRE rngE).eval ρ = fun ep => unliftRsEntry (vp.2.2.2.1 ep) := by
  dsimp only [unliftMultiVRE, unliftMultiEntryE,
    Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
  rw [hvR, hRng, List.take_of_length_le (by simp)]
  refine Eq.trans (b := List.foldr (fun x acc => Function.update acc x (unliftRsEntry (vp.2.2.2.1 x)))
    (fun _ => none) (List.range (q + 1)).reverse) ?_ ?_
  · congr 1; funext x acc j
    by_cases hjx : j = x
    · subst hjx; rcases vp.2.2.2.1 j with _ | (_ | _) <;> simp [Function.update, unliftRsEntry]
    · simp [Function.update, hjx]
  · funext ep
    rw [foldr_update_apply]
    simp only [List.mem_reverse, List.mem_range]
    by_cases hlt : ep < q + 1
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hgt : (vp.2.2.2.2.2.2 : ℕ) < ep :=
        lt_of_le_of_lt hvp.tcur_le (lt_of_lt_of_le (Nat.lt_succ_of_lt hmq) (Nat.le_of_not_lt hlt))
      rw [hvp.vr_gt_none ep hgt]; rfl

private theorem unliftMultiDFVRE_eq_of_vpInv {ℓ B0 m : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt} (q : ℕ) (hmq : m < q) {Γ}
    {vRE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ _}
    {rngE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ _} {ρ : Env Γ}
    {vp : mVpDen ℓ Pt} (hvp : MultiVPInv m vp) (hvR : vRE.eval ρ = vp.2.2.2.1)
    (hRng : rngE.eval ρ = (List.range (q + 1)).reverse) :
    (unliftMultiDFVRE (q + 1) vRE rngE).eval ρ = fun ep => unliftRsEntry (vp.2.2.2.1 ep) := by
  dsimp only [unliftMultiDFVRE, unliftMultiDFEntryE,
    Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
  rw [hvR, hRng, List.take_of_length_le (by simp)]
  refine Eq.trans (b := List.foldr (fun x acc => Function.update acc x (unliftRsEntry (vp.2.2.2.1 x)))
    (fun _ => none) (List.range (q + 1)).reverse) ?_ ?_
  · congr 1; funext x acc j
    by_cases hjx : j = x
    · subst hjx; rcases vp.2.2.2.1 j with _ | (_ | _) <;> simp [Function.update, unliftRsEntry]
    · simp [Function.update, hjx]
  · funext ep
    rw [foldr_update_apply]
    simp only [List.mem_reverse, List.mem_range]
    by_cases hlt : ep < q + 1
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hgt : (vp.2.2.2.2.2.2 : ℕ) < ep :=
        lt_of_le_of_lt hvp.tcur_le (lt_of_lt_of_le (Nat.lt_succ_of_lt hmq) (Nat.le_of_not_lt hlt))
      rw [hvp.vr_gt_none ep hgt]; rfl

private theorem realParty_sharedWF_df_cr {ℓ w n qep q B0 m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hmq : m < q)
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ} {vpE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ _}
    {ssE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ _}
    {vR'E : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ _} {ρ : Env Γ}
    {vp : mVpDen ℓ Pt} (hvp : MultiVPInv m vp) (hvpEq : vpE.eval ρ = vp)
    (hss60 : ∀ ss, ssE.eval ρ = some ss → ss.lastIndex < 2 ^ 60)
    (hvR' : vR'E.eval ρ = fun ep => unliftRsEntry (vp.2.2.2.1 ep)) (P : Party) :
    sharedWF_df Pt ℓ w n q (.inl (.inr P))
      (some (ckaPsDec ((realPartyE vpE (vpΓ vpE) (vpRoot vpE) ssE vR'E).eval ρ))) := by
  have hm60 : (m + 1) * 25001 < 2 ^ 60 := by
    have h1 : m + 1 < 2 ^ 31 := by omega
    have h2 : (25001 : ℕ) < 2 ^ 15 := by decide
    exact lt_trans (Nat.mul_lt_mul'' h1 h2) (by decide : 2 ^ 31 * 2 ^ 15 < 2 ^ 60)
  dsimp only [realPartyE, vpMk, vpId, vpRoot, vpΓ, vpTcur, vpTcurNat, ckaPsDec,
    Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
  rw [hvpEq, hvR']
  refine sharedWF_df_cr_some hWin hℓ hq32 hW hPt P _ (Nat.le_trans hvp.tcur_le (by omega))
    (fun ep hep => by
      dsimp only
      rw [hvp.vr_gt_none ep hep]; rfl)
    hss60
    (fun ep rs hrs => by
      dsimp only at hrs
      rcases hv0 : vp.2.2.2.1 ep with _ | (rs0 | _)
      · rw [hv0] at hrs; cases hrs
      · rw [hv0] at hrs; injection hrs with hrs; subst hrs
        have hR := hvp.vr_reach ep rs0 hv0
        have hLast := hR.1.1
        have hmfj : maxForwardJumps = 25000 := rfl
        rw [hmfj] at hLast
        exact ⟨by omega, fun p hp => by
          have hp0 := hR.1.2 p hp; omega⟩
      · rw [hv0] at hrs; cases hrs)
    (by
      dsimp only
      have h1 := hvp.sk_sum_le
      have hmfj : maxForwardJumps = 25000 := rfl
      rw [hmfj] at h1
      omega)

attribute [local irreducible]
  CryptoGames.SM.Construction.fsTransFindE
  CryptoGames.SM.Construction.fsTransFilterE
  CryptoGames.SM.Construction.fsMultiHsGetBookAt
  CryptoGames.SM.Construction.fsMultiHsSetBookAt
  CryptoGames.SM.Construction.fsMultiHsSetLfWin
  CryptoGames.SM.Construction.regSessMultiE
  CryptoGames.SM.Construction.regSessOptMultiE
  CryptoGames.SM.Construction.fsMultiDFBucketHsGetBookAt
  CryptoGames.SM.Construction.fsMultiDFBucketHsSetBookAt
  CryptoGames.SM.Construction.fsMultiDFBucketHsSetLfWin
  CryptoGames.SM.Construction.regSessMultiDFBucketE
  CryptoGames.SM.Construction.regSessOptMultiDFBucketE
  CryptoGames.SM.Construction.anyExtMultiDFVRE
  CryptoGames.SM.Construction.validGuessBucketParPaperE
  CryptoGames.SM.Construction.postLeakDFBucketE

private theorem fsMultiFsSendC_wf {ℓ n q B0 Δcka m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (la : Bool) (hmq : m + 1 ≤ q)
    {Γ'} (hE ctxE pE tE ssvE hdrE mE pairE) (ρ : Env Γ') {out} (hmem : MemWFRun (WF_M ℓ n)
      ((fsMultiFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE :
        Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt) _ _).eval ρ) out)
    (hssLe : ∀ ss, ssvE.eval ρ = .inl ss → ss.lastIndex ≤ m) (ssv' : _) (ct : _) (hOut : out.1 = some (ssv', ct)) :
    (∀ ss', ssv' = .inl ss' → ss'.lastIndex ≤ m + 1) ∧ ct.1 < 2 ^ 60 ∧
    (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25 := by
  cases la with
  | true =>
    dsimp only [fsMultiFsSendC, ite_true_eq_true, Comp.eval, Expr.v0, Expr.v1,
      Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind] at hmem
    dsimp only at hmem
    generalize hssv : ssvE.eval ρ = ssv0 at hmem
    rcases ssv0 with ss | sIdx
    · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_pure] at hmem; subst hmem
      dsimp only [fig8CkaOpsShallow, ckaSchemeOps, ckaOps, Expr.v0, Expr.v1, Expr.v2,
        Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hOut
      injection hOut with hP; rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
      have hLe := hssLe ss hssv
      have hBounds := fsAtomicB_send_wf_bounds C ℓ n B0 encT idOf ss (hdrE.eval ρ) (mE.eval ρ) (by omega)
      exact ⟨fun ss' hss' => by injection hss' with hss'; subst hss'; rw [hBounds.1]; omega,
        by rw [hBounds.2.1]; omega, hBounds.2.2⟩
    · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
      · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
      · rw [memWFRun_bind] at hmem
        obtain ⟨ctOpt, hQ, hmem⟩ := hmem
        have hCtOk : ∀ c0, ctOpt = some c0 →
            c0.1 < 2 ^ 60 ∧ (BitCodec.encode (some c0)).length ≤ 48 * ℓ + 2 ^ 25 := by
          generalize hp : pairE.eval ρ = pair0 at hQ
          rcases pair0 with _ | mp <;>
            dsimp only [mIface, fsaeadMultiHeaderAdIface, Comp.eval, Expr.v0, Expr.v1, Expr.v2,
              Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hQ
          · exact memWFRun_query_tr hQ
          · exact memWFRun_query_ch hQ
        rcases ctOpt with _ | ct0
        · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem; subst hmem; cases hOut
        · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem; subst hmem
          injection hOut with hP; rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
          obtain ⟨h60, hLen⟩ := hCtOk ct0 rfl
          exact ⟨(fun _ h => nomatch h), h60, hLen⟩
  | false =>
    dsimp only [fsMultiFsSendC, ite_false_eq_true, Comp.eval,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind] at hmem
    dsimp only at hmem
    generalize hssv : ssvE.eval ρ = ssv0 at hmem
    rcases ssv0 with ss | sIdx
    · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_pure] at hmem; subst hmem
      dsimp only [fig8CkaOpsShallow, ckaSchemeOps, ckaOps, Expr.v0, Expr.v1, Expr.v2,
        Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hOut
      injection hOut with hP; rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
      have hLe := hssLe ss hssv
      have hBounds := fsAtomicB_send_wf_bounds C ℓ n B0 encT idOf ss (hdrE.eval ρ) (mE.eval ρ) (by omega)
      exact ⟨fun ss' hss' => by injection hss' with hss'; subst hss'; rw [hBounds.1]; omega,
        by rw [hBounds.2.1]; omega, hBounds.2.2⟩
    · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_bind] at hmem
      obtain ⟨okH, _, hmem⟩ := hmem
      refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
      · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
      · rw [memWFRun_bind] at hmem
        obtain ⟨ctOpt, hQ, hmem⟩ := hmem
        have hCtOk : ∀ c0, ctOpt = some c0 →
            c0.1 < 2 ^ 60 ∧ (BitCodec.encode (some c0)).length ≤ 48 * ℓ + 2 ^ 25 := by
          generalize hp : pairE.eval ρ = pair0 at hQ
          rcases pair0 with _ | mp <;>
            dsimp only [mIface, fsaeadMultiHeaderAdIface, Comp.eval, Expr.v0, Expr.v1, Expr.v2,
              Expr.v3, Expr.v4, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hQ
          · exact memWFRun_query_tr hQ
          · exact memWFRun_query_ch hQ
        rcases ctOpt with _ | ct0
        · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem; subst hmem; cases hOut
        · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
            Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem; subst hmem
          injection hOut with hP; rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
          obtain ⟨h60, hLen⟩ := hCtOk ct0 rfl
          exact ⟨(fun _ h => nomatch h), h60, hLen⟩

private theorem fsMultiFsRecvC_wf {ℓ n q Δcka m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (la : Bool) (hmq : m + 1 ≤ q)
    {Γ'} (hE ctxE pE tE rsvE hdrE eE recE) (ρ : Env Γ') {out} (hmem : MemWFRun (WF_M ℓ n)
      ((fsMultiFsRecvC (q + 1) ((q + 1) * (maxForwardJumps + 1)) la Δcka hE ctxE pE tE rsvE hdrE eE recE :
        Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam ((q + 1) * (maxForwardJumps + 1)))
          (mIface ℓ Pt) _ _).eval ρ) out)
    (hrsReach : ∀ rs, rsvE.eval ρ = .inl rs → RSReachB maxForwardJumps m rs)
    (hser : 9 * (eE.eval ρ).2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    (hrec : ∀ r, recE.eval ρ = some r → (BitCodec.encode (some r.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
    (rsv' : _) (idx : _) (mOut : _) (hOut : out.1 = some (some (rsv', idx, mOut))) :
    (∀ rs', rsv' = .inl rs' → RSReachB maxForwardJumps (m + 1) rs' ∧
      ∃ rs, rsvE.eval ρ = .inl rs ∧ rs'.skippedKeys.length ≤ rs.skippedKeys.length + maxForwardJumps) ∧
    idx < 2 ^ 60 ∧
    (BitCodec.encode (some mOut)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hmB0 : (m + 1) * (maxForwardJumps + 1) ≤ B0 := Nat.mul_le_mul_right _ (le_trans hmq (Nat.le_succ q))
  have hm60 : (m + 1) * (maxForwardJumps + 1) < 2 ^ 60 := by
    have hmj : maxForwardJumps = 25000 := rfl
    rw [hmj]
    have h1 : m + 1 < 2 ^ 31 := by omega
    have h2 : (25001 : ℕ) < 2 ^ 15 := by decide
    exact lt_trans (Nat.mul_lt_mul'' h1 h2) (by decide : 2 ^ 31 * 2 ^ 15 < 2 ^ 60)
  cases la with
  | true =>
    dsimp only [fsMultiFsRecvC, ite_true_eq_true, Comp.eval, Expr.v0, Expr.v1,
      Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind] at hmem
    dsimp only at hmem
    generalize hrsv : rsvE.eval ρ = rsv0 at hmem
    rcases rsv0 with rs | sIdx
    · dsimp only [Comp.eval, fig8CkaOpsShallow, ckaSchemeOps, ckaOps,
        Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rcases hfr : (fsAtomicB C ℓ encT idOf B0).receive rs (hdrE.eval ρ) (eE.eval ρ) with
        _ | ⟨rs1, i1, pm1⟩
      · rw [hfr] at hmem
        dsimp only [Option.map, Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem; subst hmem; cases hOut
      · rw [hfr] at hmem
        dsimp only [Option.map, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem; subst hmem
        injection hOut with h1; injection h1 with h2
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        obtain ⟨hi, hrs1, hsk, hmLen⟩ := fsAtomicB_receive_wf_bounds C ℓ n B0 m encT idOf
          (hrsReach rs hrsv) hmB0 hser hfr
        exact ⟨fun rs' hrs' => by
          injection hrs' with hrs'; subst hrs'
          exact ⟨hrs1, rs, rfl, hsk⟩,
          lt_of_le_of_lt (le_trans (Nat.min_le_left _ _) hi) hm60, hmLen⟩
    · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
      · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
      · rw [memWFRun_bind] at hmem
        obtain ⟨resOpt, hQ, hmem⟩ := hmem
        have hResOk : ∀ msgIdx mo', resOpt = some (.inr (msgIdx, mo')) → msgIdx < 2 ^ 60 ∧
            (∀ m0, mo' = some m0 → (BitCodec.encode (some m0)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) := by
          split at hQ
          · exact memWFRun_query_ij hser hQ
          · exact memWFRun_query_dl hser hQ
        rcases resOpt with _ | (_ | ⟨msgIdx, mo'⟩)
        · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem; subst hmem; cases hOut
        · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem; subst hmem; cases hOut
        · obtain ⟨hi60, hmOk⟩ := hResOk msgIdx mo' rfl
          dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
            Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
          · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
          · rcases mo' with _ | m0
            · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
                Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
              generalize hrec0 : recE.eval ρ = rec0 at hmem
              rcases rec0 with _ | r0
              · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
                  Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
                rw [memWFRun_pure] at hmem; subst hmem; cases hOut
              · dsimp only [Comp.eval, cRecMsg, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
                  Expr.v5, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
                rw [memWFRun_pure] at hmem; subst hmem
                injection hOut with h1; injection h1 with h2
                rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
                exact ⟨(fun _ h => nomatch h), hi60, hrec r0 hrec0⟩
            · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
                Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
              rw [memWFRun_pure] at hmem; subst hmem
              injection hOut with h1; injection h1 with h2
              rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
              exact ⟨(fun _ h => nomatch h), hi60, hmOk m0 rfl⟩
  | false =>
    dsimp only [fsMultiFsRecvC, ite_false_eq_true, Comp.eval,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.eval,
      Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind] at hmem
    dsimp only at hmem
    generalize hrsv : rsvE.eval ρ = rsv0 at hmem
    rcases rsv0 with rs | sIdx
    · dsimp only [Comp.eval, fig8CkaOpsShallow, ckaSchemeOps, ckaOps,
        Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rcases hfr : (fsAtomicB C ℓ encT idOf B0).receive rs (hdrE.eval ρ) (eE.eval ρ) with
        _ | ⟨rs1, i1, pm1⟩
      · rw [hfr] at hmem
        dsimp only [Option.map, Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem; subst hmem; cases hOut
      · rw [hfr] at hmem
        dsimp only [Option.map, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem; subst hmem
        injection hOut with h1; injection h1 with h2
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        obtain ⟨hi, hrs1, hsk, hmLen⟩ := fsAtomicB_receive_wf_bounds C ℓ n B0 m encT idOf
          (hrsReach rs hrsv) hmB0 hser hfr
        exact ⟨fun rs' hrs' => by
          injection hrs' with hrs'; subst hrs'
          exact ⟨hrs1, rs, rfl, hsk⟩,
          lt_of_le_of_lt (le_trans (Nat.min_le_left _ _) hi) hm60, hmLen⟩
    · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_bind] at hmem
      obtain ⟨okH, _, hmem⟩ := hmem
      refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
      · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
      · rw [memWFRun_bind] at hmem
        obtain ⟨resOpt, hQ, hmem⟩ := hmem
        have hResOk : ∀ msgIdx mo', resOpt = some (.inr (msgIdx, mo')) → msgIdx < 2 ^ 60 ∧
            (∀ m0, mo' = some m0 → (BitCodec.encode (some m0)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) := by
          split at hQ
          · exact memWFRun_query_ij hser hQ
          · exact memWFRun_query_dl hser hQ
        rcases resOpt with _ | (_ | ⟨msgIdx, mo'⟩)
        · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem; subst hmem; cases hOut
        · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
            Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem; subst hmem; cases hOut
        · obtain ⟨hi60, hmOk⟩ := hResOk msgIdx mo' rfl
          dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
            Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rcases mo' with _ | m0
          · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
              Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
            generalize hrec0 : recE.eval ρ = rec0 at hmem
            rcases rec0 with _ | r0
            · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
                Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
              rw [memWFRun_pure] at hmem; subst hmem; cases hOut
            · dsimp only [Comp.eval, cRecMsg, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
                Expr.v5, Expr.v6, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
              rw [memWFRun_pure] at hmem; subst hmem
              injection hOut with h1; injection h1 with h2
              rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
              exact ⟨(fun _ h => nomatch h), hi60, hrec r0 hrec0⟩
          · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
              Expr.v6, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
            rw [memWFRun_pure] at hmem; subst hmem
            injection hOut with h1; injection h1 with h2
            rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
            exact ⟨(fun _ h => nomatch h), hi60, hmOk m0 rfl⟩

private theorem fsMultiRevealC_wf {ℓ w n qep q B0 m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (mo : Mode) (la : Bool) (hmq : m < q)
    {Γ'} (hE ctxE pE vpE) (ρ : Env Γ') {out} (hmem : MemWFRun (WF_M ℓ n)
      ((fsMultiRevealC (q + 1) mo la hE ctxE pE vpE :
        Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt) _ _).eval ρ) out)
    (hvp : MultiVPInv m (vpE.eval ρ)) (ps : _) (P : Party) (hOut : out.1 = some ps) :
    sharedWF_df Pt ℓ w n q (.inl (.inr P)) (some (ckaPsDec ps)) := by
  cases la with
  | true =>
    dsimp only [fsMultiRevealC, ite_true_eq_true, vpVS, Comp.eval, Expr.v0, Expr.v1,
      Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind] at hmem
    dsimp only at hmem
    generalize hvs : (vpE.eval ρ).2.2.1 = vs0 at hmem
    rcases vs0 with _ | (ss0 | sIdx)
    · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
      · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
      · rw [rangeListC_eval, pure_bind, memWFRun_pure] at hmem
        subst hmem
        injection hOut with hps; subst hps
        refine realParty_sharedWF_df_cr hWin hℓ hq32 hW hPt hmq hvp ?_ ?_ ?_ P
        · rfl
        · intro _ h; cases h
        · refine unliftMultiVRE_eq_of_vpInv q hmq hvp ?_ ?_ <;> rfl
    · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
      · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
      · rw [rangeListC_eval, pure_bind, memWFRun_pure] at hmem
        subst hmem
        injection hOut with hps; subst hps
        refine realParty_sharedWF_df_cr hWin hℓ hq32 hW hPt hmq hvp ?_ ?_ ?_ P
        · rfl
        · intro ss hss
          injection hss with hss; subst hss
          have := hvp.vs_le ss0 hvs; omega
        · refine unliftMultiVRE_eq_of_vpInv q hmq hvp ?_ ?_ <;> rfl
    · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_pure] at hmem; subst hmem; cases hOut
  | false =>
    dsimp only [fsMultiRevealC, ite_false_eq_true, Comp.eval,
      Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨ssH, hSs, hmem⟩ := hmem
    have hSsOk : ∀ ssReal ss, ssH.1 = some ssReal → ssReal = some ss → ss.lastIndex < 2 ^ 60 := by
      dsimp only [vpVS, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hSs
      generalize hvs : (vpE.eval ρ).2.2.1 = vs0 at hSs
      rcases vs0 with _ | (ss0 | sIdx)
      · dsimp only [Comp.eval, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hSs
        rw [memWFRun_pure] at hSs; subst hSs
        intro _ _ h1 h2; injection h1 with h1; subst h1; cases h2
      · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hSs
        rw [memWFRun_pure] at hSs; subst hSs
        intro _ ss h1 h2; injection h1 with h1; subst h1; injection h2 with h2; subst h2
        have := hvp.vs_le ss0 hvs; omega
      · dsimp only [mIface, fsaeadMultiHeaderAdIface, Comp.eval, Expr.v0, Expr.v1, Expr.v2,
          Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hSs
        rw [memWFRun_bind] at hSs
        obtain ⟨csOpt, hQ, hSs⟩ := hSs
        have hCs := memWFRun_query_cs hQ
        rcases csOpt with _ | ss1
        · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hSs
          rw [memWFRun_pure] at hSs; subst hSs
          intro _ _ h1 _; cases h1
        · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hSs
          rw [memWFRun_pure] at hSs; subst hSs
          intro _ ss h1 h2; injection h1 with h1; subst h1; injection h2 with h2; subst h2
          exact hCs ss1 rfl
    rcases hssEq : ssH.1 with _ | ssReal
    · rw [hssEq] at hmem
      dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_pure] at hmem; subst hmem; cases hOut
    · rw [hssEq] at hmem
      dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
      · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
      · rw [rangeListC_eval, pure_bind] at hmem
        dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem; subst hmem
        injection hOut with hps; subst hps
        refine realParty_sharedWF_df_cr hWin hℓ hq32 hW hPt hmq hvp ?_ ?_ ?_ P
        · rfl
        · intro ss hss; exact hSsOk ssReal ss hssEq hss
        · refine unliftMultiVRE_eq_of_vpInv q hmq hvp ?_ ?_ <;> rfl

private theorem multiHooksOk_hooksFSMultiC {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (Δcka : ℕ) (mo : Mode) (gMain la : Bool) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    MultiHooksOk w n q
      (hooksFSMultiC (q + 1) B0 Δcka mo gMain la :
        HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
          (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) _) := by
  intro B0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `startSend_ok`
    intro Γ' hE ctxE pE tE γE σE rE ρ out hmem γ' T' σ' ssv hOut ss hss
    dsimp only [hooksFSMultiC, fsMultiStartSendC, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨coins, _, hmem⟩ := hmem
    rw [memWFRun_bind] at hmem
    obtain ⟨rootOut, _, hmem⟩ := hmem
    dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [memWFRun_pure] at hmem
    subst hmem
    injection hOut with hTup
    rcases Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hTup).2).2 with ⟨_, hssv⟩
    subst hssv
    split at hss
    · injection hss with hss; subst hss; rfl
    · cases hss
  · -- `startRecv_ok`
    intro Γ' hE ctxE pE tE γE σE tnE ρ out hmem γ' σ' rsv hOut rs hrs
    dsimp only [hooksFSMultiC, fsMultiStartRecvC, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind] at hmem
    split at hmem
    · refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
      · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
      · refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
        · refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
          · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
          · rw [memWFRun_bind] at hmem
            obtain ⟨_, _, hmem⟩ := hmem
            rw [memWFRun_pure] at hmem; subst hmem
            injection hOut with h1; injection h1 with h2
            rcases Prod.mk.inj (Prod.mk.inj h2).2 with ⟨_, hrsv⟩
            rw [← hrsv] at hrs; cases hrs
        · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
    · rw [memWFRun_pure] at hmem; subst hmem
      injection hOut with h1; injection h1 with h2
      rcases Prod.mk.inj (Prod.mk.inj h2).2 with ⟨_, hrsv⟩
      rw [← hrsv] at hrs
      split at hrs
      · injection hrs with hrs; subst hrs
        exact fsAtomicB_initReceiver_ok C encT idOf _
      · cases hrs
  · -- `fsSend_ok`
    intro m hmq Γ' hE ctxE pE tE ssvE hdrE mE pairE ρ out hmem hssLe ssv' ct hOut
    exact fsMultiFsSendC_wf hq32 C Dh encPt encT idOf lam la hmq hE ctxE pE tE ssvE hdrE mE pairE ρ
      hmem hssLe ssv' ct hOut
  · -- `fsRecv_ok`
    intro m hmq Γ' hE ctxE pE tE rsvE hdrE eE recE ρ out hmem hrsReach hser hrec rsv' idx mOut hOut
    exact fsMultiFsRecvC_wf hq32 C Dh encPt encT idOf lam la hmq hE ctxE pE tE rsvE hdrE eE recE ρ
      hmem hrsReach hser hrec rsv' idx mOut hOut
  · -- `commit_ok`
    intro Γ' hE ctxE pE oldE newE ρ out hmem new' hOut
    dsimp only [hooksFSMultiC, fsMultiCommitC, Comp.eval, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [memWFRun_pure] at hmem; subst hmem
    injection hOut with hEq; exact hEq.symm
  · -- `reveal_ok`
    intro m hmq Γ' hE ctxE pE vpE ρ out hmem hvp ps P hOut
    exact fsMultiRevealC_wf hWin hℓ hq32 hW hPt C Dh encPt encT idOf lam mo la hmq hE ctxE pE vpE ρ
      hmem hvp ps P hOut

private theorem fsMultiDFBucketRevealC_wf {ℓ w n qep q B0 m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (la : Bool) (hmq : m < q)
    {Γ'} (hE ctxE pE vpE) (ρ : Env Γ') {out} (hmem : MemWFRun (WF_M ℓ n)
      ((fsMultiDFBucketRevealC (q + 1) la hE ctxE pE vpE :
        Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt) _ _).eval ρ) out)
    (hvp : MultiVPInv m (vpE.eval ρ)) (ps : _) (P : Party) (hOut : out.1 = some ps) :
    sharedWF_df Pt ℓ w n q (.inl (.inr P)) (some (ckaPsDec ps)) := by
  dsimp only [fsMultiDFBucketRevealC, Comp.eval, Expr.v0, Expr.v1, Expr.v2,
    Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
  rw [pure_bind, memWFRun_bind] at hmem
  obtain ⟨ssH, hSs, hmem⟩ := hmem
  have hSsOk : ∀ ssReal ss, ssH.1 = some ssReal → ssReal = some ss → ss.lastIndex < 2 ^ 60 := by
    dsimp only [vpVS, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hSs
    generalize hvs : (vpE.eval ρ).2.2.1 = vs0 at hSs
    rcases vs0 with _ | (ss0 | sIdx)
    · dsimp only [Comp.eval, Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hSs
      rw [memWFRun_pure] at hSs; subst hSs
      intro _ _ h1 h2; injection h1 with h1; subst h1; cases h2
    · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hSs
      rw [memWFRun_pure] at hSs; subst hSs
      intro _ ss h1 h2; injection h1 with h1; subst h1; injection h2 with h2; subst h2
      have := hvp.vs_le ss0 hvs; omega
    · dsimp only [mIface, fsaeadMultiHeaderAdIface, Comp.eval, Expr.v0, Expr.v1, Expr.v2,
        Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hSs
      rw [memWFRun_bind] at hSs
      obtain ⟨csOpt, hQ, hSs⟩ := hSs
      have hCs := memWFRun_query_cs hQ
      rcases csOpt with _ | ss1
      · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hSs
        rw [memWFRun_pure] at hSs; subst hSs
        intro _ _ h1 _; cases h1
      · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hSs
        rw [memWFRun_pure] at hSs; subst hSs
        intro _ ss h1 h2; injection h1 with h1; subst h1; injection h2 with h2; subst h2
        exact hCs ss1 rfl
  rcases hssEq : ssH.1 with _ | ssReal
  · rw [hssEq] at hmem
    dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [memWFRun_pure] at hmem; subst hmem; cases hOut
  · rw [hssEq] at hmem
    dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [rangeListC_eval, pure_bind] at hmem
    dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
    · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
    · rw [memWFRun_pure] at hmem; subst hmem
      injection hOut with hps; subst hps
      refine realParty_sharedWF_df_cr hWin hℓ hq32 hW hPt hmq hvp ?_ ?_ ?_ P
      · rfl
      · intro ss hss; exact hSsOk ssReal ss hssEq hss
      · refine unliftMultiDFVRE_eq_of_vpInv q hmq hvp ?_ ?_ <;> rfl

private theorem fsMultiDFBucketPaperModeStartRecvC_wf {ℓ n q B0 Δbucket qepE : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    {Γ'} (hE ctxE pE tE γE σE tnE) (ρ : Env Γ') {out} (hmem : MemWFRun (WF_M ℓ n)
      ((fsMultiDFBucketPaperModeStartRecvC (q + 1) Δbucket qepE gMain tL par hE ctxE pE tE γE σE tnE :
        Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt) _ _).eval ρ) out)
    (γ' : _) (σ' : _) (rsv : _) (hOut : out.1 = some (some (γ', σ', rsv))) (rs : _) (hrs : rsv = .inl rs) :
    RSReachB maxForwardJumps 0 rs ∧ rs.skippedKeys = [] := by
  cases gMain with
  | true =>
    dsimp only [fsMultiDFBucketPaperModeStartRecvC,
      fsMultiDFBucketPaperMainStartRecvC, ite_true_eq_true, Comp.eval, Expr.v0, Expr.v1,
      Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind] at hmem
    split at hmem
    · refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_) <;>
        { rw [memWFRun_pure] at hmem; subst hmem; cases hOut }
    · rw [memWFRun_pure] at hmem; subst hmem
      injection hOut with h1; injection h1 with h2
      rcases Prod.mk.inj (Prod.mk.inj h2).2 with ⟨_, hrsv⟩
      rw [← hrsv] at hrs
      split at hrs
      · injection hrs with hrs; subst hrs
        exact fsAtomicB_initReceiver_ok C encT idOf _
      · cases hrs
  | false =>
    dsimp only [fsMultiDFBucketPaperModeStartRecvC,
      fsMultiDFBucketPaperStartRecvC, ite_false_eq_true, Comp.eval, Expr.v0, Expr.v1,
      Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind] at hmem
    split at hmem
    · refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
      · refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
        · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
        · refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
          · rw [memWFRun_pure] at hmem; subst hmem
            injection hOut with h1; injection h1 with h2
            rcases Prod.mk.inj (Prod.mk.inj h2).2 with ⟨_, hrsv⟩
            rw [← hrsv] at hrs
            injection hrs with hrs; subst hrs
            exact fsAtomicB_initReceiver_ok C encT idOf _
          · rw [memWFRun_bind] at hmem
            obtain ⟨_, _, hmem⟩ := hmem
            rw [memWFRun_pure] at hmem; subst hmem
            injection hOut with h1; injection h1 with h2
            rcases Prod.mk.inj (Prod.mk.inj h2).2 with ⟨_, hrsv⟩
            rw [← hrsv] at hrs; cases hrs
      · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
    · rw [memWFRun_pure] at hmem; subst hmem
      injection hOut with h1; injection h1 with h2
      rcases Prod.mk.inj (Prod.mk.inj h2).2 with ⟨_, hrsv⟩
      rw [← hrsv] at hrs
      split at hrs
      · injection hrs with hrs; subst hrs
        exact fsAtomicB_initReceiver_ok C encT idOf _
      · cases hrs

private theorem fsMultiDFBucketFsSendC_wf {ℓ n q B0 Δcka m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (la : Bool) (hmq : m + 1 ≤ q)
    {Γ'} (hE ctxE pE tE ssvE hdrE mE pairE) (ρ : Env Γ') {out} (hmem : MemWFRun (WF_M ℓ n)
      ((fsMultiDFBucketFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE :
        Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt) _ _).eval ρ) out)
    (hssLe : ∀ ss, ssvE.eval ρ = .inl ss → ss.lastIndex ≤ m) (ssv' : _) (ct : _) (hOut : out.1 = some (ssv', ct)) :
    (∀ ss', ssv' = .inl ss' → ss'.lastIndex ≤ m + 1) ∧ ct.1 < 2 ^ 60 ∧
    (BitCodec.encode (some ct)).length ≤ 48 * ℓ + 2 ^ 25 := by
  dsimp only [fsMultiDFBucketFsSendC, Comp.eval,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
  rw [pure_bind] at hmem
  dsimp only at hmem
  generalize hssv : ssvE.eval ρ = ssv0 at hmem
  rcases ssv0 with ss | sIdx
  · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [memWFRun_pure] at hmem; subst hmem
    dsimp only [fig8CkaOpsShallow, ckaSchemeOps, ckaOps, Expr.v0, Expr.v1, Expr.v2,
      Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hOut
    injection hOut with hP; rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
    have hLe := hssLe ss hssv
    have hBounds := fsAtomicB_send_wf_bounds C ℓ n B0 encT idOf ss (hdrE.eval ρ) (mE.eval ρ) (by omega)
    exact ⟨fun ss' hss' => by injection hss' with hss'; subst hss'; rw [hBounds.1]; omega,
      by rw [hBounds.2.1]; omega, hBounds.2.2⟩
  · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [memWFRun_bind] at hmem
    obtain ⟨okH, _, hmem⟩ := hmem
    refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
    · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
    · rw [memWFRun_bind] at hmem
      obtain ⟨ctOpt, hQ, hmem⟩ := hmem
      have hCtOk : ∀ c0, ctOpt = some c0 →
          c0.1 < 2 ^ 60 ∧ (BitCodec.encode (some c0)).length ≤ 48 * ℓ + 2 ^ 25 := by
        generalize hp : pairE.eval ρ = pair0 at hQ
        rcases pair0 with _ | mp <;>
          dsimp only [mIface, fsaeadMultiHeaderAdIface, Comp.eval, Expr.v0, Expr.v1, Expr.v2,
            Expr.v3, Expr.v4, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hQ
        · exact memWFRun_query_tr hQ
        · exact memWFRun_query_ch hQ
      rcases ctOpt with _ | ct0
      · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem; subst hmem; cases hOut
      · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
          Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem; subst hmem
        injection hOut with hP; rcases Prod.mk.inj hP with ⟨rfl, rfl⟩
        obtain ⟨h60, hLen⟩ := hCtOk ct0 rfl
        exact ⟨(fun _ h => nomatch h), h60, hLen⟩

private theorem fsMultiDFBucketPaperFsRecvC_wf {ℓ n q Δcka m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (la : Bool) (hmq : m + 1 ≤ q)
    {Γ'} (hE ctxE pE tE rsvE hdrE eE recE) (ρ : Env Γ') {out} (hmem : MemWFRun (WF_M ℓ n)
      ((fsMultiDFBucketPaperFsRecvC (q + 1) ((q + 1) * (maxForwardJumps + 1)) la Δcka
        hE ctxE pE tE rsvE hdrE eE recE :
        Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam ((q + 1) * (maxForwardJumps + 1)))
          (mIface ℓ Pt) _ _).eval ρ) out)
    (hrsReach : ∀ rs, rsvE.eval ρ = .inl rs → RSReachB maxForwardJumps m rs)
    (hser : 9 * (eE.eval ρ).2.1.1.length ≤ sessQueryMaxF8 ℓ n)
    (hrec : ∀ r, recE.eval ρ = some r → (BitCodec.encode (some r.2.1)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25)
    (rsv' : _) (idx : _) (mOut : _) (hOut : out.1 = some (some (rsv', idx, mOut))) :
    (∀ rs', rsv' = .inl rs' → RSReachB maxForwardJumps (m + 1) rs' ∧
      ∃ rs, rsvE.eval ρ = .inl rs ∧ rs'.skippedKeys.length ≤ rs.skippedKeys.length + maxForwardJumps) ∧
    idx < 2 ^ 60 ∧
    (BitCodec.encode (some mOut)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25 := by
  let B0 := (q + 1) * (maxForwardJumps + 1)
  have hmB0 : (m + 1) * (maxForwardJumps + 1) ≤ B0 := Nat.mul_le_mul_right _ (le_trans hmq (Nat.le_succ q))
  have hm60 : (m + 1) * (maxForwardJumps + 1) < 2 ^ 60 := by
    have hmj : maxForwardJumps = 25000 := rfl
    rw [hmj]
    have h1 : m + 1 < 2 ^ 31 := by omega
    have h2 : (25001 : ℕ) < 2 ^ 15 := by decide
    exact lt_trans (Nat.mul_lt_mul'' h1 h2) (by decide : 2 ^ 31 * 2 ^ 15 < 2 ^ 60)
  dsimp only [fsMultiDFBucketPaperFsRecvC, Comp.eval,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
  rw [pure_bind] at hmem
  dsimp only at hmem
  generalize hrsv : rsvE.eval ρ = rsv0 at hmem
  rcases rsv0 with rs | sIdx
  · dsimp only [Comp.eval, fig8CkaOpsShallow, ckaSchemeOps, ckaOps,
      Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rcases hfr : (fsAtomicB C ℓ encT idOf B0).receive rs (hdrE.eval ρ) (eE.eval ρ) with
      _ | ⟨rs1, i1, pm1⟩
    · rw [hfr] at hmem
      dsimp only [Option.map, Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_pure] at hmem; subst hmem; cases hOut
    · rw [hfr] at hmem
      dsimp only [Option.map, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [memWFRun_pure] at hmem; subst hmem
      injection hOut with h1; injection h1 with h2
      rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      obtain ⟨hi, hrs1, hsk, hmLen⟩ := fsAtomicB_receive_wf_bounds C ℓ n B0 m encT idOf
        (hrsReach rs hrsv) hmB0 hser hfr
      exact ⟨fun rs' hrs' => by
        injection hrs' with hrs'; subst hrs'
        exact ⟨hrs1, rs, rfl, hsk⟩,
        lt_of_le_of_lt (le_trans (Nat.min_le_left _ _) hi) hm60, hmLen⟩
  · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [memWFRun_bind] at hmem
    obtain ⟨okH, _, hmem⟩ := hmem
    refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
    · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
    · rw [memWFRun_bind] at hmem
      obtain ⟨resOpt, hQ, hmem⟩ := hmem
      have hResOk : ∀ msgIdx mo', resOpt = some (.inr (msgIdx, mo')) → msgIdx < 2 ^ 60 ∧
          (∀ m0, mo' = some m0 → (BitCodec.encode (some m0)).length ≤ 2 * n + 48 * ℓ + 2 ^ 25) := by
        split at hQ
        · exact memWFRun_query_ij hser hQ
        · exact memWFRun_query_dl hser hQ
      rcases resOpt with _ | (_ | ⟨msgIdx, mo'⟩)
      · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem; subst hmem; cases hOut
      · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
          Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem; subst hmem; cases hOut
      · obtain ⟨hi60, hmOk⟩ := hResOk msgIdx mo' rfl
        dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
          Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
        · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
        · rcases mo' with _ | m0
          · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
              Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
            generalize hrec0 : recE.eval ρ = rec0 at hmem
            rcases rec0 with _ | r0
            · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
                Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
              rw [memWFRun_pure] at hmem; subst hmem; cases hOut
            · dsimp only [Comp.eval, cRecMsg, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
                Expr.v5, Expr.v6, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
              rw [memWFRun_pure] at hmem; subst hmem
              injection hOut with h1; injection h1 with h2
              rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
              exact ⟨(fun _ h => nomatch h), hi60, hrec r0 hrec0⟩
          · dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
              Expr.v6, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
            rw [memWFRun_pure] at hmem; subst hmem
            injection hOut with h1; injection h1 with h2
            rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
            exact ⟨(fun _ h => nomatch h), hi60, hmOk m0 rfl⟩

private theorem multiHooksOk_hooksFSMultiDFBucketPaperModeC {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (Δcka Δbucket qepE : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    MultiHooksOk w n q
      (hooksFSMultiDFBucketPaperModeC (q + 1) B0 Δcka Δbucket qepE gMain tL par la :
        HooksC (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
          (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) _) := by
  intro B0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `startSend_ok`
    intro Γ' hE ctxE pE tE γE σE rE ρ out hmem γ' T' σ' ssv hOut ss hss
    dsimp only [hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketPaperStartSendC, Comp.eval,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨coins, _, hmem⟩ := hmem
    rw [memWFRun_bind] at hmem
    obtain ⟨rootOut, _, hmem⟩ := hmem
    dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [memWFRun_pure] at hmem; subst hmem
    injection hOut with hTup
    rcases Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hTup).2).2 with ⟨_, hssv⟩
    subst hssv
    split at hss
    · injection hss with hss; subst hss; rfl
    · cases hss
  · -- `startRecv_ok`
    intro Γ' hE ctxE pE tE γE σE tnE ρ out hmem γ' σ' rsv hOut rs hrs
    exact fsMultiDFBucketPaperModeStartRecvC_wf C Dh encPt encT idOf lam gMain tL par
      hE ctxE pE tE γE σE tnE ρ hmem γ' σ' rsv hOut rs hrs
  · -- `fsSend_ok`
    intro m hmq Γ' hE ctxE pE tE ssvE hdrE mE pairE ρ out hmem hssLe ssv' ct hOut
    exact fsMultiDFBucketFsSendC_wf hq32 C Dh encPt encT idOf lam la hmq
      hE ctxE pE tE ssvE hdrE mE pairE ρ hmem hssLe ssv' ct hOut
  · -- `fsRecv_ok`
    intro m hmq Γ' hE ctxE pE tE rsvE hdrE eE recE ρ out hmem hrsReach hser hrec rsv' idx mOut hOut
    exact fsMultiDFBucketPaperFsRecvC_wf hq32 C Dh encPt encT idOf lam la hmq
      hE ctxE pE tE rsvE hdrE eE recE ρ hmem hrsReach hser hrec rsv' idx mOut hOut
  · -- `commit_ok`
    intro Γ' hE ctxE pE oldE newE ρ out hmem new' hOut
    dsimp only [hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketCommitC, Comp.eval,
      Expr.v0, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [memWFRun_pure] at hmem; subst hmem
    injection hOut with hEq; exact hEq.symm
  · -- `reveal_ok`
    intro m hmq Γ' hE ctxE pE vpE ρ out hmem hvp ps P hOut
    cases gMain with
    | true =>
      exact fsMultiDFBucketRevealC_wf hWin hℓ hq32 hW hPt C Dh encPt encT idOf lam la hmq
        hE ctxE pE vpE ρ hmem hvp ps P hOut
    | false =>
      dsimp only [hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketModeRevealC,
        fsMultiDFBucketForgedHdrRevealC, ite_false_eq_true, Comp.eval, Expr.v0, Expr.v1,
        Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
      rw [pure_bind] at hmem
      refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
      · rw [memWFRun_pure] at hmem; subst hmem; cases hOut
      · exact fsMultiDFBucketRevealC_wf hWin hℓ hq32 hW hPt C Dh encPt encT idOf lam la hmq
          _ _ _ _ _ hmem hvp ps P hOut

private theorem cGsInitE_mkParties_inv {ℓ n B0 : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {Γ} (γAE γBE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .γ))
    (σE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.base .sig))
    (ssBE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.base .ss) .nat))
    (rsAE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ (.sum (.base .rs) .nat))
    (bE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool) (ρ : Env Γ)
    (hssB : ∀ ss, ssBE.eval ρ = .inl ss → ss.lastIndex = 0)
    (hrsA : ∀ rs, rsAE.eval ρ = .inl rs → RSReachB maxForwardJumps 0 rs ∧ rs.skippedKeys = []) :
    MultiGsInv ℓ n 0 ((cGsInitE (.fst (mkPartiesE γAE γBE σE ssBE rsAE))
      (.snd (mkPartiesE γAE γBE σE ssBE rsAE)) bE).eval ρ) := by
  dsimp only [cGsInitE, cGsMk, mkPartiesE, vpMk, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
  refine ⟨⟨le_rfl, (fun ep hep => by simp [Nat.ne_of_gt hep]), (fun _ h => nomatch h), fun ep rs hrs => ?_, ?_⟩,
    ⟨le_rfl, (fun _ _ => rfl), (fun ss hss => by injection hss with hss; rw [hssB ss hss]),
    (fun _ _ h => nomatch h), le_rfl⟩, fun _ h => nomatch h⟩
  · by_cases hep0 : ep = 0
    · subst hep0; simp only [↓reduceIte] at hrs
      injection hrs with hrs
      exact (hrsA rs hrs).1
    · simp [hep0] at hrs
  · rcases hr0 : rsAE.eval ρ with rs | _
    · simp [unliftRsEntry, optRsSkipCount, (hrsA rs hr0).2]
    · rfl

private theorem initFSMultiEStateC_wf {ℓ n B0 L : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) {mo : Mode} {Γ}
    {bE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool} {ρ : Env Γ}
    {es} (hmem : MemWFRun (WF_M ℓ n) ((initFSMultiEStateC L mo bE :
        Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt) _ _).eval ρ) es) :
    MultiGsInv ℓ n 0 es.1 := by
  dsimp only [initFSMultiEStateC, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
  rw [pure_bind, memWFRun_bind] at hmem
  obtain ⟨kr, _, hmem⟩ := hmem
  rw [memWFRun_bind] at hmem
  obtain ⟨kc, _, hmem⟩ := hmem
  rw [memWFRun_bind] at hmem
  obtain ⟨rootOut, _, hmem⟩ := hmem
  dsimp only [Comp.eval, esMk, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
  rw [memWFRun_pure] at hmem
  subst hmem
  exact cGsInitE_mkParties_inv _ _ _ _ _ _ _
    (fun ss hss => by
      dsimp only [fig8CkaOpsShallow, ckaSchemeOps, ckaOps,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hss
      split at hss
      · injection hss with hss; subst hss; rfl
      · cases hss)
    (fun rs hrs => by
      dsimp only [fig8CkaOpsShallow, ckaSchemeOps, ckaOps,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hrs
      split at hrs
      · injection hrs with hrs; subst hrs
        exact fsAtomicB_initReceiver_ok C encT idOf _
      · cases hrs)

private theorem initFSMultiDFBucketPaperEStateC_wf {ℓ n B0 L Δbucket qepE : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) {tL : Option ℕ} {par : Bool} {Γ}
    {bE : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ .bool} {ρ : Env Γ}
    {es} (hmem : MemWFRun (WF_M ℓ n) ((initFSMultiDFBucketPaperEStateC L Δbucket qepE tL par bE :
        Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt) _ _).eval ρ) es) :
    MultiGsInv ℓ n 0 es.1 := by
  dsimp only [initFSMultiDFBucketPaperEStateC, Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
  rw [pure_bind, memWFRun_bind] at hmem
  obtain ⟨kr, _, hmem⟩ := hmem
  rw [memWFRun_bind] at hmem
  obtain ⟨kc, _, hmem⟩ := hmem
  rw [memWFRun_bind] at hmem
  obtain ⟨rootOut, _, hmem⟩ := hmem
  dsimp only [Comp.eval, esMk, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
  rw [memWFRun_pure] at hmem
  subst hmem
  exact cGsInitE_mkParties_inv _ _ _ _ _ _ _
    (fun ss hss => by
      dsimp only [fig8CkaOpsShallow, ckaSchemeOps, ckaOps,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hss
      split at hss
      · injection hss with hss; subst hss; rfl
      · cases hss)
    (fun rs hrs => by
      dsimp only [fig8CkaOpsShallow, ckaSchemeOps, ckaOps,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hrs
      split at hrs
      · injection hrs with hrs; subst hrs
        exact fsAtomicB_initReceiver_ok C encT idOf _
      · cases hrs)

private theorem bucketModeHandleDFPaperC_wf {ℓ w n qep q m Δcka Δbucket qepE : ℕ} (maxSkip : ℕ) {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hmq : m + 1 ≤ q)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (gMain la : Bool) (tL : Option ℕ) (par : Bool)
    (t : (Fig8DFG Pt ℓ).Domain) (ht : dfQueryFit Pt ℓ n t)
    (st0 : (fsMultiDFBucketRedEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).denote)
    (hes : MultiGsInv ℓ n m st0.1.1) {out} (hmem : MemWFRun (WF_M ℓ n)
      ((bucketModeHandleDFPaperC (q + 1) ((q + 1) * (maxForwardJumps + 1)) Δcka Δbucket qepE
        maxSkip gMain la tL par (.var .zero) (.var (.succ .zero)) :
        Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam ((q + 1) * (maxForwardJumps + 1)))
          (mIface ℓ Pt) _ _).eval
        (.cons st0 (.cons ((prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).qenc t) .nil))) out) :
    sharedWF_df Pt ℓ w n q t
      ((prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).rdec t out.1) ∧
    MultiGsInv ℓ n (m + 1) out.2.1.1 := by
  have hOk := multiHooksOk_hooksFSMultiDFBucketPaperModeC (qep := qep)
    hWin hℓ hq32 hW hPt C Dh encPt encT idOf lam Δcka Δbucket qepE gMain tL par la
  have hesNext := hes.mono (Nat.le_succ m)
  rcases t with (((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · -- `.tr`
    have hmSent := dfQueryFit_tr_msg_len_le ht
    dsimp only [bucketModeHandleDFPaperC, prngSMCodecDF, ckaSMCodecDF, ckaSMCodec,
      Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind] at hmem
    dsimp only [Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind] at hmem
    refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
    · rw [memWFRun_pure] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · split at hmem
      · rw [memWFRun_pure] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · have hs1 := cEpMgmtE_preserves ‹(cEpMgmtE _ _ _ _ _).eval _ = some _›
          (by dsimp only [esG, Expr.v6, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]; exact hes)
        rw [memWFRun_bind] at hmem
        obtain ⟨vsOut, hVs, hmem⟩ := hmem
        rcases hvsEq : vsOut.1 with _ | ⟨st', hdr, ct⟩
        · rw [hvsEq] at hmem
          dsimp only [esMk, esG, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem
          subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
        · obtain ⟨hst', hhdr60, hct60, hctLen⟩ := vSendC_wf hq32 hmq hOk hVs hvsEq (pGet_st_inv hs1)
          rw [hvsEq] at hmem
          dsimp only [esMk, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
          rw [memWFRun_pure] at hmem
          subst hmem
          refine ⟨sharedWF_df_tr_of_len hWin hℓ hq32 hW hPt (P, pm, r) hdr hhdr60 ct hct60 hctLen, ?_⟩
          exact cRecordE_preserves
            (by dsimp only [Expr.eval, Env.get_cons_zero, Env.get_cons_succ]; exact hs1.mono (Nat.le_succ m))
            (by dsimp only [Expr.eval, Env.get_cons_zero, Env.get_cons_succ]; exact hst')
            (by dsimp only [Expr.eval, Env.get_cons_zero, Env.get_cons_succ]; exact hmSent)
  · -- `.ch`
    dsimp only [bucketModeHandleDFPaperC, prngSMCodecDF, ckaSMCodecDF, ckaSMCodec,
      Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_pure] at hmem
    subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
  · -- `.dl`
    dsimp only [bucketModeHandleDFPaperC, prngSMCodecDF, ckaSMCodecDF, ckaSMCodec,
      Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨p0, hp0, hmem⟩ := hmem
    rw [memWFRun_pure] at hmem
    subst hmem
    exact deliverEC_wf maxSkip hWin hℓ hq32 hW hPt hmq hOk _ hp0 hes (dfQueryFit_dl_ser_le ht)
  · -- `.ij`
    dsimp only [bucketModeHandleDFPaperC, prngSMCodecDF, ckaSMCodecDF, ckaSMCodec,
      Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨p0, hp0, hmem⟩ := hmem
    rw [memWFRun_pure] at hmem
    subst hmem
    exact injectEC_wf hWin hℓ hq32 hW hPt hmq hOk _ hp0 hes (dfQueryFit_ij_ser_le ht)
  · -- `.cr`
    dsimp only [bucketModeHandleDFPaperC, prngSMCodecDF, ckaSMCodecDF, ckaSMCodec,
      Comp.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind] at hmem
    refine memWFRun_ite_elim hmem (fun _ hmem => ?_) (fun _ hmem => ?_)
    · rw [memWFRun_pure] at hmem
      subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
    · rw [memWFRun_bind] at hmem
      obtain ⟨revOut, hRev, hmem⟩ := hmem
      rcases hrevEq : revOut.1 with _ | ps
      · rw [hrevEq] at hmem
        dsimp only [Comp.eval, esMk, esG, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
          Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem
        subst hmem; exact ⟨sharedWF_df_dflt ℓ w n q _, hesNext⟩
      · have hCr := hOk.reveal_ok (Nat.lt_of_succ_le hmq) hRev (pGet_st_inv hes) ps P hrevEq
        rw [hrevEq] at hmem
        dsimp only [Comp.eval, esMk, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
          Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
        rw [memWFRun_pure] at hmem
        subst hmem
        exact ⟨hCr, cAfterCorrE_preserves hesNext⟩
  · -- `.df`
    dsimp only [bucketModeHandleDFPaperC, prngSMCodecDF, ckaSMCodecDF, Comp.eval,
      Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hmem
    rw [pure_bind, memWFRun_bind] at hmem
    obtain ⟨p0, hp0, hmem⟩ := hmem
    rw [memWFRun_pure] at hmem
    subst hmem
    exact deliverForgeEC_wf hWin hℓ hq32 hW hPt hmq hOk _ hp0 hes (dfQueryFit_df_ser_le ht)

/-- Shallow `redFSAuthDFShiftedPaperMultiGenProg` satisfies `MemWFRed` (and hence `DslRedWFit`). -/
private theorem memWFRed_redFSAuthDFShiftedPaperMultiGenProg {ℓ w n qep q Δcka qepE l tStar : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (authH la : Bool) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    MemWFRed (WF_M ℓ n) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redFSAuthDFShiftedPaperMultiGenProg (q + 1) B0 Δcka qepE maxForwardJumps l tStar authH la :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
          (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) where
  default_fit := sharedWF_df_default ℓ w n q
  step_fit := by
    have hOk := multiHooksOk_hooksFSMultiC (qep := qep) hWin hℓ hq32 hW hPt C Dh encPt encT idOf lam
      Δcka ⟨authH, some (l - 1), tStar⟩ false la
    refine ⟨fun k es => MultiGsInv ℓ n (q - k) es.1, ?_, ?_⟩
    · intro ⟨⟨⟩, sR0⟩ hp
      dsimp only [redFSAuthDFShiftedPaperMultiGenProg, Comp.eval, Expr.v0, Expr.v1,
        Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hp
      erw [memWFRun_bind] at hp
      obtain ⟨es0, hInit, hp⟩ := hp
      erw [memWFRun_pure] at hp
      injection hp with _ hsEq; subst hsEq
      simpa only [Nat.sub_self] using initFSMultiEStateC_wf C Dh encPt encT idOf lam hInit
    · intro k hkLt t ht sR hsR ⟨ans, sR'⟩ hp
      dsimp only [CostedReduction.impl, redFSAuthDFShiftedPaperMultiGenProg, handlerImpl, StateT.run] at hp
      erw [memWFRun_bind] at hp
      obtain ⟨out, hRun, hp⟩ := hp
      erw [memWFRun_pure] at hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      obtain ⟨hWF, hGs'⟩ := implECDFShiftedPaperGen_wf (!authH) maxForwardJumps
        hWin hℓ hq32 hW hPt (m := q - (k + 1)) (by omega) hOk ⟨true, some (l - 1), tStar⟩
        t ht sR hsR hRun
      have hsub : q - (k + 1) + 1 = q - k := by omega
      rw [hsub] at hGs'
      exact ⟨hWF, hGs'⟩

/-- Shallow `redFSAuthDFPaperMultiProg` satisfies `MemWFRed` (and hence `DslRedWFit`). -/
private theorem memWFRed_redFSAuthDFPaperMultiProg {ℓ w n qep q Δcka qepE : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (la : Bool) (tL : Option ℕ) (tStar : ℕ) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    MemWFRed (WF_M ℓ n) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redFSAuthDFPaperMultiProg (q + 1) B0 Δcka qepE maxForwardJumps la tL tStar :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
          (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) where
  default_fit := sharedWF_df_default ℓ w n q
  step_fit := by
    have hOk := multiHooksOk_hooksFSMultiC (qep := qep) hWin hℓ hq32 hW hPt C Dh encPt encT idOf lam
      Δcka ⟨true, tL, tStar⟩ false la
    refine ⟨fun k es => MultiGsInv ℓ n (q - k) es.1, ?_, ?_⟩
    · intro ⟨⟨⟩, sR0⟩ hp
      dsimp only [redFSAuthDFPaperMultiProg, Comp.eval, Expr.v0, Expr.v1,
        Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hp
      erw [memWFRun_bind] at hp
      obtain ⟨es0, hInit, hp⟩ := hp
      erw [memWFRun_pure] at hp
      injection hp with _ hsEq; subst hsEq
      simpa only [Nat.sub_self] using initFSMultiEStateC_wf C Dh encPt encT idOf lam hInit
    · intro k hkLt t ht sR hsR ⟨ans, sR'⟩ hp
      dsimp only [CostedReduction.impl, redFSAuthDFPaperMultiProg, handlerImpl, StateT.run] at hp
      erw [memWFRun_bind] at hp
      obtain ⟨out, hRun, hp⟩ := hp
      erw [memWFRun_pure] at hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      obtain ⟨hWF, hGs'⟩ := implECDFPaper_wf maxForwardJumps
        hWin hℓ hq32 hW hPt (m := q - (k + 1)) (by omega) hOk ⟨true, tL, tStar⟩
        t ht sR hsR hRun
      have hsub : q - (k + 1) + 1 = q - k := by omega
      rw [hsub] at hGs'
      exact ⟨hWF, hGs'⟩

/-- Shallow `redFSAuthDFPaperMultiBucketModeProg` satisfies `MemWFRed` (and hence `DslRedWFit`). -/
private theorem memWFRed_redFSAuthDFPaperMultiBucketModeProg {ℓ w n qep q Δcka Δbucket qepE : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    MemWFRed (WF_M ℓ n) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      (redFSAuthDFPaperMultiBucketModeProg (q + 1) B0 Δcka Δbucket qepE maxForwardJumps gMain la tL par :
        CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) (mIface ℓ Pt)
          (Fig8DFG Pt ℓ) _ .unit .unit .bool .bool) where
  default_fit := sharedWF_df_default ℓ w n q
  step_fit := by
    refine ⟨fun k st => MultiGsInv ℓ n (q - k) st.1.1, ?_, ?_⟩
    · intro ⟨⟨⟩, sR0⟩ hp
      dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen,
        Comp.eval, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hp
      erw [memWFRun_bind] at hp
      obtain ⟨es0, hInit, hp⟩ := hp
      erw [memWFRun_pure] at hp
      injection hp with _ hsEq; subst hsEq
      simpa only [Nat.sub_self] using initFSMultiDFBucketPaperEStateC_wf C Dh encPt encT idOf lam hInit
    · intro k hkLt t ht sR hsR ⟨ans, sR'⟩ hp
      dsimp only [CostedReduction.impl, redFSAuthDFPaperMultiBucketModeProg,
        redFSAuthDFPaperMultiBucketModeProgGen, handlerImpl, StateT.run] at hp
      erw [memWFRun_bind] at hp
      obtain ⟨out, hRun, hp⟩ := hp
      erw [memWFRun_pure] at hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      obtain ⟨hWF, hGs'⟩ := bucketModeHandleDFPaperC_wf maxForwardJumps
        hWin hℓ hq32 hW hPt (m := q - (k + 1)) (by omega) C Dh encPt encT idOf lam
        gMain la tL par t ht sR hsR hRun
      have hsub : q - (k + 1) + 1 = q - k := by omega
      rw [hsub] at hGs'
      exact ⟨hWF, hGs'⟩

end MultiShallowEngine

/-! ## 3. Unconditional `outerDFMultiFsCoreFit` & `v1SessionRedsHaltedClamped_outerDFDslFitHoles` -/

section CoreFitAssembly

/-- **Unconditional `OuterDFMultiFsCoreFit`** closing all 4 Stage-2 multi-session FS-AEAD
obligations (`b1_fit`, `b2_fit`, `unshifted_fit`, `bucket_fit`) under the standard WordRAM
Session hypotheses. -/
theorem outerDFMultiFsCoreFit {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) :
    OuterDFMultiFsCoreFit Pt ℓ w n q C Dh encPt encT idOf lam where
  b1_fit stage la j qR qep0 t _ _ :=
    dslRedWFit_compileFsMultiDFAtomic hq32 C Dh encPt encT idOf lam stage la j qep0 qR
      ((q + 1) * (maxForwardJumps + 1)) _
      (by simp [redFSAuthDFShiftedDir2PaperMultiProg, redFSAuthDFShiftedPaperMultiGenProg,
            initFSMultiEStateC, CryptoGames.SM.Construction.rootFSMultiC,
            CryptoGames.SM.Construction.lookupMultiFC, Comp.queries])
      (by have h : (redFSAuthDFShiftedPaperMultiGenProg (q + 1)
              ((q + 1) * (maxForwardJumps + 1)) 0 qep0 maxForwardJumps (t - 1) t false la :
              CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam
                ((q + 1) * (maxForwardJumps + 1))) (mIface ℓ Pt) (Fig8DFG Pt ℓ) _
                .unit .unit .bool .bool).totalQueries (fun _ => 1) (fun _ => 0) 1 =
              1 * (if la then 1 else 2) := by simp
          dsimp only [CostedReduction.totalQueries] at h
          dsimp only [redFSAuthDFShiftedDir2PaperMultiProg, fig8CkaOpsShallow, ckaSchemeOps, mIface]
          cases la <;> simp only [↓reduceIte, Bool.false_eq_true] at h <;> omega)
      fun hℓ => (memWFRed_redFSAuthDFShiftedPaperMultiGenProg
        hWin hℓ hq32 hW hPt C Dh encPt encT idOf lam false la).toDslRedWFit
  b2_fit stage la j qR qep0 t _ _ :=
    dslRedWFit_compileFsMultiDFAtomic hq32 C Dh encPt encT idOf lam stage la j qep0 qR
      ((q + 1) * (maxForwardJumps + 1)) _
      (by simp [redFSAuthDFShiftedPaperMultiProg, redFSAuthDFShiftedPaperMultiGenProg,
            initFSMultiEStateC, CryptoGames.SM.Construction.rootFSMultiC,
            CryptoGames.SM.Construction.lookupMultiFC, Comp.queries])
      (by have h : (redFSAuthDFShiftedPaperMultiGenProg (q + 1)
              ((q + 1) * (maxForwardJumps + 1)) 1 qep0 maxForwardJumps (t - 2) t true la :
              CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam
                ((q + 1) * (maxForwardJumps + 1))) (mIface ℓ Pt) (Fig8DFG Pt ℓ) _
                .unit .unit .bool .bool).totalQueries (fun _ => 1) (fun _ => 0) 1 =
              1 * (if la then 1 else 2) := by simp
          dsimp only [CostedReduction.totalQueries] at h
          dsimp only [redFSAuthDFShiftedPaperMultiProg, fig8CkaOpsShallow, ckaSchemeOps, mIface]
          cases la <;> simp only [↓reduceIte, Bool.false_eq_true] at h <;> omega)
      fun hℓ => (memWFRed_redFSAuthDFShiftedPaperMultiGenProg
        hWin hℓ hq32 hW hPt C Dh encPt encT idOf lam true la).toDslRedWFit
  unshifted_fit stage la j qR qep0 tL t _ _ _ :=
    dslRedWFit_compileFsMultiDFAtomic hq32 C Dh encPt encT idOf lam stage la j qep0 qR
      ((q + 1) * (maxForwardJumps + 1)) _
      (by simp [redFSAuthDFPaperMultiProg, initFSMultiEStateC, CryptoGames.SM.Construction.rootFSMultiC,
            CryptoGames.SM.Construction.lookupMultiFC, Comp.queries])
      (by have h : (redFSAuthDFPaperMultiProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1
              qep0 maxForwardJumps la tL t :
              CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam
                ((q + 1) * (maxForwardJumps + 1))) (mIface ℓ Pt) (Fig8DFG Pt ℓ) _
                .unit .unit .bool .bool).totalQueries (fun _ => 1) (fun _ => 0) 1 =
              1 * (if la then 1 else 2) := by simp
          dsimp only [CostedReduction.totalQueries] at h
          dsimp only [fig8CkaOpsShallow, ckaSchemeOps, mIface]
          cases la <;> simp only [↓reduceIte, Bool.false_eq_true] at h <;> omega)
      fun hℓ => (memWFRed_redFSAuthDFPaperMultiProg
        hWin hℓ hq32 hW hPt C Dh encPt encT idOf lam la tL t).toDslRedWFit
  bucket_fit stage la j qR qep0 tL par _ _ :=
    dslRedWFit_compileFsMultiDFAtomic hq32 C Dh encPt encT idOf lam stage la j qep0 qR
      ((q + 1) * (maxForwardJumps + 1)) _
      (by dsimp only [ckaCoinBranchDFRed,
            Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.coinBranchRed, Comp.queries]
          rw [comp_renameM_queries, comp_renameM_queries]
          simp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen,
            CryptoGames.SM.Construction.initFSMultiDFBucketPaperEStateC_queries,
            Comp.queries, Nat.add_zero, max_self])
      (by have hT := CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen_totalQueries
            (ckaInitA := (dhSchemeFb Dh).initA) (ckaInitB := (dhSchemeFb Dh).initB)
            (ckaSend := (dhSchemeFb Dh).send) (ckaReceive := (dhSchemeFb Dh).receive)
            (prngInit := (rootPRNG C.F encPt).init) (prngUp := (rootPRNG C.F encPt).up)
            (fsInitSender := (fsAtomicB C ℓ encT idOf ((q + 1) * (maxForwardJumps + 1))).initSender)
            (fsInitReceiver := (fsAtomicB C ℓ encT idOf ((q + 1) * (maxForwardJumps + 1))).initReceiver)
            (fsSend := (fsAtomicB C ℓ encT idOf ((q + 1) * (maxForwardJumps + 1))).send)
            (fsReceive := (fsAtomicB C ℓ encT idOf ((q + 1) * (maxForwardJumps + 1))).receive)
            (eqT := (· == ·)) (eqI := (· == ·))
            (eqM := @BEq.beq (LibsignalMsgPublicPart × Plain ℓ) instBEqOfDecidableEq)
            (eqE := @BEq.beq (ℕ × LibsignalCiphertextWithSalt32) instBEqOfDecidableEq)
            (lam := lam) (defaultE := (0, default))
            (sampKR := ($ᵗ (BitVec 256))) (sampKC := ($ᵗ (BitVec 256)))
            (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256)))
            (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4 qep0 maxForwardJumps true la tL par 1
          have hF := CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen_totalQueries
            (ckaInitA := (dhSchemeFb Dh).initA) (ckaInitB := (dhSchemeFb Dh).initB)
            (ckaSend := (dhSchemeFb Dh).send) (ckaReceive := (dhSchemeFb Dh).receive)
            (prngInit := (rootPRNG C.F encPt).init) (prngUp := (rootPRNG C.F encPt).up)
            (fsInitSender := (fsAtomicB C ℓ encT idOf ((q + 1) * (maxForwardJumps + 1))).initSender)
            (fsInitReceiver := (fsAtomicB C ℓ encT idOf ((q + 1) * (maxForwardJumps + 1))).initReceiver)
            (fsSend := (fsAtomicB C ℓ encT idOf ((q + 1) * (maxForwardJumps + 1))).send)
            (fsReceive := (fsAtomicB C ℓ encT idOf ((q + 1) * (maxForwardJumps + 1))).receive)
            (eqT := (· == ·)) (eqI := (· == ·))
            (eqM := @BEq.beq (LibsignalMsgPublicPart × Plain ℓ) instBEqOfDecidableEq)
            (eqE := @BEq.beq (ℕ × LibsignalCiphertextWithSalt32) instBEqOfDecidableEq)
            (lam := lam) (defaultE := (0, default))
            (sampKR := ($ᵗ (BitVec 256))) (sampKC := ($ᵗ (BitVec 256)))
            (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256)))
            (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 4 qep0 maxForwardJumps false la tL par 1
          dsimp only [CostedReduction.totalQueries] at hT hF
          dsimp only [ckaCoinBranchDFRed,
            Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.coinBranchRed, Comp.queries]
          rw [comp_renameM_queries, comp_renameM_queries]
          dsimp only [redFSAuthDFPaperMultiBucketModeProg]
          omega)
      fun hℓ => dslRedWFit_ckaCoinBranchDFRed C Dh encPt encT idOf lam ((q + 1) * (maxForwardJumps + 1)) _ _
        (memWFRed_redFSAuthDFPaperMultiBucketModeProg
          hWin hℓ hq32 hW hPt C Dh encPt encT idOf lam true la tL par).toDslRedWFit
        (memWFRed_redFSAuthDFPaperMultiBucketModeProg
          hWin hℓ hq32 hW hPt C Dh encPt encT idOf lam false la tL par).toDslRedWFit

/-- **Unconditional `DslRedWFit` for `R.B_fs` on `v1SessionRedsHaltedClamped`** (all `stage, la,
j, tL, t`, covering both `B_fs2` and `B_fs3`). -/
theorem v1SessionRedsHaltedClamped_B_fs_dslRedWFit {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs stage la j tL t) :=
  v1SessionRedsHaltedClamped_B_fs_dslRedWFit_of_core C K idA idB Dh encPt encT decT lam
    (outerDFMultiFsCoreFit hWin hq32 hW hPt C Dh encPt encT (idsOf idA idB) lam) stage la j tL t

/-- **Unconditional `DslRedWFit` for `R.B_fs_u` on `v1SessionRedsHaltedClamped`** (all `stage, la,
j, tL, par, t`). -/
theorem v1SessionRedsHaltedClamped_B_fs_u_dslRedWFit {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ
        C K idA idB Dh encPt encT decT lam qep q).B_fs_u stage la j tL par t) :=
  v1SessionRedsHaltedClamped_B_fs_u_dslRedWFit_of_core C K idA idB Dh encPt encT decT lam
    (outerDFMultiFsCoreFit hWin hq32 hW hPt C Dh encPt encT (idsOf idA idB) lam) stage la j tL par t

/-- **Unconditional 10-field `OuterDFDslFitHoles` bundle on `v1SessionRedsHaltedClamped`** for any
`WF` with `WF.df = sharedWF_df Pt ℓ w n q` and `WF.fs = sharedWF_fs Pt ℓ w n q` (ZERO residual
hypotheses!). -/
theorem v1SessionRedsHaltedClamped_outerDFDslFitHoles {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (WF : WFits Pt ℓ)
    (hWFdf : WF.df = sharedWF_df Pt ℓ w n q) (hWFfs : WF.fs = sharedWF_fs Pt ℓ w n q)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    OuterDFDslFitHoles WF qep q ((sessionClassesAbs Pt ℓ w n q).df)
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) :=
  v1SessionRedsHaltedClamped_outerDFDslFitHoles_of_core hWin hq32 hW hPt WF hWFdf hWFfs
    C K idA idB Dh encPt encT decT lam
    (outerDFMultiFsCoreFit hWin hq32 hW hPt C Dh encPt encT (idsOf idA idB) lam)

end CoreFitAssembly

end Computational.Proofs.WordRAM.Session.OuterDFReachWFFsCore
