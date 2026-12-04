/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM  -- proof-setup: allow-public-import Fig8G and FsG appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import QueriesIn appears in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import SampFn and reSampR appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynFig8ChallSim, dynFig8PrivRedB, dynFig8RedFSPriv, and dynFig8RedFSPrivCoin appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import dynFig8RedFSAuth appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import fig8ToSessOps, liftSessBaseRed, sessBaseIface, and withAtomicSmp appear in public signatures
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.E2E.SessionAuthBridge
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySessBij
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.Engine
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.ReductionDsl.SM.Theorem1
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Session.DynIdBase

/-!
# Challenger-Freeness Inside Loops for `#22` `s3` Dynamic Reductions (`Session/Fig8DynNoChalLoops`)

**Not trusted.** Proves `LoopQueriesIn` / `RedLoopQueriesIn` challenger-freeness
(`fun g => ¬ (g matches .inr (.inr _))`) across all three phases (`init`, `handle`, `finish`) of the
lifted and resampled reductions `R_re` for the 5 clamped `s3` reductions:

* `#40` `dynFig8ChallSim` (`dynFig8ChallSim_re_loopQueriesIn`)
* `#41` `dynFig8PrivRedB` (`dynFig8PrivRedB_re_loopQueriesIn`)
* `#47` `dynFig8RedFSAuth` (`dynFig8RedFSAuth_re_loopQueriesIn`)
* `#48` `dynFig8RedFSPriv` (`dynFig8RedFSPriv_re_loopQueriesIn`)
* `#49` `dynFig8RedFSPrivCoin` (`dynFig8RedFSPrivCoin_re_loopQueriesIn`)

together with the polymorphic transfer theorem `loopQueriesIn_reSampR_liftSessBaseRed_of_source`
(reusable for `#54, #56, #59` in `s4`).

LEAVES: none (infrastructure for `#22` `s3` `BankedSessionSpecsFig8`; `std3` axioms only).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASort DHFun ckaOps ckaSMQ ckaSMR ckaSig)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag fsaeadHeaderAdIface prngSMCodec prngSMCodecDF)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (challSimProg privRedBProg simChallC simCorrC simDeliverC simHandleC simInitC
  simInjectC simSendC simTransmitC)
open CryptoGames.SM.Construction (Mode fsCommitC fsFsRecvC fsFsSendC fsRevealC fsStartRecvC
  fsStartSendC healEpoch hooksFSC implUniEC initFSEStateC lookupFC rangeListC redFSPrivUniCoinProg
  redFSPrivUniProg rootFSC)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy challEC commitEC corrEC deliverEC implEC
  injectEC transmitEC vRecvC vRecvStep1C vSendC vSendStep1C)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (Fig8G FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicSort Comp CostedReduction Expr GameCodec IdKey Iface Ops OTCCATag Sig Ty
  UniformSamplerTag Var atomicBaseSamplers atomicFig8Ops atomicFsOps atomicSessionOps atomicSig
  coinOnlyBaseIface fig8SmCodec fig8SmCodecDF fig8SmIface fsaeadHeaderIface slotOtccaTargetIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (fsMultiBucketAuthCommitC
  fsMultiBucketAuthFsRecvC fsMultiBucketAuthFsSendC fsMultiBucketAuthRevealC
  fsMultiBucketAuthStartRecvC fsMultiBucketAuthStartSendC hooksFSMultiBucketAuthC
  initFSMultiBucketAuthEStateC lookupMultiBucketFC rangeListBucketC redFSAuthMultiBucketProg
  rootFSMultiBucketAuthC)
open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff)
open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux dummyRed guardRed mapCtx mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftE liftRed
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle callAdaptR
  compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (compileFsAtomic compileSmAtomic
  fig8CkaOpsShallow fsPureAuxBundle fsSampMacro smPureAuxBundle smSampMacro)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (callBinaryComp envFst2 envId1
  envSwapFst2 fsMultiPureAuxBundle fsMultiSampMacro fsaeadMultiAtomicIface realCrStep routerStTy
  slotCrStep substNoQueryComp substQueryComp substQueryRed toFsTag)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift defaultIdKey defaultIdOf
  dynExtOps dynInTy elimDynComp elimDynRed liftStaticC)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8ChallSim dynFig8PrivRedB
  dynFig8RedFSPriv dynFig8RedFSPrivCoin dynFig8SingleRed dynPureAuxBind dynPureAuxInit
  mkInitOnlyDynRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (ckaDFToFig8AdaptersExt ckaToFig8AdaptersExt
  compileFsMultiAtomicExt compileFsMultiDFAtomicExt compilePureAuxRedLift dynFig8RedFSAuth
  dynFig8RedFSAuthExt ensureSessInitExt fig8RedFSAuthRawExt initRealSessCompExt initSlotSessCompExt
  liftBaseSampExt liftFsCoinCompExt liftNoQuerySlotCompExt liftSlotHybStepExt liftStaticRed
  realChStepExt realCsStepExt realDlStepExt realIjStepExt realTrStepExt routerQueryMacroExt
  runLazyPubSessExt slotChStepExt slotCsStepExt slotDlStepExt slotIjStepExt slotOtccaImplExt
  slotTrStepExt)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC dropSamplePtSamp fig8ToSessOps
  inlOpsC inlOpsRed liftSessBaseRed noSamp noSamplePt_liftC ptStbl sessBaseIface sessPtIface
  withAtomicSmp withBaseSmp)

namespace Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops

/-! ## §1. `LoopQueriesIn` & `RedLoopQueriesIn` Definitions and Structural Preservation -/

/-- Every query node strictly inside a loop construct (`.iter`, `.findM`, `.anyM`, `.mapM`,
`.consumeFirstM`, `.foldM`) of `cm` has its tag in `U_eq` (matching `NoChalInLoops`). -/
@[expose] def LoopQueriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (U_eq : I.Tag → Prop) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => True
  | _, _, .bind c k => LoopQueriesIn U_eq c ∧ LoopQueriesIn U_eq k
  | _, _, .ite _ c d => LoopQueriesIn U_eq c ∧ LoopQueriesIn U_eq d
  | _, _, .caseOpt _ n s => LoopQueriesIn U_eq n ∧ LoopQueriesIn U_eq s
  | _, _, .caseSum _ l r => LoopQueriesIn U_eq l ∧ LoopQueriesIn U_eq r
  | _, _, .iter _ _ body => QueriesIn U_eq body
  | _, _, .findM _ _ p => QueriesIn U_eq p
  | _, _, .anyM _ _ p => QueriesIn U_eq p
  | _, _, .mapM _ _ f => QueriesIn U_eq f
  | _, _, .consumeFirstM _ _ p _ => QueriesIn U_eq p
  | _, _, .foldM _ _ _ f => QueriesIn U_eq f

/-- Phase-wise `LoopQueriesIn` across `(init, handle, finish)` of a `CostedReduction`. -/
@[expose] def RedLoopQueriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (U_eq : I.Tag → Prop)
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Prop :=
  LoopQueriesIn U_eq R.init ∧ LoopQueriesIn U_eq R.handle ∧ LoopQueriesIn U_eq R.finish

theorem LoopQueriesIn.of_queriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U_eq : I.Tag → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t},
      QueriesIn U_eq cm → LoopQueriesIn U_eq cm
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind _ _, h | _, _, .ite _ _ _, h | _, _, .caseOpt _ _ _, h | _, _, .caseSum _ _ _, h =>
      ⟨LoopQueriesIn.of_queriesIn h.1, LoopQueriesIn.of_queriesIn h.2⟩
  | _, _, .iter _ _ _, h | _, _, .findM _ _ _, h | _, _, .anyM _ _ _, h | _, _, .mapM _ _ _, h
  | _, _, .consumeFirstM _ _ _ _, h | _, _, .foldM _ _ _ _, h => h

theorem LoopQueriesIn.mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U V : I.Tag → Prop} (hUV : ∀ g, U g → V g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      LoopQueriesIn U cm → LoopQueriesIn V cm
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind c k, h => ⟨LoopQueriesIn.mono hUV c h.1, LoopQueriesIn.mono hUV k h.2⟩
  | _, _, .ite _ c d, h => ⟨LoopQueriesIn.mono hUV c h.1, LoopQueriesIn.mono hUV d h.2⟩
  | _, _, .caseOpt _ n s, h => ⟨LoopQueriesIn.mono hUV n h.1, LoopQueriesIn.mono hUV s h.2⟩
  | _, _, .caseSum _ l r, h => ⟨LoopQueriesIn.mono hUV l h.1, LoopQueriesIn.mono hUV r h.2⟩
  | _, _, .iter _ _ body, h => QueriesIn.mono hUV body h
  | _, _, .findM _ _ p, h => QueriesIn.mono hUV p h
  | _, _, .anyM _ _ p, h => QueriesIn.mono hUV p h
  | _, _, .mapM _ _ f, h => QueriesIn.mono hUV f h
  | _, _, .consumeFirstM _ _ p _, h => QueriesIn.mono hUV p h
  | _, _, .foldM _ _ _ f, h => QueriesIn.mono hUV f h

theorem RedLoopQueriesIn.mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {U V : I.Tag → Prop} (hUV : ∀ g, U g → V g)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (h : RedLoopQueriesIn U R) : RedLoopQueriesIn V R :=
  ⟨LoopQueriesIn.mono hUV R.init h.1,
    LoopQueriesIn.mono hUV R.handle h.2.1,
    LoopQueriesIn.mono hUV R.finish h.2.2⟩

private theorem queriesIn_renameM_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      QueriesIn U (c.renameM ξ) ↔ QueriesIn U c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => Iff.rfl
  | _, _, _, ξ, .bind c k =>
      and_congr (queriesIn_renameM_iff ξ c) (queriesIn_renameM_iff _ k)
  | _, _, _, ξ, .ite _ c d =>
      and_congr (queriesIn_renameM_iff ξ c) (queriesIn_renameM_iff ξ d)
  | _, _, _, ξ, .caseOpt _ n s =>
      and_congr (queriesIn_renameM_iff ξ n) (queriesIn_renameM_iff _ s)
  | _, _, _, _, .caseSum _ l r =>
      and_congr (queriesIn_renameM_iff _ l) (queriesIn_renameM_iff _ r)
  | _, _, _, _, .iter _ _ body | _, _, _, _, .findM _ _ body | _, _, _, _, .anyM _ _ body
  | _, _, _, _, .mapM _ _ body | _, _, _, _, .consumeFirstM _ _ body _
  | _, _, _, _, .foldM _ _ _ body =>
      queriesIn_renameM_iff _ body

private theorem loopQueriesIn_renameM_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      LoopQueriesIn U (c.renameM ξ) ↔ LoopQueriesIn U c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => Iff.rfl
  | _, _, _, ξ, .bind c k =>
      and_congr (loopQueriesIn_renameM_iff ξ c) (loopQueriesIn_renameM_iff _ k)
  | _, _, _, ξ, .ite _ c d =>
      and_congr (loopQueriesIn_renameM_iff ξ c) (loopQueriesIn_renameM_iff ξ d)
  | _, _, _, ξ, .caseOpt _ n s =>
      and_congr (loopQueriesIn_renameM_iff ξ n) (loopQueriesIn_renameM_iff _ s)
  | _, _, _, _, .caseSum _ l r =>
      and_congr (loopQueriesIn_renameM_iff _ l) (loopQueriesIn_renameM_iff _ r)
  | _, _, _, _, .iter _ _ body | _, _, _, _, .findM _ _ body | _, _, _, _, .anyM _ _ body
  | _, _, _, _, .mapM _ _ body | _, _, _, _, .consumeFirstM _ _ body _
  | _, _, _, _, .foldM _ _ _ body =>
      queriesIn_renameM_iff _ body

private theorem queriesIn_inlOpsC_iff {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      QueriesIn U (inlOpsC (O₂ := O₂) c) ↔ QueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => Iff.rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      and_congr (queriesIn_inlOpsC_iff c) (queriesIn_inlOpsC_iff k)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      queriesIn_inlOpsC_iff b

private theorem loopQueriesIn_inlOpsC_iff {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      LoopQueriesIn U (inlOpsC (O₂ := O₂) c) ↔ LoopQueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => Iff.rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      and_congr (loopQueriesIn_inlOpsC_iff c) (loopQueriesIn_inlOpsC_iff k)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      queriesIn_inlOpsC_iff b

private theorem queriesIn_liftStaticC_iff {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      QueriesIn U (liftStaticC c) ↔ QueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => Iff.rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      and_congr (queriesIn_liftStaticC_iff c) (queriesIn_liftStaticC_iff k)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      queriesIn_liftStaticC_iff b

private theorem loopQueriesIn_liftStaticC_iff {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      LoopQueriesIn U (liftStaticC c) ↔ LoopQueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => Iff.rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      and_congr (loopQueriesIn_liftStaticC_iff c) (loopQueriesIn_liftStaticC_iff k)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      queriesIn_liftStaticC_iff b

private theorem queriesIn_elimDynComp_iff {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      QueriesIn U (elimDynComp L c) ↔ QueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => Iff.rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      and_congr (queriesIn_elimDynComp_iff L c) (queriesIn_elimDynComp_iff L k)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      queriesIn_elimDynComp_iff L b

private theorem loopQueriesIn_elimDynComp_iff {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      LoopQueriesIn U (elimDynComp L c) ↔ LoopQueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => Iff.rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      and_congr (loopQueriesIn_elimDynComp_iff L c) (loopQueriesIn_elimDynComp_iff L k)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      queriesIn_elimDynComp_iff L b

/-! ## §2. Transfer Across `fig8ToSessOps` → `liftSessBaseRed` → `reSampR` -/

private theorem queriesIn_guardQ {S : Sig} {O : Ops S} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'} {I' : Iface S T₀} {tbl : OpQTbl O T'}
    {U : I'.Tag → Prop} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O I' Γ t)
    (hc : QueriesIn U c) : QueriesIn U (guardQ tbl e c) := by
  dsimp only [guardQ]
  split_ifs
  · exact trivial
  · exact hc

private theorem queriesIn_liftE {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      QueriesIn (I := withOpQ I E tbl stbl)
        (fun g => ¬ (g matches .inr (.inr _))) (liftE I E tbl stbl e)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => trivial
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      queriesIn_guardQ _ _ ⟨queriesIn_liftE I E tbl stbl a, trivial⟩
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b =>
      queriesIn_guardQ _ _
        ⟨queriesIn_liftE I E tbl stbl a,
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftE I E tbl stbl b), trivial⟩
  | _, _, .ite c a b =>
      queriesIn_guardQ _ _
        ⟨queriesIn_liftE I E tbl stbl c,
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftE I E tbl stbl a),
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftE I E tbl stbl b)⟩
  | _, _, .caseOpt e n s =>
      queriesIn_guardQ _ _
        ⟨queriesIn_liftE I E tbl stbl e,
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftE I E tbl stbl n),
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftE I E tbl stbl s)⟩
  | _, _, .caseSum e l r =>
      queriesIn_guardQ _ _
        ⟨queriesIn_liftE I E tbl stbl e,
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftE I E tbl stbl l),
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftE I E tbl stbl r)⟩
  | _, _, .letE e b =>
      queriesIn_guardQ _ _ ⟨queriesIn_liftE I E tbl stbl e, queriesIn_liftE I E tbl stbl b⟩
  | _, _, .op o a => by
      dsimp only [liftE]
      split_ifs with h
      · exact And.intro (queriesIn_liftE I E tbl stbl a)
          (And.intro (fun h' => by cases h') trivial)
      · exact queriesIn_guardQ _ _ ⟨queriesIn_liftE I E tbl stbl a, trivial⟩
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p =>
      queriesIn_guardQ _ _
        ⟨queriesIn_liftE I E tbl stbl l,
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftE I E tbl stbl p)⟩
  | _, _, .foldrB _ l z f =>
      queriesIn_guardQ _ _
        ⟨queriesIn_liftE I E tbl stbl l, trivial,
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftE I E tbl stbl z),
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftE I E tbl stbl f)⟩
  | _, _, .tset m i a =>
      queriesIn_guardQ _ _
        ⟨queriesIn_liftE I E tbl stbl m,
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftE I E tbl stbl i),
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftE I E tbl stbl a), trivial⟩

private theorem queriesIn_liftC_of_source {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      QueriesIn (fun _ => False) c →
      QueriesIn (I := withOpQ I E tbl stbl)
        (fun g => ¬ (g matches .inr (.inr _))) (liftC I E tbl stbl c)
  | _, _, .ret e, _ => queriesIn_liftE I E tbl stbl e
  | _, _, .bind c k, h =>
      ⟨queriesIn_liftC_of_source I E tbl stbl c h.1,
        queriesIn_liftC_of_source I E tbl stbl k h.2⟩
  | _, _, .ite b c d, h => by
      dsimp only [liftC]
      split_ifs
      · exact ⟨queriesIn_liftC_of_source I E tbl stbl c h.1,
          queriesIn_liftC_of_source I E tbl stbl d h.2⟩
      · exact ⟨queriesIn_liftE I E tbl stbl b,
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftC_of_source I E tbl stbl c h.1),
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftC_of_source I E tbl stbl d h.2)⟩
  | _, _, .caseOpt e n s, h => by
      dsimp only [liftC]
      split_ifs
      · exact ⟨queriesIn_liftC_of_source I E tbl stbl n h.1,
          queriesIn_liftC_of_source I E tbl stbl s h.2⟩
      · exact ⟨queriesIn_liftE I E tbl stbl e,
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftC_of_source I E tbl stbl n h.1),
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftC_of_source I E tbl stbl s h.2)⟩
  | _, _, .caseSum e l r, h => by
      dsimp only [liftC]
      split_ifs
      · exact ⟨queriesIn_liftC_of_source I E tbl stbl l h.1,
          queriesIn_liftC_of_source I E tbl stbl r h.2⟩
      · exact ⟨queriesIn_liftE I E tbl stbl e,
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftC_of_source I E tbl stbl l h.1),
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftC_of_source I E tbl stbl r h.2)⟩
  | _, _, .sample s e, _ => by
      dsimp only [liftC]
      by_cases hs : (stbl s).isSome = true <;> by_cases hq : qFree tbl e = true <;>
        simp only [hs, hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
      · exact fun h' => by cases h'
      · exact And.intro (queriesIn_liftE I E tbl stbl e) (fun h' => by cases h')
      · exact trivial
      · exact And.intro (queriesIn_liftE I E tbl stbl e) trivial
  | _, _, .query _ _, h => nomatch h
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h | _, _, .anyM _ e body, h
  | _, _, .mapM _ e body, h => by
      dsimp only [liftC]
      split_ifs
      · exact queriesIn_liftC_of_source I E tbl stbl body h
      · exact ⟨queriesIn_liftE I E tbl stbl e,
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftC_of_source I E tbl stbl body h)⟩
  | _, _, .consumeFirstM _ l p mk, h => by
      dsimp only [liftC]
      split_ifs
      · exact queriesIn_liftC_of_source I E tbl stbl p h
      · exact ⟨queriesIn_liftE I E tbl stbl l,
          ⟨(queriesIn_renameM_iff _ _).2 (queriesIn_liftE I E tbl stbl mk), trivial⟩,
          ⟨trivial, (queriesIn_renameM_iff _ _).2 (queriesIn_liftC_of_source I E tbl stbl p h)⟩,
          trivial⟩
  | _, _, .foldM _ l z f, h => by
      dsimp only [liftC]
      split_ifs
      · exact queriesIn_liftC_of_source I E tbl stbl f h
      · exact ⟨queriesIn_liftE I E tbl stbl l,
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftE I E tbl stbl z),
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftC_of_source I E tbl stbl f h)⟩

private theorem loopQueriesIn_liftC_of_source {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      LoopQueriesIn (fun _ => False) c →
      LoopQueriesIn (I := withOpQ I E tbl stbl)
        (fun g => ¬ (g matches .inr (.inr _))) (liftC I E tbl stbl c)
  | _, _, .ret e, _ => LoopQueriesIn.of_queriesIn (queriesIn_liftE I E tbl stbl e)
  | _, _, .bind c k, h =>
      ⟨loopQueriesIn_liftC_of_source I E tbl stbl c h.1,
        loopQueriesIn_liftC_of_source I E tbl stbl k h.2⟩
  | _, _, .ite b c d, h => by
      dsimp only [liftC]
      split_ifs
      · exact ⟨loopQueriesIn_liftC_of_source I E tbl stbl c h.1,
          loopQueriesIn_liftC_of_source I E tbl stbl d h.2⟩
      · exact ⟨LoopQueriesIn.of_queriesIn (queriesIn_liftE I E tbl stbl b),
          (loopQueriesIn_renameM_iff _ _).2 (loopQueriesIn_liftC_of_source I E tbl stbl c h.1),
          (loopQueriesIn_renameM_iff _ _).2 (loopQueriesIn_liftC_of_source I E tbl stbl d h.2)⟩
  | _, _, .caseOpt e n s, h => by
      dsimp only [liftC]
      split_ifs
      · exact ⟨loopQueriesIn_liftC_of_source I E tbl stbl n h.1,
          loopQueriesIn_liftC_of_source I E tbl stbl s h.2⟩
      · exact ⟨LoopQueriesIn.of_queriesIn (queriesIn_liftE I E tbl stbl e),
          (loopQueriesIn_renameM_iff _ _).2 (loopQueriesIn_liftC_of_source I E tbl stbl n h.1),
          (loopQueriesIn_renameM_iff _ _).2 (loopQueriesIn_liftC_of_source I E tbl stbl s h.2)⟩
  | _, _, .caseSum e l r, h => by
      dsimp only [liftC]
      split_ifs
      · exact ⟨loopQueriesIn_liftC_of_source I E tbl stbl l h.1,
          loopQueriesIn_liftC_of_source I E tbl stbl r h.2⟩
      · exact ⟨LoopQueriesIn.of_queriesIn (queriesIn_liftE I E tbl stbl e),
          (loopQueriesIn_renameM_iff _ _).2 (loopQueriesIn_liftC_of_source I E tbl stbl l h.1),
          (loopQueriesIn_renameM_iff _ _).2 (loopQueriesIn_liftC_of_source I E tbl stbl r h.2)⟩
  | _, _, .sample s e, _ => by
      dsimp only [liftC]
      by_cases hs : (stbl s).isSome = true <;> by_cases hq : qFree tbl e = true <;>
        simp only [hs, hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
      · exact trivial
      · exact And.intro (LoopQueriesIn.of_queriesIn (queriesIn_liftE I E tbl stbl e)) trivial
      · exact trivial
      · exact And.intro (LoopQueriesIn.of_queriesIn (queriesIn_liftE I E tbl stbl e)) trivial
  | _, _, .query _ e, _ => by
      dsimp only [liftC]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte]
      · exact trivial
      · exact And.intro (LoopQueriesIn.of_queriesIn (queriesIn_liftE I E tbl stbl e)) trivial
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h | _, _, .anyM _ e body, h
  | _, _, .mapM _ e body, h => by
      dsimp only [liftC]
      split_ifs
      · exact queriesIn_liftC_of_source I E tbl stbl body h
      · exact ⟨LoopQueriesIn.of_queriesIn (queriesIn_liftE I E tbl stbl e),
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftC_of_source I E tbl stbl body h)⟩
  | _, _, .consumeFirstM _ l p mk, h => by
      dsimp only [liftC]
      split_ifs
      · exact queriesIn_liftC_of_source I E tbl stbl p h
      · exact ⟨LoopQueriesIn.of_queriesIn (queriesIn_liftE I E tbl stbl l),
          ⟨(queriesIn_renameM_iff _ _).2 (queriesIn_liftE I E tbl stbl mk), trivial⟩,
          ⟨trivial, (queriesIn_renameM_iff _ _).2 (queriesIn_liftC_of_source I E tbl stbl p h)⟩,
          trivial⟩
  | _, _, .foldM _ l z f, h => by
      dsimp only [liftC]
      split_ifs
      · exact queriesIn_liftC_of_source I E tbl stbl f h
      · exact ⟨LoopQueriesIn.of_queriesIn (queriesIn_liftE I E tbl stbl l),
          LoopQueriesIn.of_queriesIn ((queriesIn_renameM_iff _ _).2 (queriesIn_liftE I E tbl stbl z)),
          (queriesIn_renameM_iff _ _).2 (queriesIn_liftC_of_source I E tbl stbl f h)⟩

private theorem queriesIn_dropSamplePtSamp {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {U : J.Tag → Prop} {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : (withAtomicSmp J).smp.Samp) (e : Expr O Γ ((withAtomicSmp J).smp.sDom s))
    (hs : (!Computational.Proofs.WordRAM.Session.Fig8Compile.isSamplePt s) = true) :
    QueriesIn (I := withBaseSmp J) U (dropSamplePtSamp s e hs) := by
  rcases s with _ | _ | (_ | _ | _ | _)
  · exact trivial
  · exact trivial
  · exact trivial
  · exact trivial
  · exact trivial
  · exact nomatch hs

private theorem loopQueriesIn_dropSamplePtSamp {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {U : J.Tag → Prop} {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : (withAtomicSmp J).smp.Samp) (e : Expr O Γ ((withAtomicSmp J).smp.sDom s))
    (hs : (!Computational.Proofs.WordRAM.Session.Fig8Compile.isSamplePt s) = true) :
    LoopQueriesIn (I := withBaseSmp J) U (dropSamplePtSamp s e hs) :=
  LoopQueriesIn.of_queriesIn (queriesIn_dropSamplePtSamp s e hs)

private theorem queriesIn_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {U : J.Tag → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t)
      (hs : noSamp Computational.Proofs.WordRAM.Session.Fig8Compile.isSamplePt c = true),
      QueriesIn (I := withAtomicSmp J) U c →
      QueriesIn (I := withBaseSmp J) U (dropSamplePtC c hs)
  | _, _, .ret _, _, _ => trivial
  | _, _, .query _ _, _, h => h
  | _, _, .sample s e, hs, _ => queriesIn_dropSamplePtSamp s e hs
  | _, _, .bind c k, _, h | _, _, .ite _ c k, _, h | _, _, .caseOpt _ c k, _, h
  | _, _, .caseSum _ c k, _, h =>
      ⟨queriesIn_dropSamplePtC c _ h.1, queriesIn_dropSamplePtC k _ h.2⟩
  | _, _, .iter _ _ b, _, h | _, _, .findM _ _ b, _, h | _, _, .anyM _ _ b, _, h
  | _, _, .mapM _ _ b, _, h | _, _, .consumeFirstM _ _ b _, _, h
  | _, _, .foldM _ _ _ b, _, h =>
      queriesIn_dropSamplePtC b _ h

private theorem loopQueriesIn_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {U : J.Tag → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t)
      (hs : noSamp Computational.Proofs.WordRAM.Session.Fig8Compile.isSamplePt c = true),
      LoopQueriesIn (I := withAtomicSmp J) U c →
      LoopQueriesIn (I := withBaseSmp J) U (dropSamplePtC c hs)
  | _, _, .ret _, _, _ | _, _, .query _ _, _, _ => trivial
  | _, _, .sample s e, hs, _ => loopQueriesIn_dropSamplePtSamp s e hs
  | _, _, .bind c k, _, h | _, _, .ite _ c k, _, h | _, _, .caseOpt _ c k, _, h
  | _, _, .caseSum _ c k, _, h =>
      ⟨loopQueriesIn_dropSamplePtC c _ h.1, loopQueriesIn_dropSamplePtC k _ h.2⟩
  | _, _, .iter _ _ b, _, h | _, _, .findM _ _ b, _, h | _, _, .anyM _ _ b, _, h
  | _, _, .mapM _ _ b, _, h | _, _, .consumeFirstM _ _ b _, _, h
  | _, _, .foldM _ _ _ b, _, h =>
      queriesIn_dropSamplePtC b _ h

theorem loopQueriesIn_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (U : I.Tag → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      LoopQueriesIn (I := reSampI I f) U (reSampC f c) ↔ LoopQueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => Iff.rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      and_congr (loopQueriesIn_reSampC f U c) (loopQueriesIn_reSampC f U k)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      queriesIn_reSampC f U b

/-- **Polymorphic source-to-`R_re` loop-query transfer theorem**: any `atomicFig8Ops` reduction `R`
with zero `Comp.query` inside loop bodies (`RedLoopQueriesIn (fun _ => False) R`) lifts and
resamples to `RedLoopQueriesIn (fun g => ¬ (g matches .inr (.inr _)))` on `R_re`. -/
theorem loopQueriesIn_reSampR_liftSessBaseRed_of_source
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out)
    (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (fun g => ¬ (g matches .inr (.inr _)))
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R))) := by
  let J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
  have hDrop : ∀ {U : J.Tag → Prop} {Γ t}
      (cL : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t)
      (hSmp : noSamp (J := J) Computational.Proofs.WordRAM.Session.Fig8Compile.isSamplePt cL = true)
      (hL : LoopQueriesIn (I := J) U cL),
      LoopQueriesIn (I := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        U (dropSamplePtC (J := J) cL hSmp) :=
    fun cL hSmp hL => loopQueriesIn_dropSamplePtC (J := J) cL hSmp hL
  have hPhase : ∀ {U : J.Tag → Prop} {Γ t}
      (h1 : ∀ a, U (.inl a)) (h2 : ∀ b, U (.inr (.inl b)))
      (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
      (hc : LoopQueriesIn (fun _ => False) c),
      LoopQueriesIn
        (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
        U
        (reSampC f (dropSamplePtC (J := J)
          (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
            (inlOpsC (inlOpsC c)))
          (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
            (inlOpsC (inlOpsC c))))) := fun h1 h2 c hc =>
    (loopQueriesIn_reSampC f _ _).2
      (hDrop _ (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (inlOpsC (inlOpsC c)))
        (LoopQueriesIn.mono
          (by rintro (a | (b | _)) h
              · exact h1 a
              · exact h2 b
              · exact False.elim (h rfl)) _
          (loopQueriesIn_liftC_of_source (withAtomicSmp I)
            (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) _
            ((loopQueriesIn_inlOpsC_iff _).2 ((loopQueriesIn_inlOpsC_iff _).2 hc)))))
  exact ⟨hPhase (fun _ h => nomatch h) (fun _ h => nomatch h) R.init hR.1,
    hPhase (fun _ h => nomatch h) (fun _ h => nomatch h) R.handle hR.2.1,
    hPhase (fun _ h => nomatch h) (fun _ h => nomatch h) R.finish hR.2.2⟩

theorem loopQueriesIn_reSampR_liftSessBaseRed_fig8Sm
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (f : SampFn (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fig8SmIface ℓ Pt)
      G Cd rIn aIn aOut out)
    (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn
      (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt)) f)
      (fun g => ¬ (g matches .inr (.inr _)))
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
        (fig8ToSessOps K decT R))) :=
  RedLoopQueriesIn.mono (by rintro (_ | (_ | _)) h <;> exact h) _
    (loopQueriesIn_reSampR_liftSessBaseRed_of_source (Fig8G Pt ℓ) (fig8SmIface ℓ Pt) f R hR)

theorem loopQueriesIn_reSampR_liftSessBaseRed_fsHdr
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (f : SampFn (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)))
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      G Cd rIn aIn aOut out)
    (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn
      (I := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt)) f)
      (fun g => ¬ (g matches .inr (.inr _)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R))) :=
  RedLoopQueriesIn.mono (by rintro (_ | (_ | _)) h <;> exact h) _
    (loopQueriesIn_reSampR_liftSessBaseRed_of_source (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) f R hR)

/-! ## §3. Compiler & Dynamic-Lift Preservation of `LoopQueriesIn (fun _ => False)` -/

private theorem queriesIn_false_callMacroAux {S₁ S₂ : Sig} {O₂ : Ops S₂}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S₂ T₂}
    (fSort : S₁.Base → Ty S₂) (auxT : Ty S₂) (Γ : List (Ty S₁)) {u v : Ty S₁}
    (m : Comp O₂ I₂ [mapTy fSort u, auxT] (mapTy fSort v))
    (hm : QueriesIn (fun _ => False) m) :
    QueriesIn (fun _ => False) (callMacroAux fSort auxT Γ m) :=
  (queriesIn_renameM_iff _ m).2 hm

private theorem loopQueriesIn_false_callMacroAux {S₁ S₂ : Sig} {O₂ : Ops S₂}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S₂ T₂}
    (fSort : S₁.Base → Ty S₂) (auxT : Ty S₂) (Γ : List (Ty S₁)) {u v : Ty S₁}
    (m : Comp O₂ I₂ [mapTy fSort u, auxT] (mapTy fSort v))
    (hm : LoopQueriesIn (fun _ => False) m) :
    LoopQueriesIn (fun _ => False) (callMacroAux fSort auxT Γ m) :=
  (loopQueriesIn_renameM_iff _ m).2 hm

private theorem queriesIn_false_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (hSamp : ∀ s, QueriesIn (fun _ => False) (M.sampMacro s)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      QueriesIn (fun _ => False) c →
      QueriesIn (fun _ => False) (compilePureAuxComp M c)
  | _, _, .ret _, _ => trivial
  | _, _, .sample s _, _ =>
      ⟨trivial, queriesIn_false_callMacroAux M.fSort auxT _ (M.sampMacro s) (hSamp s)⟩
  | _, _, .query _ _, h => nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h =>
      ⟨queriesIn_false_compilePureAuxComp M hSamp c h.1,
        queriesIn_false_compilePureAuxComp M hSamp k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      queriesIn_false_compilePureAuxComp M hSamp b h

private theorem loopQueriesIn_false_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (hSamp : ∀ s, QueriesIn (fun _ => False) (M.sampMacro s))
    (hQuery : ∀ g, LoopQueriesIn (fun _ => False) (M.queryMacro g)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      LoopQueriesIn (fun _ => False) c →
      LoopQueriesIn (fun _ => False) (compilePureAuxComp M c)
  | _, _, .ret _, _ => trivial
  | _, _, .sample s _, _ =>
      ⟨trivial, LoopQueriesIn.of_queriesIn
        (queriesIn_false_callMacroAux M.fSort auxT _ (M.sampMacro s) (hSamp s))⟩
  | _, _, .query g _, _ =>
      ⟨trivial, loopQueriesIn_false_callMacroAux M.fSort auxT _ (M.queryMacro g) (hQuery g)⟩
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h =>
      ⟨loopQueriesIn_false_compilePureAuxComp M hSamp hQuery c h.1,
        loopQueriesIn_false_compilePureAuxComp M hSamp hQuery k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      queriesIn_false_compilePureAuxComp M hSamp b h

private theorem redLoopQueriesIn_false_compilePureAuxRed {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι κ : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {G : OracleSpec κ}
    {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G} {auxT : Ty S₂}
    {rIn₁ aIn₁ aOut₁ out₁ : Ty S₁} {rIn₂ aIn₂ aOut₂ out₂ : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (A : PureAuxAdapters M.fSort O₂ C₁ C₂ auxT rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
    (hSamp : ∀ s, QueriesIn (fun _ => False) (M.sampMacro s))
    (hQuery : ∀ g, LoopQueriesIn (fun _ => False) (M.queryMacro g))
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁)
    (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn (fun _ => False) (compilePureAuxRed M A R) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [compilePureAuxRed, LoopQueriesIn, Comp.wkTop2]
    exact ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2
        (loopQueriesIn_false_compilePureAuxComp M hSamp hQuery R.init hR.1),
      trivial⟩
  · dsimp only [compilePureAuxRed, LoopQueriesIn, Comp.wkTop3]
    exact ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2
        (loopQueriesIn_false_compilePureAuxComp M hSamp hQuery R.handle hR.2.1),
      trivial⟩
  · dsimp only [compilePureAuxRed, LoopQueriesIn, Comp.wkTop3]
    exact ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2
        (loopQueriesIn_false_compilePureAuxComp M hSamp hQuery R.finish hR.2.2),
      trivial⟩

private theorem redLoopQueriesIn_false_guardRed {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (P : Prop) [Decidable P]
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (aDef : Expr O [] aIn) (rDef : Expr O [] Cd.R) (outDef : Expr O [] out)
    (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn (fun _ => False) (guardRed P R aDef rDef outDef) := by
  dsimp only [guardRed]
  split_ifs
  · exact hR
  · exact ⟨trivial, trivial, trivial⟩

private theorem loopQueriesIn_dynPureAuxInit {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι₂ : Type} {T₂ : OracleSpec ι₂}
    {I₂ : Iface (atomicSig ℓ Pt) T₂} {U : I₂.Tag → Prop}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O₂ I₂ [.unit] t)
    (hc : LoopQueriesIn U c) :
    LoopQueriesIn U (dynPureAuxInit c) := by
  have hDef : LoopQueriesIn U
      (Comp.bind (.ret (.snd .v0))
        (c.renameM (fun _ v => match v with | .zero => .zero)) :
        Comp O₂ I₂ [dynInTy (ℓ := ℓ) (Pt := Pt) .unit] t) :=
    And.intro trivial ((loopQueriesIn_renameM_iff _ c).2 hc)
  cases c with
  | bind c₁ tail =>
    cases c₁ with
    | ret e₁ =>
      have hTail : LoopQueriesIn U tail := hc.2
      have hBind : LoopQueriesIn U
          (Comp.bind (.ret (.snd .v0))
            ((Comp.bind (.ret e₁) tail).renameM (fun _ v => match v with | .zero => .zero)) :
            Comp O₂ I₂ [dynInTy (ℓ := ℓ) (Pt := Pt) .unit] t) := hDef
      dsimp only [dynPureAuxInit]
      unfold dynPureAuxBind
      split
      · exact And.intro trivial (And.intro trivial ((loopQueriesIn_renameM_iff _ _).2 hTail))
      · exact hBind
    | _ => exact hDef
  | _ => exact hDef

private theorem redLoopQueriesIn_dynFig8SingleRed {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι₂ κ : Type} {T₂ : OracleSpec ι₂}
    {I₂ : Iface (atomicSig ℓ Pt) T₂} {G : OracleSpec κ}
    {C₂ : GameCodec (atomicSig ℓ Pt) G} {aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
    {U : I₂.Tag → Prop}
    (R₀ : CostedReduction O₂ I₂ G C₂ .unit aIn₂ aOut₂ out₂)
    (hR : RedLoopQueriesIn U R₀) :
    RedLoopQueriesIn U (dynFig8SingleRed R₀) :=
  ⟨loopQueriesIn_dynPureAuxInit R₀.init hR.1, hR.2.1, hR.2.2⟩

private theorem redLoopQueriesIn_false_dummyFig8SmRed {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    {ιT : Type} {T : OracleSpec ιT} (I : Iface (atomicSig ℓ Pt) T) :
    RedLoopQueriesIn (fun _ => False) (dummyFig8SmRed ℓ C Dh encPt encT lam I) :=
  ⟨trivial, trivial, trivial⟩

/-! ## §4. Source Proofs for `#40`, `#41`, `#48`, `#49` -/

private theorem redLoopQueriesIn_false_challSimProg
    {Key St St₂ Msg Coins RCoins Ct : Type}
    {init : Party → Key → Option St}
    {send : St → Msg → Coins → Option (St × Ct)}
    {receive : St → Ct → RCoins → Option (St × ℕ × ℕ × Msg)}
    {eqMsg : Msg → Msg → Bool} {eqCt : Ct → Ct → Bool}
    {blank : Msg → Msg} {injOK : Ct → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂}
    {stSort : CryptoGames.SM.SMSort}
    {sampKey : ProbComp (Option Key)} {sampCoins : ProbComp (Option Coins)}
    {sampRCoins : ProbComp (Option RCoins)}
    (K Δ qep : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (@challSimProg Key St St₂ Msg Coins RCoins Ct
        init send receive eqMsg eqCt blank injOK stOK φ stSort
        sampKey sampCoins sampRCoins K Δ qep) := by
  refine ⟨?_, ?_, trivial⟩
  · dsimp only [challSimProg, simInitC, LoopQueriesIn]
    exact ⟨trivial, trivial⟩
  · dsimp only [challSimProg, simHandleC, simTransmitC, simChallC, simSendC,
      simDeliverC, simInjectC, simCorrC, LoopQueriesIn]
    trivial

private theorem redLoopQueriesIn_false_privRedBProg
    {Key St St₂ Msg Coins RCoins Ct : Type}
    {init : Party → Key → Option St}
    {send : St → Msg → Coins → Option (St × Ct)}
    {receive : St → Ct → RCoins → Option (St × ℕ × ℕ × Msg)}
    {eqMsg : Msg → Msg → Bool} {eqCt : Ct → Ct → Bool}
    {blank : Msg → Msg} {injOK : Ct → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂}
    {stSort : CryptoGames.SM.SMSort}
    {sampKey : ProbComp (Option Key)} {sampCoins : ProbComp (Option Coins)}
    {sampRCoins : ProbComp (Option RCoins)}
    (K Δ qep i : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (@privRedBProg Key St St₂ Msg Coins RCoins Ct
        init send receive eqMsg eqCt blank injOK stOK φ stSort
        sampKey sampCoins sampRCoins K Δ qep i) := by
  refine ⟨?_, ?_, trivial⟩
  · dsimp only [privRedBProg, simInitC, LoopQueriesIn]
    exact ⟨trivial, trivial⟩
  · dsimp only [privRedBProg, simHandleC, simTransmitC, simChallC, simSendC,
      simDeliverC, simInjectC, simCorrC, LoopQueriesIn]
    trivial

private theorem redLoopQueriesIn_false_compileSmAtomic
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (R) (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn (fun _ => False) (compileSmAtomic ℓ Pt C Dh encPt encT idOf lam R) :=
  redLoopQueriesIn_false_guardRed _ _ _ _ _
    (redLoopQueriesIn_false_compilePureAuxRed
      (smPureAuxBundle ℓ Pt C Dh encPt encT lam) _
      (fun s => by cases s <;> simp [smPureAuxBundle, smSampMacro, QueriesIn])
      (fun g => by cases g <;> simp [LoopQueriesIn])
      R hR)

section EngineModular

variable {KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀ : Type}
  {ckaIA : KC → Γ₀} {ckaIB : KC → Γ₀}
  {ckaS : Γ₀ → CCoins → Γ₀ × T₀ × I₀} {ckaR : Γ₀ → T₀ → Γ₀ × I₀}
  {pI : KR → RSt} {pU : RSt → I₀ → RSt × K₀}
  {fsIS : K₀ → SS} {fsIR : K₀ → RS}
  {fsS : SS → CryptoGames.SM.Construction.Header T₀ → M₀ → SS × E₀}
  {fsR : RS → CryptoGames.SM.Construction.Header T₀ → E₀ → Option (RS × ℕ × M₀)}
  {eqT : T₀ → T₀ → Bool} {eqI : I₀ → I₀ → Bool}
  {eqM : M₀ → M₀ → Bool} {eqE : E₀ → E₀ → Bool}
  {lam₀ : I₀} {dE : E₀}

local notation "SCKA" => ckaSig KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
local notation "OCKA" =>
  ckaOps ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE

private theorem loopQueriesIn_false_vSendC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT)
    (hSS : ∀ {Γ'} h ctx p t γ σ r,
      LoopQueriesIn (fun _ => False) (hk.startSend (Γ' := Γ') h ctx p t γ σ r))
    (hFS : ∀ {Γ'} h ctx p t v hdr m pair,
      LoopQueriesIn (fun _ => False) (hk.fsSend (Γ' := Γ') h ctx p t v hdr m pair))
    {Γ'} (h ctx p s m pair r) :
    LoopQueriesIn (fun _ => False) (vSendC hk (Γ' := Γ') h ctx p s m pair r) := by
  dsimp only [vSendC, vSendStep1C, LoopQueriesIn]
  exact ⟨trivial, ⟨⟨trivial, ⟨⟨hSS _ _ _ _ _ _ _, ⟨trivial, trivial⟩⟩, trivial⟩⟩,
    ⟨trivial, trivial, ⟨hFS _ _ _ _ _ _ _ _, ⟨trivial, trivial⟩⟩⟩⟩⟩

private theorem loopQueriesIn_false_vRecvC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT)
    (hSR : ∀ {Γ'} h ctx p t γ σ tn,
      LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn))
    (hFR : ∀ {Γ'} h ctx p t v hdr ct rec_,
      LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_))
    {Γ'} (h ctx p s c rec_) :
    LoopQueriesIn (fun _ => False) (vRecvC hk (Γ' := Γ') h ctx p s c rec_) := by
  dsimp only [vRecvC, vRecvStep1C, LoopQueriesIn]
  exact ⟨trivial, trivial,
    ⟨⟨trivial, ⟨⟨trivial, hSR _ _ _ _ _ _ _, trivial, trivial, trivial⟩, trivial⟩⟩,
      trivial, trivial, trivial,
      ⟨hFR _ _ _ _ _ _ _ _, trivial, trivial, trivial⟩⟩⟩

private theorem loopQueriesIn_false_commitEC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT)
    (hCm : ∀ {Γ'} h ctx p old new,
      LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new))
    (L : ℕ) {Γ'} (es s p old new pos) :
    LoopQueriesIn (fun _ => False) (commitEC hk L (Γ' := Γ') es s p old new pos) := by
  dsimp only [commitEC, LoopQueriesIn]
  exact ⟨trivial, hCm _ _ _ _ _, trivial, trivial⟩

private theorem loopQueriesIn_false_deliverEC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT)
    (hSR : ∀ {Γ'} h ctx p t γ σ tn,
      LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn))
    (hFR : ∀ {Γ'} h ctx p t v hdr ct rec_,
      LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_))
    (hCm : ∀ {Γ'} h ctx p old new,
      LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new))
    (L maxSkip : ℕ) (cfg : ConfigEC OCKA) {Γ'} (es arg) :
    LoopQueriesIn (fun _ => False) (deliverEC hk L maxSkip cfg (Γ' := Γ') es arg) := by
  dsimp only [deliverEC, LoopQueriesIn]
  exact ⟨trivial, trivial, trivial,
    ⟨loopQueriesIn_false_vRecvC hk hSR hFR _ _ _ _ _ _,
      trivial, trivial,
      ⟨loopQueriesIn_false_commitEC hk hCm L _ _ _ _ _ _, trivial, trivial⟩⟩⟩

private theorem loopQueriesIn_false_injectEC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT)
    (hSR : ∀ {Γ'} h ctx p t γ σ tn,
      LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn))
    (hFR : ∀ {Γ'} h ctx p t v hdr ct rec_,
      LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_))
    (hCm : ∀ {Γ'} h ctx p old new,
      LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new))
    (L Δ qep : ℕ) (cfg : ConfigEC OCKA) {Γ'} (es arg) :
    LoopQueriesIn (fun _ => False) (injectEC hk L Δ qep cfg (Γ' := Γ') es arg) := by
  dsimp only [injectEC, LoopQueriesIn]
  exact ⟨trivial, trivial,
    ⟨loopQueriesIn_false_vRecvC hk hSR hFR _ _ _ _ _ _,
      trivial, trivial, trivial,
      ⟨⟨loopQueriesIn_false_commitEC hk hCm L _ _ _ _ _ _, trivial, trivial⟩, trivial⟩⟩⟩

private theorem loopQueriesIn_false_implEC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT)
    (hSS : ∀ {Γ'} h ctx p t γ σ r,
      LoopQueriesIn (fun _ => False) (hk.startSend (Γ' := Γ') h ctx p t γ σ r))
    (hSR : ∀ {Γ'} h ctx p t γ σ tn,
      LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn))
    (hFS : ∀ {Γ'} h ctx p t v hdr m pair,
      LoopQueriesIn (fun _ => False) (hk.fsSend (Γ' := Γ') h ctx p t v hdr m pair))
    (hFR : ∀ {Γ'} h ctx p t v hdr ct rec_,
      LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_))
    (hCm : ∀ {Γ'} h ctx p old new,
      LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new))
    (hRv : ∀ {Γ'} h ctx p st,
      LoopQueriesIn (fun _ => False) (hk.reveal (Γ' := Γ') h ctx p st))
    (L Δ qep maxSkip : ℕ) (cfg : ConfigEC OCKA) (π : Policy) {Γ'} (es q) :
    LoopQueriesIn (fun _ => False)
      (implEC hk L Δ qep maxSkip cfg π (Γ' := Γ') es q) := by
  have hTr : ∀ {Γ''} es' arg', LoopQueriesIn (fun _ => False)
      (transmitEC hk L Δ qep π (Γ' := Γ'') es' arg') := fun _ _ => by
    dsimp only [transmitEC, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial, trivial,
      ⟨loopQueriesIn_false_vSendC hk hSS hFS _ _ _ _ _ _ _, trivial, trivial⟩⟩
  have hCh : ∀ {Γ''} es' arg', LoopQueriesIn (fun _ => False)
      (challEC hk L Δ qep cfg π (Γ' := Γ'') es' arg') := fun _ _ => by
    dsimp only [challEC, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial, trivial, trivial,
      ⟨loopQueriesIn_false_vSendC hk hSS hFS _ _ _ _ _ _ _, trivial, trivial⟩⟩
  have hCr : ∀ {Γ''} es' p', LoopQueriesIn (fun _ => False)
      (corrEC hk L π (Γ' := Γ'') es' p') := fun _ _ => by
    dsimp only [corrEC, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial, ⟨hRv _ _ _ _, trivial, trivial⟩⟩
  dsimp only [implEC, LoopQueriesIn]
  exact ⟨trivial, ⟨⟨⟨⟨hTr _ _, trivial⟩, ⟨hCh _ _, trivial⟩⟩,
    ⟨loopQueriesIn_false_deliverEC hk hSR hFR hCm L maxSkip cfg _ _, trivial⟩⟩,
    ⟨loopQueriesIn_false_injectEC hk hSR hFR hCm L Δ qep cfg _ _, trivial⟩⟩,
    ⟨hCr _ _, trivial⟩⟩

private theorem loopQueriesIn_false_hooksFSC
    {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
    {sampI : ProbComp I₀} {sampK : ProbComp K₀}
    (L B Δcka : ℕ) (mo : Mode) (j : ℕ) :
    let hk := @hooksFSC KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
      ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE
      sampKR sampKC sampCCoins sampI sampK L B Δcka mo j
    (∀ {Γ'} h ctx p t γ σ r, LoopQueriesIn (fun _ => False) (hk.startSend (Γ' := Γ') h ctx p t γ σ r)) ∧
    (∀ {Γ'} h ctx p t γ σ tn, LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn)) ∧
    (∀ {Γ'} h ctx p t v hdr m pair, LoopQueriesIn (fun _ => False) (hk.fsSend (Γ' := Γ') h ctx p t v hdr m pair)) ∧
    (∀ {Γ'} h ctx p t v hdr ct rec_, LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_)) ∧
    (∀ {Γ'} h ctx p old new, LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new)) ∧
    (∀ {Γ'} h ctx p st, LoopQueriesIn (fun _ => False) (hk.reveal (Γ' := Γ') h ctx p st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _
    simp only [hooksFSC, fsStartSendC, rootFSC, lookupFC, LoopQueriesIn, and_self]
  · intro _ _ _ _ _ _ _ _
    simp only [hooksFSC, fsStartRecvC, lookupFC, LoopQueriesIn, and_self]
  · intro _ _ _ _ _ _ _ _ _
    simp only [hooksFSC, fsFsSendC, LoopQueriesIn, and_self]
  · intro _ _ _ _ _ _ _ _ _
    simp only [hooksFSC, fsFsRecvC, LoopQueriesIn, and_self]
  · intro _ _ _ _ _ _
    simp only [hooksFSC, fsCommitC, LoopQueriesIn]
  · intro _ _ _ _ _
    simp only [hooksFSC, fsRevealC, rangeListC, LoopQueriesIn, QueriesIn, and_self]

private theorem redLoopQueriesIn_false_redFSPrivUniProg
    {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
    {sampI : ProbComp I₀} {sampK : ProbComp K₀}
    (L B Δcka qep maxSkip t : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (@redFSPrivUniProg KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
        ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE
        sampKR sampKC sampCCoins sampI sampK L B Δcka qep maxSkip t) := by
  obtain ⟨hSS, hSR, hFS, hFR, hCm, hRv⟩ :=
    loopQueriesIn_false_hooksFSC (ckaIA := ckaIA) (ckaIB := ckaIB) (ckaS := ckaS) (ckaR := ckaR)
      (pI := pI) (pU := pU) (fsIS := fsIS) (fsIR := fsIR) (fsS := fsS) (fsR := fsR)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam₀ := lam₀) (dE := dE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI)
      (sampK := sampK) L B Δcka ⟨false, none, t⟩ 0
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [redFSPrivUniProg, initFSEStateC, rootFSC, lookupFC, LoopQueriesIn]
    trivial
  · dsimp only [redFSPrivUniProg, implUniEC]
    exact loopQueriesIn_false_implEC _ hSS hSR hFS hFR hCm hRv L (2 + Δcka) qep maxSkip _ _ _ _
  · dsimp only [redFSPrivUniProg, LoopQueriesIn]
    trivial

private theorem redLoopQueriesIn_false_redFSPrivUniCoinProg
    {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
    {sampI : ProbComp I₀} {sampK : ProbComp K₀}
    (L B Δcka qep maxSkip t : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (@redFSPrivUniCoinProg KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
        ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE
        sampKR sampKC sampCCoins sampI sampK L B Δcka qep maxSkip t) := by
  obtain ⟨hSS, hSR, hFS, hFR, hCm, hRv⟩ :=
    loopQueriesIn_false_hooksFSC (ckaIA := ckaIA) (ckaIB := ckaIB) (ckaS := ckaS) (ckaR := ckaR)
      (pI := pI) (pU := pU) (fsIS := fsIS) (fsIR := fsIR) (fsS := fsS) (fsR := fsR)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam₀ := lam₀) (dE := dE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI)
      (sampK := sampK) L B Δcka ⟨false, none, t⟩ 0
  refine ⟨?_, ?_, trivial⟩
  · dsimp only [redFSPrivUniCoinProg, initFSEStateC, rootFSC, lookupFC, LoopQueriesIn]
    trivial
  · dsimp only [redFSPrivUniCoinProg, implUniEC]
    exact loopQueriesIn_false_implEC _ hSS hSR hFS hFR hCm hRv L (2 + Δcka) qep maxSkip _ _ _ _

private theorem redLoopQueriesIn_false_redFSAuthMultiBucketProg
    {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
    {sampI : ProbComp I₀} {sampK : ProbComp K₀}
    (L B Δcka qep maxSkip : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    RedLoopQueriesIn (fun _ => False)
      (@redFSAuthMultiBucketProg KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
        ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE
        sampKR sampKC sampCCoins sampI sampK L B Δcka qep maxSkip gMain la tL par) := by
  let hk := @hooksFSMultiBucketAuthC KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
    ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE
    sampKR sampKC sampCCoins sampI sampK L B Δcka qep gMain tL par la
  have hSS : ∀ {Γ'} h ctx p t γ σ r,
      LoopQueriesIn (fun _ => False) (hk.startSend (Γ' := Γ') h ctx p t γ σ r) := fun _ _ _ _ _ _ _ => by
    simp only [hk, hooksFSMultiBucketAuthC, fsMultiBucketAuthStartSendC,
      rootFSMultiBucketAuthC, lookupMultiBucketFC, LoopQueriesIn, and_self]
  have hSR : ∀ {Γ'} h ctx p t γ σ tn,
      LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn) := fun _ _ _ _ _ _ _ => by
    simp only [hk, hooksFSMultiBucketAuthC, fsMultiBucketAuthStartRecvC,
      lookupMultiBucketFC, LoopQueriesIn, and_self]
  have hFS : ∀ {Γ'} h ctx p t v hdr m pair,
      LoopQueriesIn (fun _ => False) (hk.fsSend (Γ' := Γ') h ctx p t v hdr m pair) :=
    fun _ _ _ _ _ _ _ _ => by
      simp only [hk, hooksFSMultiBucketAuthC, fsMultiBucketAuthFsSendC, LoopQueriesIn, and_self]
  have hFR : ∀ {Γ'} h ctx p t v hdr ct rec_,
      LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_) :=
    fun _ _ _ _ _ _ _ _ => by
      simp only [hk, hooksFSMultiBucketAuthC, fsMultiBucketAuthFsRecvC, LoopQueriesIn, and_self]
  have hCm : ∀ {Γ'} h ctx p old new,
      LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new) := fun _ _ _ _ _ => by
    simp only [hk, hooksFSMultiBucketAuthC, fsMultiBucketAuthCommitC, LoopQueriesIn]
  have hRv : ∀ {Γ'} h ctx p vp,
      LoopQueriesIn (fun _ => False)
        (@fsMultiBucketAuthRevealC KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
          ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE
          sampKR sampKC sampCCoins sampI sampK L gMain la tL Γ' h ctx p vp) := fun _ _ _ _ => by
    simp only [fsMultiBucketAuthRevealC, rangeListBucketC, LoopQueriesIn, QueriesIn, and_self]
  refine ⟨?_, ?_, ?_⟩
  · simp only [redFSAuthMultiBucketProg, initFSMultiBucketAuthEStateC,
      rootFSMultiBucketAuthC, lookupMultiBucketFC, LoopQueriesIn, and_self]
  · dsimp only [redFSAuthMultiBucketProg, LoopQueriesIn]
    exact ⟨trivial,
      ⟨⟨⟨⟨trivial, trivial, trivial,
            ⟨loopQueriesIn_false_vSendC hk hSS hFS _ _ _ _ _ _ _, trivial, trivial⟩⟩,
          trivial⟩,
        ⟨loopQueriesIn_false_deliverEC hk hSR hFR hCm L maxSkip _ _ _, trivial⟩⟩,
        ⟨loopQueriesIn_false_injectEC hk hSR hFR hCm L (2 + Δcka) qep _ _ _, trivial⟩⟩,
      ⟨trivial, ⟨hRv _ _ _ _, trivial, trivial⟩⟩⟩
  · simp only [redFSAuthMultiBucketProg, LoopQueriesIn, and_self]

end EngineModular

private theorem redLoopQueriesIn_false_compileFsAtomic
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ)
    (R) (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn (fun _ => False) (compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redLoopQueriesIn_false_guardRed _ _ _ _ _
    (redLoopQueriesIn_false_compilePureAuxRed
      (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) _
      (fun s => by cases s <;> simp [fsPureAuxBundle, fsSampMacro, QueriesIn])
      (fun g => by cases g <;> simp [LoopQueriesIn])
      R hR)

/-! ## §5. Multi-Session Router `routerQueryMacroExt` & `compileFsMulti{,DF}AtomicExt` (`#47`) -/

private theorem queriesIn_false_substNoQueryComp {S : Sig} {O : Ops S}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (hSamp : ∀ s {Δ} (e : Expr O Δ _), QueriesIn (fun _ => False) (mapSamp s e)) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (c : Comp O I₁ Γ t) (hc : c.queries (fun _ => 1) (fun _ => 0) = 0),
      QueriesIn (fun _ => False) (substNoQueryComp mapSamp envMap c hc)
  | _, _, _, _, .ret _, _ => trivial
  | _, _, _, envMap, .bind c k, _ =>
      ⟨queriesIn_false_substNoQueryComp mapSamp hSamp envMap c _,
        queriesIn_false_substNoQueryComp mapSamp hSamp _ k _⟩
  | _, _, _, envMap, .ite _ c d, _ =>
      ⟨queriesIn_false_substNoQueryComp mapSamp hSamp envMap c _,
        queriesIn_false_substNoQueryComp mapSamp hSamp envMap d _⟩
  | _, _, _, envMap, .caseOpt _ n s, _ =>
      ⟨queriesIn_false_substNoQueryComp mapSamp hSamp envMap n _,
        queriesIn_false_substNoQueryComp mapSamp hSamp _ s _⟩
  | _, _, _, _, .caseSum _ l r, _ =>
      ⟨queriesIn_false_substNoQueryComp mapSamp hSamp _ l _,
        queriesIn_false_substNoQueryComp mapSamp hSamp _ r _⟩
  | _, _, _, envMap, .sample s e, _ => hSamp s _
  | _, _, _, _, .query _ _, hc => by simp [Comp.queries] at hc
  | _, _, _, _, .iter 0 _ _, _ | _, _, _, _, .foldM 0 _ _ _, _ | _, _, _, _, .findM 0 _ _, _
  | _, _, _, _, .anyM 0 _ _, _ | _, _, _, _, .mapM 0 _ _, _
  | _, _, _, _, .consumeFirstM 0 _ _ _, _ => trivial
  | _, _, _, _, .iter (_ + 1) _ b, _ | _, _, _, _, .foldM (_ + 1) _ _ b, _
  | _, _, _, _, .findM (_ + 1) _ b, _ | _, _, _, _, .anyM (_ + 1) _ b, _
  | _, _, _, _, .mapM (_ + 1) _ b, _ | _, _, _, _, .consumeFirstM (_ + 1) _ b _, _ =>
      queriesIn_false_substNoQueryComp mapSamp hSamp _ b _

private theorem queriesIn_false_substQueryComp_of_source {S : Sig} {O : Ops S}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂} {rStTy : Ty S}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (hSamp : ∀ s {Δ} (e : Expr O Δ _), QueriesIn (fun _ => False) (mapSamp s e)) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (rExpr : Expr O Δ rStTy) (c : Comp O I₁ Γ t),
      QueriesIn (fun _ => False) c →
      QueriesIn (fun _ => False) (substQueryComp mapSamp qImpl envMap rExpr c)
  | _, _, _, _, _, .ret _, _ => trivial
  | _, _, _, envMap, rExpr, .bind c k, h =>
      ⟨queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp envMap rExpr c h.1,
        queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp _ _ k h.2⟩
  | _, _, _, envMap, rExpr, .ite _ c d, h =>
      ⟨queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp envMap rExpr c h.1,
        queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp envMap rExpr d h.2⟩
  | _, _, _, envMap, rExpr, .caseOpt _ n s, h =>
      ⟨queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp envMap rExpr n h.1,
        queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp _ _ s h.2⟩
  | _, _, _, _, _, .caseSum _ l r, h =>
      ⟨queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp _ _ l h.1,
        queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp _ _ r h.2⟩
  | _, _, _, _, _, .sample s _, _ => ⟨hSamp s _, trivial⟩
  | _, _, _, _, _, .query _ _, h => nomatch h
  | _, _, _, _, _, .iter _ _ b, h | _, _, _, _, _, .foldM _ _ _ b, h =>
      queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp _ _ b h
  | _, _, _, _, _, .findM 0 _ _, _ | _, _, _, _, _, .anyM 0 _ _, _
  | _, _, _, _, _, .mapM 0 _ _, _ | _, _, _, _, _, .consumeFirstM 0 _ _ _, _ => trivial
  | _, _, _, envMap, _, .findM (_ + 1) _ p, h => by
      dsimp only [substQueryComp]
      split_ifs with hc0
      · exact ⟨queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0, trivial⟩
      · exact ⟨⟨queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp _ _ p h, trivial⟩,
          trivial⟩
  | _, _, _, envMap, _, .anyM (_ + 1) _ p, h => by
      dsimp only [substQueryComp]
      split_ifs with hc0
      · exact ⟨queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0, trivial⟩
      · exact ⟨trivial, queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp _ _ p h⟩
  | _, _, _, envMap, _, .mapM (_ + 1) _ f, h => by
      dsimp only [substQueryComp]
      split_ifs with hc0
      · exact ⟨queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0, trivial⟩
      · exact ⟨⟨queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp _ _ f h, trivial⟩,
          trivial, trivial⟩
  | _, _, _, envMap, _, .consumeFirstM (_ + 1) _ p _, h => by
      dsimp only [substQueryComp]
      split_ifs with hc0
      · exact ⟨queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0, trivial⟩
      · exact ⟨⟨trivial, queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp _ _ p h,
          trivial, trivial⟩, trivial, trivial⟩

private theorem queriesIn_false_substQueryComp_of_qImpl {S : Sig} {O : Ops S}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂} {rStTy : Ty S}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (hSamp : ∀ s {Δ} (e : Expr O Δ _), QueriesIn (fun _ => False) (mapSamp s e))
    (hQ : ∀ g, QueriesIn (fun _ => False) (qImpl g)) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (rExpr : Expr O Δ rStTy) (c : Comp O I₁ Γ t),
      QueriesIn (fun _ => False) (substQueryComp mapSamp qImpl envMap rExpr c)
  | _, _, _, _, _, .ret _ => trivial
  | _, _, _, envMap, rExpr, .bind c k =>
      ⟨queriesIn_false_substQueryComp_of_qImpl mapSamp qImpl hSamp hQ envMap rExpr c,
        queriesIn_false_substQueryComp_of_qImpl mapSamp qImpl hSamp hQ _ _ k⟩
  | _, _, _, envMap, rExpr, .ite _ c d =>
      ⟨queriesIn_false_substQueryComp_of_qImpl mapSamp qImpl hSamp hQ envMap rExpr c,
        queriesIn_false_substQueryComp_of_qImpl mapSamp qImpl hSamp hQ envMap rExpr d⟩
  | _, _, _, envMap, rExpr, .caseOpt _ n s =>
      ⟨queriesIn_false_substQueryComp_of_qImpl mapSamp qImpl hSamp hQ envMap rExpr n,
        queriesIn_false_substQueryComp_of_qImpl mapSamp qImpl hSamp hQ _ _ s⟩
  | _, _, _, _, _, .caseSum _ l r =>
      ⟨queriesIn_false_substQueryComp_of_qImpl mapSamp qImpl hSamp hQ _ _ l,
        queriesIn_false_substQueryComp_of_qImpl mapSamp qImpl hSamp hQ _ _ r⟩
  | _, _, _, _, _, .sample s _ => ⟨hSamp s _, trivial⟩
  | _, _, _, _, _, .query g _ =>
      ⟨trivial, trivial, trivial, (queriesIn_renameM_iff _ (qImpl g)).2 (hQ g)⟩
  | _, _, _, _, _, .iter _ _ b | _, _, _, _, _, .foldM _ _ _ b =>
      queriesIn_false_substQueryComp_of_qImpl mapSamp qImpl hSamp hQ _ _ b
  | _, _, _, _, _, .findM 0 _ _ | _, _, _, _, _, .anyM 0 _ _
  | _, _, _, _, _, .mapM 0 _ _ | _, _, _, _, _, .consumeFirstM 0 _ _ _ => trivial
  | _, _, _, envMap, _, .findM (_ + 1) _ p => by
      dsimp only [substQueryComp]
      split_ifs with hc0
      · exact ⟨queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0, trivial⟩
      · exact ⟨⟨queriesIn_false_substQueryComp_of_qImpl mapSamp qImpl hSamp hQ _ _ p, trivial⟩,
          trivial⟩
  | _, _, _, envMap, _, .anyM (_ + 1) _ p => by
      dsimp only [substQueryComp]
      split_ifs with hc0
      · exact ⟨queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0, trivial⟩
      · exact ⟨trivial, queriesIn_false_substQueryComp_of_qImpl mapSamp qImpl hSamp hQ _ _ p⟩
  | _, _, _, envMap, _, .mapM (_ + 1) _ f => by
      dsimp only [substQueryComp]
      split_ifs with hc0
      · exact ⟨queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0, trivial⟩
      · exact ⟨⟨queriesIn_false_substQueryComp_of_qImpl mapSamp qImpl hSamp hQ _ _ f, trivial⟩,
          trivial, trivial⟩
  | _, _, _, envMap, _, .consumeFirstM (_ + 1) _ p _ => by
      dsimp only [substQueryComp]
      split_ifs with hc0
      · exact ⟨queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0, trivial⟩
      · exact ⟨⟨trivial, queriesIn_false_substQueryComp_of_qImpl mapSamp qImpl hSamp hQ _ _ p,
          trivial, trivial⟩, trivial, trivial⟩

private theorem loopQueriesIn_false_substQueryComp {S : Sig} {O : Ops S}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂} {rStTy : Ty S}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (hSamp : ∀ s {Δ} (e : Expr O Δ _), QueriesIn (fun _ => False) (mapSamp s e))
    (hQ : ∀ g, LoopQueriesIn (fun _ => False) (qImpl g)) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (rExpr : Expr O Δ rStTy) (c : Comp O I₁ Γ t),
      LoopQueriesIn (fun _ => False) c →
      LoopQueriesIn (fun _ => False) (substQueryComp mapSamp qImpl envMap rExpr c)
  | _, _, _, _, _, .ret _, _ => trivial
  | _, _, _, envMap, rExpr, .bind c k, h =>
      ⟨loopQueriesIn_false_substQueryComp mapSamp qImpl hSamp hQ envMap rExpr c h.1,
        loopQueriesIn_false_substQueryComp mapSamp qImpl hSamp hQ _ _ k h.2⟩
  | _, _, _, envMap, rExpr, .ite _ c d, h =>
      ⟨loopQueriesIn_false_substQueryComp mapSamp qImpl hSamp hQ envMap rExpr c h.1,
        loopQueriesIn_false_substQueryComp mapSamp qImpl hSamp hQ envMap rExpr d h.2⟩
  | _, _, _, envMap, rExpr, .caseOpt _ n s, h =>
      ⟨loopQueriesIn_false_substQueryComp mapSamp qImpl hSamp hQ envMap rExpr n h.1,
        loopQueriesIn_false_substQueryComp mapSamp qImpl hSamp hQ _ _ s h.2⟩
  | _, _, _, _, _, .caseSum _ l r, h =>
      ⟨loopQueriesIn_false_substQueryComp mapSamp qImpl hSamp hQ _ _ l h.1,
        loopQueriesIn_false_substQueryComp mapSamp qImpl hSamp hQ _ _ r h.2⟩
  | _, _, _, _, _, .sample s _, _ => ⟨LoopQueriesIn.of_queriesIn (hSamp s _), trivial⟩
  | _, _, _, _, _, .query g _, _ =>
      ⟨trivial, trivial, trivial, (loopQueriesIn_renameM_iff _ (qImpl g)).2 (hQ g)⟩
  | _, _, _, _, _, .iter _ _ b, h | _, _, _, _, _, .foldM _ _ _ b, h =>
      queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp _ _ b h
  | _, _, _, _, _, .findM 0 _ _, _ | _, _, _, _, _, .anyM 0 _ _, _
  | _, _, _, _, _, .mapM 0 _ _, _ | _, _, _, _, _, .consumeFirstM 0 _ _ _, _ => trivial
  | _, _, _, envMap, _, .findM (_ + 1) _ p, h => by
      dsimp only [substQueryComp]
      split_ifs with hc0
      · exact ⟨LoopQueriesIn.of_queriesIn
          (queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0), trivial⟩
      · exact ⟨⟨queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp _ _ p h, trivial⟩,
          trivial⟩
  | _, _, _, envMap, _, .anyM (_ + 1) _ p, h => by
      dsimp only [substQueryComp]
      split_ifs with hc0
      · exact ⟨LoopQueriesIn.of_queriesIn
          (queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0), trivial⟩
      · exact ⟨trivial, queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp _ _ p h⟩
  | _, _, _, envMap, _, .mapM (_ + 1) _ f, h => by
      dsimp only [substQueryComp]
      split_ifs with hc0
      · exact ⟨LoopQueriesIn.of_queriesIn
          (queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0), trivial⟩
      · exact ⟨⟨queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp _ _ f h, trivial⟩,
          trivial, trivial⟩
  | _, _, _, envMap, _, .consumeFirstM (_ + 1) _ p _, h => by
      dsimp only [substQueryComp]
      split_ifs with hc0
      · exact ⟨LoopQueriesIn.of_queriesIn
          (queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0), trivial⟩
      · exact ⟨⟨trivial, queriesIn_false_substQueryComp_of_source mapSamp qImpl hSamp _ _ p h,
          trivial, trivial⟩, trivial, trivial⟩

private theorem queriesIn_false_liftBaseSampExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : UniformSamplerTag ReductionDsl.AtomicBaseUnif)
    (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ
      ((atomicBaseSamplers ℓ Pt).sDom s)) :
    QueriesIn (fun _ => False) (liftBaseSampExt ℓ Pt C Dh encPt encT lam s e) := by
  rcases s with _ | _ | (_ | _ | _) <;> exact trivial

private theorem queriesIn_false_liftFsCoinCompExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t),
      QueriesIn (fun _ => False) (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam c)
  | _, _, .ret _ => trivial
  | _, _, .sample s _ => queriesIn_false_liftBaseSampExt C Dh encPt encT lam s _
  | _, _, .query g _ => nomatch g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_false_liftFsCoinCompExt C Dh encPt encT lam c,
        queriesIn_false_liftFsCoinCompExt C Dh encPt encT lam k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      queriesIn_false_liftFsCoinCompExt C Dh encPt encT lam b

private theorem queriesIn_false_liftNoQuerySlotCompExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      QueriesIn (fun _ => False) (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none c)
  | _, _, .ret _ => trivial
  | _, _, .sample s _ => queriesIn_false_liftBaseSampExt C Dh encPt encT lam s _
  | _, _, .query g _ => by cases g <;> exact trivial
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_false_liftNoQuerySlotCompExt C Dh encPt encT lam c,
        queriesIn_false_liftNoQuerySlotCompExt C Dh encPt encT lam k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      queriesIn_false_liftNoQuerySlotCompExt C Dh encPt encT lam b

private theorem queriesIn_false_slotOtccaImplExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (nf : Bool) (qSim : ℕ)
    (g : OTCCATag) :
    QueriesIn (fun _ => False) (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim g) := by
  cases g <;>
    exact ⟨trivial,
      ⟨(queriesIn_renameM_iff _ _).2 (queriesIn_false_liftNoQuerySlotCompExt C Dh encPt encT lam _),
        trivial⟩⟩

private theorem queriesIn_false_liftSlotHybStepExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) {qTy rTy} (nf : Bool) (qSim : ℕ)
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [qTy, _] (.prod rTy _)) :
    QueriesIn (fun _ => False) (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam nf qSim c) := by
  have hSub := queriesIn_false_substQueryComp_of_qImpl
    (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
    (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim)
    (fun s {_} e => queriesIn_false_liftBaseSampExt C Dh encPt encT lam s e)
    (queriesIn_false_slotOtccaImplExt C Dh encPt encT lam nf qSim)
    envSwapFst2 (.snd (.var (.succ .zero)))
    (Computational.Proofs.WordRAM.Session.DynIdsFsSim.liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c)
  simp only [liftSlotHybStepExt, QueriesIn, hSub, and_self]

private theorem loopQueriesIn_false_routerQueryMacroExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (stage la : Bool) (j qR : ℕ) (g : FSHdrTag) :
    LoopQueriesIn (fun _ => False)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) := by
  have hInitR : QueriesIn (fun _ => False) (initRealSessCompExt ℓ Pt C Dh encPt encT lam) := by
    simp only [initRealSessCompExt, QueriesIn, and_self]
  have hInitS : QueriesIn (fun _ => False) (initSlotSessCompExt ℓ Pt C Dh encPt encT lam) := by
    simp only [initSlotSessCompExt, QueriesIn, and_self]
  have hEnsure {sTy} (mk : Comp _ _ [] sTy) (hm : QueriesIn (fun _ => False) mk) :
      QueriesIn (fun _ => False) (ensureSessInitExt ℓ Pt C Dh encPt encT lam mk) := by
    simp only [ensureSessInitExt, QueriesIn, queriesIn_renameM_iff, hm, and_self]
  have hLazy {sTy} {mk trS chS csS crS dlS ijS}
      (hmk : QueriesIn (fun _ => False) mk) (htr : QueriesIn (fun _ => False) trS)
      (hch : QueriesIn (fun _ => False) chS) (hcs : QueriesIn (fun _ => False) csS)
      (hcr : QueriesIn (fun _ => False) crS) (hdl : QueriesIn (fun _ => False) dlS)
      (hij : QueriesIn (fun _ => False) ijS) (fg : ReductionDsl.FSAEADTag) :
      LoopQueriesIn (fun _ => False)
        (runLazyPubSessExt (sTy := sTy) ℓ Pt C Dh encPt encT lam
          mk trS chS csS crS dlS ijS fg) := by
    apply LoopQueriesIn.of_queriesIn
    cases fg <;>
      simp only [runLazyPubSessExt, QueriesIn, queriesIn_renameM_iff,
        hEnsure mk hmk, htr, hch, hcs, hcr, hdl, hij, and_self]
  have hRealCr : QueriesIn (fun _ => False)
      (liftStaticC (realCrStep ℓ Pt C Dh encPt encT lam)) := by
    simp only [realCrStep, liftStaticC, QueriesIn]
  have hSlotCr : QueriesIn (fun _ => False)
      (liftStaticC (slotCrStep ℓ Pt C Dh encPt encT lam)) := by
    simp only [slotCrStep, liftStaticC, QueriesIn]
  have hSlotCs : QueriesIn (fun _ => False)
      (slotCsStepExt ℓ Pt C Dh encPt encT lam (2 * qR + 4) la) := by
    dsimp only [slotCsStepExt, realCsStepExt]
    simp only [QueriesIn, queriesIn_renameM_iff]
    exact ⟨trivial, queriesIn_false_liftFsCoinCompExt C Dh encPt encT lam _, trivial⟩
  have hRealAll (jP mS : ℕ) : LoopQueriesIn (fun _ => False)
      (runLazyPubSessExt ℓ Pt C Dh encPt encT lam
        (initRealSessCompExt ℓ Pt C Dh encPt encT lam)
        (realTrStepExt ℓ Pt C Dh encPt encT lam jP mS)
        (realChStepExt ℓ Pt C Dh encPt encT lam jP mS)
        (realCsStepExt ℓ Pt C Dh encPt encT lam (2 * qR + 4) la)
        (liftStaticC (realCrStep ℓ Pt C Dh encPt encT lam))
        (realDlStepExt ℓ Pt C Dh encPt encT lam (2 * qR + 4) jP mS la)
        (realIjStepExt ℓ Pt C Dh encPt encT lam (2 * qR + 4) jP mS la)
        (toFsTag g)) :=
    hLazy hInitR
      (queriesIn_false_liftFsCoinCompExt C Dh encPt encT lam _)
      (queriesIn_false_liftFsCoinCompExt C Dh encPt encT lam _)
      (queriesIn_false_liftFsCoinCompExt C Dh encPt encT lam _)
      hRealCr
      (queriesIn_false_liftFsCoinCompExt C Dh encPt encT lam _)
      (queriesIn_false_liftFsCoinCompExt C Dh encPt encT lam _)
      (toFsTag g)
  have hSlotAll (st : Bool) : LoopQueriesIn (fun _ => False)
      (runLazyPubSessExt ℓ Pt C Dh encPt encT lam
        (initSlotSessCompExt ℓ Pt C Dh encPt encT lam)
        (slotTrStepExt ℓ Pt C Dh encPt encT lam st (2 * qR + 4)
          (authHopCutoff maxForwardJumps qR la))
        (slotChStepExt ℓ Pt C Dh encPt encT lam st (2 * qR + 4)
          (authHopCutoff maxForwardJumps qR la))
        (slotCsStepExt ℓ Pt C Dh encPt encT lam (2 * qR + 4) la)
        (liftStaticC (slotCrStep ℓ Pt C Dh encPt encT lam))
        (slotDlStepExt ℓ Pt C Dh encPt encT lam st (2 * qR + 4)
          (authHopCutoff maxForwardJumps qR la) la)
        (slotIjStepExt ℓ Pt C Dh encPt encT lam st (2 * qR + 4)
          (authHopCutoff maxForwardJumps qR la) la)
        (toFsTag g)) :=
    hLazy hInitS
      (queriesIn_false_liftSlotHybStepExt C Dh encPt encT lam _ _ _)
      (queriesIn_false_liftSlotHybStepExt C Dh encPt encT lam _ _ _)
      hSlotCs
      hSlotCr
      (queriesIn_false_liftSlotHybStepExt C Dh encPt encT lam _ _ _)
      (queriesIn_false_liftSlotHybStepExt C Dh encPt encT lam _ _ _)
      (toFsTag g)
  unfold routerQueryMacroExt
  cases stage <;>
    simp only [Bool.false_eq_true, ↓reduceIte, LoopQueriesIn, loopQueriesIn_renameM_iff,
      hRealAll, hSlotAll, and_self]

private theorem redLoopQueriesIn_false_compilePureAuxRedLift
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    {ι₂ κ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface (atomicSig ℓ Pt) T₂} {G : OracleSpec κ}
    {C₁ : GameCodec (ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) G}
    {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (fSort : CKASort → Ty (atomicSig ℓ Pt))
    (A : PureAuxAdapters (S₁ := ckaSig (BitVec 256)
      (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
      (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      fSort (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      C₁ C₂ (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool)
    (σ₀) (cInit cHdl cFin)
    (hI : LoopQueriesIn (fun _ => False) cInit)
    (hH : LoopQueriesIn (fun _ => False) cHdl)
    (hF : LoopQueriesIn (fun _ => False) cFin) :
    RedLoopQueriesIn (fun _ => False)
      (compilePureAuxRedLift (I₂ := I₂) ℓ Pt C Dh encPt encT lam fSort A σ₀ cInit cHdl cFin) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [compilePureAuxRedLift, Comp.wkTop2, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((loopQueriesIn_liftStaticC_iff cInit).2 hI), trivial⟩
  · dsimp only [compilePureAuxRedLift, Comp.wkTop3, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((loopQueriesIn_liftStaticC_iff cHdl).2 hH), trivial⟩
  · dsimp only [compilePureAuxRedLift, Comp.wkTop3, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((loopQueriesIn_liftStaticC_iff cFin).2 hF), trivial⟩

theorem redLoopQueriesIn_false_compileFsMultiAtomicExt
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (stage la : Bool) (j qep qR B0 : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hR₀ : RedLoopQueriesIn (fun _ => False) R₀) :
    RedLoopQueriesIn (fun _ => False)
      (compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀) := by
  dsimp only [compileFsMultiAtomicExt]
  split_ifs
  · let M₀ := fsMultiPureAuxBundle
      ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
    have hSampM : ∀ s, QueriesIn (fun _ => False) (M₀.sampMacro s) := fun s => by
      cases s <;> simp [M₀, fsMultiPureAuxBundle, fsMultiSampMacro, QueriesIn]
    have hQueryM : ∀ g, LoopQueriesIn (fun _ => False) (M₀.queryMacro g) := fun g => by
      cases g <;> simp [M₀, fsMultiPureAuxBundle, LoopQueriesIn]
    obtain ⟨hI0, hH0, hF0⟩ := redLoopQueriesIn_false_compilePureAuxRedLift C Dh encPt encT lam
      M₀.fSort (ckaToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) R₀.σ
      (compilePureAuxComp M₀ R₀.init)
      (compilePureAuxComp M₀ R₀.handle)
      (compilePureAuxComp M₀ R₀.finish)
      (loopQueriesIn_false_compilePureAuxComp M₀ hSampM hQueryM R₀.init hR₀.1)
      (loopQueriesIn_false_compilePureAuxComp M₀ hSampM hQueryM R₀.handle hR₀.2.1)
      (loopQueriesIn_false_compilePureAuxComp M₀ hSampM hQueryM R₀.finish hR₀.2.2)
    have hSub {Γ Δ t} (envMap : ∀ ⦃u⦄, Var Γ u → Expr _ Δ u)
        (rE : Expr _ Δ (routerStTy ℓ Pt))
        (c : Comp _ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) Γ t)
        (hc : LoopQueriesIn (fun _ => False) c) :
        LoopQueriesIn (fun _ => False)
          (substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
            (I₂ := fsaeadHeaderIface ℓ Pt)
            (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
            (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
            envMap rE c) :=
      loopQueriesIn_false_substQueryComp
        (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        (I₂ := fsaeadHeaderIface ℓ Pt)
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
        (fun _ {_} _ => trivial)
        (loopQueriesIn_false_routerQueryMacroExt C Dh encPt encT lam stage la j qR)
        envMap rE c hc
    dsimp only [substQueryRed, RedLoopQueriesIn, LoopQueriesIn]
    exact ⟨⟨hSub envId1 _ _ hI0, trivial⟩,
      ⟨hSub envFst2 _ _ hH0, trivial⟩,
      ⟨hSub envFst2 _ _ hF0, trivial⟩⟩
  · exact ⟨trivial, trivial, trivial⟩

theorem redLoopQueriesIn_false_compileFsMultiDFAtomicExt
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (stage la : Bool) (j qep qR B0 : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hR₀ : RedLoopQueriesIn (fun _ => False) R₀) :
    RedLoopQueriesIn (fun _ => False)
      (compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀) := by
  dsimp only [compileFsMultiDFAtomicExt]
  split_ifs
  · let M₀ := fsMultiPureAuxBundle
      ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
    have hSampM : ∀ s, QueriesIn (fun _ => False) (M₀.sampMacro s) := fun s => by
      cases s <;> simp [M₀, fsMultiPureAuxBundle, fsMultiSampMacro, QueriesIn]
    have hQueryM : ∀ g, LoopQueriesIn (fun _ => False) (M₀.queryMacro g) := fun g => by
      cases g <;> simp [M₀, fsMultiPureAuxBundle, LoopQueriesIn]
    obtain ⟨hI0, hH0, hF0⟩ := redLoopQueriesIn_false_compilePureAuxRedLift C Dh encPt encT lam
      M₀.fSort (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) R₀.σ
      (compilePureAuxComp M₀ R₀.init)
      (compilePureAuxComp M₀ R₀.handle)
      (compilePureAuxComp M₀ R₀.finish)
      (loopQueriesIn_false_compilePureAuxComp M₀ hSampM hQueryM R₀.init hR₀.1)
      (loopQueriesIn_false_compilePureAuxComp M₀ hSampM hQueryM R₀.handle hR₀.2.1)
      (loopQueriesIn_false_compilePureAuxComp M₀ hSampM hQueryM R₀.finish hR₀.2.2)
    have hSub {Γ Δ t} (envMap : ∀ ⦃u⦄, Var Γ u → Expr _ Δ u)
        (rE : Expr _ Δ (routerStTy ℓ Pt))
        (c : Comp _ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) Γ t)
        (hc : LoopQueriesIn (fun _ => False) c) :
        LoopQueriesIn (fun _ => False)
          (substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
            (I₂ := fsaeadHeaderIface ℓ Pt)
            (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
            (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
            envMap rE c) :=
      loopQueriesIn_false_substQueryComp
        (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        (I₂ := fsaeadHeaderIface ℓ Pt)
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
        (fun _ {_} _ => trivial)
        (loopQueriesIn_false_routerQueryMacroExt C Dh encPt encT lam stage la j qR)
        envMap rE c hc
    dsimp only [substQueryRed, RedLoopQueriesIn, LoopQueriesIn]
    exact ⟨⟨hSub envId1 _ _ hI0, trivial⟩,
      ⟨hSub envFst2 _ _ hH0, trivial⟩,
      ⟨hSub envFst2 _ _ hF0, trivial⟩⟩
  · exact ⟨trivial, trivial, trivial⟩

/-! ## §6. Exported Source & `R_re` `RedLoopQueriesIn` Theorems (`#40`, `#41`, `#47`, `#48`, `#49`) -/

/-- Source `#40`: `dynFig8ChallSim` has zero `Comp.query` inside loop constructs. -/
theorem dynFig8ChallSim_loopQueriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) := by
  apply redLoopQueriesIn_dynFig8SingleRed
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redLoopQueriesIn_false_compileSmAtomic C Dh encPt encT _ lam _
      (redLoopQueriesIn_false_challSimProg _ _ _)
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds]
    exact redLoopQueriesIn_false_compileSmAtomic C Dh encPt encT _ lam _
      (redLoopQueriesIn_false_challSimProg _ _ _)

/-- Source `#41`: `dynFig8PrivRedB` has zero `Comp.query` inside loop constructs. -/
theorem dynFig8PrivRedB_loopQueriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q i : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) := by
  apply redLoopQueriesIn_dynFig8SingleRed
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redLoopQueriesIn_false_compileSmAtomic C Dh encPt encT _ lam _
      (redLoopQueriesIn_false_privRedBProg _ _ _ _)
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact redLoopQueriesIn_false_compileSmAtomic C Dh encPt encT _ lam _
        (redLoopQueriesIn_false_privRedBProg _ _ _ _)
    · exact redLoopQueriesIn_false_dummyFig8SmRed C Dh encPt encT lam _

/-- Source `#47`: `dynFig8RedFSAuth` has zero `Comp.query` inside loop constructs. -/
theorem dynFig8RedFSAuth_loopQueriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  have hExt : RedLoopQueriesIn (fun _ => False)
      (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
    dsimp only [dynFig8RedFSAuthExt, fig8RedFSAuthRawExt]
    split_ifs
    · exact redLoopQueriesIn_false_compileFsMultiAtomicExt C Dh encPt encT lam stage la _ _ _ _ _
        (redLoopQueriesIn_false_redFSAuthMultiBucketProg _ _ _ _ _ _ _ _ _)
    · exact redLoopQueriesIn_false_compileFsMultiAtomicExt C Dh encPt encT lam stage la _ _ _ _ _
        (redLoopQueriesIn_false_redFSAuthMultiBucketProg _ _ _ _ _ _ _ _ _)
    · exact ⟨(loopQueriesIn_liftStaticC_iff _).2 trivial,
        (loopQueriesIn_liftStaticC_iff _).2 trivial,
        (loopQueriesIn_liftStaticC_iff _).2 trivial⟩
  dsimp only [dynFig8RedFSAuth, elimDynRed, RedLoopQueriesIn, LoopQueriesIn]
  exact ⟨⟨trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((loopQueriesIn_elimDynComp_iff _ _).2 hExt.1), trivial⟩,
    ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((loopQueriesIn_elimDynComp_iff _ _).2 hExt.2.1), trivial⟩,
    ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((loopQueriesIn_elimDynComp_iff _ _).2 hExt.2.2)⟩⟩

/-- Source `#48`: `dynFig8RedFSPriv` has zero `Comp.query` inside loop constructs. -/
theorem dynFig8RedFSPriv_loopQueriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q i : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) := by
  apply redLoopQueriesIn_dynFig8SingleRed
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redLoopQueriesIn_false_compileFsAtomic C Dh encPt encT _ lam _ _
      (redLoopQueriesIn_false_redFSPrivUniProg _ _ _ _ _ _)
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact redLoopQueriesIn_false_compileFsAtomic C Dh encPt encT _ lam _ _
        (redLoopQueriesIn_false_redFSPrivUniProg _ _ _ _ _ _)
    · exact redLoopQueriesIn_false_dummyFig8SmRed C Dh encPt encT lam _

/-- Source `#49`: `dynFig8RedFSPrivCoin` has zero `Comp.query` inside loop constructs. -/
theorem dynFig8RedFSPrivCoin_loopQueriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q i : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) := by
  apply redLoopQueriesIn_dynFig8SingleRed
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redLoopQueriesIn_false_compileFsAtomic C Dh encPt encT _ lam _ _
      (redLoopQueriesIn_false_redFSPrivUniCoinProg _ _ _ _ _ _)
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact redLoopQueriesIn_false_compileFsAtomic C Dh encPt encT _ lam _ _
        (redLoopQueriesIn_false_redFSPrivUniCoinProg _ _ _ _ _ _)
    · exact redLoopQueriesIn_false_dummyFig8SmRed C Dh encPt encT lam _

/-- **`#40` (`dynFig8ChallSim`) `R_re` challenger-freeness inside loops.** -/
theorem dynFig8ChallSim_re_loopQueriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))) :
    RedLoopQueriesIn
      (I := reSampI
        (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f)
      (fun g => ¬ (g matches .inr (.inr _)))
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
        (fig8ToSessOps K decT
          (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)))) :=
  loopQueriesIn_reSampR_liftSessBaseRed_fig8Sm f _
    (dynFig8ChallSim_loopQueriesIn C K Dh encPt encT decT lam qep q)

/-- **`#41` (`dynFig8PrivRedB`) `R_re` challenger-freeness inside loops.** -/
theorem dynFig8PrivRedB_re_loopQueriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q i : ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))) :
    RedLoopQueriesIn
      (I := reSampI
        (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f)
      (fun g => ¬ (g matches .inr (.inr _)))
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
        (fig8ToSessOps K decT
          (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i)))) :=
  loopQueriesIn_reSampR_liftSessBaseRed_fig8Sm f _
    (dynFig8PrivRedB_loopQueriesIn C K Dh encPt encT decT lam qep q i)

/-- **`#47` (`dynFig8RedFSAuth`) `R_re` challenger-freeness inside loops.** -/
theorem dynFig8RedFSAuth_re_loopQueriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt))) :
    RedLoopQueriesIn
      (I := reSampI
        (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f)
      (fun g => ¬ (g matches .inr (.inr _)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt)
        (fig8ToSessOps K decT
          (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)))) :=
  loopQueriesIn_reSampR_liftSessBaseRed_fsHdr f _
    (dynFig8RedFSAuth_loopQueriesIn C Dh encPt encT lam qep q stage la j tL t)

/-- **`#48` (`dynFig8RedFSPriv`) `R_re` challenger-freeness inside loops.** -/
theorem dynFig8RedFSPriv_re_loopQueriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q i : ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt))) :
    RedLoopQueriesIn
      (I := reSampI
        (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f)
      (fun g => ¬ (g matches .inr (.inr _)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt)
        (fig8ToSessOps K decT
          (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i)))) :=
  loopQueriesIn_reSampR_liftSessBaseRed_fsHdr f _
    (dynFig8RedFSPriv_loopQueriesIn C K Dh encPt encT decT lam qep q i)

/-- **`#49` (`dynFig8RedFSPrivCoin`) `R_re` challenger-freeness inside loops.** -/
theorem dynFig8RedFSPrivCoin_re_loopQueriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q i : ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt))) :
    RedLoopQueriesIn
      (I := reSampI
        (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f)
      (fun g => ¬ (g matches .inr (.inr _)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt)
        (fig8ToSessOps K decT
          (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i)))) :=
  loopQueriesIn_reSampR_liftSessBaseRed_fsHdr f _
    (dynFig8RedFSPrivCoin_loopQueriesIn C K Dh encPt encT decT lam qep q i)

end Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops
