/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.CompositionHaltedRedsCost
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.LocalSessionStep
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.SpqrSimChain
import Computational.Proofs.E2E.Dsl.SpqrSimHist
import Computational.Proofs.E2E.Dsl.SpqrSimRecv
import Computational.Proofs.E2E.Dsl.SpqrSimSend
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.CompSites
import Computational.Proofs.ReductionDsl.CostAlg.IoWork
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.BlobAIQ
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Session.LiftCompileJ

/-!
# Guarded Dynamic `exactX` Bounds & State Invariants for 2-Stage Prefix Reduction (`HaltedPrefixDynXBounds`, L3)

Untrusted, proofs only (`Computational/Proofs/`). Establishes the semantic key/session/SPQR/wire
state invariant `PrefixDynStateInvSat`, its preservation across `Rp := haltedPurePrefixRed2Sat`,
and the tight dynamic `exactX` bounds `prefix_XF_le` (`cXF = 2000`) and
`prefix_XS1_XS2_guarded_le` (`B_orig = 22000`, `465 * (nIO + 1)`) under `Bundle32OkProp`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds

open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase (dynX_compUnInl
  dynX_inlR dynX_renameM dynX_wk1 exprCalls_true_all exprWork_renameM liftE_of_qFree
  sitesOK_true_all wireEval_renameM wireEval_wk1)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (liftC_renameM
  reSampC_renameM renComp_eq_renameM)

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMWordWindow)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ PreKeyBundleInput Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetByKindN
  e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelWireMin)
open _root_.ReductionDsl (AtomicPqxdhOp AtomicPureOp AtomicSort B Comp Env Expr Iface Ops PB Sig
  TwoStageCostedReduction Ty UniformSamplerTag Var atomicE2EOps atomicPureOps atomicSig bits drKeyT
  e2eSessionTargetIface hdrT prefixCtxT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castComp castExpr lift1Comp liftE2EExpr
  liftE2EOp liftE2EOp_cod liftE2EOp_dom liftPureOp liftSamp liftSessionComp)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (beRev beSpkPk e2eInitiatorEntryTy e2eKeyIndStateTy
  e2ePrincipalEntryTy e2eRespEntryTy e2eSpkBundleEntryTy eAny eCaseOpt eFind eLet hdrEkA hdrIkA
  hdrKemCt ieHdr iePeerIk iePeerOpk iePeerPq iePeerSpk ieTested isNoneE orE peCorr peIkPk reHdr reIk
  reOpk rePq reSpk stPrin stResp stSess stSpk)
open Computational.Proofs.E2E.Dsl.FreshnessSim (boolEqE boolXorE drvWonE finishPrefixClampedC gsB
  gsWin isHonestUncorruptedPeerSomeE isKeyIndInitStillFreshE isSpkRevealedE keyIndInitCorrClauseE
  keyIndPartnerE optPow8EqE testedInitSessionsFreshE)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (drvInsts drvSt e2eDrvStateTy miGs)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar
  wk1Comp)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl SampQTbl TEmbed
  guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl pqxdhRawPost)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_findML_mem
  gsupp_mapML_mem gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra blobEqExtra_pbytes_le)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (prefixLiftAnsPred
  prefixLiftQueryCode_XQ_pow8_all wordBaseTD_pow17_le_all)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (activeAnsPred compFullEMFInst
  compFullEMFInst_opTableOKSize dynX_eq_activeAnsPred exactX_eq_activeAnsPred
  gsuppFiniteAll_activeAnsPred prefixLiftAnsPred_active_finite sitesOK_iff_activeAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat haltedPurePrefixRed2Sat_queriesIn_active withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (PrefixLiftQueryCodecSpec)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (Bundle32OkProp
  haltedPurePrefixRed2Guarded)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem (PrefixCanonicalInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (e2eActiveTag hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn e2eSessionTargetIfaceR
  liftPureRed2 prefixLiftIface prefixSampCode prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl)

/-! ## §1. `Bundle32OkProp` & Semantic State Invariants (`PrefixDynStateInvSat`, `PrefixDynEpochInvSat`) -/

theorem bundle32OkProp_initiateOPK_iff {S : Setup} {ℓ : ℕ} (u : Fin S.N_id) (i : Fin S.N_send_opk)
    (b : PreKeyBundleInput) :
    Bundle32OkProp (ℓ := ℓ) (.inl (.inl (.initiateOPK u i b))) ↔
      b.ikB.length = 32 ∧ b.spkB.length = 32 ∧
        (∀ id pk, b.opkB? = some (id, pk) → pk.length = 32) := by
  simp only [Bundle32OkProp, Option.mem_def]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun id pk h => h3 (id, pk) h⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun ⟨id, pk⟩ h => h3 id pk h⟩

theorem bundle32OkProp_initiateNoOPK_iff {S : Setup} {ℓ : ℕ} (u : Fin S.N_id)
    (i : Fin S.N_send_no_opk) (b : PreKeyBundleInput) :
    Bundle32OkProp (ℓ := ℓ) (.inl (.inl (.initiateNoOPK u i b))) ↔
      b.ikB.length = 32 ∧ b.spkB.length = 32 ∧
        (∀ id pk, b.opkB? = some (id, pk) → pk.length = 32) := by
  simp only [Bundle32OkProp, Option.mem_def]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun id pk h => h3 (id, pk) h⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun ⟨id, pk⟩ h => h3 id pk h⟩

/-- Tuple-level `hdrT` byte-length bound (`ikAPk ≤ 32`, `ekAPk ≤ 32`, `kemCt ≤ 1568`). -/
@[expose] def HdrShort {ℓ : ℕ} {Pt : Type} (h : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  h.1.length ≤ 32 ∧ h.2.1.length ≤ 32 ∧ h.2.2.2.2.2.length ≤ 1568

/-- Tuple-level `drKeyT` byte-length bound (`rk ≤ 32`, `ck ≤ 32`, `pqrk ≤ 32`). -/
@[expose] def DrKeyShort {ℓ : ℕ} {Pt : Type} (dk : (drKeyT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  dk.1.length ≤ 32 ∧ dk.2.1.length ≤ 32 ∧ dk.2.2.length ≤ 32

/-- Initiator-entry short-key predicate for `stSess`. -/
@[expose] def InitEntryShort {S : Setup} {ℓ : ℕ} {Pt : Type}
    (ie : (liftTy (Pt := Pt) (e2eInitiatorEntryTy ℓ S)).denote) :
    Prop :=
  ie.2.2.1.length ≤ 32 ∧ ie.2.2.2.1.length ≤ 32 ∧
  (∀ pk ∈ ie.2.2.2.2.1, pk.length ≤ 32) ∧
  ie.2.2.2.2.2.2.2.2.2.1.length ≤ 32 ∧
  DrKeyShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  DrKeyShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  HdrShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Responder-entry short-key predicate for `stResp` (requiring only the runtime-checked
`hdr.ikA ≤ 32 ∧ hdr.ekA ≤ 32` header bounds, with zero assumption on adversarial `hdr.kemCt`). -/
@[expose] def RespEntryShort {S : Setup} {ℓ : ℕ} {Pt : Type}
    (re : (liftTy (Pt := Pt) (e2eRespEntryTy ℓ S)).denote) :
    Prop :=
  re.2.1.length ≤ 32 ∧ re.2.2.1.length ≤ 32 ∧
  (∀ pk ∈ re.2.2.2.1, pk.length ≤ 32) ∧
  re.2.2.2.2.1.length ≤ 1568 ∧
  (re.2.2.2.2.2.1.1.length ≤ 32 ∧ re.2.2.2.2.2.1.2.1.length ≤ 32) ∧
  DrKeyShort (ℓ := ℓ) (Pt := Pt) re.2.2.2.2.2.2.2.1 ∧
  DrKeyShort (ℓ := ℓ) (Pt := Pt) re.2.2.2.2.2.2.2.2.1

/-- Runtime short-key and mirror-table width invariant complementing `PrefixCanonicalInv` on
`s0 : (PrefixExecSigmaTy S ℓ Pt).denote` (strictly preserved across `haltedPurePrefixRed2Guarded`). -/
structure PrefixShortKeysInv {S : Setup} {ℓ : ℕ} {Pt : Type}
    (s0 : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop where
  mbPrins_short : ∀ e ∈ s0.1.1.1, e.2.length ≤ 32
  mbBundles_short : ∀ e ∈ s0.1.1.2.1, e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 1568
  mbOpks_short : ∀ e ∈ s0.1.1.2.2.1, e.2.length ≤ 32
  mbSends_short : ∀ e ∈ s0.1.1.2.2.2,
    e.2.1.1.length ≤ 32 ∧ e.2.1.2.2.1.length ≤ 32 ∧
    (∀ opk ∈ e.2.1.2.2.2.2.1, opk.2.length ≤ 32) ∧
    HdrShort (ℓ := ℓ) (Pt := Pt) e.2.2
  insts_hdr_short : ∀ d ∈ s0.1.2.2.2.1, HdrShort (ℓ := ℓ) (Pt := Pt) d.2.1
  stPrin_signPk : ∀ e ∈ s0.1.2.2.2.2.2.1.2.1, e.2.2.2.2.1.length ≤ 32
  stSpk_extra : ∀ e ∈ s0.1.2.2.2.2.2.1.2.2.1,
    e.2.2.2.1.length ≤ 64 ∧ e.2.2.2.2.1.length ≤ 3168 ∧
    e.2.2.2.2.2.1.length ≤ 1568 ∧ e.2.2.2.2.2.2.1.length ≤ 64
  stOpk_sk : ∀ e ∈ s0.1.2.2.2.2.2.1.2.2.2.1, e.2.1.length ≤ 32
  stSess_short : ∀ ie ∈ s0.1.2.2.2.2.2.1.2.2.2.2.1,
    InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie
  stResp_short : ∀ re ∈ s0.1.2.2.2.2.2.1.2.2.2.2.2.1,
    RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re
  stSeen_short : ∀ ke ∈ s0.1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1, ke.2.2.2.length ≤ 32
  stAdv_sk : ∀ ae ∈ s0.1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2, ae.1.length ≤ 32

/-- Combined Track-A + Track-B state invariant (`PrefixCanonicalInv ∧ PrefixShortKeysInv`)
for `PrefixTrackAObligations` (`R_all := PrefixTrackAInv S ℓ b qStart`). -/
@[expose] def PrefixTrackAInv (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) {Pt : Type}
    (s0 : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixCanonicalInv S ℓ b qStart s0 ∧ PrefixShortKeysInv s0

/-! ## §2. Tight `blobEqExtra` Site Table (`tightSiteD`) & Unconditional `exactX ≤ dynX` -/

/-- Exact pure-op weight bounding `(compFullEMFInst ℓ Pt w hWin).opX` tightly on `.bytesEq` and
`.pbytesEq` via `blobEqExtra` (`139 * (min / w + 1)`, `11.5×` tighter than `1600 * compSz`), on
`.parsePreKeyWire`, `.partneredInnerBytes`, and `.checkShortCiphertext` via their exact inline
weights (`40 * len + O(1)` / `37`), and via `1600 * (cost + compSz)` on all other `AtomicPureOp`s. -/
@[expose] def tightPureOpW (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :
    (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → ℕ
  | .bytesEq _ _, (x, y) => blobEqExtra w (BitCodec.encode x).length (BitCodec.encode y).length
  | .pbytesEq _ _, (x, y) => blobEqExtra w (BitCodec.encode x).length (BitCodec.encode y).length
  | .parsePreKeyWire, bs =>
      Computational.Proofs.WordRAM.Compile.InlineParsePreKey.parsePreKeyX bs.length
  | .partneredInnerBytes, (_, (_, (_, bs))) =>
      Computational.Proofs.WordRAM.Compile.InlinePartneredInner.partX bs.length
  | .checkShortCiphertext, _ => 37
  | o, x => 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o x

/-- Tight `SiteD` on `prefixLiftIface` using `tightPureOpW`. -/
@[expose] def tightSiteD (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] (w : ℕ)
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS) :
    SiteD (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) where
  f := tightPureOpW ℓ Pt w
  s := fun _ _ => 6
  q := fun g x => qcs.qc.XQ g x + 6

theorem compFullEMFInst_opX_le_tightPureOpW (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (w : ℕ) (hWin : RAMWordWindow w) (o : AtomicPureOp)
    (x : ((atomicPureOps ℓ Pt).dom o).denote) :
    (compFullEMFInst ℓ Pt w hWin).opX o x ≤ tightPureOpW ℓ Pt w o x := by
  cases o with
  | bytesEq m₁ m₂ =>
      rcases x with ⟨a, b⟩
      exact le_rfl
  | pbytesEq m₁ m₂ =>
      rcases x with ⟨a, b⟩
      exact le_rfl
  | parsePreKeyWire =>
      exact le_rfl
  | partneredInnerBytes =>
      rcases x with ⟨_, _, _, _⟩
      exact le_rfl
  | checkShortCiphertext =>
      exact le_rfl
  | _ =>
      exact compFullEMFInst_opTableOKSize ℓ Pt w hWin _ trivial x

theorem exactX_le_dynX_tight {ℓ : ℕ} (qep w n : ℕ)
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)) Γ t)
    (hU : QueriesIn e2eActiveTag cm) (ρ : Env Γ) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    exactX qcs.A (compFullEMFInst ℓ Pt w hWin)
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc) cm ρ ≤
    dynX qcs.A (tightSiteD ℓ Pt w MP (hwPos hWin) qcs) cm ρ := by
  intro qcs
  let E := compFullEMFInst ℓ Pt w hWin
  let EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)) :=
    concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
  let W := tightSiteD ℓ Pt w MP (hwPos hWin) qcs
  have hFin := prefixLiftAnsPred_active_finite (capM := 9 * ℓ + 2 ^ 23)
    (capS := sessionIOBound ℓ qep n) hLaw MP (hwPos hWin)
  rw [exactX_eq_activeAnsPred qcs.A E EC cm ρ hU,
    dynX_eq_activeAnsPred qcs.A W cm ρ hU]
  refine exactX_le_dynX (activeAnsPred e2eActiveTag qcs.A) E EC W
    (gsuppFiniteAll_activeAnsPred hFin) (fun _ _ => True)
    (fun e ρ' _ => ExprCalls.imp
      (fun o x _ => compFullEMFInst_opX_le_tightPureOpW ℓ Pt w hWin o x)
      e ρ' (exprCalls_true_all e ρ'))
    (fun s' _ e ρ' _ => by
      change (prefixSampCode ℓ Pt MP w (hwPos hWin)).XS s' (e.eval ρ') + 6 ≤ 6
      have h0 : (prefixSampCode ℓ Pt MP w (hwPos hWin)).XS s' (e.eval ρ') = 0 := by
        dsimp only [prefixSampCode,
          Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicSampCodeR]
        exact Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSampCodeR_XS
          (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicBaseRand ℓ Pt w (hwPos hWin))
          rfl s' (e.eval ρ')
      rw [h0])
    (fun _ _ _ _ _ => le_rfl)
    cm ρ ((sitesOK_iff_activeAnsPred qcs.A (fun _ _ => True) cm ρ hU).1 (sitesOK_true_all _ cm ρ))

/-! ## §3A. `liftPureRed2` Transport & Unified `ESpec` / `CSpec` Hoare-`dynX` Combinators -/

abbrev siteDInl := @AutoCompHaltedPrefixDynXCoreBase.siteDInl
abbrev siteDInlR := @AutoCompHaltedPrefixDynXCoreBase.siteDInlR

@[expose] def siteDPureE2E {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (W : SiteD (atomicPureOps ℓ Pt) I) :
    SiteD (atomicE2EOps ℓ P C K decT encT) I :=
  siteDInl (siteDInl W)

@[expose] def tightLiftSiteD0 {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS) :
    SiteD (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0))) :=
  siteDInlR
    (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0)))
    (e2eRest ℓ Pt (SessG ℓ))
    (siteDPureE2E (tightSiteD ℓ Pt w MP hw0 qcs))

theorem dynX_compUnInl2_inlR {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIfaceR ℓ Pt w hw0) Γ t)
    (ρ : Env Γ)
    {hA : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps IsInlOp
      (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) c))}
    {hB : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps IsInlOp
      (compUnInl (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) c)) hA)} :
    dynX qcs.A (tightSiteD ℓ Pt w MP hw0 qcs)
      (compUnInl (compUnInl (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) c)) hA) hB) ρ =
      dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP hw0 qcs)
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) c) ρ :=
  (dynX_compUnInl _ _ _ _ ρ).trans ((dynX_compUnInl _ _ _ _ ρ).trans (dynX_inlR _ _ _ _ _ ρ))

theorem dynX_liftPureRed2_handlePre {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS)
    (R₀ : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (ρ : Env [(liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀))).σ,
      (e2eTargetGameCodecSat S ℓ Pt w).Q]) :
    dynX qcs.A (tightSiteD ℓ Pt w MP hw0 qcs)
      (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀))).handlePre ρ =
      dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP hw0 qcs)
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R₀.handlePre)) ρ :=
  dynX_compUnInl2_inlR ℓ w MP hw0 qcs _ ρ

theorem dynX_liftPureRed2_handlePost {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS)
    (R₀ : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (ρ : Env [(liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀))).σ,
      (e2eTargetGameCodecSat S ℓ Pt w).Q]) :
    dynX qcs.A (tightSiteD ℓ Pt w MP hw0 qcs)
      (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀))).handlePost ρ =
      dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP hw0 qcs)
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R₀.handlePost)) ρ :=
  dynX_compUnInl2_inlR ℓ w MP hw0 qcs _ ρ

theorem dynX_liftPureRed2_finish {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS)
    (R₀ : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (ρ : Env [(liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀))).σ,
      .bool, .bool]) :
    dynX qcs.A (tightSiteD ℓ Pt w MP hw0 qcs)
      (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀))).finish ρ =
      dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP hw0 qcs)
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R₀.finish)) ρ :=
  dynX_compUnInl2_inlR ℓ w MP hw0 qcs _ ρ

/-! ### Generic `ESpec` and `CSpec` Hoare + `dynX` Combinators -/

theorem liftE_eq_ret_of_qFree {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (h : qFree tbl e = true) :
    liftE I E tbl stbl e = .ret e :=
  liftE_of_qFree I E tbl stbl e h

/-- Combined `(gsupp ⊆ Q) ∧ (dynX ≤ B)` Hoare bound on a compiled `Comp`. -/
@[expose] def WSpec {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (W : SiteD O I)
    {Γ : List (Ty S₀)} {t : Ty S₀}
    (cm : Comp O I Γ t) (ρ : Env Γ) (Q : t.denote → Prop) (B : ℕ) : Prop :=
  (∀ y ∈ gsupp I A (wireEval cm ρ), Q y) ∧ dynX A W cm ρ ≤ B

theorem WSpec.mono {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {Q Q' : t.denote → Prop} {B B' : ℕ}
    (h : WSpec A W cm ρ Q B) (hQ : ∀ y, Q y → Q' y) (hB : B ≤ B') :
    WSpec A W cm ρ Q' B' :=
  ⟨fun y hy => hQ y (h.1 y hy), h.2.trans hB⟩

theorem wspec_ret_pure {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (W : SiteD O I)
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ)
    {Q : t.denote → Prop} {B : ℕ}
    (hQ : Q (e.eval ρ)) (hW : exprWork W.f e ρ ≤ B) :
    WSpec A W (.ret e) ρ Q B :=
  ⟨fun _ hy => by cases mem_gsupp_pure hy; exact hQ, hW⟩

theorem wspec_bind {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S₀)} {a b : Ty S₀} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b}
    {ρ : Env Γ} {Qa : a.denote → Prop} {Q : b.denote → Prop} {Bc Bk : ℕ}
    (hc : WSpec A W c ρ Qa Bc)
    (hk : ∀ x, Qa x → WSpec A W k (.cons x ρ) Q Bk) :
    WSpec A W (.bind c k) ρ Q (Bc + Bk) := by
  refine ⟨fun y hy => ?_, ?_⟩
  · simp only [wireEval] at hy
    obtain ⟨x, hx, hy'⟩ := mem_gsupp_bind hy
    exact (hk x (hc.1 x hx)).1 y hy'
  · dsimp only [dynX]
    refine Nat.add_le_add hc.2 (csSup_le' ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact (hk x (hc.1 x hx)).2

theorem wspec_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {W : SiteD O I}
    {Γ Δ : List (Ty S₀)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S₀}
    (c : Comp O I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v)
    {Q : t.denote → Prop} {B : ℕ}
    (hc : WSpec A W c ρ₁ Q B) :
    WSpec A W (Comp.renameM ξ c) ρ₂ Q B := by
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [wireEval_renameM c hξ] at hy; exact hc.1 y hy
  · rw [dynX_renameM A W c hξ]; exact hc.2

/-- Hoare + `dynX` specification for `liftE I E tbl stbl e` at `ρ`. -/
@[expose] def ESpec {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl))
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ)
    (Q : t.denote → Prop) (B : ℕ) : Prop :=
  WSpec A W (liftE I E tbl stbl e) ρ Q B

/-- Hoare + `dynX` specification for `liftC I E tbl stbl c` at `ρ`. -/
@[expose] def CSpec {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl))
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ)
    (Q : t.denote → Prop) (B : ℕ) : Prop :=
  WSpec A W (liftC I E tbl stbl c) ρ Q B

section ESpecComb
variable {S₀ : Sig} {O : Ops S₀} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S₀ T} {E : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'}
  {A : AnsPred (withOpQ I E tbl stbl)} {W : SiteD O (withOpQ I E tbl stbl)}

theorem espec_qFree
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ)
    {Q : t.denote → Prop} {B : ℕ}
    (hqf : qFree tbl e = true) (hQ : Q (e.eval ρ)) (hW : exprWork W.f e ρ ≤ B) :
    ESpec I E tbl stbl A W e ρ Q B := by
  unfold ESpec
  rw [liftE_eq_ret_of_qFree I E tbl stbl e hqf]
  exact wspec_ret_pure A W e ρ hQ hW

theorem espec_guardQ_unary
    {Γ : List (Ty S₀)} {a t : Ty S₀} {e₀ : Expr O Γ a}
    (mk : ∀ {Δ}, Expr O Δ a → Expr O Δ t) (f : a.denote → t.denote)
    (hmk_qf : qFree tbl (mk (Δ := Γ) e₀) = qFree tbl e₀)
    (hmk_ev : ∀ {Δ} (u : Expr O Δ a) (σ : Env Δ), (mk u).eval σ = f (u.eval σ))
    (hmk_wk : ∀ {Δ} (u : Expr O Δ a) (σ : Env Δ), exprWork W.f (mk u) σ = exprWork W.f u σ)
    {ρ : Env Γ} {Qa : a.denote → Prop} {Q : t.denote → Prop} {B : ℕ}
    (ha : ESpec I E tbl stbl A W e₀ ρ Qa B)
    (hQ : ∀ x, Qa x → Q (f x)) :
    WSpec A W (guardQ tbl (mk e₀) (.bind (liftE I E tbl stbl e₀) (.ret (mk (.var .zero))))) ρ Q B := by
  dsimp only [guardQ]
  split_ifs with hqf
  · have hqfa : qFree tbl e₀ = true := hmk_qf.symm.trans hqf
    unfold ESpec at ha
    rw [liftE_eq_ret_of_qFree I E tbl stbl e₀ hqfa] at ha
    have hQa : Qa (e₀.eval ρ) := ha.1 _ (by simp [wireEval, gsupp])
    exact wspec_ret_pure A W (mk e₀) ρ (by rw [hmk_ev]; exact hQ _ hQa)
      ((hmk_wk e₀ ρ).le.trans ha.2)
  · refine WSpec.mono (wspec_bind (Bk := 0) ha fun x hx => ?_) (fun y hy => hy) (by omega)
    exact wspec_ret_pure A W (mk (.var .zero)) (.cons x ρ)
      (by rw [hmk_ev]; exact hQ x hx) (by rw [hmk_wk]; exact le_rfl)

theorem espec_not
    {Γ : List (Ty S₀)} {a : Expr O Γ .bool} {ρ : Env Γ}
    {Qa Q : Bool → Prop} {B : ℕ}
    (ha : ESpec I E tbl stbl A W a ρ Qa B) (hQ : ∀ x, Qa x → Q (!x)) :
    ESpec I E tbl stbl A W (.not a) ρ Q B :=
  espec_guardQ_unary (fun u => .not u) (!·) rfl (fun _ _ => rfl) (fun _ _ => rfl) ha hQ

theorem espec_fst
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} {a : Expr O Γ (.prod t₁ t₂)} {ρ : Env Γ}
    {Qa : (Ty.prod t₁ t₂).denote → Prop} {Q : t₁.denote → Prop} {B : ℕ}
    (ha : ESpec I E tbl stbl A W a ρ Qa B) (hQ : ∀ x, Qa x → Q x.1) :
    ESpec I E tbl stbl A W (.fst a) ρ Q B :=
  espec_guardQ_unary (fun u => .fst u) Prod.fst rfl (fun _ _ => rfl) (fun _ _ => rfl) ha hQ

theorem espec_snd
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} {a : Expr O Γ (.prod t₁ t₂)} {ρ : Env Γ}
    {Qa : (Ty.prod t₁ t₂).denote → Prop} {Q : t₂.denote → Prop} {B : ℕ}
    (ha : ESpec I E tbl stbl A W a ρ Qa B) (hQ : ∀ x, Qa x → Q x.2) :
    ESpec I E tbl stbl A W (.snd a) ρ Q B :=
  espec_guardQ_unary (fun u => .snd u) Prod.snd rfl (fun _ _ => rfl) (fun _ _ => rfl) ha hQ

theorem espec_guardQ_binary
    {Γ : List (Ty S₀)} {t₁ t₂ t : Ty S₀} {e₁ : Expr O Γ t₁} {e₂ : Expr O Γ t₂}
    (mk : ∀ {Δ}, Expr O Δ t₁ → Expr O Δ t₂ → Expr O Δ t) (f : t₁.denote → t₂.denote → t.denote)
    (hmk_qf : qFree tbl (mk (Δ := Γ) e₁ e₂) = (qFree tbl e₁ && qFree tbl e₂))
    (hmk_ev : ∀ {Δ} (u : Expr O Δ t₁) (v : Expr O Δ t₂) (σ : Env Δ),
      (mk u v).eval σ = f (u.eval σ) (v.eval σ))
    (hmk_wk : ∀ {Δ} (u : Expr O Δ t₁) (v : Expr O Δ t₂) (σ : Env Δ),
      exprWork W.f (mk u v) σ = exprWork W.f u σ + exprWork W.f v σ)
    {ρ : Env Γ} {Q₁ : t₁.denote → Prop} {Q₂ : t₂.denote → Prop} {Q : t.denote → Prop} {B₁ B₂ : ℕ}
    (h₁ : ESpec I E tbl stbl A W e₁ ρ Q₁ B₁)
    (h₂ : ESpec I E tbl stbl A W e₂ ρ Q₂ B₂)
    (hQ : ∀ x y, Q₁ x → Q₂ y → Q (f x y)) :
    WSpec A W (guardQ tbl (mk e₁ e₂)
      (.bind (liftE I E tbl stbl e₁)
        (.bind (liftE I E tbl stbl e₂).wk1
          (.ret (mk (.var (.succ .zero)) (.var .zero)))))) ρ Q (B₁ + B₂) := by
  dsimp only [guardQ]
  split_ifs with hqf
  · obtain ⟨hqf₁, hqf₂⟩ := Bool.and_eq_true_iff.1 (hmk_qf.symm.trans hqf)
    unfold ESpec at h₁ h₂
    rw [liftE_eq_ret_of_qFree I E tbl stbl e₁ hqf₁] at h₁
    rw [liftE_eq_ret_of_qFree I E tbl stbl e₂ hqf₂] at h₂
    have hQ₁ : Q₁ (e₁.eval ρ) := h₁.1 _ (by simp [wireEval, gsupp])
    have hQ₂ : Q₂ (e₂.eval ρ) := h₂.1 _ (by simp [wireEval, gsupp])
    exact wspec_ret_pure A W (mk e₁ e₂) ρ (by rw [hmk_ev]; exact hQ _ _ hQ₁ hQ₂)
      (by rw [hmk_wk]; exact Nat.add_le_add h₁.2 h₂.2)
  · refine wspec_bind h₁ fun x hx => ?_
    have h₂w : WSpec A W (liftE I E tbl stbl e₂).wk1 (.cons x ρ) Q₂ B₂ :=
      ⟨fun y hy => by rw [wireEval_wk1] at hy; exact h₂.1 y hy,
       by rw [dynX_wk1]; exact h₂.2⟩
    refine WSpec.mono (wspec_bind (Bk := 0) h₂w fun y hy => ?_) (fun z hz => hz) (by omega)
    exact wspec_ret_pure A W (mk (.var (.succ .zero)) (.var .zero)) (.cons y (.cons x ρ))
      (by rw [hmk_ev]; exact hQ x y hx hy) (by rw [hmk_wk]; exact le_rfl)

theorem espec_pair
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} {a : Expr O Γ t₁} {b : Expr O Γ t₂} {ρ : Env Γ}
    {Q₁ : t₁.denote → Prop} {Q₂ : t₂.denote → Prop} {Q : (Ty.prod t₁ t₂).denote → Prop} {B₁ B₂ : ℕ}
    (ha : ESpec I E tbl stbl A W a ρ Q₁ B₁) (hb : ESpec I E tbl stbl A W b ρ Q₂ B₂)
    (hQ : ∀ x y, Q₁ x → Q₂ y → Q (x, y)) :
    ESpec I E tbl stbl A W (.pair a b) ρ Q (B₁ + B₂) :=
  espec_guardQ_binary (fun u v => .pair u v) Prod.mk rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    ha hb hQ

theorem espec_and
    {Γ : List (Ty S₀)} {a b : Expr O Γ .bool} {ρ : Env Γ}
    {Q₁ Q₂ Q : Bool → Prop} {B₁ B₂ : ℕ}
    (ha : ESpec I E tbl stbl A W a ρ Q₁ B₁) (hb : ESpec I E tbl stbl A W b ρ Q₂ B₂)
    (hQ : ∀ x y, Q₁ x → Q₂ y → Q (x && y)) :
    ESpec I E tbl stbl A W (.and a b) ρ Q (B₁ + B₂) :=
  espec_guardQ_binary (fun u v => .and u v) (· && ·) rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    ha hb hQ

theorem espec_letE
    {Γ : List (Ty S₀)} {a t : Ty S₀} {x : Expr O Γ a} {b : Expr O (a :: Γ) t} {ρ : Env Γ}
    {Qx : a.denote → Prop} {Q : t.denote → Prop} {Bx Bb : ℕ}
    (hx : ESpec I E tbl stbl A W x ρ Qx Bx)
    (hb : ∀ v, Qx v → ESpec I E tbl stbl A W b (.cons v ρ) Q Bb) :
    ESpec I E tbl stbl A W (.letE x b) ρ Q (Bx + Bb) := by
  dsimp only [ESpec, liftE, guardQ]
  split_ifs with hqf
  · obtain ⟨hqfx, hqfb⟩ := Bool.and_eq_true_iff.1 hqf
    unfold ESpec at hx
    rw [liftE_eq_ret_of_qFree I E tbl stbl x hqfx] at hx
    have hQx : Qx (x.eval ρ) := hx.1 _ (by simp [wireEval, gsupp])
    have hb0 := hb (x.eval ρ) hQx
    unfold ESpec at hb0
    rw [liftE_eq_ret_of_qFree I E tbl stbl b hqfb] at hb0
    have hQb : Q (b.eval (.cons (x.eval ρ) ρ)) := hb0.1 _ (by simp [wireEval, gsupp])
    exact wspec_ret_pure A W (.letE x b) ρ hQb (Nat.add_le_add hx.2 hb0.2)
  · exact wspec_bind hx hb

theorem espec_ite
    {Γ : List (Ty S₀)} {t : Ty S₀} {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ}
    {Qc : Bool → Prop} {Qa Qb Q : t.denote → Prop} {Bc Ba Bb : ℕ}
    (hc : ESpec I E tbl stbl A W c ρ Qc Bc)
    (ha : ESpec I E tbl stbl A W a ρ Qa Ba)
    (hb : ESpec I E tbl stbl A W b ρ Qb Bb)
    (hQt : Qc true → ∀ v, Qa v → Q v)
    (hQf : Qc false → ∀ v, Qb v → Q v) :
    ESpec I E tbl stbl A W (.ite c a b) ρ Q (Bc + max Ba Bb) := by
  dsimp only [ESpec, liftE, guardQ]
  split_ifs with hqf
  · obtain ⟨h12, hqfb⟩ := Bool.and_eq_true_iff.1 hqf
    obtain ⟨hqfc, hqfa⟩ := Bool.and_eq_true_iff.1 h12
    unfold ESpec at hc ha hb
    rw [liftE_eq_ret_of_qFree I E tbl stbl c hqfc] at hc
    rw [liftE_eq_ret_of_qFree I E tbl stbl a hqfa] at ha
    rw [liftE_eq_ret_of_qFree I E tbl stbl b hqfb] at hb
    have hQc : Qc (c.eval ρ) := hc.1 _ (by simp [wireEval, gsupp])
    have hQa : Qa (a.eval ρ) := ha.1 _ (by simp [wireEval, gsupp])
    have hQb : Qb (b.eval ρ) := hb.1 _ (by simp [wireEval, gsupp])
    refine wspec_ret_pure A W (.ite c a b) ρ ?_
      (Nat.add_le_add hc.2 (max_le_max ha.2 hb.2))
    dsimp only [Expr.eval]
    rcases hcev : c.eval ρ with _ | _ <;> simp only [hcev] at hQc ⊢
    · exact hQf hQc _ hQb
    · exact hQt hQc _ hQa
  · refine wspec_bind hc fun vc hvc => ?_
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [wireEval, Expr.eval, Env.get] at hy
      cases vc with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, wireEval_wk1] at hy
          exact hQf hvc y (hb.1 y hy)
      | true =>
          simp only [↓reduceIte, wireEval_wk1] at hy
          exact hQt hvc y (ha.1 y hy)
    · simp only [dynX, exprWork, Expr.eval, Env.get, Nat.zero_add]
      cases vc <;> simp only [Bool.false_eq_true, ↓reduceIte, dynX_wk1]
      · exact hb.2.trans (Nat.le_max_right _ _)
      · exact ha.2.trans (Nat.le_max_left _ _)

theorem espec_caseOpt
    {Γ : List (Ty S₀)} {a t : Ty S₀} {e : Expr O Γ (.opt a)} {n : Expr O Γ t}
    {s : Expr O (a :: Γ) t} {ρ : Env Γ}
    {Qe : Option a.denote → Prop} {Q : t.denote → Prop} {Be B : ℕ}
    (he : ESpec I E tbl stbl A W e ρ Qe Be)
    (hn : Qe none → ESpec I E tbl stbl A W n ρ Q B)
    (hs : ∀ v, Qe (some v) → ESpec I E tbl stbl A W s (.cons v ρ) Q B) :
    ESpec I E tbl stbl A W (.caseOpt e n s) ρ Q (Be + B) := by
  dsimp only [ESpec, liftE, guardQ]
  split_ifs with hqf
  · obtain ⟨h12, hqfs⟩ := Bool.and_eq_true_iff.1 hqf
    obtain ⟨hqfe, hqfn⟩ := Bool.and_eq_true_iff.1 h12
    unfold ESpec at he
    rw [liftE_eq_ret_of_qFree I E tbl stbl e hqfe] at he
    have hQe : Qe (e.eval ρ) := he.1 _ (by simp [wireEval, gsupp])
    rcases hev : e.eval ρ with _ | v
    · rw [hev] at hQe
      have hn0 := hn hQe; unfold ESpec at hn0
      rw [liftE_eq_ret_of_qFree I E tbl stbl n hqfn] at hn0
      exact wspec_ret_pure A W (.caseOpt e n s) ρ
        (by simp only [Expr.eval, hev]; exact hn0.1 _ (by simp [wireEval, gsupp]))
        (by simp only [exprWork, hev, Option.elim]; exact Nat.add_le_add he.2 hn0.2)
    · rw [hev] at hQe
      have hs0 := hs v hQe; unfold ESpec at hs0
      rw [liftE_eq_ret_of_qFree I E tbl stbl s hqfs] at hs0
      exact wspec_ret_pure A W (.caseOpt e n s) ρ
        (by simp only [Expr.eval, hev]; exact hs0.1 _ (by simp [wireEval, gsupp]))
        (by simp only [exprWork, hev, Option.elim]; exact Nat.add_le_add he.2 hs0.2)
  · refine wspec_bind he fun ve hve => ?_
    rcases ve with _ | v
    · have hn0 := hn hve
      refine ⟨fun y hy => ?_, ?_⟩
      · simp only [wireEval, Expr.eval, Env.get, wireEval_wk1] at hy
        exact hn0.1 y hy
      · simp only [dynX, exprWork, Expr.eval, Env.get, Option.elim, Nat.zero_add, dynX_wk1]
        exact hn0.2
    · have hs0 := hs v hve
      have hren : ∀ ⦃u⦄ (w0 : Var (a :: Γ) u),
          (Env.cons (t := a) v (Env.cons (t := .opt a) (some v) ρ)).get
            (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (x0 : Var Γ _) => Var.succ x0) w0) =
          (Env.cons v ρ).get w0 := by intro _ w0; cases w0 <;> rfl
      have hsr := wspec_renameM (liftE I E tbl stbl s) hren hs0
      refine ⟨fun y hy => ?_, ?_⟩
      · simp only [wireEval, Expr.eval, Env.get] at hy
        exact hsr.1 y hy
      · simp only [dynX, exprWork, Expr.eval, Env.get, Option.elim, Nat.zero_add]
        exact hsr.2

theorem loopX_le_mul_of_mem {α : Type} (K : ℕ) (xs : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ xs.take K, f x ≤ B) :
    Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K xs f ≤ K * B := by
  unfold Computational.Proofs.WordRAM.Compile.ExprCompile.loopX
  have hlen : (xs.take K).length ≤ K := List.length_take_le K xs
  have hsum : ∀ (ys : List α), (∀ x ∈ ys, f x ≤ B) → (ys.map f).sum ≤ ys.length * B := by
    intro ys
    induction ys with
    | nil => intro _; simp
    | cons y ys ih =>
        intro hy
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hy y (by simp)
        have h2 := ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        calc f y + (ys.map f).sum ≤ B + ys.length * B := Nat.add_le_add h1 h2
          _ = (ys.length + 1) * B := by ring
  exact (hsum (xs.take K) h).trans (Nat.mul_le_mul_right B hlen)

theorem espec_findB
    {Γ : List (Ty S₀)} {a : Ty S₀} (K : ℕ) {l : Expr O Γ (.list a)} {p : Expr O (a :: Γ) .bool}
    {ρ : Env Γ} {Ql : List a.denote → Prop} {Q : Option a.denote → Prop} {Bl Bp : ℕ}
    (hl : ESpec I E tbl stbl A W l ρ Ql Bl)
    (hp : ∀ xs, Ql xs → ∀ x ∈ xs.take K, ESpec I E tbl stbl A W p (.cons x ρ) (fun _ => True) Bp)
    (hQ : ∀ xs, Ql xs → Q none ∧ ∀ v ∈ xs.take K, Q (some v)) :
    ESpec I E tbl stbl A W (.findB K l p) ρ Q (Bl + K * Bp) := by
  dsimp only [ESpec, liftE, guardQ]
  split_ifs with hqf
  · obtain ⟨hqfl, hqfp⟩ := Bool.and_eq_true_iff.1 hqf
    unfold ESpec at hl
    rw [liftE_eq_ret_of_qFree I E tbl stbl l hqfl] at hl
    have hQl : Ql (l.eval ρ) := hl.1 _ (by simp [wireEval, gsupp])
    refine wspec_ret_pure A W (.findB K l p) ρ ?_ ?_
    · dsimp only [Expr.eval]
      rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
      · exact (hQ _ hQl).1
      · exact (hQ _ hQl).2 v (List.mem_of_find?_eq_some hf)
    · dsimp only [exprWork]
      refine Nat.add_le_add hl.2 ?_
      change Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K (l.eval ρ)
        (fun x => exprWork W.f p (.cons x ρ)) ≤ K * Bp
      refine loopX_le_mul_of_mem K (l.eval ρ) _ Bp fun x hx => ?_
      have hp0 := hp (l.eval ρ) hQl x hx
      unfold ESpec at hp0
      rw [liftE_eq_ret_of_qFree I E tbl stbl p hqfp] at hp0
      exact hp0.2
  · refine wspec_bind hl fun xs hxs => ?_
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [wireEval, Expr.eval, Env.get] at hy
      rcases y with _ | v
      · exact (hQ xs hxs).1
      · exact (hQ xs hxs).2 v (gsupp_findML_mem A _ (xs.take K) v hy)
    · simp only [dynX, exprWork, Expr.eval, Env.get, Nat.zero_add]
      refine loopX_le_mul_of_mem K xs _ Bp fun x hx => ?_
      have hren : ∀ ⦃u⦄ (w0 : Var (a :: Γ) u),
          (Env.cons (t := a) x (Env.cons (t := .list a) xs ρ)).get
            (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (x0 : Var Γ _) => Var.succ x0) w0) =
          (Env.cons x ρ).get w0 := by intro _ w0; cases w0 <;> rfl
      exact (wspec_renameM (liftE I E tbl stbl p) hren (hp xs hxs x hx)).2

theorem espec_anyB
    {Γ : List (Ty S₀)} {a : Ty S₀} (K : ℕ) {l : Expr O Γ (.list a)} {p : Expr O (a :: Γ) .bool}
    {ρ : Env Γ} {Ql : List a.denote → Prop} {Bl Bp : ℕ}
    (hl : ESpec I E tbl stbl A W l ρ Ql Bl)
    (hp : ∀ xs, Ql xs → ∀ x ∈ xs.take K, ESpec I E tbl stbl A W p (.cons x ρ) (fun _ => True) Bp) :
    ESpec I E tbl stbl A W (.anyB K l p) ρ (fun _ => True) (Bl + K * Bp) := by
  dsimp only [ESpec, liftE, guardQ]
  split_ifs with hqf
  · obtain ⟨hqfl, hqfp⟩ := Bool.and_eq_true_iff.1 hqf
    unfold ESpec at hl
    rw [liftE_eq_ret_of_qFree I E tbl stbl l hqfl] at hl
    have hQl : Ql (l.eval ρ) := hl.1 _ (by simp [wireEval, gsupp])
    refine wspec_ret_pure A W (.anyB K l p) ρ trivial ?_
    dsimp only [exprWork]
    refine Nat.add_le_add hl.2 ?_
    change Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K (l.eval ρ)
      (fun x => exprWork W.f p (.cons x ρ)) ≤ K * Bp
    refine loopX_le_mul_of_mem K (l.eval ρ) _ Bp fun x hx => ?_
    have hp0 := hp (l.eval ρ) hQl x hx
    unfold ESpec at hp0
    rw [liftE_eq_ret_of_qFree I E tbl stbl p hqfp] at hp0
    exact hp0.2
  · refine wspec_bind hl fun xs hxs => ?_
    refine ⟨fun _ _ => trivial, ?_⟩
    simp only [dynX, exprWork, Expr.eval, Env.get, Nat.zero_add]
    refine loopX_le_mul_of_mem K xs _ Bp fun x hx => ?_
    have hren : ∀ ⦃u⦄ (w0 : Var (a :: Γ) u),
        (Env.cons (t := a) x (Env.cons (t := .list a) xs ρ)).get
          (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (x0 : Var Γ _) => Var.succ x0) w0) =
        (Env.cons x ρ).get w0 := by intro _ w0; cases w0 <;> rfl
    exact (wspec_renameM (liftE I E tbl stbl p) hren (hp xs hxs x hx)).2

theorem espec_op_some
    {Γ : List (Ty S₀)} (o : O.Op) (ho : (tbl o).isSome = true) {a : Expr O Γ (O.dom o)}
    {ρ : Env Γ} {Qa : (O.dom o).denote → Prop} {Q : (O.cod o).denote → Prop} {Ba Bq Bp : ℕ}
    (ha : ESpec I E tbl stbl A W a ρ Qa Ba)
    (hq : ∀ x, Qa x → W.q (.inl ⟨o, ho⟩) x ≤ Bq)
    (hp : ∀ x (r : (((tbl o).get ho).raw).denote),
      Qa x → A (.inl ⟨o, ho⟩) x r →
      Q (((tbl o).get ho).post.eval (.cons r (.cons x .nil))) ∧
        exprWork W.f ((tbl o).get ho).post (.cons r (.cons x .nil)) ≤ Bp) :
    ESpec I E tbl stbl A W (.op o a) ρ Q (Ba + (Bq + Bp)) := by
  dsimp only [ESpec, liftE]
  simp only [ho, ↓reduceDIte]
  refine wspec_bind ha fun x hx => ?_
  refine wspec_bind (Qa := fun r => A (.inl ⟨o, ho⟩) x r) (Bc := Bq) (Bk := Bp) ?_ ?_
  · refine ⟨fun r hr => gsupp_query_inr_subset A (.inl ⟨o, ho⟩) x hr, ?_⟩
    simp only [dynX, exprWork, Expr.eval, Nat.zero_add]
    exact hq x hx
  · intro r hr
    let r0 : (((tbl o).get ho).raw).denote := r
    obtain ⟨hQ, hW⟩ := hp x r0 hx hr
    refine wspec_ret_pure A W (((tbl o).get ho).postE _) (.cons r (.cons x ρ)) ?_ ?_
    · change Q ((Expr.renameM _root_.ReductionDsl.top2Ren ((tbl o).get ho).post).eval
        (.cons (t := ((tbl o).get ho).raw) r0 (.cons x ρ)))
      rw [Expr.renameM_eval _ (_root_.ReductionDsl.get_top2Ren r0 x ρ)]
      exact hQ
    · change exprWork W.f (Expr.renameM _root_.ReductionDsl.top2Ren ((tbl o).get ho).post)
        (.cons (t := ((tbl o).get ho).raw) r0 (.cons x ρ)) ≤ Bp
      rw [exprWork_renameM _ _ (_root_.ReductionDsl.get_top2Ren r0 x ρ)]
      exact hW

theorem espec_op_none
    {Γ : List (Ty S₀)} (o : O.Op) (ho : (tbl o).isSome = false) {a : Expr O Γ (O.dom o)}
    {ρ : Env Γ} {Qa : (O.dom o).denote → Prop} {Q : (O.cod o).denote → Prop} {Ba Bo : ℕ}
    (ha : ESpec I E tbl stbl A W a ρ Qa Ba)
    (hop : ∀ x, Qa x → Q (O.eval o x) ∧ W.f o x ≤ Bo) :
    ESpec I E tbl stbl A W (.op o a) ρ Q (Ba + Bo) := by
  dsimp only [ESpec, liftE]
  simp only [ho, Bool.false_eq_true, ↓reduceDIte]
  dsimp only [guardQ]
  split_ifs with hqf
  · obtain ⟨_, hqfa⟩ := Bool.and_eq_true_iff.1 hqf
    unfold ESpec at ha
    rw [liftE_eq_ret_of_qFree I E tbl stbl a hqfa] at ha
    have hQa : Qa (a.eval ρ) := ha.1 _ (by simp [wireEval, gsupp])
    obtain ⟨hQ, hW⟩ := hop (a.eval ρ) hQa
    exact wspec_ret_pure A W (.op o a) ρ hQ (Nat.add_le_add ha.2 hW)
  · refine wspec_bind ha fun x hx => ?_
    obtain ⟨hQ, hW⟩ := hop x hx
    exact wspec_ret_pure A W (.op o (.var .zero)) (.cons x ρ) hQ
      (by simp only [exprWork, Expr.eval, Env.get, Nat.zero_add]; exact hW)

theorem cspec_ret
    {Γ : List (Ty S₀)} {t : Ty S₀} {e : Expr O Γ t} {ρ : Env Γ} {Q : t.denote → Prop} {B : ℕ}
    (he : ESpec I E tbl stbl A W e ρ Q B) :
    CSpec I E tbl stbl A W (.ret e) ρ Q B := he

theorem cspec_bind
    {Γ : List (Ty S₀)} {a b : Ty S₀} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b}
    {ρ : Env Γ} {Qa : a.denote → Prop} {Q : b.denote → Prop} {Bc Bk : ℕ}
    (hc : CSpec I E tbl stbl A W c ρ Qa Bc)
    (hk : ∀ x, Qa x → CSpec I E tbl stbl A W k (.cons x ρ) Q Bk) :
    CSpec I E tbl stbl A W (.bind c k) ρ Q (Bc + Bk) :=
  wspec_bind hc hk

theorem cspec_ite
    {Γ : List (Ty S₀)} {t : Ty S₀} {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    {ρ : Env Γ} {Qb : Bool → Prop} {Q : t.denote → Prop} {Bb B : ℕ}
    (hb : ESpec I E tbl stbl A W b ρ Qb Bb)
    (hc : Qb true → CSpec I E tbl stbl A W c ρ Q B)
    (hd : Qb false → CSpec I E tbl stbl A W d ρ Q B) :
    CSpec I E tbl stbl A W (.ite b c d) ρ Q (Bb + B) := by
  dsimp only [CSpec, liftC]
  split_ifs with hqf
  · unfold ESpec at hb
    rw [liftE_eq_ret_of_qFree I E tbl stbl b hqf] at hb
    have hQb : Qb (b.eval ρ) := hb.1 _ (by simp [wireEval, gsupp])
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [wireEval] at hy
      rcases hbev : b.eval ρ with _ | _ <;> simp only [hbev, Bool.false_eq_true, ↓reduceIte] at hQb hy
      · exact (hd hQb).1 y hy
      · exact (hc hQb).1 y hy
    · dsimp only [dynX]
      rcases hbev : b.eval ρ with _ | _ <;> simp only [hbev, Bool.false_eq_true, ↓reduceIte] at hQb ⊢
      · exact Nat.add_le_add hb.2 (hd hQb).2
      · exact Nat.add_le_add hb.2 (hc hQb).2
  · refine wspec_bind hb fun vb hvb => ?_
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [wireEval, Expr.eval, Env.get] at hy
      cases vb <;> simp only [Bool.false_eq_true, ↓reduceIte, wireEval_wk1] at hy
      · exact (hd hvb).1 y hy
      · exact (hc hvb).1 y hy
    · simp only [dynX, exprWork, Expr.eval, Env.get, Nat.zero_add]
      cases vb <;> simp only [Bool.false_eq_true, ↓reduceIte, dynX_wk1]
      · exact (hd hvb).2
      · exact (hc hvb).2

theorem cspec_caseOpt
    {Γ : List (Ty S₀)} {a t : Ty S₀} {e : Expr O Γ (.opt a)} {n : Comp O I Γ t}
    {s : Comp O I (a :: Γ) t} {ρ : Env Γ}
    {Qe : Option a.denote → Prop} {Q : t.denote → Prop} {Be B : ℕ}
    (he : ESpec I E tbl stbl A W e ρ Qe Be)
    (hn : Qe none → CSpec I E tbl stbl A W n ρ Q B)
    (hs : ∀ v, Qe (some v) → CSpec I E tbl stbl A W s (.cons v ρ) Q B) :
    CSpec I E tbl stbl A W (.caseOpt e n s) ρ Q (Be + B) := by
  dsimp only [CSpec, liftC]
  split_ifs with hqf
  · unfold ESpec at he
    rw [liftE_eq_ret_of_qFree I E tbl stbl e hqf] at he
    have hQe : Qe (e.eval ρ) := he.1 _ (by simp [wireEval, gsupp])
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [wireEval] at hy
      rcases hev : e.eval ρ with _ | v <;> simp only [hev] at hQe hy
      · exact (hn hQe).1 y hy
      · exact (hs v hQe).1 y hy
    · dsimp only [dynX]
      rcases hev : e.eval ρ with _ | v <;> simp only [hev, Option.elim] at hQe ⊢
      · exact Nat.add_le_add he.2 (hn hQe).2
      · exact Nat.add_le_add he.2 (hs v hQe).2
  · refine wspec_bind he fun ve hve => ?_
    rcases ve with _ | v
    · refine ⟨fun y hy => ?_, ?_⟩
      · simp only [wireEval, Expr.eval, Env.get, wireEval_wk1] at hy
        exact (hn hve).1 y hy
      · simp only [dynX, exprWork, Expr.eval, Env.get, Option.elim, Nat.zero_add, dynX_wk1]
        exact (hn hve).2
    · have hren : ∀ ⦃u⦄ (w0 : Var (a :: Γ) u),
          (Env.cons (t := a) v (Env.cons (t := .opt a) (some v) ρ)).get
            (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (x0 : Var Γ _) => Var.succ x0) w0) =
          (Env.cons v ρ).get w0 := by intro _ w0; cases w0 <;> rfl
      have hsr := wspec_renameM (liftC I E tbl stbl s) hren (hs v hve)
      refine ⟨fun y hy => ?_, ?_⟩
      · simp only [wireEval, Expr.eval, Env.get] at hy; exact hsr.1 y hy
      · simp only [dynX, exprWork, Expr.eval, Env.get, Option.elim, Nat.zero_add]; exact hsr.2

theorem cspec_caseSum
    {Γ : List (Ty S₀)} {t₁ t₂ t : Ty S₀} {e : Expr O Γ (.sum t₁ t₂)}
    {l : Comp O I (t₁ :: Γ) t} {r : Comp O I (t₂ :: Γ) t} {ρ : Env Γ}
    {Qe : (t₁.denote ⊕ t₂.denote) → Prop} {Q : t.denote → Prop} {Be B : ℕ}
    (he : ESpec I E tbl stbl A W e ρ Qe Be)
    (hl : ∀ u, Qe (.inl u) → CSpec I E tbl stbl A W l (.cons u ρ) Q B)
    (hr : ∀ v, Qe (.inr v) → CSpec I E tbl stbl A W r (.cons v ρ) Q B) :
    CSpec I E tbl stbl A W (.caseSum e l r) ρ Q (Be + B) := by
  dsimp only [CSpec, liftC]
  split_ifs with hqf
  · unfold ESpec at he
    rw [liftE_eq_ret_of_qFree I E tbl stbl e hqf] at he
    have hQe : Qe (e.eval ρ) := he.1 _ (by simp [wireEval, gsupp])
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [wireEval] at hy
      rcases hev : e.eval ρ with u | v <;> simp only [hev] at hQe hy
      · exact (hl u hQe).1 y hy
      · exact (hr v hQe).1 y hy
    · dsimp only [dynX]
      rcases hev : e.eval ρ with u | v <;> simp only [hev, Sum.elim_inl, Sum.elim_inr] at hQe ⊢
      · exact Nat.add_le_add he.2 (hl u hQe).2
      · exact Nat.add_le_add he.2 (hr v hQe).2
  · refine wspec_bind he fun ve hve => ?_
    rcases ve with u | v
    · have hren : ∀ ⦃u0⦄ (w0 : Var (t₁ :: Γ) u0),
          (Env.cons (t := t₁) u (Env.cons (t := .sum t₁ t₂) (.inl u) ρ)).get
            (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (x0 : Var Γ _) => Var.succ x0) w0) =
          (Env.cons u ρ).get w0 := by intro _ w0; cases w0 <;> rfl
      have hlr := wspec_renameM (liftC I E tbl stbl l) hren (hl u hve)
      refine ⟨fun y hy => ?_, ?_⟩
      · simp only [wireEval, Expr.eval, Env.get] at hy; exact hlr.1 y hy
      · simp only [dynX, exprWork, Expr.eval, Env.get, Sum.elim_inl, Nat.zero_add]; exact hlr.2
    · have hren : ∀ ⦃u0⦄ (w0 : Var (t₂ :: Γ) u0),
          (Env.cons (t := t₂) v (Env.cons (t := .sum t₁ t₂) (.inr v) ρ)).get
            (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (x0 : Var Γ _) => Var.succ x0) w0) =
          (Env.cons v ρ).get w0 := by intro _ w0; cases w0 <;> rfl
      have hrr := wspec_renameM (liftC I E tbl stbl r) hren (hr v hve)
      refine ⟨fun y hy => ?_, ?_⟩
      · simp only [wireEval, Expr.eval, Env.get] at hy; exact hrr.1 y hy
      · simp only [dynX, exprWork, Expr.eval, Env.get, Sum.elim_inr, Nat.zero_add]; exact hrr.2

theorem cspec_sample_noStbl {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S₀ T} {E : TEmbed T T'} {tbl : OpQTbl O T'}
    {A : AnsPred (withOpQ I E tbl (noStbl I))} {W : SiteD O (withOpQ I E tbl (noStbl I))}
    {Γ : List (Ty S₀)} (s : I.smp.Samp) {e : Expr O Γ (I.smp.sDom s)} {ρ : Env Γ}
    {Qe : (I.smp.sDom s).denote → Prop} {Q : (I.smp.sTy s).denote → Prop} {Be Bs : ℕ}
    (he : ESpec I E tbl (noStbl I) A W e ρ Qe Be)
    (hs : ∀ x, Qe x → W.s s x ≤ Bs ∧ ∀ y ∈ support (I.smp.samp s x), Q y) :
    CSpec I E tbl (noStbl I) A W (.sample s e) ρ Q (Be + Bs) := by
  dsimp only [CSpec, WSpec, liftC]
  rw [dite_eq_right_iff.2 fun h => nomatch h]
  by_cases hqf : qFree tbl e = true
  · simp only [hqf, ↓reduceIte]
    unfold ESpec at he
    rw [liftE_eq_ret_of_qFree I E tbl (noStbl I) e hqf] at he
    have hQe : Qe (e.eval ρ) := he.1 _ (by simp [wireEval, gsupp])
    obtain ⟨hWs, hQs⟩ := hs (e.eval ρ) hQe
    refine ⟨fun y hy => ?_, ?_⟩
    · dsimp only [wireEval] at hy
      exact hQs y (gsupp_coins_subset A _ hy)
    · dsimp only [dynX]
      exact Nat.add_le_add he.2 hWs
  · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    refine wspec_bind he fun x hx => ?_
    obtain ⟨hWs, hQs⟩ := hs x hx
    refine ⟨fun y hy => ?_, ?_⟩
    · dsimp only [wireEval, Expr.eval, Env.get] at hy
      exact hQs y (gsupp_coins_subset A _ hy)
    · simp only [dynX, exprWork, Expr.eval, Nat.zero_add]; exact hWs

theorem cspec_query
    {Γ : List (Ty S₀)} (g : I.Tag) {e : Expr O Γ (I.dom g)} {ρ : Env Γ}
    {Qe : (I.dom g).denote → Prop} {Q : (I.cod g).denote → Prop} {Be Bq : ℕ}
    (he : ESpec I E tbl stbl A W e ρ Qe Be)
    (hq : ∀ x, Qe x → W.q (.inr (.inr g)) x ≤ Bq ∧ ∀ y, A (.inr (.inr g)) x y → Q y) :
    CSpec I E tbl stbl A W (.query g e) ρ Q (Be + Bq) := by
  dsimp only [CSpec, WSpec, liftC]
  by_cases hqf : qFree tbl e = true
  · simp only [hqf, ↓reduceIte]
    unfold ESpec at he
    rw [liftE_eq_ret_of_qFree I E tbl stbl e hqf] at he
    have hQe : Qe (e.eval ρ) := he.1 _ (by simp [wireEval, gsupp])
    obtain ⟨hWq, hQq⟩ := hq (e.eval ρ) hQe
    refine ⟨fun y hy => ?_, ?_⟩
    · dsimp only [wireEval] at hy
      exact hQq y (gsupp_query_inr_subset A (.inr (.inr g)) _ hy)
    · dsimp only [dynX]
      exact Nat.add_le_add he.2 hWq
  · simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    refine wspec_bind he fun x hx => ?_
    obtain ⟨hWq, hQq⟩ := hq x hx
    refine ⟨fun y hy => ?_, ?_⟩
    · dsimp only [wireEval, Expr.eval, Env.get] at hy
      exact hQq y (gsupp_query_inr_subset A (.inr (.inr g)) _ hy)
    · simp only [dynX, exprWork, Expr.eval, Nat.zero_add]; exact hWq

theorem cspec_renameM
    {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ₁ t)
    {ξ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hξ : ∀ ⦃u⦄ (v : Var Γ₁ u), ρ₂.get (ξ v) = ρ₁.get v)
    {Q : t.denote → Prop} {B : ℕ}
    (h : CSpec I E tbl stbl A W c ρ₁ Q B) :
    CSpec I E tbl stbl A W (c.renameM ξ) ρ₂ Q B := by
  unfold CSpec at h ⊢
  rw [liftC_renameM]
  exact wspec_renameM _ hξ h

end ESpecComb

theorem cspec_lift1Comp {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι' : Type} {T' : OracleSpec ι'}
    {E : TEmbed (unifSpec + SessG ℓ) T'}
    {tbl : OpQTbl (atomicE2EOps ℓ P C K decT encT) T'}
    (fn : SampFn (e2eSessionTargetIface ℓ Pt))
    {A : AnsPred (withOpQ (reSampI (e2eSessionTargetIface ℓ Pt) fn) E tbl
      (noStbl (reSampI (e2eSessionTargetIface ℓ Pt) fn)))}
    {W : SiteD (atomicE2EOps ℓ P C K decT encT)
      (withOpQ (reSampI (e2eSessionTargetIface ℓ Pt) fn) E tbl
        (noStbl (reSampI (e2eSessionTargetIface ℓ Pt) fn)))}
    {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) a))
    (body : Comp (e2eOps ℓ P C K decT encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) [a] b)
    (ρ : Env Γ)
    {Qa : (liftTy (Pt := Pt) a).denote → Prop} {Q : (liftTy (Pt := Pt) b).denote → Prop}
    {Ba Bb : ℕ}
    (ha : ESpec (reSampI (e2eSessionTargetIface ℓ Pt) fn) E tbl (noStbl _) A W argE ρ Qa Ba)
    (hb : ∀ x, Qa x → CSpec (reSampI (e2eSessionTargetIface ℓ Pt) fn) E tbl (noStbl _) A W
      (reSampC fn (liftSessionComp (Pt := Pt) body))
      (.cons x .nil) Q Bb) :
    CSpec (reSampI (e2eSessionTargetIface ℓ Pt) fn) E tbl (noStbl _) A W
      (reSampC fn (lift1Comp argE body))
      ρ Q (Ba + Bb) := by
  dsimp only [lift1Comp, wk1Comp, reSampC]
  refine cspec_bind (cspec_ret ha) fun x hx => ?_
  rw [renComp_eq_renameM, reSampC_renameM]
  refine cspec_renameM _ ?_ (hb x hx)
  intro _ w0; cases w0 with | zero => rfl | succ w1 => nomatch w1

section ESpecComb2
variable {S₀ : Sig} {O : Ops S₀} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S₀ T} {E : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'}
  {A : AnsPred (withOpQ I E tbl stbl)} {W : SiteD O (withOpQ I E tbl stbl)}

theorem espec_some
    {Γ : List (Ty S₀)} {t : Ty S₀} {a : Expr O Γ t} {ρ : Env Γ}
    {Qa : t.denote → Prop} {Q : Option t.denote → Prop} {B : ℕ}
    (ha : ESpec I E tbl stbl A W a ρ Qa B) (hQ : ∀ x, Qa x → Q (some x)) :
    ESpec I E tbl stbl A W (.some a) ρ Q B :=
  espec_guardQ_unary (fun u => .some u) Option.some rfl (fun _ _ => rfl) (fun _ _ => rfl) ha hQ

theorem espec_inl
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} {a : Expr O Γ t₁} {ρ : Env Γ}
    {Qa : t₁.denote → Prop} {Q : (t₁.denote ⊕ t₂.denote) → Prop} {B : ℕ}
    (ha : ESpec I E tbl stbl A W a ρ Qa B) (hQ : ∀ x, Qa x → Q (.inl x)) :
    ESpec I E tbl stbl A W (.inl a) ρ Q B :=
  espec_guardQ_unary (fun u => .inl u) Sum.inl rfl (fun _ _ => rfl) (fun _ _ => rfl) ha hQ

theorem espec_inr
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} {a : Expr O Γ t₂} {ρ : Env Γ}
    {Qa : t₂.denote → Prop} {Q : (t₁.denote ⊕ t₂.denote) → Prop} {B : ℕ}
    (ha : ESpec I E tbl stbl A W a ρ Qa B) (hQ : ∀ x, Qa x → Q (.inr x)) :
    ESpec I E tbl stbl A W (.inr a) ρ Q B :=
  espec_guardQ_unary (fun u => .inr u) Sum.inr rfl (fun _ _ => rfl) (fun _ _ => rfl) ha hQ

theorem espec_cons
    {Γ : List (Ty S₀)} {t : Ty S₀} {a : Expr O Γ t} {b : Expr O Γ (.list t)} {ρ : Env Γ}
    {Q₁ : t.denote → Prop} {Q₂ Q : List t.denote → Prop} {B₁ B₂ : ℕ}
    (ha : ESpec I E tbl stbl A W a ρ Q₁ B₁) (hb : ESpec I E tbl stbl A W b ρ Q₂ B₂)
    (hQ : ∀ x xs, Q₁ x → Q₂ xs → Q (x :: xs)) :
    ESpec I E tbl stbl A W (.cons a b) ρ Q (B₁ + B₂) :=
  espec_guardQ_binary (fun u v => .cons u v) List.cons rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    ha hb hQ

theorem espec_eqN
    {Γ : List (Ty S₀)} {a b : Expr O Γ .nat} {ρ : Env Γ}
    {Q₁ Q₂ : ℕ → Prop} {Q : Bool → Prop} {B₁ B₂ : ℕ}
    (ha : ESpec I E tbl stbl A W a ρ Q₁ B₁) (hb : ESpec I E tbl stbl A W b ρ Q₂ B₂)
    (hQ : ∀ x y, Q₁ x → Q₂ y → Q (decide (x = y))) :
    ESpec I E tbl stbl A W (.eqN a b) ρ Q (B₁ + B₂) :=
  espec_guardQ_binary (fun u v => .eqN u v) (fun x y => decide (x = y))
    rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) ha hb hQ

theorem espec_caseSum
    {Γ : List (Ty S₀)} {t₁ t₂ t : Ty S₀} {e : Expr O Γ (.sum t₁ t₂)}
    {l : Expr O (t₁ :: Γ) t} {r : Expr O (t₂ :: Γ) t} {ρ : Env Γ}
    {Qe : (t₁.denote ⊕ t₂.denote) → Prop} {Q : t.denote → Prop} {Be B : ℕ}
    (he : ESpec I E tbl stbl A W e ρ Qe Be)
    (hl : ∀ u, Qe (.inl u) → ESpec I E tbl stbl A W l (.cons u ρ) Q B)
    (hr : ∀ v, Qe (.inr v) → ESpec I E tbl stbl A W r (.cons v ρ) Q B) :
    ESpec I E tbl stbl A W (.caseSum e l r) ρ Q (Be + B) := by
  dsimp only [ESpec, liftE, guardQ]
  split_ifs with hqf
  · obtain ⟨h12, hqfr⟩ := Bool.and_eq_true_iff.1 hqf
    obtain ⟨hqfe, hqfl⟩ := Bool.and_eq_true_iff.1 h12
    unfold ESpec at he
    rw [liftE_eq_ret_of_qFree I E tbl stbl e hqfe] at he
    have hQe : Qe (e.eval ρ) := he.1 _ (by simp [wireEval, gsupp])
    rcases hev : e.eval ρ with u | v
    · rw [hev] at hQe
      have hl0 := hl u hQe; unfold ESpec at hl0
      rw [liftE_eq_ret_of_qFree I E tbl stbl l hqfl] at hl0
      exact wspec_ret_pure A W (.caseSum e l r) ρ
        (by simp only [Expr.eval, hev]; exact hl0.1 _ (by simp [wireEval, gsupp]))
        (by simp only [exprWork, hev, Sum.elim_inl]; exact Nat.add_le_add he.2 hl0.2)
    · rw [hev] at hQe
      have hr0 := hr v hQe; unfold ESpec at hr0
      rw [liftE_eq_ret_of_qFree I E tbl stbl r hqfr] at hr0
      exact wspec_ret_pure A W (.caseSum e l r) ρ
        (by simp only [Expr.eval, hev]; exact hr0.1 _ (by simp [wireEval, gsupp]))
        (by simp only [exprWork, hev, Sum.elim_inr]; exact Nat.add_le_add he.2 hr0.2)
  · refine wspec_bind he fun ve hve => ?_
    rcases ve with u | v
    · have hl0 := hl u hve
      have hren : ∀ ⦃u0⦄ (w0 : Var (t₁ :: Γ) u0),
          (Env.cons (t := t₁) u (Env.cons (t := .sum t₁ t₂) (.inl u) ρ)).get
            (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (x0 : Var Γ _) => Var.succ x0) w0) =
          (Env.cons u ρ).get w0 := by intro _ w0; cases w0 <;> rfl
      have hlr := wspec_renameM (liftE I E tbl stbl l) hren hl0
      refine ⟨fun y hy => ?_, ?_⟩
      · simp only [wireEval, Expr.eval, Env.get] at hy; exact hlr.1 y hy
      · simp only [dynX, exprWork, Expr.eval, Env.get, Sum.elim_inl, Nat.zero_add]; exact hlr.2
    · have hr0 := hr v hve
      have hren : ∀ ⦃u0⦄ (w0 : Var (t₂ :: Γ) u0),
          (Env.cons (t := t₂) v (Env.cons (t := .sum t₁ t₂) (.inr v) ρ)).get
            (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (x0 : Var Γ _) => Var.succ x0) w0) =
          (Env.cons v ρ).get w0 := by intro _ w0; cases w0 <;> rfl
      have hrr := wspec_renameM (liftE I E tbl stbl r) hren hr0
      refine ⟨fun y hy => ?_, ?_⟩
      · simp only [wireEval, Expr.eval, Env.get] at hy; exact hrr.1 y hy
      · simp only [dynX, exprWork, Expr.eval, Env.get, Sum.elim_inr, Nat.zero_add]; exact hrr.2

theorem espec_mapB
    {Γ : List (Ty S₀)} {a b : Ty S₀} (K : ℕ) {l : Expr O Γ (.list a)} {f : Expr O (a :: Γ) b}
    {ρ : Env Γ} {Ql : List a.denote → Prop} {Qf : b.denote → Prop} {Bl Bf : ℕ}
    (hl : ESpec I E tbl stbl A W l ρ Ql Bl)
    (hf : ∀ xs, Ql xs → ∀ x ∈ xs.take K, ESpec I E tbl stbl A W f (.cons x ρ) Qf Bf) :
    ESpec I E tbl stbl A W (.mapB K l f) ρ (fun ys => ys.length ≤ K ∧ ∀ y ∈ ys, Qf y)
      (Bl + K * Bf) := by
  dsimp only [ESpec, liftE, guardQ]
  split_ifs with hqf
  · obtain ⟨hqfl, hqff⟩ := Bool.and_eq_true_iff.1 hqf
    unfold ESpec at hl
    rw [liftE_eq_ret_of_qFree I E tbl stbl l hqfl] at hl
    have hQl : Ql (l.eval ρ) := hl.1 _ (by simp [wireEval, gsupp])
    refine wspec_ret_pure A W (.mapB K l f) ρ ?_ ?_
    · dsimp only [Expr.eval]
      refine ⟨by rw [List.length_map]; exact List.length_take_le K _, ?_⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      have hf0 := hf (l.eval ρ) hQl x hx
      unfold ESpec at hf0
      rw [liftE_eq_ret_of_qFree I E tbl stbl f hqff] at hf0
      exact hf0.1 _ (by simp [wireEval, gsupp])
    · dsimp only [exprWork]
      refine Nat.add_le_add hl.2 ?_
      change Computational.Proofs.WordRAM.Compile.ExprCompile.loopX K (l.eval ρ)
        (fun x => exprWork W.f f (.cons x ρ)) ≤ K * Bf
      refine loopX_le_mul_of_mem K (l.eval ρ) _ Bf fun x hx => ?_
      have hf0 := hf (l.eval ρ) hQl x hx
      unfold ESpec at hf0
      rw [liftE_eq_ret_of_qFree I E tbl stbl f hqff] at hf0
      exact hf0.2
  · refine wspec_bind hl fun xs hxs => ?_
    refine ⟨fun ys hys => ?_, ?_⟩
    · simp only [wireEval, Expr.eval, Env.get] at hys
      obtain ⟨hlen, hmem⟩ := gsupp_mapML_mem A _ (xs.take K) ys hys
      refine ⟨hlen.le.trans (List.length_take_le K xs), fun y hy => ?_⟩
      obtain ⟨x, hx, hyx⟩ := hmem y hy
      have hren : ∀ ⦃u⦄ (w0 : Var (a :: Γ) u),
          (Env.cons (t := a) x (Env.cons (t := .list a) xs ρ)).get
            (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (x0 : Var Γ _) => Var.succ x0) w0) =
          (Env.cons x ρ).get w0 := by intro _ w0; cases w0 <;> rfl
      exact (wspec_renameM (liftE I E tbl stbl f) hren (hf xs hxs x hx)).1 y hyx
    · simp only [dynX, exprWork, Expr.eval, Env.get, Nat.zero_add]
      refine loopX_le_mul_of_mem K xs _ Bf fun x hx => ?_
      have hren : ∀ ⦃u⦄ (w0 : Var (a :: Γ) u),
          (Env.cons (t := a) x (Env.cons (t := .list a) xs ρ)).get
            (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (x0 : Var Γ _) => Var.succ x0) w0) =
          (Env.cons x ρ).get w0 := by intro _ w0; cases w0 <;> rfl
      exact (wspec_renameM (liftE I E tbl stbl f) hren (hf xs hxs x hx)).2

theorem cspec_findM
    {Γ : List (Ty S₀)} {a : Ty S₀} (K : ℕ) {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool}
    {ρ : Env Γ} {Ql : List a.denote → Prop} {Q : Option a.denote → Prop} {Bl Bp : ℕ}
    (hl : ESpec I E tbl stbl A W l ρ Ql Bl)
    (hp : ∀ xs, Ql xs → ∀ x ∈ xs.take K, CSpec I E tbl stbl A W p (.cons x ρ) (fun _ => True) Bp)
    (hQ : ∀ xs, Ql xs → Q none ∧ ∀ v ∈ xs.take K, Q (some v)) :
    CSpec I E tbl stbl A W (.findM K l p) ρ Q (Bl + K * Bp) := by
  dsimp only [CSpec, liftC]
  split_ifs with hqf
  · unfold ESpec at hl
    rw [liftE_eq_ret_of_qFree I E tbl stbl l hqf] at hl
    have hQl : Ql (l.eval ρ) := hl.1 _ (by simp [wireEval, gsupp])
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [wireEval] at hy
      rcases y with _ | v
      · exact (hQ _ hQl).1
      · exact (hQ _ hQl).2 v (gsupp_findML_mem A _ ((l.eval ρ).take K) v hy)
    · dsimp only [dynX]
      exact Nat.add_le_add hl.2
        (loopX_le_mul_of_mem K (l.eval ρ) _ Bp fun x hx => (hp (l.eval ρ) hQl x hx).2)
  · refine wspec_bind hl fun xs hxs => ?_
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [wireEval, Expr.eval, Env.get] at hy
      rcases y with _ | v
      · exact (hQ xs hxs).1
      · exact (hQ xs hxs).2 v (gsupp_findML_mem A _ (xs.take K) v hy)
    · simp only [dynX, exprWork, Expr.eval, Env.get, Nat.zero_add]
      refine loopX_le_mul_of_mem K xs _ Bp fun x hx => ?_
      have hren : ∀ ⦃u⦄ (w0 : Var (a :: Γ) u),
          (Env.cons (t := a) x (Env.cons (t := .list a) xs ρ)).get
            (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (x0 : Var Γ _) => Var.succ x0) w0) =
          (Env.cons x ρ).get w0 := by intro _ w0; cases w0 <;> rfl
      exact (wspec_renameM (liftC I E tbl stbl p) hren (hp xs hxs x hx)).2

theorem cspec_anyM
    {Γ : List (Ty S₀)} {a : Ty S₀} (K : ℕ) {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool}
    {ρ : Env Γ} {Ql : List a.denote → Prop} {Bl Bp : ℕ}
    (hl : ESpec I E tbl stbl A W l ρ Ql Bl)
    (hp : ∀ xs, Ql xs → ∀ x ∈ xs.take K, CSpec I E tbl stbl A W p (.cons x ρ) (fun _ => True) Bp) :
    CSpec I E tbl stbl A W (.anyM K l p) ρ (fun _ => True) (Bl + K * Bp) := by
  dsimp only [CSpec, liftC]
  split_ifs with hqf
  · unfold ESpec at hl
    rw [liftE_eq_ret_of_qFree I E tbl stbl l hqf] at hl
    have hQl : Ql (l.eval ρ) := hl.1 _ (by simp [wireEval, gsupp])
    refine ⟨fun _ _ => trivial, ?_⟩
    dsimp only [dynX]
    exact Nat.add_le_add hl.2
      (loopX_le_mul_of_mem K (l.eval ρ) _ Bp fun x hx => (hp (l.eval ρ) hQl x hx).2)
  · refine wspec_bind hl fun xs hxs => ?_
    refine ⟨fun _ _ => trivial, ?_⟩
    simp only [dynX, exprWork, Expr.eval, Env.get, Nat.zero_add]
    refine loopX_le_mul_of_mem K xs _ Bp fun x hx => ?_
    have hren : ∀ ⦃u⦄ (w0 : Var (a :: Γ) u),
        (Env.cons (t := a) x (Env.cons (t := .list a) xs ρ)).get
          (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (x0 : Var Γ _) => Var.succ x0) w0) =
        (Env.cons x ρ).get w0 := by intro _ w0; cases w0 <;> rfl
    exact (wspec_renameM (liftC I E tbl stbl p) hren (hp xs hxs x hx)).2

/-! ## §4A. Guarded `exactX` Bound for `Rp.finish` / `Rp'.finish` (`prefix_XF_le`, `prefix_XF_trackAInv_le`) -/

@[simp] private theorem castExpr_eq_self {S₀ : Sig} {O₀ : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (h : t = t) (e : Expr O₀ Γ t) :
    castExpr h e = e := by
  cases Subsingleton.elim h rfl; rfl

@[simp] private theorem castExpr_pow8_cod {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      ((atomicE2EOps ℓ P C K decT encT).cod
        (liftE2EOp
          (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (.inr (.inr .pow8))))) :
    castExpr
      (liftE2EOp_cod
        (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (.inr (.inr .pow8))).symm e = e :=
  castExpr_eq_self _ e

@[simp] private theorem castExpr_pow8_dom {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (liftTy (Pt := Pt)
        ((e2eOps ℓ P C K decT encT).dom (.inr (.inr .pow8))))) :
    castExpr
      (liftE2EOp_dom
        (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (.inr (.inr .pow8))) e = e :=
  castExpr_eq_self _ e

@[simp] private theorem castExpr_pbytesEq_cod {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (m₁ m₂ : ℕ+) {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      ((atomicE2EOps ℓ P C K decT encT).cod
        (liftE2EOp
          (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (.inl (.pbytesEq m₁ m₂))))) :
    castExpr
      (liftE2EOp_cod
        (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (.inl (.pbytesEq m₁ m₂))).symm e = e :=
  castExpr_eq_self _ e

@[simp] private theorem castExpr_pbytesEq_dom {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (m₁ m₂ : ℕ+) {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (liftTy (Pt := Pt)
        ((e2eOps ℓ P C K decT encT).dom (.inl (.pbytesEq m₁ m₂))))) :
    castExpr
      (liftE2EOp_dom
        (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (.inl (.pbytesEq m₁ m₂))) e = e :=
  castExpr_eq_self _ e

theorem foldrX_zero {α β : Type} (step : α → β → β) :
    ∀ (xs : List α) (z : β), foldrX step (fun _ _ => 0) xs z = 0
  | [], _ => rfl
  | x :: xs, z => by dsimp only [foldrX]; rw [Nat.zero_add, foldrX_zero step xs z]

private theorem pow8_wire_len_le_32 (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .pow8))))).isSome = true)
    (pk : SignalPqxdh.Bytes) (hpk : pk.length ≤ 32) :
    let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag :=
      .inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)
    (BitCodec.encode (⟨g0, pk⟩ : Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
        ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote)).length ≤ 320 := by
  let Bij := prefixWireBij ℓ Pt MP w hw0
  change (BitCodec.encode (Bij.toQ (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)) pk)).length ≤ 320
  have hbij : Bij.toQ (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)) pk =
      Sum.inl (Sum.inl (SignalPqxdh.PrimQuery.pow8 pk)) := rfl
  rw [hbij]
  have hprim : (BitCodec.encode (Sum.inl (Sum.inl (SignalPqxdh.PrimQuery.pow8 pk)) :
      ((MPrimG ℓ Pt + SessG ℓ).Domain))).length =
      2 + (BitCodec.encode (SignalPqxdh.PrimQuery.pow8 pk)).length := by
    change (false :: false :: BitCodec.encode (SignalPqxdh.PrimQuery.pow8 pk)).length = _
    simp only [List.length_cons]
    omega
  rw [hprim]
  delta SignalPqxdh.NativeCodecs.instBitCodecPrimQuery
  simp only [SignalPqxdh.NativeCodecs.enc, List.length_append]
  have htag3 := Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length_le 3
  have hb3 : bits 3 ≤ 3 := by decide
  rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len pk]
  omega

private theorem pow8_raw_len_le {Pt : Type} [BitCodec Pt]
    (ℓ w capM capS : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .pow8))))).isSome = true)
    (pk rawOut : SignalPqxdh.Bytes)
    (hAns : prefixLiftAnsPred ℓ Pt MP w hw0 capM capS
      (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)) pk rawOut) :
    rawOut.length ≤ 14564 := by
  have hShort :
      (false :: false :: (BitCodec.encode (SignalPqxdh.PrimQuery.pow8 pk) ++
        BitCodec.encode rawOut)).length ≤
      (false :: false :: BitCodec.encode (SignalPqxdh.PrimQuery.pow8 pk)).length + 2 ^ 17 :=
    hAns rfl
  simp only [List.length_cons, List.length_append] at hShort
  rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len rawOut] at hShort
  omega

end ESpecComb2

@[expose] def Pow8CodecOK {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] {ℓ w capS : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS) : Prop :=
  (∀ (pk : SignalPqxdh.Bytes), pk.length ≤ 32 →
    qcs.qc.XQ (.inl (.inl ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr _root_.ReductionDsl.AtomicPqxdhOp.pow8))), rfl⟩)) pk + 6 ≤ 460000) ∧
  (∀ (pk rawOut : SignalPqxdh.Bytes),
    qcs.A (.inl (.inl ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr _root_.ReductionDsl.AtomicPqxdhOp.pow8))), rfl⟩)) pk rawOut →
    rawOut.length ≤ 14564)

theorem pow8CodecOK_inst {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) :
    Pow8CodecOK MP hWin (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr) := by
  refine ⟨fun pk hpk32 => ?_, fun pk rawOut hAns =>
    pow8_raw_len_le ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n) MP (hwPos hWin) rfl pk rawOut hAns⟩
  have hXQ := prefixLiftQueryCode_XQ_pow8_all ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
    Pt MP (hwPos hWin) (hwFour hWin) rfl pk
  have hL := pow8_wire_len_le_32 ℓ w Pt MP (hwPos hWin) rfl pk hpk32
  have htd := wordBaseTD_pow17_le_all w
  have hw64 : 64 ≤ w := hWin.1
  have hdiv : 2 ^ 17 / w ≤ 2 ^ 17 / 64 := Nat.div_le_div_left hw64 (by decide)
  dsimp only [prefixLiftQueryCodecSpecInst] at hXQ ⊢
  omega

theorem espec_pow8_32 {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hPow8 : Pow8CodecOK MP hWin qcs)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (pkE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (PB 32))
    (ρ : Env Γ) {Ba : ℕ}
    (hpk : ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      pkE ρ (fun pk => pk.length ≤ 32) Ba) :
    ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr _root_.ReductionDsl.AtomicPqxdhOp.pow8)))) pkE) ρ
      (fun out => out.length ≤ 32) (Ba + 2000000) := by
  refine WSpec.mono
    (espec_op_some (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr _root_.ReductionDsl.AtomicPqxdhOp.pow8)))) rfl hpk
      (Bq := 460000) (Bp := 1540000) hPow8.1 ?_)
    (fun y hy => hy) (by omega)
  intro pk rawOut _ hAns
  have hraw : (rawOut : SignalPqxdh.Bytes).length ≤ 14564 := hPow8.2 pk rawOut hAns
  refine ⟨?_, ?_⟩
  · change ((rawOut : SignalPqxdh.Bytes).take 32).length ≤ 32
    exact List.length_take_le 32 _
  · let rawB : SignalPqxdh.Bytes := rawOut
    have hEqWork : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
        (((modelRawTbl ℓ Pt (SessG ℓ) MP
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr _root_.ReductionDsl.AtomicPqxdhOp.pow8))))).get rfl).post)
        (.cons rawOut (.cons pk .nil)) =
        tightPureOpW ℓ Pt w (.pbytesTakeK 32 32) rawB := by
      change exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
        (pqxdhRawPost ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT .pow8)
        (.cons rawOut (.cons pk .nil)) = _
      dsimp only [pqxdhRawPost, Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2ePbTake, exprWork,
        Expr.eval, Env.get, tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl, tightSiteD, rawB]
      exact Nat.zero_add _
    rw [hEqWork]
    unfold tightPureOpW
    dsimp only [compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, PB]
    have h32 : (32 : ℕ+).val = 32 := rfl
    simp only [h32]
    have htake : (rawB.take 32).length ≤ 32 := List.length_take_le 32 rawB
    have hraw' : rawB.length ≤ 14564 := hraw
    omega

theorem espec_pbytesEq_short {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (m₁ m₂ : ℕ+) {Γ : List (Ty (atomicSig ℓ Pt))}
    (aE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod (PB m₁) (PB m₂)))
    (ρ : Env Γ) {Ba cap : ℕ}
    (ha : ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      aE ρ (fun p => min p.1.length p.2.length ≤ cap) Ba)
    (hcap : cap ≤ 1568) :
    ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (.op (Sum.inl (Sum.inl (AtomicPureOp.pbytesEq m₁ m₂))) aE) ρ (fun _ => True) (Ba + 3500) := by
  refine espec_op_none (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    (Sum.inl (Sum.inl (AtomicPureOp.pbytesEq m₁ m₂))) rfl ha fun p huv => ?_
  rcases p with ⟨u, v⟩
  refine ⟨trivial, ?_⟩
  change blobEqExtra w (BitCodec.encode u).length (BitCodec.encode v).length ≤ 3500
  have hw64 : 64 ≤ w := hWin.1
  have hB := blobEqExtra_pbytes_le w u v
  have hmin : min u.length v.length ≤ 1568 := huv.trans hcap
  have hd : min u.length v.length / w ≤ 1568 / 64 :=
    (Nat.div_le_div_left hw64 (by decide)).trans (Nat.div_le_div_right hmin)
  omega

theorem espec_orE {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S₀ T} {E : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'}
    {A : AnsPred (withOpQ I E tbl stbl)} {W : SiteD O (withOpQ I E tbl stbl)}
    {Γ : List (Ty S₀)} {a b : Expr O Γ .bool} {ρ : Env Γ} {Ba Bb : ℕ}
    (ha : ESpec I E tbl stbl A W a ρ (fun _ => True) Ba)
    (hb : ESpec I E tbl stbl A W b ρ (fun _ => True) Bb) :
    ESpec I E tbl stbl A W (.not (.and (.not a) (.not b))) ρ (fun _ => True) (Ba + Bb) :=
  espec_not (Qa := fun _ => True) (Q := fun _ => True)
    (espec_and (Q := fun _ => True)
      (espec_not (Qa := fun _ => True) (Q := fun _ => True) ha (fun _ _ => trivial))
      (espec_not (Qa := fun _ => True) (Q := fun _ => True) hb (fun _ _ => trivial))
      (fun _ _ _ _ => trivial))
    (fun _ _ => trivial)

private abbrev ESpecE2E {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (ρ : Env Γ) (Q : t.denote → Prop) (B : ℕ) : Prop :=
  ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
    (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs) e ρ Q B

private abbrev E2EExprB (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

section FreshnessPt
variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]

private theorem espec_isHonestUncorruptedPeerSomeE
    (ℓ w nId : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hPow8 : Pow8CodecOK MP hWin qcs)
    {Γ : List (Ty (e2eSig ℓ))}
    (principalsE : E2EExprB ℓ MP Γ
      (.list (.prod .nat e2ePrincipalEntryTy)))
    (pkE : E2EExprB ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_p : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) principalsE) = true)
    (hwk_p : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) principalsE) ρ = 0)
    (hprin : ∀ e ∈ (liftE2EExpr (Pt := Pt)
        principalsE).eval ρ, e.2.2.1.length ≤ 32)
    (hqf_pk : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) pkE) = true)
    (hwk_pk : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) pkE) ρ = 0)
    (hpk : ((liftE2EExpr (Pt := Pt) pkE).eval ρ).length ≤ 32) :
    ESpecE2E ℓ w MP hWin qcs
      (liftE2EExpr (Pt := Pt)
        (isHonestUncorruptedPeerSomeE nId principalsE pkE))
      ρ (fun _ => True) (2010000 * nId + 2010000) := by
  let tPE := liftTy (ℓ := ℓ) (Pt := Pt)
    (.prod .nat e2ePrincipalEntryTy)
  dsimp only [isHonestUncorruptedPeerSomeE, eLet, eCaseOpt, eFind, peIkPk, peCorr,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step, e2eCryptoOp, e2ePureOp]
  simp only [liftE2EExpr, castExpr_pow8_cod, castExpr_pow8_dom, castExpr_pbytesEq_cod]
  dsimp only [liftE2EOp, liftPureOp]
  refine WSpec.mono
    (espec_letE
      (Qx := fun (pp : List tPE.denote × SignalPqxdh.Bytes) =>
        (∀ e ∈ pp.1, e.2.2.1.length ≤ 32) ∧ pp.2.length ≤ 32)
      (Bx := 2000000) (Bb := 2003500 * nId)
      (WSpec.mono
        (espec_pair
          (espec_qFree (Q := fun (xs : List tPE.denote) => ∀ e ∈ xs, e.2.2.1.length ≤ 32)
            (B := 0) _ ρ hqf_p hprin hwk_p.le)
          (espec_pow8_32 ℓ w MP hWin qcs hPow8 _ ρ (Ba := 0)
            (espec_qFree (Q := fun (v : SignalPqxdh.Bytes) => v.length ≤ 32)
              (B := 0) _ ρ hqf_pk hpk hwk_pk.le))
          (fun _ _ h1 h2 => ⟨h1, h2⟩))
        (fun x hx => hx) (by omega))
      (fun pp hpp =>
        WSpec.mono
          (espec_caseOpt
            (Qe := fun _ => True) (Q := fun _ => True) (Be := 2003500 * nId) (B := 0)
            (WSpec.mono
              (espec_findB nId (Ql := fun (xs : List tPE.denote) => ∀ e ∈ xs, e.2.2.1.length ≤ 32)
                (Q := fun _ => True) (Bl := 0) (Bp := 2003500)
                (espec_qFree (B := 0) (.fst (.var .zero)) (.cons pp ρ) rfl hpp.1 le_rfl)
                (fun xs hxs pe hpe =>
                  WSpec.mono
                    (espec_pbytesEq_short ℓ w MP hWin qcs 32 32 _ (.cons pe (.cons pp ρ))
                      (Ba := 0 + (0 + 2000000)) (cap := 32)
                      (espec_pair
                        (espec_qFree (Q := fun (v : SignalPqxdh.Bytes) => v.length ≤ 32)
                          (B := 0) (.snd (.var (.succ .zero))) (.cons pe (.cons pp ρ)) rfl hpp.2 le_rfl)
                        (espec_pow8_32 ℓ w MP hWin qcs hPow8 _ (.cons pe (.cons pp ρ)) (Ba := 0)
                          (espec_qFree (Q := fun (v : SignalPqxdh.Bytes) => v.length ≤ 32)
                            (B := 0) (.fst (.snd (.snd (.var .zero)))) (.cons pe (.cons pp ρ)) rfl
                            (hxs pe (List.mem_of_mem_take hpe)) le_rfl))
                        (fun u _ hu _ => (Nat.min_le_left _ _).trans hu))
                      (by decide))
                    (fun _ _ => trivial) (by omega))
                (fun _ _ => ⟨trivial, fun _ _ => trivial⟩))
              (fun _ _ => trivial) (by omega))
            (fun _ => espec_qFree (B := 0) (.bool false) (.cons pp ρ) rfl trivial le_rfl)
            (fun pe _ => espec_qFree (B := 0) (.not (.snd (.snd (.snd (.snd (.snd (.var .zero)))))))
              (.cons pe (.cons pp ρ)) rfl trivial le_rfl))
          (fun _ _ => trivial) (by omega)))
    (fun _ _ => trivial) (by omega)

private theorem espec_isSpkRevealedE
    (ℓ w nSpk : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hPow8 : Pow8CodecOK MP hWin qcs)
    {Γ : List (Ty (e2eSig ℓ))}
    (spkBundlesE : E2EExprB ℓ MP Γ
      (.list (.prod (.prod .nat .nat)
        e2eSpkBundleEntryTy)))
    (pkE : E2EExprB ℓ MP Γ
      (CryptoVerification.E2E.Costed.PB 32))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_b : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) spkBundlesE) = true)
    (hwk_b : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) spkBundlesE) ρ = 0)
    (hspk : ∀ e ∈ (liftE2EExpr (Pt := Pt)
        spkBundlesE).eval ρ, e.2.2.1.length ≤ 32)
    (hqf_pk : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) pkE) = true)
    (hwk_pk : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) pkE) ρ = 0)
    (hpk : ((liftE2EExpr (Pt := Pt) pkE).eval ρ).length ≤ 32) :
    ESpecE2E ℓ w MP hWin qcs
      (liftE2EExpr (Pt := Pt)
        (isSpkRevealedE nSpk spkBundlesE pkE))
      ρ (fun _ => True) (2010000 * nSpk + 2010000) := by
  let tBE := liftTy (ℓ := ℓ) (Pt := Pt)
    (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)
  dsimp only [isSpkRevealedE, eLet, eAny, beRev, beSpkPk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step, e2eCryptoOp, e2ePureOp]
  simp only [liftE2EExpr, castExpr_pow8_cod, castExpr_pow8_dom, castExpr_pbytesEq_cod]
  dsimp only [liftE2EOp, liftPureOp]
  refine WSpec.mono
    (espec_letE
      (Qx := fun (bp : List tBE.denote × SignalPqxdh.Bytes) =>
        (∀ e ∈ bp.1, e.2.2.1.length ≤ 32) ∧ bp.2.length ≤ 32)
      (Bx := 2000000) (Bb := 2003500 * nSpk)
      (WSpec.mono
        (espec_pair
          (espec_qFree (Q := fun (xs : List tBE.denote) => ∀ e ∈ xs, e.2.2.1.length ≤ 32)
            (B := 0) _ ρ hqf_b hspk hwk_b.le)
          (espec_pow8_32 ℓ w MP hWin qcs hPow8 _ ρ
            (espec_qFree (Q := fun (v : SignalPqxdh.Bytes) => v.length ≤ 32)
              (B := 0) _ ρ hqf_pk hpk hwk_pk.le))
          (fun _ _ h1 h2 => ⟨h1, h2⟩))
        (fun x hx => hx) (by omega))
      (fun bp hbp =>
        WSpec.mono
          (espec_anyB nSpk (Ql := fun (xs : List tBE.denote) => ∀ e ∈ xs, e.2.2.1.length ≤ 32)
            (Bl := 0) (Bp := 2003500)
            (espec_qFree (B := 0) (.fst (.var .zero)) (.cons bp ρ) rfl hbp.1 le_rfl)
            (fun xs hxs be hbe =>
              WSpec.mono
                (espec_and (Q := fun _ => True)
                  (espec_qFree (Q := fun _ => True) (B := 0)
                    (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var .zero))))))))
                    (.cons be (.cons bp ρ)) rfl trivial le_rfl)
                  (espec_pbytesEq_short ℓ w MP hWin qcs 32 32 _ (.cons be (.cons bp ρ)) (cap := 32)
                    (espec_pair
                      (espec_pow8_32 ℓ w MP hWin qcs hPow8 _ (.cons be (.cons bp ρ))
                        (espec_qFree (Q := fun (v : SignalPqxdh.Bytes) => v.length ≤ 32)
                          (B := 0) (.fst (.snd (.snd (.var .zero)))) (.cons be (.cons bp ρ)) rfl
                          (hxs be (List.mem_of_mem_take hbe)) le_rfl))
                      (espec_qFree (Q := fun (v : SignalPqxdh.Bytes) => v.length ≤ 32) (B := 0)
                        (.snd (.var (.succ .zero))) (.cons be (.cons bp ρ)) rfl hbp.2 le_rfl)
                      (fun u _ hu _ => (Nat.min_le_left _ _).trans hu))
                    (by decide))
                  (fun _ _ _ _ => trivial))
                (fun _ _ => trivial) (by omega)))
          (fun _ _ => trivial) (by omega)))
    (fun _ _ => trivial) (by omega)

private theorem espec_optPow8EqE
    (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hPow8 : Pow8CodecOK MP hWin qcs)
    {Γ : List (Ty (e2eSig ℓ))}
    (aE bE : E2EExprB ℓ MP Γ
      (.opt (CryptoVerification.E2E.Costed.PB 32)))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_a : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) aE) = true)
    (hwk_a : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) aE) ρ = 0)
    (ha : ∀ pk ∈ (liftE2EExpr (Pt := Pt) aE).eval ρ,
      pk.length ≤ 32)
    (hqf_b : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) bE) = true)
    (hwk_b : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) bE) ρ = 0)
    (hb : ∀ pk ∈ (liftE2EExpr (Pt := Pt) bE).eval ρ,
      pk.length ≤ 32) :
    ESpecE2E ℓ w MP hWin qcs
      (liftE2EExpr (Pt := Pt)
        (optPow8EqE aE bE))
      ρ (fun _ => True) 4005000 := by
  dsimp only [optPow8EqE, isNoneE, eLet, eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step, e2eCryptoOp, e2ePureOp]
  simp only [liftE2EExpr, castExpr_pow8_cod, castExpr_pow8_dom, castExpr_pbytesEq_cod]
  dsimp only [liftE2EOp, liftPureOp]
  refine WSpec.mono
    (espec_letE
      (Qx := fun (ab : Option SignalPqxdh.Bytes × Option SignalPqxdh.Bytes) =>
        (∀ pk ∈ ab.1, pk.length ≤ 32) ∧ (∀ pk ∈ ab.2, pk.length ≤ 32))
      (Bx := 0) (Bb := 4003500)
      (WSpec.mono
        (espec_pair
          (espec_qFree (Q := fun (o : Option SignalPqxdh.Bytes) => ∀ pk ∈ o, pk.length ≤ 32) (B := 0)
            _ ρ hqf_a ha hwk_a.le)
          (espec_qFree (Q := fun (o : Option SignalPqxdh.Bytes) => ∀ pk ∈ o, pk.length ≤ 32) (B := 0)
            _ ρ hqf_b hb hwk_b.le)
          (fun _ _ h1 h2 => ⟨h1, h2⟩))
        (fun x hx => hx) (by omega))
      (fun ab hab =>
        WSpec.mono
          (espec_caseOpt (Qe := fun (o : Option SignalPqxdh.Bytes) => ∀ pk ∈ o, pk.length ≤ 32)
            (Be := 0) (B := 4003500)
            (espec_qFree (B := 0) (.fst (.var .zero)) (.cons ab ρ) rfl hab.1 le_rfl)
            (fun _ => WSpec.mono
              (espec_qFree (Q := fun _ => True) (B := 0) _ (.cons ab ρ) rfl trivial (by
                rcases ab with ⟨_, _ | _⟩ <;> exact le_rfl))
              (fun _ _ => trivial) (by omega))
            (fun va hva =>
              WSpec.mono
                (espec_caseOpt (Qe := fun (o : Option SignalPqxdh.Bytes) => ∀ pk ∈ o, pk.length ≤ 32)
                  (Be := 0) (B := 4003500)
                  (espec_qFree (B := 0) (.snd (.var (.succ .zero))) (.cons va (.cons ab ρ)) rfl hab.2 le_rfl)
                  (fun _ => WSpec.mono
                    (espec_qFree (Q := fun _ => True) (B := 0) (.bool false) (.cons va (.cons ab ρ)) rfl trivial le_rfl)
                    (fun _ _ => trivial) (by omega))
                  (fun vb hvb =>
                    WSpec.mono
                      (espec_pbytesEq_short ℓ w MP hWin qcs 32 32 _
                        (.cons vb (.cons va (.cons ab ρ))) (cap := 32)
                        (espec_pair
                          (espec_pow8_32 ℓ w MP hWin qcs hPow8 _
                            (.cons vb (.cons va (.cons ab ρ)))
                            (espec_qFree (Q := fun (v : SignalPqxdh.Bytes) => v.length ≤ 32)
                              (B := 0) (.var (.succ .zero)) (.cons vb (.cons va (.cons ab ρ))) rfl
                              (hva va (by simp)) le_rfl))
                          (espec_pow8_32 ℓ w MP hWin qcs hPow8 _
                            (.cons vb (.cons va (.cons ab ρ)))
                            (espec_qFree (Q := fun (v : SignalPqxdh.Bytes) => v.length ≤ 32)
                              (B := 0) (.var .zero) (.cons vb (.cons va (.cons ab ρ))) rfl
                              (hvb vb (by simp)) le_rfl))
                          (fun u _ hu _ => (Nat.min_le_left _ _).trans hu))
                        (by decide))
                      (fun _ _ => trivial) (by omega)))
                (fun _ _ => trivial) (by omega)))
          (fun _ _ => trivial) (by omega)))
    (fun _ _ => trivial) (by omega)

private theorem espec_keyIndPartnerE
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hPow8 : Pow8CodecOK MP hWin qcs)
    {Γ : List (Ty (e2eSig ℓ))}
    (sE : E2EExprB ℓ MP Γ
      (e2eInitiatorEntryTy ℓ S))
    (rE : E2EExprB ℓ MP Γ
      (e2eRespEntryTy ℓ S))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_s : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) sE) = true)
    (hwk_s : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) sE) ρ = 0)
    (hs : InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt)
      ((liftE2EExpr (Pt := Pt) sE).eval ρ))
    (hqf_r : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) rE) = true)
    (hwk_r : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) rE) ρ = 0)
    (hr : RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt)
      ((liftE2EExpr (Pt := Pt) rE).eval ρ)) :
    ESpecE2E ℓ w MP hWin qcs
      (liftE2EExpr (Pt := Pt)
        (keyIndPartnerE sE rE))
      ρ (fun _ => True) 16050000 := by
  let tIE := liftTy (ℓ := ℓ) (Pt := Pt) (e2eInitiatorEntryTy ℓ S)
  let tRE := liftTy (ℓ := ℓ) (Pt := Pt) (e2eRespEntryTy ℓ S)
  dsimp only [keyIndPartnerE, eLet, ieHdr, iePeerIk, iePeerSpk, iePeerOpk, iePeerPq, reHdr, reIk,
    reSpk, reOpk, rePq, hdrIkA, hdrEkA, hdrKemCt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, e2eCryptoOp, e2ePureOp]
  simp only [liftE2EExpr, castExpr_pow8_cod, castExpr_pow8_dom, castExpr_pbytesEq_cod]
  dsimp only [liftE2EOp, liftPureOp]
  refine WSpec.mono
    (espec_letE
      (Qx := fun (sr : tIE.denote × tRE.denote) =>
        InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) sr.1 ∧
        RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) sr.2)
      (Bx := 0) (Bb := 16040000)
      (WSpec.mono
        (espec_pair
          (espec_qFree (Q := fun v => InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) v) (B := 0) _ ρ hqf_s hs hwk_s.le)
          (espec_qFree (Q := fun v => RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) v) (B := 0) _ ρ hqf_r hr hwk_r.le)
          (fun _ _ h1 h2 => ⟨h1, h2⟩))
        (fun x hx => hx) (by omega))
      (fun sr ⟨hsr1, hsr2⟩ =>
        let qf32 : ∀ (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (tIE.prod tRE ::
              liftCtx (Pt := Pt) Γ)
            (PB 32)),
            qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true →
            (e.eval (.cons sr ρ)).length ≤ 32 →
            exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f e (.cons sr ρ) ≤ 0 →
            ESpecE2E ℓ w MP hWin qcs
              e (.cons sr ρ) (fun (v : SignalPqxdh.Bytes) => v.length ≤ 32) 0 :=
          fun e h1 h2 h3 => espec_qFree (B := 0) e (.cons sr ρ) h1 h2 h3
        let qfPair : ∀ {k : ℕ+}
            (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
              (tIE.prod tRE ::
                liftCtx (Pt := Pt) Γ)
              ((PB k).prod (PB k))) (cap : ℕ),
            qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true →
            min (e.eval (.cons sr ρ)).1.length (e.eval (.cons sr ρ)).2.length ≤ cap →
            exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f e (.cons sr ρ) ≤ 0 →
            ESpecE2E ℓ w MP hWin qcs
              e (.cons sr ρ)
              (fun (p : SignalPqxdh.Bytes × SignalPqxdh.Bytes) => min p.1.length p.2.length ≤ cap) 0 :=
          fun e _ h1 h2 h3 => espec_qFree (B := 0) e (.cons sr ρ) h1 h2 h3
        WSpec.mono
          (espec_and (Q := fun _ => True)
            (espec_and (Q := fun _ => True)
              (espec_and (Q := fun _ => True)
                (espec_and (Q := fun _ => True)
                  (espec_and (Q := fun _ => True)
                    (espec_and (Q := fun _ => True)
                      (espec_pbytesEq_short ℓ w MP hWin qcs 32 32 _ (.cons sr ρ)
                        (Ba := (0 + 2000000) + (0 + 2000000)) (cap := 32)
                        (espec_pair
                          (espec_pow8_32 ℓ w MP hWin qcs hPow8 _ (.cons sr ρ) (Ba := 0)
                            (qf32 _ rfl hsr1.2.2.2.2.2.2.1 le_rfl))
                          (espec_pow8_32 ℓ w MP hWin qcs hPow8 _ (.cons sr ρ) (Ba := 0)
                            (qf32 _ rfl hsr2.2.2.2.2.1.1 le_rfl))
                          (fun u _ hu _ => (Nat.min_le_left _ _).trans hu))
                        (by decide))
                      (espec_pbytesEq_short ℓ w MP hWin qcs 32 32 _ (.cons sr ρ)
                        (Ba := (0 + 2000000) + (0 + 2000000)) (cap := 32)
                        (espec_pair
                          (espec_pow8_32 ℓ w MP hWin qcs hPow8 _ (.cons sr ρ) (Ba := 0)
                            (qf32 _ rfl hsr1.1 le_rfl))
                          (espec_pow8_32 ℓ w MP hWin qcs hPow8 _ (.cons sr ρ) (Ba := 0)
                            (qf32 _ rfl hsr2.1 le_rfl))
                          (fun u _ hu _ => (Nat.min_le_left _ _).trans hu))
                        (by decide))
                      (fun _ _ _ _ => trivial))
                    (espec_pbytesEq_short ℓ w MP hWin qcs 32 32 _ (.cons sr ρ)
                      (Ba := (0 + 2000000) + (0 + 2000000)) (cap := 32)
                      (espec_pair
                        (espec_pow8_32 ℓ w MP hWin qcs hPow8 _ (.cons sr ρ) (Ba := 0)
                          (qf32 _ rfl hsr1.2.1 le_rfl))
                        (espec_pow8_32 ℓ w MP hWin qcs hPow8 _ (.cons sr ρ) (Ba := 0)
                          (qf32 _ rfl hsr2.2.1 le_rfl))
                        (fun u _ hu _ => (Nat.min_le_left _ _).trans hu))
                      (by decide))
                    (fun _ _ _ _ => trivial))
                  (espec_optPow8EqE ℓ w MP hWin qcs hPow8
                    (iePeerOpk (.fst (.var .zero)))
                    (reOpk (.snd (.var .zero)))
                    (Γ := (e2eInitiatorEntryTy ℓ S).prod
                      (e2eRespEntryTy ℓ S) :: Γ)
                    (.cons sr ρ) rfl rfl hsr1.2.2.1 rfl rfl hsr2.2.2.1)
                  (fun _ _ _ _ => trivial))
                (espec_pbytesEq_short ℓ w MP hWin qcs 32 32 _ (.cons sr ρ) (Ba := 0) (cap := 32)
                  (qfPair _ 32 rfl ((Nat.min_le_left _ _).trans hsr1.2.2.2.2.2.2.2.1) le_rfl)
                  (by decide))
                (fun _ _ _ _ => trivial))
              (espec_pbytesEq_short ℓ w MP hWin qcs 1568 1568 _ (.cons sr ρ) (Ba := 0) (cap := 1568)
                (qfPair _ 1568 rfl ((Nat.min_le_right _ _).trans hsr2.2.2.2.1) le_rfl)
                le_rfl)
              (fun _ _ _ _ => trivial))
            (espec_pbytesEq_short ℓ w MP hWin qcs 1568 1568 _ (.cons sr ρ) (Ba := 0) (cap := 1568)
              (qfPair _ 1568 rfl ((Nat.min_le_left _ _).trans hsr1.2.2.2.2.2.2.2.2) le_rfl)
              le_rfl)
            (fun _ _ _ _ => trivial))
          (fun _ _ => trivial) (by omega)))
    (fun _ _ => trivial) (by omega)

end FreshnessPt

private theorem foldr_ieTested_mem {S : Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (ρ0 : Env (liftTy (Pt := Pt)
      (e2eKeyIndStateTy ℓ S) :: Γ))
    (fStep : Expr O
      (liftTy (Pt := Pt) (e2eInitiatorEntryTy ℓ S) ::
        .list (liftTy (Pt := Pt) (e2eInitiatorEntryTy ℓ S)) ::
        liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S) :: Γ)
      (.list (liftTy (Pt := Pt) (e2eInitiatorEntryTy ℓ S))))
    (hf : ∀ x acc, fStep.eval (.cons x (.cons acc ρ0)) = x :: acc ∨
      fStep.eval (.cons x (.cons acc ρ0)) = acc) :
    ∀ (xs : List (liftTy (Pt := Pt)
        (e2eInitiatorEntryTy ℓ S)).denote)
      (P : _ → Prop),
      (∀ z ∈ xs, P z) →
      ∀ y ∈ xs.foldr (fun x acc => fStep.eval (.cons x (.cons acc ρ0))) [], P y := by
  intro xs
  induction xs with
  | nil => intro _ _ y hy; nomatch hy
  | cons x₀ xs ih =>
      intro P hxs y hy
      dsimp only [List.foldr] at hy
      have ih0 := ih P (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
      rcases hf x₀ (xs.foldr (fun x' acc => fStep.eval (.cons x' (.cons acc ρ0))) []) with h1 | h2
      · rw [h1] at hy
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact hxs y (by simp)
        · exact ih0 y hy'
      · rw [h2] at hy; exact ih0 y hy

section FreshnessPt
variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]

private theorem espec_keyIndInitCorrClauseE
    (S : Setup) (ℓ w nId nSpk : ℕ)
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hPow8 : Pow8CodecOK MP hWin qcs)
    {Γ : List (Ty (e2eSig ℓ))}
    (principalsE : E2EExprB ℓ MP Γ
      (.list (.prod .nat e2ePrincipalEntryTy)))
    (spkBundlesE : E2EExprB ℓ MP Γ
      (.list (.prod (.prod .nat .nat)
        e2eSpkBundleEntryTy)))
    (sE : E2EExprB ℓ MP Γ
      (e2eInitiatorEntryTy ℓ S))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_p : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) principalsE) = true)
    (hwk_p : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) principalsE) ρ = 0)
    (hprin : ∀ e ∈ (liftE2EExpr (Pt := Pt)
        principalsE).eval ρ, e.2.2.1.length ≤ 32)
    (hqf_b : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) spkBundlesE) = true)
    (hwk_b : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) spkBundlesE) ρ = 0)
    (hspk : ∀ e ∈ (liftE2EExpr (Pt := Pt)
        spkBundlesE).eval ρ, e.2.2.1.length ≤ 32)
    (hqf_s : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) sE) = true)
    (hwk_s : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) sE) ρ = 0)
    (hs : InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt)
      ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    ESpecE2E ℓ w MP hWin qcs
      (liftE2EExpr (Pt := Pt)
        (keyIndInitCorrClauseE nId nSpk
          principalsE spkBundlesE sE))
      ρ (fun _ => True) (2010000 * nId + 2010000 * nSpk + 4020000) := by
  let τq : Ty (e2eSig ℓ) :=
    (Ty.list (.prod .nat e2ePrincipalEntryTy)).prod
      ((Ty.list (.prod (.prod .nat .nat)
        e2eSpkBundleEntryTy)).prod
        (e2eInitiatorEntryTy ℓ S))
  let tPE := liftTy (ℓ := ℓ) (Pt := Pt)
    (.prod .nat e2ePrincipalEntryTy)
  let tBE := liftTy (ℓ := ℓ) (Pt := Pt)
    (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)
  let tIE := liftTy (ℓ := ℓ) (Pt := Pt)
    (e2eInitiatorEntryTy ℓ S)
  dsimp only [keyIndInitCorrClauseE, orE, eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl]
  change ESpec _ _ _ _ _ _
    (.letE (.pair (liftE2EExpr principalsE)
      (.pair (liftE2EExpr spkBundlesE)
        (liftE2EExpr sE))) _) ρ _ _
  refine WSpec.mono
    (espec_letE
      (Qx := fun (q : List tPE.denote × List tBE.denote × tIE.denote) =>
        (∀ e ∈ q.1, e.2.2.1.length ≤ 32) ∧
        (∀ e ∈ q.2.1, e.2.2.1.length ≤ 32) ∧
        InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) q.2.2)
      (Q := fun _ => True)
      (Bx := 0) (Bb := 2010000 * nId + 2010000 * nSpk + 4020000)
      (espec_qFree (B := 0) _ ρ
        (by simp [qFree, hqf_p, hqf_b, hqf_s])
        ⟨hprin, hspk, hs⟩
        (by simp [exprWork, hwk_p, hwk_b, hwk_s]))
      (fun q ⟨hq1, hq2, hq3⟩ =>
        WSpec.mono
          (espec_and (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
            (espec_qFree (B := 0) _ (.cons q ρ) rfl trivial le_rfl)
            (espec_orE
              (espec_orE
                (espec_isHonestUncorruptedPeerSomeE ℓ w nId MP hWin qcs hPow8
                  (.fst (.var .zero))
                  (iePeerIk (.snd (.snd (.var .zero))))
                  (Γ := τq :: Γ) (.cons q ρ) rfl rfl hq1 rfl rfl hq3.1)
                (WSpec.mono (B' := 2010000 * nSpk + 2010000)
                  (espec_and (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
                    (espec_qFree (B := 0) _ (.cons q ρ) rfl trivial le_rfl)
                    (espec_not (Qa := fun _ => True) (Q := fun _ => True)
                      (espec_isSpkRevealedE ℓ w nSpk MP hWin qcs hPow8
                        (.fst (.snd (.var .zero)))
                        (iePeerSpk
                          (.snd (.snd (.var .zero))))
                        (Γ := τq :: Γ) (.cons q ρ) rfl rfl hq2 rfl rfl hq3.2.1)
                      (fun _ _ => trivial))
                    (fun _ _ _ _ => trivial))
                  (fun _ _ => trivial) (by omega)))
              (espec_qFree (B := 0) _ (.cons q ρ) rfl trivial le_rfl))
            (fun _ _ _ _ => trivial))
          (fun _ _ => trivial) (by omega)))
    (fun _ _ => trivial) (by omega)

private theorem espec_isKeyIndInitStillFreshE
    (S : Setup) (ℓ w nId nSpk nRecv : ℕ)
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hPow8 : Pow8CodecOK MP hWin qcs)
    {Γ : List (Ty (e2eSig ℓ))}
    (principalsE : E2EExprB ℓ MP Γ
      (.list (.prod .nat e2ePrincipalEntryTy)))
    (spkBundlesE : E2EExprB ℓ MP Γ
      (.list (.prod (.prod .nat .nat)
        e2eSpkBundleEntryTy)))
    (respSessionsE : E2EExprB ℓ MP Γ
      (.list (e2eRespEntryTy ℓ S)))
    (sE : E2EExprB ℓ MP Γ
      (e2eInitiatorEntryTy ℓ S))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_p : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) principalsE) = true)
    (hwk_p : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) principalsE) ρ = 0)
    (hprin : ∀ e ∈ (liftE2EExpr (Pt := Pt)
        principalsE).eval ρ, e.2.2.1.length ≤ 32)
    (hqf_b : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) spkBundlesE) = true)
    (hwk_b : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) spkBundlesE) ρ = 0)
    (hspk : ∀ e ∈ (liftE2EExpr (Pt := Pt)
        spkBundlesE).eval ρ, e.2.2.1.length ≤ 32)
    (hqf_r : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) respSessionsE) = true)
    (hwk_r : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) respSessionsE) ρ = 0)
    (hresp : ∀ re ∈ (liftE2EExpr (Pt := Pt)
        respSessionsE).eval ρ, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re)
    (hqf_s : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) sE) = true)
    (hwk_s : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) sE) ρ = 0)
    (hs : InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt)
      ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    ESpecE2E ℓ w MP hWin qcs
      (liftE2EExpr (Pt := Pt)
        (isKeyIndInitStillFreshE nId nSpk nRecv
          principalsE spkBundlesE respSessionsE sE))
      ρ (fun _ => True) (2010000 * nId + 2010000 * nSpk + 16050000 * nRecv + 4020000) := by
  let τp : Ty (e2eSig ℓ) :=
    (Ty.list (.prod .nat e2ePrincipalEntryTy)).prod
      ((Ty.list (.prod (.prod .nat .nat)
        e2eSpkBundleEntryTy)).prod
        ((Ty.list (e2eRespEntryTy ℓ S)).prod
          (e2eInitiatorEntryTy ℓ S)))
  let tPE := liftTy (ℓ := ℓ) (Pt := Pt)
    (.prod .nat e2ePrincipalEntryTy)
  let tBE := liftTy (ℓ := ℓ) (Pt := Pt)
    (.prod (.prod .nat .nat) e2eSpkBundleEntryTy)
  let tIE := liftTy (ℓ := ℓ) (Pt := Pt)
    (e2eInitiatorEntryTy ℓ S)
  let tRE := liftTy (ℓ := ℓ) (Pt := Pt)
    (e2eRespEntryTy ℓ S)
  dsimp only [isKeyIndInitStillFreshE, orE, eLet, eAny, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step]
  change ESpec _ _ _ _ _ _
    (.letE (.pair (liftE2EExpr principalsE)
      (.pair (liftE2EExpr spkBundlesE)
        (.pair (liftE2EExpr respSessionsE)
          (liftE2EExpr sE)))) _) ρ _ _
  refine WSpec.mono
    (espec_letE
      (Qx := fun (p : List tPE.denote × List tBE.denote × List tRE.denote × tIE.denote) =>
        (∀ e ∈ p.1, e.2.2.1.length ≤ 32) ∧
        (∀ e ∈ p.2.1, e.2.2.1.length ≤ 32) ∧
        (∀ re ∈ p.2.2.1, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re) ∧
        InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) p.2.2.2)
      (Q := fun _ => True)
      (Bx := 0)
      (Bb := 2010000 * nId + 2010000 * nSpk + 16050000 * nRecv + 4020000)
      (espec_qFree (B := 0) _ ρ
        (by simp [qFree, hqf_p, hqf_b, hqf_r, hqf_s])
        ⟨hprin, hspk, hresp, hs⟩
        (by simp [exprWork, hwk_p, hwk_b, hwk_r, hwk_s])) ?_)
    (fun _ _ => trivial) (by omega)
  intro p ⟨hp1, hb1, hr1, hie1⟩
  refine WSpec.mono
    (espec_and (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
      (B₁ := 2010000 * nId + 2010000 * nSpk + 4020000)
      (B₂ := 16050000 * nRecv) ?_ ?_ (fun _ _ _ _ => trivial))
    (fun _ _ => trivial) (by omega)
  · refine WSpec.mono
      (espec_and (Q₁ := fun _ => True) (Q₂ := fun _ => True) (Q := fun _ => True)
        (espec_keyIndInitCorrClauseE S ℓ w nId nSpk MP hWin qcs hPow8
          (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.snd (.snd (.snd (.var .zero))))
          (Γ := τp :: Γ) (.cons p ρ) rfl rfl hp1 rfl rfl hb1 rfl rfl hie1)
        (espec_qFree (B := 0) _ (.cons p ρ) rfl trivial le_rfl)
        (fun _ _ _ _ => trivial))
      (fun _ _ => trivial) (by omega)
  · exact espec_not (Qa := fun _ => True) (Q := fun _ => True)
      (WSpec.mono
        (espec_anyB nRecv (Ql := fun (rxs : List tRE.denote) =>
            ∀ re ∈ rxs, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re)
          (Bl := 0) (Bp := 16050000)
          (espec_qFree (B := 0) (.fst (.snd (.snd (.var .zero)))) (.cons p ρ) rfl hr1 le_rfl)
          (fun rxs hrxs re hre =>
            espec_not (Qa := fun _ => True) (Q := fun _ => True)
              (WSpec.mono
                (espec_orE
                  (espec_not (Qa := fun _ => True) (Q := fun _ => True)
                    (espec_keyIndPartnerE S ℓ w MP hWin qcs hPow8
                      (.snd (.snd (.snd (.var (.succ .zero))))) (.var .zero)
                      (Γ := e2eRespEntryTy ℓ S :: τp :: Γ)
                      (.cons re (.cons p ρ))
                      rfl rfl hie1 rfl rfl (hrxs re (List.mem_of_mem_take hre)))
                    (fun _ _ => trivial))
                  (espec_qFree (B := 0) _ (.cons re (.cons p ρ)) rfl trivial le_rfl))
                (fun _ _ => trivial) (by omega))
              (fun _ _ => trivial)))
        (fun _ _ => trivial) (by omega))
      (fun _ _ => trivial)

private theorem espec_testedInitSessionsFreshE
    (S : Setup) (ℓ w nInst nSend nId nSpk nRecv : ℕ)
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    (hPow8 : Pow8CodecOK MP hWin qcs)
    {Γ : List (Ty (e2eSig ℓ))}
    (stE : E2EExprB ℓ MP Γ
      (e2eKeyIndStateTy ℓ S))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_st : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) stE) = true)
    (hwk_st : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (liftE2EExpr (Pt := Pt) stE) ρ = 0)
    (hprin : ∀ e ∈ ((liftE2EExpr (Pt := Pt)
        stE).eval ρ).2.1, e.2.2.1.length ≤ 32)
    (hspk : ∀ e ∈ ((liftE2EExpr (Pt := Pt)
        stE).eval ρ).2.2.1, e.2.2.1.length ≤ 32)
    (hsess : ∀ ie ∈ ((liftE2EExpr (Pt := Pt)
        stE).eval ρ).2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie)
    (hresp : ∀ re ∈ ((liftE2EExpr (Pt := Pt)
        stE).eval ρ).2.2.2.2.2.1, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re) :
    ESpecE2E ℓ w MP hWin qcs
      (liftE2EExpr (Pt := Pt)
        (testedInitSessionsFreshE
          nInst nSend nId nSpk nRecv stE))
      ρ (fun _ => True)
      (nInst * (2010000 * nId + 2010000 * nSpk + 16050000 * nRecv + 4020000)) := by
  let τST := e2eKeyIndStateTy ℓ S
  let τIE := e2eInitiatorEntryTy ℓ S
  let tST := liftTy (ℓ := ℓ) (Pt := Pt) τST
  let tIE := liftTy (ℓ := ℓ) (Pt := Pt) τIE
  dsimp only [testedInitSessionsFreshE, eLet, eAny, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step]
  change ESpec _ _ _ _ _ _
    (.letE (liftE2EExpr stE) _) ρ _ _
  refine WSpec.mono
    (espec_letE
      (Qx := fun (st : tST.denote) =>
        (∀ e ∈ st.2.1, e.2.2.1.length ≤ 32) ∧
        (∀ e ∈ st.2.2.1, e.2.2.1.length ≤ 32) ∧
        (∀ ie ∈ st.2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie) ∧
        (∀ re ∈ st.2.2.2.2.2.1, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re))
      (Q := fun _ => True)
      (Bx := 0) (Bb := nInst * (2010000 * nId + 2010000 * nSpk + 16050000 * nRecv + 4020000))
      (espec_qFree (B := 0) _ ρ hqf_st ⟨hprin, hspk, hsess, hresp⟩ hwk_st.le)
      (fun st ⟨hp, hb, hs, hr⟩ => by
        refine espec_not (Qa := fun _ => True) (Q := fun _ => True) ?_ (fun _ _ => trivial)
        refine WSpec.mono
          (espec_anyB nInst (Ql := fun (xs : List tIE.denote) =>
              ∀ ie ∈ xs, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie)
            (Bl := 0)
            (Bp := 2010000 * nId + 2010000 * nSpk + 16050000 * nRecv + 4020000) ?_ ?_)
          (fun _ _ => trivial) (by omega)
        · refine espec_qFree (B := 0) _ (.cons st ρ) rfl ?_ ?_
          · intro ie hie
            refine foldr_ieTested_mem (.cons st ρ) _ (fun x acc => ?_)
              (st.2.2.2.2.1.take nSend) (InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt))
              (fun z hz => hs z (List.mem_of_mem_take hz)) ie hie
            simp only [ieTested, liftE2EExpr, Expr.v0, Expr.v1, Expr.eval, Env.get, liftVar]
            split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
          · simp only [stSess,
              ieTested,
              liftE2EExpr,
              Expr.v0, Expr.v1, exprWork, Nat.zero_add, Nat.add_zero, max_self]
            exact (foldrX_zero _ _ _).le
        · intro xs hxs ie hie
          exact espec_not (Qa := fun _ => True) (Q := fun _ => True)
            (espec_isKeyIndInitStillFreshE S ℓ w nId nSpk nRecv MP hWin qcs hPow8
              (stPrin (.var (.succ .zero)))
              (stSpk (.var (.succ .zero)))
              (stResp (.var (.succ .zero)))
              (.var .zero)
              (Γ := τIE :: τST :: Γ)
              (.cons ie (.cons st ρ))
              rfl rfl hp rfl rfl hb rfl rfl hr rfl rfl
              (hxs ie (List.mem_of_mem_take hie)))
            (fun _ _ => trivial)))
    (fun _ _ => trivial) (by omega)

end FreshnessPt

private theorem exprWork_drvWonE_eq_zero {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt}
    {encT : Pt → PublicKey}
    (opX : (o : (atomicE2EOps ℓ P C K decT encT).Op) →
      ((atomicE2EOps ℓ P C K decT encT).dom o).denote → ℕ)
    (nInst : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ
      (e2eDrvStateTy S ℓ))
    (bE : Expr (e2eOps ℓ P C K decT encT) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hσ : exprWork opX (liftE2EExpr (Pt := Pt) σE) ρ = 0)
    (hb : exprWork opX (liftE2EExpr (Pt := Pt) bE) ρ = 0) :
    exprWork opX
      (liftE2EExpr (Pt := Pt)
        (drvWonE nInst σE bE)) ρ = 0 := by
  dsimp only [drvWonE, boolEqE, gsB, gsWin, drvInsts, miGs, eLet, eAny, eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step, liftE2EExpr, exprWork]
  rw [hσ, hb, Nat.zero_add, Nat.zero_add, Nat.zero_add]
  refine Nat.eq_zero_of_le_zero ((loopX_le_mul_of_mem nInst _ _ 0 fun d _ => ?_).trans (by simp))
  rcases d with ⟨_, _, _, _, _, _ | _⟩ <;> exact le_rfl

private theorem qFree_drvWonE {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt}
    {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (atomicE2EOps ℓ (Pt := Pt) P C K decT encT) T')
    (nInst : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ
      (e2eDrvStateTy S ℓ))
    (bE : Expr (e2eOps ℓ P C K decT encT) Γ .bool)
    (hσ : qFree tbl (liftE2EExpr (Pt := Pt) σE) = true)
    (hb : qFree tbl (liftE2EExpr (Pt := Pt) bE) = true) :
    qFree tbl
      (liftE2EExpr (Pt := Pt)
        (drvWonE nInst σE bE)) = true := by
  simp [drvWonE, boolEqE, gsB, gsWin, drvInsts, miGs, eLet, eAny, eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, liftE2EExpr, qFree, hσ, hb]

private theorem xf_budget_arith (nInst nId nSpk nRecv W : ℕ) (hW : 1024 ≤ W) :
    nInst * (2010000 * nId + 2010000 * nSpk + 16050000 * nRecv + 4020000) + 6 ≤
      2000 * (W + 2 ^ 13 * nInst * (nId + nSpk + nRecv + 1)) := by
  have hIn : 2010000 * nId + 2010000 * nSpk + 16050000 * nRecv + 4020000 ≤
      16384000 * (nId + nSpk + nRecv + 1) := by omega
  nlinarith

/-- Core `exactX` bound (`cXF = 2000`) on `Rp.finish` from the 4 PQXDH table short-key predicates
alone (`stPrin` `ikPk ≤ 32`, `stSpk` `spkPk ≤ 32`, `stSess` `InitEntryShort`, `stResp` `RespEntryShort`). -/
theorem prefix_XF_of_tables_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hPrin : ∀ e ∈ s.1.2.2.2.2.2.1.2.1, e.2.2.1.length ≤ 32)
    (hSpk : ∀ e ∈ s.1.2.2.2.2.2.1.2.2.1, e.2.2.1.length ≤ 32)
    (hSess : ∀ ie ∈ s.1.2.2.2.2.2.1.2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie)
    (hResp : ∀ re ∈ s.1.2.2.2.2.2.1.2.2.2.2.2.1, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re)
    (bOut y : Bool) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    exactX qcs.A E EC Rp.finish (.cons s (.cons bOut (.cons y .nil))) ≤
      2000 * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
                 (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ) := by
  intro qcs E EC Rp
  have hPow8 : Pow8CodecOK MP hWin qcs :=
    pow8CodecOK_inst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
  have hAct := (haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP qep w (hwPos hWin)
    b qStart qDR qInst k).finish
  have hEx := exactX_le_dynX_tight qep w n MP hWin hLaw hPtW hP hSpqr Rp.finish hAct
    (.cons s (.cons bOut (.cons y .nil)))
  have hPh := dynX_liftPureRed2_finish S ℓ w MP (hwPos hWin) qcs
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k) (.cons s (.cons bOut (.cons y .nil)))
  refine hEx.trans (hPh.le.trans ?_)
  let b_on := onlineClampedBudget b
  let nId := min b_on.q_total S.N_id
  let nSpk := min b_on.q_total S.N_spk_tot
  let nSend := min b_on.q_total S.N_send_tot
  let nRecv := min b_on.q_total S.N_recv_tot
  let nInst := min qStart nSend
  let B_fresh := nInst * (2010000 * nId + 2010000 * nSpk + 16050000 * nRecv + 4020000)
  suffices hCS : CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).prefixRed k).finish)
      (.cons s (.cons bOut (.cons y .nil))) (fun _ => True) (B_fresh + 6) by
    refine hCS.2.trans ?_
    have hOnBase : B_fresh + 6 ≤ 2000 * bhE2ECostBudget S b_on qStart qDR qInst qep ℓ := by
      rw [Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.bhE2ECostBudget_eq_factors]
      have h1 : 1 ≤ Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.e2ePerStepWeightedFactor
          S b_on qStart qInst qep ℓ := by
        unfold Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.e2ePerStepWeightedFactor
        omega
      have h2 : 1024 ≤ 2 ^ 10 * (b_on.q_total + qStart + qDR + 1) *
          Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.e2ePerStepWeightedFactor
            S b_on qStart qInst qep ℓ := by nlinarith
      unfold Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.e2eFreshScanInnerFactor
      exact xf_budget_arith nInst nId nSpk nRecv _ h2
    have hByKind : bhE2ECostBudget S b_on qStart qDR qInst qep ℓ ≤
        bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
      change _ ≤ CryptoVerification.E2E.bhE2ECostBudgetByKind S b qStart qDR qInst qep ℓ
      rw [Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.bhE2ECostBudgetByKind_eq_online_add_roTable]
      exact Nat.le_add_right _ _
    have hMono : bhE2ECostBudget S b_on qStart qDR qInst qep ℓ ≤
        bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ :=
      Computational.Proofs.E2E.Dsl.CompositionHaltedRedsCost.bhE2ECostBudget_online_le_min S b
        qStart qDR qInst qep ℓ
    exact hOnBase.trans (Nat.mul_le_mul_left 2000 (le_min hByKind hMono))
  have hFinDef : ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        b qStart qDR qInst).prefixRed k).finish =
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.finishPrefixHaltedClampedC b_on qStart
        (.fst .v0) .v1 .v2 := rfl
  rw [hFinDef]
  dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.finishPrefixHaltedClampedC]
  refine WSpec.mono
    (cspec_lift1Comp (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
      (.pair (.fst .v0) (.pair .v1 .v2))
      (finishPrefixClampedC
        (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) qStart b_on.q_total
        (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero))))
      (.cons s (.cons bOut (.cons y .nil)))
      (Qa := fun v0 => v0 = (s.1, (bOut, y))) (Q := fun _ => True) (Ba := 0) (Bb := B_fresh + 6)
      (espec_qFree (B := 0) _ _ rfl rfl (Nat.zero_le _))
      fun v0 hv0 => ?_)
    (fun _ _ => trivial) (by omega)
  subst hv0
  let τarg : Ty (e2eSig ℓ) :=
    .prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)
  let ρf0 : Env (liftCtx
      (Pt := Pt) [τarg]) :=
    .cons (s.1, (bOut, y)) .nil
  let ρf : Env (liftCtx
      (Pt := Pt) [τarg, τarg]) :=
    .cons (s.1, (bOut, y)) ρf0
  dsimp only [finishPrefixClampedC, liftSessionComp, castComp, liftSamp, reSampC]
  refine WSpec.mono
    (cspec_bind (Qa := fun v1 => v1 = (s.1, (bOut, y))) (Q := fun _ => True) (Bc := 0) (Bk := B_fresh + 6)
      (cspec_ret (espec_qFree (B := 0) _ ρf0 rfl rfl (Nat.zero_le _))) fun v1 hv1 => ?_)
    (fun _ _ => trivial) (by omega)
  subst hv1
  refine WSpec.mono
    (cspec_ite (Qb := fun _ => True) (Q := fun _ => True) (Bb := 0) (B := B_fresh + 6)
      (espec_qFree (B := 0) _ ρf rfl trivial (Nat.zero_le _))
      (fun _ => WSpec.mono
        (cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ ρf rfl trivial (Nat.zero_le _)))
        (fun _ _ => trivial) (by omega))
      (fun _ =>
        cspec_ite (Qb := fun _ => True) (Q := fun _ => True) (Bb := B_fresh) (B := 6)
          (espec_not (Qa := fun _ => True) (Q := fun _ => True)
            (espec_testedInitSessionsFreshE S ℓ w nInst nSend nId nSpk nRecv MP hWin
              qcs hPow8
              (drvSt (.fst .v0))
              (Γ := [τarg, τarg]) ρf rfl rfl
              hPrin hSpk hSess hResp)
            (fun _ _ => trivial))
          (fun _ => WSpec.mono
            (cspec_bind (Qa := fun _ => True) (Q := fun _ => True) (Bc := 6) (Bk := 0)
              (WSpec.mono
                (cspec_sample_noStbl
                  (I := e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin))
                  (E := modelE ℓ Pt (SessG ℓ))
                  (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP)
                  (A := fun g x y => qcs.A (.inl g) x y)
                  (W := tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
                  _root_.ReductionDsl.UniformSamplerTag.bool
                  (Qe := fun _ => True) (Q := fun _ => True) (Be := 0) (Bs := 6)
                  (espec_qFree (B := 0) _ ρf
                    (by rw [castExpr_eq_self]; rfl) trivial
                    (Nat.zero_le _))
                  (fun _ _ => ⟨by dsimp only [tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl, tightSiteD]; exact le_rfl, fun _ _ => trivial⟩))
                (fun _ _ => trivial) (by omega))
              (fun bRnd _ => cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ (.cons bRnd ρf) rfl trivial (Nat.zero_le _))))
            (fun _ _ => trivial) (by omega))
          (fun _ =>
            have hqfT := qFree_drvWonE (Pt := Pt) (modelRawTbl ℓ Pt (SessG ℓ) MP) nInst
              (Γ := [τarg, τarg]) (.fst (.var .zero)) (.bool true) rfl rfl
            have hqfF := qFree_drvWonE (Pt := Pt) (modelRawTbl ℓ Pt (SessG ℓ) MP) nInst
              (Γ := [τarg, τarg]) (.fst (.var .zero)) (.bool false) rfl rfl
            have hwkT := exprWork_drvWonE_eq_zero (Pt := Pt)
              (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f nInst
              (Γ := [τarg, τarg]) (.fst (.var .zero)) (.bool true) ρf rfl rfl
            have hwkF := exprWork_drvWonE_eq_zero (Pt := Pt)
              (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f nInst
              (Γ := [τarg, τarg]) (.fst (.var .zero)) (.bool false) ρf rfl rfl
            WSpec.mono
              (cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ ρf
                (by
                  dsimp only [boolXorE, liftE2EExpr, Expr.v0, qFree]
                  exact Bool.and_eq_true_iff.2 ⟨hqfT, hqfF⟩)
                trivial
                (by
                  dsimp only [boolXorE, liftE2EExpr, Expr.v0, exprWork]
                  rw [hwkT, hwkF]; exact le_rfl)))
              (fun _ _ => trivial) (by omega))))
    (fun _ _ => trivial) (by omega)

/-- **Guarded `exactX` bound (`cXF = 2000`) on `Rp.finish` and `Rp'.finish`** directly under
`PrefixTrackAInv S ℓ b qStart s` (supplying `PrefixTrackAObligations.hxF_fin`). -/
theorem prefix_XF_trackAInv_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (_hS : SetupFits32 S) (_hnMin : modelWireMin ≤ n)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hs : PrefixTrackAInv S ℓ b qStart s)
    (bOut y : Bool) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    exactX qcs.A E EC Rp.finish (.cons s (.cons bOut (.cons y .nil))) ≤
      2000 * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
                 (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ) ∧
    exactX qcs.A E EC Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤
      2000 * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
                 (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ) :=
  let h := prefix_XF_of_tables_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qDR qInst k s
    hs.1.2.1.1.1 hs.1.2.1.1.2.1 hs.2.stSess_short hs.2.stResp_short bOut y
  ⟨h, h⟩

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds
