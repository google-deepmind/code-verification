/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`PrefixHeadroom`, `prefixReachShp`, etc. in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp
-- proof-setup: allow-public-import (`MPrimGuardOn`, `PSuppNF`, `PrefixStateSem`, `KindGsInv`, `lowerPrefixC`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
-- proof-setup: allow-public-import (`compFitsW` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Spec
-- proof-setup: allow-public-import (`sEnc` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
-- proof-setup: allow-public-import (`gsShpK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`prefixQTot` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.LocalSessionStep
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChArmClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartCert
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepFilterKEOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepKEOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepTagFilter
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtLe
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrNegInitQryWitness
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpCh
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpCr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpFin
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpGlue
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpIj
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpInl
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpRecvTail
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrGs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Local DR Session Step Word-Fit & Walker Shape for `#67` (`HaltedPrefixReachSOKDDr`, Track A)

Untrusted, proofs only (`Computational/Proofs/`, `0` `sorry`, `std3` axioms only, no option
raises). Supplies the missing local halted DR session step (`haltedStepLocalSmGenC`) for Track A:

1. **Query-Free `compFitsW` Interface Swap (§1):**
   * Transports `compFitsW` across `SameOpComp` from `lowerKindC` (under `compKindAnsPred ... capK`)
     to `lowerPrefixC` under any `A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)` with
     `MPrimGuardOn A`.
2. **Direct `KCOK` → `compFitsW` for `haltedStepLocalSmGenC` (§2):**
   * Reuses `#66`'s closed `trArmKCOK_17_cap17`, `chArmKCOK17`, `recvTailKCOK_xq17`,
     `spqrQryOK_negInit_xq17_sharp`, and `prep`/`track`/`fin` `KEOK` leaves directly over
     `MP : ModelPrimArgs ℓ Pt` (no `ModelPrimBundle`, no `DecidableEq Pt` or `SampleableType Pt`
     binders on exported theorems), exporting `haltedStepLocalSmGenC_prefix_compFitsW`.
3. **Walker Shape `Sat (prefixReachShp S ℓ nIO (u + 1))` (§3):**
   * Combines `#66`'s `trArmShp`/`chArmShp`/`recvTailShp_full` at `k := 4 * u + 4` with a direct
     5-arm `GsListLenLe (2 * u) → GsListLenLe (2 * (u + 1))` list-length walk and `2 * u` tracker
     shape walk (`finishHaltedSendBody_shShp`, `kemOnDeliverPost_tailShp`, `sat_kindSessHShp_succ`)
     to export `haltedStepLocalSmGenC_prefixReachShp`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDDr

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWordWindow ShortAnsAt)
open _root_.SignalPqxdh (QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open CryptoVerification.E2E (bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetSplit)
open CryptoVerification.E2E.Abstract (sessionAnsSlack sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicE2EOps atomicPureOps atomicSig
  e2eKeyIndTargetIface e2eSessionTargetIface foldML iterM)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC drDlArmC drIjArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eAfterCorrAllowedE
  e2eDeleteE e2eEpMgmtE e2eGsChall e2eGsComp e2eGsCorrs e2eGsLeaks e2eGsMk e2eGsSetWin e2eGsTrans
  e2eGsTy e2eLeakE e2eRecordE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (atomicListSetE liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (finishLocalSmE2EE finishLocalSmInTy
  prepLocalSmE2EE prepLocalSmInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (crCoreUnlifted dlCoreUnlifted
  e2eDlArgT e2eR1T e2eR2T e2eR3T e2eTTop gsAtomicTy haltedDrCrArmC haltedDrDlArmC haltedDrIjArmC
  haltedDrRecvTailC ijCoreUnlifted runLiftedCrCore runLiftedDlCore runLiftedIjCore wk5Ren wk6Ren)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrChArmC
  haltedDrTrArmC sendJoinedTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC drTrSendStageC
  e2eChInTy e2eTrInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (honestWireEntryT sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castComp)
open Computational.Proofs.E2E.Dsl.LocalSessionStep (drvInstCleanDrvStateE)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (emptySmRespE isBobAcceptSmRespE listGetOptE
  listSetE setInstMetaAcceptE)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget
  onlineClampedBudget_q_total_le)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVal
  liftVar)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred e2eOpGuardCap)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChArmClose (chArmKCOK17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (GsWFW ShTrackWF
  get_wk6Ren)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepFilterKEOK (SmQCtLe filterB
  filterLocalSmQuery_lift_keok smQCtLe_of_qenc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepKEOK (noop_keok prepB
  prepOuterB qenc_idx_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef (GsTransWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmInst (negInitBudget17
  recvTailKCOK_xq17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep (RecvTailCtLe stepQepC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack (getOpt_keok
  initTrackZero_keok trackK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF KSuppNF kSupp_of_nf)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (isStruct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepTagFilter
  (tag_recvTailCtLe_of_prep_inr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
  (exprFitsW_pureifyExpr exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtLe (recvTail_ctLe_of_qenc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindC pureifyComp
  pureifyExpr rkPureOpW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KEOK compKindQueryCode17
  kindSessHShp kindSessHShp_le kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrNegInitQryWitness
  (spqrQryOK_negInit_xq17_sharp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpCh (chArmShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpCr (sat_kindSessHShp_succ)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpDl (kemOnDeliverPost_tailShp
  kemTailShp_mono sat_kindSessHShp_of_tail_and_wf)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpFin (appLiftPrep_inr_meta_mem
  atomicListSetE_sub finish_eval_facts)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpGlue (SessArmOK StepShpPre
  armShpIn_of_stepArmPre trackE_shp_step)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpInl
  (prepLocalSmE2EE_eval_inl_st)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpRecvTail (recvTailShp_full)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrGs (trArmShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpTrSh
  (finishHaltedSendBody_shShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO StepArmPre armCtx finRetE
  inlRetE nInstOf prepE stOps stepCtx stepGenC_KSuppNF_of_arms stepOutT tagE topE topT trackE trkCtx
  stepArmPre_cons)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmClose (trArmKCOK_17_cap17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK (prefixQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (compFitsW_compUnInl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp (PrefixHeadroom)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (PSuppNF lowerPrefixOpC
  prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixStateSem
  prefixDrvWalkShp prefixDrvWalkShp_le prefixReachShp prefixReachShp_le prefixSessHWalkShp
  prefixUniformShp prefixUniformShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (liftVal_unliftVal unliftVal
  MPrimGuardOn SameKeySessNoQ SameOpComp gsupp_sameOpComp_subset haltedStepLocalSm_prefixSmSem
  kindOpIface pSuppNF_of_kSuppNF_sameKeySessNoQ sameKeySessNoQ_haltedStepLocalSmGenC
  sameOpComp_lower_of_sameKeySessNoQ)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (prefixLiftIface)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl compFitsW_inlR_iff
  mem_gsupp_bind_iff)

/-! ## §1. `compFitsW` Transfer Across `SameOpComp` (`lowerKindC` → `lowerPrefixC`) -/

section CompFitsWTransfer

private theorem shortAnsAt_sum_inl_iff {ιP ι₁ ι₂ : Type}
    {P : OracleSpec ιP} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec P.Domain] [BitCodec W₁.Domain] [BitCodec W₂.Domain]
    [BitCodec (Σ q : P.Domain, P.Range q)]
    [BitCodec (Σ q : W₁.Domain, W₁.Range q)]
    [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    (C : ℕ) (pq : P.Domain) (r : P.Range pq) :
    ShortAnsAt (P + W₁) (fun _ => C) (.inl pq) r ↔
      ShortAnsAt (P + W₂) (fun _ => C) (.inl pq) r := by
  unfold ShortAnsAt
  dsimp only
  change (false :: BitCodec.encode (⟨pq, r⟩ : Σ q', P.Range q')).length ≤
      (false :: BitCodec.encode pq).length + C ↔
    (false :: BitCodec.encode (⟨pq, r⟩ : Σ q', P.Range q')).length ≤
      (false :: BitCodec.encode pq).length + C
  exact Iff.rfl

private theorem mprimGuardOn_imp_compKindAnsPred {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w} (capK : ℕ)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hA : MPrimGuardOn A)
    (o : (KO ℓ MP).Op)
    (hoK : (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hoP : (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true)
    (x : ((KO ℓ MP).dom o).denote)
    (yK : (((Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (keyIndSpec S) MP o).get hoK).raw).denote)
    (yP : (((Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (SessG ℓ) MP o).get hoP).raw).denote)
    (hy : HEq yK yP)
    (hAp : A (.inl (.inl ⟨o, hoP⟩)) x yP) :
    compKindAnsPred S ℓ Pt MP w hw0 capK (.inl (.inl ⟨o, hoK⟩)) x yK := by
  intro hnh
  have hSp := hA o hoP x yP hAp hnh
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact nomatch hoK
  all_goals
    cases eq_of_heq hy
    exact (shortAnsAt_sum_inl_iff (e2eOpGuardCap ℓ _) _ _).1 hSp

private theorem compFitsW_castComp_iff {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) (A₀ : AnsPred I₀)
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (c : Comp O₀ I₀ Γ t₁) (ρ : Env Γ) :
    compFitsW w enc A₀ (castComp h c) ρ ↔ compFitsW w enc A₀ c ρ := by
  cases h; rfl

private theorem valFitsW_cast_eq {S₀ : Sig} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (x : t₁.denote) :
    ValFitsW w enc t₂ (cast (congrArg Ty.denote h) x) ↔ ValFitsW w enc t₁ x := by
  cases h; rfl

private theorem gsupp_iterM_sameOpComp_subset {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w} (capK : ℕ)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hA : MPrimGuardOn A)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {bK : Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) (t :: Γ) t}
    {bP : Comp (KO ℓ MP) (prefixOpIface ℓ Pt MP w hw0) (t :: Γ) t}
    (hb : SameOpComp bK bP) (ρ : Env Γ) :
    ∀ (j : ℕ) (a : t.denote),
      gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (iterM (fun x => wireEval bP (.cons x ρ)) j a) ⊆
      gsupp (kindOpIface S ℓ Pt MP w hw0)
        (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 capK))
        (iterM (fun x => wireEval bK (.cons x ρ)) j a)
  | 0, _, _, hv => by simpa [iterM, gsupp] using hv
  | j + 1, a, v, hv => by
      rw [Computational.Proofs.WordRAM.Compile.CompFitsVal.iterM_succ_right,
        mem_gsupp_bind_iff] at hv ⊢
      obtain ⟨x, hx, hv'⟩ := hv
      exact ⟨x, gsupp_iterM_sameOpComp_subset capK hA hb ρ j a hx,
        gsupp_sameOpComp_subset capK hA hb (.cons x ρ) hv'⟩

private theorem gsupp_foldML_sameOpComp_subset {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w} (capK : ℕ)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hA : MPrimGuardOn A)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {fK : Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) (a :: b :: Γ) b}
    {fP : Comp (KO ℓ MP) (prefixOpIface ℓ Pt MP w hw0) (a :: b :: Γ) b}
    (hf : SameOpComp fK fP) (ρ : Env Γ) :
    ∀ (xs : List a.denote) (z : b.denote),
      gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (foldML (fun x acc => wireEval fP (.cons x (.cons acc ρ))) z xs) ⊆
      gsupp (kindOpIface S ℓ Pt MP w hw0)
        (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 capK))
        (foldML (fun x acc => wireEval fK (.cons x (.cons acc ρ))) z xs)
  | [], _, _, hv => by simpa [foldML, gsupp] using hv
  | x :: xs, z, v, hv => by
      dsimp only [foldML] at hv ⊢
      rw [mem_gsupp_bind_iff] at hv ⊢
      obtain ⟨acc', hacc', hv'⟩ := hv
      exact ⟨acc', gsupp_sameOpComp_subset capK hA hf (.cons x (.cons z ρ)) hacc',
        gsupp_foldML_sameOpComp_subset capK hA hf ρ xs acc' hv'⟩

theorem compFitsW_sameOpComp {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w} (capK : ℕ)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hA : MPrimGuardOn A)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cK : Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) Γ t}
    {cP : Comp (KO ℓ MP) (prefixOpIface ℓ Pt MP w hw0) Γ t}
    (h : SameOpComp cK cP) (ρ : Env Γ)
    (hf : compFitsW w (@sEnc (atomicSig ℓ Pt) _)
      (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 capK)) cK ρ) :
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A) cP ρ := by
  induction h with
  | ret _ => exact hf
  | sample _ _ => exact hf
  | query_op o hoK hoP hK hP e =>
      have hf' := (compFitsW_castComp_iff (I₀ := kindOpIface S ℓ Pt MP w hw0) w
        (@sEnc (atomicSig ℓ Pt) _)
        (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 capK)) hK
        (Comp.query (I := kindOpIface S ℓ Pt MP w hw0) (Sum.inl ⟨o, hoK⟩) e) ρ).1 hf
      refine (compFitsW_castComp_iff (I₀ := prefixOpIface ℓ Pt MP w hw0) w
        (@sEnc (atomicSig ℓ Pt) _)
        (AnsPred.inl A) hP
        (Comp.query (I := prefixOpIface ℓ Pt MP w hw0) (Sum.inl ⟨o, hoP⟩) e) ρ).2
        ⟨hf'.1, fun yP hyP => ?_⟩
      have hEqRaw :
          ((Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt
            (SessG ℓ) MP o).get hoP).raw =
          ((Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt
            (keyIndSpec S) MP o).get hoK).raw := hP.trans hK.symm
      let yK : (((Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt
          (keyIndSpec S) MP o).get hoK).raw).denote :=
        cast (congrArg Ty.denote hEqRaw) yP
      have hheq : HEq yK yP := cast_heq (congrArg Ty.denote hEqRaw) yP
      have hyK : compKindAnsPred S ℓ Pt MP w hw0 capK (.inl (.inl ⟨o, hoK⟩)) (e.eval ρ) yK :=
        mprimGuardOn_imp_compKindAnsPred capK hA o hoK hoP (e.eval ρ) yK yP hheq hyP
      have hvK := hf'.2 yK hyK
      have hCastEq : cast (congrArg Ty.denote hEqRaw.symm) yK = yP := by
        dsimp only [yK]; exact cast_cast _ _ _
      change ValFitsW w (@sEnc (atomicSig ℓ Pt) _) _ yP
      rw [← hCastEq]
      exact (valFitsW_cast_eq w (@sEnc (atomicSig ℓ Pt) _) hEqRaw.symm yK).2 hvK
  | bind h1 _ ih1 ih2 =>
      refine ⟨ih1 ρ hf.1, fun x hx => ?_⟩
      have hxK := gsupp_sameOpComp_subset capK hA h1 ρ hx
      exact ⟨(hf.2 x hxK).1, ih2 (.cons x ρ) (hf.2 x hxK).2⟩
  | ite b _ _ ih1 ih2 =>
      refine ⟨hf.1, ?_⟩
      dsimp only [compFitsW] at hf ⊢
      cases hb : b.eval ρ
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        exact ih2 ρ hf.2
      · simp only [hb, ↓reduceIte] at hf ⊢
        exact ih1 ρ hf.2
  | caseOpt e _ _ ih1 ih2 =>
      refine ⟨hf.1, ?_⟩
      dsimp only [compFitsW] at hf ⊢
      cases he : e.eval ρ with
      | none => simpa only [he] using ih1 ρ (by simpa only [he] using hf.2)
      | some x => simpa only [he] using ih2 (.cons x ρ) (by simpa only [he] using hf.2)
  | caseSum e _ _ ih1 ih2 =>
      refine ⟨hf.1, ?_⟩
      dsimp only [compFitsW] at hf ⊢
      cases he : e.eval ρ with
      | inl x => simpa only [he] using ih1 (.cons x ρ) (by simpa only [he] using hf.2)
      | inr y => simpa only [he] using ih2 (.cons y ρ) (by simpa only [he] using hf.2)
  | iter n e hb ih =>
      refine ⟨hf.1, hf.2.1, fun j hj a ha => ?_⟩
      have haK := gsupp_iterM_sameOpComp_subset capK hA hb ρ j (e.eval ρ) ha
      exact ⟨(hf.2.2 j hj a haK).1, ih (.cons a ρ) (hf.2.2 j hj a haK).2⟩
  | findM K l _ ih | anyM K l _ ih | mapM K l _ ih =>
      exact ⟨hf.1, hf.2.1, fun x hx => ih (.cons x ρ) (hf.2.2 x hx)⟩
  | consumeFirstM K l mk _ ih =>
      exact ⟨hf.1, hf.2.1, fun x hx => ⟨ih (.cons x ρ) (hf.2.2 x hx).1, (hf.2.2 x hx).2⟩⟩
  | foldM K l z hfsub ih =>
      refine ⟨hf.1, hf.2.1, hf.2.2.1, fun j hj x hx acc hacc => ?_⟩
      have haccK := gsupp_foldML_sameOpComp_subset capK hA hfsub ρ ((l.eval ρ).take j)
        (z.eval ρ) hacc
      exact ⟨(hf.2.2.2 j hj x hx acc haccK).1,
        ih (.cons x (.cons acc ρ)) (hf.2.2.2 j hj x hx acc haccK).2⟩

/-- Transport `compFitsW` from `lowerKindC` (under `compKindAnsPred ... capK`) to `lowerPrefixOpC`
(under `AnsPred.inl A`, matching `SOKG` and `liftPureRed2` via `compFitsW_compUnInl` +
`compFitsW_inlR_iff`) across any `SameKeySessNoQ` pair `(cK, cP)`. -/
theorem compFitsW_lowerPrefixOpC_of_lowerKindC {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w} (capK : ℕ)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hA : MPrimGuardOn A)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cK : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {cP : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t}
    (hSame : SameKeySessNoQ cK cP) (ρ : Env Γ)
    (hf : compFitsW w (@sEnc (atomicSig ℓ Pt) _)
      (compKindAnsPred S ℓ Pt MP w hw0 capK) (lowerKindC S ℓ MP w hw0 cK) ρ) :
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
      (lowerPrefixOpC ℓ Pt MP w hw0 cP) ρ := by
  dsimp only [lowerKindC, pureifyComp] at hf
  rw [compFitsW_compUnInl, compFitsW_compUnInl, compFitsW_inlR_iff] at hf
  exact compFitsW_sameOpComp capK hA (sameOpComp_lower_of_sameKeySessNoQ hSame) ρ hf

end CompFitsWTransfer

/-! ## §2. Direct `KCOK` → `compFitsW` for `haltedStepLocalSmGenC` -/

section StepCompFitsW

private theorem four_qTot_add_five_le_144_arith_split {Q N C M K s w : ℕ}
    (hN : 2 ^ 28 ≤ N)
    (hC1 : 2 ^ 11 * Q * 25001 ≤ C)
    (hM : 2 ^ 16 * C + 1024 * (Q * N) ≤ M)
    (hK : 1024 * (Q * N) ≤ K)
    (hlt : (2 * (M + K) + s + 1) * (w + 1) < 2 ^ w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    4 * Q + 5 ≤ 2 ^ 144 := by
  have e28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  have e11 : (2 : ℕ) ^ 11 = 2048 := by norm_num
  have e16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have e144 : (2 : ℕ) ^ 144 = 22300745198530623141535718272648361505980416 := by norm_num
  have hQN : Q * 2 ^ 28 ≤ Q * N := Nat.mul_le_mul_left _ hN
  rw [e28] at hQN; rw [e11] at hC1; rw [e16] at hM
  by_cases hw192Eq : w = 192
  · subst hw192Eq
    have e192 : (2 : ℕ) ^ 192 =
        6277101735386680763835789423207666416102355444464034512896 := by norm_num
    rw [e192] at hlt; rw [e144]; omega
  · by_cases hw191Eq : w = 191
    · subst hw191Eq
      have e191 : (2 : ℕ) ^ 191 =
          3138550867693340381917894711603833208051177722232017256448 := by norm_num
      rw [e191] at hlt; rw [e144]; omega
    · have hw190 : w ≤ 190 := by omega
      have e190 : (2 : ℕ) ^ 190 =
          1569275433846670190958947355801916604025588861116008628224 := by norm_num
      have hp : 2 ^ w ≤ (2 : ℕ) ^ 190 := Nat.pow_le_pow_right (by norm_num) hw190
      have h65 : (2 * (M + K)) * 65 ≤ (2 * (M + K) + s + 1) * (w + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      rw [e190] at hp; rw [e144]; omega

private theorem four_qTot_add_five_le_144_arith_unsplit {Q Btot Qon N C Ck M K s w : ℕ}
    (hQon : Q ≤ Btot + Qon + 1)
    (hN : 2 ^ 28 ≤ N)
    (hC1 : 2 ^ 10 * Q * 25001 ≤ C)
    (hC2 : 2 ^ 10 * Q * Btot ≤ C)
    (hCk : 2 ^ 10 * (Qon + 1) * 25001 ≤ Ck)
    (hM : 2 ^ 16 * C + 1024 * (Q * N) ≤ M)
    (hK : 2 ^ 16 * Ck + 1024 * (Q * N) ≤ K)
    (hlt : (2 * (M + K) + s + 1) * (w + 1) < 2 ^ w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    4 * Q + 5 ≤ 2 ^ 144 := by
  have e28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  have e10 : (2 : ℕ) ^ 10 = 1024 := by norm_num
  have e16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have e144 : (2 : ℕ) ^ 144 = 22300745198530623141535718272648361505980416 := by norm_num
  have hQN : Q * 2 ^ 28 ≤ Q * N := Nat.mul_le_mul_left _ hN
  rw [e28] at hQN; rw [e10] at hC1 hC2 hCk; rw [e16] at hM hK
  have hBcase : 10 ^ 10 ≤ Btot ∨ Btot < 10 ^ 10 := le_or_gt (10 ^ 10) Btot
  rcases hBcase with hBig | hSmall
  · have hQB : Q * 10 ^ 10 ≤ Q * Btot := Nat.mul_le_mul_left _ hBig
    have hBigC : 1024 * (Q * 10 ^ 10) ≤ C := le_trans (Nat.mul_le_mul_left 1024 hQB) (by linarith)
    have hpow : 2 ^ w ≤ (2 : ℕ) ^ 192 := Nat.pow_le_pow_right (by norm_num) hw192
    have e192 : (2 : ℕ) ^ 192 =
        6277101735386680763835789423207666416102355444464034512896 := by norm_num
    have h65 : (2 * M) * 65 ≤ (2 * (M + K) + s + 1) * (w + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [e192] at hpow; rw [e144]; omega
  · have hQonGe : Q ≤ Qon + 10 ^ 10 + 1 := by omega
    by_cases hw192Eq : w = 192
    · subst hw192Eq
      have e192 : (2 : ℕ) ^ 192 =
          6277101735386680763835789423207666416102355444464034512896 := by norm_num
      rw [e192] at hlt; rw [e144]; omega
    · by_cases hw191Eq : w = 191
      · subst hw191Eq
        have e191 : (2 : ℕ) ^ 191 =
            3138550867693340381917894711603833208051177722232017256448 := by norm_num
        rw [e191] at hlt; rw [e144]; omega
      · by_cases hw190Eq : w = 190
        · subst hw190Eq
          have e190 : (2 : ℕ) ^ 190 =
              1569275433846670190958947355801916604025588861116008628224 := by norm_num
          rw [e190] at hlt; rw [e144]; omega
        · have hw189 : w ≤ 189 := by omega
          have e189 : (2 : ℕ) ^ 189 =
              784637716923335095479473677900958302012794430558004314112 := by norm_num
          have hp : 2 ^ w ≤ (2 : ℕ) ^ 189 := Nat.pow_le_pow_right (by norm_num) hw189
          have h65 : (2 * (M + K)) * 65 ≤ (2 * (M + K) + s + 1) * (w + 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          rw [e189] at hp; rw [e144]; omega

/-- **Unconditional `4 * qTot + 5 ≤ 2 ^ 144`** from `PrefixHeadroom` across the entire
`RAMWordWindow w` (`64 ≤ w ≤ 192`). -/
theorem four_qTot_add_five_le_144 {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt) :
    4 * prefixQTot b qStart qs + 5 ≤ 2 ^ 144 := by
  unfold prefixQTot
  set qDR := ∑ i ∈ Finset.range qStart, qs i
  set Q := b.q_total + qStart + qDR + 1
  have hN28 : 2 ^ 28 ≤ sessionIOBound ℓ qep n + 1 := by
    simp only [sessionIOBound, sessionGameAnsBound, sessionAnsSlack]; omega
  have hmfj : _root_.CryptoGames.LibsignalSession.maxForwardJumps = 25000 := rfl
  have hM0 : 2 ^ 16 * bhE2ECostBudgetMin S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ +
      1024 * (Q * (sessionIOBound ℓ qep n + 1)) ≤
      modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
    simp only [modelRAMTime, _root_.MainSecurity.RAMBound.ramTime,
      _root_.MainSecurity.RAMBound.ramTimeK, _root_.MainSecurity.RAMBound.ramQueryIOK,
      _root_.MainSecurity.RAMBound.ramTime0, Q, qDR]
    exact Nat.le_add_right _ _
  rcases le_total
      (bhE2ECostBudget S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ)
      (bhE2ECostBudgetSplit S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ)
      with hMin | hMin
  · have hM : 2 ^ 16 * bhE2ECostBudget S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ +
        1024 * (Q * (sessionIOBound ℓ qep n + 1)) ≤
        modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
      simpa only [bhE2ECostBudgetMin, Nat.min_eq_left hMin] using hM0
    clear hMin hM0
    set Qon := min b.q_on b.q_total + qStart + qDR
    have hQon : Q ≤ b.q_total + Qon + 1 := by omega
    have hC1 : 2 ^ 10 * Q * 25001 ≤
        bhE2ECostBudget S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ := by
      simp only [bhE2ECostBudget, Q]; rw [hmfj]
      have h1 : 25001 = 25000 + 1 := rfl
      refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_right _ _)
      rw [h1]
      exact Nat.add_le_add_right (le_trans (Nat.le_add_left 25000 _) (Nat.le_add_right _ ℓ)) 1
    have hC2 : 2 ^ 10 * Q * b.q_total ≤
        bhE2ECostBudget S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ := by
      simp only [bhE2ECostBudget, Q]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
    have hCk : 2 ^ 10 * (Qon + 1) * 25001 ≤
        CryptoVerification.E2E.bhE2ECostBudgetByKindN S b qStart qDR
          (Finset.sup (Finset.range qStart) qs) qep ℓ := by
      unfold CryptoVerification.E2E.bhE2ECostBudgetByKindN
      dsimp only [Qon]
      rw [hmfj]
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine Nat.mul_le_mul_left _ ?_
      have h1 : 25001 = 25000 + 1 := rfl
      rw [h1]
      exact Nat.add_le_add_right (le_trans (Nat.le_add_left 25000 _) (Nat.le_add_right _ ℓ)) 1
    have hK : 2 ^ 16 * CryptoVerification.E2E.bhE2ECostBudgetByKindN S b qStart qDR
          (Finset.sup (Finset.range qStart) qs) qep ℓ +
        1024 * (Q * (sessionIOBound ℓ qep n + 1)) ≤
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
      simp only [modelRAMTimeByKind, _root_.MainSecurity.RAMBound.ramTime,
        _root_.MainSecurity.RAMBound.ramTimeK, _root_.MainSecurity.RAMBound.ramQueryIOK,
        _root_.MainSecurity.RAMBound.ramTime0, Q, qDR]
      exact Nat.le_add_right _ _
    have h4Q := four_qTot_add_five_le_144_arith_unsplit hQon hN28 hC1 hC2 hCk hM hK H.hW_lt H.hw64 H.hw192
    omega
  · have hM : 2 ^ 16 * bhE2ECostBudgetSplit S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ +
        1024 * (Q * (sessionIOBound ℓ qep n + 1)) ≤
        modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
      simpa only [bhE2ECostBudgetMin, Nat.min_eq_right hMin] using hM0
    clear hMin hM0
    have hC1 : 2 ^ 11 * Q * 25001 ≤
        bhE2ECostBudgetSplit S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ := by
      simp only [bhE2ECostBudgetSplit, Q]; rw [hmfj]
      have h1 : 25001 = 25000 + 1 := rfl
      refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_right _ _)
      rw [h1]
      exact Nat.add_le_add_right (le_trans (Nat.le_add_left 25000 _) (Nat.le_add_right _ ℓ)) 1
    have hK : 1024 * (Q * (sessionIOBound ℓ qep n + 1)) ≤
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
      simp only [modelRAMTimeByKind, _root_.MainSecurity.RAMBound.ramTime,
        _root_.MainSecurity.RAMBound.ramTimeK, _root_.MainSecurity.RAMBound.ramQueryIOK,
        _root_.MainSecurity.RAMBound.ramTime0, Q, qDR]
      exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    have h4Q := four_qTot_add_five_le_144_arith_split hN28 hC1 hM hK H.hW_lt H.hw64 H.hw192
    omega

private theorem prefixUniformShp_eq_kindUniformShp {S₀ : Sig} (wC bC lC nC : ℕ) :
    ∀ t : Ty S₀, prefixUniformShp wC bC lC nC t = kindUniformShp wC bC lC nC t
  | .unit | .bool | .nat | .base _ => rfl
  | .prod a b =>
      Prod.ext (prefixUniformShp_eq_kindUniformShp wC bC lC nC a)
        (prefixUniformShp_eq_kindUniformShp wC bC lC nC b)
  | .sum a b =>
      Prod.ext (prefixUniformShp_eq_kindUniformShp wC bC lC nC a)
        (prefixUniformShp_eq_kindUniformShp wC bC lC nC b)
  | .opt a => prefixUniformShp_eq_kindUniformShp wC bC lC nC a
  | .list a => Prod.ext rfl (prefixUniformShp_eq_kindUniformShp wC bC lC nC a)
  | .tbl a => prefixUniformShp_eq_kindUniformShp wC bC lC nC a

private theorem prefixSessHWalkShp_eq_kindSessHShp (ℓ u : ℕ) {Pt : Type} :
    prefixSessHWalkShp (Pt := Pt) ℓ u = kindSessHShp (Pt := Pt) ℓ (2 * u) :=
  Prod.ext (prefixUniformShp_eq_kindUniformShp _ _ _ _ _) rfl

/-- Tighter per-instance ghost-state shape invariant (`gsShpK ℓ Pt (2 * u)` on every live `gs`),
allowing `k := 2 * u` (where `2 * u + 1 ≤ 4 * qTot + 5 ≤ 2 ^ 144` holds unconditionally for all
`64 ≤ w ≤ 192`). -/
@[expose] def GsTight (S : Setup) (ℓ u : ℕ) {Pt : Type} [BitCodec Pt]
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) : Prop :=
  ∀ d ∈ s.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
    Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (2 * u)) gs

theorem gsShpK_le (ℓ : ℕ) (Pt : Type) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    Shp.Le (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k₁) (gsShpK ℓ Pt k₂) := by
  unfold gsShpK
  rw [← prefixUniformShp_eq_kindUniformShp, ← prefixUniformShp_eq_kindUniformShp]
  exact prefixUniformShp_le le_rfl le_rfl hk (by omega) _

theorem gsTight_mono {S : Setup} {ℓ u₁ u₂ : ℕ} {Pt : Type} [BitCodec Pt] (hu : u₁ ≤ u₂)
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : GsTight S ℓ u₁ s) : GsTight S ℓ u₂ s :=
  fun d hd gs hg => sat_mono (aEnc ℓ Pt) _ _ _ _ (gsShpK_le ℓ Pt (by omega)) (h d hd gs hg)

private theorem stepShpPre_of_prefixReach {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget} {qStart u k : ℕ}
    (h2u : 2 * u ≤ k)
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) s)
    (hSem : PrefixStateSem S ℓ b qStart u s)
    (hGsK : ∀ d ∈ s.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) gs) :
    StepShpPre S ℓ Pt k s := by
  obtain ⟨-, hgs, -, hsh⟩ := hSem
  refine ⟨fun d hd gs hg => ⟨hGsK d hd gs hg, ?_⟩, fun sh h => ⟨?_, hsh sh h⟩⟩
  · have hgw := hgs d hd gs hg
    exact ⟨Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.ghostSnapWFW_mono
        (by omega) hgw.1,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.ghostSnapWFW_mono
        (by omega) hgw.2⟩
  · have hsh0 := hShp.2.2 sh h
    dsimp only [prefixReachShp] at hsh0
    rw [prefixSessHWalkShp_eq_kindSessHShp] at hsh0
    exact sat_mono (aEnc ℓ Pt) _ _ _ _ (kindSessHShp_le ℓ h2u) hsh0

section GlueHelpers

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

private theorem keok_letEval {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : AE Γ a} {eb : AE (a :: Γ) b} {Ba Bb : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea (fun ρ x => x = ea.eval ρ) Ba)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ envHd ρ' = ea.eval (envTl ρ')) eb
      (fun ρ' y => y = eb.eval ρ') Bb) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.letE ea eb)
      (fun ρ y => y = (Expr.letE ea eb).eval ρ) (Ba + Bb) :=
  HaltedKindKiQueryOkKEOKRo.KEOK.letEq ha (HaltedKindDrSimSOKD.KEOK.conseq hb (fun _ h _ => h)
    (fun ρ' y hp' _ hy => by
      cases ρ' with
      | cons x ρ0 =>
        dsimp only [envHd_cons, envTl_cons, Expr.eval] at hp' hy ⊢
        rw [← hp'.2]; exact hy) le_rfl)

private theorem keok_caseOptEval {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ee : AE Γ (.opt a)} {en : AE Γ t} {es : AE (a :: Γ) t} {Be Bbody : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P ee (fun ρ x => x = ee.eval ρ) Be)
    (hn : KEOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ none = ee.eval ρ) en
      (fun ρ y => y = en.eval ρ) Bbody)
    (hs : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ some (envHd ρ') = ee.eval (envTl ρ')) es
      (fun ρ' y => y = es.eval ρ') Bbody) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.caseOpt ee en es)
      (fun ρ y => y = (Expr.caseOpt ee en es).eval ρ) (Be + Bbody) :=
  HaltedKindKiQueryOkKEOKRo.KEOK.caseOptEq he
    (HaltedKindDrSimSOKD.KEOK.conseq hn (fun _ h _ => h)
      (fun ρ y hp _ hy => by dsimp only [Expr.eval]; rw [← hp.2]; exact hy) le_rfl)
    (HaltedKindDrSimSOKD.KEOK.conseq hs (fun _ h _ => h)
      (fun ρ' y hp' _ hy => by
        cases ρ' with
        | cons x ρ0 =>
          dsimp only [envHd_cons, envTl_cons, Expr.eval] at hp' hy ⊢
          rw [← hp'.2]; exact hy) le_rfl)

private theorem keok_iteEval {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ec : AE Γ .bool} {ea eb : AE Γ t} {Bc Bbody : ℕ}
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P ec (fun ρ x => x = ec.eval ρ) Bc)
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea (fun ρ y => y = ea.eval ρ) Bbody)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom P eb (fun ρ y => y = eb.eval ρ) Bbody) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.ite ec ea eb)
      (fun ρ y => y = (Expr.ite ec ea eb).eval ρ) (Bc + Bbody) :=
  HaltedKindDrSimSOKD.KEOK.ite hc ha hb (fun ρ y _ =>
    ⟨fun hct hya => by
      change y = if ec.eval ρ = true then ea.eval ρ else eb.eval ρ
      rw [← hct]; simp only [↓reduceIte]; exact hya,
     fun hcf hyb => by
      change y = if ec.eval ρ = true then ea.eval ρ else eb.eval ρ
      rw [← hcf]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hyb⟩)

private theorem foldr_cnt_fst {α β : Type} (g : α → ℕ × β → β) (z : β) :
    ∀ l : List α, (l.foldr (fun y acc => (acc.1 + 1, g y acc)) (0, z)).1 = l.length
  | [] => rfl
  | _ :: l => by simp only [List.foldr_cons, foldr_cnt_fst g z l, List.length_cons]

private theorem foldr_cons_snd_len {α : Type} (f : α → ℕ × List α → α) :
    ∀ l : List α,
      (l.foldr (fun y acc => (acc.1 + 1, f y acc :: acc.2)) (0, [])).2.length = l.length
  | [] => rfl
  | _ :: l => by simp only [List.foldr_cons, List.length_cons, foldr_cons_snd_len f l]

private theorem foldr_opt_mem {α : Type} (p : α → ℕ × Option α → Bool) :
    ∀ (xs : List α) (y : α),
      (xs.foldr (fun x acc => (acc.1 + 1, if p x acc then some x else acc.2)) (0, none)).2 =
        some y → y ∈ xs
  | [], _, h => by simp at h
  | x :: xs, y, h => by
      rw [List.foldr_cons] at h
      dsimp only at h
      split at h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (foldr_opt_mem p xs y h)

private def isPureCtrlLocal {S₀ : Sig} {O : Ops S₀} :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => isPureCtrlLocal a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      isPureCtrlLocal a && isPureCtrlLocal b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .tset a b c => isPureCtrlLocal a && isPureCtrlLocal b && isPureCtrlLocal c
  | _, _, _ => false

private theorem isPureCtrlLocal_noOps {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t),
      isPureCtrlLocal e = true → ExprOps (fun _ => False) e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .none, _
  | _, _, .nil, _ => trivial
  | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => isPureCtrlLocal_noOps a h
  | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h | _, _, .and a b, h
  | _, _, .pair a b, h | _, _, .take a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [isPureCtrlLocal, Bool.and_eq_true] at h
      exact ⟨isPureCtrlLocal_noOps a h.1, isPureCtrlLocal_noOps b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .tset a b c, h => by
      simp only [isPureCtrlLocal, Bool.and_eq_true] at h
      exact ⟨isPureCtrlLocal_noOps a h.1.1, isPureCtrlLocal_noOps b h.1.2, isPureCtrlLocal_noOps c h.2⟩
  | _, _, .nat _, h | _, _, .add _ _, h | _, _, .mulK _ _, h | _, _, .divK _ _, h
  | _, _, .modK _ _, h | _, _, .op _ _, h | _, _, .cons _ _, h | _, _, .appendL _ _ _, h
  | _, _, .findB _ _ _, h | _, _, .anyB _ _ _, h | _, _, .mapB _ _ _, h
  | _, _, .foldrB _ _ _ _, h => Bool.noConfusion h

private theorem isPureCtrlLocal_fits {S₀ : Sig} {O : Ops S₀} (w : ℕ)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t),
      isPureCtrlLocal e = true → ∀ ρ, exprFitsW w enc e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .none, _, _
  | _, _, .nil, _, _ => trivial
  | _, _, .not a, h, ρ | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ | _, _, .inl a, h, ρ
  | _, _, .inr a, h, ρ | _, _, .some a, h, ρ | _, _, .len a, h, ρ | _, _, .tconst a, h, ρ =>
      isPureCtrlLocal_fits w enc a h ρ
  | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ | _, _, .eqN a b, h, ρ | _, _, .and a b, h, ρ
  | _, _, .pair a b, h, ρ | _, _, .take a b, h, ρ | _, _, .tget a b, h, ρ => by
      simp only [isPureCtrlLocal, Bool.and_eq_true] at h
      exact ⟨isPureCtrlLocal_fits w enc a h.1 ρ, isPureCtrlLocal_fits w enc b h.2 ρ⟩
  | _, _, .letE a b, h, ρ => by
      simp only [isPureCtrlLocal, Bool.and_eq_true] at h
      exact ⟨isPureCtrlLocal_fits w enc a h.1 ρ, isPureCtrlLocal_fits w enc b h.2 (.cons (a.eval ρ) ρ)⟩
  | _, _, .tset a b c, h, ρ => by
      simp only [isPureCtrlLocal, Bool.and_eq_true] at h
      exact ⟨isPureCtrlLocal_fits w enc a h.1.1 ρ, isPureCtrlLocal_fits w enc b h.1.2 ρ,
        isPureCtrlLocal_fits w enc c h.2 ρ⟩
  | _, _, .ite a b c, h, ρ => by
      simp only [isPureCtrlLocal, Bool.and_eq_true] at h
      refine ⟨isPureCtrlLocal_fits w enc a h.1.1 ρ, ?_⟩
      cases a.eval ρ
      · exact isPureCtrlLocal_fits w enc c h.2 ρ
      · exact isPureCtrlLocal_fits w enc b h.1.2 ρ
  | _, _, .caseOpt a b c, h, ρ => by
      simp only [isPureCtrlLocal, Bool.and_eq_true] at h
      refine ⟨isPureCtrlLocal_fits w enc a h.1.1 ρ, ?_⟩
      cases a.eval ρ with
      | none => exact isPureCtrlLocal_fits w enc b h.1.2 ρ
      | some x => exact isPureCtrlLocal_fits w enc c h.2 (.cons x ρ)
  | _, _, .caseSum a b c, h, ρ => by
      simp only [isPureCtrlLocal, Bool.and_eq_true] at h
      refine ⟨isPureCtrlLocal_fits w enc a h.1.1 ρ, ?_⟩
      cases a.eval ρ with
      | inl x => exact isPureCtrlLocal_fits w enc b h.1.2 (.cons x ρ)
      | inr y => exact isPureCtrlLocal_fits w enc c h.2 (.cons y ρ)
  | _, _, .nat _, h, _ | _, _, .add _ _, h, _ | _, _, .mulK _ _, h, _ | _, _, .divK _ _, h, _
  | _, _, .modK _ _, h, _ | _, _, .op _ _, h, _ | _, _, .cons _ _, h, _
  | _, _, .appendL _ _ _, h, _ | _, _, .findB _ _ _, h, _ | _, _, .anyB _ _ _, h, _
  | _, _, .mapB _ _ _, h, _ | _, _, .foldrB _ _ _ _, h, _ => Bool.noConfusion h

private theorem pureCtrlLocal_keok {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : AE Γ t) (hc : isPureCtrlLocal e = true)
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (hq : ∀ ρ, P ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B :=
  noop_keok e (isPureCtrlLocal_noOps e hc) (fun ρ _ _ => isPureCtrlLocal_fits w (aEnc ℓ Pt) e hc ρ) hq

local notation "EE" => Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

private abbrev aopLocal {Γ : List (Ty (atomicSig ℓ Pt))} (o : _root_.ReductionDsl.AtomicPureOp)
    (a : AE Γ ((atomicPureOps ℓ Pt).dom o)) : AE Γ ((atomicPureOps ℓ Pt).cod o) :=
  Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (.inl (.inl o)) a

private theorem env_get_zero_a {S₀ : Sig} {Γ₀ : List (Ty S₀)} {t₀ : Ty S₀}
    (x : t₀.denote) (ρ : Env Γ₀) : (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ_a {S₀ : Sig} {Γ₀ : List (Ty S₀)} {t₀ u₀ : Ty S₀}
    (x : u₀.denote) (ρ : Env Γ₀) (i : Var Γ₀ t₀) : (Env.cons x ρ).get (.succ i) = ρ.get i := rfl

omit [BitCodec Pt] in
private theorem fits_of_lt64_l (hWin : RAMWordWindow w) {n : ℕ} (hn : n < 2 ^ 64) : Fits w n :=
  Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hWin.1)

omit [BitCodec Pt] in
private theorem fits_ioW_l (hWin : RAMWordWindow w) {X : ℕ} (hX : X ≤ 2 ^ 40) :
    Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * (X + 1)) := by
  refine fits_of_lt64_l hWin (Nat.lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ hWin.2) (Nat.succ_le_succ hX)) ?_)
  simp only [Computational.Proofs.WordRAM.Compile.Interface.opFitsK]; norm_num

omit [BitCodec Pt] in
private theorem bits_fin_div_l {N : ℕ} (hN : N ≤ 2 ^ 32) (u : Fin N) :
    _root_.ReductionDsl.bits u.val / 256 = 0 := by
  have h1 : Nat.log 2 u.val ≤ Nat.log 2 (2 ^ 32) := Nat.log_mono_right (by omega)
  rw [Nat.log_pow (by norm_num)] at h1
  simp only [_root_.ReductionDsl.bits]
  omega

omit [BitCodec Pt] in
private theorem fin_val_fits_l (hWin : RAMWordWindow w) {N : ℕ} (hN : N ≤ 2 ^ 32) (u : Fin N) :
    Fits w u.val :=
  fits_of_lt64_l hWin (by have := u.isLt; omega)

omit [BitCodec Pt] in
private theorem finVal_ioW_l {N : ℕ} (hN : N ≤ 2 ^ 32) (u : Fin N) :
    (atomicPureOps ℓ Pt).ioW (.finVal N) u = 2 := by
  have h : (atomicPureOps ℓ Pt).ioW (.finVal N) u =
      (_root_.ReductionDsl.bits u.val / 256 + 1) + (_root_.ReductionDsl.bits u.val / 256 + 1) := rfl
  rw [h, bits_fin_div_l hN u]

private theorem finVal_work_l {N : ℕ} (hN : N ≤ 2 ^ 32) (u : Fin N) :
    rkPureOpW ℓ Pt w (.finVal N) u = 4800 := by
  have h : rkPureOpW ℓ Pt w (.finVal N) u =
      1600 * 1 + 1600 * (atomicPureOps ℓ Pt).ioW (.finVal N) u := rfl
  rw [h, finVal_ioW_l (ℓ := ℓ) (Pt := Pt) hN u]

omit [BitCodec Pt] in
private theorem finEq_ioW_l {N : ℕ} (hN : N ≤ 2 ^ 32) (a : Fin N × Fin N) :
    (atomicPureOps ℓ Pt).ioW (.finEq N) a = 4 := by
  rcases a with ⟨x, y⟩
  have h : (atomicPureOps ℓ Pt).ioW (.finEq N) (x, y) =
      (1 + (_root_.ReductionDsl.bits x.val / 256 + 1) + (_root_.ReductionDsl.bits y.val / 256 + 1)) + 1 := rfl
  rw [h, bits_fin_div_l hN x, bits_fin_div_l hN y]

private theorem finEq_work_l {N : ℕ} (hN : N ≤ 2 ^ 32) (a : Fin N × Fin N) :
    rkPureOpW ℓ Pt w (.finEq N) a = 9600 := by
  have h : rkPureOpW ℓ Pt w (.finEq N) a =
      1600 * 2 + 1600 * (atomicPureOps ℓ Pt).ioW (.finEq N) a := rfl
  rw [h, finEq_ioW_l (ℓ := ℓ) (Pt := Pt) hN a]

private theorem pbytesEq32_ioW_le_l {pa pb : List UInt8}
    (ha : Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) pa)
    (hb : Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) pb) :
    (atomicPureOps ℓ Pt).ioW (.pbytesEq 32 32) (pa, pb) ≤ 1004 := by
  have ha1 : (pa.length + 31) / 32 ≤ 500 := ha.1
  have hb1 : (pb.length + 31) / 32 ≤ 500 := hb.1
  change (1 + ((pa.length + 31) / 32 + 1) + ((pb.length + 31) / 32 + 1)) + 1 ≤ 1004
  omega

private theorem pbytesEq32_work_le_l (hWin : RAMWordWindow w) {pa pb : List UInt8}
    (hb : Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) pb) :
    rkPureOpW ℓ Pt w (.pbytesEq 32 32) (pa, pb) ≤ 32000 := by
  have hblen : (aEnc ℓ Pt (.pbytes 32) pb).length ≤ 2 ^ 17 := hb.2
  rw [Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_pbytes_length] at hblen
  have h17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  have hpb : pb.length ≤ 14563 := by omega
  have hmin : min pa.length pb.length ≤ 14563 := le_trans (Nat.min_le_right _ _) hpb
  have hdiv : min pa.length pb.length / w ≤ 14563 / 64 :=
    (Nat.div_le_div_left hWin.1 (by norm_num)).trans (Nat.div_le_div_right hmin)
  have hex := Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra_pbytes_le w pa pb
  dsimp only [rkPureOpW]
  omega

omit [BitCodec Pt] in
private theorem loopX_le_mul_mem_l {α : Type} (K c : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x ∈ xs, f x ≤ c) :
    Computational.Proofs.ReductionDsl.CostAlg.Work.loopX K xs f ≤ K * c := by
  unfold Computational.Proofs.ReductionDsl.CostAlg.Work.loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map f).length • c :=
    List.sum_le_length_nsmul _ c (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact hf x (List.mem_of_mem_take hx))
  rw [List.length_map, smul_eq_mul] at h1
  exact h1.trans (Nat.mul_le_mul_right c (List.length_take_le K xs))

private theorem listGetOpt_lift_keok_local {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (K : ℕ) (lE : EE Γ (.list t)) (iE : EE Γ .nat)
    (hl : isPureCtrlLocal (liftE2EExpr (Pt := Pt) lE) = true)
    (hi : isPureCtrlLocal (liftE2EExpr (Pt := Pt) iE) = true)
    (hF : ∀ ρ, P ρ → Fits w (K + 1 + (liftE2EExpr (Pt := Pt) iE).eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (listGetOptE K lE iE))
      (fun ρ y => y = (liftE2EExpr (Pt := Pt) (listGetOptE K lE iE)).eval ρ ∧
        (∀ x, y = some x → x ∈ (liftE2EExpr (Pt := Pt) lE).eval ρ)) 0 := by
  refine noop_keok _ ?_ (fun ρ hp _ => ?_) (fun ρ _ => ⟨rfl, fun x hx => ?_⟩)
  · simp only [listGetOptE, liftE2EExpr, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, and_true]
    exact ⟨isPureCtrlLocal_noOps _ hl, isPureCtrlLocal_noOps _ hi⟩
  · have hFle : ∀ m, m ≤ K + 1 + (liftE2EExpr (Pt := Pt) iE).eval ρ → Fits w m := fun m hm => by
      have := hF ρ hp; unfold Fits at this ⊢; omega
    have hK : Fits w K := hFle K (by omega)
    have h0 : Fits w 0 := hFle 0 (by omega)
    have h1 : Fits w 1 := hFle 1 (by omega)
    simp only [listGetOptE, liftE2EExpr, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      Env.get, liftVar, isPureCtrlLocal_fits w (aEnc ℓ Pt) _ hl ρ,
      isPureCtrlLocal_fits w (aEnc ℓ Pt) _ hi ρ, foldr_cnt_fst, true_and, and_true, hK, h0, h1]
    intro j x _
    have htk := List.length_take_le K ((liftE2EExpr (Pt := Pt) lE).eval ρ)
    refine ⟨hFle _ (by simp only [List.length_drop]; omega),
      ⟨hFle _ (by simp only [List.length_drop]; omega),
        hFle _ (by simp only [List.length_drop]; omega)⟩, ?_⟩
    split <;> trivial
  · dsimp only [listGetOptE, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get,
      liftVar] at hx
    exact List.mem_of_mem_take (foldr_opt_mem _ _ x hx)

private theorem respNotRevealed_body_keok_local (hS : SetupFits32 S)
    {Δ : List (Ty (atomicSig ℓ Pt))}
    {P : Env (liftTy (Pt := Pt)
      (.prod (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ)
        (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (CryptoVerification.E2E.Costed.FinT S.N_recv)))) :: Δ) → Prop}
    (nCorr : ℕ) (hFn : Fits w nCorr) :
    let pT := Ty.prod (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ)
      (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (CryptoVerification.E2E.Costed.FinT S.N_recv)))
    let bodyE : AE (liftTy (Pt := Pt) pT :: Δ) .bool :=
      .caseOpt (.fst (.snd (.snd (.fst (.var .zero))))) (.bool false)
        (.caseOpt (.fst (.snd (.snd (.snd (.fst (.var (.succ .zero))))))) (.bool false)
          (.ite (.fst (.fst (.var (.succ (.succ .zero))))) (.bool true)
            (.not (.anyB nCorr (.snd (.var (.succ (.succ .zero))))
              (.and (aopLocal (.finEq S.N_id)
                  (.pair (.fst (.var .zero)) (.var (.succ (.succ .zero)))))
                (aopLocal (.finEq S.N_recv)
                  (.pair (.snd (.var .zero)) (.var (.succ .zero)))))))))
    KEOK S ℓ w cap MP hWin qc Q_dom P bodyE (fun ρ y => y = bodyE.eval ρ) (19200 * nCorr) := by
  intro pT bodyE
  have hpure : ExprOps IsPureE2EOp bodyE := by
    simp [bodyE, ExprOps, IsPureE2EOp]
  refine KEOK.pure bodyE hpure (fun ρ _ _ => ?_) (fun _ _ _ => rfl) (fun ρ _ _ => ?_)
  · match ρ with
    | .cons pVal ρ0 =>
      dsimp only [bodyE, aopLocal, pureifyExpr,
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl, exprFitsW, Expr.eval,
        env_get_zero_a, env_get_succ_a]
      refine ⟨trivial, ?_⟩
      cases pVal.1.2.2.1 with
      | none => trivial
      | some u =>
        dsimp only [env_get_zero_a, env_get_succ_a]
        refine ⟨trivial, ?_⟩
        cases pVal.1.2.2.2.1 with
        | none => trivial
        | some j =>
          dsimp only [env_get_zero_a, env_get_succ_a]
          refine ⟨trivial, ?_⟩
          refine (by intro Q d A B hA hB; cases d <;> assumption :
            ∀ {Q : Prop} {d : Decidable Q} {A B : Prop}, A → B → @ite Prop Q d A B) trivial ?_
          refine ⟨hFn, trivial, fun e _ => ?_⟩
          refine ⟨⟨⟨trivial, trivial⟩, trivial, ?_⟩,
            ⟨trivial, trivial⟩, trivial, ?_⟩
          · rw [finEq_ioW_l (ℓ := ℓ) (Pt := Pt) hS.1]
            exact fits_ioW_l hWin (by norm_num)
          · rw [finEq_ioW_l (ℓ := ℓ) (Pt := Pt) hS.2.1]
            exact fits_ioW_l hWin (by norm_num)
  · match ρ with
    | .cons pVal ρ0 =>
      dsimp only [bodyE, aopLocal, pureifyExpr,
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl,
        Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork, Expr.eval, env_get_zero_a,
        env_get_succ_a]
      cases pVal.1.2.2.1 with
      | none => change 0 + 0 ≤ _; omega
      | some u =>
        cases pVal.1.2.2.2.1 with
        | none => change 0 + (0 + 0) ≤ _; omega
        | some j =>
          dsimp only [Option.elim]
          simp only [Nat.zero_add, Nat.max_eq_right (Nat.zero_le _)]
          refine (loopX_le_mul_mem_l nCorr 19200 pVal.2 (fun x _ => by
            rw [finEq_work_l (ℓ := ℓ) (Pt := Pt) (w := w) hS.1,
              finEq_work_l (ℓ := ℓ) (Pt := Pt) (w := w) hS.2.1])).trans (by omega)

private theorem respNotRevealed_lift_keok_local (hS : SetupFits32 S)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (nCorr : ℕ) (hFn : Fits w nCorr)
    (imE : EE Γ (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ))
    (revE : EE Γ (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
      (CryptoVerification.E2E.Costed.FinT S.N_recv))))
    (him : isPureCtrlLocal (liftE2EExpr (Pt := Pt) imE) = true)
    (hrev : isPureCtrlLocal (liftE2EExpr (Pt := Pt) revE) = true) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.M3Interfaces.respNotRevealedE nCorr imE revE))
      (fun ρ y => y = (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.M3Interfaces.respNotRevealedE nCorr imE revE)).eval ρ)
      (19200 * nCorr) := by
  have heq : liftE2EExpr (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.M3Interfaces.respNotRevealedE nCorr imE revE) =
      .letE (.pair (liftE2EExpr (Pt := Pt) imE) (liftE2EExpr (Pt := Pt) revE))
        (.caseOpt (.fst (.snd (.snd (.fst (.var .zero))))) (.bool false)
          (.caseOpt (.fst (.snd (.snd (.snd (.fst (.var (.succ .zero))))))) (.bool false)
            (.ite (.fst (.fst (.var (.succ (.succ .zero))))) (.bool true)
              (.not (.anyB nCorr (.snd (.var (.succ (.succ .zero))))
                (.and (aopLocal (.finEq S.N_id)
                    (.pair (.fst (.var .zero)) (.var (.succ (.succ .zero)))))
                  (aopLocal (.finEq S.N_recv)
                    (.pair (.snd (.var .zero)) (.var (.succ .zero)))))))))) := rfl
  rw [heq]
  exact HaltedKindKiQueryOkKEOKRo.KEOK.mono (HaltedKindKiQueryOkKEOKRo.KEOK.letEq (Ba := 0) (Bb := 19200 * nCorr)
    (pureCtrlLocal_keok _ (by dsimp only [isPureCtrlLocal]; rw [Bool.and_eq_true]; exact ⟨him, hrev⟩) (fun _ _ => rfl))
    (HaltedKindDrSimSOKD.KEOK.conseq (respNotRevealed_body_keok_local hS nCorr hFn)
      (fun _ h _ => h)
      (fun ρ' y hp' _ hy => by
        match ρ' with
        | .cons pVal ρ0 =>
          dsimp only [envHd_cons, envTl_cons, Expr.eval] at hp' hy ⊢
          rw [← hp'.2]
          exact hy) le_rfl)) (by omega)

private theorem drvInstClean_lift_keok_local (hS : SetupFits32 S)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (K nCorr : ℕ) (hFn : Fits w nCorr)
    (revE : EE Γ (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
      (CryptoVerification.E2E.Costed.FinT S.N_recv))))
    (instsE : EE Γ (.list (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eModelInstTy S ℓ)))
    (instMetaE : EE Γ (.list (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ)))
    (ixE : EE Γ .nat)
    (hrev : isPureCtrlLocal (liftE2EExpr (Pt := Pt) revE) = true)
    (hinsts : isPureCtrlLocal (liftE2EExpr (Pt := Pt) instsE) = true)
    (hmetas : isPureCtrlLocal (liftE2EExpr (Pt := Pt) instMetaE) = true)
    (hix : isPureCtrlLocal (liftE2EExpr (Pt := Pt) ixE) = true)
    (hFK : ∀ ρ, P ρ → Fits w (K + 1 + (liftE2EExpr (Pt := Pt) ixE).eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (drvInstCleanDrvStateE K nCorr revE instsE instMetaE ixE))
      (fun ρ y => y =
        (liftE2EExpr (Pt := Pt) (drvInstCleanDrvStateE K nCorr revE instsE instMetaE ixE)).eval ρ)
      (19200 * nCorr) := by
  unfold drvInstCleanDrvStateE Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk, liftE2EExpr]
  refine HaltedKindKiQueryOkKEOKRo.KEOK.mono (HaltedKindKiQueryOkKEOKRo.KEOK.letEq (Ba := 0) (Bb := 19200 * nCorr)
    (pureCtrlLocal_keok _ (by
      dsimp only [isPureCtrlLocal]; simp only [Bool.and_eq_true]
      exact ⟨hrev, hinsts, hmetas, hix⟩) (fun _ _ => rfl)) ?_)
    (by omega)
  refine HaltedKindKiQueryOkKEOKRo.KEOK.mono (HaltedKindKiQueryOkKEOKRo.KEOK.caseOptEq (Be := 0) (Bbody := 19200 * nCorr)
    (HaltedKindDrSimSOKD.KEOK.conseq (listGetOpt_lift_keok_local K (.fst (.snd (.var .zero)))
        (.snd (.snd (.snd (.var .zero)))) rfl rfl (fun ρ' hp' => by
          match ρ' with
          | .cons x0 ρ0 =>
            obtain ⟨hP0, hx0⟩ := hp'
            dsimp only [envHd_cons, envTl_cons, Expr.eval] at hP0 hx0
            subst hx0
            exact hFK ρ0 hP0))
      (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)
    (pureCtrlLocal_keok _ rfl (fun ρ' hp' => by
      match ρ' with
      | .cons x0 ρ0 =>
        obtain ⟨⟨_, hx0⟩, hnone⟩ := hp'
        dsimp only [envHd_cons, envTl_cons, Expr.eval] at hx0 hnone ⊢
        subst hx0
        rw [← hnone])) ?_) (by omega)
  refine HaltedKindKiQueryOkKEOKRo.KEOK.mono (HaltedKindKiQueryOkKEOKRo.KEOK.caseOptEq (Be := 0) (Bbody := 19200 * nCorr)
    (HaltedKindDrSimSOKD.KEOK.conseq (listGetOpt_lift_keok_local K (.fst (.snd (.snd (.var (.succ .zero)))))
        (.snd (.snd (.snd (.var (.succ .zero))))) rfl rfl (fun ρ'' hp'' => by
          match ρ'' with
          | .cons _ (.cons x0 ρ0) =>
            obtain ⟨⟨hP0, hx0⟩, _⟩ := hp''
            dsimp only [envHd_cons, envTl_cons, Expr.eval] at hP0 hx0
            subst hx0
            exact hFK ρ0 hP0))
      (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)
    (pureCtrlLocal_keok _ rfl (fun ρ'' hp'' => by
      match ρ'' with
      | .cons d (.cons x0 ρ0) =>
        obtain ⟨⟨⟨_, hx0⟩, hd⟩, hnone⟩ := hp''
        dsimp only [envHd_cons, envTl_cons, Expr.eval] at hx0 hd hnone ⊢
        subst hx0
        rw [← hd]
        dsimp only
        rw [← hnone])) ?_) (by omega)
  refine HaltedKindKiQueryOkKEOKRo.KEOK.mono (HaltedKindSimExprNqAnd.KEOK.and (Ba := 0) (Bb := 19200 * nCorr)
    (Qa := fun ρ3 b1 => b1 =
      (Expr.and (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.isSomeE
          (Computational.Proofs.E2E.Dsl.LocalSessionStepAux.initPrinOptE (.fst (.var (.succ .zero))))))
        (.not (.fst (.snd (.var (liftVar .zero)))))).eval ρ3)
    (Qb := fun ρ3 b2 => b2 =
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.M3Interfaces.respNotRevealedE nCorr (.var .zero) (.fst (.var (.succ (.succ .zero)))))).eval ρ3)
    (pureCtrlLocal_keok _ rfl (fun _ _ => rfl))
    (respNotRevealed_lift_keok_local hS nCorr hFn (.var .zero) (.fst (.var (.succ (.succ .zero))))
      rfl rfl)
    (fun ρ''' _ _ hP3 h1 h2 => by
      match ρ''' with
      | .cons im (.cons d (.cons x0 ρ0)) =>
        obtain ⟨⟨⟨_, hx0⟩, hd⟩, him⟩ := hP3
        dsimp only [envHd_cons, envTl_cons, Expr.eval] at hx0 hd him h1 h2 ⊢
        subst hx0 h1 h2
        rw [← hd]
        dsimp only
        rw [← him])) (by omega)

private theorem corrTbl_lift_keok_local (hS : SetupFits32 S)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (nCorr : ℕ) (hFn : Fits w nCorr)
    (cpE : EE Γ (.list (CryptoVerification.E2E.Costed.FinT S.N_id)))
    (hcp : isPureCtrlLocal (liftE2EExpr (Pt := Pt) cpE) = true) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.LocalSessionStep.corrTblOfListE nCorr cpE))
      (fun ρ y => y = (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.LocalSessionStep.corrTblOfListE nCorr cpE)).eval ρ)
      (4800 * nCorr) := by
  have hpure : ExprOps IsPureE2EOp
      (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.LocalSessionStep.corrTblOfListE nCorr cpE)) := by
    have h0 := isPureCtrlLocal_noOps _ hcp
    have hpCp : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) cpE) :=
      Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.ExprOps.mono (fun _ hf => hf.elim) _ h0
    exact ⟨hpCp, trivial, trivial, ⟨trivial, trivial⟩, trivial⟩
  refine KEOK.pure _ hpure (fun ρ _ _ => ?_) (fun _ _ _ => rfl) (fun ρ _ _ => ?_)
  · have hcpF : exprFitsW w (aEnc ℓ Pt) (pureifyExpr (liftE2EExpr (Pt := Pt) cpE) hpure.1) ρ := by
      rw [exprFitsW_pureifyExpr]; exact isPureCtrlLocal_fits w (aEnc ℓ Pt) _ hcp ρ
    change Fits w nCorr ∧
      exprFitsW w (aEnc ℓ Pt) (pureifyExpr (liftE2EExpr (Pt := Pt) cpE) hpure.1) ρ ∧
      True ∧ _
    refine ⟨hFn, hcpF, trivial, fun _ u _ => ⟨trivial, ⟨trivial, fin_val_fits_l hWin hS.1 u, ?_⟩,
      trivial⟩⟩
    change Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
      ((atomicPureOps ℓ Pt).ioW (.finVal S.N_id) u + 1))
    rw [finVal_ioW_l (ℓ := ℓ) (Pt := Pt) hS.1 u]
    exact fits_ioW_l hWin (by norm_num)
  · have hcpW : Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork (rkPureOpW ℓ Pt w)
        (pureifyExpr (liftE2EExpr (Pt := Pt) cpE) hpure.1) ρ = 0 :=
      exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure.1 (isPureCtrlLocal_noOps _ hcp))
    have heq : pureifyExpr (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.LocalSessionStep.corrTblOfListE nCorr cpE)) hpure =
        .foldrB nCorr (pureifyExpr (liftE2EExpr (Pt := Pt) cpE) hpure.1)
          (.tconst (.bool false))
          (.tset (.var (.succ .zero)) (Expr.op (O := atomicPureOps ℓ Pt)
            (_root_.ReductionDsl.AtomicPureOp.finVal S.N_id) (.var .zero)) (.bool true)) := rfl
    rw [heq]
    dsimp only [Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork]
    rw [hcpW, Nat.zero_add, Nat.mul_comm 4800 nCorr]
    apply Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX_le_mul
    intro x _
    dsimp only [Expr.eval, env_get_zero_a]
    have hf := finVal_work_l (ℓ := ℓ) (Pt := Pt) (w := w) hS.1 x
    omega

private theorem ikAny_var_keok_local (hS : SetupFits32 S) (nPrins : ℕ) (hFp : Fits w nPrins)
    {Δ : List (Ty (atomicSig ℓ Pt))}
    {P : Env (liftTy (Pt := Pt) (.list (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorPrinEntryTy S)) ::
      .tbl .bool :: .base (.pbytes 32) :: Δ) → Prop}
    (hPre : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) (envHd (envTl (envTl ρ))) ∧
      ∀ pe ∈ envHd ρ, Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) pe.2) :
    let eScan : AE (liftTy (Pt := Pt)
        (.list (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorPrinEntryTy S)) ::
        .tbl .bool :: .base (.pbytes 32) :: Δ) .bool :=
      .anyB nPrins (.var .zero)
        (.and (aopLocal (.pbytesEq 32 32)
            (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))))
          (.tget (.var (.succ (.succ .zero)))
            (aopLocal (.finVal S.N_id) (.fst (.var .zero)))))
    KEOK S ℓ w cap MP hWin qc Q_dom P eScan (fun ρ y => y = eScan.eval ρ) (36800 * nPrins) := by
  intro eScan
  have hpure : ExprOps IsPureE2EOp eScan := by
    simp [eScan, ExprOps, IsPureE2EOp]
  refine KEOK.pure eScan hpure (fun ρ hp _ => ?_) (fun _ _ _ => rfl) (fun ρ hp _ => ?_)
  · match ρ with
    | .cons prVal (.cons ctVal (.cons ikVal ρ0)) =>
      obtain ⟨hikSat, hprSat⟩ := hPre _ hp
      dsimp only [envHd_cons, envTl_cons] at hikSat hprSat
      dsimp only [eScan, aopLocal, pureifyExpr,
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl, exprFitsW, Expr.eval,
        env_get_zero_a, env_get_succ_a]
      refine ⟨hFp, trivial, fun pe hpe => ?_⟩
      have hpeSat := hprSat pe (List.mem_of_mem_take hpe)
      refine ⟨⟨⟨trivial, trivial⟩, trivial,
          fits_ioW_l hWin ((pbytesEq32_ioW_le_l (Pt := Pt) hpeSat hikSat).trans (by norm_num))⟩,
        trivial, trivial, fin_val_fits_l hWin hS.1 pe.1, ?_⟩
      rw [finVal_ioW_l (ℓ := ℓ) (Pt := Pt) hS.1 pe.1]
      exact fits_ioW_l hWin (by norm_num)
  · match ρ with
    | .cons prVal (.cons ctVal (.cons ikVal ρ0)) =>
      obtain ⟨hikSat, hprSat⟩ := hPre _ hp
      dsimp only [envHd_cons, envTl_cons] at hikSat hprSat
      dsimp only [eScan, aopLocal, pureifyExpr,
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl,
        Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork, Expr.eval, env_get_zero_a,
        env_get_succ_a]
      rw [Nat.zero_add]
      refine (loopX_le_mul_mem_l nPrins 36800 prVal (fun pe hpe => by
        have _ := hprSat pe hpe
        have hp1 := pbytesEq32_work_le_l (ℓ := ℓ) (Pt := Pt) hWin hikSat (pa := pe.2)
        have hp2 := finVal_work_l (ℓ := ℓ) (Pt := Pt) (w := w) hS.1 pe.1
        omega)).trans (by omega)

private theorem ikTgetFin_var_keok_local (hS : SetupFits32 S)
    {Δ : List (Ty (atomicSig ℓ Pt))}
    {P : Env (Ty.base (S := atomicSig ℓ Pt) (.fin S.N_id) ::
      liftTy (Pt := Pt) (.list (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorPrinEntryTy S)) ::
      .tbl .bool :: Δ) → Prop} :
    let eGet : AE (Ty.base (S := atomicSig ℓ Pt) (.fin S.N_id) ::
        liftTy (Pt := Pt) (.list (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorPrinEntryTy S)) ::
        .tbl .bool :: Δ) .bool :=
      .tget (.var (.succ (.succ .zero))) (aopLocal (.finVal S.N_id) (.var .zero))
    KEOK S ℓ w cap MP hWin qc Q_dom P eGet (fun ρ y => y = eGet.eval ρ) 4800 := by
  intro eGet
  have hpure : ExprOps IsPureE2EOp eGet := by
    simp [eGet, ExprOps, IsPureE2EOp]
  refine KEOK.pure eGet hpure (fun ρ _ _ => ?_) (fun _ _ _ => rfl) (fun ρ _ _ => ?_)
  · match ρ with
    | .cons u (.cons _ (.cons _ _)) =>
      dsimp only [eGet, aopLocal, pureifyExpr,
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl, exprFitsW, Expr.eval,
        env_get_zero_a, env_get_succ_a]
      refine ⟨trivial, trivial, fin_val_fits_l hWin hS.1 u, ?_⟩
      rw [finVal_ioW_l (ℓ := ℓ) (Pt := Pt) hS.1 u]
      exact fits_ioW_l hWin (by norm_num)
  · match ρ with
    | .cons u (.cons _ (.cons _ _)) =>
      dsimp only [eGet, aopLocal, pureifyExpr,
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl,
        Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork, Expr.eval, env_get_zero_a,
        env_get_succ_a]
      rw [finVal_work_l (ℓ := ℓ) (Pt := Pt) (w := w) hS.1 u]

private theorem instIkACorr_lift_keok_local (hS : SetupFits32 S)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (nCorr nPrins : ℕ)
    (hFc : Fits w nCorr) (hFp : Fits w nPrins)
    (sidE : EE Γ (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT S))
    (ikE : EE Γ (CryptoVerification.E2E.Costed.PB 32))
    (cpE : EE Γ (.list (CryptoVerification.E2E.Costed.FinT S.N_id)))
    (prE : EE Γ (.list (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorPrinEntryTy S)))
    (hsid : isPureCtrlLocal (liftE2EExpr (Pt := Pt) sidE) = true)
    (hik : isPureCtrlLocal (liftE2EExpr (Pt := Pt) ikE) = true)
    (hcp : isPureCtrlLocal (liftE2EExpr (Pt := Pt) cpE) = true)
    (hpr : isPureCtrlLocal (liftE2EExpr (Pt := Pt) prE) = true)
    (hPre : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) ((liftE2EExpr (Pt := Pt) ikE).eval ρ) ∧
      ∀ pe ∈ (liftE2EExpr (Pt := Pt) prE).eval ρ,
        Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) pe.2) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.LocalSessionStep.instIkACorrListE nCorr nPrins sidE ikE cpE prE))
      (fun ρ y => y =
        (liftE2EExpr (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.LocalSessionStep.instIkACorrListE nCorr nPrins sidE ikE cpE prE)).eval ρ)
      (4800 * nCorr + (36800 * nPrins + 4800)) := by
  unfold Computational.Proofs.E2E.Dsl.LocalSessionStep.instIkACorrListE
    Computational.Proofs.E2E.Dsl.LocalSessionStep.instIkACorrTblE
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.orE
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eAny
    Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_refl_wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.ext_step_wk, liftE2EExpr,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.castExprTy,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EOp,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftPureOp]
  have harg : KEOK S ℓ w cap MP hWin qc Q_dom P
      (.pair (liftE2EExpr (Pt := Pt) sidE)
        (.pair (liftE2EExpr (Pt := Pt) ikE)
          (.pair (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.LocalSessionStep.corrTblOfListE nCorr cpE))
            (liftE2EExpr (Pt := Pt) prE))))
      (fun ρ x => x =
        ((liftE2EExpr (Pt := Pt) sidE).eval ρ,
         ((liftE2EExpr (Pt := Pt) ikE).eval ρ,
          ((liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.LocalSessionStep.corrTblOfListE nCorr cpE)).eval ρ,
           (liftE2EExpr (Pt := Pt) prE).eval ρ))))
      (4800 * nCorr) := by
    refine HaltedKindDrSimSOKD.KEOK.conseq
      (KEOK.pair
        (pureCtrlLocal_keok _ hsid (Q := fun ρ x => x = (liftE2EExpr (Pt := Pt) sidE).eval ρ)
          (B := 0) (fun _ _ => rfl))
        (KEOK.pair
          (pureCtrlLocal_keok _ hik (Q := fun ρ x => x = (liftE2EExpr (Pt := Pt) ikE).eval ρ)
            (B := 0) (fun _ _ => rfl))
          (KEOK.pair
            (corrTbl_lift_keok_local hS nCorr hFc cpE hcp)
            (pureCtrlLocal_keok _ hpr (Q := fun ρ x => x = (liftE2EExpr (Pt := Pt) prE).eval ρ)
              (B := 0) (fun _ _ => rfl)))))
      (fun _ h _ => h)
      (fun _ _ _ _ ⟨ha, hb, hc, hd⟩ => Prod.ext ha (Prod.ext hb (Prod.ext hc hd)))
      (by omega)
  refine HaltedKindKiQueryOkKEOKRo.KEOK.letEq harg ?_
  refine HaltedKindKiQueryOkKEOKRo.KEOK.mono (HaltedKindKiQueryOkKEOKRo.KEOK.letEq (Ba := 0) (Bb := 36800 * nPrins + 4800)
    (pureCtrlLocal_keok _ rfl (fun _ _ => rfl)) ?_) (by omega)
  refine HaltedKindKiQueryOkKEOKRo.KEOK.mono (HaltedKindKiQueryOkKEOKRo.KEOK.letEq (Ba := 0) (Bb := 36800 * nPrins + 4800)
    (pureCtrlLocal_keok _ rfl (fun _ _ => rfl)) ?_) (by omega)
  refine HaltedKindKiQueryOkKEOKRo.KEOK.mono (HaltedKindKiQueryOkKEOKRo.KEOK.letEq (Ba := 0) (Bb := 36800 * nPrins + 4800)
    (pureCtrlLocal_keok _ rfl (fun _ _ => rfl)) ?_) (by omega)
  refine HaltedKindKiQueryOkKEOKRo.KEOK.mono (HaltedKindKiQueryOkKEOKRo.KEOK.letEq (Ba := 0) (Bb := 36800 * nPrins + 4800)
    (pureCtrlLocal_keok _ rfl (fun _ _ => rfl)) ?_) (by omega)
  let e2eCtx4 : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
    .list (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorPrinEntryTy S) ::
    .tbl .bool :: CryptoVerification.E2E.Costed.PB 32 ::
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT S ::
    .prod
      (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT S)
      (.prod (CryptoVerification.E2E.Costed.PB 32)
        (.prod (.tbl .bool) (.list (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorPrinEntryTy S)))) :: Γ
  let ctx4 : List (Ty (atomicSig ℓ Pt)) := liftCtx (Pt := Pt) e2eCtx4
  let eL : AE ctx4 .bool :=
    .caseOpt (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.LocalSessionStepAux.initPrinOptE (S := S) (Γ := e2eCtx4)
          (.var (.succ (.succ (.succ .zero))))))
      (.bool true)
      (.tget (.var (.succ (.succ .zero))) (aopLocal (.finVal S.N_id) (.var .zero)))
  let eScan : AE ctx4 .bool :=
    .anyB nPrins (.var .zero)
      (.and (aopLocal (.pbytesEq 32 32)
          (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))))
        (.tget (.var (.succ (.succ .zero)))
          (aopLocal (.finVal S.N_id) (.fst (.var .zero)))))
  refine HaltedKindDrSimSOKD.KEOK.conseq
    (HaltedKindSimExprNqAnd.KEOK.not
      (Qa := fun ρ4 b => b = ((!eL.eval ρ4) && (!eScan.eval ρ4)))
      (Q := fun ρ4 b => b = !((!eL.eval ρ4) && (!eScan.eval ρ4)))
      (HaltedKindSimExprNqAnd.KEOK.and (Ba := 4800) (Bb := 36800 * nPrins)
        (HaltedKindSimExprNqAnd.KEOK.not
          (Qa := fun ρ4 b => b = eL.eval ρ4)
          (Q := fun ρ4 b => b = (!eL.eval ρ4))
          (HaltedKindKiQueryOkKEOKRo.KEOK.mono (HaltedKindKiQueryOkKEOKRo.KEOK.caseOptEq (Be := 0) (Bbody := 4800)
            (pureCtrlLocal_keok _ rfl (fun _ _ => rfl))
            (pureCtrlLocal_keok _ rfl (fun ρ4 hp4 => by
              dsimp only [eL, Expr.eval]
              rw [← hp4.2]))
            (HaltedKindDrSimSOKD.KEOK.conseq (ikTgetFin_var_keok_local hS)
              (fun _ h _ => h)
              (fun ρ5 y hp5 _ hy => by
                rcases ρ5 with _ | ⟨u, ρ4⟩
                dsimp only [eL, envHd_cons, envTl_cons, Expr.eval] at hp5 hy ⊢
                rw [← hp5.2]
                exact hy) le_rfl)) (by omega))
          (fun _ _ _ h => congrArg Bool.not h))
        (HaltedKindSimExprNqAnd.KEOK.not
          (Qa := fun ρ4 b => b = eScan.eval ρ4)
          (Q := fun ρ4 b => b = (!eScan.eval ρ4))
          (ikAny_var_keok_local hS nPrins hFp (fun ρ4 hp4 => by
            rcases ρ4 with _ | ⟨prVal, _ | ⟨ctVal, _ | ⟨ikVal, _ | ⟨sVal, _ | ⟨argsVal, ρ0⟩⟩⟩⟩⟩
            obtain ⟨⟨⟨⟨⟨hP0, hargs⟩, hs⟩, hikV⟩, hct⟩, hprV⟩ := hp4
            dsimp only [envHd_cons, envTl_cons, Expr.eval, env_get_zero_a, env_get_succ_a, liftVar] at hP0 hargs hs hikV hct hprV ⊢
            subst hargs hikV hprV
            exact hPre ρ0 hP0))
          (fun _ _ _ h => congrArg Bool.not h))
        (fun _ _ _ _ h1 h2 => by subst h1 h2; rfl))
      (fun _ _ _ h => congrArg Bool.not h))
    (fun _ h _ => h)
    (fun ρ4 y hp4 _ hy => by
      rcases ρ4 with _ | ⟨prVal, _ | ⟨ctVal, _ | ⟨ikVal, _ | ⟨sVal, _ | ⟨argsVal, ρ0⟩⟩⟩⟩⟩
      obtain ⟨⟨⟨⟨⟨_, hargs⟩, hs⟩, hikV⟩, hct⟩, hprV⟩ := hp4
      dsimp only [eL, eScan, envHd_cons, envTl_cons, Expr.eval, env_get_zero_a, env_get_succ_a,
        liftVar] at hargs hs hikV hct hprV hy ⊢
      subst hargs hs hikV hct hprV
      exact hy)
    (by omega)

private def isNoListTy {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Bool
  | .base _ | .unit | .bool | .nat => true
  | .list _ => false
  | .opt t | .tbl t => isNoListTy t
  | .prod t u | .sum t u => isNoListTy t && isNoListTy u

private theorem prefixUniformShp_noList_eq {ℓ wC bC l₁ l₂ nC : ℕ} {Pt : Type} :
    ∀ (t : Ty (atomicSig ℓ Pt)), isNoListTy t = true →
      prefixUniformShp wC bC l₁ nC t = prefixUniformShp wC bC l₂ nC t
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => rfl
  | .opt t, h | .tbl t, h => prefixUniformShp_noList_eq t h
  | .prod t u, h | .sum t u, h =>
      Prod.ext
        (prefixUniformShp_noList_eq t (Bool.and_eq_true_iff.1 h).1)
        (prefixUniformShp_noList_eq u (Bool.and_eq_true_iff.1 h).2)
  | .list _, h => Bool.noConfusion h

private theorem drvWalk_inst_sat_sid_hdr {S : Setup} {ℓ nIO u : ℕ} {Pt : Type} [BitCodec Pt]
    {σ : (drvTy S ℓ Pt).denote}
    (hσ : Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (prefixDrvWalkShp S ℓ nIO u) σ)
    {d : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ)).denote}
    (hd : d ∈ σ.2.2.2.1) :
    Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S))
      (kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) _) d.1 ∧
    Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.hdrT)
      (kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) _) d.2.1 := by
  have hdSat := hσ.2.2.2.1.2 d hd
  have hSidEq : prefixUniformShp 500 (2 ^ 17) (2 * u) (2 ^ 32)
      (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT (ℓ := ℓ) S)) =
      kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) _ := by
    rw [← prefixUniformShp_eq_kindUniformShp]
    exact prefixUniformShp_noList_eq (l₂ := 0) _ rfl
  have hHdrEq : prefixUniformShp 500 (2 ^ 17) (2 * u) (2 ^ 32)
      (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.hdrT (ℓ := ℓ))) =
      kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) _ := by
    rw [← prefixUniformShp_eq_kindUniformShp]
    exact prefixUniformShp_noList_eq (l₂ := 0) _ rfl
  rw [← hSidEq, ← hHdrEq]
  exact ⟨hdSat.1, hdSat.2.1⟩

set_option maxHeartbeats 800000 in
private theorem prepLocalSm_prefix_keok (b : QueryBudget) (qStart nIO u : ℕ)
    (hS : SetupFits32 S)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hℓ : ℓ < 10 ^ 6)
    (hFqOn : Fits w (onlineClampedBudget b).q_total)
    (hFitIdx : ∀ idx : ℕ, idx ≤ 2 ^ (w - 2) →
      Fits w (nInstOf S (onlineClampedBudget b) qStart + 1 + idx))
    (hFw : Fits w (16 * w * (nIO + 4 * ℓ + 2 ^ 23))) :
    KEOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
      (fun ρ1 : Env [liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)] =>
        Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (prefixDrvWalkShp S ℓ nIO u) (envHd ρ1).1 ∧
        (envHd ρ1).2.1 ≤ 2 ^ (w - 2) ∧
        SmQCtLe ℓ Pt nIO (envHd ρ1).2.2)
      (liftE2EExpr (Pt := Pt)
        (prepLocalSmE2EE (S := S) (P := MP.P) (C := MP.sp.C)
          (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
          (nInstOf S (onlineClampedBudget b) qStart)
          (onlineClampedBudget b).q_total (onlineClampedBudget b).q_total))
      (fun ρ1 y => y = (liftE2EExpr (Pt := Pt)
        (prepLocalSmE2EE (S := S) (P := MP.P) (C := MP.sp.C)
          (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
          (nInstOf S (onlineClampedBudget b) qStart)
          (onlineClampedBudget b).q_total (onlineClampedBudget b).q_total)).eval ρ1)
      (prepB b nIO) := by
  unfold prepLocalSmE2EE
  dsimp only [liftE2EExpr]
  refine HaltedKindKiQueryOkKEOKRo.KEOK.mono
    (B := 19200 * (onlineClampedBudget b).q_total +
      (41600 * (onlineClampedBudget b).q_total + 4800 + filterB nIO))
    (keok_iteEval (Bc := 19200 * (onlineClampedBudget b).q_total)
      (Bbody := 41600 * (onlineClampedBudget b).q_total + 4800 + filterB nIO)
      (HaltedKindSimExprNqAnd.KEOK.not
        (Qa := fun ρ1 flag => flag = (liftE2EExpr (Pt := Pt)
          (drvInstCleanDrvStateE (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT)
            (nInstOf S (onlineClampedBudget b) qStart) (onlineClampedBudget b).q_total
            (.fst (.fst (.snd (.snd (.fst .v0))))) (.fst (.snd (.snd (.snd (.fst .v0)))))
            (.fst (.snd (.snd (.snd (.snd (.fst .v0)))))) (.fst (.snd .v0)))).eval ρ1)
        (Q := fun ρ1 flag => flag = (Expr.not (liftE2EExpr (Pt := Pt)
          (drvInstCleanDrvStateE (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT)
            (nInstOf S (onlineClampedBudget b) qStart) (onlineClampedBudget b).q_total
            (.fst (.fst (.snd (.snd (.fst .v0))))) (.fst (.snd (.snd (.snd (.fst .v0)))))
            (.fst (.snd (.snd (.snd (.snd (.fst .v0)))))) (.fst (.snd .v0))))).eval ρ1)
        (drvInstClean_lift_keok_local (Γ := [prepLocalSmInTy S ℓ])
          hS (nInstOf S (onlineClampedBudget b) qStart) (onlineClampedBudget b).q_total hFqOn
          (.fst (.fst (.snd (.snd (.fst .v0))))) (.fst (.snd (.snd (.snd (.fst .v0)))))
          (.fst (.snd (.snd (.snd (.snd (.fst .v0)))))) (.fst (.snd .v0))
          rfl rfl rfl rfl (fun ρ1 hp1 => by
            match ρ1 with
            | .cons inp _ => exact hFitIdx _ hp1.2.1))
        (fun _ _ _ h => congrArg Bool.not h))
      (pureCtrlLocal_keok _ rfl (fun _ _ => rfl))
      ?_)
    (by unfold prepB prepOuterB; omega)
  refine HaltedKindKiQueryOkKEOKRo.KEOK.mono (B := 0 + (41600 * (onlineClampedBudget b).q_total + 4800 + filterB nIO))
    (keok_caseOptEval (Be := 0)
      (Bbody := 41600 * (onlineClampedBudget b).q_total + 4800 + filterB nIO)
      (HaltedKindDrSimSOKD.KEOK.conseq (listGetOpt_lift_keok_local (Γ := [prepLocalSmInTy S ℓ])
          (nInstOf S (onlineClampedBudget b) qStart)
          (.fst (.snd (.snd (.snd (.fst .v0))))) (.fst (.snd .v0))
          rfl rfl (fun ρ1 hp1 => by
            match ρ1 with
            | .cons inp _ => exact hFitIdx _ hp1.2.1))
        (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)
      (pureCtrlLocal_keok _ rfl (fun _ _ => rfl))
      ?_) (by omega)
  refine HaltedKindKiQueryOkKEOKRo.KEOK.mono (B := 0 + (41600 * (onlineClampedBudget b).q_total + 4800 + filterB nIO))
    (keok_caseOptEval (Be := 0)
      (Bbody := 41600 * (onlineClampedBudget b).q_total + 4800 + filterB nIO)
      (HaltedKindDrSimSOKD.KEOK.conseq (listGetOpt_lift_keok_local
          (Γ := [Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
          (nInstOf S (onlineClampedBudget b) qStart)
          (.fst (.snd (.snd (.snd (.snd (.fst .v1)))))) (.fst (.snd .v1))
          rfl rfl (fun ρ2 hp2 => by
            match ρ2 with
            | .cons _ (.cons inp _) => exact hFitIdx _ hp2.1.2.1))
        (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)
      (pureCtrlLocal_keok _ rfl (fun _ _ => rfl))
      ?_) (by omega)
  refine HaltedKindKiQueryOkKEOKRo.KEOK.mono
    (B := (4800 * (onlineClampedBudget b).q_total +
      (36800 * (onlineClampedBudget b).q_total + 4800)) + filterB nIO)
    (keok_letEval
      (Ba := 4800 * (onlineClampedBudget b).q_total +
        (36800 * (onlineClampedBudget b).q_total + 4800))
      (Bb := filterB nIO)
      (instIkACorr_lift_keok_local
        (Γ := [Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eInstMetaTy S ℓ,
          Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
        hS (onlineClampedBudget b).q_total (onlineClampedBudget b).q_total
        hFqOn hFqOn (.fst .v1) (.fst (.fst (.snd .v1))) (.fst (.snd (.fst .v2)))
        (.fst (.fst (.fst .v2))) rfl rfl rfl rfl (fun ρ3 hp3 => by
          match ρ3 with
          | .cons _ (.cons d (.cons inp _)) =>
            obtain ⟨⟨hPin, hdGet⟩, _⟩ := hp3
            dsimp only [envHd_cons, envTl_cons] at hPin hdGet
            have hdMem : d ∈ inp.1.2.2.2.1 := by
              dsimp only [listGetOptE, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
                Env.get, liftVar] at hdGet
              exact List.mem_of_mem_take (foldr_opt_mem _ _ d hdGet.symm)
            have hdSat := hPin.1.2.2.2.1.2 d hdMem
            have hprList := hPin.1.1.1.2
            exact ⟨hdSat.2.1.1, fun pe hpe => (hprList pe hpe).2⟩))
      ?_) (by omega)
  refine HaltedKindKiQueryOkKEOKRo.KEOK.mono (B := 0 + filterB nIO)
    (keok_iteEval (Bc := 0) (Bbody := filterB nIO)
      (HaltedKindKiQueryOkKEOKRo.KEOK.struct _ rfl (fun _ _ => rfl))
      (HaltedKindKiQueryOkKEOKRo.KEOK.mono (B := 0) (noop_keok _ ?_ (fun ρ4 hp4 _ => ?_) (fun _ _ => rfl)) (Nat.zero_le _))
      ?_) (by omega)
  · simp [emptySmRespE, listSetE, setInstMetaAcceptE,
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr, ExprOps,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  · match ρ4 with
    | .cons _ (.cons _ (.cons _ (.cons inp _))) =>
      obtain ⟨⟨⟨hPin, _⟩, _⟩, _⟩ := hp4
      dsimp only [envHd_cons, envTl_cons] at hPin
      have hFle : ∀ m0, m0 ≤ nInstOf S (onlineClampedBudget b) qStart + 1 + inp.2.1 →
          Fits w m0 := fun m0 hm0 => by
        have := hFitIdx inp.2.1 hPin.2.1; unfold Fits at this ⊢; omega
      have hK : Fits w (nInstOf S (onlineClampedBudget b) qStart) := hFle _ (by omega)
      have h0 : Fits w 0 := hFle 0 (by omega)
      have h1 : Fits w 1 := hFle 1 (by omega)
      simp only [emptySmRespE, listSetE, setInstMetaAcceptE, liftE2EExpr, exprFitsW, Expr.eval,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get, liftVar, foldr_cnt_fst, foldr_cons_snd_len,
        true_and, and_true, hK, h0, h1]
      intro j x _
      have htk := List.length_take_le (nInstOf S (onlineClampedBudget b) qStart)
        inp.1.2.2.2.2.1
      refine ⟨hFle _ (by simp only [List.length_drop]; omega),
        ⟨⟨hFle _ (by simp only [List.length_drop]; omega),
          hFle _ (by simp only [List.length_drop]; omega)⟩, ?_⟩,
        hFle _ (by simp only [List.length_drop]; omega)⟩
      split <;> trivial
  · refine HaltedKindKiQueryOkKEOKRo.KEOK.mono (B := 0 + filterB nIO)
      (keok_caseOptEval (Be := 0) (Bbody := filterB nIO)
        (HaltedKindKiQueryOkKEOKRo.KEOK.struct _ rfl (fun _ _ => rfl))
        (HaltedKindKiQueryOkKEOKRo.KEOK.struct _ rfl (fun _ _ => rfl))
        ?_) (by omega)
    refine HaltedKindKiQueryOkKEOKRo.KEOK.mono (B := filterB nIO + 0)
      (keok_caseOptEval (a := liftTy (Pt := Pt) CryptoVerification.E2E.Costed.smQT)
        (Be := filterB nIO) (Bbody := 0)
        (filterLocalSmQuery_lift_keok (MP := MP)
          (Γ := [Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ, .bool,
            Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eInstMetaTy S ℓ,
            Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
          hWin hS hPt hℓ hFw
          (.fst .v2) (.fst .v3) (.fst (.snd .v3)) (.snd (.snd .v4))
          rfl rfl rfl rfl (fun ρ5 hp5 => by
            match ρ5 with
            | .cons _ (.cons _ (.cons _ (.cons d (.cons inp _)))) =>
              obtain ⟨⟨⟨⟨hPin, hdGet⟩, _⟩, _⟩, _⟩ := hp5
              dsimp only [envHd_cons, envTl_cons] at hPin hdGet
              have hdMem : d ∈ inp.1.2.2.2.1 := by
                dsimp only [listGetOptE, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
                  Env.get, liftVar] at hdGet
                exact List.mem_of_mem_take (foldr_opt_mem _ _ d hdGet.symm)
              have ⟨hSid, hHdr⟩ := drvWalk_inst_sat_sid_hdr hPin.1 hdMem
              dsimp only [liftE2EExpr,
                Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftExpr, Expr.eval,
                Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Env.get, liftVar]
              exact ⟨hSid, hHdr, hPin.2.2⟩))
        (HaltedKindKiQueryOkKEOKRo.KEOK.struct _ rfl (fun _ _ => rfl))
        (HaltedKindKiQueryOkKEOKRo.KEOK.struct _ rfl (fun _ _ => rfl))) (by omega)

private theorem keok_pair_true {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : AE Γ a} {eb : AE Γ b}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea (fun _ _ => True) 0)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom P eb (fun _ _ => True) 0) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair ea eb) (fun _ _ => True) 0 :=
  HaltedKindSimBase.KindOK.conseq (KEOK.pair ha hb) (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

private theorem keok_atomicListSetE_zero {K : ℕ} {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (lE : AE Γ (.list t)) (iE : AE Γ .nat) (xE : AE Γ t)
    (hl : isStruct lE = true)
    (hi : isStruct iE = true)
    (hx : isStruct xE = true)
    (hK : Fits w K) (hBound : ∀ ρ, P ρ → Fits w (K + 1 + iE.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicListSetE K lE iE xE) (fun _ _ => True) 0 := by
  refine HaltedKindKiQueryOkKEOKRo.KEOK.letEq (Ba := 0) (Bb := 0) ?harg ?hb1
  case harg =>
    refine HaltedKindKiQueryOkKEOKRo.KEOK.struct _ ?_ (fun _ _ => rfl)
    simp only [isStruct, hl, hi, hx, Bool.and_self]
  case hb1 =>
    refine HaltedKindKiQueryOkKEOKRo.KEOK.letEq (Ba := 0) (Bb := 0) ?hlen ?hb2
    case hlen =>
      have hpLen : ExprOps IsPureE2EOp
          (Expr.len (.fst .v0) : AE (.prod (.list t) (.prod .nat t) :: Γ) .nat) := by
        simp only [ExprOps, Expr.v0]
      exact KEOK.pure (.len (.fst .v0)) hpLen
        (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)
    case hb2 =>
      let fStep : AE (t :: .prod .nat (.list t) :: .nat :: .prod (.list t) (.prod .nat t) :: Γ)
          (.prod .nat (.list t)) :=
        .pair (.add (.fst .v1) (.nat 1))
          (.cons (.ite (.eqN (.add (.add (.fst .v1) (.nat 1)) (.fst (.snd .v3))) .v2)
            (.snd (.snd .v3)) .v0) (.snd .v1))
      have hpl : ExprOps IsPureE2EOp
          (Expr.fst .v1 : AE (.nat :: .prod (.list t) (.prod .nat t) :: Γ) (.list t)) := by
        simp only [ExprOps, Expr.v1]
      have hpz : ExprOps IsPureE2EOp
          (Expr.pair (.nat 0) .nil :
            AE (.nat :: .prod (.list t) (.prod .nat t) :: Γ) (.prod .nat (.list t))) := by
        simp only [ExprOps, and_self]
      have hpf : ExprOps IsPureE2EOp fStep := by
        simp only [fStep, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, and_self]
      have h0f : ExprOps (fun _ => False) fStep := by
        simp only [fStep, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, and_self]
      refine HaltedKindSimBase.KindOK.conseq
        (HaltedKindKEOKProj.KEOK.snd (HaltedKindDrSimSOKD.KEOK.foldrB_pure (hWin := hWin) (K := K) (M := K)
        (a := t) (b := .prod .nat (.list t))
        (l := .fst .v1) (z := .pair (.nat 0) .nil) (f := fStep)
        (Bl := 0) (Bz := 0) (Bf := 0)
        (ElemP := fun _ _ => True) (AccP := fun _ m acc => acc.1 = m ∧ acc.2.length = m)
        hpl hpz hpf hK ?hfL ?hfZ ?hfS))
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
      case hfL =>
        exact HaltedKindKiQueryOkKEOKRo.KEOK.struct _ rfl fun _ _ => ⟨Nat.min_le_left K _, fun _ _ => trivial⟩
      case hfZ =>
        exact KEOK.pure (.pair (.nat 0) .nil) hpz
          (fun ρ _ _ => (exprFitsW_pureifyExpr (.pair (.nat 0) .nil) hpz ρ).2
            ⟨by unfold exprFitsW; unfold Fits at hK ⊢; omega, trivial⟩)
          (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => le_rfl)
      case hfS =>
        intro m hm
        refine KEOK.pure fStep hpf (fun ρf hPf _ => ?_) (fun ρf hPf _ => ?_) (fun ρf _ _ => ?_)
        · rcases ρf with _ | ⟨x, _ | ⟨⟨acc1, acc2⟩, _ | ⟨L, _ | ⟨⟨pl, pi, px⟩, ρ⟩⟩⟩⟩
          obtain ⟨⟨⟨hPρ, hpEq⟩, -⟩, -, hm1, hm2⟩ := hPf
          have hBi : Fits w (K + 1 + pi) := by
            have h0 := hBound ρ hPρ
            have hp2 : (pi : ℕ) = iE.eval ρ := congrArg (fun q => q.2.1) hpEq
            rwa [hp2]
          rw [exprFitsW_pureifyExpr]
          have hacc1 : (acc1 : ℕ) = m := hm1
          have hacc2 : acc2.length = m := hm2
          have hFit1 : Fits w 1 := by unfold Fits at hBi ⊢; omega
          have hFitM1 : Fits w ((acc1 : ℕ) + 1) := by
            rw [hacc1]; unfold Fits at hBi ⊢; omega
          have hFitMI : Fits w ((acc1 : ℕ) + 1 + (pi : ℕ)) := by
            rw [hacc1]; unfold Fits at hBi ⊢; omega
          have hFitL1 : Fits w (acc2.length + 1) := by unfold Fits at hBi ⊢; omega
          exact ⟨⟨trivial, hFit1, hFitM1⟩,
            ⟨⟨⟨⟨trivial, hFit1, hFitM1⟩, trivial, hFitMI⟩, trivial⟩,
              (ite_self True).symm ▸ trivial⟩,
            trivial, hFitL1⟩
        · rcases ρf with _ | ⟨x, _ | ⟨⟨acc1, acc2⟩, _ | ⟨L, _ | ⟨p, ρ⟩⟩⟩⟩
          obtain ⟨-, -, hm1, hm2⟩ := hPf
          have hacc1 : (acc1 : ℕ) = m := hm1
          have hacc2 : acc2.length = m := hm2
          exact ⟨congrArg (· + 1) hacc1, congrArg (· + 1) hacc2⟩
        · exact Nat.le_of_eq (exprWork_eq_zero_of_noOps (rkPureOpW ℓ Pt w)
            (pureifyExpr fStep hpf) ρf (exprOps_noOps_pureifyExpr fStep hpf h0f))

omit [BitCodec Pt] in
private theorem lift_finishLocalSmE2EE_eq (K : ℕ) :
    liftE2EExpr (Pt := Pt)
      (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) K) =
      let in0 : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          [finishLocalSmInTy S ℓ] (finishLocalSmInTy S ℓ) := .v0
      let ctx0 := Expr.fst (.snd (.snd in0))
      let qf0 := Expr.fst (.snd (.snd (.snd in0)))
      let resp0 := Expr.fst (.snd (.snd (.snd (.snd in0))))
      let im0 := Expr.fst (.snd ctx0)
      let ikc0 := Expr.snd (.snd ctx0)
      let in1 : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          [Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eInstMetaTy S ℓ, finishLocalSmInTy S ℓ]
          (finishLocalSmInTy S ℓ) := .v1
      let s1 := Expr.fst in1
      let ix1 := Expr.fst (.snd in1)
      let ctx1 := Expr.fst (.snd (.snd in1))
      let gs'1 := Expr.snd (.snd (.snd (.snd (.snd in1))))
      let d1 := Expr.fst ctx1
      let base1 := Expr.fst s1
      let cp1 := Expr.fst (.snd s1)
      let adv1 := Expr.fst (.snd (.snd s1))
      let insts1 := Expr.fst (.snd (.snd (.snd s1)))
      let metas1 := Expr.fst (.snd (.snd (.snd (.snd s1))))
      let tail1 := Expr.snd (.snd (.snd (.snd (.snd s1))))
      let dEnc' := Expr.pair (.fst d1) (.pair (.fst (.snd d1))
        (.pair (.fst (.snd (.snd d1))) (.pair (.fst (.snd (.snd (.snd d1))))
          (.pair (.fst (.snd (.snd (.snd (.snd d1))))) (.some gs'1)))))
      .letE (liftE2EExpr (Pt := Pt)
          (.ite (.and (.not (.fst im0)) (isBobAcceptSmRespE qf0 resp0))
            (setInstMetaAcceptE im0 ikc0) im0))
        (.pair (liftE2EExpr (Pt := Pt) base1)
          (.pair (liftE2EExpr (Pt := Pt) cp1)
            (.pair (liftE2EExpr (Pt := Pt) adv1)
              (.pair (atomicListSetE K (liftE2EExpr (Pt := Pt) insts1)
                  (liftE2EExpr (Pt := Pt) ix1) (liftE2EExpr (Pt := Pt) dEnc'))
                (.pair (atomicListSetE K (liftE2EExpr (Pt := Pt) metas1)
                    (liftE2EExpr (Pt := Pt) ix1) .v0)
                  (liftE2EExpr (Pt := Pt) tail1)))))) := rfl

omit [BitCodec Pt] in
private theorem finRetE_eq (Γ' : List (Ty (atomicSig ℓ Pt))) (bOn : QueryBudget) (qSt : ℕ) :
    finRetE (S := S) (MP := MP) Γ' bOn qSt =
      Expr.pair (.fst .v0)
        (.pair (appLiftE
            (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) (nInstOf S bOn qSt))
            (.pair (.fst (.fst .v4))
              (.pair (.fst (.snd .v4))
                (.pair (.snd (.snd .v2))
                  (.pair (.fst (.snd .v2))
                    (.pair (.fst .v0) (.fst (.snd .v0))))))))
          (atomicListSetE (nInstOf S bOn qSt) (.snd (.fst .v4)) (.fst (.snd .v4))
            (.snd (.snd .v0)))) := rfl

private theorem keok_finRetE {Γ' : List (Ty (atomicSig ℓ Pt))}
    {P : Env (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ') → Prop}
    (bOn : QueryBudget) (qSt : ℕ)
    (hFitK : Fits w (nInstOf S bOn qSt))
    (hBound : ∀ ρ, P ρ →
      Fits w (nInstOf S bOn qSt + 1 +
        (ρ.get (.succ (.succ (.succ (.succ .zero))))).2.1)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (finRetE (S := S) (MP := MP) Γ' bOn qSt) (fun _ _ => True) 0 := by
  rw [finRetE_eq]
  refine keok_pair_true (HaltedKindKiQueryOkKEOKRo.KEOK.struct _ rfl fun _ _ => trivial) ?_
  refine keok_pair_true ?hFinish ?hSessSet
  case hFinish =>
    refine HaltedKindDrSimSOKD.KEOK.appLiftE (Ba := 0) (Bf := 0)
      (a := finishLocalSmInTy S ℓ) (b := Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ)
      (f := finishLocalSmE2EE (S := S) (nInstOf S bOn qSt))
      (Qa := fun _ x =>
        Fits w (nInstOf S bOn qSt + 1 +
          (Expr.fst (.snd (.var Var.zero)) :
            AE [liftTy (Pt := Pt) (finishLocalSmInTy S ℓ)] .nat).eval (.cons x .nil)))
      (Qb := fun _ _ => True)
      ?hArg ?hBody (fun _ _ _ _ _ _ => trivial)
    case hArg =>
      exact HaltedKindKiQueryOkKEOKRo.KEOK.struct _ rfl fun ρ hP => hBound ρ hP
    case hBody =>
      rw [lift_finishLocalSmE2EE_eq]
      refine HaltedKindKiQueryOkKEOKRo.KEOK.letEq (Ba := 0) (Bb := 0)
        (HaltedKindKiQueryOkKEOKRo.KEOK.struct _ rfl fun _ _ => rfl) ?_
      refine keok_pair_true (HaltedKindKiQueryOkKEOKRo.KEOK.struct _ rfl fun _ _ => trivial) ?_
      refine keok_pair_true (HaltedKindKiQueryOkKEOKRo.KEOK.struct _ rfl fun _ _ => trivial) ?_
      refine keok_pair_true (HaltedKindKiQueryOkKEOKRo.KEOK.struct _ rfl fun _ _ => trivial) ?_
      refine keok_pair_true ?hInstSet ?_
      · exact keok_atomicListSetE_zero _ _ _ rfl rfl rfl hFitK fun ρ2 hP2 => by
          rcases ρ2 with _ | ⟨im', _ | ⟨in0, _⟩⟩
          exact hP2.1.choose_spec.2
      · refine keok_pair_true ?hMetaSet (HaltedKindKiQueryOkKEOKRo.KEOK.struct _ rfl fun _ _ => trivial)
        exact keok_atomicListSetE_zero _ _ _ rfl rfl rfl hFitK fun ρ2 hP2 => by
          rcases ρ2 with _ | ⟨im', _ | ⟨in0, _⟩⟩
          exact hP2.1.choose_spec.2
  case hSessSet =>
    exact keok_atomicListSetE_zero _ _ _ rfl rfl rfl hFitK fun ρ hP => hBound ρ hP

end GlueHelpers

/-- **Direct `compFitsW` for `haltedStepLocalSmGenC` on `prefixLiftIface`** (ZERO `DecidableEq Pt`
or `SampleableType Pt` binders, ZERO `ModelPrimBundle`). -/
theorem haltedStepLocalSmGenC_prefix_compFitsW {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (MP : ModelPrimArgs ℓ Pt)
    (hWin : RAMWordWindow w)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hA : MPrimGuardOn A)
    {u k : ℕ} (hu : u ≤ 2 * prefixQTot b qStart qs + 2)
    (h2u : 2 * u ≤ k) (hk8 : k ≤ 4 * u + 4) (hk1 : k + 1 ≤ 2 ^ 144)
    {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ρ : Env (stepCtx S ℓ Pt Γ'))
    (hEnv : EnvFitsW w (@sEnc (atomicSig ℓ Pt) _) ρ)
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ (sessionIOBound ℓ qep n) u)
      (ρ.get (.succ .zero)))
    (hSem : PrefixStateSem S ℓ b qStart u (ρ.get (.succ .zero)))
    (hGs : KindGsInv S ℓ (ρ.get (.succ .zero)))
    (hGsK : ∀ d ∈ (ρ.get (.succ .zero)).1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) gs)
    (hQ : ∃ t : (BhG S ℓ).Domain,
      (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n ∧
      (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr (ρ.get .zero)) :
    let qInst := Finset.sup (Finset.range qStart) qs
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
      (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
        (haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
          (onlineClampedBudget b) qStart qInst qep (Γ := stepCtx S ℓ Pt Γ')
          .v1 (.fst .v0) (.snd .v0)))
      ρ := by
  intro qInst
  let _ : DecidableEq Pt := Classical.decEq Pt
  let qc := compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)
  let Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop := fun _ _ => True
  let nIO := sessionIOBound ℓ qep n
  have hS : SetupFits32 S := ⟨H.hS_id, H.hS_recv, H.hS_opk, H.hS_noopk, H.hS_sopk, H.hS_snoopk⟩
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 :=
    fun p => (H.hPt512 p).trans (by decide)
  have hFqOn : Fits w (onlineClampedBudget b).q_total :=
    H.fits_linear (by have := onlineClampedBudget_q_total_le b; omega)
  have hFitK : Fits w (nInstOf S (onlineClampedBudget b) qStart) :=
    H.fits_linear (by have : nInstOf S (onlineClampedBudget b) qStart ≤ qStart := Nat.min_le_left _ _; omega)
  have hFitIdx : ∀ idx : ℕ, idx ≤ 2 ^ (w - 2) →
      Fits w (nInstOf S (onlineClampedBudget b) qStart + 1 + idx) := by
    intro idx hidx
    have hK : nInstOf S (onlineClampedBudget b) qStart ≤ qStart := Nat.min_le_left _ _
    have hqStartW := H.hqTot_w
    have h4 : 2 ^ w = 2 ^ (w - 2) * 4 := by
      have hw64 := hWin.1
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have hF' : 2 ^ 39 * (qStart + 2) < 2 ^ (w - 2) * 4 := by
      have hle : 2 ^ 39 * (qStart + 2) ≤
          2 ^ 39 * (b.q_total + qStart + (∑ i ∈ Finset.range qStart, qs i) + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [← h4]; exact lt_of_le_of_lt hle hqStartW
    unfold Fits; rw [h4]
    generalize 2 ^ (w - 2) = a at hF' hidx ⊢
    omega
  have hFqArm : Fits w (qInst + stepQepC qInst qep + k + 2 ^ 34) := by
    refine H.fits_linear ?_
    have hqI := H.hqInst_le
    have hqep : stepQepC qInst qep ≤ qInst + 4 := Nat.min_le_right _ _
    have hu' : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2 := hu
    omega
  have hFw : Fits w (16 * w * (nIO + 4 * ℓ + 2 ^ 23)) := by
    have h1 := H.fits_opIo (io := nIO + 4 * ℓ + 2 ^ 23 - 1) (by
      have := H.hnIO_18; dsimp only [nIO]; omega)
    have hEq : (nIO + 4 * ℓ + 2 ^ 23 - 1) + 1 = nIO + 4 * ℓ + 2 ^ 23 := by omega
    rw [hEq] at h1
    exact h1
  let PStep : Env (stepCtx S ℓ Pt Γ') → Prop := fun ρs =>
    Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) (ρs.get (.succ .zero)) ∧
    PrefixStateSem S ℓ b qStart u (ρs.get (.succ .zero)) ∧
    KindGsInv S ℓ (ρs.get (.succ .zero)) ∧
    (∀ d ∈ (ρs.get (.succ .zero)).1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) gs) ∧
    ∃ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO ∧
      (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr (ρs.get .zero)
  have hShpPre : ∀ ρs : Env (stepCtx S ℓ Pt Γ'), PStep ρs →
      StepShpPre S ℓ Pt k (envHd (envTl ρs)) := by
    intro ρs hp
    rcases ρs with _ | ⟨x, _ | ⟨s, ρ'⟩⟩
    exact stepShpPre_of_prefixReach h2u hp.1 hp.2.1 hp.2.2.2.1
  have hTrA := trArmKCOK_17_cap17 S ℓ Pt MP w hWin hℓ hPt768
  have hChA := chArmKCOK17 S ℓ Pt MP w hWin (2 ^ 17) (by omega) (by decide) hPt768
  have hRtA := recvTailKCOK_xq17 S ℓ Pt MP w hWin (2 ^ 17) (by omega) le_rfl hPt768
  have hKCOK : ∃ B, KCOK S ℓ w (2 ^ 17) MP hWin qc Q_dom PStep
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl
        (onlineClampedBudget b) qStart qInst qep (Γ := stepCtx S ℓ Pt Γ')
        .v1 (.fst .v0) (.snd .v0))
      (fun _ _ => True) B := by
    let Bsend := HaltedKindSendArmClose.sendArmHandleBudget ℓ qInst (stepQepC qInst qep)
    let Brecv := HaltedKindRecvTailKCOK.recvTailBudget (HaltedKindH7AsmInst.dlArmBudget17 w ℓ)
      HaltedKindRecvTailKCOK.ijArmBudget17 HaltedKindRecvTailKCOK.crArmBudget17
      ℓ qInst (stepQepC qInst qep) nIO
    let Barm := max Bsend Brecv
    let Bbody := (0 + (2 * negInitBudget17 + trackK)) + ((0 + (0 + Barm)) + 0)
    refine ⟨0 + ((0 + prepB b nIO) + (0 + Bbody)), ?_⟩
    -- top
    refine HaltedKindDrSimSOKD.KCOK.bind (Qa := fun ρs y => y = (topE (MP := MP) Γ').eval ρs)
      (Bc := 0) (Bk := (0 + prepB b nIO) + (0 + Bbody))
      (HaltedKindDrSimSOKD.KCOK.ret (HaltedKindKiQueryOkKEOKRo.KEOK.struct (B := 0) _ rfl fun _ _ => rfl)) ?_
    -- prep
    refine HaltedKindDrSimSOKD.KCOK.bind (Qa := fun ρ2 y =>
        y = (prepE (MP := MP) Γ' (onlineClampedBudget b) qStart).eval ρ2)
      (Bc := 0 + prepB b nIO) (Bk := 0 + Bbody)
      (HaltedKindDrSimSOKD.KCOK.ret (HaltedKindDrSimSOKD.KEOK.appLiftE (Ba := 0) (Bf := prepB b nIO)
        (a := prepLocalSmInTy S ℓ)
        (Qa := fun ρ2 x =>
          x = ((.pair (.fst (.fst .v0)) (.snd .v0)) :
            Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ))).eval ρ2 ∧
          Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (prefixDrvWalkShp S ℓ nIO u) x.1 ∧
          x.2.1 ≤ 2 ^ (w - 2) ∧ SmQCtLe ℓ Pt nIO x.2.2)
        (Qb := fun ρ1 y => y = (liftE2EExpr (Pt := Pt)
          (prepLocalSmE2EE (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT)
            (nInstOf S (onlineClampedBudget b) qStart)
            (onlineClampedBudget b).q_total (onlineClampedBudget b).q_total)).eval ρ1)
        (HaltedKindKiQueryOkKEOKRo.KEOK.struct (B := 0) _ rfl fun ρ2 hp2 => by
          rcases ρ2 with _ | ⟨top, ρs⟩
          obtain ⟨hP, htop⟩ := hp2
          dsimp only [envHd_cons, envTl_cons] at hP htop
          subst htop
          obtain ⟨hReach, -, -, -, t, ht, hq⟩ := hP
          exact ⟨rfl, hReach.1, qenc_idx_le hq, smQCtLe_of_qenc ht hq⟩)
        (HaltedKindDrSimSOKD.KEOK.conseq (prepLocalSm_prefix_keok (qc := qc) (Q_dom := Q_dom)
            b qStart nIO u hS hPt768 hℓ hFqOn hFitIdx hFw)
          (fun ρ1 h1 _ => by
            rcases ρ1 with _ | ⟨x, _⟩
            exact h1.choose_spec.2.2)
          (fun _ _ _ _ hy => hy) le_rfl)
        (fun ρ2 x y _ hQa hQb => by
          dsimp only [prepE, stOps,
            Computational.Proofs.E2E.Dsl.CompositionHaltedReds.haltedDrStepOps,
            Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.mkHaltedDrStepOps,
            Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftE, Expr.eval]
          rw [hQa.1] at hQb
          rw [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Expr_eval]
          rcases ρ2 with _ | ⟨_, _⟩
          exact hQb))) ?_
    -- caseSum prep
    refine HaltedKindDrSimSOKD.KCOK.caseSum_pure (by trivial) (Qe := fun ρ3 y => envHd ρ3 = y)
      (Be := 0) (Bbody := Bbody)
      (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial)
        (fun ρ3 _ _ => by rcases ρ3 with _ | ⟨x, ρ3⟩; rfl)
        (fun _ _ _ => le_rfl)) ?_ ?_
    · exact HaltedKindDrSimSOKD.KCOK.ret (HaltedKindKiQueryOkKEOKRo.KEOK.struct (B := Bbody) _ rfl fun _ _ => trivial)
    -- tracker
    refine HaltedKindDrSimSOKD.KCOK.bind (Qa := fun _ sh => SessArmOK ℓ k sh)
      (Bc := 0 + (2 * negInitBudget17 + trackK)) (Bk := (0 + (0 + Barm)) + 0)
      (HaltedKindDrSimSOKD.KCOK.ret ?_) ?_
    · have hTrk : KEOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
          (fun ρ3 : Env (trkCtx S ℓ Pt Γ') =>
            ((PStep (envTl (envTl (envTl ρ3))) ∧
              envHd (envTl (envTl ρ3)) = (topE (MP := MP) Γ').eval (envTl (envTl (envTl ρ3)))) ∧
              envHd (envTl ρ3) = (prepE (MP := MP) Γ' (onlineClampedBudget b) qStart).eval
                (envTl (envTl ρ3))) ∧
              envHd (envTl ρ3) = .inr (envHd ρ3))
          (trackE (MP := MP) Γ' (onlineClampedBudget b) qStart) (fun _ _ => True)
          (0 + (2 * negInitBudget17 + trackK)) := by
        refine KEOK.caseOpt (Q := fun _ _ => True) (Bbody := 2 * negInitBudget17 + trackK)
          (getOpt_keok (nInstOf S (onlineClampedBudget b) qStart) _ _ rfl rfl fun ρ3 hp3 => by
            rcases ρ3 with _ | ⟨act, _ | ⟨po, _ | ⟨top, ρs⟩⟩⟩
            dsimp only [envHd_cons, envTl_cons] at hp3
            obtain ⟨⟨⟨hP, htop⟩, _⟩, _⟩ := hp3
            subst htop
            obtain ⟨_, _, _, _, _, _, hq⟩ := hP
            exact hFitIdx _ (qenc_idx_le hq))
          (HaltedKindDrSimSOKD.KEOK.conseq (initTrackZero_keok hℓ (by decide)
              (spqrQryOK_negInit_xq17_sharp S ℓ w Pt MP hWin) (by decide))
            (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial) le_rfl)
          (HaltedKindKiQueryOkKEOKRo.KEOK.struct _ rfl fun _ _ => trivial)
      have hT := HaltedKindFinishStartCert.KEOK.post_and_ksupp hTrk
        (kSupp_of_nf (trackE_shp_step (MP := MP) (cap := 2 ^ 17) hWin
          (onlineClampedBudget b) qStart k PStep hShpPre))
      exact HaltedKindDrSimSOKD.KEOK.conseq hT (fun _ h _ => h) (fun _ _ _ _ h => h.2) le_rfl
    -- arm dispatch + finRetE
    refine HaltedKindDrSimSOKD.KCOK.bind (Qa := fun _ _ => True)
      (Bc := 0 + (0 + Barm)) (Bk := 0) ?_
      (HaltedKindDrSimSOKD.KCOK.ret (keok_finRetE (onlineClampedBudget b) qStart hFitK fun ρ5 hp5 => by
        rcases ρ5 with _ | ⟨y, _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρs⟩⟩⟩⟩⟩
        dsimp only [envHd_cons, envTl_cons] at hp5
        obtain ⟨⟨⟨⟨⟨hP, htop⟩, _⟩, _⟩, _⟩, _⟩ := hp5
        subst htop
        obtain ⟨_, _, _, _, _, _, hq⟩ := hP
        exact hFitIdx _ (qenc_idx_le hq)))
    refine HaltedKindDrSimSOKD.KCOK.caseSum_pure (by trivial)
      (Qe := fun ρ4 y => (tagE (MP := MP) Γ').eval ρ4 = y) (Be := 0) (Bbody := 0 + Barm)
      (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial) (fun _ _ _ => rfl)
        (fun _ _ _ => le_rfl)) ?_ ?_
    · -- Tr arm
      refine HaltedKindDrSimSOKD.KCOK.conseq (hTrA k qInst (stepQepC qInst qep) le_rfl hk1 hFqArm
        _ _ (.fst .v2) .v1 .v0 0
        (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial)
          (fun ρ5 h5 _ => by
            rcases ρ5 with _ | ⟨a, _ | ⟨sh, _ | ⟨act, ρ3⟩⟩⟩
            exact armShpIn_of_stepArmPre (MP := MP) (onlineClampedBudget b) qStart k PStep hShpPre
              (.cons sh (.cons act ρ3)) h5.1)
          (fun _ _ _ => le_rfl)))
        (fun _ h _ => h) (fun _ _ _ _ h => h) (by dsimp only [Barm, Bsend]; omega)
    refine HaltedKindDrSimSOKD.KCOK.caseSum_pure (by trivial) (Qe := fun ρ5 y => envHd ρ5 = y)
      (Be := 0) (Bbody := Barm)
      (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial)
        (fun ρ5 _ _ => by rcases ρ5 with _ | ⟨x, ρ5⟩; rfl)
        (fun _ _ _ => le_rfl)) ?_ ?_
    · -- Ch arm
      refine HaltedKindDrSimSOKD.KCOK.conseq (hChA k qInst (stepQepC qInst qep) le_rfl hk1 hFqArm
        _ _ (.fst .v3) .v2 .v0 0
        (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial)
          (fun ρ6 h6 _ => by
            rcases ρ6 with _ | ⟨a, _ | ⟨tg, _ | ⟨sh, _ | ⟨act, ρ3⟩⟩⟩⟩
            exact armShpIn_of_stepArmPre (MP := MP) (onlineClampedBudget b) qStart k PStep hShpPre
              (.cons sh (.cons act ρ3)) h6.1.1)
          (fun _ _ _ => le_rfl)))
        (fun _ h _ => h) (fun _ _ _ _ h => h) (by dsimp only [Barm, Bsend]; omega)
    · -- RecvTail arm
      refine HaltedKindDrSimSOKD.KCOK.conseq (hRtA k qInst (stepQepC qInst qep) nIO le_rfl hk1
        (by unfold Fits at hFqArm ⊢; omega) hFw _ _ (.fst .v3) .v2 .v0 0
        (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial)
          (fun ρ6 h6 _ => by
            rcases ρ6 with _ | ⟨tl, _ | ⟨tg, _ | ⟨sh, _ | ⟨act, ρ3⟩⟩⟩⟩
            obtain ⟨⟨hApre, htag⟩, htl⟩ := h6
            have h1 := armShpIn_of_stepArmPre (MP := MP) (onlineClampedBudget b) qStart k PStep
              hShpPre (.cons sh (.cons act ρ3)) hApre
            rcases ρ3 with _ | ⟨po, _ | ⟨top, ρs⟩⟩
            obtain ⟨hP, htop, hpo, hinr, -⟩ :=
              (stepArmPre_cons (MP := MP) PStep (fun _ sh => SessArmOK ℓ k sh)
                (onlineClampedBudget b) qStart sh act po top ρs).1 hApre
            have h2 : GsTransWF ℓ act.1 := by
              obtain ⟨hmem, hgsOpt⟩ :=
                HaltedKindPrepGhostSem.appLiftPrep_inr_mem (stOps ℓ MP) _ _ _ _ _ act
                  (hpo.symm.trans hinr)
              subst htop
              rcases ρs with _ | ⟨x, _ | ⟨s, ρ'⟩⟩
              exact hP.2.2.1 _ hmem act.1 hgsOpt
            have h3 : RecvTailCtLe ℓ Pt nIO tl := by
              obtain ⟨_, _, _, _, t, ht, hq⟩ := hP
              subst htop
              have hact : act.2.1 = .inr (.inr tl) := by
                have htg : act.2.1 = .inr tg := htag
                have htl' : tg = .inr tl := htl
                rw [htg, htl']
              refine tag_recvTailCtLe_of_prep_inr (onlineClampedBudget b) qStart ρs act
                (hpo.symm.trans hinr) nIO (fun tail0 h0 => ?_) tl hact
              have hq' : (e2eTargetGameCodecSat S ℓ Pt w).qenc t =
                  .inr ((ρs.get .zero).1, .inr (.inr tail0)) := by
                rw [hq, ← h0]
              obtain ⟨hd1, hd2⟩ := recvTail_ctLe_of_qenc t ht hq'
              rcases tail0 with x | x | x
              · exact hd1 x rfl
              · exact hd2 x rfl
              · trivial
            exact ⟨h1, h2, h3⟩)
          (fun _ _ _ => le_rfl)))
        (fun _ h _ => h) (fun _ _ _ _ h => h) (by dsimp only [Barm, Brecv]; omega)
  obtain ⟨B, hK⟩ := hKCOK
  have hFitsK : compFitsW w (@sEnc (atomicSig ℓ Pt) _)
      (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
      (lowerKindC S ℓ MP w (hwPos hWin)
        (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl
          (onlineClampedBudget b) qStart qInst qep (Γ := stepCtx S ℓ Pt Γ')
          .v1 (.fst .v0) (.snd .v0)))
      ρ :=
    hK.sok.fits ρ ⟨hShp, hSem, hGs, hGsK, hQ⟩ hEnv
  exact compFitsW_lowerPrefixOpC_of_lowerKindC (2 ^ 17) hA
    (sameKeySessNoQ_haltedStepLocalSmGenC (onlineClampedBudget b) qStart qInst qep
      (Γ := stepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0))
    ρ hFitsK

/-- **Unconditional tight `compFitsW` for `haltedStepLocalSmGenC`** (`k := 2 * u`, ZERO extra
numeric hypotheses across `64 ≤ w ≤ 192`, consuming `GsTight S ℓ u`). -/
theorem haltedStepLocalSmGenC_prefix_compFitsW_tight {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (MP : ModelPrimArgs ℓ Pt)
    (hWin : RAMWordWindow w)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hA : MPrimGuardOn A)
    {u : ℕ} (hu : u ≤ 2 * prefixQTot b qStart qs + 2)
    {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ρ : Env (stepCtx S ℓ Pt Γ'))
    (hEnv : EnvFitsW w (@sEnc (atomicSig ℓ Pt) _) ρ)
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ (sessionIOBound ℓ qep n) u)
      (ρ.get (.succ .zero)))
    (hSem : PrefixStateSem S ℓ b qStart u (ρ.get (.succ .zero)))
    (hGs : KindGsInv S ℓ (ρ.get (.succ .zero)))
    (hTight : GsTight S ℓ u (ρ.get (.succ .zero)))
    (hQ : ∃ t : (BhG S ℓ).Domain,
      (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n ∧
      (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr (ρ.get .zero)) :
    let qInst := Finset.sup (Finset.range qStart) qs
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
      (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
        (haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
          (onlineClampedBudget b) qStart qInst qep (Γ := stepCtx S ℓ Pt Γ')
          .v1 (.fst .v0) (.snd .v0)))
      ρ :=
  haltedStepLocalSmGenC_prefix_compFitsW MP hWin H hℓ hA hu le_rfl (by omega)
    (by have := four_qTot_add_five_le_144 H; omega) ρ hEnv hShp hSem hGs hTight hQ

end StepCompFitsW

/-! ## §3. Walker Shape `Sat (prefixReachShp S ℓ nIO (u + 1))` for `haltedStepLocalSmGenC` -/

section StepWalkerShp

/-- List-length cap `≤ L` on the five lists (`trans`, `chall`, `comp`, `leaks`, `corrs`) inside
`gsAtomicTy ℓ Pt`. -/
private def GsListLenLe {ℓ : ℕ} {Pt : Type} (L : ℕ) (gs : (gsAtomicTy ℓ Pt).denote) : Prop :=
  gs.2.2.2.2.2.2.1.length ≤ L ∧
  gs.2.2.2.2.2.2.2.1.length ≤ L ∧
  gs.2.2.2.2.2.2.2.2.1.length ≤ L ∧
  gs.2.2.2.2.2.2.2.2.2.2.1.length ≤ L ∧
  gs.2.2.2.2.2.2.2.2.2.2.2.length ≤ L

private theorem gsListLenLe_mono {ℓ : ℕ} {Pt : Type} {L₁ L₂ : ℕ} (h : L₁ ≤ L₂)
    {gs : (gsAtomicTy ℓ Pt).denote} (hgs : GsListLenLe L₁ gs) : GsListLenLe L₂ gs :=
  ⟨hgs.1.trans h, hgs.2.1.trans h, hgs.2.2.1.trans h, hgs.2.2.2.1.trans h, hgs.2.2.2.2.trans h⟩

private theorem gsListLenLe_of_prefixGs {ℓ u : ℕ} {Pt : Type} [BitCodec Pt]
    {gs : (gsAtomicTy ℓ Pt).denote}
    (h : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt)
      (prefixUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * u) (4 * u + 4 + 2 ^ 32) _) gs) :
    GsListLenLe (2 * u) gs :=
  ⟨h.2.2.2.2.2.2.1.1, h.2.2.2.2.2.2.2.1.1, h.2.2.2.2.2.2.2.2.1.1,
   h.2.2.2.2.2.2.2.2.2.2.1.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩

private theorem sat_prefixGs_of_gsShpK_and_len {ℓ u k : ℕ} {Pt : Type} [BitCodec Pt]
    (hk : k + 1 ≤ 4 * (u + 1) + 4)
    {gs : (gsAtomicTy ℓ Pt).denote}
    (hShp : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) gs)
    (hLen : GsListLenLe (2 * (u + 1)) gs) :
    Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt)
      (prefixUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * (u + 1))
        (4 * (u + 1) + 4 + 2 ^ 32) _) gs := by
  have hEp : k + 1 + 2 ^ 32 ≤ 4 * (u + 1) + 4 + 2 ^ 32 := by omega
  have hShp' : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt)
      (prefixUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (k + 1)
        (4 * (u + 1) + 4 + 2 ^ 32) _) gs := by
    unfold gsShpK at hShp
    rw [← prefixUniformShp_eq_kindUniformShp] at hShp
    exact sat_mono (aEnc ℓ Pt) _ _ _ _ (prefixUniformShp_le le_rfl le_rfl le_rfl hEp _) hShp
  rcases gs with ⟨st, b, win, ep, idx, tL, trs, chall, comp, mx, leaks, corrs⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hShp'
  exact ⟨h1, h2, h3, h4, h5, h6, ⟨hLen.1, h7.2⟩, ⟨hLen.2.1, h8.2⟩, ⟨hLen.2.2.1, h9.2⟩,
    h10, ⟨hLen.2.2.2.1, h11.2⟩, ⟨hLen.2.2.2.2, h12.2⟩⟩

private theorem foldr_ite_cons_len_le {α : Type} (p : α → List α → Bool) :
    ∀ xs : List α,
      (xs.foldr (fun x acc => if p x acc = true then x :: acc else acc) []).length ≤ xs.length
  | [] => le_rfl
  | x :: xs => by
      dsimp only [List.foldr]
      split_ifs
      · exact Nat.succ_le_succ (foldr_ite_cons_len_le p xs)
      · exact (foldr_ite_cons_len_le p xs).trans (Nat.le_succ _)

private theorem eq_some_of_ite {α : Type} {c : Prop} [Decidable c] {a b : Option α} {x : α}
    (h : (if c then a else b) = some x) : (c ∧ a = some x) ∨ (¬ c ∧ b = some x) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact Or.inl ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h; exact Or.inr ⟨hc, h⟩

private theorem length_ite_cons_le {α : Type} {c : Prop} [Decidable c] {a : α} {xs : List α} {L : ℕ}
    (h : xs.length ≤ L) : (if c then a :: xs else xs).length ≤ L + 1 := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, List.length_cons]; exact Nat.succ_le_succ h
  · simp only [hc, ↓reduceIte]; exact h.trans (Nat.le_succ _)

private theorem length_ite_else_cons_le {α : Type} {c : Prop} [Decidable c] {a : α} {xs : List α}
    {L : ℕ} (h : xs.length ≤ L) : (if c then xs else a :: xs).length ≤ L + 1 := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h.trans (Nat.le_succ _)
  · simp only [hc, ↓reduceIte, List.length_cons]; exact Nat.succ_le_succ h

private theorem gsListLen_ite_leak {ℓ L : ℕ} {Pt : Type} {c : Prop} [Decidable c]
    {s0 s1 : (gsAtomicTy ℓ Pt).denote}
    (h0 : s0.2.2.2.2.2.2.1.length ≤ L ∧ s0.2.2.2.2.2.2.2.1.length ≤ L ∧
          s0.2.2.2.2.2.2.2.2.1.length ≤ L ∧ s0.2.2.2.2.2.2.2.2.2.2.1.length ≤ L + 1 ∧
          s0.2.2.2.2.2.2.2.2.2.2.2.length ≤ L)
    (h1 : s1.2.2.2.2.2.2.1.length ≤ L ∧ s1.2.2.2.2.2.2.2.1.length ≤ L ∧
          s1.2.2.2.2.2.2.2.2.1.length ≤ L ∧ s1.2.2.2.2.2.2.2.2.2.2.1.length ≤ L + 1 ∧
          s1.2.2.2.2.2.2.2.2.2.2.2.length ≤ L) :
    let s := if c then s0 else s1
    s.2.2.2.2.2.2.1.length ≤ L ∧ s.2.2.2.2.2.2.2.1.length ≤ L ∧
    s.2.2.2.2.2.2.2.2.1.length ≤ L ∧ s.2.2.2.2.2.2.2.2.2.2.1.length ≤ L + 1 ∧
    s.2.2.2.2.2.2.2.2.2.2.2.length ≤ L := by
  by_cases hc : c
  · simpa only [hc, ↓reduceIte] using h0
  · simpa only [hc, ↓reduceIte] using h1

private theorem e2eEpMgmtE_len {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (Δ qep : ℕ)
    (sE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ (e2eGsTy ℓ))
    (pE bE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) {L : ℕ}
    (h : GsListLenLe L ((liftE2EExpr (Pt := Pt) sE).eval ρ))
    (s1 : (gsAtomicTy ℓ Pt).denote)
    (hs1 : (liftE2EExpr (Pt := Pt) (e2eEpMgmtE Δ qep sE pE bE)).eval ρ = some s1) :
    s1.2.2.2.2.2.2.1.length ≤ L ∧
    s1.2.2.2.2.2.2.2.1.length ≤ L ∧
    s1.2.2.2.2.2.2.2.2.1.length ≤ L ∧
    s1.2.2.2.2.2.2.2.2.2.2.1.length ≤ L + 1 ∧
    s1.2.2.2.2.2.2.2.2.2.2.2.length ≤ L := by
  simp only [e2eEpMgmtE, e2eLeakE, e2eGsMk, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsLeaks,
    e2eGsCorrs, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, liftVar, env_get_zero_a, env_get_succ_a] at hs1
  dsimp only [GsListLenLe] at h
  rcases eq_some_of_ite hs1 with ⟨_, hs2⟩ | ⟨_, hs2⟩
  · rcases eq_some_of_ite hs2 with ⟨_, hnone⟩ | ⟨_, hsome⟩
    · cases hnone
    · obtain rfl := Option.some.inj hsome
      exact gsListLen_ite_leak
        ⟨h.1, h.2.1, h.2.2.1, Nat.succ_le_succ h.2.2.2.1, h.2.2.2.2⟩
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans (Nat.le_succ _), h.2.2.2.2⟩
  · rcases eq_some_of_ite hs2 with ⟨_, hnone⟩ | ⟨_, hsome⟩
    · cases hnone
    · obtain rfl := Option.some.inj hsome
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans (Nat.le_succ _), h.2.2.2.2⟩

private theorem e2eRecordE_len {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (q Δ : ℕ)
    (sE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ (e2eGsTy ℓ))
    (pE : Expr _ Γ .bool) (st'E : Expr _ Γ CryptoVerification.E2E.Costed.GhostStT)
    (posE : Expr _ Γ CryptoGames.SM.posTy) (msgE : Expr _ Γ CryptoVerification.E2E.Costed.PlainT)
    (ctE : Expr _ Γ (CryptoVerification.E2E.Costed.B 32)) (chE : Expr _ Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) {L : ℕ}
    (h1 : ((liftE2EExpr (Pt := Pt) sE).eval ρ).2.2.2.2.2.2.1.length ≤ L)
    (h2 : ((liftE2EExpr (Pt := Pt) sE).eval ρ).2.2.2.2.2.2.2.1.length ≤ L)
    (h3 : ((liftE2EExpr (Pt := Pt) sE).eval ρ).2.2.2.2.2.2.2.2.1.length ≤ L)
    (h4 : ((liftE2EExpr (Pt := Pt) sE).eval ρ).2.2.2.2.2.2.2.2.2.2.1.length ≤ L + 1)
    (h5 : ((liftE2EExpr (Pt := Pt) sE).eval ρ).2.2.2.2.2.2.2.2.2.2.2.length ≤ L) :
    GsListLenLe (L + 1)
      ((liftE2EExpr (Pt := Pt) (e2eRecordE q Δ sE pE st'E posE msgE ctE chE)).eval ρ) := by
  simp only [GsListLenLe, e2eRecordE, e2eGsMk, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsLeaks,
    e2eGsCorrs, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, liftVar, env_get_zero_a, env_get_succ_a]
  refine ⟨?_, length_ite_cons_le h2, length_ite_else_cons_le h3, h4, h5.trans (Nat.le_succ _)⟩
  simp only [List.length_cons, List.length_map, List.length_take]
  exact Nat.succ_le_succ ((Nat.min_le_right _ _).trans h1)

private theorem e2eAcceptE_len {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (q : ℕ)
    (sE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ (e2eGsTy ℓ))
    (pE : Expr _ Γ .bool) (st'E : Expr _ Γ CryptoVerification.E2E.Costed.GhostStT)
    (posE : Expr _ Γ CryptoGames.SM.posTy)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) {L : ℕ}
    (h : GsListLenLe L ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    GsListLenLe L ((liftE2EExpr (Pt := Pt) (e2eAcceptE q sE pE st'E posE)).eval ρ) := by
  dsimp only [GsListLenLe] at h
  dsimp only [GsListLenLe, e2eAcceptE, e2eDeleteE, e2eGsMk, e2eGsTrans, e2eGsChall, e2eGsComp,
    e2eGsLeaks, e2eGsCorrs, liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftExpr, Expr.eval, Expr.v0,
    Expr.v1, Expr.v2, Env.get, liftVar]
  refine ⟨?_, ?_, ?_, h.2.2.2.1, h.2.2.2.2⟩
  · exact (foldr_ite_cons_len_le _ _).trans (by simp only [List.length_take]; exact (Nat.min_le_right _ _).trans h.1)
  · exact (foldr_ite_cons_len_le _ _).trans (by simp only [List.length_take]; exact (Nat.min_le_right _ _).trans h.2.1)
  · exact (foldr_ite_cons_len_le _ _).trans (by simp only [List.length_take]; exact (Nat.min_le_right _ _).trans h.2.2.1)

private theorem liftE2EExpr_some_eval {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) (.some e)).eval ρ = some ((liftE2EExpr (Pt := Pt) e).eval ρ) := rfl

private theorem liftE2EExpr_pair_eval {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {a b : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (ea : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a)
    (eb : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ b)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) (.pair ea eb)).eval ρ =
      ((liftE2EExpr (Pt := Pt) ea).eval ρ, (liftE2EExpr (Pt := Pt) eb).eval ρ) := rfl

private theorem finishSendBody_len_and_sh {S : Setup} {ℓ w cap : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt}
    (hWin : RAMWordWindow w) (q u : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env (sendJoinedTy ℓ Pt :: Γ) → Prop}
    (hP : ∀ ρ, P ρ →
      (∀ v, (envHd ρ).1 = some v → GsListLenLe (2 * u + 1) v.2.2) ∧
      GsListLenLe (2 * u) (envHd ρ).2.1 ∧ SessArmOK ℓ (2 * u) (envHd ρ).2.2.1) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (finishHaltedSendBodyC (e2eKeyIndTargetIface S ℓ Pt) q)
      (fun _ y => GsListLenLe (2 * u + 1) y.2.1 ∧
        (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) y.2.2)) := by
  let A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap
  have kT : ∀ {Δ t} (c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Δ t) (Q : Env Δ → Prop),
      KSuppNF S ℓ MP w (hwPos hWin) A Q c (fun _ _ => True) := fun _ _ _ _ _ _ => trivial
  have kET : ∀ {Δ t} (e : Expr (KO ℓ MP) Δ t) (Q : Env Δ → Prop),
      KESuppNF S ℓ MP w (hwPos hWin) A Q e (fun _ _ => True) := fun _ _ _ _ _ _ => trivial
  refine HaltedKindKSupp.KSuppNF.and ?_ (finishHaltedSendBody_shShp hWin q (2 * u) fun ρ hp => (hP ρ hp).2.2)
  unfold finishHaltedSendBodyC
  refine HaltedKindKSuppCong.KSuppNF.caseOpt
    (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Γ)) o => o = (envHd ρ).1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ _ => by cases ρ; rfl) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
      rcases ρ with _ | ⟨z, ρ⟩; exact gsListLenLe_mono (Nat.le_succ _) (hP _ hp.1).2.1
  · refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _ _) ?_
    refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (kET _ _) ?_ ?_
    · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨y, _ | ⟨v, _ | ⟨z, ρ⟩⟩⟩; exact gsListLenLe_mono (Nat.le_succ _) (hP _ hp.1.1.1).2.1
    · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨y, _ | ⟨v, _ | ⟨z, ρ⟩⟩⟩; exact (hP _ hp.1.1.1).1 v hp.1.1.2.symm

private theorem trArm_len_and_sh {S : Setup} {ℓ w cap : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt}
    (hWin : RAMWordWindow w) (q qep u : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)}
    {shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)}
    {argE : Expr (KO ℓ MP) Γ
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.trArgAtomicTy ℓ Pt)}
    (hgs : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      P gsE (fun _ gs => GsListLenLe (2 * u) gs))
    (hsh : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      P shE (fun _ sh => SessArmOK ℓ (2 * u) sh)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (haltedDrTrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
      (fun _ y => GsListLenLe (2 * u + 1) y.2.1 ∧
        (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) y.2.2)) := by
  let A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap
  have kT : ∀ {Δ t} (c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Δ t) (Q : Env Δ → Prop),
      KSuppNF S ℓ MP w (hwPos hWin) A Q c (fun _ _ => True) := fun _ _ _ _ _ _ => trivial
  have kET : ∀ {Δ t} (e : Expr (KO ℓ MP) Δ t) (Q : Env Δ → Prop),
      KESuppNF S ℓ MP w (hwPos hWin) A Q e (fun _ _ => True) := fun _ _ _ _ _ _ => trivial
  unfold haltedDrTrArmC
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) _)).denote) =>
      GsListLenLe (2 * u) x.1 ∧ SessArmOK ℓ (2 * u) x.2.1)
    (HaltedKindKSuppCong.KESuppNF.pair hgs
      (HaltedKindKSuppCong.KESuppNF.pair (R := fun _ p => SessArmOK ℓ (2 * u) p.1) hsh (kET _ _)
        fun _ _ _ _ h _ => h)
      fun _ _ _ _ h1 h2 => ⟨h1, h2⟩) ?_
  have hStage : KSuppNF S ℓ MP w (hwPos hWin) A
      (fun ρ : Env (.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt)
          (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.trArgAtomicTy ℓ Pt)) :: Γ) =>
        GsListLenLe (2 * u) (envHd ρ).1 ∧ SessArmOK ℓ (2 * u) (envHd ρ).2.1)
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftC
        (e2eKeyIndTargetIface S ℓ Pt) rfl
        (drTrSendStageC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q (2 + 1) qep)
        (.pair (.fst .v0) (.snd (.snd .v0))))
      (fun _ o => ∀ v, o = some v → GsListLenLe (2 * u + 1) v.2.2) := by
    refine HaltedKindKSuppLift.KSuppNF.appLiftC
      (Ra := fun _ (x : (liftTy (Pt := Pt) (e2eTrInTy ℓ)).denote) => GsListLenLe (2 * u) x.1)
      (Rb := fun _ o => ∀ v, o = some v → GsListLenLe (2 * u + 1) v.2.2)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨x, ρ⟩; exact hp.1)
      ?_ (fun _ _ _ _ _ h => h)
    unfold drTrSendStageC
    simp only [liftE2ECoinComp]
    refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (kET _ _)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ _ hv => by cases hv) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _ _) ?_
    refine HaltedKindKSuppCong.KSuppNF.caseOpt
      (Re := fun _ (o : Option (gsAtomicTy ℓ Pt).denote) => ∀ s1, o = some s1 →
        s1.2.2.2.2.2.2.1.length ≤ 2 * u ∧ s1.2.2.2.2.2.2.2.1.length ≤ 2 * u ∧
        s1.2.2.2.2.2.2.2.2.1.length ≤ 2 * u ∧ s1.2.2.2.2.2.2.2.2.2.2.1.length ≤ 2 * u + 1 ∧
        s1.2.2.2.2.2.2.2.2.2.2.2.length ≤ 2 * u)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp s1 hs1 =>
        e2eEpMgmtE_len (Γ := [.prod CryptoVerification.E2E.Costed.BV512 .bool, e2eTrInTy ℓ])
          (2 + 1) qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)
          ρ (by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.1.1.choose_spec.2) s1 hs1)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ _ hv => by cases hv) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _ _) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _ _) ?_
    refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp v hv => ?_
    rw [liftE2EExpr_some_eval] at hv
    obtain rfl := Option.some.inj hv
    rw [liftE2EExpr_pair_eval, liftE2EExpr_pair_eval]
    rcases ρ with _ | ⟨a0, _ | ⟨a1, _ | ⟨s1, _ | ⟨a3, _ | ⟨a4, _⟩⟩⟩⟩⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp.1.1.2 s1 rfl
    exact e2eRecordE_len (q := q) (Δ := 2 + 1) _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
  refine HaltedKindKSupp.KSuppNF.bind (hStage.conseq (fun ρ hp => hp.2) fun _ _ _ h => h) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (z : (sendJoinedTy ℓ Pt).denote) =>
      (∀ v, z.1 = some v → GsListLenLe (2 * u + 1) v.2.2) ∧
      GsListLenLe (2 * u) z.2.1 ∧ SessArmOK ℓ (2 * u) z.2.2.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
      rcases ρ with _ | ⟨o, _ | ⟨x, ρ⟩⟩; exact ⟨hp.2, hp.1.2.1, hp.1.2.2⟩)
    (finishSendBody_len_and_sh hWin q u fun _ hp => hp.2)

private theorem chArm_len_and_sh {S : Setup} {ℓ w cap : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt}
    (hWin : RAMWordWindow w) (q qep u : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)}
    {shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)}
    {argE : Expr (KO ℓ MP) Γ
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.chArgAtomicTy ℓ Pt)}
    (hgs : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      P gsE (fun _ gs => GsListLenLe (2 * u) gs))
    (hsh : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      P shE (fun _ sh => SessArmOK ℓ (2 * u) sh)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (haltedDrChArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
      (fun _ y => GsListLenLe (2 * u + 1) y.2.1 ∧
        (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) y.2.2)) := by
  let A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap
  have kT : ∀ {Δ t} (c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Δ t) (Q : Env Δ → Prop),
      KSuppNF S ℓ MP w (hwPos hWin) A Q c (fun _ _ => True) := fun _ _ _ _ _ _ => trivial
  have kET : ∀ {Δ t} (e : Expr (KO ℓ MP) Δ t) (Q : Env Δ → Prop),
      KESuppNF S ℓ MP w (hwPos hWin) A Q e (fun _ _ => True) := fun _ _ _ _ _ _ => trivial
  unfold haltedDrChArmC
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) _)).denote) =>
      GsListLenLe (2 * u) x.1 ∧ SessArmOK ℓ (2 * u) x.2.1)
    (HaltedKindKSuppCong.KESuppNF.pair hgs
      (HaltedKindKSuppCong.KESuppNF.pair (R := fun _ p => SessArmOK ℓ (2 * u) p.1) hsh (kET _ _)
        fun _ _ _ _ h _ => h)
      fun _ _ _ _ h1 h2 => ⟨h1, h2⟩) ?_
  have hStage : KSuppNF S ℓ MP w (hwPos hWin) A
      (fun ρ : Env (.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt)
          (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.chArgAtomicTy ℓ Pt)) :: Γ) =>
        GsListLenLe (2 * u) (envHd ρ).1 ∧ SessArmOK ℓ (2 * u) (envHd ρ).2.1)
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftC
        (e2eKeyIndTargetIface S ℓ Pt) rfl
        (drChSendStageC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q (2 + 1) qep)
        (.pair (.fst .v0) (.snd (.snd .v0))))
      (fun _ o => ∀ v, o = some v → GsListLenLe (2 * u + 1) v.2.2) := by
    refine HaltedKindKSuppLift.KSuppNF.appLiftC
      (Ra := fun _ (x : (liftTy (Pt := Pt) (e2eChInTy ℓ)).denote) => GsListLenLe (2 * u) x.1)
      (Rb := fun _ o => ∀ v, o = some v → GsListLenLe (2 * u + 1) v.2.2)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨x, ρ⟩; exact hp.1)
      ?_ (fun _ _ _ _ _ h => h)
    unfold drChSendStageC
    simp only [liftE2ECoinComp]
    refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (kET _ _)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ _ hv => by cases hv) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _ _) ?_
    refine HaltedKindKSuppCong.KSuppNF.caseOpt
      (Re := fun _ (o : Option (gsAtomicTy ℓ Pt).denote) => ∀ s1, o = some s1 →
        s1.2.2.2.2.2.2.1.length ≤ 2 * u ∧ s1.2.2.2.2.2.2.2.1.length ≤ 2 * u ∧
        s1.2.2.2.2.2.2.2.2.1.length ≤ 2 * u ∧ s1.2.2.2.2.2.2.2.2.2.2.1.length ≤ 2 * u + 1 ∧
        s1.2.2.2.2.2.2.2.2.2.2.2.length ≤ 2 * u)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp s1 hs1 =>
        e2eEpMgmtE_len (Γ := [.prod CryptoVerification.E2E.Costed.BV512 .bool, e2eChInTy ℓ])
          (2 + 1) qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)
          ρ (by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.1.1.choose_spec.2) s1 hs1)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ _ hv => by cases hv) ?_
    refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (kET _ _)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ _ hv => by cases hv) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _ _) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _ _) ?_
    refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp v hv => ?_
    rw [liftE2EExpr_some_eval] at hv
    obtain rfl := Option.some.inj hv
    rw [liftE2EExpr_pair_eval, liftE2EExpr_pair_eval]
    rcases ρ with _ | ⟨a0, _ | ⟨a1, _ | ⟨s1, _ | ⟨a3, _ | ⟨a4, _⟩⟩⟩⟩⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp.1.1.1.2 s1 rfl
    exact e2eRecordE_len (q := q) (Δ := 2 + 1) _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
  refine HaltedKindKSupp.KSuppNF.bind (hStage.conseq (fun ρ hp => hp.2) fun _ _ _ h => h) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (z : (sendJoinedTy ℓ Pt).denote) =>
      (∀ v, z.1 = some v → GsListLenLe (2 * u + 1) v.2.2) ∧
      GsListLenLe (2 * u) z.2.1 ∧ SessArmOK ℓ (2 * u) z.2.2.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
      rcases ρ with _ | ⟨o, _ | ⟨x, ρ⟩⟩; exact ⟨hp.2, hp.1.2.1, hp.1.2.2⟩)
    (finishSendBody_len_and_sh hWin q u fun _ hp => hp.2)

private theorem dlArm_len_and_sh {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) (q u : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)}
    {shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)}
    {argE : Expr (KO ℓ MP) Γ (.prod .bool (_root_.ReductionDsl.B 32))}
    (hgs : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      P gsE (fun _ gs => GsListLenLe (2 * u) gs))
    (hsh : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      P shE (fun _ sh => SessArmOK ℓ (2 * u) sh)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (haltedDrDlArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ y => GsListLenLe (2 * u + 1) y.2.1 ∧
        (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) y.2.2)) := by
  let A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap
  have kT : ∀ {Δ t} (c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Δ t) (Q : Env Δ → Prop),
      KSuppNF S ℓ MP w (hwPos hWin) A Q c (fun _ _ => True) := fun _ _ _ _ _ _ => trivial
  have kET : ∀ {Δ t} (e : Expr (KO ℓ MP) Δ t) (Q : Env Δ → Prop),
      KESuppNF S ℓ MP w (hwPos hWin) A Q e (fun _ _ => True) := fun _ _ _ _ _ _ => trivial
  have hDlCore : KSuppNF S ℓ MP w (hwPos hWin) A
      (fun ρ5 : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        GsListLenLe (2 * u) (envHd (envTl (envTl (envTl ρ5)))).1)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (dlCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => GsListLenLe (2 * u + 1) y.2) := by
    simp only [dlCoreUnlifted, drDlArmC, liftE2ECoinComp]
    refine HaltedKindKSupp.KSuppNF.bind
      (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (liftTy (Pt := Pt) (e2eDlArgT ℓ))).denote) =>
        GsListLenLe (2 * u) x.1)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩; exact hp) ?_
    refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (kET _ _)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨x, _⟩; exact gsListLenLe_mono (Nat.le_succ _) hp.1.2) ?_
    refine HaltedKindKSuppCong.KSuppNF.caseOpt (Re := fun _ _ => True) (kET _ _) ?_ ?_
    · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨x, _⟩; exact gsListLenLe_mono (Nat.le_succ _) hp.1.1.2
    · refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _ _) ?_
      refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _ _) ?_
      refine HaltedKindKSuppCong.KSuppNF.caseOpt (Re := fun _ _ => True) (kET _ _) ?_ ?_
      · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩
          exact gsListLenLe_mono (Nat.le_succ _) hp.1.1.1.1.1.2
      · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
          rcases ρ with _ | ⟨v, _ | ⟨_, _ | ⟨_, _ | ⟨r, _ | ⟨x, ρ0⟩⟩⟩⟩⟩
          exact gsListLenLe_mono (Nat.le_succ _)
            (e2eAcceptE_len q (.fst .v4) (.fst (.snd .v4)) (.fst .v0) _
              (.cons v (.cons _ (.cons _ (.cons r (.cons x ρ0))))) hp.1.1.1.1.1.2)
  unfold haltedDrDlArmC
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) _)).denote) =>
      GsListLenLe (2 * u) x.1 ∧ SessArmOK ℓ (2 * u) x.2.1)
    (HaltedKindKSuppCong.KESuppNF.pair hgs
      (HaltedKindKSuppCong.KESuppNF.pair (R := fun _ p => SessArmOK ℓ (2 * u) p.1) hsh (kET _ _)
        fun _ _ _ _ h _ => h)
      fun _ _ _ _ h1 h2 => ⟨h1, h2⟩) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kET _ _) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (y : (Ty.prod (_root_.ReductionDsl.smRT _root_.ReductionDsl.GhostStT) (gsAtomicTy ℓ Pt)).denote) =>
      GsListLenLe (2 * u + 1) y.2) ?_ ?_
  · unfold runLiftedDlCore
    refine HaltedKindKSupp.KSuppNF.bind
      (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsListLenLe (2 * u) x.1)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨_, _ | ⟨x, _⟩⟩; exact hp.1.2.1) ?_
    refine HaltedKindKSupp.KSuppNF.bind
      (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsListLenLe (2 * u) x.1)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨x, _⟩; exact hp.2) ?_
    refine HaltedKindKSupp.KSuppNF.bind
      (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsListLenLe (2 * u) x.1)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨x, _⟩; exact hp.2) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kET _ _) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kET _ _) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kET _ _) ?_
    refine HaltedKindKSuppRen.KSuppNF.renComp wk5Ren hDlCore fun ρ' hp => ?_
    rcases ρ' with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _⟩⟩⟩⟩⟩
    exact ⟨.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 .nil)))),
      hp.1.1.1.2,
      (fun _ v => by
        rcases v with _ | _ | _ | _ | _ | v
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact nomatch v),
      fun _ hy => hy⟩
  · refine HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := fun _ (z : (Ty.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)).denote) =>
        GsListLenLe (2 * u + 1) z.1 ∧
        (ShTrackWF ℓ z.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) z.2))
      (kET _ _)
      (HaltedKindKSuppCong.KESuppNF.pair
        (Ra := fun _ gs' => GsListLenLe (2 * u + 1) gs')
        (Rb := fun _ (sh' : (sessHTy ℓ Pt).denote) =>
          ShTrackWF ℓ sh' → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) sh')
        (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨y, _⟩; exact hp.2)
        (HaltedKindKSuppCong.KESuppNF.pair
          (Ra := fun _ tr' => HaltedKindStepShpDl.KemTailShp ℓ (2 * u) tr')
          (Rb := fun _ (hwL : List (honestWireEntryT ℓ Pt).denote) => hwL.length ≤ 2 * u)
          (kemOnDeliverPost_tailShp q (2 * u) _ _ _ _
            (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
              rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩; exact hp.1.1.2.2.1.1.2.2.2))
          (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩; exact hp.1.1.2.2.1.2.1)
          fun _ tr' hwL _ htail hhwLen hwf =>
            sat_kindSessHShp_of_tail_and_wf (kemTailShp_mono (Nat.le_succ _) htail)
              (hhwLen.trans (Nat.le_succ _)) hwf)
        fun _ _ _ _ h1 h2 => ⟨h1, h2⟩)
      fun _ _ _ _ _ h => h

private theorem ijArm_len_and_sh {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) (q qep u : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)}
    {shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)}
    {argE : Expr (KO ℓ MP) Γ (.prod .bool (_root_.ReductionDsl.B 32))}
    (hgs : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      P gsE (fun _ gs => GsListLenLe (2 * u) gs))
    (hsh : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      P shE (fun _ sh => SessArmOK ℓ (2 * u) sh)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (haltedDrIjArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ y => GsListLenLe (2 * u + 1) y.2.1 ∧
        (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) y.2.2)) := by
  let A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap
  have kT : ∀ {Δ t} (c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Δ t) (Q : Env Δ → Prop),
      KSuppNF S ℓ MP w (hwPos hWin) A Q c (fun _ _ => True) := fun _ _ _ _ _ _ => trivial
  have kET : ∀ {Δ t} (e : Expr (KO ℓ MP) Δ t) (Q : Env Δ → Prop),
      KESuppNF S ℓ MP w (hwPos hWin) A Q e (fun _ _ => True) := fun _ _ _ _ _ _ => trivial
  have hIjCore : KSuppNF S ℓ MP w (hwPos hWin) A
      (fun ρ6 : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ,
          e2eTTop ℓ]) => GsListLenLe (2 * u) (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (ijCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q qep))
      (fun _ y => GsListLenLe (2 * u + 1) y.2) := by
    simp only [ijCoreUnlifted, drIjArmC, liftE2ECoinComp]
    refine HaltedKindKSupp.KSuppNF.bind
      (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (liftTy (Pt := Pt) (e2eDlArgT ℓ))).denote) =>
        GsListLenLe (2 * u) x.1)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩⟩; exact hp) ?_
    refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (kET _ _) ?_ ?_
    · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨x, _⟩; exact gsListLenLe_mono (Nat.le_succ _) hp.1.2
    · refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _ _) ?_
      refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _ _) ?_
      refine HaltedKindKSuppCong.KSuppNF.caseOpt (Re := fun _ _ => True) (kET _ _) ?_ ?_
      · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩
          exact gsListLenLe_mono (Nat.le_succ _) hp.1.1.1.1.2
      · refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (kET _ _) ?_ ?_
        · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩
            exact gsListLenLe_mono (Nat.le_succ _) hp.1.1.1.1.1.2
        · refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (kET _ _) ?_ ?_
          · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
              rcases ρ with _ | ⟨v, _ | ⟨r1, _ | ⟨r2, _ | ⟨x, ρ0⟩⟩⟩⟩
              exact gsListLenLe_mono (Nat.le_succ _)
                (e2eAcceptE_len q (.fst .v3) (.fst (.snd .v3)) (.fst .v0) _
                  (.cons v (.cons r1 (.cons r2 (.cons x ρ0)))) hp.1.1.1.1.1.1.2)
          · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
              rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩
              dsimp only [e2eGsSetWin, e2eGsMk, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsLeaks,
                e2eGsCorrs, liftE2EExpr, Expr.eval, Expr.v0, Expr.v3, Env.get, liftVar]
              exact gsListLenLe_mono (Nat.le_succ _) hp.1.1.1.1.1.1.2
  unfold haltedDrIjArmC
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) _)).denote) =>
      GsListLenLe (2 * u) x.1 ∧ SessArmOK ℓ (2 * u) x.2.1)
    (HaltedKindKSuppCong.KESuppNF.pair hgs
      (HaltedKindKSuppCong.KESuppNF.pair (R := fun _ p => SessArmOK ℓ (2 * u) p.1) hsh (kET _ _)
        fun _ _ _ _ h _ => h)
      fun _ _ _ _ h1 h2 => ⟨h1, h2⟩) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (y : (Ty.prod (_root_.ReductionDsl.smRT _root_.ReductionDsl.GhostStT) (gsAtomicTy ℓ Pt)).denote) =>
      GsListLenLe (2 * u + 1) y.2) ?_ ?_
  · unfold runLiftedIjCore
    refine HaltedKindKSupp.KSuppNF.bind
      (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsListLenLe (2 * u) x.1)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨x, _⟩; exact hp.2.1) ?_
    refine HaltedKindKSupp.KSuppNF.bind
      (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsListLenLe (2 * u) x.1)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨x, _⟩; exact hp.2) ?_
    refine HaltedKindKSupp.KSuppNF.bind
      (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsListLenLe (2 * u) x.1)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨x, _⟩; exact hp.2) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kET _ _) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kET _ _) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kET _ _) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kET _ _) ?_
    refine HaltedKindKSuppRen.KSuppNF.renComp wk6Ren hIjCore fun ρ' hp => ?_
    match ρ', hp with
    | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _)))))),
        ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h3⟩, _⟩, _⟩, _⟩, _⟩ =>
      exact ⟨.cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 .nil))))), h3,
        get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
      exact ⟨hp.2, fun _ => sat_kindSessHShp_succ hp.1.2.2.1⟩

private theorem crArm_len_and_sh {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) (q u : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)}
    {shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)}
    {argE : Expr (KO ℓ MP) Γ .bool}
    (hgs : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      P gsE (fun _ gs => GsListLenLe (2 * u) gs))
    (hsh : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      P shE (fun _ sh => SessArmOK ℓ (2 * u) sh)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (haltedDrCrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ y => GsListLenLe (2 * u + 1) y.2.1 ∧
        (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) y.2.2)) := by
  let A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap
  have kET : ∀ {Δ t} (e : Expr (KO ℓ MP) Δ t) (Q : Env Δ → Prop),
      KESuppNF S ℓ MP w (hwPos hWin) A Q e (fun _ _ => True) := fun _ _ _ _ _ _ => trivial
  have hCrCore : KSuppNF S ℓ MP w (hwPos hWin) A
      (fun ρ6 : Env (liftCtx (Pt := Pt) [.bool, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ,
          e2eTTop ℓ]) => GsListLenLe (2 * u) (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (crCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => GsListLenLe (2 * u + 1) y.2) := by
    simp only [crCoreUnlifted, drCrArmC, liftE2ECoinComp]
    refine HaltedKindKSupp.KSuppNF.bind
      (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) .bool).denote) => GsListLenLe (2 * u) x.1)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩⟩; exact hp) ?_
    refine HaltedKindKSuppCong.KSuppNF.ite (Rb := fun _ _ => True) (kET _ _) ?_ ?_
    · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨x, _⟩; exact gsListLenLe_mono (Nat.le_succ _) hp.1.2
    · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨⟨gs, p⟩, _⟩
        dsimp only [GsListLenLe, e2eAfterCorrAllowedE, e2eLeakE, e2eGsMk, e2eGsTrans, e2eGsChall,
          e2eGsComp, e2eGsLeaks, e2eGsCorrs, liftE2EExpr,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftExpr, Expr.eval,
          Expr.v0, Expr.v1, Env.get, liftVar]
        exact ⟨hp.1.2.1.trans (Nat.le_succ _), hp.1.2.2.1.trans (Nat.le_succ _),
          hp.1.2.2.2.1.trans (Nat.le_succ _), Nat.succ_le_succ hp.1.2.2.2.2.1,
          Nat.succ_le_succ hp.1.2.2.2.2.2⟩
  unfold haltedDrCrArmC
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) _)).denote) =>
      GsListLenLe (2 * u) x.1 ∧ SessArmOK ℓ (2 * u) x.2.1)
    (HaltedKindKSuppCong.KESuppNF.pair hgs
      (HaltedKindKSuppCong.KESuppNF.pair (R := fun _ p => SessArmOK ℓ (2 * u) p.1) hsh (kET _ _)
        fun _ _ _ _ h _ => h)
      fun _ _ _ _ h1 h2 => ⟨h1, h2⟩) ?_
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (y : (Ty.prod (_root_.ReductionDsl.smRT _root_.ReductionDsl.GhostStT) (gsAtomicTy ℓ Pt)).denote) =>
      GsListLenLe (2 * u + 1) y.2) ?_ ?_
  · unfold runLiftedCrCore
    refine HaltedKindKSupp.KSuppNF.bind
      (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsListLenLe (2 * u) x.1)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨x, _⟩; exact hp.2.1) ?_
    refine HaltedKindKSupp.KSuppNF.bind
      (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsListLenLe (2 * u) x.1)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨x, _⟩; exact hp.2) ?_
    refine HaltedKindKSupp.KSuppNF.bind
      (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsListLenLe (2 * u) x.1)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨x, _⟩; exact hp.2) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kET _ _) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kET _ _) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kET _ _) ?_
    refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kET _ _) ?_
    refine HaltedKindKSuppRen.KSuppNF.renComp wk6Ren hCrCore fun ρ' hp => ?_
    match ρ', hp with
    | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _)))))),
        ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h3⟩, _⟩, _⟩, _⟩, _⟩ =>
      exact ⟨.cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 .nil))))), h3,
        get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ hp => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
      exact ⟨hp.2, fun _ => sat_kindSessHShp_succ hp.1.2.2.1⟩

private theorem sat_metas_prefix {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (u : ℕ) (sh : Shp (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eInstMetaTy S ℓ)))
    (metas ms : List (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eInstMetaTy S ℓ).denote)
    (hlen : ms.length ≤ metas.length)
    (hmem : ∀ z ∈ ms, z ∈ metas ∨ ∃ im ∈ metas, z = (true, (true, im.2.2)))
    (hs : Sat (aEnc ℓ Pt)
      (.list (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eInstMetaTy S ℓ)))
      (u, sh) (liftVal (Pt := Pt) (t := .list _) metas)) :
    Sat (aEnc ℓ Pt)
      (.list (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eInstMetaTy S ℓ)))
      (u, sh) (liftVal (Pt := Pt) (t := .list _) ms) := by
  obtain ⟨hl, he⟩ := hs
  simp only [liftVal, List.length_map] at hl he ⊢
  refine ⟨by simpa only [List.length_map] using hlen.trans hl, fun z hz => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
  rcases hmem y hy with h | ⟨im, him, rfl⟩
  · exact he _ (List.mem_map_of_mem h)
  · have hi := he _ (List.mem_map_of_mem him)
    obtain ⟨_, _, r⟩ := im
    exact ⟨trivial, trivial, hi.2.2⟩

private theorem inlRetE_prefixReachShp {S : Setup} {ℓ nIO u k : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qSt : ℕ)
    (ans po top) (ρ : Env (stepCtx S ℓ Pt Γ'))
    (hσ : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) (ρ.get (.succ .zero)))
    (hGsK : ∀ d ∈ (ρ.get (.succ .zero)).1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) gs)
    (htop : top = (topE (MP := MP) Γ').eval ρ)
    (hpo : po = (prepE (MP := MP) Γ' b qSt).eval (.cons top ρ)) (hinl : po = .inl ans) :
    Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (u + 1))
        ((inlRetE (MP := MP) Γ').eval (.cons ans (.cons po (.cons top ρ)))).2 ∧
      (∀ d ∈ ((inlRetE (MP := MP) Γ').eval (.cons ans (.cons po (.cons top ρ)))).2.1.2.2.2.1,
        ∀ gs ∈ d.2.2.2.2.2, Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) gs) := by
  subst htop
  have hPrep := hpo.symm.trans hinl
  let argE : Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) :=
    .pair (.fst (.fst .v0)) (.snd .v0)
  let ρ1 : Env (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') := .cons ((topE (MP := MP) Γ').eval ρ) ρ
  have hx := liftVal_unliftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) (argE.eval ρ1)
  have hPrep' : ((stOps ℓ MP).appLiftE (prepLocalSmE2EE (S := S) (nInstOf S b qSt) b.q_total b.q_total)
      argE).eval ρ1 = .inl ans := hPrep
  rw [(stOps ℓ MP).appLiftE_eval _ argE ρ1 (unliftVal (t := prepLocalSmInTy S ℓ) (argE.eval ρ1)) hx.symm] at hPrep'
  have hσ1 : Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (prefixDrvWalkShp S ℓ nIO u)
      (liftVal (Pt := Pt) (unliftVal (t := prepLocalSmInTy S ℓ) (argE.eval ρ1))).1 := by
    rw [hx]; exact hσ.1
  have hGsK1 : ∀ d ∈ (liftVal (Pt := Pt) (unliftVal (t := prepLocalSmInTy S ℓ) (argE.eval ρ1))).1.2.2.2.1,
      ∀ gs ∈ d.2.2.2.2.2, Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) gs := by
    rw [hx]; exact hGsK
  generalize unliftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) (argE.eval ρ1) = x at hPrep' hσ1 hGsK1
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (nInstOf S b qSt) b.q_total b.q_total).eval
      (.cons x .nil) with
  | inr p => rw [hr] at hPrep'; cases hPrep'
  | inl p =>
    rw [hr] at hPrep'
    have hp : liftVal (Pt := Pt) p = ans := Sum.inl.inj hPrep'
    subst hp
    obtain ⟨ms, hst, hlen, hmem⟩ := prepLocalSmE2EE_eval_inl_st (nInstOf S b qSt) b.q_total b.q_total x p hr
    obtain ⟨a, st⟩ := p
    obtain ⟨⟨b0, cp, adv, insts, metas, tail⟩, rest⟩ := x
    dsimp only at hst hlen hmem
    subst hst
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hσ1
    refine ⟨sat_mono (aEnc ℓ Pt) _ _ _ _ (prefixReachShp_le S ℓ nIO (Nat.le_succ u))
        ⟨⟨h1, h2, h3, h4, sat_metas_prefix u _ metas ms hlen hmem h5, h6⟩, hσ.2⟩,
      fun d hd gs hg => sat_mono (aEnc ℓ Pt) _ _ _ _ (gsShpK_le ℓ Pt (Nat.le_succ k))
        (hGsK1 d hd gs hg)⟩

private theorem liftVal_drv6 {S : Setup} {ℓ : ℕ} {Pt : Type}
    (x1 : (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorBaseTy S ℓ).denote)
    (x2 : (Ty.list (CryptoVerification.E2E.Costed.FinT (ℓ := ℓ) S.N_id)).denote)
    (x3 : (Ty.prod
      (.list (.prod (CryptoVerification.E2E.Costed.FinT (ℓ := ℓ) S.N_id)
        (CryptoVerification.E2E.Costed.FinT (ℓ := ℓ) S.N_recv)))
      (.list (.prod (CryptoVerification.E2E.Costed.FinT (ℓ := ℓ) S.N_id)
        (.prod (CryptoVerification.E2E.Costed.FinT (ℓ := ℓ) S.N_recv)
          (CryptoVerification.E2E.Costed.FinT (ℓ := ℓ) S.N_opk))))).denote)
    (x4 : (Ty.list (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ)).denote)
    (x5 : (Ty.list (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eInstMetaTy S ℓ)).denote)
    (x6 : (Ty.prod (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S)
      (.prod .bool .bool)).denote) :
    liftVal (Pt := Pt) (t := Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
      (x1, x2, x3, x4, x5, x6) =
      (liftVal (Pt := Pt) x1, liftVal (Pt := Pt) x2, liftVal (Pt := Pt) x3,
       liftVal (Pt := Pt) x4, liftVal (Pt := Pt) x5, liftVal (Pt := Pt) x6) := rfl

private theorem liftVal_list_length {ℓ : ℕ} {Pt : Type}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} (xs : List t.denote) :
    (liftVal (Pt := Pt) (t := .list t) xs).length = xs.length :=
  List.length_map _

private theorem liftVal_list_mem {ℓ : ℕ} {Pt : Type}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {xs : List t.denote}
    {z : (liftTy (Pt := Pt) t).denote} :
    z ∈ (liftVal (Pt := Pt) (t := .list t) xs) ↔ ∃ w0 ∈ xs, liftVal (Pt := Pt) w0 = z :=
  List.mem_map

private theorem finRetE_prefixReachShp {S : Setup} {ℓ nIO u k : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {Γ' : List (Ty (atomicSig ℓ Pt))} (b bSem : QueryBudget) (qSt : ℕ)
    (h2u : 2 * u ≤ k)
    (y : (stepOutT ℓ Pt).denote) (ρ4 : Env (armCtx S ℓ Pt Γ'))
    (hσ : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u)
      ((envTl (envTl (envTl (envTl ρ4)))).get (.succ .zero)))
    (hGsK : ∀ d ∈ ((envTl (envTl (envTl (envTl ρ4)))).get (.succ .zero)).1.2.2.2.1,
      ∀ gs ∈ d.2.2.2.2.2, Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) gs)
    (htop : envHd (envTl (envTl (envTl ρ4))) =
      (topE (MP := MP) Γ').eval (envTl (envTl (envTl (envTl ρ4)))))
    (hpo : envHd (envTl (envTl ρ4)) =
      (prepE (MP := MP) Γ' b qSt).eval (envTl (envTl (envTl ρ4))))
    (hinr : envHd (envTl (envTl ρ4)) = .inr (envHd (envTl ρ4)))
    (hSemOut : PrefixStateSem S ℓ bSem qSt (u + 1)
      ((finRetE (MP := MP) Γ' b qSt).eval (.cons y ρ4)).2)
    (hGsImpl : GsWFW (k + 1) y.2.1 →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt)
        (prefixUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * (u + 1))
          (4 * (u + 1) + 4 + 2 ^ 32) _) y.2.1 ∧
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) y.2.1)
    (hShImpl : ShTrackWF ℓ y.2.2 →
      Sat (aEnc ℓ Pt) (sessHTy ℓ Pt) (prefixSessHWalkShp ℓ (u + 1)) y.2.2) :
    Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (u + 1))
        ((finRetE (MP := MP) Γ' b qSt).eval (.cons y ρ4)).2 ∧
      (∀ d ∈ ((finRetE (MP := MP) Γ' b qSt).eval (.cons y ρ4)).2.1.2.2.2.1,
        ∀ gs ∈ d.2.2.2.2.2, Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) gs) := by
  rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
  dsimp only [envHd_cons, envTl_cons] at hσ hGsK htop hpo hinr
  subst htop
  obtain ⟨-, hgsOut, -, hshOut⟩ := hSemOut
  have hPrep := hpo.symm.trans hinr
  have hDmem : act.2.2.1 ∈ (ρ.get (.succ .zero)).1.2.2.2.1 :=
    (HaltedKindPrepGhostSem.appLiftPrep_inr_mem (stOps ℓ MP) _ _ _ _ _ act hPrep).1
  have hMmem : act.2.2.2.1 ∈ (ρ.get (.succ .zero)).1.2.2.2.2.1 :=
    appLiftPrep_inr_meta_mem (stOps ℓ MP) _ _ _ _ _ act hPrep
  have hσ1 := sat_mono (aEnc ℓ Pt) _ _ _ _ (prefixDrvWalkShp_le S ℓ nIO (Nat.le_succ u)) hσ.1
  have hSess1 : Sat (aEnc ℓ Pt) (.list (sessHTy ℓ Pt)) (u + 1, prefixSessHWalkShp ℓ (u + 1))
      ((atomicListSetE (O := KO ℓ MP) (nInstOf S b qSt) (.snd (.fst .v4)) (.fst (.snd .v4)) (.snd (.snd .v0))).eval
        (.cons y (.cons sh (.cons act (.cons po (.cons ((topE (MP := MP) Γ').eval ρ) ρ)))))) := by
    obtain ⟨hl, hsub⟩ := atomicListSetE_sub (O := KO ℓ MP) (nInstOf S b qSt) (.snd (.fst .v4)) (.fst (.snd .v4))
      (.snd (.snd .v0)) (.cons y (.cons sh (.cons act (.cons po (.cons ((topE (MP := MP) Γ').eval ρ) ρ)))))
    refine ⟨hl.trans (hσ.2.1.trans (Nat.le_succ u)), fun z hz => ?_⟩
    rcases hsub z hz with hz | rfl
    · exact sat_mono (aEnc ℓ Pt) _ _ _ z
        (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit.prefixSessHWalkShp_le
          ℓ (Nat.le_succ u)) (hσ.2.2 z hz)
    · exact hShImpl (hshOut y.2.2 hz)
  let argE : Expr (KO ℓ MP) (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ')
      (liftTy (Pt := Pt) (finishLocalSmInTy S ℓ)) :=
    .pair (.fst (.fst .v4))
      (.pair (.fst (.snd .v4))
        (.pair (.snd (.snd .v2))
          (.pair (.fst (.snd .v2))
            (.pair (.fst .v0) (.fst (.snd .v0))))))
  let ρ5 : Env (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ') :=
    .cons y (.cons sh (.cons act (.cons po (.cons ((topE (MP := MP) Γ').eval ρ) ρ))))
  have hx := liftVal_unliftVal (Pt := Pt) (t := finishLocalSmInTy S ℓ) (argE.eval ρ5)
  change ∀ d ∈ (((stOps ℓ MP).appLiftE (finishLocalSmE2EE (S := S) (nInstOf S b qSt)) argE).eval ρ5).2.2.2.1,
    ∀ gs ∈ d.2.2.2.2.2, GsWFW (u + 1) gs at hgsOut
  suffices hMain :
      Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (prefixDrvWalkShp S ℓ nIO (u + 1))
        (((stOps ℓ MP).appLiftE (finishLocalSmE2EE (S := S) (nInstOf S b qSt)) argE).eval ρ5) ∧
      ∀ d ∈ (((stOps ℓ MP).appLiftE (finishLocalSmE2EE (S := S) (nInstOf S b qSt)) argE).eval ρ5).2.2.2.1,
        ∀ gs ∈ d.2.2.2.2.2, Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) gs from
    ⟨⟨hMain.1, hSess1⟩, hMain.2⟩
  rw [(stOps ℓ MP).appLiftE_eval _ argE ρ5 (unliftVal (t := finishLocalSmInTy S ℓ) (argE.eval ρ5)) hx.symm] at hgsOut ⊢
  set x := unliftVal (Pt := Pt) (t := finishLocalSmInTy S ℓ) (argE.eval ρ5)
  generalize hres : (finishLocalSmE2EE (S := S) (nInstOf S b qSt)).eval (.cons x .nil) = res at hgsOut ⊢
  obtain ⟨h1, h2, h3, h6, ⟨hIl, hI⟩, ⟨hMl, hM⟩⟩ := finish_eval_facts (nInstOf S b qSt) x res hres
  have hx1 : liftVal (Pt := Pt) x.1 = (ρ.get (.succ .zero)).1 := by
    have := congrArg Prod.fst hx; exact this
  have hxD : liftVal (Pt := Pt) x.2.2.1.1 = act.2.2.1 := by
    have := congrArg (fun q => q.2.2.1.1) hx; exact this
  have hxM : liftVal (Pt := Pt) x.2.2.1.2.1 = act.2.2.2.1 := by
    have := congrArg (fun q => q.2.2.1.2.1) hx; exact this
  have hxG : liftVal (Pt := Pt) x.2.2.2.2.2 = y.2.1 := by
    have := congrArg (fun q => q.2.2.2.2.2) hx; exact this
  rcases res with ⟨r1, r2, r3, r4, r5, r6⟩
  rcases x with ⟨⟨x1, x2, x3, x4, x5, x6⟩, xr⟩
  dsimp only at h1 h2 h3 h6 hIl hI hMl hM hx1 hxD hxM hxG
  have hmem4 : liftVal (Pt := Pt) x4 = (ρ.get (.succ .zero)).1.2.2.2.1 :=
    congrArg (fun d => d.2.2.2.1) hx1
  have hmem5 : liftVal (Pt := Pt) x5 = (ρ.get (.succ .zero)).1.2.2.2.2.1 :=
    congrArg (fun d => d.2.2.2.2.1) hx1
  rw [← hx1] at hσ1
  rw [liftVal_drv6] at hσ1 hgsOut ⊢
  dsimp only at hσ1 hgsOut ⊢
  obtain ⟨hA, hCp, hAdv, ⟨hIl', hI'⟩, ⟨hMl', hM'⟩, hT⟩ := hσ1
  have hD_sat : Sat (aEnc ℓ Pt) _ (prefixDrvWalkShp S ℓ nIO (u + 1)).2.2.2.1.2 act.2.2.1 := by
    rw [← hmem4] at hDmem; exact hI' act.2.2.1 hDmem
  have hM_sat : Sat (aEnc ℓ Pt) _ (prefixDrvWalkShp S ℓ nIO (u + 1)).2.2.2.2.1.2 act.2.2.2.1 := by
    rw [← hmem5] at hMmem; exact hM' act.2.2.2.1 hMmem
  refine ⟨⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · subst h1; exact hA
  · subst h2; exact hCp
  · subst h3; exact hAdv
  · rw [liftVal_list_length] at hIl' ⊢
    exact hIl.trans hIl'
  · intro z hz
    have hz0 := hz
    rw [liftVal_list_mem] at hz
    obtain ⟨w0, hw0, rfl⟩ := hz
    rcases hI w0 hw0 with hw0 | rfl
    · exact hI' _ (liftVal_list_mem.2 ⟨w0, hw0, rfl⟩)
    · have hD' : Sat (aEnc ℓ Pt) _ (prefixDrvWalkShp S ℓ nIO (u + 1)).2.2.2.1.2
          (liftVal (Pt := Pt) xr.2.1.1) := by
        rw [hxD]; exact hD_sat
      have hgw := hgsOut _ hz0 (liftVal (Pt := Pt) xr.2.2.2.2) (by rw [Option.mem_def]; rfl)
      have hgwk : GsWFW (k + 1) y.2.1 := by
        rw [← hxG]
        exact ⟨Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.ghostSnapWFW_mono
            (by omega) hgw.1,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.ghostSnapWFW_mono
            (by omega) hgw.2⟩
      have hG' : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt)
          (prefixUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * (u + 1))
            (4 * (u + 1) + 4 + 2 ^ 32) _) (liftVal (Pt := Pt) xr.2.2.2.2) := by
        rw [hxG]; exact (hGsImpl hgwk).1
      exact ⟨hD'.1, hD'.2.1, hD'.2.2.1, hD'.2.2.2.1, hD'.2.2.2.2.1, hG'⟩
  · rw [liftVal_list_length] at hMl' ⊢
    exact hMl.trans hMl'
  · intro z hz
    rw [liftVal_list_mem] at hz
    obtain ⟨w0, hw0, rfl⟩ := hz
    rcases hM w0 hw0 with hw0 | rfl | rfl
    · exact hM' _ (liftVal_list_mem.2 ⟨w0, hw0, rfl⟩)
    · rw [hxM]; exact hM_sat
    · have hM'' : Sat (aEnc ℓ Pt) _ (prefixDrvWalkShp S ℓ nIO (u + 1)).2.2.2.2.1.2
          (liftVal (Pt := Pt) xr.2.1.2.1) := by
        rw [hxM]; exact hM_sat
      exact ⟨trivial, trivial, hM''.2.2⟩
  · subst h6; exact hT
  · intro z hz gs hgs
    have hz0 := hz
    rw [liftVal_list_mem] at hz
    obtain ⟨w0, hw0, rfl⟩ := hz
    rcases hI w0 hw0 with hw0 | rfl
    · have hmem' : liftVal (Pt := Pt) w0 ∈ (ρ.get (.succ .zero)).1.2.2.2.1 := by
        rw [← hmem4]; exact liftVal_list_mem.2 ⟨w0, hw0, rfl⟩
      exact sat_mono (aEnc ℓ Pt) _ _ _ _ (gsShpK_le ℓ Pt (Nat.le_succ k)) (hGsK _ hmem' gs hgs)
    · rw [Option.mem_def] at hgs
      have hgsEq : gs = y.2.1 := (Option.some.inj hgs.symm).trans hxG
      subst hgsEq
      have hgw := hgsOut _ hz0 (liftVal (Pt := Pt) xr.2.2.2.2) (by rw [Option.mem_def]; rfl)
      have hgwk : GsWFW (k + 1) y.2.1 := by
        rw [← hxG]
        exact ⟨Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.ghostSnapWFW_mono
            (by omega) hgw.1,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.ghostSnapWFW_mono
            (by omega) hgw.2⟩
      exact (hGsImpl hgwk).2

private theorem pSuppNF_mp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {hw0 : 0 < w} {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t}
    {P : Env Γ → Prop} {Q₁ Q₂ : Env Γ → t.denote → Prop}
    (h1 : PSuppNF ℓ Pt MP w hw0 A P c Q₁)
    (h2 : PSuppNF ℓ Pt MP w hw0 A P c (fun ρ y => Q₁ ρ y → Q₂ ρ y)) :
    PSuppNF ℓ Pt MP w hw0 A P c Q₂ :=
  fun ρ hp y hy => h2 ρ hp y hy (h1 ρ hp y hy)

private theorem pSuppNF_conseq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {hw0 : 0 < w} {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t}
    {P₁ P₂ : Env Γ → Prop} {Q₁ Q₂ : Env Γ → t.denote → Prop}
    (h : PSuppNF ℓ Pt MP w hw0 A P₁ c Q₁)
    (hP : ∀ ρ, P₂ ρ → P₁ ρ) (hQ : ∀ ρ y, P₂ ρ → Q₁ ρ y → Q₂ ρ y) :
    PSuppNF ℓ Pt MP w hw0 A P₂ c Q₂ :=
  fun ρ hp y hy => hQ ρ y hp (h ρ (hP ρ hp) y hy)

/-- **Walker shape preservation (`prefixReachShp u → prefixReachShp (u + 1)` + `gsShpK (k + 1)`)
for `haltedStepLocalSmGenC` on `prefixLiftIface`** (ZERO `DecidableEq Pt` or `SampleableType Pt`
binders, ZERO `ModelPrimBundle`). -/
theorem haltedStepLocalSmGenC_prefixReachShp {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (MP : ModelPrimArgs ℓ Pt)
    (hWin : RAMWordWindow w)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hA : MPrimGuardOn A)
    {u k : ℕ} (hu : u ≤ 2 * prefixQTot b qStart qs + 2)
    (h2u : 2 * u ≤ k) (hk8 : k ≤ 4 * u + 4) (hk1 : k + 1 ≤ 2 ^ 144)
    {Γ' : List (Ty (atomicSig ℓ Pt))} :
    let qInst := Finset.sup (Finset.range qStart) qs
    let nIO := sessionIOBound ℓ qep n
    PSuppNF ℓ Pt MP w (hwPos hWin) A
      (fun ρ : Env (stepCtx S ℓ Pt Γ') =>
        Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) (ρ.get (.succ .zero)) ∧
        PrefixStateSem S ℓ b qStart u (ρ.get (.succ .zero)) ∧
        KindGsInv S ℓ (ρ.get (.succ .zero)) ∧
        ∀ d ∈ (ρ.get (.succ .zero)).1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
          Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) gs)
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
        (onlineClampedBudget b) qStart qInst qep (Γ := stepCtx S ℓ Pt Γ')
        .v1 (.fst .v0) (.snd .v0))
      (fun _ y =>
        Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (u + 1)) y.2 ∧
        ∀ d ∈ y.2.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
          Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) gs) := by
  intro qInst nIO
  have hu144 : u + 1 ≤ 2 ^ 144 := by have := four_qTot_add_five_le_144 H; omega
  let PPre : Env (stepCtx S ℓ Pt Γ') → Prop := fun ρ =>
    Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) (ρ.get (.succ .zero)) ∧
    PrefixStateSem S ℓ b qStart u (ρ.get (.succ .zero)) ∧
    KindGsInv S ℓ (ρ.get (.succ .zero)) ∧
    ∀ d ∈ (ρ.get (.succ .zero)).1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) gs
  have hShp4 : ∀ ρ, PPre ρ → StepShpPre S ℓ Pt k (envHd (envTl ρ)) := by
    intro ρ hp; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
    exact stepShpPre_of_prefixReach h2u hp.1 hp.2.1 hp.2.2.2
  have hSemStep := haltedStepLocalSm_prefixSmSem S ℓ MP qep w hWin hA b qStart qInst u hu144
    (Γ := stepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0) rfl rfl rfl (P := PPre)
    (fun _ hp => hp.2.1) (fun _ hp => hp.2.2.1)
  have hArmImpK : KSuppNF S ℓ MP w (hwPos hWin)
      (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)) PPre
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl
        (onlineClampedBudget b) qStart qInst qep (Γ := stepCtx S ℓ Pt Γ')
        .v1 (.fst .v0) (.snd .v0))
      (fun _ y => PrefixStateSem S ℓ b qStart (u + 1) y.2 →
        Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (u + 1)) y.2 ∧
        ∀ d ∈ y.2.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
          Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) gs) := by
    let RT : Env (trkCtx S ℓ Pt Γ') → (sessHTy ℓ Pt).denote → Prop :=
      fun _ sh => SessArmOK ℓ (2 * u) sh ∧ SessArmOK ℓ k sh
    let QA : Env (armCtx S ℓ Pt Γ') → (stepOutT ℓ Pt).denote → Prop :=
      fun _ y =>
        (GsWFW (k + 1) y.2.1 →
          Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) y.2.1) ∧
        GsListLenLe (2 * u + 1) y.2.1 ∧
        (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) (sessHTy ℓ Pt) (kindSessHShp ℓ (2 * u + 1)) y.2.2)
    have hTrack : KESuppNF S ℓ MP w (hwPos hWin)
        (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
        (fun ρ3 : Env (trkCtx S ℓ Pt Γ') =>
          ((PPre (envTl (envTl (envTl ρ3))) ∧
            envHd (envTl (envTl ρ3)) = (topE (MP := MP) Γ').eval (envTl (envTl (envTl ρ3)))) ∧
            envHd (envTl ρ3) = (prepE (MP := MP) Γ' (onlineClampedBudget b) qStart).eval
              (envTl (envTl ρ3))) ∧
            envHd (envTl ρ3) = .inr (envHd ρ3))
        (trackE (MP := MP) Γ' (onlineClampedBudget b) qStart) RT := by
      refine HaltedKindKSupp.KESuppNF.and ?_
        (trackE_shp_step hWin (onlineClampedBudget b) qStart k PPre hShp4)
      refine HaltedKindStepShpGlue.trackE_shp hWin (onlineClampedBudget b) qStart (2 * u) _
        fun ρ3 hp3 sh hsh => ?_
      rcases ρ3 with _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩
      dsimp only [envHd_cons, envTl_cons] at hp3 hsh
      obtain ⟨⟨⟨hP, htop⟩, _⟩, _⟩ := hp3
      subst htop
      have hsh0 := hP.1.2.2 sh hsh
      dsimp only [prefixReachShp] at hsh0
      rw [prefixSessHWalkShp_eq_kindSessHShp] at hsh0
      exact ⟨hsh0, hP.2.1.2.2.2 sh hsh⟩
    have hGsLen : ∀ ρ4 : Env (armCtx S ℓ Pt Γ'),
        StepArmPre (MP := MP) PPre RT (onlineClampedBudget b) qStart ρ4 →
        GsListLenLe (2 * u) (envHd (envTl ρ4)).1 := by
      intro ρ4 h4
      rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
      obtain ⟨hP, htop, hpo, hinr, -⟩ :=
        (stepArmPre_cons (MP := MP) PPre RT (onlineClampedBudget b) qStart sh act po top ρ).1 h4
      obtain ⟨hmem, hgsOpt⟩ :=
        HaltedKindPrepGhostSem.appLiftPrep_inr_mem (stOps ℓ MP) _ _ _ _ _ act (hpo.symm.trans hinr)
      subst htop
      have hd' := (hP.1.1.2.2.2.1.2 _ hmem).2.2.2.2.2
      rw [hgsOpt] at hd'
      exact gsListLenLe_of_prefixGs hd'
    have hArm4 : ∀ ρ4 : Env (armCtx S ℓ Pt Γ'),
        StepArmPre (MP := MP) PPre RT (onlineClampedBudget b) qStart ρ4 →
        ArmShpIn ℓ k (envHd (envTl ρ4)).1 (envHd ρ4) := by
      intro ρ4 h4
      rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
      have h4' : StepArmPre (MP := MP) PPre (fun _ sh => SessArmOK ℓ k sh)
          (onlineClampedBudget b) qStart (.cons sh (.cons act (.cons po (.cons top ρ)))) := by
        obtain ⟨h1, h2, h3, h4a, h5⟩ := (stepArmPre_cons _ _ _ _ _ _ _ _ _).1 h4
        exact (stepArmPre_cons _ _ _ _ _ _ _ _ _).2 ⟨h1, h2, h3, h4a, h5.2⟩
      exact armShpIn_of_stepArmPre (MP := MP) (onlineClampedBudget b) qStart k PPre hShp4
        (.cons sh (.cons act (.cons po (.cons top ρ)))) h4'
    have hSh2 : ∀ ρ4 : Env (armCtx S ℓ Pt Γ'),
        StepArmPre (MP := MP) PPre RT (onlineClampedBudget b) qStart ρ4 →
        SessArmOK ℓ (2 * u) (envHd ρ4) := by
      intro ρ4 h4
      rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
      exact ((stepArmPre_cons _ _ _ _ _ _ _ _ _).1 h4).2.2.2.2.1
    refine stepGenC_KSuppNF_of_arms (onlineClampedBudget b) qStart qInst qep PPre _ RT QA
      (fun ans po top ρ hP htop hpo hinl _ =>
        inlRetE_prefixReachShp _ _ ans po top ρ hP.1 hP.2.2.2 htop hpo hinl)
      hTrack ?hTr ?hCh ?hTail ?hFin
    case hTr =>
      refine (HaltedKindKSupp.KSuppNF.and
        (trArmShp (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (hWin := hWin) (cap := 2 ^ 17)
          k qInst (min qep (qInst + 4)) le_rfl hk1 _ _ (.fst .v2) .v1 .v0
          (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ5 hp5 => by
            rcases ρ5 with _ | ⟨a, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩
            exact hArm4 (.cons sh (.cons act ρ2)) hp5.1))
        (trArm_len_and_sh hWin qInst (min qep (qInst + 4)) u
          (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ5 hp5 => by
            rcases ρ5 with _ | ⟨a, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩
            exact hGsLen (.cons sh (.cons act ρ2)) hp5.1)
          (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ5 hp5 => by
            rcases ρ5 with _ | ⟨a, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩
            exact hSh2 (.cons sh (.cons act ρ2)) hp5.1))).conseq
        (fun _ h => h) fun _ _ _ ⟨h1, h2⟩ => ⟨h1.1, h2.1, h2.2⟩
    case hCh =>
      refine (HaltedKindKSupp.KSuppNF.and
        (chArmShp (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (hWin := hWin) (cap := 2 ^ 17)
          k qInst (min qep (qInst + 4)) le_rfl hk1 _ _ (.fst .v3) .v2 .v0
          (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ6 hp6 => by
            rcases ρ6 with _ | ⟨a, _ | ⟨tg, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩
            exact hArm4 (.cons sh (.cons act ρ2)) hp6.1.1))
        (chArm_len_and_sh hWin qInst (min qep (qInst + 4)) u
          (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ6 hp6 => by
            rcases ρ6 with _ | ⟨a, _ | ⟨tg, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩
            exact hGsLen (.cons sh (.cons act ρ2)) hp6.1.1)
          (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ6 hp6 => by
            rcases ρ6 with _ | ⟨a, _ | ⟨tg, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩
            exact hSh2 (.cons sh (.cons act ρ2)) hp6.1.1))).conseq
        (fun _ h => h) fun _ _ _ ⟨h1, h2⟩ => ⟨h1.1, h2.1, h2.2⟩
    case hTail =>
      refine (HaltedKindKSupp.KSuppNF.and
        (R₂ := fun _ (y : (stepOutT ℓ Pt).denote) => GsListLenLe (2 * u + 1) y.2.1 ∧
          (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) y.2.2))
        (recvTailShp_full (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (hWin := hWin) (cap := 2 ^ 17)
          k qInst (min qep (qInst + 4)) le_rfl hk1 _ _ (.fst .v3) .v2 .v0
          (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ6 hp6 => by
            rcases ρ6 with _ | ⟨a, _ | ⟨tg, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩
            exact hArm4 (.cons sh (.cons act ρ2)) hp6.1.1))
        ?_).conseq (fun _ h => h) fun _ _ _ ⟨h1, h2⟩ => ⟨h1.1, h2.1, h2.2⟩
      unfold haltedDrRecvTailC
      refine HaltedKindKSupp.KSuppNF.bind
        (Ra := fun _ (z : (Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))
            (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps.smRecvTailTy ℓ Pt)).denote) =>
          GsListLenLe (2 * u) z.1.1 ∧ SessArmOK ℓ (2 * u) z.1.2)
        (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ6 hp6 => by
          rcases ρ6 with _ | ⟨a, _ | ⟨tg, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩
          exact ⟨hGsLen (.cons sh (.cons act ρ2)) hp6.1.1,
            hSh2 (.cons sh (.cons act ρ2)) hp6.1.1⟩) ?_
      refine HaltedKindKSupp.KSuppNF.caseSum_pure (.snd .v0) (by simp [ExprOps, Expr.v0]) ?_ ?_
      · exact dlArm_len_and_sh hWin qInst u
          (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ8 hp8 => by
            rcases ρ8 with _ | ⟨_, _ | ⟨z, _⟩⟩; exact hp8.1.2.1)
          (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ8 hp8 => by
            rcases ρ8 with _ | ⟨_, _ | ⟨z, _⟩⟩; exact hp8.1.2.2)
      · refine HaltedKindKSupp.KSuppNF.caseSum_pure .v0 (by simp [ExprOps, Expr.v0]) ?_ ?_
        · exact ijArm_len_and_sh hWin qInst (min qep (qInst + 4)) u
            (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ9 hp9 => by
              rcases ρ9 with _ | ⟨_, _ | ⟨_, _ | ⟨z, _⟩⟩⟩; exact hp9.1.1.2.1)
            (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ9 hp9 => by
              rcases ρ9 with _ | ⟨_, _ | ⟨_, _ | ⟨z, _⟩⟩⟩; exact hp9.1.1.2.2)
        · exact crArm_len_and_sh hWin qInst u
            (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ9 hp9 => by
              rcases ρ9 with _ | ⟨_, _ | ⟨_, _ | ⟨z, _⟩⟩⟩; exact hp9.1.1.2.1)
            (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ9 hp9 => by
              rcases ρ9 with _ | ⟨_, _ | ⟨_, _ | ⟨z, _⟩⟩⟩; exact hp9.1.1.2.2)
    case hFin =>
      intro y ρ4 h4 hQA hSemOut
      rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
      obtain ⟨hP, htop, hpo, hinr, -⟩ := (stepArmPre_cons _ _ _ _ sh act po top ρ).1 h4
      refine finRetE_prefixReachShp (onlineClampedBudget b) b qStart h2u y
        (.cons sh (.cons act (.cons po (.cons top ρ)))) hP.1 hP.2.2.2 htop hpo hinr hSemOut
        (fun hgw => ⟨sat_prefixGs_of_gsShpK_and_len (by omega) (hQA.1 hgw)
            (gsListLenLe_mono (by omega) hQA.2.1), hQA.1 hgw⟩)
        (fun hsh => by
          rw [prefixSessHWalkShp_eq_kindSessHShp]
          exact sat_mono (aEnc ℓ Pt) _ _ _ _ (kindSessHShp_le ℓ (by omega)) (hQA.2.2 hsh))
  have hArmImpP := pSuppNF_of_kSuppNF_sameKeySessNoQ (2 ^ 17) hA
    (sameKeySessNoQ_haltedStepLocalSmGenC (onlineClampedBudget b) qStart qInst qep
      (Γ := stepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0)) hArmImpK
  exact pSuppNF_mp (pSuppNF_conseq hSemStep (fun _ h => h) fun _ _ _ h => h.1) hArmImpP

/-- **Unconditional tight walker shape preservation** (`prefixReachShp u ∧ GsTight u →
prefixReachShp (u + 1) ∧ GsTight (u + 1)`, ZERO extra numeric hypotheses across `64 ≤ w ≤ 192`). -/
theorem haltedStepLocalSmGenC_prefixReachShp_tight {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (MP : ModelPrimArgs ℓ Pt)
    (hWin : RAMWordWindow w)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hA : MPrimGuardOn A)
    {u : ℕ} (hu : u ≤ 2 * prefixQTot b qStart qs + 2)
    {Γ' : List (Ty (atomicSig ℓ Pt))} :
    let qInst := Finset.sup (Finset.range qStart) qs
    let nIO := sessionIOBound ℓ qep n
    PSuppNF ℓ Pt MP w (hwPos hWin) A
      (fun ρ : Env (stepCtx S ℓ Pt Γ') =>
        Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) (ρ.get (.succ .zero)) ∧
        PrefixStateSem S ℓ b qStart u (ρ.get (.succ .zero)) ∧
        KindGsInv S ℓ (ρ.get (.succ .zero)) ∧
        GsTight S ℓ u (ρ.get (.succ .zero)))
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
        (onlineClampedBudget b) qStart qInst qep (Γ := stepCtx S ℓ Pt Γ')
        .v1 (.fst .v0) (.snd .v0))
      (fun _ y =>
        Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (u + 1)) y.2 ∧
        GsTight S ℓ (u + 1) y.2) :=
  pSuppNF_conseq
    (haltedStepLocalSmGenC_prefixReachShp MP hWin H hA hu le_rfl (by omega)
      (by have := four_qTot_add_five_le_144 H; omega))
    (fun _ hp => hp)
    (fun _ _ _ h => ⟨h.1, fun d hd gs hg =>
      sat_mono (aEnc ℓ Pt) _ _ _ _ (gsShpK_le ℓ Pt (by omega)) (h.2 d hd gs hg)⟩)

end StepWalkerShp

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDDr
