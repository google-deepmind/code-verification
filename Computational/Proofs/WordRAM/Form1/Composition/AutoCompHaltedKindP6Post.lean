/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`haltedDrRecvTailC` in exported statements)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
-- proof-setup: allow-public-import (`gsupp`, `wireEval`, `AnsPred` in exported statements)
public import Computational.Proofs.WordRAM.Compile.Interface
-- proof-setup: allow-public-import (`LayoutOK` in exported `kindStep_layoutOK` signature)
public import Computational.Proofs.WordRAM.Compile.Phase
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst  -- proof-setup: allow-public-import kindQTot/kindReach appear in the exported statement
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import BhAnsWordWFSat/bhAnsBudgetTight appear in the exported statement
-- proof-setup: allow-public-import (consolidated P6Base definitions/theorems used in P6Post signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base
-- proof-setup: allow-public-import (`haltedPureKindRedSat` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
-- proof-setup: allow-public-import (consolidated AutoCompHaltedKindReachSem signature dependencies)
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindReachSem
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations  -- proof-setup: allow-public-import (statements mention p6SmStep)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem  -- proof-setup: allow-public-import (`DrReceiveSemNF` appears in the exported statements)
-- proof-setup: allow-public-import (`FinishSpkBodyPostShp` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBody
-- proof-setup: allow-public-import (`spkBodyArgTy`, `liftE2EExpr`, `finishSpkWithPqrClampedBodyE` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBodyStmt
-- proof-setup: allow-public-import (`KindGsInv` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef
-- proof-setup: allow-public-import (`KESuppNF`, `compKindAnsPred`, `hwPos`, `RAMWordWindow` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
-- proof-setup: allow-public-import (`kindReachShp` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
-- proof-setup: allow-public-import (`KindReach` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`KSuppNF`, `p6SmStep`, `KindReach`, `kindQh`, `stCtx` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts
-- proof-setup: allow-public-import (`stepCtx`, `KSuppNF`, `haltedStepLocalSmGenC` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrChReach
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrFinishSem
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSemNF
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWF
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLiftRen
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppMono
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindMirror
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.KindFuel

/-!
# Consolidated P6 Postcondition, GsInv, & HandlePostOK Closers (`AutoCompHaltedKindP6Post`)

Untrusted, proofs only (`std3`). Consolidated internal P6 closure support.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Post

open scoped BigOperators
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC drDlArmC drIjArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2ECoinComp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT atomicSmRT
  finishLocalSmE2EE finishLocalSmInTy prepLocalSmCtxTy prepLocalSmE2EE prepLocalSmInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (crCoreUnlifted dlCoreUnlifted
  e2eDlArgT e2eR1T e2eR2T e2eR3T e2eTTop haltedDrCrArmC haltedDrDlArmC haltedDrIjArmC
  haltedDrRecvTailC ijCoreUnlifted runLiftedCrCore runLiftedDlCore runLiftedIjCore smRecvTailTy
  wk5Ren wk6Ren)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrChArmC
  haltedDrTrArmC sendJoinedTy)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvBitE drvTy emptyDrvStateAtomicE
  finishSpkWithPqrClampedBodyE finishStartSpkHaltedClampedE initKindC liftE2EExpr mirrorClampedE
  spkBodyArgTy)
open Computational.Proofs.E2E.Dsl.KindRedHalted (kindHandleHalted)
open Computational.Proofs.E2E.Dsl.KindRedHaltedInst (HaltedLocalSmKindStepInst
  mkKindSubprogramsHaltedClamped)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (listSetE)
open Computational.Proofs.E2E.Dsl.M2Interfaces (e2eGsTy)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy
  liftTy_denote_eq liftVal liftVal_heq)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseFuel)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  bhAnsBudgetTight qTot_add_two_lt_two_pow_sub_32_of_modelRAMWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore (liftVal_unliftVal
  unliftVal)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base (haltedPureKindRedSat_handle_gsupp_of_KSuppNF
  kindNatWidthOK_step mp66)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryTD_mono)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL
  compCostAtL_le_cost concreteCompileComp_okAtL_on)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_opSize_le_cap haltedPureKindRedSat_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindReachSem (fsCtx
  kindHandleSemNF mirrorClampedE_pure mirrorClampedE_rest prepNone_noop_nf stCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (active_finite_of_le_compKindAnsPred
  kindF0 kindF1 kindNatRC kindXS xb_step_kindNatRC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (DrReceiveSemNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvTailSem (get_wk5Ren get_wk6Ren)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem (drSend_wire)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrChReach (drChSendStage_wire)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrFinishSem (drTrSendStage_wire)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBody (FinishSpkBodyPostShp
  finishSpkBodyShp_sem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSem (mem_take_snoc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSemNF (finishStart_sem
  snocTrack_sem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWF (chArmGsTransWF
  crArmGsTransWF dlArmGsTransWF ijArmGsTransWF trArmGsTransWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef (GsTransWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF KSuppNF KSuppNF.bind
  KSuppNF.caseSum_pure KSuppNF.conseq KSuppNF.ret_pure)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns (KSuppNF.query_keyInd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong (KESuppNF.pair
  KSuppNF.caseOpt KSuppNF.ite KSuppNF.ret)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (KESuppNF.of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppLift (KSuppNF.appLiftC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppMono (KSuppNF.caseOpt_gen
  KSuppNF.ite_gen KSuppNF.sample_pure)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppRen (KSuppNF.renComp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindStepDesSerOKG
  KindStepFuel kindQh p6SmStep)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPrepGhostSem (appLiftPrep_inl_ans
  appLiftPrep_inr_mem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindFS kindInvN kindQTot
  kindReach kindReach_base kindΔ kindΔ_step_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (KindAnsSemSm
  kindReachShp kindReach_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (haltedPureKindRedSat_phases_eq_lowerKindC
  lowerKindC lowerKindC_bind lowerKindC_ret lowerKindC_sample_pure lowerKindE_pure
  pureifyExpr_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KindReach
  KindReach.step_noop compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts (finRetE_eval_fst
  p6SmStep_stepC_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem (kindQTot_lt144
  kindStepAnsSem kindStepSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO StepArmPre armCtx
  finRetE inlRetE nInstOf prepE prepOutAT stOps stepArmPre_cons stepCtx stepGenC_KSuppNF_of_arms
  stepOutT topE topT trackE_KESuppNF_true trkCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  TwoUncoveredInlineOps extraTblOfTwoOps extraTblOfTwoOps_ok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compHandle_dsStep_canon
  compNatFB compNatHB compNatTDI compNatTDS compNatTSS compNat_inOK compNat_layoutOK_kind
  compNat_sR_fits_w)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindSampCode
  e2eActiveTag hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF
  compFullEMF_extOKOn_cap)
open Computational.Proofs.WordRAM.Form1.KindFuel (stepFuel_le')
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open CryptoVerification.E2E.Costed (BV256 GhostStT e2eOps e2eSig sidT smQT smRT)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG kindWire modelRAMTime
  modelRAMTimeByKind)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.SM (RecvResult)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMSnapshot RAMWidthOK
  RAMWordWindow ShortAnsAt natToBits)
open _root_.ReductionDsl (B BV512 Comp Env Expr Ops PlainT Sig Ty Var atomicE2EOps atomicPureOps
  atomicSig e2eKeyIndTargetIface keyIndQT keyIndQdec keyIndRdec)
open _root_.SignalPqxdh (KeyIndResponse QueryBudget Setup keyIndSpec)

section S_AnsOK

open _root_.ReductionDsl (keyIndRT)

/-! ## Per-arm answer post of `Rk.handle` -/

section Post

/-- Answer type `Cd.R` of `e2eTargetGameCodecSat` (`ki` / `startDR` / `sm` arms). -/
abbrev KindAnsTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .sum (.sum (keyIndRT (ℓ := ℓ) (Pt := Pt)) (.opt .nat)) (atomicSmRT ℓ Pt)

/-- **Arm-wise answer post** of `Rk.handle` at output reach index `m` (budget `k = qTot - m`):
* `ki`: the decoded `KeyIndResponse` has `≤ 2 ^ 17` bits (from `compKindAnsPred (2 ^ 17)`, i.e.
  `compKindQueryCodecSpec17`; see `kiPost_of_compKindAnsPred17`);
* `startDR`: the returned index is `≤ qTot` (the only fact `bhAns_of_kindHandleAnsPost` uses);
* `sm`: the wire slot has `≤ 2 ℓ + 2 ^ 21` bytes (the only `ansShpSm` fact the bridge uses), and
  the semantic part `KindAnsSemSm qTot m`.

The `startDR` / `sm` arms are the weakened (bridge-sufficient) forms of the earlier literal walker
shapes `ansShpFs` / `ansShpSm`: the `sm` receive-result cap `(qTot - m) + 2 ^ 32` of `ansShpSm` does
not follow from `KindAnsSemSm` (`t ≤ qTot + 1`), and is not needed downstream. -/
@[expose] def KindHandleAnsPost (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (qTot m : ℕ) :
    (KindAnsTy ℓ Pt).denote → Prop
  | .inl (.inl kr) => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) kr)).length ≤ 2 ^ 17
  | .inl (.inr idx?) => ∀ idx : ℕ, idx? = some idx → idx ≤ qTot
  | .inr a => (∀ c, a.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21) ∧ KindAnsSemSm ℓ qTot m a

/-- **Answer-shape half** of `KindHandleAnsPost` (the non-semantic conjuncts), arm-wise: the target
post of the handle-level answer walk. -/
@[expose] def KindHandleAnsShpW (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (qTot : ℕ) :
    (KindAnsTy ℓ Pt).denote → Prop
  | .inl (.inl kr) => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) kr)).length ≤ 2 ^ 17
  | .inl (.inr idx?) => ∀ idx : ℕ, idx? = some idx → idx ≤ qTot
  | .inr a => ∀ c, a.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21

/-- `KindHandleAnsPost` from its shape half and, on the `sm` arm, `KindAnsSemSm`. -/
theorem kindHandleAnsPost_of_shpW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {qTot m : ℕ}
    {a : (KindAnsTy ℓ Pt).denote} (hS : KindHandleAnsShpW ℓ qTot a)
    (hSm : ∀ a', a = .inr a' → KindAnsSemSm ℓ qTot m a') : KindHandleAnsPost ℓ qTot m a := by
  rcases a with (kr | idx?) | a'
  · exact hS
  · exact hS
  · exact ⟨hS, hSm a' rfl⟩

end Post

/-! ## Codec bridges: `KindHandleAnsPost` ⇒ `ShortAnsAt ∧ BhAnsWordWFSat` -/

section Bridge

variable {Pt : Type} [BitCodec Pt]

private abbrev ShortAnsLe {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : ℕ) (q : spec.Domain) (a : spec.Range q) : Prop :=
  ShortAnsAt spec (fun _ => nAns) q a

private theorem shortAnsLe_add_inl {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec S₂.Domain]
    [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {nAns : ℕ} {q : S₁.Domain} {a : S₁.Range q}
    (h : ShortAnsLe S₁ nAns q a) :
    ShortAnsLe (S₁ + S₂) nAns (.inl q) a := by
  unfold ShortAnsLe ShortAnsAt at h ⊢
  dsimp only at h ⊢
  change (false :: BitCodec.encode (⟨q, a⟩ : Σ q', S₁.Range q')).length ≤
    (false :: BitCodec.encode q).length + nAns
  simp only [List.length_cons]
  omega

private theorem shortAnsLe_add_inr {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec S₂.Domain]
    [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {nAns : ℕ} {q : S₂.Domain} {a : S₂.Range q}
    (h : ShortAnsLe S₂ nAns q a) :
    ShortAnsLe (S₁ + S₂) nAns (.inr q) a := by
  unfold ShortAnsLe ShortAnsAt at h ⊢
  dsimp only at h ⊢
  change (true :: BitCodec.encode (⟨q, a⟩ : Σ q', S₂.Range q')).length ≤
    (true :: BitCodec.encode q).length + nAns
  simp only [List.length_cons]
  omega

private theorem shortAnsLe_add_inr_inv {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec S₂.Domain]
    [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {nAns : ℕ} {q : S₂.Domain} {a : S₂.Range q}
    (h : ShortAnsLe (S₁ + S₂) nAns (.inr q) a) :
    ShortAnsLe S₂ nAns q a := by
  unfold ShortAnsLe ShortAnsAt at h ⊢
  dsimp only at h ⊢
  change (true :: BitCodec.encode (⟨q, a⟩ : Σ q', S₂.Range q')).length ≤
    (true :: BitCodec.encode q).length + nAns at h
  simp only [List.length_cons] at h
  omega

private theorem shortAnsLe_single {Q R : Type} [BitCodec Q] [BitCodec R]
    {nAns : ℕ} (q : Q) {a : R} (ha : (BitCodec.encode a).length ≤ nAns) :
    ShortAnsLe (Q →ₒ R) nAns q a := by
  unfold ShortAnsLe ShortAnsAt
  dsimp only
  change (BitCodec.encode q ++ BitCodec.encode a).length ≤ (BitCodec.encode q).length + nAns
  rw [List.length_append]
  omega

private theorem shortAnsLe_single_inv {Q R : Type} [BitCodec Q] [BitCodec R]
    {nAns : ℕ} {q : Q} {a : R} (h : ShortAnsLe (Q →ₒ R) nAns q a) :
    (BitCodec.encode a).length ≤ nAns := by
  unfold ShortAnsLe ShortAnsAt at h
  dsimp only at h
  change (BitCodec.encode q ++ BitCodec.encode a).length ≤ (BitCodec.encode q).length + nAns at h
  rw [List.length_append] at h
  omega

private theorem flatMap_two_length {α : Type} (f : α → Bool) :
    ∀ bs : List α, (bs.flatMap fun b => [true, f b]).length = 2 * bs.length
  | [] => rfl
  | _ :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
        flatMap_two_length f xs]
      omega

private theorem natToBits_length_le : ∀ (k m : ℕ), m < 2 ^ k → (natToBits m).length ≤ k
  | 0, m, hm => by
      have hm0 : m = 0 := by simp at hm; exact hm
      subst hm0; simp [natToBits]
  | k + 1, 0, _ => by simp [natToBits]
  | k + 1, m + 1, hm => by
      rw [natToBits]
      simp only [List.length_cons]
      have hdiv : (m + 1) / 2 < 2 ^ k := by rw [Nat.pow_succ] at hm; omega
      have ih := natToBits_length_le k ((m + 1) / 2) hdiv
      omega

private theorem encode_nat_length_eq (m : ℕ) :
    (BitCodec.encode m).length = 2 * (natToBits m).length + 2 := by
  change (((natToBits m).flatMap fun b => [true, b]) ++ [false, false]).length = _
  rw [List.length_append, flatMap_two_length]
  rfl

/-- `m < 2 ^ 161 → |encode m| ≤ 324`. -/
private theorem encode_nat_length_le_324 {m : ℕ} (hm : m < 2 ^ 161) :
    (BitCodec.encode m).length ≤ 324 := by
  rw [encode_nat_length_eq]
  have h := natToBits_length_le 161 m hm
  omega

private theorem encode_some_len {α : Type} [BitCodec α] (a : α) :
    (BitCodec.encode (some a : Option α)).length = (BitCodec.encode a).length + 1 := by
  change (true :: BitCodec.encode a).length = _
  simp

private theorem encode_plain_length {ℓ : ℕ} (m : Plain ℓ) :
    (BitCodec.encode m).length = 8 * ℓ := by
  change (m.toList.flatMap BitCodec.encode).length = 8 * ℓ
  have : ∀ l : List (BitVec 8), (l.flatMap BitCodec.encode).length = 8 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons b bs ih =>
        simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
        have hb : (BitCodec.encode b).length = 8 := by change (List.ofFn _).length = 8; simp
        omega
  rw [this, m.toList_length]

/-- Width facts used by the WF bridge, from `w ∈ [64, 192]`. -/
private theorem width_facts {w : ℕ} (hWin : RAMWordWindow w) :
    2 ^ 32 ≤ 2 ^ (w - 32) ∧ 2 ^ (w - 32) ≤ 2 ^ 160 ∧ 2 ^ 33 ≤ 2 ^ (w - 31) ∧
      2 ^ 32 + 2 ^ (w - 32) ≤ 2 ^ (w - 2) := by
  obtain ⟨hw64, hw192⟩ := hWin
  have h1 : 2 ^ 32 ≤ 2 ^ (w - 32) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ (w - 32) ≤ 2 ^ 160 := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2 ^ 33 ≤ 2 ^ (w - 31) := Nat.pow_le_pow_right (by decide) (by omega)
  have e : 2 ^ (w - 2) = 2 ^ (w - 32) * 2 ^ 30 := by
    rw [← Nat.pow_add]; congr 1; omega
  refine ⟨h1, h2, h3, ?_⟩
  rw [e]
  have : (2 : ℕ) ^ 30 = 2 * 2 ^ 29 := by norm_num
  rw [this]
  have h29 : 1 ≤ 2 ^ 29 := Nat.one_le_two_pow
  nlinarith

/-- Lifts a `SessG` `ShortAnsLe` answer to `BhG`'s `.sm` arm at `bhAnsBudgetTight`. -/
private theorem sm_lift {S : Setup} {ℓ cap : ℕ} (sid : ℕ)
    (smq : (SessG ℓ).Domain) (r : (SessG ℓ).Range smq)
    (hCap : cap ≤ bhAnsBudgetTight S ℓ (.inr ⟨sid, smq⟩))
    (h : ShortAnsLe (SessG ℓ) cap smq r) :
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) (.inr ⟨sid, smq⟩) r := by
  have hS' : (BitCodec.encode (⟨smq, r⟩ : Σ q', (SessG ℓ).Range q')).length ≤
      (BitCodec.encode smq).length + cap := h
  unfold ShortAnsAt
  change (true :: (BitCodec.encode sid ++
      BitCodec.encode (⟨smq, r⟩ : Σ q', (SessG ℓ).Range q'))).length ≤
    (true :: (BitCodec.encode sid ++ BitCodec.encode smq)).length +
      bhAnsBudgetTight S ℓ (.inr ⟨sid, smq⟩)
  simp only [List.length_cons, List.length_append]
  omega

omit [BitCodec Pt] in
/-- `SessG` default (`none`) answers on every `.sm` constructor. -/
private theorem sm_none {S : Setup} {ℓ : ℕ} (w sid : ℕ) (smq : (SessG ℓ).Domain) :
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) (.inr ⟨sid, smq⟩)
        (ReductionDsl.smRdec (ℓ := ℓ) (Pt := Pt) (stT := ReductionDsl.GhostStT) id smq
          (none, (none, none))) ∧
      BhAnsWordWFSat w S ℓ (.inr ⟨sid, smq⟩)
        (ReductionDsl.smRdec (ℓ := ℓ) (Pt := Pt) (stT := ReductionDsl.GhostStT) id smq
          (none, (none, none))) := by
  rcases smq with (((qTr | qCh) | qDl) | qIj) | qCr
  · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl
      (shortAnsLe_add_inl (shortAnsLe_single qTr (by change ([false] : List Bool).length ≤ _; dsimp only [bhAnsBudgetTight]; simp)))))),
      trivial⟩
  · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl
      (shortAnsLe_add_inr (shortAnsLe_single qCh (by change ([false] : List Bool).length ≤ _; dsimp only [bhAnsBudgetTight]; simp)))))),
      trivial⟩
  · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inr
      (shortAnsLe_single qDl (by change ([false] : List Bool).length ≤ _; dsimp only [bhAnsBudgetTight]; simp))))),
      by intro _ _ _ h; cases h⟩
  · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inr
      (shortAnsLe_single qIj (by change ([false] : List Bool).length ≤ _; dsimp only [bhAnsBudgetTight]; simp)))),
      by intro _ _ _ h; cases h⟩
  · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inr
      (shortAnsLe_single qCr (by change ([false] : List Bool).length ≤ _; dsimp only [bhAnsBudgetTight]; simp))),
      by intro _ h; cases h⟩

/-- Wire slot (`.tr` / `.ch`) bound from the `≤ 2 ℓ + 2 ^ 21` byte cap. -/
private theorem wire_len {ℓ : ℕ} {a : (atomicSmRT ℓ Pt).denote}
    (hw : ∀ c, a.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21) :
    (BitCodec.encode a.1).length ≤ 18 * ℓ + 2 ^ 26 := by
  rcases a with ⟨_ | c, rest⟩
  · change ([false] : List Bool).length ≤ _; simp
  · have hc := hw c rfl
    rw [encode_some_len]
    have hl : (BitCodec.encode c).length = 9 * c.length + 1 := aEnc_bytes_length ℓ Pt 32 c
    rw [hl]
    omega

omit [BitCodec Pt] in
/-- Receive-result slot (`.dl` / `.ij`) bounds from `KindAnsSemSm` and the width facts. -/
private theorem rr_len {ℓ qTot m w : ℕ} (hWin : RAMWordWindow w) (hq : qTot + 2 < 2 ^ (w - 32))
    {a : (atomicSmRT ℓ Pt).denote} (h : KindAnsSemSm ℓ qTot m a) :
    (BitCodec.encode (a.2.1.map ReductionDsl.recvResultDec)).length ≤ 8 * ℓ + 1024 ∧
      ∀ t i mm, a.2.1.map ReductionDsl.recvResultDec = some (RecvResult.accepted t i mm) →
        t < 2 ^ (w - 32) ∧ i < 2 ^ (w - 31) := by
  obtain ⟨h1, h2, h3, _⟩ := width_facts hWin
  rcases a with ⟨wo, rr?, st?⟩
  rcases rr? with _ | (u | ⟨t, i, mm⟩)
  · exact ⟨by change ([false] : List Bool).length ≤ _; simp, fun _ _ _ h => by cases h⟩
  · exact ⟨by change ([true, false] : List Bool).length ≤ _; simp, fun _ _ _ h => by cases h⟩
  · have ht0 := (h.1 t i mm rfl).1
    have hi0 := (h.1 t i mm rfl).2
    obtain ⟨t', rfl⟩ : ∃ t' : ℕ, t' = t := ⟨t, rfl⟩
    obtain ⟨i', rfl⟩ : ∃ i' : ℕ, i' = i := ⟨i, rfl⟩
    have ht : t' ≤ qTot + 1 := ht0
    have hi : i' ≤ 2 ^ 32 := hi0
    refine ⟨?_, ?_⟩
    · change (BitCodec.encode (some (RecvResult.accepted t' i' mm))).length ≤ _
      rw [encode_some_len]
      have hrV : (BitCodec.encode (RecvResult.accepted t' i' mm)).length =
          (true :: (BitCodec.encode t' ++ (BitCodec.encode i' ++ BitCodec.encode mm))).length := rfl
      rw [hrV]
      simp only [List.length_cons, List.length_append]
      have htB := encode_nat_length_le_324 (m := t') (by omega)
      have hiB := encode_nat_length_le_324 (m := i') (by omega)
      have hmB : (BitCodec.encode mm).length ≤ 8 * ℓ + 1 := by
        cases mm with
        | none => change ([false] : List Bool).length ≤ _; simp
        | some mv => rw [encode_some_len, encode_plain_length]
      omega
    · intro t2 i2 m2 hEq
      injection hEq with hEq'
      cases hEq'
      exact ⟨by omega, by omega⟩

omit [BitCodec Pt] in
/-- Ghost slot (`.cr`) bounds from `KindAnsSemSm` and the width facts. -/
private theorem st_len {ℓ qTot m w : ℕ} (hWin : RAMWordWindow w) (hq : qTot + 2 < 2 ^ (w - 32))
    {a : (atomicSmRT ℓ Pt).denote} (h : KindAnsSemSm ℓ qTot m a) :
    (BitCodec.encode (a.2.2.map id)).length ≤ 18 * ℓ + 2 ^ 26 ∧
      ∀ g, a.2.2.map id = some g →
        g.epoch < 2 ^ (w - 32) ∧ g.chainEpochs.length < 2 ^ (w - 32) ∧
          ∀ e ∈ g.chainEpochs, e < 2 ^ (w - 32) := by
  obtain ⟨h1, _, _, _⟩ := width_facts hWin
  rcases a with ⟨wo, rr?, _ | g⟩
  · exact ⟨by change ([false] : List Bool).length ≤ _; simp, fun _ h => by cases h⟩
  · have hg := h.2 g rfl
    have hep : g.epoch ≤ qTot - m := hg.2.1
    have hce : ∀ e ∈ g.chainEpochs, e ≤ qTot - m := hg.2.2.1
    have hlen : g.chainEpochs.length ≤ 5 := hg.2.2.2.1
    have henc : (BitCodec.encode g).length ≤ 2 ^ 25 := hg.2.2.2.2
    refine ⟨?_, ?_⟩
    · change (BitCodec.encode (some g)).length ≤ _
      rw [encode_some_len]
      have : (2 : ℕ) ^ 25 + 1 ≤ 2 ^ 26 := by norm_num
      omega
    · intro g' hg
      obtain rfl : g = g' := Option.some.inj hg
      exact ⟨by omega, by omega, fun e he => by have := hce e he; omega⟩

/-- **Per-value bridge**: a `KindHandleAnsPost` answer decodes (under `e2eTargetGameCodecSat`) to a
`ShortAnsAt (bhAnsBudgetTight S ℓ)`, `BhAnsWordWFSat w S ℓ` `BhG` answer, given the G1 width bound
`qTot + 2 < 2 ^ (w - 32)`. -/
theorem bhAns_of_kindHandleAnsPost (S : Setup) (ℓ w qTot m : ℕ) (hWin : RAMWordWindow w)
    (hq : qTot + 2 < 2 ^ (w - 32)) (t : (BhG S ℓ).Domain) (r : (KindAnsTy ℓ Pt).denote)
    (hr : KindHandleAnsPost ℓ qTot m r) :
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r) ∧
      BhAnsWordWFSat w S ℓ t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r) := by
  obtain ⟨h1, h2, h3, h4⟩ := width_facts hWin
  rcases t with (kq | ctl) | ⟨sid, smq⟩
  · refine ⟨shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_single kq ?_)), trivial⟩
    rcases r with (kr | idx?) | a
    · exact hr
    · change (BitCodec.encode KeyIndResponse.noneResp).length ≤ 2 ^ 17
      change (BitCodec.encode (0 : ℕ)).length ≤ 2 ^ 17
      exact Nat.le_trans (encode_nat_length_le_324 (by norm_num)) (by norm_num)
    · change (BitCodec.encode KeyIndResponse.noneResp).length ≤ 2 ^ 17
      change (BitCodec.encode (0 : ℕ)).length ≤ 2 ^ 17
      exact Nat.le_trans (encode_nat_length_le_324 (by norm_num)) (by norm_num)
  · rcases r with (kr | idx?) | a
    · exact ⟨shortAnsLe_add_inl (shortAnsLe_add_inr (shortAnsLe_single ctl
        (by change ([false] : List Bool).length ≤ 2 ^ 17; decide))), fun _ h => by cases h⟩
    · have hidx : ∀ idx : ℕ, idx? = some idx → idx ≤ qTot := hr
      refine ⟨shortAnsLe_add_inl (shortAnsLe_add_inr (shortAnsLe_single ctl ?_)), ?_⟩
      · change (BitCodec.encode idx?).length ≤ 2 ^ 17
        rcases idx? with _ | idx
        · change ([false] : List Bool).length ≤ _; simp
        · have hi := hidx idx rfl
          rw [encode_some_len]
          have := encode_nat_length_le_324 (m := idx) (by omega)
          omega
      · intro idx hidx'
        change idx? = some idx at hidx'
        have hi := hidx idx hidx'
        omega
    · exact ⟨shortAnsLe_add_inl (shortAnsLe_add_inr (shortAnsLe_single ctl
        (by change ([false] : List Bool).length ≤ 2 ^ 17; decide))), fun _ h => by cases h⟩
  · rcases r with (kr | idx?) | a
    · exact sm_none (Pt := Pt) w sid smq
    · exact sm_none (Pt := Pt) w sid smq
    · obtain ⟨hsat, hsem⟩ := hr
      obtain ⟨hrrL, hrrW⟩ := rr_len hWin hq hsem
      obtain ⟨hstL, hstW⟩ := st_len hWin hq hsem
      have hwL := wire_len hsat
      rcases smq with (((qTr | qCh) | qDl) | qIj) | qCr
      · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl
          (shortAnsLe_add_inl (shortAnsLe_single qTr hwL))))), trivial⟩
      · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inl
          (shortAnsLe_add_inr (shortAnsLe_single qCh hwL))))), trivial⟩
      · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inl (shortAnsLe_add_inr
          (shortAnsLe_single qDl hrrL)))), hrrW⟩
      · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inl (shortAnsLe_add_inr
          (shortAnsLe_single qIj hrrL))), hrrW⟩
      · exact ⟨sm_lift sid _ _ le_rfl (shortAnsLe_add_inr (shortAnsLe_single qCr hstL)), hstW⟩

/-- **`ki` post from `compKindAnsPred (2 ^ 17)`** (`compKindQueryCodecSpec17`'s `A`) on the
`.keyInd` query answer `y`. -/
theorem kiPost_of_compKindAnsPred17 (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
    (hw : 0 < w) (x y)
    (h : compKindAnsPred S ℓ Pt MP w hw (2 ^ 17) (.inl (.inr (.inr .keyInd))) x y) :
    (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ 2 ^ 17 :=
  shortAnsLe_single_inv (shortAnsLe_add_inr_inv (S₁ := MPrimG ℓ Pt) h)

end Bridge

section Wide

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

/-- **`hAns` of the kind step** (canonical form, matching `HaltedKindPhaseSimStep`): on every
`kindReach (m + 1)` state and every `nIO`-fitting game query `t`, each `gsupp` output answer of
`Rk.handle` decodes to a `ShortAnsAt (bhAnsBudgetTight S ℓ)`, `BhAnsWordWFSat w S ℓ` answer. -/
@[expose] def KindAnsOK : Prop :=
  let nIO := sessionIOBound ℓ qep n
  let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
    (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  ∀ m s t, m < kindQTot b qStart qs → kindReach S ℓ MP qep w n hWin b qStart qs (m + 1) s →
    (BitCodec.encode t).length ≤ nIO →
    ∀ v ∈ gsupp J qcs.A (wireEval Rk.handle (.cons s (.cons (Cd.qenc t) .nil))),
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t (Cd.rdec t v.1) ∧
        BhAnsWordWFSat w S ℓ t (Cd.rdec t v.1)

/-- **`hHandle` form** consumed by `kindAnsOK`: P3's handle-level walk post, restricted to the
answer conjunct. On every `kindReach (m + 1)` state and `nIO`-fitting game query `t`, each `gsupp`
output of `Rk.handle` satisfies `KindHandleAnsPost qTot m`. -/
@[expose] def KindHandlePostOK : Prop :=
  let nIO := sessionIOBound ℓ qep n
  let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
    (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  ∀ m s t, m < kindQTot b qStart qs → kindReach S ℓ MP qep w n hWin b qStart qs (m + 1) s →
    (BitCodec.encode t).length ≤ nIO →
    ∀ v ∈ gsupp J qcs.A (wireEval Rk.handle (.cons s (.cons (Cd.qenc t) .nil))),
      KindHandleAnsPost ℓ (kindQTot b qStart qs) m v.1

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **`KindAnsOK` from the handle walk's answer post** (`KindHandlePostOK`) and the composition
`RAMWidthOK` (G1 via `qTot_add_two_lt_two_pow_sub_32_of_modelRAMWidthOK`). -/
theorem kindAnsOK
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hH : KindHandlePostOK S ℓ MP qep w n hWin b qStart qs qcs) :
    KindAnsOK S ℓ MP qep w n hWin b qStart qs qcs := by
  have hq := qTot_add_two_lt_two_pow_sub_32_of_modelRAMWidthOK hWin hW
  intro m s t hm hs ht v hv
  exact bhAns_of_kindHandleAnsPost S ℓ w (kindQTot b qStart qs) m hWin hq t v.1
    (hH m s t hm hs ht v hv)

end Wide

end S_AnsOK

section S_ArmShp

open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (sessHTy)
open _root_.ReductionDsl (keyIndRT)

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}

omit [Inhabited Pt] [Zero Pt] in
/-- `KindReach (m + 1)` gives the shape part at `qTot - m`. -/
theorem kindReachShp_of_succ {nIO : ℕ} {b : QueryBudget} {qStart qTot m : ℕ}
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindReach S ℓ nIO b qStart qTot (m + 1) s) :
    Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) s :=
  ((kindReach_iff S ℓ nIO b qStart qTot m s).1 (KindReach.step_noop h (Nat.le_succ m))).1

omit [Inhabited Pt] [Zero Pt] in
/-- **`kindHandleShpNF`**: fits-free NF shape triple of the whole halted handle. -/
theorem kindHandleShpNF
    {TrackInv : ℕ → Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailSessionTrack MP.sp.C.F
      _root_.CryptoVerification.E2E.Bytes → Prop}
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
      TrackInv)
    (nIO : ℕ) (b bOn bH : QueryBudget) (qStart qDR qep qTot m : ℕ)
    (Qh : ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q).denote → Prop)
    (hcap : cap ≤ 2 ^ 17)
    (hQki : ∀ kq : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote, Qh (Sum.inl (Sum.inl kq)) →
      (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) kq)).length ≤ nIO)
    (hMir : ∀ {t2 : Ty (atomicSig ℓ Pt)} {Γ0 : List (Ty (atomicSig ℓ Pt))}
      (ρ : Env (keyIndRT (ℓ := ℓ) (Pt := Pt) :: keyIndQT (ℓ := ℓ) (Pt := Pt) S :: t2 ::
        .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ0)),
      m < qTot →
      KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ .zero)))) →
      (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ nIO →
      (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get .zero))).length ≤ 2 ^ 17 →
      KindReach S ℓ nIO b qStart qTot m
        ((mirrorClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) bOn (.fst .v3) .v1 .v0).eval ρ,
         (ρ.get (.succ (.succ (.succ .zero)))).2))
    (hFinShp : ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
      KESuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap) (Γ := fsCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧
          KindReach S ℓ nIO b qStart qTot (m + 1)
            (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
            (ρ.get (.succ (.succ .zero))))).length ≤ cap)
        (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
          (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
          (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
        (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2))
    (hStepShp : ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
      KSuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap) (Γ := stCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
          Qh (.inr (ρ.get .zero)))
        (smStep.stepC bH qStart qDR qep .v1 (.fst .v0) (.snd .v0))
        (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2)) :
    KSuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap)
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero) ∧
        Qh (ρ.get (.succ .zero)))
      (kindHandleHalted (mkKindSubprogramsHaltedClamped smStep bOn) bH qStart qDR qep)
      (fun _ y => Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2) := by
  dsimp only [kindHandleHalted, Computational.Proofs.E2E.Dsl.KindRedHalted.kindStartStepHaltedC,
    mkKindSubprogramsHaltedClamped]
  refine KSuppNF.caseSum_pure _ (by simp [ExprOps, Expr.v1]) ?_ ?_
  · refine KSuppNF.caseSum_pure _ (by simp [ExprOps, Expr.v0]) ?_ ?_
    · -- `ki` arm
      refine KSuppNF.ite_gen _ ?_ ?_
      · refine KSuppNF.bind (KSuppNF.query_keyInd
          (R := fun _ y => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ cap) _
          (by simp [ExprOps, Expr.v0]) fun _ _ _ hy => hy) ?_
        refine KSuppNF.ret_pure _ ?_ ?_
        · simp only [ExprOps, Expr.v0, Expr.v1, Expr.v3, true_and, and_true]
          exact mirrorClampedE_pure _ _ _ _ (by simp [ExprOps]) (by simp [ExprOps]) (by simp [ExprOps])
        · intro ρ hp
          rcases ρ with _ | ⟨kr, _ | ⟨kq, _ | ⟨qL, _ | ⟨σH, _ | ⟨q, ρ⟩⟩⟩⟩⟩
          obtain ⟨⟨⟨⟨hm, hR, hQ⟩, hq⟩, hqL⟩, hkr⟩ := hp
          have hq' : q = Sum.inl qL := hq
          have hqL' : qL = Sum.inl kq := hqL
          have hQ' : Qh q := hQ
          rw [hq', hqL'] at hQ'
          exact ((kindReach_iff S ℓ nIO b qStart qTot m _).1
            (hMir (Env.cons kr (Env.cons kq (Env.cons qL (Env.cons σH (Env.cons q ρ))))) hm hR
              (hQki kq hQ') (le_trans hkr hcap))).1
      · refine KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v2]) ?_
        intro ρ hp
        rcases ρ with _ | ⟨kq, _ | ⟨qL, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩⟩
        exact kindReachShp_of_succ hp.1.1.2.1
    · -- `fs` arm
      refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (.opt .nat) (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote) =>
          Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) y.2) ?_
        (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => by
          rcases ρ with _ | ⟨y, ρ⟩
          exact hp.2)
      refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
          (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S)).denote) =>
          m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) y.1)
        (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0, Expr.v2]) ?_) ?_
      · intro ρ hp
        rcases ρ with _ | ⟨sid, _ | ⟨qL, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩⟩
        exact ⟨hp.1.1.1, hp.1.1.2.1⟩
      refine KSuppNF.caseOpt_gen _ ?_ ?_
      · refine (prepNone_noop_nf (KindReach S ℓ nIO b qStart qTot)
          (fun _ _ h => KindReach.step_noop h (Nat.le_succ _)) m fun ρ hp => ?_).conseq
          (fun _ h => h) fun _ y _ h => ((kindReach_iff S ℓ nIO b qStart qTot m y.2).1 h).1
        rcases ρ with _ | ⟨pr, ρ⟩
        exact hp.2.2
      · refine KSuppNF.bind (KSuppNF.query_keyInd
          (R := fun _ y => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ cap) _
          (by simp [Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicTestSessionE, ExprOps,
            Expr.v1]) fun _ _ _ hy => hy) ?_
        refine KSuppNF.ite_gen _ ?_ ?_
        · refine KSuppNF.bind (KSuppNF.query_keyInd
            (R := fun _ y => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ cap) _
            (by simp [Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicRevealSpkSkE, ExprOps,
              Expr.v1]) fun _ _ _ hy => hy) ?_
          refine KSuppNF.bind (KSuppNF.sample_pure (R := fun _ _ => True) _ _
            (by simp [ExprOps]) fun _ _ _ _ => trivial) ?_
          refine (hFinShp _).conseq ?_ fun _ _ _ h => h
          intro ρ hp
          rcases ρ with _ | ⟨ac, _ | ⟨kr2, _ | ⟨kr1, _ | ⟨idx, _ | ⟨pr, ρ⟩⟩⟩⟩⟩
          exact ⟨hp.1.1.1.2.1, hp.1.1.1.2.2, hp.1.2, hp.1.1.2⟩
        · refine KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v2]) ?_
          intro ρ hp
          rcases ρ with _ | ⟨kr1, _ | ⟨idx, _ | ⟨pr, ρ⟩⟩⟩
          exact kindReachShp_of_succ hp.1.2.2
  · -- DR arm
    refine ((hStepShp _).conseq ?_ fun _ _ _ h => h).bind
      (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => by
        rcases ρ with _ | ⟨y, ρ⟩
        exact hp.2)
    intro ρ hp
    rcases ρ with _ | ⟨qR, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩
    obtain ⟨⟨hm, hR, hQ⟩, hq⟩ := hp
    refine ⟨hm, hR, ?_⟩
    have hq' : q = Sum.inr qR := hq
    have hQ' : Qh q := hQ
    rw [hq'] at hQ'
    exact hQ'

end S_ArmShp

section S_FinIdx

open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (sessHTy)
open CryptoVerification.E2E.Costed (keyIndRT)

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt}

set_option hygiene false in
/-- Local abbreviation for the unlifted E2E op set. -/
local notation "EO" => e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
/-- Local abbreviation for the `KESuppNF` prefix at `compKindAnsPred … cap`. -/
local notation "KS" hWin => KESuppNF S ℓ MP w (hwPos hWin)
  (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)

/-- Trivial post for any expression. -/
private theorem kET_finIdx (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) :
    (KS hWin) P e (fun _ _ => True) := fun _ _ _ _ => trivial

/-- **finishStart generator, index.** A returned index of the lifted `finishStartSpkGenE` is the
`insts` length of the lifted input driver. -/
theorem finishStartSpkGenIdx_sem (hWin : RAMWordWindow w) (qS nP nB nO nS : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (bModeE : Expr EO Γ (.opt .bool)) (σE : Expr EO Γ (e2eDrvStateTy S ℓ))
    (argsE : Expr EO Γ (.prod (sidT S) (.prod keyIndRT (.prod keyIndRT BV256))))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)) = true) :
    (KS hWin) P (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.finishStartSpkGenE qS nP nB nO nS
          bModeE σE argsE))
      (fun ρ y => ∀ i : ℕ, y.1 = some i →
        i = ((liftE2EExpr (Pt := Pt) σE).eval ρ).2.2.2.1.length) := by
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := by exact (fun ρ p =>
      p = (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ))
    (HaltedKindKSuppExpr.KESuppNF.of_qFree hq fun _ _ => rfl) ?_
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kET_finIdx hWin _) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_
    intro ρ _ i h
    exact nomatch (show (none : Option ℕ) = some i from h)
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kET_finIdx hWin _) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_
    intro ρ _ i h
    exact nomatch (show (none : Option ℕ) = some i from h)
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_
    intro ρ hP
    match ρ, hP with
    | .cons s (.cons g (.cons p ρ')), ⟨⟨⟨_, hRa⟩, _⟩, _⟩ =>
      change p = (liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)).eval ρ' at hRa
      subst hRa
      intro i h
      cases h
      rfl

/-- **Body, index.** A returned index of the lifted `finishSpkWithPqrClampedBodyE` is the `insts`
length of the argument's driver. -/
theorem finishSpkBodyIdx_sem (hWin : RAMWordWindow w) (bOn : QueryBudget) (qStart : ℕ) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := [liftTy (Pt := Pt) (spkBodyArgTy S ℓ)]) (fun _ => True)
      (liftE2EExpr (Pt := Pt)
        (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart))
      (fun ρ y => ∀ i : ℕ, y.1.1 = some i → i = (envHd ρ).2.1.2.2.2.1.length) := by
  unfold finishSpkWithPqrClampedBodyE
  refine HaltedKindKSuppCong.KESuppNF.pair (Rb := fun _ _ => True)
    (finishStartSpkGenIdx_sem (S := S) (MP := MP) (cap := cap) (Γ := [_]) hWin _ _ _ _ _
      _ _ _ rfl) (kET_finIdx hWin _) ?_
  intro ρ x _ _ hx _
  match ρ with
  | .cons a .nil => exact hx

/-- `KindReach (m + 1) s` caps the driver's `insts` length by `qTot - (m + 1)`. -/
theorem kindReach_insts_le {nIO : ℕ} {b : QueryBudget} {qStart qTot m : ℕ}
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindReach S ℓ nIO b qStart qTot (m + 1) s) :
    s.1.2.2.2.1.length ≤ qTot - (m + 1) := by
  obtain ⟨-, ⟨-, -, -, ⟨hIl, -⟩, -⟩, -⟩ := h
  exact hIl.trans (Nat.min_le_right _ _)

/-- **`kindFin_idxNF`** (M2): `KindFinShp`'s statement with the index post
`∀ idx, y.1 = some idx → idx ≤ qTot`. -/
theorem kindFin_idxNF (hWin : RAMWordWindow w) (nIO : ℕ) (b bOn : QueryBudget)
    (qStart qTot m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
          (ρ.get (.succ (.succ .zero))))).length ≤ cap)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => ∀ idx : ℕ, y.1 = some idx → idx ≤ qTot) := by
  have key : ∀ (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) (i : ℕ),
      KindReach S ℓ nIO b qStart qTot (m + 1) s → i = s.1.2.2.2.1.length → i ≤ qTot := by
    intro s i hK hi
    have := kindReach_insts_le hK
    omega
  unfold finishStartSpkHaltedClampedE
  -- `letE σH`
  refine HaltedKindKSuppExpr.KESuppNF.letE
    (Ra := fun (ρ : Env (fsCtx S ℓ Pt Γ')) x => x = (ρ.get (.succ (.succ (.succ (.succ .zero))))).1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
  -- `letE (liftLet1E arg body)`
  refine HaltedKindKSuppExpr.KESuppNF.letE
    (Ra := fun (ρ' : Env (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: fsCtx S ℓ Pt Γ'))
      (r : (Ty.prod (Ty.prod _ _) _).denote) =>
      ∀ i : ℕ, r.1.1 = some i → i = (envHd ρ').1.2.2.2.1.length) ?_ ?_
  · refine HaltedKindKSuppLiftRen.KESuppNF.liftLet1E
      (Ra := fun (ρ' : Env (Ty.prod _ _ :: _)) (x : (Ty.prod _ (Ty.prod _ _)).denote) =>
        x.2.1 = (envHd ρ').1)
      (Q := fun _ => True) ?_ (finishSpkBodyIdx_sem (cap := cap) hWin bOn qStart)
      (fun _ _ _ _ => trivial) ?_
    · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ' _ => ?_
      cases ρ' with
      | cons _ _ => rfl
    · intro ρ' x y _ hx hy i hi
      have hy' : i = x.2.1.2.2.2.1.length := hy i hi
      rw [hx] at hy'
      exact hy'
  -- guard failure / slot failure / tracker snoc
  refine HaltedKindKSuppCong.KESuppNF.caseOpt
    (Re := fun (ρ'' : Env (Ty.prod (Ty.prod _ _) _ :: _)) o => o = (envHd ρ'').1.1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ'' _ => by cases ρ'' with | cons _ _ => rfl)
    ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ idx h => ?_
    exact nomatch (show (none : Option ℕ) = some idx from h)
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kET_finIdx hWin _) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ3 h => ?_
    cases ρ3 with
    | cons i ρ'' =>
      cases ρ'' with
      | cons r ρ' =>
        cases ρ' with
        | cons s ρ =>
          obtain ⟨⟨⟨⟨h0, hs⟩, hr⟩, hi⟩, -⟩ := h
          intro idx hidx
          change some i = some idx at hidx
          cases hidx
          change some i = r.1.1 at hi
          exact key s i (by rw [show s = _ from hs]; exact h0.2.1) (hr i hi.symm)
  · refine HaltedKindKSuppCong.KESuppNF.pair (Rb := fun _ _ => True)
      (HaltedKindKSuppExpr.KESuppNF.of_qFree
        (R := fun _ o => ∀ idx : ℕ, o = some idx → idx ≤ qTot) rfl fun ρ4 h => ?_)
      (kET_finIdx hWin _) fun _ _ _ _ hx _ => hx
    cases ρ4 with
    | cons k ρ3 =>
      cases ρ3 with
      | cons i ρ'' =>
        cases ρ'' with
        | cons r ρ' =>
          cases ρ' with
          | cons s ρ =>
            obtain ⟨⟨⟨⟨h0, hs⟩, hr⟩, hi⟩, -⟩ := h
            intro idx hidx
            change some i = some idx at hidx
            cases hidx
            change some i = r.1.1 at hi
            exact key s i (by rw [show s = _ from hs]; exact h0.2.1) (hr i hi.symm)

end S_FinIdx

section S_GsInv

open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)

/-! ### §1. Bounded list-set membership (copied from `HaltedKindStepSem`, private there) -/

private theorem foldr_set_mem {α : Type} (p : ℕ → Bool) (val : α) :
    ∀ (xs : List α) {y : α},
      y ∈ (xs.foldr (fun x (acc : ℕ × List α) => (acc.1 + 1, (if p acc.1 then val else x) :: acc.2))
        (0, [])).2 → y = val ∨ y ∈ xs
  | [], _, h => nomatch h
  | x :: xs, y, h => by
    simp only [List.foldr_cons, List.mem_cons] at h
    rcases h with h | h
    · by_cases hp : p (xs.foldr (fun x (acc : ℕ × List α) =>
          (acc.1 + 1, (if p acc.1 then val else x) :: acc.2)) (0, [])).1
      · simp only [hp, ↓reduceIte] at h
        exact Or.inl h
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
        subst h
        exact Or.inr List.mem_cons_self
    · rcases foldr_set_mem p val xs h with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem x hmem)

private theorem env_get_zero {S₀ : Sig} {Γ : List (Ty S₀)} {τ : Ty S₀}
    (x : τ.denote) (ρ : Env Γ) : Env.get (.cons x ρ) .zero = x := rfl

private theorem env_get_succ {S₀ : Sig} {Γ : List (Ty S₀)} {σ τ : Ty S₀}
    (x : σ.denote) (ρ : Env Γ) (i : Var Γ τ) : Env.get (.cons x ρ) (.succ i) = Env.get ρ i := rfl

private theorem localListSetE_eval_mem {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat)
    (valE : Expr O Γ t) (ρ : Env Γ) {y : t.denote}
    (hy : y ∈ (listSetE K lE iE valE).eval ρ) :
    y = valE.eval ρ ∨ y ∈ lE.eval ρ := by
  dsimp only [listSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, env_get_zero,
    env_get_succ] at hy
  rcases foldr_set_mem (fun n => decide (n + 1 + iE.eval ρ = (lE.eval ρ).length)) (valE.eval ρ)
      ((lE.eval ρ).take K) hy with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (List.mem_of_mem_take h)

/-! ### §2. Pure `prep` (`inl`) / `finish` `insts` facts (copied from `HaltedKindStepSem`) -/

section PrepFin

variable {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private theorem ite_inv {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} {v : t.denote}
    (h : (Expr.ite c a b).eval ρ = v) : a.eval ρ = v ∨ b.eval ρ = v := by
  change (if c.eval ρ then a.eval ρ else b.eval ρ) = v at h
  cases hc : c.eval ρ
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr h
  · simp only [hc, ↓reduceIte] at h; exact Or.inl h

private theorem caseOpt_inv {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t u : Ty (e2eSig ℓ)}
    {o : Expr O Γ (.opt t)} {n : Expr O Γ u} {sE : Expr O (t :: Γ) u} {ρ : Env Γ} {v : u.denote}
    (h : (Expr.caseOpt o n sE).eval ρ = v) :
    n.eval ρ = v ∨ ∃ y, o.eval ρ = some y ∧ sE.eval (.cons y ρ) = v := by
  cases ho : o.eval ρ with
  | none => left; simpa only [Expr.eval, ho] using h
  | some y => right; exact ⟨y, rfl, by simpa only [Expr.eval, ho] using h⟩

/-- An `inl` output of `prepLocalSmE2EE` leaves `insts` unchanged. -/
private theorem prepLocalSmE2EE_eval_inl_insts (qStart nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote) (p : (Ty.prod (smRT GhostStT) (e2eDrvStateTy S ℓ)).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inl p) :
    p.2.2.2.2.1 = x.1.2.2.2.1 := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h
  · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨d, -, h⟩
  · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨mt, -, h⟩
  · obtain rfl := Sum.inl.inj h; rfl
  rcases ite_inv h with h | h
  · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨g, -, h⟩
  · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨fq, -, h⟩
  · obtain rfl := Sum.inl.inj h; rfl
  exact (Sum.inr_ne_inl h).elim

/-- Lifted `prepLocalSmE2EE = inl`: `insts` unchanged. -/
private theorem appLiftPrep_inl_insts (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ)
    (pa : (liftTy (Pt := Pt) (Ty.prod (smRT GhostStT) (e2eDrvStateTy S ℓ))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inl pa) :
    pa.2.2.2.2.1 = (argE.eval ρ).1.2.2.2.1 := by
  have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ)
  rw [ops.appLiftE_eval _ argE ρ (unliftVal (argE.eval ρ)) hx.symm] at h
  rw [← hx]
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at h ⊢
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) with
  | inr p => rw [hr] at h; cases h
  | inl p =>
    rw [hr] at h
    have hp : liftVal (Pt := Pt) p = pa := Sum.inl.inj h
    subst hp
    have hinsts := prepLocalSmE2EE_eval_inl_insts qStart nCorr nPrins x p hr
    obtain ⟨a, b0, cp, adv, insts, metas, rest⟩ := p
    obtain ⟨⟨b0', cp', adv', insts', metas', rest'⟩, ix⟩ := x
    dsimp only at hinsts
    exact congrArg (List.map (liftVal (Pt := Pt))) hinsts

/-- Pure `finishLocalSmE2EE`: every instance either carries `some x.2.2.2.2.2` or is old. -/
private theorem finishLocalSmE2EE_eval_insts (qStart : ℕ) (x : (finishLocalSmInTy S ℓ).denote) :
    ∀ d' ∈ ((finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart).eval (.cons x .nil)).2.2.2.1,
      d'.2.2.2.2.2 = some x.2.2.2.2.2 ∨ d' ∈ x.1.2.2.2.1 := by
  unfold finishLocalSmE2EE
  dsimp only [Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
  intro d' hd'
  rcases localListSetE_eval_mem qStart _ _ _ _ hd' with rfl | hmem
  · exact Or.inl rfl
  · exact Or.inr hmem

/-- Lifted `finishLocalSmE2EE` `insts` facts. -/
private theorem appLiftFinish_insts (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qStart : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (finishLocalSmInTy S ℓ)))
    (ρ : Env Γ) :
    ∀ da ∈ ((ops.appLiftE (finishLocalSmE2EE (S := S) qStart) argE).eval ρ).2.2.2.1,
      da.2.2.2.2.2 = some (argE.eval ρ).2.2.2.2.2 ∨ da ∈ (argE.eval ρ).1.2.2.2.1 := by
  have hx : argE.eval ρ = liftVal (Pt := Pt) (unliftVal (Pt := Pt) (argE.eval ρ)) :=
    (liftVal_unliftVal (Pt := Pt) (argE.eval ρ)).symm
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at hx
  rw [ops.appLiftE_eval (finishLocalSmE2EE (S := S) qStart) argE ρ x hx, hx]
  have hmem := finishLocalSmE2EE_eval_insts (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) qStart x
  generalize (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) qStart).eval (.cons x .nil) = s' at hmem ⊢
  obtain ⟨b0, cp, adv, insts, metas, rest⟩ := s'
  obtain ⟨⟨b0', cp', adv', insts', metas', rest'⟩, ix0, ctx0, qf0, r0, gs'0⟩ := x
  dsimp only at hmem
  intro da hda
  change da ∈ List.map (liftVal (Pt := Pt)) insts at hda
  rcases List.mem_map.1 hda with ⟨d', hd', rfl⟩
  rcases hmem d' hd' with hgs | hin
  · left
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := d'
    dsimp only at hgs
    subst hgs
    rfl
  · right
    exact List.mem_map_of_mem hin

end PrepFin

/-! ### §3. Receive tail from P4a's `dl` / `ij` / `cr` arm lemmas -/

section Tail

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hWin : RAMWordWindow w} {cap : ℕ}

set_option hygiene false in
local notation "KOt" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

set_option hygiene false in
local notation "KA" => compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap

/-- **Receive tail**: `haltedDrRecvTailC` preserves `GsTransWF`. -/
theorem recvTailGsTransWF (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr KOt Γ (gsAtomicTy ℓ Pt)} {shE : Expr KOt Γ (sessHTy ℓ Pt)}
    (tailE : Expr KOt Γ (smRecvTailTy ℓ Pt))
    (hin : KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => GsTransWF ℓ x.1)) :
    KSuppNF S ℓ MP w (hwPos hWin) KA P
      (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  have htl : KESuppNF S ℓ MP w (hwPos hWin) KA P tailE (fun _ _ => True) :=
    fun _ _ _ _ => trivial
  have h0 := HaltedKindKSuppCong.KESuppNF.pair hin htl
    (R := fun _ (x : (Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))
        (smRecvTailTy ℓ Pt)).denote) => GsTransWF ℓ x.1.1)
    fun _ _ _ _ h _ => h
  unfold haltedDrRecvTailC
  refine HaltedKindKSupp.KSuppNF.bind h0 ?_
  refine HaltedKindKSupp.KSuppNF.caseSum_pure (.snd .v0) (by simp [ExprOps, Expr.v0]) ?_ ?_
  · refine dlArmGsTransWF (hWin := hWin) q _ (KESuppNF.of_qFree rfl fun ρ h => ?_)
    match ρ, h with
    | .cons _ (.cons _ _), ⟨⟨_, hx⟩, _⟩ => exact hx
  · refine HaltedKindKSupp.KSuppNF.caseSum_pure .v0 (by simp [ExprOps, Expr.v0]) ?_ ?_
    · refine ijArmGsTransWF (hWin := hWin) q qep _ (KESuppNF.of_qFree rfl fun ρ h => ?_)
      match ρ, h with
      | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => exact hx
    · refine crArmGsTransWF (hWin := hWin) q _ (KESuppNF.of_qFree rfl fun ρ h => ?_)
      match ρ, h with
      | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => exact hx

end Tail

/-! ### §4. The step walk -/

section Walk

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

omit [BitCodec Pt] in
/-- **`hInl`**: on `prep = inl ans`, `inlRetE` preserves `KindGsInv`. -/
theorem gsInv_inl {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qStart : ℕ)
    (ans : (liftTy (Pt := Pt) (.prod (smRT GhostStT) (e2eDrvStateTy S ℓ))).denote)
    (po : (prepOutAT S ℓ Pt).denote) (top : (topT S ℓ Pt).denote)
    (ρ : Env (stepCtx S ℓ Pt Γ'))
    (hI : KindGsInv S ℓ (ρ.get (.succ .zero)))
    (htop : top = (topE (MP := MP) Γ').eval ρ)
    (hpo : po = (prepE (MP := MP) Γ' b qStart).eval (.cons top ρ))
    (hinl : po = .inl ans) :
    KindGsInv S ℓ ((inlRetE (MP := MP) Γ').eval (.cons ans (.cons po (.cons top ρ)))).2 := by
  rw [hinl] at hpo
  have hdr := appLiftPrep_inl_insts (stOps ℓ MP) (nInstOf S b qStart) _ _ _
    (.cons top ρ) ans hpo.symm
  have htop1 : top.1 = ρ.get (.succ .zero) := by rw [htop]; rfl
  have harg : (((Expr.pair (.fst (.fst .v0)) (.snd .v0) :
      Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') _).eval (.cons top ρ))).1 =
      (ρ.get (.succ .zero)).1 := by
    change top.1.1 = _; rw [htop1]
  rw [harg] at hdr
  change KindGsInv S ℓ (ans.2, top.1.2)
  intro d hd gs hgs
  change d ∈ ans.2.2.2.2.1 at hd
  rw [hdr] at hd
  exact hI d hd gs hgs

omit [BitCodec Pt] in
/-- `StepArmPre` gives `GsTransWF` of the active game state `act.1`. -/
theorem stepArmPre_gsTransWF {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qStart : ℕ)
    {P : Env (stepCtx S ℓ Pt Γ') → Prop}
    (hP : ∀ ρ, P ρ → KindGsInv S ℓ (ρ.get (.succ .zero)))
    {RT : Env (trkCtx S ℓ Pt Γ') → (sessHTy ℓ Pt).denote → Prop}
    (ρ4 : Env (armCtx S ℓ Pt Γ'))
    (h4 : StepArmPre (MP := MP) P RT b qStart ρ4) :
    GsTransWF ℓ (envHd (envTl ρ4)).1 := by
  rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
  obtain ⟨hPρ, htop, hpo, hinr, -⟩ :=
    (stepArmPre_cons P RT b qStart sh act po top ρ).1 h4
  rw [hinr] at hpo
  have hs : (((Expr.pair (.fst (.fst .v0)) (.snd .v0) :
      Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') _).eval (.cons top ρ))).1 =
      (ρ.get (.succ .zero)).1 := by
    change top.1.1 = _; rw [htop]; rfl
  obtain ⟨hmem, hg⟩ := appLiftPrep_inr_mem (stOps ℓ MP) _ _ _ _ (.cons top ρ) act hpo.symm
  rw [hs] at hmem
  exact hP ρ hPρ _ hmem act.1 hg

omit [BitCodec Pt] in
/-- **`hFin`**: `finRetE` gives `KindGsInv` from `GsTransWF ℓ y.2.1`. -/
theorem gsInv_fin {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qStart : ℕ)
    {P : Env (stepCtx S ℓ Pt Γ') → Prop}
    (hP : ∀ ρ, P ρ → KindGsInv S ℓ (ρ.get (.succ .zero)))
    {RT : Env (trkCtx S ℓ Pt Γ') → (sessHTy ℓ Pt).denote → Prop}
    (y : (stepOutT ℓ Pt).denote) (ρ4 : Env (armCtx S ℓ Pt Γ'))
    (h4 : StepArmPre (MP := MP) P RT b qStart ρ4) (hgs' : GsTransWF ℓ y.2.1) :
    KindGsInv S ℓ ((finRetE (MP := MP) Γ' b qStart).eval (.cons y ρ4)).2 := by
  rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
  obtain ⟨hPρ, htop, -, -, -⟩ :=
    (stepArmPre_cons P RT b qStart sh act po top ρ).1 h4
  have hI := hP ρ hPρ
  have htop1 : top.1 = ρ.get (.succ .zero) := by rw [htop]; rfl
  have hdr := appLiftFinish_insts (stOps ℓ MP) (nInstOf S b qStart)
    (.pair (.fst (.fst .v4))
      (.pair (.fst (.snd .v4))
        (.pair (.snd (.snd .v2))
          (.pair (.fst (.snd .v2))
            (.pair (.fst .v0) (.fst (.snd .v0)))))))
    (.cons y (.cons sh (.cons act (.cons po (.cons top ρ)))))
  intro da hda gs hgs_mem
  rcases hdr da hda with hnew | hold
  · change da.2.2.2.2.2 = some y.2.1 at hnew
    rw [hnew] at hgs_mem
    cases hgs_mem
    exact hgs'
  · change da ∈ top.1.1.2.2.2.1 at hold
    rw [htop1] at hold
    exact hI da hold gs hgs_mem

variable {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}

/-- **Step preservation of `KindGsInv`** (generic `MP`, budget `b`, pre `P`): the halted DR step
`haltedStepLocalSmGenC (stOps ℓ MP)` maps a `KindGsInv` input state to a `KindGsInv` output. -/
theorem stepGenC_gsInv {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qStart qInst qep : ℕ)
    (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (hP : ∀ ρ, P ρ → KindGsInv S ℓ (ρ.get (.succ .zero))) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl b qStart qInst qep
        (Γ := stepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0))
      (fun _ y => KindGsInv S ℓ y.2) := by
  refine stepGenC_KSuppNF_of_arms (MP := MP) (hw := hwPos hWin)
    (A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
    b qStart qInst qep P
    (fun _ y => KindGsInv S ℓ y.2)
    (fun _ _ => True)
    (fun _ y => GsTransWF ℓ y.2.1)
    ?_ (trackE_KESuppNF_true b qStart _) ?_ ?_ ?_ ?_
  · intro ans po top ρ hPρ htop hpo hinl
    exact gsInv_inl b qStart ans po top ρ (hP ρ hPρ) htop hpo hinl
  · refine trArmGsTransWF (hWin := hWin) qInst (min qep (qInst + 4)) .v0
      (KESuppNF.of_qFree rfl fun ρ5 h => ?_)
    match ρ5, h with
    | .cons _ (.cons sh (.cons act ρ2)), h =>
      exact stepArmPre_gsTransWF b qStart hP (.cons sh (.cons act ρ2)) h.1
  · refine chArmGsTransWF (hWin := hWin) qInst (min qep (qInst + 4)) .v0
      (KESuppNF.of_qFree rfl fun ρ6 h => ?_)
    match ρ6, h with
    | .cons _ (.cons _ (.cons sh (.cons act ρ2))), h =>
      exact stepArmPre_gsTransWF b qStart hP (.cons sh (.cons act ρ2)) h.1.1
  · refine recvTailGsTransWF (hWin := hWin) qInst (min qep (qInst + 4)) .v0
      (KESuppNF.of_qFree rfl fun ρ6 h => ?_)
    match ρ6, h with
    | .cons _ (.cons _ (.cons sh (.cons act ρ2))), h =>
      exact stepArmPre_gsTransWF b qStart hP (.cons sh (.cons act ρ2)) h.1.1
  · intro y ρ4 h4 hQA
    exact gsInv_fin b qStart hP y ρ4 h4 hQA

end Walk

end S_GsInv

section S_GsInvHandle

open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (sessHTy)

/-! ## 1. State-level facts -/

section State

variable {S : Setup} {ℓ : ℕ} {Pt : Type}

/-- `KindGsInv` reads only the driver tail `.1.2.2.2`. -/
theorem kindGsInv_of_rest {s s' : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindGsInv S ℓ s) (h1 : s'.1.2.2.2 = s.1.2.2.2) : KindGsInv S ℓ s' := by
  unfold KindGsInv at h ⊢
  rw [h1]
  exact h

/-- **finishStart post (state level).** If the body's output driver satisfies
`FinishSpkBodyPostShp 0 n` w.r.t. a `KindGsInv` input, then `KindGsInv` holds for any session list:
old instances keep `GsTransWF`; the fresh instance has `trans = []`. -/
theorem kindGsInv_of_bodyPostShp {n : ℕ}
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) (d' : (drvTy S ℓ Pt).denote)
    (hI : KindGsInv S ℓ s) (hd : FinishSpkBodyPostShp S ℓ Pt 0 n s.1 d')
    (ss' : List (sessHTy ℓ Pt).denote) : KindGsInv S ℓ (d', ss') := by
  rcases hd with rfl | ⟨x, mt, rfl, -, -, hx⟩
  · exact hI
  · unfold KindGsInv at hI ⊢
    intro d hd gs hgs
    rcases mem_take_snoc hd with hd | rfl
    · exact hI d hd gs hgs
    · have h := (hx gs hgs).2.2
      have h0 : gs.2.2.2.2.2.2.1 = [] := by
        change (gs.2.2).2.2.2.2.1 = []
        rw [h]
      unfold GsTransWF
      intro r hr
      rw [h0] at hr
      exact absurd hr List.not_mem_nil

end State

/-! ## 2. Init -/

/-! ## 3. The `fs` arm: `finishStartSpkHaltedClampedE` -/

section Walk

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt}

omit [Inhabited Pt] [Zero Pt] in
/-- Trivial post for any expression. -/
private theorem kET_gsInvH {hw : 0 < w}
    {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (_root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) :
    KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

/-- **`finishStart_gsInv`**: `KindGsInv` of the input state is preserved by the clamped
`finishStartSpkHaltedClampedE` (no premise beyond the word window). -/
theorem finishStart_gsInv (hWin : RAMWordWindow w) (bOn : QueryBudget) (qStart : ℕ)
    (Γ' : List (Ty (atomicSig ℓ Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => KindGsInv S ℓ (ρ.get (.succ (.succ (.succ (.succ .zero))))).1)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => KindGsInv S ℓ y.2) := by
  have hBody := finishSpkBodyShp_sem (S := S) (MP := MP) (cap := cap) hWin (epMax := 0)
    (Nat.zero_le _) bOn qStart
  unfold finishStartSpkHaltedClampedE
  -- `letE σH`
  refine HaltedKindKSuppExpr.KESuppNF.letE
    (Ra := fun (ρ : Env (fsCtx S ℓ Pt Γ')) x => x = (ρ.get (.succ (.succ (.succ (.succ .zero))))).1)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
  -- `letE (liftLet1E arg body)`
  refine HaltedKindKSuppExpr.KESuppNF.letE
    (Ra := fun (ρ' : Env (Ty.prod _ _ :: _)) (r : (Ty.prod (Ty.prod _ _) _).denote) =>
      FinishSpkBodyPostShp S ℓ Pt 0 (min qStart (min bOn.q_total S.N_send_tot)) (envHd ρ').1 r.1.2)
    ?_ ?_
  · refine HaltedKindKSuppLiftRen.KESuppNF.liftLet1E
      (Ra := fun (ρ' : Env (Ty.prod _ _ :: _)) (x : (Ty.prod _ (Ty.prod _ _)).denote) =>
        x.2.1 = (envHd ρ').1)
      (Q := fun _ => True) ?_ hBody (fun _ _ _ _ => trivial) ?_
    · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ' _ => ?_
      cases ρ' with
      | cons _ _ => rfl
    · intro ρ' x y _ hx hy
      have hy' : FinishSpkBodyPostShp S ℓ Pt 0 (min qStart (min bOn.q_total S.N_send_tot))
          x.2.1 y.1.2 := hy
      rw [hx] at hy'
      exact hy'
  -- guard failure / slot failure / tracker snoc
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kET_gsInvH _) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ'' h => ?_
    cases ρ'' with
    | cons r ρ' =>
      cases ρ' with
      | cons s ρ =>
        obtain ⟨⟨⟨h0, hs⟩, hr⟩, -⟩ := h
        exact kindGsInv_of_bodyPostShp s r.1.2 (by rw [show s = _ from hs]; exact h0) hr _
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kET_gsInvH _) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ3 h => ?_
    cases ρ3 with
    | cons _ ρ'' =>
      cases ρ'' with
      | cons r ρ' =>
        cases ρ' with
        | cons s ρ =>
          obtain ⟨⟨⟨⟨h0, hs⟩, hr⟩, -⟩, -⟩ := h
          exact kindGsInv_of_bodyPostShp s r.1.2 (by rw [show s = _ from hs]; exact h0) hr _
  refine HaltedKindKSuppCong.KESuppNF.pair (Ra := fun _ _ => True)
    (Rb := fun (ρ4 : Env (_ :: _ :: Ty.prod (Ty.prod _ _) _ :: Ty.prod _ _ :: _))
      (y : (Ty.prod _ _).denote) => y.1 = (ρ4.get (.succ (.succ .zero))).1.2 ∧
      ∃ sh : (sessHTy ℓ Pt).denote,
        y.2 = List.take (min qStart (min bOn.q_total S.N_send_tot) + 1)
          ((ρ4.get (.succ (.succ (.succ .zero)))).2 ++ [sh]) ∧
        (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = [])
    (kET_gsInvH _) ?_ ?_
  · exact HaltedKindKSuppCong.KESuppNF.pair
      (HaltedKindKSuppExpr.KESuppNF.of_qFree (R := fun (ρ4 : Env (_ :: _ :: Ty.prod (Ty.prod _ _) _ :: Ty.prod _ _ :: _)) d =>
        d = (ρ4.get (.succ (.succ .zero))).1.2) rfl fun _ _ => rfl)
      (snocTrack_sem hWin _ _ rfl _) fun _ _ _ _ h₁ h₂ => ⟨h₁, h₂⟩
  · intro ρ4
    cases ρ4 with
    | cons k ρ3 =>
      cases ρ3 with
      | cons n ρ'' =>
        cases ρ'' with
        | cons r ρ' =>
          cases ρ' with
          | cons s ρ =>
            rintro x ⟨y₁, y₂⟩ ⟨⟨⟨⟨h0, hs⟩, hr⟩, -⟩, -⟩ - ⟨hy₁, -⟩
            change y₁ = r.1.2 at hy₁
            subst hy₁
            exact kindGsInv_of_bodyPostShp s r.1.2 (by rw [show s = _ from hs]; exact h0) hr _

/-! ## 4. The whole handle -/

/-- **`kindHandleGsInvNF`**: NF triple of the whole halted handle with post `KindGsInv ℓ y.2`.
`R` is an arbitrary extra state predicate, threaded only to the DR step hypothesis `hStep`
(P3 instantiates it with `m < qTot ∧ KindReachSem (m + 1)` and combines via `KSuppNF.and`). -/
theorem kindHandleGsInvNF
    {TrackInv : ℕ → Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailSessionTrack MP.sp.C.F
      _root_.CryptoVerification.E2E.Bytes → Prop}
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
      TrackInv)
    (hWin : RAMWordWindow w) (bOn bH : QueryBudget) (qStart qDR qep : ℕ)
    (R : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)
    (Qh : ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q).denote → Prop)
    (hStep : ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
      KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
        (Γ := stCtx S ℓ Pt Γ')
        (fun ρ => R (ρ.get (.succ .zero)) ∧ KindGsInv S ℓ (ρ.get (.succ .zero)) ∧
          Qh (.inr (ρ.get .zero)))
        (smStep.stepC bH qStart qDR qep .v1 (.fst .v0) (.snd .v0))
        (fun _ y => KindGsInv S ℓ y.2)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (fun ρ => R (ρ.get .zero) ∧ KindGsInv S ℓ (ρ.get .zero) ∧ Qh (ρ.get (.succ .zero)))
      (kindHandleHalted (mkKindSubprogramsHaltedClamped smStep bOn) bH qStart qDR qep)
      (fun _ y => KindGsInv S ℓ y.2) := by
  dsimp only [kindHandleHalted, Computational.Proofs.E2E.Dsl.KindRedHalted.kindStartStepHaltedC,
    mkKindSubprogramsHaltedClamped]
  refine KSuppNF.caseSum_pure _ (by simp [ExprOps, Expr.v1]) ?_ ?_
  · refine KSuppNF.caseSum_pure _ (by simp [ExprOps, Expr.v0]) ?_ ?_
    · -- `ki` arm
      refine KSuppNF.ite_gen _ ?_ ?_
      · refine KSuppNF.bind (KSuppNF.query_keyInd (R := fun _ _ => True) _
          (by simp [ExprOps, Expr.v0]) fun _ _ _ _ => trivial) ?_
        refine KSuppNF.ret_pure _ ?_ ?_
        · simp only [ExprOps, Expr.v0, Expr.v1, Expr.v3, true_and, and_true]
          exact mirrorClampedE_pure _ _ _ _ (by simp [ExprOps]) (by simp [ExprOps]) (by simp [ExprOps])
        · intro ρ hp
          rcases ρ with _ | ⟨kr, _ | ⟨kq, _ | ⟨qL, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩⟩⟩
          simp only [envTl_cons, envHd_cons] at hp
          refine kindGsInv_of_rest hp.1.1.1.2.1 ?_
          exact mirrorClampedE_rest _ _ _ _ _
      · refine KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v2]) ?_
        intro ρ hp
        rcases ρ with _ | ⟨kq, _ | ⟨qL, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩⟩
        simp only [envTl_cons, envHd_cons] at hp
        exact hp.1.1.2.1
    · -- `fs` arm
      refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (.opt .nat) (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote) =>
          KindGsInv S ℓ y.2) ?_
        (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => by
          rcases ρ with _ | ⟨y, ρ⟩
          exact hp.2)
      refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
          (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S)).denote) =>
          KindGsInv S ℓ y.1)
        (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0, Expr.v2]) ?_) ?_
      · intro ρ hp
        rcases ρ with _ | ⟨sid, _ | ⟨qL, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩⟩
        simp only [envTl_cons, envHd_cons] at hp
        exact hp.1.1.2.1
      refine KSuppNF.caseOpt_gen _ ?_ ?_
      · exact prepNone_noop_nf (fun _ s => KindGsInv S ℓ s) (fun _ _ h => h) 0 fun ρ hp => by
          rcases ρ with _ | ⟨pr, ρ⟩
          simp only [envTl_cons, envHd_cons] at hp
          exact hp.2
      · refine KSuppNF.bind (KSuppNF.query_keyInd (R := fun _ _ => True) _
          (by simp [Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicTestSessionE, ExprOps,
            Expr.v1]) fun _ _ _ _ => trivial) ?_
        refine KSuppNF.ite_gen _ ?_ ?_
        · refine KSuppNF.bind (KSuppNF.query_keyInd (R := fun _ _ => True) _
            (by simp [Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicRevealSpkSkE, ExprOps,
              Expr.v1]) fun _ _ _ _ => trivial) ?_
          refine KSuppNF.bind (KSuppNF.sample_pure (R := fun _ _ => True) _ _
            (by simp [ExprOps]) fun _ _ _ _ => trivial) ?_
          refine (finishStart_gsInv (cap := cap) hWin bOn qStart _).conseq ?_ fun _ _ _ h => h
          intro ρ hp
          rcases ρ with _ | ⟨ac, _ | ⟨kr2, _ | ⟨kr1, _ | ⟨idx, _ | ⟨pr, ρ⟩⟩⟩⟩⟩
          exact hp.1.1.1.2
        · refine KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v2]) ?_
          intro ρ hp
          rcases ρ with _ | ⟨kr1, _ | ⟨idx, _ | ⟨pr, ρ⟩⟩⟩
          exact hp.1.2
  · -- DR arm
    refine KSuppNF.bind
      (Ra := fun _ (y : (Ty.prod (atomicSmRT ℓ Pt) (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote) =>
        KindGsInv S ℓ y.2)
      ((hStep _).conseq ?_ fun _ _ _ h => h)
      (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => by
        rcases ρ with _ | ⟨y, ρ⟩
        exact hp.2)
    intro ρ hp
    rcases ρ with _ | ⟨qR, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩
    simp only [envTl_cons, envHd_cons] at hp
    obtain ⟨⟨hR, hG, hQ⟩, hq⟩ := hp
    refine ⟨hR, hG, ?_⟩
    have hq' : q = Sum.inr qR := hq
    have hQ' : Qh q := hQ
    rw [hq'] at hQ'
    exact hQ'

end Walk

end S_GsInvHandle

section S_GsInvP6

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) {w : ℕ} (hWin : RAMWordWindow w) (cap : ℕ)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **DR step arm** at `p6SmStep`: `KindGsInv` of the input state is preserved. -/
theorem p6SmStep_gsInv (bH : QueryBudget) (qStart qInst qep : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt)))
    (P : Env (stCtx S ℓ Pt Γ') → Prop)
    (hP : ∀ ρ, P ρ → KindGsInv S ℓ (ρ.get (.succ .zero))) :
    KSuppNF S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
      (compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) cap) P
      ((p6SmStep S ℓ MP).stepC bH qStart qInst qep .v1 (.fst .v0) (.snd .v0))
      (fun _ y => KindGsInv S ℓ y.2) := by
  rw [p6SmStep_stepC_eq]
  exact stepGenC_gsInv (MP := mpArgsOfBundle MP) (hWin := hWin) (cap := cap) bH qStart qInst qep
    P hP

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **Source handle NF triple**: `(redsHalted …).kindRed.handle` preserves `KindGsInv`. -/
theorem p6Handle_gsInvNF (qep : ℕ) (b : QueryBudget) (qStart qDR qInst : ℕ) :
    KSuppNF S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
      (compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) cap)
      (fun ρ => True ∧ KindGsInv S ℓ (ρ.get .zero) ∧ True)
      (redsHalted (Pt := Pt) S ℓ (mpArgsOfBundle MP).P (mpArgsOfBundle MP).sp.C
        (mpArgsOfBundle MP).sp.K qep (mpArgsOfBundle MP).sp.decT (mpArgsOfBundle MP).sp.encT
        b qStart qDR qInst).kindRed.handle
      (fun _ y => KindGsInv S ℓ y.2) :=
  kindHandleGsInvNF (cap := cap) (p6SmStep S ℓ MP) hWin (onlineClampedBudget b)
    (onlineClampedBudget b) qStart qInst qep (fun _ => True) (fun _ => True)
    (fun Γ' => p6SmStep_gsInv S ℓ MP hWin cap _ _ _ _ Γ' _ (fun _ h => h.2.1))

end S_GsInvP6

section S_HandleAnsNF

open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (sessHTy)
open _root_.ReductionDsl (keyIndRT)

/-- The `.noneResp` `keyInd` answer is short. -/
theorem encode_noneResp_le {ℓ : ℕ} {Pt : Type} :
    (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (.inl ()))).length ≤ 2 ^ 17 := by
  change (BitCodec.encode (0 : ℕ)).length ≤ 2 ^ 17
  rw [encode_nat_length]
  simp [natToBits]

section Gen

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}

omit [Inhabited Pt] [Zero Pt] in
/-- **`kindHandleAnsShpNF_gen`**: NF answer-shape triple of the whole halted handle. -/
theorem kindHandleAnsShpNF_gen
    {TrackInv : ℕ → Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailSessionTrack MP.sp.C.F
      _root_.CryptoVerification.E2E.Bytes → Prop}
    (smStep : HaltedLocalSmKindStepInst S ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
      TrackInv)
    (nIO : ℕ) (b bOn bH : QueryBudget) (qStart qDR qep qTot m : ℕ)
    (Qh : ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q).denote → Prop)
    (hcap : cap ≤ 2 ^ 17)
    (hFin : ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
      KESuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap) (Γ := fsCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧
          KindReach S ℓ nIO b qStart qTot (m + 1)
            (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
            (ρ.get (.succ (.succ .zero))))).length ≤ cap)
        (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
          (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
          (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
        (fun _ y => ∀ idx : ℕ, y.1 = some idx → idx ≤ qTot))
    (hStep : ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
      KSuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap) (Γ := stCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
          Qh (.inr (ρ.get .zero)))
        (smStep.stepC bH qStart qDR qep .v1 (.fst .v0) (.snd .v0))
        (fun _ y => ∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21)) :
    KSuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap)
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero) ∧
        Qh (ρ.get (.succ .zero)))
      (kindHandleHalted (mkKindSubprogramsHaltedClamped smStep bOn) bH qStart qDR qep)
      (fun _ y => KindHandleAnsShpW ℓ qTot y.1) := by
  dsimp only [kindHandleHalted, Computational.Proofs.E2E.Dsl.KindRedHalted.kindStartStepHaltedC,
    mkKindSubprogramsHaltedClamped]
  refine KSuppNF.caseSum_pure _ (by simp [ExprOps, Expr.v1]) ?_ ?_
  · refine KSuppNF.caseSum_pure _ (by simp [ExprOps, Expr.v0]) ?_ ?_
    · -- `ki` arm
      refine KSuppNF.ite_gen _ ?_ ?_
      · refine KSuppNF.bind (KSuppNF.query_keyInd
          (R := fun _ y => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ cap) _
          (by simp [ExprOps, Expr.v0]) fun _ _ _ hy => hy) ?_
        refine KSuppNF.ret_pure _ ?_ ?_
        · simp only [ExprOps, Expr.v0, Expr.v1, Expr.v3, true_and, and_true]
          exact mirrorClampedE_pure _ _ _ _ (by simp [ExprOps]) (by simp [ExprOps]) (by simp [ExprOps])
        · intro ρ hp
          rcases ρ with _ | ⟨kr, _ | ⟨kq, _ | ⟨qL, _ | ⟨σH, _ | ⟨q, ρ⟩⟩⟩⟩⟩
          exact le_trans hp.2 hcap
      · refine KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v2]) ?_
        intro ρ _
        exact encode_noneResp_le
    · -- `fs` arm
      refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (.opt .nat) (Ty.prod (drvTy S ℓ Pt)
          (.list (sessHTy ℓ Pt)))).denote) => ∀ idx : ℕ, y.1 = some idx → idx ≤ qTot) ?_
        (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => by
          rcases ρ with _ | ⟨y, ρ⟩
          exact hp.2)
      refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
          (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S)).denote) =>
          m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) y.1)
        (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0, Expr.v2]) ?_) ?_
      · intro ρ hp
        rcases ρ with _ | ⟨sid, _ | ⟨qL, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩⟩
        exact ⟨hp.1.1.1, hp.1.1.2.1⟩
      refine KSuppNF.caseOpt_gen _ ?_ ?_
      · refine KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) ?_
        intro ρ _ idx h
        cases h
      · refine KSuppNF.bind (KSuppNF.query_keyInd
          (R := fun _ y => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ cap) _
          (by simp [Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicTestSessionE, ExprOps,
            Expr.v1]) fun _ _ _ hy => hy) ?_
        refine KSuppNF.ite_gen _ ?_ ?_
        · refine KSuppNF.bind (KSuppNF.query_keyInd
            (R := fun _ y => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ cap) _
            (by simp [Computational.Proofs.E2E.Dsl.KindRedHalted.mkAtomicRevealSpkSkE, ExprOps,
              Expr.v1]) fun _ _ _ hy => hy) ?_
          refine KSuppNF.bind (KSuppNF.sample_pure (R := fun _ _ => True) _ _
            (by simp [ExprOps]) fun _ _ _ _ => trivial) ?_
          refine (hFin _).conseq ?_ fun _ _ _ h => h
          intro ρ hp
          rcases ρ with _ | ⟨ac, _ | ⟨kr2, _ | ⟨kr1, _ | ⟨idx, _ | ⟨pr, ρ⟩⟩⟩⟩⟩
          exact ⟨hp.1.1.1.2.1, hp.1.1.1.2.2, hp.1.2, hp.1.1.2⟩
        · refine KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v2]) ?_
          intro ρ _ idx h
          cases h
  · -- DR arm
    refine ((hStep _).conseq ?_ fun _ _ _ h => h).bind
      (KSuppNF.ret_pure _ (by simp [ExprOps, Expr.v0]) fun ρ hp => by
        rcases ρ with _ | ⟨y, ρ⟩
        exact hp.2)
    intro ρ hp
    rcases ρ with _ | ⟨qR, _ | ⟨σH, _ | ⟨q, _⟩⟩⟩
    obtain ⟨⟨hm, hR, hQ⟩, hq⟩ := hp
    refine ⟨hm, hR, ?_⟩
    have hq' : q = Sum.inr qR := hq
    have hQ' : Qh q := hQ
    rw [hq'] at hQ'
    exact hQ'

end Gen

/-! ## P6 instance -/

section P6

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)

omit [DecidableEq Pt] [SampleableType Pt] [Zero Pt] [Inhabited Pt] in
/-- **M3 `kindHandleAnsShpNF`**: the answer-shape NF triple of the P6 handle, from M2 (`hFin`,
`kindFin_idxNF`) and M1 (`hStep`, `kindStep_wireNF`). -/
theorem kindHandleAnsShpNF (m : ℕ)
    (hFin : ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
      KESuppNF S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
        (compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17))
        (Γ := fsCtx S ℓ Pt Γ')
        (fun ρ => m < kindQTot b qStart qs ∧
          KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) (m + 1)
            (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤
            2 ^ 17 ∧
          (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
            (ρ.get (.succ (.succ .zero))))).length ≤ 2 ^ 17)
        (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := (mpArgsOfBundle MP).P)
          (C := (mpArgsOfBundle MP).sp.C) (K := (mpArgsOfBundle MP).sp.K)
          (decT := (mpArgsOfBundle MP).sp.decT) (encT := (mpArgsOfBundle MP).sp.encT)
          (onlineClampedBudget b) qStart
          (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
        (fun _ y => ∀ idx : ℕ, y.1 = some idx → idx ≤ kindQTot b qStart qs))
    (hStep : ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
      KSuppNF S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
        (compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17))
        (Γ := stCtx S ℓ Pt Γ')
        (fun ρ => m < kindQTot b qStart qs ∧
          KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) (m + 1)
            (ρ.get (.succ .zero)) ∧
          kindQh S ℓ qep w n (.inr (ρ.get .zero)))
        ((p6SmStep S ℓ MP).stepC (onlineClampedBudget b) qStart
          (Finset.sup (Finset.range qStart) qs) qep .v1 (.fst .v0) (.snd .v0))
        (fun _ y => ∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21)) :
    KSuppNF S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
      (compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17))
      (fun ρ => m < kindQTot b qStart qs ∧
        KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) (m + 1)
          (ρ.get .zero) ∧
        kindQh S ℓ qep w n (ρ.get (.succ .zero)))
      (kindHandleHalted (mkKindSubprogramsHaltedClamped (p6SmStep S ℓ MP) (onlineClampedBudget b))
        (onlineClampedBudget b) qStart (Finset.sup (Finset.range qStart) qs) qep)
      (fun _ y => KindHandleAnsShpW ℓ (kindQTot b qStart qs) y.1) :=
  kindHandleAnsShpNF_gen (p6SmStep S ℓ MP) (sessionIOBound ℓ qep n) b (onlineClampedBudget b)
    (onlineClampedBudget b) qStart (Finset.sup (Finset.range qStart) qs) qep
    (kindQTot b qStart qs) m (kindQh S ℓ qep w n) le_rfl hFin hStep

end P6

end S_HandleAnsNF

section S_StepDesClosers

private theorem hΔ_of_phaseFuel_arith (tPre tSuf tB iCost hCost iX hX tDI tDS : ℕ)
    (h : tPre + tB + tSuf + 1 ≤ tPre + (35 * hCost + hX) + tSuf + 1) :
    tDS + tB ≤ tDI + tDS + 35 * (iCost + hCost) + iX + hX := by
  linarith

section GenericQcs

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

include hWin in
omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] in
/-- `Fits w (sessionIOBound ℓ qep n)` from the composition `RAMWidthOK` premise. -/
theorem kindStep_fits_nIO
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    Fits w (sessionIOBound ℓ qep n) :=
  (compNat_sR_fits_w S ℓ qep w n hWin b qStart qs hW).1

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- Step `LayoutOK` at `FB := compNatFB nIO`, `HB := compNatHB nIO`, `dst := 3`,
`room := compReq E EC Rk.handle`, from the composition `RAMWidthOK` premise. -/
theorem kindStep_layoutOK
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rk.handle) :=
  (compNat_layoutOK_kind S ℓ (mpArgsOfBundle MP) qep w n hWin b qStart qs hW twoOps qcs).2.1

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- Compiled handle body-length equality `hlB` (generic in `qcs`, given active-fiber finiteness
`hA` of `qcs.A`). -/
theorem kindStep_body_length
    (hA : ∀ g, e2eActiveTag g → ∀ x, { y | qcs.A g x y }.Finite)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    ∀ offs dst o, (compileComp w E EC Rk.handle offs dst o).length = compLen E EC Rk.handle := by
  intro qDR qInst Rk E EC
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have extraTbl_ok := extraTblOfTwoOps_ok twoOps
  have hExtOn := compFullEMF_extOKOn_cap ℓ Pt w 35 hWin.1 (by decide) RAMMacros.none
    (extraTblOfTwoOps twoOps) extraTbl_ok.1 extraTbl_ok.2
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt)
    (I := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcs.A hWin.1 rfl
  have hOps := haltedPureKindRedSat_opSize_le_cap S ℓ (mpArgsOfBundle MP) qep w
    (sessionIOBound ℓ qep n) hWin b qStart qs hW
  have hU := haltedPureKindRedSat_queriesIn_active S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
    qDR qInst
  have hXB := xb_step_kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs hA
  exact (concreteCompileComp_okAtL_on E
    (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc e2eActiveTag
    hExtOn hSampOK qcs.qc_ok (le_refl 35) hwB hXB hOps.2.1 hU.handle).1

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- Preferred pointwise `hΔ` closer directly from `KindStepFuel` (`H7` in `KindP6Obligations`),
avoiding any separate `exactX ≤ rc.step.xMax` premise: since
`kindFS t ≤ phaseFuel 35 rc.step Rk.handle` (`stepFuel_le'`), cancelling `rc.step.tPre` and
`rc.step.tSuf + 1` gives `35 * compCostAtL + exactX ≤ 35 * Rk.handle.cost + rc.step.xMax`, hence
`compNatTDS w nIO + (35 * compCostAtL + exactX) ≤ kindΔ`. -/
theorem kindStep_hΔ_at_of_stepFuel
    (hFuel : KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (m : ℕ) (t : (BhG S ℓ).Domain) (snap : _) (s : _)
    (ht : (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n)
    (hm : m < kindQTot b qStart qs)
    (hinv : kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs (m + 1) snap s)
    (hR : kindReach S ℓ MP qep w n hWin b qStart qs (m + 1) s) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    compNatTDS w nIO + (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
      exactX qcs.A E EC Rk.handle (.cons s (.cons (Cd.qenc t) .nil))) ≤
      kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  intro nIO qDR qInst Rk Cd E EC
  let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
  have hF1 := hFuel m t snap s ht hm hinv hR
  have hF2 : kindFS S ℓ MP qep w n hWin b qStart qs twoOps qcs t ≤
      phaseFuel 35 rc.step Rk.handle :=
    stepFuel_le' w (phaseFuel 35 rc.step Rk.handle)
      [kindF0 S ℓ MP qep w n hWin b qStart qs, kindF1 ℓ qep n b] (kindWire S ℓ Pt).game t
  have hF3 : rc.step.tPre +
      (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
        exactX qcs.A E EC Rk.handle (.cons s (.cons (Cd.qenc t) .nil))) +
      rc.step.tSuf + 1 ≤
      rc.step.tPre + (35 * Rk.handle.cost + rc.step.xMax) + rc.step.tSuf + 1 :=
    hF1.trans hF2
  unfold kindΔ
  exact hΔ_of_phaseFuel_arith rc.step.tPre rc.step.tSuf _
    Rk.init.cost Rk.handle.cost rc.init.xMax rc.step.xMax (compNatTDI w) (compNatTDS w nIO) hF3

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **H6 (`KindStepDesSerOKG`)** generic in `qcs`, from active-fiber finiteness `hA`, composition
`RAMWidthOK`, `KindAnsOK` (`H5`), and `KindStepFuel` (`H7`). -/
theorem kindStep_desSerOKG_of_ans_and_stepFuel
    (hA : ∀ g, e2eActiveTag g → ∀ x, { y | qcs.A g x y }.Finite)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hAns : KindAnsOK S ℓ MP qep w n hWin b qStart qs qcs)
    (hFuel : KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs) :
    KindStepDesSerOKG S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  unfold KindStepDesSerOKG
  dsimp only
  intro m t snap s ht hm hinv hR
  have hlB := kindStep_body_length S ℓ MP qep w n hWin b qStart qs twoOps qcs hA hW
  have hNatW := kindNatWidthOK_step S ℓ MP qep w n hWin b qStart qs twoOps qcs hW
  have hLay := kindStep_layoutOK S ℓ MP qep w n hWin b qStart qs twoOps qcs hW
  have hFitsIO := kindStep_fits_nIO S ℓ qep w n hWin b qStart qs hW
  have hΔ_pt := kindStep_hΔ_at_of_stepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs hFuel
    m t snap s ht hm hinv hR
  exact compHandle_dsStep_canon S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (hwFour hWin) qcs.A
    (compNatFB (sessionIOBound ℓ qep n)) (compNatHB (sessionIOBound ℓ qep n)) 3
    (compReq (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle)
    (kindΔ S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (kindQTot b qStart qs)
    (kindXS (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart (∑ i ∈ Finset.range qStart, qs i)
      (Finset.sup (Finset.range qStart) qs)).kindRed.handle.cost (sessionIOBound ℓ qep n))
    (compLen (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
      (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle)
    (35 * compCostAtL
        (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
          (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) +
      exactX qcs.A (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
        (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
        (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
          (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).handle
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))
    (compNatTDS w (sessionIOBound ℓ qep n)) (compNatTSS ℓ)
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs))
    _ (hlB _ _ _) hm (hAns m s t hm hR ht) le_rfl hNatW hLay hΔ_pt hinv
    (compNat_inOK (hwPos hWin) hFitsIO ht) (bhQueryTD_mono ht)

end GenericQcs

section Spec17

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- **H6 (`KindStepDesSerOKG`) at `compKindQueryCodecSpec17`**, with zero `hA` or `xMax` premises:
reduces `KindStepDesSerOKG` directly to `KindAnsOK` (`H5`) and `KindStepFuel` (`H7`). -/
theorem kindStep_desSerOKG17
    (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hAns : KindAnsOK S ℓ MP qep w n hWin b qStart qs
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW))
    (hFuel : KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    KindStepDesSerOKG S ℓ MP qep w n hWin b qStart qs twoOps
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  kindStep_desSerOKG_of_ans_and_stepFuel S ℓ MP qep w n hWin b qStart qs twoOps
    (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)
    (active_finite_of_le_compKindAnsPred S ℓ MP w hWin hLaw (2 ^ 17) _ (fun _ _ _ h => h))
    hW hAns hFuel

end Spec17

end S_StepDesClosers

section S_StepWireNF

open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (sessHTy)

/-! ### §1. Send arms (`trArmC` / `chArmC`): wire length `≤ 2 * ℓ + 130000` -/

section Send

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w cap : ℕ}

private theorem kT {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    KSuppNF S ℓ MP w hw A P c (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem kET_wireNF {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (KO ℓ MP) Γ t) :
    KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

/-- **Send tail (`finishHaltedSendBodyC`)**: the output wire slot is either `none` or the stage
wire `v.2.1` (`≤ 2 * ℓ + 130000` bytes). -/
theorem finishHaltedSendBody_wire {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (q : ℕ) {Δctx : List (Ty (atomicSig ℓ Pt))} {Pre : Env (sendJoinedTy ℓ Pt :: Δctx) → Prop}
    (hPre : ∀ ρ, Pre ρ → ∀ v, (envHd ρ).1 = some v → v.2.1.length ≤ 2 * ℓ + 130000) :
    KSuppNF S ℓ MP w hw A Pre
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q (Δctx := Δctx))
      (fun _ y => ∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 130000) := by
  unfold finishHaltedSendBodyC
  refine KSuppNF.caseOpt (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Δctx)) o => o = (envHd ρ).1)
    (KESuppNF.of_qFree rfl fun ρ _ => by cases ρ; rfl) ?_ ?_
  · exact KSuppNF.ret (KESuppNF.pair (Rb := fun _ _ => True)
      (KESuppNF.of_qFree rfl
        (R := fun _ (v : (atomicSmRT ℓ Pt).denote) => ∀ c, v.1 = some c → c.length ≤ 2 * ℓ + 130000)
        fun _ _ _ hc => by cases hc)
      (kET_wireNF _) fun _ _ _ _ hx _ => hx)
  · refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
    refine KSuppNF.ite (Rb := fun _ _ => True) (kET_wireNF _) ?_ ?_
    · exact KSuppNF.ret (KESuppNF.pair (Rb := fun _ _ => True)
        (KESuppNF.of_qFree rfl
          (R := fun _ (v : (atomicSmRT ℓ Pt).denote) =>
            ∀ c, v.1 = some c → c.length ≤ 2 * ℓ + 130000)
          fun _ _ _ hc => by cases hc)
        (kET_wireNF _) fun _ _ _ _ hx _ => hx)
    · refine KSuppNF.ret (KESuppNF.pair (Rb := fun _ _ => True)
        (KESuppNF.of_qFree rfl
          (R := fun _ (v : (atomicSmRT ℓ Pt).denote) =>
            ∀ c, v.1 = some c → c.length ≤ 2 * ℓ + 130000)
          fun ρ hp c hc => ?_)
        (kET_wireNF _) fun _ _ _ _ hx _ => hx)
      rcases ρ with _ | ⟨_, _ | ⟨v, _ | ⟨x, ρ⟩⟩⟩
      cases hc
      exact hPre (.cons x ρ) hp.1.1.1 v hp.1.1.2.symm

/-- **`transmit` arm wire bound**: every returned wire has `≤ 2 * ℓ + 130000` bytes. -/
theorem trArmC_wire [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) (q qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ (.prod .bool (.prod PlainT (.opt BV512)))) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      ((stOps ℓ MP).trArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ y => ∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 130000) := by
  show KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
    (haltedDrTrArmC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE) _
  unfold haltedDrTrArmC
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.bind (Ra := fun _ o => ∀ v, o = some v → v.2.1.length ≤ 2 * ℓ + 130000)
    (KSuppNF.appLiftC (Ra := fun _ _ => True) (kT _)
      (drTrSendStage_wire (fun P e => drSend_wire hWin (cap := cap) (P := P) e) q (2 + 1) qep)
      (fun _ _ _ _ _ h => h)) ?_
  refine KSuppNF.bind
    (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
      ∀ v, j.1 = some v → v.2.1.length ≤ 2 * ℓ + 130000)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)) ?_
  · rcases ρ with _ | ⟨o, _ | ⟨x, ρ⟩⟩
    exact hp.2
  · exact finishHaltedSendBody_wire q fun ρ hp => by
      rcases ρ with _ | ⟨j, ρ⟩
      exact hp.2

/-- **`chall` arm wire bound**: every returned wire has `≤ 2 * ℓ + 130000` bytes. -/
theorem chArmC_wire [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) (q qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      ((stOps ℓ MP).chArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ y => ∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 130000) := by
  show KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
    (haltedDrChArmC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE) _
  unfold haltedDrChArmC
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.bind (Ra := fun _ o => ∀ v, o = some v → v.2.1.length ≤ 2 * ℓ + 130000)
    (KSuppNF.appLiftC (Ra := fun _ _ => True) (kT _)
      (drChSendStage_wire (fun P e => drSend_wire hWin (cap := cap) (P := P) e) q (2 + 1) qep)
      (fun _ _ _ _ _ h => h)) ?_
  refine KSuppNF.bind
    (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
      ∀ v, j.1 = some v → v.2.1.length ≤ 2 * ℓ + 130000)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ hp => ?_)) ?_
  · rcases ρ with _ | ⟨o, _ | ⟨x, ρ⟩⟩
    exact hp.2
  · exact finishHaltedSendBody_wire q fun ρ hp => by
      rcases ρ with _ | ⟨j, ρ⟩
      exact hp.2

end Send

/-! ### §2. Receive-tail arms (`dl` / `ij` / `cr`): `y.1.1 = none` (unconditional) -/

section RecvTail

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

private theorem crCore_wire_none (q : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun _ : Env (liftCtx (Pt := Pt) [.bool, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        True)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (crCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => y.1.1 = none) := by
  simp only [crCoreUnlifted, drCrArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
    (KESuppNF.of_qFree rfl fun _ _ => rfl)
    (KESuppNF.of_qFree rfl fun _ _ => rfl)

private theorem runLiftedCrCore_wire_none (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (crArgE : Expr (KO ℓ MP) Γ .bool) :
    KSuppNF S ℓ MP w hw A P
      (runLiftedCrCore (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE crArgE)
      (fun _ y => y.1.1 = none) := by
  unfold runLiftedCrCore
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.renComp wk6Ren (crCore_wire_none q) fun ρ' _ => ?_
  rcases ρ' with _ | ⟨b, _ | ⟨r3, _ | ⟨r2, _ | ⟨r1, _ | ⟨a2, _ | ⟨a1, _⟩⟩⟩⟩⟩⟩
  exact ⟨_, trivial, get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩

/-- **`corr` arm**: `y.1.1 = none`. -/
theorem drCrArm_wire_none (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ .bool) :
    KSuppNF S ℓ MP w hw A P
      (haltedDrCrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ y => y.1.1 = none) := by
  unfold haltedDrCrArmC
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (runLiftedCrCore_wire_none q (.fst .v0) (.snd (.snd .v0))) ?_
  refine KESuppNF.of_qFree rfl fun ρ h => ?_
  rcases ρ with _ | ⟨_, _⟩
  exact h.2

private theorem ijCore_wire_none (q qep : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun _ : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ,
          e2eTTop ℓ]) => True)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (ijCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q qep))
      (fun _ y => y.1.1 = none) := by
  simp only [ijCoreUnlifted, drIjArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
    (KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (fun _ _ _ _ => trivial)
    (KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
    (KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
  exact KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
    (KESuppNF.of_qFree rfl fun _ _ => rfl)
    (KESuppNF.of_qFree rfl fun _ _ => rfl)

private theorem runLiftedIjCore_wire_none (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt))
    (ijArgE : Expr (KO ℓ MP) Γ (.prod .bool (B 32))) :
    KSuppNF S ℓ MP w hw A P
      (runLiftedIjCore (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE ijArgE)
      (fun _ y => y.1.1 = none) := by
  unfold runLiftedIjCore
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.renComp wk6Ren (ijCore_wire_none q qep) fun ρ' _ => ?_
  rcases ρ' with _ | ⟨b, _ | ⟨r3, _ | ⟨r2, _ | ⟨r1, _ | ⟨a2, _ | ⟨a1, _⟩⟩⟩⟩⟩⟩
  exact ⟨_, trivial, get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩

/-- **`inject` arm**: `y.1.1 = none`. -/
theorem drIjArm_wire_none (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ (.prod .bool (B 32))) :
    KSuppNF S ℓ MP w hw A P
      (haltedDrIjArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ y => y.1.1 = none) := by
  unfold haltedDrIjArmC
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (runLiftedIjCore_wire_none q qep (.fst .v0) (.snd (.snd .v0))) ?_
  refine KESuppNF.of_qFree rfl fun ρ h => ?_
  rcases ρ with _ | ⟨_, _⟩
  exact h.2

private theorem dlCore_wire_none (q : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun _ : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        True)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (dlCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => y.1.1 = none) := by
  simp only [dlCoreUnlifted, drDlArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
    (KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (fun _ _ _ _ => trivial)
    (KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  exact KSuppNF.caseOpt (Re := fun _ _ => True) (fun _ _ _ _ => trivial)
    (KESuppNF.of_qFree rfl fun _ _ => rfl)
    (KESuppNF.of_qFree rfl fun _ _ => rfl)

private theorem runLiftedDlCore_wire_none (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt))
    (dlArgE : Expr (KO ℓ MP) Γ (.prod .bool (B 32))) :
    KSuppNF S ℓ MP w hw A P
      (runLiftedDlCore (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE dlArgE)
      (fun _ y => y.1.1 = none) := by
  unfold runLiftedDlCore
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.renComp wk5Ren (dlCore_wire_none q) fun ρ' _ => ?_
  rcases ρ' with _ | ⟨d, _ | ⟨r2, _ | ⟨r1, _ | ⟨a2, _ | ⟨a1, _⟩⟩⟩⟩⟩
  exact ⟨_, trivial, get_wk5Ren d r2 r1 a2 a1 _, fun _ hy => hy⟩

/-- **`deliver` arm**: `y.1.1 = none`. -/
theorem drDlArm_wire_none (q : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ (.prod .bool (B 32))) :
    KSuppNF S ℓ MP w hw A P
      (haltedDrDlArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ y => y.1.1 = none) := by
  unfold haltedDrDlArmC
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (runLiftedDlCore_wire_none q (.fst .v1) (.snd (.snd .v1))) ?_
  refine KSuppNF.ret (KESuppNF.pair
    (Ra := fun _ (a : (atomicSmRT ℓ Pt).denote) => a.1 = none) (Rb := fun _ _ => True)
    (KESuppNF.of_qFree rfl fun ρ h => ?_) (fun _ _ _ _ => trivial) fun _ _ _ _ h1 _ => h1)
  rcases ρ with _ | ⟨_, _⟩
  exact h.2

/-- **Combined receive tail**: `y.1.1 = none`. -/
theorem recvTailC_wire_none (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (tailE : Expr (KO ℓ MP) Γ (smRecvTailTy ℓ Pt)) :
    KSuppNF S ℓ MP w hw A P
      ((stOps ℓ MP).recvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ y => y.1.1 = none) := by
  show KSuppNF S ℓ MP w hw A P
    (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE) _
  unfold haltedDrRecvTailC
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.caseSum_pure (.snd .v0) (by simp [ExprOps, Expr.v0])
    (drDlArm_wire_none q _ _ _)
    (KSuppNF.caseSum_pure .v0 (by simp [ExprOps, Expr.v0])
      (drIjArm_wire_none q qep _ _ _)
      (drCrArm_wire_none q _ _ _))

end RecvTail

/-! ### §3. Full step wire bound (`kindStep_wireNF`) and Regime A/B witnesses -/

section P6

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **Generic step wire bound**: for any precondition `P` and answer cap `cap`, every support point
`y` of `(p6SmStep S ℓ MP).stepC …` satisfies `∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21`. -/
theorem kindStep_wireNF_gen (cap : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (P : Env (stCtx S ℓ Pt Γ') → Prop) :
    let qInst := Finset.sup (Finset.range qStart) qs
    let MPa := mpArgsOfBundle MP
    KSuppNF S ℓ MPa w (hwPos hWin) (compKindAnsPred S ℓ Pt MPa w (hwPos hWin) cap)
      (Γ := stCtx S ℓ Pt Γ') P
      ((p6SmStep S ℓ MP).stepC (onlineClampedBudget b) qStart qInst qep .v1 (.fst .v0) (.snd .v0))
      (fun _ y => ∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21) := by
  intro qInst MPa
  rw [p6SmStep_stepC_eq]
  have h130 : 2 * ℓ + 130000 ≤ 2 * ℓ + 2 ^ 21 :=
    Nat.add_le_add_left (by decide : 130000 ≤ 2 ^ 21) (2 * ℓ)
  refine stepGenC_KSuppNF_of_arms (MP := MPa) (hw := hwPos hWin)
    (A := compKindAnsPred S ℓ Pt MPa w (hwPos hWin) cap)
    (onlineClampedBudget b) qStart qInst qep P
    (fun _ y => ∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21)
    (fun _ _ => True)
    (fun _ y => ∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21)
    ?_ (trackE_KESuppNF_true (onlineClampedBudget b) qStart _) ?_ ?_ ?_ ?_
  · intro ans po top ρ _ _ hpo hinl c hc
    rw [hinl] at hpo
    have h1 := appLiftPrep_inl_ans (stOps ℓ MPa) _ _ _ _ _ ans hpo.symm
    change ans.1.1 = some c at hc
    rw [h1] at hc
    cases hc
  · exact (trArmC_wire hWin qInst (min qep (qInst + 4)) (.fst .v2) .v1 .v0).conseq
      (fun _ h => h) fun _ _ _ hy c hc => Nat.le_trans (hy c hc) h130
  · exact (chArmC_wire hWin qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0).conseq
      (fun _ h => h) fun _ _ _ hy c hc => Nat.le_trans (hy c hc) h130
  · exact (recvTailC_wire_none qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0).conseq
      (fun _ h => h) fun _ _ _ hy _ hc => by rw [hy] at hc; cases hc
  · intro y ρ4 _ hQA c hc
    rw [finRetE_eval_fst] at hc
    exact hQA c hc

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **M1 (`kindStep_wireNF`)**: `KindStepShp`'s pre and computation give the wire byte-length bound
`∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21` with zero extra premises. -/
theorem kindStep_wireNF :
    let nIO := sessionIOBound ℓ qep n
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := kindQTot b qStart qs
    let MPa := mpArgsOfBundle MP
    ∀ m (Γ' : List (Ty (atomicSig ℓ Pt))),
      KSuppNF S ℓ MPa w (hwPos hWin) (compKindAnsPred S ℓ Pt MPa w (hwPos hWin) (2 ^ 17))
        (Γ := stCtx S ℓ Pt Γ')
        (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
          kindQh S ℓ qep w n (.inr (ρ.get .zero)))
        ((p6SmStep S ℓ MP).stepC (onlineClampedBudget b) qStart qInst qep .v1 (.fst .v0) (.snd .v0))
        (fun _ y => ∀ c, y.1.1 = some c → c.length ≤ 2 * ℓ + 2 ^ 21) :=
  fun _ Γ' => kindStep_wireNF_gen S ℓ MP qep w hWin b qStart qs (2 ^ 17) (Γ' := Γ') _

end P6

/-! ### §4. Unconditional Regime A / Regime B witnesses at `Pt := X25519Pt` -/

/-- Canonical `ModelPrimBundle ℓ X25519Pt` packaged from `AutoCompHaltedKindP6Base.mp66 ℓ`. -/
@[expose] noncomputable def mpBundle66 (ℓ : ℕ) : ModelPrimBundle ℓ X25519Pt :=
  ⟨(mp66 ℓ).P, ⟨(mp66 ℓ).sp.C, (mp66 ℓ).sp.K, (mp66 ℓ).sp.Dh, (mp66 ℓ).sp.encPt,
    (mp66 ℓ).sp.encT, (mp66 ℓ).sp.decT, (mp66 ℓ).sp.lam⟩⟩

end S_StepWireNF

section S_HandlePostOK

section Wide

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **Shape half on the source handle**: M3 `kindHandleAnsShpNF` with M1 `kindStep_wireNF`
discharged, moved onto `(redsHalted …).kindRed.handle` at `qcs.A` via `hA17`. -/
theorem kindHandleAnsShp_redsHalted
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hA17 : qcs.A = compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17)) :
    ∀ m, KSuppNF S ℓ (mpArgsOfBundle MP) w (hwPos hWin) qcs.A
      (fun ρ => m < kindQTot b qStart qs ∧
        KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) (m + 1)
          (ρ.get .zero) ∧
        kindQh S ℓ qep w n (ρ.get (.succ .zero)))
      (redsHalted (Pt := Pt) S ℓ (mpArgsOfBundle MP).P (mpArgsOfBundle MP).sp.C
        (mpArgsOfBundle MP).sp.K qep (mpArgsOfBundle MP).sp.decT (mpArgsOfBundle MP).sp.encT
        b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).kindRed.handle
      (fun _ y => KindHandleAnsShpW ℓ (kindQTot b qStart qs) y.1) := by
  rw [hA17]
  intro m
  exact kindHandleAnsShpNF S ℓ MP qep w n hWin b qStart qs m
    (fun Γ' => kindFin_idxNF (cap := 2 ^ 17) hWin (sessionIOBound ℓ qep n) b (onlineClampedBudget b)
      qStart (kindQTot b qStart qs) m Γ')
    (kindStep_wireNF S ℓ MP qep w n hWin b qStart qs m)

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **M4 core**: `KindHandlePostOK` from the handle-level answer-shape walk `hAns` (stated over
`qcs.A`), given `RAMWidthOK`, `DrReceiveSemNF` and `hA17`, which close the semantic half. -/
theorem kindHandlePostOK_of_ansShp
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hRecv : DrReceiveSemNF S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
      (compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17)))
    (hA17 : qcs.A = compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17))
    (hAns : ∀ m, KSuppNF S ℓ (mpArgsOfBundle MP) w (hwPos hWin) qcs.A
      (fun ρ => m < kindQTot b qStart qs ∧
        KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) (m + 1)
          (ρ.get .zero) ∧
        kindQh S ℓ qep w n (ρ.get (.succ .zero)))
      (redsHalted (Pt := Pt) S ℓ (mpArgsOfBundle MP).P (mpArgsOfBundle MP).sp.C
        (mpArgsOfBundle MP).sp.K qep (mpArgsOfBundle MP).sp.decT (mpArgsOfBundle MP).sp.encT
        b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).kindRed.handle
      (fun _ y => KindHandleAnsShpW ℓ (kindQTot b qStart qs) y.1)) :
    KindHandlePostOK S ℓ MP qep w n hWin b qStart qs qcs := by
  have hq144 : kindQTot b qStart qs ≤ 2 ^ 144 :=
    (kindQTot_lt144 S ℓ qep w n b qStart qs hWin hW).le
  have hStep := kindStepSem S ℓ MP qep w n hWin b qStart qs hW hRecv
  have hStepAns := kindStepAnsSem S ℓ MP qep w n hWin b qStart qs hW hRecv
  -- semantic half (= body of `HaltedKindP6Close.p6_reachStepSem`)
  have hSem : HaltedKindP6Obligations.KindReachStepSem S ℓ MP qep w n hWin b qStart qs qcs := by
    dsimp only [HaltedKindP6Obligations.KindReachStepSem]
    rw [hA17]
    intro m
    exact kindHandleSemNF (cap := 2 ^ 17) (p6SmStep S ℓ MP) b (onlineClampedBudget b)
      (onlineClampedBudget b) qStart (Finset.sup (Finset.range qStart) qs) qep
      (kindQTot b qStart qs) m (kindQh S ℓ qep w n) le_rfl
      (finishStart_sem (cap := 2 ^ 17) (MP := mpArgsOfBundle MP) hWin hq144)
      (hStep m) (hStepAns m)
  intro m s t hm hs ht v hv
  have hR' : KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) (m + 1) s :=
    kindReach_base S ℓ MP qep w n hWin b qStart qs hs
  have hRsem := ((kindReach_iff S ℓ (sessionIOBound ℓ qep n) b qStart
    (kindQTot b qStart qs) (m + 1) s).1 hR').2
  have h1 := haltedPureKindRedSat_handle_gsupp_of_KSuppNF S ℓ (mpArgsOfBundle MP) qep w hWin b
    qStart _ _ (hAns m) (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
    ⟨hm, hR', t, ht, rfl⟩ v hv
  have h2 := haltedPureKindRedSat_handle_gsupp_of_KSuppNF S ℓ (mpArgsOfBundle MP) qep w hWin b
    qStart _ _ (hSem m) (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
    ⟨hm, hRsem, t, ht, rfl⟩ v hv
  refine kindHandleAnsPost_of_shpW h1 (fun a' ha => ?_)
  have h3 := h2.1
  rw [ha] at h3
  exact h3

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **M4: P6 `stepDS` field** at `compKindQueryCodecSpec17`, from `RAMWidthOK`, `DrReceiveSemNF`
and `KindStepFuel` (M1 `kindStep_wireNF` and M2 `kindFin_idxNF` are discharged). -/
theorem kindStepDS_closed (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hRecv : DrReceiveSemNF S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
      (compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17)))
    (hFuel : KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    KindStepDesSerOKG S ℓ MP qep w n hWin b qStart qs twoOps
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) :=
  kindStep_desSerOKG17 S ℓ MP qep w n hWin b qStart qs twoOps hLaw hPtW hW
    (kindAnsOK S ℓ MP qep w n hWin b qStart qs _ hW
      (kindHandlePostOK_of_ansShp S ℓ MP qep w n hWin b qStart qs _ hW hRecv rfl
        (kindHandleAnsShp_redsHalted S ℓ MP qep w n hWin b qStart qs _ rfl)))
    hFuel

end Wide

end S_HandlePostOK

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Post
