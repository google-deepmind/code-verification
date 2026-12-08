/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KindFitsInit`, `KindFitsStep`, `KindFitsFin`, `KindStepFuel` in exports)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations
-- proof-setup: allow-public-import (`compTwoOpsInst` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
-- proof-setup: allow-public-import (`compKindQueryCodecSpec17` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`modelRAMTime`, `modelRAMTimeByKind` in exported signatures)
public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
-- proof-setup: allow-public-import (`mpArgsOfBundle` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBDl
import Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBKi
import Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBPrepFin
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChArmClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepFilterKEOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepKEOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmAsm
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueA
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueFin
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmPost
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindQencFits
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtPre
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrNegInitQryWitness
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Fs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2PrepStart
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2KiFuel
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# V2 Unified Spec17 StepFuel & Init/Step/Fin Fits (`HaltedKindV2StepFuel`)

Untrusted, proofs only (`std3` axioms only, `0` option raises). Supersedes both
`AutoCompHaltedKindKiFuel` and `AutoCompHaltedKindStepFuel` (plus `bhDrvInitiateIkOkE_keok` /
`pow8_isSome` / `pow8_enc_len` from `P6Base`), exporting the exact 4 Spec17 obligations
consumed by `HaltedKindP6Closed`:
- `kindFitsInit_spec17`
- `kindFitsFin`
- `kindFitsStep_spec17_true`
- `kindStepFuel_spec17_true`
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2StepFuel

open scoped BigOperators
open OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMSnapshot RAMWidthOK RAMWordWindow
  ramTime)
open _root_.MainSecurity.RAMBound (ramQueryIOK ramTime0 ramTimeK)
open _root_.SignalPqxdh (QueryBudget SessionId Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open CryptoVerification.E2E (bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetSplit bhQueryKind
  bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs kindWire modelRAMTime modelRAMTimeByKind)
open _root_.ReductionDsl (AtomicBaseUnif Comp CostedReduction E2EKeyIndTag Env Expr Iface Ops Sig
  Ty UniformSamplerTag atomicE2EOps atomicPureOps atomicSig bits bits_mono e2eKeyIndTargetIface
  keyIndQT keyIndQdec keyIndQenc keyIndRT keyIndRdec sidOfV sidT)
open Computational.Proofs.WordRAM.Compile.DescBits (bits_two_pow)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps redsHalted)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvBitE drvTy emptyDrvStateAtomicE
  finishKindClampedE finishStartSpkHaltedClampedC initKindC kiQueryOkClampedE mirrorClampedE
  prepStartSpkClampedE sessHTy)
open Computational.Proofs.E2E.Dsl.KindRedHalted (eval_mkAtomicRevealSpkSkE
  eval_mkAtomicTestSessionE krIsDrKeyRespAtomicE keyIndQdec_keyIndQenc mkAtomicRevealSpkSkE
  mkAtomicTestSessionE)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBDl (redsHalted_kindRed_handle_cost_ge_dl_prep)
open Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBKi (redsHalted_kindRed_handle_cost_ge_ki)
open Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBPrepFin (finishStartSpkHaltedClampedCostAct
  redsHalted_kindRed_handle_cost_ge_prepFin)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eWireBij)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseFuel)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW numRegs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base (eighteen_ell_add_28_le_sessionIOBound
  haltedPureKindRedSat_handle_eq kindStepShp_of_parts)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryTD)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred
  compKindQueryCode e2eOpGuardCap e2eOpRawExt e2eOpSer e2eOpSer_bits keyIndRespLay
  keyIndRespLay_layEnc keyIndRespLay_valFitsW pqxdhOpDomSer shortAnsAt_kindWire_iff wordBaseTD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL
  compCostAtL_le_cost haltedPureKindRedCd_roQuery_compCostAtL_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compTwoOpsInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_queriesIn_active withCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChArmClose (chArmKCOK17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (kindF1 kindNatRC kindXS
  le_stepFuel_two phaseFuel_step_le_kindF0)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed (drReceiveSemNF_full)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.bind
  KCOK.caseSum_pure KCOK.conseq KCOK.ret KCOK.sample_bv256 KEOK.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepFilterKEOK (filterB)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepKEOK (prepB prepFuel
  prepOuterB_le_1000_prepCost)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmAsm (asmB
  haltedStepCertG_of_parts)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue (GlueHyps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueA (inlFuel topFuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueFin (finFuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmInst (dlArmBudget17
  negInitBudget17 recvTailBudget_xq17_close_le recvTailKCOK_xq17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep (stepQepC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack (trackFuel trackK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK (FinishStartCert
  haltedStepCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.mono
  KEOK.struct isStruct isStruct_fits isStruct_noOps kiQueryOk_kindOK_ro)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindFitsFin
  KindFitsInit KindFitsStep KindStepFuel KindStepSem KindStepShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi (exprFitsW_pureifyExpr
  exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps finishKindClampedE_fits
  finishKindClampedE_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindQencFits (kindStep_envFitsW_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore (bhDomain_ki_encode_le
  compKindAnsPred_keyInd_encode_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindFS kindInvN kindQTot
  kindReach kindReach_base kindReach_gsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtPre (recvTailCtPre_holds)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailKCOK (crArmBudget17
  ijArmBudget17 recvTailBudget)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmClose (sendArmHandleBudget)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK KindOK.bind
  KindOK.conseq KindOK.query KindOK.ret KindOK.sample compXB_and_exactX_le_dynX_rkSiteD
  haltedPureKindRedSat_phases_eq_lowerKindC lowerKindC lowerKindC_bind lowerKindC_query_pure
  lowerKindC_ret lowerKindC_sample_pure lowerKindE_pure pureifyExpr pureifyExpr_eval rkSiteD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KCOK.caseOpt KCOK.ite
  KEOK KEOK.pair KindReach compKindQueryCode17 compKindQueryCodecSpec17 xq17_keyInd_le xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrNegInitQryWitness (spqrQryOK_negInit_xq17_sharp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts (kindStepSem_of_ansReach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem (kindQTot_lt144
  kindStepAnsReachSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmClose (trArmKCOK_17_cap17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base (kindReach_bOn_iff
  mirror_kindOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Fs (finishStartCert_spec17_true)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2PrepStart (prepStartSpk_kindOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2KiFuel (kiQueryOk_kindOK_dec
  pow8_enc_len pow8_isSome)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  TwoUncoveredInlineOps eighteen_ell_add_26_le_sessionIOBound extraTblOfTwoOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatTDS compNatTSS
  two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  compKindSampCode e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos pureKindRedOf)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compFullEMF)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nserBase nserPrefixed)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer prefixedFlatSer regQ_ge13
  sEnc_eq_aEnc)

/-! ## §3. Handle Arm Composition & `initKind_kindOK` -/

section HandleArms

private abbrev stTy (S : Setup) (ℓ : ℕ) {Pt : Type} : Ty (atomicSig ℓ Pt) :=
  .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))

private abbrev finPairT (S : Setup) (ℓ : ℕ) {Pt : Type} : Ty (atomicSig ℓ Pt) :=
  .prod (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_id)
    (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_recv)

private abbrev kiCtx (S : Setup) (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  keyIndQT (ℓ := ℓ) (Pt := Pt) S ::
    .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S) :: stTy S ℓ ::
    [(e2eTargetGameCodec S ℓ Pt).Q]

private abbrev psCtx (S : Setup) (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  .prod (stTy S ℓ) (sidT (ℓ := ℓ) (Pt := Pt) S) :: sidT (ℓ := ℓ) (Pt := Pt) S ::
    .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S) :: stTy S ℓ ::
    [(e2eTargetGameCodec S ℓ Pt).Q]

private def kiArmC {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (b : QueryBudget)
    (qStart : ℕ) {X : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))} :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt)
      (keyIndQT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ)
      (.prod (e2eTargetGameCodec S ℓ Pt).R (stTy S ℓ)) :=
  .ite (kiQueryOkClampedE (onlineClampedBudget b) qStart (.fst .v2) .v0)
    (.bind (.query E2EKeyIndTag.keyInd .v0)
      (.ret (.pair (.inl (.inl .v0))
        (.pair (mirrorClampedE (onlineClampedBudget b) (.fst .v3) .v1 .v0) (.snd .v3)))))
    (.ret (.pair (.inl (.inl (.inl .unit))) .v2))

private def startArmC {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (b : QueryBudget)
    (qStart : ℕ) {X : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))} :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt)
      (sidT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ)
      (.prod (e2eTargetGameCodec S ℓ Pt).R (stTy S ℓ)) :=
  .bind (.bind (.ret (.pair .v2 .v0))
    (.caseOpt (prepStartSpkClampedE (onlineClampedBudget b) qStart (.fst (.fst .v0)) (.snd .v0))
      (.ret (.pair .none (.fst .v0)))
      (.bind (.query E2EKeyIndTag.keyInd (mkAtomicTestSessionE (.snd .v1)))
        (.ite (krIsDrKeyRespAtomicE .v0)
          (.bind (.query E2EKeyIndTag.keyInd (mkAtomicRevealSpkSkE .v1))
            (.bind (.sample (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit)
              (finishStartSpkHaltedClampedC (onlineClampedBudget b) qStart
                (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)))
          (.ret (.pair .none (.fst .v2)))))))
    (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))

private def drArmC {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep : ℕ)
    (b : QueryBudget) (qStart qInst : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt)
      (.prod .nat (atomicSmQT ℓ Pt) :: stTy S ℓ :: Γ)
      (.prod (e2eTargetGameCodec S ℓ Pt).R (stTy S ℓ)) :=
  .bind (haltedStepLocalSmGenC (haltedDrStepOps (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT
    MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) rfl (onlineClampedBudget b) qStart qInst qep .v1
    (.fst .v0) (.snd .v0))
    (.ret (.pair (.inr (.fst .v0)) (.snd .v0)))

private def kindHandleE {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep : ℕ)
    (b : QueryBudget) (qStart qInst : ℕ) :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt)
      [stTy S ℓ, (e2eTargetGameCodec S ℓ Pt).Q] (.prod (e2eTargetGameCodec S ℓ Pt).R (stTy S ℓ)) :=
  .caseSum .v1 (.caseSum .v0 (kiArmC S ℓ MP b qStart) (startArmC S ℓ MP b qStart))
    (drArmC S ℓ MP qep b qStart qInst)

private theorem kcok_vacuous {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t) (Q : Env Γ → t.denote → Prop) (B : ℕ) (hP : ∀ ρ, ¬ P ρ) :
    KCOK S ℓ w cap MP hWin qc Q_dom P c Q B :=
  ⟨⟨fun ρ hp _ => absurd hp (hP ρ), fun ρ hp _ _ _ => absurd hp (hP ρ),
    fun ρ hp _ => absurd hp (hP ρ)⟩, fun ρ hp _ => absurd hp (hP ρ)⟩

private theorem kcok_exists_pre {α : Type} {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : α → Env Γ → Prop}
    {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : ∀ a, KCOK S ℓ w cap MP hWin qc Q_dom (P a) c Q B) :
    KCOK S ℓ w cap MP hWin qc Q_dom (fun ρ => ∃ a, P a ρ) c Q B :=
  ⟨⟨fun ρ ⟨a, ha⟩ hρ => (h a).sok.fits ρ ha hρ, fun ρ ⟨a, ha⟩ hρ y hy => (h a).sok.post ρ ha hρ y hy,
    fun ρ ⟨a, ha⟩ hρ => (h a).sok.dyn ρ ha hρ⟩, fun ρ ⟨a, ha⟩ hρ => (h a).qfit ρ ha hρ⟩

private theorem kcok_queryStruct {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (g : (e2eKeyIndTargetIface S ℓ Pt).Tag)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((e2eKeyIndTargetIface S ℓ Pt).dom g)) (hs : isStruct e = true)
    {Q : Env Γ → ((e2eKeyIndTargetIface S ℓ Pt).cod g).denote → Prop} {Bq : ℕ}
    (hq : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      qc.XQ (.inl (.inr (.inr g))) (e.eval ρ) + 6 ≤ Bq ∧ Q_dom (.inl (.inr (.inr g))) (e.eval ρ))
    (hans : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → ∀ y,
      compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap (.inl (.inr (.inr g))) (e.eval ρ) y →
      ValFitsW w (aEnc ℓ Pt) ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inr (.inr g)))) y ∧
        Q ρ y) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.query g e) Q Bq := by
  have h0 := isStruct_noOps e hs
  have hpure : ExprOps IsPureE2EOp e := ExprOps.mono (fun _ hf => hf.elim) e h0
  unfold KCOK; rw [lowerKindC_query_pure S ℓ MP w (hwPos hWin) g e hpure]
  refine (KindOK.query (Be := 0) (Bq := Bq) _ Q_dom (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
    (.inl (.inr (.inr g))) (pureifyExpr e hpure) (fun ρ hp hρ => ?_)
    (fun ρ hp hρ y hy => ?_)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · refine ⟨(exprFitsW_pureifyExpr e hpure ρ).2 (isStruct_fits w _ e ρ hs),
      (exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure h0)).le, ?_⟩
    have h1 := hq ρ hp hρ; rw [← pureifyExpr_eval e hpure ρ] at h1; exact h1
  · have h1 := hans ρ hp hρ y; rw [← pureifyExpr_eval e hpure ρ] at h1; exact h1 hy

private theorem kindHandle_kcok_of_arms {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (qep : ℕ) (b : QueryBudget) (qStart qInst nIO qTot m : ℕ)
    (QIn : (e2eTargetGameCodec S ℓ Pt).Q.denote → Prop) (G : (stTy S ℓ (Pt := Pt)).denote → Prop)
    {Bk Bs Bd : ℕ}
    (hk : KCOK S ℓ w cap MP hWin qc Q_dom (Γ := kiCtx S ℓ Pt)
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧
        QIn (.inl (.inl (ρ.get .zero)))) (kiArmC S ℓ MP b qStart) (fun _ _ => True) Bk)
    (hs : KCOK S ℓ w cap MP hWin qc Q_dom
      (Γ := sidT (ℓ := ℓ) (Pt := Pt) S :: .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S)
        (sidT (ℓ := ℓ) (Pt := Pt) S) :: stTy S ℓ :: [(e2eTargetGameCodec S ℓ Pt).Q])
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧
        QIn (.inl (.inr (ρ.get .zero)))) (startArmC S ℓ MP b qStart) (fun _ _ => True) Bs)
    (hd : KCOK S ℓ w cap MP hWin qc Q_dom (Γ := haltedStepCtx S ℓ Pt [(e2eTargetGameCodec S ℓ Pt).Q])
      (fun ρ => (m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
        QIn (.inr (ρ.get .zero))) ∧ G (ρ.get (.succ .zero)))
      (drArmC S ℓ MP qep b qStart qInst) (fun _ _ => True) Bd) :
    KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ => m < qTot ∧
        (KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero) ∧ G (ρ.get .zero)) ∧
        QIn (ρ.get (.succ .zero)))
      (kindHandleE S ℓ MP qep b qStart qInst) (fun _ _ => True) (max (max Bk Bs) Bd) := by
  refine KCOK.conseq (KCOK.caseSum_pure (Bbody := max (max Bk Bs) Bd)
      (Be := 0) (by exact trivial)
      (KEOK.struct _ rfl (Q := fun ρ x => x = ρ.get (.succ .zero)) (fun _ _ => rfl)) ?_ ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (Nat.zero_add _).le
  · refine KCOK.conseq (KCOK.caseSum_pure (Bbody := max Bk Bs) (Be := 0) (by exact trivial)
      (KEOK.struct _ rfl (Q := fun ρ x => x = ρ.get .zero) (fun _ _ => rfl)) ?_ ?_)
      (fun _ h _ => h) (fun _ _ _ _ h => h) ((Nat.zero_add _).le.trans (le_max_left _ _))
    · refine KCOK.conseq hk (fun ρ h _ => ?_) (fun _ _ _ _ h => h) (le_max_left _ _)
      rcases ρ with _ | ⟨kq, _ | ⟨x, _ | ⟨st, _ | ⟨q, ρ⟩⟩⟩⟩
      obtain ⟨⟨⟨hm, ⟨hR, -⟩, hQ⟩, hx⟩, hkq⟩ := h
      have hx' : Sum.inl x = q := hx; have hkq' : Sum.inl kq = x := hkq; subst hx' hkq'
      exact ⟨hm, hR, hQ⟩
    · refine KCOK.conseq hs (fun ρ h _ => ?_) (fun _ _ _ _ h => h) (le_max_right _ _)
      rcases ρ with _ | ⟨sid, _ | ⟨x, _ | ⟨st, _ | ⟨q, ρ⟩⟩⟩⟩
      obtain ⟨⟨⟨hm, ⟨hR, -⟩, hQ⟩, hx⟩, hsid⟩ := h
      have hx' : Sum.inl x = q := hx; have hsid' : Sum.inr sid = x := hsid; subst hx' hsid'
      exact ⟨hm, hR, hQ⟩
  · refine KCOK.conseq hd (fun ρ h _ => ?_) (fun _ _ _ _ h => h) (le_max_right _ _)
    rcases ρ with _ | ⟨y, _ | ⟨st, _ | ⟨q, ρ⟩⟩⟩
    obtain ⟨⟨hm, ⟨hR, hG⟩, hQ⟩, hy⟩ := h
    have hy' : Sum.inr y = q := hy; subst hy'; exact ⟨⟨hm, hR, hQ⟩, hG⟩

private theorem ansVF_of_ramWordWindow (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :
    ∀ x y, compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)
      (.inl (.inr (.inr E2EKeyIndTag.keyInd))) x y →
      ValFitsW w (aEnc ℓ Pt) ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod
        (.inl (.inr (.inr E2EKeyIndTag.keyInd)))) y := by
  intro x y hA
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  dsimp only [compKindAnsPred] at hA
  have h := (shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 hA
  have hlen : (layEnc (aEnc ℓ Pt) (keyIndRespLay ℓ Pt) y).length < 2 ^ w := by
    rw [keyIndRespLay_layEnc ℓ Pt y]
    exact lt_of_le_of_lt h (lt_of_lt_of_le (by decide : 2 ^ 17 < 2 ^ 64) h2pow)
  exact keyIndRespLay_valFitsW ℓ w Pt y hlen

private theorem kiArm_kcok {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (b : QueryBudget) (qStart nIO qTot m : ℕ) (hS : SetupFits32 S)
    {X : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (Pk : Env (keyIndQT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ) → Prop) {Bki Bq : ℕ}
    (hFq : Fits w qTot) (hFs : Fits w (min (onlineClampedBudget b).q_total S.N_spk_tot))
    (hFo : Fits w (min (onlineClampedBudget b).q_total S.N_opk_tot))
    (hKI : KEOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧ Pk ρ)
      (kiQueryOkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart (.fst .v2) .v0)
      (fun _ _ => True) Bki)
    (hXQ : ∀ ρ, Pk ρ → qc.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd))) (ρ.get .zero) + 6 ≤ Bq ∧
      Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd))) (ρ.get .zero))
    (hPq : ∀ ρ, Pk ρ → (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) (ρ.get .zero))).length ≤ nIO) :
    KCOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧ Pk ρ)
      (kiArmC S ℓ MP b qStart) (fun _ _ => True) (Bki + (Bq + 0)) := by
  refine KCOK.ite hKI ?_ (KCOK.ret (KEOK.struct _ rfl (fun _ _ => trivial)))
  refine KCOK.bind (Qa := fun _ y => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ 2 ^ 17)
    (kcok_queryStruct _ _ rfl (fun ρ h _ => hXQ ρ h.1.2.2) (fun _ _ _ y hy =>
      ⟨ansVF_of_ramWordWindow S ℓ w Pt MP hWin _ y hy,
       compKindAnsPred_keyInd_encode_le MP (hwPos hWin) _ y hy⟩)) ?_
  refine KCOK.ret (KEOK.conseq (KEOK.pair (KEOK.struct _ rfl (B := 0) (Q := fun _ _ => True) (fun _ _ => trivial))
    (KEOK.pair (mirror_kindOK (nIO := nIO) (qStart := qStart) (qTot := qTot) (m := m)
        (Q_dom := Q_dom) (qc := qc) hS (onlineClampedBudget b) 0 hFq hFs hFo)
      (KEOK.struct _ rfl (B := 0) (Q := fun _ _ => True) (fun _ _ => trivial))))
    (fun ρ' h _ => by
      rcases ρ' with _ | ⟨kr, ρ⟩; obtain ⟨⟨⟨hm, hR, hPk⟩, -⟩, hkr⟩ := h
      exact ⟨hm, (kindReach_bOn_iff _ _).2 hR, hPq ρ hPk, hkr⟩)
    (fun _ _ _ _ _ => trivial) (by omega))

private theorem startArm_kcok {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (b : QueryBudget) (qStart nIO qTot m : ℕ)
    {X : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (Ps : Env (sidT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ) → Prop) {Bp Bq1 Bq2 Bf : ℕ}
    (hPS : KEOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
      (Γ := .prod (stTy S ℓ) (sidT (ℓ := ℓ) (Pt := Pt) S) :: sidT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ)
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero).1)
      (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
        (.fst (.fst (.var .zero))) (.snd (.var .zero)))
      (fun _ _ => True) Bp)
    (hFS : FinishStartCert S ℓ w (2 ^ 17) Pt MP hWin qc Q_dom b nIO qStart qTot Bf)
    (hXQ1 : ∀ ρ : Env (finPairT S ℓ (Pt := Pt) :: .prod (stTy S ℓ) (sidT (ℓ := ℓ) (Pt := Pt) S) ::
        sidT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ),
      qc.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
        ((mkAtomicTestSessionE (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (.snd (.var (.succ .zero)))).eval ρ) + 6 ≤ Bq1 ∧
      Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
        ((mkAtomicTestSessionE (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (.snd (.var (.succ .zero)))).eval ρ))
    (hXQ2 : ∀ ρ : Env (keyIndRT (ℓ := ℓ) (Pt := Pt) :: finPairT S ℓ (Pt := Pt) ::
        .prod (stTy S ℓ) (sidT (ℓ := ℓ) (Pt := Pt) S) :: sidT (ℓ := ℓ) (Pt := Pt) S :: X :: stTy S ℓ :: Γ),
      qc.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
        ((mkAtomicRevealSpkSkE (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (.var (.succ .zero))).eval ρ) + 6 ≤ Bq2 ∧
      Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
        ((mkAtomicRevealSpkSkE (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (.var (.succ .zero))).eval ρ)) :
    KCOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧ Ps ρ)
      (startArmC S ℓ MP b qStart) (fun _ _ => True) (0 + (Bp + (Bq1 + (Bq2 + (6 + Bf)))) + 0) := by
  refine KCOK.bind (Qa := fun _ _ => True) ?_ (KCOK.ret (KEOK.struct _ rfl (fun _ _ => trivial)))
  refine KCOK.bind (Qa := fun ρ x => x = (ρ.get (.succ (.succ .zero)), ρ.get .zero))
    (KCOK.ret (KEOK.struct _ rfl (fun _ _ => rfl))) ?_
  refine KCOK.caseOpt (Qe := fun _ _ => True)
    (KEOK.conseq hPS (fun ρ' h _ => by
      rcases ρ' with _ | ⟨p, ρ⟩; obtain ⟨⟨hm, hR, -⟩, hp⟩ := h
      have hp' : p = (ρ.get (.succ (.succ .zero)), ρ.get .zero) := hp; subst hp'; exact ⟨hm, hR⟩)
      (fun _ _ _ _ _ => trivial) le_rfl)
    (KCOK.ret (KEOK.struct _ rfl (fun _ _ => trivial))) ?_
  refine KCOK.bind (Qa := fun _ y => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ 2 ^ 17)
    (kcok_queryStruct _ _ rfl (fun ρ _ _ => hXQ1 ρ) (fun _ _ _ y hy =>
      ⟨ansVF_of_ramWordWindow S ℓ w Pt MP hWin _ y hy,
       compKindAnsPred_keyInd_encode_le MP (hwPos hWin) _ y hy⟩)) ?_
  refine KCOK.conseq (KCOK.ite (Q := fun _ _ => True) (Bb := 0) (Bbody := Bq2 + (6 + Bf))
      (KEOK.struct (Q := fun _ _ => True) _ rfl (fun _ _ => trivial)) ?_
      (KCOK.conseq (KCOK.ret (KEOK.struct (Q := fun _ _ => True) _ rfl (fun _ _ => trivial)))
        (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (Nat.zero_le _)))
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)
  refine KCOK.bind (Qa := fun _ y => (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) y)).length ≤ 2 ^ 17)
    (kcok_queryStruct _ _ rfl (fun ρ _ _ => hXQ2 ρ) (fun _ _ _ y hy =>
      ⟨ansVF_of_ramWordWindow S ℓ w Pt MP hWin _ y hy,
       compKindAnsPred_keyInd_encode_le MP (hwPos hWin) _ y hy⟩)) ?_
  refine KCOK.bind (KCOK.sample_bv256 hWin) ?_
  unfold FinishStartCert at hFS
  refine KCOK.ret (KEOK.conseq (hFS m _) (fun ρ h _ => by
    rcases ρ with _ | ⟨ac, _ | ⟨kr2, _ | ⟨kr1, _ | ⟨a, _ | ⟨p, ρ⟩⟩⟩⟩⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨hm, hR, -⟩, hp⟩, -⟩, hk1⟩, -⟩, hk2⟩, -⟩ := h
    have hp' : p = (ρ.get (.succ (.succ .zero)), ρ.get .zero) := hp; subst hp'
    exact ⟨hm, hR, hk2, hk1⟩) (fun _ _ _ _ _ => trivial) le_rfl)

private theorem satNil {S₀ : Sig} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t : Ty S₀} {s : Computational.Proofs.WordRAM.Compile.NatRange.Shp (.list t)} :
    Computational.Proofs.WordRAM.Compile.NatRange.Sat enc (.list t) s [] :=
  ⟨Nat.zero_le _, fun _ hx => absurd hx List.not_mem_nil⟩

private theorem initKind_kindOK {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ w nIO : ℕ)
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (b : QueryBudget) (qStart qTot : ℕ)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop) :
    KCOK S ℓ w (2 ^ 17) MP hWin qc Q_dom (Γ := [.unit]) (fun _ => True)
      (.bind initKindC (.ret (.pair .unit (.pair (.var .zero) .nil))))
      (fun _ y => KindReach S ℓ nIO b qStart qTot qTot y.2) 5000000 := by
  unfold KCOK
  rw [lowerKindC_bind, lowerKindC_ret, initKindC, lowerKindC_bind,
    lowerKindC_sample_pure S ℓ MP w _ _ .unit (by simp [ExprOps]), lowerKindC_ret,
    lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps, emptyDrvStateAtomicE]),
    lowerKindE_pure _ _ _ _ _ _ (by simp [ExprOps])]
  refine (KindOK.bind (Qa := fun _ d => KindReach S ℓ nIO b qStart qTot qTot (d, []))
    (KindOK.bind (Qa := fun _ _ => True) (Bc := 6) (Bk := 0)
      (KindOK.sample (Be := 0) (Bs := 6) _ _ _ _ _ ?_ ?_)
      (KindOK.ret _ _ _ ?_ ?_ ?_))
    (KindOK.ret (B := 0) _ _ _ ?_ ?_ ?_)).conseq (fun _ h => h) (fun _ _ _ h => h) (by norm_num)
  · intro ρ _ _
    exact ⟨(exprFitsW_pureifyExpr _ _ _).2 (by simp [exprFitsW]),
      (exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ _ (by simp [ExprOps]))).le, le_rfl⟩
  · intro _ _ _ _ _; exact ⟨trivial, trivial⟩
  · intro _ _ _; exact (exprFitsW_pureifyExpr _ _ _).2 (by simp [exprFitsW, emptyDrvStateAtomicE])
  · intro _ _ _
    erw [pureifyExpr_eval]; simp only [emptyDrvStateAtomicE, Expr.eval]
    exact ⟨le_rfl, ⟨⟨satNil, satNil, satNil, satNil⟩, satNil, ⟨satNil, satNil⟩, satNil, satNil,
      ⟨trivial, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil, satNil⟩,
      trivial, trivial⟩, fun _ h => absurd h List.not_mem_nil,
      ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩, fun _ h => absurd h List.not_mem_nil⟩
  · intro ρ _ _
    exact (exprWork_eq_zero_of_noOps _ _ ρ
      (exprOps_noOps_pureifyExpr _ _ (by simp [ExprOps, emptyDrvStateAtomicE]))).le
  · intro _ _ _; exact (exprFitsW_pureifyExpr _ _ _).2 (by simp [exprFitsW])
  · intro ρ h _; erw [pureifyExpr_eval]; cases ρ with | cons _ _ => exact h.2
  · intro ρ _ _
    exact (exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ _ (by simp [ExprOps]))).le

end HandleArms

/-! ## §4. Spec17 Query Charges, Widths, & Numeric Closers -/

section Spec17Bounds

private abbrev pow8B' (w N : ℕ) : ℕ := 49 * (9 * N + 15) + wordBaseTD w (2 ^ 17) + 2 * 2 ^ 17 + 81

private theorem pow8_XQ_le17' (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (N : ℕ) (x : List UInt8) (hx : x.length ≤ N) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ pow8B' w N := by
  let hw := hwPos hWin; let Bij := compKindBij S ℓ Pt MP w hw
  let o0 : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
    .inr (.inr (.inr (.inr .pow8)))
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w hw)
    (e2eKeyIndWireBijR S ℓ Pt w hw) w o0 rfl rfl x)
  have ht : (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] .pow8).time x ≤
      24 * ((pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] .pow8).bits x).length + 18 := by
    simp only [pqxdhOpDomSer, prefixedFlatSer, nserPrefixed, flatSer, nserBase,
      List.length_append, navCode, List.length_cons,
      Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navSteps]; simp; omega
  dsimp only [e2eOpSer, CompQuerySer.NSerS.ofNSerI, o0] at hb
  rw [hb] at ht
  have hbeq : (e2eWireBij ℓ Pt (keyIndSpec S) MP (e2eKeyIndTargetIfaceR S ℓ Pt w hw)
      (e2eKeyIndWireBijR S ℓ Pt w hw)).toQ (.inl (.inl ⟨o0, rfl⟩)) x =
      Bij.toQ (.inl (.inl ⟨o0, rfl⟩)) x := rfl
  rw [hbeq] at ht
  rw [xq17_op_eq S ℓ w (2 ^ 17) Pt MP hw (hwFour hWin) ⟨_, pow8_isSome (S := S) MP⟩ x]
  have h2 := pow8_enc_len (S := S) MP w hw x
  have hxq : (compKindQueryCode S ℓ Pt MP w hw (hwFour hWin) (2 ^ 17)).XQ (.inl (.inl ⟨o0, rfl⟩)) x ≤
      49 * (BitCodec.encode (Bij.toQ (.inl (.inl ⟨o0, rfl⟩)) x)).length +
        wordBaseTD w (2 ^ 17) + 2 * 2 ^ 17 + 75 := by
    simp +zeta only [compKindQueryCode, e2eOpGuardCap, e2eOpRawExt, e2eOpSer,
      CompQuerySer.NSerS.ofNSerI]
    change 0 + 2 * (5 + (pqxdhOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, false] .pow8).time x + 5) +
      ((BitCodec.encode (Bij.toQ (.inl (.inl ⟨o0, rfl⟩)) x)).length + 2 ^ 17) + 2 ^ 17 + 5 +
      wordBaseTD w (2 ^ 17) + 14 ≤ _
    omega
  dsimp only [o0, Bij] at hxq
  have h2' : (BitCodec.encode ((compKindBij S ℓ Pt MP w hw).toQ
      (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), pow8_isSome (S := S) MP⟩)) x)).length ≤
      9 * x.length + 15 := h2
  unfold pow8B'; omega

private theorem kiArm_le_kindXS {w q m nIO Bq h : ℕ} (hw : 18 ≤ w) (hm : m ≤ q)
    (hBq : Bq ≤ 102 * (nIO + 1)) (hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO) (hL : 151 * q ≤ h) :
    (q * (pow8B' w 14563 + 900000) + (pow8B' w (nIO / 9 + 1) + 840000) + 9600 * m) + (Bq + 0) ≤
      kindXS h nIO := by
  have hwb : wordBaseTD w (2 ^ 17) ≤ 87436 := by
    unfold wordBaseTD
    have hnot : ¬ w < 18 := by omega
    have hdiv : 2 ^ 17 / w ≤ 2 ^ 17 / 18 := Nat.div_le_div_left hw (by decide)
    have h18 : (2 : ℕ) ^ 17 / 18 = 7281 := by norm_num
    simp only [hnot, ↓reduceIte, Nat.add_zero]; omega
  have hX : pow8B' w 14563 + 900000 + 9600 ≤ 51000 * 151 := by unfold pow8B'; omega
  have hY : pow8B' w (nIO / 9 + 1) ≤ 441 * (nIO / 9 + 1) + 350573 := by unfold pow8B'; omega
  have h49 : 441 * (nIO / 9) ≤ 49 * nIO := by
    have := Nat.mul_le_mul_left 49 (Nat.mul_div_le nIO 9); rw [← Nat.mul_assoc] at this; exact this
  have hqS : q * (pow8B' w 14563 + 900000) + 9600 * q ≤ 51000 * (151 * q) := by
    have h1 := Nat.mul_le_mul_right q hX
    rw [Nat.add_mul, Nat.mul_assoc] at h1
    rw [Nat.mul_comm q _]; exact h1
  have hqL : 51000 * (151 * q) ≤ 51000 * h := Nat.mul_le_mul_left _ hL
  have hmq : 9600 * m ≤ 9600 * q := Nat.mul_le_mul_left _ hm
  have e28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
  rw [e28] at hnIO
  have hY2 : pow8B' w (nIO / 9 + 1) + 840000 + Bq ≤ 285 * (nIO + 1) := by linarith
  have hS1 : q * (pow8B' w 14563 + 900000) + 9600 * m ≤ 51000 * h := by
    calc q * (pow8B' w 14563 + 900000) + 9600 * m
        ≤ q * (pow8B' w 14563 + 900000) + 9600 * q := Nat.add_le_add_left hmq _
      _ ≤ 51000 * (151 * q) := hqS
      _ ≤ 51000 * h := hqL
  unfold kindXS
  generalize q * (pow8B' w 14563 + 900000) = A at hS1 ⊢
  generalize pow8B' w (nIO / 9 + 1) = Y at hY2 ⊢
  generalize 9600 * m = M at hS1 ⊢
  generalize 51000 * h = B at hS1 ⊢
  generalize 285 * (nIO + 1) = C at hY2 ⊢
  calc A + (Y + 840000) + M + (Bq + 0) = (A + M) + (Y + 840000 + Bq) := by ac_rfl
    _ ≤ B + C := Nat.add_le_add hS1 hY2

private theorem drArm_le_kindXS_arith {cPrep cDl h Bprep Btr Bch Brt nIO : ℕ}
    (hLB : cPrep + cDl ≤ h) (hPrep : Bprep ≤ 51000 * cPrep + (24 * nIO + 3004800))
    (hTr : Btr ≤ 51000 * cDl + 255 * nIO) (hCh : Bch ≤ 51000 * cDl + 255 * nIO)
    (hRt : Brt ≤ 51000 * cDl + 255 * nIO) (hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO) :
    asmB 0 Bprep 0 (2 * negInitBudget17 + trackK) 0 Btr Bch Brt ≤ kindXS h nIO := by
  have e28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
  have eK : trackK = 8388608 := by unfold trackK; decide
  rw [e28] at hnIO
  have hM : max Btr (max Bch Brt) ≤ 51000 * cDl + 255 * nIO := max_le hTr (max_le hCh hRt)
  have hL : 51000 * cPrep + 51000 * cDl ≤ 51000 * h := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 51000 hLB
  unfold asmB kindXS negInitBudget17; rw [eK]
  simp only [Nat.zero_add, Nat.add_zero, Nat.zero_le, max_eq_right]
  omega

private theorem drArm_le_kindXS_xq17 {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (qep w n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hw : 35 ≤ w) (hℓ : ℓ ≤ 999999) :
    asmB 0 (prepB b (sessionIOBound ℓ qep n)) 0 (2 * negInitBudget17 + trackK) 0
        (sendArmHandleBudget ℓ (Finset.sup (Finset.range qStart) qs)
          (stepQepC (Finset.sup (Finset.range qStart) qs) qep))
        (sendArmHandleBudget ℓ (Finset.sup (Finset.range qStart) qs)
          (stepQepC (Finset.sup (Finset.range qStart) qs) qep))
        (recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17 ℓ
          (Finset.sup (Finset.range qStart) qs)
          (stepQepC (Finset.sup (Finset.range qStart) qs) qep) (sessionIOBound ℓ qep n)) ≤
      kindXS (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
        b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs)).kindRed.handle.cost (sessionIOBound ℓ qep n) := by
  have hLB := redsHalted_kindRed_handle_cost_ge_dl_prep (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep
    MP.sP.decT MP.sP.encT b qStart (∑ i ∈ Finset.range qStart, qs i)
    (Finset.sup (Finset.range qStart) qs)
  have hPO := prepOuterB_le_1000_prepCost (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sP.C)
    (K := MP.sP.K) (Pt := Pt) (decT := MP.sP.decT) (encT := MP.sP.encT) b
    (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))
  refine drArm_le_kindXS_arith hLB ?_ (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    (recvTailBudget_xq17_close_le (ℓ := ℓ) (q := Finset.sup (Finset.range qStart) qs)
      (qep := stepQepC (Finset.sup (Finset.range qStart) qs) qep) (w := w)
      (Wc := sessionIOBound ℓ qep n) hw hℓ)
    (two_pow_28_le_sessionIOBound ℓ qep n)
  unfold prepB filterB
  exact Nat.add_le_add (hPO.trans (Nat.mul_le_mul_right _ (by norm_num)))
    (Nat.add_le_add_left (by norm_num) _)

private theorem encode_fin32_len {M : ℕ} (hM : M ≤ 2 ^ 32) (i : Fin M) :
    (BitCodec.encode i).length ≤ 68 := by
  change (BitCodec.encode i.val).length ≤ 68
  have hb : bits i.val ≤ 33 := by
    have := bits_mono (Nat.le_of_lt (lt_of_lt_of_le i.isLt hM)); rw [bits_two_pow] at this; exact this
  have hlen := Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length_le i.val
  omega

private theorem encode_small_nat_len {k : ℕ} (hk : k ≤ 2 ^ 4) : (BitCodec.encode k).length ≤ 12 := by
  have hb : bits k ≤ 5 := by have := bits_mono hk; rw [bits_two_pow] at this; exact this
  have hlen := Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length_le k
  omega

private theorem encode_sid_len {S : Setup} (hS : SetupFits32 S) (sid : SessionId S) :
    (BitCodec.encode sid).length ≤ 216 := by
  rcases hS with ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩
  rcases sid with ⟨u, i⟩ | ⟨u, i⟩ | ⟨k, j, o⟩ | ⟨k, j, l⟩
  · change (BitCodec.encode (0 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i).length ≤ 216
    have := encode_small_nat_len (k := 0) (by norm_num); have := encode_fin32_len hId u
    have := encode_fin32_len hSendOpk i; simp only [List.length_append]; omega
  · change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode u ++ BitCodec.encode i).length ≤ 216
    have := encode_small_nat_len (k := 1) (by norm_num); have := encode_fin32_len hId u
    have := encode_fin32_len hSendNoOpk i; simp only [List.length_append]; omega
  · change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++ BitCodec.encode o).length ≤ 216
    have := encode_small_nat_len (k := 2) (by norm_num); have := encode_fin32_len hId k
    have := encode_fin32_len hRecv j; have := encode_fin32_len hOpk o; simp only [List.length_append]; omega
  · change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++ BitCodec.encode l).length ≤ 216
    have := encode_small_nat_len (k := 3) (by norm_num); have := encode_fin32_len hId k
    have := encode_fin32_len hRecv j; have := encode_fin32_len hNoOpk l; simp only [List.length_append]; omega

private theorem xq17_testSession_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    (sid : (sidT (ℓ := ℓ) (Pt := Pt) S).denote) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ (.inl (.inr (.inr .keyInd)))
      (keyIndQenc (ℓ := ℓ) (Pt := Pt) (.testSession (sidOfV sid))) + 6 ≤ 1320030000 := by
  have hx := xq17_keyInd_le S ℓ w Pt MP hWin (keyIndQenc (ℓ := ℓ) (Pt := Pt) (.testSession (sidOfV sid)))
  dsimp only at hx
  have htoQ : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inr (.inr .keyInd)))
      (keyIndQenc (ℓ := ℓ) (Pt := Pt) (.testSession (sidOfV sid))))).length ≤ 230 := by
    change (true :: BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt)
      (keyIndQenc (ℓ := ℓ) (Pt := Pt) (.testSession (sidOfV sid))))).length ≤ 230
    rw [keyIndQdec_keyIndQenc]
    change (true :: (BitCodec.encode (8 : ℕ) ++ BitCodec.encode (sidOfV sid))).length ≤ 230
    have := encode_small_nat_len (k := 8) (by norm_num); have := encode_sid_len hS (sidOfV sid)
    simp only [List.length_cons, List.length_append]; omega
  omega

private theorem xq17_revealSpkSk_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    (uj : Fin S.N_id × Fin S.N_recv) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ (.inl (.inr (.inr .keyInd)))
      (keyIndQenc (ℓ := ℓ) (Pt := Pt) (.revealSpkSk uj.1 uj.2)) + 6 ≤ 1320030000 := by
  have hx := xq17_keyInd_le S ℓ w Pt MP hWin (keyIndQenc (ℓ := ℓ) (Pt := Pt) (.revealSpkSk uj.1 uj.2))
  dsimp only at hx
  have htoQ : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inr (.inr .keyInd)))
      (keyIndQenc (ℓ := ℓ) (Pt := Pt) (.revealSpkSk uj.1 uj.2)))).length ≤ 150 := by
    change (true :: BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt)
      (keyIndQenc (ℓ := ℓ) (Pt := Pt) (.revealSpkSk uj.1 uj.2)))).length ≤ 150
    rw [keyIndQdec_keyIndQenc]
    change (true :: (BitCodec.encode (13 : ℕ) ++ BitCodec.encode uj.1 ++ BitCodec.encode uj.2)).length ≤ 150
    have := encode_small_nat_len (k := 13) (by norm_num)
    have := encode_fin32_len hS.1 uj.1; have := encode_fin32_len hS.2.1 uj.2
    simp only [List.length_cons, List.length_append]; omega
  omega

private theorem xq17_keyInd_of_qdec_le_nIO (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (qep n : ℕ)
    (kq : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inr (.inr .keyInd)))).denote)
    (hN : (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) kq)).length ≤ sessionIOBound ℓ qep n) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ (.inl (.inr (.inr .keyInd)))
      kq + 6 ≤ 102 * (sessionIOBound ℓ qep n + 1) := by
  have h1 := xq17_keyInd_le S ℓ w Pt MP hWin kq
  have hlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inr (.inr .keyInd))) kq)).length =
      (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) kq)).length + 1 := rfl
  have h2 := eighteen_ell_add_28_le_sessionIOBound ℓ qep n
  have h28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  dsimp only at h1; rw [hlen] at h1; rw [h28] at h2; omega

private theorem fits_of_le_ramT {w T n X : ℕ} (hW : RAMWidthOK w T n) (hX : X ≤ T) : Fits w X := by
  unfold MainSecurity.RAMBound.RAMWidthOK at hW
  have hlt : (T + n + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_ne_zero (by omega) (by omega))).mp
      (Nat.lt_of_succ_le hW)
  have h1 : T + n + 1 ≤ (T + n + 1) * (w + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold Fits; omega

private theorem qTot_lin_le_T (S : Setup) (ℓ qep n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) :
    2 ^ 26 * 25001 * (kindQTot b qStart qs + 1) ≤
      2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) := by
  have hcost : 2 ^ 10 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) * 25001 ≤
      bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) qep ℓ := by
    have hmfj : CryptoGames.LibsignalSession.maxForwardJumps = 25000 := rfl
    refine Nat.le_min.mpr ⟨?_, ?_⟩
    · simp only [bhE2ECostBudget]; rw [hmfj]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
    · simp only [bhE2ECostBudgetSplit]; rw [hmfj]
      exact le_trans (Nat.mul_le_mul (by omega) (by omega)) (Nat.le_add_right _ _)
  have hM : 2 ^ 16 * bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) qep ℓ +
      1024 * ((b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) *
        (sessionIOBound ℓ qep n + 1)) ≤
      modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
    simp only [modelRAMTime, ramTime, ramTimeK, ramQueryIOK, ramTime0]; exact Nat.le_add_right _ _
  have hq : kindQTot b qStart qs = b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i := rfl
  rw [hq]
  have e : (2 : ℕ) ^ 26 * 25001 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) =
      2 ^ 16 * (2 ^ 10 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) * 25001) := by ring
  rw [e]
  have h16 := Nat.mul_le_mul_left (2 ^ 16) hcost
  refine le_trans h16 (le_trans (le_trans (Nat.le_add_right _ _) hM) ?_); omega

private theorem spec17_fitsMinQ1 {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ}
    {qs : ℕ → ℕ}
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n)) :
    Fits w (min b.q_on b.q_total + 1) := by
  refine fits_of_le_ramT hW (le_trans ?_ (qTot_lin_le_T S ℓ qep n b qStart qs))
  have h2 : b.q_total ≤ kindQTot b qStart qs := by
    show b.q_total ≤ b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i; omega
  have h3 : min b.q_on b.q_total + 1 ≤ kindQTot b qStart qs + 1 :=
    Nat.succ_le_succ (le_trans (min_le_right _ _) h2)
  calc min b.q_on b.q_total + 1 ≤ 1 * (kindQTot b qStart qs + 1) := by omega
    _ ≤ 2 ^ 26 * 25001 * (kindQTot b qStart qs + 1) := Nat.mul_le_mul_right _ (by norm_num)

private theorem spec17_fitsQTot {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ}
    {qs : ℕ → ℕ}
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n)) :
    Fits w (kindQTot b qStart qs) := by
  refine fits_of_le_ramT hW (le_trans ?_ (qTot_lin_le_T S ℓ qep n b qStart qs))
  calc kindQTot b qStart qs ≤ 1 * (kindQTot b qStart qs + 1) := by omega
    _ ≤ 2 ^ 26 * 25001 * (kindQTot b qStart qs + 1) := Nat.mul_le_mul_right _ (by norm_num)

private theorem spec17_fitsNIO {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ}
    {qs : ℕ → ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n)) :
    Fits w (4 * (w * (sessionIOBound ℓ qep n + 2 ^ 20))) := by
  refine fits_of_le_ramT hW ?_
  have hA := qTot_lin_le_T S ℓ qep n b qStart qs
  have hM : 1024 * ((b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) *
      (sessionIOBound ℓ qep n + 1)) ≤ modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
    simp only [modelRAMTime, ramTime, ramTimeK, ramQueryIOK, ramTime0]; omega
  have hN : sessionIOBound ℓ qep n + 1 ≤
      (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) * (sessionIOBound ℓ qep n + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hw := Nat.mul_le_mul_right (sessionIOBound ℓ qep n + 2 ^ 20) hWin.2
  have hB : 2 ^ 26 * 25001 * 1 ≤ 2 ^ 26 * 25001 * (kindQTot b qStart qs + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

private theorem stepFuelNumH {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ qep w n : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n)) :
    GlueHyps (Pt := Pt) ℓ qep w n b qStart qs ∧ kindQTot b qStart qs ≤ 2 ^ 144 ∧
      ∀ k ≤ kindQTot b qStart qs,
        Fits w ((Finset.range qStart).sup qs + stepQepC ((Finset.range qStart).sup qs) qep + k +
          2 ^ 34) := by
  have hcost : 2 ^ 10 * ((Finset.range qStart).sup qs + ℓ + 1) ≤
      bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        ((Finset.range qStart).sup qs) qep ℓ := by
    have h0 : 2 ^ 10 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) *
          ((Finset.range qStart).sup qs + ℓ + 1) ≤
        bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
          ((Finset.range qStart).sup qs) qep ℓ := by
      refine Nat.le_min.mpr ⟨?_, ?_⟩
      · simp only [bhE2ECostBudget]; exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
      · simp only [bhE2ECostBudgetSplit]; exact le_trans (Nat.mul_le_mul (by omega) (by omega)) (Nat.le_add_right _ _)
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) h0
  have hM : 67108864 * ((Finset.range qStart).sup qs + ℓ + 1) +
      1024 * ((kindQTot b qStart qs + 1) * (sessionIOBound ℓ qep n + 1)) ≤
      modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
    have hm : 2 ^ 16 * bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
          ((Finset.range qStart).sup qs) qep ℓ +
        1024 * ((kindQTot b qStart qs + 1) * (sessionIOBound ℓ qep n + 1)) ≤
        modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
      simp only [modelRAMTime, kindQTot, ramTime, ramTimeK, ramQueryIOK, ramTime0]; exact Nat.le_add_right _ _
    have e : 67108864 * ((Finset.range qStart).sup qs + ℓ + 1) =
        2 ^ 16 * (2 ^ 10 * ((Finset.range qStart).sup qs + ℓ + 1)) := by ring
    rw [e]; exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcost) _) hm
  have hXP : (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) + sessionIOBound ℓ qep n + 1) *
      (w + 1) < 2 ^ w := by
    unfold RAMWidthOK at hW
    exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) _) (Nat.pow_le_pow_right (by decide) hW)
  have hn28 : 276824064 ≤ sessionIOBound ℓ qep n := by
    have h := two_pow_28_le_sessionIOBound ℓ qep n; norm_num at h; exact h
  have hqS : qStart ≤ kindQTot b qStart qs := Nat.le_add_right_of_le (Nat.le_add_left qStart b.q_total)
  have hSt : stepQepC ((Finset.range qStart).sup qs) qep ≤ (Finset.range qStart).sup qs + 4 := Nat.min_le_right _ _
  have h144 := (kindQTot_lt144 S ℓ qep w n b qStart qs hWin hW).le
  have hArith : qStart + kindQTot b qStart qs + 8589934592 < 2 ^ w ∧
      16 * w * (sessionIOBound ℓ qep n + 4 * ℓ + 8388608) < 2 ^ w ∧
      ∀ k ≤ kindQTot b qStart qs, (Finset.range qStart).sup qs +
        stepQepC ((Finset.range qStart).sup qs) qep + k + 17179869184 < 2 ^ w := by
    set nIO := sessionIOBound ℓ qep n; set Q := kindQTot b qStart qs
    set qI := (Finset.range qStart).sup qs; set sq := stepQepC qI qep
    set M := modelRAMTime S ℓ qep b qStart qs nIO
    set K := modelRAMTimeByKind S ℓ qep b qStart qs nIO
    set X := 2 * (M + K) + nIO + 1
    have hXdef : X = 2 * (M + K) + nIO + 1 := rfl
    have hQn : Q * 268435456 ≤ (Q + 1) * (nIO + 1) := Nat.mul_le_mul (Nat.le_succ Q) (by linarith)
    have hn1 : nIO + 1 ≤ (Q + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos Q)
    generalize (Q + 1) * (nIO + 1) = R at hM hQn hn1
    have h16 : 16 * (nIO + 4 * ℓ + 8388608) ≤ X := by linarith
    have hw16 : 16 * w * (nIO + 4 * ℓ + 8388608) ≤ (w + 1) * (16 * (nIO + 4 * ℓ + 8388608)) := by
      rw [Nat.mul_comm 16 w, Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ w)
    have hY : 16 * w * (nIO + 4 * ℓ + 8388608) ≤ X * (w + 1) :=
      le_trans hw16 (by rw [Nat.mul_comm X]; exact Nat.mul_le_mul_left _ h16)
    have hXw : X ≤ X * (w + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
    generalize X * (w + 1) = Y at hXP hXw hY
    generalize 16 * w * (nIO + 4 * ℓ + 8388608) = Z at hY ⊢
    exact ⟨by linarith, by linarith, fun k hk => by linarith⟩
  obtain ⟨hA, hB, hC⟩ := hArith
  refine ⟨⟨fun p => by obtain ⟨k, hk, hp⟩ := hPtW; rw [hp p]; omega, hℓ,
      by unfold Fits; rw [show (2 : ℕ) ^ 33 = 8589934592 by norm_num]; exact hA,
      by unfold Fits; rw [show (2 : ℕ) ^ 23 = 8388608 by norm_num]; exact hB⟩,
    h144, fun k hk => by
      unfold Fits
      rw [show (2 : ℕ) ^ 34 = 17179869184 by norm_num]; exact hC k hk⟩

private def QInT (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w nIO : ℕ)
    (q : (e2eTargetGameCodec S ℓ Pt).Q.denote) : Prop :=
  ∃ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO ∧
    (e2eTargetGameCodecSat S ℓ Pt w).qenc t = q

private def QInRo (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w nIO : ℕ)
    (q : (e2eTargetGameCodec S ℓ Pt).Q.denote) : Prop :=
  ∃ sec, (BitCodec.encode ((.inl (.inl (.roQuery sec))) : (BhG S ℓ).Domain)).length ≤ nIO ∧
    (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec))) = q

private theorem qInT_ki {S : Setup} {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt] {kq'}
    (h : QInT S ℓ Pt w nIO (.inl (.inl kq'))) :
    (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) kq')).length ≤ nIO := by
  obtain ⟨t, ht, hq⟩ := h
  rcases t with (kq | _) | ⟨_, _⟩
  · have hkq : keyIndQenc (ℓ := ℓ) (Pt := Pt) kq = kq' := by simpa [e2eTargetGameCodecSat] using hq
    subst hkq; rw [keyIndQdec_keyIndQenc]; exact bhDomain_ki_encode_le kq ht
  · simp [e2eTargetGameCodecSat] at hq
  · simp [e2eTargetGameCodecSat] at hq

private theorem qInRo_ki {S : Setup} {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt] {kq'}
    (h : QInRo S ℓ Pt w nIO (.inl (.inl kq'))) :
    (∃ sec, keyIndQdec (ℓ := ℓ) (Pt := Pt) kq' = .roQuery sec) ∧
      (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) kq')).length ≤ nIO := by
  obtain ⟨sec, ht, hq⟩ := h
  have hkq : keyIndQenc (ℓ := ℓ) (Pt := Pt) (.roQuery sec) = kq' := by
    simpa [e2eTargetGameCodecSat] using hq
  subst hkq; rw [keyIndQdec_keyIndQenc]; exact ⟨⟨sec, rfl⟩, bhDomain_ki_encode_le _ ht⟩

private theorem spec17_handle_kcok_main {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt]
    [Inhabited Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ)
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hS : SetupFits32 S)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n))
    (hℓ : ℓ < 10 ^ 6) :
    let nIO := sessionIOBound ℓ qep n
    let MPa := mpArgsOfBundle MP
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := kindQTot b qStart qs
    let qc17 := compKindQueryCode17 S ℓ Pt MPa w (hwPos hWin) (hwFour hWin)
    let Bki := (onlineClampedBudget b).q_total * (pow8B' w 14563 + 900000) +
      (pow8B' w (nIO / 9 + 1) + 840000) +
      9600 * min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)
    let Bp := 27200 * (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MPa.P) (C := MPa.sp.C)
      (K := MPa.sp.K) (decT := MPa.sp.decT) (encT := MPa.sp.encT) (onlineClampedBudget b) qStart
      (Γ := psCtx S ℓ Pt) (.fst (.fst (.var .zero))) (.snd (.var .zero))).cost
    let Bf := 27200 * finishStartSpkHaltedClampedCostAct S (onlineClampedBudget b) qStart + 6000000000
    let Bd := asmB 0 (prepB b nIO) 0 (2 * negInitBudget17 + trackK) 0
      (sendArmHandleBudget ℓ qInst (stepQepC qInst qep))
      (sendArmHandleBudget ℓ qInst (stepQepC qInst qep))
      (recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17 ℓ qInst (stepQepC qInst qep) nIO)
    KCOK S ℓ w (2 ^ 17) MPa hWin qc17 (fun _ _ => True)
      (fun ρ => ∃ m, m < qTot ∧
        (KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero) ∧ KindGsInv S ℓ (ρ.get .zero)) ∧
        QInT S ℓ Pt w nIO (ρ.get (.succ .zero)))
      (kindHandleE S ℓ MPa qep b qStart qInst) (fun _ _ => True)
      (max (max (Bki + (102 * (nIO + 1) + 0))
        (0 + (Bp + (1320030000 + (1320030000 + (6 + Bf)))) + 0)) (Bd + 0)) := by
  intro nIO MPa qInst qTot qc17 Bki Bp Bf Bd
  have hℓ' : ℓ ≤ 999999 := by norm_num at hℓ; omega
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := by
    obtain ⟨k, hk, hk'⟩ := hPtW; intro p; rw [hk' p]; omega
  have hQ1 := spec17_fitsMinQ1 hW
  have hqF : Fits w (min b.q_on b.q_total) := fits_mono hQ1 (Nat.le_succ _)
  have hK : Fits w (onlineClampedBudget b).q_total := hqF
  have hKi : Fits w (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) :=
    fits_mono hK (le_trans (min_le_right _ _) (min_le_left _ _))
  have hFqT := spec17_fitsQTot hW
  have hFs : Fits w (min (onlineClampedBudget b).q_total S.N_spk_tot) := fits_mono hK (min_le_left _ _)
  have hFo : Fits w (min (onlineClampedBudget b).q_total S.N_opk_tot) := fits_mono hK (min_le_left _ _)
  obtain ⟨hH, hk, hFq⟩ := stepFuelNumH S ℓ qep w n b qStart qs hWin hℓ hPtW hW
  have hN4 := spec17_fitsNIO hWin hW
  have hFio : Fits w (w * (nIO + 2 ^ 20)) := fits_mono hN4 (Nat.le_mul_of_pos_left _ (by norm_num))
  have hFop : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (nIO + 31) / 32 + 5)) := by
    refine fits_mono hN4 ?_
    have h1 : 16 * ((2 ^ 14 + 31) / 32 + (nIO + 31) / 32 + 5) ≤ 4 * (nIO + 2 ^ 20) := by omega
    calc 16 * w * ((2 ^ 14 + 31) / 32 + (nIO + 31) / 32 + 5)
        = w * (16 * ((2 ^ 14 + 31) / 32 + (nIO + 31) / 32 + 5)) := by ring
      _ ≤ w * (4 * (nIO + 2 ^ 20)) := Nat.mul_le_mul_left _ h1
      _ = 4 * (w * (nIO + 2 ^ 20)) := by ring
  have hio := two_pow_28_le_sessionIOBound ℓ qep n
  have hSem : KindStepSem S ℓ MP qep w n hWin b qStart qs :=
    kindStepSem_of_ansReach S ℓ MP qep w n hWin b qStart qs
      (kindStepAnsReachSem S ℓ MP qep w n hWin b qStart qs hW
        (drReceiveSemNF_full (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MPa)))
  have hShp : KindStepShp S ℓ MP qep w n hWin b qStart qs :=
    kindStepShp_of_parts S ℓ MP qep w n hWin b qStart qs hk hSem
  have hFS := finishStartCert_spec17_true S ℓ w Pt MPa hWin b nIO qStart qTot hS hk hQ1 hFio hℓ hPt
  have hDR := haltedStepCertG_of_parts S ℓ MP qep w n hWin b qStart qs qc17 (fun _ _ => True)
    (KindGsInv S ℓ) hShp hSem
    (topFuel S ℓ MP qep w n hWin b qStart qs _ _ _)
    (prepFuel S ℓ MP qep w n hWin b qStart qs _ _ _ hS)
    (inlFuel S ℓ MP qep w n hWin b qStart qs _ _ _)
    (trackFuel S ℓ MP qep w n hWin b qStart qs _ _ _ negInitBudget17
      (spqrQryOK_negInit_xq17_sharp S ℓ w Pt MPa hWin))
    (finFuel S ℓ MP qep w n hWin b qStart qs _ _ _)
    (trArmKCOK_17_cap17 S ℓ Pt MPa w hWin hℓ hPt)
    (chArmKCOK17 S ℓ Pt MPa w hWin (2 ^ 17) hℓ' (by norm_num) hPt)
    (recvTailKCOK_xq17 S ℓ Pt MPa w hWin (2 ^ 17) hℓ' le_rfl hPt)
    hH (fun _ h => h) (recvTailCtPre_holds S ℓ MP qep w n b qStart qs (KindGsInv S ℓ))
    hk hFq hH.2.2.2
  refine kcok_exists_pre fun m => kindHandle_kcok_of_arms qep b qStart qInst nIO qTot m
    (QInT S ℓ Pt w nIO) (KindGsInv S ℓ) ?_ ?_ (KCOK.bind (hDR m _) (KCOK.ret (KEOK.struct _ rfl (fun _ _ => trivial))))
  · refine kiArm_kcok b qStart nIO qTot m hS (fun ρ => QInT S ℓ Pt w nIO (.inl (.inl (ρ.get .zero))))
      hFqT hFs hFo ?_
      (fun ρ h => ⟨xq17_keyInd_of_qdec_le_nIO S ℓ w Pt MPa hWin qep n _ (qInT_ki h), trivial⟩)
      (fun ρ h => qInT_ki h)
    exact kiQueryOk_kindOK_dec (onlineClampedBudget b) qStart (.fst .v2) .v0 rfl rfl
      14563 (pow8B' w 14563) nIO (nIO / 9 + 1) (pow8B' w (nIO / 9 + 1)) (by omega) (by omega)
      hℓ (by decide) hK hKi hS.1 hS.2.1 hS.2.2.1 hFop
      (fun x hx => ⟨pow8_XQ_le17' S ℓ w Pt MPa hWin _ x hx, trivial⟩)
      (fun x hx => ⟨pow8_XQ_le17' S ℓ w Pt MPa hWin _ x hx, trivial⟩)
      (fun ρ h => HaltedKindReachCore.KindReach.prin_pk_le h.2.1)
      (fun ρ h => qInT_ki h.2.2)
  · refine startArm_kcok b qStart nIO qTot m (fun ρ => QInT S ℓ Pt w nIO (.inl (.inr (ρ.get .zero))))
      (KEOK.conseq (prepStartSpk_kindOK hS hqF hFio hPtW le_rfl)
        (fun (.cons _ _) h _ => h) (fun _ _ _ _ h => h) le_rfl)
      hFS
      (fun ρ => ⟨by rw [eval_mkAtomicTestSessionE]; exact xq17_testSession_le MPa hWin hS _, trivial⟩)
      (fun ρ => ⟨by rw [eval_mkAtomicRevealSpkSkE]; exact xq17_revealSpkSk_le MPa hWin hS _, trivial⟩)

end Spec17Bounds

/-! ## §5. Four Spec17 Public Exports (`HaltedKindP6Closed` Seam) -/

/-- **H4a (`KindFitsInit`) at Spec17.** -/
theorem kindFitsInit_spec17 {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    KindFitsInit S ℓ MP qep w n hWin b qStart qs
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) := by
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
  dsimp only [KindFitsInit]
  obtain ⟨hI, -, -⟩ := haltedPureKindRedSat_phases_eq_lowerKindC S ℓ (mpArgsOfBundle MP) qep w
    hWin b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
  rw [sEnc_eq_aEnc ℓ Pt,
    show qcs.A = compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17) from rfl, hI]
  exact (initKind_kindOK S ℓ w (sessionIOBound ℓ qep n) (mpArgsOfBundle MP) hWin b qStart
    (kindQTot b qStart qs) qcs.qc (fun _ _ => True)).sok.fits (.cons () .nil) trivial ⟨trivial, trivial⟩

private structure CompFitsWBox {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (A : AnsPred I) {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ) : Prop where
  run : compFitsW w enc A c ρ

private theorem unbox7 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) (A : AnsPred I) {σ : Ty S₀}
    (c : Comp O I [σ, .bool] .bool) (P₁ : ℕ → Prop)
    (P₂ : ℕ → RAMSnapshot numRegs → σ.denote → Prop) (P₃ : ℕ → σ.denote → Prop)
    (h : ∀ ρ, CompFitsWBox w enc A c ρ) :
    ∀ m snap s bOut, P₁ m → P₂ m snap s → P₃ m s → compFitsW w enc A c (.cons s (.cons bOut .nil)) :=
  fun _ _ s bOut _ _ _ => (h (.cons s (.cons bOut .nil))).run

private theorem lowerKindC_finishKindClampedE_fitsBox {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    (hKi : Fits w (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)))
    (ρ : Env [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) :
    CompFitsWBox w (@sEnc (atomicSig ℓ Pt) _) A
      (lowerKindC S ℓ MP w hw (.ret (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P)
        (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (onlineClampedBudget b) qStart
        (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1))) ρ := by
  refine ⟨?_⟩
  have h0 := finishKindClampedE_noOps (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
    (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) S (onlineClampedBudget b) qStart
  have hpure : ExprOps IsPureE2EOp (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P)
      (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (onlineClampedBudget b) qStart
      (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1) :=
    ExprOps.mono (fun _ hf => hf.elim) _ h0
  rw [lowerKindC_ret, lowerKindE_pure _ _ _ _ _ _ hpure]
  exact (exprFitsW_pureifyExpr _ hpure _).2 (finishKindClampedE_fits S (onlineClampedBudget b) qStart w _ hKi ρ)

private theorem withCodecSat_pureKindRedOf_finish_fitsBox {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (R_orig : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    (h : ∀ ρ, CompFitsWBox w (@sEnc (atomicSig ℓ Pt) _) A (lowerKindC S ℓ MP w hw R_orig.finish) ρ) :
    ∀ ρ, CompFitsWBox w (@sEnc (atomicSig ℓ Pt) _) A
      (withCodecSat w (pureKindRedOf S ℓ Pt MP w hw R_orig)).finish ρ :=
  h

private theorem redsHalted_kindRed_finish_fitsBox {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw : 0 < w)
    (b : QueryBudget) (qStart qDR qInst : ℕ)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    (h : ∀ ρ : Env [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool],
      CompFitsWBox w (@sEnc (atomicSig ℓ Pt) _) A
        (lowerKindC S ℓ MP w hw
          (.ret (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P)
            (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
            (onlineClampedBudget b) qStart
            (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1))) ρ) :
    ∀ ρ, CompFitsWBox w (@sEnc (atomicSig ℓ Pt) _) A
      (lowerKindC S ℓ MP w hw
        (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).kindRed.finish) ρ :=
  h

/-- **H4b (`KindFitsFin`).** -/
theorem kindFitsFin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n)) :
    KindFitsFin S ℓ MP qep w n hWin b qStart qs twoOps qcs :=
  let hK : Fits w (onlineClampedBudget b).q_total := fits_mono (spec17_fitsMinQ1 hW) (Nat.le_succ _)
  let hKi : Fits w (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) :=
    fits_mono hK (le_trans (min_le_right _ _) (min_le_left _ _))
  @unbox7 (atomicSig ℓ Pt) (atomicPureOps ℓ Pt) _ _
    (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    w (@sEnc (atomicSig ℓ Pt) _) qcs.A
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).finish
    (fun m => m ≤ kindQTot b qStart qs)
    (kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (kindReach S ℓ MP qep w n hWin b qStart qs)
    (withCodecSat_pureKindRedOf_finish_fitsBox S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
      (redsHalted (Pt := Pt) S ℓ (mpArgsOfBundle MP).P (mpArgsOfBundle MP).sp.C
        (mpArgsOfBundle MP).sp.K qep (mpArgsOfBundle MP).sp.decT (mpArgsOfBundle MP).sp.encT
        b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).kindRed
      qcs.A
      (redsHalted_kindRed_finish_fitsBox S ℓ (mpArgsOfBundle MP) qep w (hwPos hWin) b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) qcs.A
        (lowerKindC_finishKindClampedE_fitsBox S ℓ (mpArgsOfBundle MP) w (hwPos hWin) b qStart
          qcs.A hKi)))

/-- **H3 (`KindFitsStep`) at Spec17.** -/
theorem kindFitsStep_spec17_true {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    [SampleableType Pt] :
    let nIO := sessionIOBound ℓ qep n
    let MPa := mpArgsOfBundle MP
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n MPa hWin hLaw hPtW
    SetupFits32 S →
    RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO →
    ℓ < 10 ^ 6 →
    KindFitsStep S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  intro nIO MPa twoOps qcs hS hW hℓ
  have hMain := spec17_handle_kcok_main S ℓ MP qep w n hWin b qStart qs hPtW hS hW hℓ
  dsimp only [KindFitsStep]
  intro m t snap s ht hm hI hR
  rw [show qcs.A = compKindAnsPred S ℓ Pt MPa w (hwPos hWin) (2 ^ 17) from rfl,
    haltedPureKindRedSat_handle_eq]
  exact hMain.sok.fits _ ⟨m, hm, hR, t, ht, rfl⟩
    (kindStep_envFitsW_of_ramWidthOK S ℓ MP qep w n hWin b qStart qs twoOps qcs hW t ht hI)

private theorem fsArm_arith (cPrep cFin h nIO : ℕ) (hPF : cPrep + cFin ≤ h)
    (hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO) :
    0 + (27200 * cPrep + (1320030000 + (1320030000 + (6 + (27200 * cFin + 6000000000))))) + 0 ≤
      kindXS h nIO := by
  have h1 : 27200 * cPrep + 27200 * cFin ≤ 51000 * h :=
    (Nat.add_le_add (Nat.mul_le_mul_right cPrep (by decide : 27200 ≤ 51000))
      (Nat.mul_le_mul_right cFin (by decide : 27200 ≤ 51000))).trans
      (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 51000 hPF)
  have h2 : 8640060006 ≤ 285 * (nIO + 1) :=
    (by decide : 8640060006 ≤ 285 * (2 ^ 28 + 2 ^ 23 + 1)).trans
      (Nat.mul_le_mul_left 285 (Nat.succ_le_succ hnIO))
  unfold kindXS
  calc 0 + (27200 * cPrep + (1320030000 + (1320030000 + (6 + (27200 * cFin + 6000000000))))) + 0
      = (27200 * cPrep + 27200 * cFin) + 8640060006 := by ring
    _ ≤ 51000 * h + 285 * (nIO + 1) := Nat.add_le_add h1 h2

private theorem getD_two_zero (f0 f1 d : ℕ) : [f0, f1].getD 0 d = f0 := rfl
private theorem getD_two_one (f0 f1 d : ℕ) : [f0, f1].getD 1 d = f1 := rfl
private theorem kindWire_kind_eq {Pt : Type} (S : Setup) (ℓ : ℕ) (t : (BhG S ℓ).Domain) :
    (kindWire S ℓ Pt).game.kind t = (bhQueryKind t).val := rfl

private theorem kindNatRC_step_tPre_tSuf {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n)) :
    (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).step.tPre =
        compNatTDS w (sessionIOBound ℓ qep n) + 5 ∧
      (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).step.tSuf =
        14 + (3 + 2 * compNatTSS ℓ) := ⟨rfl, rfl⟩

private theorem haltedPureKindRedSat_roQuery_compCostAtL_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ)
    (s : (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).σ.denote)
    (sec : SignalPqxdh.Bytes) :
    let b_on := onlineClampedBudget b
    let Rk := haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    compCostAtL Rk.handle (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
      122 * (2 * bits b_on.q_total + 1610) :=
  (haltedPureKindRedCd_roQuery_compCostAtL_le S ℓ Pt MP qep w (hwPos hWin) b qStart qDR qInst
    (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl s _ sec rfl).1

private theorem roQuery_arith (nIO w ℓ c x B : ℕ) (hw : w ≤ 192)
    (hℓ : 18 * ℓ + 2 ^ 26 ≤ nIO) (hc : c ≤ 122 * B) (hx : x ≤ 107 * (nIO + 1)) (hB : 1610 ≤ B) :
    215 * nIO + w + 2200 + 5 + (35 * c + x) + (14 + (3 + 2 * (64 * (18 * ℓ + 2 ^ 26) + 38000))) + 1 ≤
      35 * (122 * B) + 60500 * B + 450 * (nIO + 1) := by
  generalize (2 : ℕ) ^ 26 = K at hℓ ⊢
  linarith

private theorem kindStep_dyn_le_kindFS {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (XS : Env [(haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ,
      (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (t : (BhG S ℓ).Domain)
    (s : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote)
    (hXS : XS (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) ≤
      (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).step.xMax)
    (hXS1 : ∀ sec, t = .inl (.inl (.roQuery sec)) →
      XS (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        107 * (sessionIOBound ℓ qep n + 1)) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    rc.step.tPre + (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
        XS (.cons s (.cons (Cd.qenc t) .nil))) + rc.step.tSuf + 1 ≤
      kindFS S ℓ MP qep w n hWin b qStart qs twoOps qcs t := by
  intro qDR qInst Rk Cd rc
  obtain ⟨hpre, hsuf⟩ := kindNatRC_step_tPre_tSuf S ℓ MP qep w n hWin b qStart qs twoOps qcs
  have hxs : XS (.cons s (.cons (Cd.qenc t) .nil)) ≤ rc.step.xMax := hXS
  have hT : rc.step.tPre + (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
      XS (.cons s (.cons (Cd.qenc t) .nil))) + rc.step.tSuf + 1 ≤ phaseFuel 35 rc.step Rk.handle := by
    have hc := compCostAtL_le_cost Rk.handle (.cons s (.cons (Cd.qenc t) .nil))
    unfold phaseFuel; omega
  refine le_stepFuel_two w _ _ _ _ (kindWire S ℓ Pt).game t hT ?_
  rw [kindWire_kind_eq]
  by_cases h1 : bhQueryKind t = 1
  · have hsec : ∃ sec, t = .inl (.inl (.roQuery sec)) := by
      rcases t with ((q | _) | _)
      · cases q <;> simp_all [bhQueryKind]
      · simp [bhQueryKind] at h1
      · simp [bhQueryKind] at h1
    obtain ⟨sec, rfl⟩ := hsec
    rw [h1, Fin.val_one, getD_two_one]
    have hc := haltedPureKindRedSat_roQuery_compCostAtL_le S ℓ (mpArgsOfBundle MP) qep w hWin b
      qStart qDR qInst s sec
    have hx := hXS1 sec rfl
    have hℓio := eighteen_ell_add_26_le_sessionIOBound ℓ qep n
    rw [hpre, hsuf]
    unfold kindF1 compNatTDS compNatTSS bhQueryTD
    exact roQuery_arith (sessionIOBound ℓ qep n) w ℓ _ _ _ hWin.2 hℓio hc hx (by omega)
  · have h0 : (bhQueryKind t).val = 0 := by
      have hlt := (bhQueryKind t).isLt; have hne : (bhQueryKind t).val ≠ 1 := fun h => h1 (Fin.ext h); omega
    rw [h0, getD_two_zero]
    exact hT.trans (phaseFuel_step_le_kindF0 S ℓ MP qep w n hWin b qStart qs twoOps qcs)

/-- **H7 (`KindStepFuel`) at Spec17.** -/
theorem kindStepFuel_spec17_true {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    let nIO := sessionIOBound ℓ qep n
    let MPa := mpArgsOfBundle MP
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n MPa hWin hLaw hPtW
    SetupFits32 S →
    RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO →
    ℓ < 10 ^ 6 →
    KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  intro nIO MPa twoOps qcs hS hW hℓ
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := kindQTot b qStart qs
  let Rk := haltedPureKindRedSat S ℓ MPa qep w hWin b qStart qDR qInst
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let qc17 := compKindQueryCode17 S ℓ Pt MPa w (hwPos hWin) (hwFour hWin)
  have hℓ' : ℓ ≤ 999999 := by norm_num at hℓ; omega
  have hMain := spec17_handle_kcok_main S ℓ MP qep w n hWin b qStart qs hPtW hS hW hℓ
  have hK : Fits w (onlineClampedBudget b).q_total := fits_mono (spec17_fitsMinQ1 hW) (Nat.le_succ _)
  have hRo : KCOK S ℓ w (2 ^ 17) MPa hWin qc17 (fun _ _ => True)
      (fun ρ => ∃ m, m < qTot ∧
        (KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero) ∧ KindGsInv S ℓ (ρ.get .zero)) ∧
        QInRo S ℓ Pt w nIO (ρ.get (.succ .zero)))
      (kindHandleE S ℓ MPa qep b qStart qInst) (fun _ _ => True)
      (max (max (0 + (102 * (nIO + 1) + 0)) 0) 0) :=
    kcok_exists_pre fun m => kindHandle_kcok_of_arms qep b qStart qInst nIO qTot m
      (QInRo S ℓ Pt w nIO) (KindGsInv S ℓ)
      (kiArm_kcok b qStart nIO qTot m hS (fun ρ => QInRo S ℓ Pt w nIO (.inl (.inl (ρ.get .zero))))
        (spec17_fitsQTot hW) (fits_mono hK (min_le_left _ _)) (fits_mono hK (min_le_left _ _))
        (kiQueryOk_kindOK_ro (onlineClampedBudget b) qStart _ _ rfl rfl 0 (fun _ h => (qInRo_ki h.2.2).1))
        (fun _ h => ⟨xq17_keyInd_of_qdec_le_nIO S ℓ w Pt MPa hWin qep n _ (qInRo_ki h).2, trivial⟩)
        (fun _ h => (qInRo_ki h).2))
      (kcok_vacuous _ _ _ fun _ h => by obtain ⟨_, -, hq⟩ := h.2.2; simp [e2eTargetGameCodecSat] at hq)
      (kcok_vacuous _ _ _ fun _ h => by obtain ⟨_, -, hq⟩ := h.1.2.2; simp [e2eTargetGameCodecSat] at hq)
  have hB : max (max (((onlineClampedBudget b).q_total * (pow8B' w 14563 + 900000) +
        (pow8B' w (nIO / 9 + 1) + 840000) +
        9600 * min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) + (102 * (nIO + 1) + 0))
      (0 + (27200 * (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MPa.P) (C := MPa.sp.C)
          (K := MPa.sp.K) (decT := MPa.sp.decT) (encT := MPa.sp.encT) (onlineClampedBudget b) qStart
          (Γ := psCtx S ℓ Pt) (.fst (.fst (.var .zero))) (.snd (.var .zero))).cost +
        (1320030000 + (1320030000 + (6 +
          (27200 * finishStartSpkHaltedClampedCostAct S (onlineClampedBudget b) qStart + 6000000000))))) + 0))
      (asmB 0 (prepB b nIO) 0 (2 * negInitBudget17 + trackK) 0
          (sendArmHandleBudget ℓ qInst (stepQepC qInst qep))
          (sendArmHandleBudget ℓ qInst (stepQepC qInst qep))
          (recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17 ℓ qInst (stepQepC qInst qep) nIO) + 0) ≤
      rc.step.xMax := by
    have hnIO := two_pow_28_le_sessionIOBound ℓ qep n
    have hKi := kiArm_le_kindXS (w := w)
      (m := min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))
      (by have := hWin.1; omega)
      (le_trans (min_le_right _ _) (min_le_left _ _))
      le_rfl hnIO (redsHalted_kindRed_handle_cost_ge_ki S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT
        MP.sP.encT b qStart qDR qInst)
    have hFSa : 0 + (27200 * (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MPa.P)
        (C := MPa.sp.C) (K := MPa.sp.K) (decT := MPa.sp.decT) (encT := MPa.sp.encT)
        (onlineClampedBudget b) qStart (Γ := psCtx S ℓ Pt)
        (.fst (.fst (.var .zero))) (.snd (.var .zero))).cost +
        (1320030000 + (1320030000 + (6 +
          (27200 * finishStartSpkHaltedClampedCostAct S (onlineClampedBudget b) qStart + 6000000000))))) + 0 ≤
        rc.step.xMax :=
      fsArm_arith _ _ _ nIO
        (redsHalted_kindRed_handle_cost_ge_prepFin S ℓ MPa.P MPa.sp.C MPa.sp.K qep
          MPa.sp.decT MPa.sp.encT b qStart qDR qInst (Γ₀ := (psCtx S ℓ Pt).tail))
        hnIO
    have hAsm := (Nat.add_zero _).le.trans (drArm_le_kindXS_xq17 S ℓ MP qep w n b qStart qs
      (by have := hWin.1; omega) hℓ')
    exact max_le (max_le hKi hFSa) hAsm
  have hHeq : Rk.handle = lowerKindC S ℓ MPa w (hwPos hWin) (kindHandleE S ℓ MPa qep b qStart qInst) :=
    haltedPureKindRedSat_handle_eq S ℓ MPa qep w hWin b qStart qDR qInst
  have hX := (compXB_and_exactX_le_dynX_rkSiteD (cap := 2 ^ 17) MPa hWin hLaw qc17 Rk.handle
    (haltedPureKindRedSat_queriesIn_active S ℓ MPa qep w hWin b qStart qDR qInst).handle).2
  intro m t snap s ht hm hinv hR
  have hE : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons (Cd.qenc t) .nil)) := by
    rw [← sEnc_eq_aEnc ℓ Pt]
    exact kindStep_envFitsW_of_ramWidthOK S ℓ MP qep w n hWin b qStart qs twoOps qcs hW t ht hinv
  refine kindStep_dyn_le_kindFS S ℓ MP qep w n hWin b qStart qs twoOps qcs
    (exactX qcs.A (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
      (concreteExtCodeC (compKindSampCode S ℓ Pt MPa w (hwPos hWin)) qcs.qc) Rk.handle)
    t s ?_ ?_
  · refine (hX _).trans ?_
    rw [hHeq]
    exact (hMain.sok.dyn (.cons s (.cons (Cd.qenc t) .nil))
      ⟨m, hm, ⟨kindReach_base S ℓ MP qep w n hWin b qStart qs hR,
        kindReach_gsInv S ℓ MP qep w n hWin b qStart qs hR⟩, t, ht, rfl⟩ hE).trans hB
  · intro sec hsec
    subst hsec
    refine (hX _).trans ?_
    rw [hHeq]
    exact (hRo.sok.dyn (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil))
      ⟨m, hm, ⟨kindReach_base S ℓ MP qep w n hWin b qStart qs hR,
        kindReach_gsInv S ℓ MP qep w n hWin b qStart qs hR⟩, sec, ht, rfl⟩ hE).trans
      (by simp; omega)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2StepFuel
