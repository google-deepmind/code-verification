/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKindCore -- proof-setup: allow-public-import kiGameQueryGlue appears in kiInner_haltedKind
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import redsHalted appears in kiInner_haltedKind
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import AllBhKiQueriesFit, bhAnsBudgetTight, deqOnAnsPred appear in kiInner_haltedKind
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstAdapt
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Flat-Link Stage-2 Composition `#66` (`kindRed`) Coroutine (`FlatCliModelInstKind`)

Constructs `kiInner_haltedKind`, wrapping any child `sub : KiInnerSub` over `BhGA S ℓ` with
`haltedKindWideTransducer` uniformly at any stage `j : Fin 8`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKind

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMMacros
  RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum decodeOrDefault
  evalRAMPhase packBits ramQueryIOK ramTime ramTime0 ramTimeK restrictAnsAt stepFuel unpackWords
  wordsFor)
open _root_.MainSecurity.RAMBound (AllGameQueriesFit)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery KeyIndResponse
  Primitives QueryBudget QueryBounded Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded ramWireMin)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.CryptoGames.CKA (DHFun)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.E2E (Bytes bhKindCounts bhQueryKind keyIndReductionBudget)
open _root_.CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessionGroupAndKemOK
  modelStepCostMin mprimAnsBudget sessionIOBound simMPrimAdv)
open _root_.CryptoVerification.E2E.RAM (BhG bhGame modelRAMTime modelRAMTimeByKind modelWireMin)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (keyIndResponse_shortAns_of_nominal)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit
  BhAnsWordWFSat bhAnsBudgetTight deqOnAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compTwoOpsInst
  haltedKindWideBaseTransducer haltedKindWideTransducer haltedKindWideTransducer_bundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
  (haltedKindResidualWide17_of_obligations haltedKindResidualWide17_of_obligations_rc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed (kindP6Obligations_spec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (zeroStepAtZero)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting (mprim_shortAns_nonempty)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (KindChainWithin KindLoopWithin)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (bhQueryKind_mask_iff)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (bhGoodAns)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (KiCfg KiExitHyp KiInnerSub
  KiLocalPres KiOutComp KiParentPres KiPrimEnv KiProg KiSimOut KiStepGameFn KiStepGameHyp
  embStage_fR_val embStage_val kiFold kiFold_pure kiSavedAbove_embStage_self kiSavedAbove_mono
  kiSavedAbove_sBank kiSavedAbove_sFuel1 kiSavedMemAbove_stageBank_self ki_savedAbove_ne_sBank
  ki_savedAbove_ne_sBit ki_savedAbove_ne_sFuel1 ki_savedAbove_ne_sFuel2 ki_savedAbove_ne_sMode
  ki_savedAbove_ne_sys ki_savedBelow_ne_sBank ki_savedBelow_ne_sFuel1 ki_savedBelow_ne_sFuel2
  ki_savedBelow_ne_sMode ki_stepGame_pc_cast sBank_val sBit_val sFuel1_val sFuel2_val sMode_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
  (haltedKindWideTransducer_relocBitsTight_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstAdapt (Stage1AbortCfg
  abortExit_couples extractLoadBool_exec isSavedMemAbove_succ_not_stageBank kiSavedAbove_sFuel2
  kiSavedAbove_sMode memStart_writeWords_stageBank ramPhaseHaltsStepAt_of_memOK_lt_bank
  setCtrl4_exec stage1EntryStageIn_exec stage1FinExit_core stage1HandleEntry_succ_exec
  stage1InitLocalPres stage1_bankFit stage1_handleEntry_fuel0_couples)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  reg_ne_of_val sysReg_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKindCore (BhComp KiCaps
  KiKindPhaseEnv KiKindPhasePausedCtx MpBhComp MpKIComp bhGame_decR_of_pair_encode
  isSavedBelow_ne_kiCapReg kiCap5GuardCode kiCap5GuardCode_length kiCap5GuardCode_progAllowed
  kiCap5GuardCode_progSmallC kiCap5InitCode kiCap5InitCode_exec kiCap5InitCode_length
  kiCap5InitCode_progAllowed kiCap5InitCode_progSmallC kiCapReg kiCapReg_ne_embStage kiCapReg_val
  kiFilterTree kiFilterTree_allGameQueriesShortWhere kiFilterTree_bind kiFilterTree_pure
  kiGameQueryGlue kiInitCaps kiInitCaps_le_q_total kiKindEval kiKindEval_adv_eq
  kiKindEval_allGameQueriesShortWhere kiKindEval_mprim_bound kiKindEval_queryBounded_and_fit
  kiKindPhasePaused kiKindPhasePaused_bRem_le kiKindPhasePaused_ext kiKindPhase_exec
  kiKindPhase_resume kiPhaseOwnBudget kiSavedAbove_kiCapReg kiSavedAbove_succ_ne_kiCapReg
  kindUnfilteredEval kindUnfilteredLoop)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode RAMDataFits ShortAnsNonemptyAt
  capReg capReg_ne_fR fR packBits_nil queryDispatchLen ramDataFits_empty regALen regAPtr regOne
  regOutLen regOutPtr regW regZero wordsFor_le_self wordsFor_mono)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed advDispFuel
  advQuerySitesAux)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx RegSmall)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  InstrSmallC ProgSmallC bankSz embStage hrChain hubBuf1Addr hubBuf2Addr immCapC
  isSavedMemAbove_mono rChain sBit sFuel1 sFuel2 sMode stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedMemBelow
  isSavedMemBelow_not_stageBank stageInStepBound)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (relocCallDispPC2 relocCallUnit2
  relocCallUnit2_length_le_linear)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere
  relocCallUnit2_stage_length sBank shortAnsAt_of_pair_encode_append stageInCodeLen
  stagePhaseRouterCode stageUnitLen2)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight)

/-! ## §1. Stage-2 `R_kind` Code Layout & Generic Coroutine -/

local macro "kik_ne" : tactic =>
  `(tactic| exact reg_ne_of_val (by
    have _ : rChain = 2176 := rfl
    simp only [regZero, regOne, regW, regAPtr, regALen, regOutPtr, regOutLen,
      sFuel1_val, sFuel2_val, sMode_val, sBit_val, sBank_val, embStage_fR_val, embStage_val,
      kiCapReg_val, sysReg_val, capReg_val, fA_val, fR_val, Fin.val_mk]
    first | decide | omega))

section GenericKindStep

private def kindCfg {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → KiProg r_A)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 160) (qTot cnt0 cnt1 nMax : ℕ) (initCaps : KiCaps) :
    Stage1AbortCfg r_A w slotWords :=
  { j, subCodeLen, subEntryOff, subQRetOff, subNumCallers, subMkCode, R
    hr₀ := by omega, qTot, cnt0, cnt1
    extraEntry := kiCap5InitCode j initCaps, extraEntryLen := 5
    postHandle := fun ab ret => [ .branch (.eq regALen regZero) ab, .jump ret ], postHandleLen := 2
    midGuard := kiCap5GuardCode j nMax, midGuardLen := 28 }

private def kindRemBudget (w subNumCallers dfMax nIO fuel T_rem c_rem w_rem : ℕ) : ℕ :=
  2 * T_rem + 34 * w_rem + c_rem * (180 + 2 * (subNumCallers + 6) + 2 * dfMax) +
    fuel * (nIO + 21 * w + 160) + 120

section KindTrees
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}

private def kindLoopTree (w nIO nMax : ℕ) (R : OracleRAMTransducer) (fuel c0 c1 : ℕ)
    (snap : RAMSnapshot R.r) (caps : KiCaps) (oa : MpBhComp ℓ Pt S Bool) : MpKIComp ℓ Pt S Bool :=
  kiFilterTree nMax false (kindUnfilteredLoop w nIO R oa fuel c0 c1 snap) caps fun res caps' =>
    match res with
    | none => pure false
    | some (bOut, snapF) =>
        kiFilterTree nMax false
          (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
            R.finishP R.tFin snapF [bOut])
          caps' fun resF _ => pure (decodeOrDefault false resF.1)

private def kindTailAfterInit (w nIO nMax : ℕ) (R : OracleRAMTransducer) (qTot cnt0 cnt1 : ℕ)
    (oa : MpBhComp ℓ Pt S Bool) : (List Bool × RAMSnapshot R.r) → KiCaps → MpKIComp ℓ Pt S Bool :=
  fun (_, snap₀) caps => kindLoopTree w nIO nMax R qTot cnt0 cnt1 snap₀ caps oa

private def kindTailAfterHandle (w nIO nMax : ℕ) (R : OracleRAMTransducer) (fuel' c0' c1' : ℕ)
    (gq : (BhGA S ℓ).Domain) (mx : (BhGA S ℓ).Range gq → MpBhComp ℓ Pt S Bool) :
    (List Bool × RAMSnapshot R.r) → KiCaps → MpKIComp ℓ Pt S Bool :=
  fun (outBits, snap') caps =>
    if outBits = [] then pure false
    else kindLoopTree w nIO nMax R fuel' c0' c1' snap' caps (mx ((bhGame S ℓ).decR gq outBits))

private def kindTailFin {r₀ : ℕ} : (List Bool × RAMSnapshot r₀) → KiCaps → MpKIComp ℓ Pt S Bool :=
  fun (outBits, _) _ => pure (decodeOrDefault false outBits)

private theorem kindLoopTree_short (w nIO nMax : ℕ) (R : OracleRAMTransducer) (fuel c0 c1 : ℕ)
    (snap : RAMSnapshot R.r) (caps : KiCaps) (oa : MpBhComp ℓ Pt S Bool) :
    AllGameQueriesShortWhere (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) (fun _ => nMax)
      nMax (fun _ => True) (kindLoopTree w nIO nMax R fuel c0 c1 snap caps oa) := by
  refine kiFilterTree_allGameQueriesShortWhere (fun _ => nMax) nMax false _ caps _ fun res caps' => ?_
  rcases res with _ | ⟨bOut, snapF⟩
  · simp [AllGameQueriesShortWhere]
  · exact kiFilterTree_allGameQueriesShortWhere (fun _ => nMax) nMax false _ caps' _
      fun _ _ => by simp [AllGameQueriesShortWhere]

private theorem kiKindEval_eq_init (w nIO nMax : ℕ) (R : OracleRAMTransducer)
    (qTot cnt0 cnt1 : ℕ) (caps : KiCaps) (oa : MpBhComp ℓ Pt S Bool) :
    kiKindEval w nIO nMax R qTot cnt0 cnt1 caps oa =
      kiFilterTree nMax false
        (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
          R.initP R.tInit (RAMSnapshot.empty R.r) [])
        caps (kindTailAfterInit w nIO nMax R qTot cnt0 cnt1 oa) := by
  unfold kiKindEval kindUnfilteredEval kindTailAfterInit kindLoopTree
  rw [kiFilterTree_bind]; congr 1; funext res₀ caps₀
  rw [kiFilterTree_bind]; congr 1; funext res caps'
  rcases res with _ | ⟨bOut, snapF⟩
  · exact kiFilterTree_pure ..
  · rw [kiFilterTree_bind]; congr 1

private inductive KindPausedCtx (r₀ : ℕ) (SubCtx : Type) where
  | inInit (tI cI wI : ℕ) (pCtx : KiKindPhasePausedCtx r₀)
  | inHandle (fuel' c0' c1' T_rem c_rem W_rem tH cH wH : ℕ) (gq_in : (BhGA S ℓ).Domain)
      (subCont : (BhGA S ℓ).Range gq_in → MpBhComp ℓ Pt S Bool)
      (subBRem : ℕ) (subCtx : SubCtx) (pCtx : KiKindPhasePausedCtx r₀)
  | inFin (tF cF wF : ℕ) (pCtx : KiKindPhasePausedCtx r₀)

end KindTrees

private abbrev KindSubState (r₀ : ℕ) (σ_ext : Type) : Type :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × KiCaps × RAMSnapshot r₀) × σ_ext

section WithKindSpec
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
  {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}

private structure KiStep1KindSpec (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R : ℕ) (initCaps : KiCaps)
    (sub : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) nIO (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 160) : Prop where
  hLawOut : LawfulBitCodec (KeyIndQuery S)
  hNE_mp : ∀ mpq : (MPrimGA ℓ Pt).Domain, ∃ a, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a
  hSubAInLen : sub.aInLen = 0
  hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
    (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) → (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂
  hChain : KindChainWithin (Pt := Pt) S ℓ w nIO qTot cnt0 cnt1 S_R T_R c_R W_R R
  hSRBank : S_R ≤ bankSz w
  hTRBank : T_R ≤ bankSz w
  hwTR : w * T_R < 2 ^ w
  hSitesInit : (advQuerySitesAux 0 R.initP).length < 2 ^ w
  hSitesHandle : (advQuerySitesAux 0 R.handleP).length < 2 ^ w
  hSitesFin : (advQuerySitesAux 0 R.finishP).length < 2 ^ w
  hDfInit : advDispFuel (advQuerySitesAux 0 R.initP).length ≤ dfMax
  hDfHandle : advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ dfMax
  hDfFin : advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ dfMax
  hSlotIn : wordsFor w nIO ≤ slotWords
  hFitIn : Fits w nIO
  hnMax20 : nMax ≤ 2 ^ 20
  hSlotOut : wordsFor w nMax ≤ slotWords
  hFitTotOut : Fits w (2 * nMax + 1)
  hBufOut : wordsFor w (2 * nMax) ≤ bankSz w
  hQFit : Fits w qTot
  hC0Fit : Fits w cnt0
  hC1Fit : Fits w cnt1
  hFitCaps : ∀ k : Fin 5, Fits w (initCaps k)

private def kindPausedInv {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R : ℕ) (initCaps : KiCaps)
    (sub : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) nIO (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 160) (kq : KeyIndQuery S)
    (cont : (keyIndSpec S).Range kq → MpKIComp ℓ Pt S Bool) (bRem : ℕ)
    (ctx : KindPausedCtx (ℓ := ℓ) (Pt := Pt) (S := S) R.r sub.PausedCtx) (c : KiCfg r_A) : Prop :=
  match ctx with
  | .inInit tI cI wI pCtx =>
      tI ≤ R.tInit ∧ tI ≤ T_R ∧ cI ≤ c_R ∧ wI ≤ W_R ∧
      kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
        nMax w slotWords sub.numCallers dfMax 0 tI R.tInit tI (bankSz w) cI wI (initCaps 0)
        j hr₀ R.initP
        (fun _ snap₀ =>
          KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R qTot cnt0 cnt1 (T_R - tI) (c_R - cI) (W_R - wI) snap₀)
        (1 + sub.timeBudget + kindRemBudget w sub.numCallers dfMax nIO qTot (T_R - tI) (c_R - cI) (W_R - wI))
        (fun c' => InitBelow w initP0 j.val c' ∧ c'.data.regs (sFuel1 j) = qTot ∧
          c'.data.regs (sFuel2 j) = cnt0 ∧ c'.data.regs (sMode j) = cnt1)
        (kindTailAfterInit w nIO nMax R qTot cnt0 cnt1 (sub.comp ())) kq cont bRem pCtx c
  | .inHandle fuel' c0' c1' T_rem c_rem W_rem tH cH wH gq_in subCont subBRem subCtx pCtx =>
      fuel' < qTot ∧ c0' ≤ cnt0 ∧ c1' ≤ cnt1 ∧ T_rem ≤ T_R ∧ c_rem ≤ c_R ∧ W_rem ≤ W_R ∧
      tH ≤ stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq_in ∧
      tH ≤ T_rem ∧ cH ≤ c_rem ∧ wH ≤ W_rem ∧ (BitCodec.encode gq_in).length ≤ nIO ∧
      kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
        nMax w slotWords sub.numCallers dfMax 1 tH (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq_in)
        tH (bankSz w) cH wH (initCaps 0) j hr₀ R.handleP
        (fun outBits snap' => outBits ≠ [] →
          (∃ ans, BitCodec.encode (⟨gq_in, ans⟩ : Σ q', (BhGA S ℓ).Range q') = BitCodec.encode gq_in ++ outBits) ∧
          outBits.length ≤ bhAnsBudgetTight S ℓ gq_in ∧
          BhAnsWordWFSat w S ℓ gq_in ((bhGame S ℓ).decR gq_in outBits) ∧
          KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R fuel' c0' c1' (T_rem - tH) (c_rem - cH) (W_rem - wH) snap')
        (5 + subBRem + kindRemBudget w sub.numCallers dfMax nIO fuel' (T_rem - tH) (c_rem - cH) (W_rem - wH))
        (fun c' => sub.pausedInv gq_in subCont subBRem subCtx c' ∧
          c'.data.regs (sFuel1 j) = fuel' ∧ c'.data.regs (sFuel2 j) = c0' ∧ c'.data.regs (sMode j) = c1')
        (kindTailAfterHandle w nIO nMax R fuel' c0' c1' gq_in subCont) kq cont bRem pCtx c
  | .inFin tF cF wF pCtx =>
      tF ≤ R.tFin ∧ tF ≤ T_R ∧ cF ≤ c_R ∧ wF ≤ W_R ∧
      kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
        nMax w slotWords sub.numCallers dfMax 2 tF R.tFin tF (bankSz w) cF wF (initCaps 0)
        j hr₀ R.finishP (fun _ _ => True) 0 (fun _ => True) kindTailFin kq cont bRem pCtx c

private def kindSubStepGame (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    (w nIO nMax : ℕ) (R : OracleRAMTransducer) {σ_ext β : Type}
    (stepGame : KiStepGameFn ℓ Pt (keyIndSpec S) spec_out (fun _ => nMax) ansOut Bool σ_ext β)
    (K_halt : Bool → σ_ext → KiOutComp spec_out ansOut β) :
    KiStepGameFn ℓ Pt (BhGA S ℓ) spec_out (bhAnsBudgetTight S ℓ) ansOut Bool
      (KindSubState R.r σ_ext) β :=
  fun gq mx st _ => match st.1.1 with
    | 0 => K_halt false st.2
    | fuel' + 1 =>
        let c0 := st.1.2.1; let c1 := st.1.2.2.1
        let caps := st.1.2.2.2.2.2.2.1; let snap := st.1.2.2.2.2.2.2.2
        if (BitCodec.encode gq).length ≤ nIO then
          if (if bhQueryKind gq = 1 then c1 else c0) = 0 then K_halt false st.2
          else
            let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
            let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
            kiFold PE.simMPrim stepGame K_halt
              (kiFilterTree nMax false
                (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.handleP
                  (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap (BitCodec.encode gq))
                caps (kindTailAfterHandle w nIO nMax R fuel' c0' c1' gq mx)) st.2
        else K_halt false st.2

private theorem kiFold_kindLoop_eq (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    (w nIO nMax : ℕ) (R : OracleRAMTransducer) {σ_ext β : Type}
    (stepGame : KiStepGameFn ℓ Pt (keyIndSpec S) spec_out (fun _ => nMax) ansOut Bool σ_ext β)
    (K_halt : Bool → σ_ext → KiOutComp spec_out ansOut β) (oa : MpBhComp ℓ Pt S Bool)
    (fuel c0 c1 T_rem c_rem W_rem : ℕ) (caps : KiCaps) (snap : RAMSnapshot R.r) (st : σ_ext) :
    kiFold PE.simMPrim stepGame K_halt (kindLoopTree w nIO nMax R fuel c0 c1 snap caps oa) st =
      kiFold PE.simMPrim (kindSubStepGame PE w nIO nMax R stepGame K_halt)
        (fun bOut st_sub =>
          kiFold PE.simMPrim stepGame K_halt
            (kiFilterTree nMax false
              (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                R.finishP R.tFin st_sub.1.2.2.2.2.2.2.2 [bOut])
              st_sub.1.2.2.2.2.2.2.1 kindTailFin) st_sub.2)
        oa ((fuel, c0, c1, T_rem, c_rem, W_rem, caps, snap), st) := by
  induction oa using OracleComp.inductionOn generalizing fuel c0 c1 T_rem c_rem W_rem caps snap st with
  | pure bOut => simp only [kindLoopTree, kindUnfilteredLoop, kiFold_pure]; rfl
  | query_bind q mx ih =>
      rcases q with u | (mpq | gq)
      · exact bind_congr fun v => ih v fuel c0 c1 T_rem c_rem W_rem caps snap st
      · exact bind_congr fun a => ih a.1 fuel c0 c1 T_rem c_rem W_rem caps snap st
      · cases fuel with
        | zero => simp only [kindLoopTree, kindUnfilteredLoop]; rfl
        | succ fuel' =>
            have hStepBind : ∀ c0' c1',
                kiFilterTree nMax false
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.handleP
                    (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap (BitCodec.encode gq) >>= fun res =>
                    if res.1 = [] then pure none
                    else kindUnfilteredLoop w nIO R (mx ((bhGame S ℓ).decR gq res.1)) fuel' c0' c1' res.2)
                  caps (fun res caps' => match res with
                    | none => pure false
                    | some (bOut, snapF) => kiFilterTree nMax false
                        (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                          R.finishP R.tFin snapF [bOut]) caps' fun resF _ => pure (decodeOrDefault false resF.1)) =
                kiFilterTree nMax false
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.handleP
                    (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap (BitCodec.encode gq))
                  caps (kindTailAfterHandle w nIO nMax R fuel' c0' c1' gq mx) := fun c0' c1' => by
              rw [kiFilterTree_bind]; congr 1; funext res caps'
              by_cases hNil : res.1 = []
              · simp only [hNil, ↓reduceIte, kindTailAfterHandle, kiFilterTree_pure]
              · simp only [hNil, ↓reduceIte, kindTailAfterHandle, kindLoopTree]
            dsimp only [kindLoopTree, kindUnfilteredLoop, OracleComp.construct_query_bind, kiFold, kindSubStepGame]
            by_cases hLen : (BitCodec.encode gq).length ≤ nIO
            · by_cases hk : bhQueryKind gq = 1
              · by_cases hc : c1 = 0
                · simp only [hLen, hk, hc, true_and, show ¬(1 ≤ 0) by decide, ↓reduceIte, kiFilterTree_pure, OracleComp.construct_pure]
                · simp only [hLen, hk, hc, show 1 ≤ c1 by omega, true_and, ↓reduceIte]
                  exact congrArg (fun m => kiFold PE.simMPrim stepGame K_halt m st) (hStepBind c0 (c1 - 1))
              · by_cases hc : c0 = 0
                · simp only [hLen, hk, hc, true_and, show ¬(1 ≤ 0) by decide, ↓reduceIte, kiFilterTree_pure, OracleComp.construct_pure]
                · simp only [hLen, hk, hc, show 1 ≤ c0 by omega, true_and, ↓reduceIte]
                  exact congrArg (fun m => kiFold PE.simMPrim stepGame K_halt m st) (hStepBind (c0 - 1) c1)
            · simp only [hLen, false_and, ↓reduceIte, kiFilterTree_pure, OracleComp.construct_pure]

set_option maxHeartbeats 1600000 in
private theorem kiInner_step1_kind_exec {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R : ℕ) (initCaps : KiCaps)
    (sub : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) nIO (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 160)
    (KS : KiStep1KindSpec PE j G_geom nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R initCaps sub R hr₀) :
    (kindCfg w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers sub.mkCode
      R hr₀ qTot cnt0 cnt1 nMax initCaps).ExecProp PE (fun _ => nMax) nMax initP0
      sub.mkRetTargets sub.numCallers (kiKindEval w nIO nMax R qTot cnt0 cnt1 initCaps (sub.comp ()))
      (sub.timeBudget + kindRemBudget w sub.numCallers dfMax nIO qTot T_R c_R W_R +
        initCaps 0 * kiGameQueryGlue w dfMax nMax + 150)
      (KindPausedCtx (ℓ := ℓ) (Pt := Pt) (S := S) R.r sub.PausedCtx)
      (kindPausedInv j nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R initCaps sub R hr₀) := by
  intro σ_ext β maxTime abortPC dPC faultPC basePC qUpPC hDonePC extraRets p
    hMode H hCallerFit hProg Rel_final parentReserve parentInv hParentPres stepGame K_halt hStepGame hExit
  dsimp only [kindCfg] at hParentPres hStepGame hExit
  let C := kindCfg w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers sub.mkCode
    R hr₀ qTot cnt0 cnt1 nMax initCaps
  let hr256 : R.r ≤ 256 := by omega
  have hj8 := j.isLt; have hw64 := G_geom.hw_lo; have hw12 : 12 ≤ w := by omega
  have hBankEnd12 : stageBank w j + bankSz w ≤ 12 * bankSz w := by
    unfold stageBank
    have : (4 + j.val + 1) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  obtain ⟨pSub, ⟨pSetCtrl, pCap5Init, pStgIn⟩, pInitU, pPassA, pHandleE, pHandleU, pPostH, pChildH,
    pFinU, pAbEx, ⟨pR0, pR1, pR2⟩, pCap5, pRawBr⟩ :=
    C.mkCode_progs (by simpa [C, kindCfg] using sub.hCodeLen) (kiCap5InitCode_length j initCaps)
      (fun _ _ => rfl) (fun _ _ _ => kiCap5GuardCode_length j nMax _ _ _)
      basePC qUpPC hDonePC (PE.midPrimHubPC (dPC + queryDispatchLen mode)) faultPC hProg
  have H_sub : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (sub.mkRetTargets basePC ++ (C.phaseDispPCs basePC ++ extraRets)) faultPC p := by
    simpa [List.append_assoc] using H
  have hCallerFitSub : Fits w (sub.numCallers + (C.phaseDispPCs basePC ++ extraRets).length) := by
    rw [List.length_append, C.phaseDispPCs_length]; unfold Fits at hCallerFit ⊢; omega
  have hAbort := abortExit_couples (ansOut := ansOut) (clsP := clsP) j G_geom pAbEx Rel_final
    parentReserve parentInv hParentPres K_halt hExit
  let mkParentReserve_sub : KindSubState R.r σ_ext → ℕ :=
    fun ((fuel, _, _, T_rem, c_rem, W_rem, caps_ki, _), st_e) =>
      kindRemBudget w sub.numCallers dfMax nIO fuel T_rem c_rem W_rem +
      caps_ki 0 * kiGameQueryGlue w dfMax nMax + parentReserve st_e
  let mkParentInv_sub (maxFuel : ℕ) : KindSubState R.r σ_ext → KiCfg r_A → Prop :=
    fun ((fuel, c0, c1, T_rem, c_rem, W_rem, caps_ki, snap), st_e) c =>
      fuel ≤ maxFuel ∧ parentInv st_e c ∧ fuel ≤ qTot ∧ c0 ≤ cnt0 ∧ c1 ≤ cnt1 ∧
      T_rem ≤ T_R ∧ c_rem ≤ c_R ∧ W_rem ≤ W_R ∧ caps_ki 0 ≤ initCaps 0 ∧
      (∀ k : Fin 5, Fits w (caps_ki k)) ∧ RAMDataFits w snap.data ∧
      KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R fuel c0 c1 T_rem c_rem W_rem snap ∧
      c.data.regs (sFuel1 j) = fuel ∧ c.data.regs (sFuel2 j) = c0 ∧ c.data.regs (sMode j) = c1 ∧
      c.data.regs (sBank j) = stageBank w j ∧ (∀ k : Fin 5, c.data.regs (kiCapReg j k) = caps_ki k) ∧
      (∀ idx : Fin R.r, c.data.regs (fR (embStage j hr256 idx)) = snap.data.regs idx) ∧
      (∀ u < bankSz w, c.data.mem (stageBank w j + u) = snap.data.mem u)
  have hSubParentPres : ∀ (maxFuel : ℕ), KiParentPres w slotWords j.val (mkParentInv_sub maxFuel) := by
    rintro maxFuel ⟨⟨fuel, c0, c1, T_rem, c_rem, W_rem, caps_ki, snap⟩, st_e⟩ c₁ c₂
      ⟨hFM, hP1, hFLe, hC0Le, hC1Le, hTRLe, hCRLe, hWRLe, hQKiLe, hFitKi, hFit, hLoop,
       hQF, hC0, hC1, hBk, hKiR, hRg, hBm⟩ hR hM
    exact ⟨hFM, hParentPres hP1 (fun rg hS => hR rg (kiSavedAbove_mono (Nat.le_succ _) hS))
        (fun addr hMA => hM addr (isSavedMemAbove_mono (Nat.le_succ _) hMA)),
      hFLe, hC0Le, hC1Le, hTRLe, hCRLe, hWRLe, hQKiLe, hFitKi, hFit, hLoop,
      (hR _ (kiSavedAbove_sFuel1 j)).trans hQF, (hR _ (kiSavedAbove_sFuel2 j)).trans hC0,
      (hR _ (kiSavedAbove_sMode j)).trans hC1, (hR _ (kiSavedAbove_sBank j)).trans hBk,
      fun k => (hR _ (kiSavedAbove_kiCapReg j k)).trans (hKiR k),
      fun idx => (hR _ (kiSavedAbove_embStage_self j hr256 idx)).trans (hRg idx),
      fun u hu => (hM _ (kiSavedMemAbove_stageBank_self j hu)).trans (hBm u hu)⟩
  have hStepGameK := ki_stepGame_pc_cast (Nat.add_assoc basePC C.rawBridgeOff 58) hStepGame
  have hMulSplit : ∀ {c₁ c₂ : ℕ}, c₁ ≤ c₂ →
      c₁ * (180 + 2 * (sub.numCallers + 6) + 2 * dfMax) +
        (c₂ - c₁) * (180 + 2 * (sub.numCallers + 6) + 2 * dfMax) =
      c₂ * (180 + 2 * (sub.numCallers + 6) + 2 * dfMax) := fun hc => by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hc]
  let mkEnv (phIdx unitPC routerPC exitPC T_act T_decl c_act w_act postReserve : ℕ)
      (p₀ : RAMProgram R.r) (post₀ : List Bool → RAMSnapshot R.r → Prop)
      (hPhLt : phIdx < (C.phaseDispPCs basePC).length)
      (hPhDisp : (C.phaseDispPCs basePC)[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀)
      (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
      (hDf : advDispFuel (advQuerySitesAux 0 p₀).length ≤ dfMax)
      (hT₀Bank : T_act ≤ bankSz w) (hwT₀ : w * T_act < 2 ^ w) (hTLe : T_act ≤ T_decl)
      (hProgUnit : ProgAt p unitPC (relocCallUnit2 (embStage j hr256) (sBank j)
        (stageBank w j) (bankSz w) unitPC routerPC exitPC faultPC p₀))
      (hProgRouter : ProgAt p routerPC (stagePhaseRouterCode j phIdx (sub.numCallers + phIdx)
        (PE.midPrimHubPC (dPC + queryDispatchLen mode)) (basePC + C.midGuardOff)))
      (localInv : KiCfg r_A → Prop) (hLocalPres : KiLocalPres w slotWords j localInv)
      (K_tree : (List Bool × RAMSnapshot R.r) → KiCaps → MpKIComp ℓ Pt S Bool)
      (hSG : KiStepGameHyp (ansOut := ansOut) (clsP := clsP) w slotWords maxTime qUpPC
        (basePC + C.rawBridgeOff + 58) (fun _ => nMax) nMax (fun _ => True) (j.val + 1) p
        Rel_final parentReserve parentInv
        (kiKindPhasePaused nMax w slotWords sub.numCallers dfMax phIdx T_act T_decl T_act (bankSz w)
          c_act w_act (initCaps 0) j hr₀ p₀ post₀ postReserve localInv K_tree) stepGame)
      (hEx : _) :
      KiKindPhaseEnv PE (r₀ := R.r) (r_A := r_A) (w := w) (slotWords := slotWords)
        (maxTime := maxTime) (σ_ext := σ_ext) (β := β) :=
    { hLawOut := KS.hLawOut, hNE_mp := KS.hNE_mp, abortPC, dPC, faultPC, unitPC, routerPC
      cap5GuardPC := basePC + C.midGuardOff, stageAbortPC := basePC + C.abortExitOff
      rawBridgePC := basePC + C.rawBridgeOff, qUpPC, exitPC, subNumCallers := sub.numCallers
      dfMax, phIdx, nMax, T_act, T_decl, Q₀ := T_act, Sp₀ := bankSz w, c_act, w_act
      qKi₀ := initCaps 0, phaseDispPCs := C.phaseDispPCs basePC, subRets := sub.mkRetTargets basePC
      extraRets, p, j, hr₀, p₀, post₀, G_geom, hMode, hSubRetsLen := sub.hRetLen basePC
      hPhLt, hPhLe6 := by rw [C.phaseDispPCs_length]; omega, hPhDisp, H
      hCallerFit := by rw [C.phaseDispPCs_length]; exact hCallerFit
      hSitesLt, hDf, hT₀Bank, hwT₀, hTLe, hSlotOut := KS.hSlotOut, hFitTotOut := KS.hFitTotOut
      hBufOut := KS.hBufOut, hProgUnit, hProgRouter, hProgCap5 := pCap5, hProgRawBr := pRawBr
      Rel_final, parentReserve, parentInv, hParentPres, localInv, hLocalPres, K_tree, postReserve
      stepGame, K_final := K_halt
      hAbort := fun st' caps' c_ab hGAb hPAb hCapsAb hpcAb hTAb =>
        hAbort st' caps' c_ab hGAb hPAb hCapsAb hpcAb (by omega)
      hStepGame := fun kq cont st' caps' bRem pCtx c_up' K_after hLen =>
        hSG kq cont st' caps' bRem pCtx c_up' K_after trivial hLen
      hExit := hEx }
  let mkFinEnv (tF cF wF : ℕ) (htFLe : tF ≤ R.tFin) (htFRem : tF ≤ T_R)
      (hcFRem : cF ≤ c_R) (hwFRem : wF ≤ W_R) :=
    mkEnv 2 (basePC + C.finUnitOff) (basePC + C.finRouterOff) hDonePC tF R.tFin cF wF 0 R.finishP
      (fun _ _ => True) (by rw [C.phaseDispPCs_length]; omega) rfl KS.hSitesFin KS.hDfFin
      (le_trans htFRem KS.hTRBank) (lt_of_le_of_lt (Nat.mul_le_mul_left w htFRem) KS.hwTR) htFLe
      pFinU pR2 (fun _ => True) (fun _ _ _ _ _ _ _ => trivial) kindTailFin
      (fun kq cont st' caps' bRem pCtx c_up' K_after _ hLen hGU hPU hPauU hCU hpcU hOPU hOLU hUnpU hTU hCont =>
        hStepGameK kq cont st' caps' bRem (.inFin tF cF wF pCtx) c_up' K_after trivial hLen hGU hPU
          ⟨htFLe, htFRem, hcFRem, hwFRem, hPauU⟩ hCU hpcU hOPU hOLU hUnpU hTU hCont)
      (fun out₀ _ _ st' caps' c_ex _ _ hGEx hPEx _ hCapsEx _ _ _ _ hpcEx ⟨hALEx, _⟩ _ hAPHiEx hUnpEx _ _ hTimeEx => by
        obtain ⟨hF, hIco, hDec⟩ := stage1FinExit_core j G_geom out₀ c_ex hALEx hAPHiEx hUnpEx
        dsimp only [kindTailFin]; rw [kiFold_pure]
        exact hExit (decodeOrDefault false out₀) st' caps' c_ex hGEx hPEx hCapsEx hpcEx hF hIco hDec (by omega))
  have hHaltAll : ∀ (maxFuel : ℕ),
      KiExitHyp (ansOut := ansOut) (clsP := clsP) w maxTime (basePC + C.childHaltOff) j.val p Rel_final
        mkParentReserve_sub (mkParentInv_sub maxFuel)
        (fun b st => kiFold PE.simMPrim stepGame K_halt
          (kiFilterTree nMax false (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
            R.finishP R.tFin st.1.2.2.2.2.2.2.2 [b]) st.1.2.2.2.2.2.2.1 kindTailFin) st.2) := by
    intro maxFuel b ⟨⟨fuel, c0, c1, T_rem, c_rem, W_rem, caps_ki, snap₁⟩, st_e⟩ caps c_done
      hGDone ⟨_, hPDone, _, _, _, hTRLe, hCRLe, hWRLe, hQKiLe, hFitKi, hFits₁, hLoop₁,
       _, _, _, hBank₁, hKi₁, hRegs₁, hMem₁⟩ hCapsDone hpcDone _ hIcoDone hDecDone hTimeDone
    dsimp only [mkParentReserve_sub] at hTimeDone ⊢
    obtain ⟨c_fu, hsEL, hGFu, hpcFu, hMemInFu, hMemOutFu, htFu, hFrFu⟩ :=
      extractLoadBool_exec (spec := spec_out) (maxTime := maxTime) j G_geom pChildH snap₁ b
        c_done hpcDone hGDone hIcoDone hDecDone hMem₁ (by unfold kindRemBudget at hTimeDone; omega)
    obtain ⟨tF, cF, wF, htFLe, htFRem, hcFRem, hwFRem, hFH, hCF, hCntF, hWF⟩ :=
      match fuel, hLoop₁ with | 0, h => h b | _ + 1, h => h.1 b
    have hCMulLe := Nat.mul_le_mul_right (180 + 2 * (sub.numCallers + 6) + 2 * dfMax) hcFRem
    dsimp only [KiSimOut]; rw [hsEL]
    exact kiKindPhase_exec (mkFinEnv tF cF wF htFLe (le_trans htFRem hTRLe) (le_trans hcFRem hCRLe) (le_trans hwFRem hWRLe))
      KS.hnMax20 hFits₁ (ramPhaseHaltsStepAt_of_memOK_lt_bank KS.hSRBank (fun _ _ _ h => h) hFH)
      hCF hCntF hWF hQKiLe hFitKi hGFu
      (hParentPres hPDone (fun rg hS => hFrFu rg (ki_savedAbove_ne_sys hS (by decide) (by decide))
          (ki_savedAbove_ne_sys hS (by decide) (by decide)) (ki_savedAbove_ne_sBit hS))
        (fun addr hM => hMemOutFu addr (isSavedMemAbove_succ_not_stageBank j hM)))
      trivial (fun cls => (hFrFu _ (by kik_ne) (by kik_ne) (by kik_ne)).trans (hCapsDone cls))
      (fun k => (hFrFu _ (by kik_ne) (by kik_ne) (by kik_ne)).trans (hKi₁ k))
      ((hFrFu _ (by kik_ne) (by kik_ne) (by kik_ne)).trans hBank₁)
      (by dsimp only [mkFinEnv, mkEnv, Stage1AbortCfg.finUnitOff]; omega)
      (fun idx => by have := idx.isLt; exact (hFrFu _ (by kik_ne) (by kik_ne) (by kik_ne)).trans (hRegs₁ idx))
      hMemInFu
      (by dsimp only [mkFinEnv, mkEnv]; unfold kindRemBudget at hTimeDone; unfold kiPhaseOwnBudget
          clear * - hTimeDone htFu htFRem hwFRem hCMulLe; omega)
  let mkHandleEnv (maxFuel' fuel' c0' c1' T_rem c_rem W_rem tH cH wH : ℕ)
      (gq_in : (BhGA S ℓ).Domain) (subCont : (BhGA S ℓ).Range gq_in → MpBhComp ℓ Pt S Bool)
      (subBRem : ℕ) (subCtx : sub.PausedCtx)
      (hFuel'Le : fuel' ≤ maxFuel') (hFLt : fuel' < qTot) (hC0'Le : c0' ≤ cnt0) (hC1'Le : c1' ≤ cnt1)
      (hTRLe : T_rem ≤ T_R) (hCRLe : c_rem ≤ c_R) (hWRLe : W_rem ≤ W_R)
      (htHLe : tH ≤ stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq_in)
      (htHRem : tH ≤ T_rem) (hcHRem : cH ≤ c_rem) (hwHRem : wH ≤ W_rem)
      (hGQLen : (BitCodec.encode gq_in).length ≤ nIO)
      (hStepNext : KiStepGameHyp (ansOut := ansOut) (clsP := clsP) w slotWords maxTime (basePC + C.handleEntryOff)
        (basePC + sub.qRetOff) (bhAnsBudgetTight S ℓ) nIO (fun _ => True) j.val p Rel_final
        mkParentReserve_sub (mkParentInv_sub maxFuel') sub.pausedInv
        (kindSubStepGame PE w nIO nMax R stepGame K_halt)) :=
    mkEnv 1 (basePC + C.handleUnitOff) (basePC + C.handleRouterOff) (basePC + C.postHandleOff) tH
      (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq_in) cH wH
      (5 + subBRem + kindRemBudget w sub.numCallers dfMax nIO fuel' (T_rem - tH) (c_rem - cH) (W_rem - wH))
      R.handleP
      (fun outBits snap' => outBits ≠ [] →
        (∃ ans, BitCodec.encode (⟨gq_in, ans⟩ : Σ q', (BhGA S ℓ).Range q') = BitCodec.encode gq_in ++ outBits) ∧
        outBits.length ≤ bhAnsBudgetTight S ℓ gq_in ∧ BhAnsWordWFSat w S ℓ gq_in ((bhGame S ℓ).decR gq_in outBits) ∧
        KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R fuel' c0' c1' (T_rem - tH) (c_rem - cH) (W_rem - wH) snap')
      (by rw [C.phaseDispPCs_length]; omega) rfl KS.hSitesHandle KS.hDfHandle
      (le_trans htHRem (le_trans hTRLe KS.hTRBank))
      (lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans htHRem hTRLe)) KS.hwTR) htHLe pHandleU pR1
      (fun c' => sub.pausedInv gq_in subCont subBRem subCtx c' ∧
        c'.data.regs (sFuel1 j) = fuel' ∧ c'.data.regs (sFuel2 j) = c0' ∧ c'.data.regs (sMode j) = c1')
      (fun ⟨hSP, hQF, hC0, hC1⟩ hR hM hF1 hF2 hMd _ =>
        ⟨sub.pausedInv_ext hSP hR hM, hF1.trans hQF, hF2.trans hC0, hMd.trans hC1⟩)
      (kindTailAfterHandle w nIO nMax R fuel' c0' c1' gq_in subCont)
      (fun kq' cont' st' caps' bRem' pCtx' c_up' K_after _ hLen hGU hPU hPauU hCU hpcU hOPU hOLU hUnpU hTU hCont =>
        hStepGameK kq' cont' st' caps' bRem'
          (.inHandle fuel' c0' c1' T_rem c_rem W_rem tH cH wH gq_in subCont subBRem subCtx pCtx')
          c_up' K_after trivial hLen hGU hPU
          ⟨hFLt, hC0'Le, hC1'Le, hTRLe, hCRLe, hWRLe, htHLe, htHRem, hcHRem, hwHRem, hGQLen, hPauU⟩
          hCU hpcU hOPU hOLU hUnpU hTU hCont)
      (fun outBits snap' caps_ki' st' caps' c_ex hFits' hPost' hGEx hPEx ⟨hSubPauEx, hQFEx, hC0Ex, hC1Ex⟩
          hCapsEx hKiEx hFitKi' hQKi' hBkEx hpcEx hALEx hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx hTimeEx => by
        dsimp only [kindTailAfterHandle, KiSimOut]
        by_cases hNil : outBits = []
        · simp only [hNil, ↓reduceIte, kiFold_pure]
          have hsBr := AutoFlatlinkStep.dnq_branch_eq_true (w := w) (maxTime := maxTime) c_ex
            (by rw [hpcEx]; exact pPostH 0 (by simp [C, kindCfg]))
            (by rw [hALEx.1, hNil, List.length_nil, hGEx.hZero]) (by omega)
          rw [hsBr.ramExec_eq]
          exact hAbort st' caps' _ ⟨hGEx.hZero, hGEx.hOne, hGEx.hW, hGEx.hMemFits, hGEx.hTouched, hGEx.hCapsFit⟩
            (hParentPres hPEx (fun _ _ => rfl) (fun _ _ => rfl)) hCapsEx rfl (by dsimp; omega)
        · simp only [hNil, ↓reduceIte]
          obtain ⟨⟨ansIn, hPairEncIn⟩, hOutLen, _, hLoop'⟩ := hPost' hNil
          have hPairEncIn' : BitCodec.encode (⟨gq_in, (bhGame S ℓ).decR gq_in outBits⟩ : Σ q', (BhGA S ℓ).Range q') =
              BitCodec.encode gq_in ++ outBits := by rw [bhGame_decR_of_pair_encode hPairEncIn]; exact hPairEncIn
          have hSh := shortAnsAt_of_pair_encode_append (ansG := bhAnsBudgetTight S ℓ) hOutLen hPairEncIn'
          have hsBr := AutoFlatlinkStep.dnq_branch_eq_false (w := w) (maxTime := maxTime) c_ex
            (by rw [hpcEx]; exact pPostH 0 (by simp [C, kindCfg]))
            (by rw [hALEx.1, hGEx.hZero]; exact fun h0 => hNil (List.eq_nil_of_length_eq_zero h0)) (by omega)
          have hsJmp := AutoFlatlinkStep.dnq_jump (w := w) (maxTime := maxTime)
            ⟨c_ex.pc + 1, c_ex.data, c_ex.time + 1, c_ex.queries, c_ex.touched⟩
            (by dsimp; rw [hpcEx]; exact pPostH 1 (by simp [C, kindCfg])) (by dsimp; omega)
          rw [(hsBr.trans hsJmp).ramExec_eq, kiFold_kindLoop_eq PE w nIO nMax R stepGame K_halt
            (subCont ((bhGame S ℓ).decR gq_in outBits)) fuel' c0' c1' (T_rem - tH) (c_rem - cH) (W_rem - wH) caps_ki' snap' st']
          exact sub.execResume hMode H_sub hCallerFitSub pSub Rel_final
            mkParentReserve_sub (mkParentInv_sub maxFuel') (hSubParentPres maxFuel')
            (kindSubStepGame PE w nIO nMax R stepGame K_halt) _ hStepNext (hHaltAll maxFuel')
            gq_in subCont subBRem subCtx ⟨(bhGame S ℓ).decR gq_in outBits, hSh⟩ outBits
            ((fuel', c0', c1', T_rem - tH, c_rem - cH, W_rem - wH, caps_ki', snap'), st') caps' _
            hPairEncIn' hOutLen
            ⟨hGEx.hZero, hGEx.hOne, hGEx.hW, hGEx.hMemFits, hGEx.hTouched, hGEx.hCapsFit⟩
            ⟨hFuel'Le, hParentPres hPEx (fun _ _ => rfl) (fun _ _ => rfl), by omega, hC0'Le, hC1'Le,
              by omega, by omega, by omega, hQKi', hFitKi', hFits', hLoop',
              hQFEx, hC0Ex, hC1Ex, hBkEx, hKiEx, hRegsEx, hMemEx⟩
            (sub.pausedInv_ext hSubPauEx (fun _ _ => rfl) (fun _ _ => rfl))
            hCapsEx rfl hALEx.1 hUnpEx (by unfold stageBank at hAPLoEx; exact hAPLoEx)
            (Or.inl (le_trans hAPHiEx hBankEnd12)) (by dsimp [mkParentReserve_sub]; omega))
  have hStepByFuel : ∀ maxFuel : ℕ,
      KiStepGameHyp (ansOut := ansOut) (clsP := clsP) w slotWords maxTime (basePC + C.handleEntryOff)
        (basePC + sub.qRetOff) (bhAnsBudgetTight S ℓ) nIO (fun _ => True) j.val p Rel_final
        mkParentReserve_sub (mkParentInv_sub maxFuel) sub.pausedInv
        (kindSubStepGame PE w nIO nMax R stepGame K_halt) := by
    have hFuel0 := stage1_handleEntry_fuel0_couples (ansOut := ansOut) (clsP := clsP) j G_geom
      pHandleE pAbEx Rel_final parentReserve parentInv hParentPres K_halt hExit
    intro maxFuel; induction maxFuel with
    | zero =>
        intro gq subCont ⟨⟨fuel, c0, c1, T_rem, c_rem, W_rem, caps_ki, snap⟩, st_e⟩ caps
          subBRem subCtx c_up K_sub _ _ hGUp ⟨hF0, hPUp, _, _, _, _, _, _, _, _, _, _, hQFUp, _, _, _, _, _, _⟩
          _ hCapsUp hpcUp _ _ _ hTimeUp _
        obtain rfl : fuel = 0 := by omega
        dsimp only [mkParentReserve_sub, kindSubStepGame] at hTimeUp ⊢
        exact hFuel0 st_e caps c_up hGUp hPUp hCapsUp hpcUp hQFUp (by unfold kindRemBudget at hTimeUp; omega)
    | succ maxFuel' ih =>
        intro gq subCont ⟨⟨fuel, c0, c1, T_rem, c_rem, W_rem, caps_ki, snap⟩, st_e⟩ caps
          subBRem subCtx c_up K_sub _ hGQLen hGUp
          ⟨hFMax, hPUp, hFLe, hC0Le, hC1Le, hTRLe, hCRLe, hWRLe, hQKiLe, hFitKi, hFitsS, hLoop,
           hQFUp, hC0Up, hC1Up, hBkUp, hKiUp, hRegsUp, hMemUp⟩
          hSubPau hCapsUp hpcUp hOPUp hOLUp hUnpUp hTimeUp _
        dsimp only [mkParentReserve_sub] at hTimeUp
        cases fuel with
        | zero =>
            dsimp only [kindSubStepGame]
            exact hFuel0 st_e caps c_up hGUp hPUp hCapsUp hpcUp hQFUp (by unfold kindRemBudget at hTimeUp; omega)
        | succ fuel' =>
            have hHE := stage1HandleEntry_succ_exec (spec := spec_out) (maxTime := maxTime) (fuel' := fuel')
              (c0 := c0) (c1 := c1) j G_geom pHandleE (decide (bhQueryKind gq = 1)) (BitCodec.encode gq)
              c_up hpcUp hGUp hQFUp hC0Up hC1Up
              (by have h := KS.hQFit; unfold Fits at h ⊢; omega)
              (by have h := KS.hC0Fit; unfold Fits at h ⊢; omega)
              (by have h := KS.hC1Fit; unfold Fits at h ⊢; omega)
              hOPUp hOLUp hUnpUp (by rw [decide_eq_true_iff]; exact bhQueryKind_mask_iff hw12 gq hUnpUp)
              (by have h := KS.hFitIn; unfold Fits at h ⊢; omega) (le_trans (wordsFor_mono w hGQLen) KS.hSlotIn)
              (by have hF1 : nIO + 21 * w + 160 ≤ (fuel' + 1) * (nIO + 21 * w + 160) := by
                    rw [Nat.add_mul, Nat.one_mul]; omega
                  unfold kindRemBudget at hTimeUp; clear * - hTimeUp hGQLen hF1; omega)
            dsimp only [kindSubStepGame, KiSimOut]; simp only [hGQLen, ↓reduceIte]
            by_cases hCntZ : (if bhQueryKind gq = 1 then c1 else c0) = 0
            · have hOkF : (if decide (bhQueryKind gq = 1) then decide (0 < c1) else decide (0 < c0)) = false := by
                by_cases hk : bhQueryKind gq = 1 <;> simp [hk] at hCntZ ⊢ <;> omega
              simp only [hOkF, Bool.false_eq_true, ↓reduceIte] at hHE
              obtain ⟨c_ab, hsAb, hGAb, hpcAb, hMemAb, htAb, hAboveAb, hCapsAb⟩ := hHE
              simp only [hCntZ, ↓reduceIte]; rw [hsAb]
              exact hAbort st_e caps c_ab hGAb (hParentPres hPUp hAboveAb (fun _ _ => by rw [hMemAb]))
                (fun cls => (hCapsAb cls).trans (hCapsUp cls)) hpcAb (by unfold kindRemBudget at hTimeUp; omega)
            · have hOkT : (if decide (bhQueryKind gq = 1) then decide (0 < c1) else decide (0 < c0)) = true := by
                by_cases hk : bhQueryKind gq = 1 <;> simp [hk] at hCntZ ⊢ <;> omega
              simp only [hOkT, ↓reduceIte] at hHE
              obtain ⟨c_hl, hsHL, hGHL, hpcHL, hQFHL, hC0HL, hC1HL, htHL, hMemInHL, hMemOutHL,
                hAboveHL, hBelowHL, hCapsHL, hFRHL⟩ := hHE
              simp only [hCntZ, ↓reduceIte]
              have hPos : if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0 := by
                by_cases hk : bhQueryKind gq = 1 <;> simp [hk] at hCntZ ⊢ <;> omega
              obtain ⟨tH, cH, wH, htHLe, htHRem, hcHRem, hwHRem, hHH, hCH, hCntH, hWH⟩ := hLoop.2 gq hGQLen hPos
              let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
              let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
              have hCSplit := hMulSplit hcHRem
              have hFuelSplit : (fuel' + 1) * (nIO + 21 * w + 160) =
                  fuel' * (nIO + 21 * w + 160) + (nIO + 21 * w + 160) := by rw [Nat.add_mul, Nat.one_mul]
              rw [hsHL]
              refine kiKindPhase_exec
                (mkHandleEnv maxFuel' fuel' c0' c1' T_rem c_rem W_rem tH cH wH gq subCont subBRem subCtx
                  (by omega) (by omega) (by dsimp [c0']; split_ifs <;> omega)
                  (by dsimp [c1']; split_ifs <;> omega) hTRLe hCRLe hWRLe htHLe htHRem hcHRem hwHRem hGQLen ih)
                KS.hnMax20 hFitsS (ramPhaseHaltsStepAt_of_memOK_lt_bank KS.hSRBank (fun _ _ _ h => h) hHH)
                hCH hCntH hWH hQKiLe hFitKi hGHL
                (hParentPres hPUp hAboveHL (fun addr hM => hMemOutHL addr (isSavedMemAbove_succ_not_stageBank j hM)))
                ⟨sub.pausedInv_ext hSubPau hBelowHL (fun addr hM => hMemOutHL addr (isSavedMemBelow_not_stageBank j le_rfl hM)),
                  hQFHL, by rw [hC0HL]; by_cases hk : bhQueryKind gq = 1 <;> simp [c0', hk],
                  by rw [hC1HL]; by_cases hk : bhQueryKind gq = 1 <;> simp [c1', hk]⟩
                (fun cls => (hCapsHL cls).trans (hCapsUp cls))
                (fun k => (hFRHL ⟨128 + 256 * j.val + 200 + k.val, by unfold rChain; omega⟩
                    (by kik_ne) (by kik_ne) (by kik_ne)).trans (hKiUp k))
                ((hFRHL ⟨16 + 12 * j.val + 8, by unfold rChain; omega⟩
                    (by kik_ne) (by kik_ne) (by kik_ne)).trans hBkUp)
                (by dsimp only [mkHandleEnv, mkEnv, Stage1AbortCfg.handleUnitOff]; omega)
                (fun idx => by have := idx.isLt; exact (hFRHL (embStage j hr256 idx)
                    (by kik_ne) (by kik_ne) (by kik_ne)).trans (hRegsUp idx))
                (memStart_writeWords_stageBank j _ hMemInHL hMemUp)
                (by dsimp only [mkHandleEnv, mkEnv]; unfold kindRemBudget at hTimeUp ⊢; unfold kiPhaseOwnBudget
                    clear * - hTimeUp htHL hGQLen htHRem hwHRem hCSplit hFuelSplit; omega)
  let mkInitEnv (tI cI wI : ℕ) (htILe : tI ≤ R.tInit) (htIRem : tI ≤ T_R)
      (hcIRem : cI ≤ c_R) (hwIRem : wI ≤ W_R) :=
    mkEnv 0 (basePC + C.initUnitOff) (basePC + C.initRouterOff) (basePC + C.passAOff) tI R.tInit cI wI
      (1 + sub.timeBudget + kindRemBudget w sub.numCallers dfMax nIO qTot (T_R - tI) (c_R - cI) (W_R - wI))
      R.initP
      (fun _ snap₀ => KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R qTot cnt0 cnt1 (T_R - tI) (c_R - cI) (W_R - wI) snap₀)
      (by rw [C.phaseDispPCs_length]; omega) rfl KS.hSitesInit KS.hDfInit
      (le_trans htIRem KS.hTRBank) (lt_of_le_of_lt (Nat.mul_le_mul_left w htIRem) KS.hwTR) htILe pInitU pR0
      (fun c' => InitBelow w initP0 j.val c' ∧ c'.data.regs (sFuel1 j) = qTot ∧
        c'.data.regs (sFuel2 j) = cnt0 ∧ c'.data.regs (sMode j) = cnt1)
      (stage1InitLocalPres j KS.hInitP0Pres)
      (kindTailAfterInit w nIO nMax R qTot cnt0 cnt1 (sub.comp ()))
      (fun kq' cont' st' caps' bRem' pCtx' c_up K_after _ hLen hGU hPU hPauU hCU hpcU hOPU hOLU hUnpU hTU hCont =>
        hStepGameK kq' cont' st' caps' bRem' (.inInit tI cI wI pCtx') c_up K_after trivial hLen hGU hPU
          ⟨htILe, htIRem, hcIRem, hwIRem, hPauU⟩ hCU hpcU hOPU hOLU hUnpU hTU hCont)
      (fun aBits snap₀ caps_ki₀ st₁ caps' c_pa hFits₀ hLoop₀ hGPa hPPa ⟨hInitPa, hQFPa, hC0Pa, hC1Pa⟩
          hCapsPa hKiPa hFitKi₀ hQKi₀ hBankPa hpcPa _ _ _ _ hRegsPa hMemPa hTimePa => by
        have hsJmp := AutoFlatlinkStep.dnq_jump (w := w) (maxTime := maxTime) c_pa
          (by rw [hpcPa]; exact pPassA 0 (by simp)) (by omega)
        dsimp only [kindTailAfterInit, KiSimOut]
        rw [hsJmp.ramExec_eq, kiFold_kindLoop_eq PE w nIO nMax R stepGame K_halt (sub.comp ()) qTot cnt0 cnt1
          (T_R - tI) (c_R - cI) (W_R - wI) caps_ki₀ snap₀ st₁]
        exact sub.execStart hMode H_sub hCallerFitSub pSub Rel_final
          mkParentReserve_sub (mkParentInv_sub qTot) (hSubParentPres qTot)
          (kindSubStepGame PE w nIO nMax R stepGame K_halt) _ (hStepByFuel qTot) (hHaltAll qTot)
          () ((qTot, cnt0, cnt1, T_R - tI, c_R - cI, W_R - wI, caps_ki₀, snap₀), st₁) caps' _
          ⟨hGPa.hZero, hGPa.hOne, hGPa.hW, hGPa.hMemFits, hGPa.hTouched, hGPa.hCapsFit⟩
          hInitPa ⟨le_rfl, hParentPres hPPa (fun _ _ => rfl) (fun _ _ => rfl), le_rfl, le_rfl, le_rfl,
            Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _, hQKi₀, hFitKi₀, hFits₀, hLoop₀,
            hQFPa, hC0Pa, hC1Pa, hBankPa, hKiPa, hRegsPa, hMemPa⟩
          hCapsPa rfl (by rw [KS.hSubAInLen]; simp [unpackWords, BitCodec.encode])
          (by dsimp [mkParentReserve_sub]; omega))
  refine ⟨fun _ st₀ caps c_in hGIn hInitBelow hPIn hCapsIn hpcIn _ hTimeIn => ?_,
          fun kq cont bRem ctx ans ansBits st₀ caps cRet hPairEnc hAnsBitsLe hGRet hPRet hPaused
            hCapsRet hpcRet hALRet hUnpRet _ hAnsLoc hTimeRet => ?_⟩
  · dsimp only [kindCfg] at hInitBelow hpcIn
    obtain ⟨c4, hs4, hG4, hpc4, hMem4, _, ht4, hQF4, hC04, hC14, hBk4, hFr4⟩ :=
      setCtrl4_exec (spec := spec_out) (maxTime := maxTime) j pSetCtrl c_in hpcIn hGIn
        KS.hQFit KS.hC0Fit KS.hC1Fit (stage1_bankFit j G_geom) (by omega)
    obtain ⟨c_ki, hsKI, hGKI, hpcKI, hKiInit, hMemKI, _, htKI, hFrKI⟩ :=
      kiCap5InitCode_exec (spec := spec_out) (maxTime := maxTime) j initCaps KS.hFitCaps pCap5Init c4 hpc4 hG4 (by omega)
    have hSB : stageInStepBound w (.constBits []) = 4 := by simp [stageInStepBound, packBits_nil]
    obtain ⟨c_si, hsSI, hGSi, hpcSi, htSi, hAboveSi, hMemAboveSi, hLocSi, hCapsSi, hBkSi, hFRSi, hMemBankSi⟩ :=
      stage1EntryStageIn_exec (spec := spec_out) (maxTime := maxTime) j G_geom KS.hInitP0Pres
        (by simpa [C, kindCfg] using pStgIn) c_in c_ki (by dsimp [C, kindCfg] at hpcKI ⊢; omega)
        hGKI hInitBelow (by rw [hMemKI, hMem4])
        ((hFrKI _ (fun k => by kik_ne)).trans hQF4) ((hFrKI _ (fun k => by kik_ne)).trans hC04)
        ((hFrKI _ (fun k => by kik_ne)).trans hC14) ((hFrKI _ (fun k => by kik_ne)).trans hBk4)
        (fun rg hS => (hFrKI rg (fun k => kiSavedAbove_succ_ne_kiCapReg j k hS)).trans
          (hFr4 rg (ki_savedAbove_ne_sFuel1 hS) (ki_savedAbove_ne_sFuel2 hS)
            (ki_savedAbove_ne_sMode hS) (ki_savedAbove_ne_sBank hS)))
        (fun rg hB => (hFrKI rg (fun k => isSavedBelow_ne_kiCapReg j k hB)).trans
          (hFr4 rg (ki_savedBelow_ne_sFuel1 hB) (ki_savedBelow_ne_sFuel2 hB)
            (ki_savedBelow_ne_sMode hB) (ki_savedBelow_ne_sBank hB)))
        (fun cls => (hFrKI (capReg cls) (fun _ => capReg_ne_fR cls _)).trans
          (hFr4 (capReg cls) (capReg_ne_fR cls _) (capReg_ne_fR cls _)
            (capReg_ne_fR cls _) (capReg_ne_fR cls _)))
        (by rw [hSB]; omega)
    obtain ⟨tI, cI, wI, htILe, htIRem, hcIRem, hwIRem, hHI, hCI, hCntI, hWI⟩ := KS.hChain
    rw [show BitCodec.encode () = ([] : List Bool) from rfl] at hHI hCI hCntI hWI
    have hCSplit := hMulSplit hcIRem
    dsimp only [KiSimOut]; rw [hs4, hsKI, hsSI, kiKindEval_eq_init]
    exact kiKindPhase_exec (mkInitEnv tI cI wI htILe htIRem hcIRem hwIRem) KS.hnMax20
      (ramDataFits_empty w R.r) (ramPhaseHaltsStepAt_of_memOK_lt_bank KS.hSRBank (fun _ _ _ h => h) hHI)
      hCI hCntI hWI le_rfl KS.hFitCaps hGSi (hParentPres hPIn hAboveSi hMemAboveSi) hLocSi
      (fun cls => (hCapsSi cls).trans (hCapsIn cls))
      (fun k => (hFRSi ⟨128 + 256 * j.val + 200 + k.val, by unfold rChain; omega⟩).trans (hKiInit k))
      hBkSi (by dsimp only [mkInitEnv, mkEnv, Stage1AbortCfg.initUnitOff, C, kindCfg] at hpcSi ⊢; omega)
      (fun idx => by
        have := idx.isLt
        exact (hFRSi (embStage j hr256 idx)).trans
          ((hFrKI (fR (embStage j hr256 idx)) (fun k => (kiCapReg_ne_embStage j hr₀ k idx).symm)).trans
            ((hFr4 (fR (embStage j hr256 idx)) (by kik_ne) (by kik_ne) (by kik_ne) (by kik_ne)).trans
              (hInitBelow.2.2 (embStage j hr256 idx) (by dsimp [embStage]; omega) (by dsimp [embStage]; omega)))))
      hMemBankSi
      (by dsimp only [mkInitEnv, mkEnv]; rw [hSB] at htSi; unfold kindRemBudget at hTimeIn ⊢; unfold kiPhaseOwnBudget
          clear * - hTimeIn ht4 htKI htSi htIRem hwIRem hCSplit; omega)
  · cases ctx with
    | inInit tI cI wI pCtx =>
        obtain ⟨htILe, htIRem, hcIRem, hwIRem, hP'⟩ := hPaused
        exact kiKindPhase_resume (mkInitEnv tI cI wI htILe htIRem hcIRem hwIRem)
          hPairEnc hAnsBitsLe hGRet hPRet hP' hCapsRet (by dsimp only [mkInitEnv, mkEnv]; omega)
          hALRet hUnpRet hAnsLoc hTimeRet
    | inHandle fuel' c0' c1' T_rem c_rem W_rem tH cH wH gq_in subCont subBRem subCtx pCtx =>
        obtain ⟨hFLt, hC0Le, hC1Le, hTRLe, hCRLe, hWRLe, htHLe, htHRem, hcHRem, hwHRem, hGQLen, hP'⟩ := hPaused
        exact kiKindPhase_resume
          (mkHandleEnv fuel' fuel' c0' c1' T_rem c_rem W_rem tH cH wH gq_in subCont subBRem subCtx
            le_rfl hFLt hC0Le hC1Le hTRLe hCRLe hWRLe htHLe htHRem hcHRem hwHRem hGQLen (hStepByFuel fuel'))
          hPairEnc hAnsBitsLe hGRet hPRet hP' hCapsRet (by dsimp only [mkHandleEnv, mkEnv]; omega)
          hALRet hUnpRet hAnsLoc hTimeRet
    | inFin tF cF wF pCtx =>
        obtain ⟨htFLe, htFRem, hcFRem, hwFRem, hP'⟩ := hPaused
        exact kiKindPhase_resume (mkFinEnv tF cF wF htFLe htFRem hcFRem hwFRem)
          hPairEnc hAnsBitsLe hGRet hPRet hP' hCapsRet (by dsimp only [mkFinEnv, mkEnv]; omega)
          hALRet hUnpRet hAnsLoc hTimeRet

set_option maxHeartbeats 500000 in
set_option maxRecDepth 2048 in
private def kiInner_step1_kind {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R : ℕ) (initCaps : KiCaps)
    (sub : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) nIO (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 3 < immCapC) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 160)
    (KS : KiStep1KindSpec PE j G_geom nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R initCaps sub R hr₀) :
    KiInnerSub (G := keyIndSpec S) PE (fun _ => nMax) nMax (fun _ => True) Unit r_A w slotWords
      initP0 (j.val + 1) :=
  have hPow195 : 2 ^ w < immCapC := by
    unfold immCapC; exact Nat.pow_lt_pow_right (by decide) (by have := G_geom.hw_hi; omega)
  have hNMaxSm : nMax + 1 < immCapC :=
    lt_trans (by have h := KS.hFitTotOut; unfold Fits at h; omega) hPow195
  have hR0 : RegSmall (regZero (r_R := rChain) (r_A := r_A)) = true := rfl
  have hR11 : RegSmall (regALen (r_R := rChain) (r_A := r_A)) = true := rfl
  (kindCfg w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers sub.mkCode
    R hr₀ qTot cnt0 cnt1 nMax initCaps).mkKiInnerSub (fun _ => nMax) nMax G_geom sub
    ⟨rfl, rfl, rfl, rfl, rfl⟩ hSubCallers
    (lt_trans KS.hQFit hPow195) (lt_trans KS.hC0Fit hPow195) (lt_trans KS.hC1Fit hPow195)
    (kiCap5InitCode_length j initCaps) (fun _ => kiCap5InitCode_progAllowed j initCaps)
    (kiCap5InitCode_progSmallC j initCaps fun k => lt_trans (KS.hFitCaps k) hPow195)
    (fun _ _ => rfl) (fun _ _ _ hAb hRet => by simp [kindCfg, ProgAllowed, InstrAllowed, hAb, hRet])
    (fun _ _ hAb hRet => by simp [kindCfg, ProgSmallC, InstrSmallC, hAb, hRet, hR0, hR11])
    (fun _ _ _ => kiCap5GuardCode_length j nMax _ _ _)
    (fun _ _ _ _ hG hAb hRb => kiCap5GuardCode_progAllowed j nMax _ _ _ hAb hRb
      (hG _ (by omega)) (hG _ (by omega)) (hG _ (by omega)))
    (fun _ _ _ hG hAb hRb => kiCap5GuardCode_progSmallC j nMax _ _ _ hNMaxSm hG hAb hRb)
    150000 (by dsimp [kindCfg]; decide)
    (kiKindEval w nIO nMax R qTot cnt0 cnt1 initCaps (sub.comp ()))
    (kiKindEval_allGameQueriesShortWhere (fun _ => nMax) w nIO nMax R qTot cnt0 cnt1 initCaps (sub.comp ()))
    (sub.timeBudget + kindRemBudget w sub.numCallers dfMax nIO qTot T_R c_R W_R +
      initCaps 0 * kiGameQueryGlue w dfMax nMax + 150)
    (KindPausedCtx (ℓ := ℓ) (Pt := Pt) (S := S) R.r sub.PausedCtx)
    (kindPausedInv j nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R initCaps sub R hr₀)
    (fun {kq cont bRem ctx c₁ c₂} hP hReg hMem => by
      dsimp only [kindPausedInv] at hP ⊢
      cases ctx with
      | inInit _ _ _ _ =>
          obtain ⟨h1, h2, h3, h4, hP'⟩ := hP
          exact ⟨h1, h2, h3, h4, kiKindPhasePaused_ext KS.hSlotOut (stage1InitLocalPres j KS.hInitP0Pres) hP' hReg hMem⟩
      | inHandle _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hP'⟩ := hP
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, kiKindPhasePaused_ext KS.hSlotOut
            (fun ⟨hSP, hQF, hC0, hC1⟩ hR hM hF1 hF2 hMd _ =>
              ⟨sub.pausedInv_ext hSP hR hM, hF1.trans hQF, hF2.trans hC0, hMd.trans hC1⟩) hP' hReg hMem⟩
      | inFin _ _ _ _ =>
          obtain ⟨h1, h2, h3, h4, hP'⟩ := hP
          exact ⟨h1, h2, h3, h4, kiKindPhasePaused_ext KS.hSlotOut (fun _ _ _ _ _ _ _ => trivial) hP' hReg hMem⟩)
    (fun {kq cont bRem ctx c} hP => by
      dsimp only [kindPausedInv] at hP
      cases ctx with
      | inInit tI cI wI pCtx =>
          obtain ⟨_, htI, hcI, hwI, hP'⟩ := hP
          have hLe := kiKindPhasePaused_bRem_le hP'
          have hCSplit : cI * (180 + 2 * (sub.numCallers + 6) + 2 * dfMax) +
              (c_R - cI) * (180 + 2 * (sub.numCallers + 6) + 2 * dfMax) =
              c_R * (180 + 2 * (sub.numCallers + 6) + 2 * dfMax) := by rw [← Nat.add_mul, Nat.add_sub_cancel' hcI]
          unfold kiPhaseOwnBudget kindRemBudget at hLe; unfold kindRemBudget; omega
      | inHandle fuel' _ _ T_rem c_rem W_rem tH cH wH _ _ subBRem _ _ =>
          obtain ⟨hFLt, _, _, hTRLe, hCRLe, hWRLe, _, htH, hcH, hwH, _, hP'⟩ := hP
          have hLe := kiKindPhasePaused_bRem_le hP'
          have hSubLe : subBRem ≤ sub.timeBudget := sub.pausedBRem_le hP'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1
          have hCSplit : cH * (180 + 2 * (sub.numCallers + 6) + 2 * dfMax) +
              (c_rem - cH) * (180 + 2 * (sub.numCallers + 6) + 2 * dfMax) ≤
              c_R * (180 + 2 * (sub.numCallers + 6) + 2 * dfMax) := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' hcH]; exact Nat.mul_le_mul_right _ hCRLe
          have hFLe : (fuel' + 1) * (nIO + 21 * w + 160) ≤ qTot * (nIO + 21 * w + 160) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hFLe
          unfold kiPhaseOwnBudget kindRemBudget at hLe; unfold kindRemBudget; omega
      | inFin tF cF wF _ =>
          obtain ⟨_, htF, hcF, hwF, hP'⟩ := hP
          have hLe := kiKindPhasePaused_bRem_le hP'
          have hCLe := Nat.mul_le_mul_right (180 + 2 * (sub.numCallers + 6) + 2 * dfMax) hcF
          unfold kiPhaseOwnBudget at hLe; unfold kindRemBudget; omega)
    (fun {kq cont bRem ctx c} hP a ha => by
      dsimp only [kindPausedInv] at hP
      cases ctx with
      | inInit _ _ _ pCtx =>
          obtain ⟨_, _, _, _, hP'⟩ := hP
          obtain ⟨_, _, _, _, hContEq⟩ := hP'.2.2.2.2.2.2.2.2.2.2.2.1 ⟨a, ha⟩
          rw [hContEq]
          exact kiFilterTree_allGameQueriesShortWhere (fun _ => nMax) nMax false _ pCtx.capsKi _
            fun _ caps' => kindLoopTree_short w nIO nMax R qTot cnt0 cnt1 _ caps' (sub.comp ())
      | inHandle fuel' c0' c1' _ _ _ _ _ _ _ _ _ _ pCtx =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hP'⟩ := hP
          obtain ⟨_, _, _, _, hContEq⟩ := hP'.2.2.2.2.2.2.2.2.2.2.2.1 ⟨a, ha⟩
          rw [hContEq]
          refine kiFilterTree_allGameQueriesShortWhere (fun _ => nMax) nMax false _ pCtx.capsKi _ fun o caps' => ?_
          dsimp only [kindTailAfterHandle]; split_ifs
          · simp [AllGameQueriesShortWhere]
          · exact kindLoopTree_short w nIO nMax R fuel' c0' c1' _ caps' _
      | inFin _ _ _ pCtx =>
          obtain ⟨_, _, _, _, hP'⟩ := hP
          obtain ⟨_, _, _, _, hContEq⟩ := hP'.2.2.2.2.2.2.2.2.2.2.2.1 ⟨a, ha⟩
          rw [hContEq]
          exact kiFilterTree_allGameQueriesShortWhere (fun _ => nMax) nMax false _ pCtx.capsKi _
            fun _ _ => by simp [kindTailFin, AllGameQueriesShortWhere])
    (kiInner_step1_kind_exec j G_geom nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R initCaps sub R hr₀ KS)

end WithKindSpec

end GenericKindStep

/-! ## §2. Concrete Composition `#66` (`haltedKindWideTransducer`) Instantiation -/

section ConcreteHaltedKind

private theorem shortAnsNonemptyAt_mprim_keyInd_of_ge {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {n : ℕ} (hnMin : ramWireMin ≤ n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    ShortAnsNonemptyAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => n)) := fun q => by
  rcases q with mpq | kq
  · obtain ⟨a, ha⟩ := mprim_shortAns_nonempty ℓ Pt hPt MP hP hSpqr mpq
    exact ⟨a, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => n) mpq a).2 ha⟩
  · exact ⟨KeyIndResponse.noneResp,
      (shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => n) kq _).2
        (keyIndResponse_shortAns_of_nominal S hnMin kq .noneResp trivial).1⟩

private theorem ramTime_mono_c {c₁ c₂ q n : ℕ} (hc : c₁ ≤ c₂) :
    ramTime c₁ q n ≤ ramTime c₂ q n := by
  unfold ramTime ramTimeK ramQueryIOK ramTime0; omega

set_option maxRecDepth 2048 in
/-- Concrete Stage-2 Composition `#66` (`kindRed`) Coroutine (`kiInner_haltedKind`). -/
theorem kiInner_haltedKind {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (hLaw : LawfulBitCodec Pt)
    (hPtWidth : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (hSess : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n : ℕ) (hWin : RAMWordWindow w) (hnMin : modelWireMin ≤ n) (hnMax : n ≤ 2 ^ 20)
    (hW : RAMWidthOK w
      (16 * (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) +
        sessionIOBound ℓ qep n + 2 + (keyIndReductionBudget S qStart b).q_total))
      (sessionIOBound ℓ qep n))
    {r_A slotWords : ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ}, initP0 m₁ r₁ →
      (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) → (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂)
    (g_sub : MpBhComp ℓ Pt S Bool)
    (subCodeB subBitsB subTimeB subCallB : ℕ) (hSubCallLe3 : subCallB ≤ 3)
    (hSubOf : ∀ {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
      [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
      {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
      (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP),
      ∃ sub : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) (sessionIOBound ℓ qep n)
          (fun _ => True) Unit r_A w slotWords initP0 j.val,
        sub.comp () = g_sub ∧ sub.aInLen = 0 ∧ sub.numCallers = subCallB ∧
        sub.codeLen ≤ subCodeB ∧ sub.instrBitsBound ≤ subBitsB ∧ sub.timeBudget ≤ subTimeB)
    (hZeroSub : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) g_sub)
      (fun q => q matches .inr (.inl _)) 0)
    (hSlotIO : wordsFor w (sessionIOBound ℓ qep n) ≤ slotWords)
    (B_A : BhComp S ℓ Bool) (hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs)
    (hFitIOBA : AllGameQueriesFit (sessionIOBound ℓ qep n) B_A)
    (hFitKiBA : AllBhKiQueriesFit S ℓ n B_A)
    (hDeqBA : deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ)
      B_A (simulateQ (simMPrimAdv ℓ Pt ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ (BhGA S ℓ)) g_sub)) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let b_ki := keyIndReductionBudget S qStart b
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    ∃ (c_R_exec : ℕ) (g_kind : MpKIComp ℓ Pt S Bool),
      c_R_exec ≤ c_min ∧
      QueryBounded (⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind⟩ : KeyIndAdversary S) b_ki ∧
      AllQueriesFit n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind) ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => n))) g_kind)
        (fun q => q matches .inr (.inl _)) c_R_exec ∧
      _root_.SignalPqxdh.KeyInd1KeyRoAdvantage S MP.P
          ⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind⟩ =
        _root_.SignalPqxdh.KeyInd1KeyRoAdvantage S MP.P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ ∧
      ∀ {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
        [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
        {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
        (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP),
        ∃ sub_kind : KiInnerSub (G := keyIndSpec S) PE (fun _ => n) n (fun _ => True)
            Unit r_A w slotWords initP0 (j.val + 1),
          sub_kind.comp () = g_kind ∧ sub_kind.aInLen = 0 ∧ sub_kind.numCallers = subCallB + 3 ∧
          sub_kind.codeLen ≤ subCodeB + 14500000 ∧ sub_kind.instrBitsBound ≤ subBitsB + 331000000 ∧
          sub_kind.timeBudget ≤ subTimeB + 3 * (4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min) +
            qTot * (nIO + 21 * w + 160) + b_ki.q_total * kiGameQueryGlue w 7 n + 300 := by
  intro nIO qDR qInst qTot c_min MP b_ki Re
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEq⟩ := hPtWidth; intro p; rw [hEq p]; exact hk
  let M_addr := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
    modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 + b_ki.q_total
  have hWVal : (16 * M_addr + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
      (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).1 (Nat.lt_of_succ_le hW)
  have hW_bundle : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO :=
    le_trans (Nat.add_le_add_right (Nat.log_mono_right (b := 2)
      (Nat.mul_le_mul_right (w + 1) (by dsimp only [nIO]; omega))) 1) hW
  have hPow := G_geom.pow_eq; have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hMAddrBank : M_addr ≤ bankSz w := by
    have : 16 * M_addr < (16 * M_addr + nIO + 1) * (w + 1) :=
      lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have hWMAddr : w * M_addr < 2 ^ w := by
    have : w * M_addr < (16 * M_addr + nIO + 1) * (w + 1) :=
      calc w * M_addr ≤ M_addr * (w + 1) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        _ < (16 * M_addr + nIO + 1) * (w + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have hFitIO : Fits w nIO := by unfold Fits; dsimp [M_addr] at hMAddrBank; omega
  have hFitN2 : Fits w (2 * n + 1) := by unfold Fits; omega
  have hBufN2 : wordsFor w (2 * n) ≤ bankSz w := by
    have := wordsFor_le_self w (2 * n)
    have : 2 ^ 60 ≤ bankSz w := Nat.pow_le_pow_right (by decide) (by have := hWin.1; omega)
    omega
  have hFitKiQTot : Fits w b_ki.q_total := by unfold Fits; dsimp [M_addr] at hMAddrBank; omega
  have hMinLe : ramTime c_min qTot nIO ≤ modelRAMTime S ℓ qep b qStart qs nIO :=
    ramTime_mono_c (Nat.min_le_left _ _)
  have hFitQTot : Fits w qTot := by
    have hQTotLe : qTot ≤ ramTime c_min qTot nIO := by
      have : qTot + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_right _ (by omega)
      unfold ramTime ramTimeK ramQueryIOK ramTime0; omega
    unfold Fits; dsimp [M_addr] at hMAddrBank; omega
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtWidth
  have hObl := @kindP6Obligations_spec17 Pt _ _ _ _ _ S ℓ MP qep w n hWin b qStart qs
    hLaw hPtWidth hS hW_bundle hSess.plain_bound
  let res := haltedKindResidualWide17_of_obligations S ℓ MP qep w n hWin b qStart qs twoOps
    hLaw hPtWidth hS hW_bundle hObl
  have hrc := haltedKindResidualWide17_of_obligations_rc S ℓ MP qep w n hWin b qStart qs twoOps
    hLaw hPtWidth hS hW_bundle hObl
  obtain ⟨S_R, T_R_exec, c_R_exec, W_R_exec, _, hSR, hcExec, hBudExec, hChain0, hObs0, hB⟩ :=
    haltedKindWideTransducer_bundle S ℓ hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh
      hP hSpqr hSess b qStart qs hqs w n hWin hnMin hW_bundle qcs res
  obtain ⟨hRelocBits, hLenTot, hQSI, hQSH, hQSF, hDfI, hDfH, hDfF⟩ :=
    haltedKindWideTransducer_relocBitsTight_le S ℓ MP qep w n hWin hLaw hPtWidth b qStart qs
      hW_bundle res hrc
  let R_kind := haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res
  have hr160 : R_kind.r ≤ 160 := by
    have h1 : R_kind.r = (haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res).r := by
      unfold R_kind haltedKindWideTransducer zeroStepAtZero; split <;> rfl
    rw [h1]; change numRegs ≤ 160; decide
  have hSRBank : S_R ≤ bankSz w := le_trans hSR (by dsimp only [M_addr, nIO] at hMAddrBank ⊢; omega)
  have hTExecLeM : T_R_exec ≤ 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) := by
    have hMinLe2 : ramTime c_min qTot nIO ≤ modelRAMTimeByKind S ℓ qep b qStart qs nIO :=
      ramTime_mono_c (Nat.min_le_right _ _)
    have hCLeRam : 2 ^ 16 * c_min ≤ ramTime c_min qTot nIO := by
      unfold ramTime ramTimeK ramQueryIOK ramTime0; omega
    have hBud' : 2 * T_R_exec + 12 * W_R_exec + 128 * c_R_exec ≤
        4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min := hBudExec
    clear * - hBud' hMinLe hMinLe2 hCLeRam; omega
  have hTRBank : T_R_exec ≤ bankSz w := le_trans hTExecLeM (by dsimp [M_addr] at hMAddrBank; omega)
  have hwTR : w * T_R_exec < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans hTExecLeM (by dsimp [M_addr]; omega))) hWMAddr
  obtain ⟨oa_resamp, hQB_res, hFit_res, hEq_res, hDeqRe⟩ := hB B_A hBh hFitIOBA hFitKiBA
  let cnt := bhKindCounts b qStart qDR; let initCaps := kiInitCaps S b_ki
  let g_kind := kiKindEval w nIO n R_kind qTot (cnt 0) (cnt 1) initCaps g_sub
  have hQBFit := kiKindEval_queryBounded_and_fit MP b_ki w nIO n R_kind qTot (cnt 0) (cnt 1) g_sub
  have hMPrimQB := kiKindEval_mprim_bound (nMax := n) (fun _ => hnMax)
    (shortAnsNonemptyAt_mprim_keyInd_of_ge (by unfold modelWireMin at hnMin; unfold ramWireMin; omega)
      hPt MP hP hSpqr)
    hChain0 initCaps g_sub (by convert hZeroSub; rename_i q; rcases q with _ | (_ | _) <;> rfl)
  have hAdvEq := kiKindEval_adv_eq MP hP b_ki hObs0 g_sub
    (by convert hZeroSub; rename_i q; rcases q with _ | (_ | _) <;> rfl) B_A hBh hFitIOBA hDeqBA
    oa_resamp (Re.kindRed.eval (fun _ => B_A) ()) hQB_res hFit_res hEq_res hDeqRe
  refine ⟨c_R_exec, g_kind, hcExec, hQBFit.1, hQBFit.2,
    by convert hMPrimQB; rename_i q; rcases q with _ | (_ | _) <;> rfl, hAdvEq, fun PE => ?_⟩
  obtain ⟨sub, hSubComp, hSubAIn, hSubNum, hSubCode, hSubBits, hSubTime⟩ := hSubOf PE
  have hNLeIO : n ≤ nIO := by dsimp [nIO, sessionIOBound]; omega
  have hFitCnt : ∀ i : Fin 2, Fits w (cnt i) := fun i => by
    have : cnt i ≤ qTot := by fin_cases i <;> dsimp [cnt, bhKindCounts, qTot, qDR] <;> omega
    unfold Fits at hFitQTot ⊢; omega
  have hKS : KiStep1KindSpec PE j G_geom nIO n 7 qTot (cnt 0) (cnt 1) S_R T_R_exec c_R_exec W_R_exec
      initCaps sub R_kind hr160 :=
    { hLawOut := lawful_keyIndQuery S, hNE_mp := mprim_shortAns_nonempty ℓ Pt hPt MP hP hSpqr
      hSubAInLen := hSubAIn, hInitP0Pres, hChain := hChain0, hSRBank, hTRBank, hwTR
      hSitesInit := lt_of_le_of_lt hQSI (lt_of_lt_of_le (by decide) hPow64)
      hSitesHandle := lt_of_le_of_lt hQSH (lt_of_lt_of_le (by decide) hPow64)
      hSitesFin := lt_of_le_of_lt hQSF (lt_of_lt_of_le (by decide) hPow64)
      hDfInit := hDfI, hDfHandle := hDfH, hDfFin := hDfF, hSlotIn := hSlotIO, hFitIn := hFitIO
      hnMax20 := hnMax, hSlotOut := le_trans (wordsFor_mono w hNLeIO) hSlotIO, hFitTotOut := hFitN2
      hBufOut := hBufN2, hQFit := hFitQTot, hC0Fit := hFitCnt 0, hC1Fit := hFitCnt 1
      hFitCaps := fun k => lt_of_le_of_lt (kiInitCaps_le_q_total S b_ki k) hFitKiQTot }
  let sub_kind := kiInner_step1_kind j G_geom nIO n 7 qTot (cnt 0) (cnt 1) S_R T_R_exec c_R_exec
    W_R_exec initCaps sub (by unfold immCapC; omega) R_kind hr160 hKS
  have hStageInLen : stageInCodeLen w (.constBits []) = 4 := by simp [stageInCodeLen, packBits_nil]
  have hUnitLe : ∀ p₀ : RAMProgram R_kind.r, stageUnitLen2 r_A j (by omega : R_kind.r ≤ 256) p₀ ≤ 24 * p₀.length + 2 :=
    fun p₀ => by
      rw [← relocCallUnit2_stage_length]
      exact relocCallUnit2_length_le_linear (r_A := r_A) (embStage j (by omega : R_kind.r ≤ 256))
        (sBank j) (stageBank w j) (bankSz w) 0 0 0 0 p₀
  refine ⟨sub_kind, by change kiKindEval .. = g_kind; rw [hSubComp], rfl, by change sub.numCallers + 3 = _; omega, ?_,
    by change sub.instrBitsBound + relocTransducer1BitsTight R_kind + 150000 ≤ _
       have : relocTransducer1BitsTight R_kind ≤ 330452040 := hRelocBits; omega, ?_⟩
  · change (kindCfg w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers sub.mkCode
      R_kind hr160 qTot (cnt 0) (cnt 1) n initCaps).codeLen ≤ _
    dsimp only [Stage1AbortCfg.codeLen, Stage1AbortCfg.rawBridgeOff, Stage1AbortCfg.midGuardOff,
      Stage1AbortCfg.finRouterOff, Stage1AbortCfg.handleRouterOff, Stage1AbortCfg.initRouterOff,
      Stage1AbortCfg.abortExitOff, Stage1AbortCfg.finUnitOff, Stage1AbortCfg.childHaltOff,
      Stage1AbortCfg.postHandleOff, Stage1AbortCfg.handleUnitOff, Stage1AbortCfg.handleEntryOff,
      Stage1AbortCfg.passAOff, Stage1AbortCfg.initUnitOff, kindCfg]
    have hLenTot' : R_kind.initP.length + R_kind.handleP.length + R_kind.finishP.length ≤ 600203 := hLenTot
    rw [hStageInLen]; have := hUnitLe R_kind.initP; have := hUnitLe R_kind.handleP; have := hUnitLe R_kind.finishP; omega
  · change sub.timeBudget + kindRemBudget w sub.numCallers 7 nIO qTot T_R_exec c_R_exec W_R_exec +
      initCaps 0 * kiGameQueryGlue w 7 n + 150 ≤ _
    rw [show initCaps 0 = b_ki.q_total from rfl]; unfold kindRemBudget
    have hCoeff : c_R_exec * (180 + 2 * (sub.numCallers + 6) + 2 * 7) ≤ 212 * c_R_exec := by
      have : 180 + 2 * (sub.numCallers + 6) + 2 * 7 ≤ 212 := by omega
      calc c_R_exec * (180 + 2 * (sub.numCallers + 6) + 2 * 7) ≤ c_R_exec * 212 := Nat.mul_le_mul_left _ this
        _ = 212 * c_R_exec := Nat.mul_comm _ _
    have hBud' : 2 * T_R_exec + 12 * W_R_exec + 128 * c_R_exec ≤ 4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min := hBudExec
    clear * - hBud' hCoeff hSubTime; omega

end ConcreteHaltedKind

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKind
