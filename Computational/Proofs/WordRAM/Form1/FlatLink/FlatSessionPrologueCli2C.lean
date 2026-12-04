/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import flatRShift, FlatHybMPrimEnv appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec -- proof-setup: allow-public-import FlatCliCtx, FlatCliSpec, flatCliInitP0, flatCliMinCost appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A -- proof-setup: allow-public-import flatCliSubCode, flatCliStage2Comp, flatCliSkel appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, GlobalStateInv, InitBelow, IsSavedAbove, IsSavedMemAbove, foldSub, hrChain, hubBuf1Addr, hubBuf2Addr, bankSz appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLink -- proof-setup: allow-public-import HubCtx appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import SubMatchesSkel, SubSkel appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AdvSubWhere appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import AmbEnv, CoupPureQB, IsSavedBelow, IsSavedMemBelow appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import CapMode, ModeSpec appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import ProgAt, liftPred appear in public signatures
public import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore -- proof-setup: allow-public-import HybS0, hybAmbEnv_adv, hybCoinTopEnv, hybS0CapBudget appear in public signatures
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessExec
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessPrim
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2B
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Flat Bank-`0..3` CLI 2-Stage Stage-2 Resume, Top-Level `flatCliSub_exec`, & `AdvSubWhere` (`FlatSessionPrologueCli2C`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Completes the Stage-2 Bank-`0..3` CLI coroutine (`depth = 0`) by combining the engines in
`FlatSessionPrologueCli2A` and `FlatSessionPrologueCli2B`:
* `flatCli_resume_r1_exec`: unified `R₂.resumeP` + Catch-C abort check + `flatR1GameRetCode` +
  `relocCallDisp2A` + mid-phase `flatCliR1Phase2_exec` bridge shared across `.pausedInit`,
  `.pausedHandle`, and `.pausedFin`.
* `flatCliSub_exec`: complete Stage-2 `AdvSubWhere.exec` handling all 5 `FlatCliMid` variants.
* `flatCliAdvSub`, `flatCliAdvSub_adv`, `flatCliAdvSub_coin`, `subMatchesSkel_flatCli_adv`,
  `subMatchesSkel_flatCli_coin`: `AdvSubWhere ... 0` & `SubMatchesSkel` exports for both
  `CapMode.twoSum` (challenger) and `CapMode.one` (PRG coin).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2C

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMCfg RAMData RAMInstr RAMMacros
  RAMProgram RAMSnapshot ShortAnsAt TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec
  ansBudgetSum decodeOrDefault evalRAMPhase packBits ramInstrBits ramLoad ramRunPhase
  ramRunWithin restrictAnsAt specAnsAt stepFuel unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec liftPred
  ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits capReg
  capReg_ne_fA capReg_ne_sys exec_branch_eq_false exec_branch_eq_true exec_const exec_jump fA
  linkRegs packBits_length packBits_mem_lt queryDispatchLen ramDataFits_ramLoad regALen regAOut
  regAPtr regCur regOne regOutLen regOutPtr regRetIdx regSrcB regStage regTmp1 regTmp2 regW regZero
  sysReg sysReg_ne sysReg_ne_fA unpackWords_congr unpackWords_length wordsFor_mono wordsFor_succ
  wordsFor_zero writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispBasePC advDispFuel advDispLeaves
  advQuerySitesAux compileAdvUnit le_two_pow_advDispFuel)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec extractBoolBitCode_length idxTableCode idxTableCode_length regHubCaller
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 relocCallDispPC2)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  IsSavedAbove IsSavedMemAbove bankSz foldSub hrChain hubBuf1Addr hubBuf2Addr isSavedAbove_ne_fA
  isSavedAbove_ne_sys_work rChain slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv CoupPureQB IsSavedBelow
  IsSavedMemBelow foldSub_bind foldSub_pure upGQSlot)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere
  shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (SubMatchesSkel SubSkel)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore (HybS0 hybAmbEnv_adv
  hybCoinTopEnv hybS0CapBudget shortAnsAt_hybCoin_inl_iff)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (FlatHybMPrimEnv
  embFlatR1 embFlatR1_injective embFlatR1_ne_embFlatR2 embFlatR1_ne_fAAdv embFlatR1_ne_flatCtrl
  embFlatR1_ne_sys embFlatR2 embFlatR2_ne_fAAdv embFlatR2_ne_flatCtrl embFlatR2_ne_sys
  fAAdv fAAdv_injective fcAdvSaveOut fcAdvSaveQLen fcAdvSaveRet fcBank1 fcBank2 fcBit1 fcBit2
  fcFuel1A fcFuel2P fcHybOwner fcHybSaveOut fcPaused fcR1SaveOut fcR1SavePh fcR1SaveQLen fcR1SaveRet
  fcR2SaveOut fcR2SavePh fcR2SaveQLen fcR2SaveRet flatCtrl flatCtrl_ne_fAAdv flatCtrl_ne_flatCtrl flatCtrl_ne_sys flatHybCallCode
  flatHybCallCode_length flatHybMPrimEnv_adv flatHybMPrimEnv_coin flatLoadBoolPairCode
  flatLoadBoolPairCode_length flatLoadEmptyCode flatLoadEmptyCode_exec flatLoadEmptyCode_length
  flatLoadFlipCode flatLoadFlipCode_exec flatLoadFlipCode_length flatRShift flatSlot
  flatSlot_end_le_four_bank flatSlot_ge_three_bank isSavedAbove_ne_flatCtrl relocCallDisp2A_exec
  relocCallUnit2A relocCallUnit2ALen relocCallUnit2A_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatAdvHaltCode
  flatAdvHaltCode_length flatAdvQBridgeCode flatAdvQBridgeCode_length flatAdvQRetCode
  flatAdvQRetCode_exec flatAdvQRetCode_length flatR1GameQCode flatR1GameQCode_length
  flatR1GameRetCode flatR1GameRetCode_exec flatR1GameRetCode_length flatR2SessBridgeCode
  flatR2SessBridgeCode_length flatR2SessRetCode flatR2SessRetCode_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (advUnitLenF
  compileAdvUnit_length_eq_advUnitLenF fcSessCap flatModelDispR_ge_res)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop (fAAdv_ne_capReg
  fAAdv_ne_sysReg flatAdvQRet_disp_exec progAt_advDisp_of_compileAdvUnit)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  reg_ne_of_val reg_not_mem_of_val sysReg_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessExec (embFlatR1_val embFlatR2_val
  fAAdv_val flatCtrl_val fsp_isSavedAbove0_ne_fA_or_sys fsp_isSavedMemAbove0_not_lt4
  fsp_mkGInv_frame regHubCaller_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkSessPrim (flatEvalRAMPhase_eq_runWithin
  flatR1GameRet_bankStep flatRamLoad_props)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A (flatR2Phase2_exec_gen
  foldSub_capInrChal_eq foldSub_liftMPrimToHybS0_eq isSavedAbove0_ne_fA_or_sys
  isSavedMemAbove0_not_lt4)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliCtx FlatCliMid
  FlatCliPausedR1OK FlatCliSpec RemDecN flatCliAdvQCost flatCliDispR1 flatCliInitP0 flatCliMinCost
  flatCliMinCost_done_spec flatCliMinCost_pausedFin_spec flatCliMinCost_pausedHandle_spec
  flatCliMinCost_pausedInit_spec flatCliPausedR1Base flatCliPrimStepCost1 flatCliPrimStepCost2
  flatCliRemTime flatCliResumeOverhead flatCliSessStepCost flatCliR1G1StepCost r1_sigma_inr_eq)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A (flatCliDispR1_ge_fin
  flatCliDispR1_ge_handle flatCliDispR1_ge_init)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A (flatCliSkel
  flatCliStage2AdvLoop flatCliStage2Comp flatCliStage2Comp_short flatCliStage2R1Run
  flatCliStage2R2Fin flatCliStage2Raw flatCliSubCode flatCliSubCode_instrBits_le
  flatCliSubCode_length flatCliSubCode_progAllowed flatCliSubLen flatCliSubQRetOff
  flatCliSubRetTargets flatCliSubRetTargets_bounds)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2B (FlatCliStage2Env
  flatCliAdvLoop2_exec flatCliR1Phase2_exec)

/-! ## §1. Local Helpers & Unified Paused-`R₁` Resume Bridge (`flatCli_resume_r1_exec`) -/

local macro "fspc2c_val" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      regZero, regOne, regW, regStage, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regTmp1, regTmp2, regCur, regSrcB,
      fcHybSaveOut, fcHybOwner, fcPaused, fcBit2, fcBit1, fcBank1, fcBank2,
      fcFuel1A, fcFuel2P, fcSessCap, fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen,
      fcR1SaveOut, fcR1SaveRet, fcR1SaveQLen, fcR1SavePh, fcR2SaveOut, fcR2SaveRet, fcR2SaveQLen, fcR2SavePh,
      embFlatR1_val, embFlatR2_val, flatCtrl_val, fAAdv_val, regHubCaller_val,
      sysReg_val, capReg_val, fA_val, fR_val, rChain, flatRShift, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> omega)))

section CliResumeBridge

private theorem progAt_append_c2c {r : ℕ} {p : RAMProgram r} {a : ℕ} {l₁ l₂ : RAMProgram r}
    (h₁ : ProgAt p a l₁) (h₂ : ProgAt p (a + l₁.length) l₂) :
    ProgAt p a (l₁ ++ l₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h : i < l₁.length
  · rw [List.getElem_append_left h]; exact h₁ i h
  · rw [List.getElem_append_right (Nat.le_of_not_lt h)]
    have hEq : a + i = (a + l₁.length) + (i - l₁.length) := by omega
    rw [hEq]; exact h₂ (i - l₁.length) (by omega)

private theorem foldSub_congr_halt_c2c {ιP ιG ιOut : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansG : G.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {σ α β : Type}
    {simP : (pq : Prim.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : Prim.Range pq // ShortAnsAt Prim bPrim pq a }}
    {stepG : (gq : G.Domain) → σ →
      (({ a : G.Range gq // ShortAnsAt G ansG gq a } → σ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β)}
    {K₁ K₂ : α → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β}
    {oa : OracleComp (unifSpec + specAnsAt (Prim + G) (ansBudgetSum bPrim ansG)) α} {st : σ}
    (h : ∀ a s, K₁ a s = K₂ a s) :
    foldSub simP stepG K₁ oa st = foldSub simP stepG K₂ oa st := by
  have hEq : K₁ = K₂ := funext fun a => funext fun s => h a s
  rw [hEq]

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- Unified Stage-2 resume bridge shared by `.pausedInit`, `.pausedHandle`, and `.pausedFin`:
executes `flatLoadFlipCode` → `.const fcR2SavePh 0` → `R₂.resumeP` (`flatCliR2Phase2_exec`) →
Catch-C abort check at `resAbortChkPC` → `flatR1GameRetCode` → `relocCallDisp2A` → mid-phase
`flatCliR1Phase2_exec` to `exitPC`. -/
private theorem flatCli_resume_r1_exec {ιG0 ιG1 ιT1 ιT2 ιOut : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
    {spec_out : OracleSpec ιOut}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {Pt : Type} [BitCodec Pt] {σ_ext β : Type}
    {ℓ r_A K₀ K₁ w slotWords T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
      n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess
      nAns_sess maxTime abortPC dPC faultPC qUpPC hDonePC Q_P_sub T_r1 qG_max : ℕ}
    {ans_A : G₀.Domain → ℕ}
    {ansG1 : G₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {extraRets : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    {G_geom : BankGeom w slotWords} {p_A : RAMProgram r_A} {dOut : Bool}
    {kindOf0 : G₀.Domain → Fin K₀} {counts0 : Fin K₀ → ℕ}
    {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
    {ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool}
    {kindOf1 : G₁.Domain → Fin K₁} {counts1 : Fin K₁ → ℕ}
    {g1KindInit : Fin K₁ → Prop} {qG_step : G₀.Domain → ℕ} {g1KindStep : G₀.Domain → Fin K₁ → Prop}
    {g1KindFin : Fin K₁ → Prop}
    {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
    {ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool}
    {dfltCtx : PrefixCtx} {flip : Bool}
    {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
    {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP}
    {S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
      T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
      qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
      Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess InvR1 InvPre InvPaused InvDone
      InvPost InvFin}
    {Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop}
    {parentReserve : σ_ext → ℕ}
    {parentInv : σ_ext → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop}
    {stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β)}
    {K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β}
    (E : FlatCliStage2Env (Q_P_sub := Q_P_sub) (extraRets := extraRets) (p := p)
      (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
      (maxTime := maxTime) HE S Rel_final parentReserve parentInv stepGame K_halt)
    -- Resumed `R₁` phase spec
    (ph1Idx : Fin 3) (uR1PC exitPC : ℕ) (p₁ : RAMProgram R₁.r)
    (hR1DispAt : E.r1DispPCs[ph1Idx.val]'(by have := E.hR1DispLen; omega) = relocCallDispPC2 uR1PC p₁)
    (hSitesFit1 : (advQuerySitesAux 0 p₁).length < 2 ^ w)
    (hDispLe1 : advDispFuel (advQuerySitesAux 0 p₁).length ≤ flatCliDispR1 R₁)
    (hProgR1 : ProgAt p uR1PC
      (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
        uR1PC E.r1QRouterPC exitPC faultPC p₁))
    (g1KindOK : Fin K₁ → Prop)
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    {tR1_0 qP1_0 qG1_0 wP1_0 tR1 qP1 qG1 wP1 qP_u qG_u wP_u tR2 qP2 wP2 tReserve : ℕ}
    (hPostB : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hqP1Le : qP1_0 ≤ Q_P1_tot)
    (rem₁_0 rem₁ : Fin K₁ → ℕ)
    (g1q : G₁.Domain) (snap₂ : RAMSnapshot R₂.r) (c_R1 : RAMCfg R₁.r)
    (fuelR1 : ℕ) (ptr1 len1 outR1 outLen1 : Fin R₁.r) (k1 : ℕ)
    (hTimeSplit : c_R1.time ≤ tR1_0 ∧ tR1 = tR1_0 - c_R1.time)
    (hCntSplit : qP_u + qP1 = qP1_0 ∧ qG_u + 1 + qG1 = qG1_0 ∧ wP_u + wP1 = wP1_0)
    (hInvPaused : InvPaused g1q rem₁ tR2 qP2 wP2 snap₂)
    (hPausedR1 : FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T_r1 p₁ ansG1 n_1 kindOf1
      g1KindOK qG_max g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u rem₁_0 rem₁ post₁)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool)
    -- Starting state at `pausedEntryPC`
    (st₀ : σ_ext) (cap0 cap1 : ℕ) (c_in : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGIn : GlobalStateInv w c_in) (hParIn : parentInv st₀ c_in)
    (hpcIn : c_in.pc = E.pausedEntryPC)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBk1In : c_in.data.regs fcBank1 = bankSz w) (hBk2In : c_in.data.regs fcBank2 = 2 * bankSz w)
    (hF2In : c_in.data.regs fcFuel2P = qFuel₂) (hSCIn : c_in.data.regs fcSessCap = Q_G2_tot)
    (hPausedBase : flatCliPausedR1Base w slotWords n_1 p₁ T_r1 hr₁ hr₂ ph1Idx.val g1q snap₂ c_R1
      ptr1 len1 outR1 outLen1 k1 c_in.data.mem (fun k => c_in.data.regs (fA k)))
    (hTimeIn : c_in.time +
      (2 * tR1 + flatCliPrimStepCost1 0 R₁ * qP1 +
        flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG1 + 12 * wP1) +
      (2 * tR2 + flatCliPrimStepCost2 0 R₂ * qP2 +
        flatCliSessStepCost n_sess nAns_sess R₂ * Q_G2_tot + 12 * wP2) +
      flatCliResumeOverhead n_1 nAns_1 R₁ + tReserve + parentReserve st₀ ≤ maxTime)
    (hExitR1 : ∀ (outBits : List Bool) (c₀' : RAMCfg R₁.r) (tU qP qG wP : ℕ)
      (qF2' tR2' qP2' wP2' : ℕ) (rem₁' : Fin K₁ → ℕ) (snap₂' : RAMSnapshot R₂.r)
      (st' : σ_ext) (sessRem' cap0' cap1' : ℕ) (c_ex : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      post₁ outBits ⟨c₀'.data, c₀'.touched⟩ tU qP qG wP →
      RAMDataFits w c₀'.data → RAMDataFits w snap₂'.data →
      tU ≤ tR1_0 → qP ≤ qP1_0 → qG ≤ qG1_0 → qG ≤ qG_max → wP ≤ wP1_0 →
      RemDecN g1KindOK qG rem₁_0 rem₁' →
      InvPost qF2' rem₁' tR2' qP2' wP2' snap₂' →
      Fits w qF2' → sessRem' ≤ Q_G2_tot →
      GlobalStateInv w c_ex → parentInv st' c_ex → c_ex.pc = exitPC →
      c_ex.data.regs (capReg 0) = cap0' → c_ex.data.regs (capReg 1) = cap1' →
      c_ex.data.regs fcBank1 = bankSz w → c_ex.data.regs fcBank2 = 2 * bankSz w →
      c_ex.data.regs fcFuel2P = qF2' → c_ex.data.regs fcSessCap = sessRem' →
      c_ex.data.regs regALen = outBits.length →
      bankSz w ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ 2 * bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
      (∀ i : Fin R₁.r, c_ex.data.regs (embFlatR1 hr₁ i) = c₀'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (bankSz w + u) = c₀'.data.mem u) →
      (∀ i : Fin R₂.r, c_ex.data.regs (embFlatR2 hr₂ i) = snap₂'.data.regs i) →
      (∀ u < bankSz w, c_ex.data.mem (2 * bankSz w + u) = snap₂'.data.mem u) →
      (∀ j : Fin r_A, c_ex.data.regs (fAAdv j) = c_in.data.regs (fAAdv j)) →
      (∀ ci (hci : ci < 32), ci ∈ ([7, 10, 11, 12] : List ℕ) →
        c_ex.data.regs (flatCtrl ci hci) = c_in.data.regs (flatCtrl ci hci)) →
      (∀ u < bankSz w, c_ex.data.mem u = c_in.data.mem u) →
      (∀ j < slotWords, c_ex.data.mem (flatSlot w slotWords 0 + j) = c_in.data.mem (flatSlot w slotWords 0 + j)) →
      c_ex.time +
        (2 * (tR1_0 - tU) + flatCliPrimStepCost1 0 R₁ * (qP1_0 - qP) +
          flatCliR1G1StepCost w n_1 nAns_1 R₁ * (qG1_0 - qG) + 12 * (wP1_0 - wP)) +
        (2 * tR2' + flatCliPrimStepCost2 0 R₂ * qP2' +
          flatCliSessStepCost n_sess nAns_sess R₂ * sessRem' + 12 * wP2') +
        tReserve + parentReserve st' + 7 ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_ex))
        (foldSub HE.simMPrim
          (fun sq (sr : σ_ext × ℕ) K => match sr.2 with
            | 0 => K_halt false sr.1
            | r' + 1 => stepGame sq sr.1 (fun ans s' => K ans (s', r')))
          (fun b sr => K_halt b sr.1)
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
            (onHalt outBits c₀' qF2' snap₂'))
          (st', sessRem'))) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_in))
      (foldSub HE.simMPrim
        (fun sq (sr : σ_ext × ℕ) K => match sr.2 with
          | 0 => K_halt false sr.1
          | r' + 1 => stepGame sq sr.1 (fun ans s' => K ans (s', r')))
        (fun b sr => K_halt b sr.1)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
          (do
            let (respBits, snap₂') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              R₂.resumeP R₂.tRes snap₂ [flip]
            match respBits with
            | [] => pure false
            | _ :: _ =>
                let ans₁ := ws₂.game.decR g1q respBits
                let bits := BitCodec.encode (⟨.inr g1q, ans₁⟩ :
                  Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
                let ws := packBits w bits
                let c_R1' : RAMCfg R₁.r :=
                  { pc := c_R1.pc + 1
                    data := ⟨Function.update c_R1.data.regs outLen1 bits.length,
                             writeWords c_R1.data.mem (c_R1.data.regs outR1) ws⟩
                    time := c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) + ws.length
                    queries := c_R1.queries + 1
                    touched := c_R1.touched ∪
                      Finset.Ico (c_R1.data.regs ptr1) (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)) ∪
                      Finset.Ico (c_R1.data.regs outR1) (c_R1.data.regs outR1 + ws.length) }
                if Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + ws.length) then
                  if c_R1'.time ≤ T_r1 then
                    flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T_r1 R₂
                      (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip onHalt
                      fuelR1 c_R1' qFuel₂ snap₂'
                  else pure false
                else pure false))
        (st₀, Q_G2_tot)) := by
  let E2 := E.toR2Env
  have hR1E := fun {T_r1 qG_max} => flatCliR1Phase2_exec (T_r1 := T_r1) (qG_max := qG_max) E
  rcases E with ⟨hMode, doneEntryPC, uR2FinPC, pausedEntryPC, uR2ResPC, resAbortChkPC, r1GameRetPC,
    advBasePC, advQBridgePC, uR1HandlePC, advQRetPC, advHaltPC, advFuelZeroPC, uR1FinPC, r1HaltPC,
    r1FuelZeroPC, abortSubPC, r1QRouterPC, uR2PostPC, postAbortChkPC, sessRouterPC, sessBridgePC,
    qRetPC, r1PrimCallPC, r2PrimCallPC, primCallPC, hybRetPC, r2DispIdxPC, r1DispIdxPC,
    r2DispPCs, r1DispPCs, hUFinEq, hUR2ResEq, hR1GREq, hUHandleEq, hAdvFZEq, hUR1FinEq, hR2PostEq,
    hBridgeEq, hPrimEq, hHybEq, hR2DispEq, hR1DispEq, hCallerFit, H, hR2DispLen, hR2Disp0,
    hR2Disp1, hR2Disp2, hR1DispLen, hR1Disp1, hR1Disp2, hProgDoneLoad, hProgR2Fin, hProgFlip,
    hpResPh, hProgR2Res, hpResAb, hProgGameRet, hProgAdv, hProgAdvQB, hProgR1Handle, hProgAdvQR,
    hProgAdvHalt, hProgR1Fin, hProgR1Ext, hpR1HaltJmp, hpR1FZSet, hpR1FZJmp, hProgAbort,
    hProgR1Router, hProgR2Post, hpPostAb, hpPostJmp, hProgSessRouter, hProgSessBridge, hProgQRet,
    hProgR1Prim, hProgPrim, hParentPres, hStepGame, hExitH⟩
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hBGe2 : 2 ≤ bankSz w := by
    unfold bankSz
    have h1 : 1 ≤ w - 4 := by have := G_geom.hw_lo; omega
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1)
  rcases hPausedBase with ⟨_, hPh1In, hR2In, hMem2In, hR1In, hMem1In, hOut1Lt, hSO1In, hSR1In,
    hSL1In, hSlot2In, hFitsS2, hFitsR1, ⟨hk1, hSite1⟩, _, hLen1Eq, hG1Len, _, _, _, _⟩
  obtain ⟨hKB, hDecInit, hPausedStep⟩ := hPausedR1
  -- Step 1: `flatLoadFlipCode_exec` (5 steps) + `.const fcR2SavePh 0` (1 step) → `uR2ResPC`
  obtain ⟨c_lf, eLF, hpcLF, hmemLF, _, htcLF, htLF, hFrLF⟩ :=
    flatLoadFlipCode_exec (spec := spec_out) (maxTime := maxTime) flip hw1 hProgFlip
      (by unfold Fits; omega) c_in hpcIn hGIn.hOne
      (by unfold flatCliResumeOverhead at hTimeIn; omega)
  let c_u := RAMCfg.mk uR2ResPC (c_lf.data.set fcR2SavePh 0) (c_lf.time + 1) c_lf.queries c_lf.touched
  have ePh0 : ramExec (spec := spec_out) w p maxTime c_lf = ramExec w p maxTime c_u := by
    simpa [c_u, hpcLF, hUR2ResEq] using exec_const (spec := spec_out) (maxTime := maxTime) c_lf
      (by rw [hpcLF]; exact hpResPh) (Nat.two_pow_pos w)
      (by rw [htLF]; unfold flatCliResumeOverhead at hTimeIn; omega)
  have hFrU : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      rg ≠ fcR2SavePh → rg ≠ regTmp1 → rg ≠ regTmp2 → c_u.data.regs rg = c_in.data.regs rg :=
    fun rg nPh n1 n2 => by
      dsimp only [c_u, RAMData.set]; rw [Function.update_of_ne nPh]; exact hFrLF rg n1 n2
  have hPackFlipLen : (packBits w [flip]).length = 1 := by
    rw [packBits_length hw0]; unfold wordsFor
    simp only [Nat.ne_of_gt hw0, ↓reduceIte, List.length_cons, List.length_nil]
    have : 1 + w - 1 = w := by omega
    rw [this, Nat.div_self hw0]
  have hGU : GlobalStateInv w c_u := fsp_mkGInv_frame (W := [fcR2SavePh, regTmp1, regTmp2]) hGIn
    (fun rg h => by simp at h; exact hFrU rg h.1 h.2.1 h.2.2)
    (reg_not_mem_of_val (by fspc2c_val)) (reg_not_mem_of_val (by fspc2c_val))
    (reg_not_mem_of_val (by fspc2c_val)) (fun cls => reg_not_mem_of_val (by fspc2c_val))
    (fun a => by
      change c_lf.data.mem a < 2 ^ w; rw [hmemLF]
      by_cases h0 : a = 2 * bankSz w
      · subst h0; have hWI0 := writeWords_in c_in.data.mem (2 * bankSz w) (1 :: packBits w [flip]) 0 (by simp)
        rw [Nat.add_zero] at hWI0; rw [hWI0]; simp only [List.getElem_cons_zero]; exact Nat.one_lt_two_pow (Nat.ne_of_gt hw0)
      · by_cases h1 : a = 2 * bankSz w + 1
        · subst h1; have hWI := writeWords_in c_in.data.mem (2 * bankSz w) (1 :: packBits w [flip]) 1 (by simp [hPackFlipLen])
          rw [hWI]; simp only [List.getElem_cons_succ]; exact packBits_mem_lt [flip] (List.getElem_mem (by omega))
        · rw [writeWords_out _ (2 * bankSz w) _ a (by simp [hPackFlipLen]; omega)]; exact hGIn.hMemFits a)
    (fun a ha => by
      change a ∈ c_lf.touched at ha; rw [htcLF] at ha
      rcases Finset.mem_insert.1 ha with rfl | h1
      · omega
      · rcases Finset.mem_insert.1 h1 with rfl | h0
        · omega
        · exact hGIn.hTouched a h0)
  have hParU : parentInv st₀ c_u := hParentPres hParIn
    (fun rg hAbv => by obtain ⟨hFA, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrU rg (hFA _) hSys.2.2.2.2.2.2.2.1 hSys.2.2.2.2.2.2.2.2.1)
    (fun a hAbv => by
      change c_lf.data.mem a = c_in.data.mem a; rw [hmemLF]
      have := fsp_isSavedMemAbove0_not_lt4 hAbv
      exact writeWords_out _ (2 * bankSz w) _ a (Or.inr (by simp [hPackFlipLen]; omega)))
  obtain ⟨⟨c₀_res, hLoadRes, hHRes⟩, hCRes⟩ := S.hR2Res g1q rem₁ tR2 qP2 wP2 snap₂ hInvPaused
  have hCanonRes := hCRes c₀_res hLoadRes
  obtain ⟨_, _, _, hRegsC0Res, hMemC0Res⟩ := flatRamLoad_props hLoadRes
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at hMemC0Res
  have hMem2U : ∀ u < bankSz w, c_u.data.mem (2 * bankSz w + u) = c₀_res.data.mem u := fun u hu => by
    change c_lf.data.mem (2 * bankSz w + u) = _; rw [hmemLF, hMemC0Res]
    by_cases hIn : u < (1 :: packBits w [flip]).length
    · simpa using (writeWords_in c_in.data.mem (2 * bankSz w) (1 :: packBits w [flip]) u hIn).trans
        (writeWords_in snap₂.data.mem 0 (1 :: packBits w [flip]) u hIn).symm
    · rw [writeWords_out _ (2 * bankSz w) _ _ (Or.inr (by omega)), writeWords_out _ 0 _ u (Or.inr (by omega))]
      exact hMem2In u hu
  rw [eLF, ePh0, flatEvalRAMPhase_eq_runWithin hLoadRes, bind_assoc, simulateQ_bind, foldSub_bind]
  rw [foldSub_congr_halt_c2c
    (K₂ := fun (res : Option (List Bool × RAMCfg R₂.r)) (st' : σ_ext × ℕ) => match res with
      | some (respBits, c₂') =>
          foldSub HE.simMPrim
            (fun sq (sr : σ_ext × ℕ) K => match sr.2 with | 0 => K_halt false sr.1 | r' + 1 => stepGame sq sr.1 (fun ans s' => K ans (s', r')))
            (fun b sr => K_halt b sr.1)
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
              (match respBits with
              | [] => pure false
              | _ :: _ =>
                  let ans₁ := ws₂.game.decR g1q respBits
                  let bits := BitCodec.encode (⟨.inr g1q, ans₁⟩ : Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
                  let ws := packBits w bits
                  let c_R1' : RAMCfg R₁.r :=
                    { pc := c_R1.pc + 1
                      data := ⟨Function.update c_R1.data.regs outLen1 bits.length, writeWords c_R1.data.mem (c_R1.data.regs outR1) ws⟩
                      time := c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) + ws.length
                      queries := c_R1.queries + 1
                      touched := c_R1.touched ∪
                        Finset.Ico (c_R1.data.regs ptr1) (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)) ∪
                        Finset.Ico (c_R1.data.regs outR1) (c_R1.data.regs outR1 + ws.length) }
                  if Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + ws.length) then
                    if c_R1'.time ≤ T_r1 then
                      flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T_r1 R₂
                        (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip onHalt fuelR1 c_R1' qFuel₂ ⟨c₂'.data, c₂'.touched⟩
                    else pure false
                  else pure false)) st'
      | none => K_halt false st'.1)
    (fun res ⟨s, r⟩ => by cases res with | none => simp only [pure_bind, simulateQ_pure, foldSub_pure] | some q => rcases q with ⟨out, c'⟩; dsimp only; rw [pure_bind])]
  let tRes2 := (2 * tR1 + flatCliPrimStepCost1 0 R₁ * qP1 + flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG1 + 12 * wP1) +
    (21 * (n_1 + nAns_1) + 2 * flatCliDispR1 R₁ + 100) + tReserve
  refine flatR2Phase2_exec_gen E2 0 (by dsimp [E2, FlatCliStage2Env.toR2Env]; omega) (by decide) uR2ResPC resAbortChkPC R₂.resumeP
    hR2Disp0 S.hR2ResSitesFit (flatModelDispR_ge_res R₂) hProgR2Res
    (tReserve := tRes2) _ (fun st' => K_halt false st'.1)
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) (S.hInvW.2.2.1 _ _ _ _ _ _ hInvPaused)
    snap₂ [flip] c₀_res hLoadRes hFitsS2 hHRes hCanonRes st₀ Q_G2_tot cap0 cap1 c_u hGU hParU rfl
    ((hFrU _ (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val))).trans hC0In)
    ((hFrU _ (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val))).trans hC1In)
    ((hFrU _ (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val))).trans hBk2In)
    (by simp [c_u, RAMData.set])
    ((hFrU _ (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val))).trans hSCIn)
    S.hFitQGSess
    (fun i => ((hFrU _ (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val))).trans (hR2In i)).trans (congrFun hRegsC0Res.symm i))
    hMem2U (by unfold flatCliResumeOverhead at hTimeIn; dsimp only [c_u, tRes2]; rw [htLF]; omega) ?_
  intro respBits c₂' tU2 qP2' _ wP2' st' sessRem' cap0' cap1' c_ex hResOut hFitsC2' htU2 hqP2' hwP2'
    hSCLe hGEx hParEx hpcEx hC0Ex hC1Ex hBk2Ex hSCEx hALEx hAPGeEx hAPEndEx hUnpEx hR2Ex hMem2Ex
    hFrEx hMemOutEx hTimeEx
  have hFitSC' : Fits w sessRem' := by have hFQ := S.hFitQGSess; unfold Fits at hFQ ⊢; omega
  cases respBits with
  | nil =>
      let c_ab := RAMCfg.mk abortSubPC c_ex.data (c_ex.time + 1) c_ex.queries c_ex.touched
      have eBr : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime c_ab := by
        simpa [c_ab, hpcEx] using exec_branch_eq_true (spec := spec_out) (maxTime := maxTime) c_ex
          (by rw [hpcEx]; exact hpResAb) (by rw [hALEx, hGEx.hZero]; rfl) (by omega)
      rw [eBr]; simp only [simulateQ_pure, foldSub_pure]
      exact E2.execAbort { hGEx with } (hParentPres hParEx (fun _ _ => rfl) (fun _ _ => rfl)) rfl hC0Ex hC1Ex (by dsimp only [c_ab]; omega)
  | cons b0 tl =>
      rcases hResOut.2.2.2 with hNil | ⟨hRespLen, hPairEnc, hIPost⟩
      · cases hNil
      · have hShort1 : ShortAnsAt G₁ ansG1 g1q (ws₂.game.decR g1q (b0 :: tl)) :=
          shortAnsAt_of_pair_encode_append hRespLen hPairEnc
        have hRespLe1 : tl.length + 1 ≤ nAns_1 := le_trans hRespLen (S.hAnsG1Le g1q hG1Len)
        obtain ⟨hF1, hF2, hT1', hOutIco1, hHR1Next, hCR1Next⟩ := hPausedStep (ws₂.game.decR g1q (b0 :: tl)) hShort1
        simp only [hF1, hF2, and_self, hT1', ↓reduceIte]
        let c1 := RAMCfg.mk r1GameRetPC c_ex.data (c_ex.time + 1) c_ex.queries c_ex.touched
        have eSkip : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime c1 := by
          simpa [c1, hpcEx, hR1GREq] using exec_branch_eq_false (spec := spec_out) (maxTime := maxTime) c_ex
            (by rw [hpcEx]; exact hpResAb) (by rw [hALEx, hGEx.hZero]; simp) (by omega)
        have hFrExFA : ∀ (j : Fin (flatRShift + r_A)),
            (j.val < 256 ∨ (512 ≤ j.val ∧ j.val ≠ 512 ∧ j.val ≠ 513 ∧ j.val ≠ 529 ∧ j.val ≠ 530 ∧ j.val ≠ 531 ∧ j.val ≠ 532 ∧ j.val ≠ 533)) →
            c_ex.data.regs (fA j) = c_in.data.regs (fA j) := fun j hj => by
          rw [hFrEx j (reg_ne_of_val (by rcases hj with hj | hj <;> fspc2c_val))
            (fun _ => reg_ne_of_val (by rcases hj with hj | hj <;> fspc2c_val))
            (reg_ne_of_val (by rcases hj with hj | hj <;> fspc2c_val))
            (reg_ne_of_val (by rcases hj with hj | hj <;> fspc2c_val))
            (reg_ne_of_val (by rcases hj with hj | hj <;> fspc2c_val))
            (reg_ne_of_val (by rcases hj with hj | hj <;> fspc2c_val))
            (fun _ => reg_ne_of_val (by rcases hj with hj | hj <;> fspc2c_val)),
            hFrU (fA j) (reg_ne_of_val (by rcases hj with hj | hj <;> fspc2c_val))
              (reg_ne_of_val (by rcases hj with hj | hj <;> fspc2c_val))
              (reg_ne_of_val (by rcases hj with hj | hj <;> fspc2c_val))]
        have hPh1_c1 : c1.data.regs fcR1SavePh = ph1Idx.val := (hFrExFA _ (Or.inr (by simp))).trans hPh1In
        have hSO1_c1 : c1.data.regs fcR1SaveOut = bankSz w + c_R1.data.regs outR1 := (hFrExFA _ (Or.inr (by simp))).trans hSO1In
        have hSR1_c1 : c1.data.regs fcR1SaveRet = k1 := (hFrExFA _ (Or.inr (by simp))).trans hSR1In
        have hSL1_c1 : c1.data.regs fcR1SaveQLen = c_R1.data.regs len1 := (hFrExFA _ (Or.inr (by simp))).trans hSL1In
        have hBk1_c1 : c1.data.regs fcBank1 = bankSz w := (hFrExFA _ (Or.inr (by simp))).trans hBk1In
        have hF2_c1 : c1.data.regs fcFuel2P = qFuel₂ := (hFrExFA _ (Or.inr (by simp))).trans hF2In
        have hPairFull : BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q (b0 :: tl)⟩ :
            Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q') =
            (true :: BitCodec.encode g1q) ++ (b0 :: tl) := by rw [r1_sigma_inr_eq, hPairEnc]; rfl
        have hQLen1Slot : wordsFor w (true :: BitCodec.encode g1q).length ≤ slotWords :=
          le_trans (wordsFor_mono w (by simp; omega : (true :: BitCodec.encode g1q).length ≤ n_1 + nAns_1 + 2)) S.hSlotG1
        have hSlot2_c1 : unpackWords w c1.data.mem (flatSlot w slotWords 2)
            (true :: BitCodec.encode g1q).length = true :: BitCodec.encode g1q := by
          have := flatSlot_end_le_four_bank G_geom (s := 2) (by decide)
          have hEq : unpackWords w c1.data.mem (flatSlot w slotWords 2) (true :: BitCodec.encode g1q).length =
              unpackWords w c_in.data.mem (flatSlot w slotWords 2) (c_R1.data.regs len1) := by
            rw [hLen1Eq]; refine unpackWords_congr w (flatSlot w slotWords 2) _ fun j hj => ?_
            change c_ex.data.mem _ = c_in.data.mem _
            rw [hMemOutEx _ (Or.inr (Or.inr ⟨by omega, by omega⟩))]; change c_lf.data.mem _ = _
            rw [hmemLF, writeWords_out _ (2 * bankSz w) _ _ (Or.inr (by have := flatSlot_ge_three_bank w slotWords 2; simp [hPackFlipLen]; omega))]
          exact hEq.trans hSlot2In
        have hMem1Ex : ∀ u < bankSz w, c_ex.data.mem (bankSz w + u) = c_R1.data.mem u := fun u hu => by
          rw [hMemOutEx (bankSz w + u) (Or.inl (by omega))]; change c_lf.data.mem _ = _
          rw [hmemLF, writeWords_out _ (2 * bankSz w) _ (bankSz w + u) (Or.inl (by omega))]; exact hMem1In u hu
        obtain ⟨c_gr, eGR, hGGR, hpcGR, hOLGR, hRTGR, hMem1_gr, hMemOut1_gr, _, htGR, hFrGR⟩ :=
          flatR1GameRet_bankStep (spec := spec_out) (maxTime := maxTime) G_geom hR1DispLen hProgGameRet
            ph1Idx hR1DispAt c1 hPairFull (by rw [hPairFull]; simp) { hGEx with } rfl hPh1_c1 hSO1_c1 hSR1_c1
            (by rw [hSL1_c1, hLen1Eq]; rfl) hALEx hSlot2_c1
            (by change unpackWords w c_ex.data.mem _ _ = _; exact hUnpEx)
            hMem1Ex hOutIco1 hQLen1Slot
            (by change 2 * bankSz w ≤ c_ex.data.regs regAPtr; omega)
            (by change c_ex.data.regs regAPtr + wordsFor w (b0 :: tl).length ≤ 4 * bankSz w; omega)
            (by have : (true :: BitCodec.encode g1q).length + (b0 :: tl).length =
                  (BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q (b0 :: tl)⟩ :
                    Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')).length := by rw [hPairFull, List.length_append]
                rw [this]; exact hF1)
            (by dsimp only [c1, tRes2] at hTimeEx ⊢; simp only [List.length_cons]; omega)
        obtain ⟨c_r1, eDisp, hpcR1, hmemR1, _, htcR1, htR1, hOLR1, hFrR1⟩ :=
          relocCallDisp2A_exec (spec := spec_out) (maxTime := maxTime)
            (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w) uR1PC r1QRouterPC exitPC faultPC p₁
            hProgR1 hk1 hSite1 hSitesFit1 c_gr hpcGR hRTGR
            (by dsimp only [c1, tRes2] at htGR hTimeEx ⊢; simp only [List.length_cons] at htGR; omega)
        rw [eSkip, eGR, eDisp]
        let bits1 := BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q (b0 :: tl)⟩ :
          Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
        let ws1 := packBits w bits1
        let c_R1' : RAMCfg R₁.r :=
          { pc := c_R1.pc + 1
            data := ⟨Function.update c_R1.data.regs outLen1 bits1.length, writeWords c_R1.data.mem (c_R1.data.regs outR1) ws1⟩
            time := c_R1.time + 1 + wordsFor w (c_R1.data.regs len1) + ws1.length
            queries := c_R1.queries + 1
            touched := c_R1.touched ∪
              Finset.Ico (c_R1.data.regs ptr1) (c_R1.data.regs ptr1 + wordsFor w (c_R1.data.regs len1)) ∪
              Finset.Ico (c_R1.data.regs outR1) (c_R1.data.regs outR1 + ws1.length) }
        have hFitsR1' : RAMDataFits w c_R1'.data :=
          ⟨fun i => by
            by_cases hi : i = outLen1
            · subst hi; unfold Fits at hF1; simpa [c_R1', bits1] using hF1
            · simpa [c_R1', Function.update_of_ne hi] using hFitsR1.1 i,
           fun a => writeWords_packBits_lt hFitsR1.2 _ _ a⟩
        have hMem0Ex : ∀ u < bankSz w, c_ex.data.mem u = c_in.data.mem u := fun u hu => by
          rw [hMemOutEx u (Or.inl (by omega))]; change c_lf.data.mem u = _
          rw [hmemLF, writeWords_out _ (2 * bankSz w) _ u (Or.inl (by omega))]
        have hSlot0Ex : ∀ j < slotWords, c_ex.data.mem (flatSlot w slotWords 0 + j) = c_in.data.mem (flatSlot w slotWords 0 + j) :=
          fun j hj => by
            have : flatSlot w slotWords 0 + slotWords = flatSlot w slotWords 1 := by unfold flatSlot; omega
            have := flatSlot_ge_three_bank w slotWords 0
            rw [hMemOutEx _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]; change c_lf.data.mem _ = _
            rw [hmemLF, writeWords_out _ (2 * bankSz w) _ _ (Or.inr (by simp [hPackFlipLen]; omega))]
        have hGR1 : GlobalStateInv w c_r1 := fsp_mkGInv_frame (W := [regTmp1, embFlatR1 hr₁ outLen1]) hGGR
          (fun rg h => by simp at h; exact hFrR1 rg h.1 h.2)
          (reg_not_mem_of_val (by fspc2c_val)) (reg_not_mem_of_val (by fspc2c_val))
          (reg_not_mem_of_val (by fspc2c_val)) (fun cls => reg_not_mem_of_val (by fspc2c_val))
          (fun a => by rw [hmemR1]; exact hGGR.hMemFits a) (fun a ha => by rw [htcR1] at ha; exact hGGR.hTouched a ha)
        have hParR1 : parentInv st' c_r1 := hParentPres hParEx
          (fun rg hAbv => by
            obtain ⟨hFA, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
            rw [hFrR1 rg hSys.2.2.2.2.2.2.2.1 (hFA _),
              hFrGR rg (by simp [hSys.2.2.2.2.1, hSys.2.2.2.2.2.1,
                isSavedAbove_ne_sys_work hAbv (k := 5) (by decide) (by decide) (by decide),
                hSys.2.1, hSys.2.2.1, hSys.2.2.2.2.2.2.1,
                isSavedAbove_ne_sys_work hAbv (k := 19) (by decide) (by decide) (by decide),
                hSys.2.2.2.2.2.2.2.1, hSys.2.2.2.2.2.2.2.2.1, hSys.2.2.2.2.2.2.2.2.2.1, hSys.2.2.2.1])])
          (fun a hAbv => by rw [hmemR1, hMemOut1_gr a (Or.inr (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega))])
        refine hR1E ph1Idx uR1PC exitPC p₁ hR1DispAt hSitesFit1 hDispLe1 hProgR1 g1KindOK
          (tR1_0 := tR1_0) (qP1_0 := qP1_0) (qG1_0 := qG1_0) (wP1_0 := wP1_0) (tReserve := tReserve)
          hPostB hqP1Le rem₁_0 hKB onHalt fuelR1 qP_u (qG_u + 1) wP_u qFuel₂ (tR2 - tU2) (qP2 - qP2') (wP2 - wP2') rem₁ c_R1'
          ⟨c₂'.data, c₂'.touched⟩ st' sessRem' cap0' cap1' c_r1
          hFitsR1' hHR1Next hCR1Next hDecInit hIPost hFitsC2' S.hFitFuel2 hFitSC' hGR1 hParR1 hpcR1
          ((hFrR1 _ (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val))).trans ((hFrGR _ (reg_not_mem_of_val (by fspc2c_val))).trans hC0Ex))
          ((hFrR1 _ (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val))).trans ((hFrGR _ (reg_not_mem_of_val (by fspc2c_val))).trans hC1Ex))
          ((hFrR1 _ (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val))).trans ((hFrGR _ (reg_not_mem_of_val (by fspc2c_val))).trans hBk1_c1))
          ((hFrR1 _ (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val))).trans ((hFrGR _ (reg_not_mem_of_val (by fspc2c_val))).trans hBk2Ex))
          ((hFrR1 _ (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val))).trans ((hFrGR _ (reg_not_mem_of_val (by fspc2c_val))).trans hPh1_c1))
          ((hFrR1 _ (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val))).trans ((hFrGR _ (reg_not_mem_of_val (by fspc2c_val))).trans hF2_c1))
          ((hFrR1 _ (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val))).trans ((hFrGR _ (reg_not_mem_of_val (by fspc2c_val))).trans hSCEx))
          (fun i => by
            by_cases hi : i = outLen1
            · subst hi; simpa [c_R1', bits1] using hOLR1.trans hOLGR
            · rw [hFrR1 _ (reg_ne_of_val (by fspc2c_val)) (fun hEq => hi (embFlatR1_injective hr₁ hEq)),
                hFrGR _ (reg_not_mem_of_val (by fspc2c_val))]
              simpa [c1, c_R1', embFlatR1, Function.update_of_ne hi] using (hFrExFA _ (Or.inl (by simp only [Fin.val_mk]; have := i.isLt; omega))).trans (hR1In i))
          (fun u hu => by rw [hmemR1]; exact hMem1_gr u hu)
          (fun i => (hFrR1 _ (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val))).trans ((hFrGR _ (reg_not_mem_of_val (by fspc2c_val))).trans (hR2Ex i)))
          (fun u hu => by rw [hmemR1, hMemOut1_gr (2 * bankSz w + u) (Or.inr (by omega))]; exact hMem2Ex u hu)
          (by dsimp only [c_R1', c1, tRes2] at htGR hTimeEx ⊢; simp only [List.length_cons] at htGR
              have : flatCliPrimStepCost1 0 R₁ * qP1_0 = flatCliPrimStepCost1 0 R₁ * qP_u + flatCliPrimStepCost1 0 R₁ * qP1 := by rw [← hCntSplit.1, Nat.mul_add]
              have : flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG1_0 = flatCliR1G1StepCost w n_1 nAns_1 R₁ * (qG_u + 1) + flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG1 := by rw [← hCntSplit.2.1, Nat.mul_add]
              omega) ?_
        intro outBits c₀' tU qP qG wP qF2' tR2' qP2' wP2' rem₁' snap₂' st'' sessRem'' cap0'' cap1'' c_out
          hPostOut hFitsC0' hFitsS2' htU hqP hqG hqGM hwP hDec' hIP' hFitF2' hSCLe' hGOut hParOut
          hpcOut hC0Out hC1Out hBk1Out hBk2Out hF2Out hSCOut hALOut hAPGeOut hAPEndOut hUnpOut
          hR1Out hMem1Out hR2Out hMem2Out hAdvOut hCtrlOut hMem0Out hSlot0Out hTimeOut
        exact hExitR1 outBits c₀' tU qP qG wP qF2' tR2' qP2' wP2' rem₁' snap₂' st'' sessRem'' cap0'' cap1'' c_out
          hPostOut hFitsC0' hFitsS2' htU hqP hqG hqGM hwP hDec' hIP' hFitF2' (hSCLe'.trans hSCLe)
          hGOut hParOut hpcOut hC0Out hC1Out hBk1Out hBk2Out hF2Out hSCOut hALOut hAPGeOut hAPEndOut
          hUnpOut hR1Out hMem1Out hR2Out hMem2Out
          (fun j => (hAdvOut j).trans ((hFrR1 _ (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val))).trans
            ((hFrGR _ (reg_not_mem_of_val (by fspc2c_val))).trans (hFrExFA _ (Or.inr (by dsimp [flatRShift]; omega))))))
          (fun ci hci hMem => (hCtrlOut ci hci hMem).trans ((hFrR1 _ (reg_ne_of_val (by fspc2c_val)) (reg_ne_of_val (by fspc2c_val))).trans
            ((hFrGR _ (reg_not_mem_of_val (by fspc2c_val))).trans (hFrExFA _ (Or.inr (by simp at hMem; rcases hMem with rfl | rfl | rfl | rfl <;> simp))))))
          (fun u hu => (hMem0Out u hu).trans (by rw [hmemR1, hMemOut1_gr u (Or.inl hu)]; exact hMem0Ex u hu))
          (fun j hj => (hSlot0Out j hj).trans (by rw [hmemR1, hMemOut1_gr _ (Or.inr (by have := flatSlot_ge_three_bank w slotWords 0; omega))]; exact hSlot0Ex j hj))
          hTimeOut

end CliResumeBridge

/-! ## §2. Top-Level Stage-2 Execution (`flatCliSub_exec`) & `AdvSubWhere` Constructors -/

section CliStage2Top

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- Complete Stage-2 `AdvSubWhere.exec` for the Bank-`0..3` CLI 2-stage coroutine (`depth = 0`,
`numCallers = 1`, `entryOff = 0`, `qRetOff = flatCliSubQRetOff p_A R₁ R₂`), covering all 5
`FlatCliMid` variants (`.aborted`, `.done`, `.pausedInit`, `.pausedHandle`, `.pausedFin`). -/
theorem flatCliSub_exec {ιG0 ιG1 ιT1 ιT2 ιP ιOut : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
    {Prim : OracleSpec ιP} {spec_out : OracleSpec ιOut}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {Pt : Type} [BitCodec Pt]
    {ℓ r_A K₀ K₁ w slotWords T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
      n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess
      nAns_sess callerBase : ℕ}
    {ans_A : G₀.Domain → ℕ}
    {ansG1 : G₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}
    {G_geom : BankGeom w slotWords} {p_A : RAMProgram r_A} {dOut : Bool}
    {kindOf0 : G₀.Domain → Fin K₀} {counts0 : Fin K₀ → ℕ}
    {R₁ : OracleRAMTransducer} {hr₁ : R₁.r ≤ 256}
    {ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool}
    {kindOf1 : G₁.Domain → Fin K₁} {counts1 : Fin K₁ → ℕ}
    {g1KindInit : Fin K₁ → Prop} {qG_step : G₀.Domain → ℕ} {g1KindStep : G₀.Domain → Fin K₁ → Prop}
    {g1KindFin : Fin K₁ → Prop}
    {R₂ : TwoStageRAMTransducer} {hr₂ : R₂.r ≤ 256}
    {ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool}
    {dfltCtx : PrefixCtx} {flip : Bool}
    {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
    {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    (AE : AmbEnv Prim bPrim (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ)
      spec_out ansOut mode clsP)
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (hPrimCls0 : AE.PE.primCls = 0)
    (hMidEq : ∀ afterDPC, AE.PE.midPrimHubPC afterDPC - (if HE.isCoin then 325 else 81) = afterDPC)
    (hSimAmb : ∀ pq : (MPrimGA ℓ Pt).Domain,
      AE.simAmb (.inl ⟨pq⟩) =
        (fun a : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } =>
          (⟨a.1, (shortAnsAt_hybCoin_inl_iff (Pt := Pt) (w := w) pq a.1).2 a.2⟩ :
            { a : (HybS0 w ℓ Pt).Range (.inl ⟨pq⟩) // ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ) (.inl ⟨pq⟩) a }))
        <$> HE.simMPrim pq)
    (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
      T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
      qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
      Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess InvR1 InvPre InvPaused InvDone
      InvPost InvFin)
    (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :
    ∀ {σ_ext β : Type}
      {maxTime abortPC dPC faultPC basePC qUpPC hDonePC : ℕ}
      {extraRets : List ℕ} {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
      (_hMode : ModeSpec mode spec_out w clsP)
      (_H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
        (flatCliSubRetTargets p_A R₁ R₂ basePC ++ extraRets) faultPC p)
      (_hCallerFit : Fits w (1 + extraRets.length))
      (_hProg : ProgAt p basePC
        (flatCliSubCode HE.isCoin w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂ basePC qUpPC hDonePC
          (AE.PE.midPrimHubPC (dPC + queryDispatchLen mode)) faultPC))
      (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
      (parentReserve : σ_ext → ℕ)
      (parentInv : σ_ext → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop)
      (_hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain (flatRShift + r_A))},
        parentInv st c₁ →
        (∀ rg, IsSavedAbove AE.PE.primCls 0 rg → c₂.data.regs rg = c₁.data.regs rg) →
        (∀ addr, IsSavedMemAbove w slotWords 0 addr → c₂.data.mem addr = c₁.data.mem addr) →
        parentInv st c₂)
      (stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
        (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
            OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
      (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
      (_hStepGame : ∀ (sq : (SessGA ℓ).Domain) (st : σ_ext) (cap0 cap1 bRem qUsed : ℕ)
        (c_up : RAMCfg (linkRegs rChain (flatRShift + r_A)))
        (K_after : { a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
        qPredSess sq → (BitCodec.encode sq).length ≤ n_sess →
        GlobalStateInv w c_up → parentInv st c_up →
        c_up.data.regs (capReg 0) = cap0 → c_up.data.regs (capReg 1) = cap1 →
        c_up.pc = qUpPC →
        c_up.data.regs regOutPtr = upGQSlot w slotWords 0 →
        c_up.data.regs regOutLen = (BitCodec.encode sq).length →
        unpackWords w c_up.data.mem (upGQSlot w slotWords 0) (BitCodec.encode sq).length = BitCodec.encode sq →
        c_up.time + bRem + parentReserve st ≤ maxTime → qUsed ≤ Q_P1_tot + Q_P2_tot →
        (∀ (ans : { a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a })
          (ansBits : List Bool) (st' : σ_ext) (cap0' cap1' qParent : ℕ)
          (cRet : RAMCfg (linkRegs rChain (flatRShift + r_A))),
          BitCodec.encode (⟨sq, ans.1⟩ : Σ q', (SessGA ℓ).Range q') = BitCodec.encode sq ++ ansBits →
          ansBits.length ≤ ansSess sq →
          GlobalStateInv w cRet → parentInv st' cRet →
          cRet.data.regs (capReg 0) = cap0' → cRet.data.regs (capReg 1) = cap1' →
          cRet.pc = basePC + flatCliSubQRetOff p_A R₁ R₂ →
          cRet.data.regs regALen = ansBits.length →
          unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
          (4 + 0) * bankSz w ≤ cRet.data.regs regAPtr →
          (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
            (slotBase w slotWords (4 + 3 * 0) ≤ cRet.data.regs regAPtr ∧
              cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
          (∀ rg, IsSavedBelow 0 rg → cRet.data.regs rg = c_up.data.regs rg) →
          (∀ addr, IsSavedMemBelow w slotWords 0 addr → cRet.data.mem addr = c_up.data.mem addr) →
          cRet.time + bRem + parentReserve st' ≤ maxTime →
          cRet.queries = c_up.queries + qParent →
          CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
            (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime cRet))
            (K_after ans st')) →
        CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_up))
          (stepGame sq st K_after))
      (_hExit : ∀ (b : Bool) (st : σ_ext) (cap0 cap1 qUsed : ℕ)
        (c_done : RAMCfg (linkRegs rChain (flatRShift + r_A))),
        GlobalStateInv w c_done → parentInv st c_done →
        c_done.data.regs (capReg 0) = cap0 → c_done.data.regs (capReg 1) = cap1 →
        c_done.pc = hDonePC →
        Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
        (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
          (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)), x < (4 + 0) * bankSz w) →
        decodeOrDefault false
          (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
        c_done.time + parentReserve st ≤ maxTime → qUsed ≤ Q_P1_tot + Q_P2_tot →
        CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_done))
          (K_halt b st))
      (_a : Unit) (st₀ : σ_ext) (cap0 cap1 : ℕ) (c_in : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      GlobalStateInv w c_in →
      InitBelow w (flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A
        kindOf0 counts0 R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1
        counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂
        InvR1 InvPaused InvDone o) 0 c_in →
      parentInv st₀ c_in →
      c_in.data.regs (capReg 0) = cap0 → c_in.data.regs (capReg 1) = cap1 →
      c_in.pc = basePC + 0 →
      unpackWords w c_in.data.mem (upGQSlot w slotWords 0) 0 = BitCodec.encode () →
      c_in.time + flatCliMinCost (Pt := Pt) (ℓ := ℓ) w callerBase T_A Q_A Sp_A n_A nAns_A ans_A p_A
        kindOf0 counts0 R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1
        counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot n_sess
        nAns_sess InvR1 InvPaused InvDone o + parentReserve st₀ ≤ maxTime →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_in))
        (foldSub AE.simAmb stepGame K_halt
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + SessGA ℓ)
            (ansBudgetSum (hybS0CapBudget (Pt := Pt) w ℓ) ansSess))
            (flatCliStage2Comp w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁ qFuelA
              T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit
              qG_step g1KindStep qG_fin g1KindFin R₂ ws₂ flip Q_P2_tot Q_G2_tot qFuel₂
              InvR1 InvPaused InvDone o))
          st₀) := by
  intro σ_ext β maxTime abortPC dPC faultPC basePC qUpPC hDonePC extraRets p
    hMode H hCallerFit hProg Rel_final parentReserve parentInv hParentPres0
    stepGame K_halt hStepGame0 hExitH0 _ st₀ cap0 cap1 c_in hGIn hInit hParIn hC0In hC1In hpcIn _ hTimeIn
  have hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain (flatRShift + r_A))},
      parentInv st c₁ →
      (∀ rg, IsSavedAbove 0 0 rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords 0 addr → c₂.data.mem addr = c₁.data.mem addr) →
      parentInv st c₂ := by rw [← hPrimCls0]; exact hParentPres0
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hPow := G_geom.pow_eq
  have hBPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  -- Unwrap `capInrChal Q_G2_tot` and `liftMPrimToHybS0`
  unfold flatCliStage2Comp
  rw [foldSub_capInrChal_eq, foldSub_liftMPrimToHybS0_eq AE.simAmb HE.simMPrim hSimAmb]
  -- Define all PC labels matching `flatCliSubCode`
  let doneEntryPC := basePC + 4
  let uR2FinPC := doneEntryPC + 8
  let pausedEntryPC := uR2FinPC + relocCallUnit2ALen R₂.finishP
  let uR2ResPC := pausedEntryPC + 6
  let resAbortChkPC := uR2ResPC + relocCallUnit2ALen R₂.resumeP
  let r1GameRetPC := resAbortChkPC + 1
  let uR1InitPC := r1GameRetPC + 59
  let loadAdvPC := uR1InitPC + relocCallUnit2ALen R₁.initP
  let advBasePC := loadAdvPC + 2
  let advQBridgePC := advBasePC + advUnitLenF p_A
  let uR1HandlePC := advQBridgePC + 56
  let advQRetPC := uR1HandlePC + relocCallUnit2ALen R₁.handleP
  let advHaltPC := advQRetPC + 52
  let advFuelZeroPC := advHaltPC + 6
  let uR1FinPC := advHaltPC + 12
  let r1HaltPC := uR1FinPC + relocCallUnit2ALen R₁.finishP
  let r1FuelZeroPC := r1HaltPC + 6
  let abortSubPC := r1HaltPC + 8
  let r1QRouterPC := abortSubPC + 3
  let uR2PostPC := r1QRouterPC + 87
  let postAbortChkPC := uR2PostPC + relocCallUnit2ALen R₂.handlePostP
  let sessRouterPC := postAbortChkPC + 2
  let sessBridgePC := sessRouterPC + 5
  let qRetPC := sessBridgePC + 60
  let r1PrimCallPC := qRetPC + 53
  let r2PrimCallPC := r1PrimCallPC + 2
  let primCallPC := r2PrimCallPC + 1
  let hybRetPC := primCallPC + 69
  let r2DispIdxPC := hybRetPC + 1
  let r1DispIdxPC := r2DispIdxPC + 7
  let r2DispPCs := [relocCallDispPC2 uR2ResPC R₂.resumeP, relocCallDispPC2 uR2PostPC R₂.handlePostP, relocCallDispPC2 uR2FinPC R₂.finishP]
  let r1DispPCs := [relocCallDispPC2 uR1InitPC R₁.initP, relocCallDispPC2 uR1HandlePC R₁.handleP, relocCallDispPC2 uR1FinPC R₁.finishP]
  have hQRetEq : qRetPC = basePC + flatCliSubQRetOff p_A R₁ R₂ := by
    dsimp only [qRetPC, sessBridgePC, sessRouterPC, postAbortChkPC, uR2PostPC, r1QRouterPC,
      abortSubPC, r1HaltPC, uR1FinPC, advHaltPC, advQRetPC, uR1HandlePC, advQBridgePC, advBasePC,
      loadAdvPC, uR1InitPC, r1GameRetPC, resAbortChkPC, uR2ResPC, pausedEntryPC, uR2FinPC,
      doneEntryPC]
    unfold flatCliSubQRetOff; omega
  have hRetTgtEq : flatCliSubRetTargets p_A R₁ R₂ basePC = [primCallPC + 1 + 34] := by
    unfold flatCliSubRetTargets; congr 1
    dsimp only [primCallPC, r2PrimCallPC, r1PrimCallPC]; rw [hQRetEq]
  rw [hRetTgtEq] at H
  -- Slice all segments of `flatCliSubCode` via `ProgAt.split_append`
  unfold flatCliSubCode at hProg
  dsimp only at hProg
  rw [hMidEq (dPC + queryDispatchLen mode)] at hProg
  simp only [List.append_assoc] at hProg
  obtain ⟨hPEntry, hR01⟩ := ProgAt.split_append hProg
  rw [show basePC + 4 = doneEntryPC from rfl] at hR01
  obtain ⟨hPLoadB, hR02⟩ := ProgAt.split_append hR01
  rw [flatLoadBoolPairCode_length] at hR02
  obtain ⟨hPFinPh, hR03⟩ := ProgAt.split_append hR02
  have hProgDoneLoad : ProgAt p doneEntryPC (flatLoadBoolPairCode (2 * bankSz w) fcBit2 flip ++ [.const fcR2SavePh 2]) :=
    progAt_append_c2c hPLoadB (by simpa [flatLoadBoolPairCode_length] using hPFinPh)
  rw [show doneEntryPC + 7 + 1 = uR2FinPC by omega] at hR03
  obtain ⟨hProgR2Fin, hR04⟩ := ProgAt.split_append hR03
  rw [relocCallUnit2A_length] at hR04
  obtain ⟨hProgFlip, hR05⟩ := ProgAt.split_append hR04
  rw [flatLoadFlipCode_length] at hR05
  obtain ⟨hPResPh, hR06⟩ := ProgAt.split_append hR05
  have hpResPh : p[pausedEntryPC + 5]? = some (.const fcR2SavePh 0) := by
    simpa using hPResPh 0 (by simp)
  rw [show pausedEntryPC + 5 + 1 = uR2ResPC by omega] at hR06
  obtain ⟨hProgR2Res, hR07⟩ := ProgAt.split_append hR06
  rw [relocCallUnit2A_length] at hR07
  obtain ⟨hPResAb0, hR08⟩ := ProgAt.split_append hR07
  have hpResAb : p[resAbortChkPC]? = some (.branch (.eq regALen regZero) abortSubPC) := by
    simpa using hPResAb0 0 (by simp)
  rw [show resAbortChkPC + 1 = r1GameRetPC from rfl] at hR08
  obtain ⟨hProgGameRet, hR09⟩ := ProgAt.split_append hR08
  rw [flatR1GameRetCode_length, show r1GameRetPC + 59 = uR1InitPC from rfl] at hR09
  obtain ⟨hProgR1Init, hR10⟩ := ProgAt.split_append hR09
  rw [relocCallUnit2A_length] at hR10
  obtain ⟨hProgLoadAdv, hR11⟩ := ProgAt.split_append hR10
  rw [flatLoadEmptyCode_length, show loadAdvPC + 2 = advBasePC from rfl] at hR11
  obtain ⟨hProgAdv, hR12⟩ := ProgAt.split_append hR11
  rw [compileAdvUnit_length_eq_advUnitLenF, show advBasePC + advUnitLenF p_A = advQBridgePC from rfl] at hR12
  obtain ⟨hProgAdvQB, hR13⟩ := ProgAt.split_append hR12
  rw [flatAdvQBridgeCode_length, show advQBridgePC + 56 = uR1HandlePC from rfl] at hR13
  obtain ⟨hProgR1Handle, hR14⟩ := ProgAt.split_append hR13
  rw [relocCallUnit2A_length] at hR14
  obtain ⟨hProgAdvQR, hR15⟩ := ProgAt.split_append hR14
  rw [flatAdvQRetCode_length, show advQRetPC + 52 = advHaltPC from rfl] at hR15
  obtain ⟨hProgAdvHalt, hR16⟩ := ProgAt.split_append hR15
  rw [flatAdvHaltCode_length, show advHaltPC + 12 = uR1FinPC from rfl] at hR16
  obtain ⟨hProgR1Fin, hR17⟩ := ProgAt.split_append hR16
  rw [relocCallUnit2A_length] at hR17
  obtain ⟨hProgR1Ext, hR18⟩ := ProgAt.split_append hR17
  rw [extractBoolBitCode_length] at hR18
  obtain ⟨hP18, hR19⟩ := ProgAt.split_append hR18
  have hpR1HaltJmp : p[r1HaltPC + 5]? = some (.jump doneEntryPC) := by simpa using hP18 0 (by simp)
  have hpR1FZSet : p[r1FuelZeroPC]? = some (.const fcBit2 0) := by
    rw [show r1FuelZeroPC = r1HaltPC + 5 + 1 by omega]; exact hP18 1 (by simp)
  have hpR1FZJmp : p[r1FuelZeroPC + 1]? = some (.jump doneEntryPC) := by
    rw [show r1FuelZeroPC + 1 = r1HaltPC + 5 + 2 by omega]; exact hP18 2 (by simp)
  have hProgAbort : ProgAt p abortSubPC [.const regAPtr (2 * bankSz w), .const regALen 0, .jump hDonePC] := by
    intro i hi
    have h := hP18 (3 + i) (by simp at hi ⊢; omega)
    rw [show abortSubPC + i = r1HaltPC + 5 + (3 + i) by omega]
    rcases i with _ | _ | _ | i <;> [exact h; exact h; exact h; (simp at hi; omega)]
  rw [show r1HaltPC + 5 + 6 = r1QRouterPC by omega] at hR19
  obtain ⟨hProgR1Router, hR20⟩ := ProgAt.split_append hR19
  rw [flatR1GameQCode_length, show r1QRouterPC + 87 = uR2PostPC from rfl] at hR20
  obtain ⟨hProgR2Post, hR21⟩ := ProgAt.split_append hR20
  rw [relocCallUnit2A_length] at hR21
  obtain ⟨hP21, hR22⟩ := ProgAt.split_append hR21
  have hpPostAb : p[postAbortChkPC]? = some (.branch (.eq regALen regZero) abortSubPC) := by
    simpa using hP21 0 (by simp)
  have hpPostJmp : p[postAbortChkPC + 1]? = some (.jump r1GameRetPC) := by
    simpa using hP21 1 (by simp)
  have hProgSessRouter : ProgAt p sessRouterPC
      [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
       .branch (.eq regTmp1 regZero) sessBridgePC,
       .branch (.eq fcSessCap regZero) abortSubPC,
       .bin .sub fcSessCap fcSessCap regOne] := by
    intro i hi
    have h := hP21 (2 + i) (by simp at hi ⊢; omega)
    rw [show sessRouterPC + i = postAbortChkPC + (2 + i) by omega]
    rcases i with _ | _ | _ | _ | _ | i <;> [exact h; exact h; exact h; exact h; exact h; (simp at hi; omega)]
  rw [show postAbortChkPC + 7 = sessBridgePC by omega] at hR22
  obtain ⟨hProgSessBridge, hR23⟩ := ProgAt.split_append hR22
  rw [flatR2SessBridgeCode_length, show sessBridgePC + 60 = qRetPC from rfl] at hR23
  obtain ⟨hPQRetBody, hR24⟩ := ProgAt.split_append hR23
  rw [flatR2SessRetCode_length] at hR24
  obtain ⟨hP24, hR25⟩ := ProgAt.split_append hR24
  have hProgQRet : ProgAt p qRetPC
      (flatR2SessRetCode w slotWords qRetPC ++ [.copy regRetIdx fcR2SaveRet, .jump r2DispIdxPC]) :=
    progAt_append_c2c hPQRetBody (by
      intro i hi; rcases i with _ | _ | i
      · rw [flatR2SessRetCode_length]; exact hP24 0 (by simp)
      · rw [flatR2SessRetCode_length]; exact hP24 1 (by simp)
      · simp at hi)
  have hProgR1Prim : ProgAt p r1PrimCallPC [.const fcHybOwner 0, .jump primCallPC] := by
    intro i hi
    have h := hP24 (2 + i) (by simp at hi ⊢; omega)
    rw [show r1PrimCallPC + i = qRetPC + 51 + (2 + i) by omega]
    rcases i with _ | _ | i <;> [exact h; exact h; simp at hi]
  have hPPrimHdr : ProgAt p r2PrimCallPC [.const fcHybOwner 1, .const (regHubCaller hrChain) 0] := by
    intro i hi
    have h := hP24 (4 + i) (by simp at hi ⊢; omega)
    rw [show r2PrimCallPC + i = qRetPC + 51 + (4 + i) by omega]
    rcases i with _ | _ | i <;> [exact h; exact h; simp at hi]
  rw [show qRetPC + 51 + 6 = primCallPC + 1 by omega] at hR25
  obtain ⟨hPHyb, hR26⟩ := ProgAt.split_append hR25
  rw [flatHybCallCode_length, show primCallPC + 1 + 68 = hybRetPC by omega] at hR26
  obtain ⟨hPHybBr, hR27⟩ := ProgAt.split_append hR26
  rw [show hybRetPC + 1 = r2DispIdxPC from rfl] at hR27
  obtain ⟨hPIdxR2, hPIdxR1⟩ := ProgAt.split_append hR27
  have hProgPrimR2 : ProgAt p r2PrimCallPC
      ([.const fcHybOwner 1, .const (regHubCaller hrChain) 0] ++
        flatHybCallCode HE.isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) hybRetPC ++
        [.branch (.eq fcHybOwner regZero) r1DispIdxPC] ++
        idxTableCode fcR2SavePh regTmp1 0 r2DispPCs faultPC) :=
    progAt_append_c2c
      (progAt_append_c2c
        (progAt_append_c2c hPPrimHdr (by simpa [show r2PrimCallPC + 2 = primCallPC + 1 by omega] using hPHyb))
        (by simpa [List.length_append, flatHybCallCode_length, show r2PrimCallPC + (2 + 68) = hybRetPC by omega] using hPHybBr))
      (by simpa [List.length_append, flatHybCallCode_length, show r2PrimCallPC + (2 + 68 + 1) = r2DispIdxPC by omega] using hPIdxR2)
  have hProgPrim : ProgAt p r2PrimCallPC
      ([.const fcHybOwner 1, .const (regHubCaller hrChain) 0] ++
        flatHybCallCode HE.isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) hybRetPC ++
        [.branch (.eq fcHybOwner regZero) r1DispIdxPC] ++
        idxTableCode fcR2SavePh regTmp1 0 r2DispPCs faultPC ++
        idxTableCode fcR1SavePh regTmp1 0 r1DispPCs faultPC) :=
    progAt_append_c2c hProgPrimR2
      (by simpa [List.length_append, flatHybCallCode_length, idxTableCode_length, r2DispPCs,
        show r2PrimCallPC + (2 + 68 + 1 + 7) = r2DispIdxPC + 7 by omega] using hPIdxR1)
  let E : FlatCliStage2Env (Q_P_sub := Q_P1_tot + Q_P2_tot) (extraRets := extraRets) (p := p)
      (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
      (maxTime := maxTime) HE S Rel_final parentReserve parentInv stepGame K_halt :=
    ⟨hMode, doneEntryPC, uR2FinPC, pausedEntryPC, uR2ResPC, resAbortChkPC, r1GameRetPC,
     advBasePC, advQBridgePC, uR1HandlePC, advQRetPC, advHaltPC, advFuelZeroPC, uR1FinPC,
     r1HaltPC, r1FuelZeroPC, abortSubPC, r1QRouterPC, uR2PostPC, postAbortChkPC, sessRouterPC,
     sessBridgePC, qRetPC, r1PrimCallPC, r2PrimCallPC, primCallPC, hybRetPC, r2DispIdxPC,
     r1DispIdxPC, r2DispPCs, r1DispPCs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, hCallerFit, H, by simp [r2DispPCs], rfl, rfl, rfl, by simp [r1DispPCs], rfl, rfl,
     hProgDoneLoad, hProgR2Fin, hProgFlip, hpResPh, hProgR2Res, hpResAb, hProgGameRet, hProgAdv,
     hProgAdvQB, hProgR1Handle, hProgAdvQR, hProgAdvHalt, hProgR1Fin, hProgR1Ext, hpR1HaltJmp,
     hpR1FZSet, hpR1FZJmp, hProgAbort, hProgR1Router, hProgR2Post, hpPostAb, hpPostJmp,
     hProgSessRouter, hProgSessBridge, hProgQRet, hProgR1Prim, hProgPrim, hParentPres,
     by rw [hQRetEq]; exact hStepGame0, hExitH0⟩
  have hMinCostGe : 20 ≤ flatCliMinCost (Pt := Pt) (ℓ := ℓ) w callerBase T_A Q_A Sp_A n_A nAns_A ans_A p_A
      kindOf0 counts0 R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1
      counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot n_sess
      nAns_sess InvR1 InvPaused InvDone o := by
    unfold flatCliMinCost; cases o.2 <;> dsimp only <;> ((try split_ifs) <;> omega)
  -- Step 1: `.const fcSessCap Q_G2_tot`
  let s1 := RAMCfg.mk (basePC + 1) (c_in.data.set fcSessCap Q_G2_tot) (c_in.time + 1) c_in.queries c_in.touched
  have eSetCap : ramExec (spec := spec_out) w p maxTime c_in = ramExec w p maxTime s1 := by
    simpa [s1, hpcIn] using exec_const (spec := spec_out) (maxTime := maxTime) c_in
      (by rw [hpcIn, Nat.add_zero]; exact hPEntry 0 (by simp)) S.hFitQGSess (by omega)
  have hFrS1 : ∀ rg, rg ≠ fcSessCap → s1.data.regs rg = c_in.data.regs rg :=
    fun _ h => Function.update_of_ne h _ _
  have hGs1 : GlobalStateInv w s1 := fsp_mkGInv_frame (W := [fcSessCap]) hGIn
    (fun rg h => hFrS1 rg (by simpa using h))
    (reg_not_mem_of_val (by fspc2c_val)) (reg_not_mem_of_val (by fspc2c_val))
    (reg_not_mem_of_val (by fspc2c_val)) (fun cls => reg_not_mem_of_val (by fspc2c_val))
    hGIn.hMemFits hGIn.hTouched
  have hParS1 : parentInv st₀ s1 := hParentPres hParIn
    (fun rg hAbv => hFrS1 rg (isSavedAbove_ne_fA hAbv _)) (fun _ _ => rfl)
  have hPrim1Mono : flatCliPrimStepCost1 0 R₁ ≤ flatCliPrimStepCost1 callerBase R₁ := by
    unfold flatCliPrimStepCost1; omega
  have hPrim2Mono : flatCliPrimStepCost2 0 R₂ ≤ flatCliPrimStepCost2 callerBase R₂ := by
    unfold flatCliPrimStepCost2; omega
  obtain ⟨⟨hBaseInit, _⟩, _, _⟩ := hInit
  rcases o with ⟨ctx, mid⟩
  obtain ⟨hBk1Init, hBk2Init, hF2Init, hMidInit⟩ := hBaseInit
  have hBk1S1 : s1.data.regs fcBank1 = bankSz w := (hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans hBk1Init
  have hBk2S1 : s1.data.regs fcBank2 = 2 * bankSz w := (hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans hBk2Init
  have hF2S1 : s1.data.regs fcFuel2P = qFuel₂ := (hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans hF2Init
  have hC0S1 : s1.data.regs (capReg 0) = cap0 := (hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans hC0In
  have hC1S1 : s1.data.regs (capReg 1) = cap1 := (hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans hC1In
  have hPausedBaseS1 : ∀ {p₁ : RAMProgram R₁.r} {T_r1 phVal k1 : ℕ} {g1q : G₁.Domain}
      {snap₂ : RAMSnapshot R₂.r} {c_R1 : RAMCfg R₁.r} {ptr1 len1 outR1 outLen1 : Fin R₁.r},
      flatCliPausedR1Base w slotWords n_1 p₁ T_r1 hr₁ hr₂ phVal g1q snap₂ c_R1
        ptr1 len1 outR1 outLen1 k1 c_in.data.mem (fun k => c_in.data.regs (fA k)) →
      flatCliPausedR1Base w slotWords n_1 p₁ T_r1 hr₁ hr₂ phVal g1q snap₂ c_R1
        ptr1 len1 outR1 outLen1 k1 s1.data.mem (fun k => s1.data.regs (fA k)) := by
    intro _ _ _ _ _ _ _ _ _ _ _ ⟨hP, hPh, hR2, hM2, hR1, hM1, hOL, hSO, hSR, hSL, hUnp, hF2, hF1,
      hSt, hpQ, hLE, hLL, hPT, hQL, hFQ, hIQ⟩
    exact ⟨(hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans hP, (hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans hPh,
      fun i => (hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans (hR2 i), hM2,
      fun i => (hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans (hR1 i), hM1, hOL,
      (hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans hSO, (hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans hSR,
      (hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans hSL, hUnp, hF2, hF1, hSt, hpQ, hLE, hLL, hPT, hQL, hFQ, hIQ⟩
  have hGoPaused : c_in.data.regs fcPaused = 1 →
      ramExec (spec := spec_out) w p maxTime c_in =
        ramExec (spec := spec_out) w p maxTime
          (RAMCfg.mk pausedEntryPC s1.data (s1.time + 2) s1.queries s1.touched) := fun hFP1 => by
    have hFPS1 : s1.data.regs fcPaused = 1 := (hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans hFP1
    let s2 := RAMCfg.mk (basePC + 2) s1.data (s1.time + 1) s1.queries s1.touched
    have e1 : ramExec (spec := spec_out) w p maxTime s1 = ramExec w p maxTime s2 :=
      exec_branch_eq_false s1 (hPEntry 1 (by simp)) (by rw [hFPS1, hGs1.hZero]; decide) (by dsimp [s1]; omega)
    have e2 : ramExec (spec := spec_out) w p maxTime s2 =
        ramExec w p maxTime (RAMCfg.mk pausedEntryPC s1.data (s1.time + 2) s1.queries s1.touched) :=
      exec_branch_eq_true s2 (hPEntry 2 (by simp))
        (by change s1.data.regs fcPaused = s1.data.regs regOne; rw [hFPS1, hGs1.hOne]) (by dsimp [s2, s1]; omega)
    exact eSetCap.trans (e1.trans e2)
  cases mid with
  | aborted =>
      have hFPS1 : s1.data.regs fcPaused = 2 := (hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans hMidInit
      let s2 := RAMCfg.mk (basePC + 2) s1.data (s1.time + 1) s1.queries s1.touched
      let s3 := RAMCfg.mk (basePC + 3) s2.data (s2.time + 1) s2.queries s2.touched
      let s4 := RAMCfg.mk abortSubPC s3.data (s3.time + 1) s3.queries s3.touched
      have e1 : ramExec (spec := spec_out) w p maxTime s1 = ramExec w p maxTime s2 :=
        exec_branch_eq_false s1 (hPEntry 1 (by simp)) (by rw [hFPS1, hGs1.hZero]; decide) (by dsimp [s1]; omega)
      have e2 : ramExec (spec := spec_out) w p maxTime s2 = ramExec w p maxTime s3 :=
        exec_branch_eq_false s2 (hPEntry 2 (by simp)) (by change s1.data.regs fcPaused ≠ s1.data.regs regOne; rw [hFPS1, hGs1.hOne]; decide) (by dsimp [s2, s1]; omega)
      have e3 : ramExec (spec := spec_out) w p maxTime s3 = ramExec w p maxTime s4 :=
        exec_jump s3 (hPEntry 3 (by simp)) (by dsimp [s3, s2, s1]; omega)
      rw [eSetCap, e1, e2, e3]; simp only [flatCliStage2Raw, simulateQ_pure, foldSub_pure]
      exact E.toR2Env.execAbort { hGs1 with } (hParentPres hParS1 (fun _ _ => rfl) (fun _ _ => rfl)) rfl hC0S1 hC1S1 (by dsimp [s4, s3, s2, s1]; omega)
  | done b₂ snap₂ =>
      obtain ⟨hFP0, hBit2, hR2Snap, hMem2Snap, hFitsSnap, hExDone⟩ := hMidInit
      obtain ⟨tR2, qP2, wP2, ⟨_, hInvDone⟩, hCostLe⟩ :=
        flatCliMinCost_done_spec (Pt := Pt) (ℓ := ℓ) (w := w) (callerBase := callerBase) (T_A := T_A)
          (Q_A := Q_A) (Sp_A := Sp_A) (n_A := n_A) (nAns_A := nAns_A) (ans_A := ans_A) (qFuelA := qFuelA)
          (T_R1_tot := T_R1_tot) (Q_P1_tot := Q_P1_tot) (Q_G1_tot := Q_G1_tot) (W_P1_tot := W_P1_tot)
          (n_1 := n_1) (nAns_1 := nAns_1) (qG_init := qG_init) (Q_P2_tot := Q_P2_tot)
          (Q_G2_tot := Q_G2_tot) (n_sess := n_sess) (nAns_sess := nAns_sess) (qG_fin := qG_fin)
          (p_A := p_A) (kindOf0 := kindOf0) (counts0 := counts0) (R₁ := R₁) (ws₁ := ws₁)
          (ansG1 := ansG1) (kindOf1 := kindOf1) (counts1 := counts1) (g1KindInit := g1KindInit)
          (qG_step := qG_step) (g1KindStep := g1KindStep) (g1KindFin := g1KindFin) (R₂ := R₂)
          (InvR1 := InvR1) (InvPaused := InvPaused) (ctx := ctx) (b₂ := b₂) hExDone
      let s2 := RAMCfg.mk doneEntryPC s1.data (s1.time + 1) s1.queries s1.touched
      have e1 : ramExec (spec := spec_out) w p maxTime s1 = ramExec w p maxTime s2 :=
        exec_branch_eq_true s1 (hPEntry 1 (by simp))
          (by rw [hGs1.hZero]; exact (hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans hFP0) (by dsimp [s1]; omega)
      rw [eSetCap, e1]
      have hStage2Eq : flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁ qFuelA
          T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit qG_step
          g1KindStep qG_fin g1KindFin R₂ ws₂ flip Q_P2_tot qFuel₂ InvR1 InvPaused InvDone (ctx, .done b₂ snap₂) =
          flatCliStage2R2Fin w R₂ flip b₂ snap₂ := by unfold flatCliStage2Raw; dsimp only; simp only [hExDone, ↓reduceIte]
      rw [hStage2Eq]
      have hMulP2 := Nat.mul_le_mul_right qP2 hPrim2Mono
      exact E.execR2Finish tR2 qP2 wP2 snap₂ b₂ st₀ Q_G2_tot cap0 cap1 s2
        (S.hR2DoneToFin _ _ _ _ hInvDone) hFitsSnap { hGs1 with } (hParentPres hParS1 (fun _ _ => rfl) (fun _ _ => rfl)) rfl hC0S1 hC1S1 hBk2S1
        ((hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans hBit2) (by simp [s2, s1, RAMData.set]) S.hFitQGSess
        (fun i => (hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans (hR2Snap i)) hMem2Snap
        (by dsimp only [s2, s1]; unfold flatCliRemTime at hCostLe; omega)
  | pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 =>
      obtain ⟨hFAInit, hAdv0Init, hMem0Init, hPBase, hExInit⟩ := hMidInit
      obtain ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hValid, hCostLe⟩ :=
        flatCliMinCost_pausedInit_spec (Pt := Pt) (ℓ := ℓ) (w := w) (callerBase := callerBase) (T_A := T_A)
          (Q_A := Q_A) (Sp_A := Sp_A) (n_A := n_A) (nAns_A := nAns_A) (ans_A := ans_A) (qFuelA := qFuelA)
          (T_R1_tot := T_R1_tot) (Q_P1_tot := Q_P1_tot) (Q_G1_tot := Q_G1_tot) (W_P1_tot := W_P1_tot)
          (n_1 := n_1) (nAns_1 := nAns_1) (qG_init := qG_init) (Q_P2_tot := Q_P2_tot)
          (Q_G2_tot := Q_G2_tot) (n_sess := n_sess) (nAns_sess := nAns_sess) (qG_fin := qG_fin)
          (p_A := p_A) (kindOf0 := kindOf0) (counts0 := counts0) (R₁ := R₁) (ws₁ := ws₁)
          (ansG1 := ansG1) (kindOf1 := kindOf1) (counts1 := counts1) (g1KindInit := g1KindInit)
          (qG_step := qG_step) (g1KindStep := g1KindStep) (g1KindFin := g1KindFin) (R₂ := R₂)
          (InvR1 := InvR1) (InvPaused := InvPaused) (InvDone := InvDone) (ctx := ctx) (k1 := k1) hExInit
      obtain ⟨hCR1T, _, _, _, _, htR1Eq, hInvP, qP_u, qG_u, wP_u, hqPSp, hqGSp, hwPSp, hPausedR1⟩ := hValid
      let s3 := RAMCfg.mk pausedEntryPC s1.data (s1.time + 2) s1.queries s1.touched
      rw [hGoPaused hPBase.1]; unfold flatCliStage2Raw; dsimp only; simp only [hExInit, ↓reduceIte]
      have hMulP1 := Nat.mul_le_mul_right qP1 hPrim1Mono
      have hMulP2 := Nat.mul_le_mul_right qP2 hPrim2Mono
      refine flatCli_resume_r1_exec E ⟨0, by decide⟩ uR1InitPC loadAdvPC R₁.initP rfl S.hR1InitSitesFit
        (flatCliDispR1_ge_init R₁) hProgR1Init g1KindInit
        (tR1_0 := T_R1_tot) (qP1_0 := Q_P1_tot) (qG1_0 := Q_G1_tot) (wP1_0 := W_P1_tot)
        (tR1 := tR1) (qP1 := qP1) (qG1 := qG1) (wP1 := wP1) (qP_u := qP_u) (qG_u := qG_u)
        (wP_u := wP_u) (tR2 := tR2) (qP2 := qP2) (wP2 := wP2)
        (tReserve := T_A + flatCliAdvQCost n_A nAns_A p_A * Q_A + 82)
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) le_rfl
        counts1 rem₁ g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
        ⟨hCR1T, htR1Eq⟩ ⟨hqPSp, hqGSp, hwPSp⟩ hInvP hPausedR1 _
        st₀ cap0 cap1 s3 { hGs1 with } (hParentPres hParS1 (fun _ _ => rfl) (fun _ _ => rfl)) rfl hC0S1 hC1S1 hBk1S1 hBk2S1
        hF2S1 (by simp [s3, s1, RAMData.set]) (hPausedBaseS1 hPBase)
        (by dsimp only [s3, s1]; unfold flatCliRemTime at hCostLe; omega) ?_
      intro _ c_R1_end tU qP qG wP qF2' tR2' qP2' wP2' rem₁' snap₂'' st' sessRem' cap0' cap1' c_ex
        hPostOut hFitsR1E hFitsS2E _ _ _ _ _ hDec' hIP' hFitF2' hSCLe' hGEx hParEx hpcEx hC0Ex
        hC1Ex hBk1Ex hBk2Ex hF2Ex hSCEx _ _ _ _ hR1Ex hMem1Ex hR2Ex hMem2Ex hAdvEx hCtrlEx
        hMem0Ex _ hTimeEx
      have hIR1 := hPostOut.2.2.2.2.2 rem₁' hDec'
      obtain ⟨c_A0, hLoadA0, hHA0⟩ := S.hAdvHalts
      rw [hLoadA0]
      obtain ⟨hC0pc, hC0t, hC0q, hC0regs0, hC0mem0⟩ := flatRamLoad_props hLoadA0
      have hC0regs : ∀ j : Fin r_A, c_A0.data.regs j = 0 := fun j => congrFun hC0regs0 j
      have hC0mem : ∀ u, c_A0.data.mem u = 0 := fun u => by
        rw [hC0mem0]; cases u <;> simp [RAMSnapshot.empty, RAMData.zero, packBits, MainSecurity.packBitsAux, writeWords, wordsFor_zero]
      have hFitsA0 : RAMDataFits w c_A0.data :=
        ⟨fun j => by rw [hC0regs j]; exact Nat.two_pow_pos w, fun u => by rw [hC0mem u]; exact Nat.two_pow_pos w⟩
      have hFitSC' : Fits w sessRem' := by have hFQ := S.hFitQGSess; unfold Fits at hFQ ⊢; omega
      obtain ⟨c_adv, eLA, hpcAdv, hmemAdv, _, htcAdv, htAdv, hFrAdv⟩ :=
        flatLoadEmptyCode_exec (spec := spec_out) (maxTime := maxTime) hProgLoadAdv
          (Nat.two_pow_pos w) c_ex hpcEx hGEx.hZero (by omega)
      rw [eLA]
      have hGAdv : GlobalStateInv w c_adv := fsp_mkGInv_frame (W := [regTmp1]) hGEx
        (fun rg h => hFrAdv rg (by simpa using h))
        (reg_not_mem_of_val (by fspc2c_val)) (reg_not_mem_of_val (by fspc2c_val))
        (reg_not_mem_of_val (by fspc2c_val)) (fun cls => reg_not_mem_of_val (by fspc2c_val))
        (fun a => by
          rw [hmemAdv]; by_cases h0 : a = 0
          · subst h0; simp [Nat.two_pow_pos w]
          · simp [Function.update_of_ne h0, hGEx.hMemFits a])
        (fun a ha => (Finset.mem_insert.1 (htcAdv ▸ ha)).elim (fun h => by subst h; omega) (hGEx.hTouched a))
      have hParAdv : parentInv st' c_adv := hParentPres hParEx
        (fun rg hAbv => by obtain ⟨_, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrAdv rg hS.2.2.2.2.2.2.2.1)
        (fun a hAbv => by rw [hmemAdv, Function.update_of_ne (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega)])
      exact flatCliAdvLoop2_exec E
        T_A qFuelA counts0 (T_R1_tot - tU) (Q_P1_tot - qP) (Q_G1_tot - qG) (W_P1_tot - wP) rem₁'
        qF2' tR2' qP2' wP2' st' sessRem' cap0' cap1' c_A0 ⟨c_R1_end.data, c_R1_end.touched⟩
        snap₂'' c_adv hFitsA0 hFitsR1E hFitsS2E hHA0 (S.hAdvCanon c_A0 hLoadA0)
        (S.hAdvKind c_A0 hLoadA0) hIR1 hIP' S.hFitFuelA hFitF2' hFitSC' hGAdv hParAdv
        (by rw [hpcAdv, hC0pc, Nat.add_zero]; dsimp only [E, advBasePC, loadAdvPC, uR1InitPC, r1GameRetPC, resAbortChkPC, uR2ResPC, pausedEntryPC, uR2FinPC, doneEntryPC]; simp)
        ((hFrAdv _ (reg_ne_of_val (by fspc2c_val))).trans hC0Ex)
        ((hFrAdv _ (reg_ne_of_val (by fspc2c_val))).trans hC1Ex)
        ((hFrAdv _ (reg_ne_of_val (by fspc2c_val))).trans hBk1Ex)
        ((hFrAdv _ (reg_ne_of_val (by fspc2c_val))).trans hBk2Ex)
        ((hFrAdv _ (reg_ne_of_val (by fspc2c_val))).trans ((hCtrlEx 7 (by decide) (by simp)).trans ((hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans hFAInit)))
        ((hFrAdv _ (reg_ne_of_val (by fspc2c_val))).trans hF2Ex)
        ((hFrAdv _ (reg_ne_of_val (by fspc2c_val))).trans hSCEx)
        (fun j => by rw [hFrAdv _ (reg_ne_of_val (by fspc2c_val)), hAdvEx j, hC0regs j]; exact (hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans (hAdv0Init j))
        (fun u hu => by
          rw [hmemAdv, hC0mem u]; by_cases h0 : u = 0
          · subst h0; simp
          · rw [Function.update_of_ne h0, hMem0Ex u hu]; exact hMem0Init u hu)
        (fun i => (hFrAdv _ (reg_ne_of_val (by fspc2c_val))).trans (hR1Ex i))
        (fun u hu => by rw [hmemAdv, Function.update_of_ne (by omega)]; exact hMem1Ex u hu)
        (fun i => (hFrAdv _ (reg_ne_of_val (by fspc2c_val))).trans (hR2Ex i))
        (fun u hu => by rw [hmemAdv, Function.update_of_ne (by omega)]; exact hMem2Ex u hu)
        (by rw [htAdv, hC0t, hC0q, Nat.sub_zero, Nat.sub_zero]; unfold flatCliRemTime; omega)
  | pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
      g0q c_A fuelA qFuelA_rem ptr0 len0 outR0 outLen0 k0 =>
      obtain ⟨hFAInit, hFitFA, hPBase, hAdvInit, hMem0Init, hSO0Init, hSR0Init, hSL0Init, hSlot0Init,
        hFitsA, ⟨hk0, hSite0⟩, _, hLen0Eq, hLen0Le, _, hQA1, _, _, hExHandle⟩ := hMidInit
      obtain ⟨rem₀, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hValid, hCostLe⟩ :=
        flatCliMinCost_pausedHandle_spec (Pt := Pt) (ℓ := ℓ) (w := w) (callerBase := callerBase) (T_A := T_A)
          (Q_A := Q_A) (Sp_A := Sp_A) (n_A := n_A) (nAns_A := nAns_A) (ans_A := ans_A) (qFuelA := qFuelA)
          (T_R1_tot := T_R1_tot) (Q_P1_tot := Q_P1_tot) (Q_G1_tot := Q_G1_tot) (W_P1_tot := W_P1_tot)
          (n_1 := n_1) (nAns_1 := nAns_1) (qG_init := qG_init) (Q_P2_tot := Q_P2_tot)
          (Q_G2_tot := Q_G2_tot) (n_sess := n_sess) (nAns_sess := nAns_sess) (qG_fin := qG_fin)
          (p_A := p_A) (kindOf0 := kindOf0) (counts0 := counts0) (R₁ := R₁) (ws₁ := ws₁)
          (ansG1 := ansG1) (kindOf1 := kindOf1) (counts1 := counts1) (g1KindInit := g1KindInit)
          (qG_step := qG_step) (g1KindStep := g1KindStep) (g1KindFin := g1KindFin) (R₂ := R₂)
          (InvR1 := InvR1) (InvPaused := InvPaused) (InvDone := InvDone) (ctx := ctx) (k1 := k1) (k0 := k0)
          hExHandle
      obtain ⟨_, _, hInvP, hAdvOK, tR1_0, qP1_0, qG1_0, wP1_0, qP_u, qG_u, wP_u, rem₁_0,
        hCR1T, htR1Eq, hqPSp, hqP10Le, hqGSp, hwPSp, hPausedR1⟩ := hValid
      let s3 := RAMCfg.mk pausedEntryPC s1.data (s1.time + 2) s1.queries s1.touched
      rw [hGoPaused hPBase.1]; unfold flatCliStage2Raw; dsimp only; simp only [hExHandle, ↓reduceIte]
      have hMulP1 := Nat.mul_le_mul_right qP1 hPrim1Mono
      have hMulP2 := Nat.mul_le_mul_right qP2 hPrim2Mono
      have hAdvQMul : flatCliAdvQCost n_A nAns_A p_A * (Q_A - c_A.queries) =
          flatCliAdvQCost n_A nAns_A p_A + flatCliAdvQCost n_A nAns_A p_A * (Q_A - (c_A.queries + 1)) := by
        have hEqQ : Q_A - c_A.queries = 1 + (Q_A - (c_A.queries + 1)) := by omega
        rw [hEqQ, Nat.mul_add, Nat.mul_one]
      have hAdvCostEq : flatCliAdvQCost n_A nAns_A p_A =
          100 + 63 * n_A + 21 * nAns_A + 2 * advDispFuel (advQuerySitesAux 0 p_A).length := rfl
      refine flatCli_resume_r1_exec E ⟨1, by decide⟩ uR1HandlePC advQRetPC R₁.handleP rfl S.hR1HandleSitesFit
        (flatCliDispR1_ge_handle R₁) hProgR1Handle (g1KindStep g0q)
        (tR1_0 := tR1_0) (qP1_0 := qP1_0) (qG1_0 := qG1_0) (wP1_0 := wP1_0)
        (tR1 := tR1) (qP1 := qP1) (qG1 := qG1) (wP1 := wP1) (qP_u := qP_u) (qG_u := qG_u)
        (wP_u := wP_u) (tR2 := tR2) (qP2 := qP2) (wP2 := wP2)
        (tReserve := (T_A - c_A.time) + flatCliAdvQCost n_A nAns_A p_A * (Q_A - c_A.queries) + 80)
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) hqP10Le
        rem₁_0 rem₁ g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
        ⟨hCR1T, htR1Eq⟩ ⟨hqPSp, hqGSp, hwPSp⟩ hInvP hPausedR1 _
        st₀ cap0 cap1 s3 { hGs1 with } (hParentPres hParS1 (fun _ _ => rfl) (fun _ _ => rfl)) rfl hC0S1 hC1S1 hBk1S1 hBk2S1
        hF2S1 (by simp [s3, s1, RAMData.set]) (hPausedBaseS1 hPBase)
        (by dsimp only [s3, s1]; unfold flatCliRemTime at hCostLe; omega) ?_
      intro outR1 c_R1_end tU qP qG wP qF2' tR2' qP2' wP2' rem₁' snap₂'' st' sessRem' cap0' cap1' c_ex
        hPostOut hFitsR1E hFitsS2E _ _ _ _ _ hDec' hIP' hFitF2' hSCLe' hGEx hParEx hpcEx hC0Ex
        hC1Ex hBk1Ex hBk2Ex hF2Ex hSCEx hALEx hAPGeEx hAPEndEx hUnpEx hR1Ex hMem1Ex hR2Ex hMem2Ex
        hAdvEx hCtrlEx hMem0Ex hSlot0Ex hTimeEx
      obtain ⟨_, _, _, _, _, hOutLen, hPairEnc, hIR1Next⟩ := hPostOut
      have hOutLenMax : outR1.length ≤ nAns_A := le_trans hOutLen (S.hAnsALe g0q)
      have hShort0 : ShortAnsAt G₀ ans_A g0q (ws₁.game.decR g0q outR1) :=
        shortAnsAt_of_pair_encode_append hOutLen hPairEnc
      obtain ⟨hFitBits, hFitOut, hTA', hOutIco, hHNext, hCNext, hKNext⟩ := hAdvOK (ws₁.game.decR g0q outR1) hShort0
      simp only [hFitBits, hFitOut, and_self, hTA', ↓reduceIte]
      have hCtrlInit : ∀ ci (hci : ci < 32), ci ∈ ([7, 10, 11, 12] : List ℕ) →
          c_ex.data.regs (flatCtrl ci hci) = c_in.data.regs (flatCtrl ci hci) := fun ci hci hM =>
        (hCtrlEx ci hci hM).trans (hFrS1 _ (reg_ne_of_val (by simp at hM; rcases hM with rfl | rfl | rfl | rfl <;> fspc2c_val)))
      have hQLen0Slot : wordsFor w (c_A.data.regs len0) ≤ slotWords :=
        le_trans (wordsFor_mono w (by omega : c_A.data.regs len0 ≤ n_A + nAns_A + 1)) S.hSlotQA
      obtain ⟨c_next, eRet, hFitsA', hGN, hpcN, hAdvN, hMem0N, hMemNOut0, hFrN, _, htN⟩ :=
        flatAdvQRet_disp_exec (G := G₀) (spec_out := spec_out) (maxTime := maxTime) (advEnd := bankSz w)
          G_geom (by omega) S.hASitesFit hProgAdvQR (progAt_advDisp_of_compileAdvUnit hProgAdv)
          hFitsA hk0 hSite0 hPairEnc hFitBits hOutIco (S.hGameQ0Pos g0q) hGEx hpcEx
          ((hCtrlInit 10 (by decide) (by simp)).trans hSO0Init)
          ((hCtrlInit 11 (by decide) (by simp)).trans hSR0Init)
          (((hCtrlInit 12 (by decide) (by simp)).trans hSL0Init).trans hLen0Eq)
          hALEx (hLen0Eq ▸ hQLen0Slot) hAPGeEx (by omega)
          (by rw [← hLen0Eq, ← hSlot0Init]; exact unpackWords_congr w (flatSlot w slotWords 0) (c_A.data.regs len0) fun j hj => hSlot0Ex j (lt_of_lt_of_le hj hQLen0Slot))
          hUnpEx (fun j => (hAdvEx j).trans ((hFrS1 _ (reg_ne_of_val (by fspc2c_val))).trans (by simpa [fAAdv, RelocTight.fAShift] using hAdvInit j)))
          (fun u hu => (hMem0Ex u hu).trans (hMem0Init u hu))
          (by have hEncLen := congrArg List.length hPairEnc; simp only [List.length_append] at hEncLen; omega)
      rw [eRet]
      have hFitSC' : Fits w sessRem' := by have hFQ := S.hFitQGSess; unfold Fits at hFQ ⊢; omega
      have hParN : parentInv st' c_next := hParentPres hParEx
        (fun rg hAbv => by
          obtain ⟨hFA, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
          exact hFrN rg (by simp [fAAdv, RelocTight.fAShift, hFA _, hSys.2.1, hSys.2.2.1, hSys.2.2.2.1, hSys.2.2.2.2.1,
            hSys.2.2.2.2.2.1, hSys.2.2.2.2.2.2.1, hSys.2.2.2.2.2.2.2.1, hSys.2.2.2.2.2.2.2.2.1, hSys.2.2.2.2.2.2.2.2.2.1,
            show rg ≠ regStage from isSavedAbove_ne_sys_work hAbv (k := 5) (by decide) (by decide) (by decide),
            show rg ≠ regCur from isSavedAbove_ne_sys_work hAbv (k := 19) (by decide) (by decide) (by decide)]))
        (fun a hAbv => hMemNOut0 a (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega))
      exact flatCliAdvLoop2_exec E
        fuelA qFuelA_rem rem₀ (tR1_0 - tU) (qP1_0 - qP) (qG1_0 - qG) (wP1_0 - wP) rem₁'
        qF2' tR2' qP2' wP2' st' sessRem' cap0' cap1' _ ⟨c_R1_end.data, c_R1_end.touched⟩
        snap₂'' c_next hFitsA' hFitsR1E hFitsS2E hHNext hCNext hKNext (hIR1Next rem₁' hDec') hIP'
        hFitFA hFitF2' hFitSC' hGN hParN hpcN
        ((hFrN _ (reg_not_mem_of_val (by fspc2c_val))).trans hC0Ex)
        ((hFrN _ (reg_not_mem_of_val (by fspc2c_val))).trans hC1Ex)
        ((hFrN _ (reg_not_mem_of_val (by fspc2c_val))).trans hBk1Ex)
        ((hFrN _ (reg_not_mem_of_val (by fspc2c_val))).trans hBk2Ex)
        ((hFrN _ (reg_not_mem_of_val (by fspc2c_val))).trans ((hCtrlInit 7 (by decide) (by simp)).trans hFAInit))
        ((hFrN _ (reg_not_mem_of_val (by fspc2c_val))).trans hF2Ex)
        ((hFrN _ (reg_not_mem_of_val (by fspc2c_val))).trans hSCEx)
        hAdvN hMem0N
        (fun i => (hFrN _ (reg_not_mem_of_val (by fspc2c_val))).trans (hR1Ex i))
        (fun u hu => (hMemNOut0 _ (by omega)).trans (hMem1Ex u hu))
        (fun i => (hFrN _ (reg_not_mem_of_val (by fspc2c_val))).trans (hR2Ex i))
        (fun u hu => (hMemNOut0 _ (by omega)).trans (hMem2Ex u hu))
        (by unfold flatCliRemTime; dsimp only at *; omega)
  | pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 b₁ =>
      obtain ⟨hPBase, hExFin⟩ := hMidInit
      obtain ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hValid, hCostLe⟩ :=
        flatCliMinCost_pausedFin_spec (Pt := Pt) (ℓ := ℓ) (w := w) (callerBase := callerBase) (T_A := T_A)
          (Q_A := Q_A) (Sp_A := Sp_A) (n_A := n_A) (nAns_A := nAns_A) (ans_A := ans_A) (qFuelA := qFuelA)
          (T_R1_tot := T_R1_tot) (Q_P1_tot := Q_P1_tot) (Q_G1_tot := Q_G1_tot) (W_P1_tot := W_P1_tot)
          (n_1 := n_1) (nAns_1 := nAns_1) (qG_init := qG_init) (Q_P2_tot := Q_P2_tot)
          (Q_G2_tot := Q_G2_tot) (n_sess := n_sess) (nAns_sess := nAns_sess) (qG_fin := qG_fin)
          (p_A := p_A) (kindOf0 := kindOf0) (counts0 := counts0) (R₁ := R₁) (ws₁ := ws₁)
          (ansG1 := ansG1) (kindOf1 := kindOf1) (counts1 := counts1) (g1KindInit := g1KindInit)
          (qG_step := qG_step) (g1KindStep := g1KindStep) (g1KindFin := g1KindFin) (R₂ := R₂)
          (InvR1 := InvR1) (InvPaused := InvPaused) (InvDone := InvDone) (ctx := ctx) (k1 := k1) (b₁ := b₁)
          hExFin
      obtain ⟨_, _, hInvP, tR1_0, qP1_0, qG1_0, wP1_0, qP_u, qG_u, wP_u, rem₁_0,
        hCR1T, htR1Eq, hqPSp, hqP10Le, hqGSp, hwPSp, hPausedR1⟩ := hValid
      let s3 := RAMCfg.mk pausedEntryPC s1.data (s1.time + 2) s1.queries s1.touched
      rw [hGoPaused hPBase.1]; unfold flatCliStage2Raw; dsimp only; simp only [hExFin, ↓reduceIte]
      have hMulP1 := Nat.mul_le_mul_right qP1 hPrim1Mono
      have hMulP2 := Nat.mul_le_mul_right qP2 hPrim2Mono
      refine flatCli_resume_r1_exec E ⟨2, by decide⟩ uR1FinPC r1HaltPC R₁.finishP rfl S.hR1FinSitesFit
        (flatCliDispR1_ge_fin R₁) hProgR1Fin g1KindFin
        (tR1_0 := tR1_0) (qP1_0 := qP1_0) (qG1_0 := qG1_0) (wP1_0 := wP1_0)
        (tR1 := tR1) (qP1 := qP1) (qG1 := qG1) (wP1 := wP1) (qP_u := qP_u) (qG_u := qG_u)
        (wP_u := wP_u) (tR2 := tR2) (qP2 := qP2) (wP2 := wP2) (tReserve := 45)
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) hqP10Le
        rem₁_0 rem₁ g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
        ⟨hCR1T, htR1Eq⟩ ⟨hqPSp, hqGSp, hwPSp⟩ hInvP hPausedR1 _
        st₀ cap0 cap1 s3 { hGs1 with } (hParentPres hParS1 (fun _ _ => rfl) (fun _ _ => rfl)) rfl hC0S1 hC1S1 hBk1S1 hBk2S1
        hF2S1 (by simp [s3, s1, RAMData.set]) (hPausedBaseS1 hPBase)
        (by dsimp only [s3, s1]; unfold flatCliRemTime at hCostLe; omega) ?_
      intro outBits _ _ _ _ _ _ tR2' qP2' wP2' _ snap₂'' st' sessRem' cap0' cap1' c_ex
        hPostOut _ hFitsS2E _ _ _ _ _ _ hIP' _ hSCLe' hGEx hParEx hpcEx hC0Ex hC1Ex _ hBk2Ex _
        hSCEx hALEx _ hAPEndEx hUnpEx _ _ hR2Ex hMem2Ex _ _ _ _ hTimeEx
      exact E.execR1HaltToR2Fin hPostOut.2.2.2.2.2 hIP' hFitsS2E
        (by have hFQ := S.hFitQGSess; unfold Fits at hFQ ⊢; omega)
        hGEx hParEx hpcEx hC0Ex hC1Ex hBk2Ex hSCEx hALEx hAPEndEx hUnpEx hR2Ex hMem2Ex (by omega)

section CliAdvSubExports

variable {ιG0 ιG1 ιT1 ιT2 : Type}
  {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
  {Pt : Type} [BitCodec Pt]
  {ℓ r_A K₀ K₁ w slotWords T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
    n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess
    nAns_sess : ℕ}
  {ans_A : G₀.Domain → ℕ}
  {ansG1 : G₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ} {qPredSess : (SessGA ℓ).Domain → Prop}

/-- Generic Stage-2 `AdvSubWhere ... 0` constructor for CLI 2-stage composition (`A → R₁ → R₂ → Session`). -/
@[expose] noncomputable def flatCliAdvSub {ιP ιOut : Type}
    {Prim : OracleSpec ιP} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ}
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv Prim bPrim (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ)
      spec_out ansOut mode clsP)
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (hPrimCls0 : AE.PE.primCls = 0)
    (hMidEq : ∀ afterDPC, AE.PE.midPrimHubPC afterDPC - (if HE.isCoin then 325 else 81) = afterDPC)
    (hSimAmb : ∀ pq : (MPrimGA ℓ Pt).Domain,
      AE.simAmb (.inl ⟨pq⟩) =
        (fun a : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } =>
          (⟨a.1, (shortAnsAt_hybCoin_inl_iff (Pt := Pt) (w := w) pq a.1).2 a.2⟩ :
            { a : (HybS0 w ℓ Pt).Range (.inl ⟨pq⟩) // ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ) (.inl ⟨pq⟩) a }))
        <$> HE.simMPrim pq)
    (G_geom : BankGeom w slotWords)
    (p_A : RAMProgram r_A) (dOut : Bool) (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
    (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
    (g1KindInit : Fin K₁ → Prop) (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
    (g1KindFin : Fin K₁ → Prop)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) (flip : Bool)
    {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
    {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
    (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
      T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
      qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
      Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess InvR1 InvPre InvPaused InvDone
      InvPost InvFin)
    (callerBase : ℕ) (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :
    AdvSubWhere (G := SessGA ℓ) AE ansSess n_sess qPredSess Unit (flatRShift + r_A) w slotWords
      (flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0
        R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init
        g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂ InvR1 InvPaused InvDone o)
      0 where
  aInLen := 0
  comp _ := flatCliStage2Comp w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁ qFuelA
    T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit qG_step
    g1KindStep qG_fin g1KindFin R₂ ws₂ flip Q_P2_tot Q_G2_tot qFuel₂ InvR1 InvPaused InvDone o
  hShort _ := flatCliStage2Comp_short S o
  numCallers := 1
  mkRetTargets := flatCliSubRetTargets p_A R₁ R₂
  hRetLen _ := rfl
  codeLen := flatCliSubLen p_A R₁ R₂
  entryOff := 0
  qRetOff := flatCliSubQRetOff p_A R₁ R₂
  hEntryOff := Nat.zero_le _
  hQRetOff := by unfold flatCliSubLen; omega
  mkCode := flatCliSubCode HE.isCoin w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂
  hCodeLen _ _ _ _ _ := flatCliSubCode_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  hRetBounds := flatCliSubRetTargets_bounds p_A R₁ R₂
  hProgAllowed basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD _ hFault hGe hGe21 :=
    flatCliSubCode_progAllowed HE.isCoin w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂ basePC qUpPC
      hDonePC midPrimPC faultPC hQUp hHD hFault hGe hGe21
  instrBitsBound :=
    512 * (p_A.map ramInstrBits).sum +
      relocTransducer1BitsTight R₁ +
      relocPhaseBitsTight R₂.resumeP + relocPhaseBitsTight R₂.handlePostP +
      relocPhaseBitsTight R₂.finishP + 255000
  hInstrBits basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFault :=
    flatCliSubCode_instrBits_le G_geom HE.isCoin flip p_A R₁ hr₁ R₂ hr₂ S.hQGSessSmall
      basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFault
  timeBudget :=
    flatCliMinCost (Pt := Pt) (ℓ := ℓ) w callerBase T_A Q_A Sp_A n_A nAns_A ans_A p_A kindOf0 counts0
      R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init
      g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot n_sess nAns_sess
      InvR1 InvPaused InvDone o
  queryBudget := Q_P1_tot + Q_P2_tot
  exec := flatCliSub_exec AE HE hPrimCls0 hMidEq hSimAmb S o

variable (G_geom : BankGeom w slotWords)
  (p_A : RAMProgram r_A) (dOut : Bool) (kindOf0 : G₀.Domain → Fin K₀) (counts0 : Fin K₀ → ℕ)
  (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
  (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
  (kindOf1 : G₁.Domain → Fin K₁) (counts1 : Fin K₁ → ℕ)
  (g1KindInit : Fin K₁ → Prop) (qG_step : G₀.Domain → ℕ) (g1KindStep : G₀.Domain → Fin K₁ → Prop)
  (g1KindFin : Fin K₁ → Prop)
  (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
  (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
    Unit PrefixCtx Bool Unit Bool Bool)
  (dfltCtx : PrefixCtx) (flip : Bool)
  {InvR1 : ℕ → (Fin K₀ → ℕ) → ℕ → ℕ → ℕ → ℕ → (Fin K₁ → ℕ) → RAMSnapshot R₁.r → Prop}
  {InvPre : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPaused : G₁.Domain → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvDone : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvPost : ℕ → (Fin K₁ → ℕ) → ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  {InvFin : ℕ → ℕ → ℕ → RAMSnapshot R₂.r → Prop}
  (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
    T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
    qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
    Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess InvR1 InvPre InvPaused InvDone
    InvPost InvFin)

/-- Specialized Stage-2 `AdvSubWhere ... 0` for Challenger (`CapMode.twoSum`, `HybS0 w ℓ Pt + W_leaf`). -/
@[expose] noncomputable def flatCliAdvSub_adv {ιL : Type} {W_leaf : OracleSpec ιL}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {ansLeaf : W_leaf.Domain → ℕ}
    (callerBase : ℕ) (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :
    AdvSubWhere (G := SessGA ℓ) (hybAmbEnv_adv w ℓ Pt W_leaf ansLeaf) ansSess n_sess qPredSess
      Unit (flatRShift + r_A) w slotWords
      (flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0
        R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init
        g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂ InvR1 InvPaused InvDone o)
      0 :=
  flatCliAdvSub (hybAmbEnv_adv w ℓ Pt W_leaf ansLeaf)
    (flatHybMPrimEnv_adv (Pt := Pt) w ℓ W_leaf ansLeaf) rfl
    (fun afterDPC => by change (afterDPC + 81) - 81 = afterDPC; omega)
    (fun pq => by dsimp only [flatHybMPrimEnv_adv, hybAmbEnv_adv]; rw [Functor.map_map]; rfl)
    G_geom p_A dOut kindOf0 counts0 R₁ hr₁ ws₁ kindOf1 counts1 g1KindInit qG_step g1KindStep
    g1KindFin R₂ hr₂ ws₂ dfltCtx flip S callerBase o

/-- Specialized Stage-2 `AdvSubWhere ... 0` for PRG (`CapMode.one`, `HybS0 w ℓ Pt`). -/
@[expose] noncomputable def flatCliAdvSub_coin
    (callerBase : ℕ) (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :
    AdvSubWhere (G := SessGA ℓ) (hybCoinTopEnv w ℓ Pt).AE ansSess n_sess qPredSess
      Unit (flatRShift + r_A) w slotWords
      (flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0
        R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init
        g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂ InvR1 InvPaused InvDone o)
      0 :=
  flatCliAdvSub (hybCoinTopEnv w ℓ Pt).AE
    (flatHybMPrimEnv_coin (Pt := Pt) w ℓ) rfl
    (fun afterDPC => by change (afterDPC + 325) - 325 = afterDPC; omega)
    (fun pq => by dsimp only [flatHybMPrimEnv_coin, hybCoinTopEnv]; rw [Functor.map_map]; exact (id_map _).symm)
    G_geom p_A dOut kindOf0 counts0 R₁ hr₁ ws₁ kindOf1 counts1 g1KindInit qG_step g1KindStep
    g1KindFin R₂ hr₂ ws₂ dfltCtx flip S callerBase o

theorem subMatchesSkel_flatCli_adv {ιL : Type} {W_leaf : OracleSpec ιL}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {ansLeaf : W_leaf.Domain → ℕ}
    (callerBase timeBound : ℕ) (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :
    SubMatchesSkel
      (flatCliSkel G_geom false flip p_A R₁ hr₁ R₂ hr₂ S.hQGSessSmall timeBound (Q_P1_tot + Q_P2_tot))
      (flatCliAdvSub_adv (W_leaf := W_leaf) (ansLeaf := ansLeaf) G_geom p_A dOut kindOf0 counts0
        R₁ hr₁ ws₁ kindOf1 counts1 g1KindInit qG_step g1KindStep g1KindFin R₂ hr₂ ws₂ dfltCtx
        flip S callerBase o) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem subMatchesSkel_flatCli_coin
    (callerBase timeBound : ℕ) (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :
    SubMatchesSkel
      (flatCliSkel G_geom true flip p_A R₁ hr₁ R₂ hr₂ S.hQGSessSmall timeBound (Q_P1_tot + Q_P2_tot))
      (flatCliAdvSub_coin G_geom p_A dOut kindOf0 counts0 R₁ hr₁ ws₁ kindOf1 counts1 g1KindInit
        qG_step g1KindStep g1KindFin R₂ hr₂ ws₂ dfltCtx flip S callerBase o) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end CliAdvSubExports

end CliStage2Top

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2C
