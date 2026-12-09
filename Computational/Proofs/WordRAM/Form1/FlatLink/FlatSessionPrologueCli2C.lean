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
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import HybS0, hybAmbEnv_adv, hybCoinTopEnv, hybS0CapBudget appear in public signatures
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1B
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Flat Bank-`0..3` CLI 2-Stage Stage-2 Engine, Resume, `flatCliSub_exec`, & `AdvSubWhere` (`FlatSessionPrologueCli2C`)

Completes the Stage-2 Bank-`0..3` CLI coroutine (`depth = 0`) by instantiating the shared
`flatCliR1Exec_gen` and `flatCliAdvLoop_exec_gen` engines (`FlatSessionPrologueCli1B`) with
`flatR2Phase2_exec_gen` / `flatR2Finish_exec_gen` (`FlatSessionPrologueModel2A`), exporting
`flatCliAdvSub_{adv,coin}` and `subMatchesSkel_flatCli_{adv,coin}`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2C

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA SessGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMCfg RAMData RAMInstr RAMMacros
  RAMProgram RAMSnapshot RAMStep ShortAnsAt TransducerWireSpec TwoStageRAMTransducer
  TwoStageWireSpec ansBudgetSum decodeOrDefault evalRAMPhase packBits ramCanonQueriesWhere
  ramInstrBits ramLoad ramRunHaltsAt ramRunPhase ramRunWithin ramStepWithin restrictAnsAt
  specAnsAt stepFuel unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt liftPred ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits
  ShortAnsNonemptyAt capReg capReg_ne_fA capReg_ne_sys exec_branch_eq_false exec_branch_eq_true
  exec_const exec_jump fA fR_ne_fA linkRegs packBits_length packBits_mem_lt queryDispatchLen
  ramDataFits_ramLoad regALen regAOut regAPtr regCur regOne regOutLen regOutPtr regRetIdx regSrcB
  regStage regTmp1 regTmp2 regW regZero sysReg sysReg_ne sysReg_ne_fA unpackWords_congr
  unpackWords_getElem unpackWords_length wordsFor_mono wordsFor_succ wordsFor_zero writeWords_in
  writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispBasePC advDispFuel advQuerySitesAux
  compileAdvUnit unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode extractBoolBitCode_exec
  extractBoolBitCode_length idxTableCode idxTableCode_length regHubCaller
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 callOff2_zero relocCallDispPC2)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg isHubSavedReg_fA
  writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  IsSavedAbove IsSavedMemAbove bankSz foldSub hrChain hubBuf1Addr hubBuf2Addr
  isHubSavedReg_of_isSavedAbove isSavedAbove_ne_fA isSavedAbove_ne_low_fR isSavedAbove_ne_sys_work
  isSavedMemAbove_not_hub rChain slotBase)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv CoupPureQB IsSavedBelow
  IsSavedMemBelow foldSub_bind foldSub_pure upGQSlot)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere
  shortAnsAt_of_pair_encode_append)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (SubMatchesSkel SubSkel)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (HybS0 hybAmbEnv_adv
  hybCoinTopEnv hybS0CapBudget shortAnsAt_hybCoin_inl_iff)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (FlatHybMPrimEnv
  embFlatR1 embFlatR1_injective embFlatR1_ne_embFlatR2 embFlatR1_ne_fAAdv embFlatR1_ne_flatCtrl
  embFlatR1_ne_sys embFlatR2 embFlatR2_ne_fAAdv embFlatR2_ne_flatCtrl embFlatR2_ne_sys
  fAAdv fAAdv_injective fcAdvSaveOut fcAdvSaveQLen fcAdvSaveRet fcBank1 fcBank2 fcBit1 fcBit2
  fcFuel1A fcFuel2P fcHybOwner fcHybSaveOut fcPaused fcR1SaveOut fcR1SavePh fcR1SaveQLen fcR1SaveRet
  fcR2SaveOut fcR2SavePh fcR2SaveQLen fcR2SaveRet flatCtrl flatCtrl_ne_fAAdv flatCtrl_ne_flatCtrl
  flatCtrl_ne_sys flatHybCallCode flatHybCallCode_length flatHybMPrimEnv_adv flatHybMPrimEnv_coin
  flatLoadBoolPairCode flatLoadBoolPairCode_length flatLoadEmptyCode flatLoadEmptyCode_exec
  flatLoadEmptyCode_length flatLoadFlipCode flatLoadFlipCode_exec flatLoadFlipCode_length
  flatRShift flatSlot flatSlot_end_le_four_bank flatSlot_ge_three_bank isSavedAbove_ne_flatCtrl
  ramRunHaltsFlat ramRunHaltsFlat_counters_le ramRunHaltsFlat_mono relocCallDisp2A_exec
  relocCallUnit2A relocCallUnit2ALen relocCallUnit2A_length relocQNextCfg)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatAdvHaltCode
  flatAdvHaltCode_length flatAdvQBridgeCode flatAdvQBridgeCode_length flatAdvQRetCode
  flatAdvQRetCode_length flatR1GameQCode flatR1GameQCode_length flatR1GameRetCode
  flatR1GameRetCode_length flatR2SessBridgeCode flatR2SessBridgeCode_length flatR2SessRetCode
  flatR2SessRetCode_length)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (FlatR2PrimLayout
  RAMKindBudgetAt advUnitLenF compileAdvUnit_length_eq_advUnitLenF fcSessCap
  flatModelDispR_ge_fin flatModelDispR_ge_post flatModelDispR_ge_res)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop (fAAdv_ne_capReg
  fAAdv_ne_sysReg flatAdvQRet_disp_exec flatEvalRAMPhase_eq_runWithin flatR1GameQ_mem_props
  flatR1GameRet_bankStep flatRamLoad_props fsp_isSavedAbove0_ne_fA_or_sys
  fsp_isSavedMemAbove0_not_lt4 fsp_mkGInv_frame progAt_advDisp_of_compileAdvUnit
  ramStepWithin_det_spec_change_fl ramStepWithin_halt_spec_change_fl
  ramStepWithin_rand_spec_change_fl)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (fA_val reg_ne_of_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel2A (FlatR2Stage2Env
  flatR2Finish_exec_gen flatR2Phase2_exec_gen foldSub_capInrChal_eq foldSub_liftMPrimToHybS0_eq)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliCtx FlatCliMid
  FlatCliPausedR1OK FlatCliSpec RemDecN flatCliAdvQCost flatCliDispR1 flatCliDispR2 flatCliInitP0
  flatCliMinCost flatCliMinCost_done_spec flatCliMinCost_pausedFin_spec
  flatCliMinCost_pausedHandle_spec flatCliMinCost_pausedInit_spec flatCliPausedR1Base
  flatCliPrimStepCost1 flatCliPrimStepCost2 flatCliR1G1StepCost flatCliRemTime
  flatCliResumeOverhead flatCliSessStepCost flatR1QBufOK r1_sigma_inr_eq remDecN_pos remDecN_step)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A (flatCliDispR1_ge_fin
  flatCliDispR1_ge_handle flatCliDispR1_ge_init)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1B (FlatCliR1BaseInv
  FlatCliR1CoreEnv flatCap_ne_ctrl flatCap_ne_r1 flatCap_ne_sys
  flatCap_notMem_adv4 flatCap_notMem_advHalt flatCap_notMem_advRet flatCap_notMem_gameRet
  flatCap_notMem_r1GameQ flatCliAdvLoop_exec_gen flatCliR1Exec_gen flatFA_notMem_adv4
  flatFA_notMem_advHalt flatFA_notMem_advRet flatFA_notMem_gameRet flatFA_notMem_r1GameQ
  flatSys_ne_tmp1 flatSys_notMem_qRegs isSavedAbove0_notMem_advHalt isSavedAbove0_notMem_advRet
  isSavedAbove0_notMem_gameRet isSavedAbove0_notMem_r1GameQ)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2A (flatCliSkel
  flatCliStage2AdvLoop flatCliStage2Comp flatCliStage2Comp_short flatCliStage2FinRun
  flatCliStage2R1Run flatCliStage2R2Fin flatCliStage2Raw flatCliSubCode
  flatCliSubCode_instrBits_le flatCliSubCode_length flatCliSubCode_progAllowed flatCliSubLen
  flatCliSubQRetOff flatCliSubRetTargets flatCliSubRetTargets_bounds)

/-! ## §1. Small Frame, Memory, & Program-Slicing Helpers -/

section CliStage2Priv

private theorem progAt_append_c2c {r : ℕ} {p : RAMProgram r} {a : ℕ} {l₁ l₂ : RAMProgram r}
    (h₁ : ProgAt p a l₁) (h₂ : ProgAt p (a + l₁.length) l₂) : ProgAt p a (l₁ ++ l₂) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases h : i < l₁.length
  · rw [List.getElem_append_left h]; exact h₁ i h
  · rw [List.getElem_append_right (Nat.le_of_not_lt h)]
    have hEq : a + i = (a + l₁.length) + (i - l₁.length) := by omega
    rw [hEq]; exact h₂ (i - l₁.length) (by omega)

private theorem flatFA_ne_of_val {r_A : ℕ} {k₁ k₂ : Fin (flatRShift + r_A)}
    (h : k₁.val ≠ k₂.val) : fA (r_R := rChain) k₁ ≠ fA (r_R := rChain) k₂ :=
  reg_ne_of_val (by simp only [fA_val]; omega)

private theorem flatFA_ne_r2Work {r_A r₂ : ℕ} {hr₂ : r₂ ≤ 256} (k : Fin (flatRShift + r_A))
    (hk : k.val < 256 ∨ (512 ≤ k.val ∧ k.val ≠ 512 ∧ k.val ≠ 513 ∧
      k.val ≠ 529 ∧ k.val ≠ 530 ∧ k.val ≠ 531 ∧ k.val ≠ 532 ∧ k.val ≠ 533)) :
    fA (r_R := rChain) k ≠ fcHybSaveOut ∧ fA (r_R := rChain) k ≠ fcHybOwner ∧
    fA (r_R := rChain) k ≠ fcSessCap ∧ fA (r_R := rChain) k ≠ fcR2SaveOut ∧
    fA (r_R := rChain) k ≠ fcR2SaveRet ∧ fA (r_R := rChain) k ≠ fcR2SaveQLen ∧
    fA (r_R := rChain) k ≠ fcR2SavePh ∧ ∀ i : Fin r₂, fA (r_R := rChain) k ≠ embFlatR2 hr₂ i :=
  ⟨flatFA_ne_of_val (by dsimp [fcHybSaveOut, flatCtrl]; omega),
   flatFA_ne_of_val (by dsimp [fcHybOwner, flatCtrl]; omega),
   flatFA_ne_of_val (by dsimp [fcSessCap, flatCtrl]; omega),
   flatFA_ne_of_val (by dsimp [fcR2SaveOut, flatCtrl]; omega),
   flatFA_ne_of_val (by dsimp [fcR2SaveRet, flatCtrl]; omega),
   flatFA_ne_of_val (by dsimp [fcR2SaveQLen, flatCtrl]; omega),
   flatFA_ne_of_val (by dsimp [fcR2SavePh, flatCtrl]; omega),
   fun i => flatFA_ne_of_val (by dsimp [embFlatR2]; have := i.isLt; omega)⟩

private theorem flatFA_notMem_qRegs {r_A : ℕ} (k : Fin (flatRShift + r_A)) :
    fA (r_R := rChain) k ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨(sysReg_ne_fA _ _ _).symm, (sysReg_ne_fA _ _ _).symm, (sysReg_ne_fA _ _ _).symm,
    (sysReg_ne_fA _ _ _).symm, (sysReg_ne_fA _ _ _).symm⟩

private theorem flatCap_notMem_qRegs {r_A : ℕ} (cls : Fin 4) :
    capReg (r_R := rChain) (r_A := flatRShift + r_A) cls ∉
      ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨flatCap_ne_sys cls 10 (by decide), flatCap_ne_sys cls 11 (by decide),
    flatCap_ne_sys cls 12 (by decide), flatCap_ne_sys cls 13 (by decide),
    flatCap_ne_sys cls 16 (by decide)⟩

private theorem mkGInv_ctrl1 {r_A w : ℕ} (ci : ℕ) (hci : ci < 32)
    {c₁ c₂ : RAMCfg (linkRegs rChain (flatRShift + r_A))} (hG : GlobalStateInv w c₁)
    (hFr : ∀ rg, rg ≠ flatCtrl ci hci → c₂.data.regs rg = c₁.data.regs rg)
    (hMem : ∀ a, c₂.data.mem a < 2 ^ w) (hTc : ∀ a ∈ c₂.touched, a < 15 * bankSz w) :
    GlobalStateInv w c₂ :=
  fsp_mkGInv_frame (W := [flatCtrl ci hci]) hG (fun rg h => hFr rg (by simpa using h))
    (by simp only [List.mem_singleton]; exact (flatCtrl_ne_sys ci hci 0 (by decide)).symm)
    (by simp only [List.mem_singleton]; exact (flatCtrl_ne_sys ci hci 1 (by decide)).symm)
    (by simp only [List.mem_singleton]; exact (flatCtrl_ne_sys ci hci 2 (by decide)).symm)
    (fun cls => by simp only [List.mem_singleton]; exact flatCap_ne_ctrl cls ci hci) hMem hTc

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

private theorem flatR1GameQ_mem_out {w slotWords n_1 nAns_1 : ℕ}
    (G_geom : BankGeom w slotWords) (hSlotG1 : wordsFor w (n_1 + nAns_1 + 2) ≤ slotWords)
    (hBankG1 : 1 + wordsFor w n_1 ≤ bankSz w)
    (bs : List Bool) (hLen : bs.length ≤ n_1) (mem₁ : ℕ → ℕ) :
    let m := writeWords
      (writeWords (writeWords mem₁ (flatSlot w slotWords 2) (packBits w (true :: bs)))
        (flatSlot w slotWords 4) (packBits w bs))
      (2 * bankSz w) (bs.length :: packBits w bs)
    ∀ a, (a < 2 * bankSz w ∨ (3 * bankSz w ≤ a ∧ a < flatSlot w slotWords 2) ∨ 4 * bankSz w ≤ a) →
      m a = mem₁ a := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hL1 : (packBits w (true :: bs)).length ≤ slotWords := by
    rw [packBits_length hw0]; exact (wordsFor_mono w (by simp; omega)).trans hSlotG1
  have hL0 : (packBits w bs).length ≤ slotWords := by
    rw [packBits_length hw0]; exact (wordsFor_mono w (by omega)).trans hSlotG1
  have hL2 : (bs.length :: packBits w bs).length ≤ bankSz w := by
    simp only [List.length_cons, packBits_length hw0]
    exact (Nat.add_le_add_right (wordsFor_mono w hLen) 1).trans (by omega)
  have hS2G := flatSlot_ge_three_bank w slotWords 2
  have hS4G := flatSlot_ge_three_bank w slotWords 4
  have hS24 : flatSlot w slotWords 2 + slotWords ≤ flatSlot w slotWords 4 := by unfold flatSlot; omega
  have hS4E := flatSlot_end_le_four_bank G_geom (s := 4) (by decide)
  intro m a ha
  dsimp only [m]
  rcases ha with h1 | ⟨h1, h2⟩ | h1
  · rw [writeWords_out _ _ _ a (Or.inl h1), writeWords_out _ _ _ a (Or.inl (by omega)),
      writeWords_out _ _ _ a (Or.inl (by omega))]
  · rw [writeWords_out _ _ _ a (Or.inr (by omega)), writeWords_out _ _ _ a (Or.inl (by omega)),
      writeWords_out _ _ _ a (Or.inl h2)]
  · rw [writeWords_out _ _ _ a (Or.inr (by omega)), writeWords_out _ _ _ a (Or.inr (by omega)),
      writeWords_out _ _ _ a (Or.inr (by omega))]

/-! ## §2. Stage-2 Environment, Shared Abbreviations, & Unified `R₁`/`Adv`/Resume Engines -/

private structure FlatCliStage2Env {ιG0 ιG1 ιT1 ιT2 ιOut : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
    {spec_out : OracleSpec ιOut}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {Pt : Type} [BitCodec Pt] {σ_ext β : Type}
    {ℓ r_A K₀ K₁ w slotWords T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
      n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess
      nAns_sess maxTime abortPC dPC faultPC qUpPC hDonePC Q_P_sub : ℕ}
    {ans_A : G₀.Domain → ℕ} {ansG1 : G₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ}
    {qPredSess : (SessGA ℓ).Domain → Prop}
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
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
      T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
      qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
      Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess InvR1 InvPre InvPaused InvDone
      InvPost InvFin)
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
    (parentReserve : σ_ext → ℕ)
    (parentInv : σ_ext → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop)
    (stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β) where
  doneEntryPC : ℕ
  uR2FinPC : ℕ
  pausedEntryPC : ℕ
  uR2ResPC : ℕ
  resAbortChkPC : ℕ
  r1GameRetPC : ℕ
  advBasePC : ℕ
  advQBridgePC : ℕ
  uR1HandlePC : ℕ
  advQRetPC : ℕ
  advHaltPC : ℕ
  advFuelZeroPC : ℕ
  uR1FinPC : ℕ
  r1HaltPC : ℕ
  r1FuelZeroPC : ℕ
  abortSubPC : ℕ
  r1QRouterPC : ℕ
  uR2PostPC : ℕ
  postAbortChkPC : ℕ
  sessRouterPC : ℕ
  sessBridgePC : ℕ
  qRetPC : ℕ
  r1PrimCallPC : ℕ
  r2PrimCallPC : ℕ
  primCallPC : ℕ
  hybRetPC : ℕ
  r2DispIdxPC : ℕ
  r1DispIdxPC : ℕ
  r2DispPCs : List ℕ
  r1DispPCs : List ℕ
  EC : FlatCliR1CoreEnv G₁ spec_out Pt ℓ r_A K₁ w slotWords maxTime 0 n_1 nAns_1 Q_P1_tot
    9 (by decide) ansG1 ansOut mode clsP p abortPC dPC faultPC [] extraRets HE R₁ hr₁ R₂ hr₂
    r1QRouterPC r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC
    r1FuelZeroPC r2DispPCs r1DispPCs
  hUFinEq : doneEntryPC + 8 = uR2FinPC
  hUR2ResEq : pausedEntryPC + 6 = uR2ResPC
  hR1GREq : resAbortChkPC + 1 = r1GameRetPC
  hUHandleEq : advQBridgePC + 56 = uR1HandlePC
  hAdvFZEq : advHaltPC + 6 = advFuelZeroPC
  hUR1FinEq : advHaltPC + 12 = uR1FinPC
  hR2PostEq : r1QRouterPC + 87 = uR2PostPC
  hBridgeEq : sessRouterPC + 5 = sessBridgePC
  hCallerFit : Fits w (1 + extraRets.length)
  hR2Disp0 : r2DispPCs[0]'(by have := EC.hR2DispLen; omega) = relocCallDispPC2 uR2ResPC R₂.resumeP
  hR2Disp1 : r2DispPCs[1]'(by have := EC.hR2DispLen; omega) = relocCallDispPC2 uR2PostPC R₂.handlePostP
  hR2Disp2 : r2DispPCs[2]'(by have := EC.hR2DispLen; omega) = relocCallDispPC2 uR2FinPC R₂.finishP
  hR1Disp1 : r1DispPCs[1]'(by have := EC.hR1DispLen; omega) = relocCallDispPC2 uR1HandlePC R₁.handleP
  hR1Disp2 : r1DispPCs[2]'(by have := EC.hR1DispLen; omega) = relocCallDispPC2 uR1FinPC R₁.finishP
  hProgDoneLoad : ProgAt p doneEntryPC
    (flatLoadBoolPairCode (2 * bankSz w) fcBit2 flip ++ [.const fcR2SavePh 2])
  hProgR2Fin : ProgAt p uR2FinPC
    (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w) uR2FinPC sessRouterPC hDonePC faultPC R₂.finishP)
  hProgFlip : ProgAt p pausedEntryPC (flatLoadFlipCode (2 * bankSz w) flip)
  hpResPh : p[pausedEntryPC + 5]? = some (.const fcR2SavePh 0)
  hProgR2Res : ProgAt p uR2ResPC
    (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w) uR2ResPC sessRouterPC resAbortChkPC faultPC R₂.resumeP)
  hpResAb : p[resAbortChkPC]? = some (.branch (.eq regALen regZero) abortSubPC)
  hProgAdv : ProgAt p advBasePC
    (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      advBasePC advQBridgePC advHaltPC faultPC p_A)
  hProgAdvQB : ProgAt p advQBridgePC
    (flatAdvQBridgeCode w slotWords (bankSz w) 1 advQBridgePC advFuelZeroPC fcFuel1A fcR1SavePh)
  hProgR1Handle : ProgAt p uR1HandlePC
    (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w) uR1HandlePC r1QRouterPC advQRetPC faultPC R₁.handleP)
  hProgAdvQR : ProgAt p advQRetPC (flatAdvQRetCode w slotWords advQRetPC (advDispBasePC advBasePC p_A))
  hProgAdvHalt : ProgAt p advHaltPC (flatAdvHaltCode (bankSz w) 2 advHaltPC fcBit1 fcR1SavePh)
  hProgR1Fin : ProgAt p uR1FinPC
    (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w) uR1FinPC r1QRouterPC r1HaltPC faultPC R₁.finishP)
  hProgR1Ext : ProgAt p r1HaltPC (extractBoolBitCode fcBit2 r1HaltPC)
  hpR1HaltJmp : p[r1HaltPC + 5]? = some (.jump doneEntryPC)
  hpR1FZSet : p[r1FuelZeroPC]? = some (.const fcBit2 0)
  hpR1FZJmp : p[r1FuelZeroPC + 1]? = some (.jump doneEntryPC)
  hProgAbort : ProgAt p abortSubPC [.const regAPtr (2 * bankSz w), .const regALen 0, .jump hDonePC]
  hProgR2Post : ProgAt p uR2PostPC
    (relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w) uR2PostPC sessRouterPC postAbortChkPC faultPC R₂.handlePostP)
  hpPostAb : p[postAbortChkPC]? = some (.branch (.eq regALen regZero) abortSubPC)
  hpPostJmp : p[postAbortChkPC + 1]? = some (.jump r1GameRetPC)
  hProgSessRouter : ProgAt p sessRouterPC
    [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne,
     .branch (.eq regTmp1 regZero) sessBridgePC,
     .branch (.eq fcSessCap regZero) abortSubPC,
     .bin .sub fcSessCap fcSessCap regOne]
  hProgSessBridge : ProgAt p sessBridgePC (flatR2SessBridgeCode w slotWords sessBridgePC r2PrimCallPC qUpPC)
  hProgQRet : ProgAt p qRetPC
    (flatR2SessRetCode w slotWords qRetPC ++ [.copy regRetIdx fcR2SaveRet, .jump r2DispIdxPC])
  hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain (flatRShift + r_A))},
    parentInv st c₁ →
    (∀ rg, IsSavedAbove 0 0 rg → c₂.data.regs rg = c₁.data.regs rg) →
    (∀ addr, IsSavedMemAbove w slotWords 0 addr → c₂.data.mem addr = c₁.data.mem addr) →
    parentInv st c₂
  hStepGame : ∀ (sq : (SessGA ℓ).Domain) (st : σ_ext) (cap0 cap1 bRem qUsed : ℕ)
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
    c_up.time + bRem + parentReserve st ≤ maxTime → qUsed ≤ Q_P_sub →
    (∀ (ans : { a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a })
      (ansBits : List Bool) (st' : σ_ext) (cap0' cap1' qParent : ℕ)
      (cRet : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      BitCodec.encode (⟨sq, ans.1⟩ : Σ q', (SessGA ℓ).Range q') = BitCodec.encode sq ++ ansBits →
      ansBits.length ≤ ansSess sq →
      GlobalStateInv w cRet → parentInv st' cRet →
      cRet.data.regs (capReg 0) = cap0' → cRet.data.regs (capReg 1) = cap1' →
      cRet.pc = qRetPC →
      cRet.data.regs regALen = ansBits.length →
      unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
      4 * bankSz w ≤ cRet.data.regs regAPtr →
      (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
        (slotBase w slotWords 4 ≤ cRet.data.regs regAPtr ∧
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
      (stepGame sq st K_after)
  hExitH : ∀ (b : Bool) (st : σ_ext) (cap0 cap1 qUsed : ℕ)
    (c_done : RAMCfg (linkRegs rChain (flatRShift + r_A))),
    GlobalStateInv w c_done → parentInv st c_done →
    c_done.data.regs (capReg 0) = cap0 → c_done.data.regs (capReg 1) = cap1 →
    c_done.pc = hDonePC →
    Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
    (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
      (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)), x < 4 * bankSz w) →
    decodeOrDefault false
      (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
    c_done.time + parentReserve st ≤ maxTime → qUsed ≤ Q_P_sub →
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_done))
      (K_halt b st)

section CliStage2Methods

variable {ιG0 ιG1 ιT1 ιT2 ιOut : Type}
  {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
  {spec_out : OracleSpec ιOut}
  [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
  [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {Pt : Type} [BitCodec Pt] {σ_ext β : Type}
  {ℓ r_A K₀ K₁ w slotWords T_A Q_A Sp_A n_A nAns_A qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot
    n_1 nAns_1 qG_init qG_fin qFuel₁ qFuel₂ T_R2_tot Q_P2_tot Q_G2_tot W_P2_tot nChMax n_sess
    nAns_sess maxTime abortPC dPC faultPC qUpPC hDonePC Q_P_sub : ℕ}
  {ans_A : G₀.Domain → ℕ} {ansG1 : G₁.Domain → ℕ} {ansSess : (SessGA ℓ).Domain → ℕ}
  {qPredSess : (SessGA ℓ).Domain → Prop}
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

local notation "S2Env" =>
  FlatCliStage2Env (Q_P_sub := Q_P_sub) (extraRets := extraRets) (p := p)
    (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
    (maxTime := maxTime) HE S Rel_final parentReserve parentInv stepGame K_halt
local notation "stepS2" =>
  fun sq (sr : σ_ext × ℕ) K =>
    match Prod.snd sr with | 0 => K_halt false (Prod.fst sr) | r' + 1 => stepGame sq (Prod.fst sr) (fun ans s' => K ans (s', r'))
local notation "foldS2" oa:max st:max sr:max =>
  foldSub HE.simMPrim stepS2 (fun b s => K_halt b (Prod.fst s))
    (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) ansSess)) oa) (st, sr)
local notation "execOut" c:max =>
  simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c)
local notation "costR1" t:max qP:max qG:max wP:max =>
  (2 * t + flatCliPrimStepCost1 0 R₁ * qP + flatCliR1G1StepCost w n_1 nAns_1 R₁ * qG + 12 * wP)
local notation "costR2" t:max qP:max sr:max wP:max =>
  (2 * t + flatCliPrimStepCost2 0 R₂ * qP + flatCliSessStepCost n_sess nAns_sess R₂ * sr + 12 * wP)

private def FlatCliStage2Env.toR2Env (E : S2Env) :
    FlatR2Stage2Env (Q_P_tot := Q_P_sub) (ansSess := ansSess) (qPredSess := qPredSess)
      (n_sess := n_sess) (nAns_sess := nAns_sess) (wPCap := W_P2_tot) (extraRets := extraRets)
      (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC) (hDonePC := hDonePC)
      (maxTime := maxTime) (p := p) HE G_geom R₂ hr₂ E.abortSubPC E.sessRouterPC E.sessBridgePC
      E.qRetPC E.r2DispPCs (flatCliDispR2 R₂) (flatCliPrimStepCost2 0 R₂)
      (flatCliSessStepCost n_sess nAns_sess R₂) Rel_final parentReserve parentInv stepGame K_halt where
  hMode := E.EC.hMode
  hLawMPrim := S.hLawMPrim
  hLawSess := S.hLawSess
  hShortNEMPrim := S.hShortNEMPrim
  hShortNESess := S.hShortNESess
  hSlotSess := S.hSlotSess
  hFitSess := S.hFitSess
  hAnsSessLe := S.hAnsSessLe
  hMPrimFit pq hW := S.hMPrimFit pq (Or.inl hW)
  PL := FlatR2PrimLayout.ofCli E.r2PrimCallPC E.primCallPC E.hybRetPC E.r2DispIdxPC E.r1DispIdxPC
    E.EC.hPrimEq E.EC.hHybEq E.EC.hR2DispEq (ProgAt.split_append E.EC.hProgPrim).1
  hBridgeEq := E.hBridgeEq
  hCallerFit := E.hCallerFit
  H := E.EC.H
  hProgAbort := E.hProgAbort
  hProgRouter := E.hProgSessRouter
  hProgBridge := E.hProgSessBridge
  hProgQRet := E.hProgQRet
  hPrimCostGe := by unfold flatCliPrimStepCost2; dsimp [FlatR2PrimLayout.ofCli]; omega
  hSessCostGe := by unfold flatCliSessStepCost; omega
  hParentPres := E.hParentPres
  hStepGame := E.hStepGame
  hExitH := E.hExitH

private theorem FlatCliStage2Env.execCatchCAbort (E : S2Env)
    {chkPC cap0' cap1' : ℕ} {st' : σ_ext} {c_ex : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hpAb : p[chkPC]? = some (.branch (.eq regALen regZero) E.abortSubPC))
    (hGEx : GlobalStateInv w c_ex) (hParEx : parentInv st' c_ex) (hpcEx : c_ex.pc = chkPC)
    (hC0Ex : c_ex.data.regs (capReg 0) = cap0') (hC1Ex : c_ex.data.regs (capReg 1) = cap1')
    (hAL0 : c_ex.data.regs regALen = 0) (hTime : c_ex.time + 5 + parentReserve st' ≤ maxTime) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
      (execOut c_ex) (K_halt false st') := by
  let c_ab := RAMCfg.mk E.abortSubPC c_ex.data (c_ex.time + 1) c_ex.queries c_ex.touched
  have eBr : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime c_ab := by
    simpa [c_ab, hpcEx] using exec_branch_eq_true (spec := spec_out) (maxTime := maxTime) c_ex
      (by rw [hpcEx]; exact hpAb) (by rw [hAL0, hGEx.hZero]) (by omega)
  rw [eBr]
  exact E.toR2Env.execAbort { hGEx with } (E.hParentPres hParEx (fun _ _ => rfl) (fun _ _ => rfl))
    rfl hC0Ex hC1Ex (by dsimp only [c_ab]; omega)

private theorem FlatCliStage2Env.execR2Finish (E : S2Env)
    (tR2 qP2 wP2 : ℕ) (snap₂ : RAMSnapshot R₂.r) (b₂ : Bool)
    (st₀ : σ_ext) (sessRem₀ cap0 cap1 : ℕ) (c_in : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hInvFin : InvFin tR2 qP2 wP2 snap₂) (hFitsSnap : RAMDataFits w snap₂.data)
    (hGIn : GlobalStateInv w c_in) (hParIn : parentInv st₀ c_in) (hpcIn : c_in.pc = E.doneEntryPC)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBk2In : c_in.data.regs fcBank2 = 2 * bankSz w)
    (hBit2In : c_in.data.regs fcBit2 = if b₂ then 1 else 0)
    (hCapIn : c_in.data.regs fcSessCap = sessRem₀) (hCapFit : Fits w sessRem₀)
    (hR2In : ∀ i : Fin R₂.r, c_in.data.regs (embFlatR2 hr₂ i) = snap₂.data.regs i)
    (hMem2In : ∀ u < bankSz w, c_in.data.mem (2 * bankSz w + u) = snap₂.data.mem u)
    (hTimeIn : c_in.time + costR2 tR2 qP2 sessRem₀ wP2 + parentReserve st₀ + 33 ≤ maxTime) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
      (execOut c_in) (foldS2 (flatCliStage2R2Fin w R₂ flip b₂ snap₂) st₀ sessRem₀) :=
  flatR2Finish_exec_gen E.toR2Env flip S.hR2FinSitesFit E.doneEntryPC E.uR2FinPC E.hUFinEq
    E.hProgDoneLoad E.hProgR2Fin ⟨by have := E.EC.hR2DispLen; omega, E.hR2Disp2⟩
    (flatModelDispR_ge_fin R₂) tR2 qP2 wP2 snap₂ b₂ st₀ sessRem₀ cap0 cap1 c_in
    (S.hInvW.2.2.2.2.2 _ _ _ _ hInvFin) (S.hR2Fin _ _ _ _ b₂ hInvFin) hFitsSnap hGIn hParIn hpcIn
    hC0In hC1In hBk2In hBit2In hCapIn hCapFit hR2In hMem2In hTimeIn

private theorem FlatCliStage2Env.execR1HaltToR2Fin (E : S2Env)
    {outBits : List Bool} {qF2' tR2' qP2' wP2' sessRem' cap0' cap1' : ℕ}
    {rem₁' : Fin K₁ → ℕ} {snap₂' : RAMSnapshot R₂.r} {st' : σ_ext}
    {c_ex : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hDecB : ∃ y rem, BitCodec.decode (α := Bool) outBits = some (y, rem))
    (hIP' : InvPost qF2' rem₁' tR2' qP2' wP2' snap₂') (hFitsS2 : RAMDataFits w snap₂'.data)
    (hFitSC' : Fits w sessRem')
    (hGEx : GlobalStateInv w c_ex) (hParEx : parentInv st' c_ex) (hpcEx : c_ex.pc = E.r1HaltPC)
    (hC0Ex : c_ex.data.regs (capReg 0) = cap0') (hC1Ex : c_ex.data.regs (capReg 1) = cap1')
    (hBk2Ex : c_ex.data.regs fcBank2 = 2 * bankSz w) (hSCEx : c_ex.data.regs fcSessCap = sessRem')
    (hALEx : c_ex.data.regs regALen = outBits.length)
    (hAPEndEx : c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ 2 * bankSz w)
    (hUnpEx : unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits)
    (hR2Ex : ∀ i : Fin R₂.r, c_ex.data.regs (embFlatR2 hr₂ i) = snap₂'.data.regs i)
    (hMem2Ex : ∀ u < bankSz w, c_ex.data.mem (2 * bankSz w + u) = snap₂'.data.mem u)
    (hTimeEx : c_ex.time + costR2 tR2' qP2' sessRem' wP2' + parentReserve st' + 40 ≤ maxTime) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
      (execOut c_ex) (foldS2 (flatCliStage2R2Fin w R₂ flip (decodeOrDefault false outBits) snap₂') st' sessRem') := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hAPtrLt : c_ex.data.regs regAPtr < 15 * bankSz w := by
    rcases hDecB with ⟨_, _, hD⟩
    cases outBits with
    | nil => cases hD
    | cons _ tl =>
        have : 1 ≤ wordsFor w (tl.length + 1) := by rw [wordsFor_succ hw0]; exact Nat.le_add_left 1 _
        simp only [List.length_cons] at hAPEndEx; omega
  obtain ⟨c_eb, eEB, hpcEB, hBitEB, hFrEB, hmemEB, _, _, htcEB, htEB⟩ :=
    extractBoolBitCode_exec (spec := spec_out) (maxTime := maxTime) (regBit := fcBit2) hw1
      (flatCtrl_ne_sys 3 (by decide) 0 (by decide)).symm (flatCtrl_ne_sys 3 (by decide) 1 (by decide)).symm
      (flatCtrl_ne_sys 3 (by decide) 10 (by decide)).symm (flatCtrl_ne_sys 3 (by decide) 11 (by decide)).symm
      E.hProgR1Ext c_ex hpcEx hGEx.hZero hGEx.hOne (by clear * - hTimeEx; omega)
  let c_d := RAMCfg.mk E.doneEntryPC c_eb.data (c_eb.time + 1) c_eb.queries c_eb.touched
  have eJ : ramExec (spec := spec_out) w p maxTime c_eb = ramExec w p maxTime c_d := by
    simpa [c_d, hpcEB] using exec_jump (spec := spec_out) (maxTime := maxTime) c_eb
      (by rw [hpcEB]; exact E.hpR1HaltJmp) (by clear * - htEB hTimeEx; omega)
  rw [eEB, eJ]
  exact E.execR2Finish tR2' qP2' wP2' snap₂' (decodeOrDefault false outBits) st' sessRem' cap0' cap1' c_d
    (S.hR2PostToFin _ _ _ _ _ _ hIP') hFitsS2
    (mkGInv_ctrl1 3 (by decide) hGEx hFrEB (by rw [hmemEB]; exact hGEx.hMemFits) fun a ha =>
      (Finset.mem_insert.1 (htcEB ha)).elim (fun h => h ▸ hAPtrLt) (hGEx.hTouched a))
    (E.hParentPres hParEx (fun rg hAbv => hFrEB rg (isSavedAbove_ne_flatCtrl hAbv 3 (by decide)))
      (fun _ _ => hmemEB ▸ rfl)) rfl
    ((hFrEB _ (flatCap_ne_ctrl 0 3 (by decide))).trans hC0Ex)
    ((hFrEB _ (flatCap_ne_ctrl 1 3 (by decide))).trans hC1Ex)
    ((hFrEB _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hBk2Ex)
    (by change c_eb.data.regs fcBit2 = _; rw [hBitEB, hALEx, hUnpEx])
    ((hFrEB _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hSCEx) hFitSC'
    (fun i => (hFrEB _ (embFlatR2_ne_flatCtrl hr₂ i 3 (by decide))).trans (hR2Ex i))
    (fun u hu => by change c_eb.data.mem _ = _; rw [hmemEB]; exact hMem2Ex u hu)
    (by dsimp only [c_d]; clear * - htEB hTimeEx; omega)

private theorem FlatCliStage2Env.execR1FuelZeroToR2Fin (E : S2Env)
    {qF2' tR2' qP2' wP2' sessRem' cap0' cap1' : ℕ}
    {rem₁' : Fin K₁ → ℕ} {snap₂' : RAMSnapshot R₂.r} {st' : σ_ext}
    {c_fz : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hIP' : InvPost qF2' rem₁' tR2' qP2' wP2' snap₂') (hFitsS2 : RAMDataFits w snap₂'.data)
    (hFitSC' : Fits w sessRem')
    (hGFz : GlobalStateInv w c_fz) (hParFz : parentInv st' c_fz) (hpcFz : c_fz.pc = E.r1FuelZeroPC)
    (hC0Fz : c_fz.data.regs (capReg 0) = cap0') (hC1Fz : c_fz.data.regs (capReg 1) = cap1')
    (hBk2Fz : c_fz.data.regs fcBank2 = 2 * bankSz w) (hSCFz : c_fz.data.regs fcSessCap = sessRem')
    (hR2Fz : ∀ i : Fin R₂.r, c_fz.data.regs (embFlatR2 hr₂ i) = snap₂'.data.regs i)
    (hMem2Fz : ∀ u < bankSz w, c_fz.data.mem (2 * bankSz w + u) = snap₂'.data.mem u)
    (hTimeFz : c_fz.time + costR2 tR2' qP2' sessRem' wP2' + parentReserve st' + 36 ≤ maxTime) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
      (execOut c_fz) (foldS2 (flatCliStage2R2Fin w R₂ flip false snap₂') st' sessRem') := by
  let c1 := RAMCfg.mk (E.r1FuelZeroPC + 1) (c_fz.data.set fcBit2 0) (c_fz.time + 1) c_fz.queries c_fz.touched
  let c2 := RAMCfg.mk E.doneEntryPC c1.data (c1.time + 1) c1.queries c1.touched
  have e1 : ramExec (spec := spec_out) w p maxTime c_fz = ramExec w p maxTime c1 := by
    simpa [c1, hpcFz] using exec_const (spec := spec_out) (maxTime := maxTime) c_fz
      (by rw [hpcFz]; exact E.hpR1FZSet) (Nat.two_pow_pos w) (by clear * - hTimeFz; omega)
  have e2 : ramExec (spec := spec_out) w p maxTime c1 = ramExec w p maxTime c2 :=
    exec_jump (spec := spec_out) (maxTime := maxTime) c1 E.hpR1FZJmp (by dsimp [c1]; clear * - hTimeFz; omega)
  have hFr : ∀ rg, rg ≠ fcBit2 → c2.data.regs rg = c_fz.data.regs rg :=
    fun _ h => Function.update_of_ne h _ _
  rw [e1, e2]
  exact E.execR2Finish tR2' qP2' wP2' snap₂' false st' sessRem' cap0' cap1' c2
    (S.hR2PostToFin _ _ _ _ _ _ hIP') hFitsS2
    (mkGInv_ctrl1 3 (by decide) hGFz hFr hGFz.hMemFits hGFz.hTouched)
    (E.hParentPres hParFz (fun rg hAbv => hFr rg (isSavedAbove_ne_flatCtrl hAbv 3 (by decide)))
      (fun _ _ => rfl)) rfl
    ((hFr _ (flatCap_ne_ctrl 0 3 (by decide))).trans hC0Fz)
    ((hFr _ (flatCap_ne_ctrl 1 3 (by decide))).trans hC1Fz)
    ((hFr _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hBk2Fz)
    (by simp [c2, c1, RAMData.set])
    ((hFr _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hSCFz) hFitSC'
    (fun i => (hFr _ (embFlatR2_ne_flatCtrl hr₂ i 3 (by decide))).trans (hR2Fz i))
    hMem2Fz (by dsimp [c2, c1]; clear * - hTimeFz; omega)

/-- Shared post-condition for Stage-2 `R₁` execution exits (`flatCliR1Phase2_exec` & `flatCli_resume_r1_exec`). -/
private abbrev FlatCliStage2Env.R1Exit (_E : S2Env)
    (exitPC qG_max tR1_0 qP1_0 qG1_0 wP1_0 tReserve sessRem₀ : ℕ)
    (g1KindOK : Fin K₁ → Prop) (post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop)
    (rem₁_0 : Fin K₁ → ℕ)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool)
    (c_in : RAMCfg (linkRegs rChain (flatRShift + r_A))) : Prop :=
  ∀ (outBits : List Bool) (c₀' : RAMCfg R₁.r) (tU qP qG wP : ℕ)
    (qF2' tR2' qP2' wP2' : ℕ) (rem₁' : Fin K₁ → ℕ) (snap₂' : RAMSnapshot R₂.r)
    (st' : σ_ext) (sessRem' cap0' cap1' : ℕ) (c_ex : RAMCfg (linkRegs rChain (flatRShift + r_A))),
    post₁ outBits ⟨c₀'.data, c₀'.touched⟩ tU qP qG wP →
    RAMDataFits w c₀'.data → RAMDataFits w snap₂'.data →
    tU ≤ tR1_0 → qP ≤ qP1_0 → qG ≤ qG1_0 → qG ≤ qG_max → wP ≤ wP1_0 →
    RemDecN g1KindOK qG rem₁_0 rem₁' → InvPost qF2' rem₁' tR2' qP2' wP2' snap₂' →
    Fits w qF2' → sessRem' ≤ sessRem₀ →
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
    c_ex.time + costR1 (tR1_0 - tU) (qP1_0 - qP) (qG1_0 - qG) (wP1_0 - wP) +
      costR2 tR2' qP2' sessRem' wP2' + tReserve + parentReserve st' + 7 ≤ maxTime →
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
      (execOut c_ex) (foldS2 (onHalt outBits c₀' qF2' snap₂') st' sessRem')

set_option maxHeartbeats 1200000 in
/-- Stage-2 `R₁` phase execution engine instantiating `flatCliR1Exec_gen` (`fuelIdx = 9`, `fcFuel2P`). -/
private theorem flatCliR1Phase2_exec (E : S2Env)
    {T_r1 qG_max : ℕ} (ph1Idx : Fin 3) (uR1PC exitPC : ℕ) (p₁ : RAMProgram R₁.r)
    (hR1DispAt : E.r1DispPCs[ph1Idx.val]'(by have := E.EC.hR1DispLen; omega) = relocCallDispPC2 uR1PC p₁)
    (hSitesFit1 : (advQuerySitesAux 0 p₁).length < 2 ^ w)
    (hDispLe1 : advDispFuel (advQuerySitesAux 0 p₁).length ≤ flatCliDispR1 R₁)
    (hProgR1 : ProgAt p uR1PC
      (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w) uR1PC E.r1QRouterPC exitPC faultPC p₁))
    (g1KindOK : Fin K₁ → Prop) {tR1_0 qP1_0 qG1_0 wP1_0 tReserve : ℕ}
    {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    (hPostB : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hqP1Le : qP1_0 ≤ Q_P1_tot) (rem₁_0 : Fin K₁ → ℕ) (hKB : ∀ k, g1KindOK k → qG_max ≤ rem₁_0 k)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool)
    (fuelR1 qP_u qG_u wP_u qF2 tR2 qP2 wP2 : ℕ) (rem₁ : Fin K₁ → ℕ)
    (c₀ : RAMCfg R₁.r) (snap₂ : RAMSnapshot R₂.r) (st₀ : σ_ext) (sessRem₀ cap0 cap1 : ℕ)
    (c_in : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hFitsC0 : RAMDataFits w c₀.data)
    (hHR1 : ramRunHaltsFlat (MPrimGA ℓ Pt + G₁) w p₁ T_r1 T_r1 (bankSz w)
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) (fun s => ∀ x ∈ s, x < bankSz w) post₁
      fuelR1 qP_u qG_u wP_u c₀)
    (hCR1 : ramCanonQueriesWhere (MPrimGA ℓ Pt + G₁) w
      (flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK) p₁ T_r1
      (ansBudgetSum (mprimAnsBudget ℓ) ansG1) fuelR1 c₀)
    (hDec0 : RemDecN g1KindOK qG_u rem₁_0 rem₁)
    (hIP0 : InvPost qF2 rem₁ tR2 qP2 wP2 snap₂) (hFitsS2 : RAMDataFits w snap₂.data)
    (hFitF2 : Fits w qF2) (hFitSC : Fits w sessRem₀)
    (hGIn : GlobalStateInv w c_in) (hParIn : parentInv st₀ c_in)
    (hpcIn : c_in.pc = uR1PC + callOff2 p₁ c₀.pc)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBk1In : c_in.data.regs fcBank1 = bankSz w) (hBk2In : c_in.data.regs fcBank2 = 2 * bankSz w)
    (hPh1In : c_in.data.regs fcR1SavePh = ph1Idx.val)
    (hF2In : c_in.data.regs fcFuel2P = qF2) (hSCIn : c_in.data.regs fcSessCap = sessRem₀)
    (hR1In : ∀ i : Fin R₁.r, c_in.data.regs (embFlatR1 hr₁ i) = c₀.data.regs i)
    (hMem1In : ∀ u < bankSz w, c_in.data.mem (bankSz w + u) = c₀.data.mem u)
    (hR2In : ∀ i : Fin R₂.r, c_in.data.regs (embFlatR2 hr₂ i) = snap₂.data.regs i)
    (hMem2In : ∀ u < bankSz w, c_in.data.mem (2 * bankSz w + u) = snap₂.data.mem u)
    (hTimeIn : c_in.time + costR1 (tR1_0 - c₀.time) (qP1_0 - qP_u) (qG1_0 - qG_u) (wP1_0 - wP_u) +
      costR2 tR2 qP2 sessRem₀ wP2 + tReserve + parentReserve st₀ + 13 ≤ maxTime)
    (hExitR1 : E.R1Exit exitPC qG_max tR1_0 qP1_0 qG1_0 wP1_0 tReserve sessRem₀ g1KindOK post₁ rem₁_0 onHalt c_in) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1 (execOut c_in)
      (foldS2 (flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T_r1 R₂
        (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip onHalt fuelR1 c₀ qF2 snap₂)
        st₀ sessRem₀) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + G₁) (ansBudgetSum (mprimAnsBudget ℓ) ansG1) := fun q => by
    rcases q with pq | gq
    · obtain ⟨a, ha⟩ := S.hShortNEMPrim pq; exact ⟨a, (shortAnsAt_sum_inl_iff _ _ _ _).2 ha⟩
    · obtain ⟨a, ha⟩ := S.hShortNEG1 gq; exact ⟨a, (shortAnsAt_sum_inr_iff _ _ _ _).2 ha⟩
  let σ_r1 := ℕ × ℕ × ℕ × ℕ × (Fin K₁ → ℕ) × RAMSnapshot R₂.r × σ_ext × ℕ
  let RHS : ℕ → σ_r1 → RAMCfg R₁.r → OracleComp (unifSpec + specAnsAt spec_out ansOut) β := fun f st c =>
    foldS2 (flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T_r1 R₂
      (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip onHalt f c st.1 st.2.2.2.2.2.1)
      st.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2
  let ExtraInv : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → σ_r1 → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop :=
    fun tU qP qG wP _ _ st c_L =>
      let ⟨qF2', tR2', qP2', wP2', rem₁', snap₂', st', sessRem'⟩ := st
      RemDecN g1KindOK qG rem₁_0 rem₁' ∧ InvPost qF2' rem₁' tR2' qP2' wP2' snap₂' ∧
      RAMDataFits w snap₂'.data ∧ Fits w qF2' ∧ sessRem' ≤ sessRem₀ ∧ Fits w sessRem' ∧
      parentInv st' c_L ∧ c_L.data.regs fcSessCap = sessRem' ∧
      (∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_in.data.regs (fAAdv j)) ∧
      (∀ ci (hci : ci < 32), ci ∈ ([7, 10, 11, 12] : List ℕ) →
        c_L.data.regs (flatCtrl ci hci) = c_in.data.regs (flatCtrl ci hci)) ∧
      (∀ u < bankSz w, c_L.data.mem u = c_in.data.mem u) ∧
      (∀ j < slotWords, c_L.data.mem (flatSlot w slotWords 0 + j) = c_in.data.mem (flatSlot w slotWords 0 + j)) ∧
      c_L.time + costR1 (tR1_0 - tU) (qP1_0 - qP) (qG1_0 - qG) (wP1_0 - wP) +
        costR2 tR2' qP2' sessRem' wP2' + tReserve + parentReserve st' + 13 ≤ maxTime
  have hS0Lt : flatSlot w slotWords 0 + slotWords ≤ 4 * bankSz w :=
    flatSlot_end_le_four_bank G_geom (s := 0) (by decide)
  have hS0Ge := flatSlot_ge_three_bank w slotWords 0
  have hS0LtS1 : flatSlot w slotWords 0 + slotWords ≤ flatSlot w slotWords 1 := by unfold flatSlot; omega
  have hS0LtS2 : flatSlot w slotWords 0 + slotWords ≤ flatSlot w slotWords 2 := by unfold flatSlot; omega
  have hC4 : ∀ {ci : ℕ} (hci : ci < 32), ci ∈ ([7, 10, 11, 12] : List ℕ) →
      ci ≠ 0 ∧ ci ≠ 1 ∧ ci ≠ 9 ∧ ci ≠ 13 ∧ ci ≠ 14 ∧ ci ≠ 15 ∧ ci ≠ 16 ∧ ci ≠ 17 ∧ ci ≠ 18 ∧
        ci ≠ 19 ∧ ci ≠ 20 ∧ ci ≠ 21 := fun {ci} _ h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  have hCostP : flatCliPrimStepCost1 0 R₁ = 110 + 2 * 0 + 2 * flatCliDispR1 R₁ := rfl
  have hCostG : flatCliR1G1StepCost w n_1 nAns_1 R₁ =
      160 + 63 * n_1 + 21 * nAns_1 + 11 * (n_1 / w) + 11 * (nAns_1 / w) + 2 * flatCliDispR1 R₁ := rfl
  have hSplitMul : ∀ (c a b : ℕ), b < a → c * (a - b) = c + c * (a - (b + 1)) := fun c a b h => by
    rw [show a - b = 1 + (a - (b + 1)) by omega, Nat.mul_add, Nat.mul_one]
  refine flatCliR1Exec_gen (T₁ := T_r1) (tR1_0 := tR1_0) (qP1_0 := qP1_0) (qG1_0 := qG1_0)
    (qG_max := qG_max) (wP1_0 := wP1_0) E.EC g1KindOK ph1Idx uR1PC exitPC p₁ hR1DispAt hSitesFit1 hDispLe1
    hProgR1 hPostB hqP1Le (fun st => st.1) (fun st => st.2.2.2.2.2.1) ExtraInv Rel_final RHS
    (fun hEx _ => by rcases hEx with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hTm⟩; clear * - hTm; omega)
    (fun hEx hNext ht2 _ _ hFrR hFrM => by
      rcases hEx with ⟨hDec, hIP, hFS2, hFF2, hSCLe, hFitSC', hPar, hSC, hAdv, hCtrl, hM0, hS0, hTm⟩
      obtain ⟨_, _, hT', hH'⟩ := hNext
      have htLe := (ramRunHaltsFlat_counters_le hNE
        (fun o sn t qP qG wP hp => let ⟨h1, h2, h3, _, h5⟩ := hPostB o sn t qP qG wP hp.1; ⟨h1, h2, h3, h5⟩) hH').1
      exact ⟨hDec, hIP, hFS2, hFF2, hSCLe, hFitSC',
        E.hParentPres hPar (fun rg hAbv => by
            obtain ⟨hFA, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrR rg hS.2.2.2.2.2.2.2.1 (fun _ => hFA _))
          (fun a hAbv => hFrM a (Or.inr (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega))),
        (hFrR _ (flatCtrl_ne_sys 21 (by decide) 16 (by decide)) (fun _ => (embFlatR1_ne_flatCtrl hr₁ _ 21 (by decide)).symm)).trans hSC,
        fun j => (hFrR _ (fAAdv_ne_sysReg j 16 (by decide)) (fun _ => (embFlatR1_ne_fAAdv hr₁ _ j).symm)).trans (hAdv j),
        fun ci hci hM => (hFrR _ (flatCtrl_ne_sys ci hci 16 (by decide)) (fun _ => (embFlatR1_ne_flatCtrl hr₁ _ ci hci).symm)).trans (hCtrl ci hci hM),
        fun u hu => (hFrM u (Or.inl hu)).trans (hM0 u hu),
        fun j hj => (hFrM _ (Or.inr (by omega))).trans (hS0 j hj), by clear * - ht2 hTm htLe hT'; omega⟩)
    (fun f ⟨qF2', _, _, _, _, snap₂', st', sessRem'⟩ c₀' c₀'' hNoQ hSW => by
      have hSW2 := ramStepWithin_det_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hNoQ hSW
      dsimp only [RHS]; congr 1; congr 1; conv_lhs => unfold flatCliStage2R1Run
      split
      · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
      · rw [hSW2, pure_bind])
    (fun f ⟨qF2', _, _, _, _, snap₂', st', sessRem'⟩ c₀' _ s c₀_next hNoQ hSW => by
      have hSW2 := ramStepWithin_rand_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hNoQ hSW
      have hEq : flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T_r1 R₂
          (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip onHalt (f + 1) c₀' qF2' snap₂' =
          ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inl (c₀'.data.regs s)) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (Fin (c₀'.data.regs s + 1))) >>=
            fun v => flatCliStage2R1Run w p₁ T_r1 R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip
              onHalt f (c₀_next v) qF2' snap₂') := by
        conv_lhs => unfold flatCliStage2R1Run
        split
        · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
        · rw [hSW2, bind_assoc]; exact bind_congr fun v => by rw [pure_bind]
      dsimp only [RHS]; rw [hEq, simulateQ_bind]; simp only [restrictAnsAt, simulateQ_spec_query, foldSub_bind]; rfl)
    (fun {f tU qP qG wP cap0' cap1' st ptr len outBits c₀' c₀'' c_pre c_ex}
        hpH hSW hPostH hFitsC0'' hB hEx hGEx hpcEx hALEx hAPGeEx hAPEndEx hUnpEx hR1Ex hMem1Ex htE _ hmemE hFrE => by
      rcases st with ⟨qF2', tR2', qP2', wP2', rem₁', snap₂', st', sessRem'⟩
      rcases hEx with ⟨hDec, hIP, hFS2, hFF2, hSCLe, hFitSC', hPar, hSC, hAdv, hCtrl, hM0, hS0, hTm⟩
      have hSW2 := ramStepWithin_halt_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hpH hSW
      have hRHS_eq : RHS (f + 1) (qF2', tR2', qP2', wP2', rem₁', snap₂', st', sessRem') c₀' =
          foldS2 (onHalt outBits c₀'' qF2' snap₂') st' sessRem' := by
        dsimp only [RHS]; congr 1; congr 1; conv_lhs => unfold flatCliStage2R1Run
        simp only [hpH, hSW2, pure_bind]
      obtain ⟨htB, hqPB, hqGB, hqGMB, hwPB⟩ := hPostB _ _ _ _ _ _ hPostH
      rw [hRHS_eq]
      exact hExitR1 outBits c₀'' (tU + 1 + wordsFor w outBits.length) qP qG wP qF2' tR2' qP2' wP2'
        rem₁' snap₂' st' sessRem' cap0' cap1' c_ex hPostH hFitsC0'' hFS2 htB hqPB hqGB hqGMB hwPB
        hDec hIP hFF2 hSCLe hGEx
        (E.hParentPres hPar (fun rg hAbv => by obtain ⟨_, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrE rg hS.1 hS.2.1)
          (fun _ _ => hmemE ▸ rfl)) hpcEx
        ((hFrE _ (flatCap_ne_sys 0 10 (by decide)) (flatCap_ne_sys 0 11 (by decide))).trans hB.2.2.2.2.2.2.1)
        ((hFrE _ (flatCap_ne_sys 1 10 (by decide)) (flatCap_ne_sys 1 11 (by decide))).trans hB.2.2.2.2.2.2.2.1)
        ((hFrE _ (flatCtrl_ne_sys 5 (by decide) 10 (by decide)) (flatCtrl_ne_sys 5 (by decide) 11 (by decide))).trans hB.2.2.2.2.2.2.2.2.1)
        ((hFrE _ (flatCtrl_ne_sys 6 (by decide) 10 (by decide)) (flatCtrl_ne_sys 6 (by decide) 11 (by decide))).trans hB.2.2.2.2.2.2.2.2.2.1)
        ((hFrE _ (flatCtrl_ne_sys 9 (by decide) 10 (by decide)) (flatCtrl_ne_sys 9 (by decide) 11 (by decide))).trans hB.2.2.2.2.2.2.2.2.2.2.2.1)
        ((hFrE _ (flatCtrl_ne_sys 21 (by decide) 10 (by decide)) (flatCtrl_ne_sys 21 (by decide) 11 (by decide))).trans hSC)
        hALEx hAPGeEx hAPEndEx hUnpEx hR1Ex hMem1Ex
        (fun i => (hFrE _ (embFlatR2_ne_sys hr₂ i 10 (by decide)) (embFlatR2_ne_sys hr₂ i 11 (by decide))).trans (hB.2.2.2.2.2.2.2.2.2.2.2.2.1 i))
        (fun u hu => by rw [hmemE]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
        (fun j => (hFrE _ (fAAdv_ne_sysReg j 10 (by decide)) (fAAdv_ne_sysReg j 11 (by decide))).trans (hAdv j))
        (fun ci hci hM => (hFrE _ (flatCtrl_ne_sys ci hci 10 (by decide)) (flatCtrl_ne_sys ci hci 11 (by decide))).trans (hCtrl ci hci hM))
        (fun u hu => by rw [hmemE]; exact hM0 u hu)
        (fun j hj => by rw [hmemE]; exact hS0 j hj) (by clear * - htE hTm htB; omega))
    (fun {f st c₀' ptr len outR outLen pq rem} hpQ hPreT hFitQ hDec hAnsFit => by
      rcases st with ⟨qF2', tR2', qP2', wP2', rem₁', snap₂', st', sessRem'⟩
      have hEq : flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T_r1 R₂
          (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip onHalt (f + 1) c₀' qF2' snap₂' =
          ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inr (.inl pq)) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) ((MPrimGA ℓ Pt).Range pq)) >>=
            fun ans =>
              let bits := BitCodec.encode (⟨.inl pq, ans⟩ : Σ q', (MPrimGA ℓ Pt + G₁).Range q')
              let c₀'' := relocQNextCfg w c₀' ptr len outR outLen bits
              if Fits w bits.length ∧ Fits w (c₀'.data.regs outR + (packBits w bits).length) then
                if c₀''.time ≤ T_r1 then
                  flatCliStage2R1Run w p₁ T_r1 R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip
                    onHalt f c₀'' qF2' snap₂'
                else pure false
              else pure false) := by
        conv_lhs => unfold flatCliStage2R1Run
        simp only [hpQ, hPreT, hFitQ, hDec, ↓reduceIte]; rfl
      dsimp only [RHS]; rw [hEq]
      simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp,
        bind_assoc, pure_bind, Function.comp_apply, HasQuery.instOfMonadLift_query]
      conv_lhs => unfold foldSub; rw [OracleComp.construct_query_bind]
      exact bind_congr fun ans => by
        obtain ⟨hF1, hF2, hT'⟩ := hAnsFit ans.1 ans.2
        simp only [hF1, hF2, and_self, hT', ↓reduceIte]; rfl)
    (fun {tU qP qG wP _ _ qLen st c_pre c_q} hEx htQ _ hqP1 _ hwP1 => by
      rcases st with ⟨qF2', tR2', qP2', wP2', rem₁', snap₂', st', sessRem'⟩
      rcases hEx with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hTm⟩
      have hMulP := hSplitMul (flatCliPrimStepCost1 0 R₁) qP1_0 qP hqP1
      refine ⟨by clear * - htQ hTm hMulP hCostP hwP1; omega, fun aWords _ hwP2 =>
        ⟨by have := ph1Idx.isLt; clear * - htQ hTm hMulP hCostP hwP2 this; omega,
         by have := ph1Idx.isLt; clear * - htQ hTm hMulP hCostP hwP2 this; omega⟩⟩)
    (fun {tU qP qG wP _ _ qLen aWords st c_pre c_q c_d c_after outLen}
        hEx htQ _ hmemQ hFrQ hMemD hFrD _ htD hMemA _ htA hFrA _ hqP1 _ hwP1 => by
      rcases st with ⟨qF2', tR2', qP2', wP2', rem₁', snap₂', st', sessRem'⟩
      rcases hEx with ⟨hDec, hIP, hFS2, hFF2, hSCLe, hFitSC', hPar, hSC, hAdv, hCtrl, hM0, hS0, hTm⟩
      have hMulP := hSplitMul (flatCliPrimStepCost1 0 R₁) qP1_0 qP hqP1
      have hFrFA : ∀ k : Fin (flatRShift + r_A), k.val ≠ 512 → k.val ≠ 513 → 256 ≤ k.val →
          c_after.data.regs (fA k) = c_pre.data.regs (fA k) := fun k hk0 hk1 hk2 => by
        rw [hFrA _ (sysReg_ne_fA 16 (by decide) k).symm (flatFA_ne_of_val (by dsimp [embFlatR1]; have := outLen.isLt; omega)),
          hFrD _ (isHubSavedReg_fA hrChain 0 k) (flatFA_ne_of_val hk0) (flatFA_ne_of_val hk1) (fR_ne_fA _ k).symm,
          hFrQ _ (flatFA_notMem_qRegs k)]
      refine ⟨hDec, hIP, hFS2, hFF2, hSCLe, hFitSC',
        E.hParentPres hPar (fun rg hAbv => by
            obtain ⟨hFA, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
            rw [hFrA rg hS.2.2.2.2.2.2.2.1 (hFA _),
              hFrD rg (isHubSavedReg_of_isSavedAbove hAbv) (hFA _) (hFA _) (isSavedAbove_ne_low_fR hAbv _ (by decide)),
              hFrQ rg (by simp [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.2.2.2.1])])
          (fun a hAbv => by
            have h4 := fsp_isSavedMemAbove0_not_lt4 hAbv
            rw [hMemA, hMemD a (Or.inr (by omega)) (isSavedMemAbove_not_hub G_geom hAbv), hmemQ]),
        (hFrFA _ (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide)).trans hSC,
        fun j => (hFrFA _ (by dsimp [flatRShift]; omega) (by dsimp [flatRShift]; omega) (by dsimp [flatRShift]; omega)).trans (hAdv j),
        fun ci hci hM => (hFrFA _ (by dsimp [flatCtrl]; have := (hC4 hci hM).1; omega)
          (by dsimp [flatCtrl]; have := (hC4 hci hM).2.1; omega) (by dsimp [flatCtrl]; omega)).trans (hCtrl ci hci hM),
        fun u hu => by rw [hMemA, hMemD u (Or.inl hu) (Or.inl (by unfold hubBuf1Addr; omega)), hmemQ]; exact hM0 u hu,
        fun j hj => by rw [hMemA, hMemD _ (Or.inr (by omega)) (Or.inl (by unfold hubBuf1Addr; omega)), hmemQ]; exact hS0 j hj,
        by have := ph1Idx.isLt; clear * - htQ htD htA hTm hMulP hCostP hwP1 this; omega⟩)
    (fun {tU qP qG wP _ _ st c_pre c_q} hEx htQ _ hqG1 _ => by
      rcases st with ⟨qF2', tR2', qP2', wP2', rem₁', snap₂', st', sessRem'⟩
      rcases hEx with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hTm⟩
      have hMulG := hSplitMul (flatCliR1G1StepCost w n_1 nAns_1 R₁) qG1_0 qG hqG1
      clear * - htQ hTm hMulG hCostG; omega)
    (fun {f tU qP qG wP cap0' cap1' st c₀' c_pre c_q c_fz ptr len outR outLen g1q rem}
        hQF0 hpQ _ hPreT hFitQ hDec _ _ _ _ hqG1 _ _ hB hEx htQ _ hmemQ hFrQ hGFz hpcFz hmemFz _ htFz hFrFz => by
      rcases st with ⟨qF2', tR2', qP2', wP2', rem₁', snap₂', st', sessRem'⟩
      dsimp only at hQF0; subst hQF0
      rcases hEx with ⟨_, hIP, hFS2, _, _, hFitSC', hPar, hSC, _, _, _, _, hTm⟩
      have hRHS_eq : RHS (f + 1) (0, tR2', qP2', wP2', rem₁', snap₂', st', sessRem') c₀' =
          foldS2 (flatCliStage2R2Fin w R₂ flip false snap₂') st' sessRem' := by
        dsimp only [RHS]; conv_lhs => unfold flatCliStage2R1Run
        simp only [hpQ, hPreT, hFitQ, hDec, ↓reduceIte]
      rw [hRHS_eq]
      have hMulG := hSplitMul (flatCliR1G1StepCost w n_1 nAns_1 R₁) qG1_0 qG hqG1
      exact E.execR1FuelZeroToR2Fin hIP hFS2 hFitSC' hGFz
        (E.hParentPres hPar (fun rg hAbv => by
            obtain ⟨_, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
            exact (hFrFz rg hS.2.2.2.2.2.2.2.1).trans
              (hFrQ rg (by simp [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.2.2.2.1])))
          (fun _ _ => by rw [hmemFz, hmemQ])) hpcFz
        ((hFrFz _ (flatCap_ne_sys 0 16 (by decide))).trans ((hFrQ _ (flatCap_notMem_qRegs 0)).trans hB.2.2.2.2.2.2.1))
        ((hFrFz _ (flatCap_ne_sys 1 16 (by decide))).trans ((hFrQ _ (flatCap_notMem_qRegs 1)).trans hB.2.2.2.2.2.2.2.1))
        ((hFrFz _ (flatCtrl_ne_sys 6 (by decide) 16 (by decide))).trans ((hFrQ _ (flatFA_notMem_qRegs _)).trans hB.2.2.2.2.2.2.2.2.2.1))
        ((hFrFz _ (flatCtrl_ne_sys 21 (by decide) 16 (by decide))).trans ((hFrQ _ (flatFA_notMem_qRegs _)).trans hSC))
        (fun i => (hFrFz _ (embFlatR2_ne_sys hr₂ i 16 (by decide))).trans ((hFrQ _ (flatFA_notMem_qRegs _)).trans (hB.2.2.2.2.2.2.2.2.2.2.2.2.1 i)))
        (fun u hu => by rw [hmemFz, hmemQ]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
        (by clear * - htQ htFz hTm hMulG hCostG; omega))
    (fun {tU qP qG wP _ _ qF2' st c_pre c_q g1q} _ hEx htQ hG1Len _ _ hqG1 _ => by
      rcases st with ⟨qF2_s, tR2', qP2', wP2', rem₁', snap₂', st', sessRem'⟩
      rcases hEx with ⟨_, _, _, hFF2, _, _, _, _, _, _, _, _, hTm⟩
      have hMulG := hSplitMul (flatCliR1G1StepCost w n_1 nAns_1 R₁) qG1_0 qG hqG1
      have hDiv : (BitCodec.encode g1q).length / w ≤ n_1 / w := Nat.div_le_div_right hG1Len
      exact ⟨by unfold Fits at hFF2 ⊢; omega, by clear * - htQ hTm hMulG hCostG hG1Len hDiv; omega⟩)
    (fun {f tU qP qG wP cap0' cap1' qF2' k st c₀' c_pre c_q c_rq ptr len outR outLen g1q rem}
        hQF _ _ hpQ _ hPreT _ hFitQ _ hDec hKind1 hG1Len _ _ _ hqG1 hqGM _ hAnsAll hB hEx _
        htQ _ hmemQ hR1Q hMem1Q hFrQ hGRQ hpcRQ hF2RQ hSORQ hSRRQ hSLRQ hPh2RQ hMemRQ _ htRQ
        hFrRQ hResumeG1 => by
      rcases st with ⟨qF2_s, tR2', qP2', wP2', rem₁', snap₂', st', sessRem'⟩
      dsimp only at hQF; subst hQF
      rcases hEx with ⟨hDec0', hIP, hFS2, hFF2, hSCLe, hFitSC', hPar, hSC, hAdv, hCtrl, hM0, hS0, hTm⟩
      have hRemPos : 0 < rem₁' (kindOf1 g1q) := remDecN_pos hKB hDec0' hqGM hKind1
      obtain ⟨⟨c₀_post, hLoadPost, hHPost⟩, hCPost⟩ :=
        S.hR2Post qF2' rem₁' tR2' qP2' wP2' snap₂' g1q hIP hRemPos hG1Len
      obtain ⟨_, _, _, hRegsC0P, hMemC0P⟩ := flatRamLoad_props hLoadPost
      have hMemOutQ := flatR1GameQ_mem_out G_geom S.hSlotG1 S.hBankG1 (BitCodec.encode g1q) hG1Len c_q.data.mem
      have hMemProps := flatR1GameQ_mem_props (mem₂ := snap₂'.data.mem) hw0 hMemRQ
        (fun u hu => by rw [hmemQ]; exact hB.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu)
      have hMulG := hSplitMul (flatCliR1G1StepCost w n_1 nAns_1 R₁) qG1_0 qG hqG1
      have hDiv1 : (BitCodec.encode g1q).length / w ≤ n_1 / w := Nat.div_le_div_right hG1Len
      have hFrRQF : ∀ k' : Fin (flatRShift + r_A),
          (k'.val ≠ 521 ∧ k'.val ≠ 525 ∧ k'.val ≠ 526 ∧ k'.val ≠ 527 ∧ k'.val ≠ 532) →
          c_rq.data.regs (fA k') = c_pre.data.regs (fA k') := fun k' hk' =>
        (hFrRQ _ (flatFA_notMem_r1GameQ 9 (by decide) k' hk')).trans (hFrQ _ (flatFA_notMem_qRegs k'))
      have hParRQ : parentInv st' c_rq := E.hParentPres hPar
        (fun rg hAbv => by
          obtain ⟨_, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
          exact (hFrRQ rg (isSavedAbove0_notMem_r1GameQ 9 (by decide) hAbv)).trans
            (hFrQ rg (by simp [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.2.2.2.1])))
        (fun a hAbv => by rw [hMemRQ, hMemOutQ a (Or.inr (Or.inr (fsp_isSavedMemAbove0_not_lt4 hAbv))), hmemQ])
      have hRHS_eq : RHS (f + 1) (qF2' + 1, tR2', qP2', wP2', rem₁', snap₂', st', sessRem') c₀' =
          foldSub HE.simMPrim stepS2
            (fun (res : Option (List Bool × RAMCfg R₂.r)) (sr : σ_ext × ℕ) => match res with
              | some (respBits, c₂') =>
                  foldS2 (match respBits with
                    | [] => pure false
                    | _ :: _ =>
                        let bits := BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q respBits⟩ :
                          Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
                        let c₀'' := relocQNextCfg w c₀' ptr len outR outLen bits
                        if Fits w bits.length ∧ Fits w (c₀'.data.regs outR + (packBits w bits).length) then
                          if c₀''.time ≤ T_r1 then
                            flatCliStage2R1Run w p₁ T_r1 R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game)
                              ws₂.game.decR flip onHalt f c₀'' qF2' ⟨c₂'.data, c₂'.touched⟩
                          else pure false
                        else pure false) sr.1 sr.2
              | none => K_halt false sr.1)
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansSess))
              (ramRunWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.handlePostP
                (stepFuel w R₂.tPost R₂.tPostK ws₂.game g1q) (stepFuel w R₂.tPost R₂.tPostK ws₂.game g1q) c₀_post))
            (st', sessRem') := by
        dsimp only [RHS]
        have hUnf : flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T_r1 R₂
            (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip onHalt (f + 1) c₀' (qF2' + 1) snap₂' =
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.handlePostP
              (stepFuel w R₂.tPost R₂.tPostK ws₂.game g1q) snap₂' (BitCodec.encode g1q) >>= fun p2 =>
              match p2.1 with
              | [] => pure false
              | _ :: _ =>
                  let bits := BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q p2.1⟩ :
                    Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
                  let c₀'' := relocQNextCfg w c₀' ptr len outR outLen bits
                  if Fits w bits.length ∧ Fits w (c₀'.data.regs outR + (packBits w bits).length) then
                    if c₀''.time ≤ T_r1 then
                      flatCliStage2R1Run w p₁ T_r1 R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game)
                        ws₂.game.decR flip onHalt f c₀'' qF2' p2.2
                    else pure false
                  else pure false) := by
          conv_lhs => unfold flatCliStage2R1Run
          simp only [hpQ, hPreT, hFitQ, hDec, ↓reduceIte]; rfl
        rw [hUnf, flatEvalRAMPhase_eq_runWithin hLoadPost, bind_assoc, simulateQ_bind, foldSub_bind]
        exact foldSub_congr_halt_c2c fun res ⟨s, r⟩ => by
          cases res with
          | none => simp only [pure_bind, simulateQ_pure, foldSub_pure]
          | some q => rcases q with ⟨out, c'⟩; dsimp only; rw [pure_bind]
      rw [hRHS_eq]
      let tResP := costR1 (tR1_0 - tU) (qP1_0 - qP) (qG1_0 - (qG + 1)) (wP1_0 - wP) +
        (21 * (n_1 + 1 + nAns_1) + 2 * flatCliDispR1 R₁ + 38) + tReserve
      refine flatR2Phase2_exec_gen E.toR2Env 1 (by have := E.EC.hR2DispLen; omega) (by decide)
        E.uR2PostPC E.postAbortChkPC R₂.handlePostP E.hR2Disp1 S.hR2PostSitesFit
        (flatModelDispR_ge_post R₂) E.hProgR2Post (tReserve := tResP) _ (fun sr => K_halt false sr.1)
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) (S.hInvW.2.2.2.2.1 _ _ _ _ _ _ hIP)
        snap₂' (BitCodec.encode g1q) c₀_post hLoadPost hFS2 hHPost (hCPost c₀_post hLoadPost) st' sessRem' cap0' cap1' c_rq
        hGRQ hParRQ (hpcRQ.trans E.hR2PostEq)
        ((hFrRQ _ (flatCap_notMem_r1GameQ 9 (by decide) 0)).trans ((hFrQ _ (flatCap_notMem_qRegs 0)).trans hB.2.2.2.2.2.2.1))
        ((hFrRQ _ (flatCap_notMem_r1GameQ 9 (by decide) 1)).trans ((hFrQ _ (flatCap_notMem_qRegs 1)).trans hB.2.2.2.2.2.2.2.1))
        ((hFrRQF _ (by dsimp only; decide)).trans hB.2.2.2.2.2.2.2.2.2.1) hPh2RQ
        ((hFrRQF _ (by dsimp only; decide)).trans hSC) hFitSC'
        (fun i => ((hFrRQF _ (by dsimp only; have := i.isLt; omega)).trans (hB.2.2.2.2.2.2.2.2.2.2.2.2.1 i)).trans (congrFun hRegsC0P.symm i))
        (fun u hu => by rw [hMemProps.1 u hu, hMemC0P])
        (by dsimp only [tResP]; clear * - htQ htRQ hTm hMulG hCostG hG1Len hDiv1; omega) ?_
      intro respBits c₂' tU2 qP2_u _ wP2_u st'' sessRem'' cap0'' cap1'' c_ex hPostOut hFitsC2'
        htU2 hqP2_u hwP2_u hSCLe'' hGEx hParEx hpcEx hC0Ex hC1Ex hBk2Ex hSCEx hALEx hAPGeEx hAPEndEx
        hUnpEx hR2Ex hMem2Ex hFrEx hMemOutEx hTimeEx
      have hFitSC'' : Fits w sessRem'' := by unfold Fits at hFitSC' ⊢; omega
      cases respBits with
      | nil =>
          simp only [simulateQ_pure, foldSub_pure]
          exact E.execCatchCAbort E.hpPostAb hGEx hParEx hpcEx hC0Ex hC1Ex hALEx (by clear * - hTimeEx; omega)
      | cons b0 tl =>
          rcases hPostOut.2.2.2 with hNil | ⟨hRespLen, hPairEnc, hIPNext⟩
          · cases hNil
          · have hShort1 : ShortAnsAt G₁ ansG1 g1q (ws₂.game.decR g1q (b0 :: tl)) :=
              shortAnsAt_of_pair_encode_append hRespLen hPairEnc
            have hRespLe1 : (b0 :: tl).length ≤ nAns_1 := le_trans hRespLen (S.hAnsG1Le g1q hG1Len)
            obtain ⟨hF1, hF2, hT1', _, _, _⟩ := hAnsAll (ws₂.game.decR g1q (b0 :: tl)) hShort1
            simp only [hF1, hF2, and_self, hT1', ↓reduceIte]
            let c_j := RAMCfg.mk (E.postAbortChkPC + 1) c_ex.data (c_ex.time + 1) c_ex.queries c_ex.touched
            let c_rt := RAMCfg.mk E.r1GameRetPC c_j.data (c_j.time + 1) c_j.queries c_j.touched
            have e1 : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime c_j := by
              simpa [c_j, hpcEx] using exec_branch_eq_false (spec := spec_out) (maxTime := maxTime) c_ex
                (by rw [hpcEx]; exact E.hpPostAb) (by rw [hALEx, hGEx.hZero]; simp) (by clear * - hTimeEx; omega)
            have e2 : ramExec (spec := spec_out) w p maxTime c_j = ramExec w p maxTime c_rt :=
              exec_jump (spec := spec_out) (maxTime := maxTime) c_j E.hpPostJmp (by dsimp [c_j]; clear * - hTimeEx; omega)
            have hFrExFA : ∀ k' : Fin (flatRShift + r_A),
                (k'.val < 256 ∨ (512 ≤ k'.val ∧ k'.val ≠ 512 ∧ k'.val ≠ 513 ∧
                  k'.val ≠ 529 ∧ k'.val ≠ 530 ∧ k'.val ≠ 531 ∧ k'.val ≠ 532 ∧ k'.val ≠ 533)) →
                c_rt.data.regs (fA k') = c_rq.data.regs (fA k') := fun k' hk' =>
              let hW := flatFA_ne_r2Work (hr₂ := hr₂) k' hk'
              hFrEx k' hW.1 (fun _ => hW.2.1) hW.2.2.1 hW.2.2.2.1 hW.2.2.2.2.1 hW.2.2.2.2.2.1 hW.2.2.2.2.2.2.2
            have hS2End := flatSlot_end_le_four_bank G_geom (s := 2) (by decide)
            have hSlot2_rt : unpackWords w c_rt.data.mem (flatSlot w slotWords 2)
                (true :: BitCodec.encode g1q).length = true :: BitCodec.encode g1q := by
              have hEq : unpackWords w c_rt.data.mem (flatSlot w slotWords 2) (true :: BitCodec.encode g1q).length =
                  unpackWords w c_rq.data.mem (flatSlot w slotWords 2) (true :: BitCodec.encode g1q).length :=
                unpackWords_congr w (flatSlot w slotWords 2) _ fun j hj => by
                  have hWL : wordsFor w (true :: BitCodec.encode g1q).length ≤ slotWords :=
                    (wordsFor_mono w (by simp; omega)).trans S.hSlotG1
                  exact hMemOutEx _ (Or.inr (Or.inr ⟨by omega, by omega⟩))
              rw [hEq]; exact hMemProps.2.2 (le_trans (Nat.add_le_add_left (wordsFor_mono w hG1Len) 1) S.hBankG1)
                ((wordsFor_mono w (by omega)).trans S.hSlotG1)
            rw [e1, e2]
            refine hResumeG1 (ws₂.game.decR g1q (b0 :: tl)) (b0 :: tl)
              (qF2', tR2' - tU2, qP2' - qP2_u, wP2' - wP2_u,
                Function.update rem₁' (kindOf1 g1q) (rem₁' (kindOf1 g1q) - 1),
                ⟨c₂'.data, c₂'.touched⟩, st'', sessRem'') cap0'' cap1'' c_rt
              hShort1 hPairEnc hRespLen { hGEx with } rfl hC0Ex hC1Ex
              ((hFrExFA _ (Or.inr (by dsimp only; decide))).trans ((hFrRQF _ (by dsimp only; decide)).trans hB.2.2.2.2.2.2.2.2.1))
              hBk2Ex
              ((hFrExFA _ (Or.inr (by dsimp only; decide))).trans ((hFrRQF _ (by dsimp only; decide)).trans hB.2.2.2.2.2.2.2.2.2.2.1))
              ((hFrExFA _ (Or.inr (by dsimp only; decide))).trans hF2RQ)
              ((hFrExFA _ (Or.inr (by dsimp only; decide))).trans hSORQ)
              ((hFrExFA _ (Or.inr (by dsimp only; decide))).trans hSRRQ)
              ((hFrExFA _ (Or.inr (by dsimp only; decide))).trans hSLRQ)
              hALEx hSlot2_rt hUnpEx hAPGeEx (by dsimp only [c_rt, c_j]; clear * - hAPEndEx; omega)
              (fun i => (hFrExFA _ (Or.inl (by dsimp only; have := i.isLt; omega))).trans
                ((hFrRQ _ (flatFA_notMem_r1GameQ 9 (by decide) _ (by dsimp only; have := i.isLt; omega))).trans (hR1Q i)))
              (fun u hu => by change c_ex.data.mem _ = _; rw [hMemOutEx _ (Or.inl (by omega)), hMemProps.2.1 u hu]; exact hMem1Q u hu)
              hR2Ex hMem2Ex
              (by dsimp only [c_rt, c_j, tResP] at hTimeEx ⊢; clear * - hTimeEx hG1Len hRespLe1; omega) ?_
            intro c_gr c_after hMemA hMemGr _ htA hFrGr hFrA
            refine ⟨remDecN_step hKB hDec0' hqGM hKind1, hIPNext, hFitsC2',
              by unfold Fits at hFF2 ⊢; omega, hSCLe''.trans hSCLe, hFitSC'',
              E.hParentPres hParEx (fun rg hAbv => by
                  obtain ⟨hFA, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
                  exact (hFrA rg hS.2.2.2.2.2.2.2.1 (hFA _)).trans (hFrGr rg (isSavedAbove0_notMem_gameRet hAbv)))
                (fun a hAbv => by rw [hMemA, hMemGr a (Or.inr (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega))]),
              (hFrA _ (flatCtrl_ne_sys 21 (by decide) 16 (by decide)) (embFlatR1_ne_flatCtrl hr₁ _ 21 (by decide)).symm).trans
                ((hFrGr _ (flatFA_notMem_gameRet _)).trans hSCEx),
              fun j => (hFrA _ (fAAdv_ne_sysReg j 16 (by decide)) (embFlatR1_ne_fAAdv hr₁ _ j).symm).trans
                ((hFrGr _ (flatFA_notMem_gameRet _)).trans
                  ((hFrExFA _ (Or.inr (by dsimp [flatRShift]; omega))).trans ((hFrRQF _ (by dsimp [flatRShift]; omega)).trans (hAdv j)))),
              fun ci hci hM =>
                let hc := hC4 hci hM
                (hFrA _ (flatCtrl_ne_sys ci hci 16 (by decide)) (embFlatR1_ne_flatCtrl hr₁ _ ci hci).symm).trans
                  ((hFrGr _ (flatFA_notMem_gameRet _)).trans
                    ((hFrExFA _ (Or.inr (by dsimp [flatCtrl]; omega))).trans ((hFrRQF _ (by dsimp [flatCtrl]; omega)).trans (hCtrl ci hci hM)))),
              fun u hu => by
                rw [hMemA, hMemGr u (Or.inl hu)]; change c_ex.data.mem u = _
                rw [hMemOutEx u (Or.inl (by omega)), hMemRQ, hMemOutQ u (Or.inl (by omega)), hmemQ]; exact hM0 u hu,
              fun j hj => by
                rw [hMemA, hMemGr _ (Or.inr (by omega))]; change c_ex.data.mem _ = _
                rw [hMemOutEx _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), hMemRQ,
                  hMemOutQ _ (Or.inr (Or.inl ⟨by omega, by omega⟩)), hmemQ]; exact hS0 j hj,
              by dsimp only [c_rt, c_j, tResP] at htA hTimeEx ⊢; clear * - htA hTimeEx hG1Len hRespLe1; omega⟩)
    fuelR1 qP_u qG_u wP_u cap0 cap1 (qF2, tR2, qP2, wP2, rem₁, snap₂, st₀, sessRem₀) c₀ c_in
    hFitsC0 hHR1 hCR1 hpcIn hR1In hMem1In
    ⟨hGIn.hZero, hGIn.hOne, hGIn.hW, fun a _ => hGIn.hMemFits a, hGIn.hTouched, hGIn.hCapsFit,
     hC0In, hC1In, hBk1In, hBk2In, hPh1In, hF2In, hR2In, hMem2In⟩
    ⟨hDec0, hIP0, hFitsS2, hFitF2, le_rfl, hFitSC, hParIn, hSCIn, fun _ => rfl, fun _ _ _ => rfl,
     fun _ _ => rfl, fun _ _ => rfl, hTimeIn⟩

set_option maxHeartbeats 1200000 in
/-- Stage-2 Bank-`0` adversary loop instantiating `flatCliAdvLoop_exec_gen`. -/
private theorem flatCliAdvLoop2_exec (E : S2Env)
    (fuelA qFA : ℕ) (rem₀ : Fin K₀ → ℕ) (tR1 qP1 qG1 wP1 : ℕ) (rem₁ : Fin K₁ → ℕ)
    (qF2 tR2 qP2 wP2 : ℕ) (st₀ : σ_ext) (sessRem₀ cap0 cap1 : ℕ)
    (c_A : RAMCfg r_A) (snap₁ : RAMSnapshot R₁.r) (snap₂ : RAMSnapshot R₂.r)
    (c_L : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hFitsA : RAMDataFits w c_A.data) (hFitsS1 : RAMDataFits w snap₁.data) (hFitsS2 : RAMDataFits w snap₂.data)
    (hHaltsA : ramRunHaltsAt G₀ w p_A T_A Q_A Sp_A ans_A (fun s => ∀ x ∈ s, x < bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A)
    (hCanonA : ramCanonQueriesWhere G₀ w
      (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G₀.Domain, bs = BitCodec.encode q) p_A T_A ans_A fuelA c_A)
    (hKindA : RAMKindBudgetAt G₀ w p_A T_A ans_A kindOf0 fuelA rem₀ c_A)
    (hInvR1 : InvR1 qFA rem₀ tR1 qP1 qG1 wP1 rem₁ snap₁)
    (hInvPost : InvPost qF2 rem₁ tR2 qP2 wP2 snap₂)
    (hFitFA : Fits w qFA) (hFitF2 : Fits w qF2) (hFitSC : Fits w sessRem₀)
    (hGL : GlobalStateInv w c_L) (hParL : parentInv st₀ c_L) (hpcL : c_L.pc = E.advBasePC + c_A.pc)
    (hC0L : c_L.data.regs (capReg 0) = cap0) (hC1L : c_L.data.regs (capReg 1) = cap1)
    (hBk1L : c_L.data.regs fcBank1 = bankSz w) (hBk2L : c_L.data.regs fcBank2 = 2 * bankSz w)
    (hFAL : c_L.data.regs fcFuel1A = qFA) (hF2L : c_L.data.regs fcFuel2P = qF2)
    (hSCL : c_L.data.regs fcSessCap = sessRem₀)
    (hAdvRegs : ∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j)
    (hMem0 : ∀ u < bankSz w, c_L.data.mem u = c_A.data.mem u)
    (hR1Regs : ∀ i : Fin R₁.r, c_L.data.regs (embFlatR1 hr₁ i) = snap₁.data.regs i)
    (hMem1 : ∀ u < bankSz w, c_L.data.mem (bankSz w + u) = snap₁.data.mem u)
    (hR2Regs : ∀ i : Fin R₂.r, c_L.data.regs (embFlatR2 hr₂ i) = snap₂.data.regs i)
    (hMem2 : ∀ u < bankSz w, c_L.data.mem (2 * bankSz w + u) = snap₂.data.mem u)
    (hTimeL : c_L.time + flatCliRemTime w 0 n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
      tR1 qP1 qG1 wP1 tR2 qP2 sessRem₀ wP2 (T_A - c_A.time) (Q_A - c_A.queries) +
      parentReserve st₀ + 80 ≤ maxTime) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1 (execOut c_L)
      (foldS2 (flatCliStage2AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
        R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip fuelA c_A qFA snap₁ qF2 snap₂)
        st₀ sessRem₀) := by
  let σ_a := ℕ × ℕ × ℕ × ℕ × ℕ × (Fin K₁ → ℕ) × ℕ × ℕ × ℕ × ℕ ×
    RAMSnapshot R₁.r × RAMSnapshot R₂.r × σ_ext × ℕ
  let RHS : ℕ → RAMCfg r_A → σ_a → OracleComp (unifSpec + specAnsAt spec_out ansOut) β := fun f c s =>
    let ⟨qFA', _, _, _, _, _, qF2', _, _, _, sn₁, sn₂, st', sr'⟩ := s
    foldS2 (flatCliStage2AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
      R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip f c qFA' sn₁ qF2' sn₂) st' sr'
  let ExtraInv : σ_a → (Fin K₀ → ℕ) → ℕ → ℕ → RAMCfg r_A → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop :=
    fun s rem₀' c0 c1 c_a c_l =>
      let ⟨qFA', tR1', qP1', qG1', wP1', rem₁', qF2', tR2', qP2', wP2', sn₁, sn₂, st', sr'⟩ := s
      InvR1 qFA' rem₀' tR1' qP1' qG1' wP1' rem₁' sn₁ ∧ InvPost qF2' rem₁' tR2' qP2' wP2' sn₂ ∧
      RAMDataFits w sn₁.data ∧ RAMDataFits w sn₂.data ∧ Fits w qFA' ∧ Fits w qF2' ∧ Fits w sr' ∧
      parentInv st' c_l ∧ c_l.data.regs (capReg 0) = c0 ∧ c_l.data.regs (capReg 1) = c1 ∧
      c_l.data.regs fcBank1 = bankSz w ∧ c_l.data.regs fcBank2 = 2 * bankSz w ∧
      c_l.data.regs fcFuel1A = qFA' ∧ c_l.data.regs fcFuel2P = qF2' ∧ c_l.data.regs fcSessCap = sr' ∧
      (∀ i : Fin R₁.r, c_l.data.regs (embFlatR1 hr₁ i) = sn₁.data.regs i) ∧
      (∀ u < bankSz w, c_l.data.mem (bankSz w + u) = sn₁.data.mem u) ∧
      (∀ i : Fin R₂.r, c_l.data.regs (embFlatR2 hr₂ i) = sn₂.data.regs i) ∧
      (∀ u < bankSz w, c_l.data.mem (2 * bankSz w + u) = sn₂.data.mem u) ∧
      c_l.time + flatCliRemTime w 0 n_A nAns_A n_1 nAns_1 n_sess nAns_sess p_A R₁ R₂
        tR1' qP1' qG1' wP1' tR2' qP2' sr' wP2' (T_A - c_a.time) (Q_A - c_a.queries) +
        parentReserve st' + 80 ≤ maxTime
  have hAdvCost : flatCliAdvQCost n_A nAns_A p_A =
      100 + 63 * n_A + 21 * nAns_A + 2 * advDispFuel (advQuerySitesAux 0 p_A).length := rfl
  refine flatCliAdvLoop_exec_gen (ans_A := ans_A) (ansOut := ansOut) (clsP := clsP)
    (T_A := T_A) (Q_A := Q_A) (Sp_A := Sp_A) (n_A := n_A) (nAns_A := nAns_A) (maxTime := maxTime)
    (advBasePC := E.advBasePC) (advQBridgePC := E.advQBridgePC) (advQRetPC := E.advQRetPC)
    (advHaltPC := E.advHaltPC) (faultPC := faultPC) (kindOf0 := kindOf0)
    G_geom S.hLawG0 S.hASitesFit S.hGameQ0Pos S.hSlotQA S.hBankQA S.hFitQA
    E.hProgAdv (E.hAdvFZEq ▸ E.hProgAdvQB) E.hProgAdvQR E.hProgAdvHalt
    Rel_final (fun s => s.1) (fun s => s.2.2.2.2.2.2.2.2.2.2.1) ExtraInv RHS
    (fun hE hT' hLe _ => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTm⟩; unfold flatCliRemTime at hTm; clear * - hTm hT' hLe; omega)
    (fun hE => by rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTm⟩; unfold flatCliRemTime at hTm; clear * - hTm; omega)
    (fun {s rem₀' cap0' cap1' c_a c_l} hE hQA => by
      rcases hE with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTm⟩
      have hMul : flatCliAdvQCost n_A nAns_A p_A ≤ flatCliAdvQCost n_A nAns_A p_A * (Q_A - c_a.queries) :=
        Nat.le_mul_of_pos_right _ (by omega)
      unfold flatCliRemTime at hTm; clear * - hTm hMul hAdvCost; omega)
    (fun hE hLe hT' hQ' hFrR hFrM _ htL => by
      rcases hE with ⟨hIR1, hIP, hFS1, hFS2, hFFA, hFF2, hFSC, hPar, hC0, hC1, hB1, hB2, hFA, hF2, hSC,
        hR1, hM1, hR2, hM2, hTm⟩
      exact ⟨hIR1, hIP, hFS1, hFS2, hFFA, hFF2, hFSC,
        E.hParentPres hPar (fun rg hAbv => hFrR rg (fun j => isSavedAbove_ne_fA hAbv _))
          (fun a hAbv => hFrM a (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega)),
        (hFrR _ (fun j => (fAAdv_ne_capReg j 0).symm)).trans hC0,
        (hFrR _ (fun j => (fAAdv_ne_capReg j 1).symm)).trans hC1,
        (hFrR _ (fun j => flatCtrl_ne_fAAdv 5 (by decide) j)).trans hB1,
        (hFrR _ (fun j => flatCtrl_ne_fAAdv 6 (by decide) j)).trans hB2,
        (hFrR _ (fun j => flatCtrl_ne_fAAdv 7 (by decide) j)).trans hFA,
        (hFrR _ (fun j => flatCtrl_ne_fAAdv 9 (by decide) j)).trans hF2,
        (hFrR _ (fun j => flatCtrl_ne_fAAdv 21 (by decide) j)).trans hSC,
        fun i => (hFrR _ (fun j => embFlatR1_ne_fAAdv hr₁ i j)).trans (hR1 i),
        fun u hu => (hFrM _ (by omega)).trans (hM1 u hu),
        fun i => (hFrR _ (fun j => embFlatR2_ne_fAAdv hr₂ i j)).trans (hR2 i),
        fun u hu => (hFrM _ (by omega)).trans (hM2 u hu),
        by unfold flatCliRemTime at hTm ⊢; rw [hQ']; clear * - hTm htL hLe hT'; omega⟩)
    (fun {f c_a c_a' s} hNoQ hSW => by
      rcases s with ⟨qFA', _, _, _, _, _, qF2', _, _, _, sn₁, sn₂, st', sr'⟩
      have hSW2 := ramStepWithin_det_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hNoQ hSW
      dsimp only [RHS]; congr 1; congr 1; conv_lhs => unfold flatCliStage2AdvLoop
      split
      · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
      · rw [hSW2, pure_bind])
    (fun {f bnd c_a s c_a_next d rs} hpR hBnd hSW => by
      rcases s with ⟨qFA', _, _, _, _, _, qF2', _, _, _, sn₁, sn₂, st', sr'⟩
      have hNoQ : ∀ ptr len o ol, p_A[c_a.pc]? ≠ some (.query ptr len o ol) := fun _ _ _ _ h => by rw [hpR] at h; cases h
      have hSW2 := ramStepWithin_rand_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hNoQ hSW
      have hEq : flatCliStage2AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
          R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip (f + 1) c_a qFA' sn₁ qF2' sn₂ =
          ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (.inl bnd) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (Fin (bnd + 1))) >>=
            fun v => flatCliStage2AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
              R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip f (c_a_next v) qFA' sn₁ qF2' sn₂) := by
        conv_lhs => unfold flatCliStage2AdvLoop
        split
        · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
        · rw [hSW2, bind_assoc]; exact bind_congr fun v => by rw [pure_bind]
      dsimp only [RHS]; rw [hEq, simulateQ_bind]; simp only [restrictAnsAt, simulateQ_spec_query, foldSub_bind]; rfl)
    (fun hE => by rcases hE with ⟨_, _, _, _, hFFA, _, _, _, _, _, _, _, hFA, _, _, _, hM1, _, _, _⟩; exact ⟨hFA, hFFA, hM1⟩)
    (fun {f cap0' cap1' s rem₀' c_a c_l c_prev c_fin b c₀_fin}
        hE hLoadFin hGFin hpcFin hPhFin hMemP _ hFrP hRegsC0 hMem1Fin hMemOutFin hFrFin _ htFin hCase => by
      rcases s with ⟨qFA', tR1', qP1', qG1', wP1', rem₁', qF2', tR2', qP2', wP2', sn₁, sn₂, st', sr'⟩
      rcases hE with ⟨hIR1, hIP, hFS1, hFS2, _, hFF2, hFSC, hPar, hC0, hC1, hB1, hB2, _, hF2, hSC, hR1, _, hR2, hM2, hTm⟩
      have hRHS_eq : RHS (f + 1) c_a (qFA', tR1', qP1', qG1', wP1', rem₁', qF2', tR2', qP2', wP2', sn₁, sn₂, st', sr') =
          foldS2 (flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁.finishP R₁.tFin R₂
            (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip
            (fun outFin _ _ snap₂' => flatCliStage2R2Fin w R₂ flip (decodeOrDefault false outFin) snap₂')
            R₁.tFin c₀_fin qF2' sn₂) st' sr' := by
        dsimp only [RHS]; congr 1; congr 1
        rcases hCase with ⟨_, _, _, _, hpH, hSW, rfl⟩ | ⟨_, _, _, _, _, _, hQ0, rfl, hpQ, hPreT, hFitQ, hDec⟩
        · have hSW2 := ramStepWithin_halt_spec_change_fl (S₂ := MPrimGA ℓ Pt + SessGA ℓ) hpH hSW
          conv_lhs => unfold flatCliStage2AdvLoop
          simp only [hpH, hSW2, pure_bind, flatCliStage2FinRun, hLoadFin]
        · dsimp only at hQ0; subst hQ0; conv_lhs => unfold flatCliStage2AdvLoop
          simp only [hpQ, hPreT, hFitQ, hDec, ↓reduceIte, flatCliStage2FinRun, hLoadFin]
      obtain ⟨⟨c₀_fin', hLoadFin', hHFin⟩, hCFin⟩ := S.hR1Fin qFA' rem₀' tR1' qP1' qG1' wP1' rem₁' sn₁ b hIR1
      rw [hLoadFin] at hLoadFin'; cases hLoadFin'
      have hFrFA : ∀ k' : Fin (flatRShift + r_A), k'.val ≠ 516 → k'.val ≠ 528 →
          c_fin.data.regs (fA k') = c_l.data.regs (fA k') := fun k' h1 h2 =>
        (hFrFin _ (flatFA_notMem_advHalt 4 16 (by decide) (by decide) k' h1 h2)).trans (hFrP _ (flatFA_notMem_adv4 k'))
      have hBGe2 : 2 ≤ bankSz w :=
        Nat.le_trans (by decide : 2 ≤ 2 ^ 60) (Nat.pow_le_pow_right (by decide) (by have := G_geom.hw_lo; omega))
      rw [hRHS_eq]
      refine flatCliR1Phase2_exec E ⟨2, by decide⟩ E.uR1FinPC E.r1HaltPC R₁.finishP E.hR1Disp2
        S.hR1FinSitesFit (flatCliDispR1_ge_fin R₁) E.hProgR1Fin g1KindFin
        (tR1_0 := tR1') (qP1_0 := qP1') (qG1_0 := qG1') (wP1_0 := wP1') (tReserve := 34)
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) (S.hInvW.1 _ _ _ _ _ _ _ _ hIR1)
        rem₁' (S.hR1FinKindBound _ _ _ _ _ _ _ _ hIR1) _ R₁.tFin 0 0 0 qF2' tR2' qP2' wP2' rem₁'
        c₀_fin sn₂ st' sr' cap0' cap1' c_fin (ramDataFits_ramLoad hFS1 hLoadFin) hHFin (hCFin c₀_fin hLoadFin)
        (RemDecN.zero rem₁') hIP hFS2 hFF2 hFSC hGFin
        (E.hParentPres hPar (fun rg hAbv => by
            obtain ⟨_, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv
            exact (hFrFin rg (isSavedAbove0_notMem_advHalt 4 16 (by decide) (by decide) hAbv)).trans
              (hFrP rg (by simp [hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1])))
          (fun a hAbv => by rw [hMemOutFin a (Or.inr (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega)), hMemP]))
        (by rw [hpcFin, E.hUR1FinEq, (flatRamLoad_props hLoadFin).1, callOff2_zero, Nat.add_zero])
        ((hFrFin _ (flatCap_notMem_advHalt 4 16 (by decide) (by decide) 0)).trans ((hFrP _ (flatCap_notMem_adv4 0)).trans hC0))
        ((hFrFin _ (flatCap_notMem_advHalt 4 16 (by decide) (by decide) 1)).trans ((hFrP _ (flatCap_notMem_adv4 1)).trans hC1))
        ((hFrFA _ (by dsimp only; decide) (by dsimp only; decide)).trans hB1)
        ((hFrFA _ (by dsimp only; decide) (by dsimp only; decide)).trans hB2) hPhFin
        ((hFrFA _ (by dsimp only; decide) (by dsimp only; decide)).trans hF2)
        ((hFrFA _ (by dsimp only; decide) (by dsimp only; decide)).trans hSC)
        (fun i => ((hFrFA _ (by dsimp only; have := i.isLt; omega) (by dsimp only; have := i.isLt; omega)).trans (hR1 i)).trans (congrFun hRegsC0.symm i))
        hMem1Fin
        (fun i => (hFrFA _ (by dsimp only; have := i.isLt; omega) (by dsimp only; have := i.isLt; omega)).trans (hR2 i))
        (fun u hu => by rw [hMemOutFin _ (Or.inr (by omega)), hMemP]; exact hM2 u hu)
        (by rw [(flatRamLoad_props hLoadFin).2.1, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero]
            unfold flatCliRemTime at hTm; clear * - htFin hTm; omega) ?_
      intro outBits _ _ _ _ _ _ tR2'' qP2'' wP2'' _ snap₂'' st'' sr'' cap0'' cap1'' c_ex
        hPostOut _ hFitsS2'' _ _ _ _ _ _ hIP'' _ hSCLe'' hGEx hParEx hpcEx hC0Ex hC1Ex _ hBk2Ex _
        hSCEx hALEx _ hAPEndEx hUnpEx _ _ hR2Ex hMem2Ex _ _ _ _ hTimeEx
      exact E.execR1HaltToR2Fin hPostOut.2.2.2.2.2 hIP'' hFitsS2'' (by unfold Fits at hFSC ⊢; omega)
        hGEx hParEx hpcEx hC0Ex hC1Ex hBk2Ex hSCEx hALEx hAPEndEx hUnpEx hR2Ex hMem2Ex (by clear * - hTimeEx; omega))
    (fun {f qFA' cap0' cap1' k s rem₀' c_a c_l c_br ptr len outR outLen g0q remQ c₀_h}
        hQF hFitsA' hE hGL' _ _ hpQ _ hQA1 hPreT hFitQ _ hDec hLenLeA hLenEqG hRemPos hAdvNext
        hLoadH hGBr hpcBr hFABr hSOBr hSRBr hSLBr hPh1Br hRegsC0 hMem1Br hMemBrOut hSlot0Br _ htBr
        hBrC hBrCap hBrR1 hBrR2 hBrAdv hBrFR hMem0L hRetToLoop => by
      rcases s with ⟨qFA_s, tR1', qP1', qG1', wP1', rem₁', qF2', tR2', qP2', wP2', sn₁, sn₂, st', sr'⟩
      dsimp only at hQF; subst hQF
      rcases hE with ⟨hIR1, hIP, hFS1, hFS2, hFFA, hFF2, hFSC, hPar, hC0, hC1, hB1, hB2, _, hF2, hSC, hR1, _, hR2, hM2, hTm⟩
      obtain ⟨⟨c₀_h', hLoadH', hHH⟩, hCH⟩ := S.hR1Handle qFA' rem₀' tR1' qP1' qG1' wP1' rem₁' sn₁ g0q hIR1 hRemPos hLenLeA
      rw [hLoadH] at hLoadH'; cases hLoadH'
      have hMulQA : flatCliAdvQCost n_A nAns_A p_A * (Q_A - c_a.queries) =
          flatCliAdvQCost n_A nAns_A p_A + flatCliAdvQCost n_A nAns_A p_A * (Q_A - (c_a.queries + 1)) := by
        rw [show Q_A - c_a.queries = 1 + (Q_A - (c_a.queries + 1)) by omega, Nat.mul_add, Nat.mul_one]
      have hRHS_eq : RHS (f + 1) c_a (qFA' + 1, tR1', qP1', qG1', wP1', rem₁', qF2', tR2', qP2', wP2', sn₁, sn₂, st', sr') =
          foldS2 (flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁.handleP
            (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip
            (fun outR1 c_R1' qF2'' snap₂' =>
              let bits := BitCodec.encode (⟨g0q, ws₁.game.decR g0q outR1⟩ : Σ q', G₀.Range q')
              let c_a' := relocQNextCfg w c_a ptr len outR outLen bits
              let sn₁' : RAMSnapshot R₁.r := ⟨c_R1'.data, c_R1'.touched⟩
              if Fits w bits.length ∧ Fits w (c_a.data.regs outR + (packBits w bits).length) then
                if c_a'.time ≤ T_A then
                  flatCliStage2AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game) ws₁.game.decR
                    R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip f c_a' qFA' sn₁' qF2'' snap₂'
                else flatCliStage2FinRun w R₁ R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip false sn₁' qF2'' snap₂'
              else flatCliStage2FinRun w R₁ R₂ (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip false sn₁' qF2'' snap₂')
            (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) c₀_h qF2' sn₂) st' sr' := by
        dsimp only [RHS]; congr 1; congr 1; conv_lhs => unfold flatCliStage2AdvLoop
        simp only [hpQ, hPreT, hFitQ, hDec, ↓reduceIte, hLoadH]; rfl
      rw [hRHS_eq]
      let tResH := (T_A - c_a.time) + flatCliAdvQCost n_A nAns_A p_A * (Q_A - (c_a.queries + 1)) +
        (21 * (n_A + nAns_A) + 2 * advDispFuel (advQuerySitesAux 0 p_A).length + 15) + 80
      refine flatCliR1Phase2_exec E ⟨1, by decide⟩ E.uR1HandlePC E.advQRetPC R₁.handleP E.hR1Disp1
        S.hR1HandleSitesFit (flatCliDispR1_ge_handle R₁) E.hProgR1Handle (g1KindStep g0q)
        (tR1_0 := tR1') (qP1_0 := qP1') (qG1_0 := qG1') (wP1_0 := wP1') (tReserve := tResH)
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) (S.hInvW.1 _ _ _ _ _ _ _ _ hIR1)
        rem₁' (S.hR1HandleKindBound _ _ _ _ _ _ _ _ g0q hIR1 hRemPos hLenLeA) _
        (stepFuel w R₁.tStep R₁.tStepK ws₁.game g0q) 0 0 0 qF2' tR2' qP2' wP2' rem₁' c₀_h sn₂
        st' sr' cap0' cap1' c_br (ramDataFits_ramLoad hFS1 hLoadH) hHH (hCH c₀_h hLoadH) (RemDecN.zero rem₁')
        hIP hFS2 hFF2 hFSC hGBr
        (E.hParentPres hPar (fun rg hAbv => by
            rcases hAbv with rfl | rfl | rfl | ⟨cls, _, rfl⟩ | ⟨i, _, rfl⟩
            · exact hGBr.hZero.trans hGL'.hZero.symm
            · exact hGBr.hOne.trans hGL'.hOne.symm
            · exact hGBr.hW.trans hGL'.hW.symm
            · exact hBrCap cls
            · exact hBrFR i)
          (fun a hAbv => hMemBrOut a (Or.inr (Or.inr (by have := flatSlot_end_le_four_bank G_geom (s := 0) (by decide); have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega)))))
        (by rw [hpcBr, E.hUHandleEq, (flatRamLoad_props hLoadH).1, callOff2_zero, Nat.add_zero])
        ((hBrCap 0).trans hC0) ((hBrCap 1).trans hC1)
        ((hBrC 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hB1)
        ((hBrC 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hB2) hPh1Br
        ((hBrC 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hF2)
        ((hBrC 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSC)
        (fun i => ((hBrR1 hr₁ i).trans (hR1 i)).trans (congrFun hRegsC0.symm i))
        hMem1Br (fun i => (hBrR2 hr₂ i).trans (hR2 i))
        (fun u hu => (hMemBrOut _ (Or.inr (Or.inl ⟨by omega, by have := flatSlot_ge_three_bank w slotWords 0; omega⟩))).trans (hM2 u hu))
        (by rw [(flatRamLoad_props hLoadH).2.1, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero, Nat.sub_zero]
            dsimp only [tResH]; unfold flatCliRemTime at hTm; clear * - htBr hTm hMulQA hAdvCost hLenEqG hLenLeA; omega) ?_
      intro outR1 c_R1' tU1 qP1_u qG1_u wP1_u qF2'' tR2'' qP2'' wP2'' rem₁'' snap₂'' st'' sr'' cap0'' cap1'' c_ex
        hPostH hFitsR1' hFitsS2'' _ _ _ _ _ hDec1 hIP'' hFitF2'' hSCLe'' hGEx hParEx hpcEx hC0Ex hC1Ex
        hB1Ex hB2Ex hF2Ex hSCEx hALEx hAPGeEx hAPEndEx hUnpEx hR1Ex hMem1Ex hR2Ex hMem2Ex
        hAdvEx hCtrlEx hMem0Ex hSlot0Ex hTimeEx
      obtain ⟨_, _, _, _, _, hRespLen, hPairEnc, hIR1Next⟩ := hPostH
      have hRespLenMax : outR1.length ≤ nAns_A := le_trans hRespLen (S.hAnsALe g0q)
      have hShort0 : ShortAnsAt G₀ ans_A g0q (ws₁.game.decR g0q outR1) := shortAnsAt_of_pair_encode_append hRespLen hPairEnc
      obtain ⟨hFitB0, hFitOut0, hTA', _⟩ := hAdvNext (ws₁.game.decR g0q outR1) hShort0
      simp only [hFitB0, hFitOut0, and_self, hTA', ↓reduceIte]
      refine hRetToLoop (ws₁.game.decR g0q outR1) outR1
        (qFA', tR1' - tU1, qP1' - qP1_u, qG1' - qG1_u, wP1' - wP1_u, rem₁'',
          qF2'', tR2'', qP2'', wP2'', ⟨c_R1'.data, c_R1'.touched⟩, snap₂'', st'', sr'')
        cap0'' cap1'' c_ex hShort0 hPairEnc hGEx hpcEx
        ((hCtrlEx 10 (by decide) (by simp)).trans hSOBr)
        ((hCtrlEx 11 (by decide) (by simp)).trans hSRBr)
        ((hCtrlEx 12 (by decide) (by simp)).trans (hSLBr.trans hLenEqG))
        hALEx hAPGeEx (by clear * - hAPEndEx; omega)
        (by rw [← hLenEqG, ← hSlot0Br]
            exact unpackWords_congr w (flatSlot w slotWords 0) (c_a.data.regs len) fun j hj =>
              hSlot0Ex j (lt_of_lt_of_le hj (hLenEqG ▸ (wordsFor_mono w (n₂ := n_A + nAns_A + 1) (by omega)).trans S.hSlotQA)))
        hUnpEx (fun j => (hAdvEx j).trans (hBrAdv j))
        (fun u hu => (hMem0Ex u hu).trans ((hMemBrOut u (Or.inl hu)).trans (hMem0L u hu)))
        (by dsimp only [tResH] at hTimeEx; clear * - hTimeEx hLenLeA hRespLenMax; omega) ?_
      intro c_next hMemNOut0 hFrN _ htN
      exact ⟨hIR1Next rem₁'' hDec1, hIP'', hFitsR1', hFitsS2'', by unfold Fits at hFFA ⊢; omega,
        hFitF2'', by unfold Fits at hFSC ⊢; omega,
        E.hParentPres hParEx (fun rg hAbv => hFrN rg (isSavedAbove0_notMem_advRet hAbv outLen))
          (fun a hAbv => hMemNOut0 a (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega)),
        (hFrN _ (flatCap_notMem_advRet 0 outLen)).trans hC0Ex,
        (hFrN _ (flatCap_notMem_advRet 1 outLen)).trans hC1Ex,
        (hFrN _ (flatFA_notMem_advRet _ (by dsimp [flatRShift]; decide) outLen)).trans hB1Ex,
        (hFrN _ (flatFA_notMem_advRet _ (by dsimp [flatRShift]; decide) outLen)).trans hB2Ex,
        (hFrN _ (flatFA_notMem_advRet _ (by dsimp [flatRShift]; decide) outLen)).trans ((hCtrlEx 7 (by decide) (by simp)).trans hFABr),
        (hFrN _ (flatFA_notMem_advRet _ (by dsimp [flatRShift]; decide) outLen)).trans hF2Ex,
        (hFrN _ (flatFA_notMem_advRet _ (by dsimp [flatRShift]; decide) outLen)).trans hSCEx,
        fun i => (hFrN _ (flatFA_notMem_advRet _ (by have := i.isLt; dsimp [flatRShift]; omega) outLen)).trans (hR1Ex i),
        fun u hu => (hMemNOut0 _ (by omega)).trans (hMem1Ex u hu),
        fun i => (hFrN _ (flatFA_notMem_advRet _ (by have := i.isLt; dsimp [flatRShift]; omega) outLen)).trans (hR2Ex i),
        fun u hu => (hMemNOut0 _ (by omega)).trans (hMem2Ex u hu),
        by unfold flatCliRemTime; dsimp only [tResH, relocQNextCfg] at hTimeEx htN ⊢
           clear * - hTimeEx htN hLenLeA hRespLenMax; omega⟩)
    (fun {s qFA' _ _ rem₀' _ _ g0q} hQF hE hRemPos hLenLe => by
      rcases s with ⟨_, tR1', qP1', qG1', wP1', rem₁', _, _, _, _, sn₁, _, _, _⟩
      dsimp only at hQF; subst hQF
      obtain ⟨⟨c₀_h, hLoadH, _⟩, _⟩ := S.hR1Handle qFA' rem₀' tR1' qP1' qG1' wP1' rem₁' sn₁ g0q hE.1 hRemPos hLenLe
      exact ⟨c₀_h, hLoadH⟩)
    fuelA (qFA, tR1, qP1, qG1, wP1, rem₁, qF2, tR2, qP2, wP2, snap₁, snap₂, st₀, sessRem₀)
    rem₀ cap0 cap1 c_A c_L hFitsA hHaltsA hCanonA hKindA hGL hpcL hAdvRegs hMem0
    ⟨hInvR1, hInvPost, hFitsS1, hFitsS2, hFitFA, hFitF2, hFitSC, hParL, hC0L, hC1L, hBk1L, hBk2L,
     hFAL, hF2L, hSCL, hR1Regs, hMem1, hR2Regs, hMem2, hTimeL⟩

set_option maxHeartbeats 1200000 in
/-- Unified Stage-2 resume bridge shared by `.pausedInit`, `.pausedHandle`, and `.pausedFin`. -/
private theorem flatCli_resume_r1_exec (E : S2Env)
    {T_r1 qG_max : ℕ} (ph1Idx : Fin 3) (uR1PC exitPC : ℕ) (p₁ : RAMProgram R₁.r)
    (hR1DispAt : E.r1DispPCs[ph1Idx.val]'(by have := E.EC.hR1DispLen; omega) = relocCallDispPC2 uR1PC p₁)
    (hSitesFit1 : (advQuerySitesAux 0 p₁).length < 2 ^ w)
    (hDispLe1 : advDispFuel (advQuerySitesAux 0 p₁).length ≤ flatCliDispR1 R₁)
    (hProgR1 : ProgAt p uR1PC
      (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w) uR1PC E.r1QRouterPC exitPC faultPC p₁))
    (g1KindOK : Fin K₁ → Prop) {post₁ : List Bool → RAMSnapshot R₁.r → ℕ → ℕ → ℕ → ℕ → Prop}
    {tR1_0 qP1_0 qG1_0 wP1_0 tR1 qP1 qG1 wP1 qP_u qG_u wP_u tR2 qP2 wP2 tReserve : ℕ}
    (hPostB : ∀ o sn tU qP qG wP, post₁ o sn tU qP qG wP →
      tU ≤ tR1_0 ∧ qP ≤ qP1_0 ∧ qG ≤ qG1_0 ∧ qG ≤ qG_max ∧ wP ≤ wP1_0)
    (hqP1Le : qP1_0 ≤ Q_P1_tot) (rem₁_0 rem₁ : Fin K₁ → ℕ)
    (g1q : G₁.Domain) (snap₂ : RAMSnapshot R₂.r) (c_R1 : RAMCfg R₁.r)
    (fuelR1 : ℕ) (ptr1 len1 outR1 outLen1 : Fin R₁.r) (k1 : ℕ)
    (hTimeSplit : c_R1.time ≤ tR1_0 ∧ tR1 = tR1_0 - c_R1.time)
    (hCntSplit : qP_u + qP1 = qP1_0 ∧ qG_u + 1 + qG1 = qG1_0 ∧ wP_u + wP1 = wP1_0)
    (hInvPaused : InvPaused g1q rem₁ tR2 qP2 wP2 snap₂)
    (hPausedR1 : FlatCliPausedR1OK (Pt := Pt) (ℓ := ℓ) G₁ w T_r1 p₁ ansG1 n_1 kindOf1
      g1KindOK qG_max g1q c_R1 fuelR1 ptr1 len1 outR1 outLen1 qP_u qG_u wP_u rem₁_0 rem₁ post₁)
    (onHalt : List Bool → RAMCfg R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool)
    (st₀ : σ_ext) (cap0 cap1 : ℕ) (c_in : RAMCfg (linkRegs rChain (flatRShift + r_A)))
    (hGIn : GlobalStateInv w c_in) (hParIn : parentInv st₀ c_in) (hpcIn : c_in.pc = E.pausedEntryPC)
    (hC0In : c_in.data.regs (capReg 0) = cap0) (hC1In : c_in.data.regs (capReg 1) = cap1)
    (hBk1In : c_in.data.regs fcBank1 = bankSz w) (hBk2In : c_in.data.regs fcBank2 = 2 * bankSz w)
    (hF2In : c_in.data.regs fcFuel2P = qFuel₂) (hSCIn : c_in.data.regs fcSessCap = Q_G2_tot)
    (hPausedBase : flatCliPausedR1Base w slotWords n_1 p₁ T_r1 hr₁ hr₂ ph1Idx.val g1q snap₂ c_R1
      ptr1 len1 outR1 outLen1 k1 c_in.data.mem (fun k => c_in.data.regs (fA k)))
    (hTimeIn : c_in.time + costR1 tR1 qP1 qG1 wP1 + costR2 tR2 qP2 Q_G2_tot wP2 +
      flatCliResumeOverhead n_1 nAns_1 R₁ + tReserve + parentReserve st₀ ≤ maxTime)
    (hExitR1 : E.R1Exit exitPC qG_max tR1_0 qP1_0 qG1_0 wP1_0 tReserve Q_G2_tot g1KindOK post₁ rem₁_0 onHalt c_in) :
    CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1 (execOut c_in)
      (foldS2 (do
          let (respBits, snap₂') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R₂.resumeP R₂.tRes snap₂ [flip]
          match respBits with
          | [] => pure false
          | _ :: _ =>
              let bits := BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q respBits⟩ :
                Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
              let c_R1' := relocQNextCfg w c_R1 ptr1 len1 outR1 outLen1 bits
              if Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + (packBits w bits).length) then
                if c_R1'.time ≤ T_r1 then
                  flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T_r1 R₂
                    (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip onHalt fuelR1 c_R1' qFuel₂ snap₂'
                else pure false
              else pure false) st₀ Q_G2_tot) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw1 : 1 ≤ w := by omega
  have hBGe2 : 2 ≤ bankSz w :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by have := G_geom.hw_lo; omega))
  rcases hPausedBase with ⟨_, hPh1In, hR2In, hMem2In, hR1In, hMem1In, _, hSO1In, hSR1In,
    hSL1In, hSlot2In, hFitsS2, hFitsR1, ⟨hk1, hSite1⟩, _, hLen1Eq, hG1Len, _, _, _, _⟩
  obtain ⟨hKB, hDecInit, hPausedStep⟩ := hPausedR1
  obtain ⟨c_lf, eLF, hpcLF, hmemLF, _, htcLF, htLF, hFrLF⟩ :=
    flatLoadFlipCode_exec (spec := spec_out) (maxTime := maxTime) flip hw1 E.hProgFlip
      (by have := G_geom.pow_eq; unfold Fits; omega) c_in hpcIn hGIn.hOne
      (by unfold flatCliResumeOverhead at hTimeIn; clear * - hTimeIn; omega)
  let c_u := RAMCfg.mk E.uR2ResPC (c_lf.data.set fcR2SavePh 0) (c_lf.time + 1) c_lf.queries c_lf.touched
  have ePh0 : ramExec (spec := spec_out) w p maxTime c_lf = ramExec w p maxTime c_u := by
    simpa [c_u, hpcLF, E.hUR2ResEq] using exec_const (spec := spec_out) (maxTime := maxTime) c_lf
      (by rw [hpcLF]; exact E.hpResPh) (Nat.two_pow_pos w)
      (by rw [htLF]; unfold flatCliResumeOverhead at hTimeIn; clear * - hTimeIn; omega)
  have hFrU : ∀ rg : Fin (linkRegs rChain (flatRShift + r_A)),
      rg ≠ fcR2SavePh → rg ≠ regTmp1 → rg ≠ regTmp2 → c_u.data.regs rg = c_in.data.regs rg :=
    fun rg nPh n1 n2 => by dsimp only [c_u, RAMData.set]; rw [Function.update_of_ne nPh]; exact hFrLF rg n1 n2
  have hPackFlipLen : (packBits w [flip]).length = 1 := by
    rw [packBits_length hw0]; unfold wordsFor
    simp only [Nat.ne_of_gt hw0, ↓reduceIte, List.length_cons, List.length_nil]
    rw [show 1 + w - 1 = w by omega, Nat.div_self hw0]
  have hGU : GlobalStateInv w c_u := fsp_mkGInv_frame (W := [fcR2SavePh, regTmp1, regTmp2]) hGIn
    (fun rg h => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; exact hFrU rg h.1 h.2.1 h.2.2)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(flatCtrl_ne_sys 20 (by decide) 0 (by decide)).symm, sysReg_ne (by decide), sysReg_ne (by decide)⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(flatCtrl_ne_sys 20 (by decide) 1 (by decide)).symm, sysReg_ne (by decide), sysReg_ne (by decide)⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨(flatCtrl_ne_sys 20 (by decide) 2 (by decide)).symm, sysReg_ne (by decide), sysReg_ne (by decide)⟩)
    (fun cls => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨flatCap_ne_ctrl cls 20 (by decide), flatCap_ne_sys cls 16 (by decide), flatCap_ne_sys cls 17 (by decide)⟩)
    (fun a => by
      change c_lf.data.mem a < 2 ^ w; rw [hmemLF]
      by_cases h0 : a = 2 * bankSz w
      · subst h0; simpa using (writeWords_in c_in.data.mem (2 * bankSz w) (1 :: packBits w [flip]) 0 (by simp)).symm ▸ Nat.one_lt_two_pow (Nat.ne_of_gt hw0)
      · by_cases h1 : a = 2 * bankSz w + 1
        · subst h1; rw [writeWords_in c_in.data.mem (2 * bankSz w) (1 :: packBits w [flip]) 1 (by simp [hPackFlipLen])]
          simp only [List.getElem_cons_succ]; exact packBits_mem_lt [flip] (List.getElem_mem (by omega))
        · rw [writeWords_out _ (2 * bankSz w) _ a (by simp; omega)]; exact hGIn.hMemFits a)
    (fun a ha => by
      change a ∈ c_lf.touched at ha; rw [htcLF] at ha
      rcases Finset.mem_insert.1 ha with rfl | h1
      · omega
      · rcases Finset.mem_insert.1 h1 with rfl | h0
        · omega
        · exact hGIn.hTouched a h0)
  have hParU : parentInv st₀ c_u := E.hParentPres hParIn
    (fun rg hAbv => by obtain ⟨hFA, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrU rg (hFA _) hSys.2.2.2.2.2.2.2.1 hSys.2.2.2.2.2.2.2.2.1)
    (fun a hAbv => by
      change c_lf.data.mem a = c_in.data.mem a; rw [hmemLF]
      have := fsp_isSavedMemAbove0_not_lt4 hAbv; exact writeWords_out _ (2 * bankSz w) _ a (Or.inr (by simp; omega)))
  obtain ⟨⟨c₀_res, hLoadRes, hHRes⟩, hCRes⟩ := S.hR2Res g1q rem₁ tR2 qP2 wP2 snap₂ hInvPaused
  obtain ⟨_, _, _, hRegsC0Res, hMemC0Res⟩ := flatRamLoad_props hLoadRes
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at hMemC0Res
  have hMem2U : ∀ u < bankSz w, c_u.data.mem (2 * bankSz w + u) = c₀_res.data.mem u := fun u hu => by
    change c_lf.data.mem (2 * bankSz w + u) = _; rw [hmemLF, hMemC0Res]
    by_cases hIn : u < (1 :: packBits w [flip]).length
    · simpa using (writeWords_in c_in.data.mem (2 * bankSz w) (1 :: packBits w [flip]) u hIn).trans
        (writeWords_in snap₂.data.mem 0 (1 :: packBits w [flip]) u hIn).symm
    · rw [writeWords_out _ (2 * bankSz w) _ _ (Or.inr (by omega)), writeWords_out _ 0 _ u (Or.inr (by omega))]; exact hMem2In u hu
  rw [eLF, ePh0, flatEvalRAMPhase_eq_runWithin hLoadRes, bind_assoc, simulateQ_bind, foldSub_bind]
  rw [foldSub_congr_halt_c2c
    (K₂ := fun (res : Option (List Bool × RAMCfg R₂.r)) (st' : σ_ext × ℕ) => match res with
      | some (respBits, c₂') =>
          foldS2 (match respBits with
            | [] => pure false
            | _ :: _ =>
                let bits := BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q respBits⟩ : Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
                let c_R1' := relocQNextCfg w c_R1 ptr1 len1 outR1 outLen1 bits
                if Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + (packBits w bits).length) then
                  if c_R1'.time ≤ T_r1 then
                    flatCliStage2R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w p₁ T_r1 R₂
                      (stepFuel w R₂.tPost R₂.tPostK ws₂.game) ws₂.game.decR flip onHalt fuelR1 c_R1' qFuel₂ ⟨c₂'.data, c₂'.touched⟩
                  else pure false
                else pure false) st'.1 st'.2
      | none => K_halt false st'.1)
    (fun res ⟨s, r⟩ => by cases res with | none => simp only [pure_bind, simulateQ_pure, foldSub_pure] | some q => rcases q with ⟨out, c'⟩; dsimp only; rw [pure_bind])]
  let tRes2 := costR1 tR1 qP1 qG1 wP1 + (21 * (n_1 + nAns_1) + 2 * flatCliDispR1 R₁ + 100) + tReserve
  refine flatR2Phase2_exec_gen E.toR2Env 0 (by have := E.EC.hR2DispLen; omega) (by decide)
    E.uR2ResPC E.resAbortChkPC R₂.resumeP E.hR2Disp0 S.hR2ResSitesFit (flatModelDispR_ge_res R₂) E.hProgR2Res
    (tReserve := tRes2) _ (fun st' => K_halt false st'.1) (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
    (S.hInvW.2.2.1 _ _ _ _ _ _ hInvPaused) snap₂ [flip] c₀_res hLoadRes hFitsS2 hHRes (hCRes c₀_res hLoadRes)
    st₀ Q_G2_tot cap0 cap1 c_u hGU hParU rfl
    ((hFrU _ (flatCap_ne_ctrl 0 20 (by decide)) (flatCap_ne_sys 0 16 (by decide)) (flatCap_ne_sys 0 17 (by decide))).trans hC0In)
    ((hFrU _ (flatCap_ne_ctrl 1 20 (by decide)) (flatCap_ne_sys 1 16 (by decide)) (flatCap_ne_sys 1 17 (by decide))).trans hC1In)
    ((hFrU _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide)) (flatCtrl_ne_sys 6 (by decide) 16 (by decide)) (flatCtrl_ne_sys 6 (by decide) 17 (by decide))).trans hBk2In)
    (by simp [c_u, RAMData.set])
    ((hFrU _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide)) (flatCtrl_ne_sys 21 (by decide) 16 (by decide)) (flatCtrl_ne_sys 21 (by decide) 17 (by decide))).trans hSCIn)
    S.hFitQGSess
    (fun i => ((hFrU _ (embFlatR2_ne_flatCtrl hr₂ i 20 (by decide)) (embFlatR2_ne_sys hr₂ i 16 (by decide)) (embFlatR2_ne_sys hr₂ i 17 (by decide))).trans (hR2In i)).trans (congrFun hRegsC0Res.symm i))
    hMem2U (by unfold flatCliResumeOverhead at hTimeIn; dsimp only [c_u, tRes2]; rw [htLF]; clear * - hTimeIn; omega) ?_
  intro respBits c₂' tU2 qP2' _ wP2' st' sessRem' cap0' cap1' c_ex hResOut hFitsC2' htU2 hqP2' hwP2'
    hSCLe hGEx hParEx hpcEx hC0Ex hC1Ex hBk2Ex hSCEx hALEx hAPGeEx hAPEndEx hUnpEx hR2Ex hMem2Ex
    hFrEx hMemOutEx hTimeEx
  have hFitSC' : Fits w sessRem' := by have hFQ := S.hFitQGSess; unfold Fits at hFQ ⊢; omega
  cases respBits with
  | nil =>
      simp only [simulateQ_pure, foldSub_pure]
      exact E.execCatchCAbort E.hpResAb hGEx hParEx hpcEx hC0Ex hC1Ex hALEx (by clear * - hTimeEx; omega)
  | cons b0 tl =>
      rcases hResOut.2.2.2 with hNil | ⟨hRespLen, hPairEnc, hIPost⟩
      · cases hNil
      · have hShort1 : ShortAnsAt G₁ ansG1 g1q (ws₂.game.decR g1q (b0 :: tl)) :=
          shortAnsAt_of_pair_encode_append hRespLen hPairEnc
        have hRespLe1 : tl.length + 1 ≤ nAns_1 := le_trans hRespLen (S.hAnsG1Le g1q hG1Len)
        obtain ⟨hF1, hF2, hT1', hOutIco1, hHR1Next, hCR1Next⟩ := hPausedStep (ws₂.game.decR g1q (b0 :: tl)) hShort1
        have hT1_cfg : (relocQNextCfg w c_R1 ptr1 len1 outR1 outLen1
            (BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q (b0 :: tl)⟩ :
              Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q'))).time ≤ T_r1 := hT1'
        simp only [hF1, hF2, and_self, hT1_cfg, ↓reduceIte]
        let c1 := RAMCfg.mk E.r1GameRetPC c_ex.data (c_ex.time + 1) c_ex.queries c_ex.touched
        have eSkip : ramExec (spec := spec_out) w p maxTime c_ex = ramExec w p maxTime c1 := by
          simpa [c1, hpcEx, E.hR1GREq] using exec_branch_eq_false (spec := spec_out) (maxTime := maxTime) c_ex
            (by rw [hpcEx]; exact E.hpResAb) (by rw [hALEx, hGEx.hZero]; simp) (by clear * - hTimeEx; omega)
        have hFrExFA : ∀ (j : Fin (flatRShift + r_A)),
            (j.val < 256 ∨ (512 ≤ j.val ∧ j.val ≠ 512 ∧ j.val ≠ 513 ∧ j.val ≠ 529 ∧ j.val ≠ 530 ∧ j.val ≠ 531 ∧ j.val ≠ 532 ∧ j.val ≠ 533)) →
            c_ex.data.regs (fA j) = c_in.data.regs (fA j) := fun j hj => by
          have hW := flatFA_ne_r2Work (hr₂ := hr₂) j hj
          rw [hFrEx j hW.1 (fun _ => hW.2.1) hW.2.2.1 hW.2.2.2.1 hW.2.2.2.2.1 hW.2.2.2.2.2.1 hW.2.2.2.2.2.2.2,
            hFrU (fA j) hW.2.2.2.2.2.2.1 (sysReg_ne_fA 16 (by decide) j).symm (sysReg_ne_fA 17 (by decide) j).symm]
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
          flatR1GameRet_bankStep (spec := spec_out) (maxTime := maxTime) G_geom E.EC.hR1DispLen E.EC.hProgGameRet
            ph1Idx hR1DispAt c1 hPairFull (by rw [hPairFull]; simp) { hGEx with } rfl
            ((hFrExFA _ (Or.inr (by dsimp only; decide))).trans hPh1In)
            ((hFrExFA _ (Or.inr (by dsimp only; decide))).trans hSO1In)
            ((hFrExFA _ (Or.inr (by dsimp only; decide))).trans hSR1In)
            (by exact ((hFrExFA _ (Or.inr (by dsimp only; decide))).trans hSL1In).trans hLen1Eq)
            hALEx hSlot2_c1 (by change unpackWords w c_ex.data.mem _ _ = _; exact hUnpEx)
            hMem1Ex hOutIco1 hQLen1Slot (by change 2 * bankSz w ≤ c_ex.data.regs regAPtr; omega)
            (by change c_ex.data.regs regAPtr + wordsFor w (b0 :: tl).length ≤ 4 * bankSz w; omega)
            (by have hL : (true :: BitCodec.encode g1q).length + (b0 :: tl).length =
                  (BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q (b0 :: tl)⟩ :
                    Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')).length := by
                  rw [hPairFull, List.length_append]
                rw [hL]; exact hF1)
            (by dsimp only [c1, tRes2] at hTimeEx ⊢; simp only [List.length_cons]; clear * - hTimeEx hG1Len hRespLe1; omega)
        obtain ⟨c_r1, eDisp, hpcR1, hmemR1, _, htcR1, htR1, hOLR1, hFrR1⟩ :=
          relocCallDisp2A_exec (spec := spec_out) (maxTime := maxTime)
            (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w) uR1PC E.r1QRouterPC exitPC faultPC p₁
            hProgR1 hk1 hSite1 hSitesFit1 c_gr hpcGR hRTGR
            (by dsimp only [c1, tRes2] at htGR hTimeEx ⊢; simp only [List.length_cons] at htGR; clear * - hTimeEx htGR hDispLe1 hG1Len hRespLe1; omega)
        rw [eSkip, eGR, eDisp]
        let bits1 := BitCodec.encode (⟨.inr g1q, ws₂.game.decR g1q (b0 :: tl)⟩ :
          Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
        let c_R1' := relocQNextCfg w c_R1 ptr1 len1 outR1 outLen1 bits1
        have hFitsR1' : RAMDataFits w c_R1'.data :=
          ⟨fun i => by by_cases hi : i = outLen1; · subst hi; unfold Fits at hF1; simpa [c_R1', relocQNextCfg, bits1] using hF1
                       · simpa [c_R1', relocQNextCfg, Function.update_of_ne hi] using hFitsR1.1 i,
           fun a => writeWords_packBits_lt hFitsR1.2 _ _ a⟩
        have hGR1 : GlobalStateInv w c_r1 := fsp_mkGInv_frame (W := [regTmp1, embFlatR1 hr₁ outLen1]) hGGR
          (fun rg h => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h; exact hFrR1 rg h.1 h.2)
          (by simp [sysReg_ne, (embFlatR1_ne_sys hr₁ _ _ _).symm])
          (by simp [sysReg_ne, (embFlatR1_ne_sys hr₁ _ _ _).symm])
          (by simp [sysReg_ne, (embFlatR1_ne_sys hr₁ _ _ _).symm])
          (fun cls => by simp [flatCap_ne_sys, flatCap_ne_r1])
          (fun a => by rw [hmemR1]; exact hGGR.hMemFits a) (fun a ha => by rw [htcR1] at ha; exact hGGR.hTouched a ha)
        have hParR1 : parentInv st' c_r1 := E.hParentPres hParEx
          (fun rg hAbv => by obtain ⟨hFA, hSys⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact (hFrR1 rg hSys.2.2.2.2.2.2.2.1 (hFA _)).trans (hFrGR rg (isSavedAbove0_notMem_gameRet hAbv)))
          (fun a hAbv => by rw [hmemR1, hMemOut1_gr a (Or.inr (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega))])
        have hFrR1Ctrl : ∀ ci (hci : ci < 32), c_r1.data.regs (flatCtrl ci hci) = c_ex.data.regs (flatCtrl ci hci) := fun ci hci =>
          (hFrR1 _ (flatCtrl_ne_sys ci hci 16 (by decide)) (embFlatR1_ne_flatCtrl hr₁ outLen1 ci hci).symm).trans
            (hFrGR _ (flatFA_notMem_gameRet _))
        refine flatCliR1Phase2_exec E ph1Idx uR1PC exitPC p₁ hR1DispAt hSitesFit1 hDispLe1 hProgR1 g1KindOK
          (tR1_0 := tR1_0) (qP1_0 := qP1_0) (qG1_0 := qG1_0) (wP1_0 := wP1_0) (tReserve := tReserve)
          hPostB hqP1Le rem₁_0 hKB onHalt fuelR1 qP_u (qG_u + 1) wP_u qFuel₂ (tR2 - tU2) (qP2 - qP2') (wP2 - wP2') rem₁ c_R1'
          ⟨c₂'.data, c₂'.touched⟩ st' sessRem' cap0' cap1' c_r1
          hFitsR1' hHR1Next hCR1Next hDecInit hIPost hFitsC2' S.hFitFuel2 hFitSC' hGR1 hParR1 hpcR1
          ((hFrR1 _ (flatCap_ne_sys 0 16 (by decide)) (flatCap_ne_r1 0 outLen1)).trans ((hFrGR _ (flatCap_notMem_gameRet 0)).trans hC0Ex))
          ((hFrR1 _ (flatCap_ne_sys 1 16 (by decide)) (flatCap_ne_r1 1 outLen1)).trans ((hFrGR _ (flatCap_notMem_gameRet 1)).trans hC1Ex))
          ((hFrR1Ctrl 5 (by decide)).trans ((hFrExFA _ (Or.inr (by dsimp only; decide))).trans hBk1In))
          ((hFrR1Ctrl 6 (by decide)).trans hBk2Ex)
          ((hFrR1Ctrl 16 (by decide)).trans ((hFrExFA _ (Or.inr (by dsimp only; decide))).trans hPh1In))
          ((hFrR1Ctrl 9 (by decide)).trans ((hFrExFA _ (Or.inr (by dsimp only; decide))).trans hF2In))
          ((hFrR1Ctrl 21 (by decide)).trans hSCEx)
          (fun i => by
            by_cases hi : i = outLen1
            · subst hi; simpa [c_R1', relocQNextCfg, bits1] using hOLR1.trans hOLGR
            · rw [hFrR1 _ (embFlatR1_ne_sys hr₁ i 16 (by decide)) (fun hEq => hi (embFlatR1_injective hr₁ hEq)),
                hFrGR (embFlatR1 hr₁ i) (flatFA_notMem_gameRet _)]
              simpa [c1, c_R1', relocQNextCfg, embFlatR1, Function.update_of_ne hi] using
                (hFrExFA _ (Or.inl (by dsimp only; have := i.isLt; omega))).trans (hR1In i))
          (fun u hu => by rw [hmemR1]; exact hMem1_gr u hu)
          (fun i => (hFrR1 _ (embFlatR2_ne_sys hr₂ i 16 (by decide)) (embFlatR1_ne_embFlatR2 hr₁ hr₂ outLen1 i).symm).trans
            ((hFrGR (embFlatR2 hr₂ i) (flatFA_notMem_gameRet _)).trans (hR2Ex i)))
          (fun u hu => by rw [hmemR1, hMemOut1_gr (2 * bankSz w + u) (Or.inr (by omega))]; exact hMem2Ex u hu)
          (by dsimp only [c_R1', relocQNextCfg, c1, tRes2] at htGR hTimeEx ⊢; simp only [List.length_cons] at htGR
              rw [show qP1_0 - qP_u = qP1 by omega, show qG1_0 - (qG_u + 1) = qG1 by omega, show wP1_0 - wP_u = wP1 by omega]
              clear * - hTimeSplit hTimeEx htGR htR1 hDispLe1 hG1Len hRespLe1; omega) ?_
        intro outBits c₀' tU qP qG wP qF2' tR2' qP2' wP2' rem₁' snap₂' st'' sessRem'' cap0'' cap1'' c_out
          hPostOut hFitsC0' hFitsS2' htU hqP hqG hqGM hwP hDec' hIP' hFitF2' hSCLe' hGOut hParOut
          hpcOut hC0Out hC1Out hBk1Out hBk2Out hF2Out hSCOut hALOut hAPGeOut hAPEndOut hUnpOut
          hR1Out hMem1Out hR2Out hMem2Out hAdvOut hCtrlOut hMem0Out hSlot0Out hTimeOut
        exact hExitR1 outBits c₀' tU qP qG wP qF2' tR2' qP2' wP2' rem₁' snap₂' st'' sessRem'' cap0'' cap1'' c_out
          hPostOut hFitsC0' hFitsS2' htU hqP hqG hqGM hwP hDec' hIP' hFitF2' (hSCLe'.trans hSCLe)
          hGOut hParOut hpcOut hC0Out hC1Out hBk1Out hBk2Out hF2Out hSCOut hALOut hAPGeOut hAPEndOut
          hUnpOut hR1Out hMem1Out hR2Out hMem2Out
          (fun j => (hAdvOut j).trans ((hFrR1 _ (fAAdv_ne_sysReg j 16 (by decide)) (embFlatR1_ne_fAAdv hr₁ outLen1 j).symm).trans
            ((hFrGR _ (flatFA_notMem_gameRet _)).trans (hFrExFA _ (Or.inr (by dsimp [flatRShift]; omega))))))
          (fun ci hci hM => (hCtrlOut ci hci hM).trans ((hFrR1Ctrl ci hci).trans
            (hFrExFA _ (Or.inr (by simp at hM; rcases hM with rfl | rfl | rfl | rfl <;> (dsimp only; decide))))))
          (fun u hu => (hMem0Out u hu).trans (by
            rw [hmemR1, hMemOut1_gr u (Or.inl hu)]; change c_ex.data.mem u = _
            rw [hMemOutEx u (Or.inl (by omega))]; change c_lf.data.mem u = _
            rw [hmemLF, writeWords_out _ (2 * bankSz w) _ u (Or.inl (by omega))]))
          (fun j hj => (hSlot0Out j hj).trans (by
            have hS0G := flatSlot_ge_three_bank w slotWords 0
            have hS01 : flatSlot w slotWords 0 + slotWords = flatSlot w slotWords 1 := by unfold flatSlot; omega
            rw [hmemR1, hMemOut1_gr _ (Or.inr (by omega))]; change c_ex.data.mem _ = _
            rw [hMemOutEx _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]; change c_lf.data.mem _ = _
            rw [hmemLF, writeWords_out _ (2 * bankSz w) _ _ (Or.inr (by simp [hPackFlipLen]; omega))]))
          hTimeOut

set_option maxHeartbeats 600000 in
/-- Slices `flatCliSubCode` (`List.flatten`) into `FlatCliStage2Env` + entry/init slices. -/
private theorem flatCliSubCode_progs {basePC midPrimPC : ℕ}
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (S : FlatCliSpec G_geom p_A dOut T_A Q_A Sp_A n_A nAns_A ans_A kindOf0 counts0 R₁ hr₁ ws₁ qFuelA
      T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1 counts1 qG_init g1KindInit
      qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ ws₂ dfltCtx flip qFuel₁ qFuel₂ T_R2_tot Q_P2_tot
      Q_G2_tot W_P2_tot nChMax n_sess nAns_sess ansSess qPredSess InvR1 InvPre InvPaused InvDone
      InvPost InvFin)
    (hMidEq : midPrimPC - (if HE.isCoin then 325 else 81) = dPC + queryDispatchLen mode)
    (hMode : ModeSpec mode spec_out w clsP)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (flatCliSubRetTargets p_A R₁ R₂ basePC ++ extraRets) faultPC p)
    (hCallerFit : Fits w (1 + extraRets.length))
    (hProg : ProgAt p basePC
      (flatCliSubCode HE.isCoin w slotWords Q_G2_tot flip p_A R₁ hr₁ R₂ hr₂ basePC qUpPC hDonePC midPrimPC faultPC))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
    (parentReserve : σ_ext → ℕ)
    (parentInv : σ_ext → RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop)
    (hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain (flatRShift + r_A))},
      parentInv st c₁ →
      (∀ rg, IsSavedAbove 0 0 rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords 0 addr → c₂.data.mem addr = c₁.data.mem addr) →
      parentInv st c₂)
    (stepGame : (sq : (SessGA ℓ).Domain) → σ_ext →
      (({ a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hStepGame : ∀ (sq : (SessGA ℓ).Domain) (st : σ_ext) (cap0 cap1 bRem qUsed : ℕ)
      (c_up : RAMCfg (linkRegs rChain (flatRShift + r_A)))
      (K_after : { a : (SessGA ℓ).Range sq // ShortAnsAt (SessGA ℓ) ansSess sq a } → σ_ext →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      qPredSess sq → (BitCodec.encode sq).length ≤ n_sess →
      GlobalStateInv w c_up → parentInv st c_up →
      c_up.data.regs (capReg 0) = cap0 → c_up.data.regs (capReg 1) = cap1 →
      c_up.pc = qUpPC → c_up.data.regs regOutPtr = upGQSlot w slotWords 0 →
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
        4 * bankSz w ≤ cRet.data.regs regAPtr →
        (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
          (slotBase w slotWords 4 ≤ cRet.data.regs regAPtr ∧
            cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
        (∀ rg, IsSavedBelow 0 rg → cRet.data.regs rg = c_up.data.regs rg) →
        (∀ addr, IsSavedMemBelow w slotWords 0 addr → cRet.data.mem addr = c_up.data.mem addr) →
        cRet.time + bRem + parentReserve st' ≤ maxTime → cRet.queries = c_up.queries + qParent →
        CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0' cap1'
          (execOut cRet) (K_after ans st')) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (execOut c_up) (stepGame sq st K_after))
    (hExitH : ∀ (b : Bool) (st : σ_ext) (cap0 cap1 qUsed : ℕ)
      (c_done : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      GlobalStateInv w c_done → parentInv st c_done →
      c_done.data.regs (capReg 0) = cap0 → c_done.data.regs (capReg 1) = cap1 →
      c_done.pc = hDonePC →
      Fits w (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)) →
      (∀ x ∈ Finset.Ico (c_done.data.regs regAPtr)
        (c_done.data.regs regAPtr + wordsFor w (c_done.data.regs regALen)), x < 4 * bankSz w) →
      decodeOrDefault false
        (unpackWords w c_done.data.mem (c_done.data.regs regAPtr) (c_done.data.regs regALen)) = b →
      c_done.time + parentReserve st ≤ maxTime → qUsed ≤ Q_P1_tot + Q_P2_tot →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (execOut c_done) (K_halt b st)) :
    Nonempty (Σ' (E : FlatCliStage2Env (Q_P_sub := Q_P1_tot + Q_P2_tot) (extraRets := extraRets)
        (p := p) (abortPC := abortPC) (dPC := dPC) (faultPC := faultPC) (qUpPC := qUpPC)
        (hDonePC := hDonePC) (maxTime := maxTime) HE S Rel_final parentReserve parentInv stepGame K_halt)
        (uR1InitPC loadAdvPC : ℕ),
      ProgAt p basePC
        [.const fcSessCap Q_G2_tot, .branch (.eq fcPaused regZero) E.doneEntryPC,
         .branch (.eq fcPaused regOne) E.pausedEntryPC, .jump E.abortSubPC] ∧
      E.r1DispPCs[0]'(by have := E.EC.hR1DispLen; omega) = relocCallDispPC2 uR1InitPC R₁.initP ∧
      ProgAt p uR1InitPC
        (relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w) uR1InitPC E.r1QRouterPC loadAdvPC faultPC R₁.initP) ∧
      ProgAt p loadAdvPC (flatLoadEmptyCode 0) ∧ loadAdvPC + 2 = E.advBasePC) := by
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
      loadAdvPC, uR1InitPC, r1GameRetPC, resAbortChkPC, uR2ResPC, pausedEntryPC, uR2FinPC, doneEntryPC]
    unfold flatCliSubQRetOff; omega
  have hRetTgtEq : flatCliSubRetTargets p_A R₁ R₂ basePC = [primCallPC + 1 + 34] := by
    unfold flatCliSubRetTargets; congr 1; dsimp only [primCallPC, r2PrimCallPC, r1PrimCallPC]; rw [hQRetEq]
  rw [hRetTgtEq] at H
  unfold flatCliSubCode at hProg; dsimp only at hProg; rw [hMidEq] at hProg
  obtain ⟨hPEntry, hR01⟩ := ProgAt.split_append hProg
  rw [show basePC + 4 = doneEntryPC from rfl] at hR01
  obtain ⟨hPLoadB, hR02⟩ := ProgAt.split_append hR01; rw [flatLoadBoolPairCode_length] at hR02
  obtain ⟨hPFinPh, hR03⟩ := ProgAt.split_append hR02
  have hProgDoneLoad : ProgAt p doneEntryPC (flatLoadBoolPairCode (2 * bankSz w) fcBit2 flip ++ [.const fcR2SavePh 2]) :=
    progAt_append_c2c hPLoadB (by simpa [flatLoadBoolPairCode_length] using hPFinPh)
  rw [show doneEntryPC + 7 + 1 = uR2FinPC by omega] at hR03
  obtain ⟨hProgR2Fin, hR04⟩ := ProgAt.split_append hR03; rw [relocCallUnit2A_length] at hR04
  obtain ⟨hProgFlip, hR05⟩ := ProgAt.split_append hR04; rw [flatLoadFlipCode_length] at hR05
  obtain ⟨hPResPh, hR06⟩ := ProgAt.split_append hR05
  have hpResPh : p[pausedEntryPC + 5]? = some (.const fcR2SavePh 0) := by simpa using hPResPh 0 (by simp)
  rw [show pausedEntryPC + 5 + 1 = uR2ResPC by omega] at hR06
  obtain ⟨hProgR2Res, hR07⟩ := ProgAt.split_append hR06; rw [relocCallUnit2A_length] at hR07
  obtain ⟨hPResAb0, hR08⟩ := ProgAt.split_append hR07
  have hpResAb : p[resAbortChkPC]? = some (.branch (.eq regALen regZero) abortSubPC) := by simpa using hPResAb0 0 (by simp)
  rw [show resAbortChkPC + 1 = r1GameRetPC from rfl] at hR08
  obtain ⟨hProgGameRet, hR09⟩ := ProgAt.split_append hR08; rw [flatR1GameRetCode_length, show r1GameRetPC + 59 = uR1InitPC from rfl] at hR09
  obtain ⟨hProgR1Init, hR10⟩ := ProgAt.split_append hR09; rw [relocCallUnit2A_length] at hR10
  obtain ⟨hProgLoadAdv, hR11⟩ := ProgAt.split_append hR10; rw [flatLoadEmptyCode_length, show loadAdvPC + 2 = advBasePC from rfl] at hR11
  obtain ⟨hProgAdv, hR12⟩ := ProgAt.split_append hR11; rw [compileAdvUnit_length_eq_advUnitLenF, show advBasePC + advUnitLenF p_A = advQBridgePC from rfl] at hR12
  obtain ⟨hProgAdvQB, hR13⟩ := ProgAt.split_append hR12; rw [flatAdvQBridgeCode_length, show advQBridgePC + 56 = uR1HandlePC from rfl] at hR13
  obtain ⟨hProgR1Handle, hR14⟩ := ProgAt.split_append hR13; rw [relocCallUnit2A_length] at hR14
  obtain ⟨hProgAdvQR, hR15⟩ := ProgAt.split_append hR14; rw [flatAdvQRetCode_length, show advQRetPC + 52 = advHaltPC from rfl] at hR15
  obtain ⟨hProgAdvHalt, hR16⟩ := ProgAt.split_append hR15; rw [flatAdvHaltCode_length, show advHaltPC + 12 = uR1FinPC from rfl] at hR16
  obtain ⟨hProgR1Fin, hR17⟩ := ProgAt.split_append hR16; rw [relocCallUnit2A_length] at hR17
  obtain ⟨hProgR1Ext, hR18⟩ := ProgAt.split_append hR17; rw [extractBoolBitCode_length] at hR18
  obtain ⟨hP18, hR19⟩ := ProgAt.split_append hR18
  obtain ⟨hP18a, hP18b⟩ := ProgAt.split_append
    (show ProgAt p (r1HaltPC + 5)
      ([.jump doneEntryPC, .const fcBit2 0, .jump doneEntryPC] ++
       [.const regAPtr (2 * bankSz w), .const regALen 0, .jump hDonePC]) from hP18)
  have hpR1HaltJmp : p[r1HaltPC + 5]? = some (.jump doneEntryPC) := by simpa using hP18a 0 (by simp)
  have hpR1FZSet : p[r1FuelZeroPC]? = some (.const fcBit2 0) := by
    rw [show r1FuelZeroPC = r1HaltPC + 5 + 1 by omega]; exact hP18a 1 (by simp)
  have hpR1FZJmp : p[r1FuelZeroPC + 1]? = some (.jump doneEntryPC) := by
    rw [show r1FuelZeroPC + 1 = r1HaltPC + 5 + 2 by omega]; exact hP18a 2 (by simp)
  have hProgAbort : ProgAt p abortSubPC [.const regAPtr (2 * bankSz w), .const regALen 0, .jump hDonePC] :=
    (show r1HaltPC + 5 + ([.jump doneEntryPC, .const fcBit2 0, .jump doneEntryPC] : RAMProgram _).length = abortSubPC by
      simp only [List.length_cons, List.length_nil]; omega) ▸ hP18b
  rw [show r1HaltPC + 5 + 6 = r1QRouterPC by omega] at hR19
  obtain ⟨hProgR1Router, hR20⟩ := ProgAt.split_append hR19; rw [flatR1GameQCode_length, show r1QRouterPC + 87 = uR2PostPC from rfl] at hR20
  obtain ⟨hProgR2Post, hR21⟩ := ProgAt.split_append hR20; rw [relocCallUnit2A_length] at hR21
  obtain ⟨hP21, hR22⟩ := ProgAt.split_append hR21
  obtain ⟨hP21a, hProgSessRouter0⟩ := ProgAt.split_append
    (show ProgAt p postAbortChkPC
      ([.branch (.eq regALen regZero) abortSubPC, .jump r1GameRetPC] ++
       [.load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne, .branch (.eq regTmp1 regZero) sessBridgePC,
        .branch (.eq fcSessCap regZero) abortSubPC, .bin .sub fcSessCap fcSessCap regOne]) from hP21)
  have hpPostAb : p[postAbortChkPC]? = some (.branch (.eq regALen regZero) abortSubPC) := by simpa using hP21a 0 (by simp)
  have hpPostJmp : p[postAbortChkPC + 1]? = some (.jump r1GameRetPC) := by simpa using hP21a 1 (by simp)
  rw [show postAbortChkPC + 7 = sessBridgePC by omega] at hR22
  obtain ⟨hProgSessBridge, hR23⟩ := ProgAt.split_append hR22; rw [flatR2SessBridgeCode_length, show sessBridgePC + 60 = qRetPC from rfl] at hR23
  obtain ⟨hPQRetBody, hR24⟩ := ProgAt.split_append hR23; rw [flatR2SessRetCode_length] at hR24
  obtain ⟨hP24, hR25⟩ := ProgAt.split_append hR24
  obtain ⟨hP24a, hP24bc⟩ := ProgAt.split_append
    (show ProgAt p (qRetPC + 51)
      ([.copy regRetIdx fcR2SaveRet, .jump r2DispIdxPC] ++
       ([.const fcHybOwner 0, .jump primCallPC] ++ [.const fcHybOwner 1, .const (regHubCaller hrChain) 0])) from hP24)
  obtain ⟨hProgR1Prim0, hPPrimHdr0⟩ := ProgAt.split_append hP24bc
  have hProgQRet : ProgAt p qRetPC (flatR2SessRetCode w slotWords qRetPC ++ [.copy regRetIdx fcR2SaveRet, .jump r2DispIdxPC]) :=
    progAt_append_c2c hPQRetBody (by rw [flatR2SessRetCode_length]; exact hP24a)
  have hProgR1Prim : ProgAt p r1PrimCallPC [.const fcHybOwner 0, .jump primCallPC] := hProgR1Prim0
  have hPPrimHdr : ProgAt p r2PrimCallPC [.const fcHybOwner 1, .const (regHubCaller hrChain) 0] := hPPrimHdr0
  rw [show qRetPC + 51 + 6 = primCallPC + 1 from rfl] at hR25
  obtain ⟨hPHyb, hR26⟩ := ProgAt.split_append hR25; rw [flatHybCallCode_length, show primCallPC + 1 + 68 = hybRetPC by omega] at hR26
  obtain ⟨hPHybBr, hR27⟩ := ProgAt.split_append hR26; rw [show hybRetPC + 1 = r2DispIdxPC from rfl] at hR27
  obtain ⟨hPIdxR2, hR28⟩ := ProgAt.split_append hR27
  obtain ⟨hPIdxR1, _⟩ := ProgAt.split_append hR28
  have hProgPrim : ProgAt p r2PrimCallPC
      ([.const fcHybOwner 1, .const (regHubCaller hrChain) 0] ++
        flatHybCallCode HE.isCoin w (dPC + queryDispatchLen mode) (primCallPC + 1) hybRetPC ++
        [.branch (.eq fcHybOwner regZero) r1DispIdxPC] ++
        idxTableCode fcR2SavePh regTmp1 0 r2DispPCs faultPC ++
        idxTableCode fcR1SavePh regTmp1 0 r1DispPCs faultPC) :=
    progAt_append_c2c
      (progAt_append_c2c
        (progAt_append_c2c
          (progAt_append_c2c hPPrimHdr (by simpa [show r2PrimCallPC + 2 = primCallPC + 1 by omega] using hPHyb))
          (by simpa [List.length_append, flatHybCallCode_length, show r2PrimCallPC + (2 + 68) = hybRetPC by omega] using hPHybBr))
        (by simpa [List.length_append, flatHybCallCode_length, show r2PrimCallPC + (2 + 68 + 1) = r2DispIdxPC by omega] using hPIdxR2))
      (by simpa [List.length_append, flatHybCallCode_length, idxTableCode_length, r2DispPCs,
        show r2PrimCallPC + (2 + 68 + 1 + 7) = r2DispIdxPC + 7 by omega] using hPIdxR1)
  let EC : FlatCliR1CoreEnv G₁ spec_out Pt ℓ r_A K₁ w slotWords maxTime 0 n_1 nAns_1 Q_P1_tot
      9 (by decide) ansG1 ansOut mode clsP p abortPC dPC faultPC [] extraRets HE R₁ hr₁ R₂ hr₂
      r1QRouterPC r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC
      r1FuelZeroPC r2DispPCs r1DispPCs :=
    { G_geom := G_geom, hMode := hMode, hLawMPrim := S.hLawMPrim, hLawG1 := S.hLawG1,
      hShortNEMPrim := S.hShortNEMPrim, hShortNEG1 := S.hShortNEG1,
      hMPrimFit := fun pq h => S.hMPrimFit pq (Or.inr h), hAnsG1Le := S.hAnsG1Le,
      hSlotG1 := S.hSlotG1, hBankG1 := S.hBankG1, hFitG1 := S.hFitG1,
      hFuelNe := by decide, hPreLen := rfl, hCallerFit := Nat.two_pow_pos w, H := H,
      hPrimEq := rfl, hHybEq := rfl, hR2DispEq := rfl, hR1DispEq := rfl,
      hR2DispLen := rfl, hR1DispLen := rfl,
      hProgRouter := hProgR1Router, hProgGameRet := hProgGameRet,
      hProgR1Prim := hProgR1Prim, hProgPrim := hProgPrim }
  exact ⟨⟨⟨doneEntryPC, uR2FinPC, pausedEntryPC, uR2ResPC, resAbortChkPC, r1GameRetPC,
    advBasePC, advQBridgePC, uR1HandlePC, advQRetPC, advHaltPC, advFuelZeroPC, uR1FinPC,
    r1HaltPC, r1FuelZeroPC, abortSubPC, r1QRouterPC, uR2PostPC, postAbortChkPC, sessRouterPC,
    sessBridgePC, qRetPC, r1PrimCallPC, r2PrimCallPC, primCallPC, hybRetPC, r2DispIdxPC,
    r1DispIdxPC, r2DispPCs, r1DispPCs, EC, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hCallerFit,
    rfl, rfl, rfl, rfl, rfl, hProgDoneLoad, hProgR2Fin, hProgFlip, hpResPh, hProgR2Res, hpResAb,
    hProgAdv, hProgAdvQB, hProgR1Handle, hProgAdvQR, hProgAdvHalt, hProgR1Fin, hProgR1Ext,
    hpR1HaltJmp, hpR1FZSet, hpR1FZJmp, hProgAbort, hProgR2Post, hpPostAb, hpPostJmp,
    hProgSessRouter0, hProgSessBridge, hProgQRet, hParentPres,
    by rw [hQRetEq]; exact hStepGame, hExitH⟩,
    uR1InitPC, loadAdvPC, hPEntry, rfl, hProgR1Init, hProgLoadAdv, rfl⟩⟩

end CliStage2Methods

end CliStage2Priv

/-! ## §3. Public Stage-2 Execution & `AdvSubWhere` / `SubMatchesSkel` Exports -/

public section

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

set_option maxHeartbeats 1200000 in
/-- Complete Stage-2 `AdvSubWhere.exec` for the Bank-`0..3` CLI 2-stage coroutine (`depth = 0`). -/
theorem flatCliSub_exec {ιP ιOut : Type} {Prim : OracleSpec ιP} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansOut : spec_out.Domain → ℕ} {mode : CapMode}
    {clsP : Fin 4 → spec_out.Domain → Bool} {callerBase : ℕ}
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
    (AE : AmbEnv Prim bPrim (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ) spec_out ansOut mode clsP)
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
    ∀ {σ_ext β : Type} {maxTime abortPC dPC faultPC basePC qUpPC hDonePC : ℕ}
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
        c_up.pc = qUpPC → c_up.data.regs regOutPtr = upGQSlot w slotWords 0 →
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
          cRet.time + bRem + parentReserve st' ≤ maxTime → cRet.queries = c_up.queries + qParent →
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
      c_in.data.regs (capReg 0) = cap0 → c_in.data.regs (capReg 1) = cap1 → c_in.pc = basePC + 0 →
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
              InvR1 InvPaused InvDone o)) st₀) := by
  intro σ_ext β maxTime abortPC dPC faultPC basePC qUpPC hDonePC extraRets p
    hMode H hCallerFit hProg Rel_final parentReserve parentInv hParentPres0
    stepGame K_halt hStepGame0 hExitH0 _ st₀ cap0 cap1 c_in hGIn hInit hParIn hC0In hC1In hpcIn _ hTimeIn
  have hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain (flatRShift + r_A))},
      parentInv st c₁ →
      (∀ rg, IsSavedAbove 0 0 rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords 0 addr → c₂.data.mem addr = c₁.data.mem addr) →
      parentInv st c₂ := by rw [← hPrimCls0]; exact hParentPres0
  unfold flatCliStage2Comp
  rw [foldSub_capInrChal_eq, foldSub_liftMPrimToHybS0_eq AE.simAmb HE.simMPrim hSimAmb]
  obtain ⟨⟨E, uR1InitPC, loadAdvPC, hPEntry, hR1Disp0, hProgR1Init, hProgLoadAdv, hLoadAdvEq⟩⟩ :=
    flatCliSubCode_progs HE S (hMidEq (dPC + queryDispatchLen mode)) hMode H hCallerFit hProg
      Rel_final parentReserve parentInv hParentPres stepGame K_halt hStepGame0 hExitH0
  have hMinCostGe : 20 ≤ flatCliMinCost (Pt := Pt) (ℓ := ℓ) w callerBase T_A Q_A Sp_A n_A nAns_A ans_A p_A
      kindOf0 counts0 R₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 nAns_1 ansG1 kindOf1
      counts1 qG_init g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ Q_P2_tot Q_G2_tot n_sess
      nAns_sess InvR1 InvPaused InvDone o := by
    unfold flatCliMinCost; cases o.2 <;> dsimp only <;> ((try split_ifs) <;> omega)
  let s1 := RAMCfg.mk (basePC + 1) (c_in.data.set fcSessCap Q_G2_tot) (c_in.time + 1) c_in.queries c_in.touched
  have eSetCap : ramExec (spec := spec_out) w p maxTime c_in = ramExec w p maxTime s1 := by
    simpa [s1, hpcIn] using exec_const (spec := spec_out) (maxTime := maxTime) c_in
      (by rw [hpcIn, Nat.add_zero]; exact hPEntry 0 (by simp)) S.hFitQGSess (by clear * - hTimeIn hMinCostGe; omega)
  have hFrS1 : ∀ rg, rg ≠ fcSessCap → s1.data.regs rg = c_in.data.regs rg :=
    fun _ h => Function.update_of_ne h _ _
  have hGs1 : GlobalStateInv w s1 := mkGInv_ctrl1 21 (by decide) hGIn hFrS1 hGIn.hMemFits hGIn.hTouched
  have hParS1 : parentInv st₀ s1 := hParentPres hParIn (fun rg hAbv => hFrS1 rg (isSavedAbove_ne_fA hAbv _)) (fun _ _ => rfl)
  have hPrim1Mono : flatCliPrimStepCost1 0 R₁ ≤ flatCliPrimStepCost1 callerBase R₁ := by unfold flatCliPrimStepCost1; omega
  have hPrim2Mono : flatCliPrimStepCost2 0 R₂ ≤ flatCliPrimStepCost2 callerBase R₂ := by unfold flatCliPrimStepCost2; omega
  obtain ⟨⟨hBaseInit, _⟩, _, _⟩ := hInit
  rcases o with ⟨ctx, mid⟩
  obtain ⟨hBk1Init, hBk2Init, hF2Init, hMidInit⟩ := hBaseInit
  have hBk1S1 : s1.data.regs fcBank1 = bankSz w := (hFrS1 _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hBk1Init
  have hBk2S1 : s1.data.regs fcBank2 = 2 * bankSz w := (hFrS1 _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hBk2Init
  have hF2S1 : s1.data.regs fcFuel2P = qFuel₂ := (hFrS1 _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hF2Init
  have hC0S1 : s1.data.regs (capReg 0) = cap0 := (hFrS1 _ (flatCap_ne_ctrl 0 21 (by decide))).trans hC0In
  have hC1S1 : s1.data.regs (capReg 1) = cap1 := (hFrS1 _ (flatCap_ne_ctrl 1 21 (by decide))).trans hC1In
  have hPausedBaseS1 : ∀ {p₁ : RAMProgram R₁.r} {T_r1 phVal k1 : ℕ} {g1q : G₁.Domain}
      {snap₂ : RAMSnapshot R₂.r} {c_R1 : RAMCfg R₁.r} {ptr1 len1 outR1 outLen1 : Fin R₁.r},
      flatCliPausedR1Base w slotWords n_1 p₁ T_r1 hr₁ hr₂ phVal g1q snap₂ c_R1
        ptr1 len1 outR1 outLen1 k1 c_in.data.mem (fun k => c_in.data.regs (fA k)) →
      flatCliPausedR1Base w slotWords n_1 p₁ T_r1 hr₁ hr₂ phVal g1q snap₂ c_R1
        ptr1 len1 outR1 outLen1 k1 s1.data.mem (fun k => s1.data.regs (fA k)) := by
    intro _ _ _ _ _ _ _ _ _ _ _ ⟨hP, hPh, hR2, hM2, hR1, hM1, hOL, hSO, hSR, hSL, hUnp, hF2, hF1,
      hSt, hpQ, hLE, hLL, hPT, hQL, hFQ, hIQ⟩
    exact ⟨(hFrS1 _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hP,
      (hFrS1 _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hPh,
      fun i => (hFrS1 _ (embFlatR2_ne_flatCtrl hr₂ i 21 (by decide))).trans (hR2 i), hM2,
      fun i => (hFrS1 _ (embFlatR1_ne_flatCtrl hr₁ i 21 (by decide))).trans (hR1 i), hM1, hOL,
      (hFrS1 _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hSO,
      (hFrS1 _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hSR,
      (hFrS1 _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hSL,
      hUnp, hF2, hF1, hSt, hpQ, hLE, hLL, hPT, hQL, hFQ, hIQ⟩
  have hGoPaused : c_in.data.regs fcPaused = 1 →
      ramExec (spec := spec_out) w p maxTime c_in =
        ramExec (spec := spec_out) w p maxTime
          (RAMCfg.mk E.pausedEntryPC s1.data (s1.time + 2) s1.queries s1.touched) := fun hFP1 => by
    have hFPS1 : s1.data.regs fcPaused = 1 := (hFrS1 _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hFP1
    let s2 := RAMCfg.mk (basePC + 2) s1.data (s1.time + 1) s1.queries s1.touched
    have e1 : ramExec (spec := spec_out) w p maxTime s1 = ramExec w p maxTime s2 :=
      exec_branch_eq_false s1 (hPEntry 1 (by simp)) (by rw [hFPS1, hGs1.hZero]; decide) (by dsimp [s1]; clear * - hTimeIn hMinCostGe; omega)
    have e2 : ramExec (spec := spec_out) w p maxTime s2 =
        ramExec w p maxTime (RAMCfg.mk E.pausedEntryPC s1.data (s1.time + 2) s1.queries s1.touched) :=
      exec_branch_eq_true s2 (hPEntry 2 (by simp))
        (by change s1.data.regs fcPaused = s1.data.regs regOne; rw [hFPS1, hGs1.hOne]) (by dsimp [s2, s1]; clear * - hTimeIn hMinCostGe; omega)
    exact eSetCap.trans (e1.trans e2)
  cases mid with
  | aborted =>
      have hFPS1 : s1.data.regs fcPaused = 2 := (hFrS1 _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hMidInit
      let s2 := RAMCfg.mk (basePC + 2) s1.data (s1.time + 1) s1.queries s1.touched
      let s3 := RAMCfg.mk (basePC + 3) s2.data (s2.time + 1) s2.queries s2.touched
      let s4 := RAMCfg.mk E.abortSubPC s3.data (s3.time + 1) s3.queries s3.touched
      have e1 : ramExec (spec := spec_out) w p maxTime s1 = ramExec w p maxTime s2 :=
        exec_branch_eq_false s1 (hPEntry 1 (by simp)) (by rw [hFPS1, hGs1.hZero]; decide) (by dsimp [s1]; clear * - hTimeIn hMinCostGe; omega)
      have e2 : ramExec (spec := spec_out) w p maxTime s2 = ramExec w p maxTime s3 :=
        exec_branch_eq_false s2 (hPEntry 2 (by simp))
          (by change s1.data.regs fcPaused ≠ s1.data.regs regOne; rw [hFPS1, hGs1.hOne]; decide) (by dsimp [s2, s1]; clear * - hTimeIn hMinCostGe; omega)
      have e3 : ramExec (spec := spec_out) w p maxTime s3 = ramExec w p maxTime s4 :=
        exec_jump s3 (hPEntry 3 (by simp)) (by dsimp [s3, s2, s1]; clear * - hTimeIn hMinCostGe; omega)
      rw [eSetCap, e1, e2, e3]; simp only [flatCliStage2Raw, simulateQ_pure, foldSub_pure]
      exact E.toR2Env.execAbort { hGs1 with } (hParentPres hParS1 (fun _ _ => rfl) (fun _ _ => rfl))
        rfl hC0S1 hC1S1 (by dsimp [s4, s3, s2, s1]; clear * - hTimeIn hMinCostGe; omega)
  | done b₂ snap₂ =>
      obtain ⟨hFP0, hBit2, hR2Snap, hMem2Snap, hFitsSnap, hExDone⟩ := hMidInit
      obtain ⟨tR2, qP2, wP2, ⟨_, hInvDone⟩, hCostLe⟩ :=
        flatCliMinCost_done_spec (Pt := Pt) (ℓ := ℓ) (w := w) (callerBase := callerBase) (T_A := T_A) (Q_A := Q_A) (Sp_A := Sp_A)
          (n_A := n_A) (nAns_A := nAns_A) (ans_A := ans_A) (qFuelA := qFuelA) (T_R1_tot := T_R1_tot)
          (Q_P1_tot := Q_P1_tot) (Q_G1_tot := Q_G1_tot) (W_P1_tot := W_P1_tot) (n_1 := n_1)
          (nAns_1 := nAns_1) (qG_init := qG_init) (Q_G2_tot := Q_G2_tot) (n_sess := n_sess)
          (nAns_sess := nAns_sess) (qG_fin := qG_fin) (p_A := p_A) (kindOf0 := kindOf0)
          (counts0 := counts0) (R₁ := R₁) (ws₁ := ws₁) (ansG1 := ansG1) (kindOf1 := kindOf1)
          (counts1 := counts1) (g1KindInit := g1KindInit) (qG_step := qG_step)
          (g1KindStep := g1KindStep) (g1KindFin := g1KindFin) (InvR1 := InvR1) (InvPaused := InvPaused)
          (ctx := ctx) (b₂ := b₂) hExDone
      let s2 := RAMCfg.mk E.doneEntryPC s1.data (s1.time + 1) s1.queries s1.touched
      have e1 : ramExec (spec := spec_out) w p maxTime s1 = ramExec w p maxTime s2 :=
        exec_branch_eq_true s1 (hPEntry 1 (by simp))
          (by rw [hGs1.hZero]; exact (hFrS1 _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hFP0)
          (by dsimp [s1]; clear * - hTimeIn hMinCostGe; omega)
      rw [eSetCap, e1]
      have hStage2Eq : flatCliStage2Raw w T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0 R₁ ws₁ qFuelA
          T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init g1KindInit qG_step
          g1KindStep qG_fin g1KindFin R₂ ws₂ flip Q_P2_tot qFuel₂ InvR1 InvPaused InvDone (ctx, .done b₂ snap₂) =
          flatCliStage2R2Fin w R₂ flip b₂ snap₂ := by unfold flatCliStage2Raw; dsimp only; simp only [hExDone, ↓reduceIte]
      rw [hStage2Eq]
      have hMulP2 := Nat.mul_le_mul_right qP2 hPrim2Mono
      exact E.execR2Finish tR2 qP2 wP2 snap₂ b₂ st₀ Q_G2_tot cap0 cap1 s2
        (S.hR2DoneToFin _ _ _ _ hInvDone) hFitsSnap { hGs1 with } (hParentPres hParS1 (fun _ _ => rfl) (fun _ _ => rfl))
        rfl hC0S1 hC1S1 hBk2S1 ((hFrS1 _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hBit2)
        (by simp [s2, s1, RAMData.set]) S.hFitQGSess
        (fun i => (hFrS1 _ (embFlatR2_ne_flatCtrl hr₂ i 21 (by decide))).trans (hR2Snap i)) hMem2Snap
        (by dsimp only [s2, s1]; unfold flatCliRemTime at hCostLe; clear * - hTimeIn hCostLe hMulP2; omega)
  | pausedInit g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 =>
      obtain ⟨hFAInit, hAdv0Init, hMem0Init, hPBase, hExInit⟩ := hMidInit
      obtain ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hValid, hCostLe⟩ :=
        flatCliMinCost_pausedInit_spec (callerBase := callerBase) (T_A := T_A) (Q_A := Q_A) (Sp_A := Sp_A)
          (n_A := n_A) (nAns_A := nAns_A) (ans_A := ans_A) (nAns_1 := nAns_1) (Q_G2_tot := Q_G2_tot)
          (n_sess := n_sess) (nAns_sess := nAns_sess) (qG_fin := qG_fin) (p_A := p_A) (kindOf0 := kindOf0)
          (ws₁ := ws₁) (qG_step := qG_step) (g1KindStep := g1KindStep) (g1KindFin := g1KindFin)
          (InvDone := InvDone) (ctx := ctx) (k1 := k1) hExInit
      obtain ⟨hCR1T, _, _, _, _, htR1Eq, hInvP, qP_u, qG_u, wP_u, hqPSp, hqGSp, hwPSp, hPausedR1⟩ := hValid
      let s3 := RAMCfg.mk E.pausedEntryPC s1.data (s1.time + 2) s1.queries s1.touched
      rw [hGoPaused hPBase.1]; unfold flatCliStage2Raw; dsimp only; simp only [hExInit, ↓reduceIte]
      have hMulP1 := Nat.mul_le_mul_right qP1 hPrim1Mono
      have hMulP2 := Nat.mul_le_mul_right qP2 hPrim2Mono
      refine flatCli_resume_r1_exec E ⟨0, by decide⟩ uR1InitPC loadAdvPC R₁.initP hR1Disp0 S.hR1InitSitesFit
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
        (by dsimp only [s3, s1]; unfold flatCliRemTime at hCostLe; clear * - hTimeIn hCostLe hMulP1 hMulP2; omega) ?_
      intro _ c_R1_end tU qP qG wP qF2' tR2' qP2' wP2' rem₁' snap₂'' st' sessRem' cap0' cap1' c_ex
        hPostOut hFitsR1E hFitsS2E _ _ _ _ _ hDec' hIP' hFitF2' hSCLe' hGEx hParEx hpcEx hC0Ex
        hC1Ex hBk1Ex hBk2Ex hF2Ex hSCEx _ _ _ _ hR1Ex hMem1Ex hR2Ex hMem2Ex hAdvEx hCtrlEx hMem0Ex _ hTimeEx
      obtain ⟨c_A0, hLoadA0, hHA0⟩ := S.hAdvHalts
      rw [hLoadA0]
      obtain ⟨hC0pc, hC0t, hC0q, hC0regs0, hC0mem0⟩ := flatRamLoad_props hLoadA0
      have hC0regs : ∀ j : Fin r_A, c_A0.data.regs j = 0 := fun j => congrFun hC0regs0 j
      have hC0mem : ∀ u, c_A0.data.mem u = 0 := fun u => by
        rw [hC0mem0]; cases u <;> simp [RAMSnapshot.empty, RAMData.zero, packBits, MainSecurity.packBitsAux, writeWords, wordsFor_zero]
      have hFitSC' : Fits w sessRem' := by have hFQ := S.hFitQGSess; unfold Fits at hFQ ⊢; omega
      obtain ⟨c_adv, eLA, hpcAdv, hmemAdv, _, htcAdv, htAdv, hFrAdv⟩ :=
        flatLoadEmptyCode_exec (spec := spec_out) (maxTime := maxTime) hProgLoadAdv
          (Nat.two_pow_pos w) c_ex hpcEx hGEx.hZero (by clear * - hTimeEx; omega)
      rw [eLA]
      have hBPos : 0 < bankSz w := Nat.two_pow_pos _
      have hGAdv : GlobalStateInv w c_adv := fsp_mkGInv_frame (W := [regTmp1]) hGEx
        (fun rg h => hFrAdv rg (by simpa using h)) (by simp [sysReg_ne]) (by simp [sysReg_ne])
        (by simp [sysReg_ne]) (fun cls => by simp [flatCap_ne_sys])
        (fun a => by rw [hmemAdv]; by_cases h0 : a = 0; · subst h0; simp [Nat.two_pow_pos w]
                     · simp [Function.update_of_ne h0, hGEx.hMemFits a])
        (fun a ha => (Finset.mem_insert.1 (htcAdv ▸ ha)).elim (fun h => by subst h; omega) (hGEx.hTouched a))
      exact flatCliAdvLoop2_exec E
        T_A qFuelA counts0 (T_R1_tot - tU) (Q_P1_tot - qP) (Q_G1_tot - qG) (W_P1_tot - wP) rem₁'
        qF2' tR2' qP2' wP2' st' sessRem' cap0' cap1' c_A0 ⟨c_R1_end.data, c_R1_end.touched⟩ snap₂'' c_adv
        ⟨fun j => by rw [hC0regs j]; exact Nat.two_pow_pos w, fun u => by rw [hC0mem u]; exact Nat.two_pow_pos w⟩
        hFitsR1E hFitsS2E hHA0 (S.hAdvCanon c_A0 hLoadA0) (S.hAdvKind c_A0 hLoadA0)
        (hPostOut.2.2.2.2.2 rem₁' hDec') hIP' S.hFitFuelA hFitF2' hFitSC' hGAdv
        (hParentPres hParEx (fun rg hAbv => by obtain ⟨_, hS⟩ := fsp_isSavedAbove0_ne_fA_or_sys hAbv; exact hFrAdv rg hS.2.2.2.2.2.2.2.1)
          (fun a hAbv => by rw [hmemAdv, Function.update_of_ne (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega)]))
        (by rw [hpcAdv, hLoadAdvEq, hC0pc, Nat.add_zero])
        ((hFrAdv _ (flatCap_ne_sys 0 16 (by decide))).trans hC0Ex)
        ((hFrAdv _ (flatCap_ne_sys 1 16 (by decide))).trans hC1Ex)
        ((hFrAdv _ (flatCtrl_ne_sys 5 (by decide) 16 (by decide))).trans hBk1Ex)
        ((hFrAdv _ (flatCtrl_ne_sys 6 (by decide) 16 (by decide))).trans hBk2Ex)
        ((hFrAdv _ (flatCtrl_ne_sys 7 (by decide) 16 (by decide))).trans
          ((hCtrlEx 7 (by decide) (by simp)).trans ((hFrS1 _ (flatCtrl_ne_flatCtrl (by decide) (by decide) (by decide))).trans hFAInit)))
        ((hFrAdv _ (flatCtrl_ne_sys 9 (by decide) 16 (by decide))).trans hF2Ex)
        ((hFrAdv _ (flatCtrl_ne_sys 21 (by decide) 16 (by decide))).trans hSCEx)
        (fun j => by rw [hFrAdv _ (fAAdv_ne_sysReg j 16 (by decide)), hAdvEx j, hC0regs j]
                     exact (hFrS1 _ (flatCtrl_ne_fAAdv 21 (by decide) j).symm).trans (hAdv0Init j))
        (fun u hu => by rw [hmemAdv, hC0mem u]; by_cases h0 : u = 0; · subst h0; simp
                        · rw [Function.update_of_ne h0, hMem0Ex u hu]; exact hMem0Init u hu)
        (fun i => (hFrAdv _ (embFlatR1_ne_sys hr₁ i 16 (by decide))).trans (hR1Ex i))
        (fun u hu => by rw [hmemAdv, Function.update_of_ne (by omega)]; exact hMem1Ex u hu)
        (fun i => (hFrAdv _ (embFlatR2_ne_sys hr₂ i 16 (by decide))).trans (hR2Ex i))
        (fun u hu => by rw [hmemAdv, Function.update_of_ne (by omega)]; exact hMem2Ex u hu)
        (by rw [htAdv, hC0t, hC0q, Nat.sub_zero, Nat.sub_zero]; unfold flatCliRemTime; clear * - hTimeEx; omega)
  | pausedHandle g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 g0q c_A fuelA qFuelA_rem ptr0 len0 outR0 outLen0 k0 =>
      obtain ⟨hFAInit, hFitFA, hPBase, hAdvInit, hMem0Init, hSO0Init, hSR0Init, hSL0Init, hSlot0Init,
        hFitsA, ⟨hk0, hSite0⟩, _, hLen0Eq, hLen0Le, _, hQA1, _, _, hExHandle⟩ := hMidInit
      obtain ⟨rem₀, rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hValid, hCostLe⟩ :=
        flatCliMinCost_pausedHandle_spec (callerBase := callerBase) (nAns_A := nAns_A) (qFuelA := qFuelA)
          (T_R1_tot := T_R1_tot) (Q_G1_tot := Q_G1_tot) (W_P1_tot := W_P1_tot) (nAns_1 := nAns_1)
          (qG_init := qG_init) (Q_G2_tot := Q_G2_tot) (n_sess := n_sess) (nAns_sess := nAns_sess)
          (qG_fin := qG_fin) (counts0 := counts0) (counts1 := counts1) (g1KindInit := g1KindInit)
          (g1KindFin := g1KindFin) (InvDone := InvDone) (ctx := ctx) (k1 := k1) (k0 := k0) hExHandle
      obtain ⟨_, _, hInvP, hAdvOK, tR1_0, qP1_0, qG1_0, wP1_0, qP_u, qG_u, wP_u, rem₁_0,
        hCR1T, htR1Eq, hqPSp, hqP10Le, hqGSp, hwPSp, hPausedR1⟩ := hValid
      let s3 := RAMCfg.mk E.pausedEntryPC s1.data (s1.time + 2) s1.queries s1.touched
      rw [hGoPaused hPBase.1]; unfold flatCliStage2Raw; dsimp only; simp only [hExHandle, ↓reduceIte]
      have hMulP1 := Nat.mul_le_mul_right qP1 hPrim1Mono
      have hMulP2 := Nat.mul_le_mul_right qP2 hPrim2Mono
      have hAdvQMul : flatCliAdvQCost n_A nAns_A p_A * (Q_A - c_A.queries) =
          flatCliAdvQCost n_A nAns_A p_A + flatCliAdvQCost n_A nAns_A p_A * (Q_A - (c_A.queries + 1)) := by
        rw [show Q_A - c_A.queries = 1 + (Q_A - (c_A.queries + 1)) by omega, Nat.mul_add, Nat.mul_one]
      have hAdvCostEq : flatCliAdvQCost n_A nAns_A p_A =
          100 + 63 * n_A + 21 * nAns_A + 2 * advDispFuel (advQuerySitesAux 0 p_A).length := rfl
      refine flatCli_resume_r1_exec E ⟨1, by decide⟩ E.uR1HandlePC E.advQRetPC R₁.handleP E.hR1Disp1 S.hR1HandleSitesFit
        (flatCliDispR1_ge_handle R₁) E.hProgR1Handle (g1KindStep g0q)
        (tR1_0 := tR1_0) (qP1_0 := qP1_0) (qG1_0 := qG1_0) (wP1_0 := wP1_0)
        (tR1 := tR1) (qP1 := qP1) (qG1 := qG1) (wP1 := wP1) (qP_u := qP_u) (qG_u := qG_u)
        (wP_u := wP_u) (tR2 := tR2) (qP2 := qP2) (wP2 := wP2)
        (tReserve := (T_A - c_A.time) + flatCliAdvQCost n_A nAns_A p_A * (Q_A - c_A.queries) + 80)
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) hqP10Le
        rem₁_0 rem₁ g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
        ⟨hCR1T, htR1Eq⟩ ⟨hqPSp, hqGSp, hwPSp⟩ hInvP hPausedR1 _
        st₀ cap0 cap1 s3 { hGs1 with } (hParentPres hParS1 (fun _ _ => rfl) (fun _ _ => rfl)) rfl hC0S1 hC1S1 hBk1S1 hBk2S1
        hF2S1 (by simp [s3, s1, RAMData.set]) (hPausedBaseS1 hPBase)
        (by dsimp only [s3, s1]; unfold flatCliRemTime at hCostLe; clear * - hTimeIn hCostLe hMulP1 hMulP2; omega) ?_
      intro outR1 c_R1_end tU qP qG wP qF2' tR2' qP2' wP2' rem₁' snap₂'' st' sessRem' cap0' cap1' c_ex
        hPostOut hFitsR1E hFitsS2E _ _ _ _ _ hDec' hIP' hFitF2' hSCLe' hGEx hParEx hpcEx hC0Ex
        hC1Ex hBk1Ex hBk2Ex hF2Ex hSCEx hALEx hAPGeEx hAPEndEx hUnpEx hR1Ex hMem1Ex hR2Ex hMem2Ex
        hAdvEx hCtrlEx hMem0Ex hSlot0Ex hTimeEx
      obtain ⟨_, _, _, _, _, hOutLen, hPairEnc, hIR1Next⟩ := hPostOut
      have hOutLenMax : outR1.length ≤ nAns_A := le_trans hOutLen (S.hAnsALe g0q)
      have hShort0 : ShortAnsAt G₀ ans_A g0q (ws₁.game.decR g0q outR1) := shortAnsAt_of_pair_encode_append hOutLen hPairEnc
      obtain ⟨hFitBits, hFitOut, hTA', hOutIco, hHNext, hCNext, hKNext⟩ := hAdvOK (ws₁.game.decR g0q outR1) hShort0
      simp only [hFitBits, hFitOut, and_self, hTA', ↓reduceIte]
      have hCtrlInit : ∀ ci (hci : ci < 32), ci ∈ ([7, 10, 11, 12] : List ℕ) →
          c_ex.data.regs (flatCtrl ci hci) = c_in.data.regs (flatCtrl ci hci) := fun ci hci hM =>
        (hCtrlEx ci hci hM).trans (hFrS1 _ (flatCtrl_ne_flatCtrl hci (by decide) (by simp at hM; rcases hM with rfl | rfl | rfl | rfl <;> decide)))
      have hQLen0Slot : wordsFor w (c_A.data.regs len0) ≤ slotWords :=
        le_trans (wordsFor_mono w (by omega : c_A.data.regs len0 ≤ n_A + nAns_A + 1)) S.hSlotQA
      obtain ⟨c_next, eRet, hFitsA', hGN, hpcN, hAdvN, hMem0N, hMemNOut0, hFrN, _, htN⟩ :=
        flatAdvQRet_disp_exec (G := G₀) (spec_out := spec_out) (maxTime := maxTime) (advEnd := bankSz w)
          G_geom (by clear * - hQA1; omega) S.hASitesFit E.hProgAdvQR (progAt_advDisp_of_compileAdvUnit E.hProgAdv)
          hFitsA hk0 hSite0 hPairEnc hFitBits hOutIco (S.hGameQ0Pos g0q) hGEx hpcEx
          ((hCtrlInit 10 (by decide) (by simp)).trans hSO0Init)
          ((hCtrlInit 11 (by decide) (by simp)).trans hSR0Init)
          (((hCtrlInit 12 (by decide) (by simp)).trans hSL0Init).trans hLen0Eq)
          hALEx (hLen0Eq ▸ hQLen0Slot) hAPGeEx (by clear * - hAPEndEx; omega)
          (by rw [← hLen0Eq, ← hSlot0Init]; exact unpackWords_congr w (flatSlot w slotWords 0) (c_A.data.regs len0) fun j hj => hSlot0Ex j (lt_of_lt_of_le hj hQLen0Slot))
          hUnpEx (fun j => (hAdvEx j).trans ((hFrS1 _ (flatCtrl_ne_fAAdv 21 (by decide) j).symm).trans (by simpa [fAAdv, RelocTight.fAShift] using hAdvInit j)))
          (fun u hu => (hMem0Ex u hu).trans (hMem0Init u hu))
          (by have hEncLen := congrArg List.length hPairEnc; simp only [List.length_append] at hEncLen
              clear * - hTimeEx hAdvQMul hAdvCostEq hLen0Le hOutLenMax hEncLen; omega)
      rw [eRet]
      have hFitSC' : Fits w sessRem' := by have hFQ := S.hFitQGSess; unfold Fits at hFQ ⊢; omega
      exact flatCliAdvLoop2_exec E
        fuelA qFuelA_rem rem₀ (tR1_0 - tU) (qP1_0 - qP) (qG1_0 - qG) (wP1_0 - wP) rem₁'
        qF2' tR2' qP2' wP2' st' sessRem' cap0' cap1' _ ⟨c_R1_end.data, c_R1_end.touched⟩ snap₂'' c_next
        hFitsA' hFitsR1E hFitsS2E hHNext hCNext hKNext (hIR1Next rem₁' hDec') hIP' hFitFA hFitF2' hFitSC' hGN
        (hParentPres hParEx (fun rg hAbv => hFrN rg (isSavedAbove0_notMem_advRet hAbv outLen0))
          (fun a hAbv => hMemNOut0 a (by have := fsp_isSavedMemAbove0_not_lt4 hAbv; omega))) hpcN
        ((hFrN _ (flatCap_notMem_advRet 0 outLen0)).trans hC0Ex)
        ((hFrN _ (flatCap_notMem_advRet 1 outLen0)).trans hC1Ex)
        ((hFrN _ (flatFA_notMem_advRet _ (by dsimp [flatRShift]; decide) outLen0)).trans hBk1Ex)
        ((hFrN _ (flatFA_notMem_advRet _ (by dsimp [flatRShift]; decide) outLen0)).trans hBk2Ex)
        ((hFrN _ (flatFA_notMem_advRet _ (by dsimp [flatRShift]; decide) outLen0)).trans ((hCtrlInit 7 (by decide) (by simp)).trans hFAInit))
        ((hFrN _ (flatFA_notMem_advRet _ (by dsimp [flatRShift]; decide) outLen0)).trans hF2Ex)
        ((hFrN _ (flatFA_notMem_advRet _ (by dsimp [flatRShift]; decide) outLen0)).trans hSCEx)
        hAdvN hMem0N
        (fun i => (hFrN _ (flatFA_notMem_advRet _ (by have := i.isLt; dsimp [flatRShift]; omega) outLen0)).trans (hR1Ex i))
        (fun u hu => (hMemNOut0 _ (by omega)).trans (hMem1Ex u hu))
        (fun i => (hFrN _ (flatFA_notMem_advRet _ (by have := i.isLt; dsimp [flatRShift]; omega) outLen0)).trans (hR2Ex i))
        (fun u hu => (hMemNOut0 _ (by omega)).trans (hMem2Ex u hu))
        (by unfold flatCliRemTime; dsimp only at htN hTimeEx ⊢
            clear * - htN hTimeEx hAdvQMul hAdvCostEq hLen0Le hOutLenMax hTA' hQA1; omega)
  | pausedFin g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1 b₁ =>
      obtain ⟨hPBase, hExFin⟩ := hMidInit
      obtain ⟨rem₁, tR1, qP1, qG1, wP1, tR2, qP2, wP2, hValid, hCostLe⟩ :=
        flatCliMinCost_pausedFin_spec (callerBase := callerBase) (T_A := T_A) (Q_A := Q_A) (Sp_A := Sp_A)
          (n_A := n_A) (nAns_A := nAns_A) (ans_A := ans_A) (qFuelA := qFuelA) (T_R1_tot := T_R1_tot)
          (Q_G1_tot := Q_G1_tot) (W_P1_tot := W_P1_tot) (nAns_1 := nAns_1) (qG_init := qG_init)
          (Q_G2_tot := Q_G2_tot) (n_sess := n_sess) (nAns_sess := nAns_sess) (p_A := p_A)
          (kindOf0 := kindOf0) (counts0 := counts0) (ws₁ := ws₁) (counts1 := counts1)
          (g1KindInit := g1KindInit) (qG_step := qG_step) (g1KindStep := g1KindStep)
          (InvR1 := InvR1) (InvDone := InvDone) (ctx := ctx) (k1 := k1) (b₁ := b₁) hExFin
      obtain ⟨_, _, hInvP, tR1_0, qP1_0, qG1_0, wP1_0, qP_u, qG_u, wP_u, rem₁_0,
        hCR1T, htR1Eq, hqPSp, hqP10Le, hqGSp, hwPSp, hPausedR1⟩ := hValid
      let s3 := RAMCfg.mk E.pausedEntryPC s1.data (s1.time + 2) s1.queries s1.touched
      rw [hGoPaused hPBase.1]; unfold flatCliStage2Raw; dsimp only; simp only [hExFin, ↓reduceIte]
      have hMulP1 := Nat.mul_le_mul_right qP1 hPrim1Mono
      have hMulP2 := Nat.mul_le_mul_right qP2 hPrim2Mono
      refine flatCli_resume_r1_exec E ⟨2, by decide⟩ E.uR1FinPC E.r1HaltPC R₁.finishP E.hR1Disp2 S.hR1FinSitesFit
        (flatCliDispR1_ge_fin R₁) E.hProgR1Fin g1KindFin
        (tR1_0 := tR1_0) (qP1_0 := qP1_0) (qG1_0 := qG1_0) (wP1_0 := wP1_0)
        (tR1 := tR1) (qP1 := qP1) (qG1 := qG1) (wP1 := wP1) (qP_u := qP_u) (qG_u := qG_u)
        (wP_u := wP_u) (tR2 := tR2) (qP2 := qP2) (wP2 := wP2) (tReserve := 45)
        (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) hqP10Le
        rem₁_0 rem₁ g1q snap₂ c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
        ⟨hCR1T, htR1Eq⟩ ⟨hqPSp, hqGSp, hwPSp⟩ hInvP hPausedR1 _
        st₀ cap0 cap1 s3 { hGs1 with } (hParentPres hParS1 (fun _ _ => rfl) (fun _ _ => rfl)) rfl hC0S1 hC1S1 hBk1S1 hBk2S1
        hF2S1 (by simp [s3, s1, RAMData.set]) (hPausedBaseS1 hPBase)
        (by dsimp only [s3, s1]; unfold flatCliRemTime at hCostLe; clear * - hTimeIn hCostLe hMulP1 hMulP2; omega) ?_
      intro outBits _ _ _ _ _ _ tR2' qP2' wP2' _ snap₂'' st' sessRem' cap0' cap1' c_ex
        hPostOut _ hFitsS2E _ _ _ _ _ _ hIP' _ hSCLe' hGEx hParEx hpcEx hC0Ex hC1Ex _ hBk2Ex _
        hSCEx hALEx _ hAPEndEx hUnpEx _ _ hR2Ex hMem2Ex _ _ _ _ hTimeEx
      exact E.execR1HaltToR2Fin hPostOut.2.2.2.2.2 hIP' hFitsS2E
        (by have hFQ := S.hFitQGSess; unfold Fits at hFQ ⊢; omega)
        hGEx hParEx hpcEx hC0Ex hC1Ex hBk2Ex hSCEx hALEx hAPEndEx hUnpEx hR2Ex hMem2Ex (by clear * - hTimeEx; omega)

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

/-- Generic Stage-2 `AdvSubWhere ... 0` constructor for CLI 2-stage composition (`A → R₁ → R₂ → Session`). -/
@[expose] noncomputable def flatCliAdvSub {ιP ιOut : Type}
    {Prim : OracleSpec ιP} {spec_out : OracleSpec ιOut}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {bPrim : Prim.Domain → ℕ} {ansOut : spec_out.Domain → ℕ} {mode : CapMode}
    {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv Prim bPrim (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ) spec_out ansOut mode clsP)
    (HE : FlatHybMPrimEnv (Pt := Pt) w ℓ spec_out ansOut mode clsP)
    (hPrimCls0 : AE.PE.primCls = 0)
    (hMidEq : ∀ afterDPC, AE.PE.midPrimHubPC afterDPC - (if HE.isCoin then 325 else 81) = afterDPC)
    (hSimAmb : ∀ pq : (MPrimGA ℓ Pt).Domain,
      AE.simAmb (.inl ⟨pq⟩) =
        (fun a : { a : (MPrimGA ℓ Pt).Range pq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } =>
          (⟨a.1, (shortAnsAt_hybCoin_inl_iff (Pt := Pt) (w := w) pq a.1).2 a.2⟩ :
            { a : (HybS0 w ℓ Pt).Range (.inl ⟨pq⟩) // ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget (Pt := Pt) w ℓ) (.inl ⟨pq⟩) a }))
        <$> HE.simMPrim pq)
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
  instrBitsBound := 512 * (p_A.map ramInstrBits).sum + relocTransducer1BitsTight R₁ +
    relocPhaseBitsTight R₂.resumeP + relocPhaseBitsTight R₂.handlePostP + relocPhaseBitsTight R₂.finishP + 255000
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

/-- Specialized Stage-2 `AdvSubWhere ... 0` for Challenger (`CapMode.twoSum`, `HybS0 w ℓ Pt + W_leaf`). -/
@[expose] noncomputable def flatCliAdvSub_adv {ιL : Type} {W_leaf : OracleSpec ιL}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {ansLeaf : W_leaf.Domain → ℕ} (callerBase : ℕ) (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :
    AdvSubWhere (G := SessGA ℓ) (hybAmbEnv_adv w ℓ Pt W_leaf ansLeaf) ansSess n_sess qPredSess
      Unit (flatRShift + r_A) w slotWords
      (flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0
        R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init
        g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂ InvR1 InvPaused InvDone o)
      0 :=
  flatCliAdvSub G_geom p_A dOut kindOf0 counts0 R₁ hr₁ ws₁ kindOf1 counts1 g1KindInit qG_step g1KindStep
    g1KindFin R₂ hr₂ ws₂ dfltCtx flip S (hybAmbEnv_adv w ℓ Pt W_leaf ansLeaf)
    (flatHybMPrimEnv_adv (Pt := Pt) w ℓ W_leaf ansLeaf) rfl
    (fun afterDPC => by change (afterDPC + 81) - 81 = afterDPC; omega)
    (fun pq => by dsimp only [flatHybMPrimEnv_adv, hybAmbEnv_adv]; rw [Functor.map_map]; rfl)
    callerBase o

/-- Specialized Stage-2 `AdvSubWhere ... 0` for PRG (`CapMode.one`, `HybS0 w ℓ Pt`). -/
@[expose] noncomputable def flatCliAdvSub_coin
    (callerBase : ℕ) (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :
    AdvSubWhere (G := SessGA ℓ) (hybCoinTopEnv w ℓ Pt).AE ansSess n_sess qPredSess
      Unit (flatRShift + r_A) w slotWords
      (flatCliInitP0 (Pt := Pt) (ℓ := ℓ) w slotWords T_A Q_A Sp_A n_A ans_A p_A kindOf0 counts0
        R₁ hr₁ ws₁ qFuelA T_R1_tot Q_P1_tot Q_G1_tot W_P1_tot n_1 ansG1 kindOf1 counts1 qG_init
        g1KindInit qG_step g1KindStep qG_fin g1KindFin R₂ hr₂ Q_P2_tot qFuel₂ InvR1 InvPaused InvDone o)
      0 :=
  flatCliAdvSub G_geom p_A dOut kindOf0 counts0 R₁ hr₁ ws₁ kindOf1 counts1 g1KindInit qG_step g1KindStep
    g1KindFin R₂ hr₂ ws₂ dfltCtx flip S (hybCoinTopEnv w ℓ Pt).AE
    (flatHybMPrimEnv_coin (Pt := Pt) w ℓ) rfl
    (fun afterDPC => by change (afterDPC + 325) - 325 = afterDPC; omega)
    (fun pq => by dsimp only [flatHybMPrimEnv_coin, hybCoinTopEnv]; rw [Functor.map_map]; exact (id_map _).symm)
    callerBase o

theorem subMatchesSkel_flatCli_adv {ιL : Type} {W_leaf : OracleSpec ιL}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {ansLeaf : W_leaf.Domain → ℕ} (callerBase timeBound : ℕ) (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :
    SubMatchesSkel
      (flatCliSkel G_geom false flip p_A R₁ hr₁ R₂ hr₂ S.hQGSessSmall timeBound (Q_P1_tot + Q_P2_tot))
      (flatCliAdvSub_adv (W_leaf := W_leaf) (ansLeaf := ansLeaf) G_geom p_A dOut kindOf0 counts0
        R₁ hr₁ ws₁ kindOf1 counts1 g1KindInit qG_step g1KindStep g1KindFin R₂ hr₂ ws₂ dfltCtx
        flip S callerBase o) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem subMatchesSkel_flatCli_coin (callerBase timeBound : ℕ) (o : FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :
    SubMatchesSkel
      (flatCliSkel G_geom true flip p_A R₁ hr₁ R₂ hr₂ S.hQGSessSmall timeBound (Q_P1_tot + Q_P2_tot))
      (flatCliAdvSub_coin G_geom p_A dOut kindOf0 counts0 R₁ hr₁ ws₁ kindOf1 counts1 g1KindInit
        qG_step g1KindStep g1KindFin R₂ hr₂ ws₂ dfltCtx flip S callerBase o) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end CliAdvSubExports

end

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli2C
