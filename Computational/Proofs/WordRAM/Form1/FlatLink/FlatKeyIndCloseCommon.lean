/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore -- proof-setup: allow-public-import KiInnerSub, KiPrimEnv, kiPrimEnv_sigDdh, kiPrimEnv_shcr, CoupPureQB4 appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting -- proof-setup: allow-public-import MPrimSigDdhHonest, MPrimAnsHonest, mprimEval1, gapSig_adv_le_of_mprimEval1, gapDh_adv_le_of_mprimEval1 appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import RAMRedForAbstract, RAMHandleChainHaltsByKind, SigInHonest, GdhInHonest, SigDdhAnsHonest, keyIndNIO, pqChalAnsBudget appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep -- proof-setup: allow-public-import applyConsts, constInstrs appear in public kiBoot_common_exec signature
public import Computational.Specifications.Composition.AbstractInSec
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Shared Flat-Closer Gadgets & Capped-Query Direct Engine (`FlatKeyIndCloseCommon`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Shared reusable building blocks for both `FlatKeyIndClose1` (`GapSig` / `GapDh`, 1-stage) and
`FlatKeyIndClose2` (`KemShCr`, 2-stage):
* Top-level registers `fR 100..111` (all inside `KiSavedAbove j.val` and disjoint from
  `IsSavedBelow j.val` for `j.val ≤ 6`), Bank-`14` slots `24..31`, `kiAbortCode`,
  `kiKeyIndRoTag_iff`, and `kiKindGuardCode`.
* 4×-unrolled `fastShiftLeft1Code` & `fastShiftRight1Code` (`8.5` steps/word, yielding `9.5`
  steps/word total with `.query` — fitting directly inside `pqxdhTimeH`'s `314 / 32 = 9.8125`
  per-step budget!).
* Multi-block syntactic `IsQueryBoundP` (`threeBlock_isQueryBoundP_fourSum2`,
  `twoBlock_isQueryBoundP_twoSum`, `twoBlock_isQueryBoundP_twoSum_clamped`).
* Stateful cap-guarded phase evaluator `evalPhaseAbort` + `relocCallUnit2_exec_abortQB4`
  (providing unconditional `IsQueryBoundP` on dishonest branches and exact agreement under
  `restrictHonest` when `queryCaps` holds) + `kiRPrimCall_exec`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec
  OracleRAMTransducer RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot RAMStep RAMWordWindow ShortAnsAt TargetRAMWithin TransducerWireSpec
  WireCodec ansBudgetSum bitsToNat decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase
  instBitCodecAddOracleSigma natFieldBits natToBits nativeGameCodec packBits ramInstrBits ramInstrPreCost
  ramLoad ramProgramBits ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin ramWireMax
  restrictAnsAt specAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ GapDhWithSign
  GapDhWithSignAdv GapSigEufCma GapSigEufCmaAdv KeyIndAdversary KeyIndQuery PrimQuery QueryBudget
  Setup gapDhOracleSpec isDdhChalQuery isPrimQuery isSigChalQuery keyIndSpec primSpec
  sigAndDdhSpec sigOracleSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (gdhAdvOf gdhWire keyIndGame sigAdvOf sigWire)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded pqxdhTimeH primAnsBudget ramWireMin
  sigAndDdhAnsBudget)
open _root_.SignalPqxdh.NativeCodecs (enc)
open _root_.SessionPrim (sessPrimSpec)
open _root_.CryptoVerification.E2E.Abstract (GapDhMPrimRAMWithin GapSigMPrimRAMWithin MPrimGA
  ModelPrimBundle SessPrimBundle mprimAnsBudget routeMPrimToSigDdh sessPrimAnsBudget simMPrimAdv)
open Computational.Proofs.MainSecurity.BitCodecProofs (bitsToNat_lt_two_pow)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bool_len)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded GdhInHonest
  KeyIndAdvOK RAMHandleChainHaltsByKind RAMHandleChainHonestResp RAMHandleLoopHaltsByKind
  RAMHandleLoopHonestResp RAMPhaseHaltsAt RAMRedForAbstract SigDdhAnsHonest SigInHonest
  gdhChalPreds isGameKind isQueryBoundP_add_of_or isQueryBoundP_mono_pred keyIndBoundedAdv_advGameBounded
  keyIndNIO liftChalPred pqChalAnsBudget sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting (MPrimAnsHonest
  MPrimSigDdhHonest coupPure_restrictHonest_of_ansAt embedSigDdh gapDh_adv_le_of_mprimEval1
  gapSig_adv_le_of_mprimEval1 isQueryBoundP_routeMPrimToSigDdh_ddh_of
  isQueryBoundP_routeMPrimToSigDdh_prim_of isQueryBoundP_routeMPrimToSigDdh_sig_of mprimEval1
  mprimHandleLoop mprimProbImpl mprimSigDdhHonest_shortAnsAt mprimSigDdh_shortAns_nonempty)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt isQueryBoundP_mono_nat liftPred
  natFieldBits_le_of_lt_pow natFieldBits_mono ramExec ramExec_det_halt ramExec_step
  ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ClampBootInv ConstBootInv
  CopyWordsRegs DEntry
  ModeSpec RAMDataFits ShortAnsNonemptyAt ValidCapTarget WellFormedCapProg WellFormedDispatchProg
  and_one_eq_zero_iff and_two_eq_zero_iff bootPrefixOK_clamp bootPrefixOK_const boot_step_pc_clamp
  boot_step_pc_const capReg capReg_ne_fA capReg_ne_fR capReg_ne_sys clampBootHeader
  clampBootHeader_length clsPredFourSum2 clsPredTwoSum constBootHeader constBootHeader_exec
  constBootHeader_length copyWordsCode copyWordsCode_exec copyWordsCode_length exec_bin
  exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true exec_const
  exec_copy exec_jump exec_load exec_store fA fA_injective fR fR_injective fR_ne_fA
  fits_min_two_pow_sub_one isProtectedCapReg isQueryBoundP_evalOracleRAM_of_wellFormed
  isQueryBoundP_evalRAMPhase_of_wellFormed leafBitTag linkRegs modeNumClasses modeSpec_fourSum2
  modeSpec_twoSum natFieldBits_min_two_pow_sub_one_le natFieldBits_pos_two
  not_isProtectedCapReg_fA not_isProtectedCapReg_fR not_isProtectedCapReg_sys packBits_getElem
  packBits_length packBits_mem_lt packBits_nil queryDispatchCode queryDispatchCode_length
  queryDispatchLen ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStep
  ramDataFits_ramStepWithin ramInstrBits_ge_six ramRunHaltsAt_of_supportAnsAt regALen regAOut
  regAPtr regBank regCap0 regCap1 regCap2 regCap3 regCur regOne regOutLen regOutPtr regPaused
  regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW regZero supportAnsAt_subset_support
  sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr unpackWords_getElem
  unpackWords_length unpackWords_zero wordsFor_ge wordsFor_gt_div_of_lt wordsFor_le_self
  wordsFor_mono wordsFor_succ wordsFor_zero writeWords_in writeWords_nil writeWords_out
  copyWordsMem)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest supportHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure InstrAllowed ProgAllowed
  ProgAt.instrAllowed_of_range advDispFuel advQuerySitesAux capInertInstr_of_instrAllowed
  eqOnAnsAt_pure_left eqOnAnsAt_queryBind_inl_left eqOnAnsAt_queryBind_inr_left
  np_ramRunHaltsAt_iff progAllowed_append progAllowed_cons progAllowed_nil
  unpackWords_writeWords_packBits zeroMemRange zeroWordsCode zeroWordsCode_exec zeroWordsCode_length
  zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec extractBoolBitCode_length extractBoolBitCode_progAllowed hubPassEntryPC
  primHubTailCode primHubTailCode_length primHubTailCode_progAllowed queryDispatch_exec_short
  regHubCaller shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  decode_sum_eq_inl decode_sum_inl_cons isHubSavedReg_fR regSmall_cap regSmall_fR regSmall_sys
  writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  InstrSmallC IsSavedAbove IsSavedMemAbove ProgSmallC bankSz constBootHeader_progSmallC
  copyWordsCode_progSmallC embStage embStage_injective extractBoolBitCode_progSmallC hrChain
  hubBuf1Addr hubBuf2Addr immCapC isSavedAbove_mono isSavedMemAbove_mono primHubTailCode_progSmallC
  progSmallC_append queryDispatchCode_progSmallC rChain ramInstrBits_sum_le_of_progSmallC
  regSmall_fR_chain sBit slotBase stageBank zeroWordsCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow IsSavedMemBelow
  isSavedBelow_ne_high_fR isSavedMemBelow_not_highSlot isSavedMemBelow_not_hub
  isSavedMemBelow_not_stageBank upGQSlot)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 callOff2_zero
  relocCall2_step_classify relocCallDisp2_exec relocCallDispPC2 relocCallUnit2)
open Computational.Proofs.WordRAM.Link.BankedChainStages (loadBoolForStageCode
  loadBoolForStageCode_exec loadBoolForStageCode_length loadBoolForStageCode_progAllowed
  loadBoolForStageCode_progSmallC loadGQWordsAtStageBankCode loadGQWordsAtStageBankCode_exec
  loadGQWordsAtStageBankCode_length loadGQWordsAtStageBankCode_progAllowed
  loadGQWordsAtStageBankCode_progSmallC relocCallDispPC2_stage_bounds relocCallUnit2_stage_length
  stageUnitLen2)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (natFieldBits_linkRegs_rChain_le)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (pqChalAnsBudget_eq_sigAndDdh)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocCallUnit2_instrSum_le_param
  relocPhaseBitsTight relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (CoupPureQB4 KiInnerSub KiPrimEnv
  KiSavedAbove isQueryBoundP_inr_step4 kiFold kiFold_bind kiFold_congr_support kiPrimEnv_shcr
  kiPrimEnv_sigDdh mprimCls)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery (aflIsQueryBoundP_liftM_prob_mem)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (DetNonQuery applyConsts
  applyConsts_eq_of_not_mem applyConsts_getElem_of_nodup capDecFall_dnq capDecJump_dnq capReg_val
  constInstrs constInstrs_dnq dnq_branch_eq_false dnq_branch_eq_true dnq_copy dnq_jump fA_val
  fR_val instrNoMemOp instrNoStore instrWrittenRegs reg_ne_of_val reg_not_mem_of_val
  reg_update_apply straightCfgRun straightCfgRun_dnq straightCfgRun_dnq_branch_eq
  straightCfgRun_dnq_jump straightCfgRun_mem straightCfgRun_queries straightCfgRun_reg_frame
  straightCfgRun_touched straightCfgStep straightRunOK straightRunOK_pc straightRunOK_time
  straightStepOK sysReg_val unroll4_loop_dnq unroll4_rem_dnq writtenRegs)

/-! ## §1. Shared Flat-Closer Registers, Slots, Fast Shift Gadgets, & Capped Direct Engine -/

section SharedGadgets

/-! ### Top-level control registers (`fR 100..111`) and Bank-`14` slots (`24..31`) -/

@[expose] def regKiFuel    {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨100, by decide⟩
@[expose] def regKiRem0    {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨101, by decide⟩
@[expose] def regKiRem1    {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨102, by decide⟩
@[expose] def regKiPrimRem {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨103, by decide⟩
@[expose] def regKiSigRem  {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨104, by decide⟩
@[expose] def regKiDdhRem  {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨105, by decide⟩
@[expose] def regKiSaveOut {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨106, by decide⟩
@[expose] def regKiSavePh  {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨107, by decide⟩
@[expose] def regKiMode    {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨108, by decide⟩
@[expose] def regKi3       {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨109, by decide⟩
@[expose] def regKiMask    {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨110, by decide⟩
@[expose] def regKiWSub1   {r_A : ℕ} : Fin (linkRegs rChain r_A) := fR ⟨111, by decide⟩

theorem regKiFuel_val    {r_A : ℕ} : (regKiFuel    (r_A := r_A)).val = 122 := rfl
theorem regKiRem0_val    {r_A : ℕ} : (regKiRem0    (r_A := r_A)).val = 123 := rfl
theorem regKiRem1_val    {r_A : ℕ} : (regKiRem1    (r_A := r_A)).val = 124 := rfl
theorem regKiPrimRem_val {r_A : ℕ} : (regKiPrimRem (r_A := r_A)).val = 125 := rfl
theorem regKiSigRem_val  {r_A : ℕ} : (regKiSigRem  (r_A := r_A)).val = 126 := rfl
theorem regKiDdhRem_val  {r_A : ℕ} : (regKiDdhRem  (r_A := r_A)).val = 127 := rfl
theorem regKiSaveOut_val {r_A : ℕ} : (regKiSaveOut (r_A := r_A)).val = 128 := rfl
theorem regKiSavePh_val  {r_A : ℕ} : (regKiSavePh  (r_A := r_A)).val = 129 := rfl
theorem regKiMode_val    {r_A : ℕ} : (regKiMode    (r_A := r_A)).val = 130 := rfl
theorem regKi3_val       {r_A : ℕ} : (regKi3       (r_A := r_A)).val = 131 := rfl
theorem regKiMask_val    {r_A : ℕ} : (regKiMask    (r_A := r_A)).val = 132 := rfl
theorem regKiWSub1_val   {r_A : ℕ} : (regKiWSub1   (r_A := r_A)).val = 133 := rfl

/-- Top-level Bank-`14` slots (`24..31`), strictly above `slotBase w slotWords (4 + 3 * j.val)`
for every `j.val ≤ 6`. -/
@[expose] def kiInSlot       (w slotWords : ℕ) : ℕ := slotBase w slotWords 24
@[expose] def kiBank0BakSlot (w slotWords : ℕ) : ℕ := slotBase w slotWords 26
@[expose] def kiAbortSlot    (w slotWords : ℕ) : ℕ := slotBase w slotWords 30

theorem kiReg_kiSavedAbove {r_A depth k : ℕ} (hd : depth ≤ 6) (hk1 : 100 ≤ k) (hk2 : k < 112) :
    KiSavedAbove (r_A := r_A) depth (fR ⟨k, by unfold rChain; omega⟩) := by
  refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨k, by unfold rChain; omega⟩, ?_, rfl⟩))),
    (capReg_ne_fR 1 _).symm⟩
  left; dsimp; omega

theorem kiReg_ne_isSavedBelow {r_A depth k : ℕ} (hd : depth ≤ 6) (hk1 : 100 ≤ k) (hk2 : k < 112)
    {rg : Fin (linkRegs rChain r_A)} (h : IsSavedBelow depth rg) :
    rg ≠ fR ⟨k, by unfold rChain; omega⟩ := by
  rcases h with ⟨iA, rfl⟩ | ⟨iR, hiR, rfl⟩
  · exact (fR_ne_fA _ iA).symm
  · intro hEq
    have hVal := congrArg Fin.val (fR_injective hEq)
    dsimp at hVal
    rcases hiR with ⟨_, hHi⟩ | ⟨hLo, _⟩ <;> omega

theorem kiReg_isHubSavedReg {r_A k : ℕ} (clsL : Fin 4) (hk1 : 100 ≤ k) (hk2 : k < 112) :
    IsHubSavedReg (r_A := r_A) hrChain clsL (fR ⟨k, by unfold rChain; omega⟩) :=
  isHubSavedReg_fR hrChain clsL ⟨k, by unfold rChain; omega⟩ (by dsimp; omega) (by dsimp; omega)

theorem kiReg_ne_embStage {r_A k r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256) (i : Fin r₀)
    (hk2 : k < 112) :
    fR (r_A := r_A) ⟨k, by unfold rChain; omega⟩ ≠ fR (embStage j hr₀ i) := by
  intro hEq
  have hVal := congrArg Fin.val (fR_injective hEq)
  simp [embStage] at hVal; omega

theorem kiReg_ne_of_ne {r_A k₁ k₂ : ℕ} (hk₁ : k₁ < rChain) (hk₂ : k₂ < rChain) (hne : k₁ ≠ k₂) :
    fR (r_A := r_A) ⟨k₁, hk₁⟩ ≠ fR ⟨k₂, hk₂⟩ := by
  intro hEq
  exact hne (congrArg Fin.val (fR_injective hEq))

theorem kiSlot_isSavedMemAbove {w slotWords depth a : ℕ}
    (hd : depth ≤ 6) (ha1 : slotBase w slotWords 24 ≤ a) (ha2 : a < 15 * bankSz w) :
    IsSavedMemAbove w slotWords depth a := by
  right; right
  have hMul : (4 + 3 * depth) * slotWords ≤ 24 * slotWords :=
    Nat.mul_le_mul_right slotWords (by omega)
  unfold slotBase at ha1 ⊢
  exact ⟨by omega, ha2⟩

theorem kiSlot_not_isSavedMemBelow {w slotWords depth a : ℕ} (G_geom : BankGeom w slotWords)
    (hd : depth ≤ 6) (ha : slotBase w slotWords 24 ≤ a) :
    ¬ IsSavedMemBelow w slotWords depth a := by
  intro h
  have hPow := G_geom.pow_eq
  have hSF := G_geom.hSlot_fit
  unfold slotBase at ha
  rcases h with hLo | ⟨_, hHi⟩
  · have hM : (4 + depth) * bankSz w ≤ 14 * bankSz w :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · unfold slotBase at hHi
    have hM : (3 + 3 * depth) * slotWords ≤ 24 * slotWords :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-! ### Local register-inequality, straight-line, and word-packing helpers -/

local macro "kic_reg_val" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      sysReg_val, capReg_val, fR_val, fA_val, regKiFuel_val, regKiRem0_val, regKiRem1_val,
      regKiPrimRem_val, regKiSigRem_val, regKiDdhRem_val, regKiSaveOut_val, regKiSavePh_val,
      regKiMode_val, regKi3_val, regKiMask_val, regKiWSub1_val, rChain, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> omega)))

local macro "kic_simp_regs" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [straightCfgRun, straightCfgStep, straightRunOK, straightStepOK,
      RAMData.set, RAMBinOp.eval, reg_update_apply, sysReg_val, capReg_val, fR_val,
      regKiFuel_val, regKiRem0_val, regKiRem1_val, regKiPrimRem_val, regKiSigRem_val,
      regKiDdhRem_val, regKiSaveOut_val, regKiSavePh_val, regKiMode_val, regKi3_val,
      regKiMask_val, regKiWSub1_val, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, $xs,*])

local macro "kic_simp_regs_at" h:ident "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (revert $h:ident; simp only [straightCfgRun, straightCfgStep, straightRunOK, straightStepOK,
      RAMData.set, RAMBinOp.eval, reg_update_apply, sysReg_val, capReg_val, fR_val,
      regKiFuel_val, regKiRem0_val, regKiRem1_val, regKiPrimRem_val, regKiSigRem_val,
      regKiDdhRem_val, regKiSaveOut_val, regKiSavePh_val, regKiMode_val, regKi3_val,
      regKiMask_val, regKiWSub1_val, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, $xs,*]; intro $h:ident))

theorem mkGInv_frame {r_A w : ℕ} {c c' : RAMCfg (linkRegs rChain r_A)}
    {W : List (Fin (linkRegs rChain r_A))} (hG : GlobalStateInv w c)
    (hFr : ∀ rg, rg ∉ W → c'.data.regs rg = c.data.regs rg)
    (hZ : regZero ∉ W) (hO : regOne ∉ W) (hW : regW ∉ W)
    (hCap : ∀ cls : Fin 4, Fits w (c'.data.regs (capReg cls)))
    (hMem : ∀ a, c'.data.mem a < 2 ^ w)
    (hTc : ∀ a ∈ c'.touched, a < 15 * bankSz w) :
    GlobalStateInv w c' :=
  ⟨(hFr regZero hZ).trans hG.hZero, (hFr regOne hO).trans hG.hOne, (hFr regW hW).trans hG.hW,
   hMem, hTc, hCap⟩

theorem mkGInv_frame_caps {r_A w : ℕ} {c c' : RAMCfg (linkRegs rChain r_A)}
    {W : List (Fin (linkRegs rChain r_A))} (hG : GlobalStateInv w c)
    (hFr : ∀ rg, rg ∉ W → c'.data.regs rg = c.data.regs rg)
    (hZ : regZero ∉ W) (hO : regOne ∉ W) (hW : regW ∉ W)
    (hCap : ∀ cls : Fin 4, capReg cls ∉ W)
    (hMem : ∀ a, c'.data.mem a < 2 ^ w)
    (hTc : ∀ a ∈ c'.touched, a < 15 * bankSz w) :
    GlobalStateInv w c' :=
  mkGInv_frame hG hFr hZ hO hW (fun cls => by rw [hFr (capReg cls) (hCap cls)]; exact hG.hCapsFit cls) hMem hTc

theorem ki_stageBank_bounds {w : ℕ} (j : Fin 8) :
    4 * bankSz w ≤ stageBank w j ∧ stageBank w j + bankSz w ≤ 12 * bankSz w := by
  have hj := j.isLt
  have h1 : 4 * bankSz w ≤ (4 + j.val) * bankSz w := Nat.mul_le_mul_right _ (by omega)
  have h2 : (4 + j.val + 1) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h2; exact ⟨h1, h2⟩

theorem ki_fits_of_lt_64 {w n : ℕ} (hw : 64 ≤ w) (hn : n < 2 ^ 64) : Fits w n :=
  lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hw)

theorem ki_len_le_w_mul_wordsFor {w : ℕ} (hw : 0 < w) (n : ℕ) : n ≤ w * wordsFor w n := by
  unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
  have := Nat.div_add_mod (n + w - 1) w; have := Nat.mod_lt (n + w - 1) hw; omega

theorem ki_wordsFor_pos_of_pos {w m : ℕ} (hw : 0 < w) (hm : 1 ≤ m) : 1 ≤ wordsFor w m := by
  unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) hw

theorem ki_nodup_of_val_map {r : ℕ} {l : List (Fin r)} (h : (l.map Fin.val).Nodup) : l.Nodup :=
  List.Nodup.of_map Fin.val h

theorem ki_copyRegs_std {r_A : ℕ} :
    CopyWordsRegs (r := linkRegs rChain r_A) regSrcB regOutPtr regOutLen regOne regCur regTmp1 regTmp2 :=
  ⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
   sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
   sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide),
   sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩

theorem sBit_val {r_A : ℕ} (j : Fin 8) :
    (sBit (r_A := r_A) j).val = 22 + (16 + 12 * j.val + 7) := rfl

theorem embStage_fR_val {r_A r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256) (i : Fin r₀) :
    (fR (r_A := r_A) (embStage j hr₀ i)).val = 22 + (128 + 256 * j.val + i.val) := rfl

theorem ki_phaseRet_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime phaseRetPC t0 t1 t2 : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (phIdx : Fin 3)
    (hPRetPh : ProgAt p phaseRetPC
      [ .branch (.eq regKiSavePh regZero) t0,
        .branch (.eq regKiSavePh regOne) t1,
        .jump t2 ])
    (c_r : RAMCfg (linkRegs rChain r_A))
    (hpcR : c_r.pc = phaseRetPC) (hZR : c_r.data.regs regZero = 0)
    (hOR : c_r.data.regs regOne = 1) (hPhR : c_r.data.regs regKiSavePh = phIdx.val)
    (hTR : c_r.time + 3 ≤ maxTime) :
    ∃ c_d : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c_r = ramExec (spec := spec) w p maxTime c_d ∧
      c_d.pc = (match phIdx.val with | 0 => t0 | 1 => t1 | _ => t2) ∧
      c_d.data = c_r.data ∧ c_d.queries = c_r.queries ∧
      c_d.touched = c_r.touched ∧ c_d.time ≤ c_r.time + 3 := by
  fin_cases phIdx
  · have d := dnq_branch_eq_true (w := w) (maxTime := maxTime) c_r
      (by rw [hpcR]; simpa using hPRetPh 0 (by simp)) (by rw [hPhR, hZR]) (by omega)
    exact ⟨_, d.ramExec_eq (spec := spec), rfl, rfl, rfl, rfl, by dsimp; omega⟩
  · have hP2 : ProgAt p phaseRetPC
        [.branch (.eq regKiSavePh regZero) t0, .branch (.eq regKiSavePh regOne) t1] :=
      (ProgAt.split_append (s₁ := [.branch (.eq regKiSavePh regZero) t0, .branch (.eq regKiSavePh regOne) t1])
        (s₂ := [.jump t2]) hPRetPh).1
    have d := straightCfgRun_dnq_branch_eq (w := w) (maxTime := maxTime)
      [.branch (.eq regKiSavePh regZero) t0] regKiSavePh regOne c_r hP2 hpcR (by simp; omega)
      ⟨by simp [straightStepOK, hPhR, hZR], trivial⟩ (by simp [straightCfgRun, straightCfgStep, hPhR, hOR])
    exact ⟨_, d.ramExec_eq (spec := spec), rfl, rfl, rfl, rfl, by dsimp [straightCfgRun, straightCfgStep]; omega⟩
  · have d := straightCfgRun_dnq_jump (w := w) (maxTime := maxTime)
      [.branch (.eq regKiSavePh regZero) t0, .branch (.eq regKiSavePh regOne) t1] c_r hPRetPh hpcR (by simp; omega)
      ⟨by simp [straightStepOK, hPhR, hZR], by simp [straightStepOK, straightCfgStep, hPhR, hOR], trivial⟩
    exact ⟨_, d.ramExec_eq (spec := spec), rfl, rfl, rfl, rfl, by dsimp [straightCfgRun, straightCfgStep]; omega⟩

theorem writeWords_range_succ (m0 : ℕ → ℕ) (dstBase k : ℕ) (f : ℕ → ℕ) :
    Function.update (writeWords m0 dstBase ((List.range k).map f)) (dstBase + k) (f k) =
      writeWords m0 dstBase ((List.range (k + 1)).map f) := by
  rw [List.range_succ, List.map_append, List.map_singleton]
  funext addr
  by_cases ha : addr = dstBase + k
  · subst ha; rw [Function.update_self, writeWords_in m0 dstBase _ k (by simp)]; simp
  · rw [Function.update_of_ne ha]
    by_cases hin : dstBase ≤ addr ∧ addr < dstBase + k
    · obtain ⟨j, rfl⟩ : ∃ j, addr = dstBase + j := ⟨addr - dstBase, by omega⟩
      rw [writeWords_in m0 dstBase _ j (by simp; omega),
          writeWords_in m0 dstBase _ j (by simp; omega),
          List.getElem_append_left (by simp; omega)]
    · rw [writeWords_out m0 dstBase _ addr (by simp; omega),
          writeWords_out m0 dstBase _ addr (by simp; omega)]

private theorem wordsFor_eq_div_of_mod_zero {w n : ℕ} (hw : 0 < w) (h0 : n % w = 0) :
    wordsFor w n = n / w := by
  by_cases hn : n = 0
  · rw [hn, wordsFor_zero]; simp
  · unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
    have hdm := Nat.div_add_mod n w
    have hSub : n + w - 1 = w * (n / w) + (w - 1) := by omega
    rw [hSub, Nat.mul_add_div hw, Nat.div_eq_of_lt (show w - 1 < w by omega), Nat.add_zero]

private theorem wordsFor_eq_div_add_one_of_mod_ne {w n : ℕ} (hw : 0 < w) (hne : n % w ≠ 0) :
    wordsFor w n = n / w + 1 := by
  have hPos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simp at hne
    · exact hp
  have hdm := Nat.div_add_mod n w
  have hml := Nat.mod_lt n hw
  unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
  have hEq : n + w - 1 = (n / w + 1) * w + (n % w - 1) := by
    rw [Nat.succ_mul, Nat.mul_comm (n / w) w]; omega
  rw [hEq, Nat.mul_comm (n / w + 1) w, Nat.mul_add_div hw,
    Nat.div_eq_of_lt (show n % w - 1 < w by omega), Nat.add_zero]

/-! ### Self-contained `kiAbortCode` (`outLen ∈ {1, 2}`: `[false]` or `[false, false]`) -/

/-- `4`-instruction abort sink writing `0` at `kiAbortSlot w slotWords` and halting with
`outLen` zero bits (`1` for `Bytes := []`, `2` for `Bytes × Bytes := ([], [])`). -/
@[expose] def kiAbortCode {r_A : ℕ} (w slotWords outLen : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  [ .const regAPtr (kiAbortSlot w slotWords),
    .store regAPtr regZero,
    .const regALen outLen,
    .halt regAPtr regALen ]

@[simp] theorem kiAbortCode_length {r_A : ℕ} (w slotWords outLen : ℕ) :
    (kiAbortCode (r_A := r_A) w slotWords outLen).length = 4 := rfl

theorem kiAbortCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (w slotWords outLen : ℕ) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (kiAbortCode w slotWords outLen) := by
  have p10 : isProtectedCapReg (regAPtr (r_R := rChain) (r_A := r_A)) = false := rfl
  have p11 : isProtectedCapReg (regALen (r_R := rChain) (r_A := r_A)) = false := rfl
  simp [kiAbortCode, ProgAllowed, InstrAllowed, p10, p11]

theorem kiAbortCode_progSmallC {r_A w slotWords outLen : ℕ} (G_geom : BankGeom w slotWords)
    (hLen : outLen < immCapC) :
    ProgSmallC (kiAbortCode (r_A := r_A) w slotWords outLen) := by
  have hS : kiAbortSlot w slotWords < immCapC := G_geom.slot_lt_immCap (by decide)
  simp [kiAbortCode, ProgSmallC, InstrSmallC, regSmall_sys, hS, hLen]

theorem kiAbortCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime abortPC outLen : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (G_geom : BankGeom w slotWords)
    (hOutPos : 1 ≤ outLen) (hOutLe : outLen ≤ 2)
    (hProg : ProgAt p abortPC (kiAbortCode w slotWords outLen))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = abortPC) (hGInv : GlobalStateInv w c)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ c_end : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = pure (some (List.replicate outLen false, c_end)) ∧
      c_end.time ≤ c.time + 5 ∧
      c_end.queries = c.queries ∧
      (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
      c_end.data.mem = Function.update c.data.mem (kiAbortSlot w slotWords) 0 ∧
      (∀ rg, rg ≠ regAPtr → rg ≠ regALen → c_end.data.regs rg = c.data.regs rg) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hw64 := G_geom.hw_lo; have hPow := G_geom.pow_eq
  have hSF := G_geom.hSlot_fit; have hSlotLo := G_geom.hSlot_lo
  have hAbEnd : kiAbortSlot w slotWords + 1 ≤ 15 * bankSz w := by unfold kiAbortSlot slotBase; omega
  have hFitAb : Fits w (kiAbortSlot w slotWords) := by unfold Fits; omega
  have hFitOL : Fits w outLen := by
    unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw64; omega
  have hWf : wordsFor w outLen = 1 := by
    rw [wordsFor_eq_div_add_one_of_mod_ne hw0 (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
      Nat.div_eq_of_lt (by omega)]
  let pre : RAMProgram (linkRegs rChain r_A) :=
    [.const regAPtr (kiAbortSlot w slotWords), .store regAPtr regZero, .const regALen outLen]
  have hP3 : ProgAt p abortPC pre := fun i hi => by
    have := hProg i (by simp [pre, kiAbortCode] at hi ⊢; omega)
    rcases i with _ | _ | _ | i
    · exact this
    · exact this
    · exact this
    · simp [pre] at hi; omega
  have hOK : straightRunOK w pre c := ⟨hFitAb, trivial, hFitOL, trivial⟩
  have dPre := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hP3 hpc (by simp [pre]; omega) hOK
  let c₃ := straightCfgRun pre c
  have hC3AP : c₃.data.regs regAPtr = kiAbortSlot w slotWords := by
    simp [c₃, pre, straightCfgRun, straightCfgStep, RAMData.set,
      Function.update_of_ne (reg_ne_of_val (by kic_reg_val) : (regAPtr : Fin _) ≠ regALen)]
  have hC3AL : c₃.data.regs regALen = outLen := by simp [c₃, pre, straightCfgRun, straightCfgStep, RAMData.set]
  have hC3Mem : c₃.data.mem = Function.update c.data.mem (kiAbortSlot w slotWords) 0 := by
    simp [c₃, pre, straightCfgRun, straightCfgStep, RAMData.set,
      Function.update_of_ne (reg_ne_of_val (by kic_reg_val) : (regZero : Fin _) ≠ regAPtr), hGInv.hZero]
  let c_end : RAMCfg (linkRegs rChain r_A) :=
    RAMCfg.mk c₃.pc c₃.data (c₃.time + 2) c₃.queries
      (c₃.touched ∪ Finset.Ico (kiAbortSlot w slotWords) (kiAbortSlot w slotWords + 1))
  have hpc3 : c₃.pc = abortPC + 3 := by rw [straightRunOK_pc pre c hOK, hpc]; rfl
  have ht3 : c₃.time = c.time + 3 := by rw [straightRunOK_time pre c hOK]; rfl
  have hOutEq : unpackWords w c₃.data.mem (kiAbortSlot w slotWords) outLen = List.replicate outLen false := by
    refine List.ext_getElem (by rw [unpackWords_length hw0, List.length_replicate]) fun i hi1 _ => ?_
    have hiL : i < outLen := by rw [unpackWords_length hw0] at hi1; exact hi1
    rw [List.getElem_replicate, unpackWords_getElem hw0 _ _ _ i hiL, Nat.div_eq_of_lt (by omega),
      Nat.add_zero, hC3Mem, Function.update_self, Nat.zero_testBit]
  have hp3 : p[abortPC + 3]? = some (.halt regAPtr regALen) := by
    simpa [kiAbortCode] using hProg 3 (by simp [kiAbortCode])
  have hs4 : ramExec (spec := spec) w p maxTime c₃ = pure (some (List.replicate outLen false, c_end)) :=
    ramExec_det_halt (by rw [hpc3]; exact hp3) (by dsimp [ramInstrPreCost]; rw [hC3AL, hWf, ht3]; omega)
      (by dsimp only [ramStep]; rw [hpc3, hp3]
          dsimp only; rw [hC3AP, hC3AL, hWf, hOutEq]; simp [show Fits w (kiAbortSlot w slotWords + 1) by unfold Fits; omega, c_end, hpc3])
      (by dsimp [c_end]; omega)
  refine ⟨c_end, (dPre.ramExec_eq (spec := spec)).trans hs4, by dsimp [c_end]; omega,
    straightCfgRun_queries pre c, fun a ha => ?_, hC3Mem,
    fun rg h1 h2 => straightCfgRun_reg_frame pre c rg (by simp [pre, writtenRegs, instrWrittenRegs, h1, h2])⟩
  dsimp [c_end, c₃, pre, straightCfgRun, straightCfgStep, RAMData.set] at ha
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico, Function.update_self] at ha
  rcases ha with (rfl | haC) | ⟨_, haHi⟩
  · omega
  · exact hGInv.hTouched a haC
  · omega

/-! ### `KeyIndQuery` RO-tag classifier & per-kind counter guard (`kiKindGuardCode`) -/

/-- `6`-bit prefix `(mem addr &&& 63 = 23)` uniquely classifies `KeyIndQuery.roQuery _`
(`keyIndQueryKind kq = 1`) among all 14 `KeyIndQuery S` constructors when `6 ≤ w`. -/
theorem kiKeyIndRoTag_iff {S : Setup} {w addr len : ℕ} {mem : ℕ → ℕ}
    {kq : KeyIndQuery S} (hw : 6 ≤ w)
    (hU : unpackWords w mem addr len = BitCodec.encode kq) :
    (mem addr &&& 63 = 23) ↔ keyIndQueryKind kq = 1 := by
  have hw0 : 0 < w := by omega
  have hLenEq : len = (BitCodec.encode kq).length := by
    have := congrArg List.length hU
    rwa [unpackWords_length hw0] at this
  have hBit : ∀ (i : ℕ) (hi : i < (BitCodec.encode kq).length), i < w →
      (mem addr).testBit i = (BitCodec.encode kq)[i]'hi := by
    intro i hi hiw
    have hiL : i < len := by rw [hLenEq]; exact hi
    have hgi := unpackWords_getElem hw0 mem addr len i hiL
    rw [Nat.div_eq_of_lt hiw, Nat.add_zero, Nat.mod_eq_of_lt hiw] at hgi
    rw [← hgi]
    simp [hU]
  have hTag : ∃ (t : Fin 14) (tl : List Bool),
      BitCodec.encode kq = enc t.val ++ tl ∧ (keyIndQueryKind kq = 1 ↔ t.val = 9) := by
    cases kq with
    | initPrin u => exact ⟨⟨0, by decide⟩, enc u, rfl, by simp [keyIndQueryKind]⟩
    | corruptIK u => exact ⟨⟨1, by decide⟩, enc u, rfl, by simp [keyIndQueryKind]⟩
    | genSPK u j =>
        exact ⟨⟨2, by decide⟩, enc u ++ enc j,
          by simp [BitCodec.encode, List.append_assoc], by simp [keyIndQueryKind]⟩
    | genOPK u j o =>
        exact ⟨⟨3, by decide⟩, enc u ++ enc j ++ enc o,
          by simp [BitCodec.encode, List.append_assoc], by simp [keyIndQueryKind]⟩
    | initiateOPK u i b =>
        exact ⟨⟨4, by decide⟩, enc u ++ enc i ++ enc b,
          by simp [BitCodec.encode, List.append_assoc], by simp [keyIndQueryKind]⟩
    | initiateNoOPK u i b =>
        exact ⟨⟨5, by decide⟩, enc u ++ enc i ++ enc b,
          by simp [BitCodec.encode, List.append_assoc], by simp [keyIndQueryKind]⟩
    | acceptOPK k j o h =>
        exact ⟨⟨6, by decide⟩, enc k ++ enc j ++ enc o ++ enc h,
          by simp [BitCodec.encode, List.append_assoc], by simp [keyIndQueryKind]⟩
    | acceptNoOPK k j l h =>
        exact ⟨⟨7, by decide⟩, enc k ++ enc j ++ enc l ++ enc h,
          by simp [BitCodec.encode, List.append_assoc], by simp [keyIndQueryKind]⟩
    | testSession sid => exact ⟨⟨8, by decide⟩, enc sid, rfl, by simp [keyIndQueryKind]⟩
    | roQuery s => exact ⟨⟨9, by decide⟩, enc s, rfl, by simp [keyIndQueryKind]⟩
    | revealDhSecrets =>
        exact ⟨⟨10, by decide⟩, [], by simp [BitCodec.encode], by simp [keyIndQueryKind]⟩
    | revealSessionKey sid => exact ⟨⟨11, by decide⟩, enc sid, rfl, by simp [keyIndQueryKind]⟩
    | registerKey sk => exact ⟨⟨12, by decide⟩, enc sk, rfl, by simp [keyIndQueryKind]⟩
    | revealSpkSk u j =>
        exact ⟨⟨13, by decide⟩, enc u ++ enc j,
          by simp [BitCodec.encode, List.append_assoc], by simp [keyIndQueryKind]⟩
  obtain ⟨t, tl, hKqEq, hKindIff⟩ := hTag
  rw [hKindIff]
  by_cases ht9 : t.val = 9
  · simp only [ht9, iff_true]
    have hE9 : enc (9 : ℕ) = [true, true, true, false, true, false, true, true, false, false] := by
      simp [enc, BitCodec.encode, natToBits]
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
    by_cases hi6 : i < 6
    · have hiLen : i < (BitCodec.encode kq).length := by rw [hKqEq, ht9, hE9, List.length_append]; simp; omega
      rw [hBit i hiLen (by omega)]
      have hOpt : (BitCodec.encode kq)[i]? = ([true, true, true, false, true, false, true, true, false, false] : List Bool)[i]? := by
        rw [hKqEq, ht9, hE9, List.getElem?_append_left (by simp; omega)]
      rw [List.getElem?_eq_getElem hiLen, List.getElem?_eq_getElem (by simp; omega), Option.some.injEq] at hOpt
      rw [hOpt]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have h63 : (63 : ℕ).testBit i = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (by decide : 63 < 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega)))
      have h23 : (23 : ℕ).testBit i = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (by decide : 23 < 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h63, Bool.and_false, h23]
  · simp only [ht9, iff_false]
    have hNot9 : ∃ i < 6, ∃ b : Bool, (enc t.val)[i]? = some b ∧
        (b && (63 : ℕ).testBit i) ≠ (23 : ℕ).testBit i := by
      fin_cases t
      all_goals first
        | exact absurd rfl ht9
        | (refine ⟨0, by decide, false, ?_, by decide⟩; simp [enc, BitCodec.encode, natToBits]; done)
        | (refine ⟨1, by decide, false, ?_, by decide⟩; simp [enc, BitCodec.encode, natToBits]; done)
        | (refine ⟨2, by decide, false, ?_, by decide⟩; simp [enc, BitCodec.encode, natToBits]; done)
        | (refine ⟨3, by decide, true,  ?_, by decide⟩; simp [enc, BitCodec.encode, natToBits]; done)
        | (refine ⟨5, by decide, true,  ?_, by decide⟩; simp [enc, BitCodec.encode, natToBits]; done)
    obtain ⟨i, hi6, b, hPfx, hNe⟩ := hNot9
    intro hEq
    have hiP := (List.getElem?_eq_some_iff.1 hPfx).1
    have hiLen : i < (BitCodec.encode kq).length := by rw [hKqEq, List.length_append]; omega
    have hOpt : (BitCodec.encode kq)[i]? = some b := by rw [hKqEq, List.getElem?_append_left hiP]; exact hPfx
    rw [List.getElem?_eq_getElem hiLen, Option.some.injEq] at hOpt
    have hTest := congrArg (fun x => x.testBit i) hEq
    rw [Nat.testBit_and, hBit i hiLen (by omega), hOpt] at hTest
    exact hNe hTest

/-- `11`-instruction per-kind `KeyInd` query-count guard reading `mem[gqAddr]` (`upGQSlot`):
if `(mem[gqAddr] &&& 63) == 23` (RO query, kind `1`), checks `regKiRem1 == 0 → abortPC` and
decrements `regKiRem1`; otherwise checks `regKiRem0 == 0 → abortPC` and decrements `regKiRem0`.
Falls through to `basePC + 11` on success (`≤ 8` steps). -/
@[expose] def kiKindGuardCode {r_A : ℕ} (gqAddr abortPC basePC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  [ .const regTmp1 gqAddr,
    .load regTmp1 regTmp1,
    .const regTmp2 63,
    .bin .and regTmp1 regTmp1 regTmp2,
    .const regTmp2 23,
    .branch (.eq regTmp1 regTmp2) (basePC + 9),
    .branch (.eq regKiRem0 regZero) abortPC,
    .bin .sub regKiRem0 regKiRem0 regOne,
    .jump (basePC + 11),
    .branch (.eq regKiRem1 regZero) abortPC,
    .bin .sub regKiRem1 regKiRem1 regOne ]

@[simp] theorem kiKindGuardCode_length {r_A : ℕ} (gqAddr abortPC basePC : ℕ) :
    (kiKindGuardCode (r_A := r_A) gqAddr abortPC basePC).length = 11 := rfl

theorem kiKindGuardCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (gqAddr abortPC basePC : ℕ)
    (hAb : tgtOK abortPC) (h9 : tgtOK (basePC + 9)) (h11 : tgtOK (basePC + 11)) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (kiKindGuardCode gqAddr abortPC basePC) := by
  have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
  have p17 : isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A)) = false := rfl
  have pR0 : isProtectedCapReg (regKiRem0 (r_A := r_A)) = false := rfl
  have pR1 : isProtectedCapReg (regKiRem1 (r_A := r_A)) = false := rfl
  simp [kiKindGuardCode, ProgAllowed, InstrAllowed, p16, p17, pR0, pR1, hAb, h9, h11]

theorem kiKindGuardCode_progSmallC {r_A gqAddr abortPC basePC : ℕ}
    (hGQ : gqAddr < immCapC) (hAb : abortPC < immCapC) (hPC : basePC + 11 < immCapC) :
    ProgSmallC (kiKindGuardCode (r_A := r_A) gqAddr abortPC basePC) := by
  have h63 : (63 : ℕ) < immCapC := by unfold immCapC; decide
  have h23 : (23 : ℕ) < immCapC := by unfold immCapC; decide
  simp [kiKindGuardCode, ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain,
    regKiRem0, regKiRem1, hGQ, hAb, h63, h23, show basePC + 9 < immCapC by omega, hPC]

theorem kiKindGuardCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {r_A w maxTime gqAddr abortPC basePC len : ℕ}
    {p : RAMProgram (linkRegs rChain r_A)} {kq : KeyIndQuery S}
    (hw : 64 ≤ w)
    (hFitGQ : Fits w gqAddr)
    (hProg : ProgAt p basePC (kiKindGuardCode gqAddr abortPC basePC))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (_hMemW : c.data.mem gqAddr < 2 ^ w)
    (hUnp : unpackWords w c.data.mem gqAddr len = BitCodec.encode kq)
    (hR0Fit : Fits w (c.data.regs regKiRem0)) (hR1Fit : Fits w (c.data.regs regKiRem1))
    (hTime : c.time + 9 ≤ maxTime) :
    let k : Fin 2 := keyIndQueryKind kq
    let rCur := if k = 0 then c.data.regs regKiRem0 else c.data.regs regKiRem1
    if rCur = 0 then
      ∃ c' : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = abortPC ∧
        c'.data.mem = c.data.mem ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ insert gqAddr c.touched ∧
        c'.time ≤ c.time + 7 ∧
        (∀ rg, rg ∉ ([regTmp1, regTmp2] : List _) → c'.data.regs rg = c.data.regs rg)
    else
      ∃ c' : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 11 ∧
        c'.data.mem = c.data.mem ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ insert gqAddr c.touched ∧
        c'.time ≤ c.time + 9 ∧
        c'.data.regs regKiRem0 = (if k = 0 then c.data.regs regKiRem0 - 1 else c.data.regs regKiRem0) ∧
        c'.data.regs regKiRem1 = (if k = 1 then c.data.regs regKiRem1 - 1 else c.data.regs regKiRem1) ∧
        (∀ rg, rg ∉ ([regTmp1, regTmp2, regKiRem0, regKiRem1] : List _) →
          c'.data.regs rg = c.data.regs rg) := by
  dsimp only
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hFit63 : Fits w 63 := by unfold Fits; omega
  have hFit23 : Fits w 23 := by unfold Fits; omega
  have hFitMask : Fits w (c.data.mem gqAddr &&& 63) := by
    unfold Fits; have : c.data.mem gqAddr &&& 63 ≤ 63 := Nat.and_le_right; omega
  let pre : RAMProgram (linkRegs rChain r_A) :=
    [.const regTmp1 gqAddr, .load regTmp1 regTmp1, .const regTmp2 63,
     .bin .and regTmp1 regTmp1 regTmp2, .const regTmp2 23]
  have hP5 : ProgAt p basePC pre := fun i hi => by
    have := hProg i (by simp [pre, kiKindGuardCode] at hi ⊢; omega)
    rcases i with _ | _ | _ | _ | _ | i <;> first | exact this | (simp [pre] at hi; omega)
  have hOK5 : straightRunOK w pre c := by
    simp only [pre, straightRunOK, straightStepOK, straightCfgStep, RAMData.set, RAMBinOp.eval,
      Function.update_self, Function.update_of_ne (reg_ne_of_val (by kic_reg_val) : (regTmp1 : Fin _) ≠ regTmp2)]
    exact ⟨hFitGQ, trivial, hFit63, hFitMask, hFit23, trivial⟩
  have d5 := straightCfgRun_dnq (w := w) (maxTime := maxTime) pre c hP5 hpc (by simp [pre]; omega) hOK5
  let c₅ := straightCfgRun pre c
  have hpc5 : c₅.pc = basePC + 5 := by rw [straightRunOK_pc pre c hOK5, hpc]; rfl
  have ht5 : c₅.time = c.time + 5 := by rw [straightRunOK_time pre c hOK5]; rfl
  have hm5 : c₅.data.mem = c.data.mem := straightCfgRun_mem pre c (by simp [pre, instrNoStore])
  have hq5 : c₅.queries = c.queries := straightCfgRun_queries pre c
  have hTc5 : c₅.touched ⊆ insert gqAddr c.touched := by
    simp [c₅, pre, straightCfgRun, straightCfgStep, RAMData.set]
  have hFr5 : ∀ rg : Fin (linkRegs rChain r_A), rg ∉ ([regTmp1, regTmp2] : List _) → c₅.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightCfgRun_reg_frame pre c rg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      simp [pre, writtenRegs, instrWrittenRegs, hrg])
  have hC5T1 : c₅.data.regs regTmp1 = c.data.mem gqAddr &&& 63 := by
    simp [c₅, pre, straightCfgRun, straightCfgStep, RAMData.set, RAMBinOp.eval,
      Function.update_of_ne (reg_ne_of_val (by kic_reg_val) : (regTmp1 : Fin _) ≠ regTmp2)]
  have hC5T2 : c₅.data.regs regTmp2 = 23 := by simp [c₅, pre, straightCfgRun, straightCfgStep, RAMData.set]
  have hC5Z : c₅.data.regs regZero = 0 := (hFr5 regZero (reg_not_mem_of_val (by kic_reg_val))).trans hZero
  have hC5O : c₅.data.regs regOne = 1 := (hFr5 regOne (reg_not_mem_of_val (by kic_reg_val))).trans hOne
  have hC5R0 : c₅.data.regs regKiRem0 = c.data.regs regKiRem0 := hFr5 regKiRem0 (reg_not_mem_of_val (by kic_reg_val))
  have hC5R1 : c₅.data.regs regKiRem1 = c.data.regs regKiRem1 := hFr5 regKiRem1 (reg_not_mem_of_val (by kic_reg_val))
  have hTag := kiKeyIndRoTag_iff (by omega : 6 ≤ w) hUnp
  rcases hK : keyIndQueryKind kq with ⟨kv, hkv⟩
  have hKvOr : kv = 0 ∨ kv = 1 := by omega
  rcases hKvOr with rfl | rfl
  · have hK0 : keyIndQueryKind kq = 0 := by rw [hK]; rfl
    have hNe23 : c.data.mem gqAddr &&& 63 ≠ 23 := fun hEq => absurd (hK0 ▸ hTag.1 hEq) (by decide)
    simp only [show (⟨0, hkv⟩ : Fin 2) = 0 from rfl, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide]
    let c₆ : RAMCfg (linkRegs rChain r_A) := ⟨basePC + 6, c₅.data, c₅.time + 1, c₅.queries, c₅.touched⟩
    have d6 : DetNonQuery w p maxTime c₅ c₆ := by
      simpa [c₆, hpc5] using dnq_branch_eq_false (w := w) (maxTime := maxTime) c₅
        (by rw [hpc5]; simpa [kiKindGuardCode] using hProg 5 (by simp [kiKindGuardCode])) (by rw [hC5T1, hC5T2]; exact hNe23) (by omega)
    have hP0 : ProgAt p (basePC + 6) [.branch (.eq regKiRem0 regZero) abortPC, .bin .sub regKiRem0 regKiRem0 regOne, .jump (basePC + 11)] :=
      fun i hi => by
        have := hProg (6 + i) (by simp [kiKindGuardCode] at hi ⊢; omega)
        rw [Nat.add_assoc]; rcases i with _ | _ | _ | i <;> first | exact this | (simp at hi; omega)
    have hDec := capDecJump_dnq (w := w) (maxTime := maxTime) regKiRem0 regZero regOne c₆ hP0 rfl hC5Z hC5O
      (by change Fits w (c₅.data.regs regKiRem0 - 1); rw [hC5R0]; unfold Fits at hR0Fit ⊢; omega) (by dsimp [c₆]; omega)
    change (if c₅.data.regs regKiRem0 = 0 then _ else _) at hDec; rw [hC5R0] at hDec
    split_ifs with hr0
    · simp only [hr0, ↓reduceIte] at hDec
      exact ⟨_, ((d5.trans d6).trans hDec).ramExec_eq (spec := spec), rfl, hm5, hq5, hTc5, by dsimp [c₆]; omega, hFr5⟩
    · simp only [hr0, ↓reduceIte] at hDec
      refine ⟨_, ((d5.trans d6).trans hDec).ramExec_eq (spec := spec), rfl, hm5, hq5, hTc5, by dsimp [c₆]; omega,
        by simp [c₆, RAMData.set],
        by simp [c₆, RAMData.set, Function.update_of_ne (reg_ne_of_val (by kic_reg_val) : (regKiRem1 : Fin _) ≠ regKiRem0), hC5R1],
        fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
                         simp [c₆, RAMData.set, Function.update_of_ne hrg.2.2.1]; exact hFr5 rg (by simp [hrg])⟩
  · have hK1 : keyIndQueryKind kq = 1 := by rw [hK]; rfl
    have hEq23 : c.data.mem gqAddr &&& 63 = 23 := hTag.2 hK1
    simp only [show (⟨1, hkv⟩ : Fin 2) = 1 from rfl, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    let c₆ : RAMCfg (linkRegs rChain r_A) := ⟨basePC + 9, c₅.data, c₅.time + 1, c₅.queries, c₅.touched⟩
    have d6 : DetNonQuery w p maxTime c₅ c₆ :=
      dnq_branch_eq_true c₅ (by rw [hpc5]; simpa [kiKindGuardCode] using hProg 5 (by simp [kiKindGuardCode])) (by rw [hC5T1, hC5T2]; exact hEq23) (by omega)
    have hP1 : ProgAt p (basePC + 9) [.branch (.eq regKiRem1 regZero) abortPC, .bin .sub regKiRem1 regKiRem1 regOne] :=
      fun i hi => by
        have := hProg (9 + i) (by simp [kiKindGuardCode] at hi ⊢; omega)
        rw [Nat.add_assoc]; rcases i with _ | _ | i <;> first | exact this | (simp at hi)
    have hDec := capDecFall_dnq (w := w) (maxTime := maxTime) regKiRem1 regZero regOne c₆ hP1 rfl hC5Z hC5O
      (by change Fits w (c₅.data.regs regKiRem1 - 1); rw [hC5R1]; unfold Fits at hR1Fit ⊢; omega) (by dsimp [c₆]; omega)
    change (if c₅.data.regs regKiRem1 = 0 then _ else _) at hDec; rw [hC5R1] at hDec
    split_ifs with hr1
    · simp only [hr1, ↓reduceIte] at hDec
      exact ⟨_, ((d5.trans d6).trans hDec).ramExec_eq (spec := spec), rfl, hm5, hq5, hTc5, by dsimp [c₆]; omega, hFr5⟩
    · simp only [hr1, ↓reduceIte] at hDec
      refine ⟨_, ((d5.trans d6).trans hDec).ramExec_eq (spec := spec), rfl, hm5, hq5, hTc5, by dsimp [c₆]; omega,
        by simp [c₆, RAMData.set, Function.update_of_ne (reg_ne_of_val (by kic_reg_val) : (regKiRem0 : Fin _) ≠ regKiRem1), hC5R0],
        by simp [c₆, RAMData.set],
        fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
                         simp [c₆, RAMData.set, Function.update_of_ne hrg.2.2.2]; exact hFr5 rg (by simp [hrg])⟩

/-! ### 4×-Unrolled `fastShiftLeft1Code` (`8.5` steps/word) & `fastShiftRight1Code` (`8.5` steps/word) -/

/-- `8`-instruction single-word step of `fastShiftLeft1Code` (using precomputed `regKiMask = 2^(w-1)-1`
and `regKiWSub1 = w - 1`). -/
@[expose] def fastShl1Step {r_A : ℕ} : RAMProgram (linkRegs rChain r_A) :=
  [ .load regTmp1 regAPtr,
    .bin .and regTmp2 regTmp1 regKiMask,
    .bin .shiftLeft regTmp2 regTmp2 regOne,
    .bin .or regTmp2 regTmp2 regPaused,
    .store regCur regTmp2,
    .bin .shiftRight regPaused regTmp1 regKiWSub1,
    .bin .add regAPtr regAPtr regOne,
    .bin .add regCur regCur regOne ]

@[simp] theorem fastShl1Step_length {r_A : ℕ} :
    (fastShl1Step (r_A := r_A)).length = 8 := rfl

/-- `81`-instruction 4×-unrolled 1-bit left-shift gadget (`tagBit = false`) specialized for
`R_ki` primitive queries: saves `regAOut` in `regKiSaveOut`, shifts `(regAPtr, regALen)` into
`dstBase` (`hubBuf1Addr w`), increments `regALen` by `1`, and executes in
`≤ 8.5 * nw_q + 15` steps (`2 * steps ≤ 17 * wordsFor w srcLen + 30`, with `0` extra steps when
`srcLen % w > 0`!). -/
@[expose] def fastShiftLeft1Code {r_A : ℕ} (dstBase basePC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  let loopPC := basePC + 7
  let remPC  := loopPC + 34
  let tailPC := remPC + 27
  let storePC := tailPC + 8
  -- Setup (7 instrs: `basePC + 0 .. 6`)
  [ .copy regKiSaveOut regAOut,
    .const regCur dstBase,
    .const regPaused 0,
    .bin .div regSrcB regALen regW,
    .bin .and regTmp3 regSrcB regKi3,
    .bin .sub regSrcB regSrcB regTmp3,
    .bin .add regSrcB regAPtr regSrcB ] ++
  -- 4-word unrolled loop (34 instrs: `loopPC + 0 .. 33`)
  [ .branch (.eq regAPtr regSrcB) remPC ] ++
  fastShl1Step ++ fastShl1Step ++ fastShl1Step ++ fastShl1Step ++
  [ .jump loopPC ] ++
  -- Inline remainder `0..3` words (27 instrs: `remPC + 0 .. 26`)
  [ .branch (.eq regTmp3 regZero) tailPC ] ++
  fastShl1Step ++
  [ .branch (.eq regTmp3 regOne) tailPC ] ++
  fastShl1Step ++
  [ .branch (.lt regTmp3 regKi3) tailPC ] ++
  fastShl1Step ++
  -- Tail (`srcLen % w`) + `regALen := regALen + 1` (10 instrs: `tailPC + 0 .. 9`)
  [ .bin .mod regTmp2 regALen regW,
    .branch (.eq regTmp2 regZero) storePC,
    .load regTmp1 regAPtr,
    .bin .shiftLeft regTmp2 regOne regTmp2,
    .bin .sub regTmp2 regTmp2 regOne,
    .bin .and regTmp1 regTmp1 regTmp2,
    .bin .shiftLeft regTmp1 regTmp1 regOne,
    .bin .or regPaused regTmp1 regPaused,
    .store regCur regPaused,
    .bin .add regALen regALen regOne ]

@[simp] theorem fastShiftLeft1Code_length {r_A : ℕ} (dstBase basePC : ℕ) :
    (fastShiftLeft1Code (r_A := r_A) dstBase basePC).length = 78 := by
  simp [fastShiftLeft1Code, fastShl1Step]

private theorem progAt_append {r a : ℕ} {p l₁ l₂ : RAMProgram r}
    (h₁ : ProgAt p a l₁) (h₂ : ProgAt p (a + l₁.length) l₂) :
    ProgAt p a (l₁ ++ l₂) := by
  intro i hi
  by_cases hlt : i < l₁.length
  · rw [List.getElem_append_left hlt]; exact h₁ i hlt
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
    have hEq : a + l₁.length + (i - l₁.length) = a + i := by omega
    rw [← hEq]
    exact h₂ (i - l₁.length) (by rw [List.length_append] at hi; omega)

theorem fastShiftLeft1Code_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (dstBase basePC : ℕ)
    (hLoop : tgtOK (basePC + 7)) (hRem : tgtOK (basePC + 41))
    (hTail : tgtOK (basePC + 68)) (hStore : tgtOK (basePC + 76)) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (fastShiftLeft1Code dstBase basePC) := by
  have hStep : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      fastShl1Step := by
    have p10 : isProtectedCapReg (regAPtr (r_R := rChain) (r_A := r_A)) = false := rfl
    have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
    have p17 : isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A)) = false := rfl
    have p19 : isProtectedCapReg (regCur  (r_R := rChain) (r_A := r_A)) = false := rfl
    have p21 : isProtectedCapReg (regPaused (r_R := rChain) (r_A := r_A)) = false := rfl
    simp [fastShl1Step, ProgAllowed, InstrAllowed, p10, p16, p17, p19, p21]
  have p11 : isProtectedCapReg (regALen (r_R := rChain) (r_A := r_A)) = false := rfl
  have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
  have p17 : isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A)) = false := rfl
  have p18 : isProtectedCapReg (regTmp3 (r_R := rChain) (r_A := r_A)) = false := rfl
  have p19 : isProtectedCapReg (regCur  (r_R := rChain) (r_A := r_A)) = false := rfl
  have p20 : isProtectedCapReg (regSrcB (r_R := rChain) (r_A := r_A)) = false := rfl
  have p21 : isProtectedCapReg (regPaused (r_R := rChain) (r_A := r_A)) = false := rfl
  have pSO : isProtectedCapReg (regKiSaveOut (r_A := r_A)) = false := rfl
  have hRem' : tgtOK (basePC + 7 + 34) := by simpa [Nat.add_assoc] using hRem
  have hTail' : tgtOK (basePC + 7 + 34 + 27) := by simpa [Nat.add_assoc] using hTail
  have hStore' : tgtOK (basePC + 7 + 34 + 27 + 8) := by simpa [Nat.add_assoc] using hStore
  unfold fastShiftLeft1Code
  repeat' apply progAllowed_append
  · simp [ProgAllowed, InstrAllowed, p18, p19, p20, p21, pSO]
  · simp [ProgAllowed, InstrAllowed, hRem']
  · exact hStep
  · exact hStep
  · exact hStep
  · exact hStep
  · simp [ProgAllowed, InstrAllowed, hLoop]
  · simp [ProgAllowed, InstrAllowed, hTail']
  · exact hStep
  · simp [ProgAllowed, InstrAllowed, hTail']
  · exact hStep
  · simp [ProgAllowed, InstrAllowed, hTail']
  · exact hStep
  · simp [ProgAllowed, InstrAllowed, p11, p16, p17, p21, hStore']

theorem fastShiftLeft1Code_progSmallC {r_A dstBase basePC : ℕ}
    (hDst : dstBase < immCapC) (hPC : basePC + 78 < immCapC) :
    ProgSmallC (fastShiftLeft1Code (r_A := r_A) dstBase basePC) := by
  have hStep : ProgSmallC (fastShl1Step (r_A := r_A)) := by
    simp [fastShl1Step, ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain,
      regKiMask, regKiWSub1]
  have h0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  unfold fastShiftLeft1Code
  repeat' apply progSmallC_append
  all_goals first
    | exact hStep
    | (simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSaveOut, regKi3,
        hDst, h0, show basePC + 7 < immCapC by omega,
        show basePC + 7 + 34 < immCapC by omega,
        show basePC + 7 + 34 + 27 < immCapC by omega,
        show basePC + 7 + 34 + 27 + 8 < immCapC by omega])

theorem bitsToNat_ofFn_testBit_ki :
    ∀ (m v : ℕ), bitsToNat (List.ofFn fun j : Fin m => v.testBit j.val) = v % 2 ^ m
  | 0, v => by simp [bitsToNat, Nat.mod_one]
  | m + 1, v => by
      rw [List.ofFn_succ, bitsToNat, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
      have ih := bitsToNat_ofFn_testBit_ki m (v / 2)
      have hfn : (List.ofFn fun i : Fin m => v.testBit i.succ.val) =
          (List.ofFn fun j : Fin m => (v / 2).testBit j.val) := by
        refine List.ext_getElem (by simp) fun j _ _ => ?_
        simp [Nat.testBit_succ]
      rw [hfn, ih]
      have h0 : (if v.testBit (0 : Fin (m + 1)).val then 1 else 0) = v % 2 := by
        simp only [Fin.val_zero, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]
      rw [h0]
      have hr0 : v % 2 < 2 := Nat.mod_lt v (by decide)
      have hr1 : (v / 2) % 2 ^ m < 2 ^ m := Nat.mod_lt (v / 2) (by positivity)
      have heq : v = (v % 2 + 2 * ((v / 2) % 2 ^ m)) + (2 * 2 ^ m) * ((v / 2) / 2 ^ m) := by
        calc v = 2 * (v / 2) + v % 2 := (Nat.div_add_mod v 2).symm
        _ = 2 * (2 ^ m * ((v / 2) / 2 ^ m) + (v / 2) % 2 ^ m) + v % 2 := by
              rw [Nat.div_add_mod (v / 2) (2 ^ m)]
        _ = (v % 2 + 2 * ((v / 2) % 2 ^ m)) + (2 * 2 ^ m) * ((v / 2) / 2 ^ m) := by ring
      conv_rhs =>
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem shift1_or_carry_ki (lo : ℕ) (b : Bool) :
    (lo <<< 1) ||| (if b then 1 else 0) = (if b then 1 else 0) + 2 * lo := by
  cases b
  · simp [Nat.shiftLeft_eq, Nat.mul_comm]
  · simp only [↓reduceIte]
    have h := Nat.shiftLeft_add_eq_or_of_lt (a := lo) (b := 1) (by decide : 1 < 2 ^ 1)
    rw [← h, Nat.shiftLeft_eq, Nat.pow_one]
    omega

private theorem shr_pred_eq_msb_ki {w v : ℕ} (hw : 1 ≤ w) (hv : v < 2 ^ w) :
    v >>> (w - 1) = if v.testBit (w - 1) then 1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ w = 2 ^ (w - 1) * 2 := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega, Nat.pow_succ]
  have hq : v / 2 ^ (w - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
  have htb : v.testBit (w - 1) = ((v / 2 ^ (w - 1)) % 2 != 0) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rw [htb]
  rcases hd : v / 2 ^ (w - 1) with _ | _ | k
  · simp
  · simp
  · omega

private def kiShlWord (w : ℕ) (m0 : ℕ → ℕ) (srcBase srcLen k : ℕ) : ℕ :=
  bitsToNat (((false :: unpackWords w m0 srcBase srcLen).drop (k * w)).take w)

private theorem packBits_cons_false_ofFn {w : ℕ} (hw : 1 ≤ w) (m0 : ℕ → ℕ) (srcBase srcLen : ℕ) :
    packBits w (false :: unpackWords w m0 srcBase srcLen) =
      List.ofFn fun k : Fin (srcLen / w + 1) => kiShlWord w m0 srcBase srcLen k.val := by
  have hw0 : 0 < w := by omega
  let bs := unpackWords w m0 srcBase srcLen
  have hbs : bs.length = srcLen := unpackWords_length hw0 m0 srcBase srcLen
  have hlen : (packBits w (false :: bs)).length = srcLen / w + 1 := by
    rw [packBits_length hw0, List.length_cons, hbs, wordsFor_succ hw0]
  refine List.ext_getElem (by rw [hlen, List.length_ofFn]) fun k h1 _ => ?_
  rw [packBits_getElem (false :: bs) k h1, List.getElem_ofFn]
  rfl

private theorem kiShlWord_full {w : ℕ} (hw : 2 ≤ w) (m0 : ℕ → ℕ) (srcBase srcLen : ℕ)
    {k : ℕ} (hk : k < srcLen / w) :
    let cBit : Bool := if k = 0 then false else (m0 (srcBase + (k - 1))).testBit (w - 1)
    let v := m0 (srcBase + k)
    kiShlWord w m0 srcBase srcLen k =
      (((v &&& (2 ^ (w - 1) - 1)) <<< 1) ||| (if cBit then 1 else 0)) := by
  dsimp only
  have hw0 : 0 < w := by omega
  let bs := unpackWords w m0 srcBase srcLen
  have hbs : bs.length = srcLen := unpackWords_length hw0 m0 srcBase srcLen
  let cBit : Bool := if k = 0 then false else (m0 (srcBase + (k - 1))).testBit (w - 1)
  have hkw_le : k * w + w ≤ srcLen := by
    have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at this
    have hle := Nat.div_mul_le_self srcLen w
    omega
  have hslice : ((false :: bs).drop (k * w)).take w =
      cBit :: List.ofFn (fun j : Fin (w - 1) => (m0 (srcBase + k)).testBit j.val) := by
    have hlenL : (((false :: bs).drop (k * w)).take w).length = w := by
      rw [List.length_take, List.length_drop, List.length_cons, hbs]; omega
    have hlenR : (cBit :: List.ofFn (fun j : Fin (w - 1) => (m0 (srcBase + k)).testBit j.val)).length = w := by
      simp; omega
    refine List.ext_getElem (hlenL.trans hlenR.symm) fun i hi1 _ => ?_
    rw [List.getElem_take, List.getElem_drop]
    cases i with
    | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        cases k with
        | zero => simp [cBit]
        | succ k' =>
            have hidx : k' * w + (w - 1) < srcLen := by rw [Nat.succ_mul] at hkw_le; omega
            have hpos : (k' + 1) * w = (k' * w + (w - 1)) + 1 := by rw [Nat.succ_mul]; omega
            simp only [hpos, List.getElem_cons_succ, cBit, Nat.succ_ne_zero, ↓reduceIte,
              Nat.add_sub_cancel]
            have hget := unpackWords_getElem hw0 m0 srcBase srcLen (k' * w + (w - 1)) hidx
            have hdiv : (k' * w + (w - 1)) / w = k' := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
            have hmod : (k' * w + (w - 1)) % w = w - 1 := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [hdiv, hmod] at hget
            exact hget
    | succ j =>
        have hj : j < w - 1 := by rw [hlenL] at hi1; omega
        have hidx : k * w + j < srcLen := by omega
        have hpos : k * w + (j + 1) = (k * w + j) + 1 := by omega
        simp only [hpos, List.getElem_cons_succ, List.getElem_ofFn]
        have hget := unpackWords_getElem hw0 m0 srcBase srcLen (k * w + j) hidx
        have hdiv : (k * w + j) / w = k := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hmod : (k * w + j) % w = j := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hdiv, hmod] at hget
        exact hget
  change bitsToNat (((false :: bs).drop (k * w)).take w) = _
  rw [hslice, bitsToNat, bitsToNat_ofFn_testBit_ki, ← Nat.and_two_pow_sub_one_eq_mod,
    shift1_or_carry_ki]

private theorem kiShlWord_tail {w : ℕ} (hw : 2 ≤ w) (m0 : ℕ → ℕ) (srcBase srcLen : ℕ) :
    let q := srcLen / w
    let rem := srcLen % w
    let cBit : Bool := if q = 0 then false else (m0 (srcBase + (q - 1))).testBit (w - 1)
    kiShlWord w m0 srcBase srcLen q =
      if rem = 0 then (if cBit then 1 else 0)
      else (((m0 (srcBase + q) &&& (2 ^ rem - 1)) <<< 1) ||| (if cBit then 1 else 0)) := by
  dsimp only
  have hw0 : 0 < w := by omega
  let bs := unpackWords w m0 srcBase srcLen
  have hbs : bs.length = srcLen := unpackWords_length hw0 m0 srcBase srcLen
  let q := srcLen / w
  let rem := srcLen % w
  have hdm : w * q + rem = srcLen := Nat.div_add_mod srcLen w
  have hrem_lt : rem < w := Nat.mod_lt srcLen hw0
  let cBit : Bool := if q = 0 then false else (m0 (srcBase + (q - 1))).testBit (w - 1)
  have hslice : ((false :: bs).drop (q * w)).take w =
      cBit :: List.ofFn (fun j : Fin rem => (m0 (srcBase + q)).testBit j.val) := by
    have hlen_drop : ((false :: bs).drop (q * w)).length = rem + 1 := by
      rw [List.length_drop, List.length_cons, hbs, Nat.mul_comm q w]; omega
    rw [List.take_of_length_le (by rw [hlen_drop]; omega)]
    have hlenR : (cBit :: List.ofFn (fun j : Fin rem => (m0 (srcBase + q)).testBit j.val)).length =
        rem + 1 := by simp
    refine List.ext_getElem (hlen_drop.trans hlenR.symm) fun i hi1 _ => ?_
    rw [List.getElem_drop]
    cases i with
    | zero =>
        simp only [Nat.add_zero]
        cases hq : srcLen / w with
        | zero => simp [cBit, q, hq]
        | succ k' =>
            have hidx : k' * w + (w - 1) < srcLen := by
              dsimp [q] at hdm; rw [hq, Nat.mul_succ] at hdm; rw [Nat.mul_comm]; omega
            have hpos : (k' + 1) * w = (k' * w + (w - 1)) + 1 := by rw [Nat.succ_mul]; omega
            simp only [q, hq, hpos, List.getElem_cons_succ, List.getElem_cons_zero, cBit,
              Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have hget := unpackWords_getElem hw0 m0 srcBase srcLen (k' * w + (w - 1)) hidx
            have hdiv : (k' * w + (w - 1)) / w = k' := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
            have hmod : (k' * w + (w - 1)) % w = w - 1 := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [hdiv, hmod] at hget
            exact hget
    | succ j =>
        have hj : j < rem := by rw [hlen_drop] at hi1; omega
        have hidx : q * w + j < srcLen := by rw [Nat.mul_comm q w]; omega
        have hpos : q * w + (j + 1) = (q * w + j) + 1 := by omega
        simp only [hpos, List.getElem_cons_succ, List.getElem_ofFn]
        have hget := unpackWords_getElem hw0 m0 srcBase srcLen (q * w + j) hidx
        have hdiv : (q * w + j) / w = q := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have hmod : (q * w + j) % w = j := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hdiv, hmod] at hget
        exact hget
  change bitsToNat (((false :: bs).drop (q * w)).take w) = _
  rw [hslice, bitsToNat, bitsToNat_ofFn_testBit_ki]
  by_cases hr0 : srcLen % w = 0
  · have hrem0 : rem = 0 := hr0
    simp [hrem0, hr0, cBit, q, Nat.mod_one]
  · simp only [hr0, ↓reduceIte]
    change (if cBit then 1 else 0) + 2 * (m0 (srcBase + q) % 2 ^ rem) =
      ((m0 (srcBase + q) &&& (2 ^ rem - 1)) <<< 1) ||| (if cBit then 1 else 0)
    rw [← Nat.and_two_pow_sub_one_eq_mod, shift1_or_carry_ki]

private theorem fastShl1Step_dnq
    {r_A w maxTime stepPC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hw : 2 ≤ w) (hProg : ProgAt p stepPC fastShl1Step)
    (m0 : ℕ → ℕ) (srcBase srcLen dstBase : ℕ) (t0 : Finset ℕ)
    (hDisj : srcBase + wordsFor w srcLen ≤ dstBase ∨ dstBase + (srcLen / w + 1) ≤ srcBase)
    (hWordsFit : ∀ j < wordsFor w srcLen, m0 (srcBase + j) < 2 ^ w)
    (hFitSrcEnd : Fits w (srcBase + wordsFor w srcLen))
    (hFitDstEnd : Fits w (dstBase + (srcLen / w + 1)))
    {k : ℕ} (hk : k < srcLen / w) (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = stepPC) (hOne : c.data.regs regOne = 1)
    (hMask : c.data.regs regKiMask = 2 ^ (w - 1) - 1) (hW1 : c.data.regs regKiWSub1 = w - 1)
    (hAP : c.data.regs regAPtr = srcBase + k) (hCur : c.data.regs regCur = dstBase + k)
    (hCarry : c.data.regs regPaused = (if (if k = 0 then false else (m0 (srcBase + (k - 1))).testBit (w - 1)) then 1 else 0))
    (hMem : c.data.mem = writeWords m0 dstBase ((List.range k).map (kiShlWord w m0 srcBase srcLen)))
    (hTc : c.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪ Finset.Ico dstBase (dstBase + (srcLen / w + 1)))
    (hTime : c.time + 8 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      DetNonQuery w p maxTime c c' ∧ c'.pc = stepPC + 8 ∧
      c'.data.regs regAPtr = srcBase + (k + 1) ∧ c'.data.regs regCur = dstBase + (k + 1) ∧
      c'.data.regs regPaused = (if (m0 (srcBase + k)).testBit (w - 1) then 1 else 0) ∧
      c'.data.mem = writeWords m0 dstBase ((List.range (k + 1)).map (kiShlWord w m0 srcBase srcLen)) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪ Finset.Ico dstBase (dstBase + (srcLen / w + 1)) ∧
      c'.time ≤ c.time + 8 ∧
      ∀ rg : Fin (linkRegs rChain r_A), rg ∉ ([regAPtr, regCur, regPaused, regTmp1, regTmp2] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by omega
  have hk_wf : k < wordsFor w srcLen := by
    have h1 := wordsFor_gt_div_of_lt hw0 (show k * w < srcLen by
      have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hk); rw [Nat.succ_mul] at this
      have := Nat.div_mul_le_self srcLen w; omega)
    rwa [Nat.mul_div_cancel k hw0] at h1
  let v := m0 (srcBase + k)
  have hv_lt : v < 2 ^ w := hWordsFit k hk_wf
  have hReadSrc : c.data.mem (srcBase + k) = v := by
    rw [hMem, writeWords_out]; rw [List.length_map, List.length_range]; rcases hDisj with hd | hd <;> [left; right] <;> omega
  have hpow_lt : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpow2 : 2 ^ w = 2 * 2 ^ (w - 1) := by conv_lhs => rw [show w = (w - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  let lo := v &&& (2 ^ (w - 1) - 1)
  have hlo_lt : lo < 2 ^ (w - 1) := by dsimp [lo]; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt v (by positivity)
  have hFitLo2 : Fits w (lo <<< 1) := by unfold Fits; rw [Nat.shiftLeft_eq, Nat.pow_one]; omega
  let outW := (lo <<< 1) ||| (if (if k = 0 then false else (m0 (srcBase + (k - 1))).testBit (w - 1)) then 1 else 0)
  have houtW_eq : outW = kiShlWord w m0 srcBase srcLen k := (kiShlWord_full hw m0 srcBase srcLen hk).symm
  have hFitOutW : Fits w outW := by
    rw [houtW_eq]; exact lt_of_lt_of_le (bitsToNat_lt_two_pow _) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
  have hnextCarry_eq : v >>> (w - 1) = if v.testBit (w - 1) then 1 else 0 := shr_pred_eq_msb_ki (by omega) hv_lt
  have hFitNextCarry : Fits w (v >>> (w - 1)) := by
    unfold Fits; rw [hnextCarry_eq]; split <;> [exact Nat.one_lt_two_pow (by omega); exact Nat.two_pow_pos w]
  have hOK : straightRunOK w fastShl1Step c := by
    kic_simp_regs [fastShl1Step, hAP, hReadSrc, hMask, hOne, hCarry, hCur, hW1]
    exact ⟨trivial, lt_trans hlo_lt hpow_lt, hFitLo2, hFitOutW, trivial, hFitNextCarry,
      by unfold Fits at hFitSrcEnd ⊢; omega, by unfold Fits at hFitDstEnd ⊢; omega, trivial⟩
  refine ⟨straightCfgRun fastShl1Step c,
    straightCfgRun_dnq (w := w) (maxTime := maxTime) fastShl1Step c hProg hpc (by simp [fastShl1Step]; omega) hOK,
    by rw [straightRunOK_pc fastShl1Step c hOK, hpc]; rfl,
    by kic_simp_regs [fastShl1Step, hAP, hOne, Nat.add_assoc],
    by kic_simp_regs [fastShl1Step, hCur, hOne, Nat.add_assoc],
    by kic_simp_regs [fastShl1Step, hAP, hReadSrc, hW1, hnextCarry_eq, v],
    by kic_simp_regs [fastShl1Step, hAP, hReadSrc, hMask, hOne, hCarry, hCur]
       rw [hMem]; exact (congrArg (Function.update _ _) houtW_eq).trans (writeWords_range_succ m0 dstBase k (kiShlWord w m0 srcBase srcLen)),
    straightCfgRun_queries fastShl1Step c,
    fun x hx => by
      kic_simp_regs_at hx [fastShl1Step, hAP, hCur, Finset.mem_insert]
      rcases hx with rfl | rfl | hx
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
      · exact hTc hx,
    by rw [straightRunOK_time fastShl1Step c hOK]; simp [fastShl1Step],
    fun rg hrg => straightCfgRun_reg_frame fastShl1Step c rg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      simp [fastShl1Step, writtenRegs, instrWrittenRegs, hrg])⟩

/-- **Complete execution spec of `fastShiftLeft1Code`:** saves `regAOut` into `regKiSaveOut`,
writes `packBits w (false :: bs)` into `dstBase`, increments `regALen` by `1`, in
`2 * Δt ≤ 17 * wordsFor w srcLen + 36` steps (`≤ 8.5 * nw + 18` steps!). -/
theorem fastShiftLeft1Code_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime dstBase basePC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hw : 64 ≤ w)
    (hProg : ProgAt p basePC (fastShiftLeft1Code dstBase basePC))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hKi3 : c.data.regs regKi3 = 3)
    (hMask : c.data.regs regKiMask = 2 ^ (w - 1) - 1)
    (hW1 : c.data.regs regKiWSub1 = w - 1)
    (hFitLen1 : Fits w (c.data.regs regALen + 1))
    (hWordsFit : ∀ j < wordsFor w (c.data.regs regALen), c.data.mem (c.data.regs regAPtr + j) < 2 ^ w)
    (hDisj : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ dstBase ∨
      dstBase + (c.data.regs regALen / w + 1) ≤ c.data.regs regAPtr)
    (hFitSrc : Fits w (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)))
    (hFitDst : Fits w (dstBase + (c.data.regs regALen / w + 1)))
    (hTime : 2 * c.time + 17 * wordsFor w (c.data.regs regALen) + 36 ≤ 2 * maxTime) :
    let srcBase := c.data.regs regAPtr
    let srcLen := c.data.regs regALen
    let bs := unpackWords w c.data.mem srcBase srcLen
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 78 ∧
      c'.data.regs regKiSaveOut = c.data.regs regAOut ∧
      c'.data.regs regALen = srcLen + 1 ∧
      c'.data.mem = writeWords c.data.mem dstBase (packBits w (false :: bs)) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
        Finset.Ico dstBase (dstBase + (srcLen / w + 1)) ∧
      2 * c'.time ≤ 2 * c.time + 17 * wordsFor w srcLen + 36 ∧
      ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regKiSaveOut, regAPtr, regALen, regCur, regPaused, regSrcB, regTmp1, regTmp2,
          regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  dsimp only
  have hw0 : 0 < w := by omega
  have hw2 : 2 ≤ w := by omega
  set srcBase := c.data.regs regAPtr; set srcLen := c.data.regs regALen
  set q := srcLen / w; set rem4 := q % 4; set q4 := 4 * (q / 4)
  have hAnd3 : q &&& 3 = rem4 := by simpa [rem4] using Nat.and_two_pow_sub_one_eq_mod q 2
  have hqSub : q - rem4 = q4 := by dsimp [q4, rem4]; omega
  have hqLeWf : q ≤ wordsFor w srcLen := wordsFor_ge hw0 srcLen
  have hFitDst0 : Fits w dstBase := by unfold Fits at hFitDst ⊢; omega
  have hFitQ : Fits w q := by unfold Fits at hFitSrc ⊢; omega
  have hFitRem4 : Fits w rem4 := by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw; omega
  have hFitQ4 : Fits w q4 := by unfold Fits at hFitQ ⊢; omega
  have hFitEnd4 : Fits w (srcBase + q4) := by unfold Fits at hFitSrc ⊢; omega
  set loopPC := basePC + 7; set remPC := loopPC + 34; set tailPC := remPC + 27; set storePC := tailPC + 8
  unfold fastShiftLeft1Code at hProg
  obtain ⟨h09, hTail0⟩ := ProgAt.split_append hProg
  obtain ⟨h08, hRemS3_0⟩ := ProgAt.split_append h09
  obtain ⟨h07, hRemB2_0⟩ := ProgAt.split_append h08
  obtain ⟨h06, hRemS2_0⟩ := ProgAt.split_append h07
  obtain ⟨h05, hRemB1_0⟩ := ProgAt.split_append h06
  obtain ⟨h04, hRemS1_0⟩ := ProgAt.split_append h05
  obtain ⟨h03, hRemB0_0⟩ := ProgAt.split_append h04
  obtain ⟨h02, hLoopJ_0⟩ := ProgAt.split_append h03
  obtain ⟨h01d, hLoopS4_0⟩ := ProgAt.split_append h02
  obtain ⟨h01c, hLoopS3_0⟩ := ProgAt.split_append h01d
  obtain ⟨h01b, hLoopS2_0⟩ := ProgAt.split_append h01c
  obtain ⟨h01a, hLoopS1_0⟩ := ProgAt.split_append h01b
  obtain ⟨hSetup, hLoopB_0⟩ := ProgAt.split_append h01a
  have hLoopProg : ProgAt p loopPC
      ([.branch (.eq regAPtr regSrcB) remPC] ++ fastShl1Step ++ fastShl1Step ++ fastShl1Step ++ fastShl1Step ++ [.jump loopPC]) :=
    progAt_append (progAt_append (progAt_append (progAt_append (progAt_append
      (by simpa [loopPC, remPC, Nat.add_assoc] using hLoopB_0)
      (by simpa [loopPC, Nat.add_assoc] using hLoopS1_0))
      (by simpa [loopPC, fastShl1Step, Nat.add_assoc] using hLoopS2_0))
      (by simpa [loopPC, fastShl1Step, Nat.add_assoc] using hLoopS3_0))
      (by simpa [loopPC, fastShl1Step, Nat.add_assoc] using hLoopS4_0))
      (by simpa [loopPC, fastShl1Step, Nat.add_assoc] using hLoopJ_0)
  have hTail : ProgAt p tailPC
      [.bin .mod regTmp2 regALen regW, .branch (.eq regTmp2 regZero) storePC, .load regTmp1 regAPtr,
       .bin .shiftLeft regTmp2 regOne regTmp2, .bin .sub regTmp2 regTmp2 regOne, .bin .and regTmp1 regTmp1 regTmp2,
       .bin .shiftLeft regTmp1 regTmp1 regOne, .bin .or regPaused regTmp1 regPaused, .store regCur regPaused,
       .bin .add regALen regALen regOne] := by simpa [loopPC, remPC, tailPC, storePC, fastShl1Step, Nat.add_assoc] using hTail0
  -- 1. 7-instruction setup
  let setup : RAMProgram (linkRegs rChain r_A) :=
    [.copy regKiSaveOut regAOut, .const regCur dstBase, .const regPaused 0,
     .bin .div regSrcB regALen regW, .bin .and regTmp3 regSrcB regKi3,
     .bin .sub regSrcB regSrcB regTmp3, .bin .add regSrcB regAPtr regSrcB]
  have hOKS : straightRunOK w setup c := by
    kic_simp_regs [setup, hW, hKi3]
    exact ⟨trivial, hFitDst0, Nat.two_pow_pos w, hFitQ, by rw [hAnd3]; exact hFitRem4,
      by rw [hAnd3, hqSub]; exact hFitQ4, by rw [hAnd3, hqSub]; exact hFitEnd4, trivial⟩
  have dSetup := straightCfgRun_dnq (w := w) (maxTime := maxTime) setup c hSetup hpc (by simp [setup]; omega) hOKS
  let s7 := straightCfgRun setup c
  have hFrS7 : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regKiSaveOut, regCur, regPaused, regSrcB, regTmp3] : List _) → s7.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightCfgRun_reg_frame setup c rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; simp [setup, writtenRegs, instrWrittenRegs, hrg])
  -- 2. Unified invariant for 4× loop + 0..3 remainder
  let Inv : ℕ → RAMData (linkRegs rChain r_A) → ℕ → Finset ℕ → Prop := fun k d qs tc =>
    d.regs regAPtr = srcBase + k ∧ d.regs regCur = dstBase + k ∧
    d.regs regPaused = (if (if k = 0 then false else (c.data.mem (srcBase + (k - 1))).testBit (w - 1)) then 1 else 0) ∧
    d.mem = writeWords c.data.mem dstBase ((List.range k).map (kiShlWord w c.data.mem srcBase srcLen)) ∧
    qs = c.queries ∧ tc ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪ Finset.Ico dstBase (dstBase + (q + 1)) ∧
    (∀ rg, rg ∉ ([regAPtr, regCur, regPaused, regTmp1, regTmp2] : List _) → d.regs rg = s7.data.regs rg)
  have hStepInv : ∀ pc k (c₀ : RAMCfg (linkRegs rChain r_A)), k < q → ProgAt p pc fastShl1Step → c₀.pc = pc →
      Inv k c₀.data c₀.queries c₀.touched → c₀.time + 8 ≤ maxTime →
      ∃ c', DetNonQuery w p maxTime c₀ c' ∧ c'.pc = pc + 8 ∧ c'.time ≤ c₀.time + 8 ∧ Inv (k + 1) c'.data c'.queries c'.touched := by
    intro pc k c₀ hk hP hpc₀ ⟨hAP, hCur, hCar, hMem, hq₀, hTc₀, hFr₀⟩ hTm₀
    obtain ⟨c', d', hpc', hAP', hCur', hCar', hMem', hq', hTc', ht', hFr'⟩ :=
      fastShl1Step_dnq (maxTime := maxTime) hw2 hP c.data.mem srcBase srcLen dstBase c.touched hDisj hWordsFit hFitSrc hFitDst hk c₀ hpc₀
        ((hFr₀ _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFrS7 _ (reg_not_mem_of_val (by kic_reg_val))).trans hOne))
        ((hFr₀ _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFrS7 _ (reg_not_mem_of_val (by kic_reg_val))).trans hMask))
        ((hFr₀ _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFrS7 _ (reg_not_mem_of_val (by kic_reg_val))).trans hW1))
        hAP hCur hCar hMem hTc₀ hTm₀
    exact ⟨c', d', hpc', ht', hAP', hCur', by simpa using hCar', hMem', hq'.trans hq₀, hTc', fun rg hrg => (hFr' rg hrg).trans (hFr₀ rg hrg)⟩
  have hS7Inv : Inv 0 s7.data s7.queries s7.touched :=
    ⟨by simpa [srcBase] using hFrS7 regAPtr (reg_not_mem_of_val (by kic_reg_val)),
     by kic_simp_regs [s7, setup, Nat.add_zero], by kic_simp_regs [s7, setup, Bool.false_eq_true],
     by rw [straightCfgRun_mem setup c (by simp [setup, instrNoStore])]; simp [writeWords_nil],
     straightCfgRun_queries setup c,
     by rw [straightCfgRun_touched setup c (by simp [setup, instrNoMemOp])]; exact fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx),
     fun _ _ => rfl⟩
  have hS7SB : s7.data.regs regSrcB = srcBase + q4 := by
    dsimp only [q, srcLen] at hAnd3 hqSub; kic_simp_regs [s7, setup, srcBase, hW, hKi3, hAnd3, hqSub]
  have hS7T3 : s7.data.regs regTmp3 = rem4 := by
    dsimp only [q, srcLen] at hAnd3; kic_simp_regs [s7, setup, hW, hKi3, hAnd3]
  have hS7SO : s7.data.regs regKiSaveOut = c.data.regs regAOut := by kic_simp_regs [s7, setup]
  obtain ⟨cL, dL, hpcL, htL, hInvL⟩ := unroll4_loop_dnq (w := w) (maxTime := maxTime) (stepLen := 8) (q4 := q4)
    regAPtr regSrcB fastShl1Step fastShl1Step rfl rfl hLoopProg Inv
    (fun k d _ _ h => by rw [h.1, h.2.2.2.2.2.2 regSrcB (reg_not_mem_of_val (by kic_reg_val)), hS7SB]; omega)
    (fun pc k c₀ hk _ => hStepInv pc k c₀ (by omega)) (fun pc k c₀ hk _ => hStepInv pc k c₀ (by omega))
    (q / 4) 0 s7 (by omega) rfl (by rw [straightRunOK_pc setup c hOKS, hpc]; rfl) hS7Inv
    (by rw [straightRunOK_time setup c hOKS]; simp [setup]; omega)
  have hRemCases : rem4 = 0 ∨ rem4 = 1 ∨ rem4 = 2 ∨ rem4 = 3 := by have := Nat.mod_lt q (by decide : 0 < 4); omega
  obtain ⟨cR, dR, hpcR, htR, hInvR⟩ := unroll4_rem_dnq (w := w) (maxTime := maxTime) (oddPC := tailPC)
    (tailPC := tailPC) (stepLen := 8) (q4 := q4) (rem := rem4) (oddCost := 0)
    regTmp3 regZero regOne regKi3 fastShl1Step fastShl1Step
    (by simpa [loopPC, remPC, tailPC, fastShl1Step, Nat.add_assoc] using hRemB0_0)
    (by simpa [loopPC, remPC, fastShl1Step, Nat.add_assoc] using hRemS1_0)
    (by simpa [loopPC, remPC, tailPC, fastShl1Step, Nat.add_assoc] using hRemB1_0)
    (by simpa [loopPC, remPC, fastShl1Step, Nat.add_assoc] using hRemS2_0)
    (by simpa [loopPC, remPC, tailPC, fastShl1Step, Nat.add_assoc] using hRemB2_0)
    (by simpa [loopPC, remPC, fastShl1Step, Nat.add_assoc] using hRemS3_0)
    Inv Inv (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ h => ⟨(h.2.2.2.2.2.2 _ (reg_not_mem_of_val (by kic_reg_val))).trans hS7T3,
      (h.2.2.2.2.2.2 _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFrS7 _ (reg_not_mem_of_val (by kic_reg_val))).trans hZero),
      (h.2.2.2.2.2.2 _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFrS7 _ (reg_not_mem_of_val (by kic_reg_val))).trans hOne),
      (h.2.2.2.2.2.2 _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFrS7 _ (reg_not_mem_of_val (by kic_reg_val))).trans hKi3)⟩)
    (fun pc k c₀ hk _ => hStepInv pc k c₀ (by omega)) (fun pc k c₀ hk _ => hStepInv pc k c₀ (by omega))
    (fun _ c₀ _ hpc₀ hI _ => ⟨c₀, .refl _, hpc₀.elim id (by dsimp [tailPC]; omega), by omega, hI⟩)
    (by dsimp [q4]; omega) (Nat.mod_lt q (by decide)) cL hpcL hInvL
    (by rw [straightRunOK_time setup c hOKS] at htL; simp [setup] at htL
        rcases hRemCases with h | h | h | h <;> simp [h] <;> omega)
  rw [show q4 + rem4 = q by omega] at hInvR
  obtain ⟨hAPR, hCurR, hCarR, hMemR, hqR, hTcR, hFrR⟩ := hInvR
  have htR_c : 2 * cR.time ≤ 2 * c.time + 17 * q + 20 := by
    rw [straightRunOK_time setup c hOKS] at htL; simp [setup] at htL
    rcases hRemCases with h | h | h | h <;> simp [h] at htR <;> omega
  -- 3. Tail (`srcLen % w`) + `regALen := srcLen + 1`
  have hCR_Z : cR.data.regs regZero = 0 := (hFrR _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFrS7 _ (reg_not_mem_of_val (by kic_reg_val))).trans hZero)
  have hCR_O : cR.data.regs regOne = 1 := (hFrR _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFrS7 _ (reg_not_mem_of_val (by kic_reg_val))).trans hOne)
  have hCR_W : cR.data.regs regW = w := (hFrR _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFrS7 _ (reg_not_mem_of_val (by kic_reg_val))).trans hW)
  have hCR_AL : cR.data.regs regALen = srcLen := (hFrR _ (reg_not_mem_of_val (by kic_reg_val))).trans (hFrS7 _ (reg_not_mem_of_val (by kic_reg_val)))
  have hCR_SO : cR.data.regs regKiSaveOut = c.data.regs regAOut := (hFrR _ (reg_not_mem_of_val (by kic_reg_val))).trans hS7SO
  let rem := srcLen % w
  have hrem_lt : rem < w := Nat.mod_lt srcLen hw0
  have hFitRem : Fits w rem := lt_trans hrem_lt Nat.lt_two_pow_self
  have hTailWord := kiShlWord_tail hw2 c.data.mem srcBase srcLen
  have hMemFinal : ∀ tailV, tailV = kiShlWord w c.data.mem srcBase srcLen q →
      Function.update cR.data.mem (dstBase + q) tailV =
        writeWords c.data.mem dstBase (packBits w (false :: unpackWords w c.data.mem srcBase srcLen)) := fun tailV hTV => by
    rw [hMemR, hTV, writeWords_range_succ, packBits_cons_false_ofFn (by omega)]
    congr 1; refine List.ext_getElem (by simp [q]) fun i _ _ => ?_
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  let t1 := RAMCfg.mk (tailPC + 1) (cR.data.set regTmp2 rem) (cR.time + 1) cR.queries cR.touched
  have ht1 : ramExec (spec := spec) w p maxTime cR = ramExec (spec := spec) w p maxTime t1 := by
    simpa [t1, hpcR] using exec_bin (spec := spec) cR (by rw [hpcR]; exact hTail 0 (by simp))
      (by simp [RAMBinOp.eval, hCR_AL, hCR_W]; rfl) hFitRem (by omega)
  have dPre := (dSetup.trans (dL.trans dR)).ramExec_eq (spec := spec)
  by_cases hrem0 : rem = 0
  · have hWfEq : wordsFor w srcLen = q := wordsFor_eq_div_of_mod_zero hw0 hrem0
    let t2 := RAMCfg.mk storePC t1.data (t1.time + 1) t1.queries t1.touched
    have ht2 : ramExec (spec := spec) w p maxTime t1 = ramExec (spec := spec) w p maxTime t2 :=
      exec_branch_eq_true t1 (hTail 1 (by simp)) (by kic_simp_regs [t1, hCR_Z, hrem0]) (by dsimp [t1]; omega)
    let end2 : RAMProgram (linkRegs rChain r_A) := [.store regCur regPaused, .bin .add regALen regALen regOne]
    have hPE2 : ProgAt p storePC end2 := fun i hi => by
      have := hTail (8 + i) (by simp [end2] at hi ⊢; omega)
      rw [show tailPC + (8 + i) = storePC + i by omega] at this
      rcases i with _ | _ | i <;> first | exact this | simp [end2] at hi
    have hOKE2 : straightRunOK w end2 t2 := by kic_simp_regs [end2, t2, t1, hCR_AL, hCR_O]; exact ⟨trivial, hFitLen1, trivial⟩
    have dE2 := straightCfgRun_dnq (w := w) (maxTime := maxTime) end2 t2 hPE2 rfl (by simp [end2, t2, t1]; omega) hOKE2
    refine ⟨straightCfgRun end2 t2, dPre.trans (ht1.trans (ht2.trans (dE2.ramExec_eq (spec := spec)))),
      by rw [straightRunOK_pc end2 t2 hOKE2]; dsimp [t2, storePC, tailPC, remPC, loopPC, end2],
      by kic_simp_regs [end2, t2, t1, hCR_SO], by kic_simp_regs [end2, t2, t1, hCR_AL, hCR_O],
      by kic_simp_regs [end2, t2, t1, hCurR]; exact hMemFinal _ (by rw [hTailWord, hCarR]; simp [rem, q, hrem0]),
      (straightCfgRun_queries end2 t2).trans hqR,
      fun x hx => by
        kic_simp_regs_at hx [end2, t2, t1, hCurR, Finset.mem_insert]
        exact hx.elim (fun h => h ▸ Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)) (fun h => hTcR h),
      by rw [straightRunOK_time end2 t2 hOKE2]; dsimp [t2, t1, end2]; omega,
      fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        rw [straightCfgRun_reg_frame end2 t2 rg (by simp [end2, writtenRegs, instrWrittenRegs, hrg])]
        simp [t2, t1, RAMData.set, Function.update_of_ne hrg.2.2.2.2.2.2.2.1]
        exact (hFrR rg (by simp [hrg])).trans (hFrS7 rg (by simp [hrg]))⟩
  · have hWfEq : wordsFor w srcLen = q + 1 := wordsFor_eq_div_add_one_of_mod_ne hw0 hrem0
    have hReadTail : cR.data.mem (srcBase + q) = c.data.mem (srcBase + q) := by
      rw [hMemR, writeWords_out]; rw [List.length_map, List.length_range]; rcases hDisj with hd | hd <;> [left; right] <;> omega
    have hPowRemLt : 2 ^ rem < 2 ^ w := Nat.pow_lt_pow_right (by decide) hrem_lt
    let maskR := 2 ^ rem - 1; let loR := c.data.mem (srcBase + q) &&& maskR
    have hLoRLt : loR < 2 ^ rem := by dsimp [loR, maskR]; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
    have hFitLoR2 : Fits w (loR <<< 1) := by
      unfold Fits; rw [Nat.shiftLeft_eq, Nat.pow_one]
      have : 2 * 2 ^ rem ≤ 2 ^ w := by rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    let outTail := (loR <<< 1) ||| cR.data.regs regPaused
    have hOutTailEq : outTail = kiShlWord w c.data.mem srcBase srcLen q := by
      rw [hTailWord]; dsimp only [outTail, loR, maskR]; rw [hCarR]; simp [rem, q, hrem0]
    have hFitOutTail : Fits w outTail := by
      rw [hOutTailEq]; exact lt_of_lt_of_le (bitsToNat_lt_two_pow _) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
    let rest9 : RAMProgram (linkRegs rChain r_A) :=
      [.branch (.eq regTmp2 regZero) storePC, .load regTmp1 regAPtr, .bin .shiftLeft regTmp2 regOne regTmp2,
       .bin .sub regTmp2 regTmp2 regOne, .bin .and regTmp1 regTmp1 regTmp2, .bin .shiftLeft regTmp1 regTmp1 regOne,
       .bin .or regPaused regTmp1 regPaused, .store regCur regPaused, .bin .add regALen regALen regOne]
    have hPR9 : ProgAt p (tailPC + 1) rest9 := fun i hi => by
      have := hTail (1 + i) (by simp [rest9] at hi ⊢; omega)
      rw [Nat.add_assoc]; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | exact this | (simp [rest9] at hi; try omega)
    have hOKR9 : straightRunOK w rest9 t1 := by
      kic_simp_regs [rest9, t1, hCR_Z, hAPR, hReadTail, hCR_O, hCR_AL, Nat.one_shiftLeft]
      exact ⟨hrem0, trivial, hPowRemLt, by unfold Fits; omega, lt_trans hLoRLt hPowRemLt, hFitLoR2, hFitOutTail, trivial, hFitLen1, trivial⟩
    have dR9 := straightCfgRun_dnq (w := w) (maxTime := maxTime) rest9 t1 hPR9 rfl (by simp [rest9, t1]; omega) hOKR9
    refine ⟨straightCfgRun rest9 t1, dPre.trans (ht1.trans (dR9.ramExec_eq (spec := spec))),
      by rw [straightRunOK_pc rest9 t1 hOKR9]; dsimp [t1, tailPC, remPC, loopPC, rest9],
      by kic_simp_regs [rest9, t1, hCR_SO], by kic_simp_regs [rest9, t1, hCR_AL, hCR_O],
      by kic_simp_regs [rest9, t1, hAPR, hReadTail, hCR_O, hCurR, Nat.one_shiftLeft]; exact hMemFinal _ hOutTailEq,
      (straightCfgRun_queries rest9 t1).trans hqR,
      fun x hx => by
        kic_simp_regs_at hx [rest9, t1, hAPR, hCurR, Finset.mem_insert]
        rcases hx with rfl | rfl | hx
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
        · exact hTcR hx,
      by rw [straightRunOK_time rest9 t1 hOKR9]; dsimp [t1, rest9]; omega,
      fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        rw [straightCfgRun_reg_frame rest9 t1 rg (by simp [rest9, writtenRegs, instrWrittenRegs, hrg])]
        simp [t1, RAMData.set, Function.update_of_ne hrg.2.2.2.2.2.2.2.1]
        exact (hFrR rg (by simp [hrg])).trans (hFrS7 rg (by simp [hrg]))⟩

/-- `8`-instruction single-word step of `fastShiftRight1Code`, alternating `(vCur, vNext)` across
unrolled iterations to avoid any `.copy` instruction. -/
@[expose] def fastShr1Step {r_A : ℕ} (vCur vNext : Fin (linkRegs rChain r_A)) :
    RAMProgram (linkRegs rChain r_A) :=
  [ .load vNext regOutPtr,
    .bin .and regTmp3 vNext regOne,
    .bin .shiftLeft regTmp3 regTmp3 regKiWSub1,
    .bin .shiftRight vCur vCur regOne,
    .bin .or vCur vCur regTmp3,
    .store regCur vCur,
    .bin .add regOutPtr regOutPtr regOne,
    .bin .add regCur regCur regOne ]

@[simp] theorem fastShr1Step_length {r_A : ℕ} (vCur vNext : Fin (linkRegs rChain r_A)) :
    (fastShr1Step vCur vNext).length = 8 := rfl

/-- `81`-instruction 4×-unrolled 1-bit right-shift gadget specialized for `R_ki` primitive query
answers: strips bit `0` from `(srcBase, regOutLen)` (`hubBuf2Addr w`) into `regKiSaveOut`,
decrements `regOutLen` by `1`, and executes in `2 * Δt ≤ 17 * wordsFor w (srcLen - 1) + 42` steps
(`≤ 8.5 * nw_ans + 21` steps!). -/
@[expose] def fastShiftRight1Code {r_A : ℕ} (srcBase basePC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  let loopPC := basePC + 9
  let remPC  := loopPC + 34
  let copyPC := remPC + 27
  let tailPC := copyPC + 1
  -- Setup (9 instrs: `basePC + 0 .. 8`)
  [ .bin .sub regOutLen regOutLen regOne,
    .bin .div regSrcB regOutLen regW,
    .const regOutPtr srcBase,
    .copy regCur regKiSaveOut,
    .load regTmp1 regOutPtr,
    .bin .add regOutPtr regOutPtr regOne,
    .bin .and regPaused regSrcB regKi3,
    .bin .sub regSrcB regSrcB regPaused,
    .bin .add regSrcB regOutPtr regSrcB ] ++
  -- 4-word unrolled loop (34 instrs: `loopPC + 0 .. 33`)
  [ .branch (.eq regOutPtr regSrcB) remPC ] ++
  fastShr1Step regTmp1 regTmp2 ++ fastShr1Step regTmp2 regTmp1 ++
  fastShr1Step regTmp1 regTmp2 ++ fastShr1Step regTmp2 regTmp1 ++
  [ .jump loopPC ] ++
  -- Inline remainder `0..3` words (27 instrs: `remPC + 0 .. 26`) + 1-instr copy bridge (`copyPC`)
  [ .branch (.eq regPaused regZero) tailPC ] ++
  fastShr1Step regTmp1 regTmp2 ++
  [ .branch (.eq regPaused regOne) copyPC ] ++
  fastShr1Step regTmp2 regTmp1 ++
  [ .branch (.lt regPaused regKi3) tailPC ] ++
  fastShr1Step regTmp1 regTmp2 ++
  [ .copy regTmp1 regTmp2 ] ++
  -- Tail (`chLen % w`) (7 instrs: `tailPC + 0 .. 6`, ending at `basePC + 78`)
  [ .bin .mod regTmp2 regOutLen regW,
    .branch (.eq regTmp2 regZero) (basePC + 78),
    .bin .shiftRight regTmp1 regTmp1 regOne,
    .bin .shiftLeft regTmp2 regOne regTmp2,
    .bin .sub regTmp2 regTmp2 regOne,
    .bin .and regTmp1 regTmp1 regTmp2,
    .store regCur regTmp1 ]

@[simp] theorem fastShiftRight1Code_length {r_A : ℕ} (srcBase basePC : ℕ) :
    (fastShiftRight1Code (r_A := r_A) srcBase basePC).length = 78 := by
  simp [fastShiftRight1Code, fastShr1Step]

theorem fastShiftRight1Code_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (srcBase basePC : ℕ)
    (hLoop : tgtOK (basePC + 9)) (hRem : tgtOK (basePC + 43))
    (hCopy : tgtOK (basePC + 70)) (hTail : tgtOK (basePC + 71)) (hEnd : tgtOK (basePC + 78)) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (fastShiftRight1Code srcBase basePC) := by
  have p14 : isProtectedCapReg (regOutPtr (r_R := rChain) (r_A := r_A)) = false := rfl
  have p15 : isProtectedCapReg (regOutLen (r_R := rChain) (r_A := r_A)) = false := rfl
  have p16 : isProtectedCapReg (regTmp1   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p17 : isProtectedCapReg (regTmp2   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p18 : isProtectedCapReg (regTmp3   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p19 : isProtectedCapReg (regCur    (r_R := rChain) (r_A := r_A)) = false := rfl
  have p20 : isProtectedCapReg (regSrcB   (r_R := rChain) (r_A := r_A)) = false := rfl
  have p21 : isProtectedCapReg (regPaused (r_R := rChain) (r_A := r_A)) = false := rfl
  have hStep12 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (fastShr1Step regTmp1 regTmp2) := by
    simp [fastShr1Step, ProgAllowed, InstrAllowed, p14, p16, p17, p18, p19]
  have hStep21 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (fastShr1Step regTmp2 regTmp1) := by
    simp [fastShr1Step, ProgAllowed, InstrAllowed, p14, p16, p17, p18, p19]
  have hRem' : tgtOK (basePC + 9 + 34) := by simpa [Nat.add_assoc] using hRem
  have hCopy' : tgtOK (basePC + 9 + 34 + 27) := by simpa [Nat.add_assoc] using hCopy
  have hTail' : tgtOK (basePC + 9 + 34 + 27 + 1) := by simpa [Nat.add_assoc] using hTail
  unfold fastShiftRight1Code
  repeat' apply progAllowed_append
  · simp [ProgAllowed, InstrAllowed, p14, p15, p16, p19, p20, p21]
  · simp [ProgAllowed, InstrAllowed, hRem']
  · exact hStep12
  · exact hStep21
  · exact hStep12
  · exact hStep21
  · simp [ProgAllowed, InstrAllowed, hLoop]
  · simp [ProgAllowed, InstrAllowed, hTail']
  · exact hStep12
  · simp [ProgAllowed, InstrAllowed, hCopy']
  · exact hStep21
  · simp [ProgAllowed, InstrAllowed, hTail']
  · exact hStep12
  · simp [ProgAllowed, InstrAllowed, p16]
  · simp [ProgAllowed, InstrAllowed, p16, p17, hEnd]

theorem fastShiftRight1Code_progSmallC {r_A srcBase basePC : ℕ}
    (hSrc : srcBase < immCapC) (hPC : basePC + 78 < immCapC) :
    ProgSmallC (fastShiftRight1Code (r_A := r_A) srcBase basePC) := by
  have hS12 : ProgSmallC (fastShr1Step (r_A := r_A) regTmp1 regTmp2) := by
    simp [fastShr1Step, ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiWSub1]
  have hS21 : ProgSmallC (fastShr1Step (r_A := r_A) regTmp2 regTmp1) := by
    simp [fastShr1Step, ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiWSub1]
  unfold fastShiftRight1Code
  repeat' apply progSmallC_append
  all_goals first
    | exact hS12
    | exact hS21
    | (simp [ProgSmallC, InstrSmallC, regSmall_sys, regSmall_fR_chain, regKiSaveOut, regKi3,
        hSrc, show basePC + 9 < immCapC by omega,
        show basePC + 9 + 34 < immCapC by omega,
        show basePC + 9 + 34 + 27 < immCapC by omega,
        show basePC + 9 + 34 + 27 + 1 < immCapC by omega, hPC])

@[expose] def kiShrWord (w : ℕ) (m0 : ℕ → ℕ) (srcBase srcLen k : ℕ) : ℕ :=
  bitsToNat ((((unpackWords w m0 srcBase srcLen).drop 1).drop (k * w)).take w)

theorem packBits_drop1_ofFn {w : ℕ} (hw : 1 ≤ w) (m0 : ℕ → ℕ) (srcBase srcLen : ℕ) :
    packBits w ((unpackWords w m0 srcBase srcLen).drop 1) =
      List.ofFn fun k : Fin (wordsFor w (srcLen - 1)) => kiShrWord w m0 srcBase srcLen k.val := by
  have hw0 : 0 < w := by omega
  refine List.ext_getElem (by rw [packBits_length hw0, List.length_drop, unpackWords_length hw0, List.length_ofFn])
    fun k h1 _ => by rw [packBits_getElem _ k h1, List.getElem_ofFn]; rfl

theorem kiShrWord_full {w : ℕ} (hw : 2 ≤ w) (m0 : ℕ → ℕ) (srcBase srcLen : ℕ)
    (hPos : 1 ≤ srcLen) {k : ℕ} (hk : k < (srcLen - 1) / w) (hW0 : m0 (srcBase + k) < 2 ^ w) :
    kiShrWord w m0 srcBase srcLen k =
      ((m0 (srcBase + k) >>> 1) ||| ((m0 (srcBase + (k + 1)) &&& 1) <<< (w - 1))) := by
  have hw0 : 0 < w := by omega
  let bs := unpackWords w m0 srcBase srcLen
  have hbs : bs.length = srcLen := unpackWords_length hw0 m0 srcBase srcLen
  have hkw_le : k * w + w ≤ srcLen - 1 := by
    have h1 := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hk); rw [Nat.succ_mul] at h1
    have := Nat.div_mul_le_self (srcLen - 1) w; omega
  have hOutEq : ((m0 (srcBase + k) >>> 1) ||| ((m0 (srcBase + (k + 1)) &&& 1) <<< (w - 1))) < 2 ^ w := by
    apply Nat.or_lt_two_pow
    · rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
    · rw [Nat.shiftLeft_eq]
      have h1 : m0 (srcBase + (k + 1)) &&& 1 ≤ 1 := Nat.and_le_right
      have h2 : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega); nlinarith
  have hslice : ((bs.drop 1).drop (k * w)).take w = List.ofFn fun i : Fin w =>
      ((m0 (srcBase + k) >>> 1) ||| ((m0 (srcBase + (k + 1)) &&& 1) <<< (w - 1))).testBit i.val := by
    have hlenL : (((bs.drop 1).drop (k * w)).take w).length = w := by
      rw [List.length_take, List.length_drop, List.length_drop, hbs]; omega
    refine List.ext_getElem (by rw [hlenL, List.length_ofFn]) fun i hi1 _ => ?_
    have hiw : i < w := by rw [hlenL] at hi1; exact hi1
    rw [List.getElem_take, List.getElem_drop, List.getElem_drop, List.getElem_ofFn,
      Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    dsimp only [bs]; rw [unpackWords_getElem hw0 m0 srcBase srcLen (1 + (k * w + i)) (by omega)]
    by_cases hlt : i < w - 1
    · have hGe : ¬ (w - 1 ≤ i) := by omega
      have hEq : 1 + (k * w + i) = (i + 1) + k * w := by omega
      rw [hEq, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; simp [hGe, Nat.add_comm]
    · have hiEq : i = w - 1 := by omega
      subst hiEq
      have hEq : 1 + (k * w + (w - 1)) = (k + 1) * w := by rw [Nat.succ_mul]; omega
      have hHi : (m0 (srcBase + k)).testBit (1 + (w - 1)) = false := by
        rw [show 1 + (w - 1) = w by omega]; exact Nat.testBit_lt_two_pow hW0
      rw [hEq, Nat.mul_div_cancel _ hw0, Nat.mul_mod_left, hHi, Bool.false_or]; simp
  change bitsToNat (((bs.drop 1).drop (k * w)).take w) = _
  rw [hslice, bitsToNat_ofFn_testBit_ki, Nat.mod_eq_of_lt hOutEq]

theorem kiShrWord_tail {w : ℕ} (hw : 2 ≤ w) (m0 : ℕ → ℕ) (srcBase srcLen : ℕ)
    (hPos : 1 ≤ srcLen) (hRemPos : 0 < (srcLen - 1) % w) :
    let q := (srcLen - 1) / w
    let rem := (srcLen - 1) % w
    kiShrWord w m0 srcBase srcLen q = (m0 (srcBase + q) >>> 1) &&& (2 ^ rem - 1) := by
  dsimp only
  have hw0 : 0 < w := by omega
  let bs := unpackWords w m0 srcBase srcLen
  have hbs : bs.length = srcLen := unpackWords_length hw0 m0 srcBase srcLen
  let q := (srcLen - 1) / w
  let rem := (srcLen - 1) % w
  have hdm : w * q + rem = srcLen - 1 := Nat.div_add_mod (srcLen - 1) w
  have hrem_lt : rem < w := Nat.mod_lt (srcLen - 1) hw0
  have hslice : ((bs.drop 1).drop (q * w)).take w =
      List.ofFn (fun i : Fin rem => (m0 (srcBase + q) >>> 1).testBit i.val) := by
    have hlen_drop : ((bs.drop 1).drop (q * w)).length = rem := by
      rw [List.length_drop, List.length_drop, hbs, Nat.mul_comm q w]; omega
    rw [List.take_of_length_le (by rw [hlen_drop]; omega)]
    refine List.ext_getElem (by rw [hlen_drop, List.length_ofFn]) fun i hi1 _ => ?_
    have hiR : i < rem := by rw [hlen_drop] at hi1; exact hi1
    rw [List.getElem_drop, List.getElem_drop, List.getElem_ofFn, Nat.testBit_shiftRight]
    have hidx : 1 + (q * w + i) < srcLen := by rw [Nat.mul_comm q w]; omega
    have hget := unpackWords_getElem hw0 m0 srcBase srcLen (1 + (q * w + i)) hidx
    dsimp only [bs]
    rw [hget]
    have hEq : 1 + (q * w + i) = (1 + i) + q * w := by omega
    rw [hEq, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  change bitsToNat (((bs.drop 1).drop (q * w)).take w) = _
  rw [hslice, bitsToNat_ofFn_testBit_ki, ← Nat.and_two_pow_sub_one_eq_mod]

private theorem fastShr1Step_dnq
    {r_A w maxTime stepPC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (vCur vNext : Fin (linkRegs rChain r_A))
    (hNe : vCur ≠ vNext)
    (hCurSys : vCur = regTmp1 ∨ vCur = regTmp2)
    (hNextSys : vNext = regTmp1 ∨ vNext = regTmp2)
    (hw : 2 ≤ w) (hProg : ProgAt p stepPC (fastShr1Step vCur vNext))
    (m0 : ℕ → ℕ) (srcBase srcLen dstBase : ℕ) (t0 : Finset ℕ)
    (hPos : 1 ≤ srcLen)
    (hDisj : srcBase + wordsFor w srcLen ≤ dstBase ∨ dstBase + wordsFor w (srcLen - 1) ≤ srcBase)
    (hWordsFit : ∀ j < wordsFor w srcLen, m0 (srcBase + j) < 2 ^ w)
    (hFitSrcEnd : Fits w (srcBase + wordsFor w srcLen))
    (hFitDstEnd : Fits w (dstBase + wordsFor w (srcLen - 1)))
    {k : ℕ} (hk : k < (srcLen - 1) / w) (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = stepPC) (hOne : c.data.regs regOne = 1) (hW1 : c.data.regs regKiWSub1 = w - 1)
    (hOP : c.data.regs regOutPtr = srcBase + (k + 1)) (hCur : c.data.regs regCur = dstBase + k)
    (hVCur : c.data.regs vCur = m0 (srcBase + k))
    (hMem : c.data.mem = writeWords m0 dstBase ((List.range k).map (kiShrWord w m0 srcBase srcLen)))
    (hTc : c.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪ Finset.Ico dstBase (dstBase + wordsFor w (srcLen - 1)))
    (hTime : c.time + 8 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      DetNonQuery w p maxTime c c' ∧ c'.pc = stepPC + 8 ∧
      c'.data.regs regOutPtr = srcBase + (k + 2) ∧ c'.data.regs regCur = dstBase + (k + 1) ∧
      c'.data.regs vNext = m0 (srcBase + (k + 1)) ∧
      c'.data.mem = writeWords m0 dstBase ((List.range (k + 1)).map (kiShrWord w m0 srcBase srcLen)) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪ Finset.Ico dstBase (dstBase + wordsFor w (srcLen - 1)) ∧
      c'.time ≤ c.time + 8 ∧
      ∀ rg : Fin (linkRegs rChain r_A), rg ∉ ([regOutPtr, regCur, regTmp1, regTmp2, regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  have hw0 : 0 < w := by omega
  have hk1_wf : k + 1 < wordsFor w srcLen := by
    have h1 := wordsFor_gt_div_of_lt hw0 (show (k + 1) * w < srcLen by
      have := Nat.mul_le_mul_right w (by omega : k + 1 ≤ (srcLen - 1) / w)
      have := Nat.div_mul_le_self (srcLen - 1) w; omega)
    rwa [Nat.mul_div_cancel (k + 1) hw0] at h1
  have hk_dst : k < wordsFor w (srcLen - 1) := by have := wordsFor_ge hw0 (srcLen - 1); omega
  let v0 := m0 (srcBase + k); let v1 := m0 (srcBase + (k + 1))
  have hv0_lt : v0 < 2 ^ w := hWordsFit k (by omega)
  have hReadNext : c.data.mem (srcBase + (k + 1)) = v1 := by
    rw [hMem, writeWords_out]; rw [List.length_map, List.length_range]; rcases hDisj with hd | hd <;> [left; right] <;> omega
  have hb0_le : v1 &&& 1 ≤ 1 := Nat.and_le_right
  have hFitB0 : Fits w (v1 &&& 1) := by unfold Fits; have := Nat.one_lt_two_pow (n := w) (by omega); omega
  have hFitHi : Fits w ((v1 &&& 1) <<< (w - 1)) := by
    unfold Fits; rw [Nat.shiftLeft_eq]; have : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega); nlinarith
  have hFitLo : Fits w (v0 >>> 1) := by unfold Fits; rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
  let outW := (v0 >>> 1) ||| ((v1 &&& 1) <<< (w - 1))
  have houtW_eq : outW = kiShrWord w m0 srcBase srcLen k := (kiShrWord_full hw m0 srcBase srcLen hPos hk hv0_lt).symm
  have hFitOutW : Fits w outW := by
    rw [houtW_eq]; exact lt_of_lt_of_le (bitsToNat_lt_two_pow _) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
  rcases hCurSys with rfl | rfl <;> rcases hNextSys with rfl | rfl
  · exact absurd rfl hNe
  · have hOK : straightRunOK w (fastShr1Step regTmp1 regTmp2) c := by
      kic_simp_regs [fastShr1Step, hOP, hReadNext, hOne, hW1, hVCur, hCur]
      exact ⟨trivial, hFitB0, hFitHi, hFitLo, hFitOutW, trivial,
        by unfold Fits at hFitSrcEnd ⊢; omega, by unfold Fits at hFitDstEnd ⊢; omega, trivial⟩
    refine ⟨straightCfgRun (fastShr1Step regTmp1 regTmp2) c,
      straightCfgRun_dnq (w := w) (maxTime := maxTime) _ c hProg hpc (by simp [fastShr1Step]; omega) hOK,
      by rw [straightRunOK_pc _ c hOK, hpc]; rfl,
      by kic_simp_regs [fastShr1Step, hOP, hOne, Nat.add_assoc],
      by kic_simp_regs [fastShr1Step, hCur, hOne, Nat.add_assoc],
      by kic_simp_regs [fastShr1Step, hOP, hReadNext, v1],
      by kic_simp_regs [fastShr1Step, hOP, hReadNext, hOne, hW1, hVCur, hCur]
         rw [hMem]; exact (congrArg (Function.update _ _) houtW_eq).trans (writeWords_range_succ m0 dstBase k (kiShrWord w m0 srcBase srcLen)),
      straightCfgRun_queries _ c,
      fun x hx => by
        kic_simp_regs_at hx [fastShr1Step, hOP, hCur, Finset.mem_insert]
        rcases hx with rfl | rfl | hx
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
        · exact hTc hx,
      by rw [straightRunOK_time _ c hOK]; simp [fastShr1Step],
      fun rg hrg => straightCfgRun_reg_frame _ c rg (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        simp [fastShr1Step, writtenRegs, instrWrittenRegs, hrg])⟩
  · have hOK : straightRunOK w (fastShr1Step regTmp2 regTmp1) c := by
      kic_simp_regs [fastShr1Step, hOP, hReadNext, hOne, hW1, hVCur, hCur]
      exact ⟨trivial, hFitB0, hFitHi, hFitLo, hFitOutW, trivial,
        by unfold Fits at hFitSrcEnd ⊢; omega, by unfold Fits at hFitDstEnd ⊢; omega, trivial⟩
    refine ⟨straightCfgRun (fastShr1Step regTmp2 regTmp1) c,
      straightCfgRun_dnq (w := w) (maxTime := maxTime) _ c hProg hpc (by simp [fastShr1Step]; omega) hOK,
      by rw [straightRunOK_pc _ c hOK, hpc]; rfl,
      by kic_simp_regs [fastShr1Step, hOP, hOne, Nat.add_assoc],
      by kic_simp_regs [fastShr1Step, hCur, hOne, Nat.add_assoc],
      by kic_simp_regs [fastShr1Step, hOP, hReadNext, v1],
      by kic_simp_regs [fastShr1Step, hOP, hReadNext, hOne, hW1, hVCur, hCur]
         rw [hMem]; exact (congrArg (Function.update _ _) houtW_eq).trans (writeWords_range_succ m0 dstBase k (kiShrWord w m0 srcBase srcLen)),
      straightCfgRun_queries _ c,
      fun x hx => by
        kic_simp_regs_at hx [fastShr1Step, hOP, hCur, Finset.mem_insert]
        rcases hx with rfl | rfl | hx
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
        · exact hTc hx,
      by rw [straightRunOK_time _ c hOK]; simp [fastShr1Step],
      fun rg hrg => straightCfgRun_reg_frame _ c rg (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        simp [fastShr1Step, writtenRegs, instrWrittenRegs, hrg])⟩
  · exact absurd rfl hNe

/-- **Complete execution spec of `fastShiftRight1Code`:** strips leading bit `0` from
`(srcBase, regOutLen)` into `regKiSaveOut` and decrements `regOutLen` by `1` in
`2 * Δt ≤ 17 * wordsFor w (srcLen - 1) + 42` steps (`≤ 8.5 * nw_ans + 21` steps!). -/
theorem fastShiftRight1Code_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime srcBase basePC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hw : 64 ≤ w)
    (hProg : ProgAt p basePC (fastShiftRight1Code srcBase basePC))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hKi3 : c.data.regs regKi3 = 3)
    (hW1 : c.data.regs regKiWSub1 = w - 1)
    (hPos : 1 ≤ c.data.regs regOutLen)
    (hFitLen : Fits w (c.data.regs regOutLen))
    (hWordsFit : ∀ j < wordsFor w (c.data.regs regOutLen), c.data.mem (srcBase + j) < 2 ^ w)
    (hDisj : srcBase + wordsFor w (c.data.regs regOutLen) ≤ c.data.regs regKiSaveOut ∨
      c.data.regs regKiSaveOut + wordsFor w (c.data.regs regOutLen - 1) ≤ srcBase)
    (hFitSrc : Fits w (srcBase + wordsFor w (c.data.regs regOutLen)))
    (hFitDst : Fits w (c.data.regs regKiSaveOut + wordsFor w (c.data.regs regOutLen - 1)))
    (hTime : 2 * c.time + 17 * wordsFor w (c.data.regs regOutLen - 1) + 42 ≤ 2 * maxTime) :
    let srcLen := c.data.regs regOutLen
    let dstBase := c.data.regs regKiSaveOut
    let bs := unpackWords w c.data.mem srcBase srcLen
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 78 ∧
      c'.data.regs regOutLen = srcLen - 1 ∧
      c'.data.mem = writeWords c.data.mem dstBase (packBits w (bs.drop 1)) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
        Finset.Ico dstBase (dstBase + wordsFor w (srcLen - 1)) ∧
      2 * c'.time ≤ 2 * c.time + 17 * wordsFor w (srcLen - 1) + 42 ∧
      ∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regOutPtr, regOutLen, regCur, regPaused, regSrcB, regTmp1, regTmp2,
          regTmp3] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  dsimp only
  have hw0 : 0 < w := by omega
  have hw2 : 2 ≤ w := by omega
  set srcLen := c.data.regs regOutLen; set dstBase := c.data.regs regKiSaveOut
  set chLen := srcLen - 1; set q := chLen / w; set rem4 := q % 4; set q4 := 4 * (q / 4)
  have hAnd3 : q &&& 3 = rem4 := by simpa [rem4] using Nat.and_two_pow_sub_one_eq_mod q 2
  have hqSub : q - rem4 = q4 := by dsimp [q4, rem4]; omega
  have hWfPos : 1 ≤ wordsFor w srcLen := Nat.succ_le_of_lt (by simpa using wordsFor_gt_div_of_lt hw0 hPos)
  have hqLeWfCh : q ≤ wordsFor w chLen := wordsFor_ge hw0 chLen
  have hq1LeWfSrc : q + 1 ≤ wordsFor w srcLen := by
    have hq_mul : q * w < srcLen := by have := Nat.div_mul_le_self chLen w; dsimp [q, chLen] at *; omega
    have := wordsFor_gt_div_of_lt hw0 hq_mul; rw [Nat.mul_div_cancel q hw0] at this; exact this
  have hFitCh : Fits w chLen := by unfold Fits at hFitLen ⊢; omega
  have hFitSrc0 : Fits w srcBase := by unfold Fits at hFitSrc ⊢; omega
  have hFitSrc1 : Fits w (srcBase + 1) := by unfold Fits at hFitSrc ⊢; omega
  have hFitQ : Fits w q := by unfold Fits at hFitSrc ⊢; omega
  have hFitRem4 : Fits w rem4 := by unfold Fits; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw; omega
  have hFitQ4 : Fits w q4 := by unfold Fits at hFitQ ⊢; omega
  have hFitEnd4 : Fits w (srcBase + (q4 + 1)) := by unfold Fits at hFitSrc ⊢; omega
  set loopPC := basePC + 9; set remPC := loopPC + 34; set copyPC := remPC + 27; set tailPC := copyPC + 1
  unfold fastShiftRight1Code at hProg
  obtain ⟨h10, hTail0⟩ := ProgAt.split_append hProg
  obtain ⟨h09, hCopy0⟩ := ProgAt.split_append h10
  obtain ⟨h08, hRemS3_0⟩ := ProgAt.split_append h09
  obtain ⟨h07, hRemB2_0⟩ := ProgAt.split_append h08
  obtain ⟨h06, hRemS2_0⟩ := ProgAt.split_append h07
  obtain ⟨h05, hRemB1_0⟩ := ProgAt.split_append h06
  obtain ⟨h04, hRemS1_0⟩ := ProgAt.split_append h05
  obtain ⟨h03, hRemB0_0⟩ := ProgAt.split_append h04
  obtain ⟨h02, hLoopJ_0⟩ := ProgAt.split_append h03
  obtain ⟨h01d, hLoopS4_0⟩ := ProgAt.split_append h02
  obtain ⟨h01c, hLoopS3_0⟩ := ProgAt.split_append h01d
  obtain ⟨h01b, hLoopS2_0⟩ := ProgAt.split_append h01c
  obtain ⟨h01a, hLoopS1_0⟩ := ProgAt.split_append h01b
  obtain ⟨hSetup, hLoopB_0⟩ := ProgAt.split_append h01a
  have hLoopProg : ProgAt p loopPC
      ([.branch (.eq regOutPtr regSrcB) remPC] ++ fastShr1Step regTmp1 regTmp2 ++ fastShr1Step regTmp2 regTmp1 ++
        fastShr1Step regTmp1 regTmp2 ++ fastShr1Step regTmp2 regTmp1 ++ [.jump loopPC]) :=
    progAt_append (progAt_append (progAt_append (progAt_append (progAt_append
      (by simpa [loopPC, remPC, Nat.add_assoc] using hLoopB_0)
      (by simpa [loopPC, Nat.add_assoc] using hLoopS1_0))
      (by simpa [loopPC, fastShr1Step, Nat.add_assoc] using hLoopS2_0))
      (by simpa [loopPC, fastShr1Step, Nat.add_assoc] using hLoopS3_0))
      (by simpa [loopPC, fastShr1Step, Nat.add_assoc] using hLoopS4_0))
      (by simpa [loopPC, fastShr1Step, Nat.add_assoc] using hLoopJ_0)
  have hCopy : ProgAt p copyPC [.copy regTmp1 regTmp2] := by simpa [loopPC, remPC, copyPC, fastShr1Step, Nat.add_assoc] using hCopy0
  have hTail : ProgAt p tailPC
      [.bin .mod regTmp2 regOutLen regW, .branch (.eq regTmp2 regZero) (basePC + 78),
       .bin .shiftRight regTmp1 regTmp1 regOne, .bin .shiftLeft regTmp2 regOne regTmp2,
       .bin .sub regTmp2 regTmp2 regOne, .bin .and regTmp1 regTmp1 regTmp2, .store regCur regTmp1] := by
    simpa [loopPC, remPC, copyPC, tailPC, fastShr1Step, Nat.add_assoc] using hTail0
  -- 1. 9-instruction setup
  let setup : RAMProgram (linkRegs rChain r_A) :=
    [.bin .sub regOutLen regOutLen regOne, .bin .div regSrcB regOutLen regW, .const regOutPtr srcBase,
     .copy regCur regKiSaveOut, .load regTmp1 regOutPtr, .bin .add regOutPtr regOutPtr regOne,
     .bin .and regPaused regSrcB regKi3, .bin .sub regSrcB regSrcB regPaused, .bin .add regSrcB regOutPtr regSrcB]
  have hOKS : straightRunOK w setup c := by
    kic_simp_regs [setup, hOne, hW, hKi3]
    exact ⟨hFitCh, hFitQ, hFitSrc0, trivial, trivial, hFitSrc1,
      by rw [hAnd3]; exact hFitRem4, by rw [hAnd3, hqSub]; exact hFitQ4,
      by rw [hAnd3, hqSub, show srcBase + 1 + q4 = srcBase + (q4 + 1) by omega]; exact hFitEnd4, trivial⟩
  have dSetup := straightCfgRun_dnq (w := w) (maxTime := maxTime) setup c hSetup hpc (by simp [setup]; omega) hOKS
  let s9 := straightCfgRun setup c
  have hFrS9 : ∀ rg : Fin (linkRegs rChain r_A),
      rg ∉ ([regOutLen, regSrcB, regOutPtr, regCur, regTmp1, regPaused] : List _) → s9.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightCfgRun_reg_frame setup c rg (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; simp [setup, writtenRegs, instrWrittenRegs, hrg])
  have hS9_OL : s9.data.regs regOutLen = chLen := by kic_simp_regs [chLen, srcLen, s9, setup, hOne]
  have hS9_Pa : s9.data.regs regPaused = rem4 := by dsimp only [q, chLen, srcLen] at hAnd3; kic_simp_regs [s9, setup, hOne, hW, hKi3, hAnd3]
  have hS9_SB : s9.data.regs regSrcB = srcBase + (q4 + 1) := by
    kic_simp_regs [s9, setup, hOne, hW, hKi3]
    change srcBase + 1 + (q - (q &&& 3)) = _; rw [hAnd3, hqSub]; omega
  -- 2. Unified ping-pong invariant for 4× loop + 0..3 remainder
  let Inv : ℕ → RAMData (linkRegs rChain r_A) → ℕ → Finset ℕ → Prop := fun k d qs tc =>
    d.regs regOutPtr = srcBase + (k + 1) ∧ d.regs regCur = dstBase + k ∧
    d.regs (if k % 2 = 0 then regTmp1 else regTmp2) = c.data.mem (srcBase + k) ∧
    d.mem = writeWords c.data.mem dstBase ((List.range k).map (kiShrWord w c.data.mem srcBase srcLen)) ∧
    qs = c.queries ∧ tc ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪ Finset.Ico dstBase (dstBase + wordsFor w chLen) ∧
    (∀ rg, rg ∉ ([regOutPtr, regCur, regTmp1, regTmp2, regTmp3] : List _) → d.regs rg = s9.data.regs rg)
  let InvEnd : ℕ → RAMData (linkRegs rChain r_A) → ℕ → Finset ℕ → Prop := fun k d qs tc =>
    d.regs regCur = dstBase + k ∧ d.regs regTmp1 = c.data.mem (srcBase + k) ∧
    d.mem = writeWords c.data.mem dstBase ((List.range k).map (kiShrWord w c.data.mem srcBase srcLen)) ∧
    qs = c.queries ∧ tc ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪ Finset.Ico dstBase (dstBase + wordsFor w chLen) ∧
    (∀ rg, rg ∉ ([regOutPtr, regCur, regTmp1, regTmp2, regTmp3] : List _) → d.regs rg = s9.data.regs rg)
  have hStepPP : ∀ (vC vN : Fin (linkRegs rChain r_A)) (par : ℕ),
      vC ≠ vN → (vC = regTmp1 ∨ vC = regTmp2) → (vN = regTmp1 ∨ vN = regTmp2) →
      (∀ k, k % 2 = par → (if k % 2 = 0 then regTmp1 else regTmp2) = vC ∧ (if (k + 1) % 2 = 0 then regTmp1 else regTmp2) = vN) →
      ∀ pc k (c₀ : RAMCfg (linkRegs rChain r_A)), k < q → k % 2 = par → ProgAt p pc (fastShr1Step vC vN) → c₀.pc = pc →
        Inv k c₀.data c₀.queries c₀.touched → c₀.time + 8 ≤ maxTime →
        ∃ c', DetNonQuery w p maxTime c₀ c' ∧ c'.pc = pc + 8 ∧ c'.time ≤ c₀.time + 8 ∧ Inv (k + 1) c'.data c'.queries c'.touched := by
    intro vC vN par hNe hCS hNS hPar pc k c₀ hk hkp hP hpc₀ ⟨hOP, hCur, hVT, hMem, hq₀, hTc₀, hFr₀⟩ hTm₀
    have ⟨hVCeq, hVNeq⟩ := hPar k hkp
    obtain ⟨c', d', hpc', hOP', hCur', hVN', hMem', hq', hTc', ht', hFr'⟩ :=
      fastShr1Step_dnq (maxTime := maxTime) vC vN hNe hCS hNS hw2 hP c.data.mem srcBase srcLen dstBase c.touched hPos hDisj hWordsFit hFitSrc hFitDst hk c₀ hpc₀
        ((hFr₀ _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFrS9 _ (reg_not_mem_of_val (by kic_reg_val))).trans hOne))
        ((hFr₀ _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFrS9 _ (reg_not_mem_of_val (by kic_reg_val))).trans hW1))
        hOP hCur (by rwa [← hVCeq]) hMem hTc₀ hTm₀
    exact ⟨c', d', hpc', ht', hOP', hCur', by rwa [hVNeq], hMem', hq'.trans hq₀, hTc', fun rg hrg => (hFr' rg hrg).trans (hFr₀ rg hrg)⟩
  have hS9Inv : Inv 0 s9.data s9.queries s9.touched :=
    ⟨by kic_simp_regs [s9, setup, hOne], by kic_simp_regs [dstBase, s9, setup, Nat.add_zero], by kic_simp_regs [s9, setup, Nat.add_zero],
     by rw [straightCfgRun_mem setup c (by simp [setup, instrNoStore])]; simp [writeWords_nil],
     straightCfgRun_queries setup c,
     fun x hx => by
       kic_simp_regs_at hx [s9, setup, Finset.mem_insert]
       exact hx.elim (fun h => h ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)))
         (fun h => Finset.mem_union_left _ (Finset.mem_union_left _ h)),
     fun _ _ => rfl⟩
  have hStepA := hStepPP regTmp1 regTmp2 0 (reg_ne_of_val (by kic_reg_val)) (Or.inl rfl) (Or.inr rfl) (fun k hk => by simp [hk, show (k + 1) % 2 = 1 by omega])
  have hStepB := hStepPP regTmp2 regTmp1 1 (reg_ne_of_val (by kic_reg_val)) (Or.inr rfl) (Or.inl rfl) (fun k hk => by simp [hk, show (k + 1) % 2 = 0 by omega])
  obtain ⟨cL, dL, hpcL, htL, hInvL⟩ := unroll4_loop_dnq (w := w) (maxTime := maxTime) (stepLen := 8) (q4 := q4)
    regOutPtr regSrcB (fastShr1Step regTmp1 regTmp2) (fastShr1Step regTmp2 regTmp1) rfl rfl hLoopProg Inv
    (fun k d _ _ h => by rw [h.1, h.2.2.2.2.2.2 regSrcB (reg_not_mem_of_val (by kic_reg_val)), hS9_SB]; omega)
    (fun pc k c₀ hk => hStepA pc k c₀ (by omega)) (fun pc k c₀ hk => hStepB pc k c₀ (by omega))
    (q / 4) 0 s9 (by omega) rfl (by rw [straightRunOK_pc setup c hOKS, hpc]; rfl) hS9Inv
    (by rw [straightRunOK_time setup c hOKS]; simp [setup]; omega)
  have hRemCases : rem4 = 0 ∨ rem4 = 1 ∨ rem4 = 2 ∨ rem4 = 3 := by have := Nat.mod_lt q (by decide : 0 < 4); omega
  obtain ⟨cR, dR, hpcR, htR, hInvR⟩ := unroll4_rem_dnq (w := w) (maxTime := maxTime) (oddPC := copyPC)
    (tailPC := tailPC) (stepLen := 8) (q4 := q4) (rem := rem4) (oddCost := 1)
    regPaused regZero regOne regKi3 (fastShr1Step regTmp1 regTmp2) (fastShr1Step regTmp2 regTmp1)
    (by simpa [loopPC, remPC, copyPC, tailPC, fastShr1Step, Nat.add_assoc] using hRemB0_0)
    (by simpa [loopPC, remPC, fastShr1Step, Nat.add_assoc] using hRemS1_0)
    (by simpa [loopPC, remPC, copyPC, fastShr1Step, Nat.add_assoc] using hRemB1_0)
    (by simpa [loopPC, remPC, fastShr1Step, Nat.add_assoc] using hRemS2_0)
    (by simpa [loopPC, remPC, copyPC, tailPC, fastShr1Step, Nat.add_assoc] using hRemB2_0)
    (by simpa [loopPC, remPC, fastShr1Step, Nat.add_assoc] using hRemS3_0)
    Inv InvEnd
    (fun k d qs tc hk h => ⟨h.2.1, by simpa [hk] using h.2.2.1, h.2.2.2⟩)
    (fun _ _ _ _ h => ⟨(h.2.2.2.2.2.2 _ (reg_not_mem_of_val (by kic_reg_val))).trans hS9_Pa,
      (h.2.2.2.2.2.2 _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFrS9 _ (reg_not_mem_of_val (by kic_reg_val))).trans hZero),
      (h.2.2.2.2.2.2 _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFrS9 _ (reg_not_mem_of_val (by kic_reg_val))).trans hOne),
      (h.2.2.2.2.2.2 _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFrS9 _ (reg_not_mem_of_val (by kic_reg_val))).trans hKi3)⟩)
    (fun pc k c₀ hk => hStepA pc k c₀ (by omega)) (fun pc k c₀ hk => hStepB pc k c₀ (by omega))
    (fun k c₀ hk hpc₀ hI hTm₀ => by
      have hpcC : c₀.pc = copyPC := hpc₀.elim id (by dsimp [copyPC]; omega)
      have hT2 : c₀.data.regs regTmp2 = c.data.mem (srcBase + k) := by simpa [show ¬ k % 2 = 0 by omega] using hI.2.2.1
      refine ⟨⟨tailPC, c₀.data.set regTmp1 (c.data.mem (srcBase + k)), c₀.time + 1, c₀.queries, c₀.touched⟩,
        by simpa [hpcC, tailPC] using dnq_copy (w := w) (maxTime := maxTime) c₀ (by rw [hpcC]; exact hCopy 0 (by simp)) hT2 hTm₀,
        rfl, by dsimp only; omega, by kic_simp_regs [hI.2.1], by simp [RAMData.set], hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1,
        fun rg hrg => by simp only [List.mem_cons, not_or] at hrg; simp [RAMData.set, Function.update_of_ne hrg.2.2.1]; exact hI.2.2.2.2.2.2 rg (by simp [hrg])⟩)
    (by dsimp [q4]; omega) (Nat.mod_lt q (by decide)) cL hpcL hInvL
    (by rw [straightRunOK_time setup c hOKS] at htL; simp [setup] at htL
        rcases hRemCases with h | h | h | h <;> simp [h] <;> omega)
  rw [show q4 + rem4 = q by omega] at hInvR
  obtain ⟨hCurR, hT1R, hMemR, hqR, hTcR, hFrR⟩ := hInvR
  have htR_c : 2 * cR.time ≤ 2 * c.time + 17 * q + 28 := by
    rw [straightRunOK_time setup c hOKS] at htL; simp [setup] at htL
    rcases hRemCases with h | h | h | h <;> simp [h] at htR <;> omega
  -- 3. Tail (`chLen % w`)
  have hCR_Z : cR.data.regs regZero = 0 := (hFrR _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFrS9 _ (reg_not_mem_of_val (by kic_reg_val))).trans hZero)
  have hCR_O : cR.data.regs regOne = 1 := (hFrR _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFrS9 _ (reg_not_mem_of_val (by kic_reg_val))).trans hOne)
  have hCR_W : cR.data.regs regW = w := (hFrR _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFrS9 _ (reg_not_mem_of_val (by kic_reg_val))).trans hW)
  have hCR_OL : cR.data.regs regOutLen = chLen := (hFrR _ (reg_not_mem_of_val (by kic_reg_val))).trans hS9_OL
  let rem := chLen % w
  have hrem_lt : rem < w := Nat.mod_lt chLen hw0
  have hFitRem : Fits w rem := lt_trans hrem_lt Nat.lt_two_pow_self
  let t1 := RAMCfg.mk (tailPC + 1) (cR.data.set regTmp2 rem) (cR.time + 1) cR.queries cR.touched
  have ht1 : ramExec (spec := spec) w p maxTime cR = ramExec (spec := spec) w p maxTime t1 := by
    simpa [t1, hpcR] using exec_bin (spec := spec) cR (by rw [hpcR]; exact hTail 0 (by simp))
      (by simp [RAMBinOp.eval, hCR_OL, hCR_W]; rfl) hFitRem (by omega)
  have dPre := (dSetup.trans (dL.trans dR)).ramExec_eq (spec := spec)
  by_cases hrem0 : rem = 0
  · have hWfEq : wordsFor w chLen = q := wordsFor_eq_div_of_mod_zero hw0 hrem0
    let t2 := RAMCfg.mk (basePC + 78) t1.data (t1.time + 1) t1.queries t1.touched
    have ht2 : ramExec (spec := spec) w p maxTime t1 = ramExec (spec := spec) w p maxTime t2 :=
      exec_branch_eq_true t1 (hTail 1 (by simp)) (by kic_simp_regs [t1, hCR_Z, hrem0]) (by dsimp [t1]; omega)
    have hMemEq : t2.data.mem = writeWords c.data.mem dstBase (packBits w ((unpackWords w c.data.mem srcBase srcLen).drop 1)) := by
      change cR.data.mem = _; rw [hMemR, packBits_drop1_ofFn (by omega) _ _ _]
      congr 1; refine List.ext_getElem (by simp [chLen, hWfEq]) fun _ _ _ => ?_
      rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    refine ⟨t2, dPre.trans (ht1.trans ht2), rfl, by kic_simp_regs [t2, t1, hCR_OL],
      hMemEq, hqR, hTcR, by dsimp [t2, t1]; omega, fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        simp [t2, t1, RAMData.set, Function.update_of_ne hrg.2.2.2.2.2.2.1]
        exact (hFrR rg (by simp [hrg])).trans (hFrS9 rg (by simp [hrg]))⟩
  · have hWfEq : wordsFor w chLen = q + 1 := wordsFor_eq_div_add_one_of_mod_ne hw0 hrem0
    have hVQ_lt : c.data.mem (srcBase + q) < 2 ^ w := hWordsFit q (by omega)
    have hPowRemLt : 2 ^ rem < 2 ^ w := Nat.pow_lt_pow_right (by decide) hrem_lt
    have hFitShr : Fits w (c.data.mem (srcBase + q) >>> 1) := by unfold Fits; rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
    let outTail := (c.data.mem (srcBase + q) >>> 1) &&& (2 ^ rem - 1)
    have hOutTailEq : outTail = kiShrWord w c.data.mem srcBase srcLen q :=
      (kiShrWord_tail hw2 c.data.mem srcBase srcLen hPos (by dsimp [rem, chLen] at hrem0; omega)).symm
    have hFitOutTail : Fits w outTail := by
      rw [hOutTailEq]; exact lt_of_lt_of_le (bitsToNat_lt_two_pow _) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
    let rest6 : RAMProgram (linkRegs rChain r_A) :=
      [.branch (.eq regTmp2 regZero) (basePC + 78), .bin .shiftRight regTmp1 regTmp1 regOne,
       .bin .shiftLeft regTmp2 regOne regTmp2, .bin .sub regTmp2 regTmp2 regOne,
       .bin .and regTmp1 regTmp1 regTmp2, .store regCur regTmp1]
    have hPR6 : ProgAt p (tailPC + 1) rest6 := fun i hi => by
      have := hTail (1 + i) (by simp [rest6] at hi ⊢; omega)
      rw [Nat.add_assoc]; rcases i with _ | _ | _ | _ | _ | _ | i <;> first | exact this | (simp [rest6] at hi; omega)
    have hOKR6 : straightRunOK w rest6 t1 := by
      kic_simp_regs [rest6, t1, hCR_Z, hT1R, hCR_O, Nat.one_shiftLeft]
      exact ⟨hrem0, hFitShr, hPowRemLt, by unfold Fits; omega, hFitOutTail, trivial, trivial⟩
    have dR6 := straightCfgRun_dnq (w := w) (maxTime := maxTime) rest6 t1 hPR6 rfl (by simp [rest6, t1]; omega) hOKR6
    refine ⟨straightCfgRun rest6 t1, dPre.trans (ht1.trans (dR6.ramExec_eq (spec := spec))),
      by rw [straightRunOK_pc rest6 t1 hOKR6]; dsimp [t1, tailPC, copyPC, remPC, loopPC, rest6],
      by kic_simp_regs [rest6, t1, hCR_OL],
      by kic_simp_regs [rest6, t1, hT1R, hCR_O, hCurR, Nat.one_shiftLeft]; rw [hMemR]
         refine (congrArg (Function.update _ _) hOutTailEq).trans ?_
         rw [writeWords_range_succ, packBits_drop1_ofFn (by omega) _ _ _]
         congr 1; refine List.ext_getElem (by simp [chLen, hWfEq]) fun _ _ _ => ?_
         rw [List.getElem_map, List.getElem_range, List.getElem_ofFn],
      (straightCfgRun_queries rest6 t1).trans hqR,
      fun x hx => by
        kic_simp_regs_at hx [rest6, t1, hCurR, Finset.mem_insert]
        exact hx.elim (fun h => h ▸ Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)) (fun h => hTcR h),
      by rw [straightRunOK_time rest6 t1 hOKR6]; dsimp [t1, rest6]; omega,
      fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        rw [straightCfgRun_reg_frame rest6 t1 rg (by simp [rest6, writtenRegs, instrWrittenRegs, hrg])]
        simp [t1, RAMData.set, Function.update_of_ne hrg.2.2.2.2.2.2.1]
        exact (hFrR rg (by simp [hrg])).trans (hFrS9 rg (by simp [hrg]))⟩

/-! ### Multi-block syntactic `IsQueryBoundP` (`threeBlock_isQueryBoundP_fourSum2`,
`twoBlock_isQueryBoundP_twoSum`, `twoBlock_isQueryBoundP_twoSum_clamped`) -/

/-- Generic `WellFormedDispatchProg` for a 3-block `constBootHeader` program (`d₀ < d₁ < d₂`). -/
theorem wellFormedDispatchProg_threeBlock4 {r_R r_A : ℕ}
    (w cap0 cap1 cap2 cap3 abortPC : ℕ) (mode : CapMode)
    (seg0 seg1 seg2 seg3 : RAMProgram (linkRegs r_R r_A)) :
    let letD := queryDispatchLen mode
    let d₀ := 6 + seg0.length
    let d₁ := d₀ + letD + seg1.length
    let d₂ := d₁ + letD + seg2.length
    d₂ + letD ≤ abortPC →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁, d₂]) seg0 →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁, d₂]) seg1 →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁, d₂]) seg2 →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁, d₂]) seg3 →
    let p := constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 cap2 cap3 ++ seg0 ++
      queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC d₀ ++ seg1 ++
      queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC d₁ ++ seg2 ++
      queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC d₂ ++ seg3
    WellFormedDispatchProg w (2 ^ w - 1) mode p 6
      [(d₀, regALen, regOutLen, abortPC),
       (d₁, regALen, regOutLen, abortPC),
       (d₂, regALen, regOutLen, abortPC)] := by
  intro letD d₀ d₁ d₂ hAbortGe hAllow0 hAllow1 hAllow2 hAllow3 p
  have hPAll : ProgAt p 0 p := fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi]
  obtain ⟨h06, hS3_0⟩ := ProgAt.split_append hPAll
  obtain ⟨h05, hD2_0⟩ := ProgAt.split_append h06
  obtain ⟨h04, hS2_0⟩ := ProgAt.split_append h05
  obtain ⟨h03, hD1_0⟩ := ProgAt.split_append h04
  obtain ⟨h02, hS1_0⟩ := ProgAt.split_append h03
  obtain ⟨h01, hD0_0⟩ := ProgAt.split_append h02
  obtain ⟨hBoot, hS0_0⟩ := ProgAt.split_append h01
  have hS0 : ProgAt p 6 seg0 := by simpa using hS0_0
  have hD0 : ProgAt p d₀ (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC d₀) := by
    have hOff : 0 + (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 cap2 cap3 ++ seg0).length = d₀ := by
      simp [d₀]
    exact hOff ▸ hD0_0
  have hS1 : ProgAt p (d₀ + letD) seg1 := by
    have hOff : 0 + (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 cap2 cap3 ++ seg0 ++
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC d₀).length = d₀ + letD := by
      simp [d₀, letD, queryDispatchCode_length]; omega
    exact hOff ▸ hS1_0
  have hD1 : ProgAt p d₁ (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC d₁) := by
    have hOff : 0 + (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 cap2 cap3 ++ seg0 ++
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC d₀ ++ seg1).length = d₁ := by
      simp [d₁, d₀, letD, queryDispatchCode_length]; omega
    exact hOff ▸ hD1_0
  have hS2 : ProgAt p (d₁ + letD) seg2 := by
    have hOff : 0 + (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 cap2 cap3 ++ seg0 ++
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC d₀ ++ seg1 ++
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC d₁).length = d₁ + letD := by
      simp [d₁, d₀, letD, queryDispatchCode_length]; omega
    exact hOff ▸ hS2_0
  have hD2 : ProgAt p d₂ (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC d₂) := by
    have hOff : 0 + (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 cap2 cap3 ++ seg0 ++
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC d₀ ++ seg1 ++
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC d₁ ++ seg2).length = d₂ := by
      simp [d₂, d₁, d₀, letD, queryDispatchCode_length]; omega
    exact hOff ▸ hD2_0
  have hS3 : ProgAt p (d₂ + letD) seg3 := by
    have hOff : 0 + (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 cap2 cap3 ++ seg0 ++
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC d₀ ++ seg1 ++
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC d₁ ++ seg2 ++
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC d₂).length = d₂ + letD := by
      simp [d₂, d₁, d₀, letD, queryDispatchCode_length]; omega
    exact hOff ▸ hS3_0
  have hLenP : p.length = d₂ + letD + seg3.length := by
    simp [p, d₂, d₁, d₀, letD, queryDispatchCode_length]; omega
  have hAbVal : ValidCapTarget 6 letD [d₀, d₁, d₂] abortPC := by
    refine ⟨by omega, fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> omega
  refine
    { bootDone_pos := by decide
      no_boot_query := fun pc hpc ptr len o ol hp => by
        have hAt := hBoot pc (by simp; exact hpc)
        rw [Nat.zero_add] at hAt
        rcases pc with _ | _ | _ | _ | _ | _ | _
        any_goals omega
        all_goals (simp [constBootHeader] at hAt; rw [hp] at hAt; cases hAt)
      boot_step_pc := fun hpc hst => boot_step_pc_const hBoot hpc hst
      blocks_ge := fun blk hmem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl <;> omega
      blocks_disj := by
        simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
          List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨fun a ha => ?_, fun a ha => ?_, fun _ h => False.elim h⟩
        · rcases ha with rfl | rfl <;> left <;> omega
        · subst ha; left; omega
      blocks_ok := fun blk hmem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact ⟨hD0, rfl, sysReg_ne (by decide), sysReg_ne (by decide), rfl, hAbVal⟩
        · exact ⟨hD1, rfl, sysReg_ne (by decide), sysReg_ne (by decide), rfl, hAbVal⟩
        · exact ⟨hD2, rfl, sysReg_ne (by decide), sysReg_ne (by decide), rfl, hAbVal⟩
      inert_outside := fun pc hpc hge hOut => by
        have hN0 : ¬ (d₀ ≤ pc ∧ pc < d₀ + letD) := hOut d₀ (by simp)
        have hN1 : ¬ (d₁ ≤ pc ∧ pc < d₁ + letD) := hOut d₁ (by simp)
        have hN2 : ¬ (d₂ ≤ pc ∧ pc < d₂ + letD) := hOut d₂ (by simp)
        apply capInertInstr_of_instrAllowed
        by_cases hlt0 : pc < d₀
        · exact ProgAt.instrAllowed_of_range hS0 hAllow0 hpc hge (by dsimp [d₀] at hlt0 ⊢; omega)
        · by_cases hlt1 : pc < d₁
          · exact ProgAt.instrAllowed_of_range hS1 hAllow1 hpc (by omega) (by dsimp [d₁, d₀, letD] at hlt1 ⊢; omega)
          · by_cases hlt2 : pc < d₂
            · exact ProgAt.instrAllowed_of_range hS2 hAllow2 hpc (by omega) (by dsimp [d₂, d₁, letD] at hlt2 ⊢; omega)
            · exact ProgAt.instrAllowed_of_range hS3 hAllow3 hpc (by omega) (by omega) }

/-- Syntactic `IsQueryBoundP` for 3-block `CapMode.fourSum2` on all 4 classes of `(S₀ + S₁) + (S₂ + S₃)`. -/
theorem threeBlock_isQueryBoundP_fourSum2 {ι₀ ι₁ ι₂ ι₃ : Type}
    (S₀ : OracleSpec ι₀) (S₁ : OracleSpec ι₁) (S₂ : OracleSpec ι₂) (S₃ : OracleSpec ι₃)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec S₀.Domain] [BitCodec S₁.Domain] [BitCodec S₂.Domain] [BitCodec S₃.Domain]
    [BitCodec (Σ q : S₀.Domain, S₀.Range q)] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    [BitCodec (Σ q : S₂.Domain, S₂.Range q)] [BitCodec (Σ q : S₃.Domain, S₃.Range q)]
    {r_R r_A : ℕ} {w cap0 cap1 cap2 cap3 abortPC T : ℕ}
    {seg0 seg1 seg2 seg3 : RAMProgram (linkRegs r_R r_A)}
    (hw : 2 ≤ w)
    (cls : Fin 4) (dOut : Out) (x : In) :
    let letD := queryDispatchLen .fourSum2
    let d₀ := 6 + seg0.length
    let d₁ := d₀ + letD + seg1.length
    let d₂ := d₁ + letD + seg2.length
    d₂ + letD ≤ abortPC →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁, d₂]) seg0 →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁, d₂]) seg1 →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁, d₂]) seg2 →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁, d₂]) seg3 →
    let p := constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 cap2 cap3 ++ seg0 ++
      queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen abortPC d₀ ++ seg1 ++
      queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen abortPC d₁ ++ seg2 ++
      queryDispatchCode w (2 ^ w - 1) .fourSum2 regALen regOutLen abortPC d₂ ++ seg3
    IsQueryBoundP
      (evalOracleRAM (spec := (S₀ + S₁) + (S₂ + S₃)) w RAMMacros.none p dOut T x)
      (fun t => liftPred (clsPredFourSum2 cls) t = true)
      ((![cap0, cap1, cap2, cap3] : Fin 4 → ℕ) cls) := by
  intro letD d₀ d₁ d₂ hAbortGe hAllow0 hAllow1 hAllow2 hAllow3 p
  have hPBoot : ProgAt p 0 (constBootHeader w cap0 cap1 cap2 cap3) := by
    have hAll : ProgAt p 0 p := fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi]
    obtain ⟨h06, _⟩ := ProgAt.split_append hAll
    obtain ⟨h05, _⟩ := ProgAt.split_append h06
    obtain ⟨h04, _⟩ := ProgAt.split_append h05
    obtain ⟨h03, _⟩ := ProgAt.split_append h04
    obtain ⟨h02, _⟩ := ProgAt.split_append h03
    obtain ⟨h01, _⟩ := ProgAt.split_append h02
    exact (ProgAt.split_append h01).1
  let caps : Fin 4 → ℕ := ![cap0, cap1, cap2, cap3]
  have hCap : WellFormedCapProg ((S₀ + S₁) + (S₂ + S₃)) w (2 ^ w - 1) T .fourSum2 p 6
      [(d₀, regALen, regOutLen, abortPC),
       (d₁, regALen, regOutLen, abortPC),
       (d₂, regALen, regOutLen, abortPC)]
      clsPredFourSum2 cls (caps cls) (ConstBootInv cls (caps cls)) :=
    { wf_dispatch := wellFormedDispatchProg_threeBlock4 w cap0 cap1 cap2 cap3 abortPC .fourSum2
        seg0 seg1 seg2 seg3 hAbortGe hAllow0 hAllow1 hAllow2 hAllow3
      boot_ok := bootPrefixOK_const ((S₀ + S₁) + (S₂ + S₃)) w T p caps cls hPBoot
      mode_ok := modeSpec_fourSum2 S₀ S₁ S₂ S₃ hw
      cls_lt := by have := cls.isLt; simp [modeNumClasses] }
  exact isQueryBoundP_evalOracleRAM_of_wellFormed hCap dOut x

/-- Syntactic `IsQueryBoundP` for 2-block `CapMode.twoSum` (`constBootHeader`) starting from an
**arbitrary** `RAMSnapshot` `snap`. -/
theorem twoBlock_isQueryBoundP_twoSum_anySnap {ι₀ ι₁ : Type}
    (S₀ : OracleSpec ι₀) (S₁ : OracleSpec ι₁)
    [BitCodec S₀.Domain] [BitCodec S₁.Domain]
    [BitCodec (Σ q : S₀.Domain, S₀.Range q)] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    {r_R r_A : ℕ} {w cap0 cap1 abortPC T : ℕ}
    {seg0 seg1 seg2 : RAMProgram (linkRegs r_R r_A)}
    (hw : 1 ≤ w)
    (cls : Fin 2) (snap : RAMSnapshot (linkRegs r_R r_A)) (bs : List Bool) :
    let letD := queryDispatchLen .twoSum
    let d₀ := 6 + seg0.length
    let d₁ := d₀ + letD + seg1.length
    d₁ + letD ≤ abortPC →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁]) seg0 →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁]) seg1 →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁]) seg2 →
    let p := constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 0 0 ++ seg0 ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₀ ++ seg1 ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₁ ++ seg2
    IsQueryBoundP
      (evalRAMPhase (spec := S₀ + S₁) w RAMMacros.none p T snap bs)
      (fun t => liftPred (clsPredTwoSum ⟨cls.val, by omega⟩) t = true)
      ((![cap0, cap1, 0, 0] : Fin 4 → ℕ) ⟨cls.val, by omega⟩) := by
  intro letD d₀ d₁ hAbortGe hAllow0 hAllow1 hAllow2 p
  have hPAll : ProgAt p 0 p := fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi]
  obtain ⟨h04, hS2_0⟩ := ProgAt.split_append hPAll
  obtain ⟨h03, hD1_0⟩ := ProgAt.split_append h04
  obtain ⟨h02, hS1_0⟩ := ProgAt.split_append h03
  obtain ⟨h01, hD0_0⟩ := ProgAt.split_append h02
  obtain ⟨hBoot, hS0_0⟩ := ProgAt.split_append h01
  have hS0 : ProgAt p 6 seg0 := by simpa using hS0_0
  have hD0 : ProgAt p d₀ (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₀) := by
    have hOff : 0 + (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 0 0 ++ seg0).length = d₀ := by simp [d₀]
    exact hOff ▸ hD0_0
  have hS1 : ProgAt p (d₀ + letD) seg1 := by
    have hOff : 0 + (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 0 0 ++ seg0 ++
        queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₀).length = d₀ + letD := by
      simp [d₀, letD, queryDispatchCode_length]; omega
    exact hOff ▸ hS1_0
  have hD1 : ProgAt p d₁ (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₁) := by
    have hOff : 0 + (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 0 0 ++ seg0 ++
        queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₀ ++ seg1).length = d₁ := by
      simp [d₁, d₀, letD, queryDispatchCode_length]; omega
    exact hOff ▸ hD1_0
  have hS2 : ProgAt p (d₁ + letD) seg2 := by
    have hOff : 0 + (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 0 0 ++ seg0 ++
        queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₀ ++ seg1 ++
        queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₁).length = d₁ + letD := by
      simp [d₁, d₀, letD, queryDispatchCode_length]; omega
    exact hOff ▸ hS2_0
  have hLenP : p.length = d₁ + letD + seg2.length := by simp [p, d₁, d₀, letD, queryDispatchCode_length]; omega
  have hAbVal : ValidCapTarget 6 letD [d₀, d₁] abortPC := by
    refine ⟨by omega, fun d hd => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> omega
  let caps : Fin 4 → ℕ := ![cap0, cap1, 0, 0]
  let cls4 : Fin 4 := ⟨cls.val, by omega⟩
  have hWF : WellFormedDispatchProg w (2 ^ w - 1) .twoSum p 6
      [(d₀, regALen, regOutLen, abortPC), (d₁, regALen, regOutLen, abortPC)] :=
    { bootDone_pos := by decide
      no_boot_query := fun pc hpc ptr len o ol hp => by
        have hAt := hBoot pc (by simp; exact hpc); rw [Nat.zero_add] at hAt
        rcases pc with _ | _ | _ | _ | _ | _ | _
        any_goals omega
        all_goals (simp [constBootHeader] at hAt; rw [hp] at hAt; cases hAt)
      boot_step_pc := fun hpc hst => boot_step_pc_const hBoot hpc hst
      blocks_ge := fun blk hmem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; rcases hmem with rfl | rfl <;> omega
      blocks_disj := by
        simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
          List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨fun a ha => ?_, fun _ h => False.elim h⟩; subst ha; left; omega
      blocks_ok := fun blk hmem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨hD0, rfl, sysReg_ne (by decide), sysReg_ne (by decide), rfl, hAbVal⟩
        · exact ⟨hD1, rfl, sysReg_ne (by decide), sysReg_ne (by decide), rfl, hAbVal⟩
      inert_outside := fun pc hpc hge hOut => by
        have hN0 : ¬ (d₀ ≤ pc ∧ pc < d₀ + letD) := hOut d₀ (by simp)
        have hN1 : ¬ (d₁ ≤ pc ∧ pc < d₁ + letD) := hOut d₁ (by simp)
        apply capInertInstr_of_instrAllowed
        by_cases hlt0 : pc < d₀
        · exact ProgAt.instrAllowed_of_range hS0 hAllow0 hpc hge (by omega)
        · by_cases hlt1 : pc < d₁
          · exact ProgAt.instrAllowed_of_range hS1 hAllow1 hpc (by omega) (by omega)
          · exact ProgAt.instrAllowed_of_range hS2 hAllow2 hpc (by omega) (by omega) }
  have hCap : WellFormedCapProg (S₀ + S₁) w (2 ^ w - 1) T .twoSum p 6
      [(d₀, regALen, regOutLen, abortPC), (d₁, regALen, regOutLen, abortPC)]
      clsPredTwoSum cls4 (caps cls4) (ConstBootInv cls4 (caps cls4)) :=
    { wf_dispatch := hWF
      boot_ok := bootPrefixOK_const (S₀ + S₁) w T p caps cls4 hBoot
      mode_ok := modeSpec_twoSum S₀ S₁ hw
      cls_lt := by have := cls.isLt; simp [cls4, modeNumClasses]; omega }
  exact isQueryBoundP_evalRAMPhase_of_wellFormed hCap snap bs

/-- Syntactic `IsQueryBoundP` for 2-block `CapMode.twoSum` (`constBootHeader`, empty snapshot). -/
theorem twoBlock_isQueryBoundP_twoSum {ι₀ ι₁ : Type}
    (S₀ : OracleSpec ι₀) (S₁ : OracleSpec ι₁)
    [BitCodec S₀.Domain] [BitCodec S₁.Domain]
    [BitCodec (Σ q : S₀.Domain, S₀.Range q)] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    {r_R r_A : ℕ} {w cap0 cap1 abortPC T : ℕ}
    {seg0 seg1 seg2 : RAMProgram (linkRegs r_R r_A)}
    (hw : 1 ≤ w) (cls : Fin 2) (bs : List Bool) :
    let letD := queryDispatchLen .twoSum
    let d₀ := 6 + seg0.length
    let d₁ := d₀ + letD + seg1.length
    d₁ + letD ≤ abortPC →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁]) seg0 →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁]) seg1 →
    ProgAllowed (fun rg => !isProtectedCapReg rg) (ValidCapTarget 6 letD [d₀, d₁]) seg2 →
    let p := constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 0 0 ++ seg0 ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₀ ++ seg1 ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC d₁ ++ seg2
    IsQueryBoundP
      (evalRAMPhase (spec := S₀ + S₁) w RAMMacros.none p T (RAMSnapshot.empty (linkRegs r_R r_A)) bs)
      (fun t => liftPred (clsPredTwoSum ⟨cls.val, by omega⟩) t = true)
      ((![cap0, cap1, 0, 0] : Fin 4 → ℕ) ⟨cls.val, by omega⟩) :=
  twoBlock_isQueryBoundP_twoSum_anySnap S₀ S₁ hw cls (RAMSnapshot.empty (linkRegs r_R r_A)) bs

/-! ### Stateful cap-guarded phase evaluator (`evalPhaseAbort`) & `relocCallUnit2_exec_abortQB4` -/

/-- Evaluates a source-oracle computation `Z` into `unifSpec + specAnsAt spec_out ansOut` while
enforcing per-class caps `rCaps : Fin 4 → ℕ`: if a query `q_src` has `rCaps (srcCls q_src) = 0`,
aborts immediately via `K_abort`; otherwise decrements `rCaps (srcCls q_src)` and runs `simSrc q_src`. -/
@[expose] def evalPhaseAbort {ιSrc ιOut : Type}
    {spec_src : OracleSpec ιSrc} {spec_out : OracleSpec ιOut}
    [BitCodec spec_src.Domain] [BitCodec (Σ q : spec_src.Domain, spec_src.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansSrc : spec_src.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {α β : Type}
    (srcCls : spec_src.Domain → Fin 4)
    (simSrc : (q : spec_src.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : spec_src.Range q // ShortAnsAt spec_src ansSrc q a })
    (K_abort : OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_done : α → (Fin 4 → ℕ) → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (Z : OracleComp (unifSpec + specAnsAt spec_src ansSrc) α) :
    (Fin 4 → ℕ) → OracleComp (unifSpec + specAnsAt spec_out ansOut) β :=
  OracleComp.construct
    (C := fun _ => (Fin 4 → ℕ) → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (fun a rCaps => K_done a rCaps)
    (fun t _ rec rCaps =>
      match t with
      | .inl u =>
          (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (unifSpec.Range u)) >>=
          fun v => rec v rCaps
      | .inr q =>
          let cls := srcCls q
          if rCaps cls = 0 then K_abort
          else simSrc q >>= fun ans => rec ans (Function.update rCaps cls (rCaps cls - 1)))
    Z

theorem evalPhaseAbort_pure {ιSrc ιOut : Type}
    {spec_src : OracleSpec ιSrc} {spec_out : OracleSpec ιOut}
    [BitCodec spec_src.Domain] [BitCodec (Σ q : spec_src.Domain, spec_src.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansSrc : spec_src.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {α β : Type}
    (srcCls : spec_src.Domain → Fin 4)
    (simSrc : (q : spec_src.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : spec_src.Range q // ShortAnsAt spec_src ansSrc q a })
    (K_abort : OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_done : α → (Fin 4 → ℕ) → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (a : α) (rCaps : Fin 4 → ℕ) :
    evalPhaseAbort srcCls simSrc K_abort K_done (Pure.pure a) rCaps = K_done a rCaps := rfl

theorem evalPhaseAbort_bind {ιSrc ιOut : Type}
    {spec_src : OracleSpec ιSrc} {spec_out : OracleSpec ιOut}
    [BitCodec spec_src.Domain] [BitCodec (Σ q : spec_src.Domain, spec_src.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansSrc : spec_src.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {α β γ : Type}
    (srcCls : spec_src.Domain → Fin 4)
    (simSrc : (q : spec_src.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : spec_src.Range q // ShortAnsAt spec_src ansSrc q a })
    (K_abort : OracleComp (unifSpec + specAnsAt spec_out ansOut) γ)
    (K_done : β → (Fin 4 → ℕ) → OracleComp (unifSpec + specAnsAt spec_out ansOut) γ)
    (Z : OracleComp (unifSpec + specAnsAt spec_src ansSrc) α)
    (f : α → OracleComp (unifSpec + specAnsAt spec_src ansSrc) β)
    (rCaps : Fin 4 → ℕ) :
    evalPhaseAbort srcCls simSrc K_abort K_done (Z >>= f) rCaps =
      evalPhaseAbort srcCls simSrc K_abort
        (fun a rCaps' => evalPhaseAbort srcCls simSrc K_abort K_done (f a) rCaps') Z rCaps := by
  induction Z using OracleComp.inductionOn generalizing rCaps with
  | pure a => rfl
  | query_bind t mx ih =>
      rcases t with u | q
      · change ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (unifSpec.Range u)) >>=
            fun v => evalPhaseAbort srcCls simSrc K_abort K_done (mx v >>= f) rCaps) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut) (unifSpec.Range u)) >>=
            fun v => evalPhaseAbort srcCls simSrc K_abort
              (fun a rCaps' => evalPhaseAbort srcCls simSrc K_abort K_done (f a) rCaps') (mx v) rCaps)
        exact bind_congr fun v => ih v rCaps
      · change (if rCaps (srcCls q) = 0 then K_abort
            else simSrc q >>= fun ans =>
              evalPhaseAbort srcCls simSrc K_abort K_done (mx ans >>= f)
                (Function.update rCaps (srcCls q) (rCaps (srcCls q) - 1))) =
          (if rCaps (srcCls q) = 0 then K_abort
            else simSrc q >>= fun ans =>
              evalPhaseAbort srcCls simSrc K_abort
                (fun a rCaps' => evalPhaseAbort srcCls simSrc K_abort K_done (f a) rCaps')
                (mx ans) (Function.update rCaps (srcCls q) (rCaps (srcCls q) - 1)))
        split_ifs
        · rfl
        · exact bind_congr fun ans => ih ans _

/-- Unconditional 4-class `IsQueryBoundP` for `evalPhaseAbort` whenever `simSrc q` issues a single
query of class `srcCls q`. -/
theorem isQueryBoundP_evalPhaseAbort {ιSrc ιOut : Type}
    {spec_src : OracleSpec ιSrc} {spec_out : OracleSpec ιOut}
    [BitCodec spec_src.Domain] [BitCodec (Σ q : spec_src.Domain, spec_src.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansSrc : spec_src.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {clsP : Fin 4 → spec_out.Domain → Bool}
    {α β : Type}
    (srcCls : spec_src.Domain → Fin 4)
    (simSrc : (q : spec_src.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : spec_src.Range q // ShortAnsAt spec_src ansSrc q a })
    (hSimBind : ∀ (q : spec_src.Domain)
        (K : { a : spec_src.Range q // ShortAnsAt spec_src ansSrc q a } →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
        (caps : Fin 4 → ℕ),
      0 < caps (srcCls q) →
      (∀ a cls, IsQueryBoundP (K a) (fun t => liftPred (clsP cls) t = true)
        (Function.update caps (srcCls q) (caps (srcCls q) - 1) cls)) →
      ∀ cls, IsQueryBoundP (simSrc q >>= K) (fun t => liftPred (clsP cls) t = true) (caps cls))
    (K_abort : OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_done : α → (Fin 4 → ℕ) → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (extra : Fin 4 → ℕ)
    (hAbortQB : ∀ cls, IsQueryBoundP K_abort (fun t => liftPred (clsP cls) t = true) (extra cls))
    (Z : OracleComp (unifSpec + specAnsAt spec_src ansSrc) α)
    (rCaps : Fin 4 → ℕ)
    (hDoneQB : ∀ a rCaps', (∀ cls, rCaps' cls ≤ rCaps cls) →
      ∀ cls, IsQueryBoundP (K_done a rCaps') (fun t => liftPred (clsP cls) t = true)
        (rCaps' cls + extra cls)) :
    ∀ cls : Fin 4,
      IsQueryBoundP (evalPhaseAbort srcCls simSrc K_abort K_done Z rCaps)
        (fun t => liftPred (clsP cls) t = true) (rCaps cls + extra cls) := by
  induction Z using OracleComp.inductionOn generalizing rCaps with
  | pure a =>
      exact hDoneQB a rCaps (fun _ => le_rfl)
  | query_bind t mx ih =>
      rcases t with u | q
      · intro cls
        change IsQueryBoundP
          (liftM ((unifSpec + specAnsAt spec_out ansOut).query (.inl u)) >>=
            fun v => evalPhaseAbort srcCls simSrc K_abort K_done (mx v) rCaps) _ _
        rw [isQueryBoundP_query_bind_iff]
        simp only [liftPred, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
        exact fun v => ih v rCaps hDoneQB cls
      · change ∀ cls, IsQueryBoundP
          (if rCaps (srcCls q) = 0 then K_abort
            else simSrc q >>= fun ans =>
              evalPhaseAbort srcCls simSrc K_abort K_done (mx ans)
                (Function.update rCaps (srcCls q) (rCaps (srcCls q) - 1))) _ _
        split_ifs with h0
        · exact fun cls => isQueryBoundP_mono_nat (hAbortQB cls) (Nat.le_add_left _ _)
        · have hPos : 0 < rCaps (srcCls q) := Nat.pos_of_ne_zero h0
          let rCaps' := Function.update rCaps (srcCls q) (rCaps (srcCls q) - 1)
          have hLe : ∀ cls, rCaps' cls ≤ rCaps cls := fun cls => by
            dsimp [rCaps']
            by_cases hc : cls = srcCls q
            · subst hc; rw [Function.update_self]; omega
            · rw [Function.update_of_ne hc]
          refine hSimBind q _ (fun cls => rCaps cls + extra cls) (by omega) fun ans cls => ?_
          have hUpd : Function.update (fun c => rCaps c + extra c) (srcCls q)
              (rCaps (srcCls q) + extra (srcCls q) - 1) cls = rCaps' cls + extra cls := by
            dsimp [rCaps']
            by_cases hc : cls = srcCls q
            · subst hc; rw [Function.update_self, Function.update_self]; omega
            · rw [Function.update_of_ne hc, Function.update_of_ne hc]
          rw [hUpd]
          exact ih ans rCaps' (fun a rc hrc => hDoneQB a rc fun c => le_trans (hrc c) (hLe c)) cls

/-- **4-class cap-guarded `relocCallUnit2` execution engine (`relocCallUnit2_exec_abortQB4`):**
couples `relocCallUnit2` on `p₀` against `evalPhaseAbort` over `ramExec w p₀ T₀ c₀`, cleanly
handling both normal queries (`0 < rCaps (srcCls q_src)`) and cap-exhaustion aborts
(`rCaps (srcCls q_src) = 0`) in ONE single `CoupPureQB4`! -/
theorem relocCallUnit2_exec_abortQB4 {ιSrc ιOut : Type}
    {spec_src : OracleSpec ιSrc} {spec_out : OracleSpec ιOut}
    [BitCodec spec_src.Domain] [BitCodec (Σ q : spec_src.Domain, spec_src.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansSrc : spec_src.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {clsP : Fin 4 → spec_out.Domain → Bool}
    {r₀ r_A : ℕ} {β : Type}
    (emb : Fin r₀ → Fin rChain) (hInj : Function.Injective emb)
    (bankReg : Fin (linkRegs rChain r_A))
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    {w T₀ Q₀ Sp₀ maxTime : ℕ}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {p : RAMProgram (linkRegs rChain r_A)}
    (srcCls : spec_src.Domain → Fin 4)
    (simSrc : (q : spec_src.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : spec_src.Range q // ShortAnsAt spec_src ansSrc q a })
    (Inv_ext : ℕ → ℕ → (Fin 4 → ℕ) → (Fin 4 → ℕ) → RAMCfg (linkRegs rChain r_A) → Prop)
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (K_abort : OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_cont : List Bool → RAMCfg r₀ → (Fin 4 → ℕ) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_none : (Fin 4 → ℕ) → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hw : 1 ≤ w)
    (hEndBank : bankBase + bankSize ≤ 2 ^ w)
    (hBankFit : Fits w bankBase)
    (hBankSzFit : Fits w bankSize)
    (hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w)
    (hProg : ProgAt p basePC
      (relocCallUnit2 (r_A := r_A) emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    (hInvStep : ∀ {tRem₁ tRem₂ qRem : ℕ} {rCaps caps : Fin 4 → ℕ}
        {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tRem₁ qRem rCaps caps c₁ →
      tRem₂ + 1 ≤ tRem₁ →
      c₂.time ≤ c₁.time + 2 →
      c₂.queries = c₁.queries →
      c₂.touched ⊆ c₁.touched ∪ Finset.Ico bankBase (bankBase + bankSize) →
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ≠ regTmp1 → (∀ i : Fin r₀, rg ≠ fR (emb i)) →
        c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
        c₂.data.mem addr = c₁.data.mem addr) →
      (∀ addr, bankBase ≤ addr → addr < bankBase + bankSize → c₂.data.mem addr < 2 ^ w) →
      Inv_ext tRem₂ qRem rCaps caps c₂)
    (hInvBank : ∀ {tRem qRem : ℕ} {rCaps caps : Fin 4 → ℕ}
        {c_L : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tRem qRem rCaps caps c_L → c_L.data.regs bankReg = bankBase)
    (hTimeBudget : ∀ {tRem qRem : ℕ} {rCaps caps : Fin 4 → ℕ}
        {c_L : RAMCfg (linkRegs rChain r_A)},
      Inv_ext tRem qRem rCaps caps c_L → c_L.time + 16 ≤ maxTime)
    (hQueryAbort : ∀ (qRem : ℕ) (rCaps caps : Fin 4 → ℕ) (c₀ : RAMCfg r₀)
        (c_q : RAMCfg (linkRegs rChain r_A))
        (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
        (q_src : spec_src.Domain) (rem : List Bool),
      rCaps (srcCls q_src) = 0 →
      RAMDataFits w c₀.data →
      BitCodec.decode (α := spec_src.Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) =
          some (q_src, rem) →
      c_q.pc = qCallPC →
      c_q.data.regs regZero = 0 →
      c_q.data.regs regALen = c₀.data.regs len →
      bankBase ≤ c_q.data.regs regAPtr →
      c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ bankBase + bankSize →
      unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) →
      (∃ c_pre : RAMCfg (linkRegs rChain r_A),
        Inv_ext (T₀ - c₀.time) (qRem + 1) rCaps caps c_pre ∧
        c_q.time ≤ c_pre.time + 11 ∧
        c_q.queries = c_pre.queries ∧
        c_q.touched = c_pre.touched ∧
        c_q.data.mem = c_pre.data.mem ∧
        ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
          c_q.data.regs rg = c_pre.data.regs rg) →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_q))
        K_abort)
    (hQuery : ∀ (qRem : ℕ) (rCaps caps : Fin 4 → ℕ) (c₀ : RAMCfg r₀)
        (c_q : RAMCfg (linkRegs rChain r_A))
        (ptr len outR outLen : Fin r₀) (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length)
        (q_src : spec_src.Domain) (rem : List Bool)
        (K_after : { a : spec_src.Range q_src // ShortAnsAt spec_src ansSrc q_src a } →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      let dispPC := relocCallDispPC2 basePC p₀
      let rCaps' := Function.update rCaps (srcCls q_src) (rCaps (srcCls q_src) - 1)
      let caps' := Function.update caps (srcCls q_src) (caps (srcCls q_src) - 1)
      0 < rCaps (srcCls q_src) →
      RAMDataFits w c₀.data →
      (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen) →
      p₀[c₀.pc]? = some (.query ptr len outR outLen) →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      c₀.queries + (qRem + 1) ≤ Q₀ →
      BitCodec.decode (α := spec_src.Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) =
          some (q_src, rem) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr)
        (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize) →
      (∀ ans : { a : spec_src.Range q_src // ShortAnsAt spec_src ansSrc q_src a },
        let bits := BitCodec.encode (⟨q_src, ans.1⟩ : Σ q', spec_src.Range q')
        c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length ≤ T₀ ∧
        Fits w bits.length ∧
        (∀ x ∈ Finset.Ico (c₀.data.regs outR)
          (c₀.data.regs outR + (packBits w bits).length), x < bankSize)) →
      c_q.pc = qCallPC →
      c_q.data.regs regZero = 0 →
      c_q.data.regs regALen = c₀.data.regs len →
      bankBase ≤ c_q.data.regs regAPtr →
      c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ bankBase + bankSize →
      unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
        unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) →
      c_q.data.regs regAOut =
        (if c₀.data.regs outR < bankSize then c₀.data.regs outR + bankBase else bankBase) →
      c_q.data.regs regRetIdx = k →
      (∀ i : Fin r₀, c_q.data.regs (fR (emb i)) = c₀.data.regs i) →
      (∀ u < bankSize, c_q.data.mem (bankBase + u) = c₀.data.mem u) →
      (∃ c_pre : RAMCfg (linkRegs rChain r_A),
        Inv_ext (T₀ - c₀.time) (qRem + 1) rCaps caps c_pre ∧
        c_q.time ≤ c_pre.time + 11 ∧
        c_q.queries = c_pre.queries ∧
        c_q.touched = c_pre.touched ∧
        c_q.data.mem = c_pre.data.mem ∧
        ∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) →
          c_q.data.regs rg = c_pre.data.regs rg) →
      (∀ (ans : { a : spec_src.Range q_src // ShortAnsAt spec_src ansSrc q_src a })
         (c_d : RAMCfg (linkRegs rChain r_A)),
        let bits := BitCodec.encode (⟨q_src, ans.1⟩ : Σ q', spec_src.Range q')
        let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
        c_d.pc = dispPC →
        c_d.data.regs regZero = 0 →
        c_d.data.regs regOutLen = bits.length →
        c_d.data.regs regRetIdx = k →
        (∀ i : Fin r₀, c_d.data.regs (fR (emb i)) = c₀.data.regs i) →
        (∀ u < bankSize, c_d.data.mem (bankBase + u) =
          writeWords c₀.data.mem (c₀.data.regs outR) (packBits w bits) u) →
        c_d.time + 2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2 ≤ maxTime →
        (∀ c_L' : RAMCfg (linkRegs rChain r_A),
          c_L'.time ≤ c_d.time + 2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2 →
          c_L'.queries = c_d.queries →
          c_L'.touched = c_d.touched →
          c_L'.data.mem = c_d.data.mem →
          (∀ rg : Fin (linkRegs rChain r_A),
            rg ≠ regTmp1 → rg ≠ fR (emb outLen) → c_L'.data.regs rg = c_d.data.regs rg) →
          Inv_ext (T₀ - tNext) qRem rCaps' caps' c_L') →
        CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_d))
          (K_after ans)) →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_q))
        (simSrc q_src >>= K_after))
    (hExit : ∀ (qRem : ℕ) (rCaps caps : Fin 4 → ℕ)
        (out₀ : List Bool) (c₀_end : RAMCfg r₀)
        (c_pre c_ex : RAMCfg (linkRegs rChain r_A)),
      RAMDataFits w c₀_end.data →
      c₀_end.time ≤ T₀ →
      c₀_end.queries + qRem ≤ Q₀ →
      post₀ out₀ ⟨c₀_end.data, c₀_end.touched⟩ →
      (∃ tPre, Inv_ext tPre qRem rCaps caps c_pre ∧
        T₀ - c₀_end.time + (1 + wordsFor w out₀.length) ≤ tPre) →
      c_ex.pc = exitPC →
      c_ex.data.regs regZero = 0 →
      c_ex.data.regs regALen = out₀.length →
      bankBase ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen) ≤ bankBase + bankSize →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) (c_ex.data.regs regALen) = out₀ →
      (∀ i : Fin r₀, c_ex.data.regs (fR (emb i)) = c₀_end.data.regs i) →
      (∀ u < bankSize, c_ex.data.mem (bankBase + u) = c₀_end.data.mem u) →
      c_ex.time ≤ c_pre.time + 6 →
      c_ex.queries = c_pre.queries →
      c_ex.touched = c_pre.touched →
      c_ex.data.mem = c_pre.data.mem →
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regAPtr, regALen] : List _) → c_ex.data.regs rg = c_pre.data.regs rg) →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_ex))
        (K_cont out₀ c₀_end rCaps)) :
    ∀ {fuel : ℕ} {c₀ : RAMCfg r₀} {c_L : RAMCfg (linkRegs rChain r_A)} {rCaps caps : Fin 4 → ℕ},
      RAMDataFits w c₀.data →
      ramRunHaltsAt spec_src w p₀ T₀ Q₀ Sp₀ ansSrc
        (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀ →
      c_L.pc = basePC + callOff2 p₀ c₀.pc →
      c_L.data.regs regZero = 0 →
      (∀ i : Fin r₀, c_L.data.regs (fR (emb i)) = c₀.data.regs i) →
      (∀ u < bankSize, c_L.data.mem (bankBase + u) = c₀.data.mem u) →
      Inv_ext (T₀ - c₀.time) (Q₀ - c₀.queries) rCaps caps c_L →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_L))
        (evalPhaseAbort srcCls simSrc K_abort
          (fun o₀ rCaps' => match o₀ with
            | some (out₀, c₀_end) => K_cont out₀ c₀_end rCaps'
            | none => K_none rCaps')
          (simulateQ (restrictAnsAt (spec := spec_src) ansSrc)
            (ramExec (spec := spec_src) w p₀ T₀ c₀))
          rCaps) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hH; exact False.elim hH
  | succ fuel ih =>
      intro c₀ c_L rCaps caps hFits₀ hH hpcL hZero hRegs hMem hInv
      have hc₀T : c₀.time ≤ T₀ := hH.1
      have hc₀Q : c₀.queries ≤ Q₀ := hH.2.1
      have hTB := hTimeBudget hInv
      have hBReg := hInvBank hInv
      rcases relocCall2_step_classify spec_src spec_out emb hInj (bankReg := bankReg) (maxTime_L := maxTime)
          (by omega) hEndBank hBankFit hBankSzFit hProg hH hpcL hZero hRegs hMem hBReg with
        ⟨c₀', hSW, hH', hts, hqs, hStepL⟩ |
        ⟨d, s, c₀_next, hp₀, hPre0, hSW, hHv, hTQv, hStepL⟩ |
        ⟨ptr, len, outR, outLen, k, q_src, rem, hp₀, ⟨hk, hSite⟩, hPreQ, hPreT, hFitIn₀,
          hIcoIn, hDec, hAns₀, hStubL⟩ |
        ⟨ptr, len, outBits, c₀', hp₀, hSW, hts, hPreT, hFitH, _, hPost, hStubL⟩
      · -- `detStep`
        obtain ⟨c_L', hExL, hpcL', hRegs', hFrR, hMem', hMemO, htL', hqL', hTcL'⟩ :=
          hStepL (by omega)
        have hc₀T_lt : c₀.time < T₀ := by
          cases fuel with
          | zero => exact False.elim hH'
          | succ _ => have := hH'.1; omega
        have hEx₀ : ramExec (spec := spec_src) w p₀ T₀ c₀ =
            ramExec (spec := spec_src) w p₀ T₀ c₀' := by
          rw [ramExec_step w p₀ T₀ c₀ hc₀T_lt, hSW, pure_bind]
        have hFits' : RAMDataFits w c₀'.data :=
          (ramDataFits_ramStepWithin hFits₀ (by rw [hSW]; simp)).1 _ rfl
        have hZ' : c_L'.data.regs regZero = 0 :=
          (hFrR regZero (sysReg_ne (by decide)) fun _ => sysReg_ne_fR 0 (by decide) _).trans hZero
        have hInv' : Inv_ext (T₀ - c₀'.time) (Q₀ - c₀'.queries) rCaps caps c_L' := by
          rw [hqs]
          exact hInvStep hInv (by omega) htL' hqL' hTcL' hFrR hMemO (fun addr h1 h2 => by
            have hEq : bankBase + (addr - bankBase) = addr := by omega
            rw [← hEq, hMem' (addr - bankBase) (by omega)]
            exact hFits'.2 _)
        rw [hExL, hEx₀]
        exact ih hFits' hH' hpcL' hZ' hRegs' hMem' hInv'
      · -- `randStep`
        obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by omega)
        have hc₀T_lt : c₀.time < T₀ := by omega
        have hSimL : simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime c_L) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut)
              (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut)
              (Fin (c₀.data.regs s + 1))) >>= fun v =>
            simulateQ (restrictAnsAt (spec := spec_out) ansOut)
              (ramExec (spec := spec_out) w p maxTime (c_L_next v))) := by
          rw [hExL, simulateQ_bind]
          change (restrictAnsAt (spec := spec_out) ansOut (.inl (c₀.data.regs s)) >>= _) = _
          simp [restrictAnsAt]
        have hSimR : simulateQ (restrictAnsAt (spec := spec_src) ansSrc)
            (ramExec (spec := spec_src) w p₀ T₀ c₀) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt spec_src ansSrc)
              (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + specAnsAt spec_src ansSrc)
              (Fin (c₀.data.regs s + 1))) >>= fun v =>
            simulateQ (restrictAnsAt (spec := spec_src) ansSrc)
              (ramExec (spec := spec_src) w p₀ T₀ (c₀_next v))) := by
          rw [ramExec_step w p₀ T₀ c₀ hc₀T_lt, hSW, bind_assoc]
          simp only [pure_bind, simulateQ_bind]
          rfl
        rw [hSimL, hSimR]
        change CoupPureQB4 _ Rel_final caps _
          ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut)
              (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + specAnsAt spec_out ansOut)
              (Fin (c₀.data.regs s + 1))) >>= fun v =>
            evalPhaseAbort srcCls simSrc K_abort _
              (simulateQ (restrictAnsAt (spec := spec_src) ansSrc)
                (ramExec (spec := spec_src) w p₀ T₀ (c₀_next v))) rCaps)
        refine CoupPureQB4.query_inl (c₀.data.regs s) (fun _ => rfl) _ _ fun v => ?_
        obtain ⟨htv, hqv, hMem₀v⟩ := hTQv v
        obtain ⟨hpcLv, hRegsv, hFrv, hMemv, htLv, hqLv, hTcLv⟩ := hBrL v
        have hMemSv : RAMStep.next (c₀_next v) ∈
            supportAnsAt (spec := spec_src) ansSrc
              (ramStepWithin (spec := spec_src) w RAMMacros.none T₀ p₀ c₀) := by
          rw [hSW, supportAnsAt, simulateQ_bind]
          rw [mem_support_bind_iff]
          exact ⟨v, by simp [restrictAnsAt], by simp⟩
        have hFitsV : RAMDataFits w (c₀_next v).data :=
          (ramDataFits_ramStepWithin hFits₀ (supportAnsAt_subset_support ansSrc _ hMemSv)).1 _ rfl
        have hZv : (c_L_next v).data.regs regZero = 0 :=
          (hFrv regZero fun _ => sysReg_ne_fR 0 (by decide) _).trans hZero
        have hInvV : Inv_ext (T₀ - (c₀_next v).time) (Q₀ - (c₀_next v).queries) rCaps caps (c_L_next v) := by
          rw [hqv]
          exact hInvStep hInv (by omega) (by omega) hqLv (by rw [hTcLv]; exact Finset.subset_union_left)
            (fun rg _ hrg => hFrv rg hrg) (fun addr _ => by rw [hMemv]) (fun addr h1 h2 => by
              have hEq : bankBase + (addr - bankBase) = addr := by omega
              rw [hMemv, ← hEq, hMem (addr - bankBase) (by omega)]
              exact hFits₀.2 _)
        exact ih hFitsV (hHv v) hpcLv hZv hRegsv
          (fun u hu => by rw [hMemv, hMem₀v]; exact hMem u hu) hInvV
      · -- `queryStep`
        obtain ⟨c_q, hExQ, hpcQ, hMemQ, hqQ, hTcQ, htQ, hALQ, hAPGe, hAPEnd, hUnpQ, hAOQ, hRetQ, hFrQ⟩ :=
          hStubL (by unfold Fits; omega) (by omega)
        have hRegsQ : ∀ i : Fin r₀, c_q.data.regs (fR (emb i)) = c₀.data.regs i := fun i =>
          (hFrQ (fR (emb i)) (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨(sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm,
              (sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm⟩)).trans (hRegs i)
        have hQRemEq : Q₀ - c₀.queries = (Q₀ - (c₀.queries + 1)) + 1 := by omega
        have hInvPre : Inv_ext (T₀ - c₀.time) ((Q₀ - (c₀.queries + 1)) + 1) rCaps caps c_L := by
          rwa [← hQRemEq]
        have hZQ : c_q.data.regs regZero = 0 :=
          (hFrQ regZero (by simp [sysReg, Fin.ext_iff])).trans hZero
        have hMemQBank : ∀ u < bankSize, c_q.data.mem (bankBase + u) = c₀.data.mem u := by
          intro u hu; rw [hMemQ]; exact hMem u hu
        have hc₀T_lt : c₀.time < T₀ := by omega
        have hStepEq : ramStepWithin (spec := spec_src) w RAMMacros.none T₀ p₀ c₀ =
            ((OracleSpec.query (spec := unifSpec + spec_src) (.inr q_src) :
              OracleComp (unifSpec + spec_src) (spec_src.Range q_src)) >>= fun a =>
              let bits := BitCodec.encode (⟨q_src, a⟩ : Σ q', spec_src.Range q')
              let ws := packBits w bits
              if c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ ∧ Fits w bits.length ∧
                  Fits w (c₀.data.regs outR + ws.length) then
                pure (.next
                  { pc := c₀.pc + 1
                    data := ⟨Function.update c₀.data.regs outLen bits.length,
                      writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
                    time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
                    queries := c₀.queries + 1
                    touched := c₀.touched ∪
                      Finset.Ico (c₀.data.regs ptr)
                        (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                      Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) })
              else pure .fault) := by
          unfold ramStepWithin ramStep
          have hPreCost : ramInstrPreCost w RAMMacros.none (RAMInstr.query ptr len outR outLen)
              c₀.data.regs = 1 + wordsFor w (c₀.data.regs len) := rfl
          have hPreT' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
          rw [hp₀]
          simp only [hPreCost, hPreT', ↓reduceIte, hFitIn₀, hDec, bind_assoc]
          refine bind_congr fun a => ?_
          split_ifs with h1 h2 h3
          · simp only [pure_bind, h2.1, ↓reduceIte]
          · simp only [pure_bind]; split_ifs with hT
            · exact absurd ⟨hT, h1.1, h1.2⟩ h2
            · rfl
          · exact absurd ⟨h3.2.1, h3.2.2⟩ h1
          · simp
        have hSimR : simulateQ (restrictAnsAt (spec := spec_src) ansSrc)
            (ramExec (spec := spec_src) w p₀ T₀ c₀) =
          ((OracleSpec.query (spec := unifSpec + specAnsAt spec_src ansSrc) (.inr q_src) :
            OracleComp (unifSpec + specAnsAt spec_src ansSrc)
              { a : spec_src.Range q_src // ShortAnsAt spec_src ansSrc q_src a }) >>= fun ans =>
            let bits := BitCodec.encode (⟨q_src, ans.1⟩ : Σ q', spec_src.Range q')
            let ws := packBits w bits
            let c₀' : RAMCfg r₀ :=
              { pc := c₀.pc + 1
                data := ⟨Function.update c₀.data.regs outLen bits.length,
                  writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
                time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
                queries := c₀.queries + 1
                touched := c₀.touched ∪
                  Finset.Ico (c₀.data.regs ptr)
                    (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                  Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
            simulateQ (restrictAnsAt (spec := spec_src) ansSrc)
              (ramExec (spec := spec_src) w p₀ T₀ c₀')) := by
          rw [ramExec_step w p₀ T₀ c₀ hc₀T_lt, hStepEq, bind_assoc, simulateQ_bind,
            simulateQ_spec_query]
          dsimp only [restrictAnsAt]
          rw [map_eq_bind_pure_comp, bind_assoc]
          refine bind_congr fun ans => ?_
          simp only [Function.comp_apply, pure_bind]
          obtain ⟨hFitB, hFitO, htA, _, _⟩ := hAns₀ ans.1 ans.2
          split_ifs with hC
          · rfl
          · exact absurd ⟨htA, hFitB, hFitO⟩ hC
        rw [hExQ, hSimR]
        change CoupPureQB4 _ Rel_final caps _
          (if rCaps (srcCls q_src) = 0 then K_abort
            else simSrc q_src >>= fun ans =>
              evalPhaseAbort srcCls simSrc K_abort _
                (simulateQ (restrictAnsAt (spec := spec_src) ansSrc)
                  (ramExec (spec := spec_src) w p₀ T₀ _))
                (Function.update rCaps (srcCls q_src) (rCaps (srcCls q_src) - 1)))
        by_cases hZeroCap : rCaps (srcCls q_src) = 0
        · simp only [hZeroCap, ↓reduceIte]
          exact hQueryAbort (Q₀ - (c₀.queries + 1)) rCaps caps c₀ c_q ptr len outR outLen k hk
            q_src rem hZeroCap hFits₀ hDec hpcQ hZQ hALQ hAPGe hAPEnd hUnpQ
            ⟨c_L, hInvPre, htQ, hqQ, hTcQ, hMemQ, hFrQ⟩
        · simp only [hZeroCap, ↓reduceIte]
          have hPosCap : 0 < rCaps (srcCls q_src) := Nat.pos_of_ne_zero hZeroCap
          refine hQuery (Q₀ - (c₀.queries + 1)) rCaps caps c₀ c_q ptr len outR outLen k hk
            q_src rem _ hPosCap hFits₀ hSite hp₀ hPreT (by omega) hDec hIcoIn
            (fun ans => by
              obtain ⟨hFitB, _, htA, hIcoO, _⟩ := hAns₀ ans.1 ans.2
              exact ⟨htA, hFitB, hIcoO⟩)
            hpcQ hZQ hALQ hAPGe hAPEnd hUnpQ hAOQ hRetQ hRegsQ hMemQBank
            ⟨c_L, hInvPre, htQ, hqQ, hTcQ, hMemQ, hFrQ⟩
            fun ans c_d hpcD hZD hOLD hRetD hRegsD hMemD hTimeD hInvD => ?_
          obtain ⟨hFitB, hFitO, htA, _, hHNext⟩ := hAns₀ ans.1 ans.2
          let bits := BitCodec.encode (⟨q_src, ans.1⟩ : Σ q', spec_src.Range q')
          let ws := packBits w bits
          let c₀' : RAMCfg r₀ :=
            { pc := c₀.pc + 1
              data := ⟨Function.update c₀.data.regs outLen bits.length,
                writeWords c₀.data.mem (c₀.data.regs outR) ws⟩
              time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length
              queries := c₀.queries + 1
              touched := c₀.touched ∪
                Finset.Ico (c₀.data.regs ptr)
                  (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length) }
          have hFitsNext : RAMDataFits w c₀'.data :=
            ⟨fun i => by
              by_cases hi : i = outLen
              · subst hi; simp only [c₀', Function.update_self]; exact hFitB
              · simp [c₀', Function.update_of_ne hi, hFits₀.1 i],
             fun a => writeWords_packBits_lt hFits₀.2 _ _ a⟩
          obtain ⟨c_L', hExD, hpcL', hMemL', hqL', hTcL', htL', hOutLD, hFrD⟩ :=
            relocCallDisp2_exec (spec := spec_out) (w := w) (maxTime := maxTime)
              emb bankReg bankBase bankSize basePC qCallPC exitPC faultPC p₀
              hProg hk hSite hSitesLt c_d hpcD hRetD hTimeD
          have hZ' : c_L'.data.regs regZero = 0 :=
            (hFrD regZero (sysReg_ne (by decide)) (sysReg_ne_fR 0 (by decide) _)).trans hZD
          have hRegs' : ∀ i : Fin r₀, c_L'.data.regs (fR (emb i)) = c₀'.data.regs i := by
            intro i
            dsimp only [c₀']
            by_cases hi : i = outLen
            · subst hi; rw [Function.update_self, hOutLD, hOLD]
            · rw [Function.update_of_ne hi]
              refine (hFrD (fR (emb i)) (sysReg_ne_fR _ _ _).symm fun hEq =>
                hi (hInj (fR_injective hEq))).trans (hRegsD i)
          have hMem' : ∀ u < bankSize, c_L'.data.mem (bankBase + u) = c₀'.data.mem u := by
            intro u hu; rw [hMemL']; exact hMemD u hu
          have hInv' := hInvD c_L' htL' hqL' hTcL' hMemL' hFrD
          rw [hExD]
          exact ih hFitsNext hHNext hpcL' hZ' hRegs' hMem' hInv'
      · -- `haltStep`
        obtain ⟨c_ex, hExH, hpcH, hMemH, hqH, hTcH, htH, hALH, hAPGe, hAPEnd, hUnpH, hFrH⟩ :=
          hStubL (by omega)
        have hRegsH : ∀ i : Fin r₀, c_ex.data.regs (fR (emb i)) = c₀.data.regs i := fun i =>
          (hFrH (fR (emb i)) (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨(sysReg_ne_fR _ _ _).symm, (sysReg_ne_fR _ _ _).symm⟩)).trans (hRegs i)
        have hc₀T_lt : c₀.time < T₀ := by omega
        have hSimR : simulateQ (restrictAnsAt (spec := spec_src) ansSrc)
            (ramExec (spec := spec_src) w p₀ T₀ c₀) = pure (some (outBits, c₀')) := by
          rw [ramExec_step w p₀ T₀ c₀ hc₀T_lt, hSW, pure_bind, simulateQ_pure]
        have hFitsEnd : RAMDataFits w c₀'.data :=
          (ramDataFits_ramStepWithin hFits₀ (by rw [hSW]; simp)).2 outBits c₀' rfl
        have hZH : c_ex.data.regs regZero = 0 :=
          (hFrH regZero (by simp [sysReg, Fin.ext_iff])).trans hZero
        have hPreT' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
        have hHaltEq : c₀' = { c₀ with
            time := c₀.time + 1 + wordsFor w (c₀.data.regs len)
            touched := c₀.touched ∪ Finset.Ico (c₀.data.regs ptr)
              (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) } := by
          have hMemS : RAMStep.halt outBits c₀' ∈
              support (ramStepWithin (spec := spec_src) w RAMMacros.none T₀ p₀ c₀) := by
            rw [hSW]; simp
          unfold ramStepWithin ramStep at hMemS
          rw [hp₀] at hMemS
          simp only [ramInstrPreCost, hPreT', hPreT, ↓reduceIte, hFitH, pure_bind, support_pure,
            Set.mem_singleton_iff, RAMStep.halt.injEq] at hMemS
          exact hMemS.2
        have hOutLenEq : outBits.length = c₀.data.regs len := by
          rw [hts, unpackWords_length (by omega)]
        have hMemHBank : ∀ u < bankSize, c_ex.data.mem (bankBase + u) = c₀'.data.mem u := by
          intro u hu; rw [hMemH, hHaltEq]; exact hMem u hu
        have hRegsH' : ∀ i : Fin r₀, c_ex.data.regs (fR (emb i)) = c₀'.data.regs i := by
          intro i; rw [hHaltEq]; exact hRegsH i
        have hQEnd : c₀'.queries + (Q₀ - c₀.queries) ≤ Q₀ := by
          rw [hHaltEq]; dsimp; have := hH.2.1; omega
        have hTEnd : c₀'.time ≤ T₀ := by rw [hHaltEq]; exact hPreT
        have hTPreLe : T₀ - c₀'.time + (1 + wordsFor w outBits.length) ≤ T₀ - c₀.time := by
          rw [hHaltEq, hOutLenEq]; dsimp; omega
        rw [hExH, hSimR]
        change CoupPureQB4 _ Rel_final caps _ (K_cont outBits c₀' rCaps)
        exact hExit (Q₀ - c₀.queries) rCaps caps outBits c₀' c_L c_ex hFitsEnd
          hTEnd hQEnd hPost ⟨T₀ - c₀.time, hInv, hTPreLe⟩
          hpcH hZH (hALH.trans hOutLenEq.symm) hAPGe hAPEnd hUnpH hRegsH' hMemHBank htH hqH hTcH hMemH hFrH

/-- Direct `primSpec` query execution through `fastShiftLeft1Code` + `queryDispatchCode` +
`fastShiftRight1Code`: polymorphic in `mode ∈ {.fourSum2, .twoSum}` so both `FlatKeyIndClose1`
(`GapSig`/`GapDh`) and `FlatKeyIndClose2` (`KemShCr`) reuse it verbatim!
Total steps: `2 * Δt ≤ 19 * nw_q + 19 * nw_ans + 106` (`≤ 9.5 * nw_q + 9.5 * nw_ans + 53`). -/
theorem kiRPrimCall_exec {ιSrc ιOut : Type}
    {spec_src : OracleSpec ιSrc} {spec_out : OracleSpec ιOut}
    [BitCodec spec_src.Domain] [BitCodec (Σ q : spec_src.Domain, spec_src.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ}
    {r_A w slotWords maxTime abortPC prePC : ℕ}
    {mode : CapMode} {p : RAMProgram (linkRegs rChain r_A)}
    (G_geom : BankGeom w slotWords)
    (hNotU : mode ≠ .uncapped)
    (hCls0 : 0 < modeNumClasses mode)
    (hProgShl : ProgAt p prePC (fastShiftLeft1Code (hubBuf1Addr w) prePC))
    (hProgPrep : ProgAt p (prePC + 78)
      [ .const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w) ])
    (hProgDisp : ProgAt p (prePC + 80)
      (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC (prePC + 80)))
    (hProgShr : ProgAt p (prePC + 80 + queryDispatchLen mode)
      (fastShiftRight1Code (hubBuf2Addr w) (prePC + 80 + queryDispatchLen mode)))
    {q_src : spec_src.Domain} {q_out : spec_out.Domain} {rem : List Bool}
    (hFwdDec : ∀ bs, BitCodec.decode (α := spec_src.Domain) bs = some (q_src, rem) →
      BitCodec.decode (α := spec_out.Domain) (false :: bs) = some (q_out, rem))
    (hTag0 : ∀ v, v < 2 ^ w → v.testBit 0 = false →
      (q_src_b1 : v.testBit 1 = false) → leafBitTag mode 0 v)
    (hCast : spec_out.Range q_out → spec_src.Range q_src)
    (hCastBits : ∀ a : spec_out.Range q_out,
      BitCodec.encode (⟨q_out, a⟩ : Σ q', spec_out.Range q') =
        false :: BitCodec.encode (⟨q_src, hCast a⟩ : Σ q', spec_src.Range q'))
    (c : RAMCfg (linkRegs rChain r_A))
    (hGInv : GlobalStateInv w c)
    (hpc : c.pc = prePC)
    (hKi3 : c.data.regs regKi3 = 3)
    (hMask : c.data.regs regKiMask = 2 ^ (w - 1) - 1)
    (hW1 : c.data.regs regKiWSub1 = w - 1)
    (hCapPos : 0 < c.data.regs (capReg 0))
    (hInBank : c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 12 * bankSz w)
    (hOutBank : c.data.regs regAOut < 12 * bankSz w)
    (hLenFit1 : Fits w (c.data.regs regALen + 1))
    (hInBuf1 : wordsFor w (c.data.regs regALen + 1) ≤ bankSz w)
    (hDec : BitCodec.decode (α := spec_src.Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (q_src, rem))
    (hUnpPrefix : mode = .fourSum2 →
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)).head? = some false)
    (hAnsFit : ∀ a : spec_out.Range q_out, ShortAnsAt spec_out ansOut q_out a →
      let outBits := BitCodec.encode (⟨q_src, hCast a⟩ : Σ q', spec_src.Range q')
      Fits w (outBits.length + 1) ∧
      wordsFor w (outBits.length + 1) ≤ bankSz w ∧
      c.data.regs regAOut + wordsFor w outBits.length ≤ 12 * bankSz w ∧
      2 * c.time + 19 * wordsFor w (c.data.regs regALen) +
        19 * wordsFor w outBits.length + 112 ≤ 2 * maxTime)
    (hPreTime : 2 * c.time + 19 * wordsFor w (c.data.regs regALen) + 70 ≤ 2 * maxTime) :
    ∃ nextC : { a : spec_out.Range q_out // ShortAnsAt spec_out ansOut q_out a } →
        RAMCfg (linkRegs rChain r_A),
      simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inr q_out) :
          OracleComp (unifSpec + specAnsAt spec_out ansOut)
            { a : spec_out.Range q_out // ShortAnsAt spec_out ansOut q_out a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec_out) ansOut)
            (ramExec (spec := spec_out) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : spec_out.Range q_out // ShortAnsAt spec_out ansOut q_out a },
        let bits := BitCodec.encode (⟨q_src, hCast ans.1⟩ : Σ q', spec_src.Range q')
        GlobalStateInv w (nextC ans) ∧
        (nextC ans).pc = prePC + 80 + queryDispatchLen mode + 78 ∧
        (nextC ans).data.regs regOutLen = bits.length ∧
        (nextC ans).data.regs (capReg 0) = c.data.regs (capReg 0) - 1 ∧
        (∀ rg : Fin (linkRegs rChain r_A),
          rg ∉ ([regKiSaveOut, regAPtr, regALen, regOutPtr, regOutLen, regCur, regPaused,
            regSrcB, regTmp1, regTmp2, regTmp3, capReg 0] : List _) →
          (nextC ans).data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length),
          (nextC ans).data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) →
          (nextC ans).data.mem a = c.data.mem a) ∧
        (nextC ans).queries = c.queries + 1 ∧
        2 * (nextC ans).time ≤ 2 * c.time + 19 * wordsFor w (c.data.regs regALen) +
          19 * wordsFor w bits.length + 112 := by
  have hw64 := G_geom.hw_lo
  have hw0 : 0 < w := by omega
  have hw2 : 2 ≤ w := by omega
  have hPow := G_geom.pow_eq
  have hFitB1 : Fits w (hubBuf1Addr w) := by unfold Fits hubBuf1Addr; omega
  have hFitB2 : Fits w (hubBuf2Addr w) := by unfold Fits hubBuf2Addr; omega
  have hWfSucc : c.data.regs regALen / w + 1 = wordsFor w (c.data.regs regALen + 1) := (wordsFor_succ hw0 _).symm
  have hWfSuccLe : wordsFor w (c.data.regs regALen + 1) ≤ wordsFor w (c.data.regs regALen) + 1 := by
    rw [wordsFor_succ hw0]; have := wordsFor_ge hw0 (c.data.regs regALen); omega
  -- 1. `fastShiftLeft1Code` + 2-instr prep
  obtain ⟨c₁, hs1, hpc1, hSO1, hAL1, hMem1, hq1, hTc1, ht1, hFr1⟩ :=
    fastShiftLeft1Code_exec (spec := spec_out) (maxTime := maxTime) hw64 hProgShl c hpc
      hGInv.hZero hGInv.hOne hGInv.hW hKi3 hMask hW1 hLenFit1 (fun _ _ => hGInv.hMemFits _)
      (Or.inl (by unfold hubBuf1Addr; exact hInBank)) (by unfold Fits; omega) (by unfold Fits hubBuf1Addr; omega) (by omega)
  let prep : RAMProgram (linkRegs rChain r_A) := [.const regTmp1 (hubBuf1Addr w), .const regTmp2 (hubBuf2Addr w)]
  have dPrep := straightCfgRun_dnq (w := w) (maxTime := maxTime) prep c₁ hProgPrep hpc1 (by simp [prep]; omega) ⟨hFitB1, hFitB2, trivial⟩
  let c₃ := straightCfgRun prep c₁
  have hpc3 : c₃.pc = prePC + 80 := by rw [straightRunOK_pc prep c₁ ⟨hFitB1, hFitB2, trivial⟩, hpc1]; rfl
  have ht3 : c₃.time = c₁.time + 2 := by rw [straightRunOK_time prep c₁ ⟨hFitB1, hFitB2, trivial⟩]; rfl
  have hm3 : c₃.data.mem = c₁.data.mem := straightCfgRun_mem prep c₁ (by simp [prep, instrNoStore])
  have hq3 : c₃.queries = c₁.queries := straightCfgRun_queries prep c₁
  have htc3 : c₃.touched = c₁.touched := straightCfgRun_touched prep c₁ (by simp [prep, instrNoMemOp])
  have hFr3 : ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → c₃.data.regs rg = c₁.data.regs rg :=
    fun rg h1 h2 => straightCfgRun_reg_frame prep c₁ rg (by simp [prep, writtenRegs, instrWrittenRegs, h1, h2])
  have hC3MemFits : ∀ a, c₃.data.mem a < 2 ^ w := fun a => by rw [hm3, hMem1]; exact writeWords_packBits_lt hGInv.hMemFits _ _ a
  have hC3Unp : unpackWords w c₃.data.mem (hubBuf1Addr w) (c.data.regs regALen + 1) =
      false :: unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) := by
    rw [hm3, hMem1, ← show (false :: unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)).length = c.data.regs regALen + 1 by
      rw [List.length_cons, unpackWords_length hw0], unpackWords_writeWords_packBits hw0]
  have hC3Bit0 : (c₃.data.mem (hubBuf1Addr w)).testBit 0 = false := by
    have hG := unpackWords_getElem hw0 c₃.data.mem (hubBuf1Addr w) (c.data.regs regALen + 1) 0 (by omega)
    simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod] at hG; rw [← hG]; simp [hC3Unp]
  have hC3Tag : leafBitTag mode 0 (c₃.data.mem (hubBuf1Addr w)) := by
    by_cases hM : mode = .fourSum2
    · have hHd := hUnpPrefix hM
      cases hU : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) with
      | nil => rw [hU] at hHd; simp at hHd
      | cons b0 tl =>
          rw [hU] at hHd; simp only [List.head?_cons, Option.some.injEq] at hHd; subst hHd
          have hLenPos : 1 ≤ c.data.regs regALen := by
            have := congrArg List.length hU; rw [unpackWords_length hw0] at this; simp at this; omega
          have hBit1 : (c₃.data.mem (hubBuf1Addr w)).testBit 1 = false := by
            have hG := unpackWords_getElem hw0 c₃.data.mem (hubBuf1Addr w) (c.data.regs regALen + 1) 1 (by omega)
            have h1d : 1 / w = 0 := Nat.div_eq_of_lt (by omega)
            have h1m : 1 % w = 1 := Nat.mod_eq_of_lt (by omega)
            have hG' : (c₃.data.mem (hubBuf1Addr w)).testBit 1 =
                (unpackWords w c₃.data.mem (hubBuf1Addr w) (c.data.regs regALen + 1))[1]'(by rw [unpackWords_length hw0]; omega) := by
              simpa [h1d, h1m] using hG.symm
            rw [hG']; simp [hC3Unp, hU]
          exact hTag0 _ (hC3MemFits _) hC3Bit0 hBit1
    · rcases mode with _ | _ | _ | _ | _
      · exact absurd rfl hNotU
      · trivial
      · exact hC3Bit0
      · exact hC3Bit0
      · exact absurd rfl hM
  have hC3T1 : c₃.data.regs regTmp1 = hubBuf1Addr w := by
    simp [c₃, prep, straightCfgRun, straightCfgStep, RAMData.set, Function.update_of_ne (reg_ne_of_val (by kic_reg_val) : (regTmp1 : Fin _) ≠ regTmp2)]
  have hC3T2 : c₃.data.regs regTmp2 = hubBuf2Addr w := by simp [c₃, prep, straightCfgRun, straightCfgStep, RAMData.set]
  have hC3AL : c₃.data.regs regALen = c.data.regs regALen + 1 := (hFr3 _ (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val))).trans hAL1
  have hC3Z : c₃.data.regs regZero = 0 := (hFr3 _ (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val))).trans ((hFr1 _ (reg_not_mem_of_val (by kic_reg_val))).trans hGInv.hZero)
  have hC3O : c₃.data.regs regOne = 1 := (hFr3 _ (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val))).trans ((hFr1 _ (reg_not_mem_of_val (by kic_reg_val))).trans hGInv.hOne)
  have hC3Cap : c₃.data.regs (capReg 0) = c.data.regs (capReg 0) :=
    (hFr3 _ (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val))).trans (hFr1 _ (reg_not_mem_of_val (by kic_reg_val)))
  -- 2. `queryDispatch_exec_short`
  obtain ⟨c4Fn, hSimD, hOutD⟩ :=
    queryDispatch_exec_short (spec := spec_out) (maxTime := maxTime) (ansBudget := ansOut) (clsL := 0)
      hw2 hNotU hCls0 hProgDisp c₃ hpc3 hC3Z hC3O (by rw [hC3Cap]; exact hCapPos)
      (by rw [hC3Cap]; exact hGInv.hCapsFit 0) (by rw [hC3AL]; exact hLenFit1)
      (by rw [hC3T1, hC3AL]; unfold Fits hubBuf1Addr; omega) (by rw [hC3T1]; exact hC3MemFits _)
      (by rw [hC3T1]; exact hC3Tag) (by rw [hC3T1, hC3AL, hC3Unp]; exact hFwdDec _ hDec)
      (fun ans => by
        obtain ⟨hF1, hBuf1, _, hTm⟩ := hAnsFit ans.1 ans.2
        have hCLen : (BitCodec.encode (⟨q_out, ans.1⟩ : Σ q', spec_out.Range q')).length =
            (BitCodec.encode (⟨q_src, hCast ans.1⟩ : Σ q', spec_src.Range q')).length + 1 := by rw [hCastBits ans.1, List.length_cons]
        have hPackLe : (packBits w (BitCodec.encode (⟨q_out, ans.1⟩ : Σ q', spec_out.Range q'))).length ≤
            wordsFor w (BitCodec.encode (⟨q_src, hCast ans.1⟩ : Σ q', spec_src.Range q')).length + 1 := by
          rw [packBits_length hw0, hCLen, wordsFor_succ hw0]
          have := wordsFor_ge hw0 (BitCodec.encode (⟨q_src, hCast ans.1⟩ : Σ q', spec_src.Range q')).length; omega
        exact ⟨by rw [hCLen]; exact hF1, by rw [hC3T2, packBits_length hw0, hCLen]; unfold Fits hubBuf2Addr; omega, by rw [hC3AL]; omega⟩)
      (by rw [hC3AL]; omega)
  -- 3. `fastShiftRight1Code` on each answer branch
  have hStep4 : ∀ ans : { a : spec_out.Range q_out // ShortAnsAt spec_out ansOut q_out a },
      let bits := BitCodec.encode (⟨q_src, hCast ans.1⟩ : Σ q', spec_src.Range q')
      ∃ c5 : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec_out) w p maxTime (c4Fn ans) = ramExec (spec := spec_out) w p maxTime c5 ∧
        GlobalStateInv w c5 ∧ c5.pc = prePC + 80 + queryDispatchLen mode + 78 ∧
        c5.data.regs regOutLen = bits.length ∧ c5.data.regs (capReg 0) = c.data.regs (capReg 0) - 1 ∧
        (∀ rg, rg ∉ ([regKiSaveOut, regAPtr, regALen, regOutPtr, regOutLen, regCur, regPaused,
          regSrcB, regTmp1, regTmp2, regTmp3, capReg 0] : List _) → c5.data.regs rg = c.data.regs rg) ∧
        (∀ j (hj : j < (packBits w bits).length), c5.data.mem (c.data.regs regAOut + j) = (packBits w bits)[j]) ∧
        (∀ a, (a < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ a) →
          (a < c.data.regs regAOut ∨ c.data.regs regAOut + (packBits w bits).length ≤ a) → c5.data.mem a = c.data.mem a) ∧
        c5.queries = c.queries + 1 ∧
        2 * c5.time ≤ 2 * c.time + 19 * wordsFor w (c.data.regs regALen) + 19 * wordsFor w bits.length + 112 := fun ans => by
    set bits := BitCodec.encode (⟨q_src, hCast ans.1⟩ : Σ q', spec_src.Range q')
    obtain ⟨hF1, hBuf1, hOutEnd, hTm⟩ := hAnsFit ans.1 ans.2
    obtain ⟨hpc4, hOL4, hCap4, hFr4, hMem4, hq4, hTc4, ht4⟩ := hOutD ans
    have hBitsOut : BitCodec.encode (⟨q_out, ans.1⟩ : Σ q', spec_out.Range q') = false :: bits := hCastBits ans.1
    have hOL4' : (c4Fn ans).data.regs regOutLen = bits.length + 1 := by rw [hOL4, hBitsOut, List.length_cons]
    have hC4MemFits : ∀ a, (c4Fn ans).data.mem a < 2 ^ w := fun a => by rw [hMem4]; exact writeWords_packBits_lt hC3MemFits _ _ a
    have hC4SO : (c4Fn ans).data.regs regKiSaveOut = c.data.regs regAOut :=
      (hFr4 _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFr3 _ (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val))).trans hSO1)
    have hPackOutLe : (packBits w (BitCodec.encode (⟨q_out, ans.1⟩ : Σ q', spec_out.Range q'))).length ≤ wordsFor w bits.length + 1 := by
      rw [packBits_length hw0, hBitsOut, List.length_cons, wordsFor_succ hw0]; have := wordsFor_ge hw0 bits.length; omega
    have hWfBitsLe : wordsFor w bits.length ≤ wordsFor w (bits.length + 1) := wordsFor_mono w (Nat.le_succ _)
    obtain ⟨c5, hs5, hpc5, hOL5, hMem5, hq5, hTc5, ht5, hFr5⟩ :=
      fastShiftRight1Code_exec (spec := spec_out) (maxTime := maxTime) hw64 hProgShr (c4Fn ans) hpc4
        ((hFr4 _ (reg_not_mem_of_val (by kic_reg_val))).trans hC3Z)
        ((hFr4 _ (reg_not_mem_of_val (by kic_reg_val))).trans hC3O)
        ((hFr4 _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFr3 _ (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val))).trans ((hFr1 _ (reg_not_mem_of_val (by kic_reg_val))).trans hGInv.hW)))
        ((hFr4 _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFr3 _ (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val))).trans ((hFr1 _ (reg_not_mem_of_val (by kic_reg_val))).trans hKi3)))
        ((hFr4 _ (reg_not_mem_of_val (by kic_reg_val))).trans ((hFr3 _ (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val))).trans ((hFr1 _ (reg_not_mem_of_val (by kic_reg_val))).trans hW1)))
        (by rw [hOL4']; omega) (by rw [hOL4']; exact hF1) (fun _ _ => hC4MemFits _)
        (Or.inr (by rw [hC4SO, hOL4', Nat.add_sub_cancel]; dsimp only [bits, hubBuf2Addr]; omega))
        (by rw [hOL4']; unfold Fits; dsimp only [bits, hubBuf2Addr]; omega)
        (by rw [hC4SO, hOL4', Nat.add_sub_cancel]; unfold Fits; dsimp only [bits]; omega)
        (by rw [hOL4', Nat.add_sub_cancel]; rw [hC3AL] at ht4; dsimp only [bits] at hPackOutLe hWfBitsLe ⊢; omega)
    have hUnp4 : unpackWords w (c4Fn ans).data.mem (hubBuf2Addr w) (bits.length + 1) = false :: bits := by
      rw [hMem4, hC3T2, hBitsOut, ← show (false :: bits).length = bits.length + 1 from rfl, unpackWords_writeWords_packBits hw0]
    have hMem5Eq : c5.data.mem = writeWords (c4Fn ans).data.mem (c.data.regs regAOut) (packBits w bits) := by
      rw [hMem5, hC4SO, hOL4', hUnp4]; rfl
    have hFrAll : ∀ rg, rg ∉ ([regKiSaveOut, regAPtr, regALen, regOutPtr, regOutLen, regCur, regPaused,
        regSrcB, regTmp1, regTmp2, regTmp3, capReg 0] : List _) → c5.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      exact (hFr5 rg (by simp [hrg])).trans ((hFr4 rg (by simp [hrg])).trans
        ((hFr3 rg hrg.2.2.2.2.2.2.2.2.1 hrg.2.2.2.2.2.2.2.2.2.1).trans (hFr1 rg (by simp [hrg]))))
    have hCap5 : c5.data.regs (capReg 0) = c.data.regs (capReg 0) - 1 := by
      rw [hFr5 (capReg 0) (reg_not_mem_of_val (by kic_reg_val)), hCap4, hC3Cap]
    have hG5 : GlobalStateInv w c5 := mkGInv_frame hGInv hFrAll
      (reg_not_mem_of_val (by kic_reg_val)) (reg_not_mem_of_val (by kic_reg_val)) (reg_not_mem_of_val (by kic_reg_val))
      (fun cls => by
        by_cases h0 : cls = 0
        · subst h0; rw [hCap5]; have := hGInv.hCapsFit 0; unfold Fits at this ⊢; omega
        · rw [hFrAll (capReg cls) (reg_not_mem_of_val (by have : cls.val ≠ 0 := fun h => h0 (Fin.ext h); kic_reg_val))]
          exact hGInv.hCapsFit cls)
      (fun a => by rw [hMem5Eq]; exact writeWords_packBits_lt hC4MemFits _ _ a)
      (fun a ha => by
        have ha' := hTc5 ha; rw [hC4SO, hOL4', Nat.add_sub_cancel] at ha'
        simp only [Finset.mem_union, Finset.mem_Ico] at ha'
        rcases ha' with (ha4 | ⟨_, hHi⟩) | ⟨_, hHi⟩
        · have ha4' := hTc4 ha4; rw [hC3T1, hC3T2, hC3AL] at ha4'
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha4'
          rcases ha4' with ((rfl | ha3) | ⟨_, hHi⟩) | ⟨_, hHi⟩
          · unfold hubBuf1Addr; omega
          · rw [htc3] at ha3; have ha1' := hTc1 ha3; simp only [Finset.mem_union, Finset.mem_Ico] at ha1'
            rcases ha1' with (haC | ⟨_, hHi⟩) | ⟨_, hHi⟩
            · exact hGInv.hTouched a haC
            · omega
            · unfold hubBuf1Addr at hHi; omega
          · unfold hubBuf1Addr at hHi; omega
          · rw [packBits_length hw0, hBitsOut, List.length_cons] at hHi; dsimp only [bits, hubBuf2Addr] at hHi; omega
        · dsimp only [bits, hubBuf2Addr] at hHi; omega
        · dsimp only [bits] at hHi; omega)
    refine ⟨c5, hs5, hG5, hpc5, by rw [hOL5, hOL4', Nat.add_sub_cancel], hCap5, hFrAll,
      fun j hj => by rw [hMem5Eq]; exact writeWords_in _ _ _ j hj,
      fun a hOutH hOutA => by
        rw [hMem5Eq, writeWords_out _ _ _ a hOutA, hMem4, hC3T2,
          writeWords_out _ _ _ a (by rw [packBits_length hw0, hBitsOut, List.length_cons]; rcases hOutH with h | h <;> [left; right] <;> (dsimp only [bits, hubBuf1Addr, hubBuf2Addr] at h ⊢; omega)),
          hm3, hMem1, writeWords_out _ _ _ a (by rw [packBits_length hw0, List.length_cons, unpackWords_length hw0]; rcases hOutH with h | h <;> [left; right] <;> (dsimp only [bits, hubBuf1Addr, hubBuf2Addr] at h ⊢; omega))],
      by rw [hq5, hq4, hq3, hq1], by rw [hOL4', Nat.add_sub_cancel] at ht5; rw [hC3AL] at ht4; dsimp only [bits] at hPackOutLe hWfBitsLe ht5 ⊢; omega⟩
  refine ⟨fun ans => (hStep4 ans).choose, ?_, fun ans => (hStep4 ans).choose_spec.2⟩
  rw [hs1, dPrep.ramExec_eq (spec := spec_out), hSimD]
  exact bind_congr fun ans => congrArg (simulateQ (restrictAnsAt (spec := spec_out) ansOut)) (hStep4 ans).choose_spec.1

/-- `relocCallUnit2` length is independent of `bankReg` as well as all PCs/bank addresses,
matching `stageUnitLen2`. -/
@[simp] theorem relocCallUnit2_regBank_length {r_A r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 256)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀) :
    (relocCallUnit2 (r_A := r_A) (embStage j hr₀) regBank bankBase bankSize basePC qCallPC
      exitPC faultPC p₀).length =
      Computational.Proofs.WordRAM.Link.BankedChainStages.stageUnitLen2 r_A j hr₀ p₀ := by
  rw [Computational.Proofs.WordRAM.Link.BankedChainStages.stageUnitLen2_def]
  dsimp only [relocCallUnit2]
  simp only [List.length_append,
    Computational.Proofs.WordRAM.Link.RelocCallUnit2.compileCallBodyAux2_length,
    Computational.Proofs.WordRAM.Link.TransducerCompose.compileCallQStubsAux_length,
    Computational.Proofs.WordRAM.Link.TransducerCompose.compileCallHStubsAux_length]
  have hBT := Computational.Proofs.WordRAM.Link.RelocCallUnit2.binTreeAux_length_of_eq_len
    (r := linkRegs rChain r_A) regRetIdx regTmp1 regOutLen
    (advDispFuel (advQuerySitesAux 0 p₀).length)
    0 (basePC + (p₀.map Computational.Proofs.WordRAM.Link.RelocCallUnit2.callInstrLen2).sum + 1 +
        11 * (advQuerySitesAux 0 p₀).length +
        5 * (Computational.Proofs.WordRAM.Link.TransducerLink2.advHaltSitesAux 0 p₀).length)
    0 (0 + (p₀.map Computational.Proofs.WordRAM.Link.RelocCallUnit2.callInstrLen2).sum + 1 +
        11 * (advQuerySitesAux 0 p₀).length +
        5 * (Computational.Proofs.WordRAM.Link.TransducerLink2.advHaltSitesAux 0 p₀).length)
    (Computational.Proofs.WordRAM.Link.RelocCallUnit2.callDispLeaves2 (embStage j hr₀) basePC p₀
      (advQuerySitesAux 0 p₀))
    (Computational.Proofs.WordRAM.Link.RelocCallUnit2.callDispLeaves2 (embStage j hr₀) 0 p₀
      (advQuerySitesAux 0 p₀))
    (by simp [Computational.Proofs.WordRAM.Link.RelocCallUnit2.callDispLeaves2])
  omega

/-! ### Shared Flat-Closer Semantic & Boot Engines (reused by `Close1*` and `Close2*`) -/

theorem applyConsts_eq_of_not_mem_fst {r : ℕ} (regs : Fin r → ℕ)
    (pairs : List (Fin r × ℕ)) (rg : Fin r) (h : rg ∉ pairs.map Prod.fst) :
    applyConsts regs pairs rg = regs rg :=
  applyConsts_eq_of_not_mem regs pairs rg fun kv hkv heq => h (List.mem_map.2 ⟨kv, hkv, heq.symm⟩)

theorem shortAnsAt_keyInd_of_enc {S : Setup} {n : ℕ} {kq : KeyIndQuery S} {bs : List Bool}
    (hLen : bs.length ≤ n) (hEnc : bs = BitCodec.encode ((keyIndGame S).decR kq bs)) :
    ShortAnsAt (keyIndSpec S) (fun _ => n) kq ((keyIndGame S).decR kq bs) := by
  unfold ShortAnsAt
  change (BitCodec.encode kq ++ BitCodec.encode ((keyIndGame S).decR kq bs)).length ≤
    (BitCodec.encode kq).length + n
  rw [List.length_append, ← hEnc]; exact Nat.add_le_add_left hLen _

theorem support_restrictHonest_mono {ι : Type} {W : OracleSpec ι}
    {P₁ P₂ : (q : W.Domain) → W.Range q → Prop} (hImp : ∀ q a, P₁ q a → P₂ q a) :
    ∀ {α : Type} (Z : OracleComp (unifSpec + W) α) {a : α},
      a ∈ support (simulateQ (restrictHonest P₁) Z) → a ∈ supportHonest P₂ Z := by
  intro α Z
  induction Z using OracleComp.inductionOn with
  | pure x => intro a ha; simpa [supportHonest] using ha
  | query_bind t mx ih =>
      intro a ha
      rcases t with u | q
      · rw [simulateQ_bind, simulateQ_spec_query] at ha; dsimp only [restrictHonest] at ha
        obtain ⟨v, _, hav⟩ := (mem_support_bind_iff _ _ _).1 ha
        unfold supportHonest; rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictHonest]
        exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp, ih v hav⟩
      · rw [simulateQ_bind, simulateQ_spec_query] at ha; dsimp only [restrictHonest] at ha
        rw [map_eq_bind_pure_comp, bind_assoc] at ha
        simp only [Function.comp_apply, pure_bind, mem_support_bind_iff] at ha
        obtain ⟨s, _, has⟩ := ha
        unfold supportHonest; rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictHonest]
        rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind, mem_support_bind_iff]
        exact ⟨⟨s.1, hImp q s.1 s.2⟩, by simp, ih s.1 has⟩

/-- Relation-parameterized honest-oracle phase coupling for `evalPhaseAbort` over `ramRunPhase`:
instantiated with `Eq` in `FlatKeyIndClose1` and `CoupPure Rel` in `FlatKeyIndClose2`. -/
theorem evalPhaseAbort_honest_step {ιSrc ιOut : Type}
    {spec_src : OracleSpec ιSrc} {spec_out : OracleSpec ιOut}
    [BitCodec spec_src.Domain] [BitCodec (Σ q : spec_src.Domain, spec_src.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansSrc : spec_src.Domain → ℕ} {ansOut : spec_out.Domain → ℕ}
    {H_out : (q : spec_out.Domain) → spec_out.Range q → Prop}
    {H_src H_hon : (q : spec_src.Domain) → spec_src.Range q → Prop}
    {r w T₀ Q₀ Sp : ℕ} {α β γ ιC : Type}
    (srcCls : spec_src.Domain → Fin 4)
    (simSrc : (q : spec_src.Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : spec_src.Range q // ShortAnsAt spec_src ansSrc q a })
    (restrictToHonest : QueryImpl (unifSpec + specAnsAt spec_out ansOut)
      (OracleComp (unifSpec + specHonest spec_out H_out)))
    (embedSrc : QueryImpl (unifSpec + spec_src) (OracleComp (unifSpec + spec_out)))
    (RComp : OracleComp (unifSpec + specHonest spec_out H_out) α →
      OracleComp (unifSpec + specHonest spec_out H_out) β → Prop)
    (hBindUnif : ∀ (u : unifSpec.Domain)
        (k₁ : unifSpec.Range u → OracleComp (unifSpec + specHonest spec_out H_out) α)
        (k₂ : unifSpec.Range u → OracleComp (unifSpec + specHonest spec_out H_out) β),
      (∀ v, RComp (k₁ v) (k₂ v)) →
      RComp ((liftM (OracleSpec.query (spec := unifSpec + specHonest spec_out H_out) (.inl u)) :
          OracleComp _ _) >>= k₁)
        ((liftM (OracleSpec.query (spec := unifSpec + specHonest spec_out H_out) (.inl u)) :
          OracleComp _ _) >>= k₂))
    (hRestrUnif : ∀ u, restrictToHonest (.inl u) =
      liftM (OracleSpec.query (spec := unifSpec + specHonest spec_out H_out) (.inl u)))
    (hEmbedUnif : ∀ u, embedSrc (.inl u) =
      liftM (OracleSpec.query (spec := unifSpec + spec_out) (.inl u)))
    (hHToHon : ∀ q a, H_src q a → H_hon q a)
    (hHToShort : ∀ q a, H_src q a → ShortAnsAt spec_src ansSrc q a)
    (hSimStep : ∀ (q : spec_src.Domain)
        (k₁ : { a : spec_src.Range q // ShortAnsAt spec_src ansSrc q a } →
          OracleComp (unifSpec + specHonest spec_out H_out) α)
        (k₂ : spec_src.Range q → OracleComp (unifSpec + specHonest spec_out H_out) β),
      (∀ a (ha : H_src q a), RComp (k₁ ⟨a, hHToShort q a ha⟩) (k₂ a)) →
      RComp (simulateQ restrictToHonest (simSrc q) >>= k₁)
        (simulateQ (restrictHonest H_out) (embedSrc (.inr q)) >>= k₂))
    (clsOf : ιC → Fin 4)
    (predOf : ιC → (unifSpec + specAnsAt spec_src ansSrc).Domain → Bool)
    (hPredInl : ∀ ic u, predOf ic (.inl u) = false)
    (hPredInr : ∀ ic q, predOf ic (.inr q) = decide (srcCls q = clsOf ic))
    (hHasIdx : ∀ q : spec_src.Domain, ∃ ic : ιC, clsOf ic = srcCls q)
    (p₀ : RAMProgram r) (post₀ : List Bool → RAMSnapshot r → Prop)
    (snap : RAMSnapshot r) (bs : List Bool)
    (K_ab : OracleComp (unifSpec + specAnsAt spec_out ansOut) α)
    (K_run : Option (List Bool × RAMCfg r) → (Fin 4 → ℕ) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) α)
    (K_ref : List Bool × RAMSnapshot r → OracleComp (unifSpec + specHonest spec_out H_out) β)
    (K_qb : ιC → List Bool × RAMSnapshot r → OracleComp (unifSpec + spec_src) γ)
    (rCaps : Fin 4 → ℕ)
    (hHalt : RAMPhaseHaltsAt spec_src w RAMMacros.none p₀ T₀ Q₀ Sp ansSrc post₀ snap bs)
    (hQBAll : ∀ ic : ιC,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := spec_src) ansSrc)
          (evalRAMPhase (spec := spec_src) w RAMMacros.none p₀ T₀ snap bs >>= K_qb ic))
        (fun t => predOf ic t = true) (rCaps (clsOf ic)))
    (hCont : ∀ (outBits : List Bool) (c_end : RAMCfg r) (rCaps' : Fin 4 → ℕ),
      post₀ outBits ⟨c_end.data, c_end.touched⟩ →
      (outBits, (⟨c_end.data, c_end.touched⟩ : RAMSnapshot r)) ∈
        supportHonest H_hon (evalRAMPhase (spec := spec_src) w RAMMacros.none p₀ T₀ snap bs) →
      (∀ ic : ιC,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := spec_src) ansSrc)
            (K_qb ic (outBits, ⟨c_end.data, c_end.touched⟩)))
          (fun t => predOf ic t = true) (rCaps' (clsOf ic))) →
      RComp (simulateQ restrictToHonest (K_run (some (outBits, c_end)) rCaps'))
        (K_ref (outBits, ⟨c_end.data, c_end.touched⟩))) :
    RComp
      (simulateQ restrictToHonest
        (evalPhaseAbort srcCls simSrc K_ab K_run
          (simulateQ (restrictAnsAt (spec := spec_src) ansSrc)
            (ramRunPhase (spec := spec_src) w RAMMacros.none p₀ T₀ snap bs))
          rCaps))
      (simulateQ (restrictHonest H_out)
        (simulateQ embedSrc
          (evalRAMPhase (spec := spec_src) w RAMMacros.none p₀ T₀ snap bs)) >>= K_ref) := by
  let decOpt : Option (List Bool × RAMCfg r) → List Bool × RAMSnapshot r
    | some (out, c) => (out, ⟨c.data, c.touched⟩)
    | none => ([], RAMSnapshot.empty r)
  have hEvalEq : evalRAMPhase (spec := spec_src) w RAMMacros.none p₀ T₀ snap bs =
      decOpt <$> ramRunPhase (spec := spec_src) w RAMMacros.none p₀ T₀ snap bs := by
    unfold evalRAMPhase; rw [map_eq_bind_pure_comp]; exact bind_congr fun o => by cases o <;> rfl
  simp only [hEvalEq, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hQBAll
  rw [hEvalEq, simulateQ_map, simulateQ_map, map_eq_bind_pure_comp, bind_assoc]
  simp only [Function.comp_apply, pure_bind]
  suffices hGen : ∀ (Z : OracleComp (unifSpec + spec_src) (Option (List Bool × RAMCfg r)))
      (rc : Fin 4 → ℕ),
      (∀ o ∈ supportAnsAt (spec := spec_src) ansSrc Z,
        ∃ out c, o = some (out, c) ∧ post₀ out ⟨c.data, c.touched⟩) →
      (∀ o ∈ support (simulateQ (restrictHonest H_src) Z),
        decOpt o ∈ supportHonest H_hon (evalRAMPhase (spec := spec_src) w RAMMacros.none p₀ T₀ snap bs)) →
      (∀ ic : ιC,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := spec_src) ansSrc) (Z >>= fun o => K_qb ic (decOpt o)))
          (fun t => predOf ic t = true) (rc (clsOf ic))) →
      RComp
        (simulateQ restrictToHonest
          (evalPhaseAbort srcCls simSrc K_ab K_run
            (simulateQ (restrictAnsAt (spec := spec_src) ansSrc) Z) rc))
        (simulateQ (restrictHonest H_out) (simulateQ embedSrc Z) >>= fun o => K_ref (decOpt o)) by
    refine hGen _ rCaps (fun o ho => ?_) (fun o ho => ?_) hQBAll
    · obtain ⟨out, c, rfl, _, _, _, hp⟩ := hHalt o ho; exact ⟨out, c, rfl, hp⟩
    · rw [hEvalEq, supportHonest, simulateQ_map, support_map]
      exact Set.mem_image_of_mem decOpt (support_restrictHonest_mono hHToHon _ ho)
  intro Z
  induction Z using OracleComp.inductionOn with
  | pure o =>
      intro rc hH hMem hQ
      obtain ⟨out, c, rfl, hp⟩ := hH o (by simp [supportAnsAt])
      simp only [simulateQ_pure, evalPhaseAbort_pure, pure_bind] at hQ ⊢
      exact hCont out c rc hp (hMem (some (out, c)) (by simp)) hQ
  | query_bind t mx ih =>
      intro rc hH hMem hQ
      rcases t with u | q
      · rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
        change RComp (simulateQ restrictToHonest
          ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u)) : OracleComp _ _) >>=
            fun v => evalPhaseAbort srcCls simSrc K_ab K_run
              (simulateQ (restrictAnsAt (spec := spec_src) ansSrc) (mx v)) rc)) _
        rw [simulateQ_bind, simulateQ_spec_query, hRestrUnif u]
        rw [simulateQ_bind, simulateQ_spec_query, hEmbedUnif u, simulateQ_bind, simulateQ_spec_query]
        dsimp only [restrictHonest]; rw [bind_assoc]
        refine hBindUnif u _ _ fun v => ih v rc ?_ ?_ ?_
        · intro o ho; refine hH o ?_
          unfold supportAnsAt; rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
          exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp, ho⟩
        · intro o ho; refine hMem o ?_
          rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictHonest]
          exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp, ho⟩
        · intro ic
          have h0 := hQ ic; rw [bind_assoc, simulateQ_bind, simulateQ_spec_query] at h0
          dsimp only [restrictAnsAt] at h0
          simpa [hPredInl] using ((isQueryBoundP_query_bind_iff _ _ _ _).1 h0).2 v
      · rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
        rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]
        obtain ⟨ic₀, hic₀⟩ := hHasIdx q
        have hQC := hQ ic₀
        rw [bind_assoc, simulateQ_bind, simulateQ_spec_query] at hQC; dsimp only [restrictAnsAt] at hQC
        rw [map_eq_bind_pure_comp, bind_assoc] at hQC; simp only [Function.comp_apply, pure_bind] at hQC
        have hPosC : 0 < rc (srcCls q) := by
          have := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hQC).1
          rw [hPredInr ic₀ q, hic₀] at this; simpa using this
        change RComp (simulateQ restrictToHonest
          (if rc (srcCls q) = 0 then K_ab
           else simSrc q >>= fun ans =>
             evalPhaseAbort srcCls simSrc K_ab K_run
               (simulateQ (restrictAnsAt (spec := spec_src) ansSrc) (mx ans.1))
               (Function.update rc (srcCls q) (rc (srcCls q) - 1)))) _
        simp only [show ¬(rc (srcCls q) = 0) by omega, ↓reduceIte, simulateQ_bind]
        rw [simulateQ_spec_query, bind_assoc]
        refine hSimStep q _ _ fun a ha => ih a (Function.update rc (srcCls q) (rc (srcCls q) - 1)) ?_ ?_ ?_
        · intro o ho; refine hH o ?_
          unfold supportAnsAt; rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
          rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind, mem_support_bind_iff]
          exact ⟨⟨a, hHToShort q a ha⟩, by simp, ho⟩
        · intro o ho; refine hMem o ?_
          rw [simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictHonest]
          rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind, mem_support_bind_iff]
          exact ⟨⟨a, ha⟩, by simp, ho⟩
        · intro ic
          have h0 := hQ ic; rw [bind_assoc, simulateQ_bind, simulateQ_spec_query] at h0
          dsimp only [restrictAnsAt] at h0
          rw [map_eq_bind_pure_comp, bind_assoc] at h0; simp only [Function.comp_apply, pure_bind] at h0
          have h1 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 h0).2 ⟨a, hHToShort q a ha⟩
          rw [hPredInr ic q] at h1
          by_cases hEq : clsOf ic = srcCls q
          · rw [hEq, Function.update_self]; simpa [hEq] using h1
          · rw [Function.update_of_ne hEq]; simpa [Ne.symm hEq] using h1

/-- Unified 4-class `IsQueryBoundP` induction engine for `kiFold` (shared by `ki1Abort`,
`ki2Stage1`, and `ki2Stage2`). -/
theorem isQueryBoundP_kiFold_gen {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup} {n : ℕ}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {σ β : Type}
    (simMPrim : (q : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (MPrimGA ℓ Pt).Range q // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) q a })
    (clsP : Fin 4 → spec_out.Domain → Bool)
    (getRCaps : σ → Fin 4 → ℕ)
    (stepGame : (kq : KeyIndQuery S) →
      ((keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) →
      σ → ({ a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a } → σ →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_done : Bool → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hSimMP : ∀ (mpq : (MPrimGA ℓ Pt).Domain)
        (K : { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
        (rCaps : Fin 4 → ℕ) (cExec : ℕ), 0 < cExec →
      (∀ a cls, IsQueryBoundP (K a) (fun t => liftPred (clsP cls) t = true)
        (rCaps cls + (![cExec - 1, cExec - 1, 0, 0] : Fin 4 → ℕ) cls)) →
      ∀ cls, IsQueryBoundP (simMPrim mpq >>= K) (fun t => liftPred (clsP cls) t = true)
        (rCaps cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls))
    (hDone : ∀ b st cExec cls,
      IsQueryBoundP (K_done b st) (fun t => liftPred (clsP cls) t = true)
        (getRCaps st cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls))
    (hStepG : ∀ kq cont st cExec
        (K_after : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a } → σ →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      (∀ a st' cls, IsQueryBoundP (K_after a st') (fun t => liftPred (clsP cls) t = true)
        (getRCaps st' cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls)) →
      ∀ cls, IsQueryBoundP (stepGame kq cont st K_after) (fun t => liftPred (clsP cls) t = true)
        (getRCaps st cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls)) :
    ∀ (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) (cExec : ℕ) (st : σ),
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) oa)
        (fun q => q matches .inr (.inl _)) cExec →
      ∀ cls : Fin 4,
        IsQueryBoundP (kiFold simMPrim stepGame K_done oa st)
          (fun t => liftPred (clsP cls) t = true)
          (getRCaps st cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure b => intro cExec st _ cls; exact hDone b st cExec cls
  | query_bind t mx ih =>
      intro cExec st hQB cls
      rcases t with u | (mpq | kq)
      · dsimp only [kiFold]; rw [OracleComp.construct_query_bind, isQueryBoundP_query_bind_iff]
        have hF : liftPred (clsP cls) (.inl u : (unifSpec + specAnsAt spec_out ansOut).Domain) = false := rfl
        simp only [hF, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
        intro v
        rw [simulateQ_bind, simulateQ_spec_query] at hQB; dsimp only [restrictAnsAt] at hQB
        exact ih v cExec st (by simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hQB).2 v) cls
      · rw [simulateQ_bind, simulateQ_spec_query] at hQB; dsimp only [restrictAnsAt] at hQB
        rw [map_eq_bind_pure_comp, bind_assoc] at hQB; simp only [Function.comp_apply, pure_bind] at hQB
        have hStep := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
        refine hSimMP mpq _ (getRCaps st) cExec (by simpa using hStep.1) (fun a cls' => ?_) cls
        exact ih a.1 (cExec - 1) st (by simpa using hStep.2 ⟨a.1, (shortAnsAt_sum_inl_iff ..).2 a.2⟩) cls'
      · rw [simulateQ_bind, simulateQ_spec_query] at hQB; dsimp only [restrictAnsAt] at hQB
        rw [map_eq_bind_pure_comp, bind_assoc] at hQB; simp only [Function.comp_apply, pure_bind] at hQB
        have hStep := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
        dsimp only [kiFold]; rw [OracleComp.construct_query_bind]
        exact hStepG kq mx st cExec _
          (fun a st' cls' => ih a.1 cExec st' (by simpa using hStep.2 ⟨a.1, (shortAnsAt_sum_inr_iff ..).2 a.2⟩) cls') cls

theorem isQueryBoundP_kiPrimEnv_sigDdh_step (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {β : Type}
    (mpq : (MPrimGA ℓ Pt).Domain)
    (K : { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec)
        (ansBudgetSum (mprimAnsBudget ℓ) sigAndDdhAnsBudget)) β)
    (rCaps : Fin 4 → ℕ) (cExec : ℕ) (hcPos : 0 < cExec)
    (hK : ∀ a cls, IsQueryBoundP (K a) (fun t => liftPred (clsPredFourSum2 cls) t = true)
      (rCaps cls + (![cExec - 1, cExec - 1, 0, 0] : Fin 4 → ℕ) cls)) :
    ∀ cls : Fin 4,
      IsQueryBoundP ((kiPrimEnv_sigDdh ℓ Pt).simMPrim mpq >>= K)
        (fun t => liftPred (clsPredFourSum2 cls) t = true)
        (rCaps cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) := by
  intro cls
  rcases mpq with pq | spq
  · dsimp only [kiPrimEnv_sigDdh]; rw [map_eq_bind_pure_comp, bind_assoc]
    simp only [Function.comp_apply, pure_bind, isQueryBoundP_query_bind_iff]
    by_cases h0 : cls = 0
    · subst h0
      refine ⟨Or.inr (by simp only [Matrix.cons_val_zero]; omega), fun _ => isQueryBoundP_mono_nat (hK _ 0) ?_⟩
      simp only [Matrix.cons_val_zero]; split <;> omega
    · have hF : liftPred (clsPredFourSum2 cls) (.inr (.inl (.inl pq)) :
          (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec) _).Domain) = false := by
        fin_cases cls <;> first | exact absurd rfl h0 | rfl
      refine ⟨Or.inl (by simp [hF]), fun _ => isQueryBoundP_mono_nat (hK _ cls) ?_⟩
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      exact Nat.add_le_add_left (by fin_cases cls <;> simp) _
  · dsimp only [kiPrimEnv_sigDdh]; rw [map_eq_bind_pure_comp, bind_assoc]
    simp only [Function.comp_apply, pure_bind, isQueryBoundP_query_bind_iff]
    by_cases h1 : cls = 1
    · subst h1
      refine ⟨Or.inr (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega), fun _ => isQueryBoundP_mono_nat (hK _ 1) ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; split <;> omega
    · have hF : liftPred (clsPredFourSum2 cls) (.inr (.inl (.inr spq)) :
          (unifSpec + specAnsAt (MPrimGA ℓ Pt + sigAndDdhSpec) _).Domain) = false := by
        fin_cases cls <;> first | exact absurd rfl h1 | rfl
      refine ⟨Or.inl (by simp [hF]), fun _ => isQueryBoundP_mono_nat (hK _ cls) ?_⟩
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      exact Nat.add_le_add_left (by fin_cases cls <;> simp) _

theorem isQueryBoundP_kiPrimEnv_shcr_step (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {β : Type}
    (mpq : (MPrimGA ℓ Pt).Domain)
    (K : { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) β)
    (rCaps : Fin 4 → ℕ) (cExec : ℕ) (hcPos : 0 < cExec)
    (hK : ∀ a cls, IsQueryBoundP (K a) (fun t => liftPred (clsPredTwoSum cls) t = true)
      (rCaps cls + (![cExec - 1, cExec - 1, 0, 0] : Fin 4 → ℕ) cls)) :
    ∀ cls : Fin 4,
      IsQueryBoundP ((kiPrimEnv_shcr ℓ Pt).simMPrim mpq >>= K)
        (fun t => liftPred (clsPredTwoSum cls) t = true)
        (rCaps cls + (![cExec, cExec, 0, 0] : Fin 4 → ℕ) cls) := by
  intro cls
  dsimp only [kiPrimEnv_shcr]; rw [isQueryBoundP_query_bind_iff]
  rcases mpq with pq | spq
  · by_cases h0 : cls = 0
    · subst h0
      refine ⟨Or.inr (by simp only [Matrix.cons_val_zero]; omega), fun _ => isQueryBoundP_mono_nat (hK _ 0) ?_⟩
      simp only [Matrix.cons_val_zero]; split <;> omega
    · have hF : liftPred (clsPredTwoSum cls) (.inr (.inl pq) :
          (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)).Domain) = false := by
        fin_cases cls <;> first | exact absurd rfl h0 | rfl
      refine ⟨Or.inl (by simp [hF]), fun _ => isQueryBoundP_mono_nat (hK _ cls) ?_⟩
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      exact Nat.add_le_add_left (by fin_cases cls <;> simp) _
  · by_cases h1 : cls = 1
    · subst h1
      refine ⟨Or.inr (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega), fun _ => isQueryBoundP_mono_nat (hK _ 1) ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; split <;> omega
    · have hF : liftPred (clsPredTwoSum cls) (.inr (.inr spq) :
          (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)).Domain) = false := by
        fin_cases cls <;> first | exact absurd rfl h1 | rfl
      refine ⟨Or.inl (by simp [hF]), fun _ => isQueryBoundP_mono_nat (hK _ cls) ?_⟩
      simp only [hF, Bool.false_eq_true, ↓reduceIte]
      exact Nat.add_le_add_left (by fin_cases cls <;> simp) _

/-- Shared parametric cold-boot engine unifying `ki1Boot_exec` and `ki2Boot1_exec`:
runs `constBootHeader` + `[.const regW w, .jump bootPC]` + `constInstrs pairs` + `copyWordsCode` +
`zeroWordsCode` + `[.jump initPC]` from `ramLoad (RAMSnapshot.empty _) xBits`. -/
theorem kiBoot_common_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime bootPC initPC cap0 cap1 cap2 cap3 : ℕ}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    {p : RAMProgram (linkRegs rChain r_A)}
    (pairs : List (Fin (linkRegs rChain r_A) × ℕ))
    (hPairsLen : pairs.length ≤ 14)
    (hND : (pairs.map Prod.fst).Nodup)
    (hPairsFit : ∀ kv ∈ pairs, Fits w kv.2)
    (hNoSys : regZero ∉ pairs.map Prod.fst ∧ regOne ∉ pairs.map Prod.fst ∧ regW ∉ pairs.map Prod.fst ∧
      ∀ cls : Fin 4, capReg cls ∉ pairs.map Prod.fst)
    (hSrcP : applyConsts (Function.update (fun _ => 0) regW w) pairs regSrcB = 0)
    (hDstP : applyConsts (Function.update (fun _ => 0) regW w) pairs regOutPtr = stageBank w j)
    (hLenP : applyConsts (Function.update (fun _ => 0) regW w) pairs regOutLen = 1 + wordsFor w ramWireMin)
    (hPBoot : ProgAt p 0 (constBootHeader w cap0 cap1 cap2 cap3))
    (hPSeg0 : ProgAt p 6 [ .const regW w, .jump bootPC ])
    (hPKiBoot : ProgAt p bootPC
      (constInstrs pairs ++
        copyWordsCode regSrcB regOutPtr regOutLen regOne regCur regTmp1 regTmp2 (bootPC + pairs.length) ++
        zeroWordsCode regZero regOne regTmp1 regTmp2 0 (1 + wordsFor w ramWireMin) (bootPC + pairs.length + 8) ++
        [ .jump initPC ]))
    (hCap0 : Fits w cap0) (hCap1 : Fits w cap1) (hCap2 : Fits w cap2) (hCap3 : Fits w cap3)
    (hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w)
    {xBits : List Bool} (hXLen : xBits.length ≤ ramWireMin)
    {c₀ : RAMCfg (linkRegs rChain r_A)}
    (hLoad : ramLoad w (RAMSnapshot.empty (linkRegs rChain r_A)) xBits = some c₀)
    (hTime : 11 * wordsFor w ramWireMin + 40 ≤ maxTime) :
    ∃ c_init : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c_init ∧
      GlobalStateInv w c_init ∧ c_init.pc = initPC ∧ c_init.queries = 0 ∧
      c_init.time ≤ 11 * wordsFor w ramWireMin + 40 ∧
      (∀ i (hi : i < pairs.length),
        (pairs[i]'hi).1 ∉ ([regCur, regTmp1, regTmp2] : List _) →
        c_init.data.regs (pairs[i]'hi).1 = (pairs[i]'hi).2) ∧
      (∀ cls : Fin 4, c_init.data.regs (capReg cls) = (![cap0, cap1, cap2, cap3] : Fin 4 → ℕ) cls) ∧
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ∉ ([regZero, regOne, regW, regCur, regTmp1, regTmp2] : List _) →
        (∀ cls : Fin 4, rg ≠ capReg cls) → rg ∉ pairs.map Prod.fst → c_init.data.regs rg = 0) ∧
      (∀ u < bankSz w, c_init.data.mem (stageBank w j + u) =
        (writeWords (fun _ => 0) 0 (xBits.length :: packBits w xBits)) u) ∧
      (∀ addr, (addr < stageBank w j ∨ stageBank w j + bankSz w ≤ addr) → c_init.data.mem addr = 0) := by
  have hw64 := G_geom.hw_lo; have hw0 : 0 < w := by omega
  have hPow := G_geom.pow_eq; obtain ⟨hBankGe4, hBankEnd⟩ := ki_stageBank_bounds (w := w) j
  have hFits0 : RAMDataFits w c₀.data := ramDataFits_ramLoad (ramDataFits_empty w _) hLoad
  have hc0 : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ (∀ rg, c₀.data.regs rg = 0) ∧
      c₀.data.mem = writeWords (fun _ => 0) 0 (xBits.length :: packBits w xBits) ∧
      c₀.touched = Finset.Ico 0 (1 + wordsFor w xBits.length) := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad
    cases hLoad; exact ⟨rfl, rfl, rfl, fun _ => rfl, rfl, by simp [RAMSnapshot.empty, packBits_length hw0, Nat.add_comm]⟩
  obtain ⟨hpc0, ht0, hq0, hRegs0, hMem0, hTc0⟩ := hc0
  obtain ⟨c1, hs1, hpc1, hMem1, hq1, hTc1, ht1, hZ1, hO1, hC0', hC1', hC2', hC3', hFr1⟩ :=
    constBootHeader_exec (spec := spec) (w := w) (maxTime := maxTime) (by omega) hPBoot c₀ hpc0 (by omega)
  have hCapEq1 : ∀ cls : Fin 4, c1.data.regs (capReg cls) = (![cap0, cap1, cap2, cap3] : Fin 4 → ℕ) cls := fun cls => by
    fin_cases cls
    · change c1.data.regs regCap0 = cap0; rw [hC0']; unfold Fits at hCap0; omega
    · change c1.data.regs regCap1 = cap1; rw [hC1']; unfold Fits at hCap1; omega
    · change c1.data.regs regCap2 = cap2; rw [hC2']; unfold Fits at hCap2; omega
    · change c1.data.regs regCap3 = cap3; rw [hC3']; unfold Fits at hCap3; omega
  have hFitW : Fits w w := ki_fits_of_lt_64 hw64 (by have := G_geom.hw_hi; omega)
  let nW := 1 + wordsFor w ramWireMin
  let c3 : RAMCfg (linkRegs rChain r_A) := ⟨bootPC, c1.data.set regW w, c1.time + 2, c1.queries, c1.touched⟩
  have dSeg0 : DetNonQuery w p maxTime c1 c3 := by
    simpa [c3, straightCfgRun, straightCfgStep, Nat.add_assoc] using
      straightCfgRun_dnq_jump (w := w) (maxTime := maxTime) [.const regW w] c1 hPSeg0 hpc1 (by simp; omega) ⟨hFitW, trivial⟩
  obtain ⟨hP012, hPJmp0⟩ := ProgAt.split_append hPKiBoot
  obtain ⟨hP01, hPZero0⟩ := ProgAt.split_append hP012
  obtain ⟨hPConsts, hPCopy0⟩ := ProgAt.split_append hP01
  let c4 : RAMCfg (linkRegs rChain r_A) :=
    ⟨bootPC + pairs.length, ⟨applyConsts c3.data.regs pairs, c3.data.mem⟩, c3.time + pairs.length, c3.queries, c3.touched⟩
  have dConsts : DetNonQuery w p maxTime c3 c4 :=
    constInstrs_dnq pairs c3 hPConsts rfl hPairsFit (by dsimp [c3]; omega)
  have hC3EqBase : ∀ rg, rg ∉ ([regZero, regOne, regCap0, regCap1, regCap2, regCap3] : List _) →
      c3.data.regs rg = Function.update (fun _ => 0) regW w rg := fun rg hrg => by
    by_cases hw' : rg = regW
    · subst hw'; simp [c3, RAMData.set]
    · simp only [c3, RAMData.set, Function.update_of_ne hw']
      rw [hFr1 rg hrg, hRegs0]
  have hApplyEq : ∀ rg, rg ∉ ([regZero, regOne, regCap0, regCap1, regCap2, regCap3] : List _) →
      applyConsts c3.data.regs pairs rg = applyConsts (Function.update (fun _ => 0) regW w) pairs rg := by
    intro rg hrg
    by_cases hMem : rg ∈ pairs.map Prod.fst
    · obtain ⟨i, hi, hEq⟩ := List.getElem_of_mem hMem
      rw [List.getElem_map] at hEq
      have h1 := applyConsts_getElem_of_nodup c3.data.regs pairs i (by simpa using hi) hND
      have h2 := applyConsts_getElem_of_nodup (Function.update (fun _ => 0) regW w) pairs i (by simpa using hi) hND
      rw [← hEq, h1, h2]
    · rw [applyConsts_eq_of_not_mem_fst _ _ _ hMem, applyConsts_eq_of_not_mem_fst _ _ _ hMem, hC3EqBase rg hrg]
  have hOne4 : c4.data.regs regOne = 1 :=
    (applyConsts_eq_of_not_mem_fst _ pairs regOne hNoSys.2.1).trans
      (by change Function.update c1.data.regs regW w regOne = 1; rw [Function.update_of_ne (reg_ne_of_val (by kic_reg_val))]; exact hO1)
  have hSrc4 : c4.data.regs regSrcB = 0 := (hApplyEq regSrcB (reg_not_mem_of_val (by kic_reg_val))).trans hSrcP
  have hDst4 : c4.data.regs regOutPtr = stageBank w j := (hApplyEq regOutPtr (reg_not_mem_of_val (by kic_reg_val))).trans hDstP
  have hLen4 : c4.data.regs regOutLen = nW := (hApplyEq regOutLen (reg_not_mem_of_val (by kic_reg_val))).trans hLenP
  obtain ⟨c5, hs5, hpc5, hMem5, hq5, hTc5, ht5, hFr5⟩ :=
    copyWordsCode_exec (spec := spec) (w := w) (maxTime := maxTime) ki_copyRegs_std
      (by simpa [constInstrs] using hPCopy0) c4 rfl hOne4
      (by rw [hSrc4, hDst4, hLen4]; left; omega) (by rw [hSrc4, hLen4]; unfold Fits; dsimp [nW]; omega)
      (by rw [hDst4, hLen4]; unfold Fits; omega) (by rw [hLen4]; dsimp [c4, c3, nW]; omega)
  have hZ5 : c5.data.regs regZero = 0 :=
    (hFr5 regZero (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val))).trans
      ((applyConsts_eq_of_not_mem_fst _ pairs regZero hNoSys.1).trans
        (by change Function.update c1.data.regs regW w regZero = 0; rw [Function.update_of_ne (reg_ne_of_val (by kic_reg_val))]; exact hZ1))
  have hO5 : c5.data.regs regOne = 1 :=
    (hFr5 regOne (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val))).trans hOne4
  obtain ⟨c6, hs6, hpc6, hMem6, hq6, hTc6, ht6, hFr6⟩ :=
    zeroWordsCode_exec (spec := spec) (w := w) (maxTime := maxTime) regZero regOne regTmp1 regTmp2
      (ki_nodup_of_val_map (by kic_reg_val)) 0 nW (bootPC + pairs.length + 8)
      (by unfold Fits; dsimp [nW]; omega) (by simpa [constInstrs, copyWordsCode_length, Nat.add_assoc] using hPZero0)
      c5 hpc5 hZ5 hO5 (by rw [hLen4] at ht5; dsimp [c4, c3, nW] at ht5 ⊢; omega)
  let c_init : RAMCfg (linkRegs rChain r_A) := ⟨initPC, c6.data, c6.time + 1, c6.queries, c6.touched⟩
  have dJmp : DetNonQuery w p maxTime c6 c_init :=
    dnq_jump c6 (by rw [hpc6]; simpa [constInstrs, copyWordsCode_length, zeroWordsCode_length, Nat.add_assoc] using hPJmp0 0 (by simp))
      (by rw [hLen4] at ht5; dsimp [c4, c3, nW] at ht5 ht6 ⊢; omega)
  have hRegPres : ∀ rg : Fin (linkRegs rChain r_A), rg ∉ ([regCur, regTmp1, regTmp2] : List _) →
      c_init.data.regs rg = c4.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (hFr6 rg hrg.2.1 hrg.2.2).trans (hFr5 rg hrg.1 hrg.2.1 hrg.2.2)
  have hMemCopy : ∀ addr, c_init.data.mem addr =
      if stageBank w j ≤ addr ∧ addr < stageBank w j + nW then c₀.data.mem (addr - stageBank w j) else 0 := fun addr => by
    change c6.data.mem addr = _; rw [hMem6]; unfold zeroMemRange
    by_cases hLow : 0 ≤ addr ∧ addr < 0 + nW
    · simp only [hLow, show ¬(stageBank w j ≤ addr ∧ addr < stageBank w j + nW) by omega, ↓reduceIte]; rfl
    · simp only [hLow, ↓reduceIte, hMem5, hSrc4, hDst4, hLen4]; unfold copyWordsMem
      split_ifs
      · change c1.data.mem _ = _; rw [Nat.zero_add]; exact congrFun hMem1 _
      · change c1.data.mem _ = _; rw [hMem1, hMem0, writeWords_out]
        right; simp only [List.length_cons, packBits_length hw0]; have := wordsFor_mono w hXLen; omega
  have hCaps : ∀ cls : Fin 4, c_init.data.regs (capReg cls) = (![cap0, cap1, cap2, cap3] : Fin 4 → ℕ) cls := fun cls =>
    (hRegPres _ (reg_not_mem_of_val (by kic_reg_val))).trans
      ((applyConsts_eq_of_not_mem_fst _ pairs (capReg cls) (hNoSys.2.2.2 cls)).trans
        (by change Function.update c1.data.regs regW w (capReg cls) = _; rw [Function.update_of_ne (reg_ne_of_val (by kic_reg_val))]; exact hCapEq1 cls))
  have hGInv : GlobalStateInv w c_init :=
    { hZero := (hFr6 regZero (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val))).trans hZ5
      hOne := (hFr6 regOne (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val))).trans hO5
      hW := (hRegPres regW (reg_not_mem_of_val (by kic_reg_val))).trans
        ((applyConsts_eq_of_not_mem_fst c3.data.regs pairs regW hNoSys.2.2.1).trans
          (by change Function.update c1.data.regs regW w regW = w; exact Function.update_self regW w c1.data.regs))
      hMemFits := fun a => by rw [hMemCopy a]; split_ifs; exact hFits0.2 _; exact Nat.two_pow_pos w
      hTouched := fun a ha => by
        have ha6 : a ∈ c5.touched ∪ Finset.Ico 0 (0 + nW) := by simpa [c_init, hTc6] using ha
        simp only [Finset.mem_union, Finset.mem_Ico] at ha6
        rcases ha6 with ha5 | ⟨_, _⟩
        · have ha4 := hTc5 ha5; rw [hSrc4, hDst4, hLen4] at ha4; simp only [Finset.mem_union, Finset.mem_Ico] at ha4
          rcases ha4 with (ha0 | ⟨_, _⟩) | ⟨_, _⟩
          · have : a ∈ Finset.Ico 0 (1 + wordsFor w xBits.length) := by simpa [c4, c3, hTc1, hTc0] using ha0
            simp only [Finset.mem_Ico] at this; have := wordsFor_mono w hXLen; omega
          · omega
          · omega
        · omega
      hCapsFit := fun cls => by rw [hCaps cls]; fin_cases cls <;> assumption }
  refine ⟨c_init, hs1.trans (((dSeg0.trans dConsts).ramExec_eq (spec := spec)).trans (hs5.trans (hs6.trans (dJmp.ramExec_eq (spec := spec))))),
    hGInv, rfl, by simp [c_init, hq6, hq5, c4, c3, hq1, hq0],
    by rw [hLen4] at ht5; dsimp [c_init, c4, c3, nW] at ht5 ht6 ⊢; omega,
    fun i hi hNotTmp => (hRegPres _ hNotTmp).trans (applyConsts_getElem_of_nodup c3.data.regs pairs i hi hND),
    hCaps,
    fun rg hNotSys hNotCap hNotP => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hNotSys
      have h1 := (hRegPres rg (by simp [hNotSys])).trans (applyConsts_eq_of_not_mem_fst _ pairs rg hNotP)
      rw [h1, hC3EqBase rg (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hNotSys.1, hNotSys.2.1, hNotCap 0, hNotCap 1, hNotCap 2, hNotCap 3⟩),
        Function.update_of_ne hNotSys.2.2.1],
    fun u hu => by
      rw [hMemCopy (stageBank w j + u)]; split_ifs
      · rw [Nat.add_sub_cancel_left, hMem0]
      · rw [writeWords_out]; right; simp only [List.length_cons, packBits_length hw0]; have := wordsFor_mono w hXLen; omega,
    fun addr hOut => by
      rw [hMemCopy addr]; simp [show ¬(stageBank w j ≤ addr ∧ addr < stageBank w j + nW) by omega]⟩

theorem allGameQueriesFit_liftM_prob_mem {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {α β : Type} {n : ℕ} (m : ProbComp α) (k : α → OracleComp (unifSpec + G) β)
    (h : AllGameQueriesFit n ((liftM m : OracleComp (unifSpec + G) α) >>= k))
    {a : α} (ha : a ∈ support m) : AllGameQueriesFit n (k a) := by
  induction m using OracleComp.inductionOn with
  | pure x => simp only [support_pure, Set.mem_singleton_iff] at ha; subst ha; simpa using h
  | query_bind u mx ih =>
      obtain ⟨v, _, hav⟩ := (mem_support_bind_iff _ _ _).1 ha
      exact ih v (h v) hav

theorem advGameBounded_unif_step {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    {fuel n : ℕ} {rem : Fin 2 → ℕ} {u : unifSpec.Domain}
    {mx : unifSpec.Range u → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hAdv : AdvGameBounded (keyIndGame S) fuel rem n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl u)) : OracleComp _ _) >>= mx)))
    (v : unifSpec.Range u) :
    AdvGameBounded (keyIndGame S) fuel rem n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx v)) := by
  obtain ⟨hF, hC, hFit⟩ := hAdv
  rw [simulateQ_bind, simulateQ_spec_query] at hF hFit; dsimp only [simMPrimAdv] at hF hFit
  refine ⟨by simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hF).2 v, fun k => ?_, hFit v⟩
  have hk := hC k; rw [simulateQ_bind, simulateQ_spec_query] at hk; dsimp only [simMPrimAdv] at hk
  simpa [isGameKind] using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hk).2 v

theorem advGameBounded_mprim_step {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    {fuel n : ℕ} {rem : Fin 2 → ℕ} {mpq : (MPrimGA ℓ Pt).Domain}
    {mx : (MPrimGA ℓ Pt).Range mpq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hAdv : AdvGameBounded (keyIndGame S) fuel rem n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inl mpq))) : OracleComp _ _) >>= mx)))
    {a : (MPrimGA ℓ Pt).Range mpq} (ha : a ∈ support (mprimProbImpl ℓ Pt MP mpq)) :
    AdvGameBounded (keyIndGame S) fuel rem n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a)) := by
  have hSimEq : simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
      ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inl mpq))) : OracleComp _ _) >>= mx) =
      (liftM (mprimProbImpl ℓ Pt MP mpq) : OracleComp (unifSpec + keyIndSpec S) _) >>=
        fun a' => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a') := by
    rw [simulateQ_bind, simulateQ_spec_query]; rcases mpq with _ | _ <;> rfl
  obtain ⟨hF, hC, hFit⟩ := hAdv; rw [hSimEq] at hF hFit
  refine ⟨aflIsQueryBoundP_liftM_prob_mem (fun _ => by simp) _ hF ha, fun k => ?_,
    allGameQueriesFit_liftM_prob_mem _ _ hFit ha⟩
  have hk := hC k; rw [hSimEq] at hk
  exact aflIsQueryBoundP_liftM_prob_mem (fun _ => by simp [isGameKind]) _ hk ha

theorem advGameBounded_keyInd_step {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    {fuel' n : ℕ} {rem : Fin 2 → ℕ} {kq : (keyIndSpec S).Domain}
    {mx : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hAdv : AdvGameBounded (keyIndGame S) (fuel' + 1) rem n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr kq))) : OracleComp _ _) >>= mx))) :
    (BitCodec.encode kq).length ≤ n ∧ 0 < rem (keyIndQueryKind kq) ∧
    ∀ a : (keyIndSpec S).Range kq,
      AdvGameBounded (keyIndGame S) fuel'
        (Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1)) n
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a)) := by
  have hSimK : simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
      ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr kq))) : OracleComp _ _) >>= mx) =
      (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) : OracleComp _ _) >>=
        fun a => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a) := by
    rw [simulateQ_bind, simulateQ_spec_query]; rfl
  obtain ⟨hF, hC, hFit⟩ := hAdv; rw [hSimK] at hF hFit
  refine ⟨hFit.1, ?_, fun a => ⟨by simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hF).2 a, fun k => ?_, hFit.2 a⟩⟩
  · have hk := hC (keyIndQueryKind kq); rw [hSimK] at hk
    simpa [isGameKind, keyIndGame, nativeGameCodec] using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hk).1
  · have hk := hC k; rw [hSimK] at hk; have hk1 := (isQueryBoundP_query_bind_iff _ _ _ _).1 hk
    by_cases hEq : k = keyIndQueryKind kq
    · subst hEq; simpa [Function.update_self, isGameKind, keyIndGame, nativeGameCodec] using hk1.2 a
    · have hValNe : (keyIndQueryKind kq).val ≠ k.val := fun h => hEq (Fin.ext h.symm)
      simpa [Function.update_of_ne hEq, isGameKind, keyIndGame, nativeGameCodec, hValNe] using hk1.2 a

/-- Unified `eqOnAnsAt` congruence for `kiFold` parameterized by any relation `RComp`
(instantiated with `Eq` in `Close1`/`Close2` Stage 2 and `CoupPure` in `Close2` Stage 1). -/
theorem kiFold_congr_eqOnAnsAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup} {n : ℕ}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {σ β : Type}
    (simMPrim : (q : (MPrimGA ℓ Pt).Domain) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut)
        { a : (MPrimGA ℓ Pt).Range q // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) q a })
    (stepGame : (kq : KeyIndQuery S) →
      ((keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) →
      σ → ({ a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a } → σ →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (K_done : Bool → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (RComp : OracleComp (unifSpec + specAnsAt spec_out ansOut) β →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β → Prop)
    (hDone : ∀ b st, RComp (K_done b st) (K_done b st))
    (hBindUnif : ∀ (u : unifSpec.Domain)
        (k₁ k₂ : unifSpec.Range u → OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      (∀ v, RComp (k₁ v) (k₂ v)) →
      RComp ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u)) : OracleComp _ _) >>= k₁)
        ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl u)) : OracleComp _ _) >>= k₂))
    (hBindMP : ∀ (mpq : (MPrimGA ℓ Pt).Domain)
        (k₁ k₂ : { a : (MPrimGA ℓ Pt).Range mpq // ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a } →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
      (∀ a, RComp (k₁ a) (k₂ a)) → RComp (simMPrim mpq >>= k₁) (simMPrim mpq >>= k₂))
    (hStepG : ∀ kq mx my st k₁ k₂,
      (∀ a, ShortAnsAt (keyIndSpec S) (fun _ => n) kq a →
        eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) (mx a) (my a)) →
      (∀ a st', RComp (k₁ a st') (k₂ a st')) →
      RComp (stepGame kq mx st k₁) (stepGame kq my st k₂)) :
    ∀ (X Y : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) (st : σ),
      eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) X Y →
      RComp (kiFold simMPrim stepGame K_done X st) (kiFold simMPrim stepGame K_done Y st) := by
  intro X
  induction X using OracleComp.inductionOn with
  | pure b => intro Y st hE; rw [eqOnAnsAt_pure_left hE]; exact hDone b st
  | query_bind t mx ih =>
      intro Y st hE
      rcases t with u | (mpq | kq)
      · obtain ⟨my, rfl, hmy⟩ := eqOnAnsAt_queryBind_inl_left hE
        exact hBindUnif u _ _ fun v => ih v (my v) st (hmy v)
      · obtain ⟨my, rfl, hmy⟩ := eqOnAnsAt_queryBind_inr_left hE
        exact hBindMP mpq _ _ fun a => ih a.1 (my a.1) st
          (hmy a.1 ((shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (fun _ => n) mpq a.1).2 a.2))
      · obtain ⟨my, rfl, hmy⟩ := eqOnAnsAt_queryBind_inr_left hE
        exact hStepG kq mx my st _ _
          (fun a ha => hmy a ((shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) (fun _ => n) kq a).2 ha))
          (fun a st' => ih a.1 (my a.1) st' (hmy a.1 ((shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) (fun _ => n) kq a.1).2 a.2)))

theorem ki_geom_immCapC {w slotWords : ℕ} (G_geom : BankGeom w slotWords) (j : Fin 8) :
    2 ^ w ≤ immCapC ∧ stageBank w j < immCapC ∧ bankSz w < immCapC ∧
    hubBuf1Addr w < immCapC ∧ hubBuf2Addr w < immCapC ∧ upGQSlot w slotWords j.val < immCapC ∧
    2 ^ (w - 1) - 1 < immCapC ∧ 1 + wordsFor w ramWireMin < immCapC := by
  have hw64 := G_geom.hw_lo; have hw192 := G_geom.hw_hi; have hPow := G_geom.pow_eq
  have hj8 := j.isLt; have hPosB : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hPow192 : 2 ^ w ≤ immCapC := by unfold immCapC; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hBankLt : stageBank w j < immCapC := by
    have : (4 + j.val) * bankSz w < 16 * bankSz w := Nat.mul_lt_mul_of_pos_right (by omega) hPosB
    unfold stageBank; omega
  have hMask : 2 ^ (w - 1) - 1 < immCapC := by
    have : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hInW : 1 + wordsFor w ramWireMin < immCapC := by
    have := wordsFor_le_self w ramWireMin; unfold ramWireMin immCapC at *; omega
  exact ⟨hPow192, hBankLt, by omega, by unfold hubBuf1Addr; omega, by unfold hubBuf2Addr; omega,
    G_geom.slot_lt_immCap (by omega), hMask, hInW⟩

end SharedGadgets

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon
