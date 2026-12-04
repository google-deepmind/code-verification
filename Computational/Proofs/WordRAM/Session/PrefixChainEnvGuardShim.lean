/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import Coin1Spec, Coin2Spec, CoinPhaseQSpec, CoinTopEnv, TopPrologue, SubSkel, closeAdvSubProg
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import CapMode, clsPredOne, clsPredTwoSum
public import Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore -- proof-setup: allow-public-import HybS0, hybS0CapBudget, hybImpl, hybCoinTopEnv, hybAmbEnv_adv
public import Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard -- proof-setup: allow-public-import GuardKind, GuardClass0Spec, guardStepCost, abortOnceCost, isScannedL3Coin, isScannedL3Adv
public import Computational.Proofs.WordRAM.Session.SessChainGuardBridge -- proof-setup: allow-public-import AmbPrimWords
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch

/-!
# Hybrid `HybS0 → MPrimGA` Post-Link Unwrap + Target-Guard Shim (`PrefixChainEnvGuardShim`)

**Not trusted.** Upgrades any single-hub linked program `p₀` over `HybS0 w ℓ Pt` (or
`HybS0 w ℓ Pt + W_leaf`) produced by `BankedChainLinkers.closeAdvSub_prog_at15` /
`closeCoin1_prog_at15` / `closeCoin2_prog_at15` into a target program `hybGuardProg` directly
over `MPrimGA ℓ Pt` (or `MPrimGA ℓ Pt + W_leaf`) with:
1. **Zero `.query` instructions in the appended tail (`hybGuardTailCode`, `541`/`542` instrs):**
   patches only `pc = 9` (dispatch length check, always fallthrough under `RAMDataFits`) to jump
   to `hybPreCheckCode` at `L := p₀.length` and `pc = class0JumpPC mode` to jump to
   `hybPostCheckCode` at `L + 14`, preserving `CapCfgInv`/`CapCfgB` verbatim for syntactic
   `IsQueryBoundP` with zero `SubSkel` friction!
2. **Exact prefix-word unwrap (`mem[a] = 0`) vs. chain-query target guard (`0 < mem[a]`):**
   * On prefix queries (`mem[a] = 0`, `HybS0.inl ⟨mpq⟩`), shifts `(a, n, o) ↦ (a + 1, n - w, o + 1)`
     before the existing `.query`, skips `guardTailCode` (`hybS0CapBudget = mprimAnsBudget` on
     prefix summand!), restores `(a, n, o)` (and `regCur = 0` in `.twoSum`), writes `mem[o] := 0`,
     and adds `w` to `regOutLen`.
   * On chain Class-0 queries (`0 < mem[a]`, `mem[a] % 2 = 0` in `.twoSum`), leaves `(a, n, o)`
     untouched and runs `SessPrimCapTargetGuard.guardTailCode` (upgrading `mprimAllCapBudget ℓ`
     to `mprimAnsBudget ℓ`!).
   * On Class-1 challenge queries (`mem[a] % 2 = 1` in `.twoSum`), leaves `(a, n, o)` untouched
     and exits directly at `pc = 16 → 21`.
3. **Concrete guarded closers (`hybGuardCloseAdvSub`, `hybGuardCloseCoin1`, `hybGuardCloseCoin2`)**
   and chain-only `HybChainWords` propagation into `HybCompGuardBudget`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle mprimAnsBudget sessionWireMin
  simMPrimAdv simMPrimCoin)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg RAMData RAMInstr
  RAMMacros RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep ShortAnsAt TargetRAMWithin
  TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec ansBudgetSum decodeOrDefault eqOnAnsAt
  evalOracleRAM evalRAMPhase natFieldBits packBits ramInstrBits ramInstrPreCost ramLoad
  ramProgramBits ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt
  specAnsAt stepFuel supportAnsAt unpackWords wordBits wordsFor writeWords)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz embStage hrChain
  hubBuf1Addr hubBuf2Addr immCapC primEnv_l2Adv rChain sBit sFuel1 sFuel2 sMode slotBase stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (Coin1Spec Coin2Spec CoinPhaseQSpec
  CoinQWithin CoinTopEnv SubMatchesSkel SubSkel TopPrologue abortHaltCode abortHaltCode_length
  abortHaltCode_progAllowed ambCoinEval1 ambCoinEval2 ambCoinEval2Cont ambCoinHandleLoop
  ambCoinStage1Loop bootPreBody bootPreBody_length bootPreBody_progAllowed canonBoolHaltCode
  canonBoolHaltCode_length canonBoolHaltCode_progAllowed capInrChal closeAdvSubProg
  closeAdvSub_prog_at15 closeCoin1Prog closeCoin1ProgBody closeCoin1_prog_at15 closeCoin2PostBody
  closeCoin2Prog closeCoin2ProgBody closeCoin2_prog_at15 coinPhaseCost coinQCallCode
  coinQCallCode_length coinQCallCode_progAllowed dropPrefixPackCode dropPrefixPackCode_length
  dropPrefixPackCode_progAllowed isQueryBoundP_mono_pred topBoolSlot topChalStepCost topChalUpCode
  topChalUpCode_length topChalUpCode_progAllowed topSlot28 topSlot30)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AllGameQueriesShortWhere
  PhaseQSpec SplitQWithin Step1Spec Step2Spec ambEval1 ambEval2Shared ambHandleLoop ambPostCont
  ambStage1LoopShared ambStage2Cont loadBoolForStageCode loadBoolForStageCode_length
  loadBoolForStageCode_progAllowed loadEmptyAtStageBankCode loadEmptyAtStageBankCode_length
  loadEmptyAtStageBankCode_progAllowed loadGQAtStageBankCode loadGQAtStageBankCode_length
  loadGQAtStageBankCode_progAllowed preExitCode preExitCode_length preExitCode_progAllowed
  primCallWords relocCallDispPC_bounds relocCallUnit_stage_length shortAnsAt_of_pair_encode_append
  stageInCodeLen stageInCode_length stageUnitLen support_restrictAnsAt_evalRAMPhase_of_halts)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv PassAInMode StageInMode
  stageInCode stageInCode_progAllowed stageInStepBound)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapCfgB CapCfgInv CapMode ConstBootInv
  DispatchTagInv ModeSpec RAMDataFits ShortAnsNonemptyAt ValidCapTarget WellFormedCapProg
  WellFormedDispatchProg bootPrefixOK_const capLeafCode capReg capReg_ne_sys clsPredOne
  clsPredTwoSum constBootHeader constBootHeader_length findDBlock isPostDecOffset
  isProtectedCapReg linkRegs modeNumClasses modeSpec_one modeSpec_twoSum not_isProtectedCapReg_fR
  packBits_length packBits_mem_lt queryDispatchCode queryDispatchCode_length queryDispatchLen
  ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStep regALen regAPtr regCur regOne regOutLen
  regTmp1 regTmp2 regTmp3 regZero supportAnsAt_subset_support sysReg sysReg_ne unpackWords_getElem
  unpackWords_length wellFormedCapProg_cfgQueryBudget wordsFor_mono writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (CfgQueryBudget ProgAt
  isQueryBoundP_evalOracleRAM_of_cfgBudget liftPred ramExec ramExec_step ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_length extractBoolBitCode_progAllowed hubLiftInrRawEntryPC
  packBits_singleton_bool primHubTailCode primHubTailCode_length primHubTailCode_progAllowed
  relocCallDispPC relocCallUnit relocCallUnit_progAllowed simPrimAdv simPrimCoin
  wellFormedDispatchProg_singleHub)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed
  np_ramRunHaltsAt_iff progAllowed_append unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardCore (HybBase HybDom HybS0 hybAmbEnv_adv
  hybBaseBudget hybCoinTopEnv hybImpl hybS0CapBudget packBits_replicate_false_append
  shortAnsAt_hybAdv_inl_inl_iff shortAnsAt_hybCoin_inl_iff wordsFor_add_w)
open Computational.Proofs.WordRAM.Session.SessChainGuardBridge (AmbPrimWords ambPrimWords_bind_add
  ambPrimWords_mono)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (mprimAllCapBudget
  mprimAllCapBudget_le_mprimAnsBudget sessPrimAllCapBudget sessPrimAllCapBudget_le_sessPrimAnsBudget)
open Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard (DetSteps GuardClass0Spec
  GuardKind GuardMemInv abortOnceCost card_le_two_pow_of_lt castReg16 castReg16_injective
  castReg16_ne_gReg castReg16_val class0JumpPC gReg gReg_ne_gReg guardClass0Spec_l3Adv
  guardClass0Spec_l3Coin guardStepCost guardTailCode guardTailCode_detSteps
  guardTailCode_instrBits_le guardTailCode_length guardTailCode_progAllowed isProtectedCapReg_castReg16
  isProtectedCapReg_gReg isScannedL3Adv isScannedL3Coin mapInstr modeAfterDPC
  progAllowed_map_castReg16 rGW rGWord ramInstrBits_mapInstr_castReg16)

namespace Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim

/-! ## §1. Hybrid Unwrap + Guard Gadgets, `ramProgramBits`, & Syntactic `CfgQueryBudget` -/

section HybGuardGadgets

/-- Flag register (`1` = prefix query unwrapped, `0` = non-prefix query). -/
@[expose] def rHybFlag {r_A : ℕ} : Fin (linkRegs rChain (r_A + 16)) := gReg 0 (by decide)
/-- Saved `regTmp1` (`a`) across prefix-query unwrap. -/
@[expose] def rHybSavePtr {r_A : ℕ} : Fin (linkRegs rChain (r_A + 16)) := gReg 1 (by decide)
/-- Saved `regALen` (`n`) across prefix-query unwrap. -/
@[expose] def rHybSaveLen {r_A : ℕ} : Fin (linkRegs rChain (r_A + 16)) := gReg 2 (by decide)
/-- Saved `regTmp2` (`o`) across prefix-query unwrap. -/
@[expose] def rHybSaveOut {r_A : ℕ} : Fin (linkRegs rChain (r_A + 16)) := gReg 3 (by decide)

/-- `14`-instruction pre-dispatch check placed at `L := p₀.length` (`pc = 9` jumps here).
Tests `mem[regTmp1]`: if `0 < mem[a]`, sets `rHybFlag := 0` and jumps to `pc = 10` unchanged;
otherwise (`mem[a] = 0`, prefix query), checks `capReg 0 = 0 → abortPC`, saves `(a, n, o)`,
shifts `(a + 1, n - w, o + 1)`, sets `rHybFlag := 1`, and jumps to `pc = 10`. -/
@[expose] def hybPreCheckCode {r_A : ℕ} (w basePC abortPC : ℕ) :
    RAMProgram (linkRegs rChain (r_A + 16)) :=
  [ .load rGWord regTmp1,
    .branch (.lt regZero rGWord) (basePC + 12),
    .branch (.eq (capReg 0) regZero) abortPC,
    .const rHybFlag 1,
    .copy rHybSavePtr regTmp1,
    .copy rHybSaveLen regALen,
    .copy rHybSaveOut regTmp2,
    .const rGW w,
    .bin .add regTmp1 regTmp1 regOne,
    .bin .sub regALen regALen rGW,
    .bin .add regTmp2 regTmp2 regOne,
    .jump 10,
    .const rHybFlag 0,
    .jump 10 ]

@[simp] theorem hybPreCheckCode_length {r_A : ℕ} (w basePC abortPC : ℕ) :
    (hybPreCheckCode (r_A := r_A) w basePC abortPC).length = 14 := rfl

/-- Post-query branch (`7` instrs for `.one`, `8` instrs for `.twoSum`) placed at `L + 14`.
If `rHybFlag = 0` (chain query), branches to `guardTailCode`; otherwise restores `(a, n, o)`
(and `regCur := 0` in `.twoSum`), writes `mem[o] := 0`, adds `w` to `regOutLen`, and jumps
straight to `modeAfterDPC mode` (skipping `guardTailCode`). -/
@[expose] def hybPostCheckCode {r_A : ℕ} (mode : CapMode) (guardPC : ℕ) :
    RAMProgram (linkRegs rChain (r_A + 16)) :=
  match mode with
  | .twoSum =>
      [ .branch (.eq rHybFlag regZero) guardPC,
        .copy regTmp1 rHybSavePtr,
        .copy regALen rHybSaveLen,
        .copy regTmp2 rHybSaveOut,
        .copy regCur regZero,
        .store regTmp2 regZero,
        .bin .add regOutLen regOutLen rGW,
        .jump (modeAfterDPC .twoSum) ]
  | _ =>
      [ .branch (.eq rHybFlag regZero) guardPC,
        .copy regTmp1 rHybSavePtr,
        .copy regALen rHybSaveLen,
        .copy regTmp2 rHybSaveOut,
        .store regTmp2 regZero,
        .bin .add regOutLen regOutLen rGW,
        .jump (modeAfterDPC mode) ]

@[expose] def hybPostCheckLen (mode : CapMode) : ℕ :=
  match mode with
  | .twoSum => 8
  | _ => 7

@[simp] theorem hybPostCheckCode_length {r_A : ℕ} (mode : CapMode) (guardPC : ℕ) :
    (hybPostCheckCode (r_A := r_A) mode guardPC).length = hybPostCheckLen mode := by
  cases mode <;> rfl

/-- Full appended tail at `L := p₀.length`: `hybPreCheckCode` (`14`) ++ `hybPostCheckCode`
(`7` or `8`) ++ `guardTailCode` (`520`), total `541` (`.one`) or `542` (`.twoSum`) instructions
and **zero** `.query` instructions. -/
@[expose] def hybGuardTailCode {r_A : ℕ} (kind : GuardKind) (mode : CapMode)
    (w ℓ kPt basePC abortPC : ℕ) : RAMProgram (linkRegs rChain (r_A + 16)) :=
  let guardPC := basePC + 14 + hybPostCheckLen mode
  hybPreCheckCode w basePC abortPC ++
  hybPostCheckCode mode guardPC ++
  guardTailCode kind w ℓ kPt guardPC (modeAfterDPC mode) abortPC

@[simp] theorem hybGuardTailCode_length {r_A : ℕ} (kind : GuardKind) (mode : CapMode)
    (w ℓ kPt basePC abortPC : ℕ) :
    (hybGuardTailCode (r_A := r_A) kind mode w ℓ kPt basePC abortPC).length =
      14 + hybPostCheckLen mode + 520 := by
  simp [hybGuardTailCode, List.length_append, Nat.add_assoc]

/-- Patched hybrid-to-target program: patches `pc = 9 → .jump L` and
`pc = class0JumpPC mode → .jump (L + 14)` and appends `hybGuardTailCode` at `L := p₀.length`. -/
@[expose] def hybGuardProg {r_A : ℕ} (kind : GuardKind) (mode : CapMode)
    (w ℓ kPt abortPC : ℕ) (p₀ : RAMProgram (linkRegs rChain r_A)) :
    RAMProgram (linkRegs rChain (r_A + 16)) :=
  let L := p₀.length
  (((p₀.map (mapInstr castReg16)).set 9 (.jump L)).set (class0JumpPC mode) (.jump (L + 14))) ++
    hybGuardTailCode kind mode w ℓ kPt L abortPC

@[simp] theorem hybGuardProg_length {r_A : ℕ} (kind : GuardKind) (mode : CapMode)
    (w ℓ kPt abortPC : ℕ) (p₀ : RAMProgram (linkRegs rChain r_A)) :
    (hybGuardProg kind mode w ℓ kPt abortPC p₀).length =
      p₀.length + (14 + hybPostCheckLen mode + 520) := by
  simp [hybGuardProg]

private theorem natFieldBits_lt_immCapC_shim {n : ℕ} (h : n < immCapC) : natFieldBits n < 395 := by
  unfold natFieldBits
  have hLen : ∀ k m : ℕ, m < 2 ^ k → (MainSecurity.natToBits m).length ≤ k := by
    intro k; induction k with
    | zero =>
        intro m hm
        have hm0 : m = 0 := by omega
        rw [hm0]; simp [MainSecurity.natToBits]
    | succ k ih =>
        intro m hm
        cases m with
        | zero => simp [MainSecurity.natToBits]
        | succ m' =>
            simp only [MainSecurity.natToBits, List.length_cons]
            have hDiv : (m' + 1) / 2 < 2 ^ k := by
              rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
              calc m' + 1 < 2 ^ (k + 1) := hm
                _ = 2 ^ k * 2 := by rw [pow_succ]
            exact Nat.add_le_add_right (ih _ hDiv) 1
  have h1 := hLen 195 n (by unfold immCapC at h; exact h)
  omega

private theorem ramInstrBits_le_of_ltC_shim {r : ℕ} (instr : RAMInstr r)
    (hReg : ∀ rg : Fin r, rg.val < immCapC)
    (hImm : match instr with
      | .const _ v => v < immCapC
      | .jump t | .branch _ t => t < immCapC
      | .macro id _ _ _ _ => id < immCapC
      | _ => True) :
    ramInstrBits instr ≤ 2000 := by
  have hb : ∀ rg : Fin r, natFieldBits rg.val < 395 := fun rg => natFieldBits_lt_immCapC_shim (hReg rg)
  cases instr with
  | const d v =>
      dsimp only [ramInstrBits]; have := hb d; have := natFieldBits_lt_immCapC_shim hImm; omega
  | copy d s => dsimp only [ramInstrBits]; have := hb d; have := hb s; omega
  | bin _ d i j =>
      dsimp only [ramInstrBits]; have := hb d; have := hb i; have := hb j; omega
  | load d a => dsimp only [ramInstrBits]; have := hb d; have := hb a; omega
  | store a s => dsimp only [ramInstrBits]; have := hb a; have := hb s; omega
  | jump t => dsimp only [ramInstrBits]; have := natFieldBits_lt_immCapC_shim hImm; omega
  | branch c t =>
      cases c with
      | eq i j =>
          dsimp only [ramInstrBits]; have := hb i; have := hb j
          have := natFieldBits_lt_immCapC_shim hImm; omega
      | lt i j =>
          dsimp only [ramInstrBits]; have := hb i; have := hb j
          have := natFieldBits_lt_immCapC_shim hImm; omega
  | rand d s => dsimp only [ramInstrBits]; have := hb d; have := hb s; omega
  | query p l o n =>
      dsimp only [ramInstrBits]; have := hb p; have := hb l; have := hb o; have := hb n; omega
  | «macro» id p l o n =>
      dsimp only [ramInstrBits]
      have := natFieldBits_lt_immCapC_shim hImm
      have := hb p; have := hb l; have := hb o; have := hb n; omega
  | halt p l => dsimp only [ramInstrBits]; have := hb p; have := hb l; omega

theorem hybGuardProg_ramProgramBits_le {r_A w ℓ kPt abortPC : ℕ}
    (kind : GuardKind) (mode : CapMode) (p₀ : RAMProgram (linkRegs rChain r_A))
    (hw : 64 ≤ w) (hwHi : w ≤ 192) (hrA : r_A + 4096 < immCapC)
    (hEll : 26 * ℓ + 20000 < immCapC) (hkPt : kPt ≤ 512)
    (hPLen : p₀.length + 552 < immCapC) (hAbort : abortPC < immCapC) :
    ramProgramBits (hybGuardProg kind mode w ℓ kPt abortPC p₀) ≤
      ramProgramBits p₀ + 1090000 := by
  have hPostLe : hybPostCheckLen mode ≤ 8 := by cases mode <;> decide
  have hImmBig : 20000 < immCapC := by unfold immCapC; norm_num
  have hRegAll : ∀ rg : Fin (linkRegs rChain (r_A + 16)), rg.val < immCapC := fun rg => by
    have hlt := rg.isLt; unfold linkRegs rChain at hlt; omega
  have hAfterLt : modeAfterDPC mode < immCapC := by
    unfold modeAfterDPC; cases mode <;> (dsimp [queryDispatchLen]; omega)
  have hPreBits : ((hybPreCheckCode (r_A := r_A) w p₀.length abortPC).map ramInstrBits).sum ≤
      14 * 2000 := by
    simp only [hybPreCheckCode, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have b1 := ramInstrBits_le_of_ltC_shim (.load rGWord regTmp1) hRegAll trivial
    have b2 := ramInstrBits_le_of_ltC_shim (.branch (.lt regZero rGWord) (p₀.length + 12)) hRegAll (by omega)
    have b3 := ramInstrBits_le_of_ltC_shim (.branch (.eq (capReg 0) regZero) abortPC) hRegAll hAbort
    have b4 := ramInstrBits_le_of_ltC_shim (.const rHybFlag 1) hRegAll (by omega)
    have b5 := ramInstrBits_le_of_ltC_shim (.copy rHybSavePtr regTmp1) hRegAll trivial
    have b6 := ramInstrBits_le_of_ltC_shim (.copy rHybSaveLen regALen) hRegAll trivial
    have b7 := ramInstrBits_le_of_ltC_shim (.copy rHybSaveOut regTmp2) hRegAll trivial
    have b8 := ramInstrBits_le_of_ltC_shim (.const rGW w) hRegAll (by omega)
    have b9 := ramInstrBits_le_of_ltC_shim (.bin .add regTmp1 regTmp1 regOne) hRegAll trivial
    have b10 := ramInstrBits_le_of_ltC_shim (.bin .sub regALen regALen rGW) hRegAll trivial
    have b11 := ramInstrBits_le_of_ltC_shim (.bin .add regTmp2 regTmp2 regOne) hRegAll trivial
    have b12 := ramInstrBits_le_of_ltC_shim (.jump 10) hRegAll (by omega)
    have b13 := ramInstrBits_le_of_ltC_shim (.const rHybFlag 0) hRegAll (by omega)
    have b14 := ramInstrBits_le_of_ltC_shim (.jump 10) hRegAll (by omega)
    omega
  have hPost7 : ∀ (gpc tgt : ℕ), gpc < immCapC → tgt < immCapC →
      (([.branch (.eq rHybFlag regZero) gpc, .copy regTmp1 rHybSavePtr, .copy regALen rHybSaveLen,
         .copy regTmp2 rHybSaveOut, .store regTmp2 regZero, .bin .add regOutLen regOutLen rGW,
         .jump tgt] : RAMProgram (linkRegs rChain (r_A + 16))).map ramInstrBits).sum ≤ 7 * 2000 := by
    intro gpc tgt hgpc htgt
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have b1 := ramInstrBits_le_of_ltC_shim (.branch (.eq rHybFlag regZero) gpc) hRegAll hgpc
    have b2 := ramInstrBits_le_of_ltC_shim (.copy regTmp1 rHybSavePtr) hRegAll trivial
    have b3 := ramInstrBits_le_of_ltC_shim (.copy regALen rHybSaveLen) hRegAll trivial
    have b4 := ramInstrBits_le_of_ltC_shim (.copy regTmp2 rHybSaveOut) hRegAll trivial
    have b5 := ramInstrBits_le_of_ltC_shim (.store regTmp2 regZero) hRegAll trivial
    have b6 := ramInstrBits_le_of_ltC_shim (.bin .add regOutLen regOutLen rGW) hRegAll trivial
    have b7 := ramInstrBits_le_of_ltC_shim (.jump tgt) hRegAll htgt
    omega
  have hPost8 : ∀ (gpc tgt : ℕ), gpc < immCapC → tgt < immCapC →
      (([.branch (.eq rHybFlag regZero) gpc, .copy regTmp1 rHybSavePtr, .copy regALen rHybSaveLen,
         .copy regTmp2 rHybSaveOut, .copy regCur regZero, .store regTmp2 regZero,
         .bin .add regOutLen regOutLen rGW,
         .jump tgt] : RAMProgram (linkRegs rChain (r_A + 16))).map ramInstrBits).sum ≤ 8 * 2000 := by
    intro gpc tgt hgpc htgt
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have b1 := ramInstrBits_le_of_ltC_shim (.branch (.eq rHybFlag regZero) gpc) hRegAll hgpc
    have b2 := ramInstrBits_le_of_ltC_shim (.copy regTmp1 rHybSavePtr) hRegAll trivial
    have b3 := ramInstrBits_le_of_ltC_shim (.copy regALen rHybSaveLen) hRegAll trivial
    have b4 := ramInstrBits_le_of_ltC_shim (.copy regTmp2 rHybSaveOut) hRegAll trivial
    have b5 := ramInstrBits_le_of_ltC_shim (.copy regCur regZero) hRegAll trivial
    have b6 := ramInstrBits_le_of_ltC_shim (.store regTmp2 regZero) hRegAll trivial
    have b7 := ramInstrBits_le_of_ltC_shim (.bin .add regOutLen regOutLen rGW) hRegAll trivial
    have b8 := ramInstrBits_le_of_ltC_shim (.jump tgt) hRegAll htgt
    omega
  have hGpcLt : p₀.length + 14 + hybPostCheckLen mode < immCapC := by omega
  have hPostBits : ((hybPostCheckCode (r_A := r_A) mode (p₀.length + 14 + hybPostCheckLen mode)).map
      ramInstrBits).sum ≤ 8 * 2000 := by
    cases mode with
    | twoSum => exact hPost8 _ _ hGpcLt hAfterLt
    | uncapped | one | threeRightSum | fourSum2 => exact le_trans (hPost7 _ _ hGpcLt hAfterLt) (by omega)
  have hSetLe : ∀ (xs : List (RAMInstr (linkRegs rChain (r_A + 16)))) (idx : ℕ)
      (v : RAMInstr (linkRegs rChain (r_A + 16))),
      ((xs.set idx v).map ramInstrBits).sum ≤ (xs.map ramInstrBits).sum + ramInstrBits v := by
    intro xs idx v
    induction xs generalizing idx with
    | nil => simp
    | cons _ tl ih =>
        cases idx with
        | zero => simp; omega
        | succ k => simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; have := ih k; omega
  have hMapEq : ((p₀.map (mapInstr castReg16)).map ramInstrBits).sum = (p₀.map ramInstrBits).sum := by
    simp [List.map_map, Function.comp_def, ramInstrBits_mapInstr_castReg16]
  have hJ1 : ramInstrBits (.jump p₀.length : RAMInstr (linkRegs rChain (r_A + 16))) ≤ 400 := by
    dsimp only [ramInstrBits]; have := natFieldBits_lt_immCapC_shim (by omega : p₀.length < immCapC); omega
  have hJ2 : ramInstrBits (.jump (p₀.length + 14) : RAMInstr (linkRegs rChain (r_A + 16))) ≤ 400 := by
    dsimp only [ramInstrBits]; have := natFieldBits_lt_immCapC_shim (by omega : p₀.length + 14 < immCapC); omega
  have hSetSum :
      ((((p₀.map (mapInstr castReg16)).set 9 (.jump p₀.length)).set (class0JumpPC mode)
        (.jump (p₀.length + 14))).map ramInstrBits).sum ≤ (p₀.map ramInstrBits).sum + 800 := by
    have s1 := hSetLe ((p₀.map (mapInstr castReg16)).set 9 (.jump p₀.length)) (class0JumpPC mode)
      (.jump (p₀.length + 14))
    have s2 := hSetLe (p₀.map (mapInstr castReg16)) 9 (.jump p₀.length)
    omega
  have hRegBits : natFieldBits (linkRegs rChain (r_A + 16)) ≤
      natFieldBits (linkRegs rChain r_A) + 400 := by
    have := natFieldBits_lt_immCapC_shim (by unfold linkRegs rChain; omega : linkRegs rChain (r_A + 16) < immCapC)
    omega
  have hLenBits : natFieldBits (hybGuardProg kind mode w ℓ kPt abortPC p₀).length ≤ 400 := by
    have hp'Len : (hybGuardProg kind mode w ℓ kPt abortPC p₀).length =
        p₀.length + (14 + hybPostCheckLen mode + 520) := hybGuardProg_length ..
    rw [hp'Len]
    have hLenLt : p₀.length + (14 + hybPostCheckLen mode + 520) < immCapC :=
      lt_of_le_of_lt
        (Nat.add_le_add_left (le_trans (Nat.add_le_add_right (Nat.add_le_add_left hPostLe 14) 520)
          (by decide : 14 + 8 + 520 ≤ 552)) p₀.length)
        hPLen
    exact Nat.le_of_lt (lt_trans (natFieldBits_lt_immCapC_shim hLenLt) (by decide : 395 < 400))
  have hGuardBits := guardTailCode_instrBits_le (r_A := r_A) kind hw hwHi hrA hEll hkPt
    (guardPC := p₀.length + 14 + hybPostCheckLen mode) (by omega) hAfterLt hAbort
  have hSumProg : ((hybGuardProg kind mode w ℓ kPt abortPC p₀).map ramInstrBits).sum =
      ((((p₀.map (mapInstr castReg16)).set 9 (.jump p₀.length)).set (class0JumpPC mode)
        (.jump (p₀.length + 14))).map ramInstrBits).sum +
      ((hybPreCheckCode (r_A := r_A) w p₀.length abortPC).map ramInstrBits).sum +
      ((hybPostCheckCode (r_A := r_A) mode (p₀.length + 14 + hybPostCheckLen mode)).map ramInstrBits).sum +
      ((guardTailCode (r_A := r_A) kind w ℓ kPt (p₀.length + 14 + hybPostCheckLen mode)
        (modeAfterDPC mode) abortPC).map ramInstrBits).sum := by
    unfold hybGuardProg hybGuardTailCode
    simp only [List.map_append, List.sum_append, Nat.add_assoc]
  unfold ramProgramBits
  rw [hSumProg]
  clear * - hRegBits hLenBits hSetSum hPreBits hPostBits hGuardBits
  omega

private theorem ramStepWithin_congr_pc_shim {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {p₁ p₂ : RAMProgram r} {c : RAMCfg r}
    (h : p₁[c.pc]? = p₂[c.pc]?) :
    ramStepWithin (spec := spec) w RAMMacros.none maxTime p₁ c =
      ramStepWithin (spec := spec) w RAMMacros.none maxTime p₂ c := by
  unfold ramStepWithin ramStep; rw [h]

private theorem next_of_jump_step_shim {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime tgt : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hp : p[c.pc]? = some (.jump tgt))
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    c'.pc = tgt ∧ c'.data = c.data := by
  unfold ramStepWithin ramStep at hst
  simp only [hp, ramInstrPreCost] at hst
  split_ifs at hst with h1
  · simp only [pure_bind, h1, ↓reduceIte, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hst
    subst hst; exact ⟨rfl, rfl⟩
  · simp at hst

/-- **Syntactic `CfgQueryBudget` on `hybGuardProg`** (for ANY target spec `spec` with `ModeSpec`!):
proves `CapCfgInv` and `CapCfgB` are preserved verbatim across all 4 patched `.jump` sites
(`pc = 9`, `class0JumpPC mode`, `L + 11`, `L + 13`), with zero `.query` instructions in the tail. -/
theorem hybGuard_cfgQueryBudget {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w cap0 cap1 abortPC T ℓ kPt : ℕ}
    {preBody postBody : RAMProgram (linkRegs rChain r_A)}
    (kind : GuardKind) (mode : CapMode)
    {clsPred : Fin 4 → spec.Domain → Bool} (cls : Fin 4)
    (hMode : mode = .one ∨ mode = .twoSum)
    (hModeSpec : ModeSpec mode spec w clsPred)
    (hClsLt : cls.val < modeNumClasses mode)
    (hPreLen : preBody.length = 2)
    (hAbortGe : 8 + queryDispatchLen mode ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length]) postBody) :
    let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 ++ postBody
    let p' := hybGuardProg kind mode w ℓ kPt abortPC p₀
    let caps : Fin 4 → ℕ := ![cap0, cap1, 0, 0]
    let dBlocks := [(8, regALen (r_R := rChain) (r_A := r_A + 16), regOutLen, abortPC)]
    CfgQueryBudget spec w p' T (clsPred cls)
      (CapCfgInv mode 6 dBlocks (ConstBootInv cls (caps cls)))
      (CapCfgB mode 6 dBlocks cls (caps cls)) ∧
    ∀ c₀ : RAMCfg (linkRegs rChain (r_A + 16)), c₀.pc = 0 →
      CapCfgInv mode 6 dBlocks (ConstBootInv cls (caps cls)) c₀ ∧
      CapCfgB mode 6 dBlocks cls (caps cls) c₀ ≤ caps cls := by
  intro p₀ p' caps dBlocks
  have h6Pre : 6 + (preBody.map (mapInstr castReg16)).length = 8 := by simp [hPreLen]
  have h6Pre0 : 6 + preBody.length = 8 := by omega
  have hPLenGe : 8 + queryDispatchLen mode ≤ p₀.length := by
    simp [p₀, constBootHeader_length, hPreLen, queryDispatchCode_length]; omega
  have hClsJumpLt : class0JumpPC mode < p₀.length := by
    rcases hMode with rfl | rfl <;> (dsimp [class0JumpPC, queryDispatchLen] at hPLenGe ⊢; omega)
  have hClsJumpNe9 : class0JumpPC mode ≠ 9 := by rcases hMode with rfl | rfl <;> decide
  have h9Lt : 9 < p₀.length := by
    rcases hMode with rfl | rfl <;> (dsimp [queryDispatchLen] at hPLenGe; omega)
  let tgtOK := ValidCapTarget 6 (queryDispatchLen mode)
    [6 + (preBody.map (mapInstr castReg16)).length]
  have hTgtGe : ∀ t, 8 + queryDispatchLen mode ≤ t → tgtOK t := fun t ht =>
    ⟨by omega, fun s hs => by simp only [List.mem_singleton, h6Pre] at hs; omega⟩
  have hAfterOK : tgtOK (modeAfterDPC mode) := hTgtGe _ (by unfold modeAfterDPC; omega)
  let preCheckUn : RAMProgram (linkRegs rChain (r_A + 16)) :=
    [ .load rGWord regTmp1,
      .branch (.lt regZero rGWord) (p₀.length + 12),
      .branch (.eq (capReg 0) regZero) abortPC,
      .const rHybFlag 1,
      .copy rHybSavePtr regTmp1,
      .copy rHybSaveLen regALen,
      .copy rHybSaveOut regTmp2,
      .const rGW w,
      .bin .add regTmp1 regTmp1 regOne,
      .bin .sub regALen regALen rGW,
      .bin .add regTmp2 regTmp2 regOne,
      .jump (modeAfterDPC mode),
      .const rHybFlag 0,
      .jump (modeAfterDPC mode) ]
  have hPreCheckAllow : ProgAllowed (fun rg : Fin (linkRegs rChain (r_A + 16)) => !isProtectedCapReg rg)
      tgtOK preCheckUn := by
    have hT12 := hTgtGe (p₀.length + 12) (by omega)
    have hTAb := hTgtGe abortPC hAbortGe
    have hNotProt : ∀ (k : ℕ) (hk : k < 22), k ∈ ([11, 15, 16, 17, 18] : List ℕ) →
        (!isProtectedCapReg (sysReg (r_R := rChain) (r_A := r_A + 16) k hk)) = true := by
      intro k hk hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
        simp [isProtectedCapReg, sysReg, regZero, regOne]
    simp only [preCheckUn, ProgAllowed, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [InstrAllowed, rGWord, rHybFlag, rHybSavePtr, rHybSaveLen, rHybSaveOut, rGW,
        isProtectedCapReg_gReg, hT12, hTAb, hAfterOK, regTmp1, regALen, regTmp2, hNotProt]
  have hPostCheckAllow : ProgAllowed (fun rg : Fin (linkRegs rChain (r_A + 16)) => !isProtectedCapReg rg)
      tgtOK (hybPostCheckCode mode (p₀.length + 14 + hybPostCheckLen mode)) := by
    have hTG := hTgtGe (p₀.length + 14 + hybPostCheckLen mode) (by omega)
    have hNotProt : ∀ (k : ℕ) (hk : k < 22), k ∈ ([10, 11, 13, 15, 16, 17, 18, 19] : List ℕ) →
        (!isProtectedCapReg (sysReg (r_R := rChain) (r_A := r_A + 16) k hk)) = true := by
      intro k hk hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [isProtectedCapReg, sysReg, regZero, regOne]
    rcases hMode with rfl | rfl
    · simp only [hybPostCheckCode, ProgAllowed, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp [InstrAllowed, hTG, hAfterOK, regTmp1, regALen, regTmp2, regOutLen, hNotProt]
    · simp only [hybPostCheckCode, ProgAllowed, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp [InstrAllowed, hTG, hAfterOK, regTmp1, regALen, regTmp2, regCur, regOutLen, hNotProt]
  have hGuardAllow : ProgAllowed (fun rg : Fin (linkRegs rChain (r_A + 16)) => !isProtectedCapReg rg)
      tgtOK (guardTailCode kind w ℓ kPt (p₀.length + 14 + hybPostCheckLen mode)
        (modeAfterDPC mode) abortPC) :=
    guardTailCode_progAllowed kind w ℓ kPt _ (modeAfterDPC mode) abortPC
      hAfterOK (hTgtGe _ hAbortGe) (fun t h1 _ => hTgtGe t (by omega))
  let tailUn := preCheckUn ++ hybPostCheckCode mode (p₀.length + 14 + hybPostCheckLen mode) ++
    guardTailCode kind w ℓ kPt (p₀.length + 14 + hybPostCheckLen mode) (modeAfterDPC mode) abortPC
  let postUn := postBody.map (mapInstr castReg16) ++ tailUn
  let p_un : RAMProgram (linkRegs rChain (r_A + 16)) :=
    constBootHeader w cap0 cap1 0 0 ++ preBody.map (mapInstr castReg16) ++
      queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 ++ postUn
  have hpUnEq : p₀.map (mapInstr castReg16) ++ tailUn = p_un := by
    have hBootMap : (constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0).map
        (mapInstr castReg16) = constBootHeader w cap0 cap1 0 0 := rfl
    have hDispMap : (queryDispatchCode (r_R := rChain) (r_A := r_A) w (2 ^ w - 1) mode
        regALen regOutLen abortPC 8).map (mapInstr castReg16) =
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 := by
      rcases hMode with rfl | rfl <;> rfl
    dsimp only [p₀, p_un, postUn, tailUn]
    simp only [List.map_append, hBootMap, hDispMap, List.append_assoc]
  have hBootUn : ProgAt p_un 0 (constBootHeader w (caps 0) (caps 1) (caps 2) (caps 3)) := by
    have hAll : ProgAt p_un 0 p_un := fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi]
    obtain ⟨h012, _⟩ := ProgAt.split_append hAll
    obtain ⟨h01, _⟩ := ProgAt.split_append h012
    simpa [caps] using (ProgAt.split_append h01).1
  have hWFUn : WellFormedDispatchProg w (2 ^ w - 1) mode p_un 6 dBlocks := by
    have h := wellFormedDispatchProg_singleHub (r_R := rChain) (r_A := r_A + 16)
      w cap0 cap1 abortPC mode (preBody.map (mapInstr castReg16)) postUn
      (by rw [h6Pre]; exact hAbortGe)
      (by simpa [h6Pre, h6Pre0] using progAllowed_map_castReg16 hPreAllow)
      (progAllowed_append
        (by simpa [h6Pre, h6Pre0] using progAllowed_map_castReg16 hPostAllow)
        (progAllowed_append (progAllowed_append hPreCheckAllow hPostCheckAllow) hGuardAllow))
    simpa [p_un, dBlocks, h6Pre, h6Pre0] using h
  have hCapUn : WellFormedCapProg spec w (2 ^ w - 1) T mode p_un 6 dBlocks clsPred cls (caps cls)
      (ConstBootInv cls (caps cls)) :=
    { wf_dispatch := hWFUn
      boot_ok := bootPrefixOK_const spec w T p_un caps cls hBootUn
      mode_ok := hModeSpec
      cls_lt := hClsLt }
  obtain ⟨hBUn, hInitUn⟩ := wellFormedCapProg_cfgQueryBudget hCapUn
  have hP9 : p'[9]? = some (.jump p₀.length) := by
    dsimp only [p', hybGuardProg]
    rw [List.getElem?_append_left (by simp [h9Lt]),
      List.getElem?_set_ne hClsJumpNe9, List.getElem?_set_self (by simp [h9Lt])]
  have hPCls : p'[class0JumpPC mode]? = some (.jump (p₀.length + 14)) := by
    dsimp only [p', hybGuardProg]
    rw [List.getElem?_append_left (by simp [hClsJumpLt]),
      List.getElem?_set_self (by simp [hClsJumpLt])]
  have hPL11 : p'[p₀.length + 11]? = some (.jump 10) := by
    dsimp only [p', hybGuardProg, hybGuardTailCode]
    rw [List.getElem?_append_right (by simp),
      show p₀.length + 11 - (((p₀.map (mapInstr castReg16)).set 9 (.jump p₀.length)).set
        (class0JumpPC mode) (.jump (p₀.length + 14))).length = 11 by simp,
      List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp)]
    rfl
  have hPL13 : p'[p₀.length + 13]? = some (.jump 10) := by
    dsimp only [p', hybGuardProg, hybGuardTailCode]
    rw [List.getElem?_append_right (by simp),
      show p₀.length + 13 - (((p₀.map (mapInstr castReg16)).set 9 (.jump p₀.length)).set
        (class0JumpPC mode) (.jump (p₀.length + 14))).length = 13 by simp,
      List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp)]
    rfl
  have hPOther : ∀ pc, pc ≠ 9 → pc ≠ class0JumpPC mode → pc ≠ p₀.length + 11 →
      pc ≠ p₀.length + 13 → p'[pc]? = p_un[pc]? := by
    intro pc h9 hCls h11 h13
    rw [← hpUnEq]
    dsimp only [p', hybGuardProg, hybGuardTailCode, tailUn]
    by_cases hlt : pc < p₀.length
    · rw [List.getElem?_append_left (by simp [hlt]),
        List.getElem?_append_left (by simp [hlt]),
        List.getElem?_set_ne (Ne.symm hCls),
        List.getElem?_set_ne (Ne.symm h9)]
    · rw [List.getElem?_append_right (by simp; omega)]
      conv_rhs => rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_set, List.length_map]
      rw [List.append_assoc, List.append_assoc]
      have hPreUnLen : preCheckUn.length = 14 := rfl
      by_cases h14 : pc - p₀.length < 14
      · rw [List.getElem?_append_left (by simp [h14])]
        conv_rhs => rw [List.getElem?_append_left (by rw [hPreUnLen]; exact h14)]
        have hSubNe11 : pc - p₀.length ≠ 11 := by omega
        have hSubNe13 : pc - p₀.length ≠ 13 := by omega
        generalize pc - p₀.length = k at h14 hSubNe11 hSubNe13
        rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
          first | omega | rfl
      · rw [List.getElem?_append_right (by simp; omega)]
        conv_rhs => rw [List.getElem?_append_right (by rw [hPreUnLen]; omega)]
        rw [hybPreCheckCode_length, hPreUnLen]
  -- Helper: jumping from `pc ≥ 6` (outside or inside `dBlocks` with `isPostDecOffset = false`) to `tgt ≥ 8 + dLen`
  have hExitInv : ∀ {c c' : RAMCfg (linkRegs rChain (r_A + 16))} {tgt : ℕ},
      6 ≤ c.pc → 8 + queryDispatchLen mode ≤ tgt →
      CapCfgInv mode 6 dBlocks (ConstBootInv cls (caps cls)) c →
      c'.pc = tgt → c'.data = c.data →
      CapCfgInv mode 6 dBlocks (ConstBootInv cls (caps cls)) c' := by
    intro c c' tgt h6 ht hInv hpc' hd'
    have hnb0 : ¬ (c.pc < 6) := by omega
    have hnb' : ¬ (c'.pc < 6) := by omega
    have hPost : c.data.regs regZero = 0 ∧ c.data.regs regOne = 1 := by
      have h := hInv; simp only [CapCfgInv, hnb0, ↓reduceIte] at h; exact ⟨h.1, h.2.1⟩
    have hf' : findDBlock (queryDispatchLen mode) c'.pc dBlocks = none := by
      simp [findDBlock, dBlocks]; omega
    simp [CapCfgInv, hnb', hd', hPost.1, hPost.2, hf']
  have hExitBud : ∀ {c c' : RAMCfg (linkRegs rChain (r_A + 16))} {tgt : ℕ},
      6 ≤ c.pc → 8 + queryDispatchLen mode ≤ tgt →
      c'.pc = tgt → c'.data = c.data →
      CapCfgB mode 6 dBlocks cls (caps cls) c' ≤ CapCfgB mode 6 dBlocks cls (caps cls) c := by
    intro c c' tgt h6 ht hpc' hd'
    have hnb0 : ¬ (c.pc < 6) := by omega
    have hnb' : ¬ (c'.pc < 6) := by omega
    have hf' : findDBlock (queryDispatchLen mode) c'.pc dBlocks = none := by
      simp [findDBlock, dBlocks]; omega
    simp only [CapCfgB, hnb0, hnb', ↓reduceIte, hd', hf']
    cases findDBlock (queryDispatchLen mode) c.pc dBlocks <;> simp
  -- Helper: jumping from `L + 11` or `L + 13` (`findDBlock = none`) to `10` (offset `2`, `isPostDecOffset = false`)
  have hEnter10 : ∀ {c c' : RAMCfg (linkRegs rChain (r_A + 16))},
      8 + queryDispatchLen mode ≤ c.pc →
      CapCfgInv mode 6 dBlocks (ConstBootInv cls (caps cls)) c →
      c'.pc = 10 → c'.data = c.data →
      CapCfgInv mode 6 dBlocks (ConstBootInv cls (caps cls)) c' ∧
      CapCfgB mode 6 dBlocks cls (caps cls) c' ≤ CapCfgB mode 6 dBlocks cls (caps cls) c := by
    intro c c' hGe hInv hpc' hd'
    have hnb0 : ¬ (c.pc < 6) := by omega
    have hnb' : ¬ (c'.pc < 6) := by omega
    have hPost : c.data.regs regZero = 0 ∧ c.data.regs regOne = 1 := by
      have h := hInv; simp only [CapCfgInv, hnb0, ↓reduceIte] at h; exact ⟨h.1, h.2.1⟩
    have hf0 : findDBlock (queryDispatchLen mode) c.pc dBlocks = none := by
      simp [findDBlock, dBlocks]; omega
    have h10Lt : 10 < 8 + queryDispatchLen mode := by
      rcases hMode with rfl | rfl <;> decide
    have hf' : findDBlock (queryDispatchLen mode) c'.pc dBlocks =
        some (8, regALen, regOutLen, abortPC) := by
      simp [findDBlock, dBlocks, hpc', h10Lt]
    have hSub2 : c'.pc - 8 = 2 := by omega
    have hTag2 : DispatchTagInv mode (c'.pc - 8) c' := by
      rw [hSub2]; cases mode <;> simp [DispatchTagInv]
    have hPostDec2 : isPostDecOffset mode cls (c'.pc - 8) = false := by
      rw [hSub2]; rcases hMode with rfl | rfl <;> (fin_cases cls <;> rfl)
    refine ⟨?_, ?_⟩
    · simp [CapCfgInv, hnb', hd', hPost.1, hPost.2, hf', hTag2]
    · simp [CapCfgB, hnb0, hnb', hf0, hf', hd', hPostDec2]
  refine ⟨{
    inv_next := fun {c c'} hInv hst => by
      by_cases h9 : c.pc = 9
      · obtain ⟨hpc', hd'⟩ := next_of_jump_step_shim (h9 ▸ hP9) hst
        exact hExitInv (by omega) hPLenGe hInv hpc' hd'
      · by_cases hCls : c.pc = class0JumpPC mode
        · obtain ⟨hpc', hd'⟩ := next_of_jump_step_shim (hCls ▸ hPCls) hst
          have h6 : 6 ≤ c.pc := by rcases hMode with rfl | rfl <;> (dsimp [class0JumpPC] at hCls; omega)
          exact hExitInv h6 (by omega) hInv hpc' hd'
        · by_cases h11 : c.pc = p₀.length + 11
          · obtain ⟨hpc', hd'⟩ := next_of_jump_step_shim (h11 ▸ hPL11) hst
            exact (hEnter10 (by omega) hInv hpc' hd').1
          · by_cases h13 : c.pc = p₀.length + 13
            · obtain ⟨hpc', hd'⟩ := next_of_jump_step_shim (h13 ▸ hPL13) hst
              exact (hEnter10 (by omega) hInv hpc' hd').1
            · rw [ramStepWithin_congr_pc_shim (hPOther c.pc h9 hCls h11 h13)] at hst
              exact hBUn.inv_next hInv hst
    budget_mono := fun {c c'} hInv hst => by
      by_cases h9 : c.pc = 9
      · obtain ⟨hpc', hd'⟩ := next_of_jump_step_shim (h9 ▸ hP9) hst
        exact hExitBud (by omega) hPLenGe hpc' hd'
      · by_cases hCls : c.pc = class0JumpPC mode
        · obtain ⟨hpc', hd'⟩ := next_of_jump_step_shim (hCls ▸ hPCls) hst
          have h6 : 6 ≤ c.pc := by rcases hMode with rfl | rfl <;> (dsimp [class0JumpPC] at hCls; omega)
          exact hExitBud h6 (by omega) hpc' hd'
        · by_cases h11 : c.pc = p₀.length + 11
          · obtain ⟨hpc', hd'⟩ := next_of_jump_step_shim (h11 ▸ hPL11) hst
            exact (hEnter10 (by omega) hInv hpc' hd').2
          · by_cases h13 : c.pc = p₀.length + 13
            · obtain ⟨hpc', hd'⟩ := next_of_jump_step_shim (h13 ▸ hPL13) hst
              exact (hEnter10 (by omega) hInv hpc' hd').2
            · rw [ramStepWithin_congr_pc_shim (hPOther c.pc h9 hCls h11 h13)] at hst
              exact hBUn.budget_mono hInv hst
    query_dec := fun {c ptr len outR outLen q rem} hInv hp ht hf hdec hP => by
      have h9 : c.pc ≠ 9 := by intro h; rw [h, hP9] at hp; cases hp
      have hCls : c.pc ≠ class0JumpPC mode := by intro h; rw [h, hPCls] at hp; cases hp
      have h11 : c.pc ≠ p₀.length + 11 := by intro h; rw [h, hPL11] at hp; cases hp
      have h13 : c.pc ≠ p₀.length + 13 := by intro h; rw [h, hPL13] at hp; cases hp
      have hpUn : p_un[c.pc]? = some (.query ptr len outR outLen) := by
        rwa [← hPOther c.pc h9 hCls h11 h13]
      obtain ⟨h1, h2⟩ := hBUn.query_dec hInv hpUn ht hf hdec hP
      refine ⟨h1, fun {c'} hst => ?_⟩
      rw [ramStepWithin_congr_pc_shim (hPOther c.pc h9 hCls h11 h13)] at hst
      exact h2 hst
  }, hInitUn⟩

theorem hybGuard_isQueryBoundP_one {ι : Type} (spec : OracleSpec ι)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w cap0 abortPC T ℓ kPt : ℕ}
    {preBody postBody : RAMProgram (linkRegs rChain r_A)}
    (kind : GuardKind) (hw : 1 ≤ w) (hPreLen : preBody.length = 2)
    (hAbortGe : 8 + queryDispatchLen .one ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .one) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .one) [6 + preBody.length]) postBody)
    (dOut : Out) (x : In) :
    let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 0 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++ postBody
    let p' := hybGuardProg kind .one w ℓ kPt abortPC p₀
    IsQueryBoundP (evalOracleRAM (spec := spec) w RAMMacros.none p' dOut T x)
      (fun q => q.isRight = true) cap0 := by
  intro p₀ p'
  obtain ⟨hB, hInit⟩ := hybGuard_cfgQueryBudget spec (cap0 := cap0) (cap1 := 0)
    (abortPC := abortPC) (T := T) (ℓ := ℓ) (kPt := kPt) kind .one 0
    (Or.inl rfl) (modeSpec_one spec hw) (by decide) hPreLen hAbortGe hPreAllow hPostAllow
  have hQB := isQueryBoundP_evalOracleRAM_of_cfgBudget (dOut := dOut) (x := x) hB fun c₀ hL =>
    hInit c₀ (by unfold ramLoad at hL; dsimp only at hL; split_ifs at hL; cases hL; rfl)
  exact isQueryBoundP_mono_pred hQB (by rintro (_ | _) h <;> simp [liftPred, clsPredOne] at h ⊢) le_rfl

theorem hybGuard_isQueryBoundP_twoSum_inl {ι₀ ι₁ : Type}
    (S₀ : OracleSpec ι₀) (S₁ : OracleSpec ι₁)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec S₀.Domain] [BitCodec S₁.Domain]
    [BitCodec (Σ q : S₀.Domain, S₀.Range q)] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    {r_A w cap0 cap1 abortPC T ℓ kPt : ℕ}
    {preBody postBody : RAMProgram (linkRegs rChain r_A)}
    (kind : GuardKind) (hw : 1 ≤ w) (hPreLen : preBody.length = 2)
    (hAbortGe : 8 + queryDispatchLen .twoSum ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + preBody.length]) postBody)
    (dOut : Out) (x : In) :
    let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC 8 ++ postBody
    let p' := hybGuardProg kind .twoSum w ℓ kPt abortPC p₀
    IsQueryBoundP (evalOracleRAM (spec := S₀ + S₁) w RAMMacros.none p' dOut T x)
      (fun q => q matches .inr (.inl _)) cap0 := by
  intro p₀ p'
  obtain ⟨hB, hInit⟩ := hybGuard_cfgQueryBudget (S₀ + S₁) (cap0 := cap0) (cap1 := cap1)
    (abortPC := abortPC) (T := T) (ℓ := ℓ) (kPt := kPt) kind .twoSum 0
    (Or.inr rfl) (modeSpec_twoSum S₀ S₁ hw) (by decide) hPreLen hAbortGe hPreAllow hPostAllow
  have hQB := isQueryBoundP_evalOracleRAM_of_cfgBudget (dOut := dOut) (x := x) hB fun c₀ hL =>
    hInit c₀ (by unfold ramLoad at hL; dsimp only at hL; split_ifs at hL; cases hL; rfl)
  exact isQueryBoundP_mono_pred hQB (by rintro (_ | (_ | _)) h <;> first | rfl | cases h) le_rfl

theorem hybGuard_isQueryBoundP_twoSum_inr {ι₀ ι₁ : Type}
    (S₀ : OracleSpec ι₀) (S₁ : OracleSpec ι₁)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec S₀.Domain] [BitCodec S₁.Domain]
    [BitCodec (Σ q : S₀.Domain, S₀.Range q)] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    {r_A w cap0 cap1 abortPC T ℓ kPt : ℕ}
    {preBody postBody : RAMProgram (linkRegs rChain r_A)}
    (kind : GuardKind) (hw : 1 ≤ w) (hPreLen : preBody.length = 2)
    (hAbortGe : 8 + queryDispatchLen .twoSum ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + preBody.length]) postBody)
    (dOut : Out) (x : In) :
    let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC 8 ++ postBody
    let p' := hybGuardProg kind .twoSum w ℓ kPt abortPC p₀
    IsQueryBoundP (evalOracleRAM (spec := S₀ + S₁) w RAMMacros.none p' dOut T x)
      (fun q => q matches .inr (.inr _)) cap1 := by
  intro p₀ p'
  obtain ⟨hB, hInit⟩ := hybGuard_cfgQueryBudget (S₀ + S₁) (cap0 := cap0) (cap1 := cap1)
    (abortPC := abortPC) (T := T) (ℓ := ℓ) (kPt := kPt) kind .twoSum 1
    (Or.inr rfl) (modeSpec_twoSum S₀ S₁ hw) (by decide) hPreLen hAbortGe hPreAllow hPostAllow
  have hQB := isQueryBoundP_evalOracleRAM_of_cfgBudget (dOut := dOut) (x := x) hB fun c₀ hL =>
    hInit c₀ (by unfold ramLoad at hL; dsimp only at hL; split_ifs at hL; cases hL; rfl)
  exact isQueryBoundP_mono_pred hQB (by rintro (_ | (_ | _)) h <;> first | rfl | cases h) le_rfl

end HybGuardGadgets

/-! ## §2. `HybS0 → MPrimGA` Query Translation, Real-Oracle Commutation, & `HybTargetMap` -/

section HybToMPrim

/-- Translates `unifSpec + HybS0 w ℓ Pt` queries directly to `unifSpec + MPrimGA ℓ Pt`. -/
@[expose] def hybToMPrimCoin (w ℓ : ℕ) (Pt : Type) :
    QueryImpl (unifSpec + HybS0 w ℓ Pt) (OracleComp (unifSpec + MPrimGA ℓ Pt))
  | .inl u => (query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u) :
      OracleComp (unifSpec + MPrimGA ℓ Pt) (Fin (u + 1)))
  | .inr (.inl ⟨mpq⟩) => (query (spec := unifSpec + MPrimGA ℓ Pt) (.inr mpq) :
      OracleComp (unifSpec + MPrimGA ℓ Pt) ((MPrimGA ℓ Pt).Range mpq))
  | .inr (.inr spq) => (query (spec := unifSpec + MPrimGA ℓ Pt) (.inr (.inr spq)) :
      OracleComp (unifSpec + MPrimGA ℓ Pt) ((sessPrimSpec ℓ Pt).Range spq))

/-- Translates `unifSpec + (HybS0 w ℓ Pt + W_leaf)` queries directly to
`unifSpec + (MPrimGA ℓ Pt + W_leaf)`. -/
@[expose] def hybToMPrimAdv (w ℓ : ℕ) (Pt : Type) {ιW : Type} (W_leaf : OracleSpec ιW) :
    QueryImpl (unifSpec + (HybS0 w ℓ Pt + W_leaf))
      (OracleComp (unifSpec + (MPrimGA ℓ Pt + W_leaf)))
  | .inl u => (query (spec := unifSpec + (MPrimGA ℓ Pt + W_leaf)) (.inl u) :
      OracleComp (unifSpec + (MPrimGA ℓ Pt + W_leaf)) (Fin (u + 1)))
  | .inr (.inl (.inl ⟨mpq⟩)) =>
      (query (spec := unifSpec + (MPrimGA ℓ Pt + W_leaf)) (.inr (.inl mpq)) :
        OracleComp (unifSpec + (MPrimGA ℓ Pt + W_leaf)) ((MPrimGA ℓ Pt).Range mpq))
  | .inr (.inl (.inr spq)) =>
      (query (spec := unifSpec + (MPrimGA ℓ Pt + W_leaf)) (.inr (.inl (.inr spq))) :
        OracleComp (unifSpec + (MPrimGA ℓ Pt + W_leaf)) ((sessPrimSpec ℓ Pt).Range spq))
  | .inr (.inr wq) =>
      (query (spec := unifSpec + (MPrimGA ℓ Pt + W_leaf)) (.inr (.inr wq)) :
        OracleComp (unifSpec + (MPrimGA ℓ Pt + W_leaf)) (W_leaf.Range wq))


theorem simMPrimCoin_hybToMPrimCoin {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (w ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (X : OracleComp (unifSpec + HybS0 w ℓ Pt) α) :
    simulateQ (simMPrimCoin ℓ Pt MP) (simulateQ (hybToMPrimCoin w ℓ Pt) X) =
      simulateQ (simPrimCoin (hybImpl (w := w) MP)) X := by
  induction X using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q mx ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      rcases q with u | (hmpq | spq)
      · exact bind_congr ih
      · rcases hmpq with ⟨pq₀ | spq⟩
        · dsimp only [hybToMPrimCoin]
          exact (congrArg (· >>= _)
            (simulateQ_spec_query (simMPrimCoin ℓ Pt MP) (.inr (.inl pq₀)))).trans (bind_congr ih)
        · dsimp only [hybToMPrimCoin]
          exact (congrArg (· >>= _)
            (simulateQ_spec_query (simMPrimCoin ℓ Pt MP) (.inr (.inr spq)))).trans (bind_congr ih)
      · dsimp only [hybToMPrimCoin]
        exact (congrArg (· >>= _)
          (simulateQ_spec_query (simMPrimCoin ℓ Pt MP) (.inr (.inr spq)))).trans (bind_congr ih)

theorem simMPrimAdv_hybToMPrimAdv {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (w ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    {ιW : Type} (W_leaf : OracleSpec ιW) {α : Type}
    (X : OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) α) :
    simulateQ (simMPrimAdv ℓ Pt MP W_leaf) (simulateQ (hybToMPrimAdv w ℓ Pt W_leaf) X) =
      simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf) X := by
  induction X using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q mx ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      rcases q with u | ((hmpq | spq) | wq)
      · exact bind_congr ih
      · rcases hmpq with ⟨pq₀ | spq⟩
        · dsimp only [hybToMPrimAdv]
          exact (congrArg (· >>= _)
            (simulateQ_spec_query (simMPrimAdv ℓ Pt MP W_leaf) (.inr (.inl (.inl pq₀))))).trans
            (bind_congr ih)
        · dsimp only [hybToMPrimAdv]
          exact (congrArg (· >>= _)
            (simulateQ_spec_query (simMPrimAdv ℓ Pt MP W_leaf) (.inr (.inl (.inr spq))))).trans
            (bind_congr ih)
      · dsimp only [hybToMPrimAdv]
        exact (congrArg (· >>= _)
          (simulateQ_spec_query (simMPrimAdv ℓ Pt MP W_leaf) (.inr (.inl (.inr spq))))).trans
          (bind_congr ih)
      · dsimp only [hybToMPrimAdv]
        exact (congrArg (· >>= _)
          (simulateQ_spec_query (simMPrimAdv ℓ Pt MP W_leaf) (.inr (.inr wq)))).trans
          (bind_congr ih)

/-- Specification of how a hybrid oracle `spec₀` maps onto its target oracle `spec₁`
(`HybS0 → MPrimGA` for `.one`, `HybS0 + W_leaf → MPrimGA + W_leaf` for `.twoSum`). -/
structure HybTargetMap {ι₀ ι₁ : Type} (spec₀ : OracleSpec.{0, 0} ι₀) (spec₁ : OracleSpec.{0, 0} ι₁)
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    (bCap₀ : spec₀.Domain → ℕ) (bCap₁ bHead₁ : spec₁.Domain → ℕ)
    (w : ℕ) (mode : CapMode) (clsPred₁ : Fin 4 → spec₁.Domain → Bool) where
  mapQ : spec₀.Domain → spec₁.Domain
  isPref : spec₀.Domain → Bool
  rEq : ∀ q : spec₀.Domain, spec₁.Range (mapQ q) = spec₀.Range q
  pref_word0_zero : ∀ (q : spec₀.Domain) (mem : ℕ → ℕ) (a n : ℕ) (rem : List Bool),
    isPref q = true → (∀ x, mem x < 2 ^ w) →
    BitCodec.decode (α := spec₀.Domain) (unpackWords w mem a n) = some (q, rem) →
    mem a = 0 ∧ w < n ∧
      BitCodec.decode (α := spec₁.Domain) (unpackWords w mem (a + 1) (n - w)) = some (mapQ q, rem) ∧
      (mode = .twoSum → mem (a + 1) % 2 = 0)
  nonpref_word0_pos : ∀ (q : spec₀.Domain) (mem : ℕ → ℕ) (a n : ℕ) (rem : List Bool),
    isPref q = false → (∀ x, mem x < 2 ^ w) →
    BitCodec.decode (α := spec₀.Domain) (unpackWords w mem a n) = some (q, rem) →
    0 < mem a ∧ BitCodec.decode (α := spec₁.Domain) (unpackWords w mem a n) = some (mapQ q, rem)
  encode_ans_pref : ∀ (q : spec₀.Domain) (ans : spec₁.Range (mapQ q)),
    isPref q = true →
    BitCodec.encode (⟨q, rEq q ▸ ans⟩ : Σ q', spec₀.Range q') =
      List.replicate w false ++ BitCodec.encode (⟨mapQ q, ans⟩ : Σ q', spec₁.Range q')
  encode_ans_nonpref : ∀ (q : spec₀.Domain) (ans : spec₁.Range (mapQ q)),
    isPref q = false →
    BitCodec.encode (⟨q, rEq q ▸ ans⟩ : Σ q', spec₀.Range q') =
      BitCodec.encode (⟨mapQ q, ans⟩ : Σ q', spec₁.Range q')
  budget_pref : ∀ (q : spec₀.Domain) (ans : spec₁.Range (mapQ q)),
    isPref q = true →
    ShortAnsAt spec₁ bHead₁ (mapQ q) ans →
    ShortAnsAt spec₀ bCap₀ q (rEq q ▸ ans)
  budget_cap : ∀ (q : spec₀.Domain) (ans : spec₁.Range (mapQ q)),
    ShortAnsAt spec₁ bCap₁ (mapQ q) ans →
    ShortAnsAt spec₀ bCap₀ q (rEq q ▸ ans)
  budget_nonpref_iff : ∀ (q : spec₀.Domain) (ans : spec₁.Range (mapQ q)),
    isPref q = false →
    (ShortAnsAt spec₁ bCap₁ (mapQ q) ans ↔ ShortAnsAt spec₀ bCap₀ q (rEq q ▸ ans))
  nonpref_cls0_even : ∀ (q : spec₀.Domain) (mem : ℕ → ℕ) (a n : ℕ) (rem : List Bool),
    mode = .twoSum → isPref q = false → (∀ x, mem x < 2 ^ w) →
    BitCodec.decode (α := spec₀.Domain) (unpackWords w mem a n) = some (q, rem) →
    (mem a % 2 = 0 ↔ clsPred₁ 0 (mapQ q) = true)

/-- Restricts an answer-bounded `spec₀` computation at `bCap₀` to an answer-bounded `spec₁`
computation at `bCap₁` along `M : HybTargetMap`. -/
@[expose] def HybTargetMap.restrictImpl {ι₀ ι₁ : Type}
    {spec₀ : OracleSpec.{0, 0} ι₀} {spec₁ : OracleSpec.{0, 0} ι₁}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {bCap₁ bHead₁ : spec₁.Domain → ℕ}
    {w : ℕ} {mode : CapMode} {clsPred₁ : Fin 4 → spec₁.Domain → Bool}
    (M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w mode clsPred₁) :
    QueryImpl (unifSpec + specAnsAt spec₀ bCap₀) (OracleComp (unifSpec + specAnsAt spec₁ bCap₁))
  | .inl u => (query (spec := unifSpec + specAnsAt spec₁ bCap₁) (.inl u) :
      OracleComp (unifSpec + specAnsAt spec₁ bCap₁) (Fin (u + 1)))
  | .inr q =>
      (fun a : { a : spec₁.Range (M.mapQ q) // ShortAnsAt spec₁ bCap₁ (M.mapQ q) a } =>
        (⟨M.rEq q ▸ a.1, M.budget_cap q a.1 a.2⟩ :
          { a : spec₀.Range q // ShortAnsAt spec₀ bCap₀ q a })) <$>
      (query (spec := unifSpec + specAnsAt spec₁ bCap₁) (.inr (M.mapQ q)) :
        OracleComp (unifSpec + specAnsAt spec₁ bCap₁)
          { a : spec₁.Range (M.mapQ q) // ShortAnsAt spec₁ bCap₁ (M.mapQ q) a })

private theorem eq_zero_of_lt_pow_of_testBit_false {w v : ℕ} (hLt : v < 2 ^ w)
    (hB : ∀ i < w, v.testBit i = false) : v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · simp [hB i hi]
  · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hDiv0 : v / 2 ^ i = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le hLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hDiv0]

private theorem unpackWords_drop_w {w : ℕ} (hw0 : 0 < w) (mem : ℕ → ℕ) (a n : ℕ) (hwn : w ≤ n) :
    (unpackWords w mem a n).drop w = unpackWords w mem (a + 1) (n - w) := by
  apply List.ext_getElem
  · rw [List.length_drop, unpackWords_length hw0, unpackWords_length hw0]
  · intro i hi1 hi2
    have hi : i < n - w := by rw [unpackWords_length hw0] at hi2; exact hi2
    rw [List.getElem_drop, unpackWords_getElem hw0 mem a n (w + i) (by omega),
      unpackWords_getElem hw0 mem (a + 1) (n - w) i hi]
    have hDiv : (w + i) / w = 1 + i / w := by
      rw [Nat.add_div_left i hw0, Nat.add_comm]
    have hMod : (w + i) % w = i % w := Nat.add_mod_left w i
    rw [hDiv, hMod, Nat.add_assoc]

private theorem testBit_zero_of_head {w : ℕ} (hw0 : 0 < w) (mem : ℕ → ℕ) (a n : ℕ) (b : Bool)
    (tl : List Bool) (h : unpackWords w mem a n = b :: tl) :
    (mem a).testBit 0 = b := by
  have hn : 0 < n := by
    have := unpackWords_length hw0 mem a n; rw [h] at this; simp at this; omega
  have h0 := unpackWords_getElem hw0 mem a n 0 hn
  simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod] at h0
  rw [← h0]; simp [h]

private theorem testBit_one_of_cons_cons {w : ℕ} (hw2 : 2 ≤ w) (mem : ℕ → ℕ) (a n : ℕ)
    (b0 b1 : Bool) (tl : List Bool) (h : unpackWords w mem a n = b0 :: b1 :: tl) :
    (mem a).testBit 1 = b1 := by
  have hw0 : 0 < w := by omega
  have hn : 1 < n := by
    have := unpackWords_length hw0 mem a n; rw [h] at this; simp at this; omega
  have h1 := unpackWords_getElem hw0 mem a n 1 hn
  rw [Nat.div_eq_of_lt (by omega : 1 < w), Nat.add_zero, Nat.mod_eq_of_lt (by omega : 1 < w)] at h1
  rw [← h1]; simp [h]

private theorem decode_hybDom_elim {k : ℕ} {α : Type} [BitCodec α] {bs : List Bool}
    {x : HybDom k α} {rem : List Bool}
    (h : BitCodec.decode bs = some (x, rem)) :
    ∃ hLen : k ≤ bs.length,
      (∀ i (hi : i < k), bs[i]'(lt_of_lt_of_le hi hLen) = false) ∧
      BitCodec.decode (α := α) (bs.drop k) = some (x.val, rem) := by
  unfold BitCodec.decode at h
  dsimp only [PrefixChainEnvGuardCore.instBitCodecHybDom] at h
  split_ifs at h with hC
  · cases hD : BitCodec.decode (α := α) (bs.drop k) with
    | none => simp [hD] at h
    | some vr =>
        simp only [hD, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hx, rfl⟩ := h
        refine ⟨hC.1, fun i hi => ?_, by rw [← hx]⟩
        have hTakeI : (bs.take k)[i]'(by rw [List.length_take, Nat.min_eq_left hC.1]; exact hi) = false := by
          simp [hC.2]
        simpa [List.getElem_take] using hTakeI

private theorem decode_mprim_nonempty {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {bs : List Bool} {mpq : (MPrimGA ℓ Pt).Domain} {rem : List Bool}
    (h : BitCodec.decode bs = some (mpq, rem)) : 0 < bs.length := by
  cases bs with
  | nil => cases h
  | cons _ _ => simp

private theorem encode_hybS0_sigma_inr {w ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (spq : (sessPrimSpec ℓ Pt).Domain) (ans : (sessPrimSpec ℓ Pt).Range spq) :
    BitCodec.encode (⟨.inr spq, ans⟩ : Σ q' : (HybS0 w ℓ Pt).Domain, (HybS0 w ℓ Pt).Range q') =
      BitCodec.encode (⟨.inr spq, ans⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q') :=
  rfl

private theorem encode_hybS0_sigma_inl {w ℓ : ℕ} {Pt : Type} [BitCodec Pt] (hw1 : 1 ≤ w)
    (mpq : (MPrimGA ℓ Pt).Domain) (ans : (MPrimGA ℓ Pt).Range mpq) :
    BitCodec.encode (⟨.inl ⟨mpq⟩, ans⟩ : Σ q' : (HybS0 w ℓ Pt).Domain, (HybS0 w ℓ Pt).Range q') =
      List.replicate w false ++
        BitCodec.encode (⟨mpq, ans⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q') := by
  change false :: (List.replicate (w - 1) false ++
    BitCodec.encode (⟨mpq, ans⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')) = _
  rw [← List.cons_append, ← List.replicate_succ, Nat.sub_add_cancel hw1]

/-- `HybTargetMap` for PRG coin mode (`.one`): `HybS0 w ℓ Pt → MPrimGA ℓ Pt`. -/
def hybTargetMap_coin {Pt : Type} [BitCodec Pt] (w ℓ : ℕ) (hw : 64 ≤ w) :
    HybTargetMap (HybS0 w ℓ Pt) (MPrimGA ℓ Pt) (hybS0CapBudget w ℓ)
      (mprimAllCapBudget ℓ) (mprimAnsBudget ℓ) w .one clsPredOne where
  mapQ
    | .inl ⟨mpq⟩ => mpq
    | .inr spq => .inr spq
  isPref
    | .inl _ => true
    | .inr _ => false
  rEq
    | .inl _ => rfl
    | .inr _ => rfl
  pref_word0_zero q mem a n rem hPref hMem hDec := by
    have hw0 : 0 < w := by omega
    have hw1 : 1 ≤ w := by omega
    rcases q with hmpq | spq
    · rcases hmpq with ⟨mpq⟩
      cases hU : unpackWords w mem a n with
      | nil => rw [hU] at hDec; cases hDec
      | cons b tl =>
          rw [hU] at hDec
          cases b with
          | true =>
              change Option.map (fun p : (sessPrimSpec ℓ Pt).Domain × List Bool => (Sum.inr p.1, p.2))
                (BitCodec.decode tl) = some (Sum.inl ({ val := mpq } : HybDom (w - 1) (MPrimGA ℓ Pt).Domain), rem) at hDec
              rcases BitCodec.decode (α := (sessPrimSpec ℓ Pt).Domain) tl with _ | ⟨_, _⟩ <;> simp at hDec
          | false =>
              change Option.map (fun p : HybDom (w - 1) (MPrimGA ℓ Pt).Domain × List Bool => (Sum.inl p.1, p.2))
                (BitCodec.decode tl) = some (Sum.inl ({ val := mpq } : HybDom (w - 1) (MPrimGA ℓ Pt).Domain), rem) at hDec
              rcases hDT : BitCodec.decode (α := HybDom (w - 1) (MPrimGA ℓ Pt).Domain) tl with _ | ⟨x, r⟩
              · simp [hDT] at hDec
              · simp only [hDT, Option.map_some, Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq] at hDec
                obtain ⟨rfl, rfl⟩ := hDec
                obtain ⟨hLen, hAllF, hDrop⟩ := decode_hybDom_elim hDT
                have hDropPos := decode_mprim_nonempty hDrop
                have hULenW := unpackWords_length hw0 mem a n
                have hULen : n = 1 + tl.length := by
                  have := hULenW; rw [hU] at this; simp at this; omega
                have hDropLen : (tl.drop (w - 1)).length = tl.length - (w - 1) := List.length_drop
                have hwn : w < n := by omega
                have hM0 : mem a = 0 := by
                  apply eq_zero_of_lt_pow_of_testBit_false (hMem a)
                  intro i hi
                  have hgi := unpackWords_getElem hw0 mem a n i (by omega)
                  rw [Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mod_eq_of_lt hi] at hgi
                  rw [← hgi]
                  cases i with
                  | zero => simp [hU]
                  | succ i' =>
                      have : (unpackWords w mem a n)[i' + 1]'(by omega) = tl[i']'(by omega) := by
                        simp [hU]
                      rw [this]; exact hAllF i' (by omega)
                have hDropEq : (unpackWords w mem a n).drop w = tl.drop (w - 1) := by
                  rw [hU]; cases w with | zero => omega | succ w' => simp [List.drop_succ_cons]
                rw [← unpackWords_drop_w hw0 mem a n (by omega), hDropEq]
                exact ⟨hM0, hwn, hDrop, fun h => by cases h⟩
    · simp at hPref
  nonpref_word0_pos q mem a n rem hPref hMem hDec := by
    have hw0 : 0 < w := by omega
    rcases q with hmpq | spq
    · simp at hPref
    · cases hU : unpackWords w mem a n with
      | nil => rw [hU] at hDec; cases hDec
      | cons b tl =>
          rw [hU] at hDec
          cases b with
          | false =>
              change Option.map (fun p : HybDom (w - 1) (MPrimGA ℓ Pt).Domain × List Bool => (Sum.inl p.1, p.2))
                (BitCodec.decode tl) = some (Sum.inr spq, rem) at hDec
              rcases BitCodec.decode (α := HybDom (w - 1) (MPrimGA ℓ Pt).Domain) tl with _ | ⟨_, _⟩ <;> simp at hDec
          | true =>
              change Option.map (fun p : (sessPrimSpec ℓ Pt).Domain × List Bool => (Sum.inr p.1, p.2))
                (BitCodec.decode tl) = some (Sum.inr spq, rem) at hDec
              rcases hDT : BitCodec.decode (α := (sessPrimSpec ℓ Pt).Domain) tl with _ | ⟨s', r⟩
              · simp [hDT] at hDec
              · simp only [hDT, Option.map_some, Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at hDec
                obtain ⟨rfl, rfl⟩ := hDec
                have hB0 : (mem a).testBit 0 = true := testBit_zero_of_head hw0 mem a n true tl hU
                have hPos : 0 < mem a := by
                  by_contra h0; have : mem a = 0 := by omega
                  rw [this] at hB0; simp at hB0
                refine ⟨hPos, ?_⟩
                change Option.map (fun p : (sessPrimSpec ℓ Pt).Domain × List Bool => (Sum.inr p.1, p.2))
                  (BitCodec.decode tl) = some (Sum.inr s', r)
                simp [hDT]
  encode_ans_pref q ans hPref := by
    rcases q with hmpq | spq
    · rcases hmpq with ⟨mpq⟩
      exact encode_hybS0_sigma_inl (by omega) mpq ans
    · simp at hPref
  encode_ans_nonpref q ans hPref := by
    rcases q with hmpq | spq
    · simp at hPref
    · exact encode_hybS0_sigma_inr spq ans
  budget_pref q ans hPref hHead := by
    rcases q with hmpq | spq
    · rcases hmpq with ⟨mpq⟩
      exact (shortAnsAt_hybCoin_inl_iff mpq ans).2 hHead
    · simp at hPref
  budget_cap q ans hCap := by
    rcases q with hmpq | spq
    · rcases hmpq with ⟨mpq⟩
      dsimp only at hCap ⊢
      refine (shortAnsAt_hybCoin_inl_iff mpq ans).2 ?_
      unfold ShortAnsAt at hCap ⊢
      have := mprimAllCapBudget_le_mprimAnsBudget ℓ mpq; omega
    · have h1 := (shortAnsAt_sum_inr_iff _ _ _ _ spq ans).1 hCap
      exact (shortAnsAt_sum_inr_iff _ _ _ _ spq ans).2 h1
  budget_nonpref_iff q ans hPref := by
    rcases q with hmpq | spq
    · simp at hPref
    · exact (shortAnsAt_sum_inr_iff _ _ _ _ spq ans).trans
        (shortAnsAt_sum_inr_iff _ _ _ _ spq ans).symm
  nonpref_cls0_even _ _ _ _ _ hMode := by cases hMode

/-- `HybTargetMap` for oracle-adversary mode (`.twoSum`):
`HybS0 w ℓ Pt + W_leaf → MPrimGA ℓ Pt + W_leaf`. -/
def hybTargetMap_adv {Pt : Type} [BitCodec Pt] {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (w ℓ : ℕ) (hw : 64 ≤ w) :
    HybTargetMap (HybS0 w ℓ Pt + W_leaf) (MPrimGA ℓ Pt + W_leaf)
      (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      (ansBudgetSum (mprimAllCapBudget ℓ) bChal)
      (ansBudgetSum (mprimAnsBudget ℓ) bChal) w .twoSum clsPredTwoSum where
  mapQ
    | .inl (.inl ⟨mpq⟩) => .inl mpq
    | .inl (.inr spq) => .inl (.inr spq)
    | .inr wq => .inr wq
  isPref
    | .inl (.inl _) => true
    | _ => false
  rEq
    | .inl (.inl _) => rfl
    | .inl (.inr _) => rfl
    | .inr _ => rfl
  pref_word0_zero q mem a n rem hPref hMem hDec := by
    have hw0 : 0 < w := by omega
    have hw1 : 1 ≤ w := by omega
    rcases q with (hmpq | spq) | wq
    · rcases hmpq with ⟨mpq⟩
      cases hU : unpackWords w mem a n with
      | nil => rw [hU] at hDec; cases hDec
      | cons b0 tl0 =>
          rw [hU] at hDec
          cases b0 with
          | true =>
              change Option.map (fun p : W_leaf.Domain × List Bool => (Sum.inr p.1, p.2))
                (BitCodec.decode tl0) = some (Sum.inl (Sum.inl ({ val := mpq } : HybDom (w - 1) (MPrimGA ℓ Pt).Domain)), rem) at hDec
              rcases BitCodec.decode (α := W_leaf.Domain) tl0 with _ | ⟨_, _⟩ <;> simp at hDec
          | false =>
              change Option.map (fun p : (HybS0 w ℓ Pt).Domain × List Bool => (Sum.inl p.1, p.2))
                (BitCodec.decode tl0) = some (Sum.inl (Sum.inl ({ val := mpq } : HybDom (w - 1) (MPrimGA ℓ Pt).Domain)), rem) at hDec
              cases tl0 with
              | nil => cases hDec
              | cons b1 tl1 =>
                  cases b1 with
                  | true =>
                      change Option.map (fun p : (HybS0 w ℓ Pt).Domain × List Bool => (Sum.inl p.1, p.2))
                        (Option.map (fun p : (sessPrimSpec ℓ Pt).Domain × List Bool => (Sum.inr p.1, p.2))
                          (BitCodec.decode tl1)) = some (Sum.inl (Sum.inl ({ val := mpq } : HybDom (w - 1) (MPrimGA ℓ Pt).Domain)), rem) at hDec
                      rcases BitCodec.decode (α := (sessPrimSpec ℓ Pt).Domain) tl1 with _ | ⟨_, _⟩ <;> simp at hDec
                  | false =>
                      change Option.map (fun p : (HybS0 w ℓ Pt).Domain × List Bool => (Sum.inl p.1, p.2))
                        (Option.map (fun p : HybDom (w - 1) (MPrimGA ℓ Pt).Domain × List Bool => (Sum.inl p.1, p.2))
                          (BitCodec.decode tl1)) = some (Sum.inl (Sum.inl ({ val := mpq } : HybDom (w - 1) (MPrimGA ℓ Pt).Domain)), rem) at hDec
                      rcases hDT : BitCodec.decode (α := HybDom (w - 1) (MPrimGA ℓ Pt).Domain) tl1 with _ | ⟨x, r⟩
                      · simp [hDT] at hDec
                      · simp only [hDT, Option.map_some, Option.some.injEq, Prod.mk.injEq,
                          Sum.inl.injEq] at hDec
                        obtain ⟨rfl, rfl⟩ := hDec
                        obtain ⟨hLen, hAllF, hDrop⟩ := decode_hybDom_elim hDT
                        have hDropPos := decode_mprim_nonempty hDrop
                        have hULenW := unpackWords_length hw0 mem a n
                        have hULen : n = 2 + tl1.length := by
                          have := hULenW; rw [hU] at this; simp at this; omega
                        have hDropLen : (tl1.drop (w - 1)).length = tl1.length - (w - 1) := List.length_drop
                        have hwn : w < n := by omega
                        have hM0 : mem a = 0 := by
                          apply eq_zero_of_lt_pow_of_testBit_false (hMem a)
                          intro i hi
                          have hgi := unpackWords_getElem hw0 mem a n i (by omega)
                          rw [Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mod_eq_of_lt hi] at hgi
                          rw [← hgi]
                          rcases i with _ | _ | i'
                          · simp [hU]
                          · simp [hU]
                          · have : (unpackWords w mem a n)[i' + 2]'(by omega) = tl1[i']'(by omega) := by
                              simp [hU]
                            rw [this]; exact hAllF i' (by omega)
                        have hDropEq : (unpackWords w mem a n).drop w = false :: tl1.drop (w - 1) := by
                          have hLast : tl1[w - 2]'(by omega) = false := hAllF (w - 2) (by omega)
                          have hDrop1 : (false :: false :: tl1).drop w = tl1.drop (w - 2) := by
                            rcases w with _ | _ | w'
                            · omega
                            · omega
                            · simp [List.drop_succ_cons]
                          have hDrop2 : tl1.drop (w - 2) = (tl1[w - 2]'(by omega)) :: tl1.drop (w - 1) := by
                            have hEq := List.cons_getElem_drop_succ (l := tl1) (n := w - 2) (h := by omega)
                            simpa [show w - 2 + 1 = w - 1 by omega] using hEq.symm
                          rw [hU, hDrop1, hDrop2, hLast]
                        have hUnp1 : unpackWords w mem (a + 1) (n - w) = false :: tl1.drop (w - 1) := by
                          rw [← unpackWords_drop_w hw0 mem a n (by omega), hDropEq]
                        refine ⟨hM0, hwn, ?_, fun _ => ?_⟩
                        · rw [hUnp1]
                          change Option.map (fun p : (MPrimGA ℓ Pt).Domain × List Bool => (Sum.inl p.1, p.2))
                            (BitCodec.decode (tl1.drop (w - 1))) = some (Sum.inl mpq, r)
                          simp [hDrop]
                        · have hB0 := testBit_zero_of_head hw0 mem (a + 1) (n - w) false _ hUnp1
                          rw [Nat.testBit_zero, decide_eq_false_iff_not] at hB0
                          have := Nat.mod_lt (mem (a + 1)) (by decide : 0 < 2)
                          omega
    · simp at hPref
    · simp at hPref
  nonpref_word0_pos q mem a n rem hPref hMem hDec := by
    have hw0 : 0 < w := by omega
    rcases q with (hmpq | spq) | wq
    · simp at hPref
    · cases hU : unpackWords w mem a n with
      | nil => rw [hU] at hDec; cases hDec
      | cons b0 tl0 =>
          rw [hU] at hDec
          cases b0 with
          | true =>
              change Option.map (fun p : W_leaf.Domain × List Bool => (Sum.inr p.1, p.2))
                (BitCodec.decode tl0) = some (Sum.inl (Sum.inr spq), rem) at hDec
              rcases BitCodec.decode (α := W_leaf.Domain) tl0 with _ | ⟨_, _⟩ <;> simp at hDec
          | false =>
              cases tl0 with
              | nil => cases hDec
              | cons b1 tl1 =>
                  cases b1 with
                  | false =>
                      change Option.map (fun p : (HybS0 w ℓ Pt).Domain × List Bool => (Sum.inl p.1, p.2))
                        (Option.map (fun p : HybDom (w - 1) (MPrimGA ℓ Pt).Domain × List Bool => (Sum.inl p.1, p.2))
                          (BitCodec.decode tl1)) = some (Sum.inl (Sum.inr spq), rem) at hDec
                      rcases BitCodec.decode (α := HybDom (w - 1) (MPrimGA ℓ Pt).Domain) tl1 with _ | ⟨_, _⟩ <;> simp at hDec
                  | true =>
                      change Option.map (fun p : (HybS0 w ℓ Pt).Domain × List Bool => (Sum.inl p.1, p.2))
                        (Option.map (fun p : (sessPrimSpec ℓ Pt).Domain × List Bool => (Sum.inr p.1, p.2))
                          (BitCodec.decode tl1)) = some (Sum.inl (Sum.inr spq), rem) at hDec
                      rcases hDT : BitCodec.decode (α := (sessPrimSpec ℓ Pt).Domain) tl1 with _ | ⟨s', r⟩
                      · simp [hDT] at hDec
                      · simp only [hDT, Option.map_some, Option.some.injEq, Prod.mk.injEq,
                          Sum.inl.injEq, Sum.inr.injEq] at hDec
                        obtain ⟨rfl, rfl⟩ := hDec
                        have hB1 : (mem a).testBit 1 = true :=
                          testBit_one_of_cons_cons (by omega) mem a n false true tl1 hU
                        have hPos : 0 < mem a := by
                          by_contra h0; have : mem a = 0 := by omega
                          rw [this] at hB1; simp at hB1
                        refine ⟨hPos, ?_⟩
                        change Option.map (fun p : (MPrimGA ℓ Pt).Domain × List Bool => (Sum.inl p.1, p.2))
                          (Option.map (fun p : (sessPrimSpec ℓ Pt).Domain × List Bool => (Sum.inr p.1, p.2))
                            (BitCodec.decode tl1)) = some (Sum.inl (Sum.inr s'), r)
                        simp [hDT]
    · cases hU : unpackWords w mem a n with
      | nil => rw [hU] at hDec; cases hDec
      | cons b0 tl0 =>
          rw [hU] at hDec
          cases b0 with
          | false =>
              change Option.map (fun p : (HybS0 w ℓ Pt).Domain × List Bool => (Sum.inl p.1, p.2))
                (BitCodec.decode tl0) = some (Sum.inr wq, rem) at hDec
              rcases BitCodec.decode (α := (HybS0 w ℓ Pt).Domain) tl0 with _ | ⟨_, _⟩ <;> simp at hDec
          | true =>
              change Option.map (fun p : W_leaf.Domain × List Bool => (Sum.inr p.1, p.2))
                (BitCodec.decode tl0) = some (Sum.inr wq, rem) at hDec
              rcases hDT : BitCodec.decode (α := W_leaf.Domain) tl0 with _ | ⟨w', r⟩
              · simp [hDT] at hDec
              · simp only [hDT, Option.map_some, Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at hDec
                obtain ⟨rfl, rfl⟩ := hDec
                have hB0 : (mem a).testBit 0 = true := testBit_zero_of_head hw0 mem a n true tl0 hU
                have hPos : 0 < mem a := by
                  by_contra h0; have : mem a = 0 := by omega
                  rw [this] at hB0; simp at hB0
                refine ⟨hPos, ?_⟩
                change Option.map (fun p : W_leaf.Domain × List Bool => (Sum.inr p.1, p.2))
                  (BitCodec.decode tl0) = some (Sum.inr w', r)
                simp [hDT]
  encode_ans_pref q ans hPref := by
    rcases q with (hmpq | spq) | wq
    · rcases hmpq with ⟨mpq⟩
      change false :: (false :: (List.replicate (w - 1) false ++
        BitCodec.encode (⟨mpq, ans⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q'))) =
        List.replicate w false ++ (false :: BitCodec.encode (⟨mpq, ans⟩ :
          Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q'))
      have h1 : false :: (List.replicate (w - 1) false ++
          BitCodec.encode (⟨mpq, ans⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q')) =
          List.replicate w false ++
            BitCodec.encode (⟨mpq, ans⟩ : Σ q' : (MPrimGA ℓ Pt).Domain, (MPrimGA ℓ Pt).Range q') := by
        rw [← List.cons_append, ← List.replicate_succ, Nat.sub_add_cancel (by omega)]
      have hRep : ∀ k : ℕ, false :: List.replicate k false = List.replicate k false ++ [false] := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => simp only [List.replicate_succ, List.cons_append]; exact congrArg (false :: ·) ih
      rw [h1, ← List.cons_append, hRep w]
      simp [List.append_assoc]
    · simp at hPref
    · simp at hPref
  encode_ans_nonpref q ans hPref := by
    rcases q with (hmpq | spq) | wq
    · simp at hPref
    · rfl
    · rfl
  budget_pref q ans hPref hHead := by
    rcases q with (hmpq | spq) | wq
    · rcases hmpq with ⟨mpq⟩
      have h1 := (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W_leaf (mprimAnsBudget ℓ) bChal mpq ans).1 hHead
      exact (shortAnsAt_hybAdv_inl_inl_iff mpq ans).2 h1
    · simp at hPref
    · simp at hPref
  budget_cap q ans hCap := by
    rcases q with (hmpq | spq) | wq
    · rcases hmpq with ⟨mpq⟩
      have h1 := (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W_leaf (mprimAllCapBudget ℓ) bChal mpq ans).1 hCap
      refine (shortAnsAt_hybAdv_inl_inl_iff mpq ans).2 ?_
      unfold ShortAnsAt at h1 ⊢
      have := mprimAllCapBudget_le_mprimAnsBudget ℓ mpq; omega
    · have h1 := (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W_leaf (mprimAllCapBudget ℓ) bChal (.inr spq) ans).1 hCap
      have h2 := (shortAnsAt_sum_inr_iff _ _ _ _ spq ans).1 h1
      exact (shortAnsAt_sum_inl_iff (HybS0 w ℓ Pt) W_leaf (hybS0CapBudget w ℓ) bChal (.inr spq) ans).2
        ((shortAnsAt_sum_inr_iff _ _ _ _ spq ans).2 h2)
    · have h1 := (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) W_leaf (mprimAllCapBudget ℓ) bChal wq ans).1 hCap
      exact (shortAnsAt_sum_inr_iff (HybS0 w ℓ Pt) W_leaf (hybS0CapBudget w ℓ) bChal wq ans).2 h1
  budget_nonpref_iff q ans hPref := by
    rcases q with (hmpq | spq) | wq
    · simp at hPref
    · exact ((shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W_leaf (mprimAllCapBudget ℓ) bChal (.inr spq) ans).trans
        (shortAnsAt_sum_inr_iff _ _ _ _ spq ans)).trans
        ((shortAnsAt_sum_inl_iff (HybS0 w ℓ Pt) W_leaf (hybS0CapBudget w ℓ) bChal (.inr spq) ans).trans
          (shortAnsAt_sum_inr_iff _ _ _ _ spq ans)).symm
    · exact (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) W_leaf (mprimAllCapBudget ℓ) bChal wq ans).trans
        (shortAnsAt_sum_inr_iff (HybS0 w ℓ Pt) W_leaf (hybS0CapBudget w ℓ) bChal wq ans).symm
  nonpref_cls0_even q mem a n rem _ hPref _ hDec := by
    have hw0 : 0 < w := by omega
    rcases q with (hmpq | spq) | wq
    · simp at hPref
    · cases hU : unpackWords w mem a n with
      | nil => rw [hU] at hDec; cases hDec
      | cons b0 tl0 =>
          rw [hU] at hDec
          cases b0 with
          | true =>
              change Option.map (fun p : W_leaf.Domain × List Bool => (Sum.inr p.1, p.2))
                (BitCodec.decode tl0) = some (Sum.inl (Sum.inr spq), rem) at hDec
              rcases BitCodec.decode (α := W_leaf.Domain) tl0 with _ | ⟨_, _⟩ <;> simp at hDec
          | false =>
              have hB0 := testBit_zero_of_head hw0 mem a n false tl0 hU
              rw [Nat.testBit_zero, decide_eq_false_iff_not] at hB0
              have hMod := Nat.mod_lt (mem a) (by decide : 0 < 2)
              have hEv : mem a % 2 = 0 := by omega
              have hC0 : clsPredTwoSum 0 (Sum.inl (Sum.inr spq) : (MPrimGA ℓ Pt + W_leaf).Domain) = true := rfl
              simpa only [hC0] using iff_true_intro hEv
    · cases hU : unpackWords w mem a n with
      | nil => rw [hU] at hDec; cases hDec
      | cons b0 tl0 =>
          rw [hU] at hDec
          cases b0 with
          | false =>
              change Option.map (fun p : (HybS0 w ℓ Pt).Domain × List Bool => (Sum.inl p.1, p.2))
                (BitCodec.decode tl0) = some (Sum.inr wq, rem) at hDec
              rcases BitCodec.decode (α := (HybS0 w ℓ Pt).Domain) tl0 with _ | ⟨_, _⟩ <;> simp at hDec
          | true =>
              have hB0 := testBit_zero_of_head hw0 mem a n true tl0 hU
              rw [Nat.testBit_zero, decide_eq_true_eq] at hB0
              have hC0 : clsPredTwoSum 0 (Sum.inr wq : (MPrimGA ℓ Pt + W_leaf).Domain) = false := rfl
              simp [hC0, hB0]

theorem restrictImpl_hybToMPrimCoin {Pt : Type} [BitCodec Pt] (w ℓ : ℕ) (hw : 64 ≤ w) {α : Type}
    (X : OracleComp (unifSpec + HybS0 w ℓ Pt) α) :
    simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ))
        (simulateQ (hybToMPrimCoin w ℓ Pt) X) =
      simulateQ (hybTargetMap_coin (Pt := Pt) w ℓ hw).restrictImpl
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) X) := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      rcases q with u | (hmpq | spq)
      · exact bind_congr fun a => ih a
      · rcases hmpq with ⟨mpq⟩
        dsimp only [hybToMPrimCoin, restrictAnsAt]
        have hL := simulateQ_spec_query
          (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ)) (.inr mpq)
        have hR := congrArg (Subtype.val <$> ·)
          (simulateQ_spec_query
            (hybTargetMap_coin (Pt := Pt) w ℓ hw).restrictImpl (.inr (.inl ⟨mpq⟩)))
        have hMap := simulateQ_map (hybTargetMap_coin (Pt := Pt) w ℓ hw).restrictImpl
          (query (spec := unifSpec + specAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
            (.inr (.inl ⟨mpq⟩)))
          (Subtype.val : { a : (HybS0 w ℓ Pt).Range (.inl ⟨mpq⟩) //
            ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) (.inl ⟨mpq⟩) a } → _)
        have hMid :
            restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) (.inr mpq) =
            Subtype.val <$>
              (hybTargetMap_coin (Pt := Pt) w ℓ hw).restrictImpl (.inr (.inl ⟨mpq⟩)) :=
          (Functor.map_map _ _ _).symm
        exact (congrArg (· >>= _) (hL.trans (hMid.trans (hR.symm.trans hMap.symm)))).trans
          (bind_congr fun a => ih a)
      · dsimp only [hybToMPrimCoin, restrictAnsAt]
        have hL := simulateQ_spec_query
          (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ)) (.inr (.inr spq))
        have hR := congrArg (Subtype.val <$> ·)
          (simulateQ_spec_query
            (hybTargetMap_coin (Pt := Pt) w ℓ hw).restrictImpl (.inr (.inr spq)))
        have hMap := simulateQ_map (hybTargetMap_coin (Pt := Pt) w ℓ hw).restrictImpl
          (query (spec := unifSpec + specAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
            (.inr (.inr spq)))
          (Subtype.val : { a : (HybS0 w ℓ Pt).Range (.inr spq) //
            ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) (.inr spq) a } → _)
        have hMid :
            restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) (.inr (.inr spq)) =
            Subtype.val <$>
              (hybTargetMap_coin (Pt := Pt) w ℓ hw).restrictImpl (.inr (.inr spq)) :=
          (Functor.map_map _ _ _).symm
        exact (congrArg (· >>= _) (hL.trans (hMid.trans (hR.symm.trans hMap.symm)))).trans
          (bind_congr fun a => ih a)

theorem restrictImpl_hybToMPrimAdv {Pt : Type} [BitCodec Pt] {ιW : Type}
    (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (w ℓ : ℕ) (hw : 64 ≤ w) {α : Type}
    (X : OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) α) :
    simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + W_leaf)
          (ansBudgetSum (mprimAllCapBudget ℓ) bChal))
        (simulateQ (hybToMPrimAdv w ℓ Pt W_leaf) X) =
      simulateQ (hybTargetMap_adv (Pt := Pt) W_leaf bChal w ℓ hw).restrictImpl
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
          (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) X) := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      rcases q with u | ((hmpq | spq) | wq)
      · exact bind_congr fun a => ih a
      · rcases hmpq with ⟨mpq⟩
        dsimp only [hybToMPrimAdv, restrictAnsAt]
        have hL := simulateQ_spec_query
          (restrictAnsAt (spec := MPrimGA ℓ Pt + W_leaf)
            (ansBudgetSum (mprimAllCapBudget ℓ) bChal)) (.inr (.inl mpq))
        have hR := congrArg (Subtype.val <$> ·)
          (simulateQ_spec_query
            (hybTargetMap_adv (Pt := Pt) W_leaf bChal w ℓ hw).restrictImpl
            (.inr (.inl (.inl ⟨mpq⟩))))
        have hMap := simulateQ_map (hybTargetMap_adv (Pt := Pt) W_leaf bChal w ℓ hw).restrictImpl
          (query (spec := unifSpec + specAnsAt (HybS0 w ℓ Pt + W_leaf)
              (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
            (.inr (.inl (.inl ⟨mpq⟩))))
          (Subtype.val : { a : (HybS0 w ℓ Pt + W_leaf).Range (.inl (.inl ⟨mpq⟩)) //
            ShortAnsAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
              (.inl (.inl ⟨mpq⟩)) a } → _)
        have hMid :
            restrictAnsAt (spec := MPrimGA ℓ Pt + W_leaf)
              (ansBudgetSum (mprimAllCapBudget ℓ) bChal) (.inr (.inl mpq)) =
            Subtype.val <$>
              (hybTargetMap_adv (Pt := Pt) W_leaf bChal w ℓ hw).restrictImpl
                (.inr (.inl (.inl ⟨mpq⟩))) :=
          (Functor.map_map _ _ _).symm
        exact (congrArg (· >>= _) (hL.trans (hMid.trans (hR.symm.trans hMap.symm)))).trans
          (bind_congr fun a => ih a)
      · dsimp only [hybToMPrimAdv, restrictAnsAt]
        have hL := simulateQ_spec_query
          (restrictAnsAt (spec := MPrimGA ℓ Pt + W_leaf)
            (ansBudgetSum (mprimAllCapBudget ℓ) bChal)) (.inr (.inl (.inr spq)))
        have hR := congrArg (Subtype.val <$> ·)
          (simulateQ_spec_query
            (hybTargetMap_adv (Pt := Pt) W_leaf bChal w ℓ hw).restrictImpl
            (.inr (.inl (.inr spq))))
        have hMap := simulateQ_map (hybTargetMap_adv (Pt := Pt) W_leaf bChal w ℓ hw).restrictImpl
          (query (spec := unifSpec + specAnsAt (HybS0 w ℓ Pt + W_leaf)
              (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
            (.inr (.inl (.inr spq))))
          (Subtype.val : { a : (HybS0 w ℓ Pt + W_leaf).Range (.inl (.inr spq)) //
            ShortAnsAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
              (.inl (.inr spq)) a } → _)
        have hMid :
            restrictAnsAt (spec := MPrimGA ℓ Pt + W_leaf)
              (ansBudgetSum (mprimAllCapBudget ℓ) bChal) (.inr (.inl (.inr spq))) =
            Subtype.val <$>
              (hybTargetMap_adv (Pt := Pt) W_leaf bChal w ℓ hw).restrictImpl
                (.inr (.inl (.inr spq))) :=
          (Functor.map_map _ _ _).symm
        exact (congrArg (· >>= _) (hL.trans (hMid.trans (hR.symm.trans hMap.symm)))).trans
          (bind_congr fun a => ih a)
      · dsimp only [hybToMPrimAdv, restrictAnsAt]
        have hL := simulateQ_spec_query
          (restrictAnsAt (spec := MPrimGA ℓ Pt + W_leaf)
            (ansBudgetSum (mprimAllCapBudget ℓ) bChal)) (.inr (.inr wq))
        have hR := congrArg (Subtype.val <$> ·)
          (simulateQ_spec_query
            (hybTargetMap_adv (Pt := Pt) W_leaf bChal w ℓ hw).restrictImpl
            (.inr (.inr wq)))
        have hMap := simulateQ_map (hybTargetMap_adv (Pt := Pt) W_leaf bChal w ℓ hw).restrictImpl
          (query (spec := unifSpec + specAnsAt (HybS0 w ℓ Pt + W_leaf)
              (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
            (.inr (.inr wq)))
          (Subtype.val : { a : (HybS0 w ℓ Pt + W_leaf).Range (.inr wq) //
            ShortAnsAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
              (.inr wq) a } → _)
        have hMid :
            restrictAnsAt (spec := MPrimGA ℓ Pt + W_leaf)
              (ansBudgetSum (mprimAllCapBudget ℓ) bChal) (.inr (.inr wq)) =
            Subtype.val <$>
              (hybTargetMap_adv (Pt := Pt) W_leaf bChal w ℓ hw).restrictImpl
                (.inr (.inr wq)) :=
          (Functor.map_map _ _ _).symm
        exact (congrArg (· >>= _) (hL.trans (hMid.trans (hR.symm.trans hMap.symm)))).trans
          (bind_congr fun a => ih a)

end HybToMPrim


/-! ## §3. `HybCompGuardBudget`, Chain-Only `HybChainWords`, & `hybGuardProg_upgrade` -/

section HybGuardBudgetAndWords

/-- Hybrid guard step-overhead budget on `t : OracleComp (unifSpec + specAnsAt spec₀ bCap₀) α`:
* Prefix query (`M.isPref q = true`): charges `18` steps (no `qLenMax` bound).
* Non-prefix Class-0 query (`M.isPref q = false ∧ clsPred₁ 0 (M.mapQ q) = true`):
  requires `(BitCodec.encode (M.mapQ q)).length ≤ qLenMax` and charges
  `5 + guardStepCost isScanned w (M.mapQ q)`.
* Non-prefix non-Class-0 query (`M.isPref q = false ∧ clsPred₁ 0 (M.mapQ q) = false`):
  charges `4` steps (`hybPreCheckCode` fast-path overhead). -/
@[expose] def HybCompGuardBudget {ι₀ ι₁ : Type}
    {spec₀ : OracleSpec.{0, 0} ι₀} {spec₁ : OracleSpec.{0, 0} ι₁}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {bCap₁ bHead₁ : spec₁.Domain → ℕ}
    {w : ℕ} {mode : CapMode} {clsPred₁ : Fin 4 → spec₁.Domain → Bool}
    (M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w mode clsPred₁)
    (isScanned : spec₁.Domain → Bool) (qLenMax : ℕ) {α : Type}
    (t : OracleComp (unifSpec + specAnsAt spec₀ bCap₀) α) : ℕ → Prop :=
  OracleComp.construct
    (C := fun _ => ℕ → Prop)
    (fun _ _ => True)
    (fun q _ r B =>
      match q with
      | .inl _ => ∀ u, r u B
      | .inr q₀ =>
          if M.isPref q₀ = true then
            18 ≤ B ∧ ∀ a, r a (B - 18)
          else if clsPred₁ 0 (M.mapQ q₀) = true then
            (BitCodec.encode (M.mapQ q₀)).length ≤ qLenMax ∧
            5 + guardStepCost isScanned w (M.mapQ q₀) ≤ B ∧
            ∀ a, r a (B - (5 + guardStepCost isScanned w (M.mapQ q₀)))
          else
            4 ≤ B ∧ ∀ a, r a (B - 4))
    t

theorem hybCompGuardBudget_mono {ι₀ ι₁ : Type}
    {spec₀ : OracleSpec.{0, 0} ι₀} {spec₁ : OracleSpec.{0, 0} ι₁}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {bCap₁ bHead₁ : spec₁.Domain → ℕ}
    {w : ℕ} {mode : CapMode} {clsPred₁ : Fin 4 → spec₁.Domain → Bool}
    {M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w mode clsPred₁}
    {isScanned : spec₁.Domain → Bool} {qLenMax B₁ B₂ : ℕ} {α : Type}
    {t : OracleComp (unifSpec + specAnsAt spec₀ bCap₀) α}
    (hB : B₁ ≤ B₂) (h : HybCompGuardBudget M isScanned qLenMax t B₁) :
    HybCompGuardBudget M isScanned qLenMax t B₂ := by
  induction t using OracleComp.inductionOn generalizing B₁ B₂ with
  | pure _ => trivial
  | query_bind q mx ih =>
      simp only [HybCompGuardBudget, OracleComp.construct_query_bind] at h ⊢
      rcases q with u | q₀
      · exact fun v => ih v hB (h v)
      · dsimp only at h ⊢
        split_ifs at h ⊢
        · exact ⟨by omega, fun a => ih a (by omega) (h.2 a)⟩
        · exact ⟨h.1, by omega, fun a => ih a (by omega) (h.2.2 a)⟩
        · exact ⟨by omega, fun a => ih a (by omega) (h.2 a)⟩

theorem hybCompGuardBudget_map_iff {ι₀ ι₁ : Type}
    {spec₀ : OracleSpec.{0, 0} ι₀} {spec₁ : OracleSpec.{0, 0} ι₁}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {bCap₁ bHead₁ : spec₁.Domain → ℕ}
    {w : ℕ} {mode : CapMode} {clsPred₁ : Fin 4 → spec₁.Domain → Bool}
    (M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w mode clsPred₁)
    (isScanned : spec₁.Domain → Bool) (qLenMax : ℕ) {α β : Type} (f : α → β)
    (t : OracleComp (unifSpec + specAnsAt spec₀ bCap₀) α) (B : ℕ) :
    HybCompGuardBudget M isScanned qLenMax (f <$> t) B ↔
      HybCompGuardBudget M isScanned qLenMax t B := by
  induction t using OracleComp.inductionOn generalizing B with
  | pure _ => simp [HybCompGuardBudget]
  | query_bind q mx ih =>
      rw [map_bind]
      simp only [HybCompGuardBudget, OracleComp.construct_query_bind]
      rcases q with u | q₀
      · exact forall_congr' fun v => ih v B
      · dsimp only
        split_ifs
        · exact and_congr_right fun _ => forall_congr' fun a => ih a (B - 18)
        · exact and_congr_right fun _ => and_congr_right fun _ =>
            forall_congr' fun a => ih a (B - (5 + guardStepCost isScanned w (M.mapQ q₀)))
        · exact and_congr_right fun _ => forall_congr' fun a => ih a (B - 4)

/-- Selector picking ONLY chain-stage `sessPrimSpec ℓ Pt` queries inside `HybS0 w ℓ Pt + W`,
ignoring prefix-stage `HybBase (w - 1) ℓ Pt` queries and game/challenge `W` queries. -/
@[expose] def hybChainOfSum (w ℓ : ℕ) (Pt : Type) {ιW : Type} (W : OracleSpec.{0, 0} ιW) :
    (HybS0 w ℓ Pt + W).Domain → Option (sessPrimSpec ℓ Pt).Domain
  | .inl (.inr spq) => some spq
  | _ => none

/-- Selector picking ONLY chain-stage `sessPrimSpec ℓ Pt` queries inside `HybS0 w ℓ Pt`,
ignoring prefix-stage `HybBase (w - 1) ℓ Pt` queries. -/
@[expose] def hybChainOfId (w ℓ : ℕ) (Pt : Type) :
    (HybS0 w ℓ Pt).Domain → Option (sessPrimSpec ℓ Pt).Domain
  | .inr spq => some spq
  | _ => none

private theorem ambPrimWords_bind_pure_shim {ι₁ ι₀ ιOut : Type}
    {S₁ : OracleSpec.{0, 0} ι₁} {S₀ : OracleSpec.{0, 0} ι₀} {S_out : OracleSpec.{0, 0} ιOut}
    [BitCodec S₀.Domain] [BitCodec S_out.Domain] [BitCodec (Σ q : S_out.Domain, S_out.Range q)]
    {s0Of : S_out.Domain → Option S₀.Domain} {ansOut : S_out.Domain → ℕ}
    {w qWordsMax qP wEx : ℕ} {α γ : Type}
    (so : QueryImpl S₁ (OracleComp (unifSpec + specAnsAt S_out ansOut)))
    {oa : OracleComp S₁ α}
    (h : AmbPrimWords s0Of ansOut w qWordsMax (simulateQ so oa) qP wEx)
    (g : α → γ) :
    AmbPrimWords s0Of ansOut w qWordsMax
      (simulateQ so (oa >>= fun r => pure (g r))) qP wEx := by
  rw [simulateQ_bind]
  have hB := ambPrimWords_bind_add (qP₂ := 0) (wEx₂ := 0)
    (k := fun r => simulateQ so (pure (g r))) h
    (fun _ _ => by simp only [simulateQ_pure]; trivial)
  exact ambPrimWords_mono (by omega) (by omega) hB

private theorem hybLiftPrimInrAdv_words {Pt : Type} [BitCodec Pt] (w ℓ qWordsMax : ℕ)
    {ιW : Type} {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} {bW qP wEx qG : ℕ}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α)
    (hbW : bW ≤ 512) (hqMax : 258 + wEx / 2 ≤ qWordsMax)
    (hSplit : SplitQWithin w (sessPrimAllCapBudget ℓ) ansW bW
      (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + W)
        (ansBudgetSum (sessPrimAllCapBudget ℓ) ansW)) X) qP wEx qG) :
    AmbPrimWords (hybChainOfSum w ℓ Pt W) (ansBudgetSum (hybS0CapBudget w ℓ) ansW) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W) (ansBudgetSum (hybS0CapBudget w ℓ) ansW))
        (simulateQ (Computational.Proofs.WordRAM.Link.TransducerCompose.liftPrimInrAdv
          (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt) W) X)) qP wEx := by
  let S_in := unifSpec + specAnsAt (sessPrimSpec ℓ Pt + W) (ansBudgetSum (sessPrimAllCapBudget ℓ) ansW)
  let S_out := unifSpec + specAnsAt (HybS0 w ℓ Pt + W) (ansBudgetSum (hybS0CapBudget w ℓ) ansW)
  induction X using OracleComp.inductionOn generalizing qP wEx qG with
  | pure _ => simp [AmbPrimWords]
  | query_bind q mx ih =>
      rcases q with u | (pq | gq)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hSplit
        change SplitQWithin w (sessPrimAllCapBudget ℓ) ansW bW
          ((OracleSpec.query (spec := S_in) (.inl u) : OracleComp S_in _) >>= _) qP wEx qG at hSplit
        simp only [SplitQWithin, OracleComp.construct_query_bind] at hSplit
        simp only [simulateQ_bind, simulateQ_spec_query,
          Computational.Proofs.WordRAM.Link.TransducerCompose.liftPrimInrAdv, restrictAnsAt]
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) qP wEx
        simp only [AmbPrimWords, OracleComp.construct_query_bind]
        exact fun v => ih v hqMax (hSplit v)
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hSplit
        change SplitQWithin w (sessPrimAllCapBudget ℓ) ansW bW
          ((OracleSpec.query (spec := S_in) (.inr (.inl pq)) : OracleComp S_in _) >>= _) qP wEx qG at hSplit
        simp only [SplitQWithin, OracleComp.construct_query_bind] at hSplit
        obtain ⟨hq0, hcw, hCont⟩ := hSplit
        simp only [simulateQ_bind, simulateQ_spec_query,
          Computational.Proofs.WordRAM.Link.TransducerCompose.liftPrimInrAdv, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_out) (.inr (.inl (.inr pq))) : OracleComp S_out _) >>= _) qP wEx
        simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum]
        let qw := wordsFor w ((BitCodec.encode pq).length + 1)
        have h2qw : 2 * qw ≤ primCallWords w (sessPrimAllCapBudget ℓ) pq := by
          unfold primCallWords
          have hle := wordsFor_mono w (show (BitCodec.encode pq).length + 1 ≤
            (BitCodec.encode pq).length + sessPrimAllCapBudget ℓ pq + 1 by omega)
          dsimp only [qw]; omega
        refine ⟨hq0, by omega, by omega, fun a => ?_⟩
        have hShA : ShortAnsAt (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ) pq a.1 :=
          (shortAnsAt_sum_inr_iff (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt)
            (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) pq a.1).1
            ((shortAnsAt_sum_inl_iff (HybS0 w ℓ Pt) W (hybS0CapBudget w ℓ) ansW (.inr pq) a.1).1 a.2)
        let a_in : (specAnsAt (sessPrimSpec ℓ Pt + W)
            (ansBudgetSum (sessPrimAllCapBudget ℓ) ansW)).Range (.inl pq) :=
          ⟨a.1, (shortAnsAt_sum_inl_iff (sessPrimSpec ℓ Pt) W (sessPrimAllCapBudget ℓ) ansW pq a.1).2 hShA⟩
        exact ambPrimWords_mono le_rfl (by omega) (ih a.1 (by omega) (hCont a_in))
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hSplit
        change SplitQWithin w (sessPrimAllCapBudget ℓ) ansW bW
          ((OracleSpec.query (spec := S_in) (.inr (.inr gq)) : OracleComp S_in _) >>= _) qP wEx qG at hSplit
        simp only [SplitQWithin, OracleComp.construct_query_bind] at hSplit
        simp only [simulateQ_bind, simulateQ_spec_query,
          Computational.Proofs.WordRAM.Link.TransducerCompose.liftPrimInrAdv, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_out) (.inr (.inr gq)) : OracleComp S_out _) >>= _) qP wEx
        simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum]
        intro a
        have hShA : ShortAnsAt W ansW gq a.1 := (shortAnsAt_sum_inr_iff _ _ _ _ gq a.1).1 a.2
        let a_in : (specAnsAt (sessPrimSpec ℓ Pt + W)
            (ansBudgetSum (sessPrimAllCapBudget ℓ) ansW)).Range (.inr gq) :=
          ⟨a.1, (shortAnsAt_sum_inr_iff _ _ _ _ gq a.1).2 hShA⟩
        exact ih a.1 hqMax (hSplit.2 a_in)

/-- `hybAmbEnv_adv.liftComp` transports `SplitQWithin` directly into chain-only `AmbPrimWords`
(`hybChainOfSum`), ignoring prefix `HybBase` queries! -/
theorem hybAmbLiftWords_adv {Pt : Type} [BitCodec Pt] (w ℓ : ℕ)
    {ιW₀ : Type} (W_leaf : OracleSpec.{0, 0} ιW₀)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (qWordsMax : ℕ)
    {ιW : Type} {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} {bW qP wEx qG : ℕ}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α)
    (hbW : bW ≤ 512) (hqMax : 258 + wEx / 2 ≤ qWordsMax)
    (hSplit : SplitQWithin w (sessPrimAllCapBudget ℓ) ansW bW
      (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + W)
        (ansBudgetSum (sessPrimAllCapBudget ℓ) ansW)) X) qP wEx qG) :
    AmbPrimWords (hybChainOfSum w ℓ Pt W) (ansBudgetSum (hybS0CapBudget w ℓ) ansW) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W) (ansBudgetSum (hybS0CapBudget w ℓ) ansW))
        ((hybAmbEnv_adv w ℓ Pt W_leaf bChal).liftComp W X)) qP wEx :=
  hybLiftPrimInrAdv_words w ℓ qWordsMax X hbW hqMax hSplit

/-- `(hybCoinTopEnv w ℓ Pt).AE.liftComp` transports `SplitQWithin` directly into chain-only
`AmbPrimWords` (`hybChainOfSum`). -/
theorem hybAmbLiftWords_coin {Pt : Type} [BitCodec Pt] (w ℓ : ℕ) (qWordsMax : ℕ)
    {ιW : Type} {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} {bW qP wEx qG : ℕ}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α)
    (hbW : bW ≤ 512) (hqMax : 258 + wEx / 2 ≤ qWordsMax)
    (hSplit : SplitQWithin w (sessPrimAllCapBudget ℓ) ansW bW
      (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + W)
        (ansBudgetSum (sessPrimAllCapBudget ℓ) ansW)) X) qP wEx qG) :
    AmbPrimWords (hybChainOfSum w ℓ Pt W) (ansBudgetSum (hybS0CapBudget w ℓ) ansW) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W) (ansBudgetSum (hybS0CapBudget w ℓ) ansW))
        ((hybCoinTopEnv w ℓ Pt).AE.liftComp W X)) qP wEx :=
  hybLiftPrimInrAdv_words w ℓ qWordsMax X hbW hqMax hSplit

/-- `(hybCoinTopEnv w ℓ Pt).liftCoin` transports `CoinQWithin` directly into chain-only
`AmbPrimWords` (`hybChainOfId`). -/
theorem hybCoinTopLiftWords {Pt : Type} [BitCodec Pt] (w ℓ : ℕ) (qWordsMax : ℕ)
    {α : Type} {bW qP wEx : ℕ}
    (X : OracleComp (unifSpec + sessPrimSpec ℓ Pt) α)
    (hbW : bW ≤ 512) (hqMax : 258 + wEx / 2 ≤ qWordsMax)
    (hCoin : CoinQWithin w (sessPrimAllCapBudget ℓ) bW
      (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)) X) qP wEx) :
    AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        ((hybCoinTopEnv w ℓ Pt).liftCoin X)) qP wEx := by
  let CE := hybCoinTopEnv w ℓ Pt
  have hEq := CE.restrict_liftCoin_eq X
  rw [hEq]
  generalize simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)) X = Y
    at hCoin ⊢
  induction Y using OracleComp.inductionOn generalizing qP wEx with
  | pure _ => simp [AmbPrimWords]
  | query_bind q mx ih =>
      simp only [CoinQWithin, OracleComp.construct_query_bind] at hCoin
      rcases q with u | pq
      · simp only [simulateQ_bind, simulateQ_spec_query, CE, hybCoinTopEnv,
          Computational.Proofs.WordRAM.Link.BankedChainLinkers.coinTopEnv_l3]
        simp only [AmbPrimWords, OracleComp.construct_query_bind]
        exact fun v => ih v hqMax (hCoin v)
      · obtain ⟨hq0, hcw, hCont⟩ := hCoin
        simp only [simulateQ_bind, simulateQ_spec_query, CE, hybCoinTopEnv,
          Computational.Proofs.WordRAM.Link.BankedChainLinkers.coinTopEnv_l3]
        dsimp only [Computational.Proofs.WordRAM.Link.BankedChainStep.ambEnv_l3Coin,
          Computational.Proofs.WordRAM.Link.BankedChainExec.primEnv_l3Coin]
        simp only [map_eq_bind_pure_comp, AmbPrimWords, hybChainOfId]
        let qw := wordsFor w ((BitCodec.encode pq).length + 1)
        have h2qw : 2 * qw ≤ primCallWords w (sessPrimAllCapBudget ℓ) pq := by
          unfold primCallWords
          have hle := wordsFor_mono w (show (BitCodec.encode pq).length + 1 ≤
            (BitCodec.encode pq).length + sessPrimAllCapBudget ℓ pq + 1 by omega)
          dsimp only [qw]; omega
        refine ⟨hq0, by omega, by omega, fun a => ?_⟩
        exact ambPrimWords_mono le_rfl (by omega) (ih _ (by omega) (hCont _))

/-- Zero chain-only `AmbPrimWords` on any lifted Stage-2 computation (makes only prefix `.inl ⟨mpq⟩`
and `SessGA ℓ` queries, ZERO chain `.inr spq` queries!). -/
theorem hybChainWords_zero_of_noChain {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {qWordsMax : ℕ} {α : Type}
    {t : OracleComp (unifSpec + specAnsAt (HybS0 w ℓ Pt + G) (ansBudgetSum (hybS0CapBudget w ℓ) ansG)) α}
    (hZero : IsQueryBoundP t (fun q => liftPred (fun d : (HybS0 w ℓ Pt + G).Domain =>
      match d with | .inl (.inr _) => true | _ => false) q = true) 0) :
    AmbPrimWords (hybChainOfSum w ℓ Pt G) (ansBudgetSum (hybS0CapBudget w ℓ) ansG)
      w qWordsMax t 0 0 := by
  induction t using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hZero
      simp only [AmbPrimWords, OracleComp.construct_query_bind]
      rcases q with u | ((hmpq | spq) | gq)
      · intro v
        have hv := hZero.2 v
        simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hv
        exact ih v hv
      · dsimp only [hybChainOfSum]
        intro a
        have ha := hZero.2 a
        simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at ha
        exact ih a ha
      · exfalso
        rcases hZero.1 with hNot | hPos
        · exact hNot rfl
        · omega
      · dsimp only [hybChainOfSum]
        intro a
        have ha := hZero.2 a
        simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at ha
        exact ih a ha

/-- Zero chain-only `AmbPrimWords` on any `HybS0` prologue computation (makes only prefix `.inl ⟨mpq⟩`
queries, ZERO chain `.inr spq` queries!). -/
theorem hybChainWords_zero_coin_of_noChain {Pt : Type} [BitCodec Pt] {w ℓ qWordsMax : ℕ} {α : Type}
    {t : OracleComp (unifSpec + specAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) α}
    (hZero : IsQueryBoundP t (fun q => liftPred (fun d : (HybS0 w ℓ Pt).Domain =>
      match d with | .inr _ => true | _ => false) q = true) 0) :
    AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w qWordsMax t 0 0 := by
  induction t using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hZero
      simp only [AmbPrimWords, OracleComp.construct_query_bind]
      rcases q with u | (hmpq | spq)
      · intro v
        have hv := hZero.2 v
        simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hv
        exact ih v hv
      · dsimp only [hybChainOfId]
        intro a
        have ha := hZero.2 a
        simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at ha
        exact ih a ha
      · exfalso
        rcases hZero.1 with hNot | hPos
        · exact hNot rfl
        · omega

private theorem hybStepExtra_le {qFuel fuel wEx qWordsMax total : ℕ}
    (hFLe : fuel + 1 ≤ qFuel) (hTot : qFuel * wEx ≤ total)
    (hqMax : 258 + total / 2 ≤ qWordsMax) : 258 + wEx / 2 ≤ qWordsMax := by
  have h1 : wEx ≤ (fuel + 1) * wEx := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : (fuel + 1) * wEx ≤ qFuel * wEx := Nat.mul_le_mul_right _ hFLe
  omega

/-- Generic `OracleComp.inductionOn` loop propagator for `AmbPrimWords` into `HybS0 w ℓ Pt + G_out`. -/
private theorem hybLoop_chainWords_sum {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιG ιW : Type} {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {qWordsMax : ℕ} {St : Type}
    (F : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool → St →
      OracleComp (unifSpec + (HybS0 w ℓ Pt + G_out)) Bool)
    (qAdd wAdd : St → ℕ) (PSt : St → Prop)
    (hPure : ∀ st b, PSt st →
      AmbPrimWords (hybChainOfSum w ℓ Pt G_out) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out) w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out)) (F (pure b) st))
        (qAdd st) (wAdd st))
    (hUnif : ∀ st u mx,
      F ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in)) (.inl u) :
          OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) _) >>= mx) st =
        (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_out)) (.inl u) :
          OracleComp (unifSpec + (HybS0 w ℓ Pt + G_out)) _) >>= fun r => F (mx r) st)
    (hS0 : ∀ st (s0 : (HybS0 w ℓ Pt).Domain) mx,
      F ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in)) (.inr (.inl s0)) :
          OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) _) >>= mx) st =
        (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_out)) (.inr (.inl s0)) :
          OracleComp (unifSpec + (HybS0 w ℓ Pt + G_out)) _) >>= fun a => F (mx a) st)
    (hGame : ∀ (gq : G_in.Domain) (mx : G_in.Range gq → OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool)
      (q_rem w_rem : ℕ) (st : St),
      PSt st → qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      (∀ a, ShortAnsAt G_in ansG_in gq a →
        AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn (mx a)) →
      (∀ a, ShortAnsAt G_in ansG_in gq a →
        AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in) w qWordsMax
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
            (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (mx a)) q_rem w_rem) →
      (∀ a, ShortAnsAt G_in ansG_in gq a → ∀ st', PSt st' →
        AmbPrimWords (hybChainOfSum w ℓ Pt G_out) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out) w qWordsMax
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
            (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out)) (F (mx a) st'))
          (q_rem + qAdd st') (w_rem + wAdd st')) →
      AmbPrimWords (hybChainOfSum w ℓ Pt G_out) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out) w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out))
          (F ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in)) (.inr (.inr gq)) :
            OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) _) >>= mx) st))
        (q_rem + qAdd st) (w_rem + wAdd st))
    (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem w_rem : ℕ) (st : St)
    (hP : PSt st)
    (hSh : AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn oa)
    (hAW : AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) oa) q_rem w_rem) :
    AmbPrimWords (hybChainOfSum w ℓ Pt G_out) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out)) (F oa st))
      (q_rem + qAdd st) (w_rem + wAdd st) := by
  let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  let S_in := unifSpec + specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)
  let S_out := unifSpec + specAnsAt (HybS0 w ℓ Pt + G_out) (ansBudgetSum bS₀ ansG_out)
  induction oa using OracleComp.inductionOn generalizing q_rem w_rem st with
  | pure b =>
      exact ambPrimWords_mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) (hPure st b hP)
  | query_bind q mx ih =>
      rcases q with u | ((hmpq | spq) | gq)
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hAW
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_in) (.inl u) : OracleComp S_in _) >>= _) q_rem w_rem at hAW
        simp only [AmbPrimWords, OracleComp.construct_query_bind] at hAW
        rw [hUnif]; simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) _ _
        simp only [AmbPrimWords, OracleComp.construct_query_bind]
        exact fun r => ih r q_rem w_rem st hP (hSh r) (hAW r)
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hAW
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_in) (.inr (.inl (.inl hmpq))) : OracleComp S_in _) >>= _)
          q_rem w_rem at hAW
        simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum] at hAW
        rw [hS0]; simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_out) (.inr (.inl (.inl hmpq))) : OracleComp S_out _) >>= _) _ _
        simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum]
        intro a
        have hShA : ShortAnsAt (HybS0 w ℓ Pt) bS₀ (.inl hmpq) a.1 :=
          (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_out (.inl hmpq) a.1).1 a.2
        exact ih a.1 q_rem w_rem st hP (hSh a.1 hShA)
          (hAW ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inl hmpq) a.1).2 hShA⟩)
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hAW
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_in) (.inr (.inl (.inr spq))) : OracleComp S_in _) >>= _)
          q_rem w_rem at hAW
        simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum] at hAW
        obtain ⟨hq0, hqw, h2qw, rAW⟩ := hAW
        rw [hS0]; simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_out) (.inr (.inl (.inr spq))) : OracleComp S_out _) >>= _) _ _
        simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum]
        refine ⟨by omega, hqw, by omega, fun a => ?_⟩
        have hShA : ShortAnsAt (HybS0 w ℓ Pt) bS₀ (.inr spq) a.1 :=
          (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_out (.inr spq) a.1).1 a.2
        exact ambPrimWords_mono (by omega) (by omega)
          (ih a.1 (q_rem - 1) _ st hP (hSh a.1 hShA)
            (rAW ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inr spq) a.1).2 hShA⟩))
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hAW
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_in) (.inr (.inr gq)) : OracleComp S_in _) >>= _)
          q_rem w_rem at hAW
        simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum] at hAW
        have hAW' : ∀ a, ShortAnsAt G_in ansG_in gq a →
            AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum bS₀ ansG_in) w qWordsMax
              (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)) (mx a))
              q_rem w_rem :=
          fun a ha => hAW ⟨a, (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq a).2 ha⟩
        exact hGame gq mx q_rem w_rem st hP hqP hgqFit hShNext hAW'
          (fun a ha st' hP' => ih a q_rem w_rem st' hP' (hShNext a ha) (hAW' a ha))

/-- Generic `OracleComp.inductionOn` loop propagator for `AmbPrimWords` into `HybS0 w ℓ Pt`. -/
private theorem hybLoop_chainWords_id {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιG : Type} {G_in : OracleSpec.{0, 0} ιG}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {qWordsMax : ℕ} {St : Type}
    (F : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool → St →
      OracleComp (unifSpec + HybS0 w ℓ Pt) Bool)
    (qAdd wAdd : St → ℕ) (PSt : St → Prop)
    (hPure : ∀ st b, PSt st →
      AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (F (pure b) st))
        (qAdd st) (wAdd st))
    (hUnif : ∀ st u mx,
      F ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in)) (.inl u) :
          OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) _) >>= mx) st =
        (OracleSpec.query (spec := unifSpec + HybS0 w ℓ Pt) (.inl u) :
          OracleComp (unifSpec + HybS0 w ℓ Pt) _) >>= fun r => F (mx r) st)
    (hS0 : ∀ st (s0 : (HybS0 w ℓ Pt).Domain) mx,
      F ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in)) (.inr (.inl s0)) :
          OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) _) >>= mx) st =
        (OracleSpec.query (spec := unifSpec + HybS0 w ℓ Pt) (.inr s0) :
          OracleComp (unifSpec + HybS0 w ℓ Pt) _) >>= fun a => F (mx a) st)
    (hGame : ∀ (gq : G_in.Domain) (mx : G_in.Range gq → OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool)
      (q_rem w_rem : ℕ) (st : St),
      PSt st → qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      (∀ a, ShortAnsAt G_in ansG_in gq a →
        AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn (mx a)) →
      (∀ a, ShortAnsAt G_in ansG_in gq a →
        AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in) w qWordsMax
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
            (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (mx a)) q_rem w_rem) →
      (∀ a, ShortAnsAt G_in ansG_in gq a → ∀ st', PSt st' →
        AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w qWordsMax
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (F (mx a) st'))
          (q_rem + qAdd st') (w_rem + wAdd st')) →
      AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (F ((OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in)) (.inr (.inr gq)) :
            OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) _) >>= mx) st))
        (q_rem + qAdd st) (w_rem + wAdd st))
    (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem w_rem : ℕ) (st : St)
    (hP : PSt st)
    (hSh : AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn oa)
    (hAW : AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) oa) q_rem w_rem) :
    AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) (F oa st))
      (q_rem + qAdd st) (w_rem + wAdd st) := by
  let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  let S_in := unifSpec + specAnsAt (HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)
  let S_out := unifSpec + specAnsAt (HybS0 w ℓ Pt) bS₀
  induction oa using OracleComp.inductionOn generalizing q_rem w_rem st with
  | pure b =>
      exact ambPrimWords_mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) (hPure st b hP)
  | query_bind q mx ih =>
      rcases q with u | ((hmpq | spq) | gq)
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hAW
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_in) (.inl u) : OracleComp S_in _) >>= _) q_rem w_rem at hAW
        simp only [AmbPrimWords, OracleComp.construct_query_bind] at hAW
        rw [hUnif]; simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) _ _
        simp only [AmbPrimWords, OracleComp.construct_query_bind]
        exact fun r => ih r q_rem w_rem st hP (hSh r) (hAW r)
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hAW
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_in) (.inr (.inl (.inl hmpq))) : OracleComp S_in _) >>= _)
          q_rem w_rem at hAW
        simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum] at hAW
        rw [hS0]; simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_out) (.inr (.inl hmpq)) : OracleComp S_out _) >>= _) _ _
        simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfId]
        intro a
        exact ih a.1 q_rem w_rem st hP (hSh a.1 a.2)
          (hAW ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inl hmpq) a.1).2 a.2⟩)
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hAW
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_in) (.inr (.inl (.inr spq))) : OracleComp S_in _) >>= _)
          q_rem w_rem at hAW
        simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum] at hAW
        obtain ⟨hq0, hqw, h2qw, rAW⟩ := hAW
        rw [hS0]; simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_out) (.inr (.inr spq)) : OracleComp S_out _) >>= _) _ _
        simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfId]
        refine ⟨by omega, hqw, by omega, fun a => ?_⟩
        exact ambPrimWords_mono (by omega) (by omega)
          (ih a.1 (q_rem - 1) _ st hP (hSh a.1 a.2)
            (rAW ⟨a.1, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inr spq) a.1).2 a.2⟩))
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hAW
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_in) (.inr (.inr gq)) : OracleComp S_in _) >>= _)
          q_rem w_rem at hAW
        simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum] at hAW
        have hAW' : ∀ a, ShortAnsAt G_in ansG_in gq a →
            AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum bS₀ ansG_in) w qWordsMax
              (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)) (mx a))
              q_rem w_rem :=
          fun a ha => hAW ⟨a, (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq a).2 ha⟩
        exact hGame gq mx q_rem w_rem st hP hqP hgqFit hShNext hAW'
          (fun a ha st' hP' => ih a q_rem w_rem st' hP' (hShNext a ha) (hAW' a ha))

private theorem ambPrimWords_bind_add_mono {ι ιP : Type} {S : OracleSpec.{0, 0} ι}
    {Prim : OracleSpec.{0, 0} ιP}
    [BitCodec S.Domain] [BitCodec (Σ q : S.Domain, S.Range q)] [BitCodec Prim.Domain]
    {ansB : S.Domain → ℕ} {w qWordsMax : ℕ} {α β : Type}
    {P : S.Domain → Option Prim.Domain} {X : OracleComp (unifSpec + specAnsAt S ansB) α}
    {f : α → OracleComp (unifSpec + specAnsAt S ansB) β}
    {q₁ w₁ q₂ w₂ q w' : ℕ}
    (hX : AmbPrimWords P ansB w qWordsMax X q₁ w₁)
    (hF : ∀ a ∈ support X, AmbPrimWords P ansB w qWordsMax (f a) q₂ w₂)
    (hq : q₁ + q₂ ≤ q) (hw : w₁ + w₂ ≤ w') :
    AmbPrimWords P ansB w qWordsMax (X >>= f) q w' :=
  ambPrimWords_mono hq hw (ambPrimWords_bind_add hX hF)

/-- Chain-only `AmbPrimWords` propagation through `ambEval1` (polymorphic over `AE` on `HybS0 w ℓ Pt`). -/
theorem hybStep1_chainWords_restrictAnsAt {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιG ιW ιOut ιT : Type}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
      (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) spec_out ansOut mode clsP}
    {qWordsMax : ℕ}
    (hLiftW : ∀ {ιW' : Type} {W : OracleSpec.{0, 0} ιW'}
      [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
      {ansW : W.Domain → ℕ} {α : Type} {bW qP wEx qG : ℕ}
      (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α),
      bW ≤ 512 → 258 + wEx / 2 ≤ qWordsMax →
      SplitQWithin w (sessPrimAllCapBudget ℓ) ansW bW
        (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + W)
          (ansBudgetSum (sessPrimAllCapBudget ℓ) ansW)) X) qP wEx qG →
      AmbPrimWords (hybChainOfSum w ℓ Pt W) (ansBudgetSum (hybS0CapBudget w ℓ) ansW) w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansW)) (AE.liftComp W X)) qP wEx)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in (sessPrimSpec ℓ Pt + G_out) T In aIn Bool Bool}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : PhaseQSpec} {Inv : ℕ → RAMSnapshot R.r → Prop}
    (S : Step1Spec AE ansG_in n_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel Q_init Q_step Q_fin Inv)
    (hbI : Q_init.bPrimWords ≤ 512) (hbS : Q_step.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hqMax : 258 + (Q_init.wPrimExtra + qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤ qWordsMax)
    {qP_sub wEx_sub : ℕ}
    (hSubW : ∀ a : aIn,
      AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)
        w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (sub.comp a)) qP_sub wEx_sub)
    (x_out : outIn) :
    AmbPrimWords (hybChainOfSum w ℓ Pt G_out) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out)
      w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out))
        (ambEval1 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel))
      (qP_sub + (Q_init.qPrim + qFuel * Q_step.qPrim + Q_fin.qPrim))
      (wEx_sub + (Q_init.wPrimExtra + qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra)) := by
  let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  have hFinW : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv fuel snap → ∀ b : Bool,
      AmbPrimWords (hybChainOfSum w ℓ Pt G_out) (ansBudgetSum bS₀ ansG_out) w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out) (ansBudgetSum bS₀ ansG_out))
          (AE.liftComp G_out
            (evalRAMPhase (spec := sessPrimSpec ℓ Pt + G_out) w RAMMacros.none R.finishP R.tFin snap
              (ws.cAOut.encode b)) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        Q_fin.qPrim Q_fin.wPrimExtra := by
    intro fuel snap hInv b; obtain ⟨_, _, hQF⟩ := S.hFin fuel snap hInv b
    have hEqF : (fun ((outBits, _) : List Bool × RAMSnapshot R.r) =>
        (pure (ws.cOut.decodeOut outBits) : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_out)) Bool)) =
        (fun p => pure (ws.cOut.decodeOut p.1)) := by funext ⟨_, _⟩; rfl
    rw [hEqF]
    exact ambPrimWords_bind_pure_shim _ (hLiftW _ hbF (by omega) hQF) (fun p => ws.cOut.decodeOut p.1)
  let F (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (st : ℕ × RAMSnapshot R.r) :=
    ambHandleLoop AE.liftComp w RAMMacros.none R.handleP
      (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa st.1 st.2 >>=
      fun (b, snap₁) => AE.liftComp G_out
        (evalRAMPhase (spec := sessPrimSpec ℓ Pt + G_out) w RAMMacros.none R.finishP R.tFin
          snap₁ (ws.cAOut.encode b)) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)
  obtain ⟨hHI, _, hQI⟩ := S.hInit x_out
  dsimp only [ambEval1]; rw [simulateQ_bind]
  refine ambPrimWords_bind_add_mono
    (q₂ := qP_sub + (qFuel * Q_step.qPrim + Q_fin.qPrim))
    (w₂ := wEx_sub + (qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra))
    (hLiftW _ hbI (by omega) hQI) (fun p₀ hp₀ => by
    obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (S.hLiftSupp.1 _ hp₀)
    exact hybLoop_chainWords_sum F
      (fun st => st.1 * Q_step.qPrim + Q_fin.qPrim) (fun st => st.1 * Q_step.wPrimExtra + Q_fin.wPrimExtra)
      (fun st => st.1 ≤ qFuel ∧ Inv st.1 st.2)
      (fun st b hP => by
        simp only [F, ambHandleLoop, OracleComp.construct_pure, pure_bind]
        exact ambPrimWords_mono (by omega) (by omega) (hFinW st.1 st.2 hP.2 b))
      (fun _ _ _ => by simp only [F, ambHandleLoop, OracleComp.construct_query_bind, bind_assoc])
      (fun _ _ _ => by simp only [F, ambHandleLoop, OracleComp.construct_query_bind, bind_assoc])
      (fun gq mx q_rem w_rem ⟨fuel, snap⟩ ⟨hFLe, hInv⟩ hqP hgqFit _ _ ih => by
        cases fuel with
        | zero =>
            simp only [F, ambHandleLoop, OracleComp.construct_query_bind, pure_bind]
            exact ambPrimWords_mono (by omega) (by omega) (hFinW 0 snap hInv ws.cAOut.defaultVal)
        | succ fuel' =>
            obtain ⟨hHS, _, hQS⟩ := S.hStep fuel' snap hInv gq hqP hgqFit
            simp only [F, ambHandleLoop, OracleComp.construct_query_bind, bind_assoc]; rw [simulateQ_bind]
            exact ambPrimWords_bind_add_mono (q₂ := q_rem + (fuel' * Q_step.qPrim + Q_fin.qPrim))
              (w₂ := w_rem + (fuel' * Q_step.wPrimExtra + Q_fin.wPrimExtra))
              (hLiftW _ hbS (hybStepExtra_le hFLe (by omega) hqMax) hQS)
              (fun p hp => by
                obtain ⟨hLen, hSig, hInv'⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHS p (S.hLiftSupp.1 _ hp)
                simpa only [F, ambHandleLoop] using
                  ih _ (shortAnsAt_of_pair_encode_append hLen hSig) (fuel', p.2) ⟨by omega, hInv'⟩)
              (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega))
      (sub.comp (ws.cAIn.decodeOut p₀.1)) qP_sub wEx_sub (qFuel, p₀.2) ⟨le_rfl, hInv₀⟩
      (sub.hShort _) (hSubW _)) (by omega) (by omega)

/-- Chain-only `AmbPrimWords` propagation through shared-fuel 2-stage `ambEval2Shared`. -/
theorem hybStep2Shared_chainWords_restrictAnsAt {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιG ιW ιOut ιT : Type}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
      (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) spec_out ansOut mode clsP}
    {qWordsMax : ℕ}
    (hLiftW : ∀ {ιW' : Type} {W : OracleSpec.{0, 0} ιW'}
      [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
      {ansW : W.Domain → ℕ} {α : Type} {bW qP wEx qG : ℕ}
      (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α),
      bW ≤ 512 → 258 + wEx / 2 ≤ qWordsMax →
      SplitQWithin w (sessPrimAllCapBudget ℓ) ansW bW
        (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + W)
          (ansBudgetSum (sessPrimAllCapBudget ℓ) ansW)) X) qP wEx qG →
      AmbPrimWords (hybChainOfSum w ℓ Pt W) (ansBudgetSum (hybS0CapBudget w ℓ) ansW) w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansW)) (AE.liftComp W X)) qP wEx)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {ansG_out : G_out.Domain → ℕ} {n_out nAns_out : ℕ} {qPredOut : G_out.Domain → Prop}
    {outIn In aIn : Type} [BitCodec outIn] [BitCodec aIn]
    {r_A slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : AdvSubWhere AE ansG_in n_in qPredIn aIn r_A w slotWords initP0 j.val}
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in (sessPrimSpec ℓ Pt + G_out) (sessPrimSpec ℓ Pt + G_out) T
      In Unit Unit aIn Bool Bool}
    {outInLen : ℕ} {toIn : outIn → In} {inMode : StageInMode} {paMode : PassAInMode}
    {qFuel : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : PhaseQSpec}
    {InvPre InvPost : ℕ → RAMSnapshot R.r → Prop} {InvFin : RAMSnapshot R.r → Prop}
    (S : Step2Spec AE ansG_in n_in nAns_in ansG_out n_out nAns_out qPredOut j G_geom sub R hr₀ ws
      outInLen toIn inMode paMode qFuel qFuel Q_init Q_pre Q_res Q_post Q_cd Q_fin
      InvPre InvPost InvFin)
    (hbI : Q_init.bPrimWords ≤ 512) (hbPr : Q_pre.bPrimWords ≤ 512)
    (hbR : Q_res.bPrimWords ≤ 512) (hbPo : Q_post.bPrimWords ≤ 512)
    (hbC : Q_cd.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hqMax : 258 + (Q_init.wPrimExtra + qFuel * Q_pre.wPrimExtra + Q_res.wPrimExtra +
      qFuel * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤ qWordsMax)
    {qP_sub wEx_sub : ℕ}
    (hSubW : ∀ a : aIn,
      AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)
        w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (sub.comp a)) qP_sub wEx_sub)
    (x_out : outIn) :
    AmbPrimWords (hybChainOfSum w ℓ Pt G_out) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out)
      w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out))
        (ambEval2Shared AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel))
      (qP_sub + (Q_init.qPrim + qFuel * Q_pre.qPrim + Q_res.qPrim +
        qFuel * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim))
      (wEx_sub + (Q_init.wPrimExtra + qFuel * Q_pre.wPrimExtra + Q_res.wPrimExtra +
        qFuel * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)) := by
  let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  have hFinW : ∀ (snap : RAMSnapshot R.r), InvFin snap → ∀ b : Bool,
      AmbPrimWords (hybChainOfSum w ℓ Pt G_out) (ansBudgetSum bS₀ ansG_out) w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out) (ansBudgetSum bS₀ ansG_out))
          (ambPostCont AE.liftComp R w RAMMacros.none ws (b, snap)))
        Q_fin.qPrim Q_fin.wPrimExtra := by
    intro snap hIF b; dsimp only [ambPostCont]; obtain ⟨_, _, hQF⟩ := S.hFin snap hIF b
    exact ambPrimWords_bind_pure_shim _ (hLiftW _ hbF (by omega) hQF) (fun r => ws.cOut.decodeOut r.1)
  have hCDFinW : ∀ (f_cd fuel₁ : ℕ) (snap : RAMSnapshot R.r), InvPre fuel₁ snap → ∀ b : Bool,
      AmbPrimWords (hybChainOfSum w ℓ Pt G_out) (ansBudgetSum bS₀ ansG_out) w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out) (ansBudgetSum bS₀ ansG_out))
          ((AE.liftComp G_out (evalRAMPhase (spec := sessPrimSpec ℓ Pt + G_out) w RAMMacros.none
              R.chDoneP R.tCD snap (ws.cAOut.encode b)) >>=
            fun p => pure (f_cd, (ws.cCh.decodeOut p.1, .done b p.2))) >>=
            fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2))
        (Q_cd.qPrim + Q_fin.qPrim) (Q_cd.wPrimExtra + Q_fin.wPrimExtra) := by
    intro f_cd fuel₁ snap hIPre b; obtain ⟨hHC, _, hQC⟩ := S.hCD fuel₁ snap hIPre b
    rw [bind_assoc, simulateQ_bind]
    refine ambPrimWords_bind_add (hLiftW _ hbC (by omega) hQC) fun p hp => ?_
    have hIF := support_restrictAnsAt_evalRAMPhase_of_halts hHC p (S.hLiftSupp.1 _ hp)
    simp only [pure_bind, ambStage2Cont]; exact hFinW p.2 hIF b
  let FPost (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (st : ℕ × ℕ × RAMSnapshot R.r) :=
    ambHandleLoop AE.liftComp w RAMMacros.none R.handlePostP
      (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut oa st.1 st.2.2 >>=
      ambPostCont AE.liftComp R w RAMMacros.none ws
  have hPostLoop := hybLoop_chainWords_sum FPost
    (fun st => st.1 * Q_post.qPrim + Q_fin.qPrim) (fun st => st.1 * Q_post.wPrimExtra + Q_fin.wPrimExtra)
    (fun st => st.1 ≤ st.2.1 ∧ st.2.1 ≤ qFuel ∧ InvPost st.2.1 st.2.2)
    (fun ⟨_, f_inv, snap⟩ b ⟨_, _, hIPost⟩ => by
      simp only [FPost, ambHandleLoop, OracleComp.construct_pure, pure_bind]
      exact ambPrimWords_mono (by omega) (by omega) (hFinW snap (S.hPostFin f_inv snap hIPost) b))
    (fun _ _ _ => by simp only [FPost, ambHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun _ _ _ => by simp only [FPost, ambHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun gq mx q_rem w_rem ⟨fuel₂, f_inv, snap⟩ ⟨hLeInv, hInvFuel, hIPost⟩ hqP hgqFit _ _ ih => by
      cases fuel₂ with
      | zero =>
          simp only [FPost, ambHandleLoop, OracleComp.construct_query_bind, pure_bind]
          exact ambPrimWords_mono (by omega) (by omega)
            (hFinW snap (S.hPostFin f_inv snap hIPost) ws.cAOut.defaultVal)
      | succ fuel₂' =>
          dsimp only at hLeInv hInvFuel hIPost
          obtain ⟨f_inv', rfl⟩ : ∃ f_inv', f_inv = f_inv' + 1 := ⟨f_inv - 1, by omega⟩
          obtain ⟨hHP, _, hQP0⟩ := S.hPost f_inv' snap hIPost gq hqP hgqFit
          simp only [FPost, ambHandleLoop, OracleComp.construct_query_bind, bind_assoc]; rw [simulateQ_bind]
          exact ambPrimWords_bind_add_mono (q₂ := q_rem + (fuel₂' * Q_post.qPrim + Q_fin.qPrim))
            (w₂ := w_rem + (fuel₂' * Q_post.wPrimExtra + Q_fin.wPrimExtra))
            (hLiftW _ hbPo (hybStepExtra_le hInvFuel (by omega) hqMax) hQP0)
            (fun p hp => by
              obtain ⟨hLen, hSig, hInv'⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHP p (S.hLiftSupp.1 _ hp)
              simpa only [FPost, ambHandleLoop] using
                ih _ (shortAnsAt_of_pair_encode_append hLen hSig) (fuel₂', f_inv', p.2)
                  (by dsimp only; exact ⟨by omega, by omega, hInv'⟩))
            (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega))
  let FPre (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (st : ℕ × RAMSnapshot R.r) :=
    ambStage1LoopShared AE.liftComp w RAMMacros.none R.handlePreP
      (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa st.1 st.2 >>=
      fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2
  obtain ⟨hHI, _, hQI⟩ := S.hInit x_out
  dsimp only [ambEval2Shared]; rw [simulateQ_bind]
  refine ambPrimWords_bind_add_mono
    (q₂ := qP_sub + (qFuel * Q_pre.qPrim + Q_res.qPrim + qFuel * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim))
    (w₂ := wEx_sub + (qFuel * Q_pre.wPrimExtra + Q_res.wPrimExtra + qFuel * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra))
    (hLiftW _ hbI (by omega) hQI) (fun p₀ hp₀ => by
    obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (S.hLiftSupp.1 _ hp₀)
    exact hybLoop_chainWords_sum FPre
      (fun st => st.1 * Q_pre.qPrim + Q_res.qPrim + qFuel * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)
      (fun st => st.1 * Q_pre.wPrimExtra + Q_res.wPrimExtra + qFuel * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)
      (fun st => st.1 ≤ qFuel ∧ InvPre st.1 st.2)
      (fun ⟨fuel₁, snap⟩ b ⟨_, hIPre⟩ => by
        simp only [FPre, ambStage1LoopShared, OracleComp.construct_pure]
        exact ambPrimWords_mono (by omega) (by omega) (hCDFinW fuel₁ fuel₁ snap hIPre b))
      (fun _ _ _ => by simp only [FPre, ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc])
      (fun _ _ _ => by simp only [FPre, ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc])
      (fun gq mx q_rem w_rem ⟨fuel₁, snap⟩ ⟨hFLe, hIPre⟩ hqP hgqFit hShNext hAWNext ih => by
        cases fuel₁ with
        | zero =>
            simp only [FPre, ambStage1LoopShared, OracleComp.construct_query_bind]
            exact ambPrimWords_mono (by omega) (by omega) (hCDFinW 0 0 snap hIPre ws.cAOut.defaultVal)
        | succ fuel₁' =>
            dsimp only at hFLe hIPre
            have hFLe' : fuel₁' ≤ qFuel := by omega
            obtain ⟨hHPre, _, hQPre⟩ := S.hPre fuel₁' snap hIPre gq hqP hgqFit
            simp only [FPre, ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc]; rw [simulateQ_bind]
            exact ambPrimWords_bind_add_mono
              (q₂ := q_rem + (fuel₁' * Q_pre.qPrim + Q_res.qPrim + qFuel * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim))
              (w₂ := w_rem + (fuel₁' * Q_pre.wPrimExtra + Q_res.wPrimExtra + qFuel * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra))
              (hLiftW _ hbPr (hybStepExtra_le hFLe (by omega) hqMax) hQPre)
              (fun p hp => by
                have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre p (S.hLiftSupp.1 _ hp)
                rcases p with ⟨outBits, snap'⟩
                rcases outBits with _ | ⟨hd, tl⟩
                · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
                  simpa only [FPre, ambStage1LoopShared] using
                    ih _ (shortAnsAt_of_pair_encode_append hLen (by simpa using hSig)) (fuel₁', snap') ⟨hFLe', hInv'⟩
                · cases hd
                  · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
                    simpa only [FPre, ambStage1LoopShared] using
                      ih _ (shortAnsAt_of_pair_encode_append hLen hSig) (fuel₁', snap') ⟨hFLe', hInv'⟩
                  · obtain ⟨hHRes, _, hQRes⟩ := hPostP
                    rw [S.hIn2Enc] at hHRes hQRes
                    simp only [pure_bind, ambStage2Cont, S.hIn2Enc]; rw [simulateQ_bind]
                    have hMulQ : fuel₁' * Q_post.qPrim ≤ qFuel * Q_post.qPrim := Nat.mul_le_mul_right _ hFLe'
                    have hMulW : fuel₁' * Q_post.wPrimExtra ≤ qFuel * Q_post.wPrimExtra := Nat.mul_le_mul_right _ hFLe'
                    exact ambPrimWords_bind_add_mono
                      (q₂ := q_rem + (fuel₁' * Q_post.qPrim + Q_fin.qPrim))
                      (w₂ := w_rem + (fuel₁' * Q_post.wPrimExtra + Q_fin.wPrimExtra))
                      (hLiftW _ hbR (by omega) hQRes) (fun pr hpr => by
                        obtain ⟨hLen, hSig, hIPost₁⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHRes pr (S.hLiftSupp.1 _ hpr)
                        have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                        simpa only [FPost, ambHandleLoop] using
                          hPostLoop (mx _) q_rem w_rem (fuel₁', qFuel, pr.2) ⟨hFLe', le_rfl, hIPost₁⟩
                            (hShNext _ hShAns) (hAWNext _ hShAns)) (by omega) (by omega))
              (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega))
      (sub.comp (ws.cAIn.decodeOut p₀.1)) qP_sub wEx_sub (qFuel, p₀.2) ⟨le_rfl, hInv₀⟩
      (sub.hShort _) (hSubW _)) (by omega) (by omega)

private theorem support_restrictAnsAt_liftCoin_hyb {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {α : Type} (X : OracleComp (unifSpec + sessPrimSpec ℓ Pt) α) :
    support (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        ((hybCoinTopEnv w ℓ Pt).liftCoin X)) ⊆
      support (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)) X) := by
  rw [(hybCoinTopEnv w ℓ Pt).restrict_liftCoin_eq X]
  generalize simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)) X = Y
  induction Y using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      intro z hz
      rw [simulateQ_bind, mem_support_bind_iff] at hz
      obtain ⟨r, _, hz'⟩ := hz
      exact (mem_support_bind_iff _ _ _).2 ⟨r, by simp, ih r hz'⟩

/-- Chain-only `AmbPrimWords` propagation through 1-stage `ambCoinEval1` on `hybCoinTopEnv`. -/
theorem hybCoin1_chainWords_restrictAnsAt {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιG ιT : Type} {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {qWordsMax : ℕ}
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) (hybCoinTopEnv w ℓ Pt).AE ansG_in n_in qPredIn Unit r_A w slotWords
        (initP0 o) j.val}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in (sessPrimSpec ℓ Pt) T In Unit Bool Bool}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : CoinPhaseQSpec}
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) (hybCoinTopEnv w ℓ Pt)
      ansG_in n_in j G_geom R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (hbI : Q_init.bPrimWords ≤ 512) (hbS : Q_step.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hqMax : 258 + (Q_init.wPrimExtra + qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤ qWordsMax)
    (o : Ctx) {qP_sub wEx_sub : ℕ}
    (hSubW : AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)
      w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) ((sub o).comp ())) qP_sub wEx_sub)
    (rc : BitVec 256 × BitVec 256) :
    AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        (ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
          (toIn o rc) qFuel))
      (qP_sub + (Q_init.qPrim + qFuel * Q_step.qPrim + Q_fin.qPrim))
      (wEx_sub + (Q_init.wPrimExtra + qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra)) := by
  let CE := hybCoinTopEnv w ℓ Pt
  let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  have hFinW : ∀ (fuel : ℕ) (snap : RAMSnapshot R.r), Inv o fuel snap → ∀ b : Bool,
      AmbPrimWords (hybChainOfId w ℓ Pt) bS₀ w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) bS₀)
          (CE.liftCoin (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R.finishP R.tFin
            snap (ws.cAOut.encode b)) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        Q_fin.qPrim Q_fin.wPrimExtra := by
    intro fuel snap hInv b; rw [S.hAOutEnc b]; obtain ⟨_, _, hQF⟩ := S.hFin o fuel snap hInv b
    exact ambPrimWords_bind_pure_shim _ (hybCoinTopLiftWords w ℓ qWordsMax _ hbF (by omega) hQF)
      (fun p => ws.cOut.decodeOut p.1)
  let F (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (st : ℕ × RAMSnapshot R.r) :=
    ambCoinHandleLoop CE.liftCoin w RAMMacros.none R.handleP
      (stepFuel w R.tStep R.tStepK ws.game) ws.game ws.cAOut oa st.1 st.2 >>=
      fun (b, snap₁) => CE.liftCoin (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none
        R.finishP R.tFin snap₁ (ws.cAOut.encode b)) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)
  obtain ⟨hHI, _, hQI⟩ := S.hInit o rc
  dsimp only [ambCoinEval1]; rw [simulateQ_bind]
  refine ambPrimWords_bind_add_mono
    (q₂ := qP_sub + (qFuel * Q_step.qPrim + Q_fin.qPrim))
    (w₂ := wEx_sub + (qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra))
    (hybCoinTopLiftWords w ℓ qWordsMax _ hbI (by omega) hQI)
    (fun p₀ hp₀ => by
      have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (support_restrictAnsAt_liftCoin_hyb _ hp₀)
      exact hybLoop_chainWords_id F
        (fun st => st.1 * Q_step.qPrim + Q_fin.qPrim) (fun st => st.1 * Q_step.wPrimExtra + Q_fin.wPrimExtra)
        (fun st => st.1 ≤ qFuel ∧ Inv o st.1 st.2)
        (fun st b hP => by
          simp only [F, ambCoinHandleLoop, OracleComp.construct_pure, pure_bind]
          exact ambPrimWords_mono (by omega) (by omega) (hFinW st.1 st.2 hP.2 b))
        (fun _ _ _ => by simp only [F, ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc])
        (fun _ _ _ => by simp only [F, ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc])
        (fun gq mx q_rem w_rem ⟨fuel, snap⟩ ⟨hFLe, hInv⟩ hqP hgqFit _ _ ih => by
          cases fuel with
          | zero =>
              simp only [F, ambCoinHandleLoop, OracleComp.construct_query_bind, pure_bind]
              exact ambPrimWords_mono (by omega) (by omega) (hFinW 0 snap hInv ws.cAOut.defaultVal)
          | succ fuel' =>
              obtain ⟨hHS, _, hQS⟩ := S.hStep o fuel' snap hInv gq hgqFit hqP
              simp only [F, ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc]; rw [simulateQ_bind]
              exact ambPrimWords_bind_add_mono
                (q₂ := q_rem + (fuel' * Q_step.qPrim + Q_fin.qPrim))
                (w₂ := w_rem + (fuel' * Q_step.wPrimExtra + Q_fin.wPrimExtra))
                (hybCoinTopLiftWords w ℓ qWordsMax _ hbS (hybStepExtra_le hFLe (by omega) hqMax) hQS)
                (fun p hp => by
                  obtain ⟨hLen, hSig, hInv'⟩ :=
                    support_restrictAnsAt_evalRAMPhase_of_halts hHS p (support_restrictAnsAt_liftCoin_hyb _ hp)
                  simpa only [F, ambCoinHandleLoop] using
                    ih _ (shortAnsAt_of_pair_encode_append hLen hSig) (fuel', p.2) ⟨by omega, hInv'⟩)
                (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega))
        _ qP_sub wEx_sub (qFuel, p₀.2) ⟨le_rfl, hInv₀⟩ ((sub o).hShort ()) hSubW)
    (by omega) (by omega)

/-- Chain-only `AmbPrimWords` propagation through 2-stage `ambCoinEval2` on `hybCoinTopEnv`. -/
theorem hybCoin2_chainWords_restrictAnsAt {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιG ιT : Type} {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {qWordsMax : ℕ}
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) (hybCoinTopEnv w ℓ Pt).AE ansG_in n_in qPredIn Unit r_A w slotWords
        (initP0 o) j.val}
    {R : TwoStageRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TwoStageWireSpec G_in (sessPrimSpec ℓ Pt) (sessPrimSpec ℓ Pt) T In Unit Unit Unit Bool Bool}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {qFuel₁ qFuel₂ : ℕ} {Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec}
    {InvPre InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop} {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) (hybCoinTopEnv w ℓ Pt)
      ansG_in n_in nAns_in j G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂
      Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (hbI : Q_init.bPrimWords ≤ 512) (hbPr : Q_pre.bPrimWords ≤ 512)
    (hbR : Q_res.bPrimWords ≤ 512) (hbPo : Q_post.bPrimWords ≤ 512)
    (hbC : Q_cd.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hqMax : 258 + (Q_init.wPrimExtra + qFuel₁ * Q_pre.wPrimExtra + Q_res.wPrimExtra +
      qFuel₂ * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤ qWordsMax)
    (o : Ctx) {qP_sub wEx_sub : ℕ}
    (hSubW : AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)
      w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) ((sub o).comp ())) qP_sub wEx_sub)
    (rc : BitVec 256 × BitVec 256) :
    AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        (ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
          (toIn o rc) qFuel₁ qFuel₂))
      (qP_sub + (Q_init.qPrim + qFuel₁ * Q_pre.qPrim + Q_res.qPrim +
        qFuel₂ * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim))
      (wEx_sub + (Q_init.wPrimExtra + qFuel₁ * Q_pre.wPrimExtra + Q_res.wPrimExtra +
        qFuel₂ * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)) := by
  let CE := hybCoinTopEnv w ℓ Pt
  let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  have hFinW : ∀ (snap : RAMSnapshot R.r), InvFin o snap → ∀ b : Bool,
      AmbPrimWords (hybChainOfId w ℓ Pt) bS₀ w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) bS₀)
          (CE.liftCoin (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R.finishP R.tFin
            snap (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>=
            fun (outBits, _) => pure (ws.cOut.decodeOut outBits)))
        Q_fin.qPrim Q_fin.wPrimExtra := by
    intro snap hIF b; rw [S.hAOutEnc b, S.hIn2Enc, List.append_nil]
    obtain ⟨_, _, hQF⟩ := S.hFin o snap hIF b
    exact ambPrimWords_bind_pure_shim _ (hybCoinTopLiftWords w ℓ qWordsMax _ hbF (by omega) hQF)
      (fun p => ws.cOut.decodeOut p.1)
  have hCDFinW : ∀ (fuel₁ : ℕ) (snap : RAMSnapshot R.r), InvPre o fuel₁ snap → ∀ b : Bool,
      AmbPrimWords (hybChainOfId w ℓ Pt) bS₀ w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) bS₀)
          ((CE.liftCoin (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R.chDoneP R.tCD
              snap (ws.cAOut.encode b)) >>=
            fun p => pure (ws.cCh.decodeOut p.1, .done b p.2)) >>=
            ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂))
        (Q_cd.qPrim + Q_fin.qPrim) (Q_cd.wPrimExtra + Q_fin.wPrimExtra) := by
    intro fuel₁ snap hIPre b; obtain ⟨hHC, _, hQC⟩ := S.hCD o fuel₁ snap hIPre b
    rw [← S.hAOutEnc b] at hHC hQC; rw [bind_assoc, simulateQ_bind]
    refine ambPrimWords_bind_add (hybCoinTopLiftWords w ℓ qWordsMax _ hbC (by omega) hQC) fun p hp => ?_
    have hIF := support_restrictAnsAt_evalRAMPhase_of_halts hHC p (support_restrictAnsAt_liftCoin_hyb _ hp)
    simp only [pure_bind, ambCoinEval2Cont]; exact hFinW p.2 hIF b
  let FPost (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (st : ℕ × RAMSnapshot R.r) :=
    ambCoinHandleLoop CE.liftCoin w RAMMacros.none R.handlePostP
      (stepFuel w R.tPost R.tPostK ws.game) ws.game ws.cAOut oa st.1 st.2 >>=
      fun (b, snap₁) => CE.liftCoin (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none
        R.finishP R.tFin snap₁ (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>=
        fun (outBits, _) => pure (ws.cOut.decodeOut outBits)
  have hPostLoop := hybLoop_chainWords_id FPost
    (fun st => st.1 * Q_post.qPrim + Q_fin.qPrim) (fun st => st.1 * Q_post.wPrimExtra + Q_fin.wPrimExtra)
    (fun st => st.1 ≤ qFuel₂ ∧ InvPost o st.1 st.2)
    (fun ⟨fuel₂, snap⟩ b ⟨_, hIPost⟩ => by
      simp only [FPost, ambCoinHandleLoop, OracleComp.construct_pure, pure_bind]
      exact ambPrimWords_mono (by omega) (by omega) (hFinW snap (S.hPostFin o fuel₂ snap hIPost) b))
    (fun _ _ _ => by simp only [FPost, ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun _ _ _ => by simp only [FPost, ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun gq mx q_rem w_rem ⟨fuel₂, snap⟩ ⟨hFLe, hIPost⟩ hqP hgqFit _ _ ih => by
      cases fuel₂ with
      | zero =>
          simp only [FPost, ambCoinHandleLoop, OracleComp.construct_query_bind, pure_bind]
          exact ambPrimWords_mono (by omega) (by omega)
            (hFinW snap (S.hPostFin o 0 snap hIPost) ws.cAOut.defaultVal)
      | succ fuel₂' =>
          obtain ⟨hHP, _, hQP0⟩ := S.hPost o fuel₂' snap hIPost gq hgqFit hqP
          simp only [FPost, ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc]; rw [simulateQ_bind]
          exact ambPrimWords_bind_add_mono
            (q₂ := q_rem + (fuel₂' * Q_post.qPrim + Q_fin.qPrim))
            (w₂ := w_rem + (fuel₂' * Q_post.wPrimExtra + Q_fin.wPrimExtra))
            (hybCoinTopLiftWords w ℓ qWordsMax _ hbPo (hybStepExtra_le hFLe (by omega) hqMax) hQP0)
            (fun p hp => by
              obtain ⟨hLen, hSig, hInv'⟩ :=
                support_restrictAnsAt_evalRAMPhase_of_halts hHP p (support_restrictAnsAt_liftCoin_hyb _ hp)
              simpa only [FPost, ambCoinHandleLoop] using
                ih _ (shortAnsAt_of_pair_encode_append hLen hSig) (fuel₂', p.2) ⟨by omega, hInv'⟩)
            (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega))
  let FPre (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (st : ℕ × RAMSnapshot R.r) :=
    ambCoinStage1Loop CE.liftCoin w RAMMacros.none R.handlePreP
      (stepFuel w R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa st.1 st.2 >>=
      ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂
  obtain ⟨hHI, _, hQI⟩ := S.hInit o rc
  dsimp only [ambCoinEval2]; rw [simulateQ_bind]
  refine ambPrimWords_bind_add_mono
    (q₂ := qP_sub + (qFuel₁ * Q_pre.qPrim + Q_res.qPrim + qFuel₂ * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim))
    (w₂ := wEx_sub + (qFuel₁ * Q_pre.wPrimExtra + Q_res.wPrimExtra + qFuel₂ * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra))
    (hybCoinTopLiftWords w ℓ qWordsMax _ hbI (by omega) hQI)
    (fun p₀ hp₀ => by
      have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (support_restrictAnsAt_liftCoin_hyb _ hp₀)
      exact hybLoop_chainWords_id FPre
        (fun st => st.1 * Q_pre.qPrim + Q_res.qPrim + qFuel₂ * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)
        (fun st => st.1 * Q_pre.wPrimExtra + Q_res.wPrimExtra + qFuel₂ * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)
        (fun st => st.1 ≤ qFuel₁ ∧ InvPre o st.1 st.2)
        (fun ⟨fuel₁, snap⟩ b ⟨_, hIPre⟩ => by
          simp only [FPre, ambCoinStage1Loop, OracleComp.construct_pure]
          exact ambPrimWords_mono (by omega) (by omega) (hCDFinW fuel₁ snap hIPre b))
        (fun _ _ _ => by simp only [FPre, ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc])
        (fun _ _ _ => by simp only [FPre, ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc])
        (fun gq mx q_rem w_rem ⟨fuel₁, snap⟩ ⟨hFLe, hIPre⟩ hqP hgqFit hShNext hAWNext ih => by
          cases fuel₁ with
          | zero =>
              simp only [FPre, ambCoinStage1Loop, OracleComp.construct_query_bind]
              exact ambPrimWords_mono (by omega) (by omega) (hCDFinW 0 snap hIPre ws.cAOut.defaultVal)
          | succ fuel₁' =>
              have hFLe' : fuel₁' ≤ qFuel₁ := by omega
              obtain ⟨hHPre, _, hQPre⟩ := S.hPre o fuel₁' snap hIPre gq hgqFit hqP
              simp only [FPre, ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc]; rw [simulateQ_bind]
              exact ambPrimWords_bind_add_mono
                (q₂ := q_rem + (fuel₁' * Q_pre.qPrim + Q_res.qPrim + qFuel₂ * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim))
                (w₂ := w_rem + (fuel₁' * Q_pre.wPrimExtra + Q_res.wPrimExtra + qFuel₂ * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra))
                (hybCoinTopLiftWords w ℓ qWordsMax _ hbPr (hybStepExtra_le hFLe (by omega) hqMax) hQPre)
                (fun p hp => by
                  have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre p (support_restrictAnsAt_liftCoin_hyb _ hp)
                  rcases p with ⟨outBits, snap'⟩
                  rcases outBits with _ | ⟨hd, tl⟩
                  · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
                    simpa only [FPre, ambCoinStage1Loop] using
                      ih _ (shortAnsAt_of_pair_encode_append hLen (by simpa using hSig)) (fuel₁', snap') ⟨hFLe', hInv'⟩
                  · cases hd
                    · obtain ⟨hLen, hSig, hInv'⟩ := hPostP
                      simpa only [FPre, ambCoinStage1Loop] using
                        ih _ (shortAnsAt_of_pair_encode_append hLen hSig) (fuel₁', snap') ⟨hFLe', hInv'⟩
                    · obtain ⟨hHRes, _, hQRes⟩ := hPostP; dsimp only at hHRes hQRes
                      simp only [pure_bind, ambCoinEval2Cont]; rw [simulateQ_bind]
                      exact ambPrimWords_bind_add_mono
                        (q₂ := q_rem + (qFuel₂ * Q_post.qPrim + Q_fin.qPrim))
                        (w₂ := w_rem + (qFuel₂ * Q_post.wPrimExtra + Q_fin.wPrimExtra))
                        (hybCoinTopLiftWords w ℓ qWordsMax _ hbR (by omega) hQRes)
                        (fun pr hpr => by
                          obtain ⟨hLen, hSig, hIPost₁⟩ :=
                            support_restrictAnsAt_evalRAMPhase_of_halts hHRes pr (support_restrictAnsAt_liftCoin_hyb _ hpr)
                          have hShAns := shortAnsAt_of_pair_encode_append hLen hSig
                          simpa only [FPost, ambCoinHandleLoop] using
                            hPostLoop (mx _) q_rem w_rem (qFuel₂, pr.2) ⟨le_rfl, hIPost₁⟩
                              (hShNext _ hShAns) (hAWNext _ hShAns)) (by omega) (by omega))
                (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega))
        _ qP_sub wEx_sub (qFuel₁, p₀.2) ⟨le_rfl, hInv₀⟩ ((sub o).hShort ()) hSubW)
    (by omega) (by omega)

/-- `capInrChal` preserves chain-only `AmbPrimWords` (`hybChainOfSum`). -/
theorem hybChainWords_capInrChal {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ} {qWordsMax qP wEx : ℕ}
    (q_chal : ℕ) (X : OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Bool)
    (h : AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) X) qP wEx) :
    AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (capInrChal q_chal X)) qP wEx := by
  let S_out := unifSpec + specAnsAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
  induction X using OracleComp.inductionOn generalizing q_chal qP wEx with
  | pure _ =>
      dsimp only [capInrChal]; simp only [OracleComp.construct_pure, simulateQ_pure]; trivial
  | query_bind q mx ih =>
      rcases q with u | ((hmpq | spq) | wq)
      · simp only [capInrChal, OracleComp.construct_query_bind,
          simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at h
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_out) (.inl u) : OracleComp S_out _) >>= _) qP wEx at h ⊢
        simp only [AmbPrimWords, OracleComp.construct_query_bind] at h ⊢
        exact fun r => ih r q_chal (h r)
      · simp only [capInrChal, OracleComp.construct_query_bind,
          simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at h
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_out) (.inr (.inl (.inl hmpq))) : OracleComp S_out _) >>= _)
          qP wEx at h ⊢
        simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum] at h ⊢
        exact fun a => ih a.1 q_chal (h a)
      · simp only [capInrChal, OracleComp.construct_query_bind,
          simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at h
        change AmbPrimWords _ _ w qWordsMax
          ((OracleSpec.query (spec := S_out) (.inr (.inl (.inr spq))) : OracleComp S_out _) >>= _)
          qP wEx at h ⊢
        simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum] at h ⊢
        exact ⟨h.1, h.2.1, h.2.2.1, fun a => ih a.1 q_chal (h.2.2.2 a)⟩
      · cases q_chal with
        | zero =>
            dsimp only [capInrChal]; simp only [OracleComp.construct_query_bind, simulateQ_pure]; trivial
        | succ q' =>
            simp only [capInrChal, OracleComp.construct_query_bind,
              simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
              map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
            simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
              map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at h
            change AmbPrimWords _ _ w qWordsMax
              ((OracleSpec.query (spec := S_out) (.inr (.inr wq)) : OracleComp S_out _) >>= _)
              qP wEx at h ⊢
            simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum] at h ⊢
            exact fun a => ih a.1 q' (h a)

private theorem isQueryBoundP_qbind_shim {ι : Type} {spec : OracleSpec.{0, 0} ι} {β : Type}
    (t : spec.Domain) (mx : spec.Range t → OracleComp spec β)
    (P : spec.Domain → Prop) [DecidablePred P] (n : ℕ) :
    IsQueryBoundP ((query (spec := spec) t : OracleComp spec (spec.Range t)) >>= mx) P n ↔
      (¬ P t ∨ 0 < n) ∧ ∀ r, IsQueryBoundP (mx r) P (if P t then n - 1 else n) :=
  isQueryBoundP_query_bind_iff P t mx n

/-- `capInrChal q_chal` preserves any `IsQueryBoundP` on `.inl _` (prefix queries) under `restrictAnsAt`
and enforces `IsQueryBoundP` (`q_chal`) on `.inr _` (challenge queries). -/
theorem isQueryBoundP_capInrChal_hyb {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ} {qPref : ℕ}
    (q_chal : ℕ) (X : OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Bool)
    (hPref : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) X)
      (fun q => liftPred (fun d : (HybS0 w ℓ Pt + W_leaf).Domain =>
        match d with | .inl (.inl _) => true | _ => false) q = true) qPref) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (capInrChal q_chal X))
      (fun q => liftPred (fun d : (HybS0 w ℓ Pt + W_leaf).Domain =>
        match d with | .inl (.inl _) => true | _ => false) q = true) qPref ∧
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (capInrChal q_chal X))
      (fun q => liftPred (clsPredTwoSum 1) q = true) q_chal := by
  let S_out := unifSpec + specAnsAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
  induction X using OracleComp.inductionOn generalizing q_chal qPref with
  | pure _ =>
      dsimp only [capInrChal]
      simp only [OracleComp.construct_pure, simulateQ_pure]
      exact ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩
  | query_bind q mx ih =>
      rcases q with u | ((hmpq | spq) | wq)
      · simp only [capInrChal, OracleComp.construct_query_bind,
          simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hPref
        rw [isQueryBoundP_qbind_shim] at hPref
        refine ⟨(isQueryBoundP_qbind_shim _ _ _ _).2 ⟨Or.inl (by simp [liftPred]), fun r => ?_⟩,
                (isQueryBoundP_qbind_shim _ _ _ _).2 ⟨Or.inl (by simp [liftPred]), fun r => ?_⟩⟩
        · have hr := hPref.2 r; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hr ⊢
          exact (ih r q_chal hr).1
        · have hr := hPref.2 r; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hr ⊢
          exact (ih r q_chal hr).2
      · simp only [capInrChal, OracleComp.construct_query_bind,
          simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hPref
        rw [isQueryBoundP_qbind_shim] at hPref
        have hPos : 0 < qPref := hPref.1.resolve_left (by simp [liftPred])
        have hC1 : liftPred (clsPredTwoSum 1) (.inr (.inl (.inl hmpq) : (HybS0 w ℓ Pt + W_leaf).Domain)) = false := rfl
        refine ⟨(isQueryBoundP_qbind_shim _ _ _ _).2 ⟨Or.inr hPos, fun a => ?_⟩,
                (isQueryBoundP_qbind_shim _ _ _ _).2 ⟨Or.inl (by simp [hC1]), fun a => ?_⟩⟩
        · have ha := hPref.2 a; simp only [liftPred, ↓reduceIte] at ha ⊢
          exact (ih a.1 q_chal ha).1
        · have ha := hPref.2 a; simp only [liftPred, ↓reduceIte] at ha
          simp only [hC1, Bool.false_eq_true, ↓reduceIte]
          exact (ih a.1 q_chal ha).2
      · simp only [capInrChal, OracleComp.construct_query_bind,
          simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hPref
        rw [isQueryBoundP_qbind_shim] at hPref
        have hC1 : liftPred (clsPredTwoSum 1) (.inr (.inl (.inr spq) : (HybS0 w ℓ Pt + W_leaf).Domain)) = false := rfl
        refine ⟨(isQueryBoundP_qbind_shim _ _ _ _).2 ⟨Or.inl (by simp [liftPred]), fun a => ?_⟩,
                (isQueryBoundP_qbind_shim _ _ _ _).2 ⟨Or.inl (by simp [hC1]), fun a => ?_⟩⟩
        · have ha := hPref.2 a; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at ha ⊢
          exact (ih a.1 q_chal ha).1
        · have ha := hPref.2 a; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at ha
          simp only [hC1, Bool.false_eq_true, ↓reduceIte]
          exact (ih a.1 q_chal ha).2
      · cases q_chal with
        | zero =>
            dsimp only [capInrChal]; simp only [OracleComp.construct_query_bind, simulateQ_pure]
            exact ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩
        | succ q' =>
            simp only [capInrChal, OracleComp.construct_query_bind,
              simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
              map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
            simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
              map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at hPref
            rw [isQueryBoundP_qbind_shim] at hPref
            have hC1 : liftPred (clsPredTwoSum 1) (.inr (.inr wq : (HybS0 w ℓ Pt + W_leaf).Domain)) = true := rfl
            refine ⟨(isQueryBoundP_qbind_shim _ _ _ _).2 ⟨Or.inl (by simp [liftPred]), fun a => ?_⟩,
                    (isQueryBoundP_qbind_shim _ _ _ _).2 ⟨Or.inr (Nat.succ_pos q'), fun a => ?_⟩⟩
            · have ha := hPref.2 a; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at ha ⊢
              exact (ih a.1 q' ha).1
            · have ha := hPref.2 a; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at ha
              simp only [hC1, ↓reduceIte, Nat.add_sub_cancel]
              exact (ih a.1 q' ha).2

private theorem len_le_mul_of_wordsFor_le_shim {w L K : ℕ} (hw : 0 < w) (h : wordsFor w L ≤ K) :
    L ≤ w * K := by
  unfold wordsFor at h
  simp only [show ¬ w = 0 by omega, ↓reduceIte] at h
  have h2 : w * ((L + w - 1) / w) + (L + w - 1) % w = L + w - 1 := Nat.div_add_mod _ _
  have h3 : (L + w - 1) % w < w := Nat.mod_lt _ hw
  have h4 : w * ((L + w - 1) / w) ≤ w * K := Nat.mul_le_mul_left w h
  omega

private theorem wordsFor_succ_le_succ_shim {w L : ℕ} (hw : 0 < w) :
    wordsFor w (L + 1) ≤ wordsFor w L + 1 := by
  unfold wordsFor
  simp only [show ¬ w = 0 by omega, ↓reduceIte]
  have h1 : (L + 1) + w - 1 ≤ (L + w - 1) + w := by omega
  calc (L + 1 + w - 1) / w ≤ ((L + w - 1) + w) / w := Nat.div_le_div_right h1
    _ = (L + w - 1) / w + 1 := Nat.add_div_right _ hw

/-- Combines chain-only `AmbPrimWords` (`qWordsMax ≤ K_q - 1`), prefix query count `qPref`, and
challenge query count `qChal` into `HybCompGuardBudget` for oracle-adversary mode (`.twoSum`). -/
theorem hybCompGuardBudget_of_chain_pref_chal_adv {Pt : Type} [BitCodec Pt]
    {w ℓ qWordsMax qP wEx qPref qChal : ℕ}
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    (isScanned : (MPrimGA ℓ Pt + W_leaf).Domain → Bool)
    (hw : 64 ≤ w) {α : Type}
    {t : OracleComp (unifSpec + specAnsAt (HybS0 w ℓ Pt + W_leaf)
      (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) α}
    (hChain : AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      w qWordsMax t qP wEx)
    (hPref : IsQueryBoundP t (fun q => liftPred (fun d : (HybS0 w ℓ Pt + W_leaf).Domain =>
      match d with | .inl (.inl _) => true | _ => false) q = true) qPref)
    (hChal : IsQueryBoundP t (fun q => liftPred (clsPredTwoSum 1) q = true) qChal) :
    HybCompGuardBudget (hybTargetMap_adv W_leaf bChal w ℓ hw) isScanned (w * (qWordsMax + 1)) t
      (18 * qPref + 2895 * qP + 3 * wEx + 4 * qChal) := by
  have hw0 : 0 < w := by omega
  induction t using OracleComp.inductionOn generalizing qP wEx qPref qChal with
  | pure _ => trivial
  | query_bind q mx ih =>
      simp only [AmbPrimWords, HybCompGuardBudget, OracleComp.construct_query_bind] at hChain ⊢
      rw [isQueryBoundP_query_bind_iff] at hPref hChal
      rcases q with u | ((hmpq | spq) | wq)
      · intro v
        have hpv := hPref.2 v; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hpv
        have hcv := hChal.2 v; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hcv
        exact ih v (hChain v) hpv hcv
      · dsimp only [hybChainOfSum] at hChain ⊢
        have hP : (hybTargetMap_adv W_leaf bChal w ℓ hw).isPref (.inl (.inl hmpq)) = true := rfl
        have hC1 : liftPred (clsPredTwoSum 1) (.inr (.inl (.inl hmpq) : (HybS0 w ℓ Pt + W_leaf).Domain)) = false := rfl
        simp only [hP, ↓reduceIte]
        have hPos : 0 < qPref := hPref.1.resolve_left (by simp [liftPred])
        refine ⟨by omega, fun a => ?_⟩
        have hpa := hPref.2 a; simp only [liftPred, ↓reduceIte] at hpa
        have hca := hChal.2 a; simp only [hC1, Bool.false_eq_true, ↓reduceIte] at hca
        exact hybCompGuardBudget_mono (by omega) (ih a (hChain a) hpa hca)
      · dsimp only [hybChainOfSum] at hChain ⊢
        have hPF : (hybTargetMap_adv W_leaf bChal w ℓ hw).isPref (.inl (.inr spq)) = false := rfl
        have hC0 : clsPredTwoSum 0 ((hybTargetMap_adv W_leaf bChal w ℓ hw).mapQ (.inl (.inr spq))) = true := rfl
        have hC1 : liftPred (clsPredTwoSum 1) (.inr (.inl (.inr spq) : (HybS0 w ℓ Pt + W_leaf).Domain)) = false := rfl
        simp only [hPF, Bool.false_eq_true, ↓reduceIte, hC0]
        obtain ⟨hq0, hqw, h2qw, hCont⟩ := hChain
        have hEncLen : (BitCodec.encode (.inl (.inr spq) : (MPrimGA ℓ Pt + W_leaf).Domain)).length =
            (BitCodec.encode spq).length + 2 := by
          change (false :: true :: BitCodec.encode spq).length = _; simp
        have hWf2 : wordsFor w ((BitCodec.encode spq).length + 2) ≤
            wordsFor w ((BitCodec.encode spq).length + 1) + 1 :=
          wordsFor_succ_le_succ_shim hw0
        have hQLen : (BitCodec.encode (.inl (.inr spq) : (MPrimGA ℓ Pt + W_leaf).Domain)).length ≤
            w * (qWordsMax + 1) := by
          rw [hEncLen]; exact len_le_mul_of_wordsFor_le_shim hw0 (by omega)
        have hStepLe : 5 + guardStepCost isScanned w (.inl (.inr spq)) ≤
            2895 + 3 * (2 * wordsFor w ((BitCodec.encode spq).length + 1) - 514) := by
          unfold guardStepCost
          split_ifs
          · rw [hEncLen]; omega
          · omega
        dsimp only [hybTargetMap_adv]
        refine ⟨hQLen, by omega, fun a => ?_⟩
        have hpa := hPref.2 a; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hpa
        have hca := hChal.2 a; simp only [hC1, Bool.false_eq_true, ↓reduceIte] at hca
        exact hybCompGuardBudget_mono (by omega) (ih a (hCont a) hpa hca)
      · dsimp only [hybChainOfSum] at hChain ⊢
        have hPF : (hybTargetMap_adv (Pt := Pt) W_leaf bChal w ℓ hw).isPref (.inr wq) = false := rfl
        have hC0 : clsPredTwoSum 0 ((hybTargetMap_adv (Pt := Pt) W_leaf bChal w ℓ hw).mapQ (.inr wq)) = false := rfl
        have hC1 : liftPred (clsPredTwoSum 1) (.inr (.inr wq : (HybS0 w ℓ Pt + W_leaf).Domain)) = true := rfl
        simp only [hPF, hC0, Bool.false_eq_true, ↓reduceIte]
        have hPos : 0 < qChal := hChal.1.resolve_left (by simp [hC1])
        refine ⟨by omega, fun a => ?_⟩
        have hpa := hPref.2 a; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hpa
        have hca := hChal.2 a; simp only [hC1, ↓reduceIte] at hca
        exact hybCompGuardBudget_mono (by omega) (ih a (hChain a) hpa hca)

/-- Combines chain-only `AmbPrimWords` and prefix query count `qPref` into `HybCompGuardBudget`
for PRG coin mode (`.one`). -/
theorem hybCompGuardBudget_of_chain_pref_coin {Pt : Type} [BitCodec Pt]
    {w ℓ qWordsMax qP wEx qPref : ℕ}
    (isScanned : (MPrimGA ℓ Pt).Domain → Bool)
    (hw : 64 ≤ w) {α : Type}
    {t : OracleComp (unifSpec + specAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) α}
    (hChain : AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w qWordsMax t qP wEx)
    (hPref : IsQueryBoundP t (fun q => liftPred (fun d : (HybS0 w ℓ Pt).Domain =>
      match d with | .inl _ => true | _ => false) q = true) qPref) :
    HybCompGuardBudget (hybTargetMap_coin w ℓ hw) isScanned (w * (qWordsMax + 1)) t
      (18 * qPref + 2895 * qP + 3 * wEx) := by
  have hw0 : 0 < w := by omega
  induction t using OracleComp.inductionOn generalizing qP wEx qPref with
  | pure _ => trivial
  | query_bind q mx ih =>
      simp only [AmbPrimWords, HybCompGuardBudget, OracleComp.construct_query_bind] at hChain ⊢
      rw [isQueryBoundP_query_bind_iff] at hPref
      rcases q with u | (hmpq | spq)
      · intro v
        have hpv := hPref.2 v; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hpv
        exact ih v (hChain v) hpv
      · dsimp only [hybChainOfId] at hChain ⊢
        have hP : (hybTargetMap_coin w ℓ hw).isPref (.inl hmpq) = true := rfl
        simp only [hP, ↓reduceIte]
        have hPos : 0 < qPref := hPref.1.resolve_left (by simp [liftPred])
        refine ⟨by omega, fun a => ?_⟩
        have hpa := hPref.2 a; simp only [liftPred, ↓reduceIte] at hpa
        exact hybCompGuardBudget_mono (by omega) (ih a (hChain a) hpa)
      · dsimp only [hybChainOfId] at hChain ⊢
        have hPF : (hybTargetMap_coin w ℓ hw).isPref (.inr spq) = false := rfl
        have hC0 : clsPredOne 0 ((hybTargetMap_coin w ℓ hw).mapQ (.inr spq)) = true := rfl
        simp only [hPF, Bool.false_eq_true, ↓reduceIte, hC0]
        obtain ⟨hq0, hqw, h2qw, hCont⟩ := hChain
        have hEncLen : (BitCodec.encode (.inr spq : (MPrimGA ℓ Pt).Domain)).length =
            (BitCodec.encode spq).length + 1 := by
          change (true :: BitCodec.encode spq).length = _; simp
        have hQLen : (BitCodec.encode (.inr spq : (MPrimGA ℓ Pt).Domain)).length ≤
            w * (qWordsMax + 1) := by
          rw [hEncLen]; exact len_le_mul_of_wordsFor_le_shim hw0 (by omega)
        have hStepLe : 5 + guardStepCost isScanned w (.inr spq) ≤
            2895 + 3 * (2 * wordsFor w ((BitCodec.encode spq).length + 1) - 514) := by
          unfold guardStepCost
          split_ifs
          · rw [hEncLen]; omega
          · omega
        dsimp only [hybTargetMap_coin]
        refine ⟨hQLen, by omega, fun a => ?_⟩
        have hpa := hPref.2 a; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hpa
        exact hybCompGuardBudget_mono (by omega) (ih a (hCont a) hpa)

end HybGuardBudgetAndWords


section HybGuardUpgradeHelpers

private theorem detStep_const_s {r w : ℕ} (maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r}
    {d : Fin r} {v : ℕ} (hp : p[c.pc]? = some (.const d v))
    (hF : Fits w v) (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c
      { c with pc := c.pc + 1, data := c.data.set d v, time := c.time + 1 } :=
  DetSteps.step (c₁ := { c with pc := c.pc + 1, data := c.data.set d v, time := c.time + 1 })
    (by omega) rfl (fun _ h => Or.inr h)
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hF, hT])
    (DetSteps.refl _)

private theorem detStep_copy_s {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r}
    {d s : Fin r} (hp : p[c.pc]? = some (.copy d s)) (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c
      { c with pc := c.pc + 1, data := c.data.set d (c.data.regs s), time := c.time + 1 } :=
  DetSteps.step (c₁ := { c with pc := c.pc + 1, data := c.data.set d (c.data.regs s), time := c.time + 1 })
    (by omega) rfl (fun _ h => Or.inr h)
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hT])
    (DetSteps.refl _)

private theorem detStep_bin_s {r w : ℕ} (maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r}
    {op : MainSecurity.RAMBinOp} {d i j : Fin r} (hp : p[c.pc]? = some (.bin op d i j))
    (hF : Fits w (op.eval (c.data.regs i) (c.data.regs j))) (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c
      { c with pc := c.pc + 1,
               data := c.data.set d (op.eval (c.data.regs i) (c.data.regs j)),
               time := c.time + 1 } :=
  DetSteps.step
    (c₁ := { c with pc := c.pc + 1,
                    data := c.data.set d (op.eval (c.data.regs i) (c.data.regs j)),
                    time := c.time + 1 })
    (by omega) rfl (fun _ h => Or.inr h)
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hF, hT])
    (DetSteps.refl _)

private theorem detStep_load_s {r w : ℕ} (maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r}
    {d a : Fin r} (hp : p[c.pc]? = some (.load d a))
    (hAddr : c.data.regs a < 2 ^ w) (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c
      { c with pc := c.pc + 1,
               data := c.data.set d (c.data.mem (c.data.regs a)),
               time := c.time + 1,
               touched := insert (c.data.regs a) c.touched } :=
  DetSteps.step
    (c₁ := { c with pc := c.pc + 1,
                    data := c.data.set d (c.data.mem (c.data.regs a)),
                    time := c.time + 1,
                    touched := insert (c.data.regs a) c.touched })
    (by omega) rfl
    (fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact Or.inl hAddr
      · exact Or.inr hx')
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hT])
    (DetSteps.refl _)

private theorem detStep_store_s {r w : ℕ} (maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r}
    {a s : Fin r} (hp : p[c.pc]? = some (.store a s))
    (hAddr : c.data.regs a < 2 ^ w) (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c
      { c with pc := c.pc + 1,
               data := ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩,
               time := c.time + 1,
               touched := insert (c.data.regs a) c.touched } :=
  DetSteps.step
    (c₁ := { c with pc := c.pc + 1,
                    data := ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩,
                    time := c.time + 1,
                    touched := insert (c.data.regs a) c.touched })
    (by omega) rfl
    (fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact Or.inl hAddr
      · exact Or.inr hx')
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hT])
    (DetSteps.refl _)

private theorem detStep_jump_s {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r}
    {tgt : ℕ} (hp : p[c.pc]? = some (.jump tgt)) (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c { c with pc := tgt, time := c.time + 1 } :=
  DetSteps.step (c₁ := { c with pc := tgt, time := c.time + 1 })
    (by omega) rfl (fun _ h => Or.inr h)
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hT])
    (DetSteps.refl _)

private theorem detStep_branch_lt_s {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r}
    {i j : Fin r} {tgt : ℕ} (hp : p[c.pc]? = some (.branch (.lt i j) tgt))
    (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c
      { c with pc := if decide (c.data.regs i < c.data.regs j) then tgt else c.pc + 1,
               time := c.time + 1 } :=
  DetSteps.step
    (c₁ := { c with pc := if decide (c.data.regs i < c.data.regs j) then tgt else c.pc + 1,
                    time := c.time + 1 })
    (by omega) rfl (fun _ h => Or.inr h)
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hT])
    (DetSteps.refl _)

private theorem detStep_branch_eq_s {r : ℕ} (w maxTime : ℕ) {p : RAMProgram r} {c : RAMCfg r}
    {i j : Fin r} {tgt : ℕ} (hp : p[c.pc]? = some (.branch (.eq i j) tgt))
    (hT : c.time + 1 ≤ maxTime) :
    DetSteps w maxTime p 1 c
      { c with pc := if decide (c.data.regs i = c.data.regs j) then tgt else c.pc + 1,
               time := c.time + 1 } :=
  DetSteps.step
    (c₁ := { c with pc := if decide (c.data.regs i = c.data.regs j) then tgt else c.pc + 1,
                    time := c.time + 1 })
    (by omega) rfl (fun _ h => Or.inr h)
    (fun _ _ _ _ h => by rw [hp] at h; cases h)
    (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, hT])
    (DetSteps.refl _)

private theorem update_castReg16_apply_s {r_R r_A : ℕ}
    (f : Fin (linkRegs r_R (r_A + 16)) → ℕ) (dst rg : Fin (linkRegs r_R r_A)) (v : ℕ) :
    Function.update f (castReg16 dst) v (castReg16 rg) =
      if rg = dst then v else f (castReg16 rg) := by
  by_cases h : rg = dst
  · subst h; simp
  · simp [Function.update_of_ne (fun heq => h (castReg16_injective heq)), h]

private theorem set_castReg16_regs_s {r_R r_A : ℕ}
    (dt : RAMData (linkRegs r_R (r_A + 16))) (dt₀ : RAMData (linkRegs r_R r_A))
    (dst rg : Fin (linkRegs r_R r_A)) (v : ℕ)
    (hR : ∀ r, dt.regs (castReg16 r) = dt₀.regs r) :
    (dt.set (castReg16 dst) v).regs (castReg16 rg) = (dt₀.set dst v).regs rg := by
  dsimp only [RAMData.set]
  rw [update_castReg16_apply_s, Function.update_apply, hR]

private def decodeBoolOpt_s {α : Type} (o : Option (List Bool × α)) : Bool :=
  match o with
  | some (out, _) => decodeOrDefault false out
  | none => false

private theorem evalOracleRAM_eq_map_ramRunWithin_s {ι : Type} {spec : OracleSpec ι}
    {In : Type} [BitCodec In] [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {x : In} {c₀ : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀) :
    evalOracleRAM (spec := spec) w RAMMacros.none p false T x =
      decodeBoolOpt_s <$> ramRunWithin (spec := spec) w RAMMacros.none p T T c₀ := by
  unfold evalOracleRAM ramRunPhase
  rw [hLoad, map_eq_bind_pure_comp]
  refine bind_congr fun o => ?_
  cases o with
  | none => simp [decodeBoolOpt_s]
  | some oc =>
      dsimp only [Function.comp, decodeBoolOpt_s, decodeOrDefault]
      cases BitCodec.decode (α := Bool) oc.1 <;> simp

private theorem ramDataFits_of_stepWithin_shim {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hFits : RAMDataFits w c.data)
    (hMem : RAMStep.next c' ∈
      support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    RAMDataFits w c'.data := by
  unfold ramStepWithin at hMem
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hMem
  · rw [hp] at hMem; dsimp only at hMem
    split_ifs at hMem with hPre
    · rw [mem_support_bind_iff] at hMem
      obtain ⟨st, hst, hPost⟩ := hMem
      cases st with
      | fault => simp at hPost
      | halt _ _ => dsimp only at hPost; split_ifs at hPost <;> simp at hPost
      | next c₁ =>
          dsimp only at hPost; split_ifs at hPost with hT
          · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hPost
            subst hPost; exact (ramDataFits_ramStep hFits hst).1 _ rfl
          · simp at hPost
    · simp at hMem

private theorem pc_lt_of_halts_s {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S fuel : ℕ} {ansB : spec.Domain → ℕ} {p : RAMProgram r}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} {c : RAMCfg r}
    (h : ramRunHaltsAt spec w p maxTime Q S ansB memOK post (fuel + 1) c) :
    c.pc < p.length ∧ RAMStep.fault ∉ supportAnsAt (spec := spec) ansB
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := by
  have hNF : RAMStep.fault ∉ supportAnsAt (spec := spec) ansB
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c) := fun hf =>
    h.2.2.2.2.2 .fault hf
  refine ⟨?_, hNF⟩
  by_contra hge
  have hNone : p[c.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
  apply hNF; unfold ramStepWithin; rw [hNone]; simp [supportAnsAt]

private theorem ite_true_of {P : Prop} [Decidable P] {α : Type} {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left h

private theorem ite_false_of {P : Prop} [Decidable P] {α : Type} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right h

private theorem gReg_ne_sysReg {r_A u k : ℕ} (hu : u < 16) (hk : k < 22) :
    gReg (r_A := r_A) u hu ≠ sysReg (r_R := rChain) (r_A := r_A + 16) k hk :=
  (castReg16_ne_gReg (sysReg (r_R := rChain) (r_A := r_A) k hk) hu).symm

private theorem sysReg_ne_gReg {r_A k u : ℕ} (hk : k < 22) (hu : u < 16) :
    sysReg (r_R := rChain) (r_A := r_A + 16) k hk ≠ gReg (r_A := r_A) u hu :=
  castReg16_ne_gReg (sysReg (r_R := rChain) (r_A := r_A) k hk) hu

private theorem capReg_ne_gReg {r_A u : ℕ} (c : Fin 4) (hu : u < 16) :
    capReg (r_R := rChain) (r_A := r_A + 16) c ≠ gReg (r_A := r_A) u hu := by
  intro h; have hv := congrArg Fin.val h
  rcases c with ⟨c, hc⟩
  match c, hc with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp [capReg, sysReg, gReg, Link.NativePhaseReloc.fA, linkRegs, rChain] at hv; omega

private theorem next_pc_data_of_nonquery_s {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr)
    (hNonQ : ∀ p' l' o' n', instr ≠ .query p' l' o' n')
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    c'.pc = c.pc + 1 ∨
    (∃ t, instr = .jump t ∧ c'.pc = t) ∨
    (∃ cnd t, instr = .branch cnd t ∧ (c'.pc = t ∨ c'.pc = c.pc + 1)) := by
  have postNext : ∀ (st : RAMStep r),
      RAMStep.next c' ∈ support (match st with
        | .next d => if d.time ≤ maxTime then
            (pure (.next d) : OracleComp (unifSpec + spec) (RAMStep r)) else pure .fault
        | .halt out d => if d.time ≤ maxTime then pure (.halt out d) else pure .fault
        | .fault => pure .fault) →
      st = .next c' := by
    rintro (d | ⟨out, d⟩ | _) h
    · dsimp only at h; split_ifs at h <;> simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at h
      exact h.symm
    · dsimp only at h; split_ifs at h <;> simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at h
    · simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at h
  unfold ramStepWithin at hst; rw [hp] at hst; dsimp only at hst
  by_cases hPre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ maxTime
  · rw [ite_true_of hPre] at hst
    obtain ⟨st, hstStep, hstPost⟩ := (mem_support_bind_iff _ _ _).1 hst
    obtain rfl := postNext st hstPost
    unfold ramStep at hstStep; rw [hp] at hstStep
    cases instr with
    | query p' l' o' n' => exact False.elim (hNonQ p' l' o' n' rfl)
    | «macro» _ _ _ _ _ => simp [RAMMacros.none] at hstStep
    | halt _ _ =>
        dsimp only at hstStep
        split_ifs at hstStep <;> simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at hstStep
    | const _ _ | bin _ _ _ _ =>
        dsimp only at hstStep
        split_ifs at hstStep <;>
          simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq, reduceCtorEq] at hstStep
        subst hstStep; exact Or.inl rfl
    | copy _ _ | load _ _ | store _ _ =>
        dsimp only at hstStep
        simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hstStep
        subst hstStep; exact Or.inl rfl
    | jump t =>
        dsimp only at hstStep
        simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hstStep
        subst hstStep; exact Or.inr (Or.inl ⟨t, rfl, rfl⟩)
    | branch cnd t =>
        dsimp only at hstStep
        simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hstStep
        subst hstStep; refine Or.inr (Or.inr ⟨cnd, t, rfl, ?_⟩); split_ifs <;> simp
    | rand _ _ =>
        dsimp only at hstStep
        obtain ⟨v, _, hv⟩ := (mem_support_bind_iff _ _ _).1 hstStep
        split_ifs at hv <;>
          simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq, reduceCtorEq] at hv
        subst hv; exact Or.inl rfl
  · rw [ite_false_of hPre] at hst
    simp only [support_pure, Set.mem_singleton_iff, reduceCtorEq] at hst

private theorem abortHaltCode_exec_lt_pow_s {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime abortPC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p abortPC (abortHaltCode w slotWords))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = abortPC) (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (hTch : ∀ a ∈ c.touched, a < 2 ^ w) (hTime : c.time + 4 ≤ maxTime) :
    ∃ c_end : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = pure (some ([false], c_end)) ∧
      c_end.time ≤ c.time + 4 ∧ c_end.queries = c.queries ∧
      (∀ a ∈ c_end.touched, a < 2 ^ w) ∧
      BitCodec.decode (α := Bool) ([false] : List Bool) = some (false, []) := by
  subst hpc
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit; have hSlotLo := G_geom.hSlot_lo
  have hBankPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hBoolEnd : topBoolSlot w slotWords + 1 ≤ 15 * bankSz w := by unfold topBoolSlot slotBase; omega
  have hFitBool : Fits w (topBoolSlot w slotWords) := by unfold Fits; omega
  have hFitEnd1 : Fits w (topBoolSlot w slotWords + 1) := by unfold Fits; omega
  have hWf1 : wordsFor w 1 = 1 := by
    unfold wordsFor; simp [show w ≠ 0 by omega, Nat.div_self hw0]
  have s1 := detStep_const_s maxTime (c := c) (hProg 0 (by simp)) hFitBool (by omega)
  let c₁ := { c with pc := c.pc + 1, data := c.data.set regAPtr (topBoolSlot w slotWords), time := c.time + 1 }
  have hAP1 : c₁.data.regs regAPtr = topBoolSlot w slotWords := by simp [c₁, RAMData.set]
  have hZ1 : c₁.data.regs regZero = 0 := by
    simp [c₁, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regAPtr), hZero]
  have s2 := detStep_store_s maxTime (c := c₁) (hProg 1 (by simp)) (by rw [hAP1]; exact hFitBool) (by dsimp [c₁]; omega)
  let c₂ := { c₁ with pc := c₁.pc + 1,
                      data := ⟨c₁.data.regs, Function.update c₁.data.mem (c₁.data.regs regAPtr) (c₁.data.regs regZero)⟩,
                      time := c₁.time + 1, touched := insert (c₁.data.regs regAPtr) c₁.touched }
  have hC2AP : c₂.data.regs regAPtr = topBoolSlot w slotWords := hAP1
  have hC2O : c₂.data.regs regOne = 1 := by
    simp [c₂, c₁, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regAPtr), hOne]
  let out := unpackWords w c₂.data.mem (topBoolSlot w slotWords) 1
  let c_end := RAMCfg.mk c₂.pc c₂.data (c₂.time + 1 + 1) c₂.queries
    (c₂.touched ∪ Finset.Ico (topBoolSlot w slotWords) (topBoolSlot w slotWords + 1))
  have hs3 : ramExec (spec := spec) w p maxTime c₂ = pure (some (out, c_end)) := by
    have ht24 : c₂.time + (1 + 1) ≤ maxTime := by dsimp [c₂, c₁]; omega
    rw [ramExec_step w p maxTime c₂ (by dsimp [c₂, c₁]; omega)]
    have hp3 : p[c₂.pc]? = some (.halt regAPtr regOne) := by
      dsimp [c₂, c₁]; rw [Nat.add_assoc]; exact hProg 2 (by simp)
    unfold ramStepWithin ramStep
    simp only [hp3, ramInstrPreCost, hC2AP, hC2O, hWf1, ht24, hFitEnd1, ↓reduceIte, pure_bind]
    rfl
  have hOutEq : out = [false] := by
    have hWriteEq : c₂.data.mem = writeWords c.data.mem (topBoolSlot w slotWords) (packBits w [false]) := by
      rw [packBits_singleton_bool hw0 false]
      funext x
      dsimp only [c₂]; rw [hAP1, hZ1]; dsimp only [c₁, RAMData.set]
      by_cases hx : x = topBoolSlot w slotWords
      · subst hx; simp [writeWords]
      · rw [Function.update_of_ne hx, writeWords_out _ _ _ x (by simp; omega)]
    dsimp [out]; rw [hWriteEq]; exact unpackWords_writeWords_packBits hw0 _ _ [false]
  have hTcEnd : ∀ a ∈ c_end.touched, a < 2 ^ w := by
    intro a ha; dsimp only [c_end, c₂] at ha; rw [hAP1] at ha; dsimp only [c₁] at ha
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha
    rcases ha with (rfl | ha0) | ⟨_, haHi⟩
    · exact hFitBool
    · exact hTch a ha0
    · unfold Fits at hFitEnd1; omega
  exact ⟨c_end, (DetSteps.ramExec_eq (s1.trans s2)).trans (by rwa [hOutEq] at hs3),
    by dsimp [c_end, c₂, c₁]; omega, rfl, hTcEnd, rfl⟩

private theorem abortHaltCode_runWithin_false {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords T₀ Q₀ S abortPC fuel : ℕ} {ansB : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot (linkRegs rChain r_A) → Prop}
    {p₀ : RAMProgram (linkRegs rChain r_A)} (G_geom : BankGeom w slotWords)
    (hProg : ProgAt p₀ abortPC (abortHaltCode w slotWords))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = abortPC) (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (hHalts : ramRunHaltsAt spec w p₀ T₀ Q₀ S ansB memOK post fuel c) :
    decodeBoolOpt_s <$> ramRunWithin (spec := spec) w RAMMacros.none p₀ T₀ fuel c = pure false := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hPow := G_geom.pow_eq; have hSF := G_geom.hSlot_fit; have hSlotLo := G_geom.hSlot_lo
  have hBankPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  have hFitBool : Fits w (topBoolSlot w slotWords) := by unfold Fits topBoolSlot slotBase; omega
  have hFitEnd1 : Fits w (topBoolSlot w slotWords + 1) := by unfold Fits topBoolSlot slotBase; omega
  have hWf1 : wordsFor w 1 = 1 := by unfold wordsFor; simp [show w ≠ 0 by omega, Nat.div_self hw0]
  cases fuel with
  | zero => exact False.elim hHalts
  | succ f1 =>
      obtain ⟨_, hNF0⟩ := pc_lt_of_halts_s hHalts
      have hp0 : p₀[c.pc]? = some (.const regAPtr (topBoolSlot w slotWords)) := by rw [hpc]; exact hProg 0 (by simp)
      have hT0 : c.time + 1 ≤ T₀ := by
        by_contra h1; apply hNF0; dsimp [supportAnsAt]; unfold ramStepWithin; rw [hp0]; simp [ramInstrPreCost, h1]
      let c₁ := { c with pc := c.pc + 1, data := c.data.set regAPtr (topBoolSlot w slotWords), time := c.time + 1 }
      have hSt0 : ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c = pure (.next c₁) := by
        unfold ramStepWithin ramStep; simp [hp0, ramInstrPreCost, hT0, hFitBool, c₁]
      have hH1 := hHalts.2.2.2.2.2 (.next c₁) (by dsimp [supportAnsAt]; rw [hSt0]; simp)
      cases f1 with
      | zero => exact False.elim hH1
      | succ f2 =>
          obtain ⟨_, hNF1⟩ := pc_lt_of_halts_s hH1
          have hp1 : p₀[c₁.pc]? = some (.store regAPtr regZero) := by dsimp [c₁]; rw [hpc]; exact hProg 1 (by simp)
          have hT1 : c₁.time + 1 ≤ T₀ := by
            by_contra h1; apply hNF1; dsimp [supportAnsAt]; unfold ramStepWithin; rw [hp1]; simp [ramInstrPreCost, h1]
          have hAP1 : c₁.data.regs regAPtr = topBoolSlot w slotWords := by simp [c₁, RAMData.set]
          have hZ1 : c₁.data.regs regZero = 0 := by
            simp [c₁, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regAPtr), hZero]
          let c₂ := { c₁ with pc := c₁.pc + 1,
                              data := ⟨c₁.data.regs, Function.update c₁.data.mem (topBoolSlot w slotWords) 0⟩,
                              time := c₁.time + 1, touched := insert (topBoolSlot w slotWords) c₁.touched }
          have hSt1 : ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c₁ = pure (.next c₂) := by
            unfold ramStepWithin ramStep; simp [hp1, ramInstrPreCost, hT1, hAP1, hZ1, c₂]
          have hH2 := hH1.2.2.2.2.2 (.next c₂) (by dsimp [supportAnsAt]; rw [hSt1]; simp)
          cases f2 with
          | zero => exact False.elim hH2
          | succ f3 =>
              obtain ⟨_, hNF2⟩ := pc_lt_of_halts_s hH2
              have hp2 : p₀[c₂.pc]? = some (.halt regAPtr regOne) := by
                dsimp [c₂, c₁]; rw [hpc, Nat.add_assoc]; exact hProg 2 (by simp)
              have hC2AP : c₂.data.regs regAPtr = topBoolSlot w slotWords := hAP1
              have hC2O : c₂.data.regs regOne = 1 := by
                simp [c₂, c₁, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regAPtr), hOne]
              have hT2 : c₂.time + (1 + 1) ≤ T₀ := by
                by_contra h1; apply hNF2; dsimp [supportAnsAt]; unfold ramStepWithin
                rw [hp2]; simp [ramInstrPreCost, hC2O, hWf1, h1]
              let out := unpackWords w c₂.data.mem (topBoolSlot w slotWords) 1
              have hOutEq : out = [false] := by
                have hWriteEq : c₂.data.mem = writeWords c.data.mem (topBoolSlot w slotWords) (packBits w [false]) := by
                  rw [packBits_singleton_bool hw0 false]
                  funext x; by_cases hx : x = topBoolSlot w slotWords
                  · subst hx; simp [c₂, c₁, writeWords]
                  · dsimp [c₂, c₁]; rw [Function.update_of_ne hx, writeWords_out _ _ _ x (by simp; omega)]
                dsimp [out]; rw [hWriteEq]; exact unpackWords_writeWords_packBits hw0 _ _ [false]
              have hSt2 : ramStepWithin (spec := spec) w RAMMacros.none T₀ p₀ c₂ =
                  pure (.halt out (RAMCfg.mk c₂.pc c₂.data (c₂.time + 1 + 1) c₂.queries
                    (c₂.touched ∪ Finset.Ico (topBoolSlot w slotWords) (topBoolSlot w slotWords + 1)))) := by
                unfold ramStepWithin ramStep
                simp only [hp2, ramInstrPreCost, hC2AP, hC2O, hWf1, hT2, hFitEnd1, ↓reduceIte, pure_bind]
                rfl
              simp only [ramRunWithin, hSt0, hSt1, hSt2, pure_bind, hOutEq]
              rfl

private theorem writeWords_zero_cons (m : ℕ → ℕ) (o : ℕ) (ws : List ℕ) :
    Function.update (writeWords m (o + 1) ws) o 0 = writeWords m o (0 :: ws) := by
  funext x
  by_cases hxo : x = o
  · subst hxo; simp [writeWords]
  · rw [Function.update_of_ne hxo]
    by_cases hIn : o + 1 ≤ x ∧ x < o + 1 + ws.length
    · have h1 : x = (o + 1) + (x - (o + 1)) := by omega
      have h2 : x = o + (x - o) := by omega
      have hSub : x - o = (x - (o + 1)) + 1 := by omega
      conv_lhs => rw [h1, writeWords_in m (o + 1) ws (x - (o + 1)) (by omega)]
      conv_rhs => rw [h2, writeWords_in m o (0 :: ws) (x - o) (by simp; omega)]
      simp [hSub]
    · rw [writeWords_out m (o + 1) ws x (by omega),
        writeWords_out m o (0 :: ws) x (by simp; omega)]

/-- `13`-step deterministic trace of `9 → L → hybPreCheckCode (L+0..L+11) → 10` on a prefix query
(`mem[a] = 0`, `capReg 0 > 0`). -/
private theorem hybPreCheck_pref_detSteps {r_A w L abortPC maxTime : ℕ}
    {p' : RAMProgram (linkRegs rChain (r_A + 16))}
    (hw64 : 64 ≤ w) (hP9 : p'[9]? = some (.jump L))
    (hPre : ProgAt p' L (hybPreCheckCode (r_A := r_A) w L abortPC))
    (d : RAMCfg (linkRegs rChain (r_A + 16)))
    (hpc : d.pc = 9)
    (hZero : d.data.regs regZero = 0) (hOne : d.data.regs regOne = 1)
    (hMemA : d.data.mem (d.data.regs regTmp1) = 0)
    (hCap0Pos : 0 < d.data.regs (capReg 0))
    (hFitA : Fits w (d.data.regs regTmp1))
    (hFitA1 : Fits w (d.data.regs regTmp1 + 1))
    (hFitN : Fits w (d.data.regs regALen))
    (hFitO1 : Fits w (d.data.regs regTmp2 + 1))
    (hTime : d.time + 13 ≤ maxTime) :
    let a := d.data.regs regTmp1
    let n := d.data.regs regALen
    let o := d.data.regs regTmp2
    ∃ d₁ : RAMCfg (linkRegs rChain (r_A + 16)),
      DetSteps w maxTime p' 13 d d₁ ∧
      d₁.pc = 10 ∧ d₁.time = d.time + 13 ∧ d₁.queries = d.queries ∧
      d₁.data.mem = d.data.mem ∧
      d₁.touched = insert a d.touched ∧
      d₁.data.regs rHybFlag = 1 ∧
      d₁.data.regs rHybSavePtr = a ∧ d₁.data.regs rHybSaveLen = n ∧
      d₁.data.regs rHybSaveOut = o ∧ d₁.data.regs rGW = w ∧
      d₁.data.regs regTmp1 = a + 1 ∧ d₁.data.regs regALen = n - w ∧
      d₁.data.regs regTmp2 = o + 1 ∧
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ≠ regTmp1 → rg ≠ regALen → rg ≠ regTmp2 →
          d₁.data.regs (castReg16 rg) = d.data.regs (castReg16 rg)) := by
  intro a n o
  have hFit1 : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  have hFitW : Fits w w := Nat.lt_two_pow_self
  have hFitSub : Fits w (n - w) := lt_of_le_of_lt (Nat.sub_le n w) hFitN
  have s0 := detStep_jump_s w maxTime (c := d) (by rw [hpc]; exact hP9) (by omega)
  let c1 := { d with pc := L, time := d.time + 1 }
  have s1 := detStep_load_s maxTime (c := c1) (by simpa [c1, hybPreCheckCode] using hPre 0 (by simp))
    hFitA (by dsimp [c1]; omega)
  let c2 := { c1 with pc := L + 1, data := c1.data.set rGWord (c1.data.mem a),
                      time := c1.time + 1, touched := insert a c1.touched }
  have hZ2 : c2.data.regs regZero = 0 := by
    simp [c2, c1, RAMData.set, regZero, rGWord, sysReg_ne_gReg, hZero]
  have hW2 : c2.data.regs rGWord = 0 := by simp [c2, c1, RAMData.set, a, hMemA]
  have s2 := detStep_branch_lt_s w maxTime (c := c2)
    (by simpa [c2, hybPreCheckCode] using hPre 1 (by simp)) (by dsimp [c2, c1]; omega)
  simp only [hZ2, hW2, show ¬ (0 < 0) by decide, decide_false, Bool.false_eq_true, ↓reduceIte] at s2
  let c3 := { c2 with pc := L + 2, time := c2.time + 1 }
  have hZ3 : c3.data.regs regZero = 0 := hZ2
  have hC03 : c3.data.regs (capReg 0) = d.data.regs (capReg 0) := by
    simp [c3, c2, c1, RAMData.set, rGWord, capReg_ne_gReg]
  have s3 := detStep_branch_eq_s w maxTime (c := c3)
    (by simpa [c3, hybPreCheckCode] using hPre 2 (by simp)) (by dsimp [c3, c2, c1]; omega)
  simp only [hC03, hZ3, show ¬ (d.data.regs (capReg 0) = 0) by omega, decide_false,
    Bool.false_eq_true, ↓reduceIte] at s3
  let c4 := { c3 with pc := L + 3, time := c3.time + 1 }
  have s4 := detStep_const_s maxTime (c := c4)
    (by simpa [c4, hybPreCheckCode] using hPre 3 (by simp)) hFit1 (by dsimp [c4, c3, c2, c1]; omega)
  let c5 := { c4 with pc := L + 4, data := c4.data.set rHybFlag 1, time := c4.time + 1 }
  have s5 := detStep_copy_s w maxTime (c := c5)
    (by simpa [c5, hybPreCheckCode] using hPre 4 (by simp)) (by dsimp [c5, c4, c3, c2, c1]; omega)
  let c6 := { c5 with pc := L + 5, data := c5.data.set rHybSavePtr (c5.data.regs regTmp1), time := c5.time + 1 }
  have s6 := detStep_copy_s w maxTime (c := c6)
    (by simpa [c6, hybPreCheckCode] using hPre 5 (by simp)) (by dsimp [c6, c5, c4, c3, c2, c1]; omega)
  let c7 := { c6 with pc := L + 6, data := c6.data.set rHybSaveLen (c6.data.regs regALen), time := c6.time + 1 }
  have s7 := detStep_copy_s w maxTime (c := c7)
    (by simpa [c7, hybPreCheckCode] using hPre 6 (by simp)) (by dsimp [c7, c6, c5, c4, c3, c2, c1]; omega)
  let c8 := { c7 with pc := L + 7, data := c7.data.set rHybSaveOut (c7.data.regs regTmp2), time := c7.time + 1 }
  have s8 := detStep_const_s maxTime (c := c8)
    (by simpa [c8, hybPreCheckCode] using hPre 7 (by simp)) hFitW (by dsimp [c8, c7, c6, c5, c4, c3, c2, c1]; omega)
  let c9 := { c8 with pc := L + 8, data := c8.data.set rGW w, time := c8.time + 1 }
  have hCast9 : ∀ rg : Fin (linkRegs rChain r_A), c9.data.regs (castReg16 rg) = d.data.regs (castReg16 rg) :=
    fun rg => by
      simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, RAMData.set, rHybFlag, rHybSavePtr, rHybSaveLen,
        rHybSaveOut, rGW, rGWord, castReg16_ne_gReg]
  have hA9 : c9.data.regs regTmp1 = a := hCast9 regTmp1
  have hN9 : c9.data.regs regALen = n := hCast9 regALen
  have hO9 : c9.data.regs regTmp2 = o := hCast9 regTmp2
  have h19 : c9.data.regs regOne = 1 := (hCast9 regOne).trans hOne
  have s9 := detStep_bin_s maxTime (c := c9)
    (by simpa [c9, hybPreCheckCode] using hPre 8 (by simp))
    (by rw [MainSecurity.RAMBinOp.eval, hA9, h19]; exact hFitA1)
    (by dsimp [c9, c8, c7, c6, c5, c4, c3, c2, c1]; omega)
  let c10 := { c9 with pc := L + 9, data := c9.data.set regTmp1 (a + 1), time := c9.time + 1 }
  have hN10 : c10.data.regs regALen = n := by
    simp [c10, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regTmp1), hN9]
  have hW10 : c10.data.regs rGW = w := by
    have hNe : (rGW (r_A := r_A)) ≠ regTmp1 := gReg_ne_sysReg _ _
    simp [c10, c9, RAMData.set, Function.update_of_ne hNe]
  have s10 := detStep_bin_s maxTime (c := c10)
    (by simpa [c10, hybPreCheckCode] using hPre 9 (by simp))
    (by rw [MainSecurity.RAMBinOp.eval, hN10, hW10]; exact hFitSub)
    (by dsimp [c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]; omega)
  let c11 := { c10 with pc := L + 10, data := c10.data.set regALen (n - w), time := c10.time + 1 }
  have hO11 : c11.data.regs regTmp2 = o := by
    simp [c11, c10, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regTmp2 ≠ regALen),
      Function.update_of_ne (sysReg_ne (by decide) : regTmp2 ≠ regTmp1), hO9]
  have h111 : c11.data.regs regOne = 1 := by
    simp [c11, c10, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regALen),
      Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1), h19]
  have s11 := detStep_bin_s maxTime (c := c11)
    (by simpa [c11, hybPreCheckCode] using hPre 10 (by simp))
    (by rw [MainSecurity.RAMBinOp.eval, hO11, h111]; exact hFitO1)
    (by dsimp [c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]; omega)
  let c12 := { c11 with pc := L + 11, data := c11.data.set regTmp2 (o + 1), time := c11.time + 1 }
  have s12 := detStep_jump_s w maxTime (c := c12)
    (by simpa [c12, hybPreCheckCode] using hPre 11 (by simp))
    (by dsimp [c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]; omega)
  let d₁ := { c12 with pc := 10, time := c12.time + 1 }
  have hSteps : DetSteps w maxTime p' 13 d d₁ := by
    have s9' : DetSteps w maxTime p' 1 c9 c10 := by simpa [c10, MainSecurity.RAMBinOp.eval, hA9, h19] using s9
    have s10' : DetSteps w maxTime p' 1 c10 c11 := by simpa [c11, MainSecurity.RAMBinOp.eval, hN10, hW10] using s10
    have s11' : DetSteps w maxTime p' 1 c11 c12 := by simpa [c12, MainSecurity.RAMBinOp.eval, hO11, h111] using s11
    exact s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans
      (s7.trans (s8.trans (s9'.trans (s10'.trans (s11'.trans s12)))))))))))
  refine ⟨d₁, hSteps, rfl, rfl,
    rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [d₁, c12, c11, c10, c9, c8, c7, c6, c5, RAMData.set, rHybFlag, rHybSavePtr, rHybSaveLen,
      rHybSaveOut, rGW, regTmp1, regALen, regTmp2, gReg_ne_sysReg, gReg_ne_gReg]
  · simp [d₁, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, RAMData.set, rHybFlag, rHybSavePtr,
      rHybSaveLen, rHybSaveOut, rGW, rGWord, regTmp1, regALen, regTmp2, gReg_ne_sysReg, sysReg_ne_gReg,
      gReg_ne_gReg, a]
  · simp [d₁, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, RAMData.set, rHybFlag, rHybSavePtr,
      rHybSaveLen, rHybSaveOut, rGW, rGWord, regTmp1, regALen, regTmp2, gReg_ne_sysReg, sysReg_ne_gReg,
      gReg_ne_gReg, n]
  · simp [d₁, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, RAMData.set, rHybFlag, rHybSavePtr,
      rHybSaveLen, rHybSaveOut, rGW, rGWord, regTmp1, regALen, regTmp2, gReg_ne_sysReg, sysReg_ne_gReg,
      gReg_ne_gReg, o]
  · simp [d₁, c12, c11, c10, c9, RAMData.set, rGW, regTmp1, regALen, regTmp2, gReg_ne_sysReg]
  · simp [d₁, c12, c11, c10, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regTmp2),
      Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regALen)]
  · simp [d₁, c12, c11, RAMData.set,
      Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regTmp2)]
  · simp [d₁, c12, RAMData.set]
  · intro rg h1 h2 h3
    have hNe1 : castReg16 rg ≠ regTmp1 := fun h => h1 (castReg16_injective h)
    have hNe2 : castReg16 rg ≠ regALen := fun h => h2 (castReg16_injective h)
    have hNe3 : castReg16 rg ≠ regTmp2 := fun h => h3 (castReg16_injective h)
    simp [d₁, c12, c11, c10, RAMData.set, Function.update_of_ne hNe1, Function.update_of_ne hNe2,
      Function.update_of_ne hNe3, hCast9 rg]

/-- `5`-step deterministic trace of `9 → L → L+1 → L+12 → L+13 → 10` on any non-prefix query
(`0 < mem[a]`). -/
private theorem hybPreCheck_nonpref_detSteps {r_A w L abortPC maxTime : ℕ}
    {p' : RAMProgram (linkRegs rChain (r_A + 16))}
    (hP9 : p'[9]? = some (.jump L))
    (hPre : ProgAt p' L (hybPreCheckCode (r_A := r_A) w L abortPC))
    (d : RAMCfg (linkRegs rChain (r_A + 16)))
    (hpc : d.pc = 9) (hZero : d.data.regs regZero = 0)
    (hMemPos : 0 < d.data.mem (d.data.regs regTmp1))
    (hFitA : Fits w (d.data.regs regTmp1))
    (hTime : d.time + 5 ≤ maxTime) :
    ∃ d₁ : RAMCfg (linkRegs rChain (r_A + 16)),
      DetSteps w maxTime p' 5 d d₁ ∧
      d₁.pc = 10 ∧ d₁.time = d.time + 5 ∧ d₁.queries = d.queries ∧
      d₁.data.mem = d.data.mem ∧
      d₁.touched = insert (d.data.regs regTmp1) d.touched ∧
      d₁.data.regs rHybFlag = 0 ∧
      (∀ rg : Fin (linkRegs rChain r_A), d₁.data.regs (castReg16 rg) = d.data.regs (castReg16 rg)) := by
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have s0 := detStep_jump_s w maxTime (c := d) (by rw [hpc]; exact hP9) (by omega)
  let c1 := { d with pc := L, time := d.time + 1 }
  have s1 := detStep_load_s maxTime (c := c1) (by simpa [c1, hybPreCheckCode] using hPre 0 (by simp))
    hFitA (by dsimp [c1]; omega)
  let c2 := { c1 with pc := L + 1, data := c1.data.set rGWord (c1.data.mem (d.data.regs regTmp1)),
                      time := c1.time + 1, touched := insert (d.data.regs regTmp1) c1.touched }
  have hZ2 : c2.data.regs regZero = 0 := by
    simp [c2, c1, RAMData.set, regZero, rGWord, sysReg_ne_gReg, hZero]
  have hW2 : c2.data.regs rGWord = d.data.mem (d.data.regs regTmp1) := by simp [c2, c1, RAMData.set]
  have s2 := detStep_branch_lt_s w maxTime (c := c2)
    (by simpa [c2, hybPreCheckCode] using hPre 1 (by simp)) (by dsimp [c2, c1]; omega)
  simp only [hZ2, hW2, hMemPos, decide_true, ↓reduceIte] at s2
  let c3 := { c2 with pc := L + 12, time := c2.time + 1 }
  have s3 := detStep_const_s maxTime (c := c3)
    (by simpa [c3, hybPreCheckCode] using hPre 12 (by simp)) hFit0 (by dsimp [c3, c2, c1]; omega)
  let c4 := { c3 with pc := L + 13, data := c3.data.set rHybFlag 0, time := c3.time + 1 }
  have s4 := detStep_jump_s w maxTime (c := c4)
    (by simpa [c4, hybPreCheckCode] using hPre 13 (by simp)) (by dsimp [c4, c3, c2, c1]; omega)
  let d₁ := { c4 with pc := 10, time := c4.time + 1 }
  refine ⟨d₁, s0.trans (s1.trans (s2.trans (s3.trans s4))), rfl,
    rfl, rfl, rfl, rfl, by simp [d₁, c4, RAMData.set], fun rg => by
      simp [d₁, c4, c3, c2, c1, RAMData.set, rHybFlag, rGWord, castReg16_ne_gReg]⟩

/-- `4`-step deterministic trace of `9 → L → L+1 → L+2 → abortPC` when `mem[a] = 0 ∧ capReg 0 = 0`. -/
private theorem hybPreCheck_abort0_detSteps {r_A w L abortPC maxTime : ℕ}
    {p' : RAMProgram (linkRegs rChain (r_A + 16))}
    (hP9 : p'[9]? = some (.jump L))
    (hPre : ProgAt p' L (hybPreCheckCode (r_A := r_A) w L abortPC))
    (d : RAMCfg (linkRegs rChain (r_A + 16)))
    (hpc : d.pc = 9) (hZero : d.data.regs regZero = 0)
    (hMemA : d.data.mem (d.data.regs regTmp1) = 0)
    (hCap0 : d.data.regs (capReg 0) = 0)
    (hFitA : Fits w (d.data.regs regTmp1))
    (hTime : d.time + 4 ≤ maxTime) :
    ∃ d₁ : RAMCfg (linkRegs rChain (r_A + 16)),
      DetSteps w maxTime p' 4 d d₁ ∧
      d₁.pc = abortPC ∧ d₁.time = d.time + 4 ∧ d₁.queries = d.queries ∧
      (∀ rg : Fin (linkRegs rChain r_A), d₁.data.regs (castReg16 rg) = d.data.regs (castReg16 rg)) := by
  have s0 := detStep_jump_s w maxTime (c := d) (by rw [hpc]; exact hP9) (by omega)
  let c1 := { d with pc := L, time := d.time + 1 }
  have s1 := detStep_load_s maxTime (c := c1) (by simpa [c1, hybPreCheckCode] using hPre 0 (by simp))
    hFitA (by dsimp [c1]; omega)
  let c2 := { c1 with pc := L + 1, data := c1.data.set rGWord (c1.data.mem (d.data.regs regTmp1)),
                      time := c1.time + 1, touched := insert (d.data.regs regTmp1) c1.touched }
  have hZ2 : c2.data.regs regZero = 0 := by
    simp [c2, c1, RAMData.set, regZero, rGWord, sysReg_ne_gReg, hZero]
  have hW2 : c2.data.regs rGWord = 0 := by simp [c2, c1, RAMData.set, hMemA]
  have s2 := detStep_branch_lt_s w maxTime (c := c2)
    (by simpa [c2, hybPreCheckCode] using hPre 1 (by simp)) (by dsimp [c2, c1]; omega)
  simp only [hZ2, hW2, show ¬ (0 < 0) by decide, decide_false, Bool.false_eq_true, ↓reduceIte] at s2
  let c3 := { c2 with pc := L + 2, time := c2.time + 1 }
  have hZ3 : c3.data.regs regZero = 0 := hZ2
  have hC03 : c3.data.regs (capReg 0) = 0 := by
    simp [c3, c2, c1, RAMData.set, rGWord, capReg_ne_gReg, hCap0]
  have s3 := detStep_branch_eq_s w maxTime (c := c3)
    (by simpa [c3, hybPreCheckCode] using hPre 2 (by simp)) (by dsimp [c3, c2, c1]; omega)
  simp only [hC03, hZ3, decide_true, ↓reduceIte] at s3
  let d₁ := { c3 with pc := abortPC, time := c3.time + 1 }
  refine ⟨d₁, s0.trans (s1.trans (s2.trans s3)), rfl, rfl, rfl, fun rg => by
    simp [d₁, c3, c2, c1, RAMData.set, rGWord, castReg16_ne_gReg]⟩

/-- Deterministic post-query restore + `mem[o] := 0` + `regOutLen += w` on a prefix query (`rHybFlag = 1`),
from `pc = class0JumpPC mode` to `pc = modeAfterDPC mode` in `1 + hybPostCheckLen mode` steps. -/
private theorem hybPostCheck_pref_detSteps {r_A w L guardPC maxTime : ℕ}
    {mode : CapMode} {p' : RAMProgram (linkRegs rChain (r_A + 16))}
    (hMode : mode = .one ∨ mode = .twoSum)
    (hPCls : p'[class0JumpPC mode]? = some (.jump (L + 14)))
    (hPost : ProgAt p' (L + 14) (hybPostCheckCode (r_A := r_A) mode guardPC))
    (d : RAMCfg (linkRegs rChain (r_A + 16)))
    (hpc : d.pc = class0JumpPC mode)
    (hZero : d.data.regs regZero = 0)
    (hFlag : d.data.regs rHybFlag = 1)
    (hGW : d.data.regs rGW = w)
    (hFitO : Fits w (d.data.regs rHybSaveOut))
    (hFitOutW : Fits w (d.data.regs regOutLen + w))
    (hTime : d.time + (1 + hybPostCheckLen mode) ≤ maxTime) :
    let a := d.data.regs rHybSavePtr
    let n := d.data.regs rHybSaveLen
    let o := d.data.regs rHybSaveOut
    let ol := d.data.regs regOutLen
    ∃ d₁ : RAMCfg (linkRegs rChain (r_A + 16)),
      DetSteps w maxTime p' (1 + hybPostCheckLen mode) d d₁ ∧
      d₁.pc = modeAfterDPC mode ∧ d₁.time = d.time + (1 + hybPostCheckLen mode) ∧
      d₁.queries = d.queries ∧
      d₁.data.mem = Function.update d.data.mem o 0 ∧
      d₁.data.regs regTmp1 = a ∧ d₁.data.regs regALen = n ∧ d₁.data.regs regTmp2 = o ∧
      d₁.data.regs regOutLen = ol + w ∧
      (mode = .twoSum → d₁.data.regs regCur = 0) ∧
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ≠ regTmp1 → rg ≠ regALen → rg ≠ regTmp2 → rg ≠ regOutLen →
        (mode = .twoSum → rg ≠ regCur) →
          d₁.data.regs (castReg16 rg) = d.data.regs (castReg16 rg)) := by
  intro a n o ol
  have sJ := detStep_jump_s w maxTime (c := d) (by rw [hpc]; exact hPCls)
    (by cases mode <;> (simp [hybPostCheckLen] at hTime; omega))
  let c0 := { d with pc := L + 14, time := d.time + 1 }
  rcases hMode with rfl | rfl
  · dsimp only [hybPostCheckLen] at hTime ⊢
    have s0 := detStep_branch_eq_s w maxTime (c := c0)
      (by simpa [c0, hybPostCheckCode] using hPost 0 (by simp [hybPostCheckLen])) (by dsimp [c0]; omega)
    simp only [show c0.data.regs rHybFlag = 1 from hFlag, show c0.data.regs regZero = 0 from hZero,
      show ¬ (1 = 0) by decide, decide_false, Bool.false_eq_true, ↓reduceIte] at s0
    let c1 := { c0 with pc := L + 15, time := c0.time + 1 }
    have s1 := detStep_copy_s w maxTime (c := c1)
      (by simpa [c1, hybPostCheckCode] using hPost 1 (by simp [hybPostCheckLen])) (by dsimp [c1, c0]; omega)
    let c2 := { c1 with pc := L + 16, data := c1.data.set regTmp1 a, time := c1.time + 1 }
    have s2 := detStep_copy_s w maxTime (c := c2)
      (by simpa [c2, hybPostCheckCode] using hPost 2 (by simp [hybPostCheckLen])) (by dsimp [c2, c1, c0]; omega)
    have hSL2 : c2.data.regs rHybSaveLen = n := by
      simp [c2, c1, c0, RAMData.set, rHybSaveLen, regTmp1, gReg_ne_sysReg, n]
    let c3 := { c2 with pc := L + 17, data := c2.data.set regALen n, time := c2.time + 1 }
    have s3 := detStep_copy_s w maxTime (c := c3)
      (by simpa [c3, hybPostCheckCode] using hPost 3 (by simp [hybPostCheckLen])) (by dsimp [c3, c2, c1, c0]; omega)
    have hSO3 : c3.data.regs rHybSaveOut = o := by
      simp [c3, c2, c1, c0, RAMData.set, rHybSaveOut, regTmp1, regALen, gReg_ne_sysReg, o]
    let c4 := { c3 with pc := L + 18, data := c3.data.set regTmp2 o, time := c3.time + 1 }
    have hO4 : c4.data.regs regTmp2 = o := by simp [c4, RAMData.set]
    have hZ4 : c4.data.regs regZero = 0 := by
      simp [c4, c3, c2, c1, c0, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp2),
        Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regALen),
        Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hZero]
    have s4 := detStep_store_s maxTime (c := c4)
      (by simpa [c4, hybPostCheckCode] using hPost 4 (by simp [hybPostCheckLen]))
      (by rw [hO4]; exact hFitO) (by dsimp [c4, c3, c2, c1, c0]; omega)
    let c5 := { c4 with pc := L + 19,
                        data := ⟨c4.data.regs, Function.update c4.data.mem o 0⟩,
                        time := c4.time + 1, touched := insert o c4.touched }
    have hOL5 : c5.data.regs regOutLen = ol := by
      simp [c5, c4, c3, c2, c1, c0, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regTmp2),
        Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regALen),
        Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regTmp1), ol]
    have hW5 : c5.data.regs rGW = w := by
      simp [c5, c4, c3, c2, c1, c0, RAMData.set, rGW, regTmp1, regALen, regTmp2, gReg_ne_sysReg, hGW]
    have s5 := detStep_bin_s maxTime (c := c5)
      (by simpa [c5, hybPostCheckCode] using hPost 5 (by simp [hybPostCheckLen]))
      (by rw [MainSecurity.RAMBinOp.eval, hOL5, hW5]; exact hFitOutW)
      (by dsimp [c5, c4, c3, c2, c1, c0]; omega)
    let c6 := { c5 with pc := L + 20, data := c5.data.set regOutLen (ol + w), time := c5.time + 1 }
    have s6 := detStep_jump_s w maxTime (c := c6)
      (by simpa [c6, hybPostCheckCode] using hPost 6 (by simp [hybPostCheckLen]))
      (by dsimp [c6, c5, c4, c3, c2, c1, c0]; omega)
    let d₁ := { c6 with pc := modeAfterDPC .one, time := c6.time + 1 }
    have s2' : DetSteps w maxTime p' 1 c2 c3 := by simpa [c3, hSL2] using s2
    have s3' : DetSteps w maxTime p' 1 c3 c4 := by simpa [c4, hSO3] using s3
    have s4' : DetSteps w maxTime p' 1 c4 c5 := by simpa [c5, hO4, hZ4] using s4
    have s5' : DetSteps w maxTime p' 1 c5 c6 := by simpa [c6, MainSecurity.RAMBinOp.eval, hOL5, hW5] using s5
    refine ⟨d₁, sJ.trans (s0.trans (s1.trans (s2'.trans (s3'.trans (s4'.trans (s5'.trans s6)))))),
      rfl, rfl, rfl, rfl,
      by simp [d₁, c6, c5, c4, c3, c2, RAMData.set,
           Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regOutLen),
           Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regTmp2),
           Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regALen)],
      by simp [d₁, c6, c5, c4, c3, RAMData.set,
           Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regOutLen),
           Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regTmp2)],
      by simp [d₁, c6, c5, c4, RAMData.set,
           Function.update_of_ne (sysReg_ne (by decide) : regTmp2 ≠ regOutLen)],
      by simp [d₁, c6, RAMData.set],
      (fun h => by cases h),
      fun rg h1 h2 h3 h4 _ => by
        have n1 : castReg16 rg ≠ regTmp1 := fun h => h1 (castReg16_injective h)
        have n2 : castReg16 rg ≠ regALen := fun h => h2 (castReg16_injective h)
        have n3 : castReg16 rg ≠ regTmp2 := fun h => h3 (castReg16_injective h)
        have n4 : castReg16 rg ≠ regOutLen := fun h => h4 (castReg16_injective h)
        simp [d₁, c6, c5, c4, c3, c2, c1, c0, RAMData.set,
          Function.update_of_ne n1, Function.update_of_ne n2, Function.update_of_ne n3, Function.update_of_ne n4]⟩
  · dsimp only [hybPostCheckLen] at hTime ⊢
    have s0 := detStep_branch_eq_s w maxTime (c := c0)
      (by simpa [c0, hybPostCheckCode] using hPost 0 (by simp [hybPostCheckLen])) (by dsimp [c0]; omega)
    simp only [show c0.data.regs rHybFlag = 1 from hFlag, show c0.data.regs regZero = 0 from hZero,
      show ¬ (1 = 0) by decide, decide_false, Bool.false_eq_true, ↓reduceIte] at s0
    let c1 := { c0 with pc := L + 15, time := c0.time + 1 }
    have s1 := detStep_copy_s w maxTime (c := c1)
      (by simpa [c1, hybPostCheckCode] using hPost 1 (by simp [hybPostCheckLen])) (by dsimp [c1, c0]; omega)
    let c2 := { c1 with pc := L + 16, data := c1.data.set regTmp1 a, time := c1.time + 1 }
    have s2 := detStep_copy_s w maxTime (c := c2)
      (by simpa [c2, hybPostCheckCode] using hPost 2 (by simp [hybPostCheckLen])) (by dsimp [c2, c1, c0]; omega)
    have hSL2 : c2.data.regs rHybSaveLen = n := by
      simp [c2, c1, c0, RAMData.set, rHybSaveLen, regTmp1, gReg_ne_sysReg, n]
    let c3 := { c2 with pc := L + 17, data := c2.data.set regALen n, time := c2.time + 1 }
    have s3 := detStep_copy_s w maxTime (c := c3)
      (by simpa [c3, hybPostCheckCode] using hPost 3 (by simp [hybPostCheckLen])) (by dsimp [c3, c2, c1, c0]; omega)
    have hSO3 : c3.data.regs rHybSaveOut = o := by
      simp [c3, c2, c1, c0, RAMData.set, rHybSaveOut, regTmp1, regALen, gReg_ne_sysReg, o]
    let c4 := { c3 with pc := L + 18, data := c3.data.set regTmp2 o, time := c3.time + 1 }
    have hZ4 : c4.data.regs regZero = 0 := by
      simp [c4, c3, c2, c1, c0, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp2),
        Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regALen),
        Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1), hZero]
    have s4 := detStep_copy_s w maxTime (c := c4)
      (by simpa [c4, hybPostCheckCode] using hPost 4 (by simp [hybPostCheckLen])) (by dsimp [c4, c3, c2, c1, c0]; omega)
    let c5 := { c4 with pc := L + 19, data := c4.data.set regCur 0, time := c4.time + 1 }
    have hO5 : c5.data.regs regTmp2 = o := by
      simp [c5, c4, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regTmp2 ≠ regCur)]
    have hZ5 : c5.data.regs regZero = 0 := by
      simp [c5, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regCur), hZ4]
    have s5 := detStep_store_s maxTime (c := c5)
      (by simpa [c5, hybPostCheckCode] using hPost 5 (by simp [hybPostCheckLen])) (by rw [hO5]; exact hFitO)
      (by dsimp [c5, c4, c3, c2, c1, c0]; omega)
    let c6 := { c5 with pc := L + 20,
                        data := ⟨c5.data.regs, Function.update c5.data.mem o 0⟩,
                        time := c5.time + 1, touched := insert o c5.touched }
    have hOL6 : c6.data.regs regOutLen = ol := by
      simp [c6, c5, c4, c3, c2, c1, c0, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regCur),
        Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regTmp2),
        Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regALen),
        Function.update_of_ne (sysReg_ne (by decide) : regOutLen ≠ regTmp1), ol]
    have hW6 : c6.data.regs rGW = w := by
      simp [c6, c5, c4, c3, c2, c1, c0, RAMData.set, rGW, regTmp1, regALen, regTmp2, regCur,
        gReg_ne_sysReg, hGW]
    have s6 := detStep_bin_s maxTime (c := c6)
      (by simpa [c6, hybPostCheckCode] using hPost 6 (by simp [hybPostCheckLen]))
      (by rw [MainSecurity.RAMBinOp.eval, hOL6, hW6]; exact hFitOutW)
      (by dsimp [c6, c5, c4, c3, c2, c1, c0]; omega)
    let c7 := { c6 with pc := L + 21, data := c6.data.set regOutLen (ol + w), time := c6.time + 1 }
    have s7 := detStep_jump_s w maxTime (c := c7)
      (by simpa [c7, hybPostCheckCode] using hPost 7 (by simp [hybPostCheckLen]))
      (by dsimp [c7, c6, c5, c4, c3, c2, c1, c0]; omega)
    let d₁ := { c7 with pc := modeAfterDPC .twoSum, time := c7.time + 1 }
    have s2' : DetSteps w maxTime p' 1 c2 c3 := by simpa [c3, hSL2] using s2
    have s3' : DetSteps w maxTime p' 1 c3 c4 := by simpa [c4, hSO3] using s3
    have s4' : DetSteps w maxTime p' 1 c4 c5 := by simpa [c5, hZ4] using s4
    have s5' : DetSteps w maxTime p' 1 c5 c6 := by simpa [c6, hO5, hZ5] using s5
    have s6' : DetSteps w maxTime p' 1 c6 c7 := by simpa [c7, MainSecurity.RAMBinOp.eval, hOL6, hW6] using s6
    refine ⟨d₁, sJ.trans (s0.trans (s1.trans (s2'.trans (s3'.trans (s4'.trans (s5'.trans (s6'.trans s7))))))),
      rfl, rfl, rfl, rfl,
      by simp [d₁, c7, c6, c5, c4, c3, c2, RAMData.set,
           Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regOutLen),
           Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regCur),
           Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regTmp2),
           Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regALen)],
      by simp [d₁, c7, c6, c5, c4, c3, RAMData.set,
           Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regOutLen),
           Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regCur),
           Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regTmp2)],
      by simp [d₁, c7, c6, c5, c4, RAMData.set,
           Function.update_of_ne (sysReg_ne (by decide) : regTmp2 ≠ regOutLen),
           Function.update_of_ne (sysReg_ne (by decide) : regTmp2 ≠ regCur)],
      by simp [d₁, c7, RAMData.set],
      fun _ => by simp [d₁, c7, c6, c5, RAMData.set,
        Function.update_of_ne (sysReg_ne (by decide) : regCur ≠ regOutLen)],
      fun rg h1 h2 h3 h4 h5 => by
        have n1 : castReg16 rg ≠ regTmp1 := fun h => h1 (castReg16_injective h)
        have n2 : castReg16 rg ≠ regALen := fun h => h2 (castReg16_injective h)
        have n3 : castReg16 rg ≠ regTmp2 := fun h => h3 (castReg16_injective h)
        have n4 : castReg16 rg ≠ regOutLen := fun h => h4 (castReg16_injective h)
        have n5 : castReg16 rg ≠ regCur := fun h => h5 rfl (castReg16_injective h)
        simp [d₁, c7, c6, c5, c4, c3, c2, c1, c0, RAMData.set,
          Function.update_of_ne n1, Function.update_of_ne n2, Function.update_of_ne n3,
          Function.update_of_ne n4, Function.update_of_ne n5]⟩

/-- `2`-step deterministic jump from `class0JumpPC mode → L + 14 → guardPC` on a non-prefix
Class-0 query (`rHybFlag = 0`). -/
private theorem hybPostCheck_chain_detSteps {r_A w L guardPC maxTime : ℕ}
    {mode : CapMode} {p' : RAMProgram (linkRegs rChain (r_A + 16))}
    (hPCls : p'[class0JumpPC mode]? = some (.jump (L + 14)))
    (hPost : ProgAt p' (L + 14) (hybPostCheckCode (r_A := r_A) mode guardPC))
    (d : RAMCfg (linkRegs rChain (r_A + 16)))
    (hpc : d.pc = class0JumpPC mode)
    (hZero : d.data.regs regZero = 0) (hFlag : d.data.regs rHybFlag = 0)
    (hTime : d.time + 2 ≤ maxTime) :
    DetSteps w maxTime p' 2 d { d with pc := guardPC, time := d.time + 2 } := by
  have s0 := detStep_jump_s w maxTime (c := d) (by rw [hpc]; exact hPCls) (by omega)
  let c1 := { d with pc := L + 14, time := d.time + 1 }
  have hp1 : p'[c1.pc]? = some (.branch (.eq rHybFlag regZero) guardPC) := by
    have h0 := hPost 0 (by cases mode <;> simp [hybPostCheckLen])
    cases mode <;> simpa [c1, hybPostCheckCode] using h0
  have s1 := detStep_branch_eq_s w maxTime (c := c1) hp1 (by dsimp [c1]; omega)
  simp only [show c1.data.regs rHybFlag = 0 from hFlag, show c1.data.regs regZero = 0 from hZero,
    decide_true, ↓reduceIte] at s1
  simpa [c1, Nat.add_assoc] using s0.trans s1

private structure HybLockstepCfg {r_A : ℕ} (w cap0 abortPC B_used : ℕ) (mode : CapMode)
    (c : RAMCfg (linkRegs rChain r_A)) (d : RAMCfg (linkRegs rChain (r_A + 16))) : Prop where
  hpc_eq : d.pc = c.pc
  hNotDispBody : ¬ (10 ≤ c.pc ∧ c.pc < 8 + queryDispatchLen mode)
  hTmp3At9 : c.pc = 9 → c.data.regs regTmp3 = 2 ^ w - 1
  hDataFits : RAMDataFits w c.data
  hCapInv : CapCfgInv mode 6 [(8, regALen, regOutLen, abortPC)] (ConstBootInv 0 cap0) c
  hMem : d.data.mem = c.data.mem
  hRegs : ∀ rg : Fin (linkRegs rChain r_A), d.data.regs (castReg16 rg) = c.data.regs rg
  hQueries : d.queries = c.queries
  hTime : d.time ≤ c.time + B_used
  hTouched : ∀ a ∈ d.touched, a < 2 ^ w

end HybGuardUpgradeHelpers

section HybGuardUpgrade

private def hybQueryNextCfg {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : ℕ}
    (w : ℕ) (cQ : RAMCfg (linkRegs rChain r)) (q : spec.Domain) (ans : spec.Range q) :
    RAMCfg (linkRegs rChain r) :=
  let a := cQ.data.regs regTmp1
  let nw := wordsFor w (cQ.data.regs regALen)
  let o := cQ.data.regs regTmp2
  let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', spec.Range q')
  let ws := packBits w bits
  { pc := cQ.pc + 1
    data := ⟨Function.update cQ.data.regs regOutLen bits.length, writeWords cQ.data.mem o ws⟩
    time := cQ.time + 1 + nw + ws.length
    queries := cQ.queries + 1
    touched := cQ.touched ∪ Finset.Ico a (a + nw) ∪ Finset.Ico o (o + ws.length) }

private theorem hybQueryStep0_facts {ι₀ : Type} {spec₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {r_A w T₀ Q₀ fuelQ : ℕ}
    {p₀ : RAMProgram (linkRegs rChain r_A)} {cQ : RAMCfg (linkRegs rChain r_A)}
    {q : spec₀.Domain} {rem : List Bool}
    (hp₀Q : p₀[cQ.pc]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hDec₀ : BitCodec.decode (α := spec₀.Domain)
      (unpackWords w cQ.data.mem (cQ.data.regs regTmp1) (cQ.data.regs regALen)) = some (q, rem))
    (hHaltsQ : ramRunHaltsAt spec₀ w p₀ T₀ Q₀ (15 * bankSz w) bCap₀
      (fun s => ∀ a ∈ s, a < 15 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (fuelQ + 1) cQ) :
    let a := cQ.data.regs regTmp1
    let nw := wordsFor w (cQ.data.regs regALen)
    let o := cQ.data.regs regTmp2
    cQ.time + (1 + nw) ≤ T₀ ∧
    Fits w (a + nw) ∧
    (∀ (ans : spec₀.Range q), ShortAnsAt spec₀ bCap₀ q ans →
      let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q')
      let ws := packBits w bits
      Fits w bits.length ∧ Fits w (o + ws.length) ∧ (hybQueryNextCfg w cQ q ans).time ≤ T₀ ∧
      RAMStep.next (hybQueryNextCfg w cQ q ans) ∈
        support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ cQ) ∧
      RAMStep.next (hybQueryNextCfg w cQ q ans) ∈
        supportAnsAt (spec := spec₀) bCap₀ (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ cQ)) ∧
    simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
      (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuelQ + 1) cQ) =
      ((OracleSpec.query (spec := unifSpec + specAnsAt spec₀ bCap₀) (.inr q) :
        OracleComp (unifSpec + specAnsAt spec₀ bCap₀) _) >>= fun u =>
        simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuelQ
            (hybQueryNextCfg w cQ q u.1))) := by
  intro a nw o
  obtain ⟨_, hNoFaultQ⟩ := pc_lt_of_halts_s hHaltsQ
  have hPreT₀ : cQ.time + (1 + nw) ≤ T₀ := by
    by_contra h1; apply hNoFaultQ; dsimp [supportAnsAt]; unfold ramStepWithin
    rw [hp₀Q]; simp [ramInstrPreCost, h1, nw]
  have hFitIn : Fits w (a + nw) := by
    by_contra h1; apply hNoFaultQ; dsimp [supportAnsAt]; unfold ramStepWithin ramStep
    rw [hp₀Q]; simp [ramInstrPreCost, hPreT₀, h1, a, nw]
  have hStepRaw₀ : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ cQ =
      ((OracleSpec.query (spec := unifSpec + spec₀) (.inr q) : OracleComp (unifSpec + spec₀) (spec₀.Range q)) >>=
        fun ans =>
          let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q')
          let ws := packBits w bits
          if Fits w bits.length ∧ Fits w (o + ws.length) then
            if (hybQueryNextCfg w cQ q ans).time ≤ T₀ then pure (.next (hybQueryNextCfg w cQ q ans)) else pure .fault
          else pure .fault) := by
    unfold ramStepWithin ramStep
    simp only [hp₀Q, ramInstrPreCost, show cQ.data.regs regTmp1 = a from rfl,
      show wordsFor w (cQ.data.regs regALen) = nw from rfl, show cQ.data.regs regTmp2 = o from rfl,
      hPreT₀, hFitIn, show BitCodec.decode (α := spec₀.Domain) (unpackWords w cQ.data.mem a (cQ.data.regs regALen)) = some (q, rem) from hDec₀,
      ↓reduceIte, bind_assoc]
    refine congrArg _ (funext fun ans => ?_)
    by_cases hF : Fits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q')).length ∧
        Fits w (o + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q'))).length)
    · simp only [hF, and_self, ↓reduceIte]
      simp [hybQueryNextCfg, a, nw, o, Finset.union_assoc]
    · simp [hF]
  have hStepCap₀ : simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
      (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ cQ) =
      ((OracleSpec.query (spec := unifSpec + specAnsAt spec₀ bCap₀) (.inr q) :
        OracleComp (unifSpec + specAnsAt spec₀ bCap₀) _) >>= fun u =>
        let bits := BitCodec.encode (⟨q, u.1⟩ : Σ q', spec₀.Range q')
        let ws := packBits w bits
        if Fits w bits.length ∧ Fits w (o + ws.length) then
          if (hybQueryNextCfg w cQ q u.1).time ≤ T₀ then pure (.next (hybQueryNextCfg w cQ q u.1)) else pure .fault
        else pure .fault) := by
    rw [hStepRaw₀, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
    rw [map_eq_bind_pure_comp, bind_assoc]; refine congrArg _ (funext fun u => ?_)
    simp only [Function.comp_apply, pure_bind]
    by_cases hF : Fits w (BitCodec.encode (⟨q, u.1⟩ : Σ q', spec₀.Range q')).length ∧
        Fits w (o + (packBits w (BitCodec.encode (⟨q, u.1⟩ : Σ q', spec₀.Range q'))).length)
    · simp only [hF, and_self, ↓reduceIte]
      by_cases hT : (hybQueryNextCfg w cQ q u.1).time ≤ T₀ <;> simp [hT]
    · simp [hF]
  have hCapAnsOK : ∀ (ans : spec₀.Range q), ShortAnsAt spec₀ bCap₀ q ans →
      let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q')
      let ws := packBits w bits
      Fits w bits.length ∧ Fits w (o + ws.length) ∧ (hybQueryNextCfg w cQ q ans).time ≤ T₀ ∧
      RAMStep.next (hybQueryNextCfg w cQ q ans) ∈
        support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ cQ) ∧
      RAMStep.next (hybQueryNextCfg w cQ q ans) ∈
        supportAnsAt (spec := spec₀) bCap₀ (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ cQ) := by
    intro ans hSh bits ws
    have hNF : ¬ (¬ (Fits w bits.length ∧ Fits w (o + ws.length)) ∨ ¬ (hybQueryNextCfg w cQ q ans).time ≤ T₀) := by
      intro hBad; apply hNoFaultQ; dsimp [supportAnsAt]
      rw [hStepCap₀, mem_support_bind_iff]; refine ⟨⟨ans, hSh⟩, by simp, ?_⟩
      rcases hBad with hNF | hNT
      · simp [hNF, bits, ws]
      · by_cases hF : Fits w bits.length ∧ Fits w (o + ws.length)
        · simp [hF, hNT, bits, ws]
        · simp [hF, bits, ws]
    have hF1 : Fits w bits.length := by tauto
    have hF2 : Fits w (o + ws.length) := by tauto
    have hT0 : (hybQueryNextCfg w cQ q ans).time ≤ T₀ := by tauto
    refine ⟨hF1, hF2, hT0, ?_, ?_⟩
    · rw [hStepRaw₀, mem_support_bind_iff]; exact ⟨ans, by simp, by simp [hF1, hF2, hT0, bits, ws]⟩
    · dsimp [supportAnsAt]; rw [hStepCap₀, mem_support_bind_iff]
      exact ⟨⟨ans, hSh⟩, by simp, by simp [hF1, hF2, hT0, bits, ws]⟩
  refine ⟨hPreT₀, hFitIn, hCapAnsOK, ?_⟩
  rw [ramRunWithin, simulateQ_bind, hStepCap₀, bind_assoc]
  refine congrArg _ (funext fun u => ?_)
  obtain ⟨hF1, hF2, hT0, -, -⟩ := hCapAnsOK u.1 u.2
  simp only [hF1, hF2, hT0, and_self, ↓reduceIte, pure_bind]

private theorem hybExecQueryD_eq {ι₁ : Type} {spec₁ : OracleSpec.{0, 0} ι₁}
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    {r_A w T' : ℕ} {p' : RAMProgram (linkRegs rChain (r_A + 16))}
    {dQ : RAMCfg (linkRegs rChain (r_A + 16))} {q₁ : spec₁.Domain} {rem : List Bool}
    (hp'Q : p'[dQ.pc]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hTimeLt : dQ.time < T')
    (hPreTD : dQ.time + (1 + wordsFor w (dQ.data.regs regALen)) ≤ T')
    (hFitIn : Fits w (dQ.data.regs regTmp1 + wordsFor w (dQ.data.regs regALen)))
    (hDec₁ : BitCodec.decode (α := spec₁.Domain)
      (unpackWords w dQ.data.mem (dQ.data.regs regTmp1) (dQ.data.regs regALen)) = some (q₁, rem)) :
    ramExec (spec := spec₁) w p' T' dQ =
      ((OracleSpec.query (spec := unifSpec + spec₁) (.inr q₁) :
        OracleComp (unifSpec + spec₁) (spec₁.Range q₁)) >>= fun ans =>
        let bits := BitCodec.encode (⟨q₁, ans⟩ : Σ q', spec₁.Range q')
        let ws := packBits w bits
        if Fits w bits.length ∧ Fits w (dQ.data.regs regTmp2 + ws.length) then
          if (hybQueryNextCfg w dQ q₁ ans).time ≤ T' then
            ramExec (spec := spec₁) w p' T' (hybQueryNextCfg w dQ q₁ ans)
          else pure none
        else pure none) := by
  rw [ramExec_step w p' T' dQ hTimeLt]; unfold ramStepWithin ramStep
  simp only [hp'Q, ramInstrPreCost, hPreTD, hFitIn, hDec₁, ↓reduceIte, bind_assoc]
  refine congrArg _ (funext fun ans => ?_)
  by_cases hF : Fits w (BitCodec.encode (⟨q₁, ans⟩ : Σ q', spec₁.Range q')).length ∧
      Fits w (dQ.data.regs regTmp2 + (packBits w (BitCodec.encode (⟨q₁, ans⟩ : Σ q', spec₁.Range q'))).length)
  · simp only [hF, and_self, ↓reduceIte]
    by_cases hT2 : (hybQueryNextCfg w dQ q₁ ans).time ≤ T' <;>
      · dsimp only [hybQueryNextCfg] at hT2 ⊢; simp [hT2, Finset.union_assoc]
  · simp [hF]

private theorem hybJumpStep0_advance {ι₀ : Type} {spec₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {r_A w cap0 abortPC T₀ Q₀ fuelQ targetPC : ℕ}
    {mode : CapMode} {P₀ : spec₀.Domain → Bool}
    {p₀ : RAMProgram (linkRegs rChain r_A)} {c₁ : RAMCfg (linkRegs rChain r_A)}
    (hB₀ : CfgQueryBudget spec₀ w p₀ T₀ P₀
      (CapCfgInv mode 6 [(8, regALen, regOutLen, abortPC)] (ConstBootInv 0 cap0))
      (CapCfgB mode 6 [(8, regALen, regOutLen, abortPC)] 0 cap0))
    (hpJump : p₀[c₁.pc]? = some (.jump targetPC))
    (hDF₁ : RAMDataFits w c₁.data)
    (hCap₁ : CapCfgInv mode 6 [(8, regALen, regOutLen, abortPC)] (ConstBootInv 0 cap0) c₁)
    (hHalts₁ : ramRunHaltsAt spec₀ w p₀ T₀ Q₀ (15 * bankSz w) bCap₀
      (fun s => ∀ a ∈ s, a < 15 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelQ c₁) :
    let c₂ := { c₁ with pc := targetPC, time := c₁.time + 1 }
    ∃ fuel₂, fuelQ = fuel₂ + 1 ∧
      c₁.time + 1 ≤ T₀ ∧
      ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuelQ c₁ =
        ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₂ c₂ ∧
      RAMDataFits w c₂.data ∧
      CapCfgInv mode 6 [(8, regALen, regOutLen, abortPC)] (ConstBootInv 0 cap0) c₂ ∧
      ramRunHaltsAt spec₀ w p₀ T₀ Q₀ (15 * bankSz w) bCap₀
        (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel₂ c₂ := by
  intro c₂
  cases fuelQ with
  | zero => exact False.elim hHalts₁
  | succ fuel₂ =>
      obtain ⟨_, hNF₁⟩ := pc_lt_of_halts_s hHalts₁
      have hTJump₁ : c₁.time + 1 ≤ T₀ := by
        by_contra h1; apply hNF₁; dsimp [supportAnsAt]; unfold ramStepWithin
        rw [hpJump]; simp [ramInstrPreCost, h1]
      have hStepJump₁ : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c₁ = pure (.next c₂) := by
        unfold ramStepWithin ramStep; simp [hpJump, ramInstrPreCost, hTJump₁, c₂]
      have hSuppJump₁ : RAMStep.next c₂ ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c₁) := by
        rw [hStepJump₁]; simp
      exact ⟨fuel₂, rfl, hTJump₁, by simp [ramRunWithin, hStepJump₁],
        ramDataFits_of_stepWithin_shim hDF₁ hSuppJump₁, hB₀.inv_next hCap₁ hSuppJump₁,
        hHalts₁.2.2.2.2.2 (.next c₂) (by dsimp [supportAnsAt]; rw [hStepJump₁]; simp)⟩

private theorem hybDispatch_mapR_eq {ι₀ ι₁ : Type}
    {spec₀ : OracleSpec.{0, 0} ι₀} {spec₁ : OracleSpec.{0, 0} ι₁}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {bCap₁ bHead₁ : spec₁.Domain → ℕ}
    {r_A w T₀ fuelQ : ℕ} {mode : CapMode} {clsPred₁ : Fin 4 → spec₁.Domain → Bool}
    (M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w mode clsPred₁)
    {p₀ : RAMProgram (linkRegs rChain r_A)} {cQ : RAMCfg (linkRegs rChain r_A)} {q : spec₀.Domain}
    (hSimRun₀ : simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
      (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuelQ + 1) cQ) =
      ((OracleSpec.query (spec := unifSpec + specAnsAt spec₀ bCap₀) (.inr q) :
        OracleComp (unifSpec + specAnsAt spec₀ bCap₀) _) >>= fun u =>
        simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuelQ
            (hybQueryNextCfg w cQ q u.1)))) :
    simulateQ M.restrictImpl (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
      (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuelQ + 1) cQ)) =
      ((OracleSpec.query (spec := unifSpec + specAnsAt spec₁ bCap₁) (.inr (M.mapQ q)) :
        OracleComp (unifSpec + specAnsAt spec₁ bCap₁) _) >>= fun u =>
        simulateQ M.restrictImpl (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuelQ
            (hybQueryNextCfg w cQ q (M.rEq q ▸ u.1))))) := by
  rw [simulateQ_map, hSimRun₀, map_bind, simulateQ_bind, simulateQ_spec_query]
  dsimp only [HybTargetMap.restrictImpl]; rw [map_eq_bind_pure_comp, bind_assoc]
  refine congrArg _ (funext fun u => ?_); simp only [Function.comp_apply, pure_bind, simulateQ_map]

private theorem hybDispatch_prefix_query {ι₀ ι₁ : Type}
    {spec₀ : OracleSpec.{0, 0} ι₀} {spec₁ : OracleSpec.{0, 0} ι₁}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {bCap₁ bHead₁ : spec₁.Domain → ℕ}
    {r_A w cap0 abortPC T₀ T' Q₀ ℓ qLenMax B₀ B_used B_rem fuelQ : ℕ}
    {mode : CapMode} {clsPred₁ : Fin 4 → spec₁.Domain → Bool}
    {isScanned : spec₁.Domain → Bool}
    {p₀ : RAMProgram (linkRegs rChain r_A)} {p' : RAMProgram (linkRegs rChain (r_A + 16))}
    (hw64 : 64 ≤ w) (hMode : mode = .one ∨ mode = .twoSum)
    (M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w mode clsPred₁)
    (hCapLeHead : ∀ q₁, bCap₁ q₁ ≤ bHead₁ q₁)
    {P₀ : spec₀.Domain → Bool}
    (hB₀ : CfgQueryBudget spec₀ w p₀ T₀ P₀
      (CapCfgInv mode 6 [(8, regALen, regOutLen, abortPC)] (ConstBootInv 0 cap0))
      (CapCfgB mode 6 [(8, regALen, regOutLen, abortPC)] 0 cap0))
    (hT' : T₀ + B₀ + abortOnceCost w ℓ qLenMax + 16 ≤ T')
    (hBSum : B_used + B_rem ≤ B₀)
    {guardPC : ℕ}
    (hPCls : p'[class0JumpPC mode]? = some (.jump (p₀.length + 14)))
    (hPost : ProgAt p' (p₀.length + 14) (hybPostCheckCode (r_A := r_A) mode guardPC))
    {cQ : RAMCfg (linkRegs rChain r_A)} {dQ : RAMCfg (linkRegs rChain (r_A + 16))}
    {q : spec₀.Domain} {rem : List Bool}
    (hpcQ : dQ.pc = cQ.pc)
    (hpcJump : cQ.pc + 1 = class0JumpPC mode)
    (hp₀Q : p₀[cQ.pc]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hp₀Jump : p₀[class0JumpPC mode]? = some (.jump (modeAfterDPC mode)))
    (hp'Q : p'[dQ.pc]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hDataFitsQ : RAMDataFits w cQ.data)
    (hCapInvQ : CapCfgInv mode 6 [(8, regALen, regOutLen, abortPC)] (ConstBootInv 0 cap0) cQ)
    (hZeroQ : cQ.data.regs regZero = 0)
    (hMemQ : dQ.data.mem = cQ.data.mem)
    (hQueriesQ : dQ.queries = cQ.queries)
    (hTimeQ : dQ.time ≤ cQ.time + B_used + 12)
    (hTouchedQ : ∀ x ∈ dQ.touched, x < 2 ^ w)
    (hFlagQ : dQ.data.regs rHybFlag = 1)
    (hSavePtrQ : dQ.data.regs rHybSavePtr = cQ.data.regs regTmp1)
    (hSaveLenQ : dQ.data.regs rHybSaveLen = cQ.data.regs regALen)
    (hSaveOutQ : dQ.data.regs rHybSaveOut = cQ.data.regs regTmp2)
    (hGWQ : dQ.data.regs rGW = w)
    (hTmp1Q : dQ.data.regs regTmp1 = cQ.data.regs regTmp1 + 1)
    (hALenQ : dQ.data.regs regALen = cQ.data.regs regALen - w)
    (hTmp2Q : dQ.data.regs regTmp2 = cQ.data.regs regTmp2 + 1)
    (hCurZero : mode = .twoSum → cQ.data.regs regCur = 0)
    (hRegsOther : ∀ rg : Fin (linkRegs rChain r_A),
      rg ≠ regTmp1 → rg ≠ regALen → rg ≠ regTmp2 → (mode = .twoSum → rg ≠ regCur) →
        dQ.data.regs (castReg16 rg) = cQ.data.regs rg)
    (hDec₀ : BitCodec.decode (α := spec₀.Domain)
      (unpackWords w cQ.data.mem (cQ.data.regs regTmp1) (cQ.data.regs regALen)) = some (q, rem))
    (hPref : M.isPref q = true)
    (hHaltsQ : ramRunHaltsAt spec₀ w p₀ T₀ Q₀ (15 * bankSz w) bCap₀
      (fun s => ∀ a ∈ s, a < 15 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (fuelQ + 1) cQ)
    (hCBQ : HybCompGuardBudget M isScanned qLenMax
      (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
        (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuelQ + 1) cQ)) B_rem)
    (hCont : ∀ (fuel₂ : ℕ) (c₂ : RAMCfg (linkRegs rChain r_A)) (d₂ : RAMCfg (linkRegs rChain (r_A + 16))),
      fuel₂ < fuelQ + 1 → 18 ≤ B_rem →
      HybLockstepCfg w cap0 abortPC (B_used + 18) mode c₂ d₂ →
      ramRunHaltsAt spec₀ w p₀ T₀ Q₀ (15 * bankSz w) bCap₀
        (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel₂ c₂ →
      HybCompGuardBudget M isScanned qLenMax
        (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₂ c₂)) (B_rem - 18) →
      (∀ o ∈ support (simulateQ (restrictAnsAt (spec := spec₁) bHead₁)
          (ramExec (spec := spec₁) w p' T' d₂)),
        ∃ out d_end, o = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
          d_end.touched.card ≤ 2 ^ w ∧
          (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
      simulateQ (restrictAnsAt (spec := spec₁) bCap₁)
        (decodeBoolOpt_s <$> ramExec (spec := spec₁) w p' T' d₂) =
      simulateQ M.restrictImpl
        (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₂ c₂))) :
    (∀ o ∈ support (simulateQ (restrictAnsAt (spec := spec₁) bHead₁)
        (ramExec (spec := spec₁) w p' T' dQ)),
      ∃ out d_end, o = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
        d_end.touched.card ≤ 2 ^ w ∧
        (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
    simulateQ (restrictAnsAt (spec := spec₁) bCap₁)
      (decodeBoolOpt_s <$> ramExec (spec := spec₁) w p' T' dQ) =
    simulateQ M.restrictImpl
      (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
        (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuelQ + 1) cQ)) := by
  have hw0 : 0 < w := by omega
  let a := cQ.data.regs regTmp1
  let n := cQ.data.regs regALen
  let o := cQ.data.regs regTmp2
  let nw := wordsFor w n
  obtain ⟨hPreT₀, hFitIn, hCapAnsOK, hSimRun₀⟩ := hybQueryStep0_facts hp₀Q hDec₀ hHaltsQ
  obtain ⟨_, hwn, hDec₁, _⟩ := M.pref_word0_zero q cQ.data.mem a n rem hPref hDataFitsQ.2 hDec₀
  have hNwEq : wordsFor w (n - w) + 1 = nw := by
    have := wordsFor_add_w hw0 (n - w); rw [Nat.add_sub_cancel' (Nat.le_of_lt hwn)] at this
    dsimp only [nw]; omega
  let nw' := wordsFor w (n - w)
  have hFitIn' : Fits w (a + 1 + nw') := by
    dsimp only [a, nw, nw', n] at hFitIn hNwEq ⊢; unfold Fits at hFitIn ⊢; omega
  rw [hSimRun₀] at hCBQ
  simp only [HybCompGuardBudget, OracleComp.construct_query_bind, hPref, ↓reduceIte] at hCBQ
  obtain ⟨h18Le, hCBCont⟩ := hCBQ
  have hExecD := hybExecQueryD_eq (w := w) (T' := T') hp'Q (by unfold abortOnceCost at hT'; omega)
    (by rw [hALenQ]; dsimp only [nw, nw', n] at hNwEq hPreT₀ ⊢; unfold abortOnceCost at hT'; omega)
    (by rw [hTmp1Q, hALenQ]; exact hFitIn') (by rw [hMemQ, hTmp1Q, hALenQ]; exact hDec₁)
  have hPerAns : ∀ (ans : spec₁.Range (M.mapQ q)) (_hHead : ShortAnsAt spec₁ bHead₁ (M.mapQ q) ans),
      let bits₁ := BitCodec.encode (⟨M.mapQ q, ans⟩ : Σ q', spec₁.Range q')
      let ws₁ := packBits w bits₁
      Fits w bits₁.length ∧ Fits w (dQ.data.regs regTmp2 + ws₁.length) ∧
      (hybQueryNextCfg w dQ (M.mapQ q) ans).time ≤ T' ∧
      ((∀ o' ∈ support (simulateQ (restrictAnsAt (spec := spec₁) bHead₁)
          (ramExec (spec := spec₁) w p' T' (hybQueryNextCfg w dQ (M.mapQ q) ans))),
        ∃ out d_end, o' = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
          d_end.touched.card ≤ 2 ^ w ∧
          (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
      (ShortAnsAt spec₁ bCap₁ (M.mapQ q) ans →
        simulateQ (restrictAnsAt (spec := spec₁) bCap₁)
          (decodeBoolOpt_s <$> ramExec (spec := spec₁) w p' T' (hybQueryNextCfg w dQ (M.mapQ q) ans)) =
        simulateQ M.restrictImpl
          (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
            (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuelQ
              (hybQueryNextCfg w cQ q (M.rEq q ▸ ans)))))) := by
    intro ans hHead bits₁ ws₁
    have hSh₀ : ShortAnsAt spec₀ bCap₀ q (M.rEq q ▸ ans) := M.budget_pref q ans hPref hHead
    obtain ⟨hF1, hF2, hT0_a, hSupp₀, hAns₀⟩ := hCapAnsOK (M.rEq q ▸ ans) hSh₀
    let bits₀ := BitCodec.encode (⟨q, M.rEq q ▸ ans⟩ : Σ q', spec₀.Range q')
    let ws₀ := packBits w bits₀
    have hBitsEq : bits₀ = List.replicate w false ++ bits₁ := M.encode_ans_pref q ans hPref
    have hBitsLen : bits₀.length = w + bits₁.length := by rw [hBitsEq, List.length_append, List.length_replicate]
    have hWsEq : ws₀ = 0 :: ws₁ := by dsimp [ws₀]; rw [hBitsEq]; exact packBits_replicate_false_append hw0 bits₁
    have hWsLen : ws₀.length = ws₁.length + 1 := by rw [hWsEq]; simp
    have hF1' : Fits w bits₁.length := by unfold Fits at hF1 ⊢; dsimp [bits₀] at hBitsLen; omega
    have hF2' : Fits w (o + 1 + ws₁.length) := by
      dsimp only [o, ws₀, bits₀] at hF2 hWsLen ⊢; unfold Fits at hF2 ⊢; omega
    have hFitO : Fits w o := by unfold Fits at hF2 ⊢; omega
    have hFitOutW : Fits w (bits₁.length + w) := by unfold Fits at hF1 ⊢; dsimp [bits₀] at hBitsLen; omega
    have hPostLenLe : hybPostCheckLen mode ≤ 8 := by rcases hMode with rfl | rfl <;> decide
    let dNext₁ := hybQueryNextCfg w dQ (M.mapQ q) ans
    have hTDPost : dNext₁.time + (1 + hybPostCheckLen mode) ≤ T' := by
      dsimp [dNext₁, hybQueryNextCfg, bits₁, ws₁] at *; rw [hALenQ]
      have hT0_0 : cQ.time + 1 + nw + ws₀.length ≤ T₀ := hT0_a
      dsimp only [nw, n, ws₀, bits₀] at hNwEq hWsLen hT0_0 ⊢
      unfold abortOnceCost at hT'; omega
    have hZeroD1 : dNext₁.data.regs regZero = 0 := by
      dsimp only [dNext₁, hybQueryNextCfg]
      rw [Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regOutLen)]
      exact (hRegsOther regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))
        (sysReg_ne (by decide)) (fun _ => sysReg_ne (by decide))).trans hZeroQ
    have hFlagD1 : dNext₁.data.regs rHybFlag = 1 := by
      dsimp only [dNext₁, hybQueryNextCfg]; rw [Function.update_of_ne (show rHybFlag ≠ regOutLen from gReg_ne_sysReg _ _)]; exact hFlagQ
    have hGWD1 : dNext₁.data.regs rGW = w := by
      dsimp only [dNext₁, hybQueryNextCfg]; rw [Function.update_of_ne (show rGW ≠ regOutLen from gReg_ne_sysReg _ _)]; exact hGWQ
    have hSavePtrD1 : dNext₁.data.regs rHybSavePtr = a := by
      dsimp only [dNext₁, hybQueryNextCfg]; rw [Function.update_of_ne (show rHybSavePtr ≠ regOutLen from gReg_ne_sysReg _ _)]; exact hSavePtrQ
    have hSaveLenD1 : dNext₁.data.regs rHybSaveLen = n := by
      dsimp only [dNext₁, hybQueryNextCfg]; rw [Function.update_of_ne (show rHybSaveLen ≠ regOutLen from gReg_ne_sysReg _ _)]; exact hSaveLenQ
    have hSaveOutD1 : dNext₁.data.regs rHybSaveOut = o := by
      dsimp only [dNext₁, hybQueryNextCfg]; rw [Function.update_of_ne (show rHybSaveOut ≠ regOutLen from gReg_ne_sysReg _ _)]; exact hSaveOutQ
    have hOutLenD1 : dNext₁.data.regs regOutLen = bits₁.length := by dsimp [dNext₁, hybQueryNextCfg, bits₁]; simp
    obtain ⟨d₂, sPost, hpc2, ht2, hq2, hmem2, hT1_2, hAL_2, hT2_2, hOL_2, hCur_2, hOth_2⟩ :=
      hybPostCheck_pref_detSteps hMode hPCls hPost dNext₁
        (by dsimp [dNext₁, hybQueryNextCfg]; rw [hpcQ]; exact hpcJump)
        hZeroD1 hFlagD1 hGWD1 (by rw [hSaveOutD1]; exact hFitO) (by rw [hOutLenD1]; exact hFitOutW) hTDPost
    obtain ⟨fuel₂, hFuelEq, _, hRun₁Eq, hDF₂, hCap₂, hHalts₂⟩ :=
      hybJumpStep0_advance hB₀ (by dsimp [hybQueryNextCfg]; rwa [hpcJump])
        (ramDataFits_of_stepWithin_shim hDataFitsQ hSupp₀) (hB₀.inv_next hCapInvQ hSupp₀)
        (hHaltsQ.2.2.2.2.2 (.next (hybQueryNextCfg w cQ q (M.rEq q ▸ ans))) hAns₀)
    have hCB₂ := hCBCont ⟨M.rEq q ▸ ans, hSh₀⟩
    rw [hRun₁Eq] at hCB₂
    have hTch₁ : ∀ x ∈ dNext₁.touched, x < 2 ^ w := by
      intro x hx; dsimp [dNext₁, hybQueryNextCfg] at hx; rw [hTmp1Q, hALenQ, hTmp2Q] at hx
      rcases Finset.mem_union.1 hx with hx12 | hx3
      · rcases Finset.mem_union.1 hx12 with hx1 | hx2
        · exact hTouchedQ x hx1
        · exact lt_trans (Finset.mem_Ico.1 hx2).2 hFitIn'
      · exact lt_trans (Finset.mem_Ico.1 hx3).2 hF2'
    let c₂ := { hybQueryNextCfg w cQ q (M.rEq q ▸ ans) with
      pc := modeAfterDPC mode, time := (hybQueryNextCfg w cQ q (M.rEq q ▸ ans)).time + 1 }
    have hLS₂ : HybLockstepCfg w cap0 abortPC (B_used + 18) mode c₂ d₂ :=
      { hpc_eq := hpc2
        hNotDispBody := by rcases hMode with rfl | rfl <;> (dsimp only [c₂, modeAfterDPC, queryDispatchLen]; omega)
        hTmp3At9 := by intro h9; rcases hMode with rfl | rfl <;> (dsimp only [c₂, modeAfterDPC, queryDispatchLen] at h9; omega)
        hDataFits := hDF₂, hCapInv := hCap₂
        hMem := by
          rw [hmem2, hSaveOutD1]; dsimp only [dNext₁, c₂, hybQueryNextCfg]
          rw [hMemQ, hTmp2Q, writeWords_zero_cons, ← hWsEq]
        hRegs := fun rg => by
          dsimp only [c₂, hybQueryNextCfg]
          by_cases h1 : rg = regTmp1
          · subst h1; change d₂.data.regs regTmp1 = _
            rw [Function.update_of_ne (sysReg_ne (by decide)), hT1_2, hSavePtrD1]
          · by_cases h2 : rg = regALen
            · subst h2; change d₂.data.regs regALen = _
              rw [Function.update_of_ne (sysReg_ne (by decide)), hAL_2, hSaveLenD1]
            · by_cases h3 : rg = regTmp2
              · subst h3; change d₂.data.regs regTmp2 = _
                rw [Function.update_of_ne (sysReg_ne (by decide)), hT2_2, hSaveOutD1]
              · by_cases h4 : rg = regOutLen
                · subst h4; change d₂.data.regs regOutLen = _
                  rw [Function.update_self, hOL_2, hOutLenD1]; dsimp [bits₀] at hBitsLen; omega
                · by_cases h5 : mode = .twoSum ∧ rg = regCur
                  · rcases h5 with ⟨hMT, rfl⟩; change d₂.data.regs regCur = _
                    rw [Function.update_of_ne (sysReg_ne (by decide)), hCur_2 hMT, hCurZero hMT]
                  · have h5' : mode = .twoSum → rg ≠ regCur := fun hMT hEq => h5 ⟨hMT, hEq⟩
                    rw [Function.update_of_ne h4, hOth_2 rg h1 h2 h3 h4 h5']
                    dsimp only [dNext₁, hybQueryNextCfg]
                    rw [Function.update_of_ne (show castReg16 rg ≠ regOutLen from fun h => h4 (castReg16_injective h))]
                    exact hRegsOther rg h1 h2 h3 h5'
        hQueries := by rw [hq2]; dsimp [dNext₁, c₂, hybQueryNextCfg]; rw [hQueriesQ]
        hTime := by
          rw [ht2]; dsimp [dNext₁, c₂, hybQueryNextCfg]; rw [hALenQ]
          have hWsL : ws₀.length = ws₁.length + 1 := hWsLen
          dsimp [nw, n, ws₀, ws₁, bits₀, bits₁] at hNwEq hWsL ⊢; omega
        hTouched := DetSteps.touched_lt sPost hTch₁ }
    have hContRes := hCont fuel₂ c₂ d₂ (by omega) h18Le hLS₂ hHalts₂ hCB₂
    refine ⟨hF1', by rw [hTmp2Q]; exact hF2', by dsimp [dNext₁] at hTDPost; omega, ?_, ?_⟩
    · rw [DetSteps.ramExec_eq sPost]; exact hContRes.1
    · intro _; rw [DetSteps.ramExec_eq sPost, hRun₁Eq]; exact hContRes.2
  refine ⟨fun o' ho' => ?_, ?_⟩
  · rw [hExecD, simulateQ_bind, simulateQ_spec_query] at ho'
    dsimp only [restrictAnsAt] at ho'; rw [map_eq_bind_pure_comp, bind_assoc, mem_support_bind_iff] at ho'
    obtain ⟨⟨ans, hHead⟩, _, hCont'⟩ := ho'; simp only [Function.comp_apply, pure_bind] at hCont'
    obtain ⟨hF1', hF2', hTD', hSupp, _⟩ := hPerAns ans hHead
    simp only [hF1', hF2', hTD', and_self, ↓reduceIte] at hCont'; exact hSupp o' hCont'
  · rw [hybDispatch_mapR_eq M hSimRun₀, hExecD, map_bind, simulateQ_bind, simulateQ_spec_query]
    dsimp only [restrictAnsAt]; rw [map_eq_bind_pure_comp, bind_assoc]
    refine congrArg _ (funext fun ⟨ans, hCap₁⟩ => ?_); simp only [Function.comp_apply, pure_bind]
    have hHead : ShortAnsAt spec₁ bHead₁ (M.mapQ q) ans := by
      unfold ShortAnsAt at hCap₁ ⊢; have := hCapLeHead (M.mapQ q); omega
    obtain ⟨hF1', hF2', hTD', _, hEq⟩ := hPerAns ans hHead
    simp only [hF1', hF2', hTD', and_self, ↓reduceIte]; exact hEq hCap₁

private theorem hybDispatch_chain_query {ι₀ ι₁ : Type}
    {spec₀ : OracleSpec.{0, 0} ι₀} {spec₁ : OracleSpec.{0, 0} ι₁}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {bCap₁ bHead₁ : spec₁.Domain → ℕ}
    {r_A w slotWords cap0 abortPC T₀ T' Q₀ ℓ kPt qLenMax B₀ B_used B_rem fuelQ : ℕ}
    {kind : GuardKind} {mode : CapMode} {clsPred₁ : Fin 4 → spec₁.Domain → Bool}
    {isScanned : spec₁.Domain → Bool} {Pt : Type} [BitCodec Pt]
    {p₀ : RAMProgram (linkRegs rChain r_A)} {p' : RAMProgram (linkRegs rChain (r_A + 16))}
    (G_geom : BankGeom w slotWords) (hMode : mode = .one ∨ mode = .twoSum)
    (M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w mode clsPred₁)
    (hSpec : GuardClass0Spec spec₁ bCap₁ bHead₁ kind ℓ Pt (clsPred₁ 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    (hNE_cap₀ : ShortAnsNonemptyAt spec₀ bCap₀)
    (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    {P₀ : spec₀.Domain → Bool}
    (hB₀ : CfgQueryBudget spec₀ w p₀ T₀ P₀
      (CapCfgInv mode 6 [(8, regALen, regOutLen, abortPC)] (ConstBootInv 0 cap0))
      (CapCfgB mode 6 [(8, regALen, regOutLen, abortPC)] 0 cap0))
    (hT' : T₀ + B₀ + abortOnceCost w ℓ qLenMax + 16 ≤ T')
    (hBSum : B_used + B_rem ≤ B₀)
    (hPCls : p'[class0JumpPC mode]? = some (.jump (p₀.length + 14)))
    (hPost : ProgAt p' (p₀.length + 14)
      (hybPostCheckCode (r_A := r_A) mode (p₀.length + 14 + hybPostCheckLen mode)))
    (hGuard : ProgAt p' (p₀.length + 14 + hybPostCheckLen mode)
      (guardTailCode (r_A := r_A) kind w ℓ kPt (p₀.length + 14 + hybPostCheckLen mode)
        (modeAfterDPC mode) abortPC))
    (hAbortP' : ProgAt p' abortPC (abortHaltCode (r_A := r_A + 16) w slotWords))
    {cQ : RAMCfg (linkRegs rChain r_A)} {dQ : RAMCfg (linkRegs rChain (r_A + 16))}
    {q : spec₀.Domain} {rem : List Bool}
    (hpcQ : dQ.pc = cQ.pc)
    (hpcJump : cQ.pc + 1 = class0JumpPC mode)
    (hp₀Q : p₀[cQ.pc]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hp₀Jump : p₀[class0JumpPC mode]? = some (.jump (modeAfterDPC mode)))
    (hp'Q : p'[dQ.pc]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hDataFitsQ : RAMDataFits w cQ.data)
    (hCapInvQ : CapCfgInv mode 6 [(8, regALen, regOutLen, abortPC)] (ConstBootInv 0 cap0) cQ)
    (hZeroQ : cQ.data.regs regZero = 0) (hOneQ : cQ.data.regs regOne = 1)
    (hMemQ : dQ.data.mem = cQ.data.mem)
    (hRegsQ : ∀ rg : Fin (linkRegs rChain r_A), dQ.data.regs (castReg16 rg) = cQ.data.regs rg)
    (hQueriesQ : dQ.queries = cQ.queries)
    (hTimeQ : dQ.time ≤ cQ.time + B_used + 4)
    (hTouchedQ : ∀ x ∈ dQ.touched, x < 2 ^ w)
    (hFlagQ : dQ.data.regs rHybFlag = 0)
    (hDec₀ : BitCodec.decode (α := spec₀.Domain)
      (unpackWords w cQ.data.mem (cQ.data.regs regTmp1) (cQ.data.regs regALen)) = some (q, rem))
    (hPref : M.isPref q = false)
    (hClsTrue : clsPred₁ 0 (M.mapQ q) = true)
    (hHaltsQ : ramRunHaltsAt spec₀ w p₀ T₀ Q₀ (15 * bankSz w) bCap₀
      (fun s => ∀ a ∈ s, a < 15 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (fuelQ + 1) cQ)
    (hCBQ : HybCompGuardBudget M isScanned qLenMax
      (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
        (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuelQ + 1) cQ)) B_rem)
    (hCont : ∀ (fuel₂ : ℕ) (c₂ : RAMCfg (linkRegs rChain r_A)) (d₂ : RAMCfg (linkRegs rChain (r_A + 16))),
      fuel₂ < fuelQ + 1 → 5 + guardStepCost isScanned w (M.mapQ q) ≤ B_rem →
      HybLockstepCfg w cap0 abortPC (B_used + (5 + guardStepCost isScanned w (M.mapQ q))) mode c₂ d₂ →
      ramRunHaltsAt spec₀ w p₀ T₀ Q₀ (15 * bankSz w) bCap₀
        (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel₂ c₂ →
      HybCompGuardBudget M isScanned qLenMax
        (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₂ c₂))
        (B_rem - (5 + guardStepCost isScanned w (M.mapQ q))) →
      (∀ o ∈ support (simulateQ (restrictAnsAt (spec := spec₁) bHead₁)
          (ramExec (spec := spec₁) w p' T' d₂)),
        ∃ out d_end, o = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
          d_end.touched.card ≤ 2 ^ w ∧
          (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
      simulateQ (restrictAnsAt (spec := spec₁) bCap₁)
        (decodeBoolOpt_s <$> ramExec (spec := spec₁) w p' T' d₂) =
      simulateQ M.restrictImpl
        (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₂ c₂))) :
    (∀ o ∈ support (simulateQ (restrictAnsAt (spec := spec₁) bHead₁)
        (ramExec (spec := spec₁) w p' T' dQ)),
      ∃ out d_end, o = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
        d_end.touched.card ≤ 2 ^ w ∧
        (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
    simulateQ (restrictAnsAt (spec := spec₁) bCap₁)
      (decodeBoolOpt_s <$> ramExec (spec := spec₁) w p' T' dQ) =
    simulateQ M.restrictImpl
      (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
        (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuelQ + 1) cQ)) := by
  have hw64 : 64 ≤ w := G_geom.hw_lo; have hw192 : w ≤ 192 := G_geom.hw_hi; have hw0 : 0 < w := by omega
  let a := cQ.data.regs regTmp1; let n := cQ.data.regs regALen; let o := cQ.data.regs regTmp2
  let nw := wordsFor w n
  obtain ⟨hPreT₀, hFitIn, hCapAnsOK, hSimRun₀⟩ := hybQueryStep0_facts hp₀Q hDec₀ hHaltsQ
  obtain ⟨_, hDec₁⟩ := M.nonpref_word0_pos q cQ.data.mem a n rem hPref hDataFitsQ.2 hDec₀
  rw [hSimRun₀] at hCBQ
  simp only [HybCompGuardBudget, OracleComp.construct_query_bind, hPref, Bool.false_eq_true,
    ↓reduceIte, hClsTrue] at hCBQ
  obtain ⟨hQLenLe, hGCostLe, hCBCont⟩ := hCBQ
  obtain ⟨ans₀, hSh₀⟩ := hNE_cap₀ q
  obtain ⟨_, _, _, _, hAns₀⟩ := hCapAnsOK ans₀ hSh₀
  have hHalts₁_0 := hHaltsQ.2.2.2.2.2 (.next (hybQueryNextCfg w cQ q ans₀)) hAns₀
  have hQ1Le : cQ.queries + 1 ≤ Q₀ ∧ o < 15 * bankSz w := by
    cases fuelQ with
    | zero => exact False.elim hHalts₁_0
    | succ _ =>
        let ans₁ : spec₁.Range (M.mapQ q) := (M.rEq q).symm ▸ ans₀
        have hAnsEq0 : (M.rEq q) ▸ ans₁ = ans₀ :=
          (show ∀ {α β : Type} (h : α = β) (x : β), h ▸ (h.symm ▸ x) = x by rintro _ _ rfl _; rfl) (M.rEq q) ans₀
        have hBitsEq0 : BitCodec.encode (⟨q, ans₀⟩ : Σ q', spec₀.Range q') =
            BitCodec.encode (⟨M.mapQ q, ans₁⟩ : Σ q', spec₁.Range q') := by
          rw [← hAnsEq0]; exact M.encode_ans_nonpref q ans₁ hPref
        have hPos0 : 1 ≤ (packBits w (BitCodec.encode (⟨q, ans₀⟩ : Σ q', spec₀.Range q'))).length := by
          rw [packBits_length hw0, hBitsEq0]; unfold wordsFor
          simp only [show ¬ w = 0 by omega, ↓reduceIte]
          have := hSpec.nonempty_bits (M.mapQ q) ans₁ hClsTrue
          exact Nat.div_pos (by omega) hw0
        have hoIn : o ∈ (hybQueryNextCfg w cQ q ans₀).touched := by
          dsimp [hybQueryNextCfg]; exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
        exact ⟨hHalts₁_0.2.1, hHalts₁_0.2.2.2.1 o hoIn⟩
  obtain ⟨hFitHeadMax, hFitOutMax⟩ := hAbortFit o hQ1Le.2
  have hDA : dQ.data.regs regTmp1 = a := hRegsQ regTmp1
  have hDN : dQ.data.regs regALen = n := hRegsQ regALen
  have hDO : dQ.data.regs regTmp2 = o := hRegsQ regTmp2
  have hExecD := hybExecQueryD_eq (w := w) (T' := T') hp'Q (by unfold abortOnceCost at hT'; omega)
    (by rw [hDN]; dsimp only [n] at *; unfold abortOnceCost at hT'; omega)
    (by rw [hDA, hDN]; exact hFitIn) (by rw [hMemQ, hDA, hDN]; exact hDec₁)
  have hGuardOnHead : ∀ (ans : spec₁.Range (M.mapQ q)), ShortAnsAt spec₁ bHead₁ (M.mapQ q) ans →
      let ok := Classical.propDecidable (ShortAnsAt spec₁ bCap₁ (M.mapQ q) ans)
      let bits := BitCodec.encode (⟨M.mapQ q, ans⟩ : Σ q', spec₁.Range q')
      let ws := packBits w bits
      Fits w bits.length ∧ Fits w (dQ.data.regs regTmp2 + ws.length) ∧
      (hybQueryNextCfg w dQ (M.mapQ q) ans).time ≤ T' ∧
      ∃ (d₃ : RAMCfg (linkRegs rChain (r_A + 16))),
        ramExec (spec := spec₁) w p' T' (hybQueryNextCfg w dQ (M.mapQ q) ans) =
          ramExec (spec := spec₁) w p' T' d₃ ∧
        d₃.pc = (if @decide (ShortAnsAt spec₁ bCap₁ (M.mapQ q) ans) ok then modeAfterDPC mode else abortPC) ∧
        d₃.time ≤ dQ.time + 1 + nw + ws.length + 2 + guardStepCost isScanned w (M.mapQ q) ∧
        d₃.time + 4 ≤ T' ∧ d₃.queries = dQ.queries + 1 ∧
        d₃.data.mem = writeWords cQ.data.mem o ws ∧
        (∀ rg : Fin (linkRegs rChain r_A),
          d₃.data.regs (castReg16 rg) = (hybQueryNextCfg w cQ q (M.rEq q ▸ ans)).data.regs rg) ∧
        (∀ x ∈ d₃.touched, x < 2 ^ w) := by
    intro ans hHead ok bits ws
    have hPairLe := hSpec.headline_pair_len_le (M.mapQ q) ans hClsTrue hHead
    have hBitsMax : bits.length ≤ 3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8 := by
      dsimp only [bits]; clear * - hPairLe hQLenLe; omega
    have hWsMax : ws.length ≤ wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) := by
      dsimp [ws]; rw [packBits_length hw0]; exact wordsFor_mono w hBitsMax
    have hFBits : Fits w bits.length := lt_of_le_of_lt hBitsMax hFitHeadMax
    have hFOut : Fits w (o + ws.length) := lt_of_le_of_lt (Nat.add_le_add_left hWsMax o) hFitOutMax
    have hGCostMax : guardStepCost isScanned w (M.mapQ q) ≤ 5 * wordsFor w qLenMax + 1600 := by
      unfold guardStepCost; split_ifs
      · have hWM := wordsFor_mono w hQLenLe; clear * - hWM; omega
      · clear * -; omega
    have hTimeBudgetAll : (dQ.time + 1 + nw + ws.length) + 2 +
        guardStepCost isScanned w (M.mapQ q) + 4 ≤ T' := by
      dsimp only [nw, n] at hPreT₀ ⊢
      unfold abortOnceCost at hT'; clear * - hTimeQ hPreT₀ hBSum hWsMax hGCostMax hT'; omega
    let dNext₁ := hybQueryNextCfg w dQ (M.mapQ q) ans
    have hZeroD1 : dNext₁.data.regs regZero = 0 := by
      dsimp [dNext₁, hybQueryNextCfg]; rw [Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regOutLen)]
      exact (hRegsQ regZero).trans hZeroQ
    have hFlagD1 : dNext₁.data.regs rHybFlag = 0 := by
      dsimp [dNext₁, hybQueryNextCfg]; rw [Function.update_of_ne (show rHybFlag ≠ regOutLen from gReg_ne_sysReg _ _)]; exact hFlagQ
    let guardPC := p₀.length + 14 + hybPostCheckLen mode
    let d₂ := { dNext₁ with pc := guardPC, time := dNext₁.time + 2 }
    have sJump := hybPostCheck_chain_detSteps (w := w) (guardPC := guardPC) (maxTime := T') hPCls hPost dNext₁
      (by dsimp [dNext₁, hybQueryNextCfg]; rw [hpcQ]; exact hpcJump)
      hZeroD1 hFlagD1 (by dsimp [dNext₁, hybQueryNextCfg, nw, n, ws, bits] at hTimeBudgetAll ⊢; rw [hDN]; dsimp only [n]; omega)
    have hTch₁ : ∀ x ∈ dNext₁.touched, x < 2 ^ w := by
      intro x hx; dsimp [dNext₁, hybQueryNextCfg] at hx; rw [hDA, hDN, hDO] at hx
      rcases Finset.mem_union.1 hx with hx12 | hx3
      · rcases Finset.mem_union.1 hx12 with hx1 | hx2
        · exact hTouchedQ x hx1
        · exact lt_trans (Finset.mem_Ico.1 hx2).2 hFitIn
      · exact lt_trans (Finset.mem_Ico.1 hx3).2 hFOut
    have hInv₂ : GuardMemInv w o bits (writeWords dQ.data.mem o ws) dNext₁.touched d₂ :=
      { hZero := hZeroD1
        hOne := by
          dsimp [d₂, dNext₁, hybQueryNextCfg]; rw [Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regOutLen)]
          exact (hRegsQ regOne).trans hOneQ
        hTmp2 := by
          dsimp [d₂, dNext₁, hybQueryNextCfg]; rw [Function.update_of_ne (sysReg_ne (by decide) : regTmp2 ≠ regOutLen)]
          exact hRegsQ regTmp2
        hOutLen := by dsimp [d₂, dNext₁, hybQueryNextCfg, bits]; simp
        hMemEq := by dsimp [d₂, dNext₁, hybQueryNextCfg]; rw [hDO]
        hWords := fun wi hwi => writeWords_in dQ.data.mem o ws wi hwi
        hFitBits := hFBits, hFitOut := hFOut
        hIcoSub := by dsimp [dNext₁, hybQueryNextCfg]; rw [hDO]; exact Finset.subset_union_right
        hTouched := rfl }
    obtain ⟨_, d₃, _, sG, hpc₃, ht₃, hInv₃, hCast₃⟩ :=
      guardTailCode_detSteps hSpec hPtEq hkPt T' hw64 hw192 hEllFit
        hGuard (M.mapQ q) ans hClsTrue hHead d₂ hInv₂ rfl
        (by dsimp [d₂, dNext₁, hybQueryNextCfg, nw, n, ws, bits] at hTimeBudgetAll ⊢; rw [hDN]; dsimp only [n]; omega)
    have hBitsEq : BitCodec.encode (⟨q, M.rEq q ▸ ans⟩ : Σ q', spec₀.Range q') = bits :=
      M.encode_ans_nonpref q ans hPref
    have ht₃' : d₃.time ≤ dQ.time + 1 + nw + ws.length + 2 + guardStepCost isScanned w (M.mapQ q) := by
      dsimp [d₂, dNext₁, hybQueryNextCfg] at ht₃; rw [hDN] at ht₃; exact ht₃
    refine ⟨hFBits, by rw [hDO]; exact hFOut,
      by dsimp [hybQueryNextCfg, nw, n, ws, bits] at hTimeBudgetAll ⊢; rw [hDN]; dsimp only [n]; omega,
      d₃, DetSteps.ramExec_eq (sJump.trans sG), hpc₃, ht₃',
      by clear * - ht₃' hTimeBudgetAll; omega,
      DetSteps.queries_eq (sJump.trans sG), by rw [hInv₃.hMemEq, hMemQ],
      fun rg => (hCast₃ rg).trans (by
        dsimp [d₂, dNext₁, hybQueryNextCfg]; rw [hBitsEq]
        have := update_castReg16_apply_s dQ.data.regs
          (regOutLen (r_R := rChain) (r_A := r_A)) rg bits.length
        simpa [Function.update_apply, hRegsQ] using this),
      DetSteps.touched_lt (sJump.trans sG) hTch₁⟩
  have hOnCapAns : ∀ (ans : spec₁.Range (M.mapQ q)) (_hSh₁ : ShortAnsAt spec₁ bCap₁ (M.mapQ q) ans)
      (d₃ : RAMCfg (linkRegs rChain (r_A + 16))),
      d₃.pc = modeAfterDPC mode →
      d₃.time ≤ dQ.time + 1 + nw +
        (packBits w (BitCodec.encode (⟨M.mapQ q, ans⟩ : Σ q', spec₁.Range q'))).length +
        2 + guardStepCost isScanned w (M.mapQ q) →
      d₃.queries = dQ.queries + 1 →
      d₃.data.mem = writeWords cQ.data.mem o
        (packBits w (BitCodec.encode (⟨M.mapQ q, ans⟩ : Σ q', spec₁.Range q'))) →
      (∀ rg : Fin (linkRegs rChain r_A),
        d₃.data.regs (castReg16 rg) = (hybQueryNextCfg w cQ q (M.rEq q ▸ ans)).data.regs rg) →
      (∀ x ∈ d₃.touched, x < 2 ^ w) →
      (∀ o' ∈ support (simulateQ (restrictAnsAt (spec := spec₁) bHead₁)
          (ramExec (spec := spec₁) w p' T' d₃)),
        ∃ out d_end, o' = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
          d_end.touched.card ≤ 2 ^ w ∧
          (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
      simulateQ (restrictAnsAt (spec := spec₁) bCap₁)
        (decodeBoolOpt_s <$> ramExec (spec := spec₁) w p' T' d₃) =
      simulateQ M.restrictImpl
        (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuelQ
            (hybQueryNextCfg w cQ q (M.rEq q ▸ ans)))) := by
    intro ans hSh₁ d₃ hpc₃ ht₃ hq₃ hMem₃ hRegs₃ hTch₃
    have hSh₀ : ShortAnsAt spec₀ bCap₀ q (M.rEq q ▸ ans) := M.budget_cap q ans hSh₁
    obtain ⟨_, _, _, hSupp₀, hAns₀_u⟩ := hCapAnsOK (M.rEq q ▸ ans) hSh₀
    obtain ⟨fuel₂, hFuelEq, _, hRun₁Eq, hDF₂, hCap₂, hHalts₂⟩ :=
      hybJumpStep0_advance hB₀ (by dsimp [hybQueryNextCfg]; rwa [hpcJump])
        (ramDataFits_of_stepWithin_shim hDataFitsQ hSupp₀) (hB₀.inv_next hCapInvQ hSupp₀)
        (hHaltsQ.2.2.2.2.2 (.next (hybQueryNextCfg w cQ q (M.rEq q ▸ ans))) hAns₀_u)
    have hCB₂ := hCBCont ⟨M.rEq q ▸ ans, hSh₀⟩
    have hBitsEq := M.encode_ans_nonpref q ans hPref
    rw [hRun₁Eq] at hCB₂ ⊢
    let c₂ := { hybQueryNextCfg w cQ q (M.rEq q ▸ ans) with
      pc := modeAfterDPC mode, time := (hybQueryNextCfg w cQ q (M.rEq q ▸ ans)).time + 1 }
    exact hCont fuel₂ c₂ d₃ (by omega) hGCostLe
      { hpc_eq := hpc₃
        hNotDispBody := by rcases hMode with rfl | rfl <;> (dsimp only [c₂, modeAfterDPC, queryDispatchLen]; omega)
        hTmp3At9 := by intro h9; rcases hMode with rfl | rfl <;> (dsimp only [c₂, modeAfterDPC, queryDispatchLen] at h9; omega)
        hDataFits := hDF₂, hCapInv := hCap₂
        hMem := by rw [hMem₃]; dsimp [c₂, hybQueryNextCfg]; rw [hBitsEq]
        hRegs := hRegs₃
        hQueries := by dsimp [c₂, hybQueryNextCfg]; rw [hq₃, hQueriesQ]
        hTime := by dsimp [c₂, hybQueryNextCfg, nw, n] at *; rw [hBitsEq]; omega
        hTouched := hTch₃ }
      hHalts₂ hCB₂
  refine ⟨fun o' ho' => ?_, ?_⟩
  · rw [hExecD, simulateQ_bind, simulateQ_spec_query] at ho'
    dsimp only [restrictAnsAt] at ho'; rw [map_eq_bind_pure_comp, bind_assoc, mem_support_bind_iff] at ho'
    obtain ⟨⟨ans, hHead⟩, _, hCont'⟩ := ho'; simp only [Function.comp_apply, pure_bind] at hCont'
    obtain ⟨hFBits, hFOut, hTD₁, d₃, hEx₁₃, hpc₃, ht₃, ht₃Ab, hq₃, hMem₃, hRegs₃, hTch₃⟩ :=
      hGuardOnHead ans hHead
    simp only [hFBits, hFOut, hTD₁, and_self, ↓reduceIte, hEx₁₃] at hCont'
    by_cases hSh : ShortAnsAt spec₁ bCap₁ (M.mapQ q) ans
    · simp only [hSh, decide_true, ↓reduceIte] at hpc₃
      exact (hOnCapAns ans hSh d₃ hpc₃ ht₃ hq₃ hMem₃ hRegs₃ hTch₃).1 o' hCont'
    · simp only [hSh, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc₃
      have hZero₃ : d₃.data.regs regZero = 0 := by
        change d₃.data.regs (castReg16 regZero) = 0; rw [hRegs₃ regZero]; dsimp [hybQueryNextCfg]
        rw [Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regOutLen)]; exact hZeroQ
      have hOne₃ : d₃.data.regs regOne = 1 := by
        change d₃.data.regs (castReg16 regOne) = 1; rw [hRegs₃ regOne]; dsimp [hybQueryNextCfg]
        rw [Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regOutLen)]; exact hOneQ
      obtain ⟨d_end, hAbEx, htEnd, hqEnd, hTchEnd, hDecEnd⟩ :=
        abortHaltCode_exec_lt_pow_s (spec := spec₁) G_geom hAbortP' d₃ hpc₃ hZero₃ hOne₃ hTch₃ ht₃Ab
      rw [hAbEx, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hCont'; subst hCont'
      exact ⟨[false], d_end, rfl, by omega, by rw [hqEnd, hq₃, hQueriesQ]; exact hQ1Le.1,
        card_le_two_pow_of_lt hTchEnd, ⟨false, [], hDecEnd⟩⟩
  · rw [hybDispatch_mapR_eq M hSimRun₀, hExecD, map_bind, simulateQ_bind, simulateQ_spec_query]
    dsimp only [restrictAnsAt]; rw [map_eq_bind_pure_comp, bind_assoc]
    refine congrArg _ (funext fun ⟨ans, hSh⟩ => ?_); simp only [Function.comp_apply, pure_bind]
    have hHead : ShortAnsAt spec₁ bHead₁ (M.mapQ q) ans := by
      unfold ShortAnsAt at hSh ⊢; have := hSpec.bCap_le_bHeadline (M.mapQ q); omega
    obtain ⟨hFBits, hFOut, hTD₁, d₃, hEx₁₃, hpc₃, ht₃, _, hq₃, hMem₃, hRegs₃, hTch₃⟩ :=
      hGuardOnHead ans hHead
    simp only [hSh, decide_true, ↓reduceIte] at hpc₃
    simp only [hFBits, hFOut, hTD₁, and_self, ↓reduceIte, hEx₁₃]
    exact (hOnCapAns ans hSh d₃ hpc₃ ht₃ hq₃ hMem₃ hRegs₃ hTch₃).2

private theorem hybDispatch_chal_query {ι₀ ι₁ : Type}
    {spec₀ : OracleSpec.{0, 0} ι₀} {spec₁ : OracleSpec.{0, 0} ι₁}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {bCap₁ bHead₁ : spec₁.Domain → ℕ}
    {r_A w cap0 abortPC T₀ T' Q₀ ℓ qLenMax B₀ B_used B_rem fuelQ : ℕ}
    {kind : GuardKind} {clsPred₁ : Fin 4 → spec₁.Domain → Bool}
    {isScanned : spec₁.Domain → Bool} {Pt : Type} [BitCodec Pt]
    {p₀ : RAMProgram (linkRegs rChain r_A)} {p' : RAMProgram (linkRegs rChain (r_A + 16))}
    (M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w .twoSum clsPred₁)
    (hSpec : GuardClass0Spec spec₁ bCap₁ bHead₁ kind ℓ Pt (clsPred₁ 0) isScanned)
    {P₀ : spec₀.Domain → Bool}
    (hB₀ : CfgQueryBudget spec₀ w p₀ T₀ P₀
      (CapCfgInv .twoSum 6 [(8, regALen, regOutLen, abortPC)] (ConstBootInv 0 cap0))
      (CapCfgB .twoSum 6 [(8, regALen, regOutLen, abortPC)] 0 cap0))
    (hT' : T₀ + B₀ + abortOnceCost w ℓ qLenMax + 16 ≤ T')
    (hBSum : B_used + B_rem ≤ B₀)
    {cQ : RAMCfg (linkRegs rChain r_A)} {dQ : RAMCfg (linkRegs rChain (r_A + 16))}
    {q : spec₀.Domain} {rem : List Bool}
    (hpcC : cQ.pc = 15) (hpcD : dQ.pc = 15)
    (hp₀Q : p₀[15]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hp₀J : p₀[16]? = some (.jump 21))
    (hp'Q : p'[15]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hp'J : p'[16]? = some (.jump 21))
    (hDataFitsQ : RAMDataFits w cQ.data)
    (hCapInvQ : CapCfgInv .twoSum 6 [(8, regALen, regOutLen, abortPC)] (ConstBootInv 0 cap0) cQ)
    (hMemQ : dQ.data.mem = cQ.data.mem)
    (hRegsQ : ∀ rg : Fin (linkRegs rChain r_A), dQ.data.regs (castReg16 rg) = cQ.data.regs rg)
    (hQueriesQ : dQ.queries = cQ.queries)
    (hTimeQ : dQ.time ≤ cQ.time + B_used + 4)
    (hTouchedQ : ∀ x ∈ dQ.touched, x < 2 ^ w)
    (hDec₀ : BitCodec.decode (α := spec₀.Domain)
      (unpackWords w cQ.data.mem (cQ.data.regs regTmp1) (cQ.data.regs regALen)) = some (q, rem))
    (hPref : M.isPref q = false)
    (hClsFalse : clsPred₁ 0 (M.mapQ q) = false)
    (hHaltsQ : ramRunHaltsAt spec₀ w p₀ T₀ Q₀ (15 * bankSz w) bCap₀
      (fun s => ∀ a ∈ s, a < 15 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (fuelQ + 1) cQ)
    (hCBQ : HybCompGuardBudget M isScanned qLenMax
      (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
        (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuelQ + 1) cQ)) B_rem)
    (hCont : ∀ (fuel₂ : ℕ) (c₂ : RAMCfg (linkRegs rChain r_A)) (d₂ : RAMCfg (linkRegs rChain (r_A + 16))),
      fuel₂ < fuelQ + 1 → 4 ≤ B_rem →
      HybLockstepCfg w cap0 abortPC (B_used + 4) .twoSum c₂ d₂ →
      ramRunHaltsAt spec₀ w p₀ T₀ Q₀ (15 * bankSz w) bCap₀
        (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel₂ c₂ →
      HybCompGuardBudget M isScanned qLenMax
        (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₂ c₂)) (B_rem - 4) →
      (∀ o ∈ support (simulateQ (restrictAnsAt (spec := spec₁) bHead₁)
          (ramExec (spec := spec₁) w p' T' d₂)),
        ∃ out d_end, o = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
          d_end.touched.card ≤ 2 ^ w ∧
          (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
      simulateQ (restrictAnsAt (spec := spec₁) bCap₁)
        (decodeBoolOpt_s <$> ramExec (spec := spec₁) w p' T' d₂) =
      simulateQ M.restrictImpl
        (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₂ c₂))) :
    (∀ o ∈ support (simulateQ (restrictAnsAt (spec := spec₁) bHead₁)
        (ramExec (spec := spec₁) w p' T' dQ)),
      ∃ out d_end, o = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
        d_end.touched.card ≤ 2 ^ w ∧
        (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
    simulateQ (restrictAnsAt (spec := spec₁) bCap₁)
      (decodeBoolOpt_s <$> ramExec (spec := spec₁) w p' T' dQ) =
    simulateQ M.restrictImpl
      (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
        (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuelQ + 1) cQ)) := by
  let a := cQ.data.regs regTmp1; let n := cQ.data.regs regALen; let o := cQ.data.regs regTmp2
  obtain ⟨hPreT₀, hFitIn, hCapAnsOK, hSimRun₀⟩ :=
    hybQueryStep0_facts (hpcC ▸ hp₀Q) hDec₀ hHaltsQ
  obtain ⟨_, hDec₁⟩ := M.nonpref_word0_pos q cQ.data.mem a n rem hPref hDataFitsQ.2 hDec₀
  rw [hSimRun₀] at hCBQ
  simp only [HybCompGuardBudget, OracleComp.construct_query_bind, hPref, hClsFalse,
    Bool.false_eq_true, ↓reduceIte] at hCBQ
  obtain ⟨h4Le, hCBCont⟩ := hCBQ
  have hBudEq : bHead₁ (M.mapQ q) = bCap₁ (M.mapQ q) := hSpec.bHeadline_eq_of_not_cls0 (M.mapQ q) hClsFalse
  have hShortIff : ∀ ans, ShortAnsAt spec₁ bHead₁ (M.mapQ q) ans ↔ ShortAnsAt spec₁ bCap₁ (M.mapQ q) ans := by
    intro ans; unfold ShortAnsAt; rw [hBudEq]
  have hDA : dQ.data.regs regTmp1 = a := hRegsQ regTmp1
  have hDN : dQ.data.regs regALen = n := hRegsQ regALen
  have hDO : dQ.data.regs regTmp2 = o := hRegsQ regTmp2
  have hExecD := hybExecQueryD_eq (w := w) (T' := T') (hpcD ▸ hp'Q) (by unfold abortOnceCost at hT'; omega)
    (by rw [hDN]; dsimp only [n] at *; unfold abortOnceCost at hT'; omega)
    (by rw [hDA, hDN]; exact hFitIn) (by rw [hMemQ, hDA, hDN]; exact hDec₁)
  have hPerCap : ∀ (ans : spec₁.Range (M.mapQ q)) (_hSh₁ : ShortAnsAt spec₁ bCap₁ (M.mapQ q) ans),
      let bits := BitCodec.encode (⟨M.mapQ q, ans⟩ : Σ q', spec₁.Range q')
      let ws := packBits w bits
      Fits w bits.length ∧ Fits w (dQ.data.regs regTmp2 + ws.length) ∧
      (hybQueryNextCfg w dQ (M.mapQ q) ans).time ≤ T' ∧
      (∀ o' ∈ support (simulateQ (restrictAnsAt (spec := spec₁) bHead₁)
          (ramExec (spec := spec₁) w p' T' (hybQueryNextCfg w dQ (M.mapQ q) ans))),
        ∃ out d_end, o' = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
          d_end.touched.card ≤ 2 ^ w ∧
          (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
      simulateQ (restrictAnsAt (spec := spec₁) bCap₁)
        (decodeBoolOpt_s <$> ramExec (spec := spec₁) w p' T' (hybQueryNextCfg w dQ (M.mapQ q) ans)) =
      simulateQ M.restrictImpl
        (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuelQ
            (hybQueryNextCfg w cQ q (M.rEq q ▸ ans)))) := by
    intro ans hSh₁ bits ws
    have hSh₀ : ShortAnsAt spec₀ bCap₀ q (M.rEq q ▸ ans) := M.budget_cap q ans hSh₁
    have hBitsEq := M.encode_ans_nonpref q ans hPref
    obtain ⟨hF1, hF2, hT0_a, hSupp₀, hAns₀⟩ := hCapAnsOK (M.rEq q ▸ ans) hSh₀
    rw [hBitsEq] at hF1 hF2
    obtain ⟨fuel₂, hFuelEq, _, hRun₁Eq, hDF₂, hCap₂, hHalts₂⟩ :=
      hybJumpStep0_advance hB₀ (by dsimp [hybQueryNextCfg]; rw [hpcC]; exact hp₀J)
        (ramDataFits_of_stepWithin_shim hDataFitsQ hSupp₀) (hB₀.inv_next hCapInvQ hSupp₀)
        (hHaltsQ.2.2.2.2.2 (.next (hybQueryNextCfg w cQ q (M.rEq q ▸ ans))) hAns₀)
    have hCB₂ := hCBCont ⟨M.rEq q ▸ ans, hSh₀⟩
    rw [hRun₁Eq] at hCB₂
    let dNext₁ := hybQueryNextCfg w dQ (M.mapQ q) ans
    have hTD1 : dNext₁.time + 1 ≤ T' := by
      dsimp [dNext₁, hybQueryNextCfg] at hT0_a ⊢; rw [hDN]; dsimp only [n]; rw [hBitsEq] at hT0_a
      unfold abortOnceCost at hT'; omega
    let d₂ := { dNext₁ with pc := 21, time := dNext₁.time + 1 }
    have sJ := detStep_jump_s w T' (c := dNext₁)
      (by dsimp [dNext₁, hybQueryNextCfg]; rw [hpcD]; exact hp'J) hTD1
    have hTch₂ : ∀ x ∈ d₂.touched, x < 2 ^ w := by
      intro x hx; dsimp [d₂, dNext₁, hybQueryNextCfg] at hx; rw [hDA, hDN, hDO] at hx
      rcases Finset.mem_union.1 hx with hx12 | hx3
      · rcases Finset.mem_union.1 hx12 with hx1 | hx2
        · exact hTouchedQ x hx1
        · exact lt_trans (Finset.mem_Ico.1 hx2).2 hFitIn
      · exact lt_trans (Finset.mem_Ico.1 hx3).2 hF2
    let c₂ := { hybQueryNextCfg w cQ q (M.rEq q ▸ ans) with
      pc := 21, time := (hybQueryNextCfg w cQ q (M.rEq q ▸ ans)).time + 1 }
    have hRes := hCont fuel₂ c₂ d₂ (by omega) h4Le
      { hpc_eq := rfl
        hNotDispBody := by dsimp [c₂, queryDispatchLen]; omega
        hTmp3At9 := by intro h9; dsimp [c₂] at h9; omega
        hDataFits := hDF₂, hCapInv := hCap₂
        hMem := by dsimp [d₂, dNext₁, c₂, hybQueryNextCfg]; rw [hMemQ, hDO, hBitsEq]
        hRegs := fun rg => by
          dsimp [d₂, dNext₁, c₂, hybQueryNextCfg]; rw [hBitsEq]
          have := update_castReg16_apply_s dQ.data.regs
            (regOutLen (r_R := rChain) (r_A := r_A)) rg bits.length
          simpa [Function.update_apply, hRegsQ] using this
        hQueries := by dsimp [d₂, dNext₁, c₂, hybQueryNextCfg]; rw [hQueriesQ]
        hTime := by dsimp [d₂, dNext₁, c₂, hybQueryNextCfg]; rw [hDN, hBitsEq]; dsimp only [n]; omega
        hTouched := hTch₂ }
      hHalts₂ hCB₂
    refine ⟨hF1, by rw [hDO]; exact hF2, by dsimp [dNext₁] at hTD1; omega, ?_, ?_⟩
    · rw [DetSteps.ramExec_eq sJ]; exact hRes.1
    · rw [DetSteps.ramExec_eq sJ, hRun₁Eq]; exact hRes.2
  refine ⟨fun o' ho' => ?_, ?_⟩
  · rw [hExecD, simulateQ_bind, simulateQ_spec_query] at ho'
    dsimp only [restrictAnsAt] at ho'; rw [map_eq_bind_pure_comp, bind_assoc, mem_support_bind_iff] at ho'
    obtain ⟨⟨ans, hHead⟩, _, hCont'⟩ := ho'; simp only [Function.comp_apply, pure_bind] at hCont'
    obtain ⟨hF1, hF2, hTD, hSupp, _⟩ := hPerCap ans ((hShortIff ans).1 hHead)
    simp only [hF1, hF2, hTD, and_self, ↓reduceIte] at hCont'; exact hSupp o' hCont'
  · rw [hybDispatch_mapR_eq M hSimRun₀, hExecD, map_bind, simulateQ_bind, simulateQ_spec_query]
    dsimp only [restrictAnsAt]; rw [map_eq_bind_pure_comp, bind_assoc]
    refine congrArg _ (funext fun ⟨ans, hSh₁⟩ => ?_); simp only [Function.comp_apply, pure_bind]
    obtain ⟨hF1, hF2, hTD, _, hEq⟩ := hPerCap ans hSh₁
    simp only [hF1, hF2, hTD, and_self, ↓reduceIte]; exact hEq

/-- Helper to extract `Fits w (o + 1)` from a halting prefix `.query` configuration `cQ`. -/
private theorem fit_out_succ_of_pref_halts {ι₀ ι₁ : Type}
    {spec₀ : OracleSpec.{0, 0} ι₀} {spec₁ : OracleSpec.{0, 0} ι₁}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {bCap₁ bHead₁ : spec₁.Domain → ℕ}
    {r_A w T₀ Q₀ S fuel : ℕ} {mode : CapMode} {clsPred₁ : Fin 4 → spec₁.Domain → Bool}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot (linkRegs rChain r_A) → Prop}
    {p₀ : RAMProgram (linkRegs rChain r_A)}
    (hw64 : 64 ≤ w)
    (M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w mode clsPred₁)
    (hNE_cap₀ : ShortAnsNonemptyAt spec₀ bCap₀)
    {cQ : RAMCfg (linkRegs rChain r_A)} {q : spec₀.Domain} {rem : List Bool}
    (hp₀Q : p₀[cQ.pc]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hDec₀ : BitCodec.decode (α := spec₀.Domain)
      (unpackWords w cQ.data.mem (cQ.data.regs regTmp1) (cQ.data.regs regALen)) = some (q, rem))
    (hPref : M.isPref q = true)
    (hHaltsQ : ramRunHaltsAt spec₀ w p₀ T₀ Q₀ S bCap₀ memOK post (fuel + 1) cQ) :
    Fits w (cQ.data.regs regTmp2 + 1) := by
  have hw0 : 0 < w := by omega
  obtain ⟨_, hNF⟩ := pc_lt_of_halts_s hHaltsQ
  have hPreT : cQ.time + (1 + wordsFor w (cQ.data.regs regALen)) ≤ T₀ := by
    by_contra h1; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin; rw [hp₀Q]
    simp [ramInstrPreCost, h1]
  have hFitIn : Fits w (cQ.data.regs regTmp1 + wordsFor w (cQ.data.regs regALen)) := by
    by_contra h1; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp₀Q]
    simp [ramInstrPreCost, hPreT, h1]
  obtain ⟨ans₀, hSh₀⟩ := hNE_cap₀ q
  have hF2 : Fits w (cQ.data.regs regTmp2 +
      (packBits w (BitCodec.encode (⟨q, ans₀⟩ : Σ q', spec₀.Range q'))).length) := by
    by_contra hBad; apply hNF; dsimp [supportAnsAt]
    have hRaw : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ cQ =
        ((OracleSpec.query (spec := unifSpec + spec₀) (.inr q) :
            OracleComp (unifSpec + spec₀) (spec₀.Range q)) >>= fun ans =>
          let bits := BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q')
          let ws := packBits w bits
          if Fits w bits.length ∧ Fits w (cQ.data.regs regTmp2 + ws.length) then
            let c' : RAMCfg (linkRegs rChain r_A) :=
              { pc := cQ.pc + 1
                data := ⟨Function.update cQ.data.regs regOutLen bits.length,
                  writeWords cQ.data.mem (cQ.data.regs regTmp2) ws⟩
                time := cQ.time + 1 + wordsFor w (cQ.data.regs regALen) + ws.length
                queries := cQ.queries + 1
                touched := cQ.touched ∪
                  Finset.Ico (cQ.data.regs regTmp1) (cQ.data.regs regTmp1 + wordsFor w (cQ.data.regs regALen)) ∪
                  Finset.Ico (cQ.data.regs regTmp2) (cQ.data.regs regTmp2 + ws.length) }
            if c'.time ≤ T₀ then pure (.next c') else pure .fault
          else pure .fault) := by
      unfold ramStepWithin ramStep
      simp only [hp₀Q, ramInstrPreCost, hPreT, hFitIn, hDec₀, ↓reduceIte, bind_assoc]
      refine congrArg _ (funext fun ans => ?_)
      by_cases hF : Fits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q')).length ∧
          Fits w (cQ.data.regs regTmp2 + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q'))).length)
      · simp only [hF, and_self, ↓reduceIte]
        by_cases hT : cQ.time + 1 + wordsFor w (cQ.data.regs regALen) +
            (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q', spec₀.Range q'))).length ≤ T₀ <;>
          simp [hT, Finset.union_assoc]
      · simp [hF]
    rw [hRaw, simulateQ_bind, simulateQ_spec_query]
    dsimp only [restrictAnsAt]
    rw [map_eq_bind_pure_comp, bind_assoc, mem_support_bind_iff]
    exact ⟨⟨ans₀, hSh₀⟩, by simp, by simp [hBad]⟩
  let ans₁ : spec₁.Range (M.mapQ q) := (M.rEq q).symm ▸ ans₀
  have hAnsEq : (M.rEq q) ▸ ans₁ = ans₀ :=
    (show ∀ {α β : Type} (h : α = β) (x : β), h ▸ (h.symm ▸ x) = x by rintro _ _ rfl _; rfl) (M.rEq q) ans₀
  have hBitsEq : BitCodec.encode (⟨q, ans₀⟩ : Σ q', spec₀.Range q') =
      List.replicate w false ++ BitCodec.encode (⟨M.mapQ q, ans₁⟩ : Σ q', spec₁.Range q') := by
    rw [← hAnsEq]; exact M.encode_ans_pref q ans₁ hPref
  have hWsPos : 1 ≤ (packBits w (BitCodec.encode (⟨q, ans₀⟩ : Σ q', spec₀.Range q'))).length := by
    rw [hBitsEq, packBits_replicate_false_append hw0]; simp
  unfold Fits at hF2 ⊢; omega

/-- Helper to extract `∃ q rem, decode ... = some (q, rem)` and `Fits w (a + nw)` from a halting
`.query` configuration `cQ`. -/
private theorem query_pre_of_halts_s {ι₀ : Type} {spec₀ : OracleSpec.{0, 0} ι₀}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    {r_A w T₀ Q₀ S fuel : ℕ} {bCap₀ : spec₀.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot (linkRegs rChain r_A) → Prop}
    {p₀ : RAMProgram (linkRegs rChain r_A)} {cQ : RAMCfg (linkRegs rChain r_A)}
    (hp₀Q : p₀[cQ.pc]? = some (.query regTmp1 regALen regTmp2 regOutLen))
    (hHaltsQ : ramRunHaltsAt spec₀ w p₀ T₀ Q₀ S bCap₀ memOK post (fuel + 1) cQ) :
    cQ.time + (1 + wordsFor w (cQ.data.regs regALen)) ≤ T₀ ∧
    Fits w (cQ.data.regs regTmp1 + wordsFor w (cQ.data.regs regALen)) ∧
    ∃ q rem, BitCodec.decode (α := spec₀.Domain)
      (unpackWords w cQ.data.mem (cQ.data.regs regTmp1) (cQ.data.regs regALen)) = some (q, rem) := by
  obtain ⟨_, hNF⟩ := pc_lt_of_halts_s hHaltsQ
  have hPreT : cQ.time + (1 + wordsFor w (cQ.data.regs regALen)) ≤ T₀ := by
    by_contra h1; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin; rw [hp₀Q]
    simp [ramInstrPreCost, h1]
  have hFitIn : Fits w (cQ.data.regs regTmp1 + wordsFor w (cQ.data.regs regALen)) := by
    by_contra h1; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp₀Q]
    simp [ramInstrPreCost, hPreT, h1]
  refine ⟨hPreT, hFitIn, ?_⟩
  cases hDec : BitCodec.decode (α := spec₀.Domain)
      (unpackWords w cQ.data.mem (cQ.data.regs regTmp1) (cQ.data.regs regALen)) with
  | none =>
      exfalso; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin ramStep
      rw [hp₀Q]; simp [ramInstrPreCost, hPreT, hFitIn, hDec]
  | some qr => exact ⟨qr.1, qr.2, rfl⟩

/-- Atomic `c.pc = 9` dispatch step for `mode = .one`. -/
private theorem hybDispatch_at9_one {ι₀ ι₁ : Type}
    {spec₀ : OracleSpec.{0, 0} ι₀} {spec₁ : OracleSpec.{0, 0} ι₁}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {bCap₁ bHead₁ : spec₁.Domain → ℕ}
    {r_A w slotWords cap0 abortPC T₀ T' Q₀ ℓ kPt qLenMax B₀ B_used B_rem fuel₁ : ℕ}
    {kind : GuardKind} {clsPred₁ : Fin 4 → spec₁.Domain → Bool}
    {isScanned : spec₁.Domain → Bool} {Pt : Type} [BitCodec Pt]
    {p₀ : RAMProgram (linkRegs rChain r_A)} {p' : RAMProgram (linkRegs rChain (r_A + 16))}
    (G_geom : BankGeom w slotWords)
    (M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w .one clsPred₁)
    (hCls₁One : ∀ q₁, clsPred₁ 0 q₁ = true)
    (hSpec : GuardClass0Spec spec₁ bCap₁ bHead₁ kind ℓ Pt (clsPred₁ 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    (hNE_cap₀ : ShortAnsNonemptyAt spec₀ bCap₀)
    (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    {P₀ : spec₀.Domain → Bool}
    (hB₀ : CfgQueryBudget spec₀ w p₀ T₀ P₀
      (CapCfgInv .one 6 [(8, regALen, regOutLen, abortPC)] (ConstBootInv 0 cap0))
      (CapCfgB .one 6 [(8, regALen, regOutLen, abortPC)] 0 cap0))
    (hT' : T₀ + B₀ + abortOnceCost w ℓ qLenMax + 16 ≤ T')
    (hBSum : B_used + B_rem ≤ B₀)
    (hP0Disp : ProgAt p₀ 8 (queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8))
    (hP0Abort : ProgAt p₀ abortPC (abortHaltCode w slotWords))
    (hP9 : p'[9]? = some (.jump p₀.length))
    (hPCls : p'[class0JumpPC .one]? = some (.jump (p₀.length + 14)))
    (hPPrimeMap : ∀ pc, pc < p₀.length → pc ≠ 9 → pc ≠ class0JumpPC .one →
      p'[pc]? = Option.map (mapInstr castReg16) p₀[pc]?)
    (hPre : ProgAt p' p₀.length (hybPreCheckCode (r_A := r_A) w p₀.length abortPC))
    (hPost : ProgAt p' (p₀.length + 14)
      (hybPostCheckCode (r_A := r_A) .one (p₀.length + 14 + hybPostCheckLen .one)))
    (hGuard : ProgAt p' (p₀.length + 14 + hybPostCheckLen .one)
      (guardTailCode (r_A := r_A) kind w ℓ kPt (p₀.length + 14 + hybPostCheckLen .one)
        (modeAfterDPC .one) abortPC))
    (hAbortP' : ProgAt p' abortPC (abortHaltCode (r_A := r_A + 16) w slotWords))
    (hPLenGe : 14 ≤ p₀.length)
    {c : RAMCfg (linkRegs rChain r_A)} {d : RAMCfg (linkRegs rChain (r_A + 16))}
    (hpc9 : c.pc = 9)
    (hLS : HybLockstepCfg w cap0 abortPC B_used .one c d)
    (hHalts : ramRunHaltsAt spec₀ w p₀ T₀ Q₀ (15 * bankSz w) bCap₀
      (fun s => ∀ a ∈ s, a < 15 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (fuel₁ + 1) c)
    (hCB : HybCompGuardBudget M isScanned qLenMax
      (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
        (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c)) B_rem)
    (hCont : ∀ (fuel₂ B_u' B_r' : ℕ) (c₂ : RAMCfg (linkRegs rChain r_A))
      (d₂ : RAMCfg (linkRegs rChain (r_A + 16))),
      fuel₂ < fuel₁ + 1 → B_u' + B_r' ≤ B₀ →
      HybLockstepCfg w cap0 abortPC B_u' .one c₂ d₂ →
      ramRunHaltsAt spec₀ w p₀ T₀ Q₀ (15 * bankSz w) bCap₀
        (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel₂ c₂ →
      HybCompGuardBudget M isScanned qLenMax
        (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₂ c₂)) B_r' →
      (∀ o ∈ support (simulateQ (restrictAnsAt (spec := spec₁) bHead₁)
          (ramExec (spec := spec₁) w p' T' d₂)),
        ∃ out d_end, o = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
          d_end.touched.card ≤ 2 ^ w ∧
          (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
      simulateQ (restrictAnsAt (spec := spec₁) bCap₁)
        (decodeBoolOpt_s <$> ramExec (spec := spec₁) w p' T' d₂) =
      simulateQ M.restrictImpl
        (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₂ c₂))) :
    (∀ o ∈ support (simulateQ (restrictAnsAt (spec := spec₁) bHead₁)
        (ramExec (spec := spec₁) w p' T' d)),
      ∃ out d_end, o = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
        d_end.touched.card ≤ 2 ^ w ∧
        (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
    simulateQ (restrictAnsAt (spec := spec₁) bCap₁)
      (decodeBoolOpt_s <$> ramExec (spec := spec₁) w p' T' d) =
    simulateQ M.restrictImpl
      (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
        (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c)) := by
  have hw64 : 64 ≤ w := G_geom.hw_lo
  have hw0 : 0 < w := by omega
  have hp0_9 : p₀[9]? = some (.branch (.lt regTmp3 regALen) abortPC) := by
    simpa [queryDispatchCode, capLeafCode] using hP0Disp 1 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hp0_10 : p₀[10]? = some (.branch (.eq (capReg 0) regZero) abortPC) := by
    simpa [queryDispatchCode, capLeafCode] using hP0Disp 2 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hp0_11 : p₀[11]? = some (.bin .sub (capReg 0) (capReg 0) regOne) := by
    simpa [queryDispatchCode, capLeafCode] using hP0Disp 3 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hp0_12 : p₀[12]? = some (.query regTmp1 regALen regTmp2 regOutLen) := by
    simpa [queryDispatchCode, capLeafCode] using hP0Disp 4 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hp0_13 : p₀[13]? = some (.jump 14) := by
    simpa [queryDispatchCode, capLeafCode] using hP0Disp 5 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hp'_10 : p'[10]? = some (.branch (.eq (capReg 0) regZero) abortPC) := by
    rw [hPPrimeMap 10 (by omega) (by decide) (by dsimp [class0JumpPC]; decide), hp0_10]; rfl
  have hp'_11 : p'[11]? = some (.bin .sub (capReg 0) (capReg 0) regOne) := by
    rw [hPPrimeMap 11 (by omega) (by decide) (by dsimp [class0JumpPC]; decide), hp0_11]; rfl
  have hp'_12 : p'[12]? = some (.query regTmp1 regALen regTmp2 regOutLen) := by
    rw [hPPrimeMap 12 (by omega) (by decide) (by dsimp [class0JumpPC]; decide), hp0_12]; rfl
  have hZeroOne : c.data.regs regZero = 0 ∧ c.data.regs regOne = 1 := by
    have h := hLS.hCapInv; simp only [CapCfgInv, show ¬ (c.pc < 6) by omega, ↓reduceIte] at h
    exact ⟨h.1, h.2.1⟩
  have hDRegT1 : d.data.regs regTmp1 = c.data.regs regTmp1 := hLS.hRegs regTmp1
  have hDRegAL : d.data.regs regALen = c.data.regs regALen := hLS.hRegs regALen
  have hDRegT2 : d.data.regs regTmp2 = c.data.regs regTmp2 := hLS.hRegs regTmp2
  have hDRegC0 : d.data.regs (capReg 0) = c.data.regs (capReg 0) := hLS.hRegs (capReg 0)
  have hDRegZ : d.data.regs regZero = 0 := (hLS.hRegs regZero).trans hZeroOne.1
  have hDReg1 : d.data.regs regOne = 1 := (hLS.hRegs regOne).trans hZeroOne.2
  have hT9 : c.time + 1 ≤ T₀ := by
    obtain ⟨_, hNF⟩ := pc_lt_of_halts_s hHalts
    by_contra h1; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin
    rw [hpc9, hp0_9]; simp [ramInstrPreCost, h1]
  have hNotLt : ¬ (c.data.regs regTmp3 < c.data.regs regALen) := by
    rw [hLS.hTmp3At9 hpc9]; have := hLS.hDataFits.1 regALen; omega
  let c10 := { c with pc := 10, time := c.time + 1 }
  have hSt9 : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c = pure (.next c10) := by
    unfold ramStepWithin ramStep; rw [hpc9, hp0_9]; simp [ramInstrPreCost, hT9, hNotLt, c10]
  have hRun9 : ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c =
      ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₁ c10 := by simp [ramRunWithin, hSt9]
  rw [hRun9] at hCB ⊢
  have hSupp9 : RAMStep.next c10 ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c) := by
    rw [hSt9]; simp
  have hHalts10 := hHalts.2.2.2.2.2 (.next c10) (by dsimp [supportAnsAt]; rw [hSt9]; simp)
  have hCap10 := hB₀.inv_next hLS.hCapInv hSupp9
  have hDF10 := ramDataFits_of_stepWithin_shim hLS.hDataFits hSupp9
  cases fuel₁ with
  | zero => exact False.elim hHalts10
  | succ fuel₂ =>
      have hT10 : c10.time + 1 ≤ T₀ := by
        obtain ⟨_, hNF⟩ := pc_lt_of_halts_s hHalts10
        by_contra h1; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin
        rw [show c10.pc = 10 from rfl, hp0_10]; simp [ramInstrPreCost, h1]
      by_cases hC0 : c.data.regs (capReg 0) = 0
      · -- Cap-0 = 0 abort on both `c` and `d`!
        let cAb := { c10 with pc := abortPC, time := c10.time + 1 }
        have hSt10 : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c10 = pure (.next cAb) := by
          unfold ramStepWithin ramStep
          simp [show c10.pc = 10 from rfl, hp0_10, ramInstrPreCost, hT10, show c10.data.regs (capReg 0) = 0 from hC0,
            show c10.data.regs regZero = 0 from hZeroOne.1, cAb]
        have hHaltsAb := hHalts10.2.2.2.2.2 (.next cAb) (by dsimp [supportAnsAt]; rw [hSt10]; simp)
        have hRunAb : decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuel₂ + 1) c10 =
            pure false := by
          simp only [ramRunWithin, hSt10, pure_bind]
          exact abortHaltCode_runWithin_false G_geom hP0Abort cAb rfl hZeroOne.1 hZeroOne.2 hHaltsAb
        have hFitA : Fits w (d.data.regs regTmp1) := by rw [hDRegT1]; exact hLS.hDataFits.1 regTmp1
        have hTimeD10 : d.time + 10 ≤ T' := by
          have := hLS.hTime; unfold abortOnceCost at hT'; dsimp [c10] at hT10; omega
        have hDAb : ∃ dAb : RAMCfg (linkRegs rChain (r_A + 16)),
            ramExec (spec := spec₁) w p' T' d = ramExec (spec := spec₁) w p' T' dAb ∧
            dAb.pc = abortPC ∧ dAb.time + 4 ≤ T' ∧ dAb.queries = c.queries ∧
            dAb.data.regs regZero = 0 ∧ dAb.data.regs regOne = 1 ∧ (∀ x ∈ dAb.touched, x < 2 ^ w) := by
          by_cases hM0 : d.data.mem (d.data.regs regTmp1) = 0
          · obtain ⟨dAb, sAb, hpcAb, htAb, hqAb, hRgAb⟩ :=
              hybPreCheck_abort0_detSteps (maxTime := T') hP9 hPre d (hLS.hpc_eq.trans hpc9)
                hDRegZ hM0 (hDRegC0.trans hC0) hFitA (by omega)
            exact ⟨dAb, DetSteps.ramExec_eq sAb, hpcAb, by omega, hqAb.trans hLS.hQueries,
              (hRgAb regZero).trans hDRegZ,
              (hRgAb regOne).trans hDReg1,
              DetSteps.touched_lt sAb hLS.hTouched⟩
          · obtain ⟨d10, sPre, hpc10, ht10, hq10, _, _, _, hRg10⟩ :=
              hybPreCheck_nonpref_detSteps (maxTime := T') hP9 hPre d (hLS.hpc_eq.trans hpc9)
                hDRegZ (by omega) hFitA (by omega)
            have s10 := detStep_branch_eq_s w T' (c := d10) (by rw [hpc10]; exact hp'_10) (by omega)
            have hC010 : d10.data.regs (capReg 0) = 0 := (hRg10 (capReg 0)).trans (hDRegC0.trans hC0)
            have hZ10 : d10.data.regs regZero = 0 := (hRg10 regZero).trans hDRegZ
            simp only [hC010, hZ10, decide_true, ↓reduceIte] at s10
            let dAb := { d10 with pc := abortPC, time := d10.time + 1 }
            exact ⟨dAb, DetSteps.ramExec_eq (sPre.trans s10), rfl, by dsimp [dAb]; omega,
              hq10.trans hLS.hQueries, hZ10,
              (hRg10 regOne).trans hDReg1,
              DetSteps.touched_lt (sPre.trans s10) hLS.hTouched⟩
        obtain ⟨dAb, hExAb, hpcAb, htAb, hqAb, hZAb, hOAb, hTcAb⟩ := hDAb
        obtain ⟨d_end, hAbEnd, htEnd, hqEnd, hTcEnd, hDecEnd⟩ :=
          abortHaltCode_exec_lt_pow_s (spec := spec₁) G_geom hAbortP' dAb hpcAb hZAb hOAb hTcAb htAb
        rw [hExAb, hAbEnd, hRunAb]
        refine ⟨fun o ho => ?_, by simp [decodeBoolOpt_s, decodeOrDefault, hDecEnd]⟩
        rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho; subst ho
        exact ⟨[false], d_end, rfl, by omega, by rw [hqEnd, hqAb]; exact hHalts.2.1,
          card_le_two_pow_of_lt hTcEnd, ⟨false, [], hDecEnd⟩⟩
      · -- Cap-0 > 0: step `c10 → c11 → c12` (`.query`)!
        let c11 := { c10 with pc := 11, time := c10.time + 1 }
        have hSt10 : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c10 = pure (.next c11) := by
          unfold ramStepWithin ramStep
          simp [show c10.pc = 10 from rfl, hp0_10, ramInstrPreCost, hT10,
            show c10.data.regs (capReg 0) ≠ 0 from hC0, show c10.data.regs regZero = 0 from hZeroOne.1, c11]
        have hRun10 : ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuel₂ + 1) c10 =
            ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₂ c11 := by simp [ramRunWithin, hSt10]
        rw [hRun10] at hCB ⊢
        have hSupp10 : RAMStep.next c11 ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c10) := by
          rw [hSt10]; simp
        have hHalts11 := hHalts10.2.2.2.2.2 (.next c11) (by dsimp [supportAnsAt]; rw [hSt10]; simp)
        have hCap11 := hB₀.inv_next hCap10 hSupp10
        have hDF11 := ramDataFits_of_stepWithin_shim hDF10 hSupp10
        cases fuel₂ with
        | zero => exact False.elim hHalts11
        | succ fuel₃ =>
            have hT11 : c11.time + 1 ≤ T₀ := by
              obtain ⟨_, hNF⟩ := pc_lt_of_halts_s hHalts11
              by_contra h1; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin
              rw [show c11.pc = 11 from rfl, hp0_11]; simp [ramInstrPreCost, h1]
            have hFitSub : Fits w (c.data.regs (capReg 0) - 1) :=
              lt_of_le_of_lt (Nat.sub_le _ 1) (hLS.hDataFits.1 (capReg 0))
            let c12 := { c11 with pc := 12, data := c11.data.set (capReg 0) (c.data.regs (capReg 0) - 1),
                                  time := c11.time + 1 }
            have hSt11 : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c11 = pure (.next c12) := by
              unfold ramStepWithin ramStep
              simp [hp0_11, ramInstrPreCost, MainSecurity.RAMBinOp.eval,
                hT11, hZeroOne.2, hFitSub, c12, c11, c10]
            have hRun11 : ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuel₃ + 1) c11 =
                ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₃ c12 := by simp [ramRunWithin, hSt11]
            rw [hRun11] at hCB ⊢
            have hSupp11 : RAMStep.next c12 ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c11) := by
              rw [hSt11]; simp
            have hHalts12 := hHalts11.2.2.2.2.2 (.next c12) (by dsimp [supportAnsAt]; rw [hSt11]; simp)
            have hCap12 := hB₀.inv_next hCap11 hSupp11
            have hDF12 := ramDataFits_of_stepWithin_shim hDF11 hSupp11
            cases fuel₃ with
            | zero => exact False.elim hHalts12
            | succ fuelQ =>
                obtain ⟨hPreT12, hFitIn12, q, rem, hDec₀⟩ := query_pre_of_halts_s (by simpa [c12] using hp0_12) hHalts12
                have hA12 : c12.data.regs regTmp1 = c.data.regs regTmp1 := by
                  simp [c12, c11, c10, RAMData.set, Function.update_of_ne
                    (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regTmp1).symm]
                have hN12 : c12.data.regs regALen = c.data.regs regALen := by
                  simp [c12, c11, c10, RAMData.set, Function.update_of_ne
                    (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regALen).symm]
                have hO12 : c12.data.regs regTmp2 = c.data.regs regTmp2 := by
                  simp [c12, c11, c10, RAMData.set, Function.update_of_ne
                    (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regTmp2).symm]
                have hZ12 : c12.data.regs regZero = 0 := by
                  simp [c12, c11, c10, RAMData.set, Function.update_of_ne
                    (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regZero).symm, hZeroOne.1]
                have hO1_12 : c12.data.regs regOne = 1 := by
                  simp [c12, c11, c10, RAMData.set, Function.update_of_ne
                    (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regOne).symm, hZeroOne.2]
                have hTimeD15 : d.time + 15 ≤ T' := by
                  have := hLS.hTime; unfold abortOnceCost at hT'; dsimp [c12, c11, c10] at hPreT12; omega
                cases hPref : M.isPref q with
                | true =>
                    obtain ⟨hMemA0, hwn, _, _⟩ := M.pref_word0_zero q c12.data.mem
                      (c12.data.regs regTmp1) (c12.data.regs regALen) rem hPref hDF12.2 hDec₀
                    have hFitO1 := fit_out_succ_of_pref_halts hw64 M hNE_cap₀
                      (by simpa [c12] using hp0_12) hDec₀ hPref hHalts12
                    have hFitA1 : Fits w (d.data.regs regTmp1 + 1) := by
                      rw [hDRegT1, ← hA12]
                      have hNwPos : 1 ≤ wordsFor w (c12.data.regs regALen) := by
                        unfold wordsFor; simp [show ¬ w = 0 by omega]; exact Nat.div_pos (by omega) hw0
                      unfold Fits at hFitIn12 ⊢; omega
                    obtain ⟨d10, sPre, hpc10, ht10, hq10, hmem10, _, hFl10, hSP10, hSL10, hSO10, hGW10,
                      hT1_10, hAL_10, hT2_10, hOth10⟩ :=
                      hybPreCheck_pref_detSteps (maxTime := T') hw64 hP9 hPre d (hLS.hpc_eq.trans hpc9)
                        hDRegZ hDReg1
                        (by rw [hLS.hMem, hDRegT1, ← hA12]; exact hMemA0)
                        (by rw [hDRegC0]; omega)
                        (by rw [hDRegT1]; exact hLS.hDataFits.1 regTmp1) hFitA1
                        (by rw [hDRegAL]; exact hLS.hDataFits.1 regALen)
                        (by rw [hDRegT2, ← hO12]; exact hFitO1) (by omega)
                    have hC0_10 : d10.data.regs (capReg 0) = c.data.regs (capReg 0) :=
                      (hOth10 (capReg 0)
                        (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regTmp1)
                        (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regALen)
                        (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regTmp2)).trans hDRegC0
                    have hZ_10 : d10.data.regs regZero = 0 :=
                      (hOth10 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hDRegZ
                    have h1_10 : d10.data.regs regOne = 1 :=
                      (hOth10 regOne (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hDReg1
                    have s10 := detStep_branch_eq_s w T' (c := d10) (by rw [hpc10]; exact hp'_10) (by omega)
                    simp only [hC0_10, hZ_10, show ¬ (c.data.regs (capReg 0) = 0) by omega,
                      decide_false, Bool.false_eq_true, ↓reduceIte, hpc10] at s10
                    let d11 := { d10 with pc := 11, time := d10.time + 1 }
                    have s11 := detStep_bin_s T' (c := d11) (by simpa [d11] using hp'_11)
                      (by rw [MainSecurity.RAMBinOp.eval]; dsimp [d11]; rw [hC0_10, h1_10]; exact hFitSub) (by dsimp [d11]; omega)
                    let d12 := { d11 with pc := 12, data := d11.data.set (capReg 0) (c.data.regs (capReg 0) - 1),
                                          time := d11.time + 1 }
                    have s11' : DetSteps w T' p' 1 d11 d12 := by
                      simpa [d12, d11, MainSecurity.RAMBinOp.eval, hC0_10, h1_10] using s11
                    rw [DetSteps.ramExec_eq (sPre.trans (s10.trans s11'))]
                    exact hybDispatch_prefix_query hw64 (Or.inl rfl) M hSpec.bCap_le_bHeadline hB₀ hT' hBSum
                      hPCls hPost rfl rfl (by simpa [c12] using hp0_12)
                      (by simpa [class0JumpPC, modeAfterDPC, queryDispatchLen] using hp0_13) (by simpa [d12] using hp'_12)
                      hDF12 hCap12 hZ12 (hmem10.trans hLS.hMem) (hq10.trans hLS.hQueries)
                      (by have := hLS.hTime; dsimp [d12, d11, c12, c11, c10]; omega)
                      (DetSteps.touched_lt (sPre.trans (s10.trans s11')) hLS.hTouched)
                      (by dsimp [d12, d11, RAMData.set]; rw [Function.update_of_ne (show rHybFlag ≠ capReg 0 from (capReg_ne_gReg 0 _).symm)]; exact hFl10)
                      (by dsimp [d12, d11, RAMData.set]; rw [Function.update_of_ne (show rHybSavePtr ≠ capReg 0 from (capReg_ne_gReg 0 _).symm), hSP10, hDRegT1, hA12])
                      (by dsimp [d12, d11, RAMData.set]; rw [Function.update_of_ne (show rHybSaveLen ≠ capReg 0 from (capReg_ne_gReg 0 _).symm), hSL10, hDRegAL, hN12])
                      (by dsimp [d12, d11, RAMData.set]; rw [Function.update_of_ne (show rHybSaveOut ≠ capReg 0 from (capReg_ne_gReg 0 _).symm), hSO10, hDRegT2, hO12])
                      (by dsimp [d12, d11, RAMData.set]; rw [Function.update_of_ne (show rGW ≠ capReg 0 from (capReg_ne_gReg 0 _).symm)]; exact hGW10)
                      (by dsimp [d12, d11, RAMData.set]; rw [Function.update_of_ne (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regTmp1).symm, hT1_10, hDRegT1, hA12])
                      (by dsimp [d12, d11, RAMData.set]; rw [Function.update_of_ne (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regALen).symm, hAL_10, hDRegAL, hN12])
                      (by dsimp [d12, d11, RAMData.set]; rw [Function.update_of_ne (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regTmp2).symm, hT2_10, hDRegT2, hO12])
                      (fun h => by cases h)
                      (fun rg h1 h2 h3 _ => by
                        dsimp [d12, d11, c12, c11, c10, RAMData.set]
                        change Function.update d10.data.regs (castReg16 (capReg 0)) _ (castReg16 rg) = _
                        rw [update_castReg16_apply_s, Function.update_apply]
                        split_ifs
                        · rfl
                        · exact (hOth10 rg h1 h2 h3).trans (hLS.hRegs rg))
                      hDec₀ hPref hHalts12 hCB
                      (fun fuel' c₂ d₂ hLt h18 hLS₂ hH₂ hCB₂ =>
                        hCont fuel' (B_used + 18) (B_rem - 18) c₂ d₂ (by omega)
                          (by omega) hLS₂ hH₂ hCB₂)
                | false =>
                    obtain ⟨hMemPos, _⟩ := M.nonpref_word0_pos q c12.data.mem
                      (c12.data.regs regTmp1) (c12.data.regs regALen) rem hPref hDF12.2 hDec₀
                    obtain ⟨d10, sPre, hpc10, ht10, hq10, hmem10, _, hFl10, hRg10⟩ :=
                      hybPreCheck_nonpref_detSteps (maxTime := T') hP9 hPre d (hLS.hpc_eq.trans hpc9)
                        hDRegZ
                        (by rw [hLS.hMem, hDRegT1, ← hA12]; exact hMemPos)
                        (by rw [hDRegT1]; exact hLS.hDataFits.1 regTmp1) (by omega)
                    have hC0_10 : d10.data.regs (capReg 0) = c.data.regs (capReg 0) :=
                      (hRg10 (capReg 0)).trans hDRegC0
                    have hZ_10 : d10.data.regs regZero = 0 := (hRg10 regZero).trans hDRegZ
                    have h1_10 : d10.data.regs regOne = 1 := (hRg10 regOne).trans hDReg1
                    have s10 := detStep_branch_eq_s w T' (c := d10) (by rw [hpc10]; exact hp'_10) (by omega)
                    simp only [hC0_10, hZ_10, show ¬ (c.data.regs (capReg 0) = 0) by omega,
                      decide_false, Bool.false_eq_true, ↓reduceIte, hpc10] at s10
                    let d11 := { d10 with pc := 11, time := d10.time + 1 }
                    have s11 := detStep_bin_s T' (c := d11) (by simpa [d11] using hp'_11)
                      (by rw [MainSecurity.RAMBinOp.eval]; dsimp [d11]; rw [hC0_10, h1_10]; exact hFitSub) (by dsimp [d11]; omega)
                    let d12 := { d11 with pc := 12, data := d11.data.set (capReg 0) (c.data.regs (capReg 0) - 1),
                                          time := d11.time + 1 }
                    have s11' : DetSteps w T' p' 1 d11 d12 := by
                      simpa [d12, d11, MainSecurity.RAMBinOp.eval, hC0_10, h1_10] using s11
                    rw [DetSteps.ramExec_eq (sPre.trans (s10.trans s11'))]
                    exact hybDispatch_chain_query G_geom (Or.inl rfl) M hSpec hPtEq hkPt hNE_cap₀
                      hEllFit hAbortFit hB₀ hT' hBSum hPCls hPost hGuard hAbortP'
                      rfl rfl (by simpa [c12] using hp0_12)
                      (by simpa [class0JumpPC, modeAfterDPC, queryDispatchLen] using hp0_13) (by simpa [d12] using hp'_12)
                      hDF12 hCap12 hZ12 hO1_12 (hmem10.trans hLS.hMem)
                      (fun rg => by
                        dsimp [d12, d11, c12, c11, c10, RAMData.set]
                        change Function.update d10.data.regs (castReg16 (capReg 0)) _ (castReg16 rg) = _
                        rw [update_castReg16_apply_s, Function.update_apply]
                        split_ifs
                        · rfl
                        · exact (hRg10 rg).trans (hLS.hRegs rg))
                      (hq10.trans hLS.hQueries)
                      (by have := hLS.hTime; dsimp [d12, d11, c12, c11, c10]; omega)
                      (DetSteps.touched_lt (sPre.trans (s10.trans s11')) hLS.hTouched)
                      (by dsimp [d12, d11, RAMData.set]; rw [Function.update_of_ne (show rHybFlag ≠ capReg 0 from (capReg_ne_gReg 0 _).symm)]; exact hFl10)
                      hDec₀ hPref (hCls₁One (M.mapQ q)) hHalts12 hCB
                      (fun fuel' c₂ d₂ hLt hGC hLS₂ hH₂ hCB₂ =>
                        hCont fuel' (B_used + (5 + guardStepCost isScanned w (M.mapQ q)))
                          (B_rem - (5 + guardStepCost isScanned w (M.mapQ q))) c₂ d₂ (by omega)
                          (by omega) hLS₂ hH₂ hCB₂)

/-- Atomic `c.pc = 9` dispatch step for `mode = .twoSum`. -/
private theorem hybDispatch_at9_twoSum {ι₀ ι₁ : Type}
    {spec₀ : OracleSpec.{0, 0} ι₀} {spec₁ : OracleSpec.{0, 0} ι₁}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {bCap₁ bHead₁ : spec₁.Domain → ℕ}
    {r_A w slotWords cap0 abortPC T₀ T' Q₀ ℓ kPt qLenMax B₀ B_used B_rem fuel₁ : ℕ}
    {kind : GuardKind} {clsPred₁ : Fin 4 → spec₁.Domain → Bool}
    {isScanned : spec₁.Domain → Bool} {Pt : Type} [BitCodec Pt]
    {p₀ : RAMProgram (linkRegs rChain r_A)} {p' : RAMProgram (linkRegs rChain (r_A + 16))}
    (G_geom : BankGeom w slotWords)
    (M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w .twoSum clsPred₁)
    (hSpec : GuardClass0Spec spec₁ bCap₁ bHead₁ kind ℓ Pt (clsPred₁ 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    (hNE_cap₀ : ShortAnsNonemptyAt spec₀ bCap₀)
    (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    {P₀ : spec₀.Domain → Bool}
    (hB₀ : CfgQueryBudget spec₀ w p₀ T₀ P₀
      (CapCfgInv .twoSum 6 [(8, regALen, regOutLen, abortPC)] (ConstBootInv 0 cap0))
      (CapCfgB .twoSum 6 [(8, regALen, regOutLen, abortPC)] 0 cap0))
    (hT' : T₀ + B₀ + abortOnceCost w ℓ qLenMax + 16 ≤ T')
    (hBSum : B_used + B_rem ≤ B₀)
    (hP0Disp : ProgAt p₀ 8 (queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC 8))
    (hP0Abort : ProgAt p₀ abortPC (abortHaltCode w slotWords))
    (hP9 : p'[9]? = some (.jump p₀.length))
    (hPCls : p'[class0JumpPC .twoSum]? = some (.jump (p₀.length + 14)))
    (hPPrimeMap : ∀ pc, pc < p₀.length → pc ≠ 9 → pc ≠ class0JumpPC .twoSum →
      p'[pc]? = Option.map (mapInstr castReg16) p₀[pc]?)
    (hPre : ProgAt p' p₀.length (hybPreCheckCode (r_A := r_A) w p₀.length abortPC))
    (hPost : ProgAt p' (p₀.length + 14)
      (hybPostCheckCode (r_A := r_A) .twoSum (p₀.length + 14 + hybPostCheckLen .twoSum)))
    (hGuard : ProgAt p' (p₀.length + 14 + hybPostCheckLen .twoSum)
      (guardTailCode (r_A := r_A) kind w ℓ kPt (p₀.length + 14 + hybPostCheckLen .twoSum)
        (modeAfterDPC .twoSum) abortPC))
    (hAbortP' : ProgAt p' abortPC (abortHaltCode (r_A := r_A + 16) w slotWords))
    (hPLenGe : 21 ≤ p₀.length)
    {c : RAMCfg (linkRegs rChain r_A)} {d : RAMCfg (linkRegs rChain (r_A + 16))}
    (hpc9 : c.pc = 9)
    (hLS : HybLockstepCfg w cap0 abortPC B_used .twoSum c d)
    (hHalts : ramRunHaltsAt spec₀ w p₀ T₀ Q₀ (15 * bankSz w) bCap₀
      (fun s => ∀ a ∈ s, a < 15 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) (fuel₁ + 1) c)
    (hCB : HybCompGuardBudget M isScanned qLenMax
      (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
        (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c)) B_rem)
    (hCont : ∀ (fuel₂ B_u' B_r' : ℕ) (c₂ : RAMCfg (linkRegs rChain r_A))
      (d₂ : RAMCfg (linkRegs rChain (r_A + 16))),
      fuel₂ < fuel₁ + 1 → B_u' + B_r' ≤ B₀ →
      HybLockstepCfg w cap0 abortPC B_u' .twoSum c₂ d₂ →
      ramRunHaltsAt spec₀ w p₀ T₀ Q₀ (15 * bankSz w) bCap₀
        (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel₂ c₂ →
      HybCompGuardBudget M isScanned qLenMax
        (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₂ c₂)) B_r' →
      (∀ o ∈ support (simulateQ (restrictAnsAt (spec := spec₁) bHead₁)
          (ramExec (spec := spec₁) w p' T' d₂)),
        ∃ out d_end, o = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
          d_end.touched.card ≤ 2 ^ w ∧
          (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
      simulateQ (restrictAnsAt (spec := spec₁) bCap₁)
        (decodeBoolOpt_s <$> ramExec (spec := spec₁) w p' T' d₂) =
      simulateQ M.restrictImpl
        (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₂ c₂))) :
    (∀ o ∈ support (simulateQ (restrictAnsAt (spec := spec₁) bHead₁)
        (ramExec (spec := spec₁) w p' T' d)),
      ∃ out d_end, o = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
        d_end.touched.card ≤ 2 ^ w ∧
        (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
    simulateQ (restrictAnsAt (spec := spec₁) bCap₁)
      (decodeBoolOpt_s <$> ramExec (spec := spec₁) w p' T' d) =
    simulateQ M.restrictImpl
      (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
        (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c)) := by
  have hw64 : 64 ≤ w := G_geom.hw_lo
  have hw0 : 0 < w := by omega
  have hp0_9 : p₀[9]? = some (.branch (.lt regTmp3 regALen) abortPC) := by
    simpa [queryDispatchCode, capLeafCode] using hP0Disp 1 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hp0_10 : p₀[10]? = some (.load regCur regTmp1) := by
    simpa [queryDispatchCode, capLeafCode] using hP0Disp 2 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hp0_11 : p₀[11]? = some (.bin .and regTmp3 regCur regOne) := by
    simpa [queryDispatchCode, capLeafCode] using hP0Disp 3 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hp0_12 : p₀[12]? = some (.branch (.eq regTmp3 regZero) 17) := by
    simpa [queryDispatchCode, capLeafCode] using hP0Disp 4 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hp0_13 : p₀[13]? = some (.branch (.eq (capReg 1) regZero) abortPC) := by
    simpa [queryDispatchCode, capLeafCode] using hP0Disp 5 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hp0_14 : p₀[14]? = some (.bin .sub (capReg 1) (capReg 1) regOne) := by
    simpa [queryDispatchCode, capLeafCode] using hP0Disp 6 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hp0_15 : p₀[15]? = some (.query regTmp1 regALen regTmp2 regOutLen) := by
    simpa [queryDispatchCode, capLeafCode] using hP0Disp 7 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hp0_16 : p₀[16]? = some (.jump 21) := by
    simpa [queryDispatchCode, capLeafCode] using hP0Disp 8 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hp0_17 : p₀[17]? = some (.branch (.eq (capReg 0) regZero) abortPC) := by
    simpa [queryDispatchCode, capLeafCode] using hP0Disp 9 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hp0_18 : p₀[18]? = some (.bin .sub (capReg 0) (capReg 0) regOne) := by
    simpa [queryDispatchCode, capLeafCode] using hP0Disp 10 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hp0_19 : p₀[19]? = some (.query regTmp1 regALen regTmp2 regOutLen) := by
    simpa [queryDispatchCode, capLeafCode] using hP0Disp 11 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hp0_20 : p₀[20]? = some (.jump 21) := by
    simpa [queryDispatchCode, capLeafCode] using hP0Disp 12 (by simp [queryDispatchCode_length, queryDispatchLen])
  have hp'_10 : p'[10]? = some (.load regCur regTmp1) := by
    rw [hPPrimeMap 10 (by omega) (by decide) (by dsimp [class0JumpPC]; decide), hp0_10]; rfl
  have hp'_11 : p'[11]? = some (.bin .and regTmp3 regCur regOne) := by
    rw [hPPrimeMap 11 (by omega) (by decide) (by dsimp [class0JumpPC]; decide), hp0_11]; rfl
  have hp'_12 : p'[12]? = some (.branch (.eq regTmp3 regZero) 17) := by
    rw [hPPrimeMap 12 (by omega) (by decide) (by dsimp [class0JumpPC]; decide), hp0_12]; rfl
  have hp'_13 : p'[13]? = some (.branch (.eq (capReg 1) regZero) abortPC) := by
    rw [hPPrimeMap 13 (by omega) (by decide) (by dsimp [class0JumpPC]; decide), hp0_13]; rfl
  have hp'_14 : p'[14]? = some (.bin .sub (capReg 1) (capReg 1) regOne) := by
    rw [hPPrimeMap 14 (by omega) (by decide) (by dsimp [class0JumpPC]; decide), hp0_14]; rfl
  have hp'_15 : p'[15]? = some (.query regTmp1 regALen regTmp2 regOutLen) := by
    rw [hPPrimeMap 15 (by omega) (by decide) (by dsimp [class0JumpPC]; decide), hp0_15]; rfl
  have hp'_16 : p'[16]? = some (.jump 21) := by
    rw [hPPrimeMap 16 (by omega) (by decide) (by dsimp [class0JumpPC]; decide), hp0_16]; rfl
  have hp'_17 : p'[17]? = some (.branch (.eq (capReg 0) regZero) abortPC) := by
    rw [hPPrimeMap 17 (by omega) (by decide) (by dsimp [class0JumpPC]; decide), hp0_17]; rfl
  have hp'_18 : p'[18]? = some (.bin .sub (capReg 0) (capReg 0) regOne) := by
    rw [hPPrimeMap 18 (by omega) (by decide) (by dsimp [class0JumpPC]; decide), hp0_18]; rfl
  have hp'_19 : p'[19]? = some (.query regTmp1 regALen regTmp2 regOutLen) := by
    rw [hPPrimeMap 19 (by omega) (by decide) (by dsimp [class0JumpPC]; decide), hp0_19]; rfl
  have hZeroOne : c.data.regs regZero = 0 ∧ c.data.regs regOne = 1 := by
    have h := hLS.hCapInv; simp only [CapCfgInv, show ¬ (c.pc < 6) by omega, ↓reduceIte] at h
    exact ⟨h.1, h.2.1⟩
  have hDRegT1 : d.data.regs regTmp1 = c.data.regs regTmp1 := hLS.hRegs regTmp1
  have hDRegAL : d.data.regs regALen = c.data.regs regALen := hLS.hRegs regALen
  have hDRegT2 : d.data.regs regTmp2 = c.data.regs regTmp2 := hLS.hRegs regTmp2
  have hDRegC0 : d.data.regs (capReg 0) = c.data.regs (capReg 0) := hLS.hRegs (capReg 0)
  have hDRegC1 : d.data.regs (capReg 1) = c.data.regs (capReg 1) := hLS.hRegs (capReg 1)
  have hDRegZ : d.data.regs regZero = 0 := (hLS.hRegs regZero).trans hZeroOne.1
  have hDReg1 : d.data.regs regOne = 1 := (hLS.hRegs regOne).trans hZeroOne.2
  have hFitA : Fits w (c.data.regs regTmp1) := hLS.hDataFits.1 regTmp1
  have hFitBit : ∀ v, Fits w (v &&& 1) := fun v => by
    rw [Nat.and_one_is_mod]; have := Nat.mod_lt v (by decide : 0 < 2)
    exact lt_of_lt_of_le (by omega : v % 2 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  -- Step `c`: `9 → 10 → 11 → 12`!
  have hT9 : c.time + 1 ≤ T₀ := by
    obtain ⟨_, hNF⟩ := pc_lt_of_halts_s hHalts
    by_contra h1; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin
    rw [hpc9, hp0_9]; simp [ramInstrPreCost, h1]
  have hNotLt : ¬ (c.data.regs regTmp3 < c.data.regs regALen) := by
    rw [hLS.hTmp3At9 hpc9]; have := hLS.hDataFits.1 regALen; omega
  let c10 := { c with pc := 10, time := c.time + 1 }
  have hSt9 : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c = pure (.next c10) := by
    unfold ramStepWithin ramStep; rw [hpc9, hp0_9]; simp [ramInstrPreCost, hT9, hNotLt, c10]
  have hRun9 : ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c =
      ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₁ c10 := by simp [ramRunWithin, hSt9]
  rw [hRun9] at hCB ⊢
  have hSupp9 : RAMStep.next c10 ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c) := by
    rw [hSt9]; simp
  have hHalts10 := hHalts.2.2.2.2.2 (.next c10) (by dsimp [supportAnsAt]; rw [hSt9]; simp)
  have hCap10 := hB₀.inv_next hLS.hCapInv hSupp9
  have hDF10 := ramDataFits_of_stepWithin_shim hLS.hDataFits hSupp9
  cases fuel₁ with
  | zero => exact False.elim hHalts10
  | succ f2 =>
      have hT10 : c10.time + 1 ≤ T₀ := by
        obtain ⟨_, hNF⟩ := pc_lt_of_halts_s hHalts10
        by_contra h1; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin
        rw [show c10.pc = 10 from rfl, hp0_10]; simp [ramInstrPreCost, h1]
      let a := c.data.regs regTmp1
      let w0 := c.data.mem a
      let c11 := { c10 with pc := 11, data := c10.data.set regCur w0,
                            time := c10.time + 1, touched := insert a c10.touched }
      have hSt10 : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c10 = pure (.next c11) := by
        unfold ramStepWithin ramStep; simp [hp0_10, ramInstrPreCost, hT10, c11, c10, a, w0]
      have hRun10 : ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (f2 + 1) c10 =
          ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ f2 c11 := by simp [ramRunWithin, hSt10]
      rw [hRun10] at hCB ⊢
      have hSupp10 : RAMStep.next c11 ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c10) := by
        rw [hSt10]; simp
      have hHalts11 := hHalts10.2.2.2.2.2 (.next c11) (by dsimp [supportAnsAt]; rw [hSt10]; simp)
      have hCap11 := hB₀.inv_next hCap10 hSupp10
      have hDF11 := ramDataFits_of_stepWithin_shim hDF10 hSupp10
      cases f2 with
      | zero => exact False.elim hHalts11
      | succ f3 =>
          have hT11 : c11.time + 1 ≤ T₀ := by
            obtain ⟨_, hNF⟩ := pc_lt_of_halts_s hHalts11
            by_contra h1; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin
            rw [show c11.pc = 11 from rfl, hp0_11]; simp [ramInstrPreCost, h1]
          have hCur11 : c11.data.regs regCur = w0 := by simp [c11, RAMData.set]
          have hOne11 : c11.data.regs regOne = 1 := by
            simp [c11, c10, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regCur), hZeroOne.2]
          have hFitMod : Fits w (w0 % 2) := by rw [← Nat.and_one_is_mod]; exact hFitBit w0
          let c12 := { c11 with pc := 12, data := c11.data.set regTmp3 (w0 % 2), time := c11.time + 1 }
          have hSt11 : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c11 = pure (.next c12) := by
            unfold ramStepWithin ramStep
            simp [show c11.pc = 11 from rfl, hp0_11, ramInstrPreCost, MainSecurity.RAMBinOp.eval,
              hT11, hCur11, hOne11, Nat.and_one_is_mod, hFitMod, c12]
          have hRun11 : ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (f3 + 1) c11 =
              ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ f3 c12 := by simp [ramRunWithin, hSt11]
          rw [hRun11] at hCB ⊢
          have hSupp11 : RAMStep.next c12 ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c11) := by
            rw [hSt11]; simp
          have hHalts12 := hHalts11.2.2.2.2.2 (.next c12) (by dsimp [supportAnsAt]; rw [hSt11]; simp)
          have hCap12 := hB₀.inv_next hCap11 hSupp11
          have hDF12 := ramDataFits_of_stepWithin_shim hDF11 hSupp11
          cases f3 with
          | zero => exact False.elim hHalts12
          | succ f4 =>
              have hT12 : c12.time + 1 ≤ T₀ := by
                obtain ⟨_, hNF⟩ := pc_lt_of_halts_s hHalts12
                by_contra h1; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin
                rw [show c12.pc = 12 from rfl, hp0_12]; simp [ramInstrPreCost, h1]
              have hTmp3_12 : c12.data.regs regTmp3 = w0 % 2 := by simp [c12, RAMData.set]
              have hCur12 : c12.data.regs regCur = w0 := by
                simp [c12, c11, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regCur ≠ regTmp3)]
              have hZ12 : c12.data.regs regZero = 0 := by
                simp [c12, c11, c10, RAMData.set,
                  Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp3),
                  Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regCur), hZeroOne.1]
              have hO12 : c12.data.regs regOne = 1 := by
                simp [c12, c11, c10, RAMData.set,
                  Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp3),
                  Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regCur), hZeroOne.2]
              have hReg12Oth : ∀ rg : Fin (linkRegs rChain r_A),
                  rg ≠ regCur → rg ≠ regTmp3 → c12.data.regs rg = c.data.regs rg :=
                fun rg hne1 hne2 => by
                  simp [c12, c11, c10, RAMData.set, Function.update_of_ne hne2, Function.update_of_ne hne1]
              -- Helper: step `d10` (with `d10.pc = 10`) through `10 → 11 → 12 → (if mem[a'] % 2 = 0 then 17 else 13)`
              have stepD10to12 : ∀ (d10 : RAMCfg (linkRegs rChain (r_A + 16))),
                  d10.pc = 10 → d10.data.regs regZero = 0 → d10.data.regs regOne = 1 →
                  Fits w (d10.data.regs regTmp1) → d10.time + 3 ≤ T' →
                  let v := d10.data.mem (d10.data.regs regTmp1)
                  ∃ d12 : RAMCfg (linkRegs rChain (r_A + 16)),
                    DetSteps w T' p' 3 d10 d12 ∧
                    d12.pc = (if v % 2 = 0 then 17 else 13) ∧
                    d12.time = d10.time + 3 ∧ d12.queries = d10.queries ∧
                    d12.data.mem = d10.data.mem ∧
                    d12.data.regs regCur = v ∧
                    d12.data.regs regTmp3 = v % 2 ∧
                    (∀ rg : Fin (linkRegs rChain (r_A + 16)),
                      rg ≠ regCur → rg ≠ regTmp3 → d12.data.regs rg = d10.data.regs rg) := by
                intro d10 hpc10 hZ10 h110 hFA10 ht10 v
                have s0 := detStep_load_s T' (c := d10) (by rw [hpc10]; exact hp'_10) hFA10 (by omega)
                rw [hpc10] at s0
                let e1 := { d10 with pc := 11, data := d10.data.set regCur v,
                                     time := d10.time + 1, touched := insert (d10.data.regs regTmp1) d10.touched }
                have hC_e1 : e1.data.regs regCur = v := by simp [e1, RAMData.set]
                have h1_e1 : e1.data.regs regOne = 1 := by
                  simp [e1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regCur), h110]
                have s1 := detStep_bin_s T' (c := e1) (by simpa [e1] using hp'_11)
                  (by rw [MainSecurity.RAMBinOp.eval, hC_e1, h1_e1]; exact hFitBit v) (by dsimp [e1]; omega)
                let e2 := { e1 with pc := 12, data := e1.data.set regTmp3 (v % 2), time := e1.time + 1 }
                have s1' : DetSteps w T' p' 1 e1 e2 := by
                  simpa [e2, MainSecurity.RAMBinOp.eval, hC_e1, h1_e1, Nat.and_one_is_mod] using s1
                have hT3_e2 : e2.data.regs regTmp3 = v % 2 := by simp [e2, RAMData.set]
                have hC_e2 : e2.data.regs regCur = v := by
                  simp [e2, e1, RAMData.set, Function.update_of_ne (sysReg_ne (by decide) : regCur ≠ regTmp3)]
                have hZ_e2 : e2.data.regs regZero = 0 := by
                  simp [e2, e1, RAMData.set,
                    Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp3),
                    Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regCur), hZ10]
                have s2 := detStep_branch_eq_s w T' (c := e2) (by simpa [e2] using hp'_12) (by dsimp [e2, e1]; omega)
                simp only [hT3_e2, hZ_e2] at s2
                let d12 := { e2 with pc := if decide (v % 2 = 0) then 17 else 13, time := e2.time + 1 }
                have hpcEq : (if decide (v % 2 = 0) then 17 else 13) = (if v % 2 = 0 then 17 else 13) := by
                  by_cases h : v % 2 = 0 <;> simp [h]
                refine ⟨d12, s0.trans (s1'.trans s2), hpcEq, rfl, rfl, rfl,
                  hC_e2, hT3_e2, fun rg hne1 hne2 => by
                    simp [d12, e2, e1, RAMData.set, Function.update_of_ne hne2, Function.update_of_ne hne1]⟩
              by_cases hEven : w0 % 2 = 0
              · -- Branch A: Class-0 (`12 → 17`)
                let c17 := { c12 with pc := 17, time := c12.time + 1 }
                have hSt12 : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c12 = pure (.next c17) := by
                  unfold ramStepWithin ramStep
                  simp [show c12.pc = 12 from rfl, hp0_12, ramInstrPreCost, hT12, hTmp3_12, hZ12, hEven, c17]
                have hRun12 : ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (f4 + 1) c12 =
                    ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ f4 c17 := by simp [ramRunWithin, hSt12]
                rw [hRun12] at hCB ⊢
                have hSupp12 : RAMStep.next c17 ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c12) := by
                  rw [hSt12]; simp
                have hHalts17 := hHalts12.2.2.2.2.2 (.next c17) (by dsimp [supportAnsAt]; rw [hSt12]; simp)
                have hCap17 := hB₀.inv_next hCap12 hSupp12
                have hDF17 := ramDataFits_of_stepWithin_shim hDF12 hSupp12
                cases f4 with
                | zero => exact False.elim hHalts17
                | succ f5 =>
                    have hT17 : c17.time + 1 ≤ T₀ := by
                      obtain ⟨_, hNF⟩ := pc_lt_of_halts_s hHalts17
                      by_contra h1; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin
                      rw [show c17.pc = 17 from rfl, hp0_17]; simp [ramInstrPreCost, h1]
                    have hC0_17 : c17.data.regs (capReg 0) = c.data.regs (capReg 0) :=
                      hReg12Oth (capReg 0)
                        (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regCur)
                        (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regTmp3)
                    by_cases hC0 : c.data.regs (capReg 0) = 0
                    · -- Subbranch A1: `capReg 0 = 0` abort!
                      let cAb := { c17 with pc := abortPC, time := c17.time + 1 }
                      have hSt17 : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c17 = pure (.next cAb) := by
                        unfold ramStepWithin ramStep
                        simp [show c17.pc = 17 from rfl, hp0_17, ramInstrPreCost, hT17, hC0_17, hC0,
                          show c17.data.regs regZero = 0 from hZ12, cAb]
                      have hHaltsAb := hHalts17.2.2.2.2.2 (.next cAb) (by dsimp [supportAnsAt]; rw [hSt17]; simp)
                      have hRunAb : decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (f5 + 1) c17 =
                          pure false := by
                        simp only [ramRunWithin, hSt17, pure_bind]
                        exact abortHaltCode_runWithin_false G_geom hP0Abort cAb rfl hZ12 hO12 hHaltsAb
                      have hTimeD15 : d.time + 15 ≤ T' := by
                        have := hLS.hTime; unfold abortOnceCost at hT'; dsimp [c17, c12, c11, c10] at hT17; omega
                      have hDAb : ∃ dAb : RAMCfg (linkRegs rChain (r_A + 16)),
                          ramExec (spec := spec₁) w p' T' d = ramExec (spec := spec₁) w p' T' dAb ∧
                          dAb.pc = abortPC ∧ dAb.time + 4 ≤ T' ∧ dAb.queries = c.queries ∧
                          dAb.data.regs regZero = 0 ∧ dAb.data.regs regOne = 1 ∧ (∀ x ∈ dAb.touched, x < 2 ^ w) := by
                        by_cases hM0 : d.data.mem (d.data.regs regTmp1) = 0
                        · obtain ⟨dAb, sAb, hpcAb, htAb, hqAb, hRgAb⟩ :=
                            hybPreCheck_abort0_detSteps (maxTime := T') hP9 hPre d (hLS.hpc_eq.trans hpc9)
                              hDRegZ hM0 (hDRegC0.trans hC0)
                              (by rw [hDRegT1]; exact hFitA) (by omega)
                          exact ⟨dAb, DetSteps.ramExec_eq sAb, hpcAb, by omega, hqAb.trans hLS.hQueries,
                            (hRgAb regZero).trans hDRegZ,
                            (hRgAb regOne).trans hDReg1,
                            DetSteps.touched_lt sAb hLS.hTouched⟩
                        · obtain ⟨d10, sPre, hpc10, ht10, hq10, hmem10, _, _, hRg10⟩ :=
                            hybPreCheck_nonpref_detSteps (maxTime := T') hP9 hPre d (hLS.hpc_eq.trans hpc9)
                              hDRegZ (by omega)
                              (by rw [hDRegT1]; exact hFitA) (by omega)
                          have hT1_10 : d10.data.regs regTmp1 = d.data.regs regTmp1 := hRg10 regTmp1
                          obtain ⟨d17, s1012, hpc17, ht17, hq17, _, _, _, hRg17⟩ :=
                            stepD10to12 d10 hpc10 ((hRg10 regZero).trans hDRegZ)
                              ((hRg10 regOne).trans hDReg1)
                              (by rw [hT1_10, hDRegT1]; exact hFitA) (by omega)
                          have hV10 : d10.data.mem (d10.data.regs regTmp1) = w0 := by
                            rw [hmem10, hLS.hMem, hT1_10, hDRegT1]
                          simp only [hV10, hEven, ↓reduceIte] at hpc17
                          have hC0d : d17.data.regs (capReg 0) = 0 :=
                            (hRg17 (capReg 0)
                              (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regCur)
                              (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regTmp3)).trans
                              ((hRg10 (capReg 0)).trans (hDRegC0.trans hC0))
                          have hZd : d17.data.regs regZero = 0 :=
                            (hRg17 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans
                              ((hRg10 regZero).trans hDRegZ)
                          have s17 := detStep_branch_eq_s w T' (c := d17) (by rw [hpc17]; exact hp'_17) (by omega)
                          simp only [hC0d, hZd, decide_true, ↓reduceIte] at s17
                          let dAb := { d17 with pc := abortPC, time := d17.time + 1 }
                          exact ⟨dAb, DetSteps.ramExec_eq (sPre.trans (s1012.trans s17)), rfl,
                            by dsimp [dAb]; omega, (hq17.trans hq10).trans hLS.hQueries, hZd,
                            (hRg17 regOne (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans
                              ((hRg10 regOne).trans hDReg1),
                            DetSteps.touched_lt (sPre.trans (s1012.trans s17)) hLS.hTouched⟩
                      obtain ⟨dAb, hExAb, hpcAb, htAb, hqAb, hZAb, hOAb, hTcAb⟩ := hDAb
                      obtain ⟨d_end, hAbEnd, htEnd, hqEnd, hTcEnd, hDecEnd⟩ :=
                        abortHaltCode_exec_lt_pow_s (spec := spec₁) (maxTime := T') G_geom hAbortP' dAb hpcAb hZAb hOAb hTcAb htAb
                      rw [hExAb, hAbEnd, hRunAb]
                      refine ⟨fun o ho => ?_, by simp [decodeBoolOpt_s, decodeOrDefault, hDecEnd]⟩
                      rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho; subst ho
                      exact ⟨[false], d_end, rfl, by omega, by rw [hqEnd, hqAb]; exact hHalts.2.1,
                        card_le_two_pow_of_lt hTcEnd, ⟨false, [], hDecEnd⟩⟩
                    · -- Subbranch A2: `capReg 0 > 0`: step `c17 → c18 → c19` (`.query`)!
                      let c18 := { c17 with pc := 18, time := c17.time + 1 }
                      have hSt17 : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c17 = pure (.next c18) := by
                        unfold ramStepWithin ramStep
                        simp [show c17.pc = 17 from rfl, hp0_17, ramInstrPreCost, hT17, hC0_17, hC0,
                          show c17.data.regs regZero = 0 from hZ12, c18]
                      have hRun17 : ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (f5 + 1) c17 =
                          ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ f5 c18 := by simp [ramRunWithin, hSt17]
                      rw [hRun17] at hCB ⊢
                      have hSupp17 : RAMStep.next c18 ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c17) := by
                        rw [hSt17]; simp
                      have hHalts18 := hHalts17.2.2.2.2.2 (.next c18) (by dsimp [supportAnsAt]; rw [hSt17]; simp)
                      have hCap18 := hB₀.inv_next hCap17 hSupp17
                      have hDF18 := ramDataFits_of_stepWithin_shim hDF17 hSupp17
                      cases f5 with
                      | zero => exact False.elim hHalts18
                      | succ f6 =>
                          have hT18 : c18.time + 1 ≤ T₀ := by
                            obtain ⟨_, hNF⟩ := pc_lt_of_halts_s hHalts18
                            by_contra h1; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin
                            rw [show c18.pc = 18 from rfl, hp0_18]; simp [ramInstrPreCost, h1]
                          have hFitSub : Fits w (c.data.regs (capReg 0) - 1) :=
                            lt_of_le_of_lt (Nat.sub_le _ 1) (hLS.hDataFits.1 (capReg 0))
                          let c19 := { c18 with pc := 19, data := c18.data.set (capReg 0) (c.data.regs (capReg 0) - 1),
                                                time := c18.time + 1 }
                          have hSt18 : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c18 = pure (.next c19) := by
                            unfold ramStepWithin ramStep
                            simp [show c18.pc = 18 from rfl, hp0_18, ramInstrPreCost, MainSecurity.RAMBinOp.eval,
                              hT18, show c18.data.regs (capReg 0) = c.data.regs (capReg 0) from hC0_17,
                              show c18.data.regs regOne = 1 from hO12, hFitSub, c19]
                          have hRun18 : ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (f6 + 1) c18 =
                              ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ f6 c19 := by simp [ramRunWithin, hSt18]
                          rw [hRun18] at hCB ⊢
                          have hSupp18 : RAMStep.next c19 ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c18) := by
                            rw [hSt18]; simp
                          have hHalts19 := hHalts18.2.2.2.2.2 (.next c19) (by dsimp [supportAnsAt]; rw [hSt18]; simp)
                          have hCap19 := hB₀.inv_next hCap18 hSupp18
                          have hDF19 := ramDataFits_of_stepWithin_shim hDF18 hSupp18
                          cases f6 with
                          | zero => exact False.elim hHalts19
                          | succ fuelQ =>
                              obtain ⟨hPreT19, hFitIn19, q, rem, hDec₀⟩ :=
                                query_pre_of_halts_s (by simpa [c19] using hp0_19) hHalts19
                              have hReg19 : ∀ rg : Fin (linkRegs rChain r_A),
                                  rg ≠ capReg 0 → rg ≠ regCur → rg ≠ regTmp3 → c19.data.regs rg = c.data.regs rg :=
                                fun rg h1 h2 h3 => by
                                  simp [c19, c18, c17, RAMData.set, Function.update_of_ne h1, hReg12Oth rg h2 h3]
                              have hA19 : c19.data.regs regTmp1 = c.data.regs regTmp1 :=
                                hReg19 regTmp1 (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regTmp1).symm
                                  (sysReg_ne (by decide)) (sysReg_ne (by decide))
                              have hN19 : c19.data.regs regALen = c.data.regs regALen :=
                                hReg19 regALen (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regALen).symm
                                  (sysReg_ne (by decide)) (sysReg_ne (by decide))
                              have hO19 : c19.data.regs regTmp2 = c.data.regs regTmp2 :=
                                hReg19 regTmp2 (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regTmp2).symm
                                  (sysReg_ne (by decide)) (sysReg_ne (by decide))
                              have hZ19 : c19.data.regs regZero = 0 :=
                                (hReg19 regZero (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regZero).symm
                                  (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hZeroOne.1
                              have hO1_19 : c19.data.regs regOne = 1 :=
                                (hReg19 regOne (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regOne).symm
                                  (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hZeroOne.2
                              have hTmp3_19 : c19.data.regs regTmp3 = 0 := by
                                simp [c19, c18, c17, RAMData.set,
                                  Function.update_of_ne (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regTmp3).symm,
                                  hTmp3_12, hEven]
                              have hCur19 : c19.data.regs regCur = w0 := by
                                simp [c19, c18, c17, RAMData.set,
                                  Function.update_of_ne (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regCur).symm,
                                  hCur12]
                              have hTimeD20 : d.time + 20 ≤ T' := by
                                have := hLS.hTime; unfold abortOnceCost at hT'; dsimp [c19, c18, c17, c12, c11, c10] at hPreT19; omega
                              cases hPref : M.isPref q with
                              | true =>
                                  obtain ⟨hMemA0, hwn, _, hNextEven⟩ := M.pref_word0_zero q c19.data.mem
                                    (c19.data.regs regTmp1) (c19.data.regs regALen) rem hPref hDF19.2 hDec₀
                                  have hW0Zero : w0 = 0 := by
                                    dsimp only [w0, a]; rw [← hA19]; exact hMemA0
                                  have hFitO1 := fit_out_succ_of_pref_halts hw64 M hNE_cap₀
                                    (by simpa [c19] using hp0_19) hDec₀ hPref hHalts19
                                  have hFitA1 : Fits w (d.data.regs regTmp1 + 1) := by
                                    rw [hDRegT1, ← hA19]
                                    have hNwPos : 1 ≤ wordsFor w (c19.data.regs regALen) := by
                                      unfold wordsFor; simp [show ¬ w = 0 by omega]; exact Nat.div_pos (by omega) hw0
                                    unfold Fits at hFitIn19 ⊢; omega
                                  obtain ⟨d10, sPre, hpc10, ht10, hq10, hmem10, _, hFl10, hSP10, hSL10, hSO10, hGW10,
                                    hT1_10, hAL_10, hT2_10, hOth10⟩ :=
                                    hybPreCheck_pref_detSteps (maxTime := T') hw64 hP9 hPre d (hLS.hpc_eq.trans hpc9)
                                      hDRegZ hDReg1
                                      (by rw [hLS.hMem, hDRegT1, ← hA19]; exact hMemA0)
                                      (by rw [hDRegC0]; omega)
                                      (by rw [hDRegT1]; exact hFitA) hFitA1
                                      (by rw [hDRegAL]; exact hLS.hDataFits.1 regALen)
                                      (by rw [hDRegT2, ← hO19]; exact hFitO1) (by omega)
                                  have hZ10 : d10.data.regs regZero = 0 :=
                                    (hOth10 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hDRegZ
                                  have h110 : d10.data.regs regOne = 1 :=
                                    (hOth10 regOne (sysReg_ne (by decide)) (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hDReg1
                                  obtain ⟨d17, s1012, hpc17, ht17, hq17, hmem17, _, hT3D17, hRg17⟩ :=
                                    stepD10to12 d10 hpc10 hZ10 h110 (by rw [hT1_10]; exact hFitA1) (by omega)
                                  have hV10Even : d10.data.mem (d10.data.regs regTmp1) % 2 = 0 := by
                                    rw [hmem10, hLS.hMem, hT1_10, hDRegT1, ← hA19]
                                    exact hNextEven rfl
                                  simp only [hV10Even, ↓reduceIte] at hpc17
                                  have hC0d : d17.data.regs (capReg 0) = c.data.regs (capReg 0) :=
                                    (hRg17 (capReg 0)
                                      (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regCur)
                                      (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regTmp3)).trans
                                      ((hOth10 (capReg 0)
                                        (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regTmp1)
                                        (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regALen)
                                        (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regTmp2)).trans hDRegC0)
                                  have hZd : d17.data.regs regZero = 0 :=
                                    (hRg17 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hZ10
                                  have h1d : d17.data.regs regOne = 1 :=
                                    (hRg17 regOne (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans h110
                                  have s17 := detStep_branch_eq_s w T' (c := d17) (by rw [hpc17]; exact hp'_17) (by omega)
                                  simp only [hC0d, hZd, show ¬ (c.data.regs (capReg 0) = 0) by omega,
                                    decide_false, Bool.false_eq_true, ↓reduceIte, hpc17] at s17
                                  let d18 := { d17 with pc := 18, time := d17.time + 1 }
                                  have s18 := detStep_bin_s T' (c := d18) (by simpa [d18] using hp'_18)
                                    (by rw [MainSecurity.RAMBinOp.eval]; dsimp [d18]; rw [hC0d, h1d]; exact hFitSub) (by dsimp [d18]; omega)
                                  let d19 := { d18 with pc := 19, data := d18.data.set (capReg 0) (c.data.regs (capReg 0) - 1),
                                                        time := d18.time + 1 }
                                  have s18' : DetSteps w T' p' 1 d18 d19 := by
                                    simpa [d19, d18, MainSecurity.RAMBinOp.eval, hC0d, h1d] using s18
                                  rw [DetSteps.ramExec_eq (sPre.trans (s1012.trans (s17.trans s18')))]
                                  exact hybDispatch_prefix_query hw64 (Or.inr rfl) M hSpec.bCap_le_bHeadline hB₀ hT' hBSum
                                    hPCls hPost rfl rfl (by simpa [c19] using hp0_19)
                                    (by simpa [class0JumpPC, modeAfterDPC, queryDispatchLen] using hp0_20) (by simpa [d19] using hp'_19)
                                    hDF19 hCap19 hZ19 ((hmem17.trans hmem10).trans hLS.hMem)
                                    ((hq17.trans hq10).trans hLS.hQueries)
                                    (by have := hLS.hTime; dsimp [d19, d18, c19, c18, c17, c12, c11, c10]; omega)
                                    (DetSteps.touched_lt (sPre.trans (s1012.trans (s17.trans s18'))) hLS.hTouched)
                                    (by dsimp [d19, d18, RAMData.set]; rw [Function.update_of_ne (show rHybFlag ≠ capReg 0 from (capReg_ne_gReg 0 _).symm),
                                          hRg17 rHybFlag (gReg_ne_sysReg _ _) (gReg_ne_sysReg _ _)]; exact hFl10)
                                    (by dsimp [d19, d18, RAMData.set]; rw [Function.update_of_ne (show rHybSavePtr ≠ capReg 0 from (capReg_ne_gReg 0 _).symm),
                                          hRg17 rHybSavePtr (gReg_ne_sysReg _ _) (gReg_ne_sysReg _ _), hSP10, hDRegT1, hA19])
                                    (by dsimp [d19, d18, RAMData.set]; rw [Function.update_of_ne (show rHybSaveLen ≠ capReg 0 from (capReg_ne_gReg 0 _).symm),
                                          hRg17 rHybSaveLen (gReg_ne_sysReg _ _) (gReg_ne_sysReg _ _), hSL10, hDRegAL, hN19])
                                    (by dsimp [d19, d18, RAMData.set]; rw [Function.update_of_ne (show rHybSaveOut ≠ capReg 0 from (capReg_ne_gReg 0 _).symm),
                                          hRg17 rHybSaveOut (gReg_ne_sysReg _ _) (gReg_ne_sysReg _ _), hSO10, hDRegT2, hO19])
                                    (by dsimp [d19, d18, RAMData.set]; rw [Function.update_of_ne (show rGW ≠ capReg 0 from (capReg_ne_gReg 0 _).symm),
                                          hRg17 rGW (gReg_ne_sysReg _ _) (gReg_ne_sysReg _ _)]; exact hGW10)
                                    (by dsimp [d19, d18, RAMData.set]; rw [Function.update_of_ne (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regTmp1).symm,
                                          hRg17 regTmp1 (sysReg_ne (by decide)) (sysReg_ne (by decide)), hT1_10, hDRegT1, hA19])
                                    (by dsimp [d19, d18, RAMData.set]; rw [Function.update_of_ne (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regALen).symm,
                                          hRg17 regALen (sysReg_ne (by decide)) (sysReg_ne (by decide)), hAL_10, hDRegAL, hN19])
                                    (by dsimp [d19, d18, RAMData.set]; rw [Function.update_of_ne (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regTmp2).symm,
                                          hRg17 regTmp2 (sysReg_ne (by decide)) (sysReg_ne (by decide)), hT2_10, hDRegT2, hO19])
                                    (fun _ => by rw [hCur19, hW0Zero])
                                    (fun rg h1 h2 h3 h4 => by
                                      dsimp [d19, d18, c19, c18, c17, RAMData.set]
                                      change Function.update d17.data.regs (castReg16 (capReg 0)) _ (castReg16 rg) = _
                                      rw [update_castReg16_apply_s, Function.update_apply]
                                      split_ifs
                                      · rfl
                                      · by_cases hrt3 : rg = regTmp3
                                        · subst hrt3; change d17.data.regs regTmp3 = _
                                          rw [hT3D17, hV10Even, hTmp3_12, hEven]
                                        · rw [hRg17 (castReg16 rg)
                                              (show castReg16 rg ≠ regCur from fun h => h4 rfl (castReg16_injective h))
                                              (show castReg16 rg ≠ regTmp3 from fun h => hrt3 (castReg16_injective h)),
                                            hOth10 rg h1 h2 h3, hLS.hRegs rg, hReg12Oth rg (h4 rfl) hrt3])
                                    hDec₀ hPref hHalts19 hCB
                                    (fun fuel' c₂ d₂ hLt h18 hLS₂ hH₂ hCB₂ =>
                                      hCont fuel' (B_used + 18) (B_rem - 18) c₂ d₂ (by omega)
                                        (by omega) hLS₂ hH₂ hCB₂)
                              | false =>
                                  obtain ⟨hMemPos, _⟩ := M.nonpref_word0_pos q c19.data.mem
                                    (c19.data.regs regTmp1) (c19.data.regs regALen) rem hPref hDF19.2 hDec₀
                                  have hClsTrue : clsPred₁ 0 (M.mapQ q) = true :=
                                    (M.nonpref_cls0_even q c19.data.mem (c19.data.regs regTmp1)
                                      (c19.data.regs regALen) rem rfl hPref hDF19.2 hDec₀).1
                                      (by rw [hA19]; exact hEven)
                                  obtain ⟨d10, sPre, hpc10, ht10, hq10, hmem10, _, hFl10, hRg10⟩ :=
                                    hybPreCheck_nonpref_detSteps (maxTime := T') hP9 hPre d (hLS.hpc_eq.trans hpc9)
                                      hDRegZ
                                      (by rw [hLS.hMem, hDRegT1, ← hA19]; exact hMemPos)
                                      (by rw [hDRegT1]; exact hFitA) (by omega)
                                  have hT1_10 : d10.data.regs regTmp1 = d.data.regs regTmp1 := hRg10 regTmp1
                                  obtain ⟨d17, s1012, hpc17, ht17, hq17, hmem17, hCurD17, hT3D17, hRg17⟩ :=
                                    stepD10to12 d10 hpc10 ((hRg10 regZero).trans hDRegZ)
                                      ((hRg10 regOne).trans hDReg1)
                                      (by rw [hT1_10, hDRegT1]; exact hFitA) (by omega)
                                  have hV10 : d10.data.mem (d10.data.regs regTmp1) = w0 := by
                                    rw [hmem10, hLS.hMem, hT1_10, hDRegT1]
                                  simp only [hV10, hEven, ↓reduceIte] at hpc17
                                  have hC0d : d17.data.regs (capReg 0) = c.data.regs (capReg 0) :=
                                    (hRg17 (capReg 0)
                                      (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regCur)
                                      (capReg_ne_sys 0 (by decide) (by decide) (by decide) (by decide) : capReg 0 ≠ regTmp3)).trans
                                      ((hRg10 (capReg 0)).trans hDRegC0)
                                  have hZd : d17.data.regs regZero = 0 :=
                                    (hRg17 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans
                                      ((hRg10 regZero).trans hDRegZ)
                                  have h1d : d17.data.regs regOne = 1 :=
                                    (hRg17 regOne (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans
                                      ((hRg10 regOne).trans hDReg1)
                                  have s17 := detStep_branch_eq_s w T' (c := d17) (by rw [hpc17]; exact hp'_17) (by omega)
                                  simp only [hC0d, hZd, show ¬ (c.data.regs (capReg 0) = 0) by omega,
                                    decide_false, Bool.false_eq_true, ↓reduceIte, hpc17] at s17
                                  let d18 := { d17 with pc := 18, time := d17.time + 1 }
                                  have s18 := detStep_bin_s T' (c := d18) (by simpa [d18] using hp'_18)
                                    (by rw [MainSecurity.RAMBinOp.eval]; dsimp [d18]; rw [hC0d, h1d]; exact hFitSub) (by dsimp [d18]; omega)
                                  let d19 := { d18 with pc := 19, data := d18.data.set (capReg 0) (c.data.regs (capReg 0) - 1),
                                                        time := d18.time + 1 }
                                  have s18' : DetSteps w T' p' 1 d18 d19 := by
                                    simpa [d19, d18, MainSecurity.RAMBinOp.eval, hC0d, h1d] using s18
                                  rw [DetSteps.ramExec_eq (sPre.trans (s1012.trans (s17.trans s18')))]
                                  exact hybDispatch_chain_query G_geom (Or.inr rfl) M hSpec hPtEq hkPt hNE_cap₀
                                    hEllFit hAbortFit hB₀ hT' hBSum hPCls hPost hGuard hAbortP'
                                    rfl rfl (by simpa [c19] using hp0_19)
                                    (by simpa [class0JumpPC, modeAfterDPC, queryDispatchLen] using hp0_20) (by simpa [d19] using hp'_19)
                                    hDF19 hCap19 hZ19 hO1_19 ((hmem17.trans hmem10).trans hLS.hMem)
                                    (fun rg => by
                                      dsimp [d19, d18, c19, c18, c17, RAMData.set]
                                      change Function.update d17.data.regs (castReg16 (capReg 0)) _ (castReg16 rg) = _
                                      rw [update_castReg16_apply_s, Function.update_apply]
                                      split_ifs
                                      · rfl
                                      · by_cases hrc : rg = regCur
                                        · subst hrc; change d17.data.regs regCur = _; rw [hCurD17, hV10, hCur12]
                                        · by_cases hrt3 : rg = regTmp3
                                          · subst hrt3; change d17.data.regs regTmp3 = _; rw [hT3D17, hV10, hTmp3_12]
                                          · rw [hRg17 (castReg16 rg)
                                                (show castReg16 rg ≠ regCur from fun h => hrc (castReg16_injective h))
                                                (show castReg16 rg ≠ regTmp3 from fun h => hrt3 (castReg16_injective h)),
                                              hRg10 rg, hLS.hRegs rg, hReg12Oth rg hrc hrt3])
                                    ((hq17.trans hq10).trans hLS.hQueries)
                                    (by have := hLS.hTime; dsimp [d19, d18, c19, c18, c17, c12, c11, c10]; omega)
                                    (DetSteps.touched_lt (sPre.trans (s1012.trans (s17.trans s18'))) hLS.hTouched)
                                    (by dsimp [d19, d18, RAMData.set]; rw [Function.update_of_ne (show rHybFlag ≠ capReg 0 from (capReg_ne_gReg 0 _).symm),
                                          hRg17 rHybFlag (gReg_ne_sysReg _ _) (gReg_ne_sysReg _ _)]; exact hFl10)
                                    hDec₀ hPref hClsTrue hHalts19 hCB
                                    (fun fuel' c₂ d₂ hLt hGC hLS₂ hH₂ hCB₂ =>
                                      hCont fuel' (B_used + (5 + guardStepCost isScanned w (M.mapQ q)))
                                        (B_rem - (5 + guardStepCost isScanned w (M.mapQ q))) c₂ d₂ (by omega)
                                        (by omega) hLS₂ hH₂ hCB₂)
              · -- Branch B: Class-1 (`12 → 13`, `w0 % 2 ≠ 0`, so `0 < w0`!)
                have hW0Pos : 0 < w0 := by omega
                let c13 := { c12 with pc := 13, time := c12.time + 1 }
                have hSt12 : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c12 = pure (.next c13) := by
                  unfold ramStepWithin ramStep
                  simp [show c12.pc = 12 from rfl, hp0_12, ramInstrPreCost, hT12, hTmp3_12, hZ12, hEven, c13]
                have hRun12 : ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (f4 + 1) c12 =
                    ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ f4 c13 := by simp [ramRunWithin, hSt12]
                rw [hRun12] at hCB ⊢
                have hSupp12 : RAMStep.next c13 ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c12) := by
                  rw [hSt12]; simp
                have hHalts13 := hHalts12.2.2.2.2.2 (.next c13) (by dsimp [supportAnsAt]; rw [hSt12]; simp)
                have hCap13 := hB₀.inv_next hCap12 hSupp12
                have hDF13 := ramDataFits_of_stepWithin_shim hDF12 hSupp12
                cases f4 with
                | zero => exact False.elim hHalts13
                | succ f5 =>
                    have hT13 : c13.time + 1 ≤ T₀ := by
                      obtain ⟨_, hNF⟩ := pc_lt_of_halts_s hHalts13
                      by_contra h1; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin
                      rw [show c13.pc = 13 from rfl, hp0_13]; simp [ramInstrPreCost, h1]
                    have hC1_13 : c13.data.regs (capReg 1) = c.data.regs (capReg 1) :=
                      hReg12Oth (capReg 1)
                        (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide) : capReg 1 ≠ regCur)
                        (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide) : capReg 1 ≠ regTmp3)
                    have hTimeD16 : d.time + 16 ≤ T' := by
                      have := hLS.hTime; unfold abortOnceCost at hT'; dsimp [c13, c12, c11, c10] at hT13; omega
                    obtain ⟨d10, sPre, hpc10, ht10, hq10, hmem10, _, _, hRg10⟩ :=
                      hybPreCheck_nonpref_detSteps (maxTime := T') hP9 hPre d (hLS.hpc_eq.trans hpc9)
                        hDRegZ
                        (by rw [hLS.hMem, hDRegT1]; exact hW0Pos)
                        (by rw [hDRegT1]; exact hFitA) (by omega)
                    have hT1_10 : d10.data.regs regTmp1 = d.data.regs regTmp1 := hRg10 regTmp1
                    obtain ⟨d13, s1012, hpc13, ht13, hq13, hmem13, hCurD13, hT3D13, hRg13⟩ :=
                      stepD10to12 d10 hpc10 ((hRg10 regZero).trans hDRegZ)
                        ((hRg10 regOne).trans hDReg1)
                        (by rw [hT1_10, hDRegT1]; exact hFitA) (by omega)
                    have hV10 : d10.data.mem (d10.data.regs regTmp1) = w0 := by
                      rw [hmem10, hLS.hMem, hT1_10, hDRegT1]
                    simp only [hV10, hEven, ↓reduceIte] at hpc13
                    have hC1d : d13.data.regs (capReg 1) = c.data.regs (capReg 1) :=
                      (hRg13 (capReg 1)
                        (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide) : capReg 1 ≠ regCur)
                        (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide) : capReg 1 ≠ regTmp3)).trans
                        ((hRg10 (capReg 1)).trans hDRegC1)
                    have hZd : d13.data.regs regZero = 0 :=
                      (hRg13 regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans
                        ((hRg10 regZero).trans hDRegZ)
                    have h1d : d13.data.regs regOne = 1 :=
                      (hRg13 regOne (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans
                        ((hRg10 regOne).trans hDReg1)
                    by_cases hC1 : c.data.regs (capReg 1) = 0
                    · -- Subbranch B1: `capReg 1 = 0` abort!
                      let cAb := { c13 with pc := abortPC, time := c13.time + 1 }
                      have hSt13 : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c13 = pure (.next cAb) := by
                        unfold ramStepWithin ramStep
                        simp [show c13.pc = 13 from rfl, hp0_13, ramInstrPreCost, hT13, hC1_13, hC1,
                          show c13.data.regs regZero = 0 from hZ12, cAb]
                      have hHaltsAb := hHalts13.2.2.2.2.2 (.next cAb) (by dsimp [supportAnsAt]; rw [hSt13]; simp)
                      have hRunAb : decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (f5 + 1) c13 =
                          pure false := by
                        simp only [ramRunWithin, hSt13, pure_bind]
                        exact abortHaltCode_runWithin_false G_geom hP0Abort cAb rfl hZ12 hO12 hHaltsAb
                      have s13 := detStep_branch_eq_s w T' (c := d13) (by rw [hpc13]; exact hp'_13) (by omega)
                      simp only [hC1d, hC1, hZd, decide_true, ↓reduceIte] at s13
                      let dAb := { d13 with pc := abortPC, time := d13.time + 1 }
                      obtain ⟨d_end, hAbEnd, htEnd, hqEnd, hTcEnd, hDecEnd⟩ :=
                        abortHaltCode_exec_lt_pow_s (spec := spec₁) (maxTime := T') G_geom hAbortP' dAb rfl hZd h1d
                          (DetSteps.touched_lt (sPre.trans (s1012.trans s13)) hLS.hTouched)
                          (by dsimp [dAb]; omega)
                      rw [DetSteps.ramExec_eq (sPre.trans (s1012.trans s13)), hAbEnd, hRunAb]
                      refine ⟨fun o ho => ?_, by simp [decodeBoolOpt_s, decodeOrDefault, hDecEnd]⟩
                      rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho; subst ho
                      exact ⟨[false], d_end, rfl, by dsimp [dAb] at htEnd; omega,
                        by rw [hqEnd]; dsimp [dAb]; rw [hq13, hq10, hLS.hQueries]; exact hHalts.2.1,
                        card_le_two_pow_of_lt hTcEnd, ⟨false, [], hDecEnd⟩⟩
                    · -- Subbranch B2: `capReg 1 > 0`: step `13 → 14 → 15: .query`!
                      let c14 := { c13 with pc := 14, time := c13.time + 1 }
                      have hSt13 : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c13 = pure (.next c14) := by
                        unfold ramStepWithin ramStep
                        simp [show c13.pc = 13 from rfl, hp0_13, ramInstrPreCost, hT13, hC1_13, hC1,
                          show c13.data.regs regZero = 0 from hZ12, c14]
                      have hRun13 : ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (f5 + 1) c13 =
                          ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ f5 c14 := by simp [ramRunWithin, hSt13]
                      rw [hRun13] at hCB ⊢
                      have hSupp13 : RAMStep.next c14 ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c13) := by
                        rw [hSt13]; simp
                      have hHalts14 := hHalts13.2.2.2.2.2 (.next c14) (by dsimp [supportAnsAt]; rw [hSt13]; simp)
                      have hCap14 := hB₀.inv_next hCap13 hSupp13
                      have hDF14 := ramDataFits_of_stepWithin_shim hDF13 hSupp13
                      cases f5 with
                      | zero => exact False.elim hHalts14
                      | succ f6 =>
                          have hT14 : c14.time + 1 ≤ T₀ := by
                            obtain ⟨_, hNF⟩ := pc_lt_of_halts_s hHalts14
                            by_contra h1; apply hNF; dsimp [supportAnsAt]; unfold ramStepWithin
                            rw [show c14.pc = 14 from rfl, hp0_14]; simp [ramInstrPreCost, h1]
                          have hFitSub : Fits w (c.data.regs (capReg 1) - 1) :=
                            lt_of_le_of_lt (Nat.sub_le _ 1) (hLS.hDataFits.1 (capReg 1))
                          let c15 := { c14 with pc := 15, data := c14.data.set (capReg 1) (c.data.regs (capReg 1) - 1),
                                                time := c14.time + 1 }
                          have hSt14 : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c14 = pure (.next c15) := by
                            unfold ramStepWithin ramStep
                            simp [show c14.pc = 14 from rfl, hp0_14, ramInstrPreCost, MainSecurity.RAMBinOp.eval,
                              hT14, show c14.data.regs (capReg 1) = c.data.regs (capReg 1) from hC1_13,
                              show c14.data.regs regOne = 1 from hO12, hFitSub, c15]
                          have hRun14 : ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (f6 + 1) c14 =
                              ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ f6 c15 := by simp [ramRunWithin, hSt14]
                          rw [hRun14] at hCB ⊢
                          have hSupp14 : RAMStep.next c15 ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c14) := by
                            rw [hSt14]; simp
                          have hHalts15 := hHalts14.2.2.2.2.2 (.next c15) (by dsimp [supportAnsAt]; rw [hSt14]; simp)
                          have hCap15 := hB₀.inv_next hCap14 hSupp14
                          have hDF15 := ramDataFits_of_stepWithin_shim hDF14 hSupp14
                          cases f6 with
                          | zero => exact False.elim hHalts15
                          | succ fuelQ =>
                              obtain ⟨_, _, q, rem, hDec₀⟩ :=
                                query_pre_of_halts_s (by simpa [c15] using hp0_15) hHalts15
                              have hA15 : c15.data.regs regTmp1 = c.data.regs regTmp1 := by
                                simp [c15, c14, c13, RAMData.set,
                                  Function.update_of_ne (capReg_ne_sys 1 (by decide) (by decide) (by decide) (by decide) : capReg 1 ≠ regTmp1).symm,
                                  hReg12Oth regTmp1 (sysReg_ne (by decide)) (sysReg_ne (by decide))]
                              have hPrefF : M.isPref q = false := by
                                cases hP : M.isPref q
                                · rfl
                                · obtain ⟨hM0, -, -, -⟩ := M.pref_word0_zero q c15.data.mem
                                    (c15.data.regs regTmp1) (c15.data.regs regALen) rem hP hDF15.2 hDec₀
                                  rw [hA15] at hM0
                                  dsimp [c15, c14, c13, c12, c11, c10] at hM0
                                  dsimp only [w0, a] at hW0Pos
                                  omega
                              have hClsF : clsPred₁ 0 (M.mapQ q) = false := by
                                cases hC : clsPred₁ 0 (M.mapQ q)
                                · rfl
                                · have hEv := (M.nonpref_cls0_even q c15.data.mem (c15.data.regs regTmp1)
                                    (c15.data.regs regALen) rem rfl hPrefF hDF15.2 hDec₀).2 hC
                                  rw [hA15] at hEv; exact False.elim (hEven hEv)
                              have s13 := detStep_branch_eq_s w T' (c := d13) (by rw [hpc13]; exact hp'_13) (by omega)
                              simp only [hC1d, hZd, show ¬ (c.data.regs (capReg 1) = 0) by omega,
                                decide_false, Bool.false_eq_true, ↓reduceIte, hpc13] at s13
                              let d14 := { d13 with pc := 14, time := d13.time + 1 }
                              have s14 := detStep_bin_s T' (c := d14) (by simpa [d14] using hp'_14)
                                (by rw [MainSecurity.RAMBinOp.eval]; dsimp [d14]; rw [hC1d, h1d]; exact hFitSub) (by dsimp [d14]; omega)
                              let d15 := { d14 with pc := 15, data := d14.data.set (capReg 1) (c.data.regs (capReg 1) - 1),
                                                    time := d14.time + 1 }
                              have s14' : DetSteps w T' p' 1 d14 d15 := by
                                simpa [d15, d14, MainSecurity.RAMBinOp.eval, hC1d, h1d] using s14
                              rw [DetSteps.ramExec_eq (sPre.trans (s1012.trans (s13.trans s14')))]
                              exact hybDispatch_chal_query M hSpec hB₀ hT' hBSum rfl rfl
                                hp0_15 hp0_16 hp'_15 hp'_16 hDF15 hCap15
                                ((hmem13.trans hmem10).trans hLS.hMem)
                                (fun rg => by
                                  dsimp [d15, d14, c15, c14, c13, RAMData.set]
                                  change Function.update d13.data.regs (castReg16 (capReg 1)) _ (castReg16 rg) = _
                                  rw [update_castReg16_apply_s, Function.update_apply]
                                  split_ifs
                                  · rfl
                                  · by_cases hrc : rg = regCur
                                    · subst hrc; change d13.data.regs regCur = _; rw [hCurD13, hV10, hCur12]
                                    · by_cases hrt3 : rg = regTmp3
                                      · subst hrt3; change d13.data.regs regTmp3 = _; rw [hT3D13, hV10, hTmp3_12]
                                      · rw [hRg13 (castReg16 rg)
                                            (show castReg16 rg ≠ regCur from fun h => hrc (castReg16_injective h))
                                            (show castReg16 rg ≠ regTmp3 from fun h => hrt3 (castReg16_injective h)),
                                          hRg10 rg, hLS.hRegs rg, hReg12Oth rg hrc hrt3])
                                ((hq13.trans hq10).trans hLS.hQueries)
                                (by have := hLS.hTime; dsimp [d15, d14, c15, c14, c13, c12, c11, c10]; omega)
                                (DetSteps.touched_lt (sPre.trans (s1012.trans (s13.trans s14'))) hLS.hTouched)
                                hDec₀ hPrefF hClsF hHalts15 hCB
                                (fun fuel' c₂ d₂ hLt h4 hLS₂ hH₂ hCB₂ =>
                                  hCont fuel' (B_used + 4) (B_rem - 4) c₂ d₂ (by omega)
                                    (by omega) hLS₂ hH₂ hCB₂)

/-- **Master Hybrid Post-Link Unwrap + Target-Guard Upgrade (`hybGuardProg_upgrade`):**
upgrades any single-hub linked program `p₀` over `spec₀` (e.g. `HybS0` or `HybS0 + W_leaf`) that
halts at `bCap₀` within `15 * bankSz w` and agrees at `bCap₀` with `f` into
`p' := hybGuardProg kind mode w ℓ kPt abortPC p₀` running directly over `spec₁` (`MPrimGA` or
`MPrimGA + W_leaf`), proving:
1. `TargetRAMWithin spec₁ w n_in bHead₁ T' Q₀ D' g'` at the **headline** answer budget `bHead₁`!
2. `simulateQ (restrictAnsAt bCap₁) (g' x) = simulateQ M.restrictImpl (simulateQ (restrictAnsAt bCap₀) (f x))`! -/
theorem hybGuardProg_upgrade {ι₀ ι₁ : Type}
    (spec₀ : OracleSpec.{0, 0} ι₀) (spec₁ : OracleSpec.{0, 0} ι₁)
    {In : Type} [BitCodec In]
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {bCap₁ bHead₁ : spec₁.Domain → ℕ}
    {r_A w slotWords cap0 cap1 abortPC n_in T₀ T' Q₀ D₀ D' ℓ kPt qLenMax B₀ : ℕ}
    {preBody postPrefix : RAMProgram (linkRegs rChain r_A)}
    (kind : GuardKind) (mode : CapMode)
    {clsPred₀ : Fin 4 → spec₀.Domain → Bool}
    {clsPred₁ : Fin 4 → spec₁.Domain → Bool} {isScanned : spec₁.Domain → Bool}
    {Pt : Type} [BitCodec Pt]
    (G_geom : BankGeom w slotWords)
    (M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w mode clsPred₁)
    (hCls₁One : mode = .one → ∀ q₁, clsPred₁ 0 q₁ = true)
    (hSpec : GuardClass0Spec spec₁ bCap₁ bHead₁ kind ℓ Pt (clsPred₁ 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    (hNE_cap₀ : ShortAnsNonemptyAt spec₀ bCap₀)
    (hNE_head₁ : ShortAnsNonemptyAt spec₁ bHead₁)
    (hMode : mode = .one ∨ mode = .twoSum)
    (hModeSpec₀ : ModeSpec mode spec₀ w clsPred₀)
    (hPreLen : preBody.length = 2)
    (hAbortEq : 8 + queryDispatchLen mode + postPrefix.length = abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length])
      (postPrefix ++ abortHaltCode w slotWords))
    (hrA : r_A + 4096 < immCapC)
    (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hPLenSmall : abortPC + 555 < immCapC)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    (f : In → OracleComp (unifSpec + spec₀) Bool)
    (hBits₀ : ramProgramBits
      (constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 ++
        (postPrefix ++ abortHaltCode w slotWords)) +
      (BitCodec.encode false).length ≤ D₀)
    (hD' : D₀ + 1090000 ≤ D')
    (hT' : T₀ + B₀ + abortOnceCost w ℓ qLenMax + 16 ≤ T')
    (hRun₀ : ∀ x : In, (BitCodec.encode x).length ≤ n_in →
      let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 ++
        (postPrefix ++ abortHaltCode w slotWords)
      RAMPhaseHaltsStepAt spec₀ w p₀ T₀ Q₀ (15 * bankSz w) bCap₀
        (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode x) ∧
      eqOnAnsAt (spec := spec₀) bCap₀
        (evalOracleRAM (spec := spec₀) w RAMMacros.none p₀ false T₀ x) (f x) ∧
      HybCompGuardBudget M isScanned qLenMax
        (simulateQ (restrictAnsAt (spec := spec₀) bCap₀) (f x)) B₀) :
    let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 ++
      (postPrefix ++ abortHaltCode w slotWords)
    let p' := hybGuardProg kind mode w ℓ kPt abortPC p₀
    let g' : In → OracleComp (unifSpec + spec₁) Bool :=
      fun x => evalOracleRAM (spec := spec₁) w RAMMacros.none p' false T' x
    TargetRAMWithin spec₁ w n_in bHead₁ T' Q₀ D' g' ∧
    ∀ x : In, (BitCodec.encode x).length ≤ n_in →
      simulateQ (restrictAnsAt (spec := spec₁) bCap₁) (g' x) =
        simulateQ M.restrictImpl (simulateQ (restrictAnsAt (spec := spec₀) bCap₀) (f x)) := by
  intro p₀ p' g'
  have hw64 : 64 ≤ w := G_geom.hw_lo
  have hw192 : w ≤ 192 := G_geom.hw_hi
  have hPow := G_geom.pow_eq
  have hPowImm : 2 ^ w ≤ immCapC := by
    unfold immCapC; exact Nat.pow_le_pow_right (by decide) (le_trans hw192 (by decide))
  have hAbortGe : 8 + queryDispatchLen mode ≤ abortPC := by omega
  have h6Pre0 : 6 + preBody.length = 8 := by omega
  have hp₀Len : p₀.length = abortPC + 3 := by
    dsimp only [p₀]
    simp only [List.length_append, constBootHeader_length, hPreLen,
      queryDispatchCode_length, abortHaltCode_length]
    omega
  have h9Lt : 9 < p₀.length := by rcases hMode with rfl | rfl <;> (dsimp [queryDispatchLen] at hAbortGe hp₀Len; omega)
  have hClsJumpLt : class0JumpPC mode < p₀.length := by
    rcases hMode with rfl | rfl <;> (dsimp [class0JumpPC, queryDispatchLen] at hAbortGe hp₀Len ⊢; omega)
  have hClsJumpNe9 : class0JumpPC mode ≠ 9 := by
    rcases hMode with rfl | rfl <;> (dsimp [class0JumpPC]; decide)
  have hClsJumpLtAb : class0JumpPC mode < abortPC := by
    rcases hMode with rfl | rfl <;> (dsimp [class0JumpPC, queryDispatchLen] at hAbortGe ⊢; omega)
  have hBits' : ramProgramBits p' + (BitCodec.encode false).length ≤ D' := by
    have hG := hybGuardProg_ramProgramBits_le (r_A := r_A) (w := w) (ℓ := ℓ) (kPt := kPt)
      (abortPC := abortPC) kind mode p₀ hw64 hw192 hrA
      (lt_of_lt_of_le hEllFit hPowImm) hkPt (by rw [hp₀Len]; omega) (by omega)
    dsimp only [p', p₀] at hG ⊢; omega
  let dBlocks₀ : List (ℕ × Fin (linkRegs rChain r_A) × Fin (linkRegs rChain r_A) × ℕ) :=
    [(8, regALen, regOutLen, abortPC)]
  let caps : Fin 4 → ℕ := ![cap0, cap1, 0, 0]
  have hP0All : ProgAt p₀ 0 p₀ := fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi]
  obtain ⟨hP0_012, hP0Post0⟩ := ProgAt.split_append hP0All
  obtain ⟨hP0_01, hP0Disp0⟩ := ProgAt.split_append hP0_012
  obtain ⟨hP0Boot, _⟩ := ProgAt.split_append hP0_01
  have hP0Disp : ProgAt p₀ 8 (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8) := by
    simpa [constBootHeader_length, hPreLen] using hP0Disp0
  have hP0_8 : p₀[8]? = some (.const regTmp3 (2 ^ w - 1)) := by
    have h := hP0Disp 0 (by rcases hMode with rfl | rfl <;> simp [queryDispatchCode_length, queryDispatchLen])
    rcases hMode with rfl | rfl <;> simpa [queryDispatchCode] using h
  have hWF₀ : WellFormedDispatchProg w (2 ^ w - 1) mode p₀ 6 dBlocks₀ := by
    simpa [p₀, dBlocks₀, h6Pre0] using
      wellFormedDispatchProg_singleHub (r_R := rChain) (r_A := r_A) w cap0 cap1 abortPC mode
        preBody (postPrefix ++ abortHaltCode w slotWords) (by rw [h6Pre0]; exact hAbortGe)
        hPreAllow hPostAllow
  have hClsLt0 : (0 : Fin 4).val < modeNumClasses mode := by rcases hMode with rfl | rfl <;> decide
  have hCap₀ : WellFormedCapProg spec₀ w (2 ^ w - 1) T₀ mode p₀ 6 dBlocks₀ clsPred₀ 0 (caps 0)
      (ConstBootInv 0 (caps 0)) :=
    { wf_dispatch := hWF₀
      boot_ok := bootPrefixOK_const spec₀ w T₀ p₀ caps 0 (by simpa [caps] using hP0Boot)
      mode_ok := hModeSpec₀
      cls_lt := hClsLt0 }
  obtain ⟨hB₀, hInitCap₀⟩ := wellFormedCapProg_cfgQueryBudget hCap₀
  have hP9 : p'[9]? = some (.jump p₀.length) := by
    dsimp only [p', hybGuardProg]
    rw [List.getElem?_append_left (by simp [h9Lt]), List.getElem?_set_ne hClsJumpNe9,
      List.getElem?_set_self (by simp [h9Lt])]
  have hPCls : p'[class0JumpPC mode]? = some (.jump (p₀.length + 14)) := by
    dsimp only [p', hybGuardProg]
    rw [List.getElem?_append_left (by simp [hClsJumpLt]), List.getElem?_set_self (by simp [hClsJumpLt])]
  have hPPrimeMap : ∀ pc, pc < p₀.length → pc ≠ 9 → pc ≠ class0JumpPC mode →
      p'[pc]? = Option.map (mapInstr castReg16) p₀[pc]? := by
    intro pc hlt h9 hcls
    dsimp only [p', hybGuardProg]
    rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_set_ne (Ne.symm hcls),
      List.getElem?_set_ne (Ne.symm h9), List.getElem?_map]
  have hPPrimeTail : ProgAt p' p₀.length (hybGuardTailCode (r_A := r_A) kind mode w ℓ kPt p₀.length abortPC) := by
    intro i hi; dsimp only [p', hybGuardProg]
    have hSub : p₀.length + i -
        (((p₀.map (mapInstr castReg16)).set 9 (.jump p₀.length)).set (class0JumpPC mode) (.jump (p₀.length + 14))).length = i := by
      simp
    rw [List.getElem?_append_right (by simp), hSub, List.getElem?_eq_getElem hi]
  dsimp only [hybGuardTailCode] at hPPrimeTail
  obtain ⟨hPPrePost, hPPrimeGuard0⟩ := ProgAt.split_append hPPrimeTail
  obtain ⟨hPPrimePre, hPPrimePost0⟩ := ProgAt.split_append hPPrePost
  have hPPrimePost : ProgAt p' (p₀.length + 14)
      (hybPostCheckCode (r_A := r_A) mode (p₀.length + 14 + hybPostCheckLen mode)) := by
    simpa [hybPreCheckCode_length] using hPPrimePost0
  have hPPrimeGuard : ProgAt p' (p₀.length + 14 + hybPostCheckLen mode)
      (guardTailCode (r_A := r_A) kind w ℓ kPt (p₀.length + 14 + hybPostCheckLen mode)
        (modeAfterDPC mode) abortPC) := by
    simpa [List.length_append, hybPreCheckCode_length, hybPostCheckCode_length, Nat.add_assoc] using hPPrimeGuard0
  have hP0Abort : ProgAt p₀ abortPC (abortHaltCode w slotWords) := by
    have hP0Post : ProgAt p₀ (8 + queryDispatchLen mode) (postPrefix ++ abortHaltCode w slotWords) := by
      have hOff : 0 + (constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
          queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8).length =
          8 + queryDispatchLen mode := by
        simp [constBootHeader_length, hPreLen, queryDispatchCode_length]; omega
      exact hOff ▸ hP0Post0
    obtain ⟨_, hAb0⟩ := ProgAt.split_append hP0Post
    exact hAbortEq ▸ hAb0
  have hPPrimeAbort : ProgAt p' abortPC (abortHaltCode (r_A := r_A + 16) w slotWords) := by
    intro i hi; have hi3 : i < 3 := by simpa using hi
    have hpcLt : abortPC + i < p₀.length := by omega
    have hpcNe9 : abortPC + i ≠ 9 := by rcases hMode with rfl | rfl <;> (dsimp [queryDispatchLen] at hAbortGe; omega)
    have hpcNeCls : abortPC + i ≠ class0JumpPC mode := by omega
    rw [hPPrimeMap (abortPC + i) hpcLt hpcNe9 hpcNeCls, hP0Abort i (by simp [hi3])]
    rcases i with _ | _ | _ | _ <;> (try omega) <;> rfl
  -- Outside `[9, 8 + dLen)`, `p₀` has NO `.query` instructions and never enters `[10, 8 + dLen)`
  -- (and enters `9` ONLY from `c.pc = 8` via `.const regTmp3 (2 ^ w - 1)`).
  have hOutsideMeta : ∀ {c : RAMCfg (linkRegs rChain r_A)} {instr : RAMInstr (linkRegs rChain r_A)},
      c.pc < p₀.length → c.pc ≠ 9 → ¬ (10 ≤ c.pc ∧ c.pc < 8 + queryDispatchLen mode) →
      p₀[c.pc]? = some instr →
      (∀ p l o n, instr ≠ .query p l o n) ∧
      (∀ c', RAMStep.next c' ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c) →
        ¬ (10 ≤ c'.pc ∧ c'.pc < 8 + queryDispatchLen mode) ∧
        (c'.pc = 9 → c'.data.regs regTmp3 = 2 ^ w - 1)) := by
    intro c instr hpcLt hNe9 hNotBody hp
    by_cases hpc8 : c.pc = 8
    · rw [hpc8, hP0_8] at hp; injection hp with hI; subst hI
      refine ⟨by simp, fun c' hst => ?_⟩
      have hFitM : Fits w (2 ^ w - 1) := Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
      unfold ramStepWithin ramStep at hst
      rw [hpc8, hP0_8] at hst; dsimp only [ramInstrPreCost] at hst
      split_ifs at hst with h1
      · simp only [↓reduceIte, pure_bind, h1, support_pure, Set.mem_singleton_iff,
          RAMStep.next.injEq] at hst
        subst hst; exact ⟨by dsimp only; omega, fun _ => by simp [RAMData.set]⟩
      · simp at hst
    · have hNotInD : ¬ (8 ≤ c.pc ∧ c.pc < 8 + queryDispatchLen mode) := by omega
      have hNonQ : ∀ p l o n, instr ≠ .query p l o n := by
        intro p l o n hEq; subst hEq
        by_cases hlt6 : c.pc < 6
        · exact hWF₀.no_boot_query c.pc hlt6 p l o n hp
        · have hInert := hWF₀.inert_outside c.pc hpcLt (by omega) (by
            simp only [dBlocks₀, List.map_cons, List.map_nil, List.mem_singleton]
            rintro _ rfl; exact hNotInD)
          rw [List.getElem?_eq_getElem hpcLt] at hp
          rw [Option.some.inj hp] at hInert; exact hInert
      refine ⟨hNonQ, fun c' hst => ?_⟩
      have hStepCases := next_pc_data_of_nonquery_s hp hNonQ hst
      by_cases hlt6 : c.pc < 6
      · have hBootCase : ∀ k : ℕ, k < 6 → c.pc = k →
            ¬ (10 ≤ c'.pc ∧ c'.pc < 8 + queryDispatchLen mode) ∧
            (c'.pc = 9 → c'.data.regs regTmp3 = 2 ^ w - 1) := by
          intro k hk hck
          have hAt := hP0Boot k (by rw [constBootHeader_length]; exact hk)
          have hpk : p₀[k]? = some instr := by rwa [← hck]
          rw [Nat.zero_add, hpk] at hAt
          rcases k with _ | _ | _ | _ | _ | _ | _
          any_goals omega
          all_goals
            simp only [constBootHeader, List.getElem_cons_succ, List.getElem_cons_zero, Option.some.injEq] at hAt
            subst hAt
            rcases hStepCases with h1 | ⟨_, h2, _⟩ | ⟨_, _, h2, _⟩
            · exact ⟨by omega, fun h9 => by omega⟩
            · cases h2
            · cases h2
        exact hBootCase c.pc hlt6 rfl
      · have hInert := hWF₀.inert_outside c.pc hpcLt (by omega) (by
          simp only [dBlocks₀, List.map_cons, List.map_nil, List.mem_singleton]
          rintro _ rfl; exact hNotInD)
        rw [List.getElem?_eq_getElem hpcLt] at hp
        rw [Option.some.inj hp] at hInert
        have hValidOut : ∀ t, ValidCapTarget 6 (queryDispatchLen mode) (dBlocks₀.map Prod.fst) t →
            ¬ (10 ≤ t ∧ t < 8 + queryDispatchLen mode) ∧ t ≠ 9 := by
          intro t hv; have hOut8 := hv.2 8 (by simp [dBlocks₀])
          exact ⟨by omega, by rcases hMode with rfl | rfl <;> (dsimp [queryDispatchLen] at hOut8; omega)⟩
        rcases hStepCases with h1 | ⟨t, rfl, hpc'⟩ | ⟨cnd, t, rfl, hpc'⟩
        · rw [h1]; exact ⟨by omega, fun h9 => by omega⟩
        · rw [hpc']; have hv := hValidOut t hInert; exact ⟨hv.1, fun h9 => absurd h9 hv.2⟩
        · rcases hpc' with hpc' | hpc'
          · rw [hpc']; have hv := hValidOut t hInert; exact ⟨hv.1, fun h9 => absurd h9 hv.2⟩
          · rw [hpc']; exact ⟨by omega, fun h9 => by omega⟩
  -- Core strong-fuel lockstep induction!
  have hLockstep : ∀ (fuel₀ : ℕ) (c : RAMCfg (linkRegs rChain r_A))
      (d : RAMCfg (linkRegs rChain (r_A + 16))) (B_used B_rem : ℕ),
      HybLockstepCfg w cap0 abortPC B_used mode c d →
      B_used + B_rem ≤ B₀ →
      ramRunHaltsAt spec₀ w p₀ T₀ Q₀ (15 * bankSz w) bCap₀
        (fun s => ∀ a ∈ s, a < 15 * bankSz w)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel₀ c →
      HybCompGuardBudget M isScanned qLenMax
        (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₀ c)) B_rem →
      (∀ o ∈ support (simulateQ (restrictAnsAt (spec := spec₁) bHead₁)
          (ramExec (spec := spec₁) w p' T' d)),
        ∃ out d_end, o = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
          d_end.touched.card ≤ 2 ^ w ∧
          (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
      simulateQ (restrictAnsAt (spec := spec₁) bCap₁)
        (decodeBoolOpt_s <$> ramExec (spec := spec₁) w p' T' d) =
      simulateQ M.restrictImpl
        (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₀ c)) := by
    intro fuel₀
    induction fuel₀ using Nat.strong_induction_on with
    | h fuel₀ ih =>
    cases fuel₀ with
    | zero => intro _ _ _ _ _ _ hH _; exact False.elim hH
    | succ fuel₁ =>
        intro c d B_used B_rem hLS hBSum hHalts hCB
        by_cases hpc9 : c.pc = 9
        · rcases hMode with rfl | rfl
          · exact hybDispatch_at9_one G_geom M (hCls₁One rfl) hSpec hPtEq hkPt hNE_cap₀
              hEllFit hAbortFit hB₀ hT' hBSum hP0Disp hP0Abort hP9 hPCls hPPrimeMap hPPrimePre
              hPPrimePost hPPrimeGuard hPPrimeAbort (by dsimp [queryDispatchLen] at hAbortGe; omega)
              hpc9 hLS hHalts hCB (fun f' bu' br' c₂ d₂ hLt hBS hLS₂ hH₂ hCB₂ =>
                ih f' hLt c₂ d₂ bu' br' hLS₂ hBS hH₂ hCB₂)
          · exact hybDispatch_at9_twoSum G_geom M hSpec hPtEq hkPt hNE_cap₀
              hEllFit hAbortFit hB₀ hT' hBSum hP0Disp hP0Abort hP9 hPCls hPPrimeMap hPPrimePre
              hPPrimePost hPPrimeGuard hPPrimeAbort (by dsimp [queryDispatchLen] at hAbortGe; omega)
              hpc9 hLS hHalts hCB (fun f' bu' br' c₂ d₂ hLt hBS hLS₂ hH₂ hCB₂ =>
                ih f' hLt c₂ d₂ bu' br' hLS₂ hBS hH₂ hCB₂)
        · obtain ⟨hpcLt, hNoFault₀⟩ := pc_lt_of_halts_s hHalts
          have hCTime : c.time ≤ T₀ := hHalts.1
          have hCQ : c.queries ≤ Q₀ := hHalts.2.1
          obtain ⟨instr, hp₀⟩ : ∃ instr, p₀[c.pc]? = some instr := ⟨p₀[c.pc], List.getElem?_eq_getElem hpcLt⟩
          have hNeCls : c.pc ≠ class0JumpPC mode := by
            intro h; apply hLS.hNotDispBody
            rcases hMode with rfl | rfl <;> (dsimp [class0JumpPC, queryDispatchLen] at h ⊢; omega)
          have hp' : p'[d.pc]? = some (mapInstr castReg16 instr) := by
            rw [hLS.hpc_eq, hPPrimeMap c.pc hpcLt hpc9 hNeCls, hp₀]; rfl
          obtain ⟨hNonQ, hMetaNext⟩ := hOutsideMeta hpcLt hpc9 hLS.hNotDispBody hp₀
          have hMem15LtPow : ∀ {x : ℕ}, x < 15 * bankSz w → x < 2 ^ w := by omega
          have stepDet1 : ∀ {c' : RAMCfg (linkRegs rChain r_A)} {d' : RAMCfg (linkRegs rChain (r_A + 16))},
              ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c = pure (.next c') →
              DetSteps w T' p' 1 d d' →
              d'.pc = c'.pc → c'.queries = c.queries →
              d'.data.mem = c'.data.mem →
              (∀ rg, d'.data.regs (castReg16 rg) = c'.data.regs rg) →
              d'.time ≤ c'.time + B_used →
              (∀ o ∈ support (simulateQ (restrictAnsAt (spec := spec₁) bHead₁)
                  (ramExec (spec := spec₁) w p' T' d)),
                ∃ out d_end, o = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
                  d_end.touched.card ≤ 2 ^ w ∧
                  (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
              simulateQ (restrictAnsAt (spec := spec₁) bCap₁)
                (decodeBoolOpt_s <$> ramExec (spec := spec₁) w p' T' d) =
              simulateQ M.restrictImpl
                (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
                  (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c)) := by
            intro c' d' hStep₀ hDetD hpcEq' hQueries' hMem' hRegs' hTime'
            have hstSupp : RAMStep.next c' ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c) := by
              rw [hStep₀]; simp
            have hstAns : RAMStep.next c' ∈ supportAnsAt (spec := spec₀) bCap₀
                (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c) := by
              dsimp [supportAnsAt]; rw [hStep₀]; simp
            have hHalts' := hHalts.2.2.2.2.2 (.next c') hstAns
            have hCap' := hB₀.inv_next hLS.hCapInv hstSupp
            have hDF' := ramDataFits_of_stepWithin_shim hLS.hDataFits hstSupp
            obtain ⟨hNotB', hT3'⟩ := hMetaNext c' hstSupp
            have hRunEq₀ : ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c =
                ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₁ c' := by
              simp [ramRunWithin, hStep₀]
            rw [DetSteps.ramExec_eq hDetD, hRunEq₀]
            rw [hRunEq₀] at hCB
            exact ih fuel₁ (Nat.lt_succ_self fuel₁) c' d' B_used B_rem
              { hpc_eq := hpcEq', hNotDispBody := hNotB', hTmp3At9 := hT3', hDataFits := hDF',
                hCapInv := hCap', hMem := hMem', hRegs := hRegs',
                hQueries := ((DetSteps.queries_eq hDetD).trans hLS.hQueries).trans hQueries'.symm,
                hTime := hTime', hTouched := DetSteps.touched_lt hDetD hLS.hTouched }
              hBSum hHalts' hCB
          cases instr with
          | query p l o n => exact False.elim (hNonQ p l o n rfl)
          | const dst val =>
              have hT1 : c.time + 1 ≤ T₀ ∧ Fits w val := by
                by_contra hNot; apply hNoFault₀; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp₀]
                by_cases h1 : c.time + 1 ≤ T₀
                · have h2 : ¬ Fits w val := fun hf => hNot ⟨h1, hf⟩; simp [ramInstrPreCost, h1, h2]
                · simp [ramInstrPreCost, h1]
              have hStep₀ : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c =
                  pure (.next { c with pc := c.pc + 1, data := c.data.set dst val, time := c.time + 1 }) := by
                unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, hT1.1, hT1.2]
              have hDetD := detStep_const_s (w := w) T' hp' hT1.2
                (by have := hLS.hTime; unfold abortOnceCost at hT'; omega)
              exact stepDet1 hStep₀ hDetD (by simp [hLS.hpc_eq]) rfl hLS.hMem
                (fun rg => set_castReg16_regs_s d.data c.data dst rg val hLS.hRegs)
                (by have := hLS.hTime; dsimp; omega)
          | copy dst src =>
              have hT1 : c.time + 1 ≤ T₀ := by
                by_contra h1; apply hNoFault₀; dsimp [supportAnsAt]; unfold ramStepWithin; rw [hp₀]; simp [ramInstrPreCost, h1]
              have hStep₀ : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c =
                  pure (.next { c with pc := c.pc + 1, data := c.data.set dst (c.data.regs src), time := c.time + 1 }) := by
                unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, hT1]
              have hDetD := detStep_copy_s w T' hp' (by have := hLS.hTime; unfold abortOnceCost at hT'; omega)
              exact stepDet1 hStep₀ hDetD (by simp [hLS.hpc_eq]) rfl hLS.hMem
                (fun rg => by rw [hLS.hRegs src]; exact set_castReg16_regs_s d.data c.data dst rg _ hLS.hRegs)
                (by have := hLS.hTime; dsimp; omega)
          | bin op dst i j =>
              let res := op.eval (c.data.regs i) (c.data.regs j)
              have hT1 : c.time + 1 ≤ T₀ ∧ Fits w res := by
                by_contra hNot; apply hNoFault₀; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp₀]
                by_cases h1 : c.time + 1 ≤ T₀
                · have h2 : ¬ Fits w res := fun hf => hNot ⟨h1, hf⟩; simp [ramInstrPreCost, h1, h2, res]
                · simp [ramInstrPreCost, h1]
              have hStep₀ : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c =
                  pure (.next { c with pc := c.pc + 1, data := c.data.set dst res, time := c.time + 1 }) := by
                unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, hT1.1, hT1.2, res]
              have hResD : op.eval (d.data.regs (castReg16 i)) (d.data.regs (castReg16 j)) = res := by simp [res, hLS.hRegs]
              have hDetD := detStep_bin_s (w := w) T' hp' (by rw [hResD]; exact hT1.2)
                (by have := hLS.hTime; unfold abortOnceCost at hT'; omega)
              rw [hResD] at hDetD
              exact stepDet1 hStep₀ hDetD (by simp [hLS.hpc_eq]) rfl hLS.hMem
                (fun rg => set_castReg16_regs_s d.data c.data dst rg res hLS.hRegs)
                (by have := hLS.hTime; dsimp; omega)
          | load dst addr =>
              have hT1 : c.time + 1 ≤ T₀ := by
                by_contra h1; apply hNoFault₀; dsimp [supportAnsAt]; unfold ramStepWithin; rw [hp₀]; simp [ramInstrPreCost, h1]
              let c' := { c with pc := c.pc + 1, data := c.data.set dst (c.data.mem (c.data.regs addr)),
                                 time := c.time + 1, touched := insert (c.data.regs addr) c.touched }
              have hStep₀ : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c = pure (.next c') := by
                unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, hT1, c']
              have hAddrLt : c.data.regs addr < 2 ^ w := hLS.hDataFits.1 addr
              have hDetD := detStep_load_s (w := w) T' hp' (by rw [hLS.hRegs]; exact hAddrLt)
                (by have := hLS.hTime; unfold abortOnceCost at hT'; omega)
              exact stepDet1 hStep₀ hDetD (by simp [c', hLS.hpc_eq]) rfl hLS.hMem
                (fun rg => by dsimp [c']; rw [hLS.hRegs addr, hLS.hMem]; exact set_castReg16_regs_s d.data c.data dst rg _ hLS.hRegs)
                (by have := hLS.hTime; dsimp [c']; omega)
          | store addr src =>
              have hT1 : c.time + 1 ≤ T₀ := by
                by_contra h1; apply hNoFault₀; dsimp [supportAnsAt]; unfold ramStepWithin; rw [hp₀]; simp [ramInstrPreCost, h1]
              let c' := { c with pc := c.pc + 1,
                                 data := ⟨c.data.regs, Function.update c.data.mem (c.data.regs addr) (c.data.regs src)⟩,
                                 time := c.time + 1, touched := insert (c.data.regs addr) c.touched }
              have hStep₀ : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c = pure (.next c') := by
                unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, hT1, c']
              have hAddrLt : c.data.regs addr < 2 ^ w := hLS.hDataFits.1 addr
              have hDetD := detStep_store_s (w := w) T' hp' (by rw [hLS.hRegs]; exact hAddrLt)
                (by have := hLS.hTime; unfold abortOnceCost at hT'; omega)
              exact stepDet1 hStep₀ hDetD (by simp [c', hLS.hpc_eq]) rfl
                (by simp [c', hLS.hMem, hLS.hRegs]) (fun rg => by simp [c', hLS.hRegs])
                (by have := hLS.hTime; dsimp [c']; omega)
          | jump tgt =>
              have hT1 : c.time + 1 ≤ T₀ := by
                by_contra h1; apply hNoFault₀; dsimp [supportAnsAt]; unfold ramStepWithin; rw [hp₀]; simp [ramInstrPreCost, h1]
              have hStep₀ : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c =
                  pure (.next { c with pc := tgt, time := c.time + 1 }) := by
                unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, hT1]
              have hDetD := detStep_jump_s w T' hp' (by have := hLS.hTime; unfold abortOnceCost at hT'; omega)
              exact stepDet1 hStep₀ hDetD rfl rfl hLS.hMem hLS.hRegs (by have := hLS.hTime; dsimp; omega)
          | branch cnd tgt =>
              have hT1 : c.time + 1 ≤ T₀ := by
                by_contra h1; apply hNoFault₀; dsimp [supportAnsAt]; unfold ramStepWithin; rw [hp₀]; simp [ramInstrPreCost, h1]
              cases cnd with
              | eq i j =>
                  have hStep₀ : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c =
                      pure (.next { c with pc := if decide (c.data.regs i = c.data.regs j) then tgt else c.pc + 1,
                                           time := c.time + 1 }) := by
                    unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, hT1]
                  have hDetD := detStep_branch_eq_s w T' hp' (by have := hLS.hTime; unfold abortOnceCost at hT'; omega)
                  exact stepDet1 hStep₀ hDetD (by simp [hLS.hpc_eq, hLS.hRegs]) rfl hLS.hMem hLS.hRegs
                    (by have := hLS.hTime; dsimp; omega)
              | lt i j =>
                  have hStep₀ : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c =
                      pure (.next { c with pc := if decide (c.data.regs i < c.data.regs j) then tgt else c.pc + 1,
                                           time := c.time + 1 }) := by
                    unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, hT1]
                  have hDetD := detStep_branch_lt_s w T' hp' (by have := hLS.hTime; unfold abortOnceCost at hT'; omega)
                  exact stepDet1 hStep₀ hDetD (by simp [hLS.hpc_eq, hLS.hRegs]) rfl hLS.hMem hLS.hRegs
                    (by have := hLS.hTime; dsimp; omega)
          | «macro» m dst p1 l1 p2 =>
              exfalso; apply hNoFault₀; dsimp only [supportAnsAt, ramStepWithin, ramStep]
              rw [hp₀]; dsimp only [ramInstrPreCost, RAMMacros.none]; split_ifs <;> simp
          | halt ptr len =>
              let a := c.data.regs ptr; let n := c.data.regs len; let nw := wordsFor w n
              have hT1 : c.time + 1 + nw ≤ T₀ ∧ Fits w (a + nw) := by
                by_contra hNot; apply hNoFault₀; dsimp [supportAnsAt]; unfold ramStepWithin ramStep; rw [hp₀]
                by_cases h1 : c.time + (1 + nw) ≤ T₀
                · have h2 : ¬ Fits w (a + nw) := fun hf => hNot ⟨by omega, hf⟩; simp [ramInstrPreCost, h1, h2, a, n, nw]
                · simp [ramInstrPreCost, h1, n, nw]
              let out := unpackWords w c.data.mem a n
              let c_end := { c with time := c.time + 1 + nw, touched := c.touched ∪ Finset.Ico a (a + nw) }
              have hStep₀ : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c = pure (.halt out c_end) := by
                unfold ramStepWithin ramStep; simp [hp₀, ramInstrPreCost, a, n, nw, out, c_end,
                  show c.time + (1 + nw) ≤ T₀ by omega, hT1.1, hT1.2]
              have hPost₀ : ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem) :=
                (hHalts.2.2.2.2.2 (.halt out c_end) (by dsimp [supportAnsAt]; rw [hStep₀]; simp)).2.2.2.2
              have hTD : d.time + 1 + nw ≤ T' := by have := hLS.hTime; unfold abortOnceCost at hT'; omega
              let d_end := { d with time := d.time + 1 + nw, touched := d.touched ∪ Finset.Ico a (a + nw) }
              have hExecD : ramExec (spec := spec₁) w p' T' d = pure (some (out, d_end)) := by
                rw [ramExec_step w p' T' d (by omega)]; unfold ramStepWithin ramStep
                simp only [hp', mapInstr, ramInstrPreCost, hLS.hRegs ptr, hLS.hRegs len, hLS.hMem,
                  show c.data.regs ptr = a from rfl, show c.data.regs len = n from rfl,
                  show wordsFor w n = nw from rfl, show d.time + (1 + nw) ≤ T' by omega, hT1.2,
                  ↓reduceIte, pure_bind, hTD]
                rfl
              have hRun₀Eq : ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c =
                  pure (some (out, c_end)) := by simp [ramRunWithin, hStep₀]
              refine ⟨fun o ho => ?_, by simp [hExecD, hRun₀Eq, decodeBoolOpt_s]⟩
              rw [hExecD, simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho; subst ho
              refine ⟨out, d_end, rfl, hTD, by dsimp [d_end]; rw [hLS.hQueries]; exact hCQ,
                card_le_two_pow_of_lt fun x hx => ?_, hPost₀⟩
              rcases Finset.mem_union.1 hx with hx1 | hx2
              · exact hLS.hTouched x hx1
              · have := (Finset.mem_Ico.1 hx2).2; unfold Fits at hT1; omega
          | rand dst src =>
              have hT1 : c.time + 1 ≤ T₀ := by
                by_contra h1; apply hNoFault₀; dsimp [supportAnsAt]; unfold ramStepWithin; rw [hp₀]; simp [ramInstrPreCost, h1]
              let sVal := c.data.regs src
              let cNext (v : Fin (sVal + 1)) : RAMCfg (linkRegs rChain r_A) :=
                { c with pc := c.pc + 1, data := c.data.set dst v.val, time := c.time + 1 }
              let dNext (v : Fin (sVal + 1)) : RAMCfg (linkRegs rChain (r_A + 16)) :=
                { d with pc := d.pc + 1, data := d.data.set (castReg16 dst) v.val, time := d.time + 1 }
              have hStepRaw : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c =
                  ((OracleSpec.query (spec := unifSpec + spec₀) (.inl sVal) :
                    OracleComp (unifSpec + spec₀) (Fin (sVal + 1))) >>= fun v =>
                    if Fits w v.val then pure (.next (cNext v)) else pure .fault) := by
                unfold ramStepWithin ramStep; simp only [hp₀, ramInstrPreCost, hT1, ↓reduceIte, bind_assoc, sVal]
                refine congrArg _ (funext fun v => ?_)
                by_cases hFv : Fits w v.val <;> simp [hFv, hT1, cNext]
              have hFitRand : ∀ v : Fin (sVal + 1), Fits w v.val := by
                intro v; by_contra hNFv; apply hNoFault₀; dsimp [supportAnsAt]
                rw [hStepRaw, simulateQ_bind, simulateQ_spec_query]; dsimp only [restrictAnsAt]
                rw [mem_support_bind_iff]; exact ⟨v, by simp, by simp [hNFv]⟩
              have hStep₀ : ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c =
                  ((OracleSpec.query (spec := unifSpec + spec₀) (.inl sVal) :
                    OracleComp (unifSpec + spec₀) (Fin (sVal + 1))) >>= fun v => pure (.next (cNext v))) := by
                rw [hStepRaw]; exact congrArg _ (funext fun v => by simp [hFitRand v])
              have hTD : d.time + 1 ≤ T' := by have := hLS.hTime; unfold abortOnceCost at hT'; omega
              have hExecD : ramExec (spec := spec₁) w p' T' d =
                  ((OracleSpec.query (spec := unifSpec + spec₁) (.inl sVal) :
                    OracleComp (unifSpec + spec₁) (Fin (sVal + 1))) >>=
                    fun v => ramExec (spec := spec₁) w p' T' (dNext v)) := by
                rw [ramExec_step w p' T' d (by omega)]; unfold ramStepWithin ramStep
                rw [hp']; dsimp only [mapInstr]; rw [hLS.hRegs src]
                simp only [ramInstrPreCost, hTD, ↓reduceIte, bind_assoc, pure_bind, sVal]
                exact congrArg _ (funext fun v => by simp [hFitRand v, hTD, dNext])
              have hRun₀Eq : ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ (fuel₁ + 1) c =
                  ((OracleSpec.query (spec := unifSpec + spec₀) (.inl sVal) :
                    OracleComp (unifSpec + spec₀) (Fin (sVal + 1))) >>=
                    fun v => ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₁ (cNext v)) := by
                simp only [ramRunWithin, hStep₀, bind_assoc, pure_bind]
              rw [hRun₀Eq, simulateQ_bind, simulateQ_spec_query] at hCB
              dsimp only [restrictAnsAt] at hCB; simp only [HybCompGuardBudget] at hCB
              have hIHAll : ∀ v : Fin (sVal + 1),
                  (∀ o ∈ support (simulateQ (restrictAnsAt (spec := spec₁) bHead₁)
                      (ramExec (spec := spec₁) w p' T' (dNext v))),
                    ∃ out d_end, o = some (out, d_end) ∧ d_end.time ≤ T' ∧ d_end.queries ≤ Q₀ ∧
                      d_end.touched.card ≤ 2 ^ w ∧
                      (∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))) ∧
                  simulateQ (restrictAnsAt (spec := spec₁) bCap₁)
                    (decodeBoolOpt_s <$> ramExec (spec := spec₁) w p' T' (dNext v)) =
                  simulateQ M.restrictImpl
                    (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
                      (decodeBoolOpt_s <$> ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ fuel₁ (cNext v))) := by
                intro v
                have hstSupp : RAMStep.next (cNext v) ∈ support (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c) := by
                  rw [hStep₀, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
                have hstAns : RAMStep.next (cNext v) ∈ supportAnsAt (spec := spec₀) bCap₀
                    (ramStepWithin (spec := spec₀) w RAMMacros.none T₀ p₀ c) := by
                  dsimp [supportAnsAt]; rw [hStep₀, simulateQ_bind, mem_support_bind_iff]
                  exact ⟨v, by simp [restrictAnsAt], by simp⟩
                obtain ⟨hNotB', hT3'⟩ := hMetaNext (cNext v) hstSupp
                exact ih fuel₁ (Nat.lt_succ_self fuel₁) (cNext v) (dNext v) B_used B_rem
                  { hpc_eq := by simp [cNext, dNext, hLS.hpc_eq]
                    hNotDispBody := hNotB', hTmp3At9 := hT3',
                    hDataFits := ramDataFits_of_stepWithin_shim hLS.hDataFits hstSupp,
                    hCapInv := hB₀.inv_next hLS.hCapInv hstSupp,
                    hMem := by simp [cNext, dNext, hLS.hMem],
                    hRegs := fun rg => set_castReg16_regs_s d.data c.data dst rg v.val hLS.hRegs,
                    hQueries := by simp [cNext, dNext, hLS.hQueries],
                    hTime := by have := hLS.hTime; dsimp [cNext, dNext]; omega,
                    hTouched := hLS.hTouched }
                  hBSum (hHalts.2.2.2.2.2 (.next (cNext v)) hstAns) (hCB v)
              refine ⟨fun o ho => ?_, ?_⟩
              · rw [hExecD, simulateQ_bind, simulateQ_spec_query] at ho
                dsimp only [restrictAnsAt] at ho
                obtain ⟨v, _, ho'⟩ := (mem_support_bind_iff _ _ _).1 ho
                exact (hIHAll v).1 o ho'
              · rw [hExecD, hRun₀Eq, map_bind, map_bind, simulateQ_bind, simulateQ_bind,
                  simulateQ_spec_query, simulateQ_spec_query]
                dsimp only [restrictAnsAt]
                rw [simulateQ_bind]
                have hQ : simulateQ M.restrictImpl
                    (OracleSpec.query (spec := unifSpec + specAnsAt spec₀ bCap₀) (.inl sVal) :
                      OracleComp (unifSpec + specAnsAt spec₀ bCap₀) (Fin (sVal + 1))) =
                    (OracleSpec.query (spec := unifSpec + specAnsAt spec₁ bCap₁) (.inl sVal) :
                      OracleComp (unifSpec + specAnsAt spec₁ bCap₁) (Fin (sVal + 1))) :=
                  simulateQ_spec_query M.restrictImpl (.inl sVal)
                exact (congrArg (· >>= _) hQ.symm).trans (bind_congr fun v => (hIHAll v).2)
  -- Assemble `TargetRAMWithin spec₁ w n_in bHead₁ T' Q₀ D' g'` and exact `M.restrictImpl` equality!
  have hMainPerX : ∀ x : In, (BitCodec.encode x).length ≤ n_in →
      RAMPhaseHaltsStepAt spec₁ w p' T' Q₀ (2 ^ w) bHead₁ (fun _ => True)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain (r_A + 16))) (BitCodec.encode x) ∧
      simulateQ (restrictAnsAt (spec := spec₁) bCap₁) (g' x) =
        simulateQ M.restrictImpl (simulateQ (restrictAnsAt (spec := spec₀) bCap₀) (f x)) := by
    intro x hx
    obtain ⟨⟨c₀, hLoad₀, hHalts₀⟩, hEq₀, hCB_f⟩ := hRun₀ x hx
    let bs := BitCodec.encode x; let ws_in := packBits w bs
    have hFitLoad : Fits w bs.length ∧ Fits w (ws_in.length + 1) := by
      unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀ with hF; exact hF
    have hc₀Eq : c₀ =
        { pc := 0, data := ⟨fun _ => 0, writeWords (fun _ => 0) 0 (bs.length :: ws_in)⟩,
          time := 0, queries := 0, touched := ∅ ∪ Finset.range (ws_in.length + 1) } := by
      unfold ramLoad at hLoad₀; dsimp only at hLoad₀
      rw [ite_true_of hFitLoad] at hLoad₀; exact (Option.some.inj hLoad₀).symm
    let d₀ : RAMCfg (linkRegs rChain (r_A + 16)) :=
      { pc := 0, data := ⟨fun _ => 0, writeWords (fun _ => 0) 0 (bs.length :: ws_in)⟩,
        time := 0, queries := 0, touched := ∅ ∪ Finset.range (ws_in.length + 1) }
    have hLoad' : ramLoad w (RAMSnapshot.empty (linkRegs rChain (r_A + 16))) bs = some d₀ := by
      unfold ramLoad; dsimp only; rw [ite_true_of hFitLoad]; rfl
    have hLS₀ : HybLockstepCfg w cap0 abortPC 0 mode c₀ d₀ :=
      { hpc_eq := by simp [hc₀Eq, d₀]
        hNotDispBody := by rw [hc₀Eq]; dsimp; omega
        hTmp3At9 := by rw [hc₀Eq]; dsimp; omega
        hDataFits := ramDataFits_ramLoad (ramDataFits_empty w _) hLoad₀
        hCapInv := (hInitCap₀ c₀ (by simp [hc₀Eq])).1
        hMem := by simp [hc₀Eq, d₀]
        hRegs := fun _ => by simp [hc₀Eq, d₀]
        hQueries := by simp [hc₀Eq, d₀]
        hTime := by simp [hc₀Eq, d₀]
        hTouched := fun a ha => by
          dsimp [d₀] at ha; simp only [Finset.empty_union, Finset.mem_range] at ha
          unfold Fits at hFitLoad; omega }
    have hCB_c₀ : HybCompGuardBudget M isScanned qLenMax
        (simulateQ (restrictAnsAt (spec := spec₀) bCap₀)
          (ramRunWithin (spec := spec₀) w RAMMacros.none p₀ T₀ T₀ c₀)) B₀ := by
      have hEval₀ := evalOracleRAM_eq_map_ramRunWithin_s (spec := spec₀) (p := p₀) (T := T₀) hLoad₀
      unfold eqOnAnsAt at hEq₀; rw [← hEq₀, hEval₀, simulateQ_map] at hCB_f
      exact (hybCompGuardBudget_map_iff M isScanned qLenMax decodeBoolOpt_s _ B₀).1 hCB_f
    obtain ⟨hSuppHead, hSimEqCap⟩ := hLockstep T₀ c₀ d₀ 0 B₀ hLS₀ (by omega) hHalts₀ hCB_c₀
    have hHalts' : RAMPhaseHaltsStepAt spec₁ w p' T' Q₀ (2 ^ w) bHead₁ (fun _ => True)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty (linkRegs rChain (r_A + 16))) bs := by
      refine ⟨d₀, hLoad', ?_⟩
      rw [← np_ramRunHaltsAt_iff]
      refine Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt_of_supportAnsAt
        spec₁ hNE_head₁ (fun _ _ => trivial) fun o ho => ?_
      dsimp only [Computational.Proofs.WordRAM.Link.NativePhaseReloc.supportAnsAt] at ho
      rw [ramRunWithin_eq_ramExec w p' T' T' d₀ (by simp [d₀])] at ho
      obtain ⟨out, d_end, rfl, ht, hq, hCard, hDec⟩ := hSuppHead o ho
      exact ⟨out, d_end, rfl, ht, hq, hCard, hDec, trivial⟩
    have hEqCap' : simulateQ (restrictAnsAt (spec := spec₁) bCap₁) (g' x) =
        simulateQ M.restrictImpl (simulateQ (restrictAnsAt (spec := spec₀) bCap₀) (f x)) := by
      dsimp only [g']
      rw [evalOracleRAM_eq_map_ramRunWithin_s (spec := spec₁) (p := p') (T := T') hLoad',
        ramRunWithin_eq_ramExec w p' T' T' d₀ (by simp [d₀]), hSimEqCap,
        ← evalOracleRAM_eq_map_ramRunWithin_s (spec := spec₀) (p := p₀) (T := T₀) hLoad₀]
      exact congrArg (simulateQ M.restrictImpl) hEq₀
    exact ⟨hHalts', hEqCap'⟩
  exact ⟨⟨2 ^ w, linkRegs rChain (r_A + 16), p', false, hBits',
    fun x hx => ⟨(hMainPerX x hx).1, rfl⟩⟩,
    fun x hx => (hMainPerX x hx).2⟩

end HybGuardUpgrade


/-! ## §4. Concrete Hybrid Guarded Closer Bridges (`hybGuardCloseAdvSub`, `hybGuardCloseCoin1`,
`hybGuardCloseCoin2`) -/

section HybCloserBridges

/-- **Hybrid Guarded `closeAdvSub` (`hybGuardCloseAdvSub`):**
upgrades `BankedChainLinkers.closeAdvSub_prog_at15` on `hybAmbEnv_adv w ℓ Pt W_leaf bChal`
(over `HybS0 w ℓ Pt + W_leaf`) directly to a `TargetRAMWithin` program over `MPrimGA ℓ Pt + W_leaf`
at the headline budget `ansBudgetSum (mprimAnsBudget ℓ) bChal`, preserving syntactic `IsQueryBoundP`
on both `W_leaf` (`q_chal`) and `MPrimGA ℓ Pt` (`q_prim`) and exact `eqOnAnsAt` at
`ansBudgetSum (mprimAllCapBudget ℓ) bChal` against `simulateQ (hybToMPrimAdv w ℓ Pt W_leaf) (...)`. -/
theorem hybGuardCloseAdvSub {Pt : Type} [BitCodec Pt]
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ)
    (kind : GuardKind) {ℓ kPt qLenMax B₀ : ℕ}
    {isScanned : (MPrimGA ℓ Pt + W_leaf).Domain → Bool}
    (hSpec : GuardClass0Spec (MPrimGA ℓ Pt + W_leaf)
      (ansBudgetSum (mprimAllCapBudget ℓ) bChal) (ansBudgetSum (mprimAnsBudget ℓ) bChal)
      kind ℓ Pt (clsPredTwoSum 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    {Ctx : Type} {n_W nAns_W r_A w slotWords depth : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (G_geom : BankGeom w slotWords) (hd : depth ≤ 8)
    (hLawW : LawfulBitCodec W_leaf.Domain)
    (hNE_cap₀ : ShortAnsNonemptyAt (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
    (hNE_head₁ : ShortAnsNonemptyAt (MPrimGA ℓ Pt + W_leaf) (ansBudgetSum (mprimAnsBudget ℓ) bChal))
    (hSigmaW : ∀ (wq : W_leaf.Domain) (a : W_leaf.Range wq),
      ∃ ansBits : List Bool,
        BitCodec.encode (⟨wq, a⟩ : Σ q', W_leaf.Range q') = BitCodec.encode wq ++ ansBits)
    (hAnsWLe : ∀ wq : W_leaf.Domain, (BitCodec.encode wq).length ≤ n_W → bChal wq ≤ nAns_W)
    (hSlotQA : wordsFor w (n_W + nAns_W) ≤ 2 * slotWords)
    (hSlotAns : wordsFor w nAns_W ≤ slotWords)
    (hBufQA : wordsFor w (n_W + nAns_W + 1) ≤ bankSz w)
    (hFitQA : Fits w (n_W + nAns_W + 1))
    (prol : TopPrologue (HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      .twoSum clsPredTwoSum Unit Ctx 0 r_A w slotWords depth initP0 false)
    (skel : SubSkel r_A)
    (sub : (o : Ctx) → AdvSubWhere (G := W_leaf) (hybAmbEnv_adv w ℓ Pt W_leaf bChal) bChal n_W
      (fun _ => True) Unit r_A w slotWords (initP0 o) depth)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o : Ctx, (sub o).aInLen = 0)
    (hSubTime : ∀ o : Ctx, (sub o).timeBudget ≤ prol.subTime o)
    (q_prim q_chal : ℕ)
    (hFitQPrim : Fits w q_prim) (hFitQChal : Fits w q_chal)
    (hCallersFit : skel.numCallers + prol.numCallers + 1 < 2 ^ 64)
    (hrA : r_A + 4096 < immCapC)
    (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hProgLenSmall : 1120 + 2 * (skel.numCallers + prol.numCallers) +
      prol.codeLen + skel.codeLen < immCapC)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    (hProlNoChal : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (prol.comp ()))
      (fun q => liftPred (clsPredTwoSum 1) q = true) 0)
    (hQBPrim : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp () >>= fun o => (sub o).comp ()))
      (fun q => liftPred (clsPredTwoSum 0) q = true) q_prim)
    (hGuardB : HybCompGuardBudget (hybTargetMap_adv W_leaf bChal w ℓ G_geom.hw_lo) isScanned qLenMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal))
        (prol.comp () >>= fun o => capInrChal q_chal ((sub o).comp ()))) B₀) :
    let topCallerID := skel.numCallers + prol.numCallers
    let T_linked := 8 + prol.totalBudget +
      (q_chal * topChalStepCost w topCallerID n_W nAns_W + 10) + B₀ + abortOnceCost w ℓ qLenMax + 16
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      500 * (515 + 2 * topCallerID) + 800 + 1090000
    ∃ g' : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + W_leaf)) Bool,
      IsQueryBoundP (g' ()) (fun q => q matches .inr (.inr _)) q_chal ∧
      IsQueryBoundP (g' ()) (fun q => q matches .inr (.inl _)) q_prim ∧
      TargetRAMWithin (MPrimGA ℓ Pt + W_leaf) w 0 (ansBudgetSum (mprimAnsBudget ℓ) bChal)
        T_linked (q_chal + q_prim) D_linked g' ∧
      eqOnAnsAt (spec := MPrimGA ℓ Pt + W_leaf) (ansBudgetSum (mprimAllCapBudget ℓ) bChal)
        (g' ())
        (simulateQ (hybToMPrimAdv w ℓ Pt W_leaf)
          (prol.comp () >>= fun o => capInrChal q_chal ((sub o).comp ()))) := by
  intro topCallerID T_linked D_linked
  let AE := hybAmbEnv_adv w ℓ Pt W_leaf bChal
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  obtain ⟨_, _, hBits₀, hHalts₀, hEq₀⟩ :=
    closeAdvSub_prog_at15 AE rfl G_geom hd hLawW hNE_cap₀ hSigmaW hAnsWLe
      hSlotQA hSlotAns hBufQA hFitQA prol skel sub hProlCaller hSkelMatch hSubAIn0 hSubTime
      q_prim q_chal hFitQPrim hFitQChal hCallersFit (by omega) hProlNoChal hQBPrim
  let hubTailLen := 448 + 2 * (topCallerID + 1)
  let prolPC := 21 + hubTailLen
  let subBasePC := prolPC + prol.codeLen
  let topQUpPC := subBasePC + skel.codeLen
  let topQRetPC := topQUpPC + 7
  let topHDonePC := topQRetPC + 26
  let abortPC := topHDonePC + 8
  let retTargets := skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++ [topQRetPC]
  let postPrefix :=
    primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 21 retTargets abortPC ++
    prol.mkCode prolPC (subBasePC + skel.entryOff) 21 abortPC ++
    skel.mkCode subBasePC topQUpPC topHDonePC (AE.PE.midPrimHubPC 21) abortPC ++
    topChalUpCode w slotWords topCallerID abortPC ++
    (dropPrefixPackCode (topSlot28 w slotWords) (topSlot30 w slotWords) topQRetPC ++
      [ .jump (subBasePC + skel.qRetOff) ]) ++
    canonBoolHaltCode w slotWords topHDonePC
  have hpEq : closeAdvSubProg AE.PE.midPrimHubPC prol skel q_prim q_chal =
      constBootHeader w q_prim q_chal 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC 8 ++
      (postPrefix ++ abortHaltCode w slotWords) := by
    dsimp only [closeAdvSubProg, postPrefix, topCallerID, hubTailLen, prolPC, subBasePC,
      topQUpPC, topQRetPC, topHDonePC, abortPC, retTargets]
    simp only [List.append_assoc]
  have hAbortEq : 8 + queryDispatchLen .twoSum + postPrefix.length = abortPC := by
    have hRetLen : retTargets.length = topCallerID + 1 := by
      simp [retTargets, skel.hRetLen, prol.hRetLen, topCallerID]; omega
    dsimp only [postPrefix, queryDispatchLen]
    simp only [List.length_append, primHubTailCode_length, hRetLen, prol.hCodeLen, skel.hCodeLen,
      topChalUpCode_length, dropPrefixPackCode_length, canonBoolHaltCode_length,
      List.length_cons, List.length_nil]
    dsimp only [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen, topCallerID]
    omega
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + (bootPreBody (r_A := r_A) w prolPC).length]
  have hTgtGe21 : ∀ t, 21 ≤ t → tgtOK t := fun t ht =>
    ⟨by clear * - ht; omega,
     fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; dsimp [queryDispatchLen]; clear * - ht hs; omega⟩
  have hTgt8 : tgtOK 8 :=
    ⟨by omega, fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; omega⟩
  have hMidOff := AE.PE.hMidHubOff 21
  have hPreAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (bootPreBody w prolPC) :=
    bootPreBody_progAllowed w prolPC (by dsimp [queryDispatchLen, prolPC, hubTailLen]; omega)
  have hPostAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (postPrefix ++ abortHaltCode w slotWords) := by
    have a0 := primHubTailCode_progAllowed (r_A := r_A) hrChain (hubBuf1Addr w) (hubBuf2Addr w)
      8 21 retTargets abortPC hTgt8
      (hTgtGe21 _ (by dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen]; omega))
      (fun t ht _ => hTgtGe21 t ht)
      (fun t ht => by
        dsimp [retTargets] at ht
        rcases List.mem_append.1 ht with ht12 | ht3
        · rcases List.mem_append.1 ht12 with ht1 | ht2
          · have := (skel.hRetBounds subBasePC t ht1).1
            exact hTgtGe21 t (by dsimp [subBasePC, prolPC, hubTailLen] at this; omega)
          · have := (prol.hRetBounds prolPC t ht2).1
            exact hTgtGe21 t (by dsimp [prolPC, hubTailLen] at this; omega)
        · simp only [List.mem_singleton] at ht3; subst ht3
          exact hTgtGe21 _ (by dsimp [topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen]; omega))
    have a1 := prol.hProgAllowed prolPC (subBasePC + skel.entryOff) 21 abortPC
      (hTgtGe21 _ (by dsimp [subBasePC, prolPC, hubTailLen]; omega))
      (fun _ _ => hTgtGe21 _ (by omega))
      (hTgtGe21 _ (by dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen]; omega))
      (fun t ht _ => hTgtGe21 t (by dsimp [prolPC, hubTailLen] at ht; omega))
    have a2 := skel.hProgAllowed subBasePC topQUpPC topHDonePC (AE.PE.midPrimHubPC 21) abortPC
      (hTgtGe21 _ (by dsimp [topQUpPC, subBasePC, prolPC, hubTailLen]; omega))
      (hTgtGe21 _ (by dsimp [topHDonePC, topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen]; omega))
      (hTgtGe21 _ (by omega))
      (hTgtGe21 _ (by dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen]; omega))
      (fun t ht => hTgtGe21 t (by dsimp [subBasePC, prolPC, hubTailLen] at ht; omega))
      hTgtGe21
    have a3 := topChalUpCode_progAllowed (r_A := r_A) w slotWords topCallerID abortPC
      (hTgtGe21 _ (by unfold hubLiftInrRawEntryPC; omega))
      (hTgtGe21 _ (by dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen]; omega))
    have a4 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (dropPrefixPackCode (topSlot28 w slotWords) (topSlot30 w slotWords) topQRetPC ++
          [ .jump (subBasePC + skel.qRetOff) ]) :=
      progAllowed_append
        (dropPrefixPackCode_progAllowed _ _ topQRetPC
          (fun t ht _ => hTgtGe21 t (by dsimp [topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen] at ht; omega)))
        (by
          have hJ := hTgtGe21 (subBasePC + skel.qRetOff) (by dsimp [subBasePC, prolPC, hubTailLen]; omega)
          simp [ProgAllowed, InstrAllowed, hJ])
    have a5 := canonBoolHaltCode_progAllowed (r_A := r_A) w slotWords topHDonePC
      (hTgtGe21 _ (by dsimp [topHDonePC, topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen]; omega))
    have a6 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (abortHaltCode w slotWords) := abortHaltCode_progAllowed w slotWords
    exact progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
      (progAllowed_append (progAllowed_append a0 a1) a2) a3) a4) a5) a6
  rw [hpEq] at hBits₀ hHalts₀ hEq₀
  have hUpg := hybGuardProg_upgrade (HybS0 w ℓ Pt + W_leaf) (MPrimGA ℓ Pt + W_leaf)
    (In := Unit) (n_in := 0) (cap0 := q_prim) (cap1 := q_chal) (abortPC := abortPC)
    (T₀ := 8 + prol.totalBudget + (q_chal * topChalStepCost w topCallerID n_W nAns_W + 10))
    (T' := T_linked) (Q₀ := q_chal + q_prim)
    (D₀ := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound + 500 * (515 + 2 * topCallerID) + 800)
    (D' := D_linked) (B₀ := B₀) (preBody := bootPreBody w prolPC) (postPrefix := postPrefix)
    kind .twoSum G_geom (hybTargetMap_adv W_leaf bChal w ℓ G_geom.hw_lo) (fun h => by cases h)
    hSpec hPtEq hkPt hNE_cap₀ hNE_head₁ (Or.inr rfl)
    (modeSpec_twoSum (HybS0 w ℓ Pt) W_leaf hw1) (bootPreBody_length w prolPC) hAbortEq hPreAllow hPostAllow
    hrA hEllFit
    (by dsimp [abortPC, topHDonePC, topQRetPC, topQUpPC, subBasePC, prolPC, hubTailLen, topCallerID]; omega)
    hAbortFit
    (fun () => prol.comp () >>= fun o => capInrChal q_chal ((sub o).comp ()))
    hBits₀ le_rfl le_rfl (fun () _ => ⟨hHalts₀, hEq₀, hGuardB⟩)
  have hQBInr := hybGuard_isQueryBoundP_twoSum_inr (MPrimGA ℓ Pt) W_leaf (cap0 := q_prim) (cap1 := q_chal)
    (abortPC := abortPC) (T := T_linked) (ℓ := ℓ) (kPt := kPt)
    (preBody := bootPreBody w prolPC) (postBody := postPrefix ++ abortHaltCode w slotWords)
    kind hw1 (bootPreBody_length w prolPC) (by omega) hPreAllow hPostAllow false ()
  have hQBInl := hybGuard_isQueryBoundP_twoSum_inl (MPrimGA ℓ Pt) W_leaf (cap0 := q_prim) (cap1 := q_chal)
    (abortPC := abortPC) (T := T_linked) (ℓ := ℓ) (kPt := kPt)
    (preBody := bootPreBody w prolPC) (postBody := postPrefix ++ abortHaltCode w slotWords)
    kind hw1 (bootPreBody_length w prolPC) (by omega) hPreAllow hPostAllow false ()
  dsimp only at hQBInr hQBInl
  exact ⟨_,
    isQueryBoundP_mono_pred hQBInr (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl,
    isQueryBoundP_mono_pred hQBInl (by rintro (_ | (_ | _)) h <;> simp at h ⊢) le_rfl,
    hUpg.1,
    (hUpg.2 () (by simp [BitCodec.encode])).trans
      (restrictImpl_hybToMPrimAdv W_leaf bChal w ℓ G_geom.hw_lo _).symm⟩

/-- **Hybrid Guarded `closeCoin1` (`hybGuardCloseCoin1`):**
upgrades `BankedChainLinkers.closeCoin1_prog_at15` on `hybCoinTopEnv w ℓ Pt` directly to a
`TargetRAMWithin` program over `MPrimGA ℓ Pt` at `mprimAnsBudget ℓ`, preserving syntactic
`IsQueryBoundP` (`q_prim`) and exact `eqOnAnsAt` at `mprimAllCapBudget ℓ` against
`simulateQ (hybToMPrimCoin w ℓ Pt) (...)`. -/
theorem hybGuardCloseCoin1 {Pt : Type} [BitCodec Pt]
    {ιG ιT : Type} {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    (kind : GuardKind) {ℓ kPt qLenMax B₀ : ℕ}
    {isScanned : (MPrimGA ℓ Pt).Domain → Bool}
    (hSpec : GuardClass0Spec (MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) (mprimAnsBudget ℓ)
      kind ℓ Pt (clsPredOne 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hNE_cap₀ : ShortAnsNonemptyAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
    (hNE_head₁ : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
    (prol : TopPrologue (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) .one clsPredOne
      (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) (hybCoinTopEnv w ℓ Pt).AE ansG_in n_in qPredIn Unit r_A w slotWords
        (initP0 o) j.val)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o : Ctx, (sub o).aInLen = 0)
    (hSubTime : ∀ o : Ctx, (sub o).timeBudget ≤ prol.subTime o)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in (sessPrimSpec ℓ Pt) T In Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) (hybCoinTopEnv w ℓ Pt)
      ansG_in n_in j G_geom R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 3 < 2 ^ 64)
    (hrA : r_A + 4096 < immCapC)
    (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hProgLenSmall : 1120 + 2 * (skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handleP +
      stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    (hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o =>
            ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
              (toIn o rc) qFuel))
        (fun q => liftPred (clsPredOne 0) q = true) q_prim)
    (hGuardB : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      HybCompGuardBudget (hybTargetMap_coin w ℓ G_geom.hw_lo) isScanned qLenMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o =>
            ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
              (toIn o rc) qFuel)) B₀) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 2) R.tInit Q_init
    let cStep := coinPhaseCost w (cBase + 2) R.tStep Q_step
    let cFin := coinPhaseCost w (cBase + 2) R.tFin Q_fin
    let T_linked := 8 + prol.totalBudget +
      (1 + stageInStepBound w inMode + cInit +
        qFuel * (21 * n_in + cStep + 20) + cFin + 35) + B₀ + abortOnceCost w ℓ qLenMax + 16
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handleP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (525 + 2 * cBase) + 30000 + 1090000
    ∃ g' : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + MPrimGA ℓ Pt) Bool,
      (∀ rc, IsQueryBoundP (g' rc) (fun q => q.isRight = true) q_prim) ∧
      TargetRAMWithin (MPrimGA ℓ Pt) w sessionWireMin (mprimAnsBudget ℓ) T_linked q_prim D_linked g' ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        eqOnAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) (g' rc)
          (simulateQ (hybToMPrimCoin w ℓ Pt)
            (prol.comp rc >>= fun o =>
              ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
                (toIn o rc) qFuel)) := by
  intro cBase cInit cStep cFin T_linked D_linked
  let CE := hybCoinTopEnv w ℓ Pt
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  obtain ⟨_, hBits₀, hMain₀⟩ :=
    closeCoin1_prog_at15 CE j G_geom hNE_cap₀ prol skel sub hProlCaller hSkelMatch hSubAIn0 hSubTime
      R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin S q_prim hFitQPrim hCallersFit
      (by clear * - hProgLenSmall; omega) hQBPrim
  let hubTailLen := 448 + 2 * (cBase + 3)
  let prolPC := 14 + hubTailLen
  let entryPC := prolPC + prol.codeLen
  let initUnitPC := entryPC + 1 + stageInCodeLen w inMode
  obtain ⟨uInit, huInit⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.initP := ⟨_, rfl⟩
  let subBasePC := initUnitPC + uInit
  let handleEntryPC := subBasePC + skel.codeLen
  let handleUnitPC := handleEntryPC + 30
  obtain ⟨uHandle, huHandle⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.handleP := ⟨_, rfl⟩
  let childHaltPC := handleUnitPC + uHandle
  let fuelZeroPC := childHaltPC + 6
  let loadFinPC := childHaltPC + 7
  let finUnitPC := loadFinPC + 4
  obtain ⟨uFin, huFin⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.finishP := ⟨_, rfl⟩
  let initCallPC := finUnitPC + uFin
  let handleCallPC := initCallPC + 2
  let finCallPC := handleCallPC + 2
  let topHDonePC := finCallPC + 2
  obtain ⟨abortPC, habortPC⟩ : ∃ ab, ab = topHDonePC + 8 := ⟨_, rfl⟩
  obtain ⟨retTargets, hretTargets⟩ : ∃ rt, rt = skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++
    [ relocCallDispPC initUnitPC R.initP,
      relocCallDispPC handleUnitPC R.handleP,
      relocCallDispPC finUnitPC R.finishP ] := ⟨_, rfl⟩
  obtain ⟨postPrefix, hPostPrefix⟩ : ∃ pp, pp =
    primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC ++
    prol.mkCode prolPC entryPC 14 abortPC ++
    ([ .const (sFuel1 j) qFuel ] ++
      stageInCode w slotWords j.val (stageBank w j) (entryPC + 1) inMode) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      initUnitPC initCallPC (subBasePC + skel.entryOff) abortPC R.initP ++
    skel.mkCode subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC ++
    ([ .branch (.eq (sFuel1 j) regZero) fuelZeroPC,
       .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
      loadGQAtStageBankCode w j (handleEntryPC + 2)) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      handleUnitPC handleCallPC (subBasePC + skel.qRetOff) abortPC R.handleP ++
    (extractBoolBitCode (sBit j) childHaltPC ++
      [ .jump loadFinPC, .const (sBit j) 0 ]) ++
    loadBoolForStageCode w j ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      finUnitPC finCallPC topHDonePC abortPC R.finishP ++
    (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14)) ++
    canonBoolHaltCode w slotWords topHDonePC := ⟨_, rfl⟩
  have hpEq : closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim =
      constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
      (postPrefix ++ abortHaltCode w slotWords) := by
    rw [hPostPrefix, hretTargets, habortPC]
    dsimp only [closeCoin1Prog, closeCoin1ProgBody, cBase, hubTailLen, prolPC, entryPC, initUnitPC,
      subBasePC, handleEntryPC, handleUnitPC, childHaltPC, fuelZeroPC, loadFinPC, finUnitPC,
      initCallPC, handleCallPC, finCallPC, topHDonePC]
    rw [← huInit, ← huHandle, ← huFin]; simp only [List.append_assoc]
  have hAbortEq : 8 + queryDispatchLen .one + postPrefix.length = abortPC := by
    have hRetLen : retTargets.length = cBase + 3 := by
      rw [hretTargets]; dsimp only [cBase]
      simp only [List.length_append, skel.hRetLen, prol.hRetLen, List.length_cons, List.length_nil]
    rw [hPostPrefix, habortPC]; dsimp only [queryDispatchLen]
    simp only [List.length_append, primHubTailCode_length, hRetLen, prol.hCodeLen,
      stageInCode_length, relocCallUnit_stage_length, skel.hCodeLen, loadGQAtStageBankCode_length,
      extractBoolBitCode_length, loadBoolForStageCode_length, coinQCallCode_length,
      canonBoolHaltCode_length, List.length_cons, List.length_nil]
    rw [← huInit, ← huHandle, ← huFin]
    clear * -
    dsimp only [topHDonePC, finCallPC, handleCallPC, initCallPC, finUnitPC,
      loadFinPC, childHaltPC, handleUnitPC, handleEntryPC, subBasePC, initUnitPC,
      entryPC, prolPC, hubTailLen]
    omega
  have hGeProl : 14 ≤ prolPC := Nat.le_add_right 14 hubTailLen
  have hGeEnt : 14 ≤ entryPC := le_trans hGeProl (Nat.le_add_right _ _)
  have hGeIU : 14 ≤ initUnitPC := le_trans hGeEnt (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hGeSub : 14 ≤ subBasePC := le_trans hGeIU (Nat.le_add_right _ _)
  have hGeHE : 14 ≤ handleEntryPC := le_trans hGeSub (Nat.le_add_right _ _)
  have hGeHU : 14 ≤ handleUnitPC := le_trans hGeHE (Nat.le_add_right _ _)
  have hGeCH : 14 ≤ childHaltPC := le_trans hGeHU (Nat.le_add_right _ _)
  have hGeFZ : 14 ≤ fuelZeroPC := le_trans hGeCH (Nat.le_add_right _ _)
  have hGeLF : 14 ≤ loadFinPC := le_trans hGeCH (Nat.le_add_right _ _)
  have hGeFU : 14 ≤ finUnitPC := le_trans hGeLF (Nat.le_add_right _ _)
  have hGeIC : 14 ≤ initCallPC := le_trans hGeFU (Nat.le_add_right _ _)
  have hGeHC : 14 ≤ handleCallPC := le_trans hGeIC (Nat.le_add_right _ _)
  have hGeFC : 14 ≤ finCallPC := le_trans hGeHC (Nat.le_add_right _ _)
  have hGeHD : 14 ≤ topHDonePC := le_trans hGeFC (Nat.le_add_right _ _)
  have hGeAb : 14 ≤ abortPC := habortPC ▸ le_trans hGeHD (Nat.le_add_right _ _)
  have hGeSubEnt : 14 ≤ subBasePC + skel.entryOff := le_trans hGeSub (Nat.le_add_right _ _)
  have hGeSubQR : 14 ≤ subBasePC + skel.qRetOff := le_trans hGeSub (Nat.le_add_right _ _)
  have hGeMid : 14 ≤ CE.AE.PE.midPrimHubPC 14 := (CE.AE.PE.hMidHubOff 14).1
  have hGeRaw : 14 ≤ CE.rawPrimHubPC 14 := (CE.hRawHubOff 14).1
  have hGeCH5 : 14 ≤ childHaltPC + 5 := le_trans hGeCH (Nat.le_add_right _ _)
  have hGeHD5 : 14 ≤ topHDonePC + 5 := le_trans hGeHD (Nat.le_add_right _ _)
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w prolPC).length]
  have hTgtGe14 : ∀ t, 14 ≤ t → tgtOK t := fun t ht =>
    ⟨by clear * - ht; omega,
     fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; dsimp [queryDispatchLen]; clear * - ht hs; omega⟩
  have hTgt8 : tgtOK 8 :=
    ⟨by clear * -; omega, fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; clear * - hs; omega⟩
  have bDisp0 := relocCallDispPC_bounds (r_A := r_A) j hr₀ initUnitPC R.initP
  have bDisp1 := relocCallDispPC_bounds (r_A := r_A) j hr₀ handleUnitPC R.handleP
  have bDisp2 := relocCallDispPC_bounds (r_A := r_A) j hr₀ finUnitPC R.finishP
  have hPreAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (bootPreBody w prolPC) := bootPreBody_progAllowed w prolPC hGeProl
  have hPostAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (postPrefix ++ abortHaltCode w slotWords) := by
    rw [hPostPrefix]
    have pF1 : isProtectedCapReg (sFuel1 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have pBit : isProtectedCapReg (sBit (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have rBit : (!isProtectedCapReg (sBit (r_A := r_A) j)) = true := by rw [pBit]; rfl
    have a0 := primHubTailCode_progAllowed (r_A := r_A) hrChain (hubBuf1Addr w) (hubBuf2Addr w)
      8 14 retTargets abortPC hTgt8 (hTgtGe14 _ hGeAb) (fun t ht _ => hTgtGe14 t ht)
      (fun t ht => by
        rw [hretTargets] at ht
        rcases List.mem_append.1 ht with ht12 | ht3
        · rcases List.mem_append.1 ht12 with ht1 | ht2
          · exact hTgtGe14 t (le_trans hGeSub (skel.hRetBounds subBasePC t ht1).1)
          · exact hTgtGe14 t (le_trans hGeProl (prol.hRetBounds prolPC t ht2).1)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3
          rcases ht3 with rfl | rfl | rfl
          · exact hTgtGe14 _ (le_trans hGeIU bDisp0.1)
          · exact hTgtGe14 _ (le_trans hGeHU bDisp1.1)
          · exact hTgtGe14 _ (le_trans hGeFU bDisp2.1))
    have a1 := prol.hProgAllowed prolPC entryPC 14 abortPC
      (hTgtGe14 _ hGeEnt) (fun _ _ => hTgtGe14 _ (Nat.le_add_right 14 _))
      (hTgtGe14 _ hGeAb) (fun t ht _ => hTgtGe14 t (le_trans hGeProl ht))
    have a2 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        ([ .const (sFuel1 j) qFuel ] ++
          stageInCode w slotWords j.val (stageBank w j) (entryPC + 1) inMode) :=
      progAllowed_append (by simp [ProgAllowed, InstrAllowed, pF1])
        (stageInCode_progAllowed w slotWords j.val (stageBank w j) (entryPC + 1) inMode
          (fun t ht _ => hTgtGe14 t (le_trans hGeEnt (le_trans (Nat.le_succ _) ht))))
    have a3 := relocCallUnit_progAllowed (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
      initUnitPC initCallPC (subBasePC + skel.entryOff) abortPC R.initP
      (hTgtGe14 _ hGeIC) (hTgtGe14 _ hGeSubEnt) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGeIU ht))
    have a4 := skel.hProgAllowed subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC
      (hTgtGe14 _ hGeHE) (hTgtGe14 _ hGeCH) (hTgtGe14 _ hGeMid) (hTgtGe14 _ hGeAb)
      (fun t ht => hTgtGe14 t (le_trans hGeSub ht)) (fun t ht => hTgtGe14 t (le_trans (by decide : 14 ≤ 21) ht))
    have a5 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        ([ .branch (.eq (sFuel1 j) regZero) fuelZeroPC, .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
          loadGQAtStageBankCode w j (handleEntryPC + 2)) :=
      progAllowed_append
        (by have hFZ := hTgtGe14 fuelZeroPC hGeFZ; simp [ProgAllowed, InstrAllowed, pF1, hFZ])
        (loadGQAtStageBankCode_progAllowed w j (handleEntryPC + 2)
          (fun t ht _ => hTgtGe14 t (le_trans hGeHE (le_trans (Nat.le_add_right _ 2) ht))))
    have a6 := relocCallUnit_progAllowed (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
      handleUnitPC handleCallPC (subBasePC + skel.qRetOff) abortPC R.handleP
      (hTgtGe14 _ hGeHC) (hTgtGe14 _ hGeSubQR) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGeHU ht))
    have a7 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (extractBoolBitCode (sBit j) childHaltPC ++ [ .jump loadFinPC, .const (sBit j) 0 ]) :=
      progAllowed_append
        (extractBoolBitCode_progAllowed (sBit j) childHaltPC rBit (hTgtGe14 _ hGeCH5))
        (by have hLF := hTgtGe14 loadFinPC hGeLF; simp [ProgAllowed, InstrAllowed, pBit, hLF])
    have a8 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (loadBoolForStageCode w j) := loadBoolForStageCode_progAllowed w j
    have a9 := relocCallUnit_progAllowed (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
      finUnitPC finCallPC topHDonePC abortPC R.finishP
      (hTgtGe14 _ hGeFC) (hTgtGe14 _ hGeHD) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGeFU ht))
    have a10 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14) ++
         coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++
         coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14)) :=
      progAllowed_append
        (progAllowed_append (coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw))
          (coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw)))
        (coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw))
    have a11 := canonBoolHaltCode_progAllowed (r_A := r_A) w slotWords topHDonePC (hTgtGe14 _ hGeHD5)
    have a12 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (abortHaltCode w slotWords) := abortHaltCode_progAllowed w slotWords
    exact progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
      (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
      (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
        a0 a1) a2) a3) a4) a5) a6) a7) a8) a9) a10) a11) a12
  rw [hpEq] at hBits₀ hMain₀
  have hUpg := hybGuardProg_upgrade (HybS0 w ℓ Pt) (MPrimGA ℓ Pt)
    (In := BitVec 256 × BitVec 256) (n_in := sessionWireMin)
    (cap0 := q_prim) (cap1 := 0) (abortPC := abortPC)
    (T₀ := 8 + prol.totalBudget + (1 + stageInStepBound w inMode + cInit +
      qFuel * (21 * n_in + cStep + 20) + cFin + 35))
    (T' := T_linked) (Q₀ := q_prim)
    (D₀ := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handleP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (525 + 2 * cBase) + 30000)
    (D' := D_linked) (B₀ := B₀) (preBody := bootPreBody w prolPC) (postPrefix := postPrefix)
    kind .one G_geom (hybTargetMap_coin w ℓ G_geom.hw_lo) (fun _ _ => rfl)
    hSpec hPtEq hkPt hNE_cap₀ hNE_head₁ (Or.inl rfl)
    (modeSpec_one (HybS0 w ℓ Pt) hw1) (bootPreBody_length w prolPC) hAbortEq hPreAllow hPostAllow
    hrA hEllFit
    (by rw [← huInit, ← huHandle, ← huFin] at hProgLenSmall; rw [habortPC]
        dsimp only [topHDonePC, finCallPC, handleCallPC, initCallPC, finUnitPC, loadFinPC,
          childHaltPC, handleUnitPC, handleEntryPC, subBasePC, initUnitPC, entryPC, prolPC, hubTailLen, cBase]
        generalize immCapC = C at hProgLenSmall ⊢; clear * - hProgLenSmall; omega)
    hAbortFit
    (fun rc => prol.comp rc >>= fun o =>
      ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel)
    hBits₀ le_rfl le_rfl (fun rc hrc => ⟨(hMain₀ rc).1, (hMain₀ rc).2, hGuardB rc hrc⟩)
  have hQBAll : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (evalOracleRAM (spec := MPrimGA ℓ Pt) w RAMMacros.none
          (hybGuardProg kind .one w ℓ kPt abortPC
            (constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
              queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
              (postPrefix ++ abortHaltCode w slotWords)))
          false T_linked rc)
        (fun q => q.isRight = true) q_prim := fun rc =>
    hybGuard_isQueryBoundP_one (MPrimGA ℓ Pt) (cap0 := q_prim) (abortPC := abortPC) (T := T_linked)
      (ℓ := ℓ) (kPt := kPt) (preBody := bootPreBody w prolPC)
      (postBody := postPrefix ++ abortHaltCode w slotWords)
      kind hw1 (bootPreBody_length w prolPC) hGeAb hPreAllow hPostAllow false rc
  exact ⟨_, hQBAll, hUpg.1, fun rc hrc =>
    (hUpg.2 rc hrc).trans (restrictImpl_hybToMPrimCoin w ℓ G_geom.hw_lo _).symm⟩

private theorem hybCloseCoin2_progLenSmall₀ {a b c d e f g h i j C : ℕ}
    (hlt : 1220 + a + b + c + d + e + f + g + h + i + j < C) :
    650 + a + b + c + d + e + f + g + h + i + j < C :=
  lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_right (by decide : 650 ≤ 1220) a) b) c) d) e) f) g) h) i) j)
    hlt

private theorem hybCloseCoin2_abortPC_lt
    {nc1 nc2 pLen kLen sLen u1 u2 u3 u4 u5 u6 C : ℕ}
    (h : 1220 + 2 * (nc1 + nc2 + 6) + pLen + kLen + sLen + u1 + u2 + u3 + u4 + u5 + u6 < C) :
    (14 + (448 + 2 * (nc1 + nc2 + 6)) + pLen + 3 + sLen + u1 + kLen + 31 + u2 + 34 + 3 +
      u3 + 30 + u4 + 10 + 4 + u5 + 4 + u6 + 2 + 2 + 2 + 2 + 2 + 2 + 8) + 555 < C := by
  refine lt_of_le_of_lt ?_ h
  calc (14 + (448 + 2 * (nc1 + nc2 + 6)) + pLen + 3 + sLen + u1 + kLen + 31 + u2 + 34 + 3 +
          u3 + 30 + u4 + 10 + 4 + u5 + 4 + u6 + 2 + 2 + 2 + 2 + 2 + 2 + 8) + 555
      = 1156 + (2 * (nc1 + nc2 + 6) + pLen + kLen + sLen + u1 + u2 + u3 + u4 + u5 + u6) := by ring
    _ ≤ 1220 + (2 * (nc1 + nc2 + 6) + pLen + kLen + sLen + u1 + u2 + u3 + u4 + u5 + u6) :=
        Nat.add_le_add_right (by decide) _
    _ = 1220 + 2 * (nc1 + nc2 + 6) + pLen + kLen + sLen + u1 + u2 + u3 + u4 + u5 + u6 := by ring

private theorem hybCloseCoin2Prog_structure {Pt : Type} [BitCodec Pt]
    {Ctx : Type} {r_A w ℓ slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8)
    (prol : TopPrologue (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) .one clsPredOne
      (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (inMode : StageInMode)
    (qFuel₁ qFuel₂ q_prim : ℕ)
    (hProgLenSmall : 1220 + 2 * (skel.numCallers + prol.numCallers + 6) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handlePreP +
      stageUnitLen r_A j hr₀ R.resumeP + stageUnitLen r_A j hr₀ R.handlePostP +
      stageUnitLen r_A j hr₀ R.chDoneP + stageUnitLen r_A j hr₀ R.finishP < immCapC) :
    let CE := hybCoinTopEnv w ℓ Pt
    let prolPC := 14 + (448 + 2 * (skel.numCallers + prol.numCallers + 6))
    let tgtOK := ValidCapTarget 6 (queryDispatchLen .one)
      [6 + (bootPreBody (r_A := r_A) w prolPC).length]
    ∃ (abortPC : ℕ) (postPrefix : RAMProgram (linkRegs rChain r_A)),
      closeCoin2Prog CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim =
        constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
        queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
        (postPrefix ++ abortHaltCode w slotWords) ∧
      8 + queryDispatchLen .one + postPrefix.length = abortPC ∧
      14 ≤ abortPC ∧
      abortPC + 555 < immCapC ∧
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
        tgtOK (bootPreBody w prolPC) ∧
      ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
        tgtOK (postPrefix ++ abortHaltCode w slotWords) := by
  intro CE _ _
  let cBase := skel.numCallers + prol.numCallers
  let hubTailLen := 448 + 2 * (cBase + 6)
  let prolPC := 14 + hubTailLen
  let entryPC := prolPC + prol.codeLen
  let initUnitPC := entryPC + 3 + stageInCodeLen w inMode
  obtain ⟨uInit, huInit⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.initP := ⟨_, rfl⟩
  let subBasePC := initUnitPC + uInit
  let handleEntryPC := subBasePC + skel.codeLen
  let preUnitPC := handleEntryPC + 31
  obtain ⟨uPre, huPre⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.handlePreP := ⟨_, rfl⟩
  let preExitPC := preUnitPC + uPre
  let resEntryPC := preExitPC + 34
  let resUnitPC := resEntryPC + 3
  obtain ⟨uRes, huRes⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.resumeP := ⟨_, rfl⟩
  let postCheckPC := resUnitPC + uRes
  let postUnitPC := postCheckPC + 30
  obtain ⟨uPost, huPost⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.handlePostP := ⟨_, rfl⟩
  let childHaltPC := postUnitPC + uPost
  let postZeroPC := childHaltPC + 7
  let preZeroPC := childHaltPC + 9
  let loadCDPC := childHaltPC + 10
  let cdUnitPC := loadCDPC + 4
  obtain ⟨uCD, huCD⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.chDoneP := ⟨_, rfl⟩
  let loadFinPC := cdUnitPC + uCD
  let finUnitPC := loadFinPC + 4
  obtain ⟨uFin, huFin⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.finishP := ⟨_, rfl⟩
  let initCallPC := finUnitPC + uFin
  let preCallPC := initCallPC + 2
  let resCallPC := preCallPC + 2
  let postCallPC := resCallPC + 2
  let cdCallPC := postCallPC + 2
  let finCallPC := cdCallPC + 2
  let topHDonePC := finCallPC + 2
  obtain ⟨abortPC, habortPC⟩ : ∃ ab, ab = topHDonePC + 8 := ⟨_, rfl⟩
  obtain ⟨retTargets, hretTargets⟩ : ∃ rt, rt = skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++
    [ relocCallDispPC initUnitPC R.initP,
      relocCallDispPC preUnitPC R.handlePreP,
      relocCallDispPC resUnitPC R.resumeP,
      relocCallDispPC postUnitPC R.handlePostP,
      relocCallDispPC cdUnitPC R.chDoneP,
      relocCallDispPC finUnitPC R.finishP ] := ⟨_, rfl⟩
  obtain ⟨postPrefix, hPostPrefix⟩ : ∃ pp, pp =
    primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC ++
    prol.mkCode prolPC entryPC 14 abortPC ++
    ([ .const (sFuel1 j) qFuel₁, .const (sFuel2 j) qFuel₂, .const (sMode j) 0 ] ++
      stageInCode w slotWords j.val (stageBank w j) (entryPC + 3) inMode) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      initUnitPC initCallPC (subBasePC + skel.entryOff) abortPC R.initP ++
    skel.mkCode subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC ++
    ([ .branch (.eq (sMode j) regOne) postCheckPC,
       .branch (.eq (sFuel1 j) regZero) preZeroPC,
       .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
      loadGQAtStageBankCode w j (handleEntryPC + 3)) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      preUnitPC preCallPC preExitPC abortPC R.handlePreP ++
    preExitCode w slotWords j preExitPC (subBasePC + skel.qRetOff) resEntryPC ++
    ([ .const (sMode j) 1 ] ++ loadEmptyAtStageBankCode w j) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      resUnitPC resCallPC (subBasePC + skel.qRetOff) abortPC R.resumeP ++
    ([ .branch (.eq (sFuel2 j) regZero) postZeroPC,
       .bin .sub (sFuel2 j) (sFuel2 j) regOne ] ++
      loadGQAtStageBankCode w j (postCheckPC + 2)) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      postUnitPC postCallPC (subBasePC + skel.qRetOff) abortPC R.handlePostP ++
    (extractBoolBitCode (sBit j) childHaltPC ++
      [ .branch (.eq (sMode j) regOne) loadFinPC, .jump loadCDPC,
        .const (sBit j) 0, .jump loadFinPC, .const (sBit j) 0 ]) ++
    loadBoolForStageCode w j ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      cdUnitPC cdCallPC loadFinPC abortPC R.chDoneP ++
    loadBoolForStageCode w j ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      finUnitPC finCallPC topHDonePC abortPC R.finishP ++
    (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 3) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 4) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 5) (CE.rawPrimHubPC 14)) ++
    canonBoolHaltCode w slotWords topHDonePC := ⟨_, rfl⟩
  have hpEq : closeCoin2Prog CE j prol skel R hr₀ inMode qFuel₁ qFuel₂ q_prim =
      constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
      (postPrefix ++ abortHaltCode w slotWords) := by
    rw [hPostPrefix, hretTargets, habortPC]
    dsimp only [closeCoin2Prog, closeCoin2ProgBody, closeCoin2PostBody, cBase, hubTailLen, prolPC,
      entryPC, initUnitPC, subBasePC, handleEntryPC, preUnitPC, preExitPC, resEntryPC, resUnitPC,
      postCheckPC, postUnitPC, childHaltPC, postZeroPC, preZeroPC, loadCDPC, cdUnitPC, loadFinPC,
      finUnitPC, initCallPC, preCallPC, resCallPC, postCallPC, cdCallPC, finCallPC, topHDonePC]
    rw [← huInit, ← huPre, ← huRes, ← huPost, ← huCD, ← huFin]
  have hAbortEq : 8 + queryDispatchLen .one + postPrefix.length = abortPC := by
    have hRetLen : retTargets.length = cBase + 6 := by
      rw [hretTargets]; dsimp only [cBase]
      simp only [List.length_append, skel.hRetLen, prol.hRetLen, List.length_cons, List.length_nil]
    rw [hPostPrefix, habortPC]; dsimp only [queryDispatchLen]
    simp only [List.length_append, primHubTailCode_length, hRetLen, prol.hCodeLen,
      stageInCode_length, relocCallUnit_stage_length, skel.hCodeLen, loadGQAtStageBankCode_length,
      preExitCode_length, loadEmptyAtStageBankCode_length, extractBoolBitCode_length,
      loadBoolForStageCode_length, coinQCallCode_length, canonBoolHaltCode_length,
      List.length_cons, List.length_nil]
    rw [← huInit, ← huPre, ← huRes, ← huPost, ← huCD, ← huFin]
    clear * -
    dsimp only [topHDonePC, finCallPC, cdCallPC, postCallPC, resCallPC, preCallPC,
      initCallPC, finUnitPC, loadFinPC, cdUnitPC, loadCDPC, childHaltPC,
      postUnitPC, postCheckPC, resUnitPC, resEntryPC, preExitPC, preUnitPC,
      handleEntryPC, subBasePC, initUnitPC, entryPC, prolPC, hubTailLen]
    omega
  have hGeProl : 14 ≤ prolPC := Nat.le_add_right 14 hubTailLen
  have hGeEnt : 14 ≤ entryPC := le_trans hGeProl (Nat.le_add_right _ _)
  have hGeEnt3 : 14 ≤ entryPC + 3 := le_trans hGeEnt (Nat.le_add_right _ _)
  have hGeIU : 14 ≤ initUnitPC := le_trans hGeEnt3 (Nat.le_add_right _ _)
  have hGeSub : 14 ≤ subBasePC := le_trans hGeIU (Nat.le_add_right _ _)
  have hGeHE : 14 ≤ handleEntryPC := le_trans hGeSub (Nat.le_add_right _ _)
  have hGeHE3 : 14 ≤ handleEntryPC + 3 := le_trans hGeHE (Nat.le_add_right _ _)
  have hGePrU : 14 ≤ preUnitPC := le_trans hGeHE (Nat.le_add_right _ _)
  have hGePrE : 14 ≤ preExitPC := le_trans hGePrU (Nat.le_add_right _ _)
  have hGeRsE : 14 ≤ resEntryPC := le_trans hGePrE (Nat.le_add_right _ _)
  have hGeRsU : 14 ≤ resUnitPC := le_trans hGeRsE (Nat.le_add_right _ _)
  have hGePoC : 14 ≤ postCheckPC := le_trans hGeRsU (Nat.le_add_right _ _)
  have hGePoC2 : 14 ≤ postCheckPC + 2 := le_trans hGePoC (Nat.le_add_right _ _)
  have hGePoU : 14 ≤ postUnitPC := le_trans hGePoC (Nat.le_add_right _ _)
  have hGeCH : 14 ≤ childHaltPC := le_trans hGePoU (Nat.le_add_right _ _)
  have hGeCH5 : 14 ≤ childHaltPC + 5 := le_trans hGeCH (Nat.le_add_right _ _)
  have hGePoZ : 14 ≤ postZeroPC := le_trans hGeCH (Nat.le_add_right _ _)
  have hGePrZ : 14 ≤ preZeroPC := le_trans hGeCH (Nat.le_add_right _ _)
  have hGeLCD : 14 ≤ loadCDPC := le_trans hGeCH (Nat.le_add_right _ _)
  have hGeCDU : 14 ≤ cdUnitPC := le_trans hGeLCD (Nat.le_add_right _ _)
  have hGeLF : 14 ≤ loadFinPC := le_trans hGeCDU (Nat.le_add_right _ _)
  have hGeFU : 14 ≤ finUnitPC := le_trans hGeLF (Nat.le_add_right _ _)
  have hGeIC : 14 ≤ initCallPC := le_trans hGeFU (Nat.le_add_right _ _)
  have hGePrC : 14 ≤ preCallPC := le_trans hGeIC (Nat.le_add_right _ _)
  have hGeRsC : 14 ≤ resCallPC := le_trans hGePrC (Nat.le_add_right _ _)
  have hGePoK : 14 ≤ postCallPC := le_trans hGeRsC (Nat.le_add_right _ _)
  have hGeCDC : 14 ≤ cdCallPC := le_trans hGePoK (Nat.le_add_right _ _)
  have hGeFC : 14 ≤ finCallPC := le_trans hGeCDC (Nat.le_add_right _ _)
  have hGeHD : 14 ≤ topHDonePC := le_trans hGeFC (Nat.le_add_right _ _)
  have hGeHD5 : 14 ≤ topHDonePC + 5 := le_trans hGeHD (Nat.le_add_right _ _)
  have hGeAb : 14 ≤ abortPC := habortPC ▸ le_trans hGeHD (Nat.le_add_right _ _)
  have hGeSubEnt : 14 ≤ subBasePC + skel.entryOff := le_trans hGeSub (Nat.le_add_right _ _)
  have hGeSubQR : 14 ≤ subBasePC + skel.qRetOff := le_trans hGeSub (Nat.le_add_right _ _)
  have hGeMid : 14 ≤ CE.AE.PE.midPrimHubPC 14 := (CE.AE.PE.hMidHubOff 14).1
  have hGeRaw : 14 ≤ CE.rawPrimHubPC 14 := (CE.hRawHubOff 14).1
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w prolPC).length]
  have hTgtGe14 : ∀ t, 14 ≤ t → tgtOK t := fun t ht =>
    ⟨by clear * - ht; omega,
     fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; dsimp [queryDispatchLen]; clear * - ht hs; omega⟩
  have hTgt8 : tgtOK 8 :=
    ⟨by clear * -; omega, fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; clear * - hs; omega⟩
  have bDisp0 := relocCallDispPC_bounds (r_A := r_A) j hr₀ initUnitPC R.initP
  have bDisp1 := relocCallDispPC_bounds (r_A := r_A) j hr₀ preUnitPC R.handlePreP
  have bDisp2 := relocCallDispPC_bounds (r_A := r_A) j hr₀ resUnitPC R.resumeP
  have bDisp3 := relocCallDispPC_bounds (r_A := r_A) j hr₀ postUnitPC R.handlePostP
  have bDisp4 := relocCallDispPC_bounds (r_A := r_A) j hr₀ cdUnitPC R.chDoneP
  have bDisp5 := relocCallDispPC_bounds (r_A := r_A) j hr₀ finUnitPC R.finishP
  have hPreAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (bootPreBody w prolPC) := bootPreBody_progAllowed w prolPC hGeProl
  have hPostAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (postPrefix ++ abortHaltCode w slotWords) := by
    rw [hPostPrefix]
    have pF1 : isProtectedCapReg (sFuel1 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have pF2 : isProtectedCapReg (sFuel2 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have pMd : isProtectedCapReg (sMode (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have pBit : isProtectedCapReg (sBit (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have rBit : (!isProtectedCapReg (sBit (r_A := r_A) j)) = true := by rw [pBit]; rfl
    have a0 := primHubTailCode_progAllowed (r_A := r_A) hrChain (hubBuf1Addr w) (hubBuf2Addr w)
      8 14 retTargets abortPC hTgt8 (hTgtGe14 _ hGeAb) (fun t ht _ => hTgtGe14 t ht)
      (fun t ht => by
        rw [hretTargets] at ht
        rcases List.mem_append.1 ht with ht12 | ht3
        · rcases List.mem_append.1 ht12 with ht1 | ht2
          · exact hTgtGe14 t (le_trans hGeSub (skel.hRetBounds subBasePC t ht1).1)
          · exact hTgtGe14 t (le_trans hGeProl (prol.hRetBounds prolPC t ht2).1)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3
          rcases ht3 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hTgtGe14 _ (le_trans hGeIU bDisp0.1)
          · exact hTgtGe14 _ (le_trans hGePrU bDisp1.1)
          · exact hTgtGe14 _ (le_trans hGeRsU bDisp2.1)
          · exact hTgtGe14 _ (le_trans hGePoU bDisp3.1)
          · exact hTgtGe14 _ (le_trans hGeCDU bDisp4.1)
          · exact hTgtGe14 _ (le_trans hGeFU bDisp5.1))
    have a1 := prol.hProgAllowed prolPC entryPC 14 abortPC
      (hTgtGe14 _ hGeEnt) (fun _ _ => hTgtGe14 _ (Nat.le_add_right 14 _))
      (hTgtGe14 _ hGeAb) (fun t ht _ => hTgtGe14 t (le_trans hGeProl ht))
    have a2 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        ([ .const (sFuel1 j) qFuel₁, .const (sFuel2 j) qFuel₂, .const (sMode j) 0 ] ++
          stageInCode w slotWords j.val (stageBank w j) (entryPC + 3) inMode) :=
      progAllowed_append (by simp [ProgAllowed, InstrAllowed, pF1, pF2, pMd])
        (stageInCode_progAllowed w slotWords j.val (stageBank w j) (entryPC + 3) inMode
          (fun t ht _ => hTgtGe14 t (le_trans hGeEnt3 ht)))
    have a3 := relocCallUnit_progAllowed (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
      initUnitPC initCallPC (subBasePC + skel.entryOff) abortPC R.initP
      (hTgtGe14 _ hGeIC) (hTgtGe14 _ hGeSubEnt) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGeIU ht))
    have a4 := skel.hProgAllowed subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC
      (hTgtGe14 _ hGeHE) (hTgtGe14 _ hGeCH) (hTgtGe14 _ hGeMid) (hTgtGe14 _ hGeAb)
      (fun t ht => hTgtGe14 t (le_trans hGeSub ht)) (fun t ht => hTgtGe14 t (le_trans (by decide : 14 ≤ 21) ht))
    have a5 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        ([ .branch (.eq (sMode j) regOne) postCheckPC,
           .branch (.eq (sFuel1 j) regZero) preZeroPC,
           .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
          loadGQAtStageBankCode w j (handleEntryPC + 3)) :=
      progAllowed_append
        (by have t1 := hTgtGe14 postCheckPC hGePoC; have t2 := hTgtGe14 preZeroPC hGePrZ
            simp [ProgAllowed, InstrAllowed, pF1, t1, t2])
        (loadGQAtStageBankCode_progAllowed w j (handleEntryPC + 3)
          (fun t ht _ => hTgtGe14 t (le_trans hGeHE3 ht)))
    have a6 := relocCallUnit_progAllowed (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
      preUnitPC preCallPC preExitPC abortPC R.handlePreP
      (hTgtGe14 _ hGePrC) (hTgtGe14 _ hGePrE) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGePrU ht))
    have a7 := preExitCode_progAllowed (r_A := r_A) w slotWords j preExitPC
      (subBasePC + skel.qRetOff) resEntryPC (hTgtGe14 _ hGeSubQR) (hTgtGe14 _ hGeRsE)
      (fun t ht _ => hTgtGe14 t (le_trans hGePrE ht))
    have a8 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        ([ .const (sMode j) 1 ] ++ loadEmptyAtStageBankCode w j) :=
      progAllowed_append (by simp [ProgAllowed, InstrAllowed, pMd]) (loadEmptyAtStageBankCode_progAllowed w j)
    have a9 := relocCallUnit_progAllowed (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
      resUnitPC resCallPC (subBasePC + skel.qRetOff) abortPC R.resumeP
      (hTgtGe14 _ hGeRsC) (hTgtGe14 _ hGeSubQR) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGeRsU ht))
    have a10 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        ([ .branch (.eq (sFuel2 j) regZero) postZeroPC, .bin .sub (sFuel2 j) (sFuel2 j) regOne ] ++
          loadGQAtStageBankCode w j (postCheckPC + 2)) :=
      progAllowed_append
        (by have t1 := hTgtGe14 postZeroPC hGePoZ; simp [ProgAllowed, InstrAllowed, pF2, t1])
        (loadGQAtStageBankCode_progAllowed w j (postCheckPC + 2)
          (fun t ht _ => hTgtGe14 t (le_trans hGePoC2 ht)))
    have a11 := relocCallUnit_progAllowed (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
      postUnitPC postCallPC (subBasePC + skel.qRetOff) abortPC R.handlePostP
      (hTgtGe14 _ hGePoK) (hTgtGe14 _ hGeSubQR) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGePoU ht))
    have a12 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (extractBoolBitCode (sBit j) childHaltPC ++
          [ .branch (.eq (sMode j) regOne) loadFinPC, .jump loadCDPC,
            .const (sBit j) 0, .jump loadFinPC, .const (sBit j) 0 ]) :=
      progAllowed_append
        (extractBoolBitCode_progAllowed (sBit j) childHaltPC rBit (hTgtGe14 _ hGeCH5))
        (by have t1 := hTgtGe14 loadFinPC hGeLF; have t2 := hTgtGe14 loadCDPC hGeLCD
            simp [ProgAllowed, InstrAllowed, pBit, t1, t2])
    have a13 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (loadBoolForStageCode w j) := loadBoolForStageCode_progAllowed w j
    have a14 := relocCallUnit_progAllowed (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
      cdUnitPC cdCallPC loadFinPC abortPC R.chDoneP
      (hTgtGe14 _ hGeCDC) (hTgtGe14 _ hGeLF) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGeCDU ht))
    have a15 := relocCallUnit_progAllowed (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
      finUnitPC finCallPC topHDonePC abortPC R.finishP
      (hTgtGe14 _ hGeFC) (hTgtGe14 _ hGeHD) (hTgtGe14 _ hGeAb) (fun t ht => hTgtGe14 t (le_trans hGeFU ht))
    have a16 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14) ++
         coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++
         coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14) ++
         coinQCallCode (cBase + 3) (CE.rawPrimHubPC 14) ++
         coinQCallCode (cBase + 4) (CE.rawPrimHubPC 14) ++
         coinQCallCode (cBase + 5) (CE.rawPrimHubPC 14)) :=
      progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
        (progAllowed_append
          (coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw))
          (coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw)))
        (coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw)))
        (coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw)))
        (coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw)))
        (coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw))
    have a17 := canonBoolHaltCode_progAllowed (r_A := r_A) w slotWords topHDonePC (hTgtGe14 _ hGeHD5)
    have a18 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (abortHaltCode w slotWords) := abortHaltCode_progAllowed w slotWords
    have g04 := progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append a0 a1) a2) a3) a4
    have g59 := progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append g04 a5) a6) a7) a8) a9
    have g1014 := progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append g59 a10) a11) a12) a13) a14
    exact progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append g1014 a13) a15) a16) a17) a18
  have hAbSmall : abortPC + 555 < immCapC := by
    rw [← huInit, ← huPre, ← huRes, ← huPost, ← huCD, ← huFin] at hProgLenSmall
    rw [habortPC]
    exact hybCloseCoin2_abortPC_lt hProgLenSmall
  exact ⟨abortPC, postPrefix, hpEq, hAbortEq, hGeAb, hAbSmall, hPreAllow, hPostAllow⟩

/-- **Hybrid Guarded `closeCoin2` (`hybGuardCloseCoin2`):**
upgrades `BankedChainLinkers.closeCoin2_prog_at15` on `hybCoinTopEnv w ℓ Pt` directly to a
`TargetRAMWithin` program over `MPrimGA ℓ Pt` at `mprimAnsBudget ℓ`, preserving syntactic
`IsQueryBoundP` (`q_prim`) and exact `eqOnAnsAt` at `mprimAllCapBudget ℓ` against
`simulateQ (hybToMPrimCoin w ℓ Pt) (...)`. -/
theorem hybGuardCloseCoin2 {Pt : Type} [BitCodec Pt]
    {ιG ιT : Type} {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    (kind : GuardKind) {ℓ kPt qLenMax B₀ : ℕ}
    {isScanned : (MPrimGA ℓ Pt).Domain → Bool}
    (hSpec : GuardClass0Spec (MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) (mprimAnsBudget ℓ)
      kind ℓ Pt (clsPredOne 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hNE_cap₀ : ShortAnsNonemptyAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
    (hNE_head₁ : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
    (prol : TopPrologue (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) .one clsPredOne
      (BitVec 256 × BitVec 256) Ctx 512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (sub : (o : Ctx) →
      AdvSubWhere (G := G_in) (hybCoinTopEnv w ℓ Pt).AE ansG_in n_in qPredIn Unit r_A w slotWords
        (initP0 o) j.val)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o, (sub o).aInLen = 0)
    (hSubTime : ∀ o, (sub o).timeBudget ≤ prol.subTime o)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TwoStageWireSpec G_in (sessPrimSpec ℓ Pt) (sessPrimSpec ℓ Pt) T In Unit Unit Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel₁ qFuel₂ : ℕ) (Q_init Q_pre Q_res Q_post Q_cd Q_fin : CoinPhaseQSpec)
    {InvPre : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvPost : Ctx → ℕ → RAMSnapshot R.r → Prop}
    {InvFin : Ctx → RAMSnapshot R.r → Prop}
    (S : Coin2Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) (hybCoinTopEnv w ℓ Pt)
      ansG_in n_in nAns_in j G_geom R hr₀ ws toIn inMode qFuel₁ qFuel₂
      Q_init Q_pre Q_res Q_post Q_cd Q_fin InvPre InvPost InvFin)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 6 < 2 ^ 64)
    (hrA : r_A + 4096 < immCapC)
    (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hProgLenSmall : 1220 + 2 * (skel.numCallers + prol.numCallers + 6) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handlePreP +
      stageUnitLen r_A j hr₀ R.resumeP + stageUnitLen r_A j hr₀ R.handlePostP +
      stageUnitLen r_A j hr₀ R.chDoneP + stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    (hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o =>
            ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
              (toIn o rc) qFuel₁ qFuel₂))
        (fun q => liftPred (clsPredOne 0) q = true) q_prim)
    (hGuardB : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      HybCompGuardBudget (hybTargetMap_coin w ℓ G_geom.hw_lo) isScanned qLenMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
          (prol.comp rc >>= fun o =>
            ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
              (toIn o rc) qFuel₁ qFuel₂)) B₀) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 5) R.tInit Q_init
    let cPre := coinPhaseCost w (cBase + 5) R.tPre Q_pre
    let cRes := coinPhaseCost w (cBase + 5) R.tRes Q_res
    let cPost := coinPhaseCost w (cBase + 5) R.tPost Q_post
    let cCD := coinPhaseCost w (cBase + 5) R.tCD Q_cd
    let cFin := coinPhaseCost w (cBase + 5) R.tFin Q_fin
    let preStepBudget := 21 * n_in + cPre + 11 * nAns_in + 45
    let postStepBudget := 21 * n_in + cPost + 20
    let T_linked := 8 + prol.totalBudget +
      (3 + stageInStepBound w inMode + cInit +
        qFuel₁ * preStepBudget + (10 + cRes) + qFuel₂ * postStepBudget +
        25 + cCD + cFin + 20) + B₀ + abortOnceCost w ℓ qLenMax + 16
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
        ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handlePreP.length + R.resumeP.length +
        R.handlePostP.length + R.chDoneP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (615 + 2 * cBase) + 60000 + 1090000
    ∃ g' : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + MPrimGA ℓ Pt) Bool,
      (∀ rc, IsQueryBoundP (g' rc) (fun q => q.isRight = true) q_prim) ∧
      TargetRAMWithin (MPrimGA ℓ Pt) w sessionWireMin (mprimAnsBudget ℓ) T_linked q_prim D_linked g' ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        eqOnAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) (g' rc)
          (simulateQ (hybToMPrimCoin w ℓ Pt)
            (prol.comp rc >>= fun o =>
              ambCoinEval2 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp
                (toIn o rc) qFuel₁ qFuel₂)) := by
  intro cBase cInit cPre cRes cPost cCD cFin preStepBudget postStepBudget T_linked D_linked
  let CE := hybCoinTopEnv w ℓ Pt
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  obtain ⟨_, hBits₀, hMain₀⟩ :=
    closeCoin2_prog_at15 CE j G_geom hNE_cap₀ prol skel sub hProlCaller hSkelMatch hSubAIn0 hSubTime
      R hr₀ ws toIn inMode qFuel₁ qFuel₂ Q_init Q_pre Q_res Q_post Q_cd Q_fin S
      q_prim hFitQPrim hCallersFit (hybCloseCoin2_progLenSmall₀ hProgLenSmall) hQBPrim
  obtain ⟨abortPC, postPrefix, hpEq, hAbortEq, hGeAb, hAbSmall, hPreAllow, hPostAllow⟩ :=
    hybCloseCoin2Prog_structure (slotWords := slotWords) j prol skel R hr₀ inMode
      qFuel₁ qFuel₂ q_prim hProgLenSmall
  let prolPC := 14 + (448 + 2 * (cBase + 6))
  have hUpg := hybGuardProg_upgrade (HybS0 w ℓ Pt) (MPrimGA ℓ Pt)
    (In := BitVec 256 × BitVec 256) (n_in := sessionWireMin)
    (cap0 := q_prim) (cap1 := 0) (abortPC := abortPC)
    (T₀ := 8 + prol.totalBudget + (3 + stageInStepBound w inMode + cInit +
      qFuel₁ * preStepBudget + (10 + cRes) + qFuel₂ * postStepBudget + 25 + cCD + cFin + 20))
    (T' := T_linked) (Q₀ := q_prim)
    (D₀ := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      (ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
        ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP) +
      10000 * (R.initP.length + R.handlePreP.length + R.resumeP.length +
        R.handlePostP.length + R.chDoneP.length + R.finishP.length) +
      500 * stageInCodeLen w inMode + 500 * (615 + 2 * cBase) + 60000)
    (D' := D_linked) (B₀ := B₀) (preBody := bootPreBody w prolPC) (postPrefix := postPrefix)
    kind .one G_geom (hybTargetMap_coin w ℓ G_geom.hw_lo) (fun _ _ => rfl)
    hSpec hPtEq hkPt hNE_cap₀ hNE_head₁ (Or.inl rfl)
    (modeSpec_one (HybS0 w ℓ Pt) hw1) (bootPreBody_length w prolPC) hAbortEq hPreAllow hPostAllow
    hrA hEllFit hAbSmall hAbortFit
    (fun rc => prol.comp rc >>= fun o =>
      ambCoinEval2 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel₁ qFuel₂)
    (by rw [← hpEq]; exact hBits₀) le_rfl le_rfl
    (fun rc hrc => ⟨by rw [← hpEq]; exact (hMain₀ rc).1,
                    by rw [← hpEq]; exact (hMain₀ rc).2,
                    hGuardB rc hrc⟩)
  have hQBAll : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (evalOracleRAM (spec := MPrimGA ℓ Pt) w RAMMacros.none
          (hybGuardProg kind .one w ℓ kPt abortPC
            (constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
              queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
              (postPrefix ++ abortHaltCode w slotWords)))
          false T_linked rc)
        (fun q => q.isRight = true) q_prim := fun rc =>
    hybGuard_isQueryBoundP_one (MPrimGA ℓ Pt) (cap0 := q_prim) (abortPC := abortPC) (T := T_linked)
      (ℓ := ℓ) (kPt := kPt) (preBody := bootPreBody w prolPC)
      (postBody := postPrefix ++ abortHaltCode w slotWords)
      kind hw1 (bootPreBody_length w prolPC) hGeAb hPreAllow hPostAllow false rc
  exact ⟨_, hQBAll, hUpg.1, fun rc hrc =>
    (hUpg.2 rc hrc).trans (restrictImpl_hybToMPrimCoin w ℓ G_geom.hw_lo _).symm⟩

end HybCloserBridges

end Computational.Proofs.WordRAM.Session.PrefixChainEnvGuardShim
