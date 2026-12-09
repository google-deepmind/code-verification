/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import HybS0, hybS0CapBudget, hybImpl, hybCoinTopEnv, hybAmbEnv_adv
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import Coin1Spec, Coin2Spec, CoinPhaseQSpec, CoinTopEnv, TopPrologue, SubSkel, closeAdvSubProg
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import CapMode, clsPredOne, clsPredTwoSum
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
# Hybrid `HybS0 → MPrimGA` Unwrap/Guard Gadgets, Target Maps & Chain-Word Budgets (`HybGuardBase`)

**Not trusted.** Base layer of the post-link hybrid unwrap + target-guard shim (`hybGuardProg`,
`hybToMPrim{Coin,Adv}`, `HybTargetMap`, `HybCompGuardBudget`, and chain-only `AmbPrimWords`
propagation), unified across coin (`.one`) and adversary (`.twoSum`) modes.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle mprimAnsBudget
  simMPrimAdv simMPrimCoin)
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMCfg RAMInstr RAMMacros RAMProgram
  RAMSnapshot RAMStep ShortAnsAt TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec
  ansBudgetSum evalOracleRAM evalRAMPhase natFieldBits ramInstrBits ramInstrPreCost ramLoad
  ramProgramBits ramStep ramStepWithin restrictAnsAt specAnsAt stepFuel unpackWords wordsFor)
open _root_.SessionPrim (sessPrimSpec)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom immCapC rChain)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (Coin1Spec Coin2Spec CoinPhaseQSpec
  CoinQWithin ambCoinEval1 ambCoinEval2 ambCoinEval2Cont ambCoinHandleLoop ambCoinStage1Loop
  capInrChal isQueryBoundP_mono_pred)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere AllGameQueriesShortWhere
  PhaseQSpec SplitQWithin Step1Spec Step2Spec ambEval1 ambEval2Shared ambHandleLoop ambPostCont
  ambStage1LoopShared ambStage2Cont primCallWords shortAnsAt_of_pair_encode_append
  support_restrictAnsAt_evalRAMPhase_of_halts)
open Computational.Proofs.WordRAM.Link.BankedChainStep (AmbEnv PassAInMode StageInMode)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapCfgB CapCfgInv CapMode ConstBootInv
  DispatchTagInv ModeSpec ValidCapTarget WellFormedCapProg WellFormedDispatchProg bootPrefixOK_const
  capReg clsPredOne clsPredTwoSum constBootHeader constBootHeader_length findDBlock isPostDecOffset
  isProtectedCapReg linkRegs modeNumClasses modeSpec_one modeSpec_twoSum queryDispatchCode
  queryDispatchCode_length queryDispatchLen regALen regCur regOne regOutLen regTmp1 regTmp2 regZero
  sysReg unpackWords_getElem unpackWords_length wellFormedCapProg_cfgQueryBudget wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (CfgQueryBudget ProgAt
  isQueryBoundP_evalOracleRAM_of_cfgBudget liftPred)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv simPrimCoin
  wellFormedDispatchProg_singleHub)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed progAllowed_append)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (HybBase HybDom HybS0 hybAmbEnv_adv
  hybBaseBudget hybCoinTopEnv hybImpl hybS0CapBudget shortAnsAt_hybAdv_inl_inl_iff
  shortAnsAt_hybCoin_inl_iff)
open Computational.Proofs.WordRAM.Session.SessChainGuardBridge (AmbPrimWords ambPrimWords_bind_add
  ambPrimWords_mono)
open Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch (mprimAllCapBudget
  mprimAllCapBudget_le_mprimAnsBudget sessPrimAllCapBudget)
open Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard (GuardKind castReg16 class0JumpPC
  gReg guardStepCost guardTailCode guardTailCode_instrBits_le guardTailCode_progAllowed
  isProtectedCapReg_gReg mapInstr modeAfterDPC progAllowed_map_castReg16 rGW rGWord
  ramInstrBits_mapInstr_castReg16)

/-! ## §1. Hybrid Unwrap + Guard Gadgets, `ramProgramBits`, & Syntactic `CfgQueryBudget` -/

section HybGuardGadgets

@[expose] def rHybFlag {r_A : ℕ} : Fin (linkRegs rChain (r_A + 16)) := gReg 0 (by decide)
@[expose] def rHybSavePtr {r_A : ℕ} : Fin (linkRegs rChain (r_A + 16)) := gReg 1 (by decide)
@[expose] def rHybSaveLen {r_A : ℕ} : Fin (linkRegs rChain (r_A + 16)) := gReg 2 (by decide)
@[expose] def rHybSaveOut {r_A : ℕ} : Fin (linkRegs rChain (r_A + 16)) := gReg 3 (by decide)

/-- `14`-instruction pre-dispatch check placed at `L := p₀.length` (`pc = 9` jumps here). -/
@[expose] def hybPreCheckCode {r_A : ℕ} (w basePC abortPC : ℕ) :
    RAMProgram (linkRegs rChain (r_A + 16)) :=
  [ .load rGWord regTmp1, .branch (.lt regZero rGWord) (basePC + 12),
    .branch (.eq (capReg 0) regZero) abortPC, .const rHybFlag 1,
    .copy rHybSavePtr regTmp1, .copy rHybSaveLen regALen, .copy rHybSaveOut regTmp2,
    .const rGW w, .bin .add regTmp1 regTmp1 regOne, .bin .sub regALen regALen rGW,
    .bin .add regTmp2 regTmp2 regOne, .jump 10, .const rHybFlag 0, .jump 10 ]

@[simp] theorem hybPreCheckCode_length {r_A : ℕ} (w basePC abortPC : ℕ) :
    (hybPreCheckCode (r_A := r_A) w basePC abortPC).length = 14 := rfl

/-- Post-query branch (`7` instrs for `.one`, `8` instrs for `.twoSum`) placed at `L + 14`. -/
@[expose] def hybPostCheckCode {r_A : ℕ} (mode : CapMode) (guardPC : ℕ) :
    RAMProgram (linkRegs rChain (r_A + 16)) :=
  match mode with
  | .twoSum =>
      [ .branch (.eq rHybFlag regZero) guardPC, .copy regTmp1 rHybSavePtr,
        .copy regALen rHybSaveLen, .copy regTmp2 rHybSaveOut, .copy regCur regZero,
        .store regTmp2 regZero, .bin .add regOutLen regOutLen rGW, .jump (modeAfterDPC .twoSum) ]
  | _ =>
      [ .branch (.eq rHybFlag regZero) guardPC, .copy regTmp1 rHybSavePtr,
        .copy regALen rHybSaveLen, .copy regTmp2 rHybSaveOut, .store regTmp2 regZero,
        .bin .add regOutLen regOutLen rGW, .jump (modeAfterDPC mode) ]

@[expose] def hybPostCheckLen (mode : CapMode) : ℕ :=
  match mode with | .twoSum => 8 | _ => 7

@[simp] theorem hybPostCheckCode_length {r_A : ℕ} (mode : CapMode) (guardPC : ℕ) :
    (hybPostCheckCode (r_A := r_A) mode guardPC).length = hybPostCheckLen mode := by
  cases mode <;> rfl

/-- Full appended tail at `L := p₀.length`: `hybPreCheckCode ++ hybPostCheckCode ++ guardTailCode`. -/
@[expose] def hybGuardTailCode {r_A : ℕ} (kind : GuardKind) (mode : CapMode)
    (w ℓ kPt basePC abortPC : ℕ) : RAMProgram (linkRegs rChain (r_A + 16)) :=
  let guardPC := basePC + 14 + hybPostCheckLen mode
  hybPreCheckCode w basePC abortPC ++ hybPostCheckCode mode guardPC ++
    guardTailCode kind w ℓ kPt guardPC (modeAfterDPC mode) abortPC

/-- Patched hybrid-to-target program (`pc = 9 → .jump L`, `pc = class0JumpPC mode → .jump (L + 14)`). -/
@[expose] def hybGuardProg {r_A : ℕ} (kind : GuardKind) (mode : CapMode)
    (w ℓ kPt abortPC : ℕ) (p₀ : RAMProgram (linkRegs rChain r_A)) :
    RAMProgram (linkRegs rChain (r_A + 16)) :=
  let L := p₀.length
  (((p₀.map (mapInstr castReg16)).set 9 (.jump L)).set (class0JumpPC mode) (.jump (L + 14))) ++
    hybGuardTailCode kind mode w ℓ kPt L abortPC

private theorem natFieldBits_lt_immCapC {n : ℕ} (h : n < immCapC) : natFieldBits n < 395 := by
  unfold natFieldBits
  have hLen : ∀ k m : ℕ, m < 2 ^ k → (MainSecurity.natToBits m).length ≤ k := by
    intro k; induction k with
    | zero => intro m hm; rw [show m = 0 by omega]; simp [MainSecurity.natToBits]
    | succ k ih =>
        intro m hm; cases m with
        | zero => simp [MainSecurity.natToBits]
        | succ m' =>
            simp only [MainSecurity.natToBits, List.length_cons]
            exact Nat.add_le_add_right
              (ih _ (by rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2), ← pow_succ]; exact hm)) 1
  have := hLen 195 n (by unfold immCapC at h; exact h); omega

private theorem ramInstrBits_le_of_ltC {r : ℕ} (instr : RAMInstr r)
    (hReg : ∀ rg : Fin r, rg.val < immCapC)
    (hImm : match instr with
      | .const _ v | .jump v | .branch _ v | .macro v _ _ _ _ => v < immCapC
      | _ => True) :
    ramInstrBits instr ≤ 2000 := by
  have hb : ∀ rg : Fin r, natFieldBits rg.val < 395 := fun rg => natFieldBits_lt_immCapC (hReg rg)
  cases instr with
  | const d _ => dsimp [ramInstrBits]; have := hb d; have := natFieldBits_lt_immCapC hImm; omega
  | copy d s | rand d s | halt d s | load d s | store d s =>
      dsimp [ramInstrBits]; have := hb d; have := hb s; omega
  | bin _ d i j => dsimp [ramInstrBits]; have := hb d; have := hb i; have := hb j; omega
  | jump _ => dsimp [ramInstrBits]; have := natFieldBits_lt_immCapC hImm; omega
  | branch c _ =>
      cases c with
      | eq i j | lt i j =>
          dsimp [ramInstrBits]; have := hb i; have := hb j; have := natFieldBits_lt_immCapC hImm; omega
  | query p l o n => dsimp [ramInstrBits]; have := hb p; have := hb l; have := hb o; have := hb n; omega
  | «macro» _ p l o n =>
      dsimp [ramInstrBits]; have := natFieldBits_lt_immCapC hImm
      have := hb p; have := hb l; have := hb o; have := hb n; omega

private theorem list_sum_map_le {α : Type} (f : α → ℕ) (B : ℕ) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ B) → (xs.map f).sum ≤ xs.length * B
  | [], _ => by simp
  | x :: xs, h => by
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hx := h x (List.mem_cons_self ..)
      have hxs := list_sum_map_le f B xs (fun y hy => h y (List.mem_cons_of_mem x hy))
      rw [Nat.add_mul, Nat.one_mul]; omega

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
  have hAfterLt : modeAfterDPC mode < immCapC :=
    lt_of_le_of_lt (by unfold modeAfterDPC; cases mode <;> (dsimp [queryDispatchLen]; omega)) hImmBig
  have hGpcLt : p₀.length + 14 + hybPostCheckLen mode < immCapC := lt_of_le_of_lt (by omega) hPLen
  have hPreBits : ((hybPreCheckCode (r_A := r_A) w p₀.length abortPC).map ramInstrBits).sum ≤ 14 * 2000 :=
    list_sum_map_le ramInstrBits 2000 _ (by
      have hP12 : p₀.length + 12 < immCapC := lt_of_le_of_lt (by omega) hPLen
      have hWlt : w < immCapC := lt_of_le_of_lt (by omega) hImmBig
      simp only [hybPreCheckCode, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        exact ramInstrBits_le_of_ltC _ hRegAll (by first | exact True.intro | omega))
  have hPostBits : ((hybPostCheckCode (r_A := r_A) mode
      (p₀.length + 14 + hybPostCheckLen mode)).map ramInstrBits).sum ≤ 8 * 2000 := by
    refine le_trans (list_sum_map_le ramInstrBits 2000 _ ?_) (by simp; omega)
    cases mode <;> (
      simp only [hybPostCheckCode, List.mem_cons, List.not_mem_nil, or_false]
      try rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      try rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals exact ramInstrBits_le_of_ltC _ hRegAll (by first | exact True.intro | exact hGpcLt | exact hAfterLt))
  have hSetLe : ∀ (xs : List (RAMInstr (linkRegs rChain (r_A + 16)))) (idx : ℕ) v,
      ((xs.set idx v).map ramInstrBits).sum ≤ (xs.map ramInstrBits).sum + ramInstrBits v := by
    intro xs idx v; induction xs generalizing idx with
    | nil => simp
    | cons _ _ ih => cases idx with
      | zero => simp; omega
      | succ k => simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; have := ih k; omega
  have hMapEq : ((p₀.map (mapInstr castReg16)).map ramInstrBits).sum = (p₀.map ramInstrBits).sum := by
    simp [List.map_map, Function.comp_def, ramInstrBits_mapInstr_castReg16]
  have hSetSum :
      ((((p₀.map (mapInstr castReg16)).set 9 (.jump p₀.length)).set (class0JumpPC mode)
        (.jump (p₀.length + 14))).map ramInstrBits).sum ≤ (p₀.map ramInstrBits).sum + 800 := by
    have s1 := hSetLe ((p₀.map (mapInstr castReg16)).set 9 (.jump p₀.length))
      (class0JumpPC mode) (.jump (p₀.length + 14))
    have s2 := hSetLe (p₀.map (mapInstr castReg16)) 9 (.jump p₀.length)
    have hJ0 := natFieldBits_lt_immCapC (lt_of_le_of_lt (by omega) hPLen : p₀.length < immCapC)
    have hJ1 := natFieldBits_lt_immCapC (lt_of_le_of_lt (by omega) hPLen : p₀.length + 14 < immCapC)
    dsimp [ramInstrBits] at s1 s2; omega
  have hRegBits : natFieldBits (linkRegs rChain (r_A + 16)) ≤ natFieldBits (linkRegs rChain r_A) + 400 := by
    have := natFieldBits_lt_immCapC
      (lt_of_le_of_lt (show linkRegs rChain (r_A + 16) ≤ r_A + 4096 by unfold linkRegs rChain; omega) hrA)
    omega
  have hProgLen : (hybGuardProg kind mode w ℓ kPt abortPC p₀).length =
      p₀.length + (14 + hybPostCheckLen mode + 520) := by
    simp [hybGuardProg, hybGuardTailCode, List.length_append, Nat.add_assoc]
  have hLenBits : natFieldBits (hybGuardProg kind mode w ℓ kPt abortPC p₀).length ≤ 400 := by
    rw [hProgLen]
    exact Nat.le_of_lt (lt_trans (natFieldBits_lt_immCapC (lt_of_le_of_lt (by omega) hPLen)) (by decide))
  have hGuardBits := guardTailCode_instrBits_le (r_A := r_A) kind hw hwHi hrA hEll hkPt
    (guardPC := p₀.length + 14 + hybPostCheckLen mode) (lt_of_le_of_lt (by omega) hPLen) hAfterLt hAbort
  have hBitsEq : ramProgramBits (hybGuardProg kind mode w ℓ kPt abortPC p₀) =
      natFieldBits (linkRegs rChain (r_A + 16)) +
      natFieldBits (hybGuardProg kind mode w ℓ kPt abortPC p₀).length +
      ((((p₀.map (mapInstr castReg16)).set 9 (.jump p₀.length)).set (class0JumpPC mode)
        (.jump (p₀.length + 14))).map ramInstrBits).sum +
      ((hybPreCheckCode (r_A := r_A) w p₀.length abortPC).map ramInstrBits).sum +
      ((hybPostCheckCode (r_A := r_A) mode (p₀.length + 14 + hybPostCheckLen mode)).map ramInstrBits).sum +
      ((guardTailCode (r_A := r_A) kind w ℓ kPt (p₀.length + 14 + hybPostCheckLen mode)
        (modeAfterDPC mode) abortPC).map ramInstrBits).sum := by
    conv_lhs => unfold ramProgramBits
    conv_lhs => arg 2; unfold hybGuardProg hybGuardTailCode
    simp only [List.map_append, List.sum_append]; omega
  rw [hBitsEq]; unfold ramProgramBits
  clear * - hRegBits hLenBits hSetSum hPreBits hPostBits hGuardBits; omega

private theorem next_of_jump_step {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime tgt : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hp : p[c.pc]? = some (.jump tgt))
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    c'.pc = tgt ∧ c'.data = c.data := by
  unfold ramStepWithin ramStep at hst; simp only [hp, ramInstrPreCost] at hst
  split_ifs at hst with h1
  · simp only [pure_bind, h1, ↓reduceIte, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hst
    subst hst; exact ⟨rfl, rfl⟩
  · simp at hst

/-- Syntactic `CfgQueryBudget` on `hybGuardProg` (for any target spec `spec` with `ModeSpec`). -/
private theorem hybGuard_cfgQueryBudget {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w cap0 cap1 abortPC T ℓ kPt : ℕ}
    {preBody postBody : RAMProgram (linkRegs rChain r_A)}
    (kind : GuardKind) (mode : CapMode) {clsPred : Fin 4 → spec.Domain → Bool} (cls : Fin 4)
    (hMode : mode = .one ∨ mode = .twoSum) (hModeSpec : ModeSpec mode spec w clsPred)
    (hClsLt : cls.val < modeNumClasses mode) (hPreLen : preBody.length = 2)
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
  let tgtOK := ValidCapTarget 6 (queryDispatchLen mode) [6 + (preBody.map (mapInstr castReg16)).length]
  have hTgtGe : ∀ t, 8 + queryDispatchLen mode ≤ t → tgtOK t := fun t ht =>
    ⟨by omega, fun s hs => by simp only [List.mem_singleton, h6Pre] at hs; omega⟩
  have hAfterOK : tgtOK (modeAfterDPC mode) := hTgtGe _ (by unfold modeAfterDPC; omega)
  let gPC := p₀.length + 14 + hybPostCheckLen mode
  let preCheckUn : RAMProgram (linkRegs rChain (r_A + 16)) :=
    [ .load rGWord regTmp1, .branch (.lt regZero rGWord) (p₀.length + 12),
      .branch (.eq (capReg 0) regZero) abortPC, .const rHybFlag 1,
      .copy rHybSavePtr regTmp1, .copy rHybSaveLen regALen, .copy rHybSaveOut regTmp2,
      .const rGW w, .bin .add regTmp1 regTmp1 regOne, .bin .sub regALen regALen rGW,
      .bin .add regTmp2 regTmp2 regOne, .jump (modeAfterDPC mode),
      .const rHybFlag 0, .jump (modeAfterDPC mode) ]
  have hNotProt : ∀ (k : ℕ) (hk : k < 22), k ∈ ([10, 11, 13, 15, 16, 17, 18, 19] : List ℕ) →
      (!isProtectedCapReg (sysReg (r_R := rChain) (r_A := r_A + 16) k hk)) = true := by
    intro k hk hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [isProtectedCapReg, sysReg, regZero, regOne]
  have hPreCheckAllow : ProgAllowed (fun rg : Fin (linkRegs rChain (r_A + 16)) => !isProtectedCapReg rg)
      tgtOK preCheckUn := by
    have hT12 := hTgtGe (p₀.length + 12) (by omega); have hTAb := hTgtGe abortPC hAbortGe
    simp only [preCheckUn, ProgAllowed, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [InstrAllowed, rGWord, rHybFlag, rHybSavePtr, rHybSaveLen, rHybSaveOut, rGW,
        isProtectedCapReg_gReg, hT12, hTAb, hAfterOK, regTmp1, regALen, regTmp2, hNotProt]
  have hPostCheckAllow : ProgAllowed (fun rg : Fin (linkRegs rChain (r_A + 16)) => !isProtectedCapReg rg)
      tgtOK (hybPostCheckCode mode gPC) := by
    have hTG := hTgtGe gPC (by omega)
    rcases hMode with rfl | rfl <;> (
      simp only [hybPostCheckCode, ProgAllowed, List.mem_cons, List.not_mem_nil, or_false]
      try rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      try rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals simp [InstrAllowed, hTG, hAfterOK, regTmp1, regALen, regTmp2, regCur, regOutLen, hNotProt])
  have hGuardAllow := guardTailCode_progAllowed (r_A := r_A) kind w ℓ kPt gPC
    (modeAfterDPC mode) abortPC hAfterOK (hTgtGe _ hAbortGe) (fun t h1 _ => hTgtGe t (by omega))
  let tailUn := preCheckUn ++ hybPostCheckCode mode gPC ++
    guardTailCode kind w ℓ kPt gPC (modeAfterDPC mode) abortPC
  let postUn := postBody.map (mapInstr castReg16) ++ tailUn
  let p_un : RAMProgram (linkRegs rChain (r_A + 16)) :=
    constBootHeader w cap0 cap1 0 0 ++ preBody.map (mapInstr castReg16) ++
      queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 ++ postUn
  have hpUnEq : p₀.map (mapInstr castReg16) ++ tailUn = p_un := by
    have hDispMap : (queryDispatchCode (r_R := rChain) (r_A := r_A) w (2 ^ w - 1) mode
        regALen regOutLen abortPC 8).map (mapInstr castReg16) =
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 := by
      rcases hMode with rfl | rfl <;> rfl
    dsimp only [p₀, p_un, postUn, tailUn]; simp only [List.map_append, hDispMap, List.append_assoc]; rfl
  have hBootUn : ProgAt p_un 0 (constBootHeader w (caps 0) (caps 1) (caps 2) (caps 3)) := by
    have hAll : ProgAt p_un 0 p_un := fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi]
    simpa [caps] using (ProgAt.split_append (ProgAt.split_append (ProgAt.split_append hAll).1).1).1
  have hWFUn : WellFormedDispatchProg w (2 ^ w - 1) mode p_un 6 dBlocks := by
    simpa [p_un, dBlocks, h6Pre, h6Pre0] using wellFormedDispatchProg_singleHub (r_R := rChain)
      (r_A := r_A + 16) w cap0 cap1 abortPC mode (preBody.map (mapInstr castReg16)) postUn
      (by rw [h6Pre]; exact hAbortGe)
      (by simpa [h6Pre, h6Pre0] using progAllowed_map_castReg16 hPreAllow)
      (progAllowed_append (by simpa [h6Pre, h6Pre0] using progAllowed_map_castReg16 hPostAllow)
        (progAllowed_append (progAllowed_append hPreCheckAllow hPostCheckAllow) hGuardAllow))
  obtain ⟨hBUn, hInitUn⟩ := wellFormedCapProg_cfgQueryBudget
    ({ wf_dispatch := hWFUn, boot_ok := bootPrefixOK_const spec w T p_un caps cls hBootUn,
       mode_ok := hModeSpec, cls_lt := hClsLt } :
      WellFormedCapProg spec w (2 ^ w - 1) T mode p_un 6 dBlocks clsPred cls (caps cls)
        (ConstBootInv cls (caps cls)))
  have hP9 : p'[9]? = some (.jump p₀.length) := by
    dsimp only [p', hybGuardProg]
    rw [List.getElem?_append_left (by simp [h9Lt]), List.getElem?_set_ne hClsJumpNe9, List.getElem?_set_self (by simp [h9Lt])]
  have hPCls : p'[class0JumpPC mode]? = some (.jump (p₀.length + 14)) := by
    dsimp only [p', hybGuardProg]
    rw [List.getElem?_append_left (by simp [hClsJumpLt]), List.getElem?_set_self (by simp [hClsJumpLt])]
  have hPTail : ∀ k (hk : k < 14), p'[p₀.length + k]? = (hybPreCheckCode w p₀.length abortPC)[k]? := by
    intro k hk; dsimp only [p', hybGuardProg, hybGuardTailCode]
    rw [List.getElem?_append_right (by simp),
      show p₀.length + k - (((p₀.map (mapInstr castReg16)).set 9 (.jump p₀.length)).set
        (class0JumpPC mode) (.jump (p₀.length + 14))).length = k by simp,
      List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp [hk])]
  have hPL11 : p'[p₀.length + 11]? = some (.jump 10) := hPTail 11 (by decide)
  have hPL13 : p'[p₀.length + 13]? = some (.jump 10) := hPTail 13 (by decide)
  have hPOther : ∀ pc, pc ≠ 9 → pc ≠ class0JumpPC mode → pc ≠ p₀.length + 11 →
      pc ≠ p₀.length + 13 → p'[pc]? = p_un[pc]? := by
    intro pc h9 hCls h11 h13; rw [← hpUnEq]; dsimp only [p', hybGuardProg, hybGuardTailCode, tailUn]
    by_cases hlt : pc < p₀.length
    · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_append_left (by simp [hlt]),
        List.getElem?_set_ne (Ne.symm hCls), List.getElem?_set_ne (Ne.symm h9)]
    · rw [List.getElem?_append_right (by simp; omega)]
      conv_rhs => rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_set, List.length_map]; rw [List.append_assoc, List.append_assoc]
      have hPreUnLen : preCheckUn.length = 14 := rfl
      by_cases h14 : pc - p₀.length < 14
      · rw [List.getElem?_append_left (by simp [h14])]
        conv_rhs => rw [List.getElem?_append_left (by rw [hPreUnLen]; exact h14)]
        have hSubNe11 : pc - p₀.length ≠ 11 := by omega
        have hSubNe13 : pc - p₀.length ≠ 13 := by omega
        generalize pc - p₀.length = k at h14 hSubNe11 hSubNe13
        rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | rfl
      · rw [List.getElem?_append_right (by simp; omega)]
        conv_rhs => rw [List.getElem?_append_right (by rw [hPreUnLen]; omega)]
        rw [hybPreCheckCode_length, hPreUnLen]
  have hStepEq : ∀ (c : RAMCfg (linkRegs rChain (r_A + 16))),
      c.pc ≠ 9 → c.pc ≠ class0JumpPC mode → c.pc ≠ p₀.length + 11 → c.pc ≠ p₀.length + 13 →
      ramStepWithin (spec := spec) w RAMMacros.none T p' c =
        ramStepWithin (spec := spec) w RAMMacros.none T p_un c := fun c h9 hCls h11 h13 => by
    unfold ramStepWithin ramStep; rw [hPOther c.pc h9 hCls h11 h13]
  have hJumpPres : ∀ {c c' : RAMCfg (linkRegs rChain (r_A + 16))},
      6 ≤ c.pc → (8 + queryDispatchLen mode ≤ c'.pc ∨ (8 + queryDispatchLen mode ≤ c.pc ∧ c'.pc = 10)) →
      CapCfgInv mode 6 dBlocks (ConstBootInv cls (caps cls)) c → c'.data = c.data →
      CapCfgInv mode 6 dBlocks (ConstBootInv cls (caps cls)) c' ∧
      CapCfgB mode 6 dBlocks cls (caps cls) c' ≤ CapCfgB mode 6 dBlocks cls (caps cls) c := by
    intro c c' h6 hCase hInv hd'
    have hnb0 : ¬ (c.pc < 6) := by omega
    have hPost : c.data.regs regZero = 0 ∧ c.data.regs regOne = 1 := by
      have h := hInv; simp only [CapCfgInv, hnb0, ↓reduceIte] at h; exact ⟨h.1, h.2.1⟩
    rcases hCase with hOut | ⟨hInGe, h10⟩
    · have hnb' : ¬ (c'.pc < 6) := by omega
      have hf' : findDBlock (queryDispatchLen mode) c'.pc dBlocks = none := by simp [findDBlock, dBlocks]; omega
      refine ⟨by simp [CapCfgInv, hnb', hd', hPost.1, hPost.2, hf'], ?_⟩
      simp only [CapCfgB, hnb0, hnb', ↓reduceIte, hd', hf']
      cases findDBlock (queryDispatchLen mode) c.pc dBlocks <;> simp
    · have hnb' : ¬ (c'.pc < 6) := by omega
      have hf0 : findDBlock (queryDispatchLen mode) c.pc dBlocks = none := by simp [findDBlock, dBlocks]; omega
      have h10Lt : 10 < 8 + queryDispatchLen mode := by rcases hMode with rfl | rfl <;> decide
      have hf' : findDBlock (queryDispatchLen mode) c'.pc dBlocks =
          some (8, regALen, regOutLen, abortPC) := by simp [findDBlock, dBlocks, h10, h10Lt]
      have hSub2 : c'.pc - 8 = 2 := by omega
      have hTag2 : DispatchTagInv mode (c'.pc - 8) c' := by rw [hSub2]; cases mode <;> simp [DispatchTagInv]
      have hPD2 : isPostDecOffset mode cls (c'.pc - 8) = false := by
        rw [hSub2]; rcases hMode with rfl | rfl <;> (fin_cases cls <;> rfl)
      exact ⟨by simp [CapCfgInv, hnb', hd', hPost.1, hPost.2, hf', hTag2],
        by simp [CapCfgB, hnb0, hnb', hf0, hf', hd', hPD2]⟩
  have hStepBoth : ∀ {c c' : RAMCfg (linkRegs rChain (r_A + 16))},
      CapCfgInv mode 6 dBlocks (ConstBootInv cls (caps cls)) c →
      RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none T p' c) →
      CapCfgInv mode 6 dBlocks (ConstBootInv cls (caps cls)) c' ∧
      CapCfgB mode 6 dBlocks cls (caps cls) c' ≤ CapCfgB mode 6 dBlocks cls (caps cls) c := by
    intro c c' hInv hst
    by_cases h9 : c.pc = 9
    · obtain ⟨_, hd'⟩ := next_of_jump_step (h9 ▸ hP9) hst
      exact hJumpPres (by omega) (Or.inl (by omega)) hInv hd'
    · by_cases hCls : c.pc = class0JumpPC mode
      · obtain ⟨_, hd'⟩ := next_of_jump_step (hCls ▸ hPCls) hst
        have h6 : 6 ≤ c.pc := by rcases hMode with rfl | rfl <;> (dsimp [class0JumpPC] at hCls; omega)
        exact hJumpPres h6 (Or.inl (by omega)) hInv hd'
      · by_cases h11 : c.pc = p₀.length + 11
        · obtain ⟨hpc', hd'⟩ := next_of_jump_step (h11 ▸ hPL11) hst
          exact hJumpPres (by omega) (Or.inr ⟨by omega, hpc'⟩) hInv hd'
        · by_cases h13 : c.pc = p₀.length + 13
          · obtain ⟨hpc', hd'⟩ := next_of_jump_step (h13 ▸ hPL13) hst
            exact hJumpPres (by omega) (Or.inr ⟨by omega, hpc'⟩) hInv hd'
          · rw [hStepEq c h9 hCls h11 h13] at hst; exact ⟨hBUn.inv_next hInv hst, hBUn.budget_mono hInv hst⟩
  refine ⟨{
    inv_next := fun hInv hst => (hStepBoth hInv hst).1
    budget_mono := fun hInv hst => (hStepBoth hInv hst).2
    query_dec := fun {c ptr len outR outLen q rem} hInv hp ht hf hdec hP => by
      have h9 : c.pc ≠ 9 := by intro h; rw [h, hP9] at hp; cases hp
      have hCls : c.pc ≠ class0JumpPC mode := by intro h; rw [h, hPCls] at hp; cases hp
      have h11 : c.pc ≠ p₀.length + 11 := by intro h; rw [h, hPL11] at hp; cases hp
      have h13 : c.pc ≠ p₀.length + 13 := by intro h; rw [h, hPL13] at hp; cases hp
      have hpUn : p_un[c.pc]? = some (.query ptr len outR outLen) := by rwa [← hPOther c.pc h9 hCls h11 h13]
      obtain ⟨h1, h2⟩ := hBUn.query_dec hInv hpUn ht hf hdec hP
      exact ⟨h1, fun {c'} hst => by rw [hStepEq c h9 hCls h11 h13] at hst; exact h2 hst⟩
  }, hInitUn⟩

section QueryBounds
variable {In Out : Type} [BitCodec In] [BitCodec Out]
  {r_A w cap0 cap1 abortPC T ℓ kPt : ℕ}
  {preBody postBody : RAMProgram (linkRegs rChain r_A)}

private theorem hybGuard_isQueryBoundP_gen {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (kind : GuardKind) (mode : CapMode) {clsPred : Fin 4 → spec.Domain → Bool} (cls : Fin 4)
    (hMode : mode = .one ∨ mode = .twoSum) (hModeSpec : ModeSpec mode spec w clsPred)
    (hClsLt : cls.val < modeNumClasses mode) (hPreLen : preBody.length = 2)
    (hAbortGe : 8 + queryDispatchLen mode ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length]) postBody)
    (P : (unifSpec + spec).Domain → Prop) [DecidablePred P]
    (hMono : ∀ q, P q → liftPred (clsPred cls) q = true) (dOut : Out) (x : In) :
    let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8 ++ postBody
    IsQueryBoundP
      (evalOracleRAM (spec := spec) w RAMMacros.none (hybGuardProg kind mode w ℓ kPt abortPC p₀) dOut T x)
      P ((![cap0, cap1, 0, 0] : Fin 4 → ℕ) cls) := by
  obtain ⟨hB, hInit⟩ := hybGuard_cfgQueryBudget spec (cap0 := cap0) (cap1 := cap1)
    (abortPC := abortPC) (T := T) (ℓ := ℓ) (kPt := kPt) kind mode cls hMode hModeSpec hClsLt
    hPreLen hAbortGe hPreAllow hPostAllow
  exact isQueryBoundP_mono_pred
    (isQueryBoundP_evalOracleRAM_of_cfgBudget (dOut := dOut) (x := x) hB fun c₀ hL =>
      hInit c₀ (by unfold ramLoad at hL; dsimp only at hL; split_ifs at hL; cases hL; rfl))
    hMono le_rfl

theorem hybGuard_isQueryBoundP_one {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (kind : GuardKind) (hw : 1 ≤ w) (hPreLen : preBody.length = 2)
    (hAbortGe : 8 + queryDispatchLen .one ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .one) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .one) [6 + preBody.length]) postBody)
    (dOut : Out) (x : In) :
    let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 0 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++ postBody
    IsQueryBoundP (evalOracleRAM (spec := spec) w RAMMacros.none (hybGuardProg kind .one w ℓ kPt abortPC p₀) dOut T x)
      (fun q => q.isRight = true) cap0 :=
  hybGuard_isQueryBoundP_gen spec (cap1 := 0) kind .one 0 (Or.inl rfl) (modeSpec_one spec hw)
    (by decide) hPreLen hAbortGe hPreAllow hPostAllow _
    (by rintro (_ | _) h <;> simp [liftPred, clsPredOne] at h ⊢) dOut x

theorem hybGuard_isQueryBoundP_twoSum_inl {ι₀ ι₁ : Type} (S₀ : OracleSpec ι₀) (S₁ : OracleSpec ι₁)
    [BitCodec S₀.Domain] [BitCodec S₁.Domain]
    [BitCodec (Σ q : S₀.Domain, S₀.Range q)] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    (kind : GuardKind) (hw : 1 ≤ w) (hPreLen : preBody.length = 2)
    (hAbortGe : 8 + queryDispatchLen .twoSum ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + preBody.length]) postBody)
    (dOut : Out) (x : In) :
    let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC 8 ++ postBody
    IsQueryBoundP (evalOracleRAM (spec := S₀ + S₁) w RAMMacros.none (hybGuardProg kind .twoSum w ℓ kPt abortPC p₀) dOut T x)
      (fun q => q matches .inr (.inl _)) cap0 :=
  hybGuard_isQueryBoundP_gen (S₀ + S₁) kind .twoSum 0 (Or.inr rfl) (modeSpec_twoSum S₀ S₁ hw)
    (by decide) hPreLen hAbortGe hPreAllow hPostAllow _
    (by rintro (_ | (_ | _)) h <;> first | rfl | cases h) dOut x

theorem hybGuard_isQueryBoundP_twoSum_inr {ι₀ ι₁ : Type} (S₀ : OracleSpec ι₀) (S₁ : OracleSpec ι₁)
    [BitCodec S₀.Domain] [BitCodec S₁.Domain]
    [BitCodec (Σ q : S₀.Domain, S₀.Range q)] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    (kind : GuardKind) (hw : 1 ≤ w) (hPreLen : preBody.length = 2)
    (hAbortGe : 8 + queryDispatchLen .twoSum ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + preBody.length]) postBody)
    (dOut : Out) (x : In) :
    let p₀ := constBootHeader (r_R := rChain) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC 8 ++ postBody
    IsQueryBoundP (evalOracleRAM (spec := S₀ + S₁) w RAMMacros.none (hybGuardProg kind .twoSum w ℓ kPt abortPC p₀) dOut T x)
      (fun q => q matches .inr (.inr _)) cap1 :=
  hybGuard_isQueryBoundP_gen (S₀ + S₁) kind .twoSum 1 (Or.inr rfl) (modeSpec_twoSum S₀ S₁ hw)
    (by decide) hPreLen hAbortGe hPreAllow hPostAllow _
    (by rintro (_ | (_ | _)) h <;> first | rfl | cases h) dOut x

end QueryBounds
end HybGuardGadgets

/-! ## §2. `HybS0 → MPrimGA` Query Translation, Real-Oracle Commutation, & `HybTargetMap` -/

section HybToMPrim

@[expose] def hybToMPrimCoin (w ℓ : ℕ) (Pt : Type) :
    QueryImpl (unifSpec + HybS0 w ℓ Pt) (OracleComp (unifSpec + MPrimGA ℓ Pt))
  | .inl u => (query (spec := unifSpec + MPrimGA ℓ Pt) (.inl u) : OracleComp _ _)
  | .inr (.inl ⟨mpq⟩) => (query (spec := unifSpec + MPrimGA ℓ Pt) (.inr mpq) : OracleComp _ _)
  | .inr (.inr spq) => (query (spec := unifSpec + MPrimGA ℓ Pt) (.inr (.inr spq)) : OracleComp _ _)

@[expose] def hybToMPrimAdv (w ℓ : ℕ) (Pt : Type) {ιW : Type} (W_leaf : OracleSpec ιW) :
    QueryImpl (unifSpec + (HybS0 w ℓ Pt + W_leaf)) (OracleComp (unifSpec + (MPrimGA ℓ Pt + W_leaf)))
  | .inl u => (query (spec := unifSpec + (MPrimGA ℓ Pt + W_leaf)) (.inl u) : OracleComp _ _)
  | .inr (.inl (.inl ⟨mpq⟩)) => (query (spec := unifSpec + (MPrimGA ℓ Pt + W_leaf)) (.inr (.inl mpq)) : OracleComp _ _)
  | .inr (.inl (.inr spq)) => (query (spec := unifSpec + (MPrimGA ℓ Pt + W_leaf)) (.inr (.inl (.inr spq))) : OracleComp _ _)
  | .inr (.inr wq) => (query (spec := unifSpec + (MPrimGA ℓ Pt + W_leaf)) (.inr (.inr wq)) : OracleComp _ _)

private theorem simQ_comp_eq {ι₁ ι₂ ι₃ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    {S₃ : OracleSpec ι₃} (g : QueryImpl S₂ (OracleComp S₃)) (f : QueryImpl S₁ (OracleComp S₂))
    (h : QueryImpl S₁ (OracleComp S₃)) (hPt : ∀ q, simulateQ g (f q) = h q)
    {α : Type} (X : OracleComp S₁ α) :
    simulateQ g (simulateQ f X) = simulateQ h X := by
  induction X using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q _ ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      exact (congrArg (· >>= _) (hPt q)).trans (bind_congr ih)

theorem simMPrimCoin_hybToMPrimCoin {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (w ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) {α : Type}
    (X : OracleComp (unifSpec + HybS0 w ℓ Pt) α) :
    simulateQ (simMPrimCoin ℓ Pt MP) (simulateQ (hybToMPrimCoin w ℓ Pt) X) =
      simulateQ (simPrimCoin (hybImpl (w := w) MP)) X :=
  simQ_comp_eq _ _ _ (fun q => by
    rcases q with u | (⟨pq₀ | spq⟩ | spq) <;> exact simulateQ_spec_query (simMPrimCoin ℓ Pt MP) _) X

theorem simMPrimAdv_hybToMPrimAdv {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (w ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    {ιW : Type} (W_leaf : OracleSpec ιW) {α : Type}
    (X : OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) α) :
    simulateQ (simMPrimAdv ℓ Pt MP W_leaf) (simulateQ (hybToMPrimAdv w ℓ Pt W_leaf) X) =
      simulateQ (simPrimAdv (hybImpl (w := w) MP) W_leaf) X :=
  simQ_comp_eq _ _ _ (fun q => by
    rcases q with u | ((⟨pq₀ | spq⟩ | spq) | wq) <;>
      exact simulateQ_spec_query (simMPrimAdv ℓ Pt MP W_leaf) _) X

/-- Specification of how a hybrid oracle `spec₀` maps onto its target oracle `spec₁`. -/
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
    isPref q = true → ShortAnsAt spec₁ bHead₁ (mapQ q) ans →
    ShortAnsAt spec₀ bCap₀ q (rEq q ▸ ans)
  budget_cap : ∀ (q : spec₀.Domain) (ans : spec₁.Range (mapQ q)),
    ShortAnsAt spec₁ bCap₁ (mapQ q) ans → ShortAnsAt spec₀ bCap₀ q (rEq q ▸ ans)
  budget_nonpref_iff : ∀ (q : spec₀.Domain) (ans : spec₁.Range (mapQ q)),
    isPref q = false →
    (ShortAnsAt spec₁ bCap₁ (mapQ q) ans ↔ ShortAnsAt spec₀ bCap₀ q (rEq q ▸ ans))
  nonpref_cls0_even : ∀ (q : spec₀.Domain) (mem : ℕ → ℕ) (a n : ℕ) (rem : List Bool),
    mode = .twoSum → isPref q = false → (∀ x, mem x < 2 ^ w) →
    BitCodec.decode (α := spec₀.Domain) (unpackWords w mem a n) = some (q, rem) →
    (mem a % 2 = 0 ↔ clsPred₁ 0 (mapQ q) = true)

@[expose] def HybTargetMap.restrictImpl {ι₀ ι₁ : Type}
    {spec₀ : OracleSpec.{0, 0} ι₀} {spec₁ : OracleSpec.{0, 0} ι₁}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {bCap₁ bHead₁ : spec₁.Domain → ℕ}
    {w : ℕ} {mode : CapMode} {clsPred₁ : Fin 4 → spec₁.Domain → Bool}
    (M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w mode clsPred₁) :
    QueryImpl (unifSpec + specAnsAt spec₀ bCap₀) (OracleComp (unifSpec + specAnsAt spec₁ bCap₁))
  | .inl u => (query (spec := unifSpec + specAnsAt spec₁ bCap₁) (.inl u) : OracleComp _ _)
  | .inr q =>
      (fun a : { a : spec₁.Range (M.mapQ q) // ShortAnsAt spec₁ bCap₁ (M.mapQ q) a } =>
        (⟨M.rEq q ▸ a.1, M.budget_cap q a.1 a.2⟩ :
          { a : spec₀.Range q // ShortAnsAt spec₀ bCap₀ q a })) <$>
      (query (spec := unifSpec + specAnsAt spec₁ bCap₁) (.inr (M.mapQ q)) : OracleComp _ _)

private theorem decode_sum_eq_inl {α β : Type} [BitCodec α] [BitCodec β]
    {bs : List Bool} {a : α} {rem : List Bool}
    (h : BitCodec.decode (α := α ⊕ β) bs = some (.inl a, rem)) :
    ∃ tl, bs = false :: tl ∧ BitCodec.decode (α := α) tl = some (a, rem) := by
  rcases bs with _ | ⟨_ | _, tl⟩
  · cases h
  · change Option.map (fun p : α × List Bool => (Sum.inl p.1, p.2)) (BitCodec.decode tl) = _ at h
    rcases hD : BitCodec.decode (α := α) tl with _ | ⟨x, r⟩ <;> simp [hD] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨tl, rfl, hD⟩
  · change Option.map (fun p : β × List Bool => (Sum.inr p.1, p.2)) (BitCodec.decode tl) = _ at h
    rcases BitCodec.decode (α := β) tl with _ | ⟨_, _⟩ <;> simp at h

private theorem decode_sum_eq_inr {α β : Type} [BitCodec α] [BitCodec β]
    {bs : List Bool} {b : β} {rem : List Bool}
    (h : BitCodec.decode (α := α ⊕ β) bs = some (.inr b, rem)) :
    ∃ tl, bs = true :: tl ∧ BitCodec.decode (α := β) tl = some (b, rem) := by
  rcases bs with _ | ⟨_ | _, tl⟩
  · cases h
  · change Option.map (fun p : α × List Bool => (Sum.inl p.1, p.2)) (BitCodec.decode tl) = _ at h
    rcases BitCodec.decode (α := α) tl with _ | ⟨_, _⟩ <;> simp at h
  · change Option.map (fun p : β × List Bool => (Sum.inr p.1, p.2)) (BitCodec.decode tl) = _ at h
    rcases hD : BitCodec.decode (α := β) tl with _ | ⟨y, r⟩ <;> simp [hD] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨tl, rfl, hD⟩

private theorem decode_sum_of_false {α β : Type} [BitCodec α] [BitCodec β]
    {tl : List Bool} {a : α} {rem : List Bool} (h : BitCodec.decode (α := α) tl = some (a, rem)) :
    BitCodec.decode (α := α ⊕ β) (false :: tl) = some (.inl a, rem) := by
  change Option.map (fun p : α × List Bool => (Sum.inl p.1, p.2)) (BitCodec.decode tl) = _; simp [h]

private theorem decode_sum_of_true {α β : Type} [BitCodec α] [BitCodec β]
    {tl : List Bool} {b : β} {rem : List Bool} (h : BitCodec.decode (α := β) tl = some (b, rem)) :
    BitCodec.decode (α := α ⊕ β) (true :: tl) = some (.inr b, rem) := by
  change Option.map (fun p : β × List Bool => (Sum.inr p.1, p.2)) (BitCodec.decode tl) = _; simp [h]

private theorem mem_word_zero_of_all_false {w : ℕ} (hw0 : 0 < w) {mem : ℕ → ℕ} {a n : ℕ}
    (hLt : mem a < 2 ^ w) (hwn : w ≤ n)
    (hB : ∀ i (hi : i < w), (unpackWords w mem a n)[i]'(by rw [unpackWords_length hw0]; omega) = false) :
    mem a = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < w
  · have hgi := unpackWords_getElem hw0 mem a n i (by omega)
    rw [Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mod_eq_of_lt hi] at hgi
    rw [← hgi, hB i hi]; simp [Nat.zero_testBit]
  · have hDiv0 : mem a / 2 ^ i = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le hLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hDiv0]

private theorem unpackWords_drop_w {w : ℕ} (hw0 : 0 < w) (mem : ℕ → ℕ) (a n : ℕ) (hwn : w ≤ n) :
    (unpackWords w mem a n).drop w = unpackWords w mem (a + 1) (n - w) := by
  apply List.ext_getElem
  · rw [List.length_drop, unpackWords_length hw0, unpackWords_length hw0]
  · intro i _ hi2
    have hi : i < n - w := by rw [unpackWords_length hw0] at hi2; exact hi2
    rw [List.getElem_drop, unpackWords_getElem hw0 mem a n (w + i) (by omega),
      unpackWords_getElem hw0 mem (a + 1) (n - w) i hi,
      Nat.add_div_left i hw0, Nat.add_comm (i / w) 1, Nat.add_mod_left, Nat.add_assoc]

private theorem testBit0_of_unpack_cons {w : ℕ} (hw0 : 0 < w) {mem : ℕ → ℕ} {a n : ℕ}
    {b : Bool} {tl : List Bool} (hU : unpackWords w mem a n = b :: tl) :
    (mem a % 2 = 1) ↔ b = true := by
  have hn : 0 < n := by have := unpackWords_length hw0 mem a n; rw [hU] at this; simp at this; omega
  have h := unpackWords_getElem hw0 mem a n 0 hn
  rw [Nat.zero_div, Nat.add_zero, Nat.zero_mod, Nat.testBit_zero] at h
  simp only [hU, List.getElem_cons_zero] at h
  rw [h]; exact decide_eq_true_iff.symm

private theorem pos_of_unpack_bit_true {w : ℕ} (hw0 : 0 < w) {mem : ℕ → ℕ} {a n i : ℕ}
    (hiw : i < w) (hin : i < n)
    (hT : (unpackWords w mem a n)[i]'(by rw [unpackWords_length hw0]; exact hin) = true) :
    0 < mem a := by
  have h := unpackWords_getElem hw0 mem a n i hin
  rw [Nat.div_eq_of_lt hiw, Nat.add_zero, Nat.mod_eq_of_lt hiw] at h
  by_contra h0; rw [show mem a = 0 by omega, Nat.zero_testBit] at h; simp [hT] at h

private theorem decode_hybDom_elim {k : ℕ} {α : Type} [BitCodec α] {bs : List Bool}
    {x : HybDom k α} {rem : List Bool} (h : BitCodec.decode bs = some (x, rem)) :
    ∃ hLen : k ≤ bs.length, (∀ i (hi : i < k), bs[i]'(lt_of_lt_of_le hi hLen) = false) ∧
      BitCodec.decode (α := α) (bs.drop k) = some (x.val, rem) := by
  unfold BitCodec.decode at h; dsimp only [LegacyCompat.instBitCodecHybDom] at h
  split_ifs at h with hC
  cases hD : BitCodec.decode (α := α) (bs.drop k) with
  | none => simp [hD] at h
  | some vr =>
      simp only [hD, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hx, rfl⟩ := h
      refine ⟨hC.1, fun i hi => ?_, by rw [← hx]⟩
      have hT : (bs.take k)[i]'(by rw [List.length_take, Nat.min_eq_left hC.1]; exact hi) = false := by simp [hC.2]
      simpa [List.getElem_take] using hT

private theorem pref_word0_hyb {Pt : Type} [BitCodec Pt] {w ℓ : ℕ} (hw : 64 ≤ w)
    {mem : ℕ → ℕ} {a n : ℕ} {mpq : (MPrimGA ℓ Pt).Domain} {rem tl : List Bool}
    (hMem : mem a < 2 ^ w)
    (hDT : BitCodec.decode (α := (HybBase (w - 1) ℓ Pt).Domain) tl = some (⟨mpq⟩, rem))
    (k : ℕ) (hk : k = 1 ∨ k = 2)
    (hU : unpackWords w mem a n = List.replicate k false ++ tl) :
    mem a = 0 ∧ w < n ∧
      (unpackWords w mem (a + 1) (n - w) =
        if k = 1 then tl.drop (w - 1) else false :: tl.drop (w - 1)) ∧
      BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (tl.drop (w - 1)) = some (mpq, rem) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hLen, hAllF, hDrop⟩ := decode_hybDom_elim hDT
  have hDropPos : 0 < (tl.drop (w - 1)).length := by
    cases h : tl.drop (w - 1) with | nil => rw [h] at hDrop; cases hDrop | cons _ _ => simp
  have hULen : n = k + tl.length := by
    have := unpackWords_length hw0 mem a n; rw [hU] at this; simp at this; omega
  have hwn : w < n := by rw [List.length_drop] at hDropPos; omega
  have hM0 : mem a = 0 := mem_word_zero_of_all_false (n := n) hw0 hMem (by omega) fun i hi => by
    rcases hk with rfl | rfl
    · cases i with | zero => simp [hU] | succ i' => simpa [hU] using hAllF i' (by omega)
    · rcases i with _ | _ | i'
      · simp [hU]
      · simp [hU]
      · simpa [hU] using hAllF i' (by omega)
  refine ⟨hM0, hwn, ?_, hDrop⟩
  rw [← unpackWords_drop_w hw0 mem a n (by omega), hU]
  rcases hk with rfl | rfl
  · simp only [↓reduceIte, List.replicate_one, List.singleton_append]
    cases w with | zero => omega | succ _ => simp [List.drop_succ_cons]
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte, List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
    have hDrop1 : (false :: false :: tl).drop w = tl.drop (w - 2) := by
      rcases w with _ | _ | _ <;> first | omega | simp [List.drop_succ_cons]
    rw [hDrop1, ← show (tl[w - 2]'(by omega)) :: tl.drop (w - 1) = tl.drop (w - 2) by
      simpa [show w - 2 + 1 = w - 1 by omega] using
        (List.cons_getElem_drop_succ (l := tl) (n := w - 2) (h := by omega)),
      hAllF (w - 2) (by omega)]

/-- `HybTargetMap` for PRG coin mode (`.one`): `HybS0 w ℓ Pt → MPrimGA ℓ Pt`. -/
def hybTargetMap_coin {Pt : Type} [BitCodec Pt] (w ℓ : ℕ) (hw : 64 ≤ w) :
    HybTargetMap (HybS0 w ℓ Pt) (MPrimGA ℓ Pt) (hybS0CapBudget w ℓ)
      (mprimAllCapBudget ℓ) (mprimAnsBudget ℓ) w .one clsPredOne where
  mapQ | .inl ⟨mpq⟩ => mpq | .inr spq => .inr spq
  isPref | .inl _ => true | .inr _ => false
  rEq | .inl _ => rfl | .inr _ => rfl
  pref_word0_zero q mem a n rem hPref hMem hDec := by
    rcases q with ⟨mpq⟩ | _
    · obtain ⟨tl, hU, hDT⟩ := decode_sum_eq_inl hDec
      obtain ⟨hM0, hwn, hUnp, hDrop⟩ := pref_word0_hyb hw (hMem a) hDT 1 (Or.inl rfl) hU
      simp only [↓reduceIte] at hUnp; exact ⟨hM0, hwn, by rw [hUnp]; exact hDrop, fun h => by cases h⟩
    · simp at hPref
  nonpref_word0_pos q mem a n rem hPref _ hDec := by
    have hw0 : 0 < w := by omega
    rcases q with _ | spq
    · simp at hPref
    · obtain ⟨tl, hU, hDT⟩ := decode_sum_eq_inr hDec
      have hn : 0 < n := by have := unpackWords_length hw0 mem a n; rw [hU] at this; simp at this; omega
      exact ⟨pos_of_unpack_bit_true hw0 hw0 hn (by simp [hU]), by rw [hU]; exact decode_sum_of_true hDT⟩
  encode_ans_pref q ans hPref := by
    cases q with
    | inl x => cases x with | ofVal mpq =>
        change false :: (List.replicate (w - 1) false ++ _) = _
        rw [← List.cons_append, ← List.replicate_succ, Nat.sub_add_cancel (by omega)]
    | inr _ => simp at hPref
  encode_ans_nonpref q ans hPref := by rcases q with _ | _; simp at hPref; rfl
  budget_pref q ans hPref hHead := by
    cases q with
    | inl x => cases x with | ofVal mpq => exact (shortAnsAt_hybCoin_inl_iff mpq ans).2 hHead
    | inr _ => simp at hPref
  budget_cap q ans hCap := by
    cases q with
    | inl x => cases x with | ofVal mpq =>
        dsimp only at hCap ⊢; refine (shortAnsAt_hybCoin_inl_iff mpq ans).2 ?_
        unfold ShortAnsAt at hCap ⊢; have := mprimAllCapBudget_le_mprimAnsBudget ℓ mpq; omega
    | inr spq =>
        exact (shortAnsAt_sum_inr_iff _ _ _ _ spq ans).2 ((shortAnsAt_sum_inr_iff _ _ _ _ spq ans).1 hCap)
  budget_nonpref_iff q ans hPref := by
    rcases q with _ | spq; simp at hPref
    exact (shortAnsAt_sum_inr_iff _ _ _ _ spq ans).trans (shortAnsAt_sum_inr_iff _ _ _ _ spq ans).symm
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
  mapQ | .inl (.inl ⟨mpq⟩) => .inl mpq | .inl (.inr spq) => .inl (.inr spq) | .inr wq => .inr wq
  isPref | .inl (.inl _) => true | _ => false
  rEq | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl
  pref_word0_zero q mem a n rem hPref hMem hDec := by
    have hw0 : 0 < w := by omega
    rcases q with (⟨mpq⟩ | _) | _
    · obtain ⟨tl0, hU0, hD0⟩ := decode_sum_eq_inl hDec
      obtain ⟨tl1, hU1, hDT⟩ := decode_sum_eq_inl hD0
      obtain ⟨hM0, hwn, hUnp, hDrop⟩ := pref_word0_hyb hw (hMem a) hDT 2 (Or.inr rfl) (hU0.trans (congrArg _ hU1))
      simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hUnp
      refine ⟨hM0, hwn, by rw [hUnp]; exact decode_sum_of_false hDrop, fun _ => ?_⟩
      have hNe1 : mem (a + 1) % 2 ≠ 1 := fun h => absurd ((testBit0_of_unpack_cons hw0 hUnp).1 h) (by decide)
      have := Nat.mod_lt (mem (a + 1)) (by decide : 0 < 2); omega
    · simp at hPref
    · simp at hPref
  nonpref_word0_pos q mem a n rem hPref _ hDec := by
    have hw0 : 0 < w := by omega
    rcases q with (_ | spq) | wq
    · simp at hPref
    · obtain ⟨tl0, hU0, hD0⟩ := decode_sum_eq_inl hDec
      obtain ⟨tl1, hU1, hDT⟩ := decode_sum_eq_inr hD0
      have hU : unpackWords w mem a n = false :: true :: tl1 := hU0.trans (congrArg _ hU1)
      have hn : 1 < n := by have := unpackWords_length hw0 mem a n; rw [hU] at this; simp at this; omega
      exact ⟨pos_of_unpack_bit_true hw0 (by omega) hn (by simp [hU]),
        by rw [hU]; exact decode_sum_of_false (decode_sum_of_true hDT)⟩
    · obtain ⟨tl0, hU0, hDT⟩ := decode_sum_eq_inr hDec
      have hn : 0 < n := by have := unpackWords_length hw0 mem a n; rw [hU0] at this; simp at this; omega
      exact ⟨pos_of_unpack_bit_true hw0 hw0 hn (by simp [hU0]), by rw [hU0]; exact decode_sum_of_true hDT⟩
  encode_ans_pref q ans hPref := by
    cases q with
    | inl q0 => cases q0 with
      | inl x => cases x with | ofVal mpq =>
          change false :: (false :: (List.replicate (w - 1) false ++ _)) = List.replicate w false ++ (false :: _)
          rw [← List.cons_append, ← List.replicate_succ, Nat.sub_add_cancel (by omega),
            ← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc, List.singleton_append]
      | inr _ => simp at hPref
    | inr _ => simp at hPref
  encode_ans_nonpref q ans hPref := by rcases q with (_ | _) | _; simp at hPref; rfl; rfl
  budget_pref q ans hPref hHead := by
    cases q with
    | inl q0 => cases q0 with
      | inl x => cases x with | ofVal mpq =>
          exact (shortAnsAt_hybAdv_inl_inl_iff mpq ans).2
            ((shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W_leaf (mprimAnsBudget ℓ) bChal mpq ans).1 hHead)
      | inr _ => simp at hPref
    | inr _ => simp at hPref
  budget_cap q ans hCap := by
    cases q with
    | inl q0 => cases q0 with
      | inl x => cases x with | ofVal mpq =>
          have h1 := (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W_leaf (mprimAllCapBudget ℓ) bChal mpq ans).1 hCap
          refine (shortAnsAt_hybAdv_inl_inl_iff mpq ans).2 ?_
          unfold ShortAnsAt at h1 ⊢; have := mprimAllCapBudget_le_mprimAnsBudget ℓ mpq; omega
      | inr spq =>
          have h1 := (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W_leaf (mprimAllCapBudget ℓ) bChal (.inr spq) ans).1 hCap
          exact (shortAnsAt_sum_inl_iff (HybS0 w ℓ Pt) W_leaf (hybS0CapBudget w ℓ) bChal (.inr spq) ans).2
            ((shortAnsAt_sum_inr_iff _ _ _ _ spq ans).2 ((shortAnsAt_sum_inr_iff _ _ _ _ spq ans).1 h1))
    | inr wq =>
        exact (shortAnsAt_sum_inr_iff (HybS0 w ℓ Pt) W_leaf (hybS0CapBudget w ℓ) bChal wq ans).2
          ((shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) W_leaf (mprimAllCapBudget ℓ) bChal wq ans).1 hCap)
  budget_nonpref_iff q ans hPref := by
    rcases q with (_ | spq) | wq
    · simp at hPref
    · exact ((shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W_leaf (mprimAllCapBudget ℓ) bChal (.inr spq) ans).trans
        (shortAnsAt_sum_inr_iff _ _ _ _ spq ans)).trans
        ((shortAnsAt_sum_inl_iff (HybS0 w ℓ Pt) W_leaf (hybS0CapBudget w ℓ) bChal (.inr spq) ans).trans
          (shortAnsAt_sum_inr_iff _ _ _ _ spq ans)).symm
    · exact (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) W_leaf (mprimAllCapBudget ℓ) bChal wq ans).trans
        (shortAnsAt_sum_inr_iff (HybS0 w ℓ Pt) W_leaf (hybS0CapBudget w ℓ) bChal wq ans).symm
  nonpref_cls0_even q mem a n rem _ hPref _ hDec := by
    have hw0 : 0 < w := by omega
    rcases q with (_ | spq) | wq
    · simp at hPref
    · obtain ⟨_, hU0, _⟩ := decode_sum_eq_inl hDec
      have hNe1 : mem a % 2 ≠ 1 := fun h => absurd ((testBit0_of_unpack_cons hw0 hU0).1 h) (by decide)
      have := Nat.mod_lt (mem a) (by decide : 0 < 2)
      have hC0 : clsPredTwoSum 0 (Sum.inl (Sum.inr spq) : (MPrimGA ℓ Pt + W_leaf).Domain) = true := rfl
      simpa only [hC0] using iff_true_intro (by omega : mem a % 2 = 0)
    · obtain ⟨_, hU0, _⟩ := decode_sum_eq_inr hDec
      have hB := (testBit0_of_unpack_cons hw0 hU0).2 rfl
      have hC0 : clsPredTwoSum 0 (Sum.inr wq : (MPrimGA ℓ Pt + W_leaf).Domain) = false := rfl
      simp only [hC0, Bool.false_eq_true, iff_false]; omega

private theorem restrictImpl_comm_gen {ι₀ ι₁ : Type}
    {spec₀ : OracleSpec.{0, 0} ι₀} {spec₁ : OracleSpec.{0, 0} ι₁}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
    {bCap₀ : spec₀.Domain → ℕ} {bCap₁ bHead₁ : spec₁.Domain → ℕ}
    {w : ℕ} {mode : CapMode} {clsPred₁ : Fin 4 → spec₁.Domain → Bool}
    (M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w mode clsPred₁)
    (f : QueryImpl (unifSpec + spec₀) (OracleComp (unifSpec + spec₁)))
    (hInl : ∀ u, f (.inl u) = query (spec := unifSpec + spec₁) (.inl u))
    (hInr : ∀ q,
      simulateQ (restrictAnsAt (spec := spec₁) bCap₁) (f (.inr q)) = Subtype.val <$> M.restrictImpl (.inr q))
    {α : Type} (X : OracleComp (unifSpec + spec₀) α) :
    simulateQ (restrictAnsAt (spec := spec₁) bCap₁) (simulateQ f X) =
      simulateQ M.restrictImpl (simulateQ (restrictAnsAt (spec := spec₀) bCap₀) X) := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q _ ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      rcases q with u | q₀
      · rw [hInl u]
        exact (congrArg (· >>= _) ((simulateQ_spec_query (restrictAnsAt (spec := spec₁) bCap₁) (.inl u)).trans
          (simulateQ_spec_query M.restrictImpl (.inl u)).symm)).trans (bind_congr ih)
      · have hR := congrArg (Subtype.val <$> ·) (simulateQ_spec_query M.restrictImpl (.inr q₀))
        have hMap := simulateQ_map M.restrictImpl (query (spec := unifSpec + specAnsAt spec₀ bCap₀) (.inr q₀)) Subtype.val
        exact (congrArg (· >>= _) ((hInr q₀).trans (hR.symm.trans hMap.symm))).trans (bind_congr ih)

theorem restrictImpl_hybToMPrimCoin {Pt : Type} [BitCodec Pt] (w ℓ : ℕ) (hw : 64 ≤ w) {α : Type}
    (X : OracleComp (unifSpec + HybS0 w ℓ Pt) α) :
    simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ))
        (simulateQ (hybToMPrimCoin w ℓ Pt) X) =
      simulateQ (hybTargetMap_coin (Pt := Pt) w ℓ hw).restrictImpl
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) X) :=
  restrictImpl_comm_gen (hybTargetMap_coin w ℓ hw) (hybToMPrimCoin w ℓ Pt) (fun _ => rfl)
    (fun q => by cases q with
      | inl x => cases x; exact (simulateQ_spec_query (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ)) _).trans (Functor.map_map _ _ _).symm
      | inr _ => exact (simulateQ_spec_query (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ)) _).trans (Functor.map_map _ _ _).symm) X

theorem restrictImpl_hybToMPrimAdv {Pt : Type} [BitCodec Pt] {ιW : Type}
    (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (w ℓ : ℕ) (hw : 64 ≤ w) {α : Type}
    (X : OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) α) :
    simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + W_leaf) (ansBudgetSum (mprimAllCapBudget ℓ) bChal))
        (simulateQ (hybToMPrimAdv w ℓ Pt W_leaf) X) =
      simulateQ (hybTargetMap_adv (Pt := Pt) W_leaf bChal w ℓ hw).restrictImpl
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) X) :=
  restrictImpl_comm_gen (hybTargetMap_adv W_leaf bChal w ℓ hw) (hybToMPrimAdv w ℓ Pt W_leaf)
    (fun _ => rfl) (fun q => by
      let rA := restrictAnsAt (spec := MPrimGA ℓ Pt + W_leaf) (ansBudgetSum (mprimAllCapBudget ℓ) bChal)
      cases q with
      | inl q0 => cases q0 with
        | inl x => cases x; exact (simulateQ_spec_query rA _).trans (Functor.map_map _ _ _).symm
        | inr _ => exact (simulateQ_spec_query rA _).trans (Functor.map_map _ _ _).symm
      | inr _ => exact (simulateQ_spec_query rA _).trans (Functor.map_map _ _ _).symm) X

end HybToMPrim

/-! ## §3. `HybCompGuardBudget` & Chain-Only `AmbPrimWords` Propagation -/

section HybGuardBudgetAndWords

section GuardBudgetOps
variable {ι₀ ι₁ : Type} {spec₀ : OracleSpec.{0, 0} ι₀} {spec₁ : OracleSpec.{0, 0} ι₁}
  [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
  [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)]
  {bCap₀ : spec₀.Domain → ℕ} {bCap₁ bHead₁ : spec₁.Domain → ℕ}
  {w : ℕ} {mode : CapMode} {clsPred₁ : Fin 4 → spec₁.Domain → Bool}

/-- Hybrid guard step-overhead budget on `t : OracleComp (unifSpec + specAnsAt spec₀ bCap₀) α`. -/
@[expose] def HybCompGuardBudget
    (M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w mode clsPred₁)
    (isScanned : spec₁.Domain → Bool) (qLenMax : ℕ) {α : Type}
    (t : OracleComp (unifSpec + specAnsAt spec₀ bCap₀) α) : ℕ → Prop :=
  OracleComp.construct (C := fun _ => ℕ → Prop) (fun _ _ => True)
    (fun q _ r B =>
      match q with
      | .inl _ => ∀ u, r u B
      | .inr q₀ =>
          if M.isPref q₀ = true then 18 ≤ B ∧ ∀ a, r a (B - 18)
          else if clsPred₁ 0 (M.mapQ q₀) = true then
            (BitCodec.encode (M.mapQ q₀)).length ≤ qLenMax ∧
            5 + guardStepCost isScanned w (M.mapQ q₀) ≤ B ∧
            ∀ a, r a (B - (5 + guardStepCost isScanned w (M.mapQ q₀)))
          else 4 ≤ B ∧ ∀ a, r a (B - 4)) t

theorem hybCompGuardBudget_mono {M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w mode clsPred₁}
    {isScanned : spec₁.Domain → Bool} {qLenMax B₁ B₂ : ℕ} {α : Type}
    {t : OracleComp (unifSpec + specAnsAt spec₀ bCap₀) α}
    (hB : B₁ ≤ B₂) (h : HybCompGuardBudget M isScanned qLenMax t B₁) :
    HybCompGuardBudget M isScanned qLenMax t B₂ := by
  induction t using OracleComp.inductionOn generalizing B₁ B₂ with
  | pure _ => trivial
  | query_bind q _ ih =>
      simp only [HybCompGuardBudget, OracleComp.construct_query_bind] at h ⊢
      rcases q with _ | _
      · exact fun v => ih v hB (h v)
      · dsimp only at h ⊢; split_ifs at h ⊢
        · exact ⟨by omega, fun a => ih a (by omega) (h.2 a)⟩
        · exact ⟨h.1, by omega, fun a => ih a (by omega) (h.2.2 a)⟩
        · exact ⟨by omega, fun a => ih a (by omega) (h.2 a)⟩

theorem hybCompGuardBudget_map_iff (M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w mode clsPred₁)
    (isScanned : spec₁.Domain → Bool) (qLenMax : ℕ) {α β : Type} (f : α → β)
    (t : OracleComp (unifSpec + specAnsAt spec₀ bCap₀) α) (B : ℕ) :
    HybCompGuardBudget M isScanned qLenMax (f <$> t) B ↔
      HybCompGuardBudget M isScanned qLenMax t B := by
  induction t using OracleComp.inductionOn generalizing B with
  | pure _ => simp [HybCompGuardBudget]
  | query_bind q _ ih =>
      rw [map_bind]; simp only [HybCompGuardBudget, OracleComp.construct_query_bind]
      rcases q with _ | _
      · exact forall_congr' fun v => ih v B
      · dsimp only; split_ifs
        · exact and_congr_right fun _ => forall_congr' fun a => ih a (B - 18)
        · exact and_congr_right fun _ => and_congr_right fun _ =>
            forall_congr' fun a => ih a (B - (5 + guardStepCost isScanned w (M.mapQ _)))
        · exact and_congr_right fun _ => forall_congr' fun a => ih a (B - 4)

end GuardBudgetOps

@[expose] def hybChainOfSum (w ℓ : ℕ) (Pt : Type) {ιW : Type} (W : OracleSpec.{0, 0} ιW) :
    (HybS0 w ℓ Pt + W).Domain → Option (sessPrimSpec ℓ Pt).Domain
  | .inl (.inr spq) => some spq
  | _ => none

@[expose] def hybChainOfId (w ℓ : ℕ) (Pt : Type) :
    (HybS0 w ℓ Pt).Domain → Option (sessPrimSpec ℓ Pt).Domain
  | .inr spq => some spq
  | _ => none

private theorem simQ_restrict_inr_bind {ι : Type} {S : OracleSpec.{0, 0} ι}
    [BitCodec S.Domain] [BitCodec (Σ q : S.Domain, S.Range q)]
    (b : S.Domain → ℕ) {α : Type} (q : S.Domain) (mx : S.Range q → OracleComp (unifSpec + S) α) :
    simulateQ (restrictAnsAt (spec := S) b)
        ((liftM (OracleSpec.query (spec := unifSpec + S) (.inr q)) : OracleComp (unifSpec + S) _) >>= mx) =
      ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt S b) (.inr q)) : OracleComp (unifSpec + specAnsAt S b) _) >>=
        fun a => simulateQ (restrictAnsAt (spec := S) b) (mx a.1)) := by
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
    map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]; rfl

private theorem simQ_restrict_inl_bind {ι : Type} {S : OracleSpec.{0, 0} ι}
    [BitCodec S.Domain] [BitCodec (Σ q : S.Domain, S.Range q)]
    (b : S.Domain → ℕ) {α : Type} (u : ℕ) (mx : Fin (u + 1) → OracleComp (unifSpec + S) α) :
    simulateQ (restrictAnsAt (spec := S) b)
        ((liftM (OracleSpec.query (spec := unifSpec + S) (.inl u)) : OracleComp (unifSpec + S) _) >>= mx) =
      ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt S b) (.inl u)) : OracleComp (unifSpec + specAnsAt S b) _) >>=
        fun v => simulateQ (restrictAnsAt (spec := S) b) (mx v)) := by
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]; rfl

private theorem ambPrimWords_bind_pure {ι₁ ι₀ ιOut : Type}
    {S₁ : OracleSpec.{0, 0} ι₁} {S₀ : OracleSpec.{0, 0} ι₀} {S_out : OracleSpec.{0, 0} ιOut}
    [BitCodec S₀.Domain] [BitCodec S_out.Domain] [BitCodec (Σ q : S_out.Domain, S_out.Range q)]
    {s0Of : S_out.Domain → Option S₀.Domain} {ansOut : S_out.Domain → ℕ}
    {w qWordsMax qP wEx : ℕ} {α γ : Type}
    (so : QueryImpl S₁ (OracleComp (unifSpec + specAnsAt S_out ansOut))) {oa : OracleComp S₁ α}
    (h : AmbPrimWords s0Of ansOut w qWordsMax (simulateQ so oa) qP wEx) (g : α → γ) :
    AmbPrimWords s0Of ansOut w qWordsMax (simulateQ so (oa >>= fun r => pure (g r))) qP wEx := by
  rw [simulateQ_bind]
  exact ambPrimWords_mono (by omega) (by omega) (ambPrimWords_bind_add (qP₂ := 0) (wEx₂ := 0)
    (k := fun r => simulateQ so (pure (g r))) h (fun _ _ => by simp only [simulateQ_pure]; trivial))

private theorem ambPrimWords_bind_add_mono {ι ιP : Type} {S : OracleSpec.{0, 0} ι}
    {Prim : OracleSpec.{0, 0} ιP}
    [BitCodec S.Domain] [BitCodec (Σ q : S.Domain, S.Range q)] [BitCodec Prim.Domain]
    {ansB : S.Domain → ℕ} {w qWordsMax : ℕ} {α β : Type}
    {P : S.Domain → Option Prim.Domain} {X : OracleComp (unifSpec + specAnsAt S ansB) α}
    {f : α → OracleComp (unifSpec + specAnsAt S ansB) β} {q₁ w₁ q₂ w₂ q w' : ℕ}
    (hX : AmbPrimWords P ansB w qWordsMax X q₁ w₁)
    (hF : ∀ a ∈ support X, AmbPrimWords P ansB w qWordsMax (f a) q₂ w₂)
    (hq : q₁ + q₂ ≤ q) (hw : w₁ + w₂ ≤ w') :
    AmbPrimWords P ansB w qWordsMax (X >>= f) q w' :=
  ambPrimWords_mono hq hw (ambPrimWords_bind_add hX hF)

private theorem two_qw_le_primCallWords {Pt : Type} [BitCodec Pt] {w ℓ : ℕ}
    (pq : (sessPrimSpec ℓ Pt).Domain) :
    2 * wordsFor w ((BitCodec.encode pq).length + 1) ≤ primCallWords w (sessPrimAllCapBudget ℓ) pq := by
  unfold primCallWords
  have := wordsFor_mono w (show (BitCodec.encode pq).length + 1 ≤
    (BitCodec.encode pq).length + sessPrimAllCapBudget ℓ pq + 1 by omega)
  omega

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
  induction X using OracleComp.inductionOn generalizing qP wEx qG with
  | pure _ => simp [AmbPrimWords]
  | query_bind q mx ih =>
      rcases q with u | (pq | gq)
      · rw [simQ_restrict_inl_bind] at hSplit; simp only [SplitQWithin, OracleComp.construct_query_bind] at hSplit
        rw [simulateQ_bind, simulateQ_spec_query]
        dsimp only [Computational.Proofs.WordRAM.Link.TransducerCompose.liftPrimInrAdv]
        rw [simQ_restrict_inl_bind]; simp only [AmbPrimWords, OracleComp.construct_query_bind]
        exact fun v => ih v hqMax (hSplit v)
      · rw [simQ_restrict_inr_bind] at hSplit; simp only [SplitQWithin, OracleComp.construct_query_bind] at hSplit
        obtain ⟨hq0, hcw, hCont⟩ := hSplit
        rw [simulateQ_bind, simulateQ_spec_query]
        dsimp only [Computational.Proofs.WordRAM.Link.TransducerCompose.liftPrimInrAdv]
        rw [simQ_restrict_inr_bind]; simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum]
        have h2qw := two_qw_le_primCallWords (w := w) (ℓ := ℓ) pq
        refine ⟨hq0, by omega, by omega, fun a => ?_⟩
        have hShA := (shortAnsAt_sum_inr_iff (HybBase (w - 1) ℓ Pt) (sessPrimSpec ℓ Pt)
            (hybBaseBudget ℓ) (sessPrimAllCapBudget ℓ) pq a.1).1
            ((shortAnsAt_sum_inl_iff (HybS0 w ℓ Pt) W (hybS0CapBudget w ℓ) ansW (.inr pq) a.1).1 a.2)
        exact ambPrimWords_mono le_rfl (by omega)
          (ih a.1 (by omega) (hCont ⟨a.1, (shortAnsAt_sum_inl_iff (sessPrimSpec ℓ Pt) W
            (sessPrimAllCapBudget ℓ) ansW pq a.1).2 hShA⟩))
      · rw [simQ_restrict_inr_bind] at hSplit; simp only [SplitQWithin, OracleComp.construct_query_bind] at hSplit
        rw [simulateQ_bind, simulateQ_spec_query]
        dsimp only [Computational.Proofs.WordRAM.Link.TransducerCompose.liftPrimInrAdv]
        rw [simQ_restrict_inr_bind]; simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum]
        exact fun a => ih a.1 hqMax
          (hSplit.2 ⟨a.1, (shortAnsAt_sum_inr_iff _ _ _ _ gq a.1).2
            ((shortAnsAt_sum_inr_iff _ _ _ _ gq a.1).1 a.2)⟩)

section ChainWords
variable {Pt : Type} [BitCodec Pt]

theorem hybAmbLiftWords_adv (w ℓ : ℕ) {ιW₀ : Type} (W_leaf : OracleSpec.{0, 0} ιW₀)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (qWordsMax : ℕ) {ιW : Type} {W : OracleSpec.{0, 0} ιW}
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

theorem hybAmbLiftWords_coin (w ℓ qWordsMax : ℕ) {ιW : Type} {W : OracleSpec.{0, 0} ιW}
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

private theorem hybCoinTopLiftWords (w ℓ qWordsMax : ℕ) {α : Type} {bW qP wEx : ℕ}
    (X : OracleComp (unifSpec + sessPrimSpec ℓ Pt) α)
    (hbW : bW ≤ 512) (hqMax : 258 + wEx / 2 ≤ qWordsMax)
    (hCoin : CoinQWithin w (sessPrimAllCapBudget ℓ) bW
      (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)) X) qP wEx) :
    AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        ((hybCoinTopEnv w ℓ Pt).liftCoin X)) qP wEx := by
  rw [(hybCoinTopEnv w ℓ Pt).restrict_liftCoin_eq X]
  generalize simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)) X = Y at hCoin ⊢
  induction Y using OracleComp.inductionOn generalizing qP wEx with
  | pure _ => simp [AmbPrimWords]
  | query_bind q _ ih =>
      simp only [CoinQWithin, OracleComp.construct_query_bind] at hCoin
      rcases q with _ | pq
      · simp only [simulateQ_bind, simulateQ_spec_query, hybCoinTopEnv,
          Computational.Proofs.WordRAM.Link.BankedChainLinkers.coinTopEnv_l3,
          AmbPrimWords, OracleComp.construct_query_bind]
        exact fun v => ih v hqMax (hCoin v)
      · obtain ⟨hq0, hcw, hCont⟩ := hCoin
        simp only [simulateQ_bind, simulateQ_spec_query, hybCoinTopEnv,
          Computational.Proofs.WordRAM.Link.BankedChainLinkers.coinTopEnv_l3]
        dsimp only [Computational.Proofs.WordRAM.Link.BankedChainStep.ambEnv_l3Coin,
          Computational.Proofs.WordRAM.Link.BankedChainExec.primEnv_l3Coin]
        simp only [map_eq_bind_pure_comp, AmbPrimWords, hybChainOfId]
        have h2qw := two_qw_le_primCallWords (w := w) (ℓ := ℓ) pq
        exact ⟨hq0, by omega, by omega, fun _ => ambPrimWords_mono le_rfl (by omega) (ih _ (by omega) (hCont _))⟩

private theorem hybChainWords_zero_gen {ι ιP : Type}
    {S : OracleSpec.{0, 0} ι} {Prim : OracleSpec.{0, 0} ιP}
    [BitCodec S.Domain] [BitCodec (Σ q : S.Domain, S.Range q)] [BitCodec Prim.Domain]
    {s0Of : S.Domain → Option Prim.Domain} {ansS : S.Domain → ℕ} {w qWordsMax : ℕ} {α : Type}
    {pred : S.Domain → Bool} (hPred : ∀ d p, s0Of d = some p → pred d = true)
    {t : OracleComp (unifSpec + specAnsAt S ansS) α}
    (hZero : IsQueryBoundP t (fun q => liftPred pred q = true) 0) :
    AmbPrimWords s0Of ansS w qWordsMax t 0 0 := by
  induction t using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q _ ih =>
      rw [isQueryBoundP_query_bind_iff] at hZero
      simp only [AmbPrimWords, OracleComp.construct_query_bind]
      rcases q with _ | d
      · intro v; have hv := hZero.2 v; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hv; exact ih v hv
      · dsimp only; cases hS : s0Of d with
        | none =>
            intro a; have ha := hZero.2 a
            by_cases hp : pred d = true
            · exfalso; rcases hZero.1 with hNot | hPos; exact hNot (by simp [liftPred, hp]); omega
            · simp only [liftPred, hp] at ha; exact ih a ha
        | some p =>
            exfalso; rcases hZero.1 with hNot | hPos; exact hNot (by simp [liftPred, hPred d p hS]); omega

theorem hybChainWords_zero_of_noChain {w ℓ : ℕ} {ιG : Type} {G : OracleSpec.{0, 0} ιG}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansG : G.Domain → ℕ} {qWordsMax : ℕ} {α : Type}
    {t : OracleComp (unifSpec + specAnsAt (HybS0 w ℓ Pt + G) (ansBudgetSum (hybS0CapBudget w ℓ) ansG)) α}
    (hZero : IsQueryBoundP t (fun q => liftPred (fun d : (HybS0 w ℓ Pt + G).Domain =>
      match d with | .inl (.inr _) => true | _ => false) q = true) 0) :
    AmbPrimWords (hybChainOfSum w ℓ Pt G) (ansBudgetSum (hybS0CapBudget w ℓ) ansG) w qWordsMax t 0 0 :=
  hybChainWords_zero_gen (fun d _ h => by rcases d with (_ | _) | _ <;> simp [hybChainOfSum] at h ⊢) hZero

theorem hybChainWords_zero_coin_of_noChain {w ℓ qWordsMax : ℕ} {α : Type}
    {t : OracleComp (unifSpec + specAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) α}
    (hZero : IsQueryBoundP t (fun q => liftPred (fun d : (HybS0 w ℓ Pt).Domain =>
      match d with | .inr _ => true | _ => false) q = true) 0) :
    AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w qWordsMax t 0 0 :=
  hybChainWords_zero_gen (fun d _ h => by rcases d with _ | _ <;> simp [hybChainOfId] at h ⊢) hZero

private theorem hybStepExtra_le {qFuel fuel wEx qWordsMax total : ℕ}
    (hFLe : fuel + 1 ≤ qFuel) (hTot : qFuel * wEx ≤ total)
    (hqMax : 258 + total / 2 ≤ qWordsMax) : 258 + wEx / 2 ≤ qWordsMax := by
  have := Nat.le_mul_of_pos_left wEx (by omega : 0 < fuel + 1)
  have := Nat.mul_le_mul_right wEx hFLe; omega

private theorem support_restrictAnsAt_liftCoin_hyb {w ℓ : ℕ} {α : Type}
    (X : OracleComp (unifSpec + sessPrimSpec ℓ Pt) α) :
    support (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        ((hybCoinTopEnv w ℓ Pt).liftCoin X)) ⊆
      support (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)) X) := by
  rw [(hybCoinTopEnv w ℓ Pt).restrict_liftCoin_eq X]
  generalize simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)) X = Y
  induction Y using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind _ _ ih =>
      intro z hz; rw [simulateQ_bind, mem_support_bind_iff] at hz
      obtain ⟨r, _, hz'⟩ := hz; exact (mem_support_bind_iff _ _ _).2 ⟨r, by simp, ih r hz'⟩

abbrev HybLiftW (w ℓ qWordsMax : ℕ) {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
      (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) spec_out ansOut mode clsP) : Prop :=
  ∀ {ιW' : Type} {W : OracleSpec.{0, 0} ιW'}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} {bW qP wEx qG : ℕ}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α),
    bW ≤ 512 → 258 + wEx / 2 ≤ qWordsMax →
    SplitQWithin w (sessPrimAllCapBudget ℓ) ansW bW
      (simulateQ (restrictAnsAt (spec := sessPrimSpec ℓ Pt + W)
        (ansBudgetSum (sessPrimAllCapBudget ℓ) ansW)) X) qP wEx qG →
    AmbPrimWords (hybChainOfSum w ℓ Pt W) (ansBudgetSum (hybS0CapBudget w ℓ) ansW) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansW)) (AE.liftComp W X)) qP wEx

private structure HybOutEmb (w ℓ : ℕ) {ιOut : Type} (S_out : OracleSpec.{0, 0} ιOut)
    [BitCodec S_out.Domain] [BitCodec (Σ q : S_out.Domain, S_out.Range q)]
    (ansOut : S_out.Domain → ℕ) (s0Of : S_out.Domain → Option (sessPrimSpec ℓ Pt).Domain) where
  emb : (HybS0 w ℓ Pt).Domain → S_out.Domain
  hREq : ∀ s0, S_out.Range (emb s0) = (HybS0 w ℓ Pt).Range s0
  hS0Inl : ∀ hmpq, s0Of (emb (.inl hmpq)) = none
  hS0Inr : ∀ spq, s0Of (emb (.inr spq)) = some spq
  hShortEmb : ∀ s0 a, ShortAnsAt S_out ansOut (emb s0) a →
    ShortAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) s0 (hREq s0 ▸ a)

private abbrev hybOutEmb_sum (w ℓ : ℕ) {ιW : Type} (G_out : OracleSpec.{0, 0} ιW)
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)] (ansG_out : G_out.Domain → ℕ) :
    HybOutEmb (Pt := Pt) w ℓ (HybS0 w ℓ Pt + G_out)
      (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out) (hybChainOfSum w ℓ Pt G_out) :=
  ⟨Sum.inl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun s0 a ha => (shortAnsAt_sum_inl_iff _ _ _ _ s0 a).1 ha⟩

private abbrev hybOutEmb_id (w ℓ : ℕ) :
    HybOutEmb (Pt := Pt) w ℓ (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) (hybChainOfId w ℓ Pt) :=
  ⟨fun x => x, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ ha => ha⟩

section LoopWords

variable {w ℓ : ℕ} {ιG ιOut : Type} {G_in : OracleSpec.{0, 0} ιG} {S_out : OracleSpec.{0, 0} ιOut}
  [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
  [BitCodec S_out.Domain] [BitCodec (Σ q : S_out.Domain, S_out.Range q)]
  {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
  {ansOut : S_out.Domain → ℕ} {s0Of : S_out.Domain → Option (sessPrimSpec ℓ Pt).Domain}

private theorem hybLoop_chainWords_gen (E : HybOutEmb (Pt := Pt) w ℓ S_out ansOut s0Of)
    {qWordsMax : ℕ} {St : Type}
    (F : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool → St → OracleComp (unifSpec + S_out) Bool)
    (qAdd wAdd : St → ℕ) (PSt : St → Prop)
    (hPure : ∀ st b, PSt st →
      AmbPrimWords s0Of ansOut w qWordsMax (simulateQ (restrictAnsAt (spec := S_out) ansOut) (F (pure b) st)) (qAdd st) (wAdd st))
    (hUnif : ∀ st u mx,
      F ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in)) (.inl u)) : OracleComp _ _) >>= mx) st =
        (liftM (OracleSpec.query (spec := unifSpec + S_out) (.inl u)) : OracleComp _ _) >>= fun r => F (mx r) st)
    (hS0 : ∀ st (s0 : (HybS0 w ℓ Pt).Domain) mx,
      F ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in)) (.inr (.inl s0))) : OracleComp _ _) >>= mx) st =
        (liftM (OracleSpec.query (spec := unifSpec + S_out) (.inr (E.emb s0))) : OracleComp _ _) >>= fun a => F (mx (E.hREq s0 ▸ a)) st)
    (hGame : ∀ (gq : G_in.Domain) (mx : G_in.Range gq → OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool)
      (q_rem w_rem : ℕ) (st : St),
      PSt st → qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      (∀ a, ShortAnsAt G_in ansG_in gq a → AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn (mx a)) →
      (∀ a, ShortAnsAt G_in ansG_in gq a →
        AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in) w qWordsMax
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (mx a)) q_rem w_rem) →
      (∀ a, ShortAnsAt G_in ansG_in gq a → ∀ st', PSt st' →
        AmbPrimWords s0Of ansOut w qWordsMax (simulateQ (restrictAnsAt (spec := S_out) ansOut) (F (mx a) st'))
          (q_rem + qAdd st') (w_rem + wAdd st')) →
      AmbPrimWords s0Of ansOut w qWordsMax
        (simulateQ (restrictAnsAt (spec := S_out) ansOut)
          (F ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in)) (.inr (.inr gq))) : OracleComp _ _) >>= mx) st))
        (q_rem + qAdd st) (w_rem + wAdd st))
    (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem w_rem : ℕ) (st : St) (hP : PSt st)
    (hSh : AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn oa)
    (hAW : AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) oa) q_rem w_rem) :
    AmbPrimWords s0Of ansOut w qWordsMax (simulateQ (restrictAnsAt (spec := S_out) ansOut) (F oa st))
      (q_rem + qAdd st) (w_rem + wAdd st) := by
  let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  induction oa using OracleComp.inductionOn generalizing q_rem w_rem st with
  | pure b => exact ambPrimWords_mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) (hPure st b hP)
  | query_bind q mx ih =>
      rcases q with u | ((hmpq | spq) | gq)
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        rw [simQ_restrict_inl_bind] at hAW; simp only [AmbPrimWords, OracleComp.construct_query_bind] at hAW
        rw [hUnif st u mx, simQ_restrict_inl_bind]; simp only [AmbPrimWords, OracleComp.construct_query_bind]
        exact fun r => ih r q_rem w_rem st hP (hSh r) (hAW r)
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        rw [simQ_restrict_inr_bind] at hAW; simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum] at hAW
        rw [hS0 st (.inl hmpq) mx, simQ_restrict_inr_bind]
        simp only [AmbPrimWords, OracleComp.construct_query_bind, E.hS0Inl]
        intro a; have hShA := E.hShortEmb (.inl hmpq) a.1 a.2
        exact ih _ q_rem w_rem st hP (hSh _ hShA) (hAW ⟨_, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inl hmpq) _).2 hShA⟩)
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        rw [simQ_restrict_inr_bind] at hAW; simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum] at hAW
        obtain ⟨hq0, hqw, h2qw, rAW⟩ := hAW
        rw [hS0 st (.inr spq) mx, simQ_restrict_inr_bind]
        simp only [AmbPrimWords, OracleComp.construct_query_bind, E.hS0Inr]
        refine ⟨by omega, hqw, by omega, fun a => ?_⟩
        have hShA := E.hShortEmb (.inr spq) a.1 a.2
        exact ambPrimWords_mono (by omega) (by omega)
          (ih _ (q_rem - 1) _ st hP (hSh _ hShA) (rAW ⟨_, (shortAnsAt_sum_inl_iff _ _ bS₀ ansG_in (.inr spq) _).2 hShA⟩))
      · simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind] at hSh
        obtain ⟨hqP, hgqFit, hShNext⟩ := hSh
        rw [simQ_restrict_inr_bind] at hAW; simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum] at hAW
        have hAW' : ∀ a, ShortAnsAt G_in ansG_in gq a →
            AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum bS₀ ansG_in) w qWordsMax
              (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in) (ansBudgetSum bS₀ ansG_in)) (mx a)) q_rem w_rem :=
          fun a ha => hAW ⟨a, (shortAnsAt_sum_inr_iff _ _ bS₀ ansG_in gq a).2 ha⟩
        exact hGame gq mx q_rem w_rem st hP hqP hgqFit hShNext hAW'
          (fun a ha st' hP' => ih a q_rem w_rem st' hP' (hShNext a ha) (hAW' a ha))

private theorem hybHandleLoop_chainWords (E : HybOutEmb (Pt := Pt) w ℓ S_out ansOut s0Of)
    {qWordsMax qStep wStep qFin wFin r : ℕ}
    (F : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool → ℕ × RAMSnapshot r → OracleComp (unifSpec + S_out) Bool)
    (PSt : ℕ × RAMSnapshot r → Prop) (decR : ∀ gq : G_in.Domain, List Bool → G_in.Range gq)
    (hPure : ∀ st b, PSt st →
      AmbPrimWords s0Of ansOut w qWordsMax (simulateQ (restrictAnsAt (spec := S_out) ansOut) (F (pure b) st)) qFin wFin)
    (hUnif : ∀ st u mx,
      F ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in)) (.inl u)) : OracleComp _ _) >>= mx) st =
        (liftM (OracleSpec.query (spec := unifSpec + S_out) (.inl u)) : OracleComp _ _) >>= fun r => F (mx r) st)
    (hS0 : ∀ st (s0 : (HybS0 w ℓ Pt).Domain) mx,
      F ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in)) (.inr (.inl s0))) : OracleComp _ _) >>= mx) st =
        (liftM (OracleSpec.query (spec := unifSpec + S_out) (.inr (E.emb s0))) : OracleComp _ _) >>= fun a => F (mx (E.hREq s0 ▸ a)) st)
    (hZero : ∀ sn gq mx, PSt (0, sn) →
      AmbPrimWords s0Of ansOut w qWordsMax (simulateQ (restrictAnsAt (spec := S_out) ansOut)
        (F ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in)) (.inr (.inr gq))) : OracleComp _ _) >>= mx) (0, sn))) qFin wFin)
    (hStep : ∀ fuel' sn (gq : G_in.Domain) mx, PSt (fuel' + 1, sn) → qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      ∃ stepComp : OracleComp (unifSpec + S_out) (List Bool × RAMSnapshot r),
        F ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in)) (.inr (.inr gq))) : OracleComp _ _) >>= mx) (fuel' + 1, sn) =
          (stepComp >>= fun p => F (mx (decR gq p.1)) (fuel', p.2)) ∧
        AmbPrimWords s0Of ansOut w qWordsMax (simulateQ (restrictAnsAt (spec := S_out) ansOut) stepComp) qStep wStep ∧
        ∀ p ∈ support (simulateQ (restrictAnsAt (spec := S_out) ansOut) stepComp),
          ShortAnsAt G_in ansG_in gq (decR gq p.1) ∧ PSt (fuel', p.2))
    (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem w_rem : ℕ) (st : ℕ × RAMSnapshot r) (hP : PSt st)
    (hSh : AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn oa)
    (hAW : AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) oa) q_rem w_rem) :
    AmbPrimWords s0Of ansOut w qWordsMax (simulateQ (restrictAnsAt (spec := S_out) ansOut) (F oa st))
      (q_rem + (st.1 * qStep + qFin)) (w_rem + (st.1 * wStep + wFin)) :=
  hybLoop_chainWords_gen E F (fun st => st.1 * qStep + qFin) (fun st => st.1 * wStep + wFin) PSt
    (fun st b hP => ambPrimWords_mono (by omega) (by omega) (hPure st b hP)) hUnif hS0
    (fun gq mx q_rem w_rem ⟨fuel, sn⟩ hP hqP hgqFit _ _ ih => by
      cases fuel with
      | zero => exact ambPrimWords_mono (by omega) (by omega) (hZero sn gq mx hP)
      | succ fuel' =>
          obtain ⟨stepComp, hEq, hStepW, hSupp⟩ := hStep fuel' sn gq mx hP hqP hgqFit
          rw [hEq, simulateQ_bind]
          exact ambPrimWords_bind_add_mono
            (q₂ := q_rem + (fuel' * qStep + qFin)) (w₂ := w_rem + (fuel' * wStep + wFin))
            hStepW (fun p hp => let ⟨hShA, hP'⟩ := hSupp p hp; ih _ hShA (fuel', p.2) hP')
            (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega))
    oa q_rem w_rem st hP hSh hAW

private theorem hybPreLoop_chainWords (E : HybOutEmb (Pt := Pt) w ℓ S_out ansOut s0Of)
    {qWordsMax qPre wPre qTail wTail r : ℕ}
    (FPre : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool → ℕ × RAMSnapshot r → OracleComp (unifSpec + S_out) Bool)
    (PSt : ℕ × RAMSnapshot r → Prop) (decR : ∀ gq : G_in.Domain, List Bool → G_in.Range gq)
    (hPure : ∀ st b, PSt st →
      AmbPrimWords s0Of ansOut w qWordsMax (simulateQ (restrictAnsAt (spec := S_out) ansOut) (FPre (pure b) st)) qTail wTail)
    (hUnif : ∀ st u mx,
      FPre ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in)) (.inl u)) : OracleComp _ _) >>= mx) st =
        (liftM (OracleSpec.query (spec := unifSpec + S_out) (.inl u)) : OracleComp _ _) >>= fun r => FPre (mx r) st)
    (hS0 : ∀ st (s0 : (HybS0 w ℓ Pt).Domain) mx,
      FPre ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in)) (.inr (.inl s0))) : OracleComp _ _) >>= mx) st =
        (liftM (OracleSpec.query (spec := unifSpec + S_out) (.inr (E.emb s0))) : OracleComp _ _) >>= fun a => FPre (mx (E.hREq s0 ▸ a)) st)
    (hZero : ∀ snap gq mx, PSt (0, snap) →
      AmbPrimWords s0Of ansOut w qWordsMax (simulateQ (restrictAnsAt (spec := S_out) ansOut)
        (FPre ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in)) (.inr (.inr gq))) : OracleComp _ _) >>= mx) (0, snap))) qTail wTail)
    (hStep : ∀ fuel₁' snap (gq : G_in.Domain) mx q_rem w_rem,
      PSt (fuel₁' + 1, snap) → qPredIn gq → (BitCodec.encode gq).length ≤ n_in →
      (∀ a, ShortAnsAt G_in ansG_in gq a → AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn (mx a)) →
      (∀ a, ShortAnsAt G_in ansG_in gq a →
        AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in) w qWordsMax
          (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (mx a)) q_rem w_rem) →
      ∃ (preComp : OracleComp (unifSpec + S_out) (List Bool × RAMSnapshot r))
        (resBranch : List Bool → RAMSnapshot r → OracleComp (unifSpec + S_out) Bool),
        FPre ((liftM (OracleSpec.query (spec := unifSpec + (HybS0 w ℓ Pt + G_in)) (.inr (.inr gq))) : OracleComp _ _) >>= mx) (fuel₁' + 1, snap) =
          (preComp >>= fun p => match p.1 with
            | true :: tl => resBranch tl p.2
            | false :: tl => FPre (mx (decR gq tl)) (fuel₁', p.2)
            | [] => FPre (mx (decR gq [])) (fuel₁', p.2)) ∧
        AmbPrimWords s0Of ansOut w qWordsMax (simulateQ (restrictAnsAt (spec := S_out) ansOut) preComp) qPre wPre ∧
        ∀ p ∈ support (simulateQ (restrictAnsAt (spec := S_out) ansOut) preComp),
          match p.1 with
          | true :: tl => AmbPrimWords s0Of ansOut w qWordsMax (simulateQ (restrictAnsAt (spec := S_out) ansOut) (resBranch tl p.2)) (q_rem + qTail) (w_rem + wTail)
          | false :: tl => ShortAnsAt G_in ansG_in gq (decR gq tl) ∧ PSt (fuel₁', p.2)
          | [] => ShortAnsAt G_in ansG_in gq (decR gq []) ∧ PSt (fuel₁', p.2))
    (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (q_rem w_rem : ℕ) (st : ℕ × RAMSnapshot r) (hP : PSt st)
    (hSh : AllGameQueriesShortWhere (HybS0 w ℓ Pt) G_in (hybS0CapBudget w ℓ) ansG_in n_in qPredIn oa)
    (hAW : AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) oa) q_rem w_rem) :
    AmbPrimWords s0Of ansOut w qWordsMax (simulateQ (restrictAnsAt (spec := S_out) ansOut) (FPre oa st))
      (q_rem + (st.1 * qPre + qTail)) (w_rem + (st.1 * wPre + wTail)) :=
  hybLoop_chainWords_gen E FPre (fun st => st.1 * qPre + qTail) (fun st => st.1 * wPre + wTail) PSt
    (fun st b hP => ambPrimWords_mono (by omega) (by omega) (hPure st b hP)) hUnif hS0
    (fun gq mx q_rem w_rem ⟨fuel₁, snap⟩ hP hqP hgqFit hShN hAWN ih => by
      cases fuel₁ with
      | zero => exact ambPrimWords_mono (by omega) (by omega) (hZero snap gq mx hP)
      | succ fuel₁' =>
          obtain ⟨preComp, resBranch, hEq, hPreW, hSupp⟩ := hStep fuel₁' snap gq mx q_rem w_rem hP hqP hgqFit hShN hAWN
          rw [hEq, simulateQ_bind]
          exact ambPrimWords_bind_add_mono
            (q₂ := q_rem + (fuel₁' * qPre + qTail)) (w₂ := w_rem + (fuel₁' * wPre + wTail))
            hPreW (fun ⟨outBits, snap'⟩ hp => by
              have hS := hSupp (outBits, snap') hp
              rcases outBits with _ | ⟨hd, tl⟩
              · exact ih _ hS.1 (fuel₁', snap') hS.2
              · cases hd
                · exact ih _ hS.1 (fuel₁', snap') hS.2
                · exact ambPrimWords_mono (by omega) (by omega) hS)
            (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega))
    oa q_rem w_rem st hP hSh hAW

end LoopWords

theorem hybStep1_chainWords_restrictAnsAt {w ℓ : ℕ} {ιG ιW ιOut ιT : Type}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
      (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) spec_out ansOut mode clsP}
    {qWordsMax : ℕ} (hLiftW : HybLiftW (Pt := Pt) w ℓ qWordsMax AE)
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
      AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in) w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (sub.comp a)) qP_sub wEx_sub)
    (x_out : outIn) :
    AmbPrimWords (hybChainOfSum w ℓ Pt G_out) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out))
        (ambEval1 AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel))
      (qP_sub + (Q_init.qPrim + qFuel * Q_step.qPrim + Q_fin.qPrim))
      (wEx_sub + (Q_init.wPrimExtra + qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra)) := by
  let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  have hFinW : ∀ fuel sn, Inv fuel sn → ∀ b,
      AmbPrimWords (hybChainOfSum w ℓ Pt G_out) (ansBudgetSum bS₀ ansG_out) w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out) (ansBudgetSum bS₀ ansG_out))
          (AE.liftComp G_out (evalRAMPhase (spec := sessPrimSpec ℓ Pt + G_out) w RAMMacros.none
            R.finishP R.tFin sn (ws.cAOut.encode b)) >>= fun (o, _) => pure (ws.cOut.decodeOut o)))
        Q_fin.qPrim Q_fin.wPrimExtra := fun fuel sn hI b =>
    ambPrimWords_bind_pure _ (hLiftW _ hbF (by omega) (S.hFin fuel sn hI b).2.2) (fun p => ws.cOut.decodeOut p.1)
  let F (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (st : ℕ × RAMSnapshot R.r) :=
    ambHandleLoop AE.liftComp w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK ws.game)
      ws.game ws.cAOut oa st.1 st.2 >>= fun (b, sn) =>
      AE.liftComp G_out (evalRAMPhase (spec := sessPrimSpec ℓ Pt + G_out) w RAMMacros.none
        R.finishP R.tFin sn (ws.cAOut.encode b)) >>= fun (o, _) => pure (ws.cOut.decodeOut o)
  obtain ⟨hHI, _, hQI⟩ := S.hInit x_out
  dsimp only [ambEval1]; rw [simulateQ_bind]
  refine ambPrimWords_bind_add_mono
    (q₂ := qP_sub + (qFuel * Q_step.qPrim + Q_fin.qPrim))
    (w₂ := wEx_sub + (qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra))
    (hLiftW _ hbI (by omega) hQI) (fun p₀ hp₀ => ?_) (by omega) (by omega)
  obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (S.hLiftSupp.1 _ hp₀)
  exact hybHandleLoop_chainWords (hybOutEmb_sum w ℓ G_out ansG_out)
    (qStep := Q_step.qPrim) (wStep := Q_step.wPrimExtra) (qFin := Q_fin.qPrim) (wFin := Q_fin.wPrimExtra)
    F (fun st => st.1 ≤ qFuel ∧ Inv st.1 st.2) ws.game.decR
    (fun st b hP => by simp only [F, ambHandleLoop, OracleComp.construct_pure, pure_bind]; exact hFinW st.1 st.2 hP.2 b)
    (fun _ _ _ => by simp only [F, ambHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun _ _ _ => by simp only [F, ambHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun sn _ _ hP => by simp only [F, ambHandleLoop, OracleComp.construct_query_bind, pure_bind]; exact hFinW 0 sn hP.2 _)
    (fun f' sn gq _ ⟨hFLe, hI⟩ hqP hgqFit => by
      obtain ⟨hHS, _, hQS⟩ := S.hStep f' sn hI gq hqP hgqFit
      refine ⟨_, by simp only [F, ambHandleLoop, OracleComp.construct_query_bind, bind_assoc],
        hLiftW _ hbS (hybStepExtra_le hFLe (by omega) hqMax) hQS, fun p hp => ?_⟩
      obtain ⟨hL, hS, hI'⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHS p (S.hLiftSupp.1 _ hp)
      exact ⟨shortAnsAt_of_pair_encode_append hL hS, by omega, hI'⟩)
    (sub.comp (ws.cAIn.decodeOut p₀.1)) qP_sub wEx_sub (qFuel, p₀.2) ⟨le_rfl, hInv₀⟩ (sub.hShort _) (hSubW _)

theorem hybStep2Shared_chainWords_restrictAnsAt {w ℓ : ℕ} {ιG ιW ιOut ιT : Type}
    {G_in : OracleSpec.{0, 0} ιG} {G_out : OracleSpec.{0, 0} ιW}
    {spec_out : OracleSpec.{0, 0} ιOut} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {AE : AmbEnv (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ)
      (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ) spec_out ansOut mode clsP}
    {qWordsMax : ℕ} (hLiftW : HybLiftW (Pt := Pt) w ℓ qWordsMax AE)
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
      AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in) w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
          (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) (sub.comp a)) qP_sub wEx_sub)
    (x_out : outIn) :
    AmbPrimWords (hybChainOfSum w ℓ Pt G_out) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_out))
        (ambEval2Shared AE.liftComp R w RAMMacros.none ws sub.comp (toIn x_out) qFuel))
      (qP_sub + (Q_init.qPrim + qFuel * Q_pre.qPrim + Q_res.qPrim +
        qFuel * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim))
      (wEx_sub + (Q_init.wPrimExtra + qFuel * Q_pre.wPrimExtra + Q_res.wPrimExtra +
        qFuel * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)) := by
  let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  have hFinW : ∀ sn, InvFin sn → ∀ b,
      AmbPrimWords (hybChainOfSum w ℓ Pt G_out) (ansBudgetSum bS₀ ansG_out) w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out) (ansBudgetSum bS₀ ansG_out))
          (ambPostCont AE.liftComp R w RAMMacros.none ws (b, sn))) Q_fin.qPrim Q_fin.wPrimExtra :=
    fun sn hIF b => ambPrimWords_bind_pure _ (hLiftW _ hbF (by omega) (S.hFin sn hIF b).2.2) (fun r => ws.cOut.decodeOut r.1)
  have hCDFinW : ∀ f_cd fuel₁ sn, InvPre fuel₁ sn → ∀ b,
      AmbPrimWords (hybChainOfSum w ℓ Pt G_out) (ansBudgetSum bS₀ ansG_out) w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_out) (ansBudgetSum bS₀ ansG_out))
          ((AE.liftComp G_out (evalRAMPhase (spec := sessPrimSpec ℓ Pt + G_out) w RAMMacros.none
              R.chDoneP R.tCD sn (ws.cAOut.encode b)) >>=
            fun p => pure (f_cd, (ws.cCh.decodeOut p.1, .done b p.2))) >>=
            fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2))
        (Q_cd.qPrim + Q_fin.qPrim) (Q_cd.wPrimExtra + Q_fin.wPrimExtra) := by
    intro f_cd fuel₁ sn hIP b; obtain ⟨hHC, _, hQC⟩ := S.hCD fuel₁ sn hIP b
    rw [bind_assoc, simulateQ_bind]
    refine ambPrimWords_bind_add (hLiftW _ hbC (by omega) hQC) fun p hp => ?_
    simp only [pure_bind, ambStage2Cont]
    exact hFinW p.2 (support_restrictAnsAt_evalRAMPhase_of_halts hHC p (S.hLiftSupp.1 _ hp)) b
  let FPost (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (st : ℕ × RAMSnapshot R.r) :=
    ambHandleLoop AE.liftComp w RAMMacros.none R.handlePostP (stepFuel w R.tPost R.tPostK ws.game)
      ws.game ws.cAOut oa st.1 st.2 >>= ambPostCont AE.liftComp R w RAMMacros.none ws
  have hPostLoop := hybHandleLoop_chainWords (hybOutEmb_sum w ℓ G_out ansG_out)
    (qStep := Q_post.qPrim) (wStep := Q_post.wPrimExtra) (qFin := Q_fin.qPrim) (wFin := Q_fin.wPrimExtra)
    FPost (fun st => ∃ fi, st.1 ≤ fi ∧ fi ≤ qFuel ∧ InvPost fi st.2) ws.game.decR
    (fun ⟨_, sn⟩ b ⟨fi, _, _, hI⟩ => by
      simp only [FPost, ambHandleLoop, OracleComp.construct_pure, pure_bind]; exact hFinW sn (S.hPostFin fi sn hI) b)
    (fun _ _ _ => by simp only [FPost, ambHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun _ _ _ => by simp only [FPost, ambHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun sn _ _ ⟨fi, _, _, hI⟩ => by
      simp only [FPost, ambHandleLoop, OracleComp.construct_query_bind, pure_bind]; exact hFinW sn (S.hPostFin fi sn hI) _)
    (fun fuel₂' sn gq _ ⟨fi, hLe, hIF, hIP⟩ hqP hgqFit => by
      obtain ⟨fi', rfl⟩ : ∃ fi', fi = fi' + 1 := ⟨fi - 1, by omega⟩
      obtain ⟨hHP, _, hQP0⟩ := S.hPost fi' sn hIP gq hqP hgqFit
      refine ⟨_, by simp only [FPost, ambHandleLoop, OracleComp.construct_query_bind, bind_assoc],
        hLiftW _ hbPo (hybStepExtra_le hIF (by omega) hqMax) hQP0, fun p hp => ?_⟩
      obtain ⟨hL, hS, hI'⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHP p (S.hLiftSupp.1 _ hp)
      exact ⟨shortAnsAt_of_pair_encode_append hL hS, fi', by omega, by omega, hI'⟩)
  let FPre (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (st : ℕ × RAMSnapshot R.r) :=
    ambStage1LoopShared AE.liftComp w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK ws.game)
      R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa st.1 st.2 >>=
      fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2
  obtain ⟨hHI, _, hQI⟩ := S.hInit x_out
  dsimp only [ambEval2Shared]; rw [simulateQ_bind]
  refine ambPrimWords_bind_add_mono
    (q₂ := qP_sub + (qFuel * Q_pre.qPrim + (Q_res.qPrim + qFuel * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)))
    (w₂ := wEx_sub + (qFuel * Q_pre.wPrimExtra + (Q_res.wPrimExtra + qFuel * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)))
    (hLiftW _ hbI (by omega) hQI) (fun p₀ hp₀ => ?_) (by omega) (by omega)
  obtain ⟨_, hInv₀⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (S.hLiftSupp.1 _ hp₀)
  exact hybPreLoop_chainWords (hybOutEmb_sum w ℓ G_out ansG_out)
    (qPre := Q_pre.qPrim) (wPre := Q_pre.wPrimExtra)
    (qTail := Q_res.qPrim + qFuel * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)
    (wTail := Q_res.wPrimExtra + qFuel * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)
    FPre (fun st => st.1 ≤ qFuel ∧ InvPre st.1 st.2) ws.game.decR
    (fun ⟨f₁, sn⟩ b ⟨_, hI⟩ => by
      simp only [FPre, ambStage1LoopShared, OracleComp.construct_pure]
      exact ambPrimWords_mono (by omega) (by omega) (hCDFinW f₁ f₁ sn hI b))
    (fun _ _ _ => by simp only [FPre, ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc])
    (fun _ _ _ => by simp only [FPre, ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc])
    (fun sn _ _ ⟨_, hI⟩ => by
      simp only [FPre, ambStage1LoopShared, OracleComp.construct_query_bind]
      exact ambPrimWords_mono (by omega) (by omega) (hCDFinW 0 0 sn hI _))
    (fun f₁' sn gq mx q_rem w_rem ⟨hFLe, hIPre⟩ hqP hgqFit hShN hAWN => by
      obtain ⟨hHPre, _, hQPre⟩ := S.hPre f₁' sn hIPre gq hqP hgqFit
      refine ⟨_, fun tl sn' => (pure (f₁', (ws.cCh.decodeOut tl, .paused (.inr gq) sn' mx)) >>=
          fun fr => ambStage2Cont AE.liftComp R w RAMMacros.none ws fr.1 fr.2),
        by simp only [FPre, ambStage1LoopShared, OracleComp.construct_query_bind, bind_assoc]
           congr 1; funext ⟨o, s'⟩; cases o with | nil => rfl | cons hd _ => cases hd <;> rfl,
        hLiftW _ hbPr (hybStepExtra_le hFLe (by omega) hqMax) hQPre, fun ⟨o, s'⟩ hp => ?_⟩
      have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre (o, s') (S.hLiftSupp.1 _ hp)
      rcases o with _ | ⟨hd, tl⟩
      · obtain ⟨hL, hS, hI'⟩ := hPostP; exact ⟨shortAnsAt_of_pair_encode_append hL (by simpa using hS), by omega, hI'⟩
      · cases hd
        · obtain ⟨hL, hS, hI'⟩ := hPostP; exact ⟨shortAnsAt_of_pair_encode_append hL hS, by omega, hI'⟩
        · obtain ⟨hHRes, _, hQRes⟩ := hPostP; rw [S.hIn2Enc] at hHRes hQRes
          simp only [pure_bind, ambStage2Cont, S.hIn2Enc]; rw [simulateQ_bind]
          have hFLe' : f₁' ≤ qFuel := by omega
          have := Nat.mul_le_mul_right Q_post.qPrim hFLe'; have := Nat.mul_le_mul_right Q_post.wPrimExtra hFLe'
          exact ambPrimWords_bind_add_mono
            (q₂ := q_rem + (f₁' * Q_post.qPrim + Q_fin.qPrim))
            (w₂ := w_rem + (f₁' * Q_post.wPrimExtra + Q_fin.wPrimExtra))
            (hLiftW _ hbR (by omega) hQRes)
            (fun pr hpr => by
              obtain ⟨hL, hS, hIPost₁⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHRes pr (S.hLiftSupp.1 _ hpr)
              have hShA := shortAnsAt_of_pair_encode_append hL hS
              exact hPostLoop (mx _) q_rem w_rem (f₁', pr.2) ⟨qFuel, hFLe', le_rfl, hIPost₁⟩ (hShN _ hShA) (hAWN _ hShA))
            (by omega) (by omega))
    (sub.comp (ws.cAIn.decodeOut p₀.1)) qP_sub wEx_sub (qFuel, p₀.2) ⟨le_rfl, hInv₀⟩ (sub.hShort _) (hSubW _)

theorem hybCoin1_chainWords_restrictAnsAt {w ℓ : ℕ} {ιG ιT : Type}
    {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {qWordsMax : ℕ} {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A slotWords : ℕ} {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {j : Fin 8} {G_geom : BankGeom w slotWords}
    {sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) (hybCoinTopEnv w ℓ Pt).AE ansG_in n_in qPredIn Unit r_A w slotWords
        (initP0 o) j.val}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 256}
    {ws : TransducerWireSpec G_in (sessPrimSpec ℓ Pt) T In Unit Bool Bool}
    {toIn : Ctx → (BitVec 256 × BitVec 256) → In} {inMode : StageInMode}
    {qFuel : ℕ} {Q_init Q_step Q_fin : CoinPhaseQSpec} {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) (hybCoinTopEnv w ℓ Pt)
      ansG_in n_in j G_geom R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (hbI : Q_init.bPrimWords ≤ 512) (hbS : Q_step.bPrimWords ≤ 512) (hbF : Q_fin.bPrimWords ≤ 512)
    (hqMax : 258 + (Q_init.wPrimExtra + qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra) / 2 ≤ qWordsMax)
    (o : Ctx) {qP_sub wEx_sub : ℕ}
    (hSubW : AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + G_in)
        (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in)) ((sub o).comp ())) qP_sub wEx_sub)
    (rc : BitVec 256 × BitVec 256) :
    AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w qWordsMax
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) (hybS0CapBudget w ℓ))
        (ambCoinEval1 (hybCoinTopEnv w ℓ Pt).liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel))
      (qP_sub + (Q_init.qPrim + qFuel * Q_step.qPrim + Q_fin.qPrim))
      (wEx_sub + (Q_init.wPrimExtra + qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra)) := by
  let CE := hybCoinTopEnv w ℓ Pt; let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  have hFinW : ∀ fuel sn, Inv o fuel sn → ∀ b,
      AmbPrimWords (hybChainOfId w ℓ Pt) bS₀ w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) bS₀)
          (CE.liftCoin (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R.finishP R.tFin
            sn (ws.cAOut.encode b)) >>= fun (o, _) => pure (ws.cOut.decodeOut o)))
        Q_fin.qPrim Q_fin.wPrimExtra := fun fuel sn hI b => by
    rw [S.hAOutEnc b]
    exact ambPrimWords_bind_pure _ (hybCoinTopLiftWords w ℓ qWordsMax _ hbF (by omega)
      (S.hFin o fuel sn hI b).2.2) (fun p => ws.cOut.decodeOut p.1)
  let F (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (st : ℕ × RAMSnapshot R.r) :=
    ambCoinHandleLoop CE.liftCoin w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK ws.game)
      ws.game ws.cAOut oa st.1 st.2 >>= fun (b, sn) =>
      CE.liftCoin (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R.finishP R.tFin
        sn (ws.cAOut.encode b)) >>= fun (o, _) => pure (ws.cOut.decodeOut o)
  obtain ⟨hHI, _, hQI⟩ := S.hInit o rc
  dsimp only [ambCoinEval1]; rw [simulateQ_bind]
  refine ambPrimWords_bind_add_mono
    (q₂ := qP_sub + (qFuel * Q_step.qPrim + Q_fin.qPrim))
    (w₂ := wEx_sub + (qFuel * Q_step.wPrimExtra + Q_fin.wPrimExtra))
    (hybCoinTopLiftWords w ℓ qWordsMax _ hbI (by omega) hQI) (fun p₀ hp₀ => ?_) (by omega) (by omega)
  have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (support_restrictAnsAt_liftCoin_hyb _ hp₀)
  exact hybHandleLoop_chainWords (hybOutEmb_id w ℓ)
    (qStep := Q_step.qPrim) (wStep := Q_step.wPrimExtra) (qFin := Q_fin.qPrim) (wFin := Q_fin.wPrimExtra)
    F (fun st => st.1 ≤ qFuel ∧ Inv o st.1 st.2) ws.game.decR
    (fun st b hP => by simp only [F, ambCoinHandleLoop, OracleComp.construct_pure, pure_bind]; exact hFinW st.1 st.2 hP.2 b)
    (fun _ _ _ => by simp only [F, ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun _ _ _ => by simp only [F, ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun sn _ _ hP => by simp only [F, ambCoinHandleLoop, OracleComp.construct_query_bind, pure_bind]; exact hFinW 0 sn hP.2 _)
    (fun f' sn gq _ ⟨hFLe, hI⟩ hqP hgqFit => by
      obtain ⟨hHS, _, hQS⟩ := S.hStep o f' sn hI gq hgqFit hqP
      refine ⟨_, by simp only [F, CE, ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc],
        hybCoinTopLiftWords w ℓ qWordsMax _ hbS (hybStepExtra_le hFLe (by omega) hqMax) hQS, fun p hp => ?_⟩
      obtain ⟨hL, hS, hI'⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHS p (support_restrictAnsAt_liftCoin_hyb _ hp)
      exact ⟨shortAnsAt_of_pair_encode_append hL hS, by omega, hI'⟩)
    _ qP_sub wEx_sub (qFuel, p₀.2) ⟨le_rfl, hInv₀⟩ ((sub o).hShort ()) hSubW

theorem hybCoin2_chainWords_restrictAnsAt {w ℓ : ℕ} {ιG ιT : Type}
    {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {qWordsMax : ℕ} {ansG_in : G_in.Domain → ℕ} {n_in nAns_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A slotWords : ℕ} {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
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
    (hSubW : AmbPrimWords (hybChainOfSum w ℓ Pt G_in) (ansBudgetSum (hybS0CapBudget w ℓ) ansG_in) w qWordsMax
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
  let CE := hybCoinTopEnv w ℓ Pt; let bS₀ := hybS0CapBudget (Pt := Pt) w ℓ
  have hFinW : ∀ sn, InvFin o sn → ∀ b,
      AmbPrimWords (hybChainOfId w ℓ Pt) bS₀ w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) bS₀)
          (CE.liftCoin (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R.finishP R.tFin
            sn (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>= fun (o, _) => pure (ws.cOut.decodeOut o)))
        Q_fin.qPrim Q_fin.wPrimExtra := fun sn hIF b => by
    rw [S.hAOutEnc b, S.hIn2Enc, List.append_nil]
    exact ambPrimWords_bind_pure _ (hybCoinTopLiftWords w ℓ qWordsMax _ hbF (by omega)
      (S.hFin o sn hIF b).2.2) (fun p => ws.cOut.decodeOut p.1)
  have hCDFinW : ∀ fuel₁ sn, InvPre o fuel₁ sn → ∀ b,
      AmbPrimWords (hybChainOfId w ℓ Pt) bS₀ w qWordsMax
        (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt) bS₀)
          ((CE.liftCoin (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R.chDoneP R.tCD
              sn (ws.cAOut.encode b)) >>= fun p => pure (ws.cCh.decodeOut p.1, .done b p.2)) >>=
            ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂))
        (Q_cd.qPrim + Q_fin.qPrim) (Q_cd.wPrimExtra + Q_fin.wPrimExtra) := by
    intro fuel₁ sn hIP b; obtain ⟨hHC, _, hQC⟩ := S.hCD o fuel₁ sn hIP b
    rw [← S.hAOutEnc b] at hHC hQC; rw [bind_assoc, simulateQ_bind]
    refine ambPrimWords_bind_add (hybCoinTopLiftWords w ℓ qWordsMax _ hbC (by omega) hQC) fun p hp => ?_
    simp only [pure_bind, ambCoinEval2Cont]
    exact hFinW p.2 (support_restrictAnsAt_evalRAMPhase_of_halts hHC p (support_restrictAnsAt_liftCoin_hyb _ hp)) b
  let FPost (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (st : ℕ × RAMSnapshot R.r) :=
    ambCoinHandleLoop CE.liftCoin w RAMMacros.none R.handlePostP (stepFuel w R.tPost R.tPostK ws.game)
      ws.game ws.cAOut oa st.1 st.2 >>= fun (b, sn) =>
      CE.liftCoin (evalRAMPhase (spec := sessPrimSpec ℓ Pt) w RAMMacros.none R.finishP R.tFin
        sn (ws.cAOut.encode b ++ ws.cIn₂.encode ())) >>= fun (o, _) => pure (ws.cOut.decodeOut o)
  have hPostLoop := hybHandleLoop_chainWords (hybOutEmb_id w ℓ)
    (qStep := Q_post.qPrim) (wStep := Q_post.wPrimExtra) (qFin := Q_fin.qPrim) (wFin := Q_fin.wPrimExtra)
    FPost (fun st => st.1 ≤ qFuel₂ ∧ InvPost o st.1 st.2) ws.game.decR
    (fun ⟨f₂, sn⟩ b ⟨_, hI⟩ => by
      simp only [FPost, ambCoinHandleLoop, OracleComp.construct_pure, pure_bind]; exact hFinW sn (S.hPostFin o f₂ sn hI) b)
    (fun _ _ _ => by simp only [FPost, ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun _ _ _ => by simp only [FPost, ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc])
    (fun sn _ _ ⟨_, hI⟩ => by
      simp only [FPost, ambCoinHandleLoop, OracleComp.construct_query_bind, pure_bind]; exact hFinW sn (S.hPostFin o 0 sn hI) _)
    (fun f₂' sn gq _ ⟨hFLe, hIP⟩ hqP hgqFit => by
      obtain ⟨hHP, _, hQP0⟩ := S.hPost o f₂' sn hIP gq hgqFit hqP
      refine ⟨_, by simp only [FPost, CE, ambCoinHandleLoop, OracleComp.construct_query_bind, bind_assoc],
        hybCoinTopLiftWords w ℓ qWordsMax _ hbPo (hybStepExtra_le hFLe (by omega) hqMax) hQP0, fun p hp => ?_⟩
      obtain ⟨hL, hS, hI'⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHP p (support_restrictAnsAt_liftCoin_hyb _ hp)
      exact ⟨shortAnsAt_of_pair_encode_append hL hS, by omega, hI'⟩)
  let FPre (oa : OracleComp (unifSpec + (HybS0 w ℓ Pt + G_in)) Bool) (st : ℕ × RAMSnapshot R.r) :=
    ambCoinStage1Loop CE.liftCoin w RAMMacros.none R.handlePreP (stepFuel w R.tPre R.tPreK ws.game)
      R.chDoneP R.tCD ws.game ws.cCh ws.cAOut oa st.1 st.2 >>=
      ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂
  obtain ⟨hHI, _, hQI⟩ := S.hInit o rc
  dsimp only [ambCoinEval2]; rw [simulateQ_bind]
  refine ambPrimWords_bind_add_mono
    (q₂ := qP_sub + (qFuel₁ * Q_pre.qPrim + (Q_res.qPrim + qFuel₂ * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)))
    (w₂ := wEx_sub + (qFuel₁ * Q_pre.wPrimExtra + (Q_res.wPrimExtra + qFuel₂ * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)))
    (hybCoinTopLiftWords w ℓ qWordsMax _ hbI (by omega) hQI) (fun p₀ hp₀ => ?_) (by omega) (by omega)
  have hInv₀ := support_restrictAnsAt_evalRAMPhase_of_halts hHI p₀ (support_restrictAnsAt_liftCoin_hyb _ hp₀)
  exact hybPreLoop_chainWords (hybOutEmb_id w ℓ)
    (qPre := Q_pre.qPrim) (wPre := Q_pre.wPrimExtra)
    (qTail := Q_res.qPrim + qFuel₂ * Q_post.qPrim + Q_cd.qPrim + Q_fin.qPrim)
    (wTail := Q_res.wPrimExtra + qFuel₂ * Q_post.wPrimExtra + Q_cd.wPrimExtra + Q_fin.wPrimExtra)
    FPre (fun st => st.1 ≤ qFuel₁ ∧ InvPre o st.1 st.2) ws.game.decR
    (fun ⟨f₁, sn⟩ b ⟨_, hI⟩ => by
      simp only [FPre, ambCoinStage1Loop, OracleComp.construct_pure]
      exact ambPrimWords_mono (by omega) (by omega) (hCDFinW f₁ sn hI b))
    (fun _ _ _ => by simp only [FPre, ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc])
    (fun _ _ _ => by simp only [FPre, ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc])
    (fun sn _ _ ⟨_, hI⟩ => by
      simp only [FPre, ambCoinStage1Loop, OracleComp.construct_query_bind]
      exact ambPrimWords_mono (by omega) (by omega) (hCDFinW 0 sn hI _))
    (fun f₁' sn gq mx q_rem w_rem ⟨hFLe, hIPre⟩ hqP hgqFit hShN hAWN => by
      obtain ⟨hHPre, _, hQPre⟩ := S.hPre o f₁' sn hIPre gq hgqFit hqP
      refine ⟨_, fun tl sn' => (pure (ws.cCh.decodeOut tl, .paused (.inr gq) sn' mx) >>=
          ambCoinEval2Cont R CE.liftCoin w RAMMacros.none ws qFuel₂),
        by simp only [FPre, ambCoinStage1Loop, OracleComp.construct_query_bind, bind_assoc]
           congr 1; funext ⟨o, s'⟩; cases o with | nil => rfl | cons hd _ => cases hd <;> rfl,
        hybCoinTopLiftWords w ℓ qWordsMax _ hbPr (hybStepExtra_le hFLe (by omega) hqMax) hQPre, fun ⟨o, s'⟩ hp => ?_⟩
      have hPostP := support_restrictAnsAt_evalRAMPhase_of_halts hHPre (o, s') (support_restrictAnsAt_liftCoin_hyb _ hp)
      rcases o with _ | ⟨hd, tl⟩
      · obtain ⟨hL, hS, hI'⟩ := hPostP; exact ⟨shortAnsAt_of_pair_encode_append hL (by simpa using hS), by omega, hI'⟩
      · cases hd
        · obtain ⟨hL, hS, hI'⟩ := hPostP; exact ⟨shortAnsAt_of_pair_encode_append hL hS, by omega, hI'⟩
        · obtain ⟨hHRes, _, hQRes⟩ := hPostP; dsimp only at hHRes hQRes
          simp only [pure_bind, ambCoinEval2Cont]; rw [simulateQ_bind]
          exact ambPrimWords_bind_add_mono
            (q₂ := q_rem + (qFuel₂ * Q_post.qPrim + Q_fin.qPrim))
            (w₂ := w_rem + (qFuel₂ * Q_post.wPrimExtra + Q_fin.wPrimExtra))
            (hybCoinTopLiftWords w ℓ qWordsMax _ hbR (by omega) hQRes)
            (fun pr hpr => by
              obtain ⟨hL, hS, hIPost₁⟩ := support_restrictAnsAt_evalRAMPhase_of_halts hHRes pr (support_restrictAnsAt_liftCoin_hyb _ hpr)
              have hShA := shortAnsAt_of_pair_encode_append hL hS
              exact hPostLoop (mx _) q_rem w_rem (qFuel₂, pr.2) ⟨le_rfl, hIPost₁⟩ (hShN _ hShA) (hAWN _ hShA))
            (by omega) (by omega))
    _ qP_sub wEx_sub (qFuel₁, p₀.2) ⟨le_rfl, hInv₀⟩ ((sub o).hShort ()) hSubW

theorem hybChainWords_capInrChal {w ℓ : ℕ} {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ} {qWordsMax qP wEx : ℕ}
    (q_chal : ℕ) (X : OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Bool)
    (h : AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      w qWordsMax (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) X) qP wEx) :
    AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      w qWordsMax (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf)
        (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (capInrChal q_chal X)) qP wEx := by
  induction X using OracleComp.inductionOn generalizing q_chal qP wEx with
  | pure _ => simp [capInrChal, AmbPrimWords]
  | query_bind q _ ih =>
      rcases q with u | ((hmpq | spq) | wq)
      · rw [simQ_restrict_inl_bind] at h; simp only [capInrChal, OracleComp.construct_query_bind]
        rw [simQ_restrict_inl_bind]; simp only [AmbPrimWords, OracleComp.construct_query_bind] at h ⊢; exact fun r => ih r q_chal (h r)
      · rw [simQ_restrict_inr_bind] at h; simp only [capInrChal, OracleComp.construct_query_bind]
        rw [simQ_restrict_inr_bind]; simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum] at h ⊢; exact fun a => ih a.1 q_chal (h a)
      · rw [simQ_restrict_inr_bind] at h; simp only [capInrChal, OracleComp.construct_query_bind]
        rw [simQ_restrict_inr_bind]; simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum] at h ⊢
        exact ⟨h.1, h.2.1, h.2.2.1, fun a => ih a.1 q_chal (h.2.2.2 a)⟩
      · cases q_chal with
        | zero => simp [capInrChal, AmbPrimWords]
        | succ q' =>
            rw [simQ_restrict_inr_bind] at h; simp only [capInrChal, OracleComp.construct_query_bind]
            rw [simQ_restrict_inr_bind]; simp only [AmbPrimWords, OracleComp.construct_query_bind, hybChainOfSum] at h ⊢; exact fun a => ih a.1 q' (h a)

theorem isQueryBoundP_capInrChal_hyb {w ℓ : ℕ} {ιW : Type} {W_leaf : OracleSpec.{0, 0} ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ} {qPref : ℕ}
    (q_chal : ℕ) (X : OracleComp (unifSpec + (HybS0 w ℓ Pt + W_leaf)) Bool)
    (hPref : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) X)
      (fun q => liftPred (fun d : (HybS0 w ℓ Pt + W_leaf).Domain =>
        match d with | .inl (.inl _) => true | _ => false) q = true) qPref) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (capInrChal q_chal X))
      (fun q => liftPred (fun d : (HybS0 w ℓ Pt + W_leaf).Domain =>
        match d with | .inl (.inl _) => true | _ => false) q = true) qPref ∧
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := HybS0 w ℓ Pt + W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) (capInrChal q_chal X))
      (fun q => liftPred (clsPredTwoSum 1) q = true) q_chal := by
  induction X using OracleComp.inductionOn generalizing q_chal qPref with
  | pure _ =>
      simp only [capInrChal, OracleComp.construct_pure, simulateQ_pure]
      exact ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩
  | query_bind q _ ih =>
      rcases q with u | ((hmpq | spq) | wq)
      · rw [simQ_restrict_inl_bind, isQueryBoundP_query_bind_iff] at hPref
        simp only [capInrChal, OracleComp.construct_query_bind]
        rw [simQ_restrict_inl_bind, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
        refine ⟨⟨Or.inl (by simp [liftPred]), fun r => ?_⟩, ⟨Or.inl (by simp [liftPred]), fun r => ?_⟩⟩ <;>
          (have hr := hPref.2 r; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hr ⊢)
        · exact (ih r q_chal hr).1
        · exact (ih r q_chal hr).2
      · rw [simQ_restrict_inr_bind, isQueryBoundP_query_bind_iff] at hPref
        simp only [capInrChal, OracleComp.construct_query_bind]
        rw [simQ_restrict_inr_bind, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
        have hPos : 0 < qPref := hPref.1.resolve_left (by simp [liftPred])
        have hC1 : liftPred (clsPredTwoSum 1) (.inr (.inl (.inl hmpq) : (HybS0 w ℓ Pt + W_leaf).Domain)) = false := rfl
        refine ⟨⟨Or.inr hPos, fun a => ?_⟩, ⟨Or.inl (by simp [hC1]), fun a => ?_⟩⟩ <;>
          (have ha := hPref.2 a; simp only [liftPred, ↓reduceIte] at ha)
        · simp only [liftPred, ↓reduceIte]; exact (ih a.1 q_chal ha).1
        · simp only [hC1, Bool.false_eq_true, ↓reduceIte]; exact (ih a.1 q_chal ha).2
      · rw [simQ_restrict_inr_bind, isQueryBoundP_query_bind_iff] at hPref
        simp only [capInrChal, OracleComp.construct_query_bind]
        rw [simQ_restrict_inr_bind, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
        have hC1 : liftPred (clsPredTwoSum 1) (.inr (.inl (.inr spq) : (HybS0 w ℓ Pt + W_leaf).Domain)) = false := rfl
        refine ⟨⟨Or.inl (by simp [liftPred]), fun a => ?_⟩, ⟨Or.inl (by simp [hC1]), fun a => ?_⟩⟩ <;>
          (have ha := hPref.2 a; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at ha)
        · simp only [liftPred, Bool.false_eq_true, ↓reduceIte]; exact (ih a.1 q_chal ha).1
        · simp only [hC1, Bool.false_eq_true, ↓reduceIte]; exact (ih a.1 q_chal ha).2
      · cases q_chal with
        | zero =>
            simp only [capInrChal, OracleComp.construct_query_bind, simulateQ_pure]
            exact ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩
        | succ q' =>
            rw [simQ_restrict_inr_bind, isQueryBoundP_query_bind_iff] at hPref
            simp only [capInrChal, OracleComp.construct_query_bind]
            rw [simQ_restrict_inr_bind, isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
            have hC1 : liftPred (clsPredTwoSum 1) (.inr (.inr wq : (HybS0 w ℓ Pt + W_leaf).Domain)) = true := rfl
            refine ⟨⟨Or.inl (by simp [liftPred]), fun a => ?_⟩, ⟨Or.inr (Nat.succ_pos q'), fun a => ?_⟩⟩ <;>
              (have ha := hPref.2 a; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at ha)
            · simp only [liftPred, Bool.false_eq_true, ↓reduceIte]; exact (ih a.1 q' ha).1
            · simp only [hC1, ↓reduceIte, Nat.add_sub_cancel]; exact (ih a.1 q' ha).2

private theorem guardStepCost_le_words {ι : Type} {S : OracleSpec.{0, 0} ι} [BitCodec S.Domain]
    {w qWordsMax L : ℕ} (hw : 0 < w) (isScanned : S.Domain → Bool) (q : S.Domain)
    (hLen : (BitCodec.encode q).length ≤ L + 2) (hqw : wordsFor w (L + 1) ≤ qWordsMax) :
    (BitCodec.encode q).length ≤ w * (qWordsMax + 1) ∧
    5 + guardStepCost isScanned w q ≤ 2895 + 3 * (2 * wordsFor w (L + 1) - 514) := by
  have hWf2 : wordsFor w (BitCodec.encode q).length ≤ wordsFor w (L + 1) + 1 := by
    refine le_trans (wordsFor_mono w hLen) ?_
    unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
    calc (L + 2 + w - 1) / w ≤ ((L + 1 + w - 1) + w) / w := Nat.div_le_div_right (by omega)
      _ = (L + 1 + w - 1) / w + 1 := Nat.add_div_right _ hw
  have hMul : (BitCodec.encode q).length ≤ w * (qWordsMax + 1) := by
    have hK : wordsFor w (BitCodec.encode q).length ≤ qWordsMax + 1 := by omega
    unfold wordsFor at hK; simp only [show ¬ w = 0 by omega, ↓reduceIte] at hK
    have := Nat.div_add_mod ((BitCodec.encode q).length + w - 1) w
    have := Nat.mod_lt ((BitCodec.encode q).length + w - 1) hw
    have := Nat.mul_le_mul_left w hK; omega
  refine ⟨hMul, ?_⟩; unfold guardStepCost; split_ifs <;> omega

private theorem hybCompGuardBudget_of_chain_pref_chal_gen {ι₀ ι₁ ιP : Type}
    {spec₀ : OracleSpec.{0, 0} ι₀} {spec₁ : OracleSpec.{0, 0} ι₁} {Prim : OracleSpec.{0, 0} ιP}
    [BitCodec spec₀.Domain] [BitCodec (Σ q : spec₀.Domain, spec₀.Range q)]
    [BitCodec spec₁.Domain] [BitCodec (Σ q : spec₁.Domain, spec₁.Range q)] [BitCodec Prim.Domain]
    {bCap₀ : spec₀.Domain → ℕ} {bCap₁ bHead₁ : spec₁.Domain → ℕ}
    {w qWordsMax qP wEx qPref qChal : ℕ} {mode : CapMode} {clsPred₁ : Fin 4 → spec₁.Domain → Bool}
    (M : HybTargetMap spec₀ spec₁ bCap₀ bCap₁ bHead₁ w mode clsPred₁)
    (isScanned : spec₁.Domain → Bool) (hw : 64 ≤ w)
    (s0Of : spec₀.Domain → Option Prim.Domain) (prefP chalP : spec₀.Domain → Bool)
    (hPrefSpec : ∀ d, M.isPref d = true → prefP d = true ∧ chalP d = false ∧ s0Of d = none)
    (hChainSpec : ∀ d, M.isPref d = false → clsPred₁ 0 (M.mapQ d) = true →
      prefP d = false ∧ chalP d = false ∧
        ∃ p, s0Of d = some p ∧ (BitCodec.encode (M.mapQ d)).length ≤ (BitCodec.encode p).length + 2)
    (hChalSpec : ∀ d, M.isPref d = false → clsPred₁ 0 (M.mapQ d) = false →
      prefP d = false ∧ chalP d = true ∧ s0Of d = none)
    {α : Type} {t : OracleComp (unifSpec + specAnsAt spec₀ bCap₀) α}
    (hChain : AmbPrimWords s0Of bCap₀ w qWordsMax t qP wEx)
    (hPref : IsQueryBoundP t (fun q => liftPred prefP q = true) qPref)
    (hChal : IsQueryBoundP t (fun q => liftPred chalP q = true) qChal) :
    HybCompGuardBudget M isScanned (w * (qWordsMax + 1)) t
      (18 * qPref + 2895 * qP + 3 * wEx + 4 * qChal) := by
  have hw0 : 0 < w := by omega
  induction t using OracleComp.inductionOn generalizing qP wEx qPref qChal with
  | pure _ => trivial
  | query_bind q _ ih =>
      simp only [AmbPrimWords, HybCompGuardBudget, OracleComp.construct_query_bind] at hChain ⊢
      rw [isQueryBoundP_query_bind_iff] at hPref hChal
      rcases q with _ | d
      · intro v
        have hpv := hPref.2 v; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hpv
        have hcv := hChal.2 v; simp only [liftPred, Bool.false_eq_true, ↓reduceIte] at hcv
        exact ih v (hChain v) hpv hcv
      · dsimp only at hChain ⊢
        by_cases hIsP : M.isPref d = true
        · obtain ⟨hP, hC, hS⟩ := hPrefSpec d hIsP
          simp only [hIsP, ↓reduceIte]; simp only [hS] at hChain
          have hPos : 0 < qPref := hPref.1.resolve_left (by simp [liftPred, hP])
          refine ⟨by omega, fun a => ?_⟩
          have hpa := hPref.2 a; simp only [liftPred, hP, ↓reduceIte] at hpa
          have hca := hChal.2 a; simp only [liftPred, hC, Bool.false_eq_true, ↓reduceIte] at hca
          exact hybCompGuardBudget_mono (by omega) (ih a (hChain a) hpa hca)
        · have hIsPF : M.isPref d = false := Bool.eq_false_iff.2 hIsP
          simp only [hIsPF, Bool.false_eq_true, ↓reduceIte]
          by_cases hCls0 : clsPred₁ 0 (M.mapQ d) = true
          · obtain ⟨hP, hC, p, hS, hEnc⟩ := hChainSpec d hIsPF hCls0
            simp only [hCls0, ↓reduceIte]; simp only [hS] at hChain
            obtain ⟨hq0, hqw, h2qw, hCont⟩ := hChain
            obtain ⟨hQLen, hStepLe⟩ := guardStepCost_le_words hw0 isScanned _ hEnc hqw
            refine ⟨hQLen, by omega, fun a => ?_⟩
            have hpa := hPref.2 a; simp only [liftPred, hP, Bool.false_eq_true, ↓reduceIte] at hpa
            have hca := hChal.2 a; simp only [liftPred, hC, Bool.false_eq_true, ↓reduceIte] at hca
            exact hybCompGuardBudget_mono (by omega) (ih a (hCont a) hpa hca)
          · have hClsF : clsPred₁ 0 (M.mapQ d) = false := Bool.eq_false_iff.2 hCls0
            obtain ⟨hP, hC, hS⟩ := hChalSpec d hIsPF hClsF
            simp only [hClsF, Bool.false_eq_true, ↓reduceIte]; simp only [hS] at hChain
            have hPos : 0 < qChal := hChal.1.resolve_left (by simp [liftPred, hC])
            refine ⟨by omega, fun a => ?_⟩
            have hpa := hPref.2 a; simp only [liftPred, hP, Bool.false_eq_true, ↓reduceIte] at hpa
            have hca := hChal.2 a; simp only [liftPred, hC, ↓reduceIte] at hca
            exact hybCompGuardBudget_mono (by omega) (ih a (hChain a) hpa hca)

theorem hybCompGuardBudget_of_chain_pref_chal_adv {w ℓ qWordsMax qP wEx qPref qChal : ℕ}
    {ιW : Type} (W_leaf : OracleSpec.{0, 0} ιW)
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    (bChal : W_leaf.Domain → ℕ) (isScanned : (MPrimGA ℓ Pt + W_leaf).Domain → Bool)
    (hw : 64 ≤ w) {α : Type}
    {t : OracleComp (unifSpec + specAnsAt (HybS0 w ℓ Pt + W_leaf)
      (ansBudgetSum (hybS0CapBudget w ℓ) bChal)) α}
    (hChain : AmbPrimWords (hybChainOfSum w ℓ Pt W_leaf) (ansBudgetSum (hybS0CapBudget w ℓ) bChal)
      w qWordsMax t qP wEx)
    (hPref : IsQueryBoundP t (fun q => liftPred (fun d : (HybS0 w ℓ Pt + W_leaf).Domain =>
      match d with | .inl (.inl _) => true | _ => false) q = true) qPref)
    (hChal : IsQueryBoundP t (fun q => liftPred (clsPredTwoSum 1) q = true) qChal) :
    HybCompGuardBudget (hybTargetMap_adv W_leaf bChal w ℓ hw) isScanned (w * (qWordsMax + 1)) t
      (18 * qPref + 2895 * qP + 3 * wEx + 4 * qChal) :=
  hybCompGuardBudget_of_chain_pref_chal_gen (hybTargetMap_adv W_leaf bChal w ℓ hw) isScanned hw
    (hybChainOfSum w ℓ Pt W_leaf)
    (fun d => match d with | .inl (.inl _) => true | _ => false) (clsPredTwoSum 1)
    (fun d h => by rcases d with (_ | _) | _ <;> simp [hybTargetMap_adv, hybChainOfSum, clsPredTwoSum] at h ⊢)
    (fun d h1 h2 => by
      rcases d with (_ | spq) | _
      · simp [hybTargetMap_adv] at h1
      · exact ⟨rfl, rfl, spq, rfl, by change (false :: true :: BitCodec.encode spq).length ≤ _; simp⟩
      · simp [hybTargetMap_adv, clsPredTwoSum] at h2)
    (fun d h1 h2 => by
      rcases d with (_ | _) | _
      · simp [hybTargetMap_adv] at h1
      · simp [hybTargetMap_adv, clsPredTwoSum] at h2
      · exact ⟨rfl, rfl, rfl⟩)
    hChain hPref hChal

theorem hybCompGuardBudget_of_chain_pref_coin {w ℓ qWordsMax qP wEx qPref : ℕ}
    (isScanned : (MPrimGA ℓ Pt).Domain → Bool) (hw : 64 ≤ w) {α : Type}
    {t : OracleComp (unifSpec + specAnsAt (HybS0 w ℓ Pt) (hybS0CapBudget w ℓ)) α}
    (hChain : AmbPrimWords (hybChainOfId w ℓ Pt) (hybS0CapBudget w ℓ) w qWordsMax t qP wEx)
    (hPref : IsQueryBoundP t (fun q => liftPred (fun d : (HybS0 w ℓ Pt).Domain =>
      match d with | .inl _ => true | _ => false) q = true) qPref) :
    HybCompGuardBudget (hybTargetMap_coin w ℓ hw) isScanned (w * (qWordsMax + 1)) t
      (18 * qPref + 2895 * qP + 3 * wEx) := by
  have hChal0 : IsQueryBoundP t (fun q => liftPred (fun _ : (HybS0 w ℓ Pt).Domain => false) q = true) 0 := by
    clear hChain hPref
    induction t using OracleComp.inductionOn with
    | pure _ => exact isQueryBoundP_pure _ _ _
    | query_bind q _ ih =>
        rw [isQueryBoundP_query_bind_iff]
        have hF : liftPred (fun _ : (HybS0 w ℓ Pt).Domain => false) q = false := by rcases q with _ | _ <;> rfl
        exact ⟨Or.inl (by simp [hF]), fun r => by simp only [hF, Bool.false_eq_true, ↓reduceIte]; exact ih r⟩
  simpa only [Nat.mul_zero, Nat.add_zero] using
    hybCompGuardBudget_of_chain_pref_chal_gen (hybTargetMap_coin w ℓ hw) isScanned hw
      (hybChainOfId w ℓ Pt) (fun d => match d with | .inl _ => true | _ => false) (fun _ => false)
      (fun d h => by rcases d with _ | _ <;> simp [hybTargetMap_coin, hybChainOfId] at h ⊢)
      (fun d h1 h2 => by
        rcases d with _ | spq
        · simp [hybTargetMap_coin] at h1
        · exact ⟨rfl, rfl, spq, rfl, by change (true :: BitCodec.encode spq).length ≤ _; simp⟩)
      (fun d _ h2 => by cases h2)
      hChain hPref hChal0

end ChainWords
end HybGuardBudgetAndWords

end Computational.Proofs.WordRAM.Form1.FlatLink.HybGuardBase
