/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec -- proof-setup: allow-public-import FlatCliCtx, flatCliDfltCtx, flatCliDispR1, flatR1QBufOK appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import flatRShift, fc*, embFlatR1, embFlatR2, fAAdv, relocCallUnit2ALen, relocPhaseBitsTight, relocTransducer1BitsTight appear in public definitions and signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets -- proof-setup: allow-public-import flatAdvQBridgeCode, flatAdvQRetCode, flatAdvHaltCode, flatPreExitCode, flatR1GameQCode, flatR1GameRetCode appear in public code definitions
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel -- proof-setup: allow-public-import advUnitLenF, flatLiftStage1ToOut appear in public definitions and signatures
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Flat Bank-`0..3` CLI 2-Stage Prologue Stage-1 Code & Abstract Engines (`FlatSessionPrologueCli1A`)

Part 1A of the flat Bank-`0..3` 2-stage CLI prologue (`A → R₁ → R₂ → Session`):
* `flatCliProlCode`, `flatCliProlLen`, `flatCliProlRetTargets`, `flatCliProlCode_progAllowed`,
  and tight `< immCapC` bit bound `flatCliProlCode_instrBits_le`.
* Stage-1 abstract computations `flatCliStage1R1Run`, `flatCliStage1FinRun`,
  `flatCliStage1AdvLoop`, `flatCliStage1Raw`, and `flatCliStage1Comp`.
* `flatCliDispR1_ge_*` and `decode_flatR1QBufOK`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A

open OracleComp OracleSpec
open CryptoVerification.E2E.Abstract (MPrimGA SessGA)
open CryptoVerification.E2E.RAM (PrefixCtx)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg RAMInstr
  RAMMacros RAMProgram RAMSnapshot TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec
  decodeOrDefault evalRAMPhase packBits ramInstrBits ramLoad ramStepWithin stepFuel unpackWords
  wordsFor)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (isProtectedCapReg linkRegs
  not_isProtectedCapReg_fA not_isProtectedCapReg_fR regALen regAOut regAPtr regOne regRetIdx
  regSrcB regTmp1 regTmp2 regZero)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed advDispBasePC
  advDispFuel advQuerySitesAux compileAdvUnit progAllowed_append progAllowed_nil zeroWordsCode
  zeroWordsCode_length zeroWordsCode_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerCompose (idxTableCode idxTableCode_length
  idxTableCode_progAllowed regHubCaller)
open Computational.Proofs.WordRAM.Link.BankedChainLink (regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom InstrSmallC ProgSmallC bankSz
  ctxSlotAddr hrChain idxTableCode_progSmallC immCapC rChain ramInstrBits_sum_le_of_progSmallC
  regSmall_fR_chain slotBase zeroWordsCode_progSmallC)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (relocCallDispPC2)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (compileAdvUnit_instrSum_le_shifted
  fAShift relocPhaseBitsTight relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (embFlatR1 embFlatR2
  fAAdv fcBank1 fcBank2 fcBit1 fcBit2 fcFuel1A fcFuel1P fcFuel2P fcHybOwner fcPaused fcR1SavePh
  fcR2SavePh flatCtrl flatExtractCtx768Code flatExtractCtx768Code_length flatExtractCtx768Code_progAllowed
  flatExtractCtx768Code_progSmallC flatHybCallCode flatHybCallCode_length
  flatHybCallCode_progAllowed flatHybCallCode_progSmallC flatLoadEmptyCode
  flatLoadEmptyCode_length flatLoadEmptyCode_progAllowed flatLoadEmptyCode_progSmallC
  flatProlPreCode flatProlPreCode_length flatProlPreCode_progAllowed flatProlPreCode_progSmallC
  flatRShift flatRShift_off_lt not_isProtectedCapReg_embFlatR1 not_isProtectedCapReg_embFlatR2
  not_isProtectedCapReg_flatCtrl regSmall_embFlatR1 regSmall_embFlatR2 regSmall_flatCtrl
  relocCallUnit2A relocCallUnit2ALen relocCallUnit2A_instrSum_le_sites_immCapC
  relocCallUnit2A_length relocQNextCfg)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatAdvHaltCode
  flatAdvHaltCode_length flatAdvHaltCode_progAllowed flatAdvHaltCode_progSmallC flatAdvQBridgeCode
  flatAdvQBridgeCode_length flatAdvQBridgeCode_progAllowed flatAdvQBridgeCode_progSmallC
  flatAdvQRetCode flatAdvQRetCode_length flatAdvQRetCode_progAllowed flatAdvQRetCode_progSmallC
  flatPreExitCode flatPreExitCode_length flatPreExitCode_progAllowed flatPreExitCode_progSmallC
  flatR1GameQCode flatR1GameQCode_length flatR1GameQCode_progAllowed flatR1GameQCode_progSmallC
  flatR1GameRetCode flatR1GameRetCode_length flatR1GameRetCode_progAllowed
  flatR1GameRetCode_progSmallC)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (advUnitLenF
  compileAdvUnit_length_eq_advUnitLenF compileAdvUnit_progAllowed_bounded flatLiftStage1ToOut
  relocCallUnit2A_progAllowed_bounded zeroPrefixCtx)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCliSpec (FlatCliCtx
  flatCliDfltCtx flatCliDispR1 flatR1QBufOK)

/-! ## §1. Stage-1 Code Layout (`flatCliProlCode`), `ProgAllowed`, & Tight Bit Bound -/

section CliStage1Code

theorem progAllowed_flatten {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop}
    (ls : List (RAMProgram r)) (h : ∀ p ∈ ls, ProgAllowed regOK tgtOK p) :
    ProgAllowed regOK tgtOK ls.flatten := by
  induction ls with
  | nil => exact progAllowed_nil regOK tgtOK
  | cons hd tl ih =>
      exact progAllowed_append (h hd (List.mem_cons_self ..))
        (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem ramInstrBits_sum_flatten {r : ℕ} (ls : List (RAMProgram r)) :
    (ls.flatten.map ramInstrBits).sum = (ls.map fun p => (p.map ramInstrBits).sum).sum := by
  induction ls with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.flatten_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, ih]

theorem sum_le_sum_of_forall₂ {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys) :
    xs.sum ≤ ys.sum := by
  induction h with
  | nil => exact le_rfl
  | cons hab _ ih => exact Nat.add_le_add hab ih

theorem f2_map_cons {α : Type} {f : α → ℕ} {a : α} {as : List α} {y : ℕ} {ys : List ℕ}
    (h1 : f a ≤ y) (h2 : List.Forall₂ (· ≤ ·) (as.map f) ys) :
    List.Forall₂ (· ≤ ·) ((a :: as).map f) (y :: ys) := List.Forall₂.cons h1 h2

/-- Cumulative start PCs of a contiguous program block sequence (`cumPC b ds`). -/
@[expose] def cumPC (b : ℕ) : List ℕ → List ℕ
  | [] => [b]
  | d :: ds => b :: cumPC (b + d) ds

/-- Zero-`omega` monotonic bounds for every PC in `cumPC b ds`. -/
theorem cumPC_bounds (b : ℕ) (ds : List ℕ) :
    ∀ x ∈ cumPC b ds, b ≤ x ∧ x ≤ b + ds.sum := by
  induction ds generalizing b with
  | nil => simp [cumPC]
  | cons d ds ih =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ⟨le_rfl, Nat.le_add_right _ _⟩
      · obtain ⟨h1, h2⟩ := ih (b + d) x hx'
        exact ⟨le_trans (Nat.le_add_right _ _) h1, by simpa [List.sum_cons, Nat.add_assoc] using h2⟩

theorem advDispBasePC_bounds {r_A : ℕ} (p_A : RAMProgram r_A) (b : ℕ) :
    b ≤ advDispBasePC b p_A ∧ advDispBasePC b p_A ≤ b + advUnitLenF p_A := by
  have h1 := compileAdvUnit_length_eq_advUnitLenF p_A b 0 0 0
  unfold compileAdvUnit at h1
  simp only [List.length_append,
    Computational.Proofs.WordRAM.Link.TransducerLink2.compileAdvBodyAux_length,
    Computational.Proofs.WordRAM.Link.TransducerLink2.compileQueryStubsAux_length,
    Computational.Proofs.WordRAM.Link.TransducerLink2.compileHaltStubs_length] at h1
  unfold advDispBasePC; omega

/-- Exact PC-independent instruction count of `flatCliProlCode`. -/
@[expose] def flatCliProlLen {r_A : ℕ} (saveTopSlot28 : Bool) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) : ℕ :=
  (if saveTopSlot28 then 17 else 0) +
    relocCallUnit2ALen R₂.initP + relocCallUnit2ALen R₁.initP + advUnitLenF p_A +
    relocCallUnit2ALen R₁.handleP + relocCallUnit2ALen R₁.finishP +
    relocCallUnit2ALen R₂.chDoneP + relocCallUnit2ALen R₂.handlePreP + 479

/-- Single `PrimHub` return target of `flatCliProlCode` (shared by `R₁` and `R₂`). -/
@[expose] def flatCliProlRetTargets {r_A : ℕ} (saveTopSlot28 : Bool) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) (basePC : ℕ) : List ℕ :=
  let preLen := if saveTopSlot28 then 17 else 0
  let primCallPC := basePC + preLen +
    relocCallUnit2ALen R₂.initP + relocCallUnit2ALen R₁.initP + advUnitLenF p_A +
    relocCallUnit2ALen R₁.handleP + relocCallUnit2ALen R₁.finishP +
    relocCallUnit2ALen R₂.chDoneP + relocCallUnit2ALen R₂.handlePreP + 395
  [primCallPC + 1 + 34]

/-- Stage-1 flat Bank-`0..3` CLI 2-stage prologue program (`A → R₁ → R₂`). -/
@[expose] def flatCliProlCode {r_A : ℕ}
    (w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase : ℕ) (saveTopSlot28 isCoin : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC nextPC afterDPC faultPC : ℕ) :
    RAMProgram (linkRegs rChain (flatRShift + r_A)) :=
  let preLen := if saveTopSlot28 then 17 else 0
  let setupPC := basePC + preLen
  let loadR2InitPC := setupPC + 8
  let uR2InitPC := loadR2InitPC + 2
  let loadR1InitPC := uR2InitPC + relocCallUnit2ALen R₂.initP
  let uR1InitPC := loadR1InitPC + 2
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
  let uR2CDPC := r1HaltPC + 12
  let extractCtxPC := uR2CDPC + relocCallUnit2ALen R₂.chDoneP
  let jmpNextPC := extractCtxPC + 26
  let abortStage1PC := jmpNextPC + 1
  let r1QRouterPC := abortStage1PC + 8
  let uR2PrePC := r1QRouterPC + 87
  let preAbortChkPC := uR2PrePC + relocCallUnit2ALen R₂.handlePreP
  let preExitPC := preAbortChkPC + 1
  let r1GameRetPC := preExitPC + 64
  let r1PrimCallPC := r1GameRetPC + 59
  let r2PrimCallPC := r1PrimCallPC + 2
  let primCallPC := r2PrimCallPC + 1
  let hybRetPC := primCallPC + 69
  let r2DispIdxPC := hybRetPC + 1
  let r1DispIdxPC := r2DispIdxPC + 7
  let advDispPC := advDispBasePC advBasePC p_A
  let r1InitDispPC := relocCallDispPC2 uR1InitPC R₁.initP
  let r1HandleDispPC := relocCallDispPC2 uR1HandlePC R₁.handleP
  let r1FinDispPC := relocCallDispPC2 uR1FinPC R₁.finishP
  let r2InitDispPC := relocCallDispPC2 uR2InitPC R₂.initP
  let r2PreDispPC := relocCallDispPC2 uR2PrePC R₂.handlePreP
  let r2CDDispPC := relocCallDispPC2 uR2CDPC R₂.chDoneP
  List.flatten [
    flatProlPreCode w slotWords inBitLen basePC saveTopSlot28,
    [ .const fcBank1 (bankSz w), .const fcBank2 (2 * bankSz w),
      .const fcFuel1A qFuelA, .const fcFuel1P qFuel₁, .const fcFuel2P qFuel₂,
      .const fcPaused 0, .const fcR1SavePh 0, .const fcR2SavePh 0 ],
    flatLoadEmptyCode (2 * bankSz w),
    relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uR2InitPC r2PrimCallPC loadR1InitPC faultPC R₂.initP,
    flatLoadEmptyCode (bankSz w),
    relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
      uR1InitPC r1QRouterPC loadAdvPC faultPC R₁.initP,
    flatLoadEmptyCode 0,
    compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
      advBasePC advQBridgePC advHaltPC faultPC p_A,
    flatAdvQBridgeCode w slotWords (bankSz w) 1 advQBridgePC advFuelZeroPC fcFuel1A fcR1SavePh,
    relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
      uR1HandlePC r1QRouterPC advQRetPC faultPC R₁.handleP,
    flatAdvQRetCode w slotWords advQRetPC advDispPC,
    flatAdvHaltCode (bankSz w) 2 advHaltPC fcBit1 fcR1SavePh,
    relocCallUnit2A (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
      uR1FinPC r1QRouterPC r1HaltPC faultPC R₁.finishP,
    flatAdvHaltCode (2 * bankSz w) 2 r1HaltPC fcBit2 fcR2SavePh,
    relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uR2CDPC r2PrimCallPC extractCtxPC faultPC R₂.chDoneP,
    flatExtractCtx768Code w slotWords extractCtxPC,
    [ .jump nextPC ],
    zeroWordsCode regZero regOne regTmp1 regTmp2 (ctxSlotAddr w slotWords) (wordsFor w 768)
      abortStage1PC,
    [ .const fcPaused 2, .jump nextPC ],
    flatR1GameQCode w slotWords 1 r1QRouterPC r1PrimCallPC r1FuelZeroPC fcFuel1P,
    relocCallUnit2A (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uR2PrePC r2PrimCallPC preAbortChkPC faultPC R₂.handlePreP,
    [ .branch (.eq regALen regZero) abortStage1PC ],
    flatPreExitCode w slotWords preExitPC extractCtxPC r1GameRetPC,
    flatR1GameRetCode w slotWords r1GameRetPC r1InitDispPC r1HandleDispPC r1FinDispPC faultPC,
    [ .const fcHybOwner 0, .jump primCallPC,
      .const fcHybOwner 1, .const (regHubCaller hrChain) callerBase ],
    flatHybCallCode isCoin w afterDPC (primCallPC + 1) hybRetPC,
    [ .branch (.eq fcHybOwner regZero) r1DispIdxPC ],
    idxTableCode fcR2SavePh regTmp1 0 [r2InitDispPC, r2PreDispPC, r2CDDispPC] faultPC,
    idxTableCode fcR1SavePh regTmp1 0 [r1InitDispPC, r1HandleDispPC, r1FinDispPC] faultPC
  ]

@[simp] theorem flatCliProlCode_length {r_A : ℕ}
    (w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase : ℕ) (saveTopSlot28 isCoin : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC nextPC afterDPC faultPC : ℕ) :
    (flatCliProlCode w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase saveTopSlot28 isCoin
      p_A R₁ hr₁ R₂ hr₂ basePC nextPC afterDPC faultPC).length =
      flatCliProlLen saveTopSlot28 p_A R₁ R₂ := by
  unfold flatCliProlCode flatCliProlLen
  simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, flatProlPreCode_length, flatLoadEmptyCode_length,
    relocCallUnit2A_length, compileAdvUnit_length_eq_advUnitLenF, flatAdvQBridgeCode_length,
    flatAdvQRetCode_length, flatAdvHaltCode_length, flatExtractCtx768Code_length,
    zeroWordsCode_length, flatR1GameQCode_length, flatPreExitCode_length,
    flatR1GameRetCode_length, flatHybCallCode_length, idxTableCode_length]
  omega

theorem flatCliProlRetTargets_bounds {r_A : ℕ} (saveTopSlot28 : Bool) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer) (basePC t : ℕ)
    (ht : t ∈ flatCliProlRetTargets saveTopSlot28 p_A R₁ R₂ basePC) :
    basePC ≤ t ∧ t ≤ basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂ := by
  simp only [flatCliProlRetTargets, List.mem_singleton] at ht
  subst ht; unfold flatCliProlLen; omega

theorem flatCliProlCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop}
    (w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase : ℕ) (saveTopSlot28 isCoin : Bool)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC nextPC afterDPC faultPC : ℕ)
    (hNext : tgtOK nextPC) (hFault : tgtOK faultPC) (hAfter : tgtOK (afterDPC + 45))
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂ → tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs rChain (flatRShift + r_A)) => !isProtectedCapReg rg) tgtOK
      (flatCliProlCode w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase saveTopSlot28 isCoin
        p_A R₁ hr₁ R₂ hr₂ basePC nextPC afterDPC faultPC) := by
  let endPC := basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂
  have hIn' : ∀ t, basePC ≤ t → t ≤ endPC → tgtOK t := hIn
  have hDispB : ∀ {r₀ : ℕ} (uPC : ℕ) (p₀ : RAMProgram r₀),
      basePC ≤ uPC → uPC + relocCallUnit2ALen p₀ ≤ endPC → tgtOK (relocCallDispPC2 uPC p₀) :=
    fun uPC p₀ h1 h2 => hIn' _ (by unfold relocCallDispPC2; omega)
      (by unfold relocCallDispPC2; dsimp only [relocCallUnit2ALen] at h2; omega)
  have mkU : ∀ {r₀ : ℕ} (emb : Fin r₀ → Fin (linkRegs rChain (flatRShift + r_A)))
      (hEmb : ∀ i, isProtectedCapReg (emb i) = false) (bankReg : Fin _) (bankOff uPC rPC ePC : ℕ)
      (p₀ : RAMProgram r₀),
      basePC ≤ uPC → uPC + relocCallUnit2ALen p₀ ≤ endPC →
      basePC ≤ rPC → rPC ≤ endPC → basePC ≤ ePC → ePC ≤ endPC →
      ProgAllowed (fun rg => !isProtectedCapReg rg) tgtOK
        (relocCallUnit2A emb bankReg bankOff (bankSz w) uPC rPC ePC faultPC p₀) :=
    fun emb hEmb bankReg bankOff uPC rPC ePC p₀ h1 h2 h3 h4 h5 h6 =>
      relocCallUnit2A_progAllowed_bounded emb bankReg hEmb bankOff (bankSz w) uPC rPC ePC faultPC p₀
        (hIn' _ h3 h4) (hIn' _ h5 h6) hFault fun t ht1 ht2 => hIn' t (by omega) (by omega)
  have pHC : isProtectedCapReg (regHubCaller (r_A := flatRShift + r_A) hrChain) = false := by
    simp only [regHubCaller, not_isProtectedCapReg_fR]
  have hSeg : ∀ {a b : ℕ}, basePC ≤ a → b ≤ endPC → ∀ t, a ≤ t → t ≤ b → tgtOK t :=
    fun h1 h2 t ht1 ht2 => hIn' t (le_trans h1 ht1) (le_trans ht2 h2)
  unfold flatCliProlCode
  extract_lets preLen setupPC loadR2InitPC uR2InitPC loadR1InitPC uR1InitPC loadAdvPC advBasePC
    advQBridgePC uR1HandlePC advQRetPC advHaltPC advFuelZeroPC uR1FinPC r1HaltPC r1FuelZeroPC
    uR2CDPC extractCtxPC jmpNextPC abortStage1PC r1QRouterPC uR2PrePC preAbortChkPC preExitPC
    r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC
    advDispPC r1InitDispPC r1HandleDispPC r1FinDispPC r2InitDispPC r2PreDispPC r2CDDispPC
  have hBnd : ∀ x ∈ ([basePC, setupPC, loadR2InitPC, uR2InitPC, loadR1InitPC, uR1InitPC, loadAdvPC,
      advBasePC, advQBridgePC, uR1HandlePC, advQRetPC, advHaltPC, uR1FinPC, r1HaltPC, uR2CDPC,
      extractCtxPC, jmpNextPC, abortStage1PC, r1QRouterPC, uR2PrePC, preAbortChkPC, preExitPC,
      r1GameRetPC, r1PrimCallPC, r2PrimCallPC, primCallPC, hybRetPC, r2DispIdxPC, r1DispIdxPC,
      endPC] : List ℕ), basePC ≤ x ∧ x ≤ endPC := by
    have hSum : basePC + ([preLen, 8, 2, relocCallUnit2ALen R₂.initP, 2, relocCallUnit2ALen R₁.initP,
        2, advUnitLenF p_A, 56, relocCallUnit2ALen R₁.handleP, 52, 12, relocCallUnit2ALen R₁.finishP,
        12, relocCallUnit2ALen R₂.chDoneP, 26, 1, 8, 87, relocCallUnit2ALen R₂.handlePreP,
        1, 64, 59, 2, 1, 69, 1, 7, 7] : List ℕ).sum = endPC := by
      dsimp only [endPC, flatCliProlLen, preLen]; clear * -; simp only [List.sum_cons, List.sum_nil]; omega
    have hEndEq : r1DispIdxPC + 7 = endPC := by
      dsimp only [r1DispIdxPC, r2DispIdxPC, hybRetPC, primCallPC, r2PrimCallPC, r1PrimCallPC,
        r1GameRetPC, preExitPC, preAbortChkPC, uR2PrePC, r1QRouterPC, abortStage1PC, jmpNextPC,
        extractCtxPC, uR2CDPC, r1HaltPC, uR1FinPC, advHaltPC, advQRetPC, uR1HandlePC, advQBridgePC,
        advBasePC, loadAdvPC, uR1InitPC, loadR1InitPC, uR2InitPC, loadR2InitPC, setupPC, preLen,
        endPC, flatCliProlLen]; clear * -; omega
    have hC := cumPC_bounds basePC [preLen, 8, 2, relocCallUnit2ALen R₂.initP, 2,
      relocCallUnit2ALen R₁.initP, 2, advUnitLenF p_A, 56, relocCallUnit2ALen R₁.handleP,
      52, 12, relocCallUnit2ALen R₁.finishP, 12, relocCallUnit2ALen R₂.chDoneP, 26, 1, 8, 87,
      relocCallUnit2ALen R₂.handlePreP, 1, 64, 59, 2, 1, 69, 1, 7, 7]
    rw [hSum] at hC
    intro x hx; rw [← hEndEq] at hx; exact hC x hx
  have hPreEq : (if saveTopSlot28 then 17 else 0) = preLen := rfl
  have hAdvDef : advDispPC = advDispBasePC advBasePC p_A := rfl
  have hFZ1 : advHaltPC + 6 = advFuelZeroPC := rfl
  have hFZ2 : r1HaltPC + 6 = r1FuelZeroPC := rfl
  have hD1 : r1InitDispPC = relocCallDispPC2 uR1InitPC R₁.initP := rfl
  have hD2 : r1HandleDispPC = relocCallDispPC2 uR1HandlePC R₁.handleP := rfl
  have hD3 : r1FinDispPC = relocCallDispPC2 uR1FinPC R₁.finishP := rfl
  have hD4 : r2InitDispPC = relocCallDispPC2 uR2InitPC R₂.initP := rfl
  have hD5 : r2PreDispPC = relocCallDispPC2 uR2PrePC R₂.handlePreP := rfl
  have hD6 : r2CDDispPC = relocCallDispPC2 uR2CDPC R₂.chDoneP := rfl
  have h0 : basePC + preLen = setupPC := rfl
  have h3 : uR2InitPC + relocCallUnit2ALen R₂.initP = loadR1InitPC := rfl
  have h5 : uR1InitPC + relocCallUnit2ALen R₁.initP = loadAdvPC := rfl
  have h7 : advBasePC + advUnitLenF p_A = advQBridgePC := rfl
  have h8 : advQBridgePC + 56 = uR1HandlePC := rfl
  have h9 : uR1HandlePC + relocCallUnit2ALen R₁.handleP = advQRetPC := rfl
  have h10 : advQRetPC + 52 = advHaltPC := rfl
  have h11 : advHaltPC + 12 = uR1FinPC := rfl
  have h12 : uR1FinPC + relocCallUnit2ALen R₁.finishP = r1HaltPC := rfl
  have h13 : r1HaltPC + 12 = uR2CDPC := rfl
  have h14 : uR2CDPC + relocCallUnit2ALen R₂.chDoneP = extractCtxPC := rfl
  have h15 : extractCtxPC + 26 = jmpNextPC := rfl
  have h17 : abortStage1PC + 8 = r1QRouterPC := rfl
  have h18 : r1QRouterPC + 87 = uR2PrePC := rfl
  have h19 : uR2PrePC + relocCallUnit2ALen R₂.handlePreP = preAbortChkPC := rfl
  have h21 : preExitPC + 64 = r1GameRetPC := rfl
  have h22 : r1GameRetPC + 59 = r1PrimCallPC := rfl
  have h25 : primCallPC + 69 = hybRetPC := rfl
  clear_value preLen setupPC loadR2InitPC uR2InitPC loadR1InitPC uR1InitPC loadAdvPC advBasePC
    advQBridgePC uR1HandlePC advQRetPC advHaltPC advFuelZeroPC uR1FinPC r1HaltPC r1FuelZeroPC
    uR2CDPC extractCtxPC jmpNextPC abortStage1PC r1QRouterPC uR2PrePC preAbortChkPC preExitPC
    r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC
    advDispPC r1InitDispPC r1HandleDispPC r1FinDispPC r2InitDispPC r2PreDispPC r2CDDispPC endPC
  have bOf : ∀ {x}, x ∈ ([basePC, setupPC, loadR2InitPC, uR2InitPC, loadR1InitPC, uR1InitPC, loadAdvPC,
      advBasePC, advQBridgePC, uR1HandlePC, advQRetPC, advHaltPC, uR1FinPC, r1HaltPC, uR2CDPC,
      extractCtxPC, jmpNextPC, abortStage1PC, r1QRouterPC, uR2PrePC, preAbortChkPC, preExitPC,
      r1GameRetPC, r1PrimCallPC, r2PrimCallPC, primCallPC, hybRetPC, r2DispIdxPC, r1DispIdxPC,
      endPC] : List ℕ) → basePC ≤ x ∧ x ≤ endPC := fun hx => hBnd _ hx
  have hT : ∀ {x}, basePC ≤ x ∧ x ≤ endPC → tgtOK x := fun h => hIn' _ h.1 h.2
  have hT_r1I : tgtOK r1InitDispPC := hD1 ▸ hDispB _ _ (bOf (by simp)).1 (h5 ▸ (bOf (by simp)).2)
  have hT_r1H : tgtOK r1HandleDispPC := hD2 ▸ hDispB _ _ (bOf (by simp)).1 (h9 ▸ (bOf (by simp)).2)
  have hT_r1F : tgtOK r1FinDispPC := hD3 ▸ hDispB _ _ (bOf (by simp)).1 (h12 ▸ (bOf (by simp)).2)
  have hT_r2I : tgtOK r2InitDispPC := hD4 ▸ hDispB _ _ (bOf (by simp)).1 (h3 ▸ (bOf (by simp)).2)
  have hT_r2P : tgtOK r2PreDispPC := hD5 ▸ hDispB _ _ (bOf (by simp)).1 (h19 ▸ (bOf (by simp)).2)
  have hT_r2C : tgtOK r2CDDispPC := hD6 ▸ hDispB _ _ (bOf (by simp)).1 (h14 ▸ (bOf (by simp)).2)
  have pC : ∀ (ci : ℕ) (hci : ci < 32), (!isProtectedCapReg (flatCtrl (r_A := r_A) ci hci)) = true :=
    fun ci hci => by rw [not_isProtectedCapReg_flatCtrl ci hci]; rfl
  refine progAllowed_flatten _ fun q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact flatProlPreCode_progAllowed _ _ _ _ _ fun t ht1 ht2 =>
      hIn' t ht1 (le_trans (by cases saveTopSlot28 <;> (simp only [↓reduceIte, Bool.false_eq_true] at ht2 hPreEq; clear * - ht2 hPreEq h0; omega)) (bOf (x := setupPC) (by simp)).2)
  · intro ins hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact pC _ _
  · exact flatLoadEmptyCode_progAllowed _
  · exact mkU _ (not_isProtectedCapReg_embFlatR2 hr₂) _ _ _ _ _ _ (bOf (by simp)).1 (h3 ▸ (bOf (by simp)).2)
      (bOf (by simp)).1 (bOf (by simp)).2 (bOf (by simp)).1 (bOf (by simp)).2
  · exact flatLoadEmptyCode_progAllowed _
  · exact mkU _ (not_isProtectedCapReg_embFlatR1 hr₁) _ _ _ _ _ _ (bOf (by simp)).1 (h5 ▸ (bOf (by simp)).2)
      (bOf (by simp)).1 (bOf (by simp)).2 (bOf (by simp)).1 (bOf (by simp)).2
  · exact flatLoadEmptyCode_progAllowed _
  · exact compileAdvUnit_progAllowed_bounded _ _ _ _ _ _ _ _ _ _ _ _
      (fun _ => by simp only [fAAdv, fAShift, not_isProtectedCapReg_fA, Bool.not_false]) rfl rfl rfl rfl rfl
      (hT (bOf (by simp))) (hT (bOf (by simp))) hFault
      fun t ht1 ht2 => hIn' t (le_trans (bOf (by simp)).1 ht1)
        (le_trans (by rw [compileAdvUnit_length_eq_advUnitLenF, h7] at ht2; exact ht2) (bOf (x := advQBridgePC) (by simp)).2)
  · exact flatAdvQBridgeCode_progAllowed _ _ _ _ _ _ _ _ (not_isProtectedCapReg_flatCtrl _ _)
      (not_isProtectedCapReg_flatCtrl _ _)
      (hIn' _ (hFZ1 ▸ le_trans (bOf (by simp)).1 (Nat.le_add_right _ _))
        (by have := (bOf (x := uR1FinPC) (by simp)).2; clear * - hFZ1 h11 this; omega))
      (hSeg (bOf (by simp)).1 (h8 ▸ (bOf (by simp)).2))
  · exact mkU _ (not_isProtectedCapReg_embFlatR1 hr₁) _ _ _ _ _ _ (bOf (by simp)).1 (h9 ▸ (bOf (by simp)).2)
      (bOf (by simp)).1 (bOf (by simp)).2 (bOf (by simp)).1 (bOf (by simp)).2
  · have hA := advDispBasePC_bounds p_A advBasePC
    exact flatAdvQRetCode_progAllowed _ _ _ _
      (hIn' _ (hAdvDef ▸ le_trans (bOf (by simp)).1 hA.1) (hAdvDef ▸ le_trans hA.2 (h7 ▸ (bOf (by simp)).2)))
      (hSeg (bOf (by simp)).1 (h10 ▸ (bOf (by simp)).2))
  · exact flatAdvHaltCode_progAllowed _ _ _ _ _ (not_isProtectedCapReg_flatCtrl _ _)
      (not_isProtectedCapReg_flatCtrl _ _) (hSeg (bOf (by simp)).1 (h11 ▸ (bOf (by simp)).2))
  · exact mkU _ (not_isProtectedCapReg_embFlatR1 hr₁) _ _ _ _ _ _ (bOf (by simp)).1 (h12 ▸ (bOf (by simp)).2)
      (bOf (by simp)).1 (bOf (by simp)).2 (bOf (by simp)).1 (bOf (by simp)).2
  · exact flatAdvHaltCode_progAllowed _ _ _ _ _ (not_isProtectedCapReg_flatCtrl _ _)
      (not_isProtectedCapReg_flatCtrl _ _) (hSeg (bOf (by simp)).1 (h13 ▸ (bOf (by simp)).2))
  · exact mkU _ (not_isProtectedCapReg_embFlatR2 hr₂) _ _ _ _ _ _ (bOf (by simp)).1 (h14 ▸ (bOf (by simp)).2)
      (bOf (by simp)).1 (bOf (by simp)).2 (bOf (by simp)).1 (bOf (by simp)).2
  · exact flatExtractCtx768Code_progAllowed _ _ _ (hSeg (bOf (by simp)).1 (h15 ▸ (bOf (by simp)).2))
  · intro ins hi; simp only [List.mem_singleton] at hi; subst hi; exact hNext
  · exact zeroWordsCode_progAllowed _ _ _ _ _ _ _ rfl rfl
      (hIn' _ (le_trans (bOf (by simp)).1 (Nat.le_add_right _ _))
        (by have := (bOf (x := r1QRouterPC) (by simp)).2; clear * - h17 this; omega))
      (hIn' _ (le_trans (bOf (by simp)).1 (Nat.le_add_right _ _))
        (by have := (bOf (x := r1QRouterPC) (by simp)).2; clear * - h17 this; omega))
  · intro ins hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl; exact pC 2 (by decide); exact hNext
  · exact flatR1GameQCode_progAllowed _ _ _ _ _ _ _ (not_isProtectedCapReg_flatCtrl _ _)
      (hT (bOf (by simp)))
      (hIn' _ (hFZ2 ▸ le_trans (bOf (by simp)).1 (Nat.le_add_right _ _))
        (by have := (bOf (x := uR2CDPC) (by simp)).2; clear * - hFZ2 h13 this; omega))
      (hSeg (bOf (by simp)).1 (h18 ▸ (bOf (by simp)).2))
  · exact mkU _ (not_isProtectedCapReg_embFlatR2 hr₂) _ _ _ _ _ _ (bOf (by simp)).1 (h19 ▸ (bOf (by simp)).2)
      (bOf (by simp)).1 (bOf (by simp)).2 (bOf (by simp)).1 (bOf (by simp)).2
  · intro ins hi; simp only [List.mem_singleton] at hi; subst hi; exact hT (bOf (by simp))
  · exact flatPreExitCode_progAllowed _ _ _ _ _ (hT (bOf (by simp)))
      (hT (bOf (by simp))) (hSeg (bOf (by simp)).1 (h21 ▸ (bOf (by simp)).2))
  · exact flatR1GameRetCode_progAllowed _ _ _ _ _ _ _ hT_r1I hT_r1H hT_r1F hFault
      (hSeg (bOf (by simp)).1 (h22 ▸ (bOf (by simp)).2))
  · intro ins hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact pC 1 (by decide)
    · exact hT (bOf (by simp))
    · exact pC 1 (by decide)
    · simp only [InstrAllowed, pHC]; rfl
  · exact flatHybCallCode_progAllowed _ _ _ _ _ hAfter (hT (bOf (by simp)))
      (hSeg (le_trans (bOf (by simp)).1 (Nat.le_add_right _ _)) (by rw [Nat.add_assoc]; exact h25 ▸ (bOf (by simp)).2))
  · intro ins hi; simp only [List.mem_singleton] at hi; subst hi; exact hT (bOf (by simp))
  · exact idxTableCode_progAllowed _ _ rfl hFault 0 _ fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
  · exact idxTableCode_progAllowed _ _ rfl hFault 0 _ fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> assumption

/-- Tight `< immCapC` description-bit bound for `flatCliProlCode`. -/
theorem flatCliProlCode_instrBits_le {r_A w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase : ℕ}
    (G_geom : BankGeom w slotWords) (saveTopSlot28 isCoin : Bool)
    (hSlot768 : wordsFor w 768 ≤ slotWords)
    (hNwSmall : 1 + wordsFor w inBitLen < immCapC)
    (hFASmall : qFuelA < immCapC) (hF1Small : qFuel₁ < immCapC) (hF2Small : qFuel₂ < immCapC)
    (hCBSmall : callerBase < immCapC)
    (p_A : RAMProgram r_A) (R₁ : OracleRAMTransducer) (hr₁ : R₁.r ≤ 256)
    (R₂ : TwoStageRAMTransducer) (hr₂ : R₂.r ≤ 256)
    (basePC nextPC afterDPC faultPC : ℕ)
    (hEnd : basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂ + 10 < immCapC)
    (hNext : nextPC < immCapC) (hAfter : afterDPC + 460 < immCapC) (hFault : faultPC < immCapC) :
    ((flatCliProlCode w slotWords inBitLen qFuelA qFuel₁ qFuel₂ callerBase saveTopSlot28 isCoin
        p_A R₁ hr₁ R₂ hr₂ basePC nextPC afterDPC faultPC).map ramInstrBits).sum ≤
      512 * (p_A.map ramInstrBits).sum +
        relocTransducer1BitsTight R₁ +
        relocPhaseBitsTight R₂.initP + relocPhaseBitsTight R₂.handlePreP +
        relocPhaseBitsTight R₂.chDoneP + 250000 := by
  have hB2 : 2 * bankSz w < immCapC := G_geom.bank_lt_immCap (k := 2) (by decide)
  have hB1 : bankSz w < immCapC := by omega
  have hCtxEndLt : ctxSlotAddr w slotWords + wordsFor w 768 < immCapC := by
    have h15 : 15 * bankSz w < immCapC := G_geom.bank_lt_immCap (by decide)
    have hSf := G_geom.hSlot_fit; unfold ctxSlotAddr slotBase; omega
  have c0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have c1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have c2 : (2 : ℕ) < immCapC := by unfold immCapC; decide
  have hImm : immCapC ≤ 2 ^ 198 := by unfold immCapC; decide
  have hSm : ∀ {q : RAMProgram (linkRegs rChain (flatRShift + r_A))} {n : ℕ},
      ProgSmallC q → q.length ≤ n → (q.map ramInstrBits).sum ≤ 500 * n := fun hq hn =>
    le_trans (ramInstrBits_sum_le_of_progSmallC hq) (Nat.mul_le_mul_left 500 hn)
  have hDispLt : ∀ {r₀ : ℕ} (uPC : ℕ) (p₀ : RAMProgram r₀),
      uPC + relocCallUnit2ALen p₀ < immCapC → relocCallDispPC2 uPC p₀ < immCapC := fun uPC p₀ hu => by
    unfold relocCallDispPC2; dsimp only [relocCallUnit2ALen] at hu; omega
  have mkB1 : ∀ uPC rPC ePC (p₀ : RAMProgram R₁.r),
      uPC + relocCallUnit2ALen p₀ < immCapC → rPC < immCapC → ePC < immCapC →
      ((relocCallUnit2A (embFlatR1 (r_A := r_A) hr₁) fcBank1 (bankSz w) (bankSz w) uPC rPC ePC faultPC p₀).map
        ramInstrBits).sum ≤ relocPhaseBitsTight p₀ := fun uPC rPC ePC p₀ h1 h2 h3 =>
    relocCallUnit2A_instrSum_le_sites_immCapC (embFlatR1 hr₁) fcBank1 (bankSz w) (bankSz w)
      uPC rPC ePC faultPC p₀ (regSmall_embFlatR1 hr₁) (regSmall_flatCtrl 5 (by decide)) hB1 hB1 h1 h2 h3 hFault
  have mkB2 : ∀ uPC rPC ePC (p₀ : RAMProgram R₂.r),
      uPC + relocCallUnit2ALen p₀ < immCapC → rPC < immCapC → ePC < immCapC →
      ((relocCallUnit2A (embFlatR2 (r_A := r_A) hr₂) fcBank2 (2 * bankSz w) (bankSz w) uPC rPC ePC faultPC p₀).map
        ramInstrBits).sum ≤ relocPhaseBitsTight p₀ := fun uPC rPC ePC p₀ h1 h2 h3 =>
    relocCallUnit2A_instrSum_le_sites_immCapC (embFlatR2 hr₂) fcBank2 (2 * bankSz w) (bankSz w)
      uPC rPC ePC faultPC p₀ (regSmall_embFlatR2 hr₂) (regSmall_flatCtrl 6 (by decide)) hB2 hB1 h1 h2 h3 hFault
  let endPC := basePC + flatCliProlLen saveTopSlot28 p_A R₁ R₂
  have hEndLt : endPC + 10 < immCapC := hEnd
  have hBase18 : basePC + 18 < immCapC := by unfold flatCliProlLen at hEnd; omega
  unfold flatCliProlCode
  extract_lets preLen setupPC loadR2InitPC uR2InitPC loadR1InitPC uR1InitPC loadAdvPC advBasePC
    advQBridgePC uR1HandlePC advQRetPC advHaltPC advFuelZeroPC uR1FinPC r1HaltPC r1FuelZeroPC
    uR2CDPC extractCtxPC jmpNextPC abortStage1PC r1QRouterPC uR2PrePC preAbortChkPC preExitPC
    r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC
    advDispPC r1InitDispPC r1HandleDispPC r1FinDispPC r2InitDispPC r2PreDispPC r2CDDispPC
  have hBnd : ∀ x ∈ ([basePC, setupPC, loadR2InitPC, uR2InitPC, loadR1InitPC, uR1InitPC, loadAdvPC,
      advBasePC, advQBridgePC, uR1HandlePC, advQRetPC, advHaltPC, uR1FinPC, r1HaltPC, uR2CDPC,
      extractCtxPC, jmpNextPC, abortStage1PC, r1QRouterPC, uR2PrePC, preAbortChkPC, preExitPC,
      r1GameRetPC, r1PrimCallPC, r2PrimCallPC, primCallPC, hybRetPC, r2DispIdxPC, r1DispIdxPC,
      endPC] : List ℕ), x ≤ endPC := by
    have hSum : basePC + ([preLen, 8, 2, relocCallUnit2ALen R₂.initP, 2, relocCallUnit2ALen R₁.initP,
        2, advUnitLenF p_A, 56, relocCallUnit2ALen R₁.handleP, 52, 12, relocCallUnit2ALen R₁.finishP,
        12, relocCallUnit2ALen R₂.chDoneP, 26, 1, 8, 87, relocCallUnit2ALen R₂.handlePreP,
        1, 64, 59, 2, 1, 69, 1, 7, 7] : List ℕ).sum = endPC := by
      dsimp only [endPC, flatCliProlLen, preLen]; clear * -; simp only [List.sum_cons, List.sum_nil]; omega
    have hEndEq : r1DispIdxPC + 7 = endPC := by
      dsimp only [r1DispIdxPC, r2DispIdxPC, hybRetPC, primCallPC, r2PrimCallPC, r1PrimCallPC,
        r1GameRetPC, preExitPC, preAbortChkPC, uR2PrePC, r1QRouterPC, abortStage1PC, jmpNextPC,
        extractCtxPC, uR2CDPC, r1HaltPC, uR1FinPC, advHaltPC, advQRetPC, uR1HandlePC, advQBridgePC,
        advBasePC, loadAdvPC, uR1InitPC, loadR1InitPC, uR2InitPC, loadR2InitPC, setupPC, preLen,
        endPC, flatCliProlLen]; clear * -; omega
    have hC := cumPC_bounds basePC [preLen, 8, 2, relocCallUnit2ALen R₂.initP, 2,
      relocCallUnit2ALen R₁.initP, 2, advUnitLenF p_A, 56, relocCallUnit2ALen R₁.handleP,
      52, 12, relocCallUnit2ALen R₁.finishP, 12, relocCallUnit2ALen R₂.chDoneP, 26, 1, 8, 87,
      relocCallUnit2ALen R₂.handlePreP, 1, 64, 59, 2, 1, 69, 1, 7, 7]
    rw [hSum] at hC
    intro x hx; rw [← hEndEq] at hx; exact (hC x hx).2
  have hAdvDef : advDispPC = advDispBasePC advBasePC p_A := rfl
  have hFZ1 : advHaltPC + 6 = advFuelZeroPC := rfl
  have hFZ2 : r1HaltPC + 6 = r1FuelZeroPC := rfl
  have hD1 : r1InitDispPC = relocCallDispPC2 uR1InitPC R₁.initP := rfl
  have hD2 : r1HandleDispPC = relocCallDispPC2 uR1HandlePC R₁.handleP := rfl
  have hD3 : r1FinDispPC = relocCallDispPC2 uR1FinPC R₁.finishP := rfl
  have hD4 : r2InitDispPC = relocCallDispPC2 uR2InitPC R₂.initP := rfl
  have hD5 : r2PreDispPC = relocCallDispPC2 uR2PrePC R₂.handlePreP := rfl
  have hD6 : r2CDDispPC = relocCallDispPC2 uR2CDPC R₂.chDoneP := rfl
  have h3 : uR2InitPC + relocCallUnit2ALen R₂.initP = loadR1InitPC := rfl
  have h5 : uR1InitPC + relocCallUnit2ALen R₁.initP = loadAdvPC := rfl
  have h7 : advBasePC + advUnitLenF p_A = advQBridgePC := rfl
  have h8 : advQBridgePC + 56 = uR1HandlePC := rfl
  have h9 : uR1HandlePC + relocCallUnit2ALen R₁.handleP = advQRetPC := rfl
  have h10 : advQRetPC + 52 = advHaltPC := rfl
  have h11 : advHaltPC + 12 = uR1FinPC := rfl
  have h12 : uR1FinPC + relocCallUnit2ALen R₁.finishP = r1HaltPC := rfl
  have h13 : r1HaltPC + 12 = uR2CDPC := rfl
  have h14 : uR2CDPC + relocCallUnit2ALen R₂.chDoneP = extractCtxPC := rfl
  have h15 : extractCtxPC + 26 = jmpNextPC := rfl
  have h17 : abortStage1PC + 8 = r1QRouterPC := rfl
  have h18 : r1QRouterPC + 87 = uR2PrePC := rfl
  have h19 : uR2PrePC + relocCallUnit2ALen R₂.handlePreP = preAbortChkPC := rfl
  have h21 : preExitPC + 64 = r1GameRetPC := rfl
  have h22 : r1GameRetPC + 59 = r1PrimCallPC := rfl
  have h25 : primCallPC + 69 = hybRetPC := rfl
  clear_value preLen setupPC loadR2InitPC uR2InitPC loadR1InitPC uR1InitPC loadAdvPC advBasePC
    advQBridgePC uR1HandlePC advQRetPC advHaltPC advFuelZeroPC uR1FinPC r1HaltPC r1FuelZeroPC
    uR2CDPC extractCtxPC jmpNextPC abortStage1PC r1QRouterPC uR2PrePC preAbortChkPC preExitPC
    r1GameRetPC r1PrimCallPC r2PrimCallPC primCallPC hybRetPC r2DispIdxPC r1DispIdxPC
    advDispPC r1InitDispPC r1HandleDispPC r1FinDispPC r2InitDispPC r2PreDispPC r2CDDispPC endPC
  have hLe : ∀ {x}, x ∈ ([basePC, setupPC, loadR2InitPC, uR2InitPC, loadR1InitPC, uR1InitPC, loadAdvPC,
      advBasePC, advQBridgePC, uR1HandlePC, advQRetPC, advHaltPC, uR1FinPC, r1HaltPC, uR2CDPC,
      extractCtxPC, jmpNextPC, abortStage1PC, r1QRouterPC, uR2PrePC, preAbortChkPC, preExitPC,
      r1GameRetPC, r1PrimCallPC, r2PrimCallPC, primCallPC, hybRetPC, r2DispIdxPC, r1DispIdxPC,
      endPC] : List ℕ) → x ≤ endPC := fun hx => hBnd _ hx
  have hLt : ∀ {x : ℕ}, x ≤ endPC → x < immCapC := fun hx => by clear * - hx hEndLt; omega
  have hLt2 : ∀ {x : ℕ}, x ≤ endPC → x + 2 < immCapC := fun hx => by clear * - hx hEndLt; omega
  have hDR1I : r1InitDispPC < immCapC := hD1 ▸ hDispLt _ _ (hLt (h5 ▸ hLe (by simp)))
  have hDR1H : r1HandleDispPC < immCapC := hD2 ▸ hDispLt _ _ (hLt (h9 ▸ hLe (by simp)))
  have hDR1F : r1FinDispPC < immCapC := hD3 ▸ hDispLt _ _ (hLt (h12 ▸ hLe (by simp)))
  have hDR2I : r2InitDispPC < immCapC := hD4 ▸ hDispLt _ _ (hLt (h3 ▸ hLe (by simp)))
  have hDR2P : r2PreDispPC < immCapC := hD5 ▸ hDispLt _ _ (hLt (h19 ▸ hLe (by simp)))
  have hDR2C : r2CDDispPC < immCapC := hD6 ▸ hDispLt _ _ (hLt (h14 ▸ hLe (by simp)))
  rw [ramInstrBits_sum_flatten]
  refine le_trans (sum_le_sum_of_forall₂ (ys := [
    500 * 17, 500 * 8, 500 * 2, relocPhaseBitsTight R₂.initP, 500 * 2,
    relocPhaseBitsTight R₁.initP, 500 * 2, 512 * (p_A.map ramInstrBits).sum + 456,
    500 * 56, relocPhaseBitsTight R₁.handleP, 500 * 52, 500 * 12,
    relocPhaseBitsTight R₁.finishP, 500 * 12, relocPhaseBitsTight R₂.chDoneP,
    500 * 26, 500 * 1, 500 * 6, 500 * 2, 500 * 87, relocPhaseBitsTight R₂.handlePreP,
    500 * 1, 500 * 64, 500 * 59, 500 * 4, 500 * 68, 500 * 1, 500 * 7, 500 * 7]) ?_)
    (by clear * -; simp only [List.sum_cons, List.sum_nil]; unfold relocTransducer1BitsTight; omega)
  repeat' refine f2_map_cons ?_ ?_
  · exact hSm (flatProlPreCode_progSmallC G_geom saveTopSlot28 hNwSmall hBase18)
      (by rw [flatProlPreCode_length]; cases saveTopSlot28 <;> decide)
  · refine hSm (fun ins hi => ?_) le_rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨regSmall_flatCtrl 5 (by decide), hB1⟩
    · exact ⟨regSmall_flatCtrl 6 (by decide), hB2⟩
    · exact ⟨regSmall_flatCtrl 7 (by decide), hFASmall⟩
    · exact ⟨regSmall_flatCtrl 8 (by decide), hF1Small⟩
    · exact ⟨regSmall_flatCtrl 9 (by decide), hF2Small⟩
    · exact ⟨regSmall_flatCtrl 2 (by decide), c0⟩
    · exact ⟨regSmall_flatCtrl 16 (by decide), c0⟩
    · exact ⟨regSmall_flatCtrl 20 (by decide), c0⟩
  · exact hSm (flatLoadEmptyCode_progSmallC hB2) (by rw [flatLoadEmptyCode_length])
  · exact mkB2 _ _ _ _ (hLt (h3 ▸ hLe (by simp))) (hLt (hLe (by simp))) (hLt (hLe (by simp)))
  · exact hSm (flatLoadEmptyCode_progSmallC hB1) (by rw [flatLoadEmptyCode_length])
  · exact mkB1 _ _ _ _ (hLt (h5 ▸ hLe (by simp))) (hLt (hLe (by simp))) (hLt (hLe (by simp)))
  · exact hSm (flatLoadEmptyCode_progSmallC c0) (by rw [flatLoadEmptyCode_length])
  · exact compileAdvUnit_instrSum_le_shifted flatRShift_off_lt _ _ _ _ p_A
      (by change _ + (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB _ _ _ _ p_A).length < 2 ^ 198
          rw [compileAdvUnit_length_eq_advUnitLenF, h7]; exact lt_of_lt_of_le (hLt (hLe (by simp))) hImm)
      (lt_of_lt_of_le (hLt (hLe (by simp))) hImm) (lt_of_lt_of_le (hLt (hLe (by simp))) hImm) (lt_of_lt_of_le hFault hImm)
  · exact hSm (flatAdvQBridgeCode_progSmallC G_geom fcFuel1A fcR1SavePh (regSmall_flatCtrl 7 (by decide))
      (regSmall_flatCtrl 16 (by decide)) hB1 c1
      (hLt (by have := hLe (x := uR1FinPC) (by simp); clear * - hFZ1 h11 this; omega))
      (by have := hLe (x := uR1HandlePC) (by simp); clear * - h8 this hEndLt; omega)) (by rw [flatAdvQBridgeCode_length])
  · exact mkB1 _ _ _ _ (hLt (h9 ▸ hLe (by simp))) (hLt (hLe (by simp))) (hLt (hLe (by simp)))
  · exact hSm (flatAdvQRetCode_progSmallC G_geom
      (hAdvDef ▸ lt_of_le_of_lt (advDispBasePC_bounds p_A advBasePC).2 (hLt (h7 ▸ hLe (by simp))))
      (by have := hLe (x := advHaltPC) (by simp); clear * - h10 this hEndLt; omega)) (by rw [flatAdvQRetCode_length])
  · exact hSm (flatAdvHaltCode_progSmallC fcBit1 fcR1SavePh (regSmall_flatCtrl 4 (by decide))
      (regSmall_flatCtrl 16 (by decide)) hB1 c2
      (by have := hLe (x := uR1FinPC) (by simp); clear * - h11 this hEndLt; omega)) (by rw [flatAdvHaltCode_length])
  · exact mkB1 _ _ _ _ (hLt (h12 ▸ hLe (by simp))) (hLt (hLe (by simp))) (hLt (hLe (by simp)))
  · exact hSm (flatAdvHaltCode_progSmallC fcBit2 fcR2SavePh (regSmall_flatCtrl 3 (by decide))
      (regSmall_flatCtrl 20 (by decide)) hB2 c2
      (by have := hLe (x := uR2CDPC) (by simp); clear * - h13 this hEndLt; omega)) (by rw [flatAdvHaltCode_length])
  · exact mkB2 _ _ _ _ (hLt (h14 ▸ hLe (by simp))) (hLt (hLe (by simp))) (hLt (hLe (by simp)))
  · exact hSm (flatExtractCtx768Code_progSmallC G_geom
      (by have := hLe (x := jmpNextPC) (by simp); clear * - h15 this hEndLt; omega)) (by rw [flatExtractCtx768Code_length])
  · refine hSm (fun ins hi => ?_) le_rfl
    simp only [List.mem_singleton] at hi; subst hi; exact hNext
  · exact hSm (zeroWordsCode_progSmallC _ _ _ _ _ _ _ (regSmall_sys _) (regSmall_sys _) (regSmall_sys _)
      (regSmall_sys _) hCtxEndLt
      (by have := hLe (x := r1QRouterPC) (by simp); clear * - h17 this hEndLt; omega))
      (by rw [zeroWordsCode_length])
  · refine hSm (fun ins hi => ?_) le_rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl; exact ⟨regSmall_flatCtrl 2 (by decide), c2⟩; exact hNext
  · exact hSm (flatR1GameQCode_progSmallC G_geom fcFuel1P (regSmall_flatCtrl 8 (by decide))
      c1 (hLt (hLe (by simp)))
      (hLt (by have := hLe (x := uR2CDPC) (by simp); clear * - hFZ2 h13 this; omega))
      (by have := hLe (x := uR2PrePC) (by simp); clear * - h18 this hEndLt; omega)) (by rw [flatR1GameQCode_length])
  · exact mkB2 _ _ _ _ (hLt (h19 ▸ hLe (by simp))) (hLt (hLe (by simp))) (hLt (hLe (by simp)))
  · refine hSm (fun ins hi => ?_) le_rfl
    simp only [List.mem_singleton] at hi; subst hi
    exact ⟨regSmall_sys _, regSmall_sys _, hLt (hLe (by simp))⟩
  · exact hSm (flatPreExitCode_progSmallC G_geom (hLt (hLe (by simp))) (hLt (hLe (by simp)))
      (by have := hLe (x := r1GameRetPC) (by simp); clear * - h21 this hEndLt; omega)) (by rw [flatPreExitCode_length])
  · exact hSm (flatR1GameRetCode_progSmallC G_geom hDR1I hDR1H hDR1F hFault
      (by have := hLe (x := r1PrimCallPC) (by simp); clear * - h22 this hEndLt; omega)) (by rw [flatR1GameRetCode_length])
  · refine hSm (fun ins hi => ?_) le_rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨regSmall_flatCtrl 1 (by decide), c0⟩
    · exact hLt (hLe (by simp))
    · exact ⟨regSmall_flatCtrl 1 (by decide), c1⟩
    · exact ⟨regSmall_fR_chain _, hCBSmall⟩
  · exact hSm (flatHybCallCode_progSmallC G_geom isCoin (by clear * - hAfter; omega)
      (by have := hLe (x := hybRetPC) (by simp); clear * - h25 this hEndLt; omega)
      (by have := hLe (x := hybRetPC) (by simp); clear * - h25 this hEndLt; omega))
      (by rw [flatHybCallCode_length])
  · refine hSm (fun ins hi => ?_) le_rfl
    simp only [List.mem_singleton] at hi; subst hi
    exact ⟨regSmall_flatCtrl 1 (by decide), regSmall_sys _, hLt (hLe (by simp))⟩
  · exact hSm (idxTableCode_progSmallC (regKey := fcR2SavePh) (regTmp := regTmp1) (startIdx := 0)
      (tgts := _) (faultPC := faultPC) (regSmall_flatCtrl 20 (by decide)) (regSmall_sys _)
      (by simp only [List.length_cons, List.length_nil]; unfold immCapC; decide) hFault fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> assumption) (by rw [idxTableCode_length]; rfl)
  · exact hSm (idxTableCode_progSmallC (regKey := fcR1SavePh) (regTmp := regTmp1) (startIdx := 0)
      (tgts := _) (faultPC := faultPC) (regSmall_flatCtrl 16 (by decide)) (regSmall_sys _)
      (by simp only [List.length_cons, List.length_nil]; unfold immCapC; decide) hFault fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> assumption) (by rw [idxTableCode_length]; rfl)
  · exact List.Forall₂.nil

end CliStage1Code

/-! ## §2. Stage-1 Abstract Computations (`flatCliStage1R1Run`, `flatCliStage1Raw`, `flatCliStage1Comp`) -/

section CliStage1Comp

/-- Run a single `R₁` phase `p₁` inside Stage 1 over `MPrimGA ℓ Pt + SessGA ℓ`. -/
@[expose] def flatCliStage1R1Run {ιG1 : Type} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r₁ : ℕ} {β : Type}
    (w : ℕ) (p₁ : RAMProgram r₁) (T₁ : ℕ) (R₂ : TwoStageRAMTransducer)
    (fPre : G₁.Domain → ℕ) (decR1 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q)
    (onPause : G₁.Domain → List Bool → RAMSnapshot R₂.r → RAMCfg r₁ → ℕ →
      Fin r₁ → Fin r₁ → Fin r₁ → Fin r₁ → ℕ →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β)
    (onFuelZero : RAMSnapshot R₂.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β)
    (onAbort : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β)
    (onHalt : List Bool → RAMCfg r₁ → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β) :
    ℕ → RAMCfg r₁ → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) β
  | 0, _, _, _ => onAbort
  | fuelR1 + 1, c_R1, qFuel₁, snap₂ =>
      match p₁[c_R1.pc]? with
      | some (.query ptr1 len1 outR1 outLen1) =>
          let qLen := c_R1.data.regs len1
          if c_R1.time + 1 + wordsFor w qLen ≤ T₁ then
            if Fits w (c_R1.data.regs ptr1 + wordsFor w qLen) then
              match BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
                  (unpackWords w c_R1.data.mem (c_R1.data.regs ptr1) qLen) with
              | some (.inl pq, _) => do
                  let ans ← (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ))
                    (.inr (.inl pq)) :
                    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) ((MPrimGA ℓ Pt).Range pq))
                  let bits := BitCodec.encode (⟨.inl pq, ans⟩ :
                    Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
                  let c_R1' := relocQNextCfg w c_R1 ptr1 len1 outR1 outLen1 bits
                  if Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + (packBits w bits).length) then
                    if c_R1'.time ≤ T₁ then
                      flatCliStage1R1Run w p₁ T₁ R₂ fPre decR1 onPause onFuelZero onAbort onHalt
                        fuelR1 c_R1' qFuel₁ snap₂
                    else onAbort
                  else onAbort
              | some (.inr g1q, _) =>
                  match qFuel₁ with
                  | 0 => onFuelZero snap₂
                  | qFuel₁' + 1 => do
                      let (outBits, snap₂') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w
                        RAMMacros.none R₂.handlePreP (fPre g1q) snap₂ (BitCodec.encode g1q)
                      match outBits with
                      | [] => onAbort
                      | true :: chBits =>
                          let k1 := (advQuerySitesAux 0 p₁).findIdx (fun s => s.1 == c_R1.pc)
                          onPause g1q chBits snap₂' c_R1 fuelR1 ptr1 len1 outR1 outLen1 k1
                      | false :: respBits =>
                          let bits := BitCodec.encode (⟨.inr g1q, decR1 g1q respBits⟩ :
                            Σ q' : (MPrimGA ℓ Pt + G₁).Domain, (MPrimGA ℓ Pt + G₁).Range q')
                          let c_R1' := relocQNextCfg w c_R1 ptr1 len1 outR1 outLen1 bits
                          if Fits w bits.length ∧ Fits w (c_R1.data.regs outR1 + (packBits w bits).length) then
                            if c_R1'.time ≤ T₁ then
                              flatCliStage1R1Run w p₁ T₁ R₂ fPre decR1 onPause onFuelZero onAbort
                                onHalt fuelR1 c_R1' qFuel₁' snap₂'
                            else onAbort
                          else onAbort
              | none => onAbort
            else onAbort
          else onAbort
      | _ => do
          let st ← ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T₁ p₁ c_R1
          match st with
          | .next c_R1' =>
              flatCliStage1R1Run w p₁ T₁ R₂ fPre decR1 onPause onFuelZero onAbort onHalt
                fuelR1 c_R1' qFuel₁ snap₂
          | .halt out c_R1' => onHalt out c_R1' qFuel₁ snap₂
          | .fault => onAbort

/-- Stage-1 tail helper: runs `R₁.finishP` on `[b₁]`, followed by `R₂.chDoneP` on `[b₂]`. -/
@[expose] def flatCliStage1FinRun {ιG0 ιG1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1}
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A : ℕ}
    (w : ℕ) (R₁ : OracleRAMTransducer) (R₂ : TwoStageRAMTransducer)
    (fPre : G₁.Domain → ℕ) (decR1 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q)
    (dfltCtx : PrefixCtx) (b₁ : Bool) (snap₁ : RAMSnapshot R₁.r)
    (qFuel₁ : ℕ) (snap₂ : RAMSnapshot R₂.r) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :=
  match ramLoad w snap₁ [b₁] with
  | none => pure (zeroPrefixCtx, .aborted)
  | some c_R1 =>
      flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁.finishP R₁.tFin R₂ fPre decR1
        (fun g1q chBits snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 =>
          pure (decodeOrDefault dfltCtx chBits,
            .pausedFin g1q snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 b₁))
        (fun snap₂' => do
          let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R₂.chDoneP R₂.tCD snap₂' [false]
          pure (decodeOrDefault dfltCtx chBits, .done false snap₂''))
        (pure (zeroPrefixCtx, .aborted))
        (fun outFin _ _ snap₂' => do
          let b₂ := decodeOrDefault false outFin
          let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R₂.chDoneP R₂.tCD snap₂' [b₂]
          pure (decodeOrDefault dfltCtx chBits, .done b₂ snap₂''))
        R₁.tFin c_R1 qFuel₁ snap₂

/-- Stage-1 adversary loop (`p_A` querying `G₀`, answered by `R₁.handleP` over `R₂.handlePreP`). -/
@[expose] def flatCliStage1AdvLoop {ιG0 ιG1 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A : ℕ}
    (w T_A : ℕ) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer) (fStep1 : G₀.Domain → ℕ)
    (decR0 : ∀ g0q : G₀.Domain, List Bool → G₀.Range g0q)
    (R₂ : TwoStageRAMTransducer) (fPre2 : G₁.Domain → ℕ)
    (decR1 : ∀ g1q : G₁.Domain, List Bool → G₁.Range g1q)
    (dfltCtx : PrefixCtx) :
    ℕ → RAMCfg r_A → ℕ → RAMSnapshot R₁.r → ℕ → RAMSnapshot R₂.r →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r)
  | 0, _, _, snap₁, qFuel₁, snap₂ =>
      flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false snap₁ qFuel₁ snap₂
  | fuelA + 1, c_A, qFuelA, snap₁, qFuel₁, snap₂ =>
      match p_A[c_A.pc]? with
      | some (.query ptr0 len0 outR0 outLen0) =>
          let qLen := c_A.data.regs len0
          if c_A.time + 1 + wordsFor w qLen ≤ T_A then
            if Fits w (c_A.data.regs ptr0 + wordsFor w qLen) then
              match BitCodec.decode (α := G₀.Domain)
                  (unpackWords w c_A.data.mem (c_A.data.regs ptr0) qLen) with
              | some (g0q, _) =>
                  match qFuelA with
                  | 0 => flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false snap₁ qFuel₁ snap₂
                  | qFuelA' + 1 =>
                      let tStep₁ := fStep1 g0q
                      match ramLoad w snap₁ (BitCodec.encode g0q) with
                      | none => pure (zeroPrefixCtx, .aborted)
                      | some c_R1_0 =>
                          let k0 := (advQuerySitesAux 0 p_A).findIdx (fun s => s.1 == c_A.pc)
                          flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁.handleP tStep₁
                            R₂ fPre2 decR1
                            (fun g1q chBits snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 =>
                              pure (decodeOrDefault dfltCtx chBits,
                                .pausedHandle g1q snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1
                                  g0q c_A fuelA qFuelA' ptr0 len0 outR0 outLen0 k0))
                            (fun snap₂' => do
                              let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ)
                                w RAMMacros.none R₂.chDoneP R₂.tCD snap₂' [false]
                              pure (decodeOrDefault dfltCtx chBits, .done false snap₂''))
                            (pure (zeroPrefixCtx, .aborted))
                            (fun outR1 c_R1' qFuel₁' snap₂' =>
                              let bits := BitCodec.encode (⟨g0q, decR0 g0q outR1⟩ : Σ q', G₀.Range q')
                              let c_A' := relocQNextCfg w c_A ptr0 len0 outR0 outLen0 bits
                              if Fits w bits.length ∧ Fits w (c_A.data.regs outR0 + (packBits w bits).length) then
                                if c_A'.time ≤ T_A then
                                  flatCliStage1AdvLoop w T_A p_A R₁ fStep1 decR0 R₂ fPre2 decR1
                                    dfltCtx fuelA c_A' qFuelA' ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂'
                                else flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false
                                  ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂'
                              else flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false
                                ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂')
                            tStep₁ c_R1_0 qFuel₁ snap₂
              | none => flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false snap₁ qFuel₁ snap₂
            else flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false snap₁ qFuel₁ snap₂
          else flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false snap₁ qFuel₁ snap₂
      | _ => do
          let st ← ramStepWithin (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none T_A p_A c_A
          match st with
          | .next c_A' =>
              flatCliStage1AdvLoop w T_A p_A R₁ fStep1 decR0 R₂ fPre2 decR1 dfltCtx
                fuelA c_A' qFuelA snap₁ qFuel₁ snap₂
          | .halt out _ =>
              flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx (decodeOrDefault false out)
                snap₁ qFuel₁ snap₂
          | .fault =>
              flatCliStage1FinRun w R₁ R₂ fPre2 decR1 dfltCtx false snap₁ qFuel₁ snap₂

/-- Raw Stage-1 computation over `MPrimGA ℓ Pt + SessGA ℓ` for CLI 2-stage `A → R₁ → R₂`. -/
@[expose] def flatCliStage1Raw {ιG0 ιG1 ιT1 ιT2 : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A : ℕ}
    (w T_A qFuelA qFuel₁ : ℕ) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (R₂ : TwoStageRAMTransducer)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) := do
  let (_, snap₂_0) ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
    R₂.initP R₂.tInit (RAMSnapshot.empty R₂.r) []
  match ramLoad w (RAMSnapshot.empty R₁.r) [] with
  | none => pure (zeroPrefixCtx, .aborted)
  | some c_R1_0 =>
      flatCliStage1R1Run (G₁ := G₁) (Pt := Pt) (ℓ := ℓ) w R₁.initP R₁.tInit R₂
        (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR
        (fun g1q chBits snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1 =>
          pure (decodeOrDefault dfltCtx chBits,
            .pausedInit g1q snap₂' c_R1' fuelR1' ptr1 len1 outR1 outLen1 k1))
        (fun snap₂' => do
          let (chBits, snap₂'') ← evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R₂.chDoneP R₂.tCD snap₂' [false]
          pure (decodeOrDefault dfltCtx chBits, .done false snap₂''))
        (pure (zeroPrefixCtx, .aborted))
        (fun _ c_R1' qFuel₁' snap₂' =>
          match ramLoad w (RAMSnapshot.empty r_A) [] with
          | none =>
              flatCliStage1FinRun w R₁ R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR
                dfltCtx false ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂'
          | some c_A0 =>
              flatCliStage1AdvLoop w T_A p_A R₁ (stepFuel w R₁.tStep R₁.tStepK ws₁.game)
                ws₁.game.decR R₂ (stepFuel w R₂.tPre R₂.tPreK ws₂.game) ws₂.game.decR dfltCtx
                T_A c_A0 qFuelA ⟨c_R1'.data, c_R1'.touched⟩ qFuel₁' snap₂')
        R₁.tInit c_R1_0 qFuel₁ snap₂_0

/-- Lifted Stage-1 computation over `spec_out` (`TopPrologue.comp`). -/
@[expose] def flatCliStage1Comp {ιG0 ιG1 ιT1 ιT2 ιOut : Type}
    {G₀ : OracleSpec ιG0} {G₁ : OracleSpec ιG1} {T₁ : OracleSpec ιT1} {T₂ : OracleSpec ιT2}
    {spec_out : OracleSpec ιOut}
    [BitCodec G₀.Domain] [BitCodec (Σ q : G₀.Domain, G₀.Range q)]
    [BitCodec G₁.Domain] [BitCodec (Σ q : G₁.Domain, G₁.Range q)]
    {Pt : Type} [BitCodec Pt] {ℓ r_A : ℕ}
    (liftMP : (pq : (MPrimGA ℓ Pt).Domain) → OracleComp (unifSpec + spec_out) ((MPrimGA ℓ Pt).Range pq))
    (w T_A qFuelA qFuel₁ : ℕ) (p_A : RAMProgram r_A)
    (R₁ : OracleRAMTransducer)
    (ws₁ : TransducerWireSpec G₀ (MPrimGA ℓ Pt + G₁) T₁ Unit Unit Bool Bool)
    (R₂ : TwoStageRAMTransducer)
    (ws₂ : TwoStageWireSpec G₁ (MPrimGA ℓ Pt + SessGA ℓ) (MPrimGA ℓ Pt + SessGA ℓ) T₂
      Unit PrefixCtx Bool Unit Bool Bool)
    (dfltCtx : PrefixCtx) :
    OracleComp (unifSpec + spec_out) (FlatCliCtx G₀ G₁ r_A R₁.r R₂.r) :=
  flatLiftStage1ToOut liftMP (flatCliDfltCtx G₀ G₁ r_A R₁.r R₂.r dfltCtx)
    (flatCliStage1Raw w T_A qFuelA qFuel₁ p_A R₁ ws₁ R₂ ws₂ dfltCtx)

theorem flatCliDispR1_ge_init (R₁ : OracleRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R₁.initP).length ≤ flatCliDispR1 R₁ := le_max_left _ _
theorem flatCliDispR1_ge_handle (R₁ : OracleRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R₁.handleP).length ≤ flatCliDispR1 R₁ :=
  le_trans (le_max_left _ _) (le_max_right _ _)
theorem flatCliDispR1_ge_fin (R₁ : OracleRAMTransducer) :
    advDispFuel (advQuerySitesAux 0 R₁.finishP).length ≤ flatCliDispR1 R₁ :=
  le_trans (le_max_right _ _) (le_max_right _ _)

theorem decode_flatR1QBufOK {ιG1 : Type} {G₁ : OracleSpec ιG1} [BitCodec G₁.Domain]
    {Pt : Type} [BitCodec Pt] {ℓ n_1 K₁ rawLen : ℕ}
    {kindOf1 : G₁.Domain → Fin K₁} {g1KindOK : Fin K₁ → Prop}
    {bs rem : List Bool} {q : (MPrimGA ℓ Pt + G₁).Domain}
    (hLawMPrim : LawfulBitCodec (MPrimGA ℓ Pt).Domain)
    (hLawG1 : LawfulBitCodec G₁.Domain)
    (hOK : flatR1QBufOK G₁ Pt ℓ n_1 kindOf1 g1KindOK rawLen bs)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain) bs = some (q, rem)) :
    match q with
    | .inl pq => bs = BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + G₁).Domain)
    | .inr g1q => g1KindOK (kindOf1 g1q) ∧ (BitCodec.encode g1q).length ≤ n_1 ∧
        rawLen = (BitCodec.encode g1q).length + 1 ∧
        bs = BitCodec.encode (.inr g1q : (MPrimGA ℓ Pt + G₁).Domain) := by
  rcases hOK with ⟨pq, rfl⟩ | ⟨g1q, hK, hLen, hRaw, rfl⟩
  · have hD : BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
        (BitCodec.encode (.inl pq : (MPrimGA ℓ Pt + G₁).Domain)) = some (.inl pq, []) := by
      change (BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq)).map
        (fun p => ((Sum.inl p.1 : (MPrimGA ℓ Pt + G₁).Domain), p.2)) = _
      rw [show BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (BitCodec.encode pq) = some (pq, []) by
        simpa using hLawMPrim pq []]; rfl
    rw [hD] at hDec; injection hDec with hP; have hq := (Prod.mk.inj hP).1; subst hq; rfl
  · have hD : BitCodec.decode (α := (MPrimGA ℓ Pt + G₁).Domain)
        (BitCodec.encode (.inr g1q : (MPrimGA ℓ Pt + G₁).Domain)) = some (.inr g1q, []) := by
      change (BitCodec.decode (α := G₁.Domain) (BitCodec.encode g1q)).map
        (fun p => ((Sum.inr p.1 : (MPrimGA ℓ Pt + G₁).Domain), p.2)) = _
      rw [show BitCodec.decode (α := G₁.Domain) (BitCodec.encode g1q) = some (g1q, []) by
        simpa using hLawG1 g1q []]; rfl
    rw [hD] at hDec; injection hDec with hP; have hq := (Prod.mk.inj hP).1; subst hq
    exact ⟨hK, hLen, hRaw, rfl⟩

end CliStage1Comp

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCli1A
