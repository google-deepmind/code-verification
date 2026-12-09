/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore -- proof-setup: allow-public-import FB3ACapCls, FB3AGeom, fb3aCapPred, kiSubCls, relocR2Unit, kiCapHubCore, fbKindGuardCode, mprimGuardQueryCode appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCaps -- proof-setup: allow-public-import Bank3CapLayout, Bank3CapLayoutValid, CfgQueryBudget appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocPhaseBitsTight, relocTransducer1BitsTight, relocTransducer2BitsTight appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import bankSz, rChain, hrChain appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import linkRegs, regAPtr, fR, fA appear in public signatures
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Bank-`0..3` 1-Stage Model Machine Layout, Low-PC Bit Bound & 6-Cap Instantiation (`FlatModel1Caps`)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only, **ZERO** legacy pre-FlatLink imports).
Instantiates `FlatBank3AbortCore.relocR2Unit_instrSum_le_param` at `< 2 ^ 25` (`pcB = 52`) and
`FlatBank3AbortCaps.Bank3CapLayout` for `FlatModel1Params` (Banks `0..1` adversary, Bank `2` `R₂`,
Bank `3` scratch), exporting `FlatModel1Params.ramProgramBits_prog_le_lowPC` and unconditional
6-cap `FlatModel1Params.queryBounded_and_fit_prog`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatModel1Caps

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec OracleRAMTransducer RAMCfg RAMInstr
  RAMMacros RAMProgram RAMSnapshot TwoStageRAMTransducer evalOracleRAM natFieldBits ramInstrBits
  ramLoad ramProgramBits)
open _root_.SignalPqxdh (KeyIndAdversary QueryBounded QueryBudget Setup keyIndSpec)
open CryptoVerification.E2E.Abstract (AllMPrimKeyIndQueriesFit KeyIndMPrimProgQueryBounded MPrimGA
  ModelPrimBundle simMPrimAdv)
open Computational.Proofs.WordRAM.Link.BankedChainLink (RegSmall regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainExec (InstrSmallC ProgSmallC bankSz
  concatPackToACode_progSmallC embStage extractBoolBitCode_progSmallC hrChain
  idxTableCode_progSmallC immCapC loadBoolAtBankCode_progSmallC progSmallC_append rChain
  ramInstrBits_sum_le_of_progSmallC ramLoadAtBankCode_progSmallC regAdvSaveOut regAdvSaveQLen
  regAdvSaveRet regSmall_fR_chain sBit streamAppendCode_progSmallC)
open Computational.Proofs.WordRAM.Link.BankedChainStep (compileAdvUnit_instrSum_le_chain)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (concatPackToACode concatPackToACode_length
  fA fR fR_injective linkRegs ramInstrBits_ge_six ramLoadAtBankCode ramLoadAtBankCode_length
  regALen regAOut regAPtr regBank regBankSz regCur regOne regOutLen regOutPtr regRetIdx regSrcB
  regStage regTmp1 regTmp2 regTmp3 regW regZero streamAppendCode streamAppendCode_length sysReg
  sysReg_ne sysReg_ne_fR)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (CfgQueryBudget ProgAt ProgAt.split_append
  natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerCompose (concatPackToACode_progAllowed
  extractBoolBitCode extractBoolBitCode_length idxTableCode idxTableCode_length
  idxTableCode_progAllowed loadBoolAtBankCode loadBoolAtBankCode_length regHubCaller)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed advDispBasePC
  advHaltSitesAux advQuerySitesAux compileAdvUnit compileAdvUnit_length_le
  compileAdvUnit_progAllowed progAllowed_append ramLoadAtBankCode_progAllowed
  streamAppendCode_progAllowed)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer1BitsTight relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3ACapCls FB3AGeom
  MPrimBlock abortSeg_progSmallC advSites_sum_le bootSeg_progSmallC fb3aAbortSlot fb3aAdvQSlot
  fb3aCapPred fb3aJ1 fb3aSlot fb3aSlot_lt_immCapC fbBhTot fbCapOn fbCapR1Mp fbCapR2Mp fbCapRecv
  fbCapRo fbCapSend fbCapTot fbKindCnt0 fbKindCnt1 fbKindGuardCode fbKindGuardCode_length
  fbKindGuardCode_progSmallC fbMaxKiLen finalHaltSeg_progSmallC haltBridge_progSmallC
  idxTable3_progSmallC isAnyProtectedReg kiCapHubCore kiCapHubCore_length kiCapHubCore_progSmallC
  r2MPrimBlock r2MPrimBlocksAux r2ThreeBlocks r2ThreeBlocks_gap_eq r2ThreeBlocks_mem_cases
  ramInstrBits_len_le relocR2BodyLen relocR2BodyLen_le_unitLen relocR2DispPC relocR2Unit
  relocR2UnitLen relocR2Unit_instrSum_le_param relocR2Unit_length relocR2Unit_length_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCaps (Bank3CapLayout
  Bank3CapLayoutValid advSeg_progAllowed bootConsts_nodup_of_vals foldl_update_eq_of_mem_nodup
  foldl_update_eq_of_not_mem haltBridge_progAllowed isAnyProtectedReg_false_of_val
  kiCapHubSeg_idx_inert not_prot_sys progAllowed_getElem r2ThreeBlocks_mprim_valid
  r2ThreePhases_classify_inert)

/-! ## §1. Low-PC (`< 2 ^ 25`) Relocation Bit Functor -/

section LowPCRelocBounds

/-- Low-PC (`< 2 ^ 25`, `pcB = 52`) site-aware relocated bit bound for a single `relocR2Unit`
phase placed before `advSeg`. -/
@[expose] def relocPhaseBitsLowPC {r : ℕ} (p : RAMProgram r) : ℕ :=
  ramProgramBits p + 90 * p.length +
    4929 * (advQuerySitesAux 0 p).length + 1100 * (advHaltSitesAux 0 p).length + 120

/-- Low-PC (`< 2 ^ 25`) relocated bit bound for a 1-stage `OracleRAMTransducer`. -/
@[expose] def relocTransducer1BitsLowPC (R : OracleRAMTransducer) : ℕ :=
  relocPhaseBitsLowPC R.initP + relocPhaseBitsLowPC R.handleP + relocPhaseBitsLowPC R.finishP

/-- Low-PC (`< 2 ^ 25`) description-bit bound for `relocR2Unit`, instantiated from
`FlatBank3AbortCore.relocR2Unit_instrSum_le_param`. -/
theorem relocR2Unit_instrSum_le_lowPC {r₂ r_A : ℕ} (hr₂ : r₂ ≤ 256)
    (phIdx basePC exitPC kiCapHubPC abortPC : ℕ) (p₂ : RAMProgram r₂)
    (hPh : phIdx < 4) (hKi : kiCapHubPC < 64) (hAb : abortPC < 64)
    (hEx : exitPC < 2 ^ 25)
    (hEnd : basePC + (relocR2Unit (r_A := r_A) hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂).length <
      2 ^ 25) :
    ((relocR2Unit (r_A := r_A) hr₂ phIdx basePC exitPC kiCapHubPC abortPC p₂).map
        ramInstrBits).sum ≤ relocPhaseBitsLowPC p₂ := by
  have hReg22 : ∀ i : Fin r₂, natFieldBits (fR (r_A := r_A) (embStage fb3aJ1 hr₂ i)).val ≤ 22 :=
    fun i => le_trans (natFieldBits_le_of_lt_pow (k := 10)
      (by simp only [fR, embStage, fb3aJ1, Fin.val_mk, Fin.val_one]; omega)) (by decide)
  exact relocR2Unit_instrSum_le_param hr₂ (2 ^ 25) 52 22 90 phIdx basePC exitPC kiCapHubPC
    abortPC p₂ (fun _ hv => le_trans (natFieldBits_le_of_lt_pow hv) (by decide))
    (by decide) (by decide) hReg22 (by decide) (by decide) hPh hKi hAb (by omega) hEx hEnd

end LowPCRelocBounds

/-! ## §2. Bank-`0..3` 1-Stage Model Machine (`FlatModel1Params`) & Low-PC Bit Bound -/

section FlatModel1Layout

/-- Full parameter bundle for the 1-stage Bank-`0..3` Catch-C abort-aware 6-cap flat linked
machine (`B_A` in Banks `0..1`, `R₂` in Bank `2`, scratch in Bank `3`). -/
structure FlatModel1Params where
  w : ℕ
  slotWords : ℕ
  n_ki : ℕ
  nIO : ℕ
  nAns : ℕ
  c_R2_cap : ℕ
  q_ro_cap : ℕ
  q_send_cap : ℕ
  q_recv_cap : ℕ
  q_on_cap : ℕ
  q_tot_cap : ℕ
  qTot_bh_cap : ℕ
  cnt0_cap : ℕ
  cnt1_cap : ℕ
  r_A : ℕ
  p_A : RAMProgram r_A
  R₂ : OracleRAMTransducer
  hr₂ : R₂.r ≤ 256

namespace FlatModel1Params

abbrev regs (M : FlatModel1Params) : ℕ := linkRegs rChain M.r_A

abbrev abortPC (_ : FlatModel1Params) : ℕ := 16
abbrev kiCapHubPC (_ : FlatModel1Params) : ℕ := 19
abbrev r2InitPC (_ : FlatModel1Params) : ℕ := 63
@[expose] def u2Init (M : FlatModel1Params) : ℕ := relocR2UnitLen M.hr₂ M.R₂.initP
@[expose] def u2Handle (M : FlatModel1Params) : ℕ := relocR2UnitLen M.hr₂ M.R₂.handleP
@[expose] def u2Fin (M : FlatModel1Params) : ℕ := relocR2UnitLen M.hr₂ M.R₂.finishP

abbrev r2HandlePC (M : FlatModel1Params) : ℕ := M.r2InitPC + M.u2Init
abbrev r2FinPC (M : FlatModel1Params) : ℕ := M.r2HandlePC + M.u2Handle
abbrev advQPC (M : FlatModel1Params) : ℕ := M.r2FinPC + M.u2Fin
abbrev advQRetPC (M : FlatModel1Params) : ℕ := M.advQPC + 68
abbrev advHaltPC (M : FlatModel1Params) : ℕ := M.advQRetPC + 53
abbrev finalHaltPC (M : FlatModel1Params) : ℕ := M.advHaltPC + 10
abbrev advBasePC (M : FlatModel1Params) : ℕ := M.finalHaltPC + 2

abbrev r2InitDisp (M : FlatModel1Params) : ℕ := relocR2DispPC M.r2InitPC M.R₂.initP
abbrev r2HandleDisp (M : FlatModel1Params) : ℕ := relocR2DispPC M.r2HandlePC M.R₂.handleP
abbrev r2FinDisp (M : FlatModel1Params) : ℕ := relocR2DispPC M.r2FinPC M.R₂.finishP
abbrev advDispPC (M : FlatModel1Params) : ℕ := advDispBasePC M.advBasePC M.p_A

@[expose] def bootConsts (M : FlatModel1Params) : List (Fin M.regs × ℕ) :=
  let m := 2 ^ M.w - 1
  [ (regZero, 0), (regOne, 1), (regW, M.w),
    (regBank, 2 * bankSz M.w), (regBankSz, bankSz M.w),
    (fbMaxKiLen, min (M.n_ki + 1) m),
    (fbCapR2Mp, min M.c_R2_cap m),
    (fbCapRo, min M.q_ro_cap m),
    (fbCapSend, min M.q_send_cap m),
    (fbCapRecv, min M.q_recv_cap m),
    (fbCapOn, min M.q_on_cap m),
    (fbCapTot, min M.q_tot_cap m),
    (fbBhTot, min M.qTot_bh_cap m),
    (fbKindCnt0, min M.cnt0_cap m),
    (fbKindCnt1, min M.cnt1_cap m) ]

/-- 16-instruction boot segment (`PC 0..15`), initializing constants and jumping to `r2InitPC = 63`. -/
@[expose] def bootSeg (M : FlatModel1Params) : RAMProgram M.regs :=
  (M.bootConsts.map fun kv => RAMInstr.const kv.1 kv.2) ++ [.jump M.r2InitPC]

/-- 3-instruction abort segment (`PC 16..18`), outputting `[false]`. -/
@[expose] def abortSeg (M : FlatModel1Params) : RAMProgram M.regs :=
  [ .const regAPtr (fb3aAbortSlot M.w M.slotWords),
    .store regAPtr regZero,
    .halt regAPtr regOne ]

/-- 44-instruction `KeyIndQuery` 5-cap Hub (`PC 19..62`, `.query` at `PC 55`). -/
@[expose] def kiCapHubSeg (M : FlatModel1Params) : RAMProgram M.regs :=
  kiCapHubCore M.abortPC M.kiCapHubPC ++
  idxTableCode (regHubCaller hrChain) regTmp1 0
    [M.r2InitDisp, M.r2HandleDisp, M.r2FinDisp] M.abortPC

@[expose] def r2InitSeg (M : FlatModel1Params) : RAMProgram M.regs :=
  relocR2Unit M.hr₂ 0 M.r2InitPC M.advBasePC M.kiCapHubPC M.abortPC M.R₂.initP

@[expose] def r2HandleSeg (M : FlatModel1Params) : RAMProgram M.regs :=
  relocR2Unit M.hr₂ 1 M.r2HandlePC M.advQRetPC M.kiCapHubPC M.abortPC M.R₂.handleP

@[expose] def r2FinSeg (M : FlatModel1Params) : RAMProgram M.regs :=
  relocR2Unit M.hr₂ 2 M.r2FinPC M.finalHaltPC M.kiCapHubPC M.abortPC M.R₂.finishP

/-- 68-instruction `B_A → R₂.handleP` query bridge with `nIO` + `fbKindGuardCode` at `advQPC`. -/
@[expose] def advQSeg (M : FlatModel1Params) : RAMProgram M.regs :=
  [ .copy regAdvSaveOut regAOut,
    .copy regAdvSaveRet regRetIdx,
    .copy regAdvSaveQLen regALen,
    .const regStage (fb3aAdvQSlot M.w M.slotWords),
    .const regSrcB 0 ] ++
  streamAppendCode regAPtr regALen regStage regSrcB regZero regOne regW
    regCur regTmp1 regTmp2 regTmp3 (M.advQPC + 5) ++
  [ .const regTmp1 (min M.nIO (2 ^ M.w - 1)),
    .branch (.lt regTmp1 regAdvSaveQLen) M.abortPC ] ++
  fbKindGuardCode M.abortPC (M.advQPC + 29) ++
  [ .const regBank (2 * bankSz M.w) ] ++
  ramLoadAtBankCode regStage regAdvSaveQLen (M.advQPC + 42) ++
  [ .jump M.r2HandlePC ]

/-- 53-instruction `R₂.handleP → B_A` answer bridge with Catch-C `regOutLen = 0` early-abort and
`nAns` length guard at `advQRetPC`. -/
@[expose] def advQRetSeg (M : FlatModel1Params) : RAMProgram M.regs :=
  [ .branch (.eq regOutLen regZero) M.abortPC,
    .const regTmp1 (min M.nAns (2 ^ M.w - 1)),
    .branch (.lt regTmp1 regOutLen) M.abortPC,
    .const regStage (fb3aAdvQSlot M.w M.slotWords),
    .copy regALen regAdvSaveQLen,
    .copy regAOut regAdvSaveOut ] ++
  concatPackToACode (M.advQRetPC + 6) ++
  [ .copy regRetIdx regAdvSaveRet,
    .jump M.advDispPC ]

/-- 10-instruction `B_A → R₂.finishP` halt bridge at `advHaltPC`. -/
@[expose] def advHaltSeg (M : FlatModel1Params) : RAMProgram M.regs :=
  extractBoolBitCode (sBit fb3aJ1) M.advHaltPC ++
  [ .const regBank (2 * bankSz M.w) ] ++
  loadBoolAtBankCode (sBit fb3aJ1) ++
  [ .jump M.r2FinPC ]

/-- 2-instruction `R₂.finishP` canonical `Bool` exit at `finalHaltPC`. -/
@[expose] def finalHaltSeg (M : FlatModel1Params) : RAMProgram M.regs :=
  [ .branch (.eq regOutLen regZero) M.abortPC,
    .halt regOutPtr regOne ]

/-- Compiled Banks-`0..1` adversary `p_A` placed LAST at `advBasePC`. -/
@[expose] def advSeg (M : FlatModel1Params) : RAMProgram M.regs :=
  compileAdvUnit (fA (r_R := rChain)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
    M.advBasePC M.advQPC M.advHaltPC M.abortPC M.p_A

/-- Complete right-associated Bank-`0..3` 1-stage linked program `M.prog` (`O(1)` WHNF). -/
@[expose] def prog (M : FlatModel1Params) : RAMProgram M.regs :=
  M.bootSeg ++ (M.abortSeg ++ (M.kiCapHubSeg ++
  (M.r2InitSeg ++ (M.r2HandleSeg ++ (M.r2FinSeg ++
  (M.advQSeg ++ (M.advQRetSeg ++ (M.advHaltSeg ++ (M.finalHaltSeg ++
  M.advSeg)))))))))

@[simp] theorem bootSeg_length (M : FlatModel1Params) : M.bootSeg.length = 16 := rfl
@[simp] theorem abortSeg_length (M : FlatModel1Params) : M.abortSeg.length = 3 := rfl
@[simp] theorem kiCapHubSeg_length (M : FlatModel1Params) : M.kiCapHubSeg.length = 44 := by
  simp [kiCapHubSeg]
@[simp] theorem r2InitSeg_length (M : FlatModel1Params) : M.r2InitSeg.length = M.u2Init :=
  relocR2Unit_length M.hr₂ _ _ _ _ _ _
@[simp] theorem r2HandleSeg_length (M : FlatModel1Params) : M.r2HandleSeg.length = M.u2Handle :=
  relocR2Unit_length M.hr₂ _ _ _ _ _ _
@[simp] theorem r2FinSeg_length (M : FlatModel1Params) : M.r2FinSeg.length = M.u2Fin :=
  relocR2Unit_length M.hr₂ _ _ _ _ _ _
@[simp] theorem advQSeg_length (M : FlatModel1Params) : M.advQSeg.length = 68 := by simp [advQSeg]
@[simp] theorem advQRetSeg_length (M : FlatModel1Params) : M.advQRetSeg.length = 53 := by
  simp [advQRetSeg]
@[simp] theorem advHaltSeg_length (M : FlatModel1Params) : M.advHaltSeg.length = 10 := by
  simp [advHaltSeg]
@[simp] theorem finalHaltSeg_length (M : FlatModel1Params) : M.finalHaltSeg.length = 2 := rfl

theorem pcEqs (M : FlatModel1Params) :
    M.abortPC = 16 ∧ M.kiCapHubPC = 19 ∧ M.r2InitPC = 63 ∧
    M.r2HandlePC = M.r2InitPC + M.u2Init ∧ M.r2FinPC = M.r2HandlePC + M.u2Handle ∧
    M.advQPC = M.r2FinPC + M.u2Fin ∧ M.advQRetPC = M.advQPC + 68 ∧
    M.advHaltPC = M.advQRetPC + 53 ∧ M.finalHaltPC = M.advHaltPC + 10 ∧
    M.advBasePC = M.finalHaltPC + 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem prog_segments (M : FlatModel1Params) :
    ProgAt M.prog 0 M.bootSeg ∧
    ProgAt M.prog M.abortPC M.abortSeg ∧
    ProgAt M.prog M.kiCapHubPC M.kiCapHubSeg ∧
    ProgAt M.prog M.r2InitPC M.r2InitSeg ∧
    ProgAt M.prog M.r2HandlePC M.r2HandleSeg ∧
    ProgAt M.prog M.r2FinPC M.r2FinSeg ∧
    ProgAt M.prog M.advQPC M.advQSeg ∧
    ProgAt M.prog M.advQRetPC M.advQRetSeg ∧
    ProgAt M.prog M.advHaltPC M.advHaltSeg ∧
    ProgAt M.prog M.finalHaltPC M.finalHaltSeg ∧
    ProgAt M.prog M.advBasePC M.advSeg := by
  have hAll : ProgAt M.prog 0 M.prog := fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi]
  dsimp only [prog] at hAll
  obtain ⟨p0, t1⟩ := ProgAt.split_append hAll
  obtain ⟨p1, t2⟩ := ProgAt.split_append t1
  obtain ⟨p2, t3⟩ := ProgAt.split_append t2
  obtain ⟨p3, t4⟩ := ProgAt.split_append t3
  obtain ⟨p4, t5⟩ := ProgAt.split_append t4
  obtain ⟨p5, t6⟩ := ProgAt.split_append t5
  obtain ⟨p6, t7⟩ := ProgAt.split_append t6
  obtain ⟨p7, t8⟩ := ProgAt.split_append t7
  obtain ⟨p8, t9⟩ := ProgAt.split_append t8
  obtain ⟨p9, p10⟩ := ProgAt.split_append t9
  have hCast : ∀ {a b : ℕ} {xs : RAMProgram M.regs},
      ProgAt M.prog a xs → a = b → ProgAt M.prog b xs := fun h heq => heq ▸ h
  refine ⟨p0,
    hCast p1 (by simp), hCast p2 (by simp), hCast p3 (by simp), hCast p4 (by simp),
    hCast p5 (by simp), hCast p6 (by simp), hCast p7 (by simp), hCast p8 (by simp),
    hCast p9 (by simp), hCast p10 (by simp)⟩

theorem prog_length_eq (M : FlatModel1Params) : M.prog.length = M.advBasePC + M.advSeg.length := by
  have hPC := M.pcEqs
  simp only [prog, List.length_append, bootSeg_length, abortSeg_length, kiCapHubSeg_length,
    r2InitSeg_length, r2HandleSeg_length, r2FinSeg_length, advQSeg_length, advQRetSeg_length,
    advHaltSeg_length, finalHaltSeg_length]
  omega

/-- Tight low-PC (`< 2 ^ 25`) flat 1-stage description-bit bound. -/
theorem ramProgramBits_prog_le_lowPC (M : FlatModel1Params) {D_A : ℕ}
    (G : FB3AGeom M.w M.slotWords)
    (hpA : ramProgramBits M.p_A ≤ D_A)
    (hLowPC : 27 * (M.R₂.initP.length + M.R₂.handleP.length + M.R₂.finishP.length) + 1000 < 2 ^ 25)
    (hPCImm : 27 * (M.R₂.initP.length + M.R₂.handleP.length + M.R₂.finishP.length) +
        12 * D_A + 1000 < immCapC) :
    ramProgramBits M.prog + (BitCodec.encode false).length ≤
      512 * D_A + relocTransducer1BitsLowPC M.R₂ + 140000 := by
  have hPC := M.pcEqs
  have hPow192 : 2 ^ M.w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) G.hw_hi
  have h2wImm : 2 ^ M.w < immCapC := by unfold immCapC; omega
  have hBkLt : bankSz M.w < immCapC := by have := G.pow_eq; omega
  have h2BkLt : 2 * bankSz M.w < immCapC := by have := G.pow_eq; omega
  have hpALen : M.p_A.length ≤ D_A := by
    have := ramInstrBits_len_le M.p_A; unfold ramProgramBits at hpA; omega
  have hu2I : M.u2Init ≤ 27 * M.R₂.initP.length + 1 := M.r2InitSeg_length ▸ relocR2Unit_length_le M.hr₂ _ _ _ _ _ _
  have hu2H : M.u2Handle ≤ 27 * M.R₂.handleP.length + 1 := M.r2HandleSeg_length ▸ relocR2Unit_length_le M.hr₂ _ _ _ _ _ _
  have hu2F : M.u2Fin ≤ 27 * M.R₂.finishP.length + 1 := M.r2FinSeg_length ▸ relocR2Unit_length_le M.hr₂ _ _ _ _ _ _
  have hAdvBaseLow : M.advBasePC < 2 ^ 25 := by omega
  have hAdvBaseImm : M.advBasePC < immCapC := by unfold immCapC; omega
  have hQH0 := advSites_sum_le 0 M.p_A
  have hAdvLen : M.advSeg.length ≤ 12 * D_A + 2 := by
    have h1 := compileAdvUnit_length_le (fA (r_R := rChain)) regAPtr regALen regAOut regRetIdx
      regTmp1 regSrcB M.advBasePC M.advQPC M.advHaltPC M.abortPC M.p_A
    change (compileAdvUnit _ _ _ _ _ _ _ _ _ _ _ M.p_A).length ≤ _; omega
  have hDispAdvImm : M.advDispPC < immCapC := by unfold advDispPC advDispBasePC; omega
  have hProgLenImm : M.prog.length < immCapC := by rw [M.prog_length_eq]; omega
  have hSmallC : ∀ {seg : RAMProgram M.regs}, ProgSmallC seg →
      (seg.map ramInstrBits).sum ≤ 500 * seg.length := ramInstrBits_sum_le_of_progSmallC
  have hSysS : ∀ k (hk : k < 22), RegSmall (sysReg (r_R := rChain) (r_A := M.r_A) k hk) = true := fun _ hk => regSmall_sys hk
  have hRS : ∀ j : Fin rChain, RegSmall (fR (r_A := M.r_A) j) = true := regSmall_fR_chain
  have hMinLt : ∀ v, min v (2 ^ M.w - 1) < immCapC := fun v => lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  have hC0 : (0 : ℕ) < immCapC := by unfold immCapC; decide
  have hC1 : (1 : ℕ) < immCapC := by unfold immCapC; decide
  have hCAb : M.abortPC < immCapC := by unfold immCapC; omega
  have hWLt : M.w < immCapC := by have := G.hw_hi; unfold immCapC; omega
  have hBootS : ProgSmallC M.bootSeg := bootSeg_progSmallC M.bootConsts M.r2InitPC
    (by simp [bootConsts, fbMaxKiLen, fbCapR2Mp, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot,
      fbBhTot, fbKindCnt0, fbKindCnt1, hSysS, hRS, hC0, hC1, hWLt, h2BkLt, hBkLt, hMinLt])
    (by unfold r2InitPC immCapC; decide)
  have hKiHubS : ProgSmallC M.kiCapHubSeg :=
    progSmallC_append (kiCapHubCore_progSmallC hCAb (by omega))
      (idxTable3_progSmallC (regHubCaller hrChain) _ _ (hRS _) rfl hCAb fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        have := relocR2BodyLen_le_unitLen M.hr₂ M.R₂.initP
        have := relocR2BodyLen_le_unitLen M.hr₂ M.R₂.handleP
        have := relocR2BodyLen_le_unitLen M.hr₂ M.R₂.finishP
        rcases ht with rfl | rfl | rfl <;>
          (dsimp only [r2InitDisp, r2HandleDisp, r2FinDisp, relocR2DispPC, u2Init, u2Handle, u2Fin] at *; omega))
  have hAdvQS : ProgSmallC M.advQSeg :=
    progSmallC_append (progSmallC_append (progSmallC_append (progSmallC_append
      (progSmallC_append (progSmallC_append
        (by simp [ProgSmallC, InstrSmallC, fb3aAdvQSlot, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen,
          hSysS, hRS, hC0, fb3aSlot_lt_immCapC G (s := 0) (by decide)])
        (streamAppendCode_progSmallC _ _ _ _ _ _ _ _ _ _ _ _
          (hSysS _ _) (hSysS _ _) (hSysS _ _) (hSysS _ _) (hSysS _ _) (hSysS _ _) (hSysS _ _)
          (hSysS _ _) (hSysS _ _) (hSysS _ _) (hSysS _ _) (by omega)))
        (by simp [ProgSmallC, InstrSmallC, regAdvSaveQLen, hSysS, hRS, hMinLt, hCAb]))
        (fbKindGuardCode_progSmallC hCAb (by omega)))
        (by simp [ProgSmallC, InstrSmallC, hSysS, h2BkLt]))
        (ramLoadAtBankCode_progSmallC _ _ _ (hSysS _ _) (hRS _) (by omega)))
        (by simp [ProgSmallC, InstrSmallC]; omega)
  have hAdvQRetS : ProgSmallC M.advQRetSeg :=
    progSmallC_append (progSmallC_append
      (by simp [ProgSmallC, InstrSmallC, fb3aAdvQSlot, regAdvSaveQLen, regAdvSaveOut, hSysS, hRS,
        hMinLt, hCAb, fb3aSlot_lt_immCapC G (s := 0) (by decide)])
      (concatPackToACode_progSmallC (by omega)))
      (by simp [ProgSmallC, InstrSmallC, regAdvSaveRet, hSysS, hRS, hDispAdvImm])
  have hR2I : (M.r2InitSeg.map ramInstrBits).sum ≤ relocPhaseBitsLowPC M.R₂.initP :=
    relocR2Unit_instrSum_le_lowPC M.hr₂ 0 _ _ _ _ _ (by decide) (by omega) (by omega) hAdvBaseLow
      (by change M.r2InitPC + M.r2InitSeg.length < 2 ^ 25; rw [M.r2InitSeg_length]; omega)
  have hR2H : (M.r2HandleSeg.map ramInstrBits).sum ≤ relocPhaseBitsLowPC M.R₂.handleP :=
    relocR2Unit_instrSum_le_lowPC M.hr₂ 1 _ _ _ _ _ (by decide) (by omega) (by omega) (by omega)
      (by change M.r2HandlePC + M.r2HandleSeg.length < 2 ^ 25; rw [M.r2HandleSeg_length]; omega)
  have hR2F : (M.r2FinSeg.map ramInstrBits).sum ≤ relocPhaseBitsLowPC M.R₂.finishP :=
    relocR2Unit_instrSum_le_lowPC M.hr₂ 2 _ _ _ _ _ (by decide) (by omega) (by omega) (by omega)
      (by change M.r2FinPC + M.r2FinSeg.length < 2 ^ 25; rw [M.r2FinSeg_length]; omega)
  have hAdvBits : (M.advSeg.map ramInstrBits).sum ≤ 512 * (M.p_A.map ramInstrBits).sum + 456 :=
    compileAdvUnit_instrSum_le_chain M.advBasePC M.advQPC M.advHaltPC M.abortPC M.p_A
      (by change M.advBasePC + M.advSeg.length ≤ 2 ^ 198; rw [← M.prog_length_eq]; unfold immCapC at hProgLenImm; omega)
      (by unfold immCapC at hAdvBaseImm; omega) (by unfold immCapC at hAdvBaseImm; omega) (by omega)
  have hSumA : (M.p_A.map ramInstrBits).sum + natFieldBits M.r_A ≤ D_A := by
    unfold ramProgramBits at hpA; omega
  have hSumProg : (M.prog.map ramInstrBits).sum ≤
      512 * (M.p_A.map ramInstrBits).sum + relocTransducer1BitsLowPC M.R₂ + 98456 := by
    have hb0 := hSmallC hBootS; rw [M.bootSeg_length] at hb0
    have hb1 : (M.abortSeg.map ramInstrBits).sum ≤ 500 * 3 := by
      simpa [abortSeg, fb3aAbortSlot] using
        hSmallC (abortSeg_progSmallC (fb3aSlot_lt_immCapC G (s := 4) (by decide)))
    have hb2 := hSmallC hKiHubS; rw [M.kiCapHubSeg_length] at hb2
    have hb6 := hSmallC hAdvQS; rw [M.advQSeg_length] at hb6
    have hb7 := hSmallC hAdvQRetS; rw [M.advQRetSeg_length] at hb7
    have hb8 : (M.advHaltSeg.map ramInstrBits).sum ≤ 500 * 10 := by
      simpa [advHaltSeg, extractBoolBitCode, loadBoolAtBankCode] using
        hSmallC (haltBridge_progSmallC (sBit fb3aJ1) M.advHaltPC (2 * bankSz M.w) M.r2FinPC
          (hRS _) (by omega) h2BkLt (by omega))
    have hb9 : (M.finalHaltSeg.map ramInstrBits).sum ≤ 500 * 2 := by
      simpa [finalHaltSeg] using hSmallC (finalHaltSeg_progSmallC hCAb)
    unfold prog relocTransducer1BitsLowPC
    simp only [List.map_append, List.sum_append]
    clear * - hb0 hb1 hb2 hR2I hR2H hR2F hb6 hb7 hb8 hb9 hAdvBits
    omega
  have hRegsBit : natFieldBits M.regs ≤ natFieldBits M.r_A + 26 := by
    have hEq : M.regs = 2198 + M.r_A := by unfold regs linkRegs rChain; omega
    rw [hEq]; exact RelocTight.natFieldBits_add_le_small (by decide : 2198 < 2 ^ 12) M.r_A
  have hLenBits : natFieldBits M.prog.length ≤ 392 := by
    unfold immCapC at hProgLenImm; exact le_trans (natFieldBits_le_of_lt_pow hProgLenImm) (by decide)
  have hEncFalse : (BitCodec.encode false).length = 1 := rfl
  unfold ramProgramBits
  clear * - hSumProg hRegsBit hSumA hLenBits hEncFalse
  omega

/-! ## §3. `Bank3CapLayout` Instantiation & Unconditional 6-Cap Certificate -/

@[expose] def allMPrimBlocks (M : FlatModel1Params) : List (MPrimBlock M.r_A) :=
  r2ThreeBlocks M.hr₂ M.r2InitPC M.r2HandlePC M.r2FinPC M.R₂.initP M.R₂.handleP M.R₂.finishP

/-- `Bank3CapLayout` instance for `FlatModel1Params` (`c_R1_cap = 0`, `bootLen = 16`, `kiHubPC = 19`). -/
@[expose] def capLayout (M : FlatModel1Params) : Bank3CapLayout :=
  { w := M.w, n_ki := M.n_ki, r_A := M.r_A, abortPC := M.abortPC, kiHubPC := M.kiCapHubPC
    c_R1_cap := 0, c_R2_cap := M.c_R2_cap, q_ro_cap := M.q_ro_cap, q_send_cap := M.q_send_cap
    q_recv_cap := M.q_recv_cap, q_on_cap := M.q_on_cap, q_tot_cap := M.q_tot_cap
    bootConsts := M.bootConsts, bootJumpPC := M.r2InitPC, prog := M.prog
    allMPrimBlocks := M.allMPrimBlocks }

private theorem allMPrimBlocks_gap_eq (M : FlatModel1Params) {b₁ b₂ : MPrimBlock M.r_A}
    (h1 : b₁ ∈ M.allMPrimBlocks) (h2 : b₂ ∈ M.allMPrimBlocks) :
    b₁ = b₂ ∨ b₁.startPC + 14 ≤ b₂.startPC ∨ b₂.startPC + 14 ≤ b₁.startPC := by
  have hPC := M.pcEqs
  have := relocR2BodyLen_le_unitLen M.hr₂ M.R₂.initP
  have := relocR2BodyLen_le_unitLen M.hr₂ M.R₂.handleP
  exact r2ThreeBlocks_gap_eq M.hr₂ (by dsimp [u2Init] at *; omega) (by dsimp [u2Handle] at *; omega) h1 h2

private theorem safeTarget_of_ge_advQ (M : FlatModel1Params) {t : ℕ} (ht : M.advQPC ≤ t) :
    M.capLayout.SafeJumpTarget t := by
  have hPC := M.pcEqs
  have := relocR2BodyLen_le_unitLen M.hr₂ M.R₂.initP
  have := relocR2BodyLen_le_unitLen M.hr₂ M.R₂.handleP
  have := relocR2BodyLen_le_unitLen M.hr₂ M.R₂.finishP
  have hBL : M.capLayout.bootLen = 16 := rfl; have hKH : M.capLayout.kiHubPC = 19 := rfl
  refine ⟨by omega, by omega, fun b hb hIn => ?_⟩
  rcases r2ThreeBlocks_mem_cases M.hr₂ hb with h | h | h <;>
    (dsimp only [u2Init, u2Handle, u2Fin] at *; omega)

local macro "m1_not_prot" : tactic =>
  `(tactic| (
    apply isAnyProtectedReg_false_of_val
    simp only [regAPtr, regALen, regAOut, regRetIdx, regBank, regStage, regSrcB, regCur,
      regTmp1, regTmp2, regTmp3, regAdvSaveOut, regAdvSaveRet, regAdvSaveQLen,
      fbBhTot, fbKindCnt0, fbKindCnt1, sBit, fb3aJ1, sysReg, fR, Fin.val_mk]
    decide))

local macro "m1_pa_simp" : tactic =>
  `(tactic| (
    simp only [ProgAllowed, InstrAllowed, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Bool.not_eq_true', and_self, and_true, true_and]
    repeat' (first | with_reducible assumption | apply And.intro)
    all_goals first | with_reducible assumption | m1_not_prot | exact trivial))

private theorem advQSeg_progAllowed (M : FlatModel1Params) :
    ProgAllowed (fun rg => !isAnyProtectedReg rg) M.capLayout.SafeJumpTarget M.advQSeg := by
  have hPC := M.pcEqs
  have hBL : M.capLayout.bootLen = 16 := rfl; have hKH : M.capLayout.kiHubPC = 19 := rfl
  have hL0 : relocR2BodyLen M.R₂.initP ≤ M.u2Init := relocR2BodyLen_le_unitLen M.hr₂ M.R₂.initP
  have hSAb : M.capLayout.SafeJumpTarget M.abortPC :=
    ⟨by omega, by omega, fun b hb hIn => by rcases r2ThreeBlocks_mem_cases M.hr₂ hb with h | h | h <;> omega⟩
  have hSR2H : M.capLayout.SafeJumpTarget M.r2HandlePC :=
    ⟨by omega, by omega, fun b hb hIn => by rcases r2ThreeBlocks_mem_cases M.hr₂ hb with h | h | h <;> omega⟩
  have hSGe := fun t (ht : M.advQPC ≤ t) => M.safeTarget_of_ge_advQ ht
  have hS10 := hSGe (M.advQPC + 29 + 10) (by omega)
  have hS12 := hSGe (M.advQPC + 29 + 12) (by omega)
  unfold advQSeg fbKindGuardCode
  refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
    (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · m1_pa_simp
  · exact streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ _
      (not_prot_sys 20 (by decide) (by decide)) (not_prot_sys 19 (by decide) (by decide))
      (not_prot_sys 16 (by decide) (by decide)) (not_prot_sys 17 (by decide) (by decide))
      (not_prot_sys 18 (by decide) (by decide))
      (hSGe _ (by omega)) (hSGe _ (by omega)) (hSGe _ (by omega)) (hSGe _ (by omega))
  · m1_pa_simp
  · m1_pa_simp
  · m1_pa_simp
  · exact ramLoadAtBankCode_progAllowed _ _ _
      (not_prot_sys 20 (by decide) (by decide)) (not_prot_sys 15 (by decide) (by decide))
      (not_prot_sys 19 (by decide) (by decide)) (not_prot_sys 16 (by decide) (by decide))
      (not_prot_sys 17 (by decide) (by decide)) (not_prot_sys 18 (by decide) (by decide))
      fun t ht _ => hSGe t (by omega)
  · m1_pa_simp

private theorem m1_classify_inert (M : FlatModel1Params) {pc : ℕ}
    (h16 : M.capLayout.bootLen ≤ pc) (hlt : pc < M.prog.length)
    (hKi : ¬ (M.capLayout.kiHubPC ≤ pc ∧ pc ≤ M.capLayout.kiHubPC + 36))
    (hMp : M.capLayout.findMPrimBlock pc = none) :
    ∃ ins, M.prog[pc]? = some ins ∧
      InstrAllowed (fun rg => !isAnyProtectedReg rg) M.capLayout.SafeJumpTarget ins := by
  have hPC := M.pcEqs; have hProgLen := M.prog_length_eq
  obtain ⟨_, hAbP, hKiHubP, hR2IP, hR2HP, hR2FP, hAdvQP, hAdvQRetP, hAdvHaltP, hFinHaltP, hAdvP⟩ :=
    M.prog_segments
  have hL0 : relocR2BodyLen M.R₂.initP ≤ M.u2Init := relocR2BodyLen_le_unitLen M.hr₂ M.R₂.initP
  have hL1 : relocR2BodyLen M.R₂.handleP ≤ M.u2Handle := relocR2BodyLen_le_unitLen M.hr₂ M.R₂.handleP
  have hL2 : relocR2BodyLen M.R₂.finishP ≤ M.u2Fin := relocR2BodyLen_le_unitLen M.hr₂ M.R₂.finishP
  have hBL : M.capLayout.bootLen = 16 := rfl; have hKH : M.capLayout.kiHubPC = 19 := rfl
  have hSAb : M.capLayout.SafeJumpTarget M.abortPC :=
    ⟨by omega, by omega, fun b hb hIn => by rcases r2ThreeBlocks_mem_cases M.hr₂ hb with h | h | h <;> omega⟩
  have hSKi : M.capLayout.SafeJumpTarget M.capLayout.kiHubPC :=
    ⟨by omega, by omega, fun b hb hIn => by rcases r2ThreeBlocks_mem_cases M.hr₂ hb with h | h | h <;> omega⟩
  have hSGe := fun t (ht : M.advQPC ≤ t) => M.safeTarget_of_ge_advQ ht
  have hFind : ∀ b ∈ M.capLayout.allMPrimBlocks, ∀ pc, b.startPC ≤ pc → pc ≤ b.startPC + 6 →
      M.capLayout.findMPrimBlock pc = some b := fun b hb pc h1 h2 =>
    M.capLayout.findMPrimBlock_eq_some_of_gap (fun _ h1 _ h2 => M.allMPrimBlocks_gap_eq h1 h2) hb h1 h2
  have hSafeR2Pt : ∀ (t : ℕ), (t = M.r2InitDisp ∨ t = M.r2HandleDisp ∨ t = M.r2FinDisp ∨ t = M.r2FinPC) →
      M.capLayout.SafeJumpTarget t := fun t ht => by
    refine ⟨by rcases ht with rfl | rfl | rfl | rfl <;>
        ((try dsimp only [r2InitDisp, r2HandleDisp, r2FinDisp, relocR2DispPC]); omega),
      by rcases ht with rfl | rfl | rfl | rfl <;>
        ((try dsimp only [r2InitDisp, r2HandleDisp, r2FinDisp, relocR2DispPC]); omega),
      fun b hb hIn => by
        rcases r2ThreeBlocks_mem_cases M.hr₂ hb with h | h | h <;>
          rcases ht with rfl | rfl | rfl | rfl <;>
          ((try dsimp only [r2InitDisp, r2HandleDisp, r2FinDisp, relocR2DispPC] at hIn); omega)⟩
  by_cases c1 : pc < 19
  · refine progAllowed_getElem hAbP ?_ (by omega) (by rw [M.abortSeg_length]; omega)
    unfold abortSeg; m1_pa_simp
  · by_cases c2 : pc < 63
    · exact kiCapHubSeg_idx_inert M.capLayout hKiHubP hSAb
        (hSafeR2Pt _ (Or.inl rfl)) (hSafeR2Pt _ (Or.inr (Or.inl rfl))) (hSafeR2Pt _ (Or.inr (Or.inr (Or.inl rfl))))
        (by omega) (by omega)
    · by_cases c5 : pc < M.advQPC
      · exact r2ThreePhases_classify_inert M.capLayout M.hr₂ (b0 := M.r2InitPC) (u0 := M.u2Init)
          (u1 := M.u2Handle) (u2 := M.u2Fin) (e0 := M.advBasePC) (e1 := M.advQRetPC) (e2 := M.finalHaltPC)
          (by omega) (by omega) hL0 hL1 hL2 hSKi hSAb (hSGe _ (by omega)) (hSGe _ (by omega)) (hSGe _ (by omega))
          hFind (fun _ hb => hb) (fun _ hb => Or.inr hb)
          hR2IP hR2HP hR2FP M.r2InitSeg_length M.r2HandleSeg_length M.r2FinSeg_length (by omega) c5 hMp
      · by_cases c6 : pc < M.advQRetPC
        · exact progAllowed_getElem hAdvQP M.advQSeg_progAllowed (by omega) (by rw [M.advQSeg_length]; omega)
        · by_cases c7 : pc < M.advHaltPC
          · refine progAllowed_getElem hAdvQRetP ?_ (by omega) (by rw [M.advQRetSeg_length]; omega)
            have hSDisp := hSGe M.advDispPC (by dsimp only [advDispPC]; unfold advDispBasePC; omega)
            unfold advQRetSeg
            refine progAllowed_append (progAllowed_append ?_ ?_) ?_
            · m1_pa_simp
            · exact concatPackToACode_progAllowed _
                (not_prot_sys 20 (by decide) (by decide)) (not_prot_sys 19 (by decide) (by decide))
                (not_prot_sys 16 (by decide) (by decide)) (not_prot_sys 17 (by decide) (by decide))
                (not_prot_sys 18 (by decide) (by decide)) fun t ht _ => hSGe t (by omega)
            · m1_pa_simp
          · by_cases c8 : pc < M.finalHaltPC
            · exact progAllowed_getElem hAdvHaltP
                (haltBridge_progAllowed (sBit fb3aJ1) M.advHaltPC (2 * bankSz M.w) M.r2FinPC
                  (by m1_not_prot) (hSGe (M.advHaltPC + 5) (by omega)) (hSafeR2Pt _ (Or.inr (Or.inr (Or.inr rfl)))))
                (by omega) (by rw [M.advHaltSeg_length]; omega)
            · by_cases c9 : pc < M.advBasePC
              · refine progAllowed_getElem hFinHaltP ?_ (by omega) (by rw [M.finalHaltSeg_length]; omega)
                unfold finalHaltSeg; m1_pa_simp
              · exact progAllowed_getElem hAdvP
                  (advSeg_progAllowed (hSGe _ (by omega)) (hSGe _ (by omega)) hSAb fun t ht => hSGe t (by omega))
                  (by omega) (by omega)

theorem capLayoutValid (M : FlatModel1Params) : Bank3CapLayoutValid M.capLayout := by
  have hPC := M.pcEqs
  obtain ⟨hBootP, _, hKiSeg, hR2IP, hR2HP, hR2FP, _⟩ := M.prog_segments
  obtain ⟨hKiCore, _⟩ := ProgAt.split_append hKiSeg
  have hNd : (M.bootConsts.map Prod.fst).Nodup := bootConsts_nodup_of_vals M.bootConsts (by
    simp only [bootConsts, List.map_cons, List.map_nil, regZero, regOne, regW, regBank,
      regBankSz, fbMaxKiLen, fbCapR2Mp, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot,
      fbBhTot, fbKindCnt0, fbKindCnt1, sysReg, fR]; decide)
  have hNoR1 : (fbCapR1Mp (r_A := M.r_A)) ∉ M.bootConsts.map Prod.fst := fun hIn => by
    have hVal : (fbCapR1Mp (r_A := M.r_A)).val ∈ M.bootConsts.map (fun kv => kv.1.val) := by
      rw [show M.bootConsts.map (fun kv => kv.1.val) = (M.bootConsts.map Prod.fst).map Fin.val by
        simp [List.map_map, Function.comp_def]]
      exact List.mem_map_of_mem hIn
    simp only [bootConsts, List.map_cons, List.map_nil, regZero, regOne, regW, regBank, regBankSz,
      fbMaxKiLen, fbCapR1Mp, fbCapR2Mp, fbCapRo, fbCapSend, fbCapRecv, fbCapOn, fbCapTot, fbBhTot,
      fbKindCnt0, fbKindCnt1, sysReg, fR] at hVal
    revert hVal; decide
  have hMemB : ∀ {k v}, (k, v) ∈ M.bootConsts →
      M.bootConsts.foldl (fun acc kv => Function.update acc kv.1 kv.2) (fun _ => 0) k = v :=
    fun hm => foldl_update_eq_of_mem_nodup M.bootConsts _ _ _ hm hNd
  have hMemLe : ∀ {k v}, (k, min v (2 ^ M.w - 1)) ∈ M.bootConsts →
      M.bootConsts.foldl (fun acc kv => Function.update acc kv.1 kv.2) (fun _ => 0) k ≤ v :=
    fun hm => (hMemB hm).le.trans (Nat.min_le_left _ _)
  have hZeroR1 : M.bootConsts.foldl (fun acc kv => Function.update acc kv.1 kv.2) (fun _ => 0) fbCapR1Mp = 0 :=
    foldl_update_eq_of_not_mem M.bootConsts _ fbCapR1Mp hNoR1
  have hBL : M.capLayout.bootLen = 16 := rfl; have hKH : M.capLayout.kiHubPC = 19 := rfl
  have hBJ : M.capLayout.bootJumpPC = M.r2InitPC := rfl
  have hAbPC : M.capLayout.abortPC = 16 := rfl
  have hL0 := relocR2BodyLen_le_unitLen M.hr₂ M.R₂.initP
  have hL1 := relocR2BodyLen_le_unitLen M.hr₂ M.R₂.handleP
  refine
    { bootLen_le_kiHub := by omega
      boot_progAt := hBootP
      bootJump_safe := ⟨by omega, by omega, fun b hb hIn => by rcases r2ThreeBlocks_mem_cases M.hr₂ hb with h | h | h <;> omega⟩
      bootConsts_final := by
        dsimp only [capLayout]
        exact ⟨hMemB (by simp [bootConsts]), hMemB (by simp [bootConsts]), hMemB (by simp [bootConsts]),
          hMemB (by simp [bootConsts]), hZeroR1.le, hMemLe (by simp [bootConsts]),
          hMemLe (by simp [bootConsts]), hMemLe (by simp [bootConsts]), hMemLe (by simp [bootConsts]),
          hMemLe (by simp [bootConsts]), hMemLe (by simp [bootConsts])⟩
      abort_safe := ⟨by omega, by omega, fun b hb hIn => by rcases r2ThreeBlocks_mem_cases M.hr₂ hb with h | h | h <;> omega⟩
      kiHubExit_safe := ⟨by omega, by omega, fun b hb hIn => by rcases r2ThreeBlocks_mem_cases M.hr₂ hb with h | h | h <;> omega⟩
      kiHubCore_progAt := hKiCore
      kiHub_disjoint_mprim := fun b hb => Or.inr (by rcases r2ThreeBlocks_mem_cases M.hr₂ hb with h | h | h <;> omega)
      mprim_ge_boot := fun b hb => by rcases r2ThreeBlocks_mem_cases M.hr₂ hb with h | h | h <;> omega
      mprim_gap := fun b₁ h1 b₂ h2 => M.allMPrimBlocks_gap_eq h1 h2
      mprim_progAt := fun b hb =>
        r2ThreeBlocks_mprim_valid M.capLayout M.hr₂ (by omega) (by omega)
          (by dsimp [u2Init] at *; omega) (by dsimp [u2Handle] at *; omega)
          hR2IP hR2HP hR2FP (fun _ h1 _ h2 => M.allMPrimBlocks_gap_eq h1 h2) hb hb
      classify_inert := fun h16 hlt hKi hMp => M.m1_classify_inert h16 hlt hKi hMp }

/-- Master unconditional syntactic 6-cap `QueryBounded` + `AllGameQueriesFit` + direct
`KeyIndMPrimProgQueryBounded` + `AllMPrimKeyIndQueriesFit` certificate for `FlatModel1Params.prog`. -/
theorem queryBounded_and_fit_prog {S : Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (M : FlatModel1Params) (MP : ModelPrimBundle ℓ Pt) (b_ki : QueryBudget)
    (hw11 : 11 ≤ M.w)
    (hCaps : M.q_ro_cap ≤ b_ki.q_ro ∧ M.q_send_cap ≤ S.N_send_tot ∧
      M.q_recv_cap ≤ S.N_recv_tot ∧ M.q_tot_cap ≤ b_ki.q_total ∧ M.q_on_cap ≤ b_ki.q_on)
    (maxTime : ℕ) :
    let g : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool :=
      fun x => evalOracleRAM M.w RAMMacros.none M.prog false maxTime x
    let oa := simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (g ())
    QueryBounded (⟨oa⟩ : KeyIndAdversary S) b_ki ∧
    AllGameQueriesFit M.n_ki oa ∧
    KeyIndMPrimProgQueryBounded ℓ Pt S b_ki M.c_R2_cap (g ()) ∧
    AllMPrimKeyIndQueriesFit ℓ Pt S M.n_ki (g ()) := by
  simpa only [capLayout, Nat.zero_add] using
    M.capLayoutValid.queryBounded_and_fit_prog_direct MP b_ki hw11 hCaps maxTime

end FlatModel1Params

end FlatModel1Layout

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatModel1Caps
