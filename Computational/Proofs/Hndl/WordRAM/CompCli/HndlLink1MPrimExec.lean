/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimProg -- proof-setup: allow-public-import HMCfg, HMProg, HMReg, HndlMPrim1Layout, hndlMPrim1Prog appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs -- proof-setup: allow-public-import MPrimChalHonest, embedChalHndl appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Single-Stage HNDL `MPrim` Passthrough Linker: Gadget & Phase Execution (`HndlLink1MPrimExec`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Provides the atomic execution lemmas and `R`-phase engines for `hndlMPrim1Prog`:

1. **Geometry & Global Invariant (§1):**
   `HMGeom`, `HMGlobalInv`, `hmAbort_exec`, `hmBoot_exec`, `hmDispatch3Left_exec`, and
   `hmAdvDisp_exec`.
2. **`R`-Query Handler, `hmHdlExit`, & `p_B` Handler Execution (§2):**
   `hmRQueryHandler_exec`, `hmHdlExit_exec`, `hmAdvQHandler_mprim_exec`, `hmAdvQHandler_ki_exec`,
   and `hmAdvHHandler_exec`.
3. **Relocated `R`-Phase Halting & Honest Simulation (§3):**
   `hmRPhase_halts` (worst-case halting along `supportAnsAt`, aborts halt cleanly) and
   `hmRPhase_obs` (exact `restrictHonest` simulation against `embedChalHndl ∘ evalRAMPhase`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimExec

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMBinOp RAMCfg
  RAMData RAMInstr RAMMacros RAMProgram RAMSnapshot RAMStep RAMWordWindow ShortAnsAt
  ansBudgetSum evalRAMPhase packBits ramInstrPreCost ramLoad ramRunHaltsAt ramRunPhase
  ramRunWithin ramStep ramStepWithin restrictAnsAt supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (KeyIndQuery KeyIndResponse QueryBudget Setup keyIndSpec primSpec)
open _root_.SignalPqxdh.Security (keyIndQueryKind)
open _root_.SignalPqxdh.Security.Abstract (primAnsBudget)
open _root_.SignalPqxdh.Hndl (hndlKeyIndAnsBound hndlKeyIndAnsBudget)
open _root_.CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle mprimAnsBudget)
open _root_.SessionPrim (sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bool)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux_exec ramExec
  ramExec_det_halt ramExec_det_next ramExec_step ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits ShortAnsNonemptyAt
  concatPackToACode concatPackToACode_exec concatPackToACode_length exec_bin exec_branch_eq_false
  exec_branch_eq_true exec_branch_lt_false exec_branch_lt_true exec_const exec_copy exec_jump
  exec_load exec_store fR linkRegs packBits_length packBits_mem_lt ramDataFits_ramStepWithin
  ramLoadAtBankCode ramLoadAtBankCode_exec ramLoadAtBankCode_length regALen regAOut regAPtr regBank
  regBankSz regCap0 regCap1 regCap2 regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB
  regStage regTmp1 regTmp2 regTmp3 regW regZero sysReg sysReg_ne unpackWords_congr
  unpackWords_getElem unpackWords_length wordsFor_ge wordsFor_le_self wordsFor_mono wordsFor_succ
  writeWords_cons writeWords_in writeWords_nil writeWords_out)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (ramExec_straight
  ramExec_straight_jump straightData straightData_mem_of_no_store straightData_regs_of_not_mem
  straightTouched straightWrittenRegs)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (boolLoadAtBankCode boolLoadAtBankCode_exec
  boolLoadAtBankCode_length embA1 restrictHonest specHonest supportHonest zeroMemBelow zeroWordsCode
  zeroWordsCode_exec zeroWordsCode_length)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispBasePC advDispFuel
  advDispFuel_le_of_lt_pow advDispLeaves advHaltSitesAux advQuerySitesAux compileAdvBodyAux_length
  compileAdvUnit compileHaltStubs_length compileQueryStubsAux_length copyMemRange copyWordsCode
  copyWordsCode_exec copyWordsCode_length le_two_pow_advDispFuel unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.TransducerCompose (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff wordShiftLeft1Code wordShiftLeft1Code_exec wordShiftLeft1Code_length
  wordShiftRight1PackCode wordShiftRight1PackCode_exec wordShiftRight1PackCode_length)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz rChain)
open Computational.Proofs.WordRAM.Link.BankedChainLink (writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 callOff2_zero
  relocCallDisp2_exec relocCallDispPC2 relocCallUnit2 relocCall2_step_classify)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon (kiKindGuardCode
  kiKindGuardCode_exec kiKindGuardCode_length ki_phaseRet_exec regKiFuel regKiRem0 regKiRem1
  regKiSavePh)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link1At (FallbackSpecAt hndlAnsCapFallbackCode
  hndlAnsCapFallback_spec)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs (MPrimChalHonest embedChalHndl
  mprimChalHonest_shortAnsAt)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimProg (HMCfg HMProg HMReg
  HndlMPrim1Layout dispatch3Left embHM embHM_injective hmAbortCode hmAbortOutBase hmAdvHHandler
  hmAdvQHandler hmBankBase hmBootBody hmBootHeader hmDfltBase hmDispatchRet hmHdlExit
  hmPrimBufBase hmRPhaseRet hmRQueryHandler hmStageBase hndlMPrim1Prog hndlMPrim1Prog_parts
  regBSaveOut regBSaveQL regBSaveRet regRCaller regSaveOL regSaveOP)

/-! ## §1. Register Helpers, Geometry, Global Invariant, & Core Gadgets -/

theorem hmReg_val_ne {r_B : ℕ} {a b : HMReg r_B} (h : a.val ≠ b.val) : a ≠ b :=
  fun hEq => h (congrArg Fin.val hEq)

theorem hm_embHM_val {r_B r₀ : ℕ} (hr₀ : r₀ ≤ 20) (i : Fin r₀) :
    (fR (r_A := r_B + 1) (embHM hr₀ i)).val = 22 + i.val := rfl

theorem hm_embA1_val {r_B : ℕ} (j : Fin r_B) :
    (embA1 (r_R := rChain) j).val = 2198 + j.val := rfl

local macro "hm_ne" : term =>
  `(hmReg_val_ne (by
    simp only [sysReg, fR, regZero, regOne, regW, regBank, regBankSz, regStage,
      regCap0, regCap1, regCap2, regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      regKiFuel, regKiRem0, regKiRem1, regKiSavePh,
      regBSaveOut, regBSaveRet, regBSaveQL, regSaveOP, regSaveOL, regRCaller,
      hm_embHM_val, hm_embA1_val, embHM, rChain, Fin.val_mk]
    first | decide | omega))

local macro "hm_nm" : term =>
  `(by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, ne_eq, Fin.ext_iff,
      sysReg, fR, regZero, regOne, regW, regBank, regBankSz, regStage,
      regCap0, regCap1, regCap2, regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      regKiFuel, regKiRem0, regKiRem1, regKiSavePh,
      regBSaveOut, regBSaveRet, regBSaveQL, regSaveOP, regSaveOL, regRCaller,
      hm_embHM_val, hm_embA1_val, embHM, rChain, Fin.val_mk]
    first | decide | omega)

local macro "hm_ne_emb" : term =>
  `(fun i => by have := i.isLt; exact hm_ne)

section CoreGadgets

/-- Geometry bundle for `hndlMPrim1Prog`: 8 disjoint `bankSz w = 2 ^ (w - 4)` banks. -/
structure HMGeom (w bankSize inWords n_ki maxAns nIO Q_L : ℕ) : Prop where
  hw : RAMWordWindow w
  hBankGe : 2 ≤ bankSize
  hBank16 : 16 * bankSize < bankSz w
  hInWords : inWords + 1 ≤ bankSize
  hnLeIO : n_ki ≤ nIO
  hAnsLeIO : maxAns ≤ nIO
  hIOLt : 8 * nIO + 1024 < bankSz w
  hQLFit : Fits w Q_L

theorem HMGeom.hBankLt {w bankSize inWords n_ki maxAns nIO Q_L : ℕ}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L) :
    bankSize < bankSz w := by
  have := G.hBank16; omega

theorem HMGeom.fits_succ_of_wordsFor_le_bank {w bankSize inWords n_ki maxAns nIO Q_L len : ℕ}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (hWF : wordsFor w len ≤ bankSize) : Fits w (len + 1) := by
  have hLenLe : len ≤ w * wordsFor w len := by
    have hw0 : 0 < w := by have := G.hw.1; omega
    unfold wordsFor
    simp only [show ¬ w = 0 by omega, ↓reduceIte]
    have h1 := Nat.div_add_mod' (len + w - 1) w
    have h2 := Nat.mod_lt (len + w - 1) hw0
    rw [Nat.mul_comm]; omega
  have h1 : len ≤ 192 * bankSize := le_trans hLenLe (Nat.mul_le_mul G.hw.2 hWF)
  have h2 := G.hBank16
  have h3 : 16 * bankSz w = 2 ^ w := by
    unfold bankSz
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add,
      show 4 + (w - 4) = w by have := G.hw.1; omega]
  unfold Fits; omega

theorem HMGeom.pow16 {w bankSize inWords n_ki maxAns nIO Q_L : ℕ}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L) :
    16 * bankSz w = 2 ^ w := by
  unfold bankSz
  rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add,
    show 4 + (w - 4) = w by have := G.hw.1; omega]

theorem HMGeom.bankPos {w bankSize inWords n_ki maxAns nIO Q_L : ℕ}
    (_G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L) :
    0 < bankSz w :=
  Nat.two_pow_pos (w - 4)

theorem HMGeom.fits_of_lt8 {w bankSize inWords n_ki maxAns nIO Q_L a : ℕ}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L) (ha : a < 8 * bankSz w) :
    Fits w a := by
  have := G.pow16; unfold Fits; omega

theorem HMGeom.hw0 {w bankSize inWords n_ki maxAns nIO Q_L : ℕ}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L) : 0 < w := by
  have := G.hw.1; omega

theorem HMGeom.hw2 {w bankSize inWords n_ki maxAns nIO Q_L : ℕ}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L) : 2 ≤ w := by
  have := G.hw.1; omega

/-- Global machine invariant maintained throughout `hndlMPrim1Prog`. -/
structure HMGlobalInv {r_B : ℕ} (w bankSize Q_L : ℕ) (c : HMCfg r_B) : Prop where
  hZ : c.data.regs regZero = 0
  hO : c.data.regs regOne = 1
  hW : c.data.regs regW = w
  hBank : c.data.regs regBank = hmBankBase w
  hBankSz : c.data.regs regBankSz = bankSize
  hMemFit : ∀ a < hmDfltBase w, c.data.mem a < 2 ^ w
  hTouched : ∀ a ∈ c.touched, a < 8 * bankSz w
  hCap0Fit : Fits w (c.data.regs regCap0)
  hCap1Fit : Fits w (c.data.regs regCap1)
  hCap2Fit : Fits w (c.data.regs regCap2)
  hFuelFit : Fits w (c.data.regs regKiFuel)
  hRem0Fit : Fits w (c.data.regs regKiRem0)
  hRem1Fit : Fits w (c.data.regs regKiRem1)
  hQSum : c.queries + c.data.regs regCap0 + c.data.regs regCap1 + c.data.regs regCap2 ≤ Q_L

/-- Helper: `writeWords` lookup by absolute address `a ∈ [base, base + ws.length)`. -/
private theorem writeWords_at_in (m : ℕ → ℕ) (base : ℕ) (ws : List ℕ) (a : ℕ)
    (h1 : base ≤ a) (h2 : a < base + ws.length) :
    writeWords m base ws a = ws[a - base]'(by omega) := by
  have h := writeWords_in m base ws (a - base) (by omega)
  rwa [show base + (a - base) = a by omega] at h

/-- Helper: memory update preserves `∀ a, mem a < 2 ^ w` when new value `< 2 ^ w`. -/
theorem memFit_update {w : ℕ} {m : ℕ → ℕ} (hm : ∀ a, m a < 2 ^ w) {k v : ℕ} (hv : v < 2 ^ w) :
    ∀ a, Function.update m k v a < 2 ^ w := fun a => by
  by_cases h : a = k
  · subst h; simpa using hv
  · simp [Function.update_of_ne h, hm a]

/-- Helper: `writeWords m base (packBits w bs)` preserves `∀ a, mem a < 2 ^ w`. -/
theorem memFit_writeWords_packBits {w : ℕ} {m : ℕ → ℕ} (hm : ∀ a, m a < 2 ^ w)
    (base : ℕ) (bs : List Bool) :
    ∀ a, writeWords m base (packBits w bs) a < 2 ^ w := fun a => by
  by_cases h : base ≤ a ∧ a < base + (packBits w bs).length
  · rw [writeWords_at_in m base (packBits w bs) a h.1 h.2]
    exact packBits_mem_lt bs (List.getElem_mem _)
  · rw [writeWords_out m base (packBits w bs) a (by omega)]
    exact hm a

/-- Helper: `writeWords m base (len :: packBits w bs)` preserves `∀ a, mem a < 2 ^ w`. -/
theorem memFit_writeWords_len_packBits {w : ℕ} {m : ℕ → ℕ} (hm : ∀ a, m a < 2 ^ w)
    (base len : ℕ) (hLen : len < 2 ^ w) (bs : List Bool) :
    ∀ a, writeWords m base (len :: packBits w bs) a < 2 ^ w := by
  rw [writeWords_cons]
  exact memFit_writeWords_packBits (memFit_update hm hLen) (base + 1) bs

/-- Helper: `writeWords m base (packBits w bs)` preserves `∀ a < B, mem a < 2 ^ w`. -/
theorem memFitBelow_writeWords_packBits {w B : ℕ} {m : ℕ → ℕ} (hm : ∀ a < B, m a < 2 ^ w)
    (base : ℕ) (bs : List Bool) :
    ∀ a < B, writeWords m base (packBits w bs) a < 2 ^ w := fun a ha => by
  by_cases h : base ≤ a ∧ a < base + (packBits w bs).length
  · rw [writeWords_at_in m base (packBits w bs) a h.1 h.2]
    exact packBits_mem_lt bs (List.getElem_mem _)
  · rw [writeWords_out m base (packBits w bs) a (by omega)]
    exact hm a ha

/-- Helper: `writeWords m base (len :: packBits w bs)` preserves `∀ a < B, mem a < 2 ^ w`. -/
theorem memFitBelow_writeWords_len_packBits {w B : ℕ} {m : ℕ → ℕ} (hm : ∀ a < B, m a < 2 ^ w)
    (base len : ℕ) (hLen : len < 2 ^ w) (bs : List Bool) :
    ∀ a < B, writeWords m base (len :: packBits w bs) a < 2 ^ w := by
  rw [writeWords_cons]
  refine memFitBelow_writeWords_packBits (fun a ha => ?_) (base + 1) bs
  by_cases h : a = base
  · subst h; simpa using hLen
  · simp [Function.update_of_ne h, hm a ha]

private theorem hm_ramStepWithin_query_eq {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A w T_A : ℕ} {p_A : RAMProgram r_A} {c_A : RAMCfg r_A}
    {ptr len outR outLen : Fin r_A} {gq : G.Domain} {rem : List Bool}
    (hpA : p_A[c_A.pc]? = some (.query ptr len outR outLen))
    (hPreT : c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A)
    (hFitQ : Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)))
    (hDec : BitCodec.decode (α := G.Domain)
      (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, rem)) :
    ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
      ((OracleSpec.query (spec := unifSpec + G) (.inr gq) :
          OracleComp (unifSpec + G) (G.Range gq)) >>= fun a =>
        let b := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
        let wL := packBits w b
        let cN : RAMCfg r_A :=
          { pc := c_A.pc + 1
            data := ⟨Function.update c_A.data.regs outLen b.length,
              writeWords c_A.data.mem (c_A.data.regs outR) wL⟩
            time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + wL.length
            queries := c_A.queries + 1
            touched := c_A.touched ∪
              Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
              Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + wL.length) }
        if Fits w b.length ∧ Fits w (c_A.data.regs outR + wL.length) then
          if cN.time ≤ T_A then pure (.next cN) else pure .fault
        else pure .fault) := by
  have hPreT' : c_A.time + (1 + wordsFor w (c_A.data.regs len)) ≤ T_A := by omega
  unfold ramStepWithin ramStep
  simp only [hpA, ramInstrPreCost, hPreT', ↓reduceIte, hFitQ, hDec, bind_assoc]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => ?_
  by_cases h1 : Fits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')).length ∧
      Fits w (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length)
  · by_cases h2 : c_A.time + 1 + wordsFor w (c_A.data.regs len) +
        (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length ≤ T_A
    · simp [h1, h2, Finset.union_assoc]
    · simp [h1, h2]
  · simp [h1]

/-- Helper: `ramExec` expansion at a single `.query` instruction. -/
theorem hm_ramExec_query {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {ptr len outR outLen : Fin r} {q : spec.Domain} {rem : List Bool}
    (hp : p[c.pc]? = some (.query ptr len outR outLen))
    (hPreT : c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime)
    (hFitQ : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) = some (q, rem)) :
    ramExec (spec := spec) w p maxTime c =
      ((OracleSpec.query (spec := unifSpec + spec) (.inr q) :
          OracleComp (unifSpec + spec) (spec.Range q)) >>= fun a =>
        let b := BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q')
        let wL := packBits w b
        let cN : RAMCfg r :=
          { pc := c.pc + 1
            data := ⟨Function.update c.data.regs outLen b.length,
              writeWords c.data.mem (c.data.regs outR) wL⟩
            time := c.time + 1 + wordsFor w (c.data.regs len) + wL.length
            queries := c.queries + 1
            touched := c.touched ∪
              Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
              Finset.Ico (c.data.regs outR) (c.data.regs outR + wL.length) }
        if Fits w b.length ∧ Fits w (c.data.regs outR + wL.length) then
          if cN.time ≤ maxTime then ramExec (spec := spec) w p maxTime cN else pure none
        else pure none) := by
  have hPreT' : c.time + (1 + wordsFor w (c.data.regs len)) ≤ maxTime := by omega
  rw [ramExec_step w p maxTime c (by omega)]
  unfold ramStepWithin ramStep
  simp only [hp, ramInstrPreCost, hPreT', ↓reduceIte, hFitQ, hDec, bind_assoc]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => ?_
  by_cases h1 : Fits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q')).length ∧
      Fits w (c.data.regs outR + (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q'))).length)
  · by_cases h2 : c.time + 1 + wordsFor w (c.data.regs len) +
        (packBits w (BitCodec.encode (⟨q, a⟩ : Σ q', spec.Range q'))).length ≤ maxTime
    · simp [h1, h2, Finset.union_assoc]
    · simp [h1, h2]
  · simp [h1]

/-- Abort stub (`hmAbortCode` at `abortPC = 35`): halts in `≤ 5` steps returning `[false]`. -/
theorem hmAbort_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_B w bankSize inWords n_ki maxAns nIO Q_L maxTime abortPC : ℕ}
    {p : HMProg r_B} (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (hProg : ProgAt p abortPC (hmAbortCode w))
    (c : HMCfg r_B) (hpc : c.pc = abortPC) (hInv : HMGlobalInv w bankSize Q_L c)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ c_end : HMCfg r_B,
      ramExec (spec := spec) w p maxTime c = pure (some ([false], c_end)) ∧
      c_end.time ≤ c.time + 5 ∧ c_end.queries = c.queries ∧
      (∀ a ∈ c_end.touched, a < 8 * bankSz w) ∧
      BitCodec.decode (α := Bool) [false] = some (false, []) := by
  have hPow := G.pow16; have hBP := G.bankPos
  have hBankGe2 : 2 ≤ bankSz w := by
    unfold bankSz; have := G.hw.1
    exact le_trans (by decide : 2 ≤ 2 ^ 60) (Nat.pow_le_pow_right (by decide) (by omega))
  have hAbLt : hmAbortOutBase w < 8 * bankSz w := by unfold hmAbortOutBase; omega
  have hAbFit : Fits w (hmAbortOutBase w) := G.fits_of_lt8 hAbLt
  have hAb1Fit : Fits w (hmAbortOutBase w + 1) := by unfold Fits; omega
  have hOneFit : Fits w 1 := by have := G.hw.1; unfold Fits; have : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) this; omega
  let pre3 : HMProg r_B := [.const regTmp1 (hmAbortOutBase w), .store regTmp1 regZero, .const regTmp2 1]
  have hP3 : ProgAt p abortPC pre3 := (ProgAt.split_append (s₁ := pre3) (s₂ := [.halt regTmp1 regTmp2]) hProg).1
  have hP4 : p[abortPC + 3]? = some (.halt regTmp1 regTmp2) := hProg 3 (by simp [hmAbortCode])
  have e3 := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := pre3) hP3 hpc
    ⟨hAbFit, hOneFit, trivial⟩ (by dsimp [pre3]; omega)
  let c₃ : HMCfg r_B := ⟨abortPC + 3, straightData pre3 c.data, c.time + 3, c.queries,
    straightTouched pre3 c.data c.touched⟩
  have hT1 : c₃.data.regs regTmp1 = hmAbortOutBase w := by
    dsimp [c₃, pre3, straightData, RAMData.set]; rw [Function.update_of_ne hm_ne, Function.update_self]
  have hT2 : c₃.data.regs regTmp2 = 1 := by
    dsimp [c₃, pre3, straightData, RAMData.set]; rw [Function.update_self]
  have hM0 : c₃.data.mem (hmAbortOutBase w) = 0 := by
    dsimp [c₃, pre3, straightData, RAMData.set]
    rw [Function.update_self, Function.update_of_ne hm_ne, hInv.hZ, Function.update_self]
  have hWF1 : wordsFor w 1 = 1 := by
    unfold wordsFor; have hw0 := G.hw0; simp only [show ¬ w = 0 by omega, ↓reduceIte]
    rw [show 1 + w - 1 = w by omega, Nat.div_self hw0]
  have hUnp : unpackWords w c₃.data.mem (hmAbortOutBase w) 1 = [false] := by
    refine List.ext_getElem (by rw [unpackWords_length G.hw0]; rfl) fun i hi _ => ?_
    obtain rfl : i = 0 := by rw [unpackWords_length G.hw0] at hi; omega
    rw [unpackWords_getElem G.hw0 _ _ _ 0 (by omega)]
    simp [Nat.zero_div, Nat.zero_mod, hM0]
  let c_end : HMCfg r_B := ⟨c₃.pc, c₃.data, c₃.time + 1 + 1, c₃.queries,
    c₃.touched ∪ Finset.Ico (hmAbortOutBase w) (hmAbortOutBase w + 1)⟩
  have eH : ramExec (spec := spec) w p maxTime c₃ = pure (some ([false], c_end)) := by
    refine ramExec_det_halt hP4 (by dsimp [ramInstrPreCost]; rw [hT2, hWF1]; dsimp [c₃]; omega) ?_
      (by dsimp [c_end, c₃]; omega)
    unfold ramStep; rw [hP4]; dsimp only
    simp only [hT1, hT2, hWF1, hAb1Fit, ↓reduceIte, hUnp]; rfl
  refine ⟨c_end, e3.trans eH, by dsimp [c_end, c₃]; omega, rfl, fun a ha => ?_, rfl⟩
  dsimp [c_end, c₃, pre3, straightTouched, straightData, RAMData.set] at ha
  rw [Function.update_self] at ha
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at ha
  rcases ha with (rfl | ha) | ⟨_, _⟩
  · exact hAbLt
  · exact hInv.hTouched a ha
  · omega

/-- Boot sequence (`hmBootHeader` + `hmBootBody`): copies `inWords + 1` input words from Bank 0
to `hmBankBase w`, zeroes `[0, inWords + 1)`, initializes all caps & control registers, and jumps
to `L.initUnitPC` in `≤ 10 * (inWords + 1) + 22` steps. -/
theorem hmBoot_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_B w bankSize inWords n_ki maxAns nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (hQSum : (qPrimR + cAdvK) + cAdvK + qChalR ≤ Q_L)
    (hCap0 : Fits w (qPrimR + cAdvK)) (hCap1 : Fits w cAdvK) (hCap2 : Fits w qChalR)
    (hFuel : Fits w qFuel) (hCnt0 : Fits w cnt0) (hCnt1 : Fits w cnt1)
    {bs : List Bool} (hInLen : wordsFor w bs.length ≤ inWords)
    {c₀ : HMCfg r_B} (hLoad : ramLoad w (RAMSnapshot.empty _) bs = some c₀)
    {cR₀ : RAMCfg R.r} (hLoadR : ramLoad w (RAMSnapshot.empty R.r) bs = some cR₀)
    (hTime : 10 * (inWords + 1) + 22 ≤ maxTime) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    ∃ c_init : HMCfg r_B,
      ramExec (spec := spec) w p maxTime c₀ = ramExec (spec := spec) w p maxTime c_init ∧
      c_init.pc = L.initUnitPC ∧
      HMGlobalInv w bankSize Q_L c_init ∧
      c_init.data.regs regCap0 = qPrimR + cAdvK ∧
      c_init.data.regs regCap1 = cAdvK ∧
      c_init.data.regs regCap2 = qChalR ∧
      c_init.data.regs regKiFuel = qFuel ∧
      c_init.data.regs regKiRem0 = cnt0 ∧
      c_init.data.regs regKiRem1 = cnt1 ∧
      c_init.data.regs regKiSavePh = 0 ∧
      c_init.data.regs regStage = hmStageBase w ∧
      (∀ i : Fin R.r, c_init.data.regs (fR (embHM hr₀ i)) = 0) ∧
      (∀ j : Fin r_B, c_init.data.regs (embA1 j) = 0) ∧
      (∀ a < bankSize, c_init.data.mem (hmBankBase w + a) = cR₀.data.mem a) ∧
      (∀ a < 4 * bankSz w, c_init.data.mem a = 0) ∧
      c_init.queries = 0 ∧
      c_init.time ≤ 10 * (inWords + 1) + 22 := by
  intro L p
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  have hw0 := G.hw0; have hPow := G.pow16; have hBP := G.bankPos
  -- Unpack `ramLoad` for `c₀` and `cR₀`
  unfold ramLoad at hLoad hLoadR; dsimp only at hLoad hLoadR
  split_ifs at hLoad with hFitB
  · split_ifs at hLoadR
    · cases hLoad; cases hLoadR
      have hPackLen : (packBits w bs).length = wordsFor w bs.length := packBits_length hw0 bs
      have hMinEq : ∀ x, Fits w x → min x (2 ^ w - 1) = x := fun x hx => by unfold Fits at hx; omega
      have hFits : Fits w 0 ∧ Fits w 1 ∧ Fits w w ∧ Fits w (hmBankBase w) ∧ Fits w bankSize ∧
          Fits w (hmStageBase w) ∧ Fits w (min (qPrimR + cAdvK) (2 ^ w - 1)) ∧
          Fits w (min cAdvK (2 ^ w - 1)) ∧ Fits w (min qChalR (2 ^ w - 1)) ∧
          Fits w (min qFuel (2 ^ w - 1)) ∧ Fits w (min cnt0 (2 ^ w - 1)) ∧
          Fits w (min cnt1 (2 ^ w - 1)) := by
        have h2w := Nat.two_pow_pos w; have hwLt : w < 2 ^ w := Nat.lt_two_pow_self
        have h1Lt : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
        refine ⟨h2w, h1Lt, hwLt, G.fits_of_lt8 (by unfold hmBankBase; omega),
          G.fits_of_lt8 (by have := G.hBankLt; omega), G.fits_of_lt8 (by unfold hmStageBase; omega),
          by rw [hMinEq _ hCap0]; exact hCap0, by rw [hMinEq _ hCap1]; exact hCap1,
          by rw [hMinEq _ hCap2]; exact hCap2, by rw [hMinEq _ hFuel]; exact hFuel,
          by rw [hMinEq _ hCnt0]; exact hCnt0, by rw [hMinEq _ hCnt1]; exact hCnt1⟩
      -- Step 1: `hmBootHeader` (`13` consts + `.jump L.bootBodyPC`)
      let hdr13 : HMProg r_B :=
        [ .const regZero 0, .const regOne 1, .const regW w, .const regBank (hmBankBase w),
          .const regBankSz bankSize, .const regStage (hmStageBase w),
          .const regCap0 (min (qPrimR + cAdvK) (2 ^ w - 1)),
          .const regCap1 (min cAdvK (2 ^ w - 1)), .const regCap2 (min qChalR (2 ^ w - 1)),
          .const regKiFuel (min qFuel (2 ^ w - 1)), .const regKiRem0 (min cnt0 (2 ^ w - 1)),
          .const regKiRem1 (min cnt1 (2 ^ w - 1)), .const regKiSavePh 0 ]
      let c0' : HMCfg r_B :=
        ⟨0, ⟨(RAMSnapshot.empty (linkRegs rChain (r_B + 1))).data.regs,
          writeWords (RAMSnapshot.empty (linkRegs rChain (r_B + 1))).data.mem 0
            (bs.length :: packBits w bs)⟩,
        0, 0, (RAMSnapshot.empty (linkRegs rChain (r_B + 1))).touched ∪
          Finset.range ((packBits w bs).length + 1)⟩
      have hHdrJ : ProgAt p 0 (hdr13 ++ [.jump L.bootBodyPC]) := hParts.1
      have eHdr := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := hdr13)
        (c := c0') hHdrJ rfl
        ⟨hFits.1, hFits.2.1, hFits.2.2.1, hFits.2.2.2.1, hFits.2.2.2.2.1, hFits.2.2.2.2.2.1,
         hFits.2.2.2.2.2.2.1, hFits.2.2.2.2.2.2.2.1, hFits.2.2.2.2.2.2.2.2.1,
         hFits.2.2.2.2.2.2.2.2.2.1, hFits.2.2.2.2.2.2.2.2.2.2.1, hFits.2.2.2.2.2.2.2.2.2.2.2,
         hFits.1, trivial⟩ (by dsimp [c0', hdr13]; omega)
      let c1 : HMCfg r_B := ⟨L.bootBodyPC, straightData hdr13
        ⟨(RAMSnapshot.empty (linkRegs rChain (r_B + 1))).data.regs,
          writeWords (RAMSnapshot.empty (linkRegs rChain (r_B + 1))).data.mem 0
            (bs.length :: packBits w bs)⟩,
        14, 0, (RAMSnapshot.empty (linkRegs rChain (r_B + 1))).touched ∪
          Finset.range ((packBits w bs).length + 1)⟩
      have hM1 : c1.data.mem = writeWords (fun _ => 0) 0 (bs.length :: packBits w bs) :=
        straightData_mem_of_no_store hdr13 _ rfl
      have hFr1 : ∀ rg, rg ∉ ([regZero, regOne, regW, regBank, regBankSz, regStage,
          regCap0, regCap1, regCap2, regKiFuel, regKiRem0, regKiRem1, regKiSavePh] : List _) →
          c1.data.regs rg = 0 := fun rg hrg => by
        have h := straightData_regs_of_not_mem hdr13
          ⟨(RAMSnapshot.empty (linkRegs rChain (r_B + 1))).data.regs,
            writeWords (RAMSnapshot.empty (linkRegs rChain (r_B + 1))).data.mem 0
              (bs.length :: packBits w bs)⟩
          rg (by simp [hdr13, straightWrittenRegs, hrg])
        exact h
      have hRegVal : c1.data.regs regZero = 0 ∧ c1.data.regs regOne = 1 ∧ c1.data.regs regW = w ∧
          c1.data.regs regBank = hmBankBase w ∧ c1.data.regs regBankSz = bankSize ∧
          c1.data.regs regStage = hmStageBase w ∧
          c1.data.regs regCap0 = qPrimR + cAdvK ∧ c1.data.regs regCap1 = cAdvK ∧
          c1.data.regs regCap2 = qChalR ∧ c1.data.regs regKiFuel = qFuel ∧
          c1.data.regs regKiRem0 = cnt0 ∧ c1.data.regs regKiRem1 = cnt1 ∧
          c1.data.regs regKiSavePh = 0 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · dsimp only [c1, hdr13, straightData, RAMData.set]
          repeat (first | rw [Function.update_self] | rw [Function.update_of_ne hm_ne])
          try exact hMinEq _ ‹_›
      -- Step 2: `copyWordsCode` (`0 → hmBankBase w`, `inWords + 1` words)
      obtain ⟨hCZ, hJmpInitP⟩ := ProgAt.split_append hParts.2.2.2.2.1
      rw [List.length_append, copyWordsCode_length, zeroWordsCode_length] at hJmpInitP
      obtain ⟨hCopyP, hZeroP⟩ := ProgAt.split_append hCZ
      rw [copyWordsCode_length] at hZeroP
      have hIn1Lt : inWords + 1 < bankSz w := lt_of_le_of_lt G.hInWords G.hBankLt
      have hFS0 : Fits w (0 + (inWords + 1)) := G.fits_of_lt8 (by omega)
      have hFD0 : Fits w (hmBankBase w + (inWords + 1)) :=
        G.fits_of_lt8 (by unfold hmBankBase; omega)
      obtain ⟨c2, eCopy, hpc2, hmem2, hq2, htc2, ht2, hfr2⟩ :=
        copyWordsCode_exec (spec := spec) (maxTime := maxTime)
          regOne regTmp1 regTmp2 regTmp3 regCur
          (by simp [List.nodup_cons, List.mem_cons]; refine ⟨⟨hm_ne, hm_ne, hm_ne, hm_ne⟩,
              ⟨hm_ne, hm_ne, hm_ne⟩, ⟨hm_ne, hm_ne⟩, hm_ne⟩)
          0 (hmBankBase w) (inWords + 1) L.bootBodyPC hFS0 hFD0
          (Or.inl (by unfold hmBankBase; omega)) hCopyP c1 rfl hRegVal.2.1 (by dsimp [c1]; omega)
      -- Step 3: `zeroWordsCode` (`0 .. inWords + 1`)
      obtain ⟨c3, eZero, hpc3, hmem3, hq3, htc3, ht3, hfr3⟩ :=
        zeroWordsCode_exec (spec := spec) (maxTime := maxTime) (L.bootBodyPC + 9) (inWords + 1)
          (by simpa using hFS0) hZeroP c2 hpc2
          ((hfr2 _ hm_ne hm_ne hm_ne hm_ne).trans hRegVal.1)
          ((hfr2 _ hm_ne hm_ne hm_ne hm_ne).trans hRegVal.2.1) (by dsimp [c1] at ht2; omega)
      -- Step 4: `.jump L.initUnitPC`
      let c_init : HMCfg r_B := ⟨L.initUnitPC, c3.data, c3.time + 1, c3.queries, c3.touched⟩
      have eJmp : ramExec (spec := spec) w p maxTime c3 = ramExec (spec := spec) w p maxTime c_init := by
        have hpJ : p[L.bootBodyPC + 9 + 6]? = some (.jump L.initUnitPC) := hJmpInitP 0 (by simp)
        exact exec_jump c3 (by rw [hpc3]; exact hpJ) (by dsimp [c1] at ht2; omega)
      have hFrAll : ∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3, regCur] : List _) →
          c_init.data.regs rg = c1.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hfr3 rg hrg.1 hrg.2.1).trans (hfr2 rg hrg.1 hrg.2.1 hrg.2.2.1 hrg.2.2.2)
      have hMem1Fit : ∀ a, c1.data.mem a < 2 ^ w := by
        rw [hM1]; exact memFit_writeWords_len_packBits (fun _ => Nat.two_pow_pos w) 0 bs.length hFitB.1 bs
      have hMem3Fit : ∀ a, c_init.data.mem a < 2 ^ w := fun a => by
        change c3.data.mem a < 2 ^ w
        rw [hmem3, zeroMemBelow]; split_ifs
        · exact Nat.two_pow_pos w
        · rw [hmem2]; unfold copyMemRange; split_ifs <;> exact hMem1Fit _
      have hTcInit : ∀ a ∈ c_init.touched, a < 8 * bankSz w := fun a ha => by
        have h1 := htc3 ha; rw [htc2] at h1
        simp only [c1, RAMSnapshot.empty, Finset.empty_union, Finset.mem_union,
          Finset.mem_range, Finset.mem_Ico] at h1
        rcases h1 with ((h1 | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩
        · omega
        · omega
        · unfold hmBankBase at *; omega
        · omega
      refine ⟨c_init, eHdr.trans (eCopy.trans (eZero.trans eJmp)), rfl, ?_,
        (hFrAll _ hm_nm).trans hRegVal.2.2.2.2.2.2.1,
        (hFrAll _ hm_nm).trans hRegVal.2.2.2.2.2.2.2.1,
        (hFrAll _ hm_nm).trans hRegVal.2.2.2.2.2.2.2.2.1,
        (hFrAll _ hm_nm).trans hRegVal.2.2.2.2.2.2.2.2.2.1,
        (hFrAll _ hm_nm).trans hRegVal.2.2.2.2.2.2.2.2.2.2.1,
        (hFrAll _ hm_nm).trans hRegVal.2.2.2.2.2.2.2.2.2.2.2.1,
        (hFrAll _ hm_nm).trans hRegVal.2.2.2.2.2.2.2.2.2.2.2.2,
        (hFrAll _ hm_nm).trans hRegVal.2.2.2.2.2.1,
        fun i => (hFrAll _ hm_nm).trans (hFr1 _ hm_nm),
        fun j => (hFrAll _ hm_nm).trans (hFr1 _ hm_nm),
        fun a ha => ?_, fun a ha => ?_, hq3.trans hq2, by dsimp [c_init, c1] at ht2 ⊢; omega⟩
      · exact {
          hZ := (hFrAll _ hm_nm).trans hRegVal.1
          hO := (hFrAll _ hm_nm).trans hRegVal.2.1
          hW := (hFrAll _ hm_nm).trans hRegVal.2.2.1
          hBank := (hFrAll _ hm_nm).trans hRegVal.2.2.2.1
          hBankSz := (hFrAll _ hm_nm).trans hRegVal.2.2.2.2.1
          hMemFit := fun a _ => hMem3Fit a
          hTouched := hTcInit
          hCap0Fit := by rw [(hFrAll _ hm_nm).trans hRegVal.2.2.2.2.2.2.1]; exact hCap0
          hCap1Fit := by rw [(hFrAll _ hm_nm).trans hRegVal.2.2.2.2.2.2.2.1]; exact hCap1
          hCap2Fit := by rw [(hFrAll _ hm_nm).trans hRegVal.2.2.2.2.2.2.2.2.1]; exact hCap2
          hFuelFit := by rw [(hFrAll _ hm_nm).trans hRegVal.2.2.2.2.2.2.2.2.2.1]; exact hFuel
          hRem0Fit := by rw [(hFrAll _ hm_nm).trans hRegVal.2.2.2.2.2.2.2.2.2.2.1]; exact hCnt0
          hRem1Fit := by rw [(hFrAll _ hm_nm).trans hRegVal.2.2.2.2.2.2.2.2.2.2.2.1]; exact hCnt1
          hQSum := by
            rw [show c_init.queries = 0 from hq3.trans hq2,
              (hFrAll _ hm_nm).trans hRegVal.2.2.2.2.2.2.1,
              (hFrAll _ hm_nm).trans hRegVal.2.2.2.2.2.2.2.1,
              (hFrAll _ hm_nm).trans hRegVal.2.2.2.2.2.2.2.2.1]; omega }
      · change c3.data.mem (hmBankBase w + a) = writeWords (fun _ => 0) 0 (bs.length :: packBits w bs) a
        rw [hmem3, zeroMemBelow]; simp only [show ¬ hmBankBase w + a < inWords + 1 by unfold hmBankBase; omega, ↓reduceIte]
        rw [hmem2]; dsimp only [copyMemRange]
        by_cases haIn : a < inWords + 1
        · simp only [show hmBankBase w ≤ hmBankBase w + a ∧ hmBankBase w + a < hmBankBase w + (inWords + 1) by omega,
            and_self, ↓reduceIte, show hmBankBase w + a - hmBankBase w = a by omega, Nat.zero_add, hM1]
        · simp only [show ¬ (hmBankBase w ≤ hmBankBase w + a ∧ hmBankBase w + a < hmBankBase w + (inWords + 1)) by omega,
            ↓reduceIte, hM1,
            writeWords_out (fun _ => 0) 0 (bs.length :: packBits w bs) (hmBankBase w + a)
              (Or.inr (by simp only [List.length_cons, hPackLen]; unfold hmBankBase; omega)),
            writeWords_out (fun _ => 0) 0 (bs.length :: packBits w bs) a
              (Or.inr (by simp only [List.length_cons, hPackLen]; omega))]
      · change c3.data.mem a = 0
        rw [hmem3, zeroMemBelow]
        by_cases haIn : a < inWords + 1
        · simp only [haIn, ↓reduceIte]
        · simp only [haIn, ↓reduceIte, hmem2]; dsimp only [copyMemRange]
          simp only [show ¬ (hmBankBase w ≤ a ∧ a < hmBankBase w + (inWords + 1)) by unfold hmBankBase; omega,
            ↓reduceIte, hM1,
            writeWords_out (fun _ => 0) 0 (bs.length :: packBits w bs) a
              (Or.inr (by simp only [List.length_cons, hPackLen]; omega))]

/-- Return dispatcher execution for `compileAdvUnit` at `L.advDispPC`. -/
theorem hmAdvDisp_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_B w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    {k pc_k : ℕ} {ptr len outR outLen : Fin r_B}
    (hk : k < (advQuerySitesAux 0 p_B).length)
    (hSite : (advQuerySitesAux 0 p_B)[k] = (pc_k, ptr, len, outR, outLen))
    (hFitsN : Fits w (advQuerySitesAux 0 p_B).length)
    (c : HMCfg r_B) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    c.pc = L.advDispPC →
    c.data.regs regRetIdx = k →
    c.time + (2 * advDispFuel (advQuerySitesAux 0 p_B).length + 2) ≤ maxTime →
    ∃ c' : HMCfg r_B,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = L.advBasePC + (pc_k + 1) ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time ≤ c.time + (2 * advDispFuel (advQuerySitesAux 0 p_B).length + 2) ∧
      c'.data.regs (embA1 outLen) = c.data.regs regSrcB ∧
      ∀ rg : HMReg r_B, rg ≠ regTmp1 → rg ≠ embA1 outLen → c'.data.regs rg = c.data.regs rg := by
  intro L p hpc hRet hTime
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  have hAdvU := hParts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold compileAdvUnit at hAdvU
  obtain ⟨_, hTree0⟩ := ProgAt.split_append hAdvU
  have hOff : L.advBasePC +
      ((Computational.Proofs.WordRAM.Link.TransducerLink2.compileAdvBodyAux
          (embA1 (r_R := rChain) (r_A := r_B)) L.advBasePC (L.advBasePC + p_B.length + 1)
          (L.advBasePC + p_B.length + 1 + 5 * (advQuerySitesAux 0 p_B).length) L.abortPC p_B.length
          0 0 p_B ++
        Computational.Proofs.WordRAM.Link.TransducerLink2.compileQueryStubsAux
          (embA1 (r_R := rChain) (r_A := r_B)) regAPtr regALen regAOut regRetIdx L.advQHandlerPC 0
          (advQuerySitesAux 0 p_B)) ++
        Computational.Proofs.WordRAM.Link.TransducerLink2.compileHaltStubs
          (embA1 (r_R := rChain) (r_A := r_B)) regAPtr regALen L.advHHandlerPC
          (advHaltSitesAux 0 p_B)).length = L.advDispPC := by
    simp only [List.length_append, compileAdvBodyAux_length, compileQueryStubsAux_length,
      compileHaltStubs_length, L, advDispBasePC]; omega
  let leaves := advDispLeaves (embA1 (r_R := rChain) (r_A := r_B)) L.advBasePC (advQuerySitesAux 0 p_B)
  have hLL : leaves.length = (advQuerySitesAux 0 p_B).length := by simp [leaves, advDispLeaves]
  have hkL : k < leaves.length := hLL ▸ hk
  have hLeaf : leaves[k]'hkL = (embA1 outLen, L.advBasePC + (pc_k + 1)) := by
    simp only [leaves, advDispLeaves, List.getElem_map]; rw [hSite]; dsimp only
    exact Prod.ext rfl (by omega)
  obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hval', hfr'⟩ :=
    binTreeAux_exec (spec := spec) (w := w) (maxTime := maxTime)
      regRetIdx regTmp1 regSrcB hm_ne hm_ne
      (advDispFuel (advQuerySitesAux 0 p_B).length) 0 L.advDispPC leaves k hkL
      (hLL ▸ le_two_pow_advDispFuel (advQuerySitesAux 0 p_B).length)
      (by simpa [hLL] using hFitsN)
      (by simpa only [hOff, L, advDispBasePC, leaves] using hTree0) c hpc (by simpa using hRet) hTime
  rw [hLeaf] at hpc' hval' hfr'
  exact ⟨c', hc', hpc', hmem', hq', htc', ht', hval', hfr'⟩

private theorem decode_threeLeft_word_bits {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain]
    {w : ℕ} (hw : 2 ≤ w) {mem : ℕ → ℕ} {addr len : ℕ}
    {q : (MPrimGA ℓ Pt + C).Domain} {rem : List Bool}
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + C).Domain) (unpackWords w mem addr len) = some (q, rem)) :
    match q with
    | .inl (.inl _) => (mem addr &&& 1) = 0 ∧ (mem addr &&& 2) = 0
    | .inl (.inr _) => (mem addr &&& 1) = 0 ∧ (mem addr &&& 2) ≠ 0
    | .inr _ => (mem addr &&& 1) ≠ 0 := by
  have hAnd1 : ∀ x : ℕ, (x &&& 1 = 0 ↔ x.testBit 0 = false) := fun x => by
    rw [Nat.and_one_is_mod, Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  have hAnd2 : ∀ x : ℕ, (x &&& 2 = 0 ↔ x.testBit 1 = false) := fun x => by
    constructor
    · intro h
      have h1 := congrArg (fun n => n.testBit 1) h
      rw [Nat.testBit_and, Nat.zero_testBit] at h1
      exact (Bool.and_eq_false_iff.1 h1).resolve_right (by decide)
    · intro h; apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.zero_testBit]
      rcases i with _ | (_ | k)
      · simp
      · simp [h]
      · have h2 : (2 : ℕ).testBit (k + 2) = false := Nat.testBit_lt_two_pow (show 2 < 2 ^ (k + 2) by
          have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega); omega)
        simp [h2]
  suffices hMain : ∀ u : List Bool, unpackWords w mem addr len = u →
      BitCodec.decode (α := (MPrimGA ℓ Pt + C).Domain) u = some (q, rem) →
      match q with
      | .inl (.inl _) => (mem addr &&& 1) = 0 ∧ (mem addr &&& 2) = 0
      | .inl (.inr _) => (mem addr &&& 1) = 0 ∧ (mem addr &&& 2) ≠ 0
      | .inr _ => (mem addr &&& 1) ≠ 0 from hMain _ rfl hDec
  intro u hU hDecU
  cases u with
  | nil => simp [BitCodec.decode] at hDecU
  | cons b0 rest =>
      have hLen1 : 1 ≤ len := by
        have := congrArg List.length hU; rw [unpackWords_length (by omega)] at this; simp at this; omega
      have hb0 : (mem addr).testBit 0 = b0 := by
        have h0 := unpackWords_getElem (w := w) (by omega) mem addr len 0 (by omega)
        simp only [hU, List.getElem_cons_zero, Nat.zero_div, Nat.add_zero, Nat.zero_mod] at h0
        exact h0.symm
      cases b0
      · simp only [BitCodec.decode, Option.map_eq_some_iff] at hDecU
        obtain ⟨⟨q01, r'⟩, hq01, hEq⟩ := hDecU
        injection hEq with hq _; subst hq
        cases rest with
        | nil => simp at hq01
        | cons b1 rest' =>
            have hLen2 : 2 ≤ len := by
              have := congrArg List.length hU; rw [unpackWords_length (by omega)] at this; simp at this; omega
            have hb1 : (mem addr).testBit 1 = b1 := by
              have h1 := unpackWords_getElem (w := w) (by omega) mem addr len 1 (by omega)
              rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_zero] at h1
              simp only [hU, List.getElem_cons_succ, List.getElem_cons_zero] at h1
              exact h1.symm
            cases b1
            · simp only [Option.map_eq_some_iff] at hq01
              obtain ⟨⟨_, _⟩, _, hEq'⟩ := hq01; injection hEq' with hq' _; subst hq'
              exact ⟨(hAnd1 _).2 hb0, (hAnd2 _).2 hb1⟩
            · simp only [Option.map_eq_some_iff] at hq01
              obtain ⟨⟨_, _⟩, _, hEq'⟩ := hq01; injection hEq' with hq' _; subst hq'
              exact ⟨(hAnd1 _).2 hb0, fun h => by rw [(hAnd2 _).1 h] at hb1; cases hb1⟩
      · simp only [BitCodec.decode, Option.map_eq_some_iff] at hDecU
        obtain ⟨⟨q2, r'⟩, _, hEq⟩ := hDecU
        injection hEq with hq _; subst hq
        exact fun h => by rw [(hAnd1 _).1 h] at hb0; cases hb0

/-- Exact 3-class `dispatch3Left` execution lemma (`dPC = 14`, `abortPC = 35`, `dRetPC = 32`).
* If the selected class cap is `0`, transitions deterministically to `abortPC` in `≤ 8` steps.
* Otherwise decrements that cap by `1`, issues `.query` on `q`, and returns `(cont, cNext)`
  such that for every answer `a` whose encoded pair fits in `w`, fits `< 8 * bankSz w`, and fits
  inside `maxTime`, `cont a = ramExec w p maxTime (cNext a)` with `(cNext a).pc = 32`,
  `HMGlobalInv`, `regOutLen = pairLen`, `capRg` decremented by `1`, and `time` increased by
  `≤ 10 + wordsFor w qLen + wordsFor w pairLen`. -/
theorem hmDispatch3Left_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize inWords n_ki maxAns nIO Q_L maxTime : ℕ} {p : HMProg r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (hProg : ProgAt p 14 (dispatch3Left 35 14))
    (c : HMCfg r_B) (hpc : c.pc = 14) (hInv : HMGlobalInv w bankSize Q_L c)
    {q : (MPrimGA ℓ Pt + C).Domain} {rem : List Bool}
    (hSrcLt : c.data.regs regTmp1 + wordsFor w (c.data.regs regSrcB) ≤ 8 * bankSz w)
    (hSrcIn8 : c.data.regs regTmp1 < 8 * bankSz w)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + C).Domain)
      (unpackWords w c.data.mem (c.data.regs regTmp1) (c.data.regs regSrcB)) = some (q, rem))
    (hPreT : c.time + 10 + wordsFor w (c.data.regs regSrcB) ≤ maxTime) :
    let capRg : HMReg r_B := match q with
      | .inl (.inl _) => regCap0 | .inl (.inr _) => regCap1 | .inr _ => regCap2
    if c.data.regs capRg = 0 then
      ∃ c_ab : HMCfg r_B,
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_ab ∧
        c_ab.pc = 35 ∧ HMGlobalInv w bankSize Q_L c_ab ∧
        c_ab.data.mem = c.data.mem ∧ c_ab.queries = c.queries ∧
        c_ab.time ≤ c.time + 8 ∧
        ∀ rg, rg ∉ ([regCur, regTmp3] : List _) → c_ab.data.regs rg = c.data.regs rg
    else
      ∃ (cont : (MPrimGA ℓ Pt + C).Range q →
            OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) (Option (List Bool × HMCfg r_B)))
          (cNext : (MPrimGA ℓ Pt + C).Range q → HMCfg r_B),
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
          ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inr q) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) ((MPrimGA ℓ Pt + C).Range q)) >>= cont) ∧
        ∀ a : (MPrimGA ℓ Pt + C).Range q,
          let b := BitCodec.encode (⟨q, a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q')
          Fits w b.length →
          c.data.regs regTmp2 + wordsFor w b.length ≤ 8 * bankSz w →
          c.time + 10 + wordsFor w (c.data.regs regSrcB) + wordsFor w b.length ≤ maxTime →
          cont a = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime (cNext a) ∧
          (cNext a).pc = 32 ∧
          HMGlobalInv w bankSize Q_L (cNext a) ∧
          (cNext a).data.mem = writeWords c.data.mem (c.data.regs regTmp2) (packBits w b) ∧
          (cNext a).data.regs regOutLen = b.length ∧
          (cNext a).data.regs capRg = c.data.regs capRg - 1 ∧
          (cNext a).queries = c.queries + 1 ∧
          (cNext a).time ≤ c.time + 10 + wordsFor w (c.data.regs regSrcB) + wordsFor w b.length ∧
          ∀ rg : HMReg r_B, rg ∉ ([regCur, regTmp3, capRg, regOutLen] : List _) →
            (cNext a).data.regs rg = c.data.regs rg := by
  dsimp only
  have hBits := decode_threeLeft_word_bits G.hw2 hDec
  have hPow := G.pow16; have hw0 := G.hw0
  have hFitSrc : Fits w (c.data.regs regTmp1 + wordsFor w (c.data.regs regSrcB)) := by
    unfold Fits; omega
  have hFit2 : Fits w 2 := by
    have := G.hw.1; unfold Fits
    exact lt_of_lt_of_le (by decide : 2 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) this)
  have hFitAnd1 : Fits w (c.data.mem (c.data.regs regTmp1) &&& 1) :=
    lt_of_le_of_lt Nat.and_le_right (lt_trans (by decide : 1 < 2) hFit2)
  have hFitAnd2 : Fits w (c.data.mem (c.data.regs regTmp1) &&& 2) :=
    lt_of_le_of_lt Nat.and_le_right hFit2
  -- First 2 steps: `14: .load regCur regTmp1`, `15: .bin .and regTmp3 regCur regOne`
  let c15 : HMCfg r_B := ⟨15, c.data.set regCur (c.data.mem (c.data.regs regTmp1)),
    c.time + 1, c.queries, insert (c.data.regs regTmp1) c.touched⟩
  have e14 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c15 := by
    simpa [c15, hpc] using exec_load (spec := MPrimGA ℓ Pt + C) c (hpc ▸ hProg 0 (by simp)) rfl rfl (by omega)
  let c16 : HMCfg r_B := ⟨16, c15.data.set regTmp3 (c.data.mem (c.data.regs regTmp1) &&& 1),
    c.time + 2, c.queries, c15.touched⟩
  have e15 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c15 =
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c16 := by
    have hEval : RAMBinOp.eval .and (c15.data.regs regCur) (c15.data.regs regOne) =
        c.data.mem (c.data.regs regTmp1) &&& 1 := by
      dsimp only [c15, RAMData.set, RAMBinOp.eval]
      rw [Function.update_self, Function.update_of_ne hm_ne, hInv.hO]
    simpa [c16, c15] using exec_bin (spec := MPrimGA ℓ Pt + C) c15 (hProg 1 (by simp)) hEval
      hFitAnd1 (by dsimp [c15]; omega)
  have mkInvAb : ∀ {d : RAMData (linkRegs rChain (r_B + 1))} {pc' t' : ℕ},
      d.mem = c.data.mem →
      (∀ rg, rg ∉ ([regCur, regTmp3] : List _) → d.regs rg = c.data.regs rg) →
      HMGlobalInv w bankSize Q_L ⟨pc', d, t', c.queries, c15.touched⟩ := fun {d _ _} hM hF =>
    { hZ := (hF _ hm_nm).trans hInv.hZ
      hO := (hF _ hm_nm).trans hInv.hO
      hW := (hF _ hm_nm).trans hInv.hW
      hBank := (hF _ hm_nm).trans hInv.hBank
      hBankSz := (hF _ hm_nm).trans hInv.hBankSz
      hMemFit := fun a ha => hM ▸ hInv.hMemFit a ha
      hTouched := fun a ha => by
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact hSrcIn8
        · exact hInv.hTouched a ha
      hCap0Fit := by rw [hF _ hm_nm]; exact hInv.hCap0Fit
      hCap1Fit := by rw [hF _ hm_nm]; exact hInv.hCap1Fit
      hCap2Fit := by rw [hF _ hm_nm]; exact hInv.hCap2Fit
      hFuelFit := by rw [hF _ hm_nm]; exact hInv.hFuelFit
      hRem0Fit := by rw [hF _ hm_nm]; exact hInv.hRem0Fit
      hRem1Fit := by rw [hF _ hm_nm]; exact hInv.hRem1Fit
      hQSum := by rw [hF _ hm_nm, hF _ hm_nm, hF _ hm_nm]; exact hInv.hQSum }
  -- Generic 4-instruction arm: `.branch (.eq capRg regZero) 35`, `.sub`, `.query`, `.jump 32`
  have runArm : ∀ (armPC : ℕ) (capRg : HMReg r_B) (cA : HMCfg r_B),
      (capRg = regCap0 ∨ capRg = regCap1 ∨ capRg = regCap2) →
      p[armPC]? = some (.branch (.eq capRg regZero) 35) →
      p[armPC + 1]? = some (.bin .sub capRg capRg regOne) →
      p[armPC + 2]? = some (.query regTmp1 regSrcB regTmp2 regOutLen) →
      p[armPC + 3]? = some (.jump 32) →
      cA.pc = armPC → cA.time ≤ c.time + 6 →
      cA.queries = c.queries → cA.touched = c15.touched → cA.data.mem = c.data.mem →
      (∀ rg, rg ∉ ([regCur, regTmp3] : List _) → cA.data.regs rg = c.data.regs rg) →
      if c.data.regs capRg = 0 then
        ∃ c_ab : HMCfg r_B,
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime cA =
            ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_ab ∧
          c_ab.pc = 35 ∧ HMGlobalInv w bankSize Q_L c_ab ∧
          c_ab.data.mem = c.data.mem ∧ c_ab.queries = c.queries ∧
          c_ab.time ≤ c.time + 8 ∧
          ∀ rg, rg ∉ ([regCur, regTmp3] : List _) → c_ab.data.regs rg = c.data.regs rg
      else
        ∃ (cont : (MPrimGA ℓ Pt + C).Range q →
              OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) (Option (List Bool × HMCfg r_B)))
            (cNext : (MPrimGA ℓ Pt + C).Range q → HMCfg r_B),
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime cA =
            ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + C)) (.inr q) :
                OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) ((MPrimGA ℓ Pt + C).Range q)) >>= cont) ∧
          ∀ a : (MPrimGA ℓ Pt + C).Range q,
            let b := BitCodec.encode (⟨q, a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q')
            Fits w b.length →
            c.data.regs regTmp2 + wordsFor w b.length ≤ 8 * bankSz w →
            c.time + 10 + wordsFor w (c.data.regs regSrcB) + wordsFor w b.length ≤ maxTime →
            cont a = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime (cNext a) ∧
            (cNext a).pc = 32 ∧
            HMGlobalInv w bankSize Q_L (cNext a) ∧
            (cNext a).data.mem = writeWords c.data.mem (c.data.regs regTmp2) (packBits w b) ∧
            (cNext a).data.regs regOutLen = b.length ∧
            (cNext a).data.regs capRg = c.data.regs capRg - 1 ∧
            (cNext a).queries = c.queries + 1 ∧
            (cNext a).time ≤ c.time + 10 + wordsFor w (c.data.regs regSrcB) + wordsFor w b.length ∧
            ∀ rg : HMReg r_B, rg ∉ ([regCur, regTmp3, capRg, regOutLen] : List _) →
              (cNext a).data.regs rg = c.data.regs rg := by
    intro armPC capRg cA hCapOr hpBr hpSub hpQ hpJ hpcA htA hqA htcA hmemA hfrA
    have hCapNM : capRg ∉ ([regCur, regTmp3] : List _) := by
      rcases hCapOr with rfl | rfl | rfl <;> exact hm_nm
    have hCapNeOut : capRg ≠ regOutLen := by rcases hCapOr with rfl | rfl | rfl <;> exact hm_ne
    have hCapNeZ : regZero ≠ capRg := by rcases hCapOr with rfl | rfl | rfl <;> exact hm_ne
    have hCapNeO : regOne ≠ capRg := by rcases hCapOr with rfl | rfl | rfl <;> exact hm_ne
    have hCapNeW : regW ≠ capRg := by rcases hCapOr with rfl | rfl | rfl <;> exact hm_ne
    have hCapNeBk : regBank ≠ capRg := by rcases hCapOr with rfl | rfl | rfl <;> exact hm_ne
    have hCapNeBS : regBankSz ≠ capRg := by rcases hCapOr with rfl | rfl | rfl <;> exact hm_ne
    have hCapNeSt : regStage ≠ capRg := by rcases hCapOr with rfl | rfl | rfl <;> exact hm_ne
    have hCapNeT1 : regTmp1 ≠ capRg := by rcases hCapOr with rfl | rfl | rfl <;> exact hm_ne
    have hCapNeT2 : regTmp2 ≠ capRg := by rcases hCapOr with rfl | rfl | rfl <;> exact hm_ne
    have hCapNeSB : regSrcB ≠ capRg := by rcases hCapOr with rfl | rfl | rfl <;> exact hm_ne
    have hCapNeFl : regKiFuel ≠ capRg := by rcases hCapOr with rfl | rfl | rfl <;> exact hm_ne
    have hCapNeR0 : regKiRem0 ≠ capRg := by rcases hCapOr with rfl | rfl | rfl <;> exact hm_ne
    have hCapNeR1 : regKiRem1 ≠ capRg := by rcases hCapOr with rfl | rfl | rfl <;> exact hm_ne
    have hCapFit : Fits w (c.data.regs capRg) := by
      rcases hCapOr with rfl | rfl | rfl
      · exact hInv.hCap0Fit
      · exact hInv.hCap1Fit
      · exact hInv.hCap2Fit
    have hCapEq : cA.data.regs capRg = c.data.regs capRg := hfrA capRg hCapNM
    have hZA : cA.data.regs regZero = 0 := (hfrA _ hm_nm).trans hInv.hZ
    have hOA : cA.data.regs regOne = 1 := (hfrA _ hm_nm).trans hInv.hO
    split_ifs with hCap0
    · let cAb : HMCfg r_B := ⟨35, cA.data, cA.time + 1, cA.queries, cA.touched⟩
      have eBr := exec_branch_eq_true (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime) cA (hpcA ▸ hpBr)
        (by rw [hCapEq, hCap0, hZA]) (by omega)
      exact ⟨cAb, eBr, rfl, by
        simpa [cAb, hqA, htcA] using mkInvAb (pc' := 35) (t' := cA.time + 1) hmemA hfrA,
        hmemA, hqA, by dsimp [cAb]; omega, hfrA⟩
    · let cSub : HMCfg r_B := ⟨armPC + 1, cA.data, cA.time + 1, cA.queries, cA.touched⟩
      have eBr := exec_branch_eq_false (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime) cA (hpcA ▸ hpBr)
        (by rw [hCapEq, hZA]; exact hCap0) (by omega)
      let cQ : HMCfg r_B := ⟨armPC + 2, cA.data.set capRg (c.data.regs capRg - 1),
        cA.time + 2, c.queries, c15.touched⟩
      have hSubFit : Fits w (c.data.regs capRg - 1) := by unfold Fits at hCapFit ⊢; omega
      have eSub : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime cSub =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime cQ := by
        have hEv : RAMBinOp.eval .sub (cSub.data.regs capRg) (cSub.data.regs regOne) =
            c.data.regs capRg - 1 := by simp [cSub, RAMBinOp.eval, hCapEq, hOA]
        have hEqQ : (⟨cSub.pc + 1, cSub.data.set capRg (c.data.regs capRg - 1),
            cSub.time + 1, cSub.queries, cSub.touched⟩ : HMCfg r_B) = cQ := by
          dsimp [cSub, cQ]; rw [hqA, htcA]
        rw [← hEqQ]
        exact exec_bin (spec := MPrimGA ℓ Pt + C) cSub hpSub hEv hSubFit (by dsimp [cSub]; omega)
      have hQRegs : cQ.data.regs regTmp1 = c.data.regs regTmp1 ∧
          cQ.data.regs regSrcB = c.data.regs regSrcB ∧ cQ.data.regs regTmp2 = c.data.regs regTmp2 :=
        ⟨by dsimp [cQ, RAMData.set]; rw [Function.update_of_ne hCapNeT1]; exact hfrA _ hm_nm,
         by dsimp [cQ, RAMData.set]; rw [Function.update_of_ne hCapNeSB]; exact hfrA _ hm_nm,
         by dsimp [cQ, RAMData.set]; rw [Function.update_of_ne hCapNeT2]; exact hfrA _ hm_nm⟩
      have eQ := hm_ramExec_query (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime) (c := cQ) hpQ
        (by rw [hQRegs.2.1]; dsimp [cQ]; omega)
        (by rw [hQRegs.1, hQRegs.2.1]; exact hFitSrc)
        (by rw [show cQ.data.mem = c.data.mem from hmemA, hQRegs.1, hQRegs.2.1]; exact hDec)
      refine ⟨_, fun a =>
        let b := BitCodec.encode (⟨q, a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q')
        let wL := packBits w b
        { pc := 32
          data := ⟨Function.update (cQ.data.regs) regOutLen b.length,
            writeWords c.data.mem (c.data.regs regTmp2) wL⟩
          time := cQ.time + 1 + wordsFor w (c.data.regs regSrcB) + wL.length + 1
          queries := c.queries + 1
          touched := c15.touched ∪
            Finset.Ico (c.data.regs regTmp1)
              (c.data.regs regTmp1 + wordsFor w (c.data.regs regSrcB)) ∪
            Finset.Ico (c.data.regs regTmp2) (c.data.regs regTmp2 + wL.length) },
        (by rw [hpcA] at eBr; exact eBr.trans (eSub.trans eQ)), fun a hFitB hOut8 hTimeA => ?_⟩
      dsimp only
      set b := BitCodec.encode (⟨q, a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q')
      set wL := packBits w b
      have hwLLen : wL.length = wordsFor w b.length := packBits_length hw0 b
      have hFitOut : Fits w (c.data.regs regTmp2 + wL.length) := by unfold Fits; omega
      have hTimeMid : cQ.time + 1 + wordsFor w (c.data.regs regSrcB) + wL.length ≤ maxTime := by
        dsimp [cQ]; omega
      have hTimeEnd : cQ.time + 1 + wordsFor w (c.data.regs regSrcB) + wL.length + 1 ≤ maxTime := by
        dsimp [cQ]; omega
      have hFrNext : ∀ rg : HMReg r_B, rg ∉ ([regCur, regTmp3, capRg, regOutLen] : List _) →
          Function.update cQ.data.regs regOutLen b.length rg = c.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        dsimp [cQ, RAMData.set]
        rw [Function.update_of_ne hrg.2.2.2, Function.update_of_ne hrg.2.2.1]
        exact hfrA rg (by simp [hrg.1, hrg.2.1])
      have hCapDec : Function.update cQ.data.regs regOutLen b.length capRg = c.data.regs capRg - 1 := by
        dsimp [cQ, RAMData.set]
        rw [Function.update_of_ne hCapNeOut, Function.update_self]
      have hInvNext : HMGlobalInv w bankSize Q_L
          { pc := 32
            data := ⟨Function.update cQ.data.regs regOutLen b.length,
              writeWords c.data.mem (c.data.regs regTmp2) wL⟩
            time := cQ.time + 1 + wordsFor w (c.data.regs regSrcB) + wL.length + 1
            queries := c.queries + 1
            touched := c15.touched ∪
              Finset.Ico (c.data.regs regTmp1)
                (c.data.regs regTmp1 + wordsFor w (c.data.regs regSrcB)) ∪
              Finset.Ico (c.data.regs regTmp2) (c.data.regs regTmp2 + wL.length) } :=
        { hZ := by dsimp [cQ, RAMData.set]; rw [Function.update_of_ne hm_ne, Function.update_of_ne hCapNeZ]; exact hZA
          hO := by dsimp [cQ, RAMData.set]; rw [Function.update_of_ne hm_ne, Function.update_of_ne hCapNeO]; exact hOA
          hW := by dsimp [cQ, RAMData.set]; rw [Function.update_of_ne hm_ne, Function.update_of_ne hCapNeW]; exact (hfrA _ hm_nm).trans hInv.hW
          hBank := by dsimp [cQ, RAMData.set]; rw [Function.update_of_ne hm_ne, Function.update_of_ne hCapNeBk]; exact (hfrA _ hm_nm).trans hInv.hBank
          hBankSz := by dsimp [cQ, RAMData.set]; rw [Function.update_of_ne hm_ne, Function.update_of_ne hCapNeBS]; exact (hfrA _ hm_nm).trans hInv.hBankSz
          hMemFit := memFitBelow_writeWords_packBits hInv.hMemFit _ _
          hTouched := fun x hx => by
            simp only [c15, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at hx
            rcases hx with ((rfl | hx) | ⟨_, _⟩) | ⟨_, _⟩
            · exact hSrcIn8
            · exact hInv.hTouched x hx
            · omega
            · omega
          hCap0Fit := by
            dsimp only
            rcases hCapOr with rfl | rfl | rfl
            · rw [hCapDec]; exact hSubFit
            · rw [hFrNext regCap0 hm_nm]; exact hInv.hCap0Fit
            · rw [hFrNext regCap0 hm_nm]; exact hInv.hCap0Fit
          hCap1Fit := by
            dsimp only
            rcases hCapOr with rfl | rfl | rfl
            · rw [hFrNext regCap1 hm_nm]; exact hInv.hCap1Fit
            · rw [hCapDec]; exact hSubFit
            · rw [hFrNext regCap1 hm_nm]; exact hInv.hCap1Fit
          hCap2Fit := by
            dsimp only
            rcases hCapOr with rfl | rfl | rfl
            · rw [hFrNext regCap2 hm_nm]; exact hInv.hCap2Fit
            · rw [hFrNext regCap2 hm_nm]; exact hInv.hCap2Fit
            · rw [hCapDec]; exact hSubFit
          hFuelFit := by dsimp [cQ, RAMData.set]; rw [Function.update_of_ne hm_ne, Function.update_of_ne hCapNeFl, hfrA _ hm_nm]; exact hInv.hFuelFit
          hRem0Fit := by dsimp [cQ, RAMData.set]; rw [Function.update_of_ne hm_ne, Function.update_of_ne hCapNeR0, hfrA _ hm_nm]; exact hInv.hRem0Fit
          hRem1Fit := by dsimp [cQ, RAMData.set]; rw [Function.update_of_ne hm_ne, Function.update_of_ne hCapNeR1, hfrA _ hm_nm]; exact hInv.hRem1Fit
          hQSum := by
            dsimp only
            have hPos : 0 < c.data.regs capRg := Nat.pos_of_ne_zero hCap0
            have hQS := hInv.hQSum
            rcases hCapOr with rfl | rfl | rfl
            · rw [hCapDec, hFrNext regCap1 hm_nm, hFrNext regCap2 hm_nm]; omega
            · rw [hFrNext regCap0 hm_nm, hCapDec, hFrNext regCap2 hm_nm]; omega
            · rw [hFrNext regCap0 hm_nm, hFrNext regCap1 hm_nm, hCapDec]; omega }
      have hContEq :
          (if Fits w b.length ∧ Fits w (cQ.data.regs regTmp2 + wL.length) then
            if cQ.time + 1 + wordsFor w (cQ.data.regs regSrcB) + wL.length ≤ maxTime then
              ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime
                { pc := cQ.pc + 1
                  data := ⟨Function.update cQ.data.regs regOutLen b.length,
                    writeWords cQ.data.mem (cQ.data.regs regTmp2) wL⟩
                  time := cQ.time + 1 + wordsFor w (cQ.data.regs regSrcB) + wL.length
                  queries := cQ.queries + 1
                  touched := cQ.touched ∪
                    Finset.Ico (cQ.data.regs regTmp1)
                      (cQ.data.regs regTmp1 + wordsFor w (cQ.data.regs regSrcB)) ∪
                    Finset.Ico (cQ.data.regs regTmp2) (cQ.data.regs regTmp2 + wL.length) }
            else pure none else pure none) =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime
            { pc := 32
              data := ⟨Function.update cQ.data.regs regOutLen b.length,
                writeWords c.data.mem (c.data.regs regTmp2) wL⟩
              time := cQ.time + 1 + wordsFor w (c.data.regs regSrcB) + wL.length + 1
              queries := c.queries + 1
              touched := c15.touched ∪
                Finset.Ico (c.data.regs regTmp1)
                  (c.data.regs regTmp1 + wordsFor w (c.data.regs regSrcB)) ∪
                Finset.Ico (c.data.regs regTmp2) (c.data.regs regTmp2 + wL.length) } := by
        simp only [hQRegs.1, hQRegs.2.1, hQRegs.2.2, show cQ.data.mem = c.data.mem from hmemA,
          hFitB, hFitOut, and_self, hTimeMid, ↓reduceIte]
        exact exec_jump (spec := MPrimGA ℓ Pt + C) _ hpJ hTimeEnd
      exact ⟨hContEq, rfl, hInvNext, rfl, Function.update_self .., hCapDec, rfl,
        by dsimp [cQ]; omega, hFrNext⟩
  -- Helper stepping `16 → 21 → 22 → 23` when `bit0 = 0`
  have stepBit0False : (c.data.mem (c.data.regs regTmp1) &&& 1) = 0 →
      let c23 : HMCfg r_B := ⟨23, c15.data.set regTmp3 (c.data.mem (c.data.regs regTmp1) &&& 2),
        c.time + 5, c.queries, c15.touched⟩
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c16 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c23 := fun h0 => by
    dsimp only
    let c21 : HMCfg r_B := ⟨21, c16.data, c.time + 3, c.queries, c15.touched⟩
    have e16 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c16 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c21 := by
      have hCond : c16.data.regs regTmp3 = c16.data.regs regZero := by
        dsimp only [c16, c15, RAMData.set]
        rw [Function.update_self, Function.update_of_ne hm_ne, Function.update_of_ne hm_ne, h0, hInv.hZ]
      simpa [c21, c16] using exec_branch_eq_true (spec := MPrimGA ℓ Pt + C) c16 (hProg 2 (by simp))
        hCond (by dsimp [c16]; omega)
    let c22 : HMCfg r_B := ⟨22, c16.data.set regTmp3 2, c.time + 4, c.queries, c15.touched⟩
    have e21 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c21 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c22 := by
      simpa [c22, c21] using exec_const (spec := MPrimGA ℓ Pt + C) c21 (hProg 7 (by simp)) hFit2
        (by dsimp [c21]; omega)
    let c23 : HMCfg r_B := ⟨23, c15.data.set regTmp3 (c.data.mem (c.data.regs regTmp1) &&& 2),
      c.time + 5, c.queries, c15.touched⟩
    have e22 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c22 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c23 := by
      have hEv : RAMBinOp.eval .and (c22.data.regs regCur) (c22.data.regs regTmp3) =
          c.data.mem (c.data.regs regTmp1) &&& 2 := by
        dsimp only [c22, c16, c15, RAMData.set, RAMBinOp.eval]
        rw [Function.update_of_ne hm_ne, Function.update_of_ne hm_ne, Function.update_self,
          Function.update_self]
      have hDataEq : c22.data.set regTmp3 (c.data.mem (c.data.regs regTmp1) &&& 2) = c23.data := by
        dsimp [c22, c16, c23, RAMData.set]; congr 1; funext rg
        by_cases h : rg = regTmp3 <;> simp [h]
      simpa [c23, hDataEq] using exec_bin (spec := MPrimGA ℓ Pt + C) c22 (hProg 8 (by simp)) hEv
        hFitAnd2 (by dsimp [c22]; omega)
    exact e16.trans (e21.trans e22)
  rcases q with (pq | sq) | cq
  · -- `.inl (.inl pq)`: `bit0 = 0`, `bit1 = 0`, branch 23 → 28
    obtain ⟨h0, h1⟩ := hBits
    let c23 : HMCfg r_B := ⟨23, c15.data.set regTmp3 (c.data.mem (c.data.regs regTmp1) &&& 2),
      c.time + 5, c.queries, c15.touched⟩
    let c28 : HMCfg r_B := ⟨28, c23.data, c.time + 6, c.queries, c15.touched⟩
    have e23 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c23 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c28 := by
      have hCond : c23.data.regs regTmp3 = c23.data.regs regZero := by
        dsimp only [c23, c15, RAMData.set]
        rw [Function.update_self, Function.update_of_ne hm_ne, Function.update_of_ne hm_ne, h1, hInv.hZ]
      simpa [c28, c23] using exec_branch_eq_true (spec := MPrimGA ℓ Pt + C) c23 (hProg 9 (by simp))
        hCond (by dsimp [c23]; omega)
    have hPre := e14.trans (e15.trans ((stepBit0False h0).trans e23))
    have hArm := runArm 28 regCap0 c28 (Or.inl rfl) (hProg 14 (by simp)) (hProg 15 (by simp))
      (hProg 16 (by simp)) (hProg 17 (by simp)) rfl (by dsimp [c28]; omega) rfl rfl rfl
      (fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        simp [c28, c23, c15, RAMData.set, Function.update_of_ne hrg.1, Function.update_of_ne hrg.2])
    rw [hPre]; exact hArm
  · -- `.inl (.inr sq)`: `bit0 = 0`, `bit1 = 1`, fallthrough 23 → 24
    obtain ⟨h0, h1⟩ := hBits
    let c23 : HMCfg r_B := ⟨23, c15.data.set regTmp3 (c.data.mem (c.data.regs regTmp1) &&& 2),
      c.time + 5, c.queries, c15.touched⟩
    let c24 : HMCfg r_B := ⟨24, c23.data, c.time + 6, c.queries, c15.touched⟩
    have e23 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c23 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c24 := by
      have hCond : c23.data.regs regTmp3 ≠ c23.data.regs regZero := by
        dsimp only [c23, c15, RAMData.set]
        rw [Function.update_self, Function.update_of_ne hm_ne, Function.update_of_ne hm_ne, hInv.hZ]
        exact h1
      simpa [c24, c23] using exec_branch_eq_false (spec := MPrimGA ℓ Pt + C) c23 (hProg 9 (by simp))
        hCond (by dsimp [c23]; omega)
    have hPre := e14.trans (e15.trans ((stepBit0False h0).trans e23))
    have hArm := runArm 24 regCap1 c24 (Or.inr (Or.inl rfl)) (hProg 10 (by simp)) (hProg 11 (by simp))
      (hProg 12 (by simp)) (hProg 13 (by simp)) rfl (by dsimp [c24]; omega) rfl rfl rfl
      (fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        simp [c24, c23, c15, RAMData.set, Function.update_of_ne hrg.1, Function.update_of_ne hrg.2])
    rw [hPre]; exact hArm
  · -- `.inr cq`: `bit0 = 1`, fallthrough 16 → 17
    let c17 : HMCfg r_B := ⟨17, c16.data, c.time + 3, c.queries, c15.touched⟩
    have e16 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c16 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c17 := by
      have hCond : c16.data.regs regTmp3 ≠ c16.data.regs regZero := by
        dsimp only [c16, c15, RAMData.set]
        rw [Function.update_self, Function.update_of_ne hm_ne, Function.update_of_ne hm_ne, hInv.hZ]
        exact hBits
      simpa [c17, c16] using exec_branch_eq_false (spec := MPrimGA ℓ Pt + C) c16 (hProg 2 (by simp))
        hCond (by dsimp [c16]; omega)
    have hPre := e14.trans (e15.trans e16)
    have hArm := runArm 17 regCap2 c17 (Or.inr (Or.inr rfl)) (hProg 3 (by simp)) (hProg 4 (by simp))
      (hProg 5 (by simp)) (hProg 6 (by simp)) rfl (by dsimp [c17]; omega) rfl rfl rfl
      (fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        simp [c17, c16, c15, RAMData.set, Function.update_of_ne hrg.1, Function.update_of_ne hrg.2])
    rw [hPre]; exact hArm

end CoreGadgets

/-! ## §2. `R`-Query Handler, `hmHdlExit`, & `p_B` Handler Execution -/

section Handlers

private theorem decode_primSum_inl_cons {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain]
    {bs : List Bool} {pq : primSpec.Domain} {rem : List Bool}
    (hDec : BitCodec.decode (α := (primSpec + C).Domain) bs = some (.inl pq, rem)) :
    (∃ bs', bs = false :: bs') ∧
    BitCodec.decode (α := (MPrimGA ℓ Pt + C).Domain) (false :: bs) =
      some (.inl (.inl pq), rem) := by
  cases bs with
  | nil => simp [BitCodec.decode] at hDec
  | cons b rest =>
      cases b
      · simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec ⊢
        obtain ⟨⟨q', r'⟩, hq', hEq⟩ := hDec
        injection hEq with h1 h2; injection h1 with hq; rw [← hq, ← h2]
        refine ⟨⟨rest, rfl⟩, ⟨.inl q', r'⟩, ?_, rfl⟩
        exact ⟨⟨q', r'⟩, hq', rfl⟩
      · simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec
        obtain ⟨⟨_, _⟩, _, hEq⟩ := hDec; cases hEq

private theorem decode_primSum_inr_cons {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain]
    {bs : List Bool} {cq : C.Domain} {rem : List Bool}
    (hDec : BitCodec.decode (α := (primSpec + C).Domain) bs = some (.inr cq, rem)) :
    (∃ bs', bs = true :: bs') ∧
    BitCodec.decode (α := (MPrimGA ℓ Pt + C).Domain) bs = some (.inr cq, rem) := by
  cases bs with
  | nil => simp [BitCodec.decode] at hDec
  | cons b rest =>
      cases b
      · simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec
        obtain ⟨⟨_, _⟩, _, hEq⟩ := hDec; cases hEq
      · simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec ⊢
        obtain ⟨⟨q', r'⟩, hq', hEq⟩ := hDec
        injection hEq with h1 h2; injection h1 with hq; rw [← hq, ← h2]
        exact ⟨⟨rest, rfl⟩, ⟨q', r'⟩, hq', rfl⟩

/-- Map a `(primSpec + C)` query into `(MPrimGA ℓ Pt + C)`. -/
@[expose] def liftRQuery {ℓ : ℕ} {Pt : Type} {ιC : Type} {C : OracleSpec ιC} :
    (primSpec + C).Domain → (MPrimGA ℓ Pt + C).Domain
  | .inl pq => .inl (.inl pq)
  | .inr cq => .inr cq

/-- Transport a response of `liftRQuery qR` back to `(primSpec + C).Range qR`. -/
@[expose] def unliftRResp {ℓ : ℕ} {Pt : Type} {ιC : Type} {C : OracleSpec ιC} :
    ∀ (qR : (primSpec + C).Domain),
      (MPrimGA ℓ Pt + C).Range (liftRQuery (ℓ := ℓ) (Pt := Pt) qR) → (primSpec + C).Range qR
  | .inl _, a => a
  | .inr _, a => a

/-- Execute `hmRQueryHandler` (`rQCallPC = 55`) + `dispatch3Left` + `hmDispatchRet` (`dRetPC = 32`)
landing at `rPhaseRetPC = 125` (or `abortPC = 35` when the selected class cap is `0`). -/
theorem hmRQueryHandler_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize inWords n_ki maxAns nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (c : HMCfg r_B) (qR : (primSpec + C).Domain) (rem : List Bool) :
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    c.pc = 55 →
    HMGlobalInv w bankSize Q_L c →
    c.data.regs regStage = hmStageBase w →
    hmBankBase w ≤ c.data.regs regAPtr →
    c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ hmBankBase w + bankSize →
    BitCodec.decode (α := (primSpec + C).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = some (qR, rem) →
    c.time + 12 * (1 + wordsFor w (c.data.regs regALen)) + 60 ≤ maxTime →
    let capRg : HMReg r_B := match qR with | .inl _ => regCap0 | .inr _ => regCap2
    if c.data.regs capRg = 0 then
      ∃ c_ab : HMCfg r_B,
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_ab ∧
        c_ab.pc = 35 ∧ HMGlobalInv w bankSize Q_L c_ab ∧
        c_ab.time ≤ c.time + 12 * (1 + wordsFor w (c.data.regs regALen)) + 40
    else
      ∃ cont : (primSpec + C).Range qR →
          OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) (Option (List Bool × HMCfg r_B)),
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
          ((OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + C))
              (.inr (liftRQuery (ℓ := ℓ) (Pt := Pt) qR)) :
              OracleComp (unifSpec + (MPrimGA ℓ Pt + C))
                ((MPrimGA ℓ Pt + C).Range (liftRQuery (ℓ := ℓ) (Pt := Pt) qR))) >>=
            fun a => cont (unliftRResp qR a)) ∧
        ∀ a : (primSpec + C).Range qR,
          let pairBits := BitCodec.encode (⟨qR, a⟩ : Σ q', (primSpec + C).Range q')
          Fits w (pairBits.length + 1) →
          hmBankBase w ≤ c.data.regs regAOut →
          c.data.regs regAOut + wordsFor w pairBits.length ≤ hmBankBase w + bankSize →
          c.time + 12 * (1 + wordsFor w (c.data.regs regALen) + wordsFor w pairBits.length) + 60 ≤
            maxTime →
          ∃ cN : HMCfg r_B,
            cont a = ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime cN ∧
            cN.pc = 125 ∧
            HMGlobalInv w bankSize Q_L cN ∧
            cN.data.regs regStage = hmStageBase w ∧
            cN.data.regs regOutLen = pairBits.length ∧
            cN.data.regs capRg = c.data.regs capRg - 1 ∧
            (∀ addr, addr < 6 * bankSz w →
              cN.data.mem addr =
                writeWords c.data.mem (c.data.regs regAOut) (packBits w pairBits) addr) ∧
            cN.time ≤
              c.time + 12 * (1 + wordsFor w (c.data.regs regALen) + wordsFor w pairBits.length) + 60 ∧
            ∀ rg : HMReg r_B,
              rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB,
                regPaused, regRCaller, capRg] : List _) →
              cN.data.regs rg = c.data.regs rg := by
  intro p hpc hInv hStg hPtrLo hPtrHi hDec hPreT
  dsimp only
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  have hDispP := hParts.2.1
  have hDRetP := hParts.2.2.1
  have hRQP := hParts.2.2.2.2.2.1
  -- Split `hmRQueryHandler` once in `O(1)` via `ProgAt.split_append` (avoids unfolding big sub-blocks)
  have hRQP_app : ProgAt p 55
      (([.load regTmp3 regAPtr, .bin .and regTmp3 regTmp3 regOne, .branch (.eq regTmp3 regZero) 63,
         .copy regTmp1 regAPtr, .copy regTmp2 regAOut, .copy regSrcB regALen,
         .copy regRCaller regOne, .jump 14, .copy regOutPtr regAPtr, .copy regOutLen regALen,
         .const regStage (hmPrimBufBase w), .copy regPaused regZero] : HMProg r_B) ++
       (wordShiftLeft1Code 67 ++
        (([.const regTmp1 (hmPrimBufBase w), .const regTmp2 (hmPrimBufBase w),
           .const regRCaller 2, .jump 14, .const regOutPtr (hmPrimBufBase w),
           .copy regStage regAOut] : HMProg r_B) ++
         (wordShiftRight1PackCode 99 ++
          [.copy regOutLen regSrcB, .const regStage (hmStageBase w)])))) := by
    simpa only [hmRQueryHandler, List.append_assoc] using hRQP
  obtain ⟨hPre12, hR1⟩ := ProgAt.split_append hRQP_app
  change ProgAt p 67 _ at hR1
  obtain ⟨hWSL, hR2⟩ := ProgAt.split_append hR1
  rw [wordShiftLeft1Code_length] at hR2
  obtain ⟨hMid6, hR3⟩ := ProgAt.split_append hR2
  change ProgAt p 99 _ at hR3
  obtain ⟨hWSR, hEpi2⟩ := ProgAt.split_append hR3
  rw [wordShiftRight1PackCode_length] at hEpi2
  obtain ⟨hCall3, hUn2⟩ := ProgAt.split_append (s₁ := [.const regTmp1 (hmPrimBufBase w),
    .const regTmp2 (hmPrimBufBase w), .const regRCaller 2, .jump 14])
    (s₂ := [.const regOutPtr (hmPrimBufBase w), .copy regStage regAOut]) hMid6
  obtain ⟨hPre3, hPre9⟩ := ProgAt.split_append (s₁ := [.load regTmp3 regAPtr,
    .bin .and regTmp3 regTmp3 regOne, .branch (.eq regTmp3 regZero) 63])
    (s₂ := [.copy regTmp1 regAPtr, .copy regTmp2 regAOut, .copy regSrcB regALen,
      .copy regRCaller regOne, .jump 14, .copy regOutPtr regAPtr, .copy regOutLen regALen,
      .const regStage (hmPrimBufBase w), .copy regPaused regZero]) hPre12
  obtain ⟨hFwd4, hPrep4⟩ := ProgAt.split_append (s₁ := [.copy regTmp1 regAPtr,
    .copy regTmp2 regAOut, .copy regSrcB regALen, .copy regRCaller regOne, .jump 14])
    (s₂ := [.copy regOutPtr regAPtr, .copy regOutLen regALen,
      .const regStage (hmPrimBufBase w), .copy regPaused regZero]) hPre9
  have hw0 := G.hw0; have hw2 := G.hw2; have hPow := G.pow16; have hBP := G.bankPos
  have hFitLen1 : Fits w (c.data.regs regALen + 1) :=
    G.fits_succ_of_wordsFor_le_bank (by omega)
  have hWFLen1 : wordsFor w (c.data.regs regALen + 1) ≤ bankSz w := by
    have hS := wordsFor_succ hw0 (c.data.regs regALen)
    have hG := wordsFor_ge hw0 (c.data.regs regALen)
    have := G.hBankLt; omega
  have hFit2 : Fits w 2 := by
    have := G.hw.1; unfold Fits
    exact lt_of_lt_of_le (by decide : 2 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) this)
  have hFitAnd1 : Fits w (c.data.mem (c.data.regs regAPtr) &&& 1) :=
    lt_of_le_of_lt Nat.and_le_right (lt_trans (by decide : 1 < 2) hFit2)
  have hPtrIn8 : c.data.regs regAPtr < 8 * bankSz w := by
    have := G.hBankLt; unfold hmBankBase at *; omega
  -- First 2 instructions: `55: .load regTmp3 regAPtr`, `56: .bin .and regTmp3 regTmp3 regOne`
  let c56 : HMCfg r_B := ⟨56, c.data.set regTmp3 (c.data.mem (c.data.regs regAPtr)),
    c.time + 1, c.queries, insert (c.data.regs regAPtr) c.touched⟩
  have e55 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c56 := by
    simpa [c56, hpc] using exec_load (spec := MPrimGA ℓ Pt + C) c (hpc ▸ hPre3 0 (by simp)) rfl rfl (by omega)
  let c57 : HMCfg r_B := ⟨57, c.data.set regTmp3 (c.data.mem (c.data.regs regAPtr) &&& 1),
    c.time + 2, c.queries, c56.touched⟩
  have e56 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c56 =
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c57 := by
    have hEv : RAMBinOp.eval .and (c56.data.regs regTmp3) (c56.data.regs regOne) =
        c.data.mem (c.data.regs regAPtr) &&& 1 := by
      dsimp only [c56, RAMData.set, RAMBinOp.eval]
      rw [Function.update_self, Function.update_of_ne hm_ne, hInv.hO]
    have hD : c56.data.set regTmp3 (c.data.mem (c.data.regs regAPtr) &&& 1) = c57.data := by
      dsimp [c56, c57, RAMData.set]; congr 1; funext rg
      by_cases h : rg = regTmp3 <;> simp [h]
    have e1 := exec_bin (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) c56 (hPre3 1 (by simp)) hEv hFitAnd1
      (by dsimp [c56]; omega)
    rw [hD] at e1
    simpa [c56, c57] using e1
  have hTestBit0 : ∀ b0 bs', unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) =
      b0 :: bs' → (c.data.mem (c.data.regs regAPtr) &&& 1) = (if b0 then 1 else 0) := by
    intro b0 bs' hU
    have hLenPos : 1 ≤ c.data.regs regALen := by
      have := congrArg List.length hU; rw [unpackWords_length hw0] at this; simp at this; omega
    have hb0 := unpackWords_getElem hw0 c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) 0 (by omega)
    simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod] at hb0
    have h0 : (c.data.mem (c.data.regs regAPtr)).testBit 0 = b0 := by
      rw [← hb0]; simp [hU]
    rw [Nat.and_one_is_mod]; rw [Nat.testBit_zero] at h0
    rcases Nat.mod_two_eq_zero_or_one (c.data.mem (c.data.regs regAPtr)) with h | h <;> simp_all
  rcases qR with pq | cq
  · -- `qR = .inl pq` (`primSpec`, `bit0 = 0`, `regCap0`)
    obtain ⟨⟨bs', hBs⟩, hDecM⟩ := decode_primSum_inl_cons (ℓ := ℓ) (Pt := Pt) hDec
    have hBit0 : c.data.mem (c.data.regs regAPtr) &&& 1 = 0 := by
      simpa using hTestBit0 false bs' hBs
    let c63 : HMCfg r_B := ⟨63, c57.data, c.time + 3, c.queries, c56.touched⟩
    have e57 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c57 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c63 := by
      have hCond : c57.data.regs regTmp3 = c57.data.regs regZero := by
        dsimp only [c57, RAMData.set]
        rw [Function.update_self, Function.update_of_ne hm_ne, hBit0, hInv.hZ]
      simpa [c63, c57] using exec_branch_eq_true (spec := MPrimGA ℓ Pt + C) c57 (hPre3 2 (by simp))
        hCond (by dsimp [c57]; omega)
    -- `63..66`: `.copy regOutPtr regAPtr`, `.copy regOutLen regALen`, `.const regStage (hmPrimBufBase w)`, `.copy regPaused regZero`
    let prep4 : HMProg r_B :=
      [.copy regOutPtr regAPtr, .copy regOutLen regALen, .const regStage (hmPrimBufBase w),
       .copy regPaused regZero]
    have hPrimFit : Fits w (hmPrimBufBase w) := G.fits_of_lt8 (by unfold hmPrimBufBase; omega)
    have ePrep := ramExec_straight (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
      (is := prep4) hPrep4 (c := c63) rfl ⟨hPrimFit, trivial⟩
      (by dsimp [c63, prep4]; omega)
    let c67 : HMCfg r_B := ⟨67, straightData prep4 c63.data, c.time + 7, c.queries, c56.touched⟩
    have hM67 : c67.data.mem = c.data.mem := straightData_mem_of_no_store prep4 c63.data rfl
    have hFr67 : ∀ rg, rg ∉ ([regTmp3, regOutPtr, regOutLen, regStage, regPaused] : List _) →
        c67.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      have h1 := straightData_regs_of_not_mem prep4 c63.data rg
        (by simp [prep4, straightWrittenRegs, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2])
      dsimp only [c67, c63, c57, RAMData.set] at h1 ⊢
      rw [h1, Function.update_of_ne hrg.1]
    have h67Vals : c67.data.regs regOutPtr = c.data.regs regAPtr ∧
        c67.data.regs regOutLen = c.data.regs regALen ∧
        c67.data.regs regStage = hmPrimBufBase w ∧ c67.data.regs regPaused = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · dsimp [c67, c63, c57, prep4, straightData, RAMData.set]
        repeat (first | rw [Function.update_self] | rw [Function.update_of_ne hm_ne])
        try exact hInv.hZ
    have hDivWF : c.data.regs regALen / w + 1 = wordsFor w (c.data.regs regALen + 1) :=
      (wordsFor_succ hw0 (c.data.regs regALen)).symm
    have hDivLeWF : c.data.regs regALen / w ≤ wordsFor w (c.data.regs regALen) :=
      wordsFor_ge hw0 (c.data.regs regALen)
    obtain ⟨c93, eWSL, hpc93, hStg93, hSB93, hMem93, hq93, hTc93, ht93, hFr93⟩ :=
      wordShiftLeft1Code_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) hw2 hWSL false c67 rfl
        ((hFr67 _ hm_nm).trans hInv.hZ) ((hFr67 _ hm_nm).trans hInv.hO) ((hFr67 _ hm_nm).trans hInv.hW)
        (by rw [h67Vals.2.2.2]; rfl) (by rw [h67Vals.2.1]; exact hFitLen1)
        (fun j hj => hM67 ▸ hInv.hMemFit _ (by
          rw [h67Vals.2.1] at hj; rw [h67Vals.1]
          have := G.hBankLt; unfold hmBankBase hmDfltBase at *; omega))
        (Or.inl (by rw [h67Vals.1, h67Vals.2.1, h67Vals.2.2.1]; have := G.hBankLt; unfold hmBankBase hmPrimBufBase at *; omega))
        (G.fits_of_lt8 (by rw [h67Vals.1, h67Vals.2.1]; have := G.hBankLt; unfold hmBankBase at *; omega))
        (G.fits_of_lt8 (by rw [h67Vals.2.1, h67Vals.2.2.1, hDivWF]; unfold hmPrimBufBase; omega))
        (by rw [h67Vals.2.1]; dsimp [c67]; omega)
    simp only [h67Vals.1, h67Vals.2.1, h67Vals.2.2.1, hM67] at hStg93 hSB93 hMem93 hTc93 ht93
    -- `93..96`: `.const regTmp1 (hmPrimBufBase w)`, `.const regTmp2 (hmPrimBufBase w)`, `.const regRCaller 2`, `.jump 14`
    let call3 : HMProg r_B :=
      [.const regTmp1 (hmPrimBufBase w), .const regTmp2 (hmPrimBufBase w), .const regRCaller 2]
    have eCall := ramExec_straight_jump (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
      (is := call3) hCall3 hpc93 ⟨hPrimFit, hPrimFit, hFit2, trivial⟩
      (by dsimp [call3, c67] at ht93 ⊢; omega)
    let cD : HMCfg r_B := ⟨14, straightData call3 c93.data, c93.time + 4, c93.queries, c93.touched⟩
    have hMD : cD.data.mem = writeWords c.data.mem (hmPrimBufBase w)
        (packBits w (false :: unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen))) :=
      (straightData_mem_of_no_store call3 c93.data rfl).trans hMem93
    have hFrD : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regStage, regTmp1, regTmp2, regTmp3,
        regCur, regSrcB, regPaused, regRCaller] : List _) → cD.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      have h1 := straightData_regs_of_not_mem call3 c93.data rg
        (by simp [call3, straightWrittenRegs, hrg.2.2.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2])
      have h2 := hFr93 rg (by simp [hrg.1, hrg.2.2.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.1,
        hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.1])
      exact h1.trans (h2.trans (hFr67 rg (by simp [hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.2.2.1,
        hrg.2.2.2.2.2.2.2.2.1])))
    have hInvD : HMGlobalInv w bankSize Q_L cD :=
      { hZ := (hFrD _ hm_nm).trans hInv.hZ
        hO := (hFrD _ hm_nm).trans hInv.hO
        hW := (hFrD _ hm_nm).trans hInv.hW
        hBank := (hFrD _ hm_nm).trans hInv.hBank
        hBankSz := (hFrD _ hm_nm).trans hInv.hBankSz
        hMemFit := hMD ▸ memFitBelow_writeWords_packBits hInv.hMemFit _ _
        hTouched := fun x hx => by
          have h1 := hTc93 hx
          simp only [c67, c56, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at h1
          rcases h1 with ((rfl | hx0) | ⟨_, _⟩) | ⟨_, _⟩
          · exact hPtrIn8
          · exact hInv.hTouched x hx0
          · have := G.hBankLt; unfold hmBankBase at *; omega
          · unfold hmPrimBufBase at *; omega
        hCap0Fit := by rw [hFrD _ hm_nm]; exact hInv.hCap0Fit
        hCap1Fit := by rw [hFrD _ hm_nm]; exact hInv.hCap1Fit
        hCap2Fit := by rw [hFrD _ hm_nm]; exact hInv.hCap2Fit
        hFuelFit := by rw [hFrD _ hm_nm]; exact hInv.hFuelFit
        hRem0Fit := by rw [hFrD _ hm_nm]; exact hInv.hRem0Fit
        hRem1Fit := by rw [hFrD _ hm_nm]; exact hInv.hRem1Fit
        hQSum := by rw [show cD.queries = c.queries from hq93, hFrD _ hm_nm, hFrD _ hm_nm, hFrD _ hm_nm]; exact hInv.hQSum }
    have hDRegs : cD.data.regs regTmp1 = hmPrimBufBase w ∧ cD.data.regs regTmp2 = hmPrimBufBase w ∧
        cD.data.regs regRCaller = 2 ∧ cD.data.regs regSrcB = c.data.regs regALen + 1 :=
      ⟨by dsimp [cD, call3, straightData, RAMData.set]; rw [Function.update_of_ne hm_ne, Function.update_of_ne hm_ne, Function.update_self],
       by dsimp [cD, call3, straightData, RAMData.set]; rw [Function.update_of_ne hm_ne, Function.update_self],
       by dsimp [cD, call3, straightData, RAMData.set]; rw [Function.update_self],
       (straightData_regs_of_not_mem call3 c93.data regSrcB (by dsimp [call3, straightWrittenRegs]; exact hm_nm)).trans hSB93⟩
    have hUnpD : unpackWords w cD.data.mem (cD.data.regs regTmp1) (cD.data.regs regSrcB) =
        false :: unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) := by
      rw [hDRegs.1, hDRegs.2.2.2, hMD]
      have hL : (false :: unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)).length =
          c.data.regs regALen + 1 := by simp [unpackWords_length hw0]
      rw [← hL]; exact unpackWords_writeWords_packBits hw0 c.data.mem (hmPrimBufBase w) _
    have hWFLen1Le : wordsFor w (c.data.regs regALen + 1) ≤ wordsFor w (c.data.regs regALen) + 1 := by
      rw [wordsFor_succ hw0]; omega
    have hDisp := hmDispatch3Left_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := maxTime) G hDispP cD rfl hInvD
      (q := .inl (.inl pq)) (rem := rem)
      (by rw [hDRegs.1, hDRegs.2.2.2]; unfold hmPrimBufBase; omega)
      (by rw [hDRegs.1]; unfold hmPrimBufBase; omega)
      (by rw [hUnpD]; exact hDecM)
      (by rw [hDRegs.2.2.2]; dsimp [cD, c67] at ht93 ⊢; omega)
    have hCapDEq : cD.data.regs regCap0 = c.data.regs regCap0 := hFrD _ hm_nm
    have hPreExec : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime cD :=
      e55.trans (e56.trans (e57.trans (ePrep.trans (eWSL.trans eCall))))
    dsimp only at hDisp; rw [hCapDEq] at hDisp
    split_ifs with hCap0
    · simp only [hCap0, ↓reduceIte] at hDisp
      obtain ⟨c_ab, eAb, hpcAb, hInvAb, _, _, htAb, _⟩ := hDisp
      exact ⟨c_ab, hPreExec.trans eAb, hpcAb, hInvAb, by dsimp [cD, c67] at ht93 htAb; omega⟩
    · simp only [hCap0, ↓reduceIte] at hDisp
      obtain ⟨cont, c32, eDisp, hA32⟩ := hDisp
      -- Execute post-query unshift from `32` (`dRetPC`) → `97` (`rPrimUnshiftPC`) → `125` (`rPhaseRetPC`)
      refine ⟨cont, hPreExec.trans eDisp, fun a hFitP1 hOutLo hOutBank hTimeA => ?_⟩
      set pairBits := BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (primSpec + C).Range q')
      change c.time + 12 * (1 + wordsFor w (c.data.regs regALen) + wordsFor w pairBits.length) + 60 ≤ maxTime at hTimeA
      have hPairM : BitCodec.encode (⟨.inl (.inl pq), a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q') =
          false :: pairBits := rfl
      have hLenM : (BitCodec.encode (⟨.inl (.inl pq), a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q')).length =
          pairBits.length + 1 := by rw [hPairM, List.length_cons]
      have hWFP1Le : wordsFor w (pairBits.length + 1) ≤ wordsFor w pairBits.length + 1 := by
        rw [wordsFor_succ hw0]; have := wordsFor_ge hw0 pairBits.length; omega
      have hWFP1 : wordsFor w (pairBits.length + 1) ≤ bankSz w := by
        have := G.hBankLt; omega
      obtain ⟨eA32, hpc32, hInv32, hMem32, hOL32, hCap32, hq32, ht32, hFr32⟩ :=
        hA32 a (by rw [hLenM]; exact hFitP1)
          (by rw [hDRegs.2.1, hLenM]; unfold hmPrimBufBase; omega)
          (by rw [hDRegs.2.2.2, hLenM]; dsimp [cD, c67] at ht93 ⊢; omega)
      rw [hDRegs.2.2.2, hLenM] at ht32
      -- `32..34`: `hmDispatchRet` (`regRCaller = 2` -> `97 = L.rPrimUnshiftPC`)
      have hRC32 : (c32 a).data.regs regRCaller = 2 := (hFr32 _ hm_nm).trans hDRegs.2.2.1
      let c33 : HMCfg r_B := ⟨33, (c32 a).data, (c32 a).time + 1, (c32 a).queries, (c32 a).touched⟩
      let c34 : HMCfg r_B := ⟨34, (c32 a).data, (c32 a).time + 2, (c32 a).queries, (c32 a).touched⟩
      let c97 : HMCfg r_B := ⟨97, (c32 a).data, (c32 a).time + 3, (c32 a).queries, (c32 a).touched⟩
      have e32 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime (c32 a) =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c97 := by
        have e1 := exec_branch_eq_false (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime) (c32 a) (hpc32 ▸ hDRetP 0 (by simp))
          (by rw [hRC32, hInv32.hZ]; decide) (by dsimp [cD, c67] at ht93 ht32 ⊢; omega)
        have e2 := exec_branch_eq_false (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime) c33 (hDRetP 1 (by simp))
          (by dsimp [c33]; rw [hRC32, hInv32.hO]; decide) (by dsimp [c33, cD, c67] at ht93 ht32 ⊢; omega)
        have e3 := exec_jump (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime) c34 (hDRetP 2 (by simp))
          (by dsimp [c34, cD, c67] at ht93 ht32 ⊢; omega)
        rw [hpc32] at e1
        exact e1.trans (e2.trans e3)
      -- `97..98`: `.const regOutPtr (hmPrimBufBase w)`, `.copy regStage regAOut`
      let un2 : HMProg r_B := [.const regOutPtr (hmPrimBufBase w), .copy regStage regAOut]
      have eUn2 := ramExec_straight (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
        (is := un2) hUn2 (c := c97) rfl ⟨hPrimFit, trivial⟩
        (by dsimp [c97, un2, cD, c67] at ht93 ht32 ⊢; omega)
      let c99 : HMCfg r_B := ⟨99, straightData un2 (c32 a).data, (c32 a).time + 5,
        (c32 a).queries, (c32 a).touched⟩
      have hM99 : c99.data.mem = writeWords cD.data.mem (hmPrimBufBase w) (packBits w (false :: pairBits)) := by
        rw [straightData_mem_of_no_store un2 _ rfl, hMem32, hDRegs.2.1, hPairM]
      have hFr99 : ∀ rg, rg ∉ ([regOutPtr, regStage] : List _) → c99.data.regs rg = (c32 a).data.regs rg :=
        fun rg hrg => straightData_regs_of_not_mem un2 _ rg (by simp [un2, straightWrittenRegs, hrg])
      have h99Vals : c99.data.regs regOutPtr = hmPrimBufBase w ∧
          c99.data.regs regStage = c.data.regs regAOut ∧
          c99.data.regs regOutLen = pairBits.length + 1 := by
        have hAO32 : (c32 a).data.regs regAOut = c.data.regs regAOut := (hFr32 _ hm_nm).trans (hFrD _ hm_nm)
        refine ⟨by dsimp [c99, un2, straightData, RAMData.set]; rw [Function.update_of_ne hm_ne, Function.update_self],
          by dsimp [c99, un2, straightData, RAMData.set]; rw [Function.update_self, Function.update_of_ne hm_ne, hAO32],
          (hFr99 _ hm_nm).trans (hOL32.trans hLenM)⟩
      -- `99..122`: `wordShiftRight1PackCode 99`
      have hDivP : pairBits.length / w ≤ wordsFor w pairBits.length := wordsFor_ge hw0 pairBits.length
      obtain ⟨c123, eWSR, hpc123, _, hSB123, hMem123, hq123, hTc123, ht123, hFr123⟩ :=
        wordShiftRight1PackCode_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) hw2 hWSR c99 rfl
          ((hFr99 _ hm_nm).trans hInv32.hZ) ((hFr99 _ hm_nm).trans hInv32.hO) ((hFr99 _ hm_nm).trans hInv32.hW)
          (by rw [h99Vals.2.2]; omega) (by rw [h99Vals.2.2]; exact hFitP1)
          (fun j hj => hM99 ▸ memFitBelow_writeWords_packBits hInvD.hMemFit _ _ _ (by
            rw [h99Vals.2.2] at hj; rw [h99Vals.1]; unfold hmPrimBufBase hmDfltBase; omega))
          (Or.inr (by rw [h99Vals.1, h99Vals.2.1, h99Vals.2.2, Nat.add_sub_cancel]; have := G.hBankLt; unfold hmBankBase hmPrimBufBase at *; omega))
          (G.fits_of_lt8 (by rw [h99Vals.1, h99Vals.2.2]; unfold hmPrimBufBase; omega))
          (G.fits_of_lt8 (by rw [h99Vals.2.1, h99Vals.2.2, Nat.add_sub_cancel]; have := G.hBankLt; unfold hmBankBase at *; omega))
          (by rw [h99Vals.2.2, Nat.add_sub_cancel]; dsimp [c99, cD, c67] at ht93 ht32 ⊢; omega)
      simp only [h99Vals.1, h99Vals.2.1, h99Vals.2.2, Nat.add_sub_cancel] at hSB123 hMem123 hTc123 ht123
      have hUnp99 : unpackWords w c99.data.mem (hmPrimBufBase w) (pairBits.length + 1) =
          false :: pairBits := by
        rw [hM99]; simpa [List.length_cons] using unpackWords_writeWords_packBits hw0 cD.data.mem (hmPrimBufBase w) (false :: pairBits)
      rw [hUnp99] at hMem123; simp only [List.drop_succ_cons, List.drop_zero] at hMem123
      -- `123..124`: `.copy regOutLen regSrcB`, `.const regStage (hmStageBase w)` -> `125`
      let epi2 : HMProg r_B := [.copy regOutLen regSrcB, .const regStage (hmStageBase w)]
      have hStgFit : Fits w (hmStageBase w) := G.fits_of_lt8 (by unfold hmStageBase; omega)
      have eEpi := ramExec_straight (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
        (is := epi2) hEpi2 hpc123 ⟨hStgFit, trivial⟩
        (by dsimp [epi2, c99, cD, c67] at ht93 ht32 ht123 ⊢; omega)
      let c125 : HMCfg r_B := ⟨125, straightData epi2 c123.data, c123.time + 2, c123.queries, c123.touched⟩
      have hFr125 : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur,
          regSrcB, regPaused, regRCaller, regCap0] : List _) →
          c125.data.regs rg = c.data.regs rg := fun rg hrg => by
        by_cases hSt : rg = regStage
        · subst hSt; dsimp [c125, epi2, straightData, RAMData.set]; rw [Function.update_self, hStg]
        · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          have h1 := straightData_regs_of_not_mem epi2 c123.data rg (by simp [epi2, straightWrittenRegs, hrg.2.1, hSt])
          have h2 := hFr123 rg (by simp [hrg.1, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.1,
            hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.1])
          have h3 := hFr99 rg (by simp [hrg.1, hSt])
          have h4 := hFr32 rg (by simp [hrg.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2])
          have h5 := hFrD rg (by simp [hrg.1, hrg.2.1, hSt, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.1,
            hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.1])
          exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
      have hCap125 : c125.data.regs regCap0 = c.data.regs regCap0 - 1 := by
        have h1 := straightData_regs_of_not_mem epi2 c123.data regCap0 (by dsimp [epi2, straightWrittenRegs]; exact hm_nm)
        have h2 := hFr123 regCap0 hm_nm
        have h3 := hFr99 regCap0 hm_nm
        exact h1.trans (h2.trans (h3.trans hCap32))
      have hInv125 : HMGlobalInv w bankSize Q_L c125 :=
        { hZ := (hFr125 _ hm_nm).trans hInv.hZ
          hO := (hFr125 _ hm_nm).trans hInv.hO
          hW := (hFr125 _ hm_nm).trans hInv.hW
          hBank := (hFr125 _ hm_nm).trans hInv.hBank
          hBankSz := (hFr125 _ hm_nm).trans hInv.hBankSz
          hMemFit := by
            rw [show c125.data.mem = writeWords c99.data.mem (c.data.regs regAOut) (packBits w pairBits) from
              (straightData_mem_of_no_store epi2 _ rfl).trans hMem123]
            exact memFitBelow_writeWords_packBits
              (hM99 ▸ memFitBelow_writeWords_packBits hInvD.hMemFit _ _) _ _
          hTouched := fun x hx => by
            have h1 := hTc123 hx
            simp only [c99, Finset.mem_union, Finset.mem_Ico] at h1
            rcases h1 with (hx32 | ⟨_, _⟩) | ⟨_, _⟩
            · exact hInv32.hTouched x hx32
            · unfold hmPrimBufBase at *; omega
            · have := G.hBankLt; unfold hmBankBase at *; omega
          hCap0Fit := by rw [hCap125]; have := hInv.hCap0Fit; unfold Fits at *; omega
          hCap1Fit := by rw [hFr125 _ hm_nm]; exact hInv.hCap1Fit
          hCap2Fit := by rw [hFr125 _ hm_nm]; exact hInv.hCap2Fit
          hFuelFit := by rw [hFr125 _ hm_nm]; exact hInv.hFuelFit
          hRem0Fit := by rw [hFr125 _ hm_nm]; exact hInv.hRem0Fit
          hRem1Fit := by rw [hFr125 _ hm_nm]; exact hInv.hRem1Fit
          hQSum := by
            have hqEq : c125.queries = (c32 a).queries := hq123
            rw [hqEq, hCap125, hFr125 _ hm_nm, hFr125 _ hm_nm]
            have hQS := hInv32.hQSum
            rw [hCap32, hFr32 regCap1 hm_nm, hFr32 regCap2 hm_nm,
              hFrD regCap1 hm_nm, hFrD regCap2 hm_nm] at hQS
            exact hQS }
      refine ⟨c125, eA32.trans (e32.trans (eUn2.trans (eWSR.trans eEpi))), rfl, hInv125,
        by dsimp [c125, epi2, straightData, RAMData.set]; rw [Function.update_self],
        by dsimp [c125, epi2, straightData, RAMData.set]; rw [Function.update_of_ne hm_ne, Function.update_self, hSB123],
        hCap125, fun addr hAddr => ?_, by dsimp [c125, c99, cD, c67] at ht93 ht32 ht123 ⊢; omega, hFr125⟩
      have hM125 : c125.data.mem = writeWords c99.data.mem (c.data.regs regAOut) (packBits w pairBits) :=
        (straightData_mem_of_no_store epi2 _ rfl).trans hMem123
      rw [hM125]
      by_cases hIn : c.data.regs regAOut ≤ addr ∧ addr < c.data.regs regAOut + (packBits w pairBits).length
      · rw [writeWords_at_in _ _ _ addr hIn.1 hIn.2, writeWords_at_in _ _ _ addr hIn.1 hIn.2]
      · rw [writeWords_out _ _ _ addr (by omega), writeWords_out _ _ _ addr (by omega), hM99,
          writeWords_out _ _ _ addr (by have := G.hBankLt; unfold hmBankBase hmPrimBufBase at *; omega), hMD,
          writeWords_out _ _ _ addr (by have := G.hBankLt; unfold hmBankBase hmPrimBufBase at *; omega)]
  · -- `qR = .inr cq` (`C`, `bit0 = 1`, `regCap2`)
    obtain ⟨⟨bs', hBs⟩, hDecM⟩ := decode_primSum_inr_cons (ℓ := ℓ) (Pt := Pt) hDec
    have hBit0 : c.data.mem (c.data.regs regAPtr) &&& 1 = 1 := by
      simpa using hTestBit0 true bs' hBs
    let c58 : HMCfg r_B := ⟨58, c57.data, c.time + 3, c.queries, c56.touched⟩
    have e57 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c57 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c58 := by
      have hCond : c57.data.regs regTmp3 ≠ c57.data.regs regZero := by
        dsimp only [c57, RAMData.set]
        rw [Function.update_self, Function.update_of_ne hm_ne, hBit0, hInv.hZ]; decide
      simpa [c58, c57] using exec_branch_eq_false (spec := MPrimGA ℓ Pt + C) c57 (hPre3 2 (by simp))
        hCond (by dsimp [c57]; omega)
    -- `58..62`: `.copy regTmp1 regAPtr`, `.copy regTmp2 regAOut`, `.copy regSrcB regALen`, `.copy regRCaller regOne`, `.jump 14`
    let fwd4 : HMProg r_B :=
      [.copy regTmp1 regAPtr, .copy regTmp2 regAOut, .copy regSrcB regALen, .copy regRCaller regOne]
    have eFwd := ramExec_straight_jump (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
      (is := fwd4) hFwd4 (c := c58) rfl trivial
      (by dsimp [c58, fwd4]; omega)
    let cD : HMCfg r_B := ⟨14, straightData fwd4 c58.data, c.time + 8, c.queries, c56.touched⟩
    have hMD : cD.data.mem = c.data.mem := straightData_mem_of_no_store fwd4 c58.data rfl
    have hFrD : ∀ rg, rg ∉ ([regTmp1, regTmp2, regTmp3, regSrcB, regRCaller] : List _) →
        cD.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      have h1 := straightData_regs_of_not_mem fwd4 c58.data rg
        (by simp [fwd4, straightWrittenRegs, hrg.1, hrg.2.1, hrg.2.2.2.1, hrg.2.2.2.2])
      dsimp only [cD, c58, c57, RAMData.set] at h1 ⊢
      rw [h1, Function.update_of_ne hrg.2.2.1]
    have hDRegs : cD.data.regs regTmp1 = c.data.regs regAPtr ∧
        cD.data.regs regTmp2 = c.data.regs regAOut ∧ cD.data.regs regSrcB = c.data.regs regALen ∧
        cD.data.regs regRCaller = 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · dsimp [cD, c58, c57, fwd4, straightData, RAMData.set]
        repeat (first | rw [Function.update_self] | rw [Function.update_of_ne hm_ne])
        try exact hInv.hO
    have hInvD : HMGlobalInv w bankSize Q_L cD :=
      { hZ := (hFrD _ hm_nm).trans hInv.hZ
        hO := (hFrD _ hm_nm).trans hInv.hO
        hW := (hFrD _ hm_nm).trans hInv.hW
        hBank := (hFrD _ hm_nm).trans hInv.hBank
        hBankSz := (hFrD _ hm_nm).trans hInv.hBankSz
        hMemFit := hMD ▸ hInv.hMemFit
        hTouched := fun x hx => by
          rcases Finset.mem_insert.1 hx with rfl | hx0
          · exact hPtrIn8
          · exact hInv.hTouched x hx0
        hCap0Fit := by rw [hFrD _ hm_nm]; exact hInv.hCap0Fit
        hCap1Fit := by rw [hFrD _ hm_nm]; exact hInv.hCap1Fit
        hCap2Fit := by rw [hFrD _ hm_nm]; exact hInv.hCap2Fit
        hFuelFit := by rw [hFrD _ hm_nm]; exact hInv.hFuelFit
        hRem0Fit := by rw [hFrD _ hm_nm]; exact hInv.hRem0Fit
        hRem1Fit := by rw [hFrD _ hm_nm]; exact hInv.hRem1Fit
        hQSum := by rw [show cD.queries = c.queries from rfl, hFrD _ hm_nm, hFrD _ hm_nm, hFrD _ hm_nm]; exact hInv.hQSum }
    have hDisp := hmDispatch3Left_exec (ℓ := ℓ) (Pt := Pt) (C := C) (maxTime := maxTime) G hDispP cD rfl hInvD
      (q := .inr cq) (rem := rem)
      (by rw [hDRegs.1, hDRegs.2.2.1]; have := G.hBankLt; unfold hmBankBase at *; omega)
      (by rw [hDRegs.1]; exact hPtrIn8)
      (by rw [hMD, hDRegs.1, hDRegs.2.2.1]; exact hDecM)
      (by rw [hDRegs.2.2.1]; dsimp [cD]; omega)
    have hCapDEq : cD.data.regs regCap2 = c.data.regs regCap2 := hFrD _ hm_nm
    have hPreExec : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime cD :=
      e55.trans (e56.trans (e57.trans eFwd))
    dsimp only at hDisp; rw [hCapDEq] at hDisp
    split_ifs with hCap2
    · simp only [hCap2, ↓reduceIte] at hDisp
      obtain ⟨c_ab, eAb, hpcAb, hInvAb, _, _, htAb, _⟩ := hDisp
      exact ⟨c_ab, hPreExec.trans eAb, hpcAb, hInvAb, by dsimp [cD] at htAb; omega⟩
    · simp only [hCap2, ↓reduceIte] at hDisp
      obtain ⟨cont, c32, eDisp, hA32⟩ := hDisp
      refine ⟨cont, hPreExec.trans eDisp, fun a hFitP1 _ hOutBank hTimeA => ?_⟩
      set pairBits := BitCodec.encode (⟨.inr cq, a⟩ : Σ q', (primSpec + C).Range q')
      change c.time + 12 * (1 + wordsFor w (c.data.regs regALen) + wordsFor w pairBits.length) + 60 ≤ maxTime at hTimeA
      have hPairM : BitCodec.encode (⟨.inr cq, a⟩ : Σ q', (MPrimGA ℓ Pt + C).Range q') = pairBits := rfl
      obtain ⟨eA32, hpc32, hInv32, hMem32, hOL32, hCap32, _, ht32, hFr32⟩ :=
        hA32 a (by rw [hPairM]; unfold Fits at hFitP1 ⊢; omega)
          (by rw [hDRegs.2.1, hPairM]; have := G.hBankLt; unfold hmBankBase at *; omega)
          (by rw [hDRegs.2.2.1, hPairM]; dsimp [cD]; omega)
      rw [hDRegs.2.2.1, hPairM] at ht32
      -- `32..33`: `hmDispatchRet` (`regRCaller = 1` -> `125 = L.rPhaseRetPC`)
      have hRC32 : (c32 a).data.regs regRCaller = 1 := (hFr32 _ hm_nm).trans hDRegs.2.2.2
      let c33 : HMCfg r_B := ⟨33, (c32 a).data, (c32 a).time + 1, (c32 a).queries, (c32 a).touched⟩
      let c125 : HMCfg r_B := ⟨125, (c32 a).data, (c32 a).time + 2, (c32 a).queries, (c32 a).touched⟩
      have e32 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime (c32 a) =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c125 := by
        have e1 := exec_branch_eq_false (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime) (c32 a) (hpc32 ▸ hDRetP 0 (by simp))
          (by rw [hRC32, hInv32.hZ]; decide) (by dsimp [cD] at ht32; omega)
        have e2 := exec_branch_eq_true (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime) c33 (hDRetP 1 (by simp))
          (by dsimp [c33]; rw [hRC32, hInv32.hO]) (by dsimp [c33, cD] at ht32 ⊢; omega)
        rw [hpc32] at e1
        exact e1.trans e2
      have hFr125 : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur,
          regSrcB, regPaused, regRCaller, regCap2] : List _) →
          c125.data.regs rg = c.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hFr32 rg (by simp [hrg.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2])).trans
          (hFrD rg (by simp [hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.1]))
      refine ⟨c125, eA32.trans e32, rfl,
        { hInv32 with hTouched := hInv32.hTouched },
        (hFr125 _ hm_nm).trans hStg, hOL32.trans (congrArg List.length hPairM),
        hCap32, fun addr _ => by rw [show c125.data.mem = (c32 a).data.mem from rfl, hMem32, hMD, hDRegs.2.1, hPairM],
        by dsimp [c125, cD] at ht32 ⊢; omega, hFr125⟩

/-- Execute `hmHdlExit` (`L.hdlExitPC → L.advDispPC`): clamps `out_R` via `hndlAnsCapFallbackCode`
to `hndlKeyIndAnsBudget S b 0`, prepends `true :: BitCodec.encode kq` in Bank 6, packs the
`(keyIndSpec S)` response pair into `regBSaveOut` (Banks `0..3`), restores `regStage` / `regRetIdx`,
and jumps to `L.advDispPC` in `≤ 32 * n_ki + 21 * maxAns + 80` steps while preserving Bank 4. -/
theorem hmHdlExit_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {b : QueryBudget}
    {r_B w bankSize inWords n_ki nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki (hndlKeyIndAnsBound S b 0) nIO Q_L)
    (c : HMCfg r_B) (kq : KeyIndQuery S) (out_R : List Bool)
    (decR : (t : KeyIndQuery S) → List Bool → KeyIndResponse) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let maxAns := hndlKeyIndAnsBound S b 0
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    c.pc = L.hdlExitPC →
    HMGlobalInv w bankSize Q_L c →
    c.data.regs regStage = hmStageBase w →
    c.data.regs regBSaveQL = (BitCodec.encode kq).length →
    (BitCodec.encode kq).length ≤ n_ki →
    hmBankBase w ≤ c.data.regs regAPtr →
    c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ hmBankBase w + bankSize →
    unpackWords w c.data.mem (hmStageBase w) (BitCodec.encode kq).length = BitCodec.encode kq →
    unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = out_R →
    BitCodec.encode kq ++ out_R =
      BitCodec.encode (⟨kq, decR kq out_R⟩ : Σ q', (keyIndSpec S).Range q') →
    (∀ ans_eff : KeyIndResponse,
      ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b 0) kq ans_eff →
      c.data.regs regBSaveOut +
        wordsFor w (BitCodec.encode (⟨.inr kq, ans_eff⟩ :
          Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')).length ≤ 4 * bankSz w) →
    c.time + (32 * n_ki + 21 * maxAns + 96) ≤ maxTime →
    ∃ (c' : HMCfg r_B) (ans_eff : KeyIndResponse),
      let pairBits := BitCodec.encode (⟨.inr kq, ans_eff⟩ :
        Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c' ∧
      c'.pc = L.advDispPC ∧
      HMGlobalInv w bankSize Q_L c' ∧
      c'.data.regs regStage = hmStageBase w ∧
      c'.data.regs regRetIdx = c.data.regs regBSaveRet ∧
      c'.data.regs regSrcB = pairBits.length ∧
      ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b 0) kq ans_eff ∧
      (out_R.length ≤ hndlKeyIndAnsBudget S b 0 kq → ans_eff = decR kq out_R) ∧
      (∀ a < 4 * bankSz w,
        c'.data.mem a = writeWords c.data.mem (c.data.regs regBSaveOut) (packBits w pairBits) a) ∧
      (∀ a, hmBankBase w ≤ a → a < hmBankBase w + bankSize → c'.data.mem a = c.data.mem a) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + (32 * n_ki + 21 * maxAns + 96) ∧
      ∀ rg : HMReg r_B,
        rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2,
          regTmp3, regCur, regSrcB, regPaused, regSaveOP, regSaveOL] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  intro L maxAns p hpc hInv hStg hSaveQL hkLen hPtrLo hPtrHi hUnpQ hUnpO hEncPair hOutB4 hTime
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  have hExitP : ProgAt p L.hdlExitPC (hmHdlExit w maxAns L.hdlExitPC L.advDispPC) :=
    hParts.2.2.2.2.2.2.2.2.2.2.1
  have hw0 := G.hw0; have hw2 := G.hw2; have hPow := G.pow16; have hBP := G.bankPos
  have hMaxFit : maxAns < 2 ^ w := G.fits_of_lt8 (by have := G.hAnsLeIO; have := G.hIOLt; omega)
  have hFbSpec := hndlAnsCapFallback_spec (r_R := rChain) (r_A := r_B) S b w 0
    (hmStageBase w) (hmDfltBase w) G.hw.1 hMaxFit
  have hExitP_app : ProgAt p L.hdlExitPC
      (([.copy regOutPtr regAPtr, .copy regOutLen regALen, .copy regALen regBSaveQL,
         .const regTmp1 (2 ^ 10), .branch (.lt regTmp1 regOutLen) (L.hdlExitPC + 6),
         .jump (L.hdlExitPC + 27)] : HMProg r_B) ++
       (hndlAnsCapFallbackCode w (hmDfltBase w) maxAns (L.hdlExitPC + 6) ++
        (([.copy regSaveOP regOutPtr, .copy regSaveOL regOutLen, .copy regOutPtr regStage,
           .copy regOutLen regBSaveQL, .const regStage (hmPrimBufBase w), .copy regPaused regOne] : HMProg r_B) ++
         (wordShiftLeft1Code (L.hdlExitPC + 33) ++
          (([.copy regOutPtr regSaveOP, .copy regOutLen regSaveOL,
             .copy regALen regSrcB, .copy regAOut regBSaveOut] : HMProg r_B) ++
           (concatPackToACode (L.hdlExitPC + 63) ++
            [.const regStage (hmStageBase w), .copy regRetIdx regBSaveRet, .jump L.advDispPC])))))) := by
    simpa only [hmHdlExit, List.append_assoc] using hExitP
  obtain ⟨_, hEx1⟩ := ProgAt.split_append hExitP_app
  change ProgAt p (L.hdlExitPC + 6) _ at hEx1
  obtain ⟨hFbP, hEx2⟩ := ProgAt.split_append hEx1
  rw [hFbSpec.len_eq, Nat.add_assoc] at hEx2
  change ProgAt p (L.hdlExitPC + 27) _ at hEx2
  obtain ⟨hPre6, hEx3⟩ := ProgAt.split_append hEx2
  rw [Nat.add_assoc] at hEx3
  change ProgAt p (L.hdlExitPC + 33) _ at hEx3
  obtain ⟨hWSL, hEx4⟩ := ProgAt.split_append hEx3
  rw [wordShiftLeft1Code_length, Nat.add_assoc] at hEx4
  change ProgAt p (L.hdlExitPC + 59) _ at hEx4
  obtain ⟨hMid4, hEx5⟩ := ProgAt.split_append hEx4
  rw [Nat.add_assoc] at hEx5
  change ProgAt p (L.hdlExitPC + 63) _ at hEx5
  obtain ⟨hCat, hTail2⟩ := ProgAt.split_append hEx5
  rw [concatPackToACode_length, Nat.add_assoc] at hTail2
  change ProgAt p (L.hdlExitPC + 108) _ at hTail2
  have h1024Fit : Fits w (2 ^ 10) := by
    have := G.hw.1; unfold Fits
    exact lt_of_lt_of_le (by decide : 2 ^ 10 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) this)
  -- `0..3`: `.copy regOutPtr regAPtr`, `.copy regOutLen regALen`, `.copy regALen regBSaveQL`, `.const regTmp1 (2 ^ 10)`
  let pre4 : HMProg r_B :=
    [.copy regOutPtr regAPtr, .copy regOutLen regALen, .copy regALen regBSaveQL,
     .const regTmp1 (2 ^ 10)]
  have hPre4 : ProgAt p L.hdlExitPC pre4 := fun j hj => by
    have h := hExitP j (by simp [hmHdlExit, pre4] at hj ⊢; omega)
    have hj4 : j < 4 := hj
    interval_cases j <;> simpa [pre4, hmHdlExit] using h
  have ePre := ramExec_straight (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
    (is := pre4) hPre4 hpc ⟨h1024Fit, trivial⟩ (by dsimp [pre4]; omega)
  let c4 : HMCfg r_B := ⟨L.hdlExitPC + 4, straightData pre4 c.data, c.time + 4, c.queries, c.touched⟩
  have hM4 : c4.data.mem = c.data.mem := straightData_mem_of_no_store pre4 c.data rfl
  have hFr4 : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regALen, regTmp1] : List _) →
      c4.data.regs rg = c.data.regs rg := fun rg hrg =>
    straightData_regs_of_not_mem pre4 c.data rg (by simp [pre4, straightWrittenRegs, hrg])
  have h4Vals : c4.data.regs regOutPtr = c.data.regs regAPtr ∧
      c4.data.regs regOutLen = c.data.regs regALen ∧
      c4.data.regs regALen = (BitCodec.encode kq).length ∧ c4.data.regs regTmp1 = 2 ^ 10 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · dsimp [c4, pre4, straightData, RAMData.set]
      repeat (first | rw [Function.update_self] | rw [Function.update_of_ne hm_ne])
      try exact hSaveQL
  have hOutLenEq : c.data.regs regALen = out_R.length := by
    rw [← hUnpO, unpackWords_length hw0]
  -- Fast-path vs fallback (`hdlExitPC + 4 .. hdlExitPC + 27`):
  have hMid : ∃ (c27 : HMCfg r_B) (ans_eff : KeyIndResponse),
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c4 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c27 ∧
      c27.pc = L.hdlExitPC + 27 ∧
      ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b 0) kq ans_eff ∧
      (out_R.length ≤ hndlKeyIndAnsBudget S b 0 kq → ans_eff = decR kq out_R) ∧
      c27.data.regs regOutLen ≤ hndlKeyIndAnsBudget S b 0 kq ∧
      BitCodec.encode kq ++ unpackWords w c27.data.mem (c27.data.regs regOutPtr) (c27.data.regs regOutLen) =
        BitCodec.encode (⟨kq, ans_eff⟩ : Σ q', (keyIndSpec S).Range q') ∧
      ((hmBankBase w ≤ c27.data.regs regOutPtr ∧
        c27.data.regs regOutPtr + wordsFor w (c27.data.regs regOutLen) ≤ hmBankBase w + bankSize) ∨
       (hmDfltBase w ≤ c27.data.regs regOutPtr ∧
        c27.data.regs regOutPtr + wordsFor w (c27.data.regs regOutLen) ≤ hmDfltBase w + 1)) ∧
      (∀ addr, addr < hmDfltBase w → c27.data.mem addr = c.data.mem addr) ∧
      (∀ addr < hmDfltBase w, c27.data.mem addr < 2 ^ w) ∧
      c27.queries = c.queries ∧
      (∀ a ∈ c27.touched, a < 8 * bankSz w) ∧
      c27.time ≤ c.time + 24 ∧
      ∀ rg : HMReg r_B, rg ∉ ([regALen, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur] : List _) →
        c27.data.regs rg = c.data.regs rg := by
    by_cases hGt : 2 ^ 10 < c.data.regs regALen
    · -- Branch taken to `hdlExitPC + 6`, run `hndlAnsCapFallbackCode`
      let c6 : HMCfg r_B := ⟨L.hdlExitPC + 6, c4.data, c.time + 5, c.queries, c.touched⟩
      have e4 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c4 =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c6 := by
        simpa [c6, c4] using exec_branch_lt_true (spec := MPrimGA ℓ Pt + C) c4
          (hExitP 4 (by simp [hmHdlExit])) (by rw [h4Vals.2.2.2, h4Vals.2.1]; exact hGt)
          (by dsimp [c4]; omega)
      obtain ⟨c27, ans_eff, eFb, hpc27, hSh, hPres, hOLLe, hPairE, hPtrCase, hMemOut, hq27, hTc27, ht27, hFr27⟩ :=
        hFbSpec.exec (W := MPrimGA ℓ Pt + C) (maxTime := maxTime) (L.hdlExitPC + 6) hFbP kq out_R decR hEncPair c6 rfl
          ((hFr4 _ hm_nm).trans hInv.hZ) ((hFr4 _ hm_nm).trans hInv.hO)
          ((hFr4 _ hm_nm).trans hInv.hW) ((hFr4 _ hm_nm).trans hStg)
          (by dsimp [c6]; rw [h4Vals.2.1]; exact hGt)
          (by dsimp [c6]; rw [hM4, h4Vals.2.2.1]; exact hUnpQ)
          (by dsimp [c6]; rw [hM4, h4Vals.1, h4Vals.2.1]; exact hUnpO)
          (by unfold hmDfltBase; omega) (by dsimp [c6]; omega)
      have hMem27Fit : ∀ addr < hmDfltBase w, c27.data.mem addr < 2 ^ w := fun addr ha => by
        rw [hMemOut addr (Or.inl ha), show c6.data.mem = c.data.mem from hM4]
        exact hInv.hMemFit addr ha
      refine ⟨c27, ans_eff, e4.trans eFb, by simpa using hpc27, hSh, hPres, hOLLe, hPairE, ?_,
        fun addr ha => (hMemOut addr (Or.inl ha)).trans (by rw [show c6.data.mem = c.data.mem from hM4]),
        hMem27Fit, hq27, fun a ha => ?_, by dsimp [c6] at ht27; omega, fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          exact (hFr27 rg (by simp [hrg.2.1, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2])).trans
            (hFr4 rg (by simp [hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1]))⟩
      · rcases hPtrCase with ⟨hP1, hP2⟩ | hD
        · left; rw [hP1, hP2, show c6.data.regs regOutPtr = c.data.regs regAPtr from h4Vals.1,
            show c6.data.regs regOutLen = c.data.regs regALen from h4Vals.2.1]
          exact ⟨hPtrLo, hPtrHi⟩
        · right; exact hD
      · have h1 := hTc27 ha
        simp only [c6, Finset.mem_union, Finset.mem_Ico] at h1
        rcases h1 with (hx | ⟨_, _⟩) | ⟨_, _⟩
        · exact hInv.hTouched a hx
        · unfold hmStageBase at *; omega
        · unfold hmDfltBase at *; omega
    · -- Fast path (`out_R.length ≤ 2 ^ 10`): `4` falls through to `5`, `5` jumps to `hdlExitPC + 27`
      let c5 : HMCfg r_B := ⟨L.hdlExitPC + 5, c4.data, c.time + 5, c.queries, c.touched⟩
      let c27 : HMCfg r_B := ⟨L.hdlExitPC + 27, c4.data, c.time + 6, c.queries, c.touched⟩
      have e4 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c4 =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c5 := by
        simpa [c5, c4] using exec_branch_lt_false (spec := MPrimGA ℓ Pt + C) c4
          (hExitP 4 (by simp [hmHdlExit])) (by rw [h4Vals.2.2.2, h4Vals.2.1]; omega)
          (by dsimp [c4]; omega)
      have e5 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c5 =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c27 := by
        simpa [c27, c5] using exec_jump (spec := MPrimGA ℓ Pt + C) c5
          (hExitP 5 (by simp [hmHdlExit])) (by dsimp [c5]; omega)
      have hLeAns : out_R.length ≤ hndlKeyIndAnsBudget S b 0 kq :=
        le_trans (by omega) (hFbSpec.ans_ge_min kq)
      have hSh : ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b 0) kq (decR kq out_R) := by
        unfold ShortAnsAt; rw [← hEncPair, List.length_append]; omega
      refine ⟨c27, decR kq out_R, e4.trans e5, rfl, hSh, fun _ => rfl,
        by dsimp [c27]; rw [h4Vals.2.1, hOutLenEq]; exact hLeAns,
        by dsimp [c27]; rw [hM4, h4Vals.1, h4Vals.2.1, hUnpO]; exact hEncPair,
        Or.inl ⟨by dsimp [c27]; rw [h4Vals.1]; exact hPtrLo,
          by dsimp [c27]; rw [h4Vals.1, h4Vals.2.1]; exact hPtrHi⟩,
        fun _ _ => congrFun hM4 _, hM4 ▸ hInv.hMemFit, rfl, hInv.hTouched, by dsimp [c27]; omega,
        fun rg hrg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          exact hFr4 rg (by simp [hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1])⟩
  -- `27..110`: prepend `true` to `kq`, `concatPackToACode` into `regBSaveOut`, jump to `L.advDispPC`
  obtain ⟨c27, ans_eff, eMid, hpc27, hSh, hPres, hOLLe, hPairE, hPtrCase, hMem27Eq, hMem27Fit,
    hq27, hTc27, ht27, hFr27⟩ := hMid
  have hOLLeMax : c27.data.regs regOutLen ≤ maxAns :=
    le_trans hOLLe (hFbSpec.ans_le_max kq)
  have hKWF : wordsFor w (BitCodec.encode kq).length ≤ n_ki :=
    le_trans (wordsFor_le_self w _) hkLen
  have hKDiv : (BitCodec.encode kq).length / w ≤ n_ki :=
    le_trans (Nat.div_le_self _ _) hkLen
  have hIOLt := G.hIOLt; have hnLe := G.hnLeIO; have hALe := G.hAnsLeIO
  have hPrimFit : Fits w (hmPrimBufBase w) := G.fits_of_lt8 (by unfold hmPrimBufBase; omega)
  have hStgFit : Fits w (hmStageBase w) := G.fits_of_lt8 (by unfold hmStageBase; omega)
  -- `27..32`: prepare `wordShiftLeft1Code` with `tagBit = true` (`hmStageBase w → hmPrimBufBase w`)
  let pre6 : HMProg r_B :=
    [.copy regSaveOP regOutPtr, .copy regSaveOL regOutLen, .copy regOutPtr regStage,
     .copy regOutLen regBSaveQL, .const regStage (hmPrimBufBase w), .copy regPaused regOne]
  have ePre6 := ramExec_straight (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
    (is := pre6) hPre6 hpc27 ⟨hPrimFit, trivial⟩ (by dsimp [pre6]; omega)
  let c33 : HMCfg r_B := ⟨L.hdlExitPC + 33, straightData pre6 c27.data, c27.time + 6, c27.queries, c27.touched⟩
  have hM33 : c33.data.mem = c27.data.mem := straightData_mem_of_no_store pre6 c27.data rfl
  have hFr33 : ∀ rg, rg ∉ ([regSaveOP, regSaveOL, regOutPtr, regOutLen, regStage, regPaused] : List _) →
      c33.data.regs rg = c27.data.regs rg := fun rg hrg =>
    straightData_regs_of_not_mem pre6 c27.data rg (by simp [pre6, straightWrittenRegs, hrg])
  have h33Vals : c33.data.regs regSaveOP = c27.data.regs regOutPtr ∧
      c33.data.regs regSaveOL = c27.data.regs regOutLen ∧
      c33.data.regs regOutPtr = hmStageBase w ∧
      c33.data.regs regOutLen = (BitCodec.encode kq).length ∧
      c33.data.regs regStage = hmPrimBufBase w ∧
      c33.data.regs regPaused = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · dsimp [c33, pre6, straightData, RAMData.set]
      repeat (first | rw [Function.update_self] | rw [Function.update_of_ne hm_ne])
      try first
        | rfl
        | exact (hFr27 _ hm_nm).trans hStg
        | exact (hFr27 _ hm_nm).trans hSaveQL
        | exact (hFr27 _ hm_nm).trans hInv.hO
  -- `33..58`: `wordShiftLeft1Code` (`tagBit = true`)
  have hDivWF : (BitCodec.encode kq).length / w + 1 = wordsFor w ((BitCodec.encode kq).length + 1) :=
    (wordsFor_succ hw0 _).symm
  obtain ⟨c59, eWSL, hpc59, hStg59, hSB59, hMem59, hq59, hTc59, ht59, hFr59⟩ :=
    wordShiftLeft1Code_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) hw2 hWSL true c33 rfl
      ((hFr33 _ hm_nm).trans ((hFr27 _ hm_nm).trans hInv.hZ))
      ((hFr33 _ hm_nm).trans ((hFr27 _ hm_nm).trans hInv.hO))
      ((hFr33 _ hm_nm).trans ((hFr27 _ hm_nm).trans hInv.hW))
      (by rw [h33Vals.2.2.2.2.2]; rfl)
      (G.fits_of_lt8 (by rw [h33Vals.2.2.2.1]; omega))
      (fun j hj => hM33 ▸ hMem27Fit _ (by
        rw [h33Vals.2.2.2.1] at hj; rw [h33Vals.2.2.1]; unfold hmStageBase hmDfltBase; omega))
      (Or.inl (by rw [h33Vals.2.2.1, h33Vals.2.2.2.1, h33Vals.2.2.2.2.1]; unfold hmStageBase hmPrimBufBase; omega))
      (G.fits_of_lt8 (by rw [h33Vals.2.2.1, h33Vals.2.2.2.1]; unfold hmStageBase; omega))
      (G.fits_of_lt8 (by rw [h33Vals.2.2.2.1, h33Vals.2.2.2.2.1]; unfold hmPrimBufBase; omega))
      (by rw [h33Vals.2.2.2.1]; dsimp [c33]; omega)
  simp only [h33Vals.2.2.1, h33Vals.2.2.2.1, h33Vals.2.2.2.2.1, hM33] at hStg59 hSB59 hMem59 hTc59 ht59
  have hUnpStg27 : unpackWords w c27.data.mem (hmStageBase w) (BitCodec.encode kq).length =
      BitCodec.encode kq :=
    (unpackWords_congr w (hmStageBase w) (BitCodec.encode kq).length fun a ha =>
      hMem27Eq _ (by unfold hmStageBase hmDfltBase at *; omega)).trans hUnpQ
  rw [hUnpStg27] at hMem59
  -- `59..62`: restore `regOutPtr`, `regOutLen`, set `regALen := regSrcB`, `regAOut := regBSaveOut`
  let mid4 : HMProg r_B :=
    [.copy regOutPtr regSaveOP, .copy regOutLen regSaveOL,
     .copy regALen regSrcB, .copy regAOut regBSaveOut]
  have eMid4 := ramExec_straight (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
    (is := mid4) hMid4 (by simpa [Nat.add_assoc] using hpc59) trivial
    (by dsimp [mid4, c33] at ht59 ⊢; omega)
  let c63 : HMCfg r_B := ⟨L.hdlExitPC + 63, straightData mid4 c59.data, c59.time + 4, c59.queries, c59.touched⟩
  have hM63 : c63.data.mem = c59.data.mem := straightData_mem_of_no_store mid4 c59.data rfl
  have hFr63 : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regALen, regAOut] : List _) →
      c63.data.regs rg = c59.data.regs rg := fun rg hrg =>
    straightData_regs_of_not_mem mid4 c59.data rg (by simp [mid4, straightWrittenRegs, hrg])
  have h63Vals : c63.data.regs regOutPtr = c27.data.regs regOutPtr ∧
      c63.data.regs regOutLen = c27.data.regs regOutLen ∧
      c63.data.regs regALen = (BitCodec.encode kq).length + 1 ∧
      c63.data.regs regAOut = c.data.regs regBSaveOut ∧
      c63.data.regs regStage = hmPrimBufBase w := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · dsimp [c63, mid4, straightData, RAMData.set]
      repeat (first | rw [Function.update_self] | rw [Function.update_of_ne hm_ne])
      first
      | exact (hFr59 _ hm_nm).trans h33Vals.1
      | exact (hFr59 _ hm_nm).trans h33Vals.2.1
      | exact hSB59
      | exact (hFr59 _ hm_nm).trans ((hFr33 _ hm_nm).trans (hFr27 _ hm_nm))
      | exact hStg59
  -- `63..107`: `concatPackToACode` packs `(true :: enc kq) ++ out27 = pairBits` into `regBSaveOut`
  set pairBits := BitCodec.encode (⟨.inr kq, ans_eff⟩ :
    Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
  have hPairDef : pairBits = true :: BitCodec.encode (⟨kq, ans_eff⟩ :
      Σ q', (keyIndSpec S).Range q') := rfl
  have hPairLen : pairBits.length = (BitCodec.encode kq).length + 1 + c27.data.regs regOutLen := by
    rw [hPairDef, List.length_cons, ← hPairE, List.length_append, unpackWords_length hw0]; omega
  have hOutB4' : c.data.regs regBSaveOut + wordsFor w pairBits.length ≤ 4 * bankSz w :=
    hOutB4 ans_eff hSh
  have hWFPair : wordsFor w ((BitCodec.encode kq).length + 1 + c27.data.regs regOutLen) =
      wordsFor w pairBits.length := by rw [hPairLen]
  have hWFK1 : wordsFor w ((BitCodec.encode kq).length + 1) ≤ n_ki + 1 :=
    le_trans (wordsFor_le_self w _) (by omega)
  have hDisjO : c63.data.regs regOutPtr + wordsFor w (c63.data.regs regOutLen) ≤ c63.data.regs regAOut ∨
      c63.data.regs regAOut + wordsFor w (c63.data.regs regALen + c63.data.regs regOutLen) ≤
        c63.data.regs regOutPtr := by
    right; rw [h63Vals.1, h63Vals.2.1, h63Vals.2.2.1, h63Vals.2.2.2.1, hWFPair]
    rcases hPtrCase with ⟨hLo, _⟩ | ⟨hLo, _⟩
    · unfold hmBankBase at hLo; omega
    · unfold hmDfltBase at hLo; omega
  have hFitOAddr : Fits w (c63.data.regs regOutPtr + wordsFor w (c63.data.regs regOutLen)) :=
    G.fits_of_lt8 (by
      rw [h63Vals.1, h63Vals.2.1]
      rcases hPtrCase with ⟨_, hHi⟩ | ⟨_, hHi⟩
      · have := G.hBankLt; unfold hmBankBase at hHi; omega
      · unfold hmDfltBase at hHi; omega)
  obtain ⟨c108, eCat, hpc108, hSB108, hMem108, hq108, hTc108, ht108, hFr108⟩ :=
    concatPackToACode_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) hw0 hCat c63 rfl
      ((hFr63 _ hm_nm).trans ((hFr59 _ hm_nm).trans ((hFr33 _ hm_nm).trans ((hFr27 _ hm_nm).trans hInv.hZ))))
      ((hFr63 _ hm_nm).trans ((hFr59 _ hm_nm).trans ((hFr33 _ hm_nm).trans ((hFr27 _ hm_nm).trans hInv.hO))))
      ((hFr63 _ hm_nm).trans ((hFr59 _ hm_nm).trans ((hFr33 _ hm_nm).trans ((hFr27 _ hm_nm).trans hInv.hW))))
      (Or.inr (by
        rw [h63Vals.2.2.1, h63Vals.2.2.2.1, h63Vals.2.2.2.2]
        have hLe := wordsFor_mono w (show (BitCodec.encode kq).length + 1 ≤ pairBits.length by omega)
        unfold hmPrimBufBase; omega))
      hDisjO
      (G.fits_of_lt8 (by rw [h63Vals.2.2.1]; omega))
      (G.fits_of_lt8 (by rw [h63Vals.2.2.1, h63Vals.2.2.2.2]; unfold hmPrimBufBase; omega))
      (G.fits_of_lt8 (by rw [h63Vals.2.1]; omega))
      hFitOAddr
      (G.fits_of_lt8 (by rw [h63Vals.2.2.1, h63Vals.2.1]; omega))
      (G.fits_of_lt8 (by rw [h63Vals.2.2.1, h63Vals.2.1, h63Vals.2.2.2.1, hWFPair]; omega))
      (by rw [h63Vals.2.2.1, h63Vals.2.1]; dsimp [c63, c33] at ht59 ⊢; omega)
  simp only [h63Vals.1, h63Vals.2.1, h63Vals.2.2.1, h63Vals.2.2.2.1, h63Vals.2.2.2.2] at hSB108 hMem108 hTc108 ht108
  have hQBits63 : unpackWords w c63.data.mem (hmPrimBufBase w) ((BitCodec.encode kq).length + 1) =
      true :: BitCodec.encode kq := by
    rw [hM63, hMem59]
    simpa [List.length_cons] using
      unpackWords_writeWords_packBits hw0 c27.data.mem (hmPrimBufBase w) (true :: BitCodec.encode kq)
  have hOBits63 : unpackWords w c63.data.mem (c27.data.regs regOutPtr) (c27.data.regs regOutLen) =
      unpackWords w c27.data.mem (c27.data.regs regOutPtr) (c27.data.regs regOutLen) := by
    refine unpackWords_congr w _ _ fun a ha => ?_
    rw [hM63, hMem59, writeWords_out]
    rw [packBits_length hw0, List.length_cons]
    rcases hPtrCase with ⟨hLo, hHi⟩ | ⟨hLo, hHi⟩
    · left; have := G.hBankLt; unfold hmBankBase hmPrimBufBase at *; omega
    · right; unfold hmDfltBase hmPrimBufBase at *; omega
  have hConcatEq : unpackWords w c63.data.mem (hmPrimBufBase w) ((BitCodec.encode kq).length + 1) ++
      unpackWords w c63.data.mem (c27.data.regs regOutPtr) (c27.data.regs regOutLen) = pairBits := by
    rw [hQBits63, hOBits63, List.cons_append, hPairE]; rfl
  rw [hConcatEq] at hSB108 hMem108
  -- `108..110`: `[.const regStage (hmStageBase w), .copy regRetIdx regBSaveRet, .jump L.advDispPC]`
  let tail2 : HMProg r_B := [.const regStage (hmStageBase w), .copy regRetIdx regBSaveRet]
  have eTail := ramExec_straight_jump (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
    (is := tail2) hTail2 (by simpa [Nat.add_assoc] using hpc108) ⟨hStgFit, trivial⟩
    (by dsimp [tail2, c63, c33] at ht59 ht108 ⊢; omega)
  let c' : HMCfg r_B := ⟨L.advDispPC, straightData tail2 c108.data, c108.time + 3, c108.queries, c108.touched⟩
  have hMC' : c'.data.mem = writeWords c63.data.mem (c.data.regs regBSaveOut) (packBits w pairBits) :=
    (straightData_mem_of_no_store tail2 c108.data rfl).trans hMem108
  have hFrC' : ∀ rg : HMReg r_B,
      rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2,
        regTmp3, regCur, regSrcB, regPaused, regSaveOP, regSaveOL] : List _) →
      c'.data.regs rg = c.data.regs rg := fun rg hrg => by
    by_cases hSt : rg = regStage
    · subst hSt; dsimp [c', tail2, straightData, RAMData.set]
      rw [Function.update_of_ne hm_ne, Function.update_self, hStg]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      have h1 := straightData_regs_of_not_mem tail2 c108.data rg
        (by simp [tail2, straightWrittenRegs, hSt, hrg.2.2.2.1])
      have h2 := hFr108 rg (by simp [hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.1,
        hrg.2.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.1])
      have h3 := hFr63 rg (by simp [hrg.2.1, hrg.2.2.1, hrg.2.2.2.2.1, hrg.2.2.2.2.2.1])
      have h4 := hFr59 rg (by simp [hrg.2.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.1,
        hrg.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.2.1])
      have h5 := hFr33 rg (by simp [hSt, hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.2.1,
        hrg.2.2.2.2.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.2.2.2])
      exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (hFr27 rg (by simp [hrg.2.1, hrg.2.2.2.2.1,
        hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.1,
        hrg.2.2.2.2.2.2.2.2.2.1]))))))
  have hQEq : c'.queries = c.queries := by
    change c108.queries = c.queries; rw [hq108, show c63.queries = c59.queries from rfl, hq59]; exact hq27
  have hMem63Fit : ∀ a < hmDfltBase w, c63.data.mem a < 2 ^ w := by
    rw [hM63, hMem59]; exact memFitBelow_writeWords_packBits hMem27Fit _ _
  have hTcC' : ∀ a ∈ c'.touched, a < 8 * bankSz w := fun a ha => by
    have h1 := hTc108 ha
    simp only [c63, Finset.mem_union, Finset.mem_Ico] at h1
    rcases h1 with ((h1 | ⟨_, _⟩) | ⟨_, _⟩) | ⟨_, _⟩
    · have h2 := hTc59 h1
      simp only [c33, Finset.mem_union, Finset.mem_Ico] at h2
      rcases h2 with (h2 | ⟨_, _⟩) | ⟨_, _⟩
      · exact hTc27 a h2
      · unfold hmStageBase at *; omega
      · unfold hmPrimBufBase at *; omega
    · unfold hmPrimBufBase at *; omega
    · rcases hPtrCase with ⟨_, hHi⟩ | ⟨_, hHi⟩
      · have := G.hBankLt; unfold hmBankBase at hHi; omega
      · unfold hmDfltBase at hHi; omega
    · rw [hWFPair] at *; omega
  have hInvC' : HMGlobalInv w bankSize Q_L c' :=
    { hZ := (hFrC' _ hm_nm).trans hInv.hZ
      hO := (hFrC' _ hm_nm).trans hInv.hO
      hW := (hFrC' _ hm_nm).trans hInv.hW
      hBank := (hFrC' _ hm_nm).trans hInv.hBank
      hBankSz := (hFrC' _ hm_nm).trans hInv.hBankSz
      hMemFit := hMC' ▸ memFitBelow_writeWords_packBits hMem63Fit _ _
      hTouched := hTcC'
      hCap0Fit := by rw [hFrC' _ hm_nm]; exact hInv.hCap0Fit
      hCap1Fit := by rw [hFrC' _ hm_nm]; exact hInv.hCap1Fit
      hCap2Fit := by rw [hFrC' _ hm_nm]; exact hInv.hCap2Fit
      hFuelFit := by rw [hFrC' _ hm_nm]; exact hInv.hFuelFit
      hRem0Fit := by rw [hFrC' _ hm_nm]; exact hInv.hRem0Fit
      hRem1Fit := by rw [hFrC' _ hm_nm]; exact hInv.hRem1Fit
      hQSum := by rw [hQEq, hFrC' _ hm_nm, hFrC' _ hm_nm, hFrC' _ hm_nm]; exact hInv.hQSum }
  refine ⟨c', ans_eff, ePre.trans (eMid.trans (ePre6.trans (eWSL.trans (eMid4.trans (eCat.trans eTail))))),
    rfl, hInvC', ?_, ?_, ?_, hSh, hPres, ?_, ?_, hQEq,
    by dsimp [c', c63, c33] at ht59 ht108 ⊢; omega, hFrC'⟩
  · dsimp [c', tail2, straightData, RAMData.set]; rw [Function.update_of_ne hm_ne, Function.update_self]
  · dsimp [c', tail2, straightData, RAMData.set]; rw [Function.update_self]
    exact (hFr108 regBSaveRet hm_nm).trans ((hFr63 regBSaveRet hm_nm).trans
      ((hFr59 regBSaveRet hm_nm).trans ((hFr33 regBSaveRet hm_nm).trans (hFr27 regBSaveRet hm_nm))))
  · exact (straightData_regs_of_not_mem tail2 c108.data regSrcB
      (by dsimp [tail2, straightWrittenRegs]; exact hm_nm)).trans hSB108
  · intro a ha4
    rw [hMC']
    by_cases hIn : c.data.regs regBSaveOut ≤ a ∧ a < c.data.regs regBSaveOut + (packBits w pairBits).length
    · rw [writeWords_at_in _ _ _ _ hIn.1 hIn.2, writeWords_at_in _ _ _ _ hIn.1 hIn.2]
    · rw [writeWords_out c63.data.mem (c.data.regs regBSaveOut) (packBits w pairBits) a (by omega),
        writeWords_out c.data.mem (c.data.regs regBSaveOut) (packBits w pairBits) a (by omega),
        hM63, hMem59,
        writeWords_out c27.data.mem (hmPrimBufBase w) (packBits w (true :: BitCodec.encode kq)) a
          (Or.inl (by unfold hmPrimBufBase; omega))]
      exact hMem27Eq a (by unfold hmDfltBase; omega)
  · intro a haLo haHi
    rw [hMC',
      writeWords_out c63.data.mem (c.data.regs regBSaveOut) (packBits w pairBits) a
        (Or.inr (by rw [packBits_length hw0]; unfold hmBankBase at haLo; omega)),
      hM63, hMem59,
      writeWords_out c27.data.mem (hmPrimBufBase w) (packBits w (true :: BitCodec.encode kq)) a
        (Or.inl (by have := G.hBankLt; unfold hmBankBase hmPrimBufBase at *; omega))]
    exact hMem27Eq a (by have := G.hBankLt; unfold hmBankBase hmDfltBase at *; omega)

/-- Transfer `BitCodec.decode` on a `Sum` when the decoded tag is `.inl`. -/
theorem decode_sum_inl_transfer {A B₁ B₂ : Type} [BitCodec A] [BitCodec B₁] [BitCodec B₂]
    {bs : List Bool} {a : A} {rem : List Bool}
    (h : BitCodec.decode (α := A ⊕ B₁) bs = some (.inl a, rem)) :
    BitCodec.decode (α := A ⊕ B₂) bs = some (.inl a, rem) := by
  cases bs with
  | nil => simp [BitCodec.decode] at h
  | cons b tl =>
    cases b <;> simp [BitCodec.decode] at h ⊢
    exact h

/-- Helper: bit 0 of the first word equals `b` when `unpackWords` starts with `b :: tl`. -/
private theorem and_one_of_unpackWords_cons {w ptr len : ℕ} (hw : 0 < w) {m : ℕ → ℕ}
    {b : Bool} {tl : List Bool} (hUnp : unpackWords w m ptr len = b :: tl) :
    m ptr &&& 1 = if b then 1 else 0 := by
  have hLen : 0 < len := by
    have hL := unpackWords_length hw m ptr len; rw [hUnp] at hL; simp at hL; omega
  have hG := unpackWords_getElem hw m ptr len 0 hLen
  have h0 : (unpackWords w m ptr len)[0]'(by rw [unpackWords_length hw]; exact hLen) = b := by
    simp [hUnp]
  have hBit : (m ptr).testBit 0 = b := by
    simpa [Nat.zero_div, Nat.add_zero, Nat.zero_mod, h0] using hG.symm
  rw [Nat.and_one_is_mod, Nat.testBit_zero] at *
  cases b <;> simp_all

/-- Execute `hmAdvQHandler` on an `MPrimGA ℓ Pt` query (`L.advQHandlerPC → 14` in `8` steps). -/
theorem hmAdvQHandler_mprim_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {r_B w bankSize inWords n_ki maxAns nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (c : HMCfg r_B) (mpq : (MPrimGA ℓ Pt).Domain) (rem : List Bool) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    c.pc = L.advQHandlerPC →
    HMGlobalInv w bankSize Q_L c →
    c.data.regs regAPtr < 4 * bankSz w →
    BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
      (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) =
      some (.inl mpq, rem) →
    c.time + 8 ≤ maxTime →
    ∃ c' : HMCfg r_B,
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c' ∧
      c'.pc = 14 ∧
      HMGlobalInv w bankSize Q_L c' ∧
      c'.data.regs regTmp1 = c.data.regs regAPtr ∧
      c'.data.regs regTmp2 = c.data.regs regAOut ∧
      c'.data.regs regSrcB = c.data.regs regALen ∧
      c'.data.regs regRCaller = 0 ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + 8 ∧
      ∀ rg : HMReg r_B,
        rg ∉ ([regTmp1, regTmp2, regTmp3, regSrcB, regRCaller] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  intro L p hpc hInv hPtrLt hDec hTime
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  have hAQP : ProgAt p L.advQHandlerPC (hmAdvQHandler w L.dPC L.abortPC L.advQHandlerPC L.hdlUnitPC) :=
    hParts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw0 := G.hw0; have hBP := G.bankPos
  have hHeadFalse : ∃ tl, unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) =
      false :: tl := by
    cases hU : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) with
    | nil => rw [hU] at hDec; simp [BitCodec.decode] at hDec
    | cons b tl =>
      cases b
      · exact ⟨tl, rfl⟩
      · rw [hU] at hDec; simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec
        obtain ⟨_, _, hEq⟩ := hDec; cases hEq
  obtain ⟨tl, hUnp⟩ := hHeadFalse
  have hAnd0 : c.data.mem (c.data.regs regAPtr) &&& 1 = 0 :=
    and_one_of_unpackWords_cons hw0 hUnp
  let c1 : HMCfg r_B := ⟨L.advQHandlerPC + 1, c.data.set regTmp3 (c.data.mem (c.data.regs regAPtr)),
    c.time + 1, c.queries, insert (c.data.regs regAPtr) c.touched⟩
  have hPtrFit : Fits w (c.data.regs regAPtr) := G.fits_of_lt8 (by omega)
  have hMemFitP : Fits w (c.data.mem (c.data.regs regAPtr)) :=
    hInv.hMemFit _ (by unfold hmDfltBase; omega)
  have e0 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c1 := by
    simpa [c1, hpc] using exec_load (spec := MPrimGA ℓ Pt + C) c
      (hpc ▸ hAQP 0 (by simp [hmAdvQHandler])) rfl rfl (by omega)
  let c2 : HMCfg r_B := ⟨L.advQHandlerPC + 2, c1.data.set regTmp3 0, c.time + 2, c.queries, c1.touched⟩
  have e1 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c1 =
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c2 := by
    have hO1 : c1.data.regs regOne = 1 := by
      dsimp only [c1, RAMData.set]; rw [Function.update_of_ne hm_ne, hInv.hO]
    simpa [c2, c1] using exec_bin (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) (v := 0) c1
      (hAQP 1 (by simp [hmAdvQHandler]))
      (by dsimp only [RAMBinOp.eval]; rw [hO1]; dsimp only [c1, RAMData.set]; rw [Function.update_self]; exact hAnd0)
      (Nat.two_pow_pos w) (by dsimp [c1]; omega)
  let c3 : HMCfg r_B := ⟨L.advQHandlerPC + 3, c2.data, c.time + 3, c.queries, c1.touched⟩
  have e2 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c2 =
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c3 := by
    have hO2 : c2.data.regs regOne = 1 := by
      dsimp only [c2, c1, RAMData.set]; rw [Function.update_of_ne hm_ne, Function.update_of_ne hm_ne, hInv.hO]
    simpa [c3, c2] using exec_branch_eq_false (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) c2
      (hAQP 2 (by simp [hmAdvQHandler]))
      (by rw [hO2]; dsimp only [c2, RAMData.set]; rw [Function.update_self]; decide) (by dsimp [c2]; omega)
  let cp4 : HMProg r_B :=
    [.copy regTmp1 regAPtr, .copy regTmp2 regAOut, .copy regSrcB regALen, .copy regRCaller regZero]
  have hCp4 : ProgAt p (L.advQHandlerPC + 3) (cp4 ++ [.jump 14]) := fun j hj => by
    have h := hAQP (3 + j) (by simp [hmAdvQHandler, cp4] at hj ⊢; omega)
    have hj5 : j < 5 := by simpa [cp4] using hj
    interval_cases j <;> simpa [cp4, hmAdvQHandler, Nat.add_assoc] using h
  have eTail := ramExec_straight_jump (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
    (is := cp4) (c := c3) hCp4 rfl trivial (by dsimp [cp4, c3]; omega)
  let c' : HMCfg r_B := ⟨14, straightData cp4 c3.data, c3.time + 5, c.queries, c1.touched⟩
  have hMC' : c'.data.mem = c.data.mem := straightData_mem_of_no_store cp4 c3.data rfl
  have hFrC' : ∀ rg : HMReg r_B, rg ∉ ([regTmp1, regTmp2, regTmp3, regSrcB, regRCaller] : List _) →
      c'.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    have h1 := straightData_regs_of_not_mem cp4 c3.data rg
      (by simp [cp4, straightWrittenRegs, hrg.1, hrg.2.1, hrg.2.2.2.1, hrg.2.2.2.2])
    simpa [c', c3, c2, c1, RAMData.set, Function.update_of_ne hrg.2.2.1] using h1
  have hVals : c'.data.regs regTmp1 = c.data.regs regAPtr ∧
      c'.data.regs regTmp2 = c.data.regs regAOut ∧
      c'.data.regs regSrcB = c.data.regs regALen ∧
      c'.data.regs regRCaller = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · dsimp [c', c3, c2, c1, cp4, straightData, RAMData.set]
      repeat (first | rw [Function.update_self] | rw [Function.update_of_ne hm_ne])
      try exact hInv.hZ
  refine ⟨c', e0.trans (e1.trans (e2.trans eTail)), rfl,
    { hZ := (hFrC' _ hm_nm).trans hInv.hZ
      hO := (hFrC' _ hm_nm).trans hInv.hO
      hW := (hFrC' _ hm_nm).trans hInv.hW
      hBank := (hFrC' _ hm_nm).trans hInv.hBank
      hBankSz := (hFrC' _ hm_nm).trans hInv.hBankSz
      hMemFit := hMC' ▸ hInv.hMemFit
      hTouched := fun a ha => by
        rcases Finset.mem_insert.1 ha with rfl | ha0
        · omega
        · exact hInv.hTouched a ha0
      hCap0Fit := by rw [hFrC' _ hm_nm]; exact hInv.hCap0Fit
      hCap1Fit := by rw [hFrC' _ hm_nm]; exact hInv.hCap1Fit
      hCap2Fit := by rw [hFrC' _ hm_nm]; exact hInv.hCap2Fit
      hFuelFit := by rw [hFrC' _ hm_nm]; exact hInv.hFuelFit
      hRem0Fit := by rw [hFrC' _ hm_nm]; exact hInv.hRem0Fit
      hRem1Fit := by rw [hFrC' _ hm_nm]; exact hInv.hRem1Fit
      hQSum := by rw [show c'.queries = c.queries from rfl, hFrC' _ hm_nm, hFrC' _ hm_nm, hFrC' _ hm_nm]; exact hInv.hQSum },
    hVals.1, hVals.2.1, hVals.2.2.1, hVals.2.2.2, hMC', rfl, by dsimp [c', c3]; omega, hFrC'⟩

/-- Execute `hmAdvQHandler` on a canonical `keyIndSpec S` query (`true :: BitCodec.encode kq`):
aborts cleanly to `L.abortPC` if `regKiFuel = 0` or the per-kind counter is `0`; otherwise
decrements both, stages `BitCodec.encode kq` at `hmStageBase w`, loads it into `hmBankBase w`,
and jumps to `L.hdlUnitPC` in `≤ 32 * n_ki + 64` steps while preserving Banks `0..3`. -/
theorem hmAdvQHandler_ki_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {S : Setup} {r_B w bankSize inWords n_ki maxAns nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (c : HMCfg r_B) (kq : KeyIndQuery S) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    c.pc = L.advQHandlerPC →
    HMGlobalInv w bankSize Q_L c →
    c.data.regs regStage = hmStageBase w →
    c.data.regs regAPtr + wordsFor w (c.data.regs regALen) ≤ 4 * bankSz w →
    c.data.regs regALen = (BitCodec.encode kq).length + 1 →
    (BitCodec.encode kq).length ≤ n_ki →
    wordsFor w (BitCodec.encode kq).length + 1 ≤ bankSize →
    unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) =
      true :: BitCodec.encode kq →
    c.time + (32 * n_ki + 64) ≤ maxTime →
    let k : Fin 2 := keyIndQueryKind kq
    let rCur := if k = 0 then c.data.regs regKiRem0 else c.data.regs regKiRem1
    if c.data.regs regKiFuel = 0 ∨ rCur = 0 then
      ∃ c_ab : HMCfg r_B,
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_ab ∧
        c_ab.pc = L.abortPC ∧
        HMGlobalInv w bankSize Q_L c_ab ∧
        c_ab.time ≤ c.time + (32 * n_ki + 50)
    else
      ∃ c' : HMCfg r_B,
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c' ∧
        c'.pc = L.hdlUnitPC ∧
        HMGlobalInv w bankSize Q_L c' ∧
        c'.data.regs regStage = hmStageBase w ∧
        c'.data.regs regBSaveOut = c.data.regs regAOut ∧
        c'.data.regs regBSaveRet = c.data.regs regRetIdx ∧
        c'.data.regs regBSaveQL = (BitCodec.encode kq).length ∧
        c'.data.regs regKiFuel = c.data.regs regKiFuel - 1 ∧
        c'.data.regs regKiRem0 =
          (if k = 0 then c.data.regs regKiRem0 - 1 else c.data.regs regKiRem0) ∧
        c'.data.regs regKiRem1 =
          (if k = 1 then c.data.regs regKiRem1 - 1 else c.data.regs regKiRem1) ∧
        unpackWords w c'.data.mem (hmStageBase w) (BitCodec.encode kq).length =
          BitCodec.encode kq ∧
        (∀ a < 4 * bankSz w, c'.data.mem a = c.data.mem a) ∧
        (∀ a < bankSize,
          c'.data.mem (hmBankBase w + a) =
            writeWords (fun i => c.data.mem (hmBankBase w + i)) 0
              ((BitCodec.encode kq).length :: packBits w (BitCodec.encode kq)) a) ∧
        c'.queries = c.queries ∧
        c'.time ≤ c.time + (32 * n_ki + 64) ∧
        ∀ rg : HMReg r_B,
          rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
            regBSaveOut, regBSaveRet, regBSaveQL, regKiFuel, regKiRem0, regKiRem1] : List _) →
          c'.data.regs rg = c.data.regs rg := by
  intro L p hpc hInv hStg hPtrHi hALen hkLen hInBank hUnp hTime
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  have hAQP : ProgAt p L.advQHandlerPC (hmAdvQHandler w L.dPC L.abortPC L.advQHandlerPC L.hdlUnitPC) :=
    hParts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw0 := G.hw0; have hw2 := G.hw2; have hBP := G.bankPos; have hIOLt := G.hIOLt
  have hnLe := G.hnLeIO; have hBkLt := G.hBankLt
  have hAnd1 : c.data.mem (c.data.regs regAPtr) &&& 1 = 1 :=
    and_one_of_unpackWords_cons hw0 hUnp
  have hWFP : 1 ≤ wordsFor w (c.data.regs regALen) := by
    rw [hALen, wordsFor_succ hw0]; exact Nat.succ_pos _
  have hPtrLt4 : c.data.regs regAPtr < 4 * bankSz w := by omega
  let c1 : HMCfg r_B := ⟨L.advQHandlerPC + 1, c.data.set regTmp3 (c.data.mem (c.data.regs regAPtr)),
    c.time + 1, c.queries, insert (c.data.regs regAPtr) c.touched⟩
  have e0 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c1 := by
    simpa [c1, hpc] using exec_load (spec := MPrimGA ℓ Pt + C) c
      (hpc ▸ hAQP 0 (by simp [hmAdvQHandler])) rfl rfl (by omega)
  let c2 : HMCfg r_B := ⟨L.advQHandlerPC + 2, c1.data.set regTmp3 1, c.time + 2, c.queries, c1.touched⟩
  have e1 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c1 =
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c2 := by
    have hO1 : c1.data.regs regOne = 1 := by
      dsimp only [c1, RAMData.set]; rw [Function.update_of_ne hm_ne, hInv.hO]
    simpa [c2, c1] using exec_bin (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) (v := 1) c1
      (hAQP 1 (by simp [hmAdvQHandler]))
      (by dsimp only [RAMBinOp.eval]; rw [hO1]; dsimp only [c1, RAMData.set]; rw [Function.update_self]; exact hAnd1)
      (by have := G.pow16; unfold Fits; omega)
      (by dsimp [c1]; omega)
  let c8 : HMCfg r_B := ⟨L.advQHandlerPC + 8, c2.data, c.time + 3, c.queries, c1.touched⟩
  have e2 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c2 =
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c8 := by
    have hO2 : c2.data.regs regOne = 1 := by
      dsimp only [c2, c1, RAMData.set]; rw [Function.update_of_ne hm_ne, Function.update_of_ne hm_ne, hInv.hO]
    simpa [c8, c2] using exec_branch_eq_true (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) c2
      (hAQP 2 (by simp [hmAdvQHandler]))
      (by rw [hO2]; dsimp only [c2, RAMData.set]; rw [Function.update_self]) (by dsimp [c2]; omega)
  let sv2 : HMProg r_B := [.copy regBSaveOut regAOut, .copy regBSaveRet regRetIdx]
  have hSv2 : ProgAt p (L.advQHandlerPC + 8) sv2 := fun j hj => by
    have h := hAQP (8 + j) (by simp [hmAdvQHandler, sv2] at hj ⊢; omega)
    have hj2 : j < 2 := by simpa [sv2] using hj
    interval_cases j <;> simpa [sv2, hmAdvQHandler, Nat.add_assoc] using h
  have eSv := ramExec_straight (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
    (is := sv2) (c := c8) hSv2 rfl trivial (by dsimp [sv2, c8]; omega)
  let c10 : HMCfg r_B := ⟨L.advQHandlerPC + 10, straightData sv2 c8.data, c.time + 5, c.queries, c1.touched⟩
  have hM10 : c10.data.mem = c.data.mem := straightData_mem_of_no_store sv2 c8.data rfl
  have hFr10 : ∀ rg, rg ∉ ([regTmp3, regBSaveOut, regBSaveRet] : List _) →
      c10.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    have h1 := straightData_regs_of_not_mem sv2 c8.data rg
      (by simp [sv2, straightWrittenRegs, hrg.2.1, hrg.2.2])
    simpa [c10, c8, c2, c1, RAMData.set, Function.update_of_ne hrg.1] using h1
  have hSvVals : c10.data.regs regBSaveOut = c.data.regs regAOut ∧
      c10.data.regs regBSaveRet = c.data.regs regRetIdx := by
    refine ⟨?_, ?_⟩ <;>
    · dsimp [c10, c8, c2, c1, sv2, straightData, RAMData.set]
      repeat (first | rw [Function.update_self] | rw [Function.update_of_ne hm_ne])
  have hTc10 : ∀ a ∈ c10.touched, a < 8 * bankSz w := fun a ha => by
    rcases Finset.mem_insert.1 ha with rfl | ha0
    · omega
    · exact hInv.hTouched a ha0
  dsimp only
  by_cases hFuel0 : c.data.regs regKiFuel = 0
  · simp only [hFuel0, true_or, ↓reduceIte]
    let cAb : HMCfg r_B := ⟨L.abortPC, c10.data, c.time + 6, c.queries, c10.touched⟩
    have eAb : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c10 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime cAb := by
      simpa [cAb, c10] using exec_branch_eq_true (spec := MPrimGA ℓ Pt + C) c10
        (hAQP 10 (by simp [hmAdvQHandler]))
        (by rw [hFr10 _ hm_nm, hFr10 _ hm_nm, hFuel0, hInv.hZ]) (by dsimp [c10]; omega)
    exact ⟨cAb, e0.trans (e1.trans (e2.trans (eSv.trans eAb))), rfl,
      { hZ := (hFr10 _ hm_nm).trans hInv.hZ
        hO := (hFr10 _ hm_nm).trans hInv.hO
        hW := (hFr10 _ hm_nm).trans hInv.hW
        hBank := (hFr10 _ hm_nm).trans hInv.hBank
        hBankSz := (hFr10 _ hm_nm).trans hInv.hBankSz
        hMemFit := hM10 ▸ hInv.hMemFit
        hTouched := hTc10
        hCap0Fit := by rw [hFr10 _ hm_nm]; exact hInv.hCap0Fit
        hCap1Fit := by rw [hFr10 _ hm_nm]; exact hInv.hCap1Fit
        hCap2Fit := by rw [hFr10 _ hm_nm]; exact hInv.hCap2Fit
        hFuelFit := by rw [hFr10 _ hm_nm]; exact hInv.hFuelFit
        hRem0Fit := by rw [hFr10 _ hm_nm]; exact hInv.hRem0Fit
        hRem1Fit := by rw [hFr10 _ hm_nm]; exact hInv.hRem1Fit
        hQSum := by rw [show cAb.queries = c.queries from rfl, hFr10 _ hm_nm, hFr10 _ hm_nm, hFr10 _ hm_nm]; exact hInv.hQSum },
      by dsimp [cAb]; omega⟩
  · let c11 : HMCfg r_B := ⟨L.advQHandlerPC + 11, c10.data, c.time + 6, c.queries, c10.touched⟩
    have e10 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c10 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c11 := by
      simpa [c11, c10] using exec_branch_eq_false (spec := MPrimGA ℓ Pt + C) c10
        (hAQP 10 (by simp [hmAdvQHandler]))
        (by rw [hFr10 _ hm_nm, hFr10 _ hm_nm, hInv.hZ]; exact hFuel0) (by dsimp [c10]; omega)
    let c12 : HMCfg r_B := ⟨L.advQHandlerPC + 12,
      c11.data.set regKiFuel (c.data.regs regKiFuel - 1), c.time + 7, c.queries, c10.touched⟩
    have hFuelFit' : Fits w (c.data.regs regKiFuel - 1) := by
      have := hInv.hFuelFit; unfold Fits at *; omega
    have e11 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c11 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c12 := by
      simpa [c12, c11] using exec_bin (spec := MPrimGA ℓ Pt + C) (v := c.data.regs regKiFuel - 1) c11
        (hAQP 11 (by simp [hmAdvQHandler]))
        (by dsimp [c11, RAMBinOp.eval]; rw [hFr10 _ hm_nm, hFr10 _ hm_nm, hInv.hO]) hFuelFit' (by dsimp [c11]; omega)
    let cp2 : HMProg r_B := [.copy regOutPtr regAPtr, .copy regOutLen regALen]
    have hCp2 : ProgAt p (L.advQHandlerPC + 12) cp2 := fun j hj => by
      have h := hAQP (12 + j) (by simp [hmAdvQHandler, cp2] at hj ⊢; omega)
      have hj2 : j < 2 := by simpa [cp2] using hj
      interval_cases j <;> simpa [cp2, hmAdvQHandler, Nat.add_assoc] using h
    have e12 := ramExec_straight (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
      (is := cp2) (c := c12) hCp2 rfl trivial (by dsimp [cp2, c12]; omega)
    let c14 : HMCfg r_B := ⟨L.advQHandlerPC + 14, straightData cp2 c12.data, c.time + 9, c.queries, c10.touched⟩
    have hM14 : c14.data.mem = c.data.mem := (straightData_mem_of_no_store cp2 c12.data rfl).trans hM10
    have hFr14 : ∀ rg, rg ∉ ([regTmp3, regBSaveOut, regBSaveRet, regKiFuel, regOutPtr, regOutLen] : List _) →
        c14.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      have h1 := straightData_regs_of_not_mem cp2 c12.data rg
        (by simp [cp2, straightWrittenRegs, hrg.2.2.2.2.1, hrg.2.2.2.2.2])
      have h2 : c12.data.regs rg = c10.data.regs rg := by
        simp [c12, c11, RAMData.set, Function.update_of_ne hrg.2.2.2.1]
      exact h1.trans (h2.trans (hFr10 rg (by simp [hrg.1, hrg.2.1, hrg.2.2.1])))
    have h14Vals : c14.data.regs regOutPtr = c.data.regs regAPtr ∧
        c14.data.regs regOutLen = (BitCodec.encode kq).length + 1 ∧
        c14.data.regs regKiFuel = c.data.regs regKiFuel - 1 ∧
        c14.data.regs regBSaveOut = c.data.regs regAOut ∧
        c14.data.regs regBSaveRet = c.data.regs regRetIdx := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · dsimp [c14, c12, c11, cp2, straightData, RAMData.set]
        repeat (first | rw [Function.update_self] | rw [Function.update_of_ne hm_ne])
        try first
          | exact (hFr10 _ hm_nm)
          | exact ((hFr10 _ hm_nm).trans hALen)
          | rfl
          | exact hSvVals.1
          | exact hSvVals.2
    have hAQP_app : ProgAt p L.advQHandlerPC
        (([.load regTmp3 regAPtr, .bin .and regTmp3 regTmp3 regOne,
           .branch (.eq regTmp3 regOne) (L.advQHandlerPC + 8),
           .copy regTmp1 regAPtr, .copy regTmp2 regAOut, .copy regSrcB regALen,
           .copy regRCaller regZero, .jump L.dPC, .copy regBSaveOut regAOut,
           .copy regBSaveRet regRetIdx, .branch (.eq regKiFuel regZero) L.abortPC,
           .bin .sub regKiFuel regKiFuel regOne, .copy regOutPtr regAPtr,
           .copy regOutLen regALen] : HMProg r_B) ++
         (wordShiftRight1PackCode (L.advQHandlerPC + 14) ++
          (([.copy regBSaveQL regSrcB] : HMProg r_B) ++
           (kiKindGuardCode (hmStageBase w) L.abortPC (L.advQHandlerPC + 39) ++
            (ramLoadAtBankCode regStage regBSaveQL (L.advQHandlerPC + 50) ++
             [.jump L.hdlUnitPC]))))) := by
      simpa only [hmAdvQHandler, List.append_assoc] using hAQP
    obtain ⟨_, hAQ1⟩ := ProgAt.split_append hAQP_app
    change ProgAt p (L.advQHandlerPC + 14) _ at hAQ1
    obtain ⟨hWSR, hAQ2⟩ := ProgAt.split_append hAQ1
    rw [wordShiftRight1PackCode_length, Nat.add_assoc] at hAQ2
    change ProgAt p (L.advQHandlerPC + 38) _ at hAQ2
    obtain ⟨hCopy38, hAQ3⟩ := ProgAt.split_append hAQ2
    rw [Nat.add_assoc] at hAQ3
    change ProgAt p (L.advQHandlerPC + 39) _ at hAQ3
    obtain ⟨hKGProg, hAQ4⟩ := ProgAt.split_append hAQ3
    rw [kiKindGuardCode_length, Nat.add_assoc] at hAQ4
    change ProgAt p (L.advQHandlerPC + 50) _ at hAQ4
    obtain ⟨hRLB, hJmp75⟩ := ProgAt.split_append hAQ4
    rw [ramLoadAtBankCode_length, Nat.add_assoc] at hJmp75
    change ProgAt p (L.advQHandlerPC + 75) _ at hJmp75
    have hP38 : p[L.advQHandlerPC + 38]? = some (.copy regBSaveQL regSrcB) := by
      simpa using hCopy38 0 (by simp)
    have hP75 : p[L.advQHandlerPC + 75]? = some (.jump L.hdlUnitPC) := by
      simpa using hJmp75 0 (by simp)
    have hKWF : wordsFor w (BitCodec.encode kq).length ≤ n_ki :=
      le_trans (wordsFor_le_self w _) hkLen
    have hKDiv : (BitCodec.encode kq).length / w ≤ n_ki :=
      le_trans (Nat.div_le_self _ _) hkLen
    have hPtrHiK : c.data.regs regAPtr + wordsFor w ((BitCodec.encode kq).length + 1) ≤ 4 * bankSz w :=
      hALen ▸ hPtrHi
    obtain ⟨c38, eWSR, hpc38, hStg38, hSB38, hMem38, hq38, hTc38, ht38, hFr38⟩ :=
      wordShiftRight1PackCode_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) hw2 hWSR c14 rfl
        ((hFr14 _ hm_nm).trans hInv.hZ) ((hFr14 _ hm_nm).trans hInv.hO) ((hFr14 _ hm_nm).trans hInv.hW)
        (by rw [h14Vals.2.1]; omega) (G.fits_of_lt8 (by rw [h14Vals.2.1]; omega))
        (fun j hj => hM14 ▸ hInv.hMemFit _ (by
          rw [h14Vals.2.1] at hj; rw [h14Vals.1]; unfold hmDfltBase; omega))
        (Or.inl (by rw [h14Vals.1, h14Vals.2.1, (hFr14 _ hm_nm).trans hStg]; unfold hmStageBase; omega))
        (G.fits_of_lt8 (by rw [h14Vals.1, h14Vals.2.1]; omega))
        (G.fits_of_lt8 (by rw [h14Vals.2.1, (hFr14 _ hm_nm).trans hStg, Nat.add_sub_cancel]; unfold hmStageBase; omega))
        (by rw [h14Vals.2.1, Nat.add_sub_cancel]; dsimp [c14]; omega)
    simp only [h14Vals.1, h14Vals.2.1, (hFr14 _ hm_nm).trans hStg, hM14, Nat.add_sub_cancel] at hStg38 hSB38 hMem38 hTc38 ht38
    rw [show unpackWords w c.data.mem (c.data.regs regAPtr) ((BitCodec.encode kq).length + 1) =
        true :: BitCodec.encode kq from hALen ▸ hUnp] at hMem38
    simp only [List.drop_succ_cons, List.drop_zero] at hMem38
    let c39 : HMCfg r_B := ⟨L.advQHandlerPC + 39, c38.data.set regBSaveQL (BitCodec.encode kq).length,
      c38.time + 1, c38.queries, c38.touched⟩
    have e38 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c38 =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c39 := by
      simpa [c39, hpc38, show L.advQHandlerPC + 14 + 24 + 1 = L.advQHandlerPC + 39 by omega] using
        exec_copy (spec := MPrimGA ℓ Pt + C) c38
          (by rw [hpc38]; simpa [Nat.add_assoc] using hP38) hSB38 (by dsimp [c14] at ht38; omega)
    have hM39 : c39.data.mem = writeWords c.data.mem (hmStageBase w) (packBits w (BitCodec.encode kq)) := hMem38
    have hFr39 : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB,
        regPaused, regBSaveOut, regBSaveRet, regBSaveQL, regKiFuel] : List _) →
        c39.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      have h1 : c39.data.regs rg = c38.data.regs rg := by
        simp [c39, RAMData.set, Function.update_of_ne hrg.2.2.2.2.2.2.2.2.2.2.1]
      have h2 := hFr38 rg (by simp [hrg.1, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.1,
        hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.1])
      exact h1.trans (h2.trans (hFr14 rg (by simp [hrg.1, hrg.2.1, hrg.2.2.2.2.1,
        hrg.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.2])))
    have hTc39 : ∀ a ∈ c39.touched, a < 8 * bankSz w := fun a ha => by
      have h1 := hTc38 ha
      simp only [c14, Finset.mem_union, Finset.mem_Ico] at h1
      rcases h1 with (ha10 | ⟨_, _⟩) | ⟨_, _⟩
      · exact hTc10 a ha10
      · omega
      · unfold hmStageBase at *; omega
    have hMem39Fit : ∀ a < hmDfltBase w, c39.data.mem a < 2 ^ w :=
      hM39 ▸ memFitBelow_writeWords_packBits hInv.hMemFit _ _
    have hUnp39 : unpackWords w c39.data.mem (hmStageBase w) (BitCodec.encode kq).length =
        BitCodec.encode kq := by
      rw [hM39]; exact unpackWords_writeWords_packBits hw0 c.data.mem (hmStageBase w) (BitCodec.encode kq)
    have hKG := kiKindGuardCode_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime) (kq := kq)
      G.hw.1 (G.fits_of_lt8 (by unfold hmStageBase; omega)) hKGProg c39 rfl
      ((hFr39 _ hm_nm).trans hInv.hZ) ((hFr39 _ hm_nm).trans hInv.hO)
      (hMem39Fit _ (by unfold hmStageBase hmDfltBase; omega)) hUnp39
      (by rw [hFr39 _ hm_nm]; exact hInv.hRem0Fit)
      (by rw [hFr39 _ hm_nm]; exact hInv.hRem1Fit)
      (by dsimp [c39, c14] at ht38 ⊢; omega)
    dsimp only at hKG
    have hR0_39 : c39.data.regs regKiRem0 = c.data.regs regKiRem0 := hFr39 _ hm_nm
    have hR1_39 : c39.data.regs regKiRem1 = c.data.regs regKiRem1 := hFr39 _ hm_nm
    rw [hR0_39, hR1_39] at hKG
    by_cases hCur0 : (if keyIndQueryKind kq = 0 then c.data.regs regKiRem0 else c.data.regs regKiRem1) = 0
    · simp only [hCur0, or_true, ↓reduceIte] at hKG ⊢
      obtain ⟨cAb, eKG, hpcAb, hMemAb, hqAb, hTcAb, htAb, hFrAb⟩ := hKG
      have hFrAllAb : ∀ rg, rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur,
          regSrcB, regPaused, regBSaveOut, regBSaveRet, regBSaveQL, regKiFuel] : List _) →
          cAb.data.regs rg = c.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hFrAb rg (by simp [hrg.2.2.1, hrg.2.2.2.1])).trans
          (hFr39 rg (by simp [hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.1,
            hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.1,
            hrg.2.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.2]))
      have hQAb : cAb.queries = c.queries := hqAb.trans hq38
      have hFlAb : cAb.data.regs regKiFuel = c.data.regs regKiFuel - 1 :=
        (hFrAb _ hm_nm).trans ((show c39.data.regs regKiFuel = c38.data.regs regKiFuel by
          dsimp only [c39, RAMData.set]; rw [Function.update_of_ne hm_ne]).trans
          ((hFr38 _ hm_nm).trans h14Vals.2.2.1))
      exact ⟨cAb, e0.trans (e1.trans (e2.trans (eSv.trans (e10.trans (e11.trans (e12.trans
        (eWSR.trans (e38.trans eKG)))))))), hpcAb,
        { hZ := (hFrAllAb _ hm_nm).trans hInv.hZ
          hO := (hFrAllAb _ hm_nm).trans hInv.hO
          hW := (hFrAllAb _ hm_nm).trans hInv.hW
          hBank := (hFrAllAb _ hm_nm).trans hInv.hBank
          hBankSz := (hFrAllAb _ hm_nm).trans hInv.hBankSz
          hMemFit := hMemAb ▸ hMem39Fit
          hTouched := fun a ha => by
            rcases Finset.mem_insert.1 (hTcAb ha) with rfl | ha39
            · unfold hmStageBase; omega
            · exact hTc39 a ha39
          hCap0Fit := by rw [hFrAllAb _ hm_nm]; exact hInv.hCap0Fit
          hCap1Fit := by rw [hFrAllAb _ hm_nm]; exact hInv.hCap1Fit
          hCap2Fit := by rw [hFrAllAb _ hm_nm]; exact hInv.hCap2Fit
          hFuelFit := by rw [hFlAb]; exact hFuelFit'
          hRem0Fit := by rw [hFrAllAb _ hm_nm]; exact hInv.hRem0Fit
          hRem1Fit := by rw [hFrAllAb _ hm_nm]; exact hInv.hRem1Fit
          hQSum := by rw [hQAb, hFrAllAb _ hm_nm, hFrAllAb _ hm_nm, hFrAllAb _ hm_nm]; exact hInv.hQSum },
        by dsimp [c39, c14] at ht38 htAb; omega⟩
    · simp only [hFuel0, hCur0, or_self, ↓reduceIte] at hKG ⊢
      obtain ⟨c50, eKG, hpc50, hMem50, hq50, hTc50, ht50, hR0_50, hR1_50, hFr50⟩ := hKG
      have hStg50 : c50.data.regs regStage = hmStageBase w :=
        (hFr50 _ hm_nm).trans ((show c39.data.regs regStage = c38.data.regs regStage by
          dsimp only [c39, RAMData.set]; rw [Function.update_of_ne hm_ne]).trans hStg38)
      have hQL50 : c50.data.regs regBSaveQL = (BitCodec.encode kq).length :=
        (hFr50 _ hm_nm).trans (by simp [c39, RAMData.set])
      have hBk50 : c50.data.regs regBank = hmBankBase w :=
        (hFr50 _ hm_nm).trans ((hFr39 _ hm_nm).trans hInv.hBank)
      obtain ⟨c75, eRLB, hpc75, hMem75, hq75, hTc75, ht75, hFr75⟩ :=
        ramLoadAtBankCode_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime)
          regStage regBSaveQL (L.advQHandlerPC + 50) hw0
          (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨hm_ne, hm_ne⟩)
          hRLB c50 (by simpa [Nat.add_assoc] using hpc50)
          ((hFr50 _ hm_nm).trans ((hFr39 _ hm_nm).trans hInv.hZ))
          ((hFr50 _ hm_nm).trans ((hFr39 _ hm_nm).trans hInv.hO))
          ((hFr50 _ hm_nm).trans ((hFr39 _ hm_nm).trans hInv.hW))
          (Or.inr (by rw [hBk50, hStg50, hQL50]; unfold hmBankBase hmStageBase; omega))
          (G.fits_of_lt8 (by rw [hQL50]; omega))
          (G.fits_of_lt8 (by rw [hStg50, hQL50]; unfold hmStageBase; omega))
          (G.fits_of_lt8 (by rw [hBk50, hQL50]; unfold hmBankBase; omega))
          (by rw [hQL50]; dsimp [c39, c14] at ht38 ht50 ⊢; omega)
      rw [hBk50, hStg50, hQL50, hMem50, hUnp39] at hMem75
      rw [hBk50, hStg50, hQL50] at hTc75
      rw [hQL50] at ht75
      let c' : HMCfg r_B := ⟨L.hdlUnitPC, c75.data, c75.time + 1, c75.queries, c75.touched⟩
      have e75 : ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c75 =
          ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c' := by
        simpa [c'] using exec_jump (spec := MPrimGA ℓ Pt + C) c75
          (by rw [hpc75]; simpa [Nat.add_assoc] using hP75) (by dsimp [c39, c14] at ht38 ht50 ht75; omega)
      have hFrC' : ∀ rg : HMReg r_B,
          rg ∉ ([regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
            regBSaveOut, regBSaveRet, regBSaveQL, regKiFuel, regKiRem0, regKiRem1] : List _) →
          c'.data.regs rg = c.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        have h1 := hFr75 rg (by simp [hrg.2.1, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.1,
          hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1])
        have h2 := hFr50 rg (by simp [hrg.2.2.1, hrg.2.2.2.1,
          hrg.2.2.2.2.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.2.2.2])
        exact h1.trans (h2.trans (hFr39 rg (by simp [hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1,
          hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.1,
          hrg.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.1,
          hrg.2.2.2.2.2.2.2.2.2.2.2.1])))
      have hFlC' : c'.data.regs regKiFuel = c.data.regs regKiFuel - 1 :=
        (hFr75 _ hm_nm).trans ((hFr50 _ hm_nm).trans
          ((show c39.data.regs regKiFuel = c38.data.regs regKiFuel by
            dsimp only [c39, RAMData.set]; rw [Function.update_of_ne hm_ne]).trans ((hFr38 _ hm_nm).trans h14Vals.2.2.1)))
      have hR0C' : c'.data.regs regKiRem0 =
          (if keyIndQueryKind kq = 0 then c.data.regs regKiRem0 - 1 else c.data.regs regKiRem0) :=
        (hFr75 _ hm_nm).trans hR0_50
      have hR1C' : c'.data.regs regKiRem1 =
          (if keyIndQueryKind kq = 1 then c.data.regs regKiRem1 - 1 else c.data.regs regKiRem1) :=
        (hFr75 _ hm_nm).trans hR1_50
      have hQC' : c'.queries = c.queries := hq75.trans (hq50.trans hq38)
      have hMC' : c'.data.mem = writeWords c39.data.mem (hmBankBase w)
          ((BitCodec.encode kq).length :: packBits w (BitCodec.encode kq)) := by
        simpa [c'] using hMem75
      have hTcC' : ∀ a ∈ c'.touched, a < 8 * bankSz w := fun a ha => by
        have h1 := hTc75 ha
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico] at h1
        rcases h1 with ((rfl | ha50) | ⟨_, _⟩) | ⟨_, _⟩
        · unfold hmBankBase; omega
        · rcases Finset.mem_insert.1 (hTc50 ha50) with rfl | ha39
          · unfold hmStageBase; omega
          · exact hTc39 a ha39
        · unfold hmStageBase at *; omega
        · unfold hmBankBase at *; omega
      have hC0 : c'.data.regs regCap0 = c.data.regs regCap0 := hFrC' _ hm_nm
      have hC1 : c'.data.regs regCap1 = c.data.regs regCap1 := hFrC' _ hm_nm
      have hC2 : c'.data.regs regCap2 = c.data.regs regCap2 := hFrC' _ hm_nm
      have hInvC' : HMGlobalInv w bankSize Q_L c' :=
        { hZ := (hFrC' _ hm_nm).trans hInv.hZ
          hO := (hFrC' _ hm_nm).trans hInv.hO
          hW := (hFrC' _ hm_nm).trans hInv.hW
          hBank := (hFrC' _ hm_nm).trans hInv.hBank
          hBankSz := (hFrC' _ hm_nm).trans hInv.hBankSz
          hMemFit := by
            rw [hMC']
            exact memFitBelow_writeWords_len_packBits hMem39Fit (hmBankBase w)
              (BitCodec.encode kq).length (G.fits_of_lt8 (by omega)) (BitCodec.encode kq)
          hTouched := hTcC'
          hCap0Fit := by rw [hC0]; exact hInv.hCap0Fit
          hCap1Fit := by rw [hC1]; exact hInv.hCap1Fit
          hCap2Fit := by rw [hC2]; exact hInv.hCap2Fit
          hFuelFit := by rw [hFlC']; exact hFuelFit'
          hRem0Fit := by rw [hR0C']; split_ifs <;> (have := hInv.hRem0Fit; unfold Fits at *; omega)
          hRem1Fit := by rw [hR1C']; split_ifs <;> (have := hInv.hRem1Fit; unfold Fits at *; omega)
          hQSum := by rw [hQC', hC0, hC1, hC2]; exact hInv.hQSum }
      refine ⟨c', e0.trans (e1.trans (e2.trans (eSv.trans (e10.trans (e11.trans (e12.trans
        (eWSR.trans (e38.trans (eKG.trans (eRLB.trans e75)))))))))), rfl, hInvC',
        (hFr75 _ hm_nm).trans hStg50,
        (hFr75 _ hm_nm).trans ((hFr50 _ hm_nm).trans ((show c39.data.regs regBSaveOut = c38.data.regs regBSaveOut by
          dsimp only [c39, RAMData.set]; rw [Function.update_of_ne hm_ne]).trans ((hFr38 _ hm_nm).trans h14Vals.2.2.2.1))),
        (hFr75 _ hm_nm).trans ((hFr50 _ hm_nm).trans ((show c39.data.regs regBSaveRet = c38.data.regs regBSaveRet by
          dsimp only [c39, RAMData.set]; rw [Function.update_of_ne hm_ne]).trans ((hFr38 _ hm_nm).trans h14Vals.2.2.2.2))),
        (hFr75 _ hm_nm).trans hQL50, hFlC', hR0C', hR1C', ?_, ?_, ?_, hQC',
        by dsimp [c', c39, c14] at ht38 ht50 ht75 ⊢; omega, hFrC'⟩
      · refine (unpackWords_congr w (hmStageBase w) (BitCodec.encode kq).length fun a ha => ?_).trans hUnp39
        rw [hMC', writeWords_out c39.data.mem (hmBankBase w)
          ((BitCodec.encode kq).length :: packBits w (BitCodec.encode kq)) (hmStageBase w + a)
          (Or.inr (by simp only [List.length_cons, packBits_length hw0]; unfold hmBankBase hmStageBase at *; omega))]
      · intro a ha4
        rw [hMC', writeWords_out c39.data.mem (hmBankBase w)
            ((BitCodec.encode kq).length :: packBits w (BitCodec.encode kq)) a
            (Or.inl (by unfold hmBankBase; omega)),
          hM39, writeWords_out c.data.mem (hmStageBase w) (packBits w (BitCodec.encode kq)) a
            (Or.inl (by unfold hmStageBase; omega))]
      · intro a haBk
        rw [hMC']
        have hShift : ∀ (m : ℕ → ℕ) (ws : List ℕ),
            writeWords m (hmBankBase w) ws (hmBankBase w + a) =
              writeWords (fun i => m (hmBankBase w + i)) 0 ws a := fun m ws => by
          by_cases hIn : a < ws.length
          · rw [writeWords_at_in m _ ws _ (by omega) (by omega),
              writeWords_at_in (fun i => m (hmBankBase w + i)) 0 ws a (Nat.zero_le a) (by omega)]
            simp
          · rw [writeWords_out m _ ws _ (Or.inr (by omega)),
              writeWords_out (fun i => m (hmBankBase w + i)) 0 ws a (Or.inr (by omega))]
        rw [hShift]
        have hEqBk : ∀ i < bankSize, c39.data.mem (hmBankBase w + i) = c.data.mem (hmBankBase w + i) :=
          fun i hi => by
            rw [hM39, writeWords_out c.data.mem (hmStageBase w) (packBits w (BitCodec.encode kq))
              (hmBankBase w + i) (Or.inl (by unfold hmBankBase hmStageBase; omega))]
        let wsK : List ℕ := (BitCodec.encode kq).length :: packBits w (BitCodec.encode kq)
        change writeWords (fun i => c39.data.mem (hmBankBase w + i)) 0 wsK a =
          writeWords (fun i => c.data.mem (hmBankBase w + i)) 0 wsK a
        by_cases hIn : a < wsK.length
        · rw [writeWords_at_in _ 0 wsK a (Nat.zero_le a) (by omega),
            writeWords_at_in _ 0 wsK a (Nat.zero_le a) (by omega)]
        · rw [writeWords_out _ 0 wsK a (Or.inr (by omega)),
            writeWords_out _ 0 wsK a (Or.inr (by omega))]
          exact hEqBk a haBk

/-- Execute `hmAdvHHandler` (`L.advHHandlerPC → L.finUnitPC` in `7` steps): loads `bVal` into
`hmBankBase w` and sets `regKiSavePh := 2`. -/
theorem hmAdvHHandler_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize inWords n_ki maxAns nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (c : HMCfg r_B) (bVal : Bool) (rem : List Bool) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    c.pc = L.advHHandlerPC →
    HMGlobalInv w bankSize Q_L c →
    c.data.regs regAPtr < 4 * bankSz w →
    unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = bVal :: rem →
    c.time + 7 ≤ maxTime →
    ∃ c' : HMCfg r_B,
      ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c =
        ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c' ∧
      c'.pc = L.finUnitPC ∧
      HMGlobalInv w bankSize Q_L c' ∧
      c'.data.regs regKiSavePh = 2 ∧
      (∀ a < bankSize,
        c'.data.mem (hmBankBase w + a) =
          writeWords (fun i => c.data.mem (hmBankBase w + i)) 0
            (1 :: packBits w (BitCodec.encode bVal)) a) ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + 7 ∧
      ∀ rg : HMReg r_B,
        rg ∉ ([regTmp1, regTmp2, regKiSavePh] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  intro L p hpc hInv hPtrLt hUnp hTime
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  have hAHP := hParts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw0 := G.hw0; have hBP := G.bankPos
  have hBLP : ProgAt p L.advHHandlerPC (boolLoadAtBankCode (r_R := rChain) (r_A := r_B)) :=
    (ProgAt.split_append hAHP).1
  have hTailP : ProgAt p (L.advHHandlerPC + 5) [.const regKiSavePh 2, .jump L.finUnitPC] := by
    simpa [boolLoadAtBankCode_length] using (ProgAt.split_append hAHP).2
  obtain ⟨c5, eBL, hpc5, hMem5, hq5, hTc5, ht5, hFr5⟩ :=
    boolLoadAtBankCode_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime)
      L.advHHandlerPC (hmBankBase w) (4 * bankSz w) (by have := G.hw.1; omega)
      (G.fits_of_lt8 (by unfold hmBankBase; omega)) hBLP c bVal rem hpc hInv.hO hInv.hBank
      hPtrLt hUnp (by omega)
  have hFit2 : Fits w 2 := G.fits_of_lt8 (by omega)
  have eTail := ramExec_straight_jump (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime)
    (is := [.const regKiSavePh 2]) (c := c5) hTailP hpc5 ⟨hFit2, trivial⟩
    (by dsimp only [List.length_singleton]; omega)
  let c' : HMCfg r_B := ⟨L.finUnitPC, c5.data.set regKiSavePh 2, c5.time + 2, c5.queries, c5.touched⟩
  have hFrC' : ∀ rg : HMReg r_B, rg ∉ ([regTmp1, regTmp2, regKiSavePh] : List _) →
      c'.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    have h1 : c'.data.regs rg = c5.data.regs rg := by
      simp [c', RAMData.set, Function.update_of_ne hrg.2.2]
    exact h1.trans (hFr5 rg hrg.1 hrg.2.1)
  have hTcC' : ∀ a ∈ c'.touched, a < 8 * bankSz w := fun a ha => by
    have h1 := hTc5 ha
    simp only [Finset.mem_union, Finset.mem_Ico] at h1
    rcases h1 with (ha0 | ⟨_, _⟩) | ⟨_, _⟩
    · exact hInv.hTouched a ha0
    · omega
    · unfold hmBankBase at *; omega
  refine ⟨c', eBL.trans eTail, rfl,
    { hZ := (hFrC' _ hm_nm).trans hInv.hZ
      hO := (hFrC' _ hm_nm).trans hInv.hO
      hW := (hFrC' _ hm_nm).trans hInv.hW
      hBank := (hFrC' _ hm_nm).trans hInv.hBank
      hBankSz := (hFrC' _ hm_nm).trans hInv.hBankSz
      hMemFit := by
        change ∀ a < hmDfltBase w, c5.data.mem a < 2 ^ w
        rw [hMem5]
        exact memFitBelow_writeWords_len_packBits hInv.hMemFit _ 1 (G.fits_of_lt8 (by omega)) _
      hTouched := hTcC'
      hCap0Fit := by rw [hFrC' _ hm_nm]; exact hInv.hCap0Fit
      hCap1Fit := by rw [hFrC' _ hm_nm]; exact hInv.hCap1Fit
      hCap2Fit := by rw [hFrC' _ hm_nm]; exact hInv.hCap2Fit
      hFuelFit := by rw [hFrC' _ hm_nm]; exact hInv.hFuelFit
      hRem0Fit := by rw [hFrC' _ hm_nm]; exact hInv.hRem0Fit
      hRem1Fit := by rw [hFrC' _ hm_nm]; exact hInv.hRem1Fit
      hQSum := by rw [show c'.queries = c.queries from hq5, hFrC' _ hm_nm, hFrC' _ hm_nm, hFrC' _ hm_nm]; exact hInv.hQSum },
    by simp [c', RAMData.set], ?_, hq5, by dsimp [c']; omega, hFrC'⟩
  intro a _
  change c5.data.mem (hmBankBase w + a) = _
  rw [hMem5]
  by_cases hIn : a < (1 :: packBits w (BitCodec.encode bVal)).length
  · rw [writeWords_at_in _ _ _ _ (by omega) (by omega),
      writeWords_at_in _ 0 _ a (Nat.zero_le a) (by omega)]
    simp
  · rw [writeWords_out _ _ _ _ (Or.inr (by omega)),
      writeWords_out _ 0 _ a (Or.inr (by omega))]

end Handlers

/-! ## §3. Relocated `R`-Phase Halting & Honest Simulation (`hmRPhase_halts`, `hmRPhase_obs`) -/

section RPhaseEngine

/-- Select the `phIdx`-th phase program of `R`. -/
@[expose] def hmPhaseProg (R : OracleRAMTransducer) (phIdx : Fin 3) : RAMProgram R.r :=
  match phIdx.val with | 0 => R.initP | 1 => R.handleP | _ => R.finishP

/-- Entry PC of the `phIdx`-th relocated `R`-phase unit in `hndlMPrim1Prog`. -/
@[expose] def hmPhaseBasePC {r_B : ℕ} (w bankSize : ℕ) (R : OracleRAMTransducer)
    (hr₀ : R.r ≤ 20) (p_B : RAMProgram r_B) (phIdx : Fin 3) : ℕ :=
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  match phIdx.val with | 0 => L.initUnitPC | 1 => L.hdlUnitPC | _ => L.finUnitPC

/-- Exit PC of the `phIdx`-th relocated `R`-phase unit in `hndlMPrim1Prog`. -/
@[expose] def hmPhaseExitPC {r_B : ℕ} (w bankSize : ℕ) (R : OracleRAMTransducer)
    (hr₀ : R.r ≤ 20) (p_B : RAMProgram r_B) (phIdx : Fin 3) : ℕ :=
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  match phIdx.val with | 0 => L.initExitPC | 1 => L.hdlExitPC | _ => L.finExitPC

/-- Registers outside `R`'s own registers (`fR (embHM hr₀ i)`) that `hmRPhase` may mutate. -/
@[expose] def hmRPhaseMutRegs {r_B : ℕ} : List (HMReg r_B) :=
  [regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regTmp1, regTmp2, regTmp3,
   regCur, regSrcB, regPaused, regRCaller, regCap0, regCap2]

private theorem hmPhase_progAt {r_B : ℕ} (w bankSize inWords maxAns
    qPrimR cAdvK qChalR qFuel cnt0 cnt1 : ℕ)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 20) (p_B : RAMProgram r_B) (phIdx : Fin 3) :
    let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    ProgAt p (hmPhaseBasePC w bankSize R hr₀ p_B phIdx)
      (relocCallUnit2 (embHM hr₀) regBank (hmBankBase w) bankSize
        (hmPhaseBasePC w bankSize R hr₀ p_B phIdx) L.rQCallPC
        (hmPhaseExitPC w bankSize R hr₀ p_B phIdx) L.abortPC (hmPhaseProg R phIdx)) := by
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  fin_cases phIdx
  · exact hParts.2.2.2.2.2.2.2.1
  · exact hParts.2.2.2.2.2.2.2.2.2.1
  · exact hParts.2.2.2.2.2.2.2.2.2.2.2.1

/-- Extract `c₀'.data = c₀.data` from `ramStepWithin` returning `pure (.halt outBits c₀')` at a
`.halt` instruction. -/
private theorem halt_stepWithin_data_eq {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {ptr len : Fin r} {outBits : List Bool}
    (hp : p[c.pc]? = some (.halt ptr len))
    (hStep : ramStepWithin (spec := G) w RAMMacros.none T p c = pure (.halt outBits c')) :
    c'.data = c.data := by
  unfold ramStepWithin ramStep at hStep
  simp only [hp, ramInstrPreCost] at hStep
  by_cases h1 : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T
  · simp only [h1, ↓reduceIte] at hStep
    by_cases h2 : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
    · simp only [h2, ↓reduceIte] at hStep
      let s : RAMCfg r :=
        { pc := c.pc, data := c.data, time := c.time + 1 + wordsFor w (c.data.regs len),
          queries := c.queries,
          touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) }
      have hT3 : s.time ≤ T := by dsimp [s]; omega
      change (if s.time ≤ T then
          (pure (RAMStep.halt (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) s) :
            OracleComp (unifSpec + G) (RAMStep r))
        else pure RAMStep.fault) = pure (RAMStep.halt outBits c') at hStep
      simp only [hT3, ↓reduceIte] at hStep
      injection hStep with hS
      injection hS with _ hC
      exact (congrArg RAMCfg.data hC).symm
    · simp only [h2, ↓reduceIte] at hStep; cases hStep
  · simp only [h1, ↓reduceIte] at hStep; cases hStep

/-- Helper: `c₀.data.regs outR < bankSize` and `outR + wordsFor w pairLen ≤ bankSize` from
`Finset.Ico` membership of a nonempty encoded `(primSpec + C)` sigma pair. -/
private theorem outR_bounds_of_ico {w bankSize outR : ℕ} (hw : 0 < w) {pairBits : List Bool}
    (hNon : pairBits ≠ [])
    (hOutBk : ∀ x ∈ Finset.Ico outR (outR + (packBits w pairBits).length), x < bankSize) :
    outR < bankSize ∧ outR + wordsFor w pairBits.length ≤ bankSize := by
  have hLenPos : 0 < pairBits.length := List.length_pos_of_ne_nil hNon
  have hWFPos : 0 < wordsFor w pairBits.length := by
    cases hL : pairBits.length with
    | zero => omega
    | succ m => rw [wordsFor_succ hw]; exact Nat.succ_pos _
  have hWFEq : wordsFor w pairBits.length = (packBits w pairBits).length :=
    (packBits_length hw pairBits).symm
  have hLo : outR < bankSize := hOutBk outR (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
  have hLast : outR + (packBits w pairBits).length - 1 < bankSize :=
    hOutBk _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  exact ⟨hLo, by omega⟩

/-- **Worst-case halting of any relocated `R`-phase (`hmRPhase_halts`)**:
tracks `c₀` and `c_L` in lockstep along `supportAnsAt (ansBudgetSum (mprimAnsBudget ℓ) ansC)`.
Any cap-0 abort cleanly halts via `hmAbort_exec`; normal halt hands control to `hExit`. -/
theorem hmRPhase_halts {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιC : Type} {C : OracleSpec ιC} [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize inWords n_ki maxAns nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T₀ Q₀ Sp₀ : ℕ} {ansC : C.Domain → ℕ}
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (phIdx : Fin 3)
    (hQCnt : (advQuerySitesAux 0 (hmPhaseProg R phIdx)).length ≤ 256)
    (post₀ : List Bool → RAMSnapshot R.r → Prop)
    (P_final : Option (List Bool × HMCfg r_B) → Prop)
    (hAbort : ∀ c_end : HMCfg r_B,
      c_end.queries ≤ Q_L → (∀ a ∈ c_end.touched, a < 8 * bankSz w) →
      P_final (some ([false], c_end))) :
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    let p₀ := hmPhaseProg R phIdx
    ∀ (fuel : ℕ) (c₀ : RAMCfg R.r) (c_L : HMCfg r_B),
      ramRunHaltsAt (primSpec + C) w p₀ T₀ Q₀ Sp₀
        (ansBudgetSum primAnsBudget ansC) (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀ →
      RAMDataFits w c₀.data →
      c_L.pc = hmPhaseBasePC w bankSize R hr₀ p_B phIdx + callOff2 p₀ c₀.pc →
      HMGlobalInv w bankSize Q_L c_L →
      c_L.data.regs regStage = hmStageBase w →
      c_L.data.regs regKiSavePh = phIdx.val →
      (∀ i : Fin R.r, c_L.data.regs (fR (embHM hr₀ i)) = c₀.data.regs i) →
      (∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = c₀.data.mem a) →
      c_L.time + (12 * (T₀ - c₀.time) + 96 * (Q₀ - c₀.queries) + 16) ≤ maxTime →
      (∀ (outBits : List Bool) (c₀' : RAMCfg R.r) (c_exit : HMCfg r_B),
        post₀ outBits ⟨c₀'.data, c₀'.touched⟩ →
        RAMDataFits w c₀'.data →
        c_exit.pc = hmPhaseExitPC w bankSize R hr₀ p_B phIdx →
        HMGlobalInv w bankSize Q_L c_exit →
        c_exit.data.regs regStage = hmStageBase w →
        c_exit.data.regs regKiSavePh = phIdx.val →
        hmBankBase w ≤ c_exit.data.regs regAPtr →
        c_exit.data.regs regAPtr + wordsFor w (c_exit.data.regs regALen) ≤ hmBankBase w + bankSize →
        unpackWords w c_exit.data.mem (c_exit.data.regs regAPtr) (c_exit.data.regs regALen) = outBits →
        (∀ i : Fin R.r, c_exit.data.regs (fR (embHM hr₀ i)) = c₀'.data.regs i) →
        (∀ a < bankSize, c_exit.data.mem (hmBankBase w + a) = c₀'.data.mem a) →
        (∀ a, a < 4 * bankSz w ∨ (hmStageBase w ≤ a ∧ a < hmStageBase w + bankSz w) →
          c_exit.data.mem a = c_L.data.mem a) →
        (∀ rg : HMReg r_B, rg ∉ hmRPhaseMutRegs → (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) →
          c_exit.data.regs rg = c_L.data.regs rg) →
        c_exit.time ≤ c_L.time + (12 * (T₀ - c₀.time) + 96 * (Q₀ - c₀.queries) + 16) →
        ∀ res ∈ supportAnsAt (spec := MPrimGA ℓ Pt + C) (ansBudgetSum (mprimAnsBudget ℓ) ansC)
          (ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_exit), P_final res) →
      ∀ res ∈ supportAnsAt (spec := MPrimGA ℓ Pt + C) (ansBudgetSum (mprimAnsBudget ℓ) ansC)
        (ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_L), P_final res := by
  intro p p₀ fuel
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  have hPhProg := hmPhase_progAt w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B phIdx
  have hPRetP := hParts.2.2.2.2.2.2.1
  have hw0 := G.hw0; have hBP := G.bankPos; have hBkLt := G.hBankLt; have hPow := G.pow16
  have h264 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G.hw.1
  have hDispFuel : advDispFuel (advQuerySitesAux 0 p₀).length ≤ 9 :=
    advDispFuel_le_of_lt_pow (w := 9) (by decide) (by dsimp only [p₀]; omega)
  have hFitsQCnt : Fits w (advQuerySitesAux 0 p₀).length :=
    G.fits_of_lt8 (by dsimp only [p₀]; omega)
  induction fuel with
  | zero => intro _ _ hHalts; exact False.elim hHalts
  | succ fuel ih =>
    intro c₀ c_L hHalts hFit0 hpcL hInv hStg hPh hRegs hMem hTime hExit
    have hCls := relocCall2_step_classify (primSpec + C) (MPrimGA ℓ Pt + C)
      (embHM hr₀) (embHM_injective hr₀) (bankReg := regBank) (bankBase := hmBankBase w)
      (bankSize := bankSize) (maxTime_L := maxTime)
      (basePC := hmPhaseBasePC w bankSize R hr₀ p_B phIdx)
      (qCallPC := L.rQCallPC) (exitPC := hmPhaseExitPC w bankSize R hr₀ p_B phIdx)
      (faultPC := L.abortPC) hw0 (by unfold hmBankBase; omega)
      (G.fits_of_lt8 (by unfold hmBankBase; omega)) (G.fits_of_lt8 (by omega))
      hPhProg hHalts hpcL hInv.hZ hRegs hMem hInv.hBank
    cases hCls with
    | detStep c₀' hStep hHalts' ht0' hq0' hExec =>
      have hFit0' : RAMDataFits w c₀'.data :=
        (ramDataFits_ramStepWithin hFit0 (by rw [hStep]; simp)).1 c₀' rfl
      have hT0Lt : c₀.time < T₀ := by
        cases fuel with
        | zero => exact False.elim hHalts'
        | succ _ => have := hHalts'.1; omega
      obtain ⟨c_L', eL, hpc', hRegs', hFr', hMem', hMemOut', htL', hqL', hTc'⟩ :=
        hExec (by omega)
      have hFrMut : ∀ rg, rg ∉ hmRPhaseMutRegs → (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) →
          c_L'.data.regs rg = c_L.data.regs rg := fun rg hrg hni =>
        hFr' rg (by intro hEq; subst hEq; exact hrg (by simp [hmRPhaseMutRegs])) hni
      have hInv' : HMGlobalInv w bankSize Q_L c_L' :=
        { hZ := (hFr' _ hm_ne hm_ne_emb).trans hInv.hZ
          hO := (hFr' _ hm_ne hm_ne_emb).trans hInv.hO
          hW := (hFr' _ hm_ne hm_ne_emb).trans hInv.hW
          hBank := (hFr' _ hm_ne hm_ne_emb).trans hInv.hBank
          hBankSz := (hFr' _ hm_ne hm_ne_emb).trans hInv.hBankSz
          hMemFit := fun a ha => by
            by_cases hIn : hmBankBase w ≤ a ∧ a < hmBankBase w + bankSize
            · have hEq : a = hmBankBase w + (a - hmBankBase w) := by omega
              rw [hEq, hMem' (a - hmBankBase w) (by omega)]; exact hFit0'.2 _
            · rw [hMemOut' a (by omega)]; exact hInv.hMemFit a ha
          hTouched := fun a ha => by
            rcases Finset.mem_union.1 (hTc' ha) with ha0 | haBk
            · exact hInv.hTouched a ha0
            · rw [Finset.mem_Ico] at haBk; unfold hmBankBase at haBk; omega
          hCap0Fit := by rw [hFr' _ hm_ne hm_ne_emb]; exact hInv.hCap0Fit
          hCap1Fit := by rw [hFr' _ hm_ne hm_ne_emb]; exact hInv.hCap1Fit
          hCap2Fit := by rw [hFr' _ hm_ne hm_ne_emb]; exact hInv.hCap2Fit
          hFuelFit := by rw [hFr' _ hm_ne hm_ne_emb]; exact hInv.hFuelFit
          hRem0Fit := by rw [hFr' _ hm_ne hm_ne_emb]; exact hInv.hRem0Fit
          hRem1Fit := by rw [hFr' _ hm_ne hm_ne_emb]; exact hInv.hRem1Fit
          hQSum := by
            rw [hqL', hFr' _ hm_ne hm_ne_emb, hFr' _ hm_ne hm_ne_emb,
              hFr' _ hm_ne hm_ne_emb]
            exact hInv.hQSum }
      rw [eL]
      have htStepI : c_L'.time + (12 * (T₀ - c₀'.time) + 96 * (Q₀ - c₀'.queries) + 16) ≤ maxTime := by
        rw [hq0']; omega
      exact ih c₀' c_L' hHalts' hFit0' hpc' hInv'
        ((hFr' _ hm_ne hm_ne_emb).trans hStg)
        ((hFr' _ hm_ne hm_ne_emb).trans hPh)
        hRegs' hMem' htStepI
        (fun outB c₀E cE hP hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME hM4E hFrE htE =>
          hExit outB c₀E cE hP hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME
            (fun a ha4 => (hM4E a ha4).trans (hMemOut' a (by
              rcases ha4 with h | h
              · exact Or.inl (by unfold hmBankBase; omega)
              · exact Or.inr (by unfold hmBankBase hmStageBase at *; omega))))
            (fun rg hrg hni => (hFrE rg hrg hni).trans (hFrMut rg hrg hni))
            (by
              have hT : T₀ - c₀'.time + 1 = T₀ - c₀.time := by clear * - ht0' hT0Lt; omega
              have hQ : Q₀ - c₀'.queries = Q₀ - c₀.queries := congrArg (Q₀ - ·) hq0'
              rw [hQ] at htE
              linarith))
    | randStep d s c₀_next _ htLe hStep hHalts' hNextProps hExec =>
      obtain ⟨c_L_next, eL, hNextL⟩ := hExec (by omega)
      rw [eL]
      intro res hRes
      simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hRes
      obtain ⟨v, _, hvRes⟩ := hRes
      have hFit0' : RAMDataFits w (c₀_next v).data := by
        have hMemV : RAMStep.next (c₀_next v) ∈
            support (ramStepWithin (spec := primSpec + C) w RAMMacros.none T₀ p₀ c₀) := by
          rw [hStep, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
        exact (ramDataFits_ramStepWithin hFit0 hMemV).1 _ rfl
      obtain ⟨hpc', hRegs', hFr', hMem', htL', hqL', hTc'⟩ := hNextL v
      obtain ⟨ht0', hq0', hM0'⟩ := hNextProps v
      have hInv' : HMGlobalInv w bankSize Q_L (c_L_next v) :=
        { hZ := (hFr' _ (fun _ => hm_ne)).trans hInv.hZ
          hO := (hFr' _ (fun _ => hm_ne)).trans hInv.hO
          hW := (hFr' _ (fun _ => hm_ne)).trans hInv.hW
          hBank := (hFr' _ (fun _ => hm_ne)).trans hInv.hBank
          hBankSz := (hFr' _ (fun _ => hm_ne)).trans hInv.hBankSz
          hMemFit := hMem' ▸ hInv.hMemFit
          hTouched := hTc' ▸ hInv.hTouched
          hCap0Fit := by rw [hFr' _ (fun _ => hm_ne)]; exact hInv.hCap0Fit
          hCap1Fit := by rw [hFr' _ (fun _ => hm_ne)]; exact hInv.hCap1Fit
          hCap2Fit := by rw [hFr' _ (fun _ => hm_ne)]; exact hInv.hCap2Fit
          hFuelFit := by rw [hFr' _ hm_ne_emb]; exact hInv.hFuelFit
          hRem0Fit := by rw [hFr' _ hm_ne_emb]; exact hInv.hRem0Fit
          hRem1Fit := by rw [hFr' _ hm_ne_emb]; exact hInv.hRem1Fit
          hQSum := by
            rw [hqL', hFr' _ hm_ne_emb, hFr' _ hm_ne_emb, hFr' _ hm_ne_emb]
            exact hInv.hQSum }
      exact ih (c₀_next v) (c_L_next v) (hHalts' v) hFit0' hpc' hInv'
        ((hFr' _ hm_ne_emb).trans hStg) ((hFr' _ hm_ne_emb).trans hPh)
        hRegs' (fun a ha => by rw [hMem', hM0']; exact hMem a ha) (by omega)
        (fun outB c₀E cE hP hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME hM4E hFrE htE =>
          hExit outB c₀E cE hP hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME
            (fun a ha4 => (hM4E a ha4).trans (by rw [hMem']))
            (fun rg hrg hni => (hFrE rg hrg hni).trans (hFr' rg hni)) (by omega))
        res hvRes
    | haltSite ptr len outBits c₀' hpH hStep _ _ _ _ hPost hExec =>
      have hFit0' : RAMDataFits w c₀'.data :=
        (ramDataFits_ramStepWithin hFit0 (by rw [hStep]; simp)).2 outBits c₀' rfl
      have hDataEq : c₀'.data = c₀.data := halt_stepWithin_data_eq hpH hStep
      obtain ⟨c_ex, eEx, hpcEx, hMemEx, hqEx, hTcEx, htEx, hALEx, hPLo, hPHi, hUnpEx, hFrEx⟩ :=
        hExec (by omega)
      have hInvEx : HMGlobalInv w bankSize Q_L c_ex :=
        { hZ := (hFrEx _ hm_nm).trans hInv.hZ
          hO := (hFrEx _ hm_nm).trans hInv.hO
          hW := (hFrEx _ hm_nm).trans hInv.hW
          hBank := (hFrEx _ hm_nm).trans hInv.hBank
          hBankSz := (hFrEx _ hm_nm).trans hInv.hBankSz
          hMemFit := hMemEx ▸ hInv.hMemFit
          hTouched := hTcEx ▸ hInv.hTouched
          hCap0Fit := by rw [hFrEx _ hm_nm]; exact hInv.hCap0Fit
          hCap1Fit := by rw [hFrEx _ hm_nm]; exact hInv.hCap1Fit
          hCap2Fit := by rw [hFrEx _ hm_nm]; exact hInv.hCap2Fit
          hFuelFit := by rw [hFrEx _ hm_nm]; exact hInv.hFuelFit
          hRem0Fit := by rw [hFrEx _ hm_nm]; exact hInv.hRem0Fit
          hRem1Fit := by rw [hFrEx _ hm_nm]; exact hInv.hRem1Fit
          hQSum := by rw [hqEx, hFrEx _ hm_nm, hFrEx _ hm_nm, hFrEx _ hm_nm]; exact hInv.hQSum }
      rw [eEx]
      exact hExit outBits c₀' c_ex hPost hFit0' hpcEx hInvEx
        ((hFrEx _ hm_nm).trans hStg) ((hFrEx _ hm_nm).trans hPh)
        hPLo hPHi hUnpEx
        (fun i => (hFrEx _ hm_nm).trans (by rw [hDataEq]; exact hRegs i))
        (fun a ha => by rw [hMemEx, hDataEq]; exact hMem a ha)
        (fun a _ => by rw [hMemEx])
        (fun rg hrg _ => hFrEx rg (by
          simp only [hmRPhaseMutRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg ⊢
          exact ⟨hrg.1, hrg.2.1⟩))
        (by omega)
    | querySite ptr len outR outLen k gq rem _ hSite hQ1 hPreT hFitQ _ hDec hAns hQStub =>
      obtain ⟨hk, hSiteEq⟩ := hSite
      have hFitK : Fits w k := G.fits_of_lt8 (by omega)
      obtain ⟨c_q, eQStub, hpcQ, hMemQ, hqQ, hTcQ, htQ, hALQ, hPLoQ, hPHiQ, hUnpQ, hAOutQ, hRetQ, hFrQ⟩ :=
        hQStub hFitK (by omega)
      have hInvQ : HMGlobalInv w bankSize Q_L c_q :=
        { hZ := (hFrQ _ hm_nm).trans hInv.hZ
          hO := (hFrQ _ hm_nm).trans hInv.hO
          hW := (hFrQ _ hm_nm).trans hInv.hW
          hBank := (hFrQ _ hm_nm).trans hInv.hBank
          hBankSz := (hFrQ _ hm_nm).trans hInv.hBankSz
          hMemFit := hMemQ ▸ hInv.hMemFit
          hTouched := hTcQ ▸ hInv.hTouched
          hCap0Fit := by rw [hFrQ _ hm_nm]; exact hInv.hCap0Fit
          hCap1Fit := by rw [hFrQ _ hm_nm]; exact hInv.hCap1Fit
          hCap2Fit := by rw [hFrQ _ hm_nm]; exact hInv.hCap2Fit
          hFuelFit := by rw [hFrQ _ hm_nm]; exact hInv.hFuelFit
          hRem0Fit := by rw [hFrQ _ hm_nm]; exact hInv.hRem0Fit
          hRem1Fit := by rw [hFrQ _ hm_nm]; exact hInv.hRem1Fit
          hQSum := by rw [hqQ, hFrQ _ hm_nm, hFrQ _ hm_nm, hFrQ _ hm_nm]; exact hInv.hQSum }
      have hStgQ : c_q.data.regs regStage = hmStageBase w := (hFrQ _ hm_nm).trans hStg
      have hRQ := hmRQueryHandler_exec (ℓ := ℓ) (Pt := Pt) (C := C)
        (qPrimR := qPrimR) (cAdvK := cAdvK) (qChalR := qChalR) (qFuel := qFuel)
        (cnt0 := cnt0) (cnt1 := cnt1) (maxTime := maxTime) (R := R) (hr₀ := hr₀) (p_B := p_B)
        G c_q gq rem hpcQ hInvQ hStgQ hPLoQ hPHiQ (by rw [hUnpQ]; exact hDec) (by rw [hALQ]; omega)
      rw [eQStub]
      rcases gq with pq | cq
      · dsimp only [liftRQuery, unliftRResp] at hRQ
        split_ifs at hRQ with hCap0
        · obtain ⟨c_ab, eRQ, hpcAb, hInvAb, htAb⟩ := hRQ
          obtain ⟨c_end, eAb, _, hQEnd, hTcEnd, _⟩ := hmAbort_exec (spec := MPrimGA ℓ Pt + C)
            (maxTime := maxTime) G hParts.2.2.2.1 c_ab hpcAb hInvAb (by rw [hALQ] at htAb; omega)
          rw [eRQ, eAb]
          intro res hRes
          simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRes
          subst hRes
          exact hAbort c_end (by rw [hQEnd]; have := hInvAb.hQSum; omega) hTcEnd
        · obtain ⟨cont, eRQ, hCont⟩ := hRQ
          rw [eRQ]
          intro res hRes
          simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hRes
          obtain ⟨a, ha, hResA⟩ := hRes
          simp only [restrictAnsAt, support_map, Set.mem_image] at ha
          obtain ⟨⟨a', hShM⟩, _, rfl⟩ := ha
          have hShP : ShortAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC) (.inl pq) a' := by
            rw [shortAnsAt_sum_inl_iff]
            have hM := (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) ansC (.inl pq) a').1 hShM
            dsimp only [MPrimGA, mprimAnsBudget] at hM
            exact (shortAnsAt_sum_inl_iff (W₁ := primSpec) (W₂ := sessPrimSpec ℓ Pt)
              primAnsBudget (CryptoVerification.E2E.Abstract.sessPrimAnsBudget ℓ) pq a').1 hM
          obtain ⟨hFitP, hFitOut, htNext, hOutBk, hHalts'⟩ := hAns a' hShP
          dsimp only at htNext
          let pairBits := BitCodec.encode (⟨.inl pq, a'⟩ : Σ q', (primSpec + C).Range q')
          have hWFP : wordsFor w pairBits.length = (packBits w pairBits).length :=
            (packBits_length hw0 pairBits).symm
          obtain ⟨hOutRPos, hOutHiBk⟩ := outR_bounds_of_ico hw0
            (by intro hE; simp [BitCodec.encode] at hE) hOutBk
          have hAOutEq : c_q.data.regs regAOut = c₀.data.regs outR + hmBankBase w := by
            rw [hAOutQ]; simp only [hOutRPos, ↓reduceIte]
          have hFitP1 : Fits w (pairBits.length + 1) :=
            G.fits_succ_of_wordsFor_le_bank (by dsimp only [pairBits]; omega)
          obtain ⟨c125, eCont, hpc125, hInv125, hStg125, hOL125, _, hMemBk125, ht125, hFr125⟩ :=
            hCont a' hFitP1 (by rw [hAOutEq]; omega)
              (by rw [hAOutEq]; omega)
              (by rw [hALQ]; dsimp only [pairBits] at hWFP; omega)
          obtain ⟨cDisp, ePRet, hpcDisp, hDataDisp, hqDisp, hTcDisp, htDisp⟩ :=
            ki_phaseRet_exec (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime) phIdx hPRetP c125
              hpc125 hInv125.hZ hInv125.hO
              ((hFr125 _ hm_nm).trans ((hFrQ _ hm_nm).trans hPh))
              (by rw [hALQ] at ht125; dsimp only [pairBits] at hWFP; omega)
          have hDispPCEq : cDisp.pc = relocCallDispPC2 (hmPhaseBasePC w bankSize R hr₀ p_B phIdx) p₀ := by
            rw [hpcDisp]; fin_cases phIdx <;> rfl
          obtain ⟨cNext, eDisp, hpcNext, hMemNext, hqNext, hTcNext, htNextL, hOutLenNext, hFrNext⟩ :=
            relocCallDisp2_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime)
              (embHM hr₀) regBank (hmBankBase w) bankSize
              (hmPhaseBasePC w bankSize R hr₀ p_B phIdx) L.rQCallPC
              (hmPhaseExitPC w bankSize R hr₀ p_B phIdx) L.abortPC p₀ hPhProg hk hSiteEq
              hFitsQCnt cDisp hDispPCEq
              (by rw [hDataDisp, hFr125 _ hm_nm, hRetQ])
              (by rw [hALQ] at ht125; dsimp only [pairBits] at hWFP; omega)
          rw [eCont, ePRet, eDisp] at hResA
          let c₀' : RAMCfg R.r :=
            { pc := c₀.pc + 1
              data := ⟨Function.update c₀.data.regs outLen pairBits.length,
                writeWords c₀.data.mem (c₀.data.regs outR) (packBits w pairBits)⟩
              time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w pairBits).length
              queries := c₀.queries + 1
              touched := c₀.touched ∪
                Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + (packBits w pairBits).length) }
          have hFit0' : RAMDataFits w c₀'.data :=
            ⟨fun i => by
              by_cases hi : i = outLen
              · subst hi; simpa [c₀', pairBits, Fits] using hFitP
              · simpa [c₀', Function.update_of_ne hi] using hFit0.1 i,
             memFit_writeWords_packBits hFit0.2 _ _⟩
          have hFrAll : ∀ rg : HMReg r_B, rg ∉ hmRPhaseMutRegs →
              (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) → cNext.data.regs rg = c_L.data.regs rg :=
            fun rg hrg hni => by
              simp only [hmRPhaseMutRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
              exact (hFrNext rg hrg.2.2.2.2.2.2.1 (hni outLen)).trans
                (by rw [hDataDisp]
                    exact (hFr125 rg (by simp [hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1,
                      hrg.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.1,
                      hrg.2.2.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.2.1,
                      hrg.2.2.2.2.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.2.2.2.1])).trans
                      (hFrQ rg (by simp [hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.2.2.1])))
          have hInvNext : HMGlobalInv w bankSize Q_L cNext :=
            { hZ := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hZ)
              hO := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hO)
              hW := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hW)
              hBank := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hBank)
              hBankSz := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hBankSz)
              hMemFit := hMemNext ▸ hDataDisp ▸ hInv125.hMemFit
              hTouched := hTcNext ▸ hTcDisp ▸ hInv125.hTouched
              hCap0Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hCap0Fit
              hCap1Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hCap1Fit
              hCap2Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hCap2Fit
              hFuelFit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hFuelFit
              hRem0Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hRem0Fit
              hRem1Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hRem1Fit
              hQSum := by
                rw [hqNext, hqDisp, hFrNext _ hm_ne hm_ne, hFrNext _ hm_ne hm_ne,
                  hFrNext _ hm_ne hm_ne, hDataDisp]
                exact hInv125.hQSum }
          have hRegsNext : ∀ i : Fin R.r, cNext.data.regs (fR (embHM hr₀ i)) = c₀'.data.regs i := fun i => by
            by_cases hi : i = outLen
            · subst hi; rw [hOutLenNext, hDataDisp, hOL125]; simp [c₀', pairBits]
            · have hNe : fR (r_A := r_B + 1) (embHM hr₀ i) ≠ fR (embHM hr₀ outLen) := fun hE =>
                hi (embHM_injective hr₀ (Fin.ext (by
                  have hV := congrArg Fin.val hE; simp only [fR, Fin.val_mk] at hV; omega)))
              rw [hFrNext _ hm_ne hNe, hDataDisp, hFr125 _ hm_nm, hFrQ _ hm_nm, hRegs i]
              simp [c₀', Function.update_of_ne hi]
          have hMemNextBk : ∀ a < bankSize, cNext.data.mem (hmBankBase w + a) = c₀'.data.mem a := fun a ha => by
            rw [hMemNext, hDataDisp, hMemBk125 (hmBankBase w + a) (by unfold hmBankBase; omega), hAOutEq]
            dsimp only [c₀']
            by_cases hIn : c₀.data.regs outR ≤ a ∧ a < c₀.data.regs outR + (packBits w pairBits).length
            · dsimp only [pairBits] at hIn ⊢
              rw [writeWords_at_in _ _ _ _ (by omega) (by omega), writeWords_at_in _ _ _ _ hIn.1 hIn.2]
              congr 1; omega
            · rw [writeWords_out c_q.data.mem (c₀.data.regs outR + hmBankBase w) (packBits w pairBits)
                  (hmBankBase w + a) (by omega),
                writeWords_out c₀.data.mem (c₀.data.regs outR) (packBits w pairBits) a (by omega), hMemQ]
              exact hMem a ha
          have hMemNext4 : ∀ a, a < 4 * bankSz w ∨ (hmStageBase w ≤ a ∧ a < hmStageBase w + bankSz w) →
              cNext.data.mem a = c_L.data.mem a := fun a ha4 => by
            rw [hMemNext, hDataDisp, hMemBk125 a (by unfold hmStageBase at ha4; omega),
              writeWords_out c_q.data.mem (c_q.data.regs regAOut) (packBits w pairBits) a (by
                rw [hAOutEq]; rcases ha4 with h | h
                · exact Or.inl (by unfold hmBankBase; omega)
                · exact Or.inr (by unfold hmBankBase hmStageBase at *; dsimp only [pairBits] at hWFP ⊢; omega)),
              hMemQ]
          exact ih c₀' cNext hHalts' hFit0' hpcNext hInvNext
            ((hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hStg125))
            ((hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ (hFr125 _ hm_nm).trans ((hFrQ _ hm_nm).trans hPh)))
            hRegsNext hMemNextBk (by dsimp [c₀']; rw [hALQ] at ht125; dsimp only [pairBits] at hWFP ⊢; omega)
            (fun outB c₀E cE hP hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME hM4E hFrE htE =>
              hExit outB c₀E cE hP hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME
                (fun a ha4 => (hM4E a ha4).trans (hMemNext4 a ha4))
                (fun rg hrg hni => (hFrE rg hrg hni).trans (hFrAll rg hrg hni))
                (by dsimp [c₀'] at htE; rw [hALQ] at ht125; dsimp only [pairBits] at hWFP htE ⊢; omega))
            res hResA
      · dsimp only [liftRQuery, unliftRResp] at hRQ
        split_ifs at hRQ with hCap2
        · obtain ⟨c_ab, eRQ, hpcAb, hInvAb, htAb⟩ := hRQ
          obtain ⟨c_end, eAb, _, hQEnd, hTcEnd, _⟩ := hmAbort_exec (spec := MPrimGA ℓ Pt + C)
            (maxTime := maxTime) G hParts.2.2.2.1 c_ab hpcAb hInvAb (by rw [hALQ] at htAb; omega)
          rw [eRQ, eAb]
          intro res hRes
          simp only [supportAnsAt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRes
          subst hRes
          exact hAbort c_end (by rw [hQEnd]; have := hInvAb.hQSum; omega) hTcEnd
        · obtain ⟨cont, eRQ, hCont⟩ := hRQ
          rw [eRQ]
          intro res hRes
          simp only [supportAnsAt, simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hRes
          obtain ⟨a, ha, hResA⟩ := hRes
          simp only [restrictAnsAt, support_map, Set.mem_image] at ha
          obtain ⟨⟨a', hShM⟩, _, rfl⟩ := ha
          have hShC : ShortAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC) (.inr cq) a' :=
            (shortAnsAt_sum_inr_iff primAnsBudget ansC cq a').2
              ((shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) ansC cq a').1 hShM)
          obtain ⟨hFitP, hFitOut, htNext, hOutBk, hHalts'⟩ := hAns a' hShC
          dsimp only at htNext
          let pairBits := BitCodec.encode (⟨.inr cq, a'⟩ : Σ q', (primSpec + C).Range q')
          have hWFP : wordsFor w pairBits.length = (packBits w pairBits).length :=
            (packBits_length hw0 pairBits).symm
          obtain ⟨hOutRPos, hOutHiBk⟩ := outR_bounds_of_ico hw0
            (by intro hE; simp [BitCodec.encode] at hE) hOutBk
          have hAOutEq : c_q.data.regs regAOut = c₀.data.regs outR + hmBankBase w := by
            rw [hAOutQ]; simp only [hOutRPos, ↓reduceIte]
          have hFitP1 : Fits w (pairBits.length + 1) :=
            G.fits_succ_of_wordsFor_le_bank (by dsimp only [pairBits]; omega)
          obtain ⟨c125, eCont, hpc125, hInv125, hStg125, hOL125, _, hMemBk125, ht125, hFr125⟩ :=
            hCont a' hFitP1 (by rw [hAOutEq]; omega)
              (by rw [hAOutEq]; omega)
              (by rw [hALQ]; dsimp only [pairBits] at hWFP; omega)
          obtain ⟨cDisp, ePRet, hpcDisp, hDataDisp, hqDisp, hTcDisp, htDisp⟩ :=
            ki_phaseRet_exec (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime) phIdx hPRetP c125
              hpc125 hInv125.hZ hInv125.hO
              ((hFr125 _ hm_nm).trans ((hFrQ _ hm_nm).trans hPh))
              (by rw [hALQ] at ht125; dsimp only [pairBits] at hWFP; omega)
          have hDispPCEq : cDisp.pc = relocCallDispPC2 (hmPhaseBasePC w bankSize R hr₀ p_B phIdx) p₀ := by
            rw [hpcDisp]; fin_cases phIdx <;> rfl
          obtain ⟨cNext, eDisp, hpcNext, hMemNext, hqNext, hTcNext, htNextL, hOutLenNext, hFrNext⟩ :=
            relocCallDisp2_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime)
              (embHM hr₀) regBank (hmBankBase w) bankSize
              (hmPhaseBasePC w bankSize R hr₀ p_B phIdx) L.rQCallPC
              (hmPhaseExitPC w bankSize R hr₀ p_B phIdx) L.abortPC p₀ hPhProg hk hSiteEq
              hFitsQCnt cDisp hDispPCEq
              (by rw [hDataDisp, hFr125 _ hm_nm, hRetQ])
              (by rw [hALQ] at ht125; dsimp only [pairBits] at hWFP; omega)
          rw [eCont, ePRet, eDisp] at hResA
          let c₀' : RAMCfg R.r :=
            { pc := c₀.pc + 1
              data := ⟨Function.update c₀.data.regs outLen pairBits.length,
                writeWords c₀.data.mem (c₀.data.regs outR) (packBits w pairBits)⟩
              time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w pairBits).length
              queries := c₀.queries + 1
              touched := c₀.touched ∪
                Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + (packBits w pairBits).length) }
          have hFit0' : RAMDataFits w c₀'.data :=
            ⟨fun i => by
              by_cases hi : i = outLen
              · subst hi; simpa [c₀', pairBits, Fits] using hFitP
              · simpa [c₀', Function.update_of_ne hi] using hFit0.1 i,
             memFit_writeWords_packBits hFit0.2 _ _⟩
          have hFrAll : ∀ rg : HMReg r_B, rg ∉ hmRPhaseMutRegs →
              (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) → cNext.data.regs rg = c_L.data.regs rg :=
            fun rg hrg hni => by
              simp only [hmRPhaseMutRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
              exact (hFrNext rg hrg.2.2.2.2.2.2.1 (hni outLen)).trans
                (by rw [hDataDisp]
                    exact (hFr125 rg (by simp [hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1,
                      hrg.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.1,
                      hrg.2.2.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.2.1,
                      hrg.2.2.2.2.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.2.2.2.2])).trans
                      (hFrQ rg (by simp [hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.2.2.1])))
          have hInvNext : HMGlobalInv w bankSize Q_L cNext :=
            { hZ := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hZ)
              hO := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hO)
              hW := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hW)
              hBank := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hBank)
              hBankSz := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hBankSz)
              hMemFit := hMemNext ▸ hDataDisp ▸ hInv125.hMemFit
              hTouched := hTcNext ▸ hTcDisp ▸ hInv125.hTouched
              hCap0Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hCap0Fit
              hCap1Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hCap1Fit
              hCap2Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hCap2Fit
              hFuelFit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hFuelFit
              hRem0Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hRem0Fit
              hRem1Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hRem1Fit
              hQSum := by
                rw [hqNext, hqDisp, hFrNext _ hm_ne hm_ne, hFrNext _ hm_ne hm_ne,
                  hFrNext _ hm_ne hm_ne, hDataDisp]
                exact hInv125.hQSum }
          have hRegsNext : ∀ i : Fin R.r, cNext.data.regs (fR (embHM hr₀ i)) = c₀'.data.regs i := fun i => by
            by_cases hi : i = outLen
            · subst hi; rw [hOutLenNext, hDataDisp, hOL125]; simp [c₀', pairBits]
            · have hNe : fR (r_A := r_B + 1) (embHM hr₀ i) ≠ fR (embHM hr₀ outLen) := fun hE =>
                hi (embHM_injective hr₀ (Fin.ext (by
                  have hV := congrArg Fin.val hE; simp only [fR, Fin.val_mk] at hV; omega)))
              rw [hFrNext _ hm_ne hNe, hDataDisp, hFr125 _ hm_nm, hFrQ _ hm_nm, hRegs i]
              simp [c₀', Function.update_of_ne hi]
          have hMemNextBk : ∀ a < bankSize, cNext.data.mem (hmBankBase w + a) = c₀'.data.mem a := fun a ha => by
            rw [hMemNext, hDataDisp, hMemBk125 (hmBankBase w + a) (by unfold hmBankBase; omega), hAOutEq]
            dsimp only [c₀']
            by_cases hIn : c₀.data.regs outR ≤ a ∧ a < c₀.data.regs outR + (packBits w pairBits).length
            · dsimp only [pairBits] at hIn ⊢
              rw [writeWords_at_in _ _ _ _ (by omega) (by omega), writeWords_at_in _ _ _ _ hIn.1 hIn.2]
              congr 1; omega
            · rw [writeWords_out c_q.data.mem (c₀.data.regs outR + hmBankBase w) (packBits w pairBits)
                  (hmBankBase w + a) (by omega),
                writeWords_out c₀.data.mem (c₀.data.regs outR) (packBits w pairBits) a (by omega), hMemQ]
              exact hMem a ha
          have hMemNext4 : ∀ a, a < 4 * bankSz w ∨ (hmStageBase w ≤ a ∧ a < hmStageBase w + bankSz w) →
              cNext.data.mem a = c_L.data.mem a := fun a ha4 => by
            rw [hMemNext, hDataDisp, hMemBk125 a (by unfold hmStageBase at ha4; omega),
              writeWords_out c_q.data.mem (c_q.data.regs regAOut) (packBits w pairBits) a (by
                rw [hAOutEq]; rcases ha4 with h | h
                · exact Or.inl (by unfold hmBankBase; omega)
                · exact Or.inr (by unfold hmBankBase hmStageBase at *; dsimp only [pairBits] at hWFP ⊢; omega)),
              hMemQ]
          exact ih c₀' cNext hHalts' hFit0' hpcNext hInvNext
            ((hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hStg125))
            ((hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ (hFr125 _ hm_nm).trans ((hFrQ _ hm_nm).trans hPh)))
            hRegsNext hMemNextBk (by dsimp [c₀']; rw [hALQ] at ht125; dsimp only [pairBits] at hWFP ⊢; omega)
            (fun outB c₀E cE hP hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME hM4E hFrE htE =>
              hExit outB c₀E cE hP hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME
                (fun a ha4 => (hM4E a ha4).trans (hMemNext4 a ha4))
                (fun rg hrg hni => (hFrE rg hrg hni).trans (hFrAll rg hrg hni))
                (by dsimp [c₀'] at htE; rw [hALQ] at ht125; dsimp only [pairBits] at hWFP htE ⊢; omega))
            res hResA

/-- **Exact honest-oracle simulation of any relocated `R`-phase (`hmRPhase_obs`)**:
under `IsQueryBoundP` caps on `regCap0`, `regCap1`, `regCap2`, the linked phase never aborts
and matches `embedChalHndl ℓ Pt C (ramRunWithin ...) >>= contM` identically under
`restrictHonest (MPrimChalHonest ℓ Pt C ansC honestChal MP)`. -/
theorem hmRPhase_obs {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {ιC : Type} {C : OracleSpec ιC}
    [BitCodec C.Domain] [BitCodec (Σ q : C.Domain, C.Range q)]
    {r_B w bankSize inWords n_ki maxAns nIO Q_L qPrimR cAdvK qChalR qFuel cnt0 cnt1 maxTime : ℕ}
    {T₀ Q₀ Sp₀ : ℕ} {ansC : C.Domain → ℕ}
    {honestChal : (q : (primSpec + C).Domain) → (primSpec + C).Range q → Prop}
    (MP : ModelPrimBundle ℓ Pt)
    {R : OracleRAMTransducer} {hr₀ : R.r ≤ 20} {p_B : RAMProgram r_B}
    (G : HMGeom w bankSize inWords n_ki maxAns nIO Q_L)
    (phIdx : Fin 3)
    (hQCnt : (advQuerySitesAux 0 (hmPhaseProg R phIdx)).length ≤ 256)
    (post₀ : List Bool → RAMSnapshot R.r → Prop)
    {α : Type} (fOut : Option (List Bool × HMCfg r_B) → α)
    (contM : List Bool → RAMCfg R.r → OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) α)
    (dfltM : OracleComp (unifSpec + (MPrimGA ℓ Pt + C)) α) :
    let p := hndlMPrim1Prog w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1 R hr₀ p_B
    let p₀ := hmPhaseProg R phIdx
    let H := MPrimChalHonest ℓ Pt C ansC honestChal MP
    ∀ (fuel : ℕ) (c₀ : RAMCfg R.r) (c_L : HMCfg r_B),
      ramRunHaltsAt (primSpec + C) w p₀ T₀ Q₀ Sp₀
        (ansBudgetSum primAnsBudget ansC) (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀ →
      RAMDataFits w c₀.data →
      c_L.pc = hmPhaseBasePC w bankSize R hr₀ p_B phIdx + callOff2 p₀ c₀.pc →
      HMGlobalInv w bankSize Q_L c_L →
      c_L.data.regs regStage = hmStageBase w →
      c_L.data.regs regKiSavePh = phIdx.val →
      (∀ i : Fin R.r, c_L.data.regs (fR (embHM hr₀ i)) = c₀.data.regs i) →
      (∀ a < bankSize, c_L.data.mem (hmBankBase w + a) = c₀.data.mem a) →
      c_L.time + (12 * (T₀ - c₀.time) + 96 * (Q₀ - c₀.queries) + 16) ≤ maxTime →
      let rhs := simulateQ (restrictHonest H)
        (simulateQ (embedChalHndl ℓ Pt C) (ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ fuel c₀) >>=
          fun res => match res with | some (outBits, c₀') => contM outBits c₀' | none => dfltM)
      IsQueryBoundP rhs (fun q => q matches .inr (.inl (.inl _))) (c_L.data.regs regCap0) →
      IsQueryBoundP rhs (fun q => q matches .inr (.inl (.inr _))) (c_L.data.regs regCap1) →
      IsQueryBoundP rhs (fun q => q matches .inr (.inr _)) (c_L.data.regs regCap2) →
      (∀ (outBits : List Bool) (c₀' : RAMCfg R.r) (c_exit : HMCfg r_B),
        post₀ outBits ⟨c₀'.data, c₀'.touched⟩ →
        some (outBits, c₀') ∈ support (simulateQ (restrictHonest H)
          (simulateQ (embedChalHndl ℓ Pt C) (ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ fuel c₀))) →
        RAMDataFits w c₀'.data →
        c_exit.pc = hmPhaseExitPC w bankSize R hr₀ p_B phIdx →
        HMGlobalInv w bankSize Q_L c_exit →
        c_exit.data.regs regStage = hmStageBase w →
        c_exit.data.regs regKiSavePh = phIdx.val →
        hmBankBase w ≤ c_exit.data.regs regAPtr →
        c_exit.data.regs regAPtr + wordsFor w (c_exit.data.regs regALen) ≤ hmBankBase w + bankSize →
        unpackWords w c_exit.data.mem (c_exit.data.regs regAPtr) (c_exit.data.regs regALen) = outBits →
        (∀ i : Fin R.r, c_exit.data.regs (fR (embHM hr₀ i)) = c₀'.data.regs i) →
        (∀ a < bankSize, c_exit.data.mem (hmBankBase w + a) = c₀'.data.mem a) →
        (∀ a, a < 4 * bankSz w ∨ (hmStageBase w ≤ a ∧ a < hmStageBase w + bankSz w) →
          c_exit.data.mem a = c_L.data.mem a) →
        (∀ rg : HMReg r_B, rg ∉ hmRPhaseMutRegs → (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) →
          c_exit.data.regs rg = c_L.data.regs rg) →
        c_exit.time ≤ c_L.time + (12 * (T₀ - c₀.time) + 96 * (Q₀ - c₀.queries) + 16) →
        IsQueryBoundP (simulateQ (restrictHonest H) (contM outBits c₀'))
          (fun q => q matches .inr (.inl (.inl _))) (c_exit.data.regs regCap0) →
        IsQueryBoundP (simulateQ (restrictHonest H) (contM outBits c₀'))
          (fun q => q matches .inr (.inl (.inr _))) (c_exit.data.regs regCap1) →
        IsQueryBoundP (simulateQ (restrictHonest H) (contM outBits c₀'))
          (fun q => q matches .inr (.inr _)) (c_exit.data.regs regCap2) →
        fOut <$> simulateQ (restrictHonest H) (ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_exit) =
          simulateQ (restrictHonest H) (contM outBits c₀')) →
      fOut <$> simulateQ (restrictHonest H) (ramExec (spec := MPrimGA ℓ Pt + C) w p maxTime c_L) =
        rhs := by
  intro p p₀ H fuel
  let L : HndlMPrim1Layout r_B w bankSize R hr₀ p_B := {}
  have hParts := hndlMPrim1Prog_parts w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B
  have hPhProg := hmPhase_progAt w bankSize inWords maxAns qPrimR cAdvK qChalR qFuel cnt0 cnt1
    R hr₀ p_B phIdx
  have hPRetP := hParts.2.2.2.2.2.2.1
  have hw0 := G.hw0; have hBP := G.bankPos; have hBkLt := G.hBankLt; have hPow := G.pow16
  have h264 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) G.hw.1
  have hDispFuel : advDispFuel (advQuerySitesAux 0 p₀).length ≤ 9 :=
    advDispFuel_le_of_lt_pow (w := 9) (by decide) (by dsimp only [p₀]; omega)
  have hFitsQCnt : Fits w (advQuerySitesAux 0 p₀).length :=
    G.fits_of_lt8 (by dsimp only [p₀]; omega)
  induction fuel with
  | zero => intro _ _ hHalts; exact False.elim hHalts
  | succ fuel ih =>
    intro c₀ c_L hHalts hFit0 hpcL hInv hStg hPh hRegs hMem hTime rhs hQB0 hQB1 hQB2 hExit
    dsimp only [rhs] at hQB0 hQB1 hQB2 ⊢
    have hCls := relocCall2_step_classify (primSpec + C) (MPrimGA ℓ Pt + C)
      (embHM hr₀) (embHM_injective hr₀) (bankReg := regBank) (bankBase := hmBankBase w)
      (bankSize := bankSize) (maxTime_L := maxTime)
      (basePC := hmPhaseBasePC w bankSize R hr₀ p_B phIdx)
      (qCallPC := L.rQCallPC) (exitPC := hmPhaseExitPC w bankSize R hr₀ p_B phIdx)
      (faultPC := L.abortPC) hw0 (by unfold hmBankBase; omega)
      (G.fits_of_lt8 (by unfold hmBankBase; omega)) (G.fits_of_lt8 (by omega))
      hPhProg hHalts hpcL hInv.hZ hRegs hMem hInv.hBank
    cases hCls with
    | detStep c₀' hStep hHalts' ht0' hq0' hExec =>
      have hFit0' : RAMDataFits w c₀'.data :=
        (ramDataFits_ramStepWithin hFit0 (by rw [hStep]; simp)).1 c₀' rfl
      have hT0Lt : c₀.time < T₀ := by
        cases fuel with
        | zero => exact False.elim hHalts'
        | succ _ => have := hHalts'.1; omega
      obtain ⟨c_L', eL, hpc', hRegs', hFr', hMem', hMemOut', htL', hqL', hTc'⟩ := hExec (by omega)
      have hFrMut : ∀ rg, rg ∉ hmRPhaseMutRegs → (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) →
          c_L'.data.regs rg = c_L.data.regs rg := fun rg hrg hni =>
        hFr' rg (by intro hEq; subst hEq; exact hrg (by simp [hmRPhaseMutRegs])) hni
      have hInv' : HMGlobalInv w bankSize Q_L c_L' :=
        { hZ := (hFr' _ hm_ne hm_ne_emb).trans hInv.hZ
          hO := (hFr' _ hm_ne hm_ne_emb).trans hInv.hO
          hW := (hFr' _ hm_ne hm_ne_emb).trans hInv.hW
          hBank := (hFr' _ hm_ne hm_ne_emb).trans hInv.hBank
          hBankSz := (hFr' _ hm_ne hm_ne_emb).trans hInv.hBankSz
          hMemFit := fun a ha => by
            by_cases hIn : hmBankBase w ≤ a ∧ a < hmBankBase w + bankSize
            · have hEq : a = hmBankBase w + (a - hmBankBase w) := by omega
              rw [hEq, hMem' (a - hmBankBase w) (by omega)]; exact hFit0'.2 _
            · rw [hMemOut' a (by omega)]; exact hInv.hMemFit a ha
          hTouched := fun a ha => by
            rcases Finset.mem_union.1 (hTc' ha) with ha0 | haBk
            · exact hInv.hTouched a ha0
            · rw [Finset.mem_Ico] at haBk; unfold hmBankBase at haBk; omega
          hCap0Fit := by rw [hFr' _ hm_ne hm_ne_emb]; exact hInv.hCap0Fit
          hCap1Fit := by rw [hFr' _ hm_ne hm_ne_emb]; exact hInv.hCap1Fit
          hCap2Fit := by rw [hFr' _ hm_ne hm_ne_emb]; exact hInv.hCap2Fit
          hFuelFit := by rw [hFr' _ hm_ne hm_ne_emb]; exact hInv.hFuelFit
          hRem0Fit := by rw [hFr' _ hm_ne hm_ne_emb]; exact hInv.hRem0Fit
          hRem1Fit := by rw [hFr' _ hm_ne hm_ne_emb]; exact hInv.hRem1Fit
          hQSum := by
            rw [hqL', hFr' _ hm_ne hm_ne_emb, hFr' _ hm_ne hm_ne_emb,
              hFr' _ hm_ne hm_ne_emb]
            exact hInv.hQSum }
      have hRunEq : ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ (fuel + 1) c₀ =
          ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ fuel c₀' := by
        rw [ramRunWithin, hStep]; simp
      rw [eL, hRunEq]
      rw [hRunEq] at hQB0 hQB1 hQB2
      have htStepI : c_L'.time + (12 * (T₀ - c₀'.time) + 96 * (Q₀ - c₀'.queries) + 16) ≤ maxTime := by
        rw [hq0']; omega
      exact ih c₀' c_L' hHalts' hFit0' hpc' hInv'
        ((hFr' _ hm_ne hm_ne_emb).trans hStg)
        ((hFr' _ hm_ne hm_ne_emb).trans hPh)
        hRegs' hMem' htStepI
        (by rw [hFr' _ hm_ne hm_ne_emb]; exact hQB0)
        (by rw [hFr' _ hm_ne hm_ne_emb]; exact hQB1)
        (by rw [hFr' _ hm_ne hm_ne_emb]; exact hQB2)
        (fun outB c₀E cE hP hMemS hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME hM4E hFrE htE =>
          hExit outB c₀E cE hP (hRunEq ▸ hMemS) hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME
            (fun a ha4 => (hM4E a ha4).trans (hMemOut' a (by
              rcases ha4 with h | h
              · exact Or.inl (by unfold hmBankBase; omega)
              · exact Or.inr (by unfold hmBankBase hmStageBase at *; omega))))
            (fun rg hrg hni => (hFrE rg hrg hni).trans (hFrMut rg hrg hni))
            (by
              have hT : T₀ - c₀'.time + 1 = T₀ - c₀.time := by clear * - ht0' hT0Lt; omega
              have hQ : Q₀ - c₀'.queries = Q₀ - c₀.queries := congrArg (Q₀ - ·) hq0'
              rw [hQ] at htE
              linarith))
    | randStep d s c₀_next _ htLe hStep hHalts' hNextProps hExec =>
      obtain ⟨c_L_next, eL, hNextL⟩ := hExec (by omega)
      have hRunEq : ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ (fuel + 1) c₀ =
          ((liftM (OracleSpec.query (spec := unifSpec + (primSpec + C)) (.inl (c₀.data.regs s))) :
              OracleComp (unifSpec + (primSpec + C)) (Fin (c₀.data.regs s + 1))) >>=
            fun v => ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ fuel (c₀_next v)) := by
        rw [ramRunWithin, hStep]; simp
      have hRhsEq : simulateQ (restrictHonest H)
          (simulateQ (embedChalHndl ℓ Pt C) (ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ (fuel + 1) c₀) >>=
            fun res => match res with | some (outBits, c₀') => contM outBits c₀' | none => dfltM) =
          ((liftM (OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + C) H) (.inl (c₀.data.regs s))) :
              OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt + C) H) (Fin (c₀.data.regs s + 1))) >>= fun v =>
            simulateQ (restrictHonest H)
              (simulateQ (embedChalHndl ℓ Pt C) (ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ fuel (c₀_next v)) >>=
                fun res => match res with | some (outBits, c₀') => contM outBits c₀' | none => dfltM)) := by
        rw [hRunEq]
        simp only [embedChalHndl, simulateQ_bind, simulateQ_spec_query, restrictHonest, bind_assoc]
      rw [hRhsEq] at hQB0 hQB1 hQB2 ⊢
      rw [eL, simulateQ_bind, simulateQ_spec_query, map_bind]
      simp only [restrictHonest]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
      have hFit0' : RAMDataFits w (c₀_next v).data := by
        have hMemV : RAMStep.next (c₀_next v) ∈
            support (ramStepWithin (spec := primSpec + C) w RAMMacros.none T₀ p₀ c₀) := by
          rw [hStep, mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
        exact (ramDataFits_ramStepWithin hFit0 hMemV).1 _ rfl
      obtain ⟨hpc', hRegs', hFr', hMem', htL', hqL', hTc'⟩ := hNextL v
      obtain ⟨ht0', hq0', hM0'⟩ := hNextProps v
      have hInv' : HMGlobalInv w bankSize Q_L (c_L_next v) :=
        { hZ := (hFr' _ (fun _ => hm_ne)).trans hInv.hZ
          hO := (hFr' _ (fun _ => hm_ne)).trans hInv.hO
          hW := (hFr' _ (fun _ => hm_ne)).trans hInv.hW
          hBank := (hFr' _ (fun _ => hm_ne)).trans hInv.hBank
          hBankSz := (hFr' _ (fun _ => hm_ne)).trans hInv.hBankSz
          hMemFit := hMem' ▸ hInv.hMemFit
          hTouched := hTc' ▸ hInv.hTouched
          hCap0Fit := by rw [hFr' _ (fun _ => hm_ne)]; exact hInv.hCap0Fit
          hCap1Fit := by rw [hFr' _ (fun _ => hm_ne)]; exact hInv.hCap1Fit
          hCap2Fit := by rw [hFr' _ (fun _ => hm_ne)]; exact hInv.hCap2Fit
          hFuelFit := by rw [hFr' _ hm_ne_emb]; exact hInv.hFuelFit
          hRem0Fit := by rw [hFr' _ hm_ne_emb]; exact hInv.hRem0Fit
          hRem1Fit := by rw [hFr' _ hm_ne_emb]; exact hInv.hRem1Fit
          hQSum := by
            rw [hqL', hFr' _ hm_ne_emb, hFr' _ hm_ne_emb, hFr' _ hm_ne_emb]
            exact hInv.hQSum }
      have hQ0v := ((isQueryBoundP_query_bind_iff ..).1 hQB0).2 v
      have hQ1v := ((isQueryBoundP_query_bind_iff ..).1 hQB1).2 v
      have hQ2v := ((isQueryBoundP_query_bind_iff ..).1 hQB2).2 v
      exact ih (c₀_next v) (c_L_next v) (hHalts' v) hFit0' hpc' hInv'
        ((hFr' _ hm_ne_emb).trans hStg) ((hFr' _ hm_ne_emb).trans hPh)
        hRegs' (fun a ha => by rw [hMem', hM0']; exact hMem a ha) (by omega)
        (by rw [hFr' _ (fun _ => hm_ne)]; exact hQ0v)
        (by rw [hFr' _ (fun _ => hm_ne)]; exact hQ1v)
        (by rw [hFr' _ (fun _ => hm_ne)]; exact hQ2v)
        (fun outB c₀E cE hP hMemS hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME hM4E hFrE htE =>
          hExit outB c₀E cE hP (by
              rw [hRunEq, simulateQ_bind, simulateQ_spec_query, simulateQ_bind, mem_support_bind_iff]
              exact ⟨v, by simp [embedChalHndl, restrictHonest], hMemS⟩)
            hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME
            (fun a ha4 => (hM4E a ha4).trans (by rw [hMem']))
            (fun rg hrg hni => (hFrE rg hrg hni).trans (hFr' rg hni)) (by omega))
    | haltSite ptr len outBits c₀' hpH hStep _ _ _ _ hPost hExec =>
      have hFit0' : RAMDataFits w c₀'.data :=
        (ramDataFits_ramStepWithin hFit0 (by rw [hStep]; simp)).2 outBits c₀' rfl
      have hDataEq : c₀'.data = c₀.data := halt_stepWithin_data_eq hpH hStep
      obtain ⟨c_ex, eEx, hpcEx, hMemEx, hqEx, hTcEx, htEx, hALEx, hPLo, hPHi, hUnpEx, hFrEx⟩ :=
        hExec (by omega)
      have hInvEx : HMGlobalInv w bankSize Q_L c_ex :=
        { hZ := (hFrEx _ hm_nm).trans hInv.hZ
          hO := (hFrEx _ hm_nm).trans hInv.hO
          hW := (hFrEx _ hm_nm).trans hInv.hW
          hBank := (hFrEx _ hm_nm).trans hInv.hBank
          hBankSz := (hFrEx _ hm_nm).trans hInv.hBankSz
          hMemFit := hMemEx ▸ hInv.hMemFit
          hTouched := hTcEx ▸ hInv.hTouched
          hCap0Fit := by rw [hFrEx _ hm_nm]; exact hInv.hCap0Fit
          hCap1Fit := by rw [hFrEx _ hm_nm]; exact hInv.hCap1Fit
          hCap2Fit := by rw [hFrEx _ hm_nm]; exact hInv.hCap2Fit
          hFuelFit := by rw [hFrEx _ hm_nm]; exact hInv.hFuelFit
          hRem0Fit := by rw [hFrEx _ hm_nm]; exact hInv.hRem0Fit
          hRem1Fit := by rw [hFrEx _ hm_nm]; exact hInv.hRem1Fit
          hQSum := by rw [hqEx, hFrEx _ hm_nm, hFrEx _ hm_nm, hFrEx _ hm_nm]; exact hInv.hQSum }
      have hRunEq : ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ (fuel + 1) c₀ =
          pure (some (outBits, c₀')) := by
        rw [ramRunWithin, hStep]; simp
      rw [hRunEq, simulateQ_pure, pure_bind] at hQB0 hQB1 hQB2 ⊢
      rw [eEx]
      exact hExit outBits c₀' c_ex hPost (by simp [hRunEq]) hFit0' hpcEx hInvEx
        ((hFrEx _ hm_nm).trans hStg) ((hFrEx _ hm_nm).trans hPh)
        hPLo hPHi hUnpEx
        (fun i => (hFrEx _ hm_nm).trans (by rw [hDataEq]; exact hRegs i))
        (fun a ha => by rw [hMemEx, hDataEq]; exact hMem a ha)
        (fun a _ => by rw [hMemEx])
        (fun rg hrg _ => hFrEx rg (by
          simp only [hmRPhaseMutRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg ⊢
          exact ⟨hrg.1, hrg.2.1⟩))
        (by omega)
        (by rw [hFrEx _ hm_nm]; exact hQB0)
        (by rw [hFrEx _ hm_nm]; exact hQB1)
        (by rw [hFrEx _ hm_nm]; exact hQB2)
    | querySite ptr len outR outLen k gq rem hpQ hSite hQ1 hPreT hFitQ _ hDec hAns hQStub =>
      obtain ⟨hk, hSiteEq⟩ := hSite
      have hFitK : Fits w k := G.fits_of_lt8 (by omega)
      obtain ⟨c_q, eQStub, hpcQ, hMemQ, hqQ, hTcQ, htQ, hALQ, hPLoQ, hPHiQ, hUnpQ, hAOutQ, hRetQ, hFrQ⟩ :=
        hQStub hFitK (by omega)
      have hInvQ : HMGlobalInv w bankSize Q_L c_q :=
        { hZ := (hFrQ _ hm_nm).trans hInv.hZ
          hO := (hFrQ _ hm_nm).trans hInv.hO
          hW := (hFrQ _ hm_nm).trans hInv.hW
          hBank := (hFrQ _ hm_nm).trans hInv.hBank
          hBankSz := (hFrQ _ hm_nm).trans hInv.hBankSz
          hMemFit := hMemQ ▸ hInv.hMemFit
          hTouched := hTcQ ▸ hInv.hTouched
          hCap0Fit := by rw [hFrQ _ hm_nm]; exact hInv.hCap0Fit
          hCap1Fit := by rw [hFrQ _ hm_nm]; exact hInv.hCap1Fit
          hCap2Fit := by rw [hFrQ _ hm_nm]; exact hInv.hCap2Fit
          hFuelFit := by rw [hFrQ _ hm_nm]; exact hInv.hFuelFit
          hRem0Fit := by rw [hFrQ _ hm_nm]; exact hInv.hRem0Fit
          hRem1Fit := by rw [hFrQ _ hm_nm]; exact hInv.hRem1Fit
          hQSum := by rw [hqQ, hFrQ _ hm_nm, hFrQ _ hm_nm, hFrQ _ hm_nm]; exact hInv.hQSum }
      have hStgQ : c_q.data.regs regStage = hmStageBase w := (hFrQ _ hm_nm).trans hStg
      have hRQ := hmRQueryHandler_exec (ℓ := ℓ) (Pt := Pt) (C := C)
        (qPrimR := qPrimR) (cAdvK := cAdvK) (qChalR := qChalR) (qFuel := qFuel)
        (cnt0 := cnt0) (cnt1 := cnt1) (maxTime := maxTime) (R := R) (hr₀ := hr₀) (p_B := p_B)
        G c_q gq rem hpcQ hInvQ hStgQ hPLoQ hPHiQ (by rw [hUnpQ]; exact hDec) (by rw [hALQ]; omega)
      have hQStep := hm_ramStepWithin_query_eq (G := primSpec + C) hpQ hPreT hFitQ hDec
      have hRunQ : ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ (fuel + 1) c₀ =
          ((OracleSpec.query (spec := unifSpec + (primSpec + C)) (.inr gq) :
              OracleComp (unifSpec + (primSpec + C)) ((primSpec + C).Range gq)) >>= fun a =>
            let b := BitCodec.encode (⟨gq, a⟩ : Σ q', (primSpec + C).Range q')
            let wL := packBits w b
            let c₀' : RAMCfg R.r :=
              { pc := c₀.pc + 1
                data := ⟨Function.update c₀.data.regs outLen b.length,
                  writeWords c₀.data.mem (c₀.data.regs outR) wL⟩
                time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + wL.length
                queries := c₀.queries + 1
                touched := c₀.touched ∪
                  Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                  Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + wL.length) }
            if Fits w b.length ∧ Fits w (c₀.data.regs outR + wL.length) then
              if c₀'.time ≤ T₀ then
                ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ fuel c₀'
              else pure none
            else pure none) := by
        rw [ramRunWithin, hQStep, bind_assoc]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => ?_
        dsimp only
        split_ifs <;> simp
      rw [eQStub]
      rcases gq with pq | cq
      · have hRhsQ : simulateQ (restrictHonest H)
            (simulateQ (embedChalHndl ℓ Pt C) (ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ (fuel + 1) c₀) >>=
              fun res => match res with | some (outBits, c₀') => contM outBits c₀' | none => dfltM) =
            ((OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + C) H) (.inr (.inl (.inl pq))) :
                OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt + C) H) { a // H (.inl (.inl pq)) a }) >>= fun ⟨a, _⟩ =>
              let b := BitCodec.encode (⟨.inl pq, a⟩ : Σ q', (primSpec + C).Range q')
              let wL := packBits w b
              let c₀' : RAMCfg R.r :=
                { pc := c₀.pc + 1
                  data := ⟨Function.update c₀.data.regs outLen b.length,
                    writeWords c₀.data.mem (c₀.data.regs outR) wL⟩
                  time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + wL.length
                  queries := c₀.queries + 1
                  touched := c₀.touched ∪
                    Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                    Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + wL.length) }
              simulateQ (restrictHonest H)
                (simulateQ (embedChalHndl ℓ Pt C)
                  (if Fits w b.length ∧ Fits w (c₀.data.regs outR + wL.length) then
                    if c₀'.time ≤ T₀ then
                      ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ fuel c₀'
                    else pure none
                  else pure none) >>=
                  fun res => match res with | some (outBits, c₀') => contM outBits c₀' | none => dfltM)) := by
          rw [hRunQ]
          simp only [embedChalHndl, simulateQ_bind, simulateQ_spec_query, restrictHonest,
            map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
          congr 1
        rw [hRhsQ] at hQB0 hQB1 hQB2 ⊢
        have hCap0Pos : 0 < c_L.data.regs regCap0 := by
          have h1 := ((isQueryBoundP_query_bind_iff ..).1 hQB0).1
          exact h1.resolve_left (by simp)
        have hCap0QNe : c_q.data.regs regCap0 ≠ 0 := by rw [hFrQ _ hm_nm]; omega
        dsimp only [liftRQuery, unliftRResp] at hRQ; simp only [hCap0QNe, ↓reduceIte] at hRQ
        obtain ⟨cont, eRQ, hCont⟩ := hRQ
        rw [eRQ, simulateQ_bind, simulateQ_spec_query, map_bind]
        simp only [restrictHonest, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨a', ha'⟩ _ => ?_
        have hShM := mprimChalHonest_shortAnsAt (.inl (.inl pq)) a' ha'
        have hShP : ShortAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC) (.inl pq) a' := by
          rw [shortAnsAt_sum_inl_iff]
          have hM := (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) ansC (.inl pq) a').1 hShM
          dsimp only [MPrimGA, mprimAnsBudget] at hM
          exact (shortAnsAt_sum_inl_iff (W₁ := primSpec) (W₂ := sessPrimSpec ℓ Pt)
            primAnsBudget (CryptoVerification.E2E.Abstract.sessPrimAnsBudget ℓ) pq a').1 hM
        obtain ⟨hFitP, hFitOut, htNext, hOutBk, hHalts'⟩ := hAns a' hShP
        dsimp only at htNext
        let pairBits := BitCodec.encode (⟨.inl pq, a'⟩ : Σ q', (primSpec + C).Range q')
        have hWFP : wordsFor w pairBits.length = (packBits w pairBits).length :=
          (packBits_length hw0 pairBits).symm
        obtain ⟨hOutRPos, hOutHiBk⟩ := outR_bounds_of_ico hw0
          (by intro hE; simp [BitCodec.encode] at hE) hOutBk
        have hAOutEq : c_q.data.regs regAOut = c₀.data.regs outR + hmBankBase w := by
          rw [hAOutQ]; simp only [hOutRPos, ↓reduceIte]
        have hFitP1 : Fits w (pairBits.length + 1) := G.fits_succ_of_wordsFor_le_bank (by dsimp only [pairBits]; omega)
        obtain ⟨c125, eCont, hpc125, hInv125, hStg125, hOL125, hCap125, hMemBk125, ht125, hFr125⟩ :=
          hCont a' hFitP1 (by rw [hAOutEq]; omega)
            (by rw [hAOutEq]; omega)
            (by rw [hALQ]; dsimp only [pairBits] at hWFP; omega)
        obtain ⟨cDisp, ePRet, hpcDisp, hDataDisp, hqDisp, hTcDisp, htDisp⟩ :=
          ki_phaseRet_exec (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime) phIdx hPRetP c125
            hpc125 hInv125.hZ hInv125.hO
            ((hFr125 _ hm_nm).trans ((hFrQ _ hm_nm).trans hPh))
            (by rw [hALQ] at ht125; dsimp only [pairBits] at hWFP; omega)
        have hDispPCEq : cDisp.pc = relocCallDispPC2 (hmPhaseBasePC w bankSize R hr₀ p_B phIdx) p₀ := by
          rw [hpcDisp]; fin_cases phIdx <;> rfl
        obtain ⟨cNext, eDisp, hpcNext, hMemNext, hqNext, hTcNext, htNextL, hOutLenNext, hFrNext⟩ :=
          relocCallDisp2_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime)
            (embHM hr₀) regBank (hmBankBase w) bankSize
            (hmPhaseBasePC w bankSize R hr₀ p_B phIdx) L.rQCallPC
            (hmPhaseExitPC w bankSize R hr₀ p_B phIdx) L.abortPC p₀ hPhProg hk hSiteEq
            hFitsQCnt cDisp hDispPCEq
            (by rw [hDataDisp, hFr125 _ hm_nm, hRetQ])
            (by rw [hALQ] at ht125; dsimp only [pairBits] at hWFP; omega)
        rw [eCont, ePRet, eDisp]
        have hQ0a := ((isQueryBoundP_query_bind_iff ..).1 hQB0).2 ⟨a', ha'⟩
        have hQ1a := ((isQueryBoundP_query_bind_iff ..).1 hQB1).2 ⟨a', ha'⟩
        have hQ2a := ((isQueryBoundP_query_bind_iff ..).1 hQB2).2 ⟨a', ha'⟩
        simp only [hFitP, hFitOut, and_self, ↓reduceIte, htNext] at hQ0a hQ1a hQ2a ⊢
        let c₀' : RAMCfg R.r :=
          { pc := c₀.pc + 1
            data := ⟨Function.update c₀.data.regs outLen pairBits.length,
              writeWords c₀.data.mem (c₀.data.regs outR) (packBits w pairBits)⟩
            time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w pairBits).length
            queries := c₀.queries + 1
            touched := c₀.touched ∪
              Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
              Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + (packBits w pairBits).length) }
        have hFit0' : RAMDataFits w c₀'.data :=
          ⟨fun i => by
            by_cases hi : i = outLen
            · subst hi; simpa [c₀', pairBits, Fits] using hFitP
            · simpa [c₀', Function.update_of_ne hi] using hFit0.1 i,
           memFit_writeWords_packBits hFit0.2 _ _⟩
        have hFrAll : ∀ rg : HMReg r_B, rg ∉ hmRPhaseMutRegs →
            (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) → cNext.data.regs rg = c_L.data.regs rg :=
          fun rg hrg hni => by
            simp only [hmRPhaseMutRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
            exact (hFrNext rg hrg.2.2.2.2.2.2.1 (hni outLen)).trans
              (by rw [hDataDisp]
                  exact (hFr125 rg (by simp [hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1,
                    hrg.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.1,
                    hrg.2.2.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.2.1,
                    hrg.2.2.2.2.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.2.2.2.1])).trans
                    (hFrQ rg (by simp [hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.2.2.1])))
        have hInvNext : HMGlobalInv w bankSize Q_L cNext :=
          { hZ := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hZ)
            hO := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hO)
            hW := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hW)
            hBank := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hBank)
            hBankSz := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hBankSz)
            hMemFit := hMemNext ▸ hDataDisp ▸ hInv125.hMemFit
            hTouched := hTcNext ▸ hTcDisp ▸ hInv125.hTouched
            hCap0Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hCap0Fit
            hCap1Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hCap1Fit
            hCap2Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hCap2Fit
            hFuelFit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hFuelFit
            hRem0Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hRem0Fit
            hRem1Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hRem1Fit
            hQSum := by
              rw [hqNext, hqDisp, hFrNext _ hm_ne hm_ne, hFrNext _ hm_ne hm_ne,
                hFrNext _ hm_ne hm_ne, hDataDisp]
              exact hInv125.hQSum }
        have hRegsNext : ∀ i : Fin R.r, cNext.data.regs (fR (embHM hr₀ i)) = c₀'.data.regs i := fun i => by
          by_cases hi : i = outLen
          · subst hi; rw [hOutLenNext, hDataDisp, hOL125]; simp [c₀', pairBits]
          · have hNe : fR (r_A := r_B + 1) (embHM hr₀ i) ≠ fR (embHM hr₀ outLen) := fun hE =>
              hi (embHM_injective hr₀ (Fin.ext (by
                have hV := congrArg Fin.val hE; simp only [fR, Fin.val_mk] at hV; omega)))
            rw [hFrNext _ hm_ne hNe, hDataDisp, hFr125 _ hm_nm, hFrQ _ hm_nm, hRegs i]
            simp [c₀', Function.update_of_ne hi]
        have hMemNextBk : ∀ a < bankSize, cNext.data.mem (hmBankBase w + a) = c₀'.data.mem a := fun a ha => by
          rw [hMemNext, hDataDisp, hMemBk125 (hmBankBase w + a) (by unfold hmBankBase; omega), hAOutEq]
          dsimp only [c₀']
          by_cases hIn : c₀.data.regs outR ≤ a ∧ a < c₀.data.regs outR + (packBits w pairBits).length
          · dsimp only [pairBits] at hIn ⊢
            rw [writeWords_at_in _ _ _ _ (by omega) (by omega), writeWords_at_in _ _ _ _ hIn.1 hIn.2]
            congr 1; omega
          · rw [writeWords_out c_q.data.mem (c₀.data.regs outR + hmBankBase w) (packBits w pairBits)
                (hmBankBase w + a) (by omega),
              writeWords_out c₀.data.mem (c₀.data.regs outR) (packBits w pairBits) a (by omega), hMemQ]
            exact hMem a ha
        have hMemNext4 : ∀ a, a < 4 * bankSz w ∨ (hmStageBase w ≤ a ∧ a < hmStageBase w + bankSz w) →
            cNext.data.mem a = c_L.data.mem a := fun a ha4 => by
          rw [hMemNext, hDataDisp, hMemBk125 a (by unfold hmStageBase at ha4; omega),
            writeWords_out c_q.data.mem (c_q.data.regs regAOut) (packBits w pairBits) a (by
              rw [hAOutEq]; rcases ha4 with h | h
              · exact Or.inl (by unfold hmBankBase; omega)
              · exact Or.inr (by unfold hmBankBase hmStageBase at *; dsimp only [pairBits] at hWFP ⊢; omega)),
            hMemQ]
        have hCap0Next : cNext.data.regs regCap0 = c_L.data.regs regCap0 - 1 := by
          rw [hFrNext _ hm_ne hm_ne, hDataDisp, hCap125, hFrQ _ hm_nm]
        have hCap1Next : cNext.data.regs regCap1 = c_L.data.regs regCap1 := by
          rw [hFrNext _ hm_ne hm_ne, hDataDisp, hFr125 _ hm_nm, hFrQ _ hm_nm]
        have hCap2Next : cNext.data.regs regCap2 = c_L.data.regs regCap2 := by
          rw [hFrNext _ hm_ne hm_ne, hDataDisp, hFr125 _ hm_nm, hFrQ _ hm_nm]
        rw [show (simulateQ (restrictHonest H) (ramExec w p maxTime cNext) >>= fun x => pure (fOut x)) =
            fOut <$> simulateQ (restrictHonest H) (ramExec w p maxTime cNext) by
          simp only [map_eq_bind_pure_comp, Function.comp_def]]
        exact ih c₀' cNext hHalts' hFit0' hpcNext hInvNext
          ((hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hStg125))
          ((hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ (hFr125 _ hm_nm).trans ((hFrQ _ hm_nm).trans hPh)))
          hRegsNext hMemNextBk (by dsimp [c₀']; rw [hALQ] at ht125; dsimp only [pairBits] at hWFP ⊢; omega)
          (by rw [hCap0Next]; exact hQ0a) (by rw [hCap1Next]; exact hQ1a) (by rw [hCap2Next]; exact hQ2a)
          (fun outB c₀E cE hP hMemS hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME hM4E hFrE htE =>
            hExit outB c₀E cE hP (by
                rw [hRunQ, simulateQ_bind, simulateQ_spec_query, simulateQ_bind, mem_support_bind_iff]
                refine ⟨a', ?_, by simpa only [hFitP, hFitOut, and_self, ↓reduceIte, htNext] using hMemS⟩
                dsimp only [embedChalHndl]; rw [simulateQ_spec_query]
                dsimp only [restrictHonest]; rw [support_map, Set.mem_image]
                exact ⟨⟨a', ha'⟩, by simp, rfl⟩)
              hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME
              (fun a ha4 => (hM4E a ha4).trans (hMemNext4 a ha4))
              (fun rg hrg hni => (hFrE rg hrg hni).trans (hFrAll rg hrg hni))
              (by dsimp [c₀'] at htE; rw [hALQ] at ht125; dsimp only [pairBits] at hWFP htE ⊢; omega))
      · have hRhsQ : simulateQ (restrictHonest H)
            (simulateQ (embedChalHndl ℓ Pt C) (ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ (fuel + 1) c₀) >>=
              fun res => match res with | some (outBits, c₀') => contM outBits c₀' | none => dfltM) =
            ((OracleSpec.query (spec := unifSpec + specHonest (MPrimGA ℓ Pt + C) H) (.inr (.inr cq)) :
                OracleComp (unifSpec + specHonest (MPrimGA ℓ Pt + C) H) { a // H (.inr cq) a }) >>= fun ⟨a, _⟩ =>
              let b := BitCodec.encode (⟨.inr cq, a⟩ : Σ q', (primSpec + C).Range q')
              let wL := packBits w b
              let c₀' : RAMCfg R.r :=
                { pc := c₀.pc + 1
                  data := ⟨Function.update c₀.data.regs outLen b.length,
                    writeWords c₀.data.mem (c₀.data.regs outR) wL⟩
                  time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + wL.length
                  queries := c₀.queries + 1
                  touched := c₀.touched ∪
                    Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                    Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + wL.length) }
              simulateQ (restrictHonest H)
                (simulateQ (embedChalHndl ℓ Pt C)
                  (if Fits w b.length ∧ Fits w (c₀.data.regs outR + wL.length) then
                    if c₀'.time ≤ T₀ then
                      ramRunWithin (spec := primSpec + C) w RAMMacros.none p₀ T₀ fuel c₀'
                    else pure none
                  else pure none) >>=
                  fun res => match res with | some (outBits, c₀') => contM outBits c₀' | none => dfltM)) := by
          rw [hRunQ]
          simp only [embedChalHndl, simulateQ_bind, simulateQ_spec_query, restrictHonest,
            map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
          congr 1
        rw [hRhsQ] at hQB0 hQB1 hQB2 ⊢
        have hCap2Pos : 0 < c_L.data.regs regCap2 := by
          have h1 := ((isQueryBoundP_query_bind_iff ..).1 hQB2).1
          exact h1.resolve_left (by simp)
        have hCap2QNe : c_q.data.regs regCap2 ≠ 0 := by rw [hFrQ _ hm_nm]; omega
        dsimp only [liftRQuery, unliftRResp] at hRQ; simp only [hCap2QNe, ↓reduceIte] at hRQ
        obtain ⟨cont, eRQ, hCont⟩ := hRQ
        rw [eRQ, simulateQ_bind, simulateQ_spec_query, map_bind]
        simp only [restrictHonest, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨a', ha'⟩ _ => ?_
        have hShM := mprimChalHonest_shortAnsAt (.inr cq) a' ha'
        have hShC : ShortAnsAt (primSpec + C) (ansBudgetSum primAnsBudget ansC) (.inr cq) a' :=
          (shortAnsAt_sum_inr_iff primAnsBudget ansC cq a').2
            ((shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) ansC cq a').1 hShM)
        obtain ⟨hFitP, hFitOut, htNext, hOutBk, hHalts'⟩ := hAns a' hShC
        dsimp only at htNext
        let pairBits := BitCodec.encode (⟨.inr cq, a'⟩ : Σ q', (primSpec + C).Range q')
        have hWFP : wordsFor w pairBits.length = (packBits w pairBits).length :=
          (packBits_length hw0 pairBits).symm
        obtain ⟨hOutRPos, hOutHiBk⟩ := outR_bounds_of_ico hw0
          (by intro hE; simp [BitCodec.encode] at hE) hOutBk
        have hAOutEq : c_q.data.regs regAOut = c₀.data.regs outR + hmBankBase w := by
          rw [hAOutQ]; simp only [hOutRPos, ↓reduceIte]
        have hFitP1 : Fits w (pairBits.length + 1) := G.fits_succ_of_wordsFor_le_bank (by dsimp only [pairBits]; omega)
        obtain ⟨c125, eCont, hpc125, hInv125, hStg125, hOL125, hCap125, hMemBk125, ht125, hFr125⟩ :=
          hCont a' hFitP1 (by rw [hAOutEq]; omega)
            (by rw [hAOutEq]; omega)
            (by rw [hALQ]; dsimp only [pairBits] at hWFP; omega)
        obtain ⟨cDisp, ePRet, hpcDisp, hDataDisp, hqDisp, hTcDisp, htDisp⟩ :=
          ki_phaseRet_exec (spec := MPrimGA ℓ Pt + C) (w := w) (maxTime := maxTime) phIdx hPRetP c125
            hpc125 hInv125.hZ hInv125.hO
            ((hFr125 _ hm_nm).trans ((hFrQ _ hm_nm).trans hPh))
            (by rw [hALQ] at ht125; dsimp only [pairBits] at hWFP; omega)
        have hDispPCEq : cDisp.pc = relocCallDispPC2 (hmPhaseBasePC w bankSize R hr₀ p_B phIdx) p₀ := by
          rw [hpcDisp]; fin_cases phIdx <;> rfl
        obtain ⟨cNext, eDisp, hpcNext, hMemNext, hqNext, hTcNext, htNextL, hOutLenNext, hFrNext⟩ :=
          relocCallDisp2_exec (spec := MPrimGA ℓ Pt + C) (maxTime := maxTime)
            (embHM hr₀) regBank (hmBankBase w) bankSize
            (hmPhaseBasePC w bankSize R hr₀ p_B phIdx) L.rQCallPC
            (hmPhaseExitPC w bankSize R hr₀ p_B phIdx) L.abortPC p₀ hPhProg hk hSiteEq
            hFitsQCnt cDisp hDispPCEq
            (by rw [hDataDisp, hFr125 _ hm_nm, hRetQ])
            (by rw [hALQ] at ht125; dsimp only [pairBits] at hWFP; omega)
        rw [eCont, ePRet, eDisp]
        have hQ0a := ((isQueryBoundP_query_bind_iff ..).1 hQB0).2 ⟨a', ha'⟩
        have hQ1a := ((isQueryBoundP_query_bind_iff ..).1 hQB1).2 ⟨a', ha'⟩
        have hQ2a := ((isQueryBoundP_query_bind_iff ..).1 hQB2).2 ⟨a', ha'⟩
        simp only [hFitP, hFitOut, and_self, ↓reduceIte, htNext] at hQ0a hQ1a hQ2a ⊢
        let c₀' : RAMCfg R.r :=
          { pc := c₀.pc + 1
            data := ⟨Function.update c₀.data.regs outLen pairBits.length,
              writeWords c₀.data.mem (c₀.data.regs outR) (packBits w pairBits)⟩
            time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w pairBits).length
            queries := c₀.queries + 1
            touched := c₀.touched ∪
              Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
              Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + (packBits w pairBits).length) }
        have hFit0' : RAMDataFits w c₀'.data :=
          ⟨fun i => by
            by_cases hi : i = outLen
            · subst hi; simpa [c₀', pairBits, Fits] using hFitP
            · simpa [c₀', Function.update_of_ne hi] using hFit0.1 i,
           memFit_writeWords_packBits hFit0.2 _ _⟩
        have hFrAll : ∀ rg : HMReg r_B, rg ∉ hmRPhaseMutRegs →
            (∀ i : Fin R.r, rg ≠ fR (embHM hr₀ i)) → cNext.data.regs rg = c_L.data.regs rg :=
          fun rg hrg hni => by
            simp only [hmRPhaseMutRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
            exact (hFrNext rg hrg.2.2.2.2.2.2.1 (hni outLen)).trans
              (by rw [hDataDisp]
                  exact (hFr125 rg (by simp [hrg.2.2.2.2.1, hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2.1,
                    hrg.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.1,
                    hrg.2.2.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.2.1,
                    hrg.2.2.2.2.2.2.2.2.2.2.2.2.1, hrg.2.2.2.2.2.2.2.2.2.2.2.2.2.2])).trans
                    (hFrQ rg (by simp [hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2.2.2.1])))
        have hInvNext : HMGlobalInv w bankSize Q_L cNext :=
          { hZ := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hZ)
            hO := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hO)
            hW := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hW)
            hBank := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hBank)
            hBankSz := (hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hInv125.hBankSz)
            hMemFit := hMemNext ▸ hDataDisp ▸ hInv125.hMemFit
            hTouched := hTcNext ▸ hTcDisp ▸ hInv125.hTouched
            hCap0Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hCap0Fit
            hCap1Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hCap1Fit
            hCap2Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hCap2Fit
            hFuelFit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hFuelFit
            hRem0Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hRem0Fit
            hRem1Fit := by rw [hFrNext _ hm_ne hm_ne, hDataDisp]; exact hInv125.hRem1Fit
            hQSum := by
              rw [hqNext, hqDisp, hFrNext _ hm_ne hm_ne, hFrNext _ hm_ne hm_ne,
                hFrNext _ hm_ne hm_ne, hDataDisp]
              exact hInv125.hQSum }
        have hRegsNext : ∀ i : Fin R.r, cNext.data.regs (fR (embHM hr₀ i)) = c₀'.data.regs i := fun i => by
          by_cases hi : i = outLen
          · subst hi; rw [hOutLenNext, hDataDisp, hOL125]; simp [c₀', pairBits]
          · have hNe : fR (r_A := r_B + 1) (embHM hr₀ i) ≠ fR (embHM hr₀ outLen) := fun hE =>
              hi (embHM_injective hr₀ (Fin.ext (by
                have hV := congrArg Fin.val hE; simp only [fR, Fin.val_mk] at hV; omega)))
            rw [hFrNext _ hm_ne hNe, hDataDisp, hFr125 _ hm_nm, hFrQ _ hm_nm, hRegs i]
            simp [c₀', Function.update_of_ne hi]
        have hMemNextBk : ∀ a < bankSize, cNext.data.mem (hmBankBase w + a) = c₀'.data.mem a := fun a ha => by
          rw [hMemNext, hDataDisp, hMemBk125 (hmBankBase w + a) (by unfold hmBankBase; omega), hAOutEq]
          dsimp only [c₀']
          by_cases hIn : c₀.data.regs outR ≤ a ∧ a < c₀.data.regs outR + (packBits w pairBits).length
          · dsimp only [pairBits] at hIn ⊢
            rw [writeWords_at_in _ _ _ _ (by omega) (by omega), writeWords_at_in _ _ _ _ hIn.1 hIn.2]
            congr 1; omega
          · rw [writeWords_out c_q.data.mem (c₀.data.regs outR + hmBankBase w) (packBits w pairBits)
                (hmBankBase w + a) (by omega),
              writeWords_out c₀.data.mem (c₀.data.regs outR) (packBits w pairBits) a (by omega), hMemQ]
            exact hMem a ha
        have hMemNext4 : ∀ a, a < 4 * bankSz w ∨ (hmStageBase w ≤ a ∧ a < hmStageBase w + bankSz w) →
            cNext.data.mem a = c_L.data.mem a := fun a ha4 => by
          rw [hMemNext, hDataDisp, hMemBk125 a (by unfold hmStageBase at ha4; omega),
            writeWords_out c_q.data.mem (c_q.data.regs regAOut) (packBits w pairBits) a (by
              rw [hAOutEq]; rcases ha4 with h | h
              · exact Or.inl (by unfold hmBankBase; omega)
              · exact Or.inr (by unfold hmBankBase hmStageBase at *; dsimp only [pairBits] at hWFP ⊢; omega)),
            hMemQ]
        have hCap0Next : cNext.data.regs regCap0 = c_L.data.regs regCap0 := by
          rw [hFrNext _ hm_ne hm_ne, hDataDisp, hFr125 _ hm_nm, hFrQ _ hm_nm]
        have hCap1Next : cNext.data.regs regCap1 = c_L.data.regs regCap1 := by
          rw [hFrNext _ hm_ne hm_ne, hDataDisp, hFr125 _ hm_nm, hFrQ _ hm_nm]
        have hCap2Next : cNext.data.regs regCap2 = c_L.data.regs regCap2 - 1 := by
          rw [hFrNext _ hm_ne hm_ne, hDataDisp, hCap125, hFrQ _ hm_nm]
        rw [show (simulateQ (restrictHonest H) (ramExec w p maxTime cNext) >>= fun x => pure (fOut x)) =
            fOut <$> simulateQ (restrictHonest H) (ramExec w p maxTime cNext) by
          simp only [map_eq_bind_pure_comp, Function.comp_def]]
        exact ih c₀' cNext hHalts' hFit0' hpcNext hInvNext
          ((hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ hStg125))
          ((hFrNext _ hm_ne hm_ne).trans (hDataDisp ▸ (hFr125 _ hm_nm).trans ((hFrQ _ hm_nm).trans hPh)))
          hRegsNext hMemNextBk (by dsimp [c₀']; rw [hALQ] at ht125; dsimp only [pairBits] at hWFP ⊢; omega)
          (by rw [hCap0Next]; exact hQ0a) (by rw [hCap1Next]; exact hQ1a) (by rw [hCap2Next]; exact hQ2a)
          (fun outB c₀E cE hP hMemS hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME hM4E hFrE htE =>
            hExit outB c₀E cE hP (by
                rw [hRunQ, simulateQ_bind, simulateQ_spec_query, simulateQ_bind, mem_support_bind_iff]
                refine ⟨a', ?_, by simpa only [hFitP, hFitOut, and_self, ↓reduceIte, htNext] using hMemS⟩
                dsimp only [embedChalHndl]; rw [simulateQ_spec_query]
                dsimp only [restrictHonest]; rw [support_map, Set.mem_image]
                exact ⟨⟨a', ha'⟩, by simp, rfl⟩)
              hF hpcE hIE hStgE hPhE hPLo hPHi hUnpE hRE hME
              (fun a ha4 => (hM4E a ha4).trans (hMemNext4 a ha4))
              (fun rg hrg hni => (hFrE rg hrg hni).trans (hFrAll rg hrg hni))
              (by dsimp [c₀'] at htE; rw [hALQ] at ht125; dsimp only [pairBits] at hWFP htE ⊢; omega))

end RPhaseEngine

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlLink1MPrimExec
