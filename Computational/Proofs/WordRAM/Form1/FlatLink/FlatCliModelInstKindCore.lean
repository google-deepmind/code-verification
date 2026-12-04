/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.BitCodec
public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Specifications.MainSecurity.RAMAdversaryNative
public import Computational.Specifications.Pqxdh.Game
public import Computational.Specifications.Pqxdh.Security.NativeCodecs
public import Computational.Specifications.Pqxdh.Security.AbstractInSec
public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Proofs.E2E.Dsl.M4ReductionsIface -- proof-setup: allow-public-import BhTargetAdvPerInstanceBounded appears in kiKindEval_adv_eq
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import ProgAt, ramExec appear in kiCap5GuardCode_exec
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import ShortAnsNonemptyAt, linkRegs, fR appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import ProgAllowed appears in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLink -- proof-setup: allow-public-import HubCtx appears in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, GlobalStateInv, ProgSmallC, rChain, embStage appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import IsSavedBelow appears in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AllGameQueriesShortWhere appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import deqOnAnsAt, deqOnAnsPred, bhAnsBudgetTight, ramMPrimWordsAt appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelAdvKLink -- proof-setup: allow-public-import KindChainWithin, KindObsChain, ramMPrimCountAt appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker -- proof-setup: allow-public-import bhGoodAns appears in kiKindEval_adv_eq
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore -- proof-setup: allow-public-import KiSavedAbove, KiPrimEnv appear in public signatures
public import Computational.Proofs.WordRAM.Link.RelocCallUnit2 -- proof-setup: allow-public-import relocCallUnit2, relocCallDispPC2, callOff2 appear in KiKindPhaseEnv
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstAdapt
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiInst
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep

/-!
# Flat-Link Stage-2 Core: 5-Cap `KeyIndQuery` Guard, `kiFilterTree`, & Semantic Bridge

Provides the reusable Stage-2 (`R_kind` / `haltedKindWideTransducer`) building blocks shared across
both the Model 2-stage flat chain (`j = 0`) and the CLI 3-stage flat chain (`j = 1`):

1. **5-Cap `KeyIndQuery` Registers & Guard Gadgets (`§1`):**
   * `kiCapReg j c` (`128 + 256 * j.val + 200 + c.val`, `c : Fin 5`), living strictly inside stage
     `j`'s own 256-register slice (disjoint from `embStage j` for `r₀ ≤ 160`, protected by both
     `KiSavedAbove j.val` and `IsSavedBelow (j.val + 1)`).
   * `ki_mask_classify_canon`: exact `w ≥ 11` word-0 bit-mask classification on all 14
     `KeyIndQuery` constructors (`& 2047 = 431` ↔ RO, `& 507 = 107` ↔ Send, `& 507 = 123` ↔ Recv).
   * `kiCap5InitCode` (`5` instructions, `5` steps) and `kiCap5GuardCode` (`28` instructions,
     `≤ 21` steps), matching `kiCapStep` 1-to-1.
2. **Semantic `kiFilterTree`, `kindUnfilteredEval`, & `kiKindEval` (`§2`):**
   * Unconditional `QueryBounded` (all 5 predicates of `HasQueryBound (KeyIndAdversary S)`) and
     `AllQueriesFit nMax` on unrestricted `keyIndSpec S` oracles.
   * `IsQueryBoundP` `MPrimGA` query-count bound directly from `KindChainWithin`'s
     `RAMPhaseMPrimCountAt` at `2 ^ 20` (for `nMax ≤ 2 ^ 20`, when child `sub` makes `0` `MPrimGA`
     queries).
   * Exact `deqOnAnsAt (keyIndAnsBudget S)` observational equivalence to `R_kind.evalKernel` and
     `oa_resamp` via `KindObsChain` + `deqOnAnsAt_stateT_of_deqOnAnsPred`, giving exact
     `KeyInd1KeyRoAdvantage` equality for both Model and CLI!
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKindCore

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits LawfulBitCodec
  OracleRAMTransducer RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep
  ShortAnsAt TransducerWireSpec ansBudgetSum decodeOrDefault eqOnAnsAt
  evalRAMPhase natFieldBits packBits ramCanonQueriesWhere ramInstrBits ramInstrPreCost
  ramLoad ramRunHaltsAt ramStep ramStepWithin restrictAnsAt specAnsAt stepFuel
  supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery KeyIndResponse
  Primitives QueryBounded QueryBudget Setup isGameQuery isKeyIndOnlineQuery isKeyIndRecvQuery
  isKeyIndRoQuery isKeyIndSendQuery keyIndSpec)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_identityKey lawful_party
  lawful_publicKey)
open Computational.Proofs.WordRAM.Link.BankedChainStages (support_restrictAnsAt_ramExec_of_halts)
open _root_.SignalPqxdh.Security.Abstract (keyIndAnsBudget)
open CryptoVerification.E2E (bhKindCounts bhQueryKind)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG bhGame kindWire)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (RAMPhaseMPrimWordsAt
  bhAnsBudgetTight deqOnAnsAt deqOnAnsAt_stateT_of_deqOnAnsPred deqOnAnsPred
  keyInd1KeyRo_advantage_eq_of_deqOnAnsAt ramMPrimWordsAt restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.ModelAdvKLink (KindChainWithin KindLoopWithin
  KindObsChain KindObsLoop RAMPhaseMPrimCountAt ramMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (bhDfltWF bhDfltWF_short_and_wf)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (bhGoodAns)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (CoupPureQB4 KiPrimEnv
  KiSavedAbove isHubSavedReg_of_kiSavedAbove kiFold kiFold_bind kiFold_congr_support kiFold_pure
  kiSavedAbove_mono kiStagePhase_mkGInv ki_capReg_not_mem_qRegs ki_capReg_not_mem_retRegs
  ki_capReg_not_mem_upRegs ki_fR_not_mem_qRegs ki_fR_not_mem_retRegs ki_fR_not_mem_upRegs
  ki_ramRunHaltsAt_mono ki_ramRunHaltsAt_out_fits ki_savedAbove_not_mem_qRegs
  ki_savedAbove_not_mem_retRegs ki_savedAbove_not_mem_upRegs ki_savedBelow_not_mem_qRegs
  ki_savedBelow_not_mem_retRegs ki_savedBelow_not_mem_upRegs mprimCls ramDataFits_of_stepWithin_ki
  ramPhaseToPair)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstAdapt
  (abortExitCode abortExitCode_exec abortExitCode_progAllowed abortExitCode_progSmallC)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  reg_ne_of_val sysReg_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiInst (embStage_fR_val embStage_val
  ki_capReg_ne_sys ki_mkGInv_frame ki_regHubCaller_val ki_savedAbove_ne_ctrl
  ki_savedAbove_ne_hubCaller ki_savedAbove_ne_sSavePh ki_savedAbove_ne_sys ki_savedBelow_ne_ctrl
  ki_savedBelow_ne_hubCaller ki_savedBelow_ne_sSavePh sBank_val sBit_val sFuel1_val sFuel2_val
  sMode_val sSaveOut_val sSavePh_val sSaveQLen_val sSaveRet_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
  (aflIsQueryBoundP_bind_add aflIsQueryBoundP_mono_pred aflIsQueryBoundP_of_ramMPrimCountAt)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt isQueryBoundP_mono_nat liftPred ramExec
  ramExec_step ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits capReg
  capReg_ne_fR capReg_ne_sys exec_bin exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false
  exec_branch_lt_true exec_const exec_jump exec_load fA fR fR_injective fR_ne_fA isProtectedCapReg
  linkRegs not_isProtectedCapReg_fR packBits_length packBits_mem_lt queryDispatchLen
  ramDataFits_ramLoad regALen regAOut regAPtr regOne regOutLen regOutPtr regRetIdx regSrcB regTmp1
  regTmp2 regW regZero supportAnsAt_subset_support sysReg sysReg_ne sysReg_ne_fR
  unpackWords_congr unpackWords_getElem unpackWords_length wordsFor_le_self wordsFor_mono
  writeWords_bank_eq writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure InstrAllowed ProgAllowed
  advDispFuel advDispFuel_le_of_lt_pow advQuerySitesAux progAllowed_append)
open Computational.Proofs.WordRAM.Link.TransducerCompose (regHubCaller shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  isHubSavedReg_fR isHubSavedReg_otherCap isHubSavedReg_regRetIdx)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InstrSmallC
  IsSavedAbove IsSavedMemAbove ProgSmallC bankSz embStage embStage_injective hrChain hubBuf1Addr
  hubBuf2Addr immCapC isSavedAbove_mono isSavedAbove_ne_embStage isSavedAbove_ne_low_fR
  isSavedAbove_ne_sys_work isSavedMemAbove_not_hub progSmallC_append rChain regSmall_fR_chain sBit
  sFuel1 sFuel2 sMode sRawQSlot sSaveOut sSavePh sSaveQLen sSaveRet slotBase stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow IsSavedMemBelow
  isHubSavedReg_of_isSavedBelow isSavedBelow_mono isSavedBelow_ne_embStage
  isSavedBelow_ne_high_fR isSavedBelow_ne_sys isSavedMemBelow_mono isSavedMemBelow_not_highSlot
  isSavedMemBelow_not_hub isSavedMemBelow_not_stageBank upGQSlot)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (RelocCallStepOutcome2 callOff2 callOff2_zero
  relocCall2_step_classify relocCallDisp2_exec relocCallDispPC2 relocCallUnit2)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere
  fits_succ_and_wordsFor_succ_of_wordsFor_lt sBank stagePhaseRouterCode stagePhaseRouterCode_exec
  stageRawQBridgeAndRetCode stageRawQBridge_exec stageRawQRet_exec)

/-! ## §1. 5-Cap `KeyIndQuery` Registers, Bit-Mask Classification, & Guard Gadgets -/

section KiCap5Guard

/-- Five per-stage `KeyIndQuery` cap registers at stage `j : Fin 8`, allocated in stage `j`'s
upper private register slice `128 + 256 * j + 200 .. 128 + 256 * j + 204`:
* `0`: `b_ki.q_total` (`isGameQuery`)
* `1`: `b_ki.q_on` (`isKeyIndOnlineQuery`)
* `2`: `b_ki.q_ro` (`isKeyIndRoQuery`)
* `3`: `S.N_send_tot` (`isKeyIndSendQuery`)
* `4`: `S.N_recv_tot` (`isKeyIndRecvQuery`). -/
@[expose] def kiCapReg {r_A : ℕ} (j : Fin 8) (c : Fin 5) : Fin (linkRegs rChain r_A) :=
  fR ⟨128 + 256 * j.val + 200 + c.val, by unfold rChain; omega⟩

theorem kiCapReg_val {r_A : ℕ} (j : Fin 8) (c : Fin 5) :
    (kiCapReg (r_A := r_A) j c).val = 22 + (128 + 256 * j.val + 200 + c.val) := by
  simp [kiCapReg, fR_val]

end KiCap5Guard

local macro "kikc_val" : tactic =>
  `(tactic| (
    have _ : rChain = 2176 := rfl
    simp only [regZero, regOne, regW, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regTmp1, regTmp2, regSrcB,
      sFuel1_val, sFuel2_val, sMode_val, sBit_val, sBank_val, sSaveOut_val, sSaveRet_val,
      sSavePh_val, sSaveQLen_val, embStage_fR_val, embStage_val, ki_regHubCaller_val, kiCapReg_val,
      sysReg_val, capReg_val, fA_val, fR_val, Fin.val_mk]
    first | decide | omega))

section KiCap5Guard2

theorem kiCapReg_injective {r_A : ℕ} (j : Fin 8) :
    Function.Injective (kiCapReg (r_A := r_A) j) := by
  intro c₁ c₂ h
  have hv := congrArg Fin.val (fR_injective h)
  dsimp [kiCapReg] at hv
  exact Fin.ext (by omega)

theorem kiCapReg_ne_embStage {r_A r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 160) (c : Fin 5) (i : Fin r₀) :
    kiCapReg (r_A := r_A) j c ≠ fR (embStage j (by omega : r₀ ≤ 256) i) := by
  intro h
  have hv := congrArg Fin.val (fR_injective h)
  dsimp [kiCapReg, embStage] at hv
  omega

theorem kiCapReg_ne_sys {r_A : ℕ} (j : Fin 8) (c : Fin 5) (k : ℕ) (hk : k < 22) :
    kiCapReg (r_A := r_A) j c ≠ sysReg k hk :=
  (sysReg_ne_fR k hk _).symm

theorem kiCapReg_ne_ctrl {r_A : ℕ} (j : Fin 8) (c : Fin 5) {i : Fin rChain} (hi : i.val < 128) :
    kiCapReg (r_A := r_A) j c ≠ fR i := by
  intro h
  have hv := congrArg Fin.val (fR_injective h)
  dsimp [kiCapReg] at hv
  omega

theorem isProtectedCapReg_kiCapReg {r_A : ℕ} (j : Fin 8) (c : Fin 5) :
    isProtectedCapReg (kiCapReg (r_A := r_A) j c) = false :=
  not_isProtectedCapReg_fR _

theorem regSmall_kiCapReg {r_A : ℕ} (j : Fin 8) (c : Fin 5) :
    RegSmall (kiCapReg (r_A := r_A) j c) = true :=
  regSmall_fR_chain _

theorem kiSavedAbove_kiCapReg {r_A : ℕ} (j : Fin 8) (c : Fin 5) :
    KiSavedAbove j.val (kiCapReg (r_A := r_A) j c) :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨128 + 256 * j.val + 200 + c.val, by unfold rChain; omega⟩,
    Or.inr (by dsimp; omega), rfl⟩))), (capReg_ne_fR 1 _).symm⟩

theorem isSavedBelow_kiCapReg {r_A : ℕ} (j : Fin 8) (c : Fin 5) :
    IsSavedBelow (j.val + 1) (kiCapReg (r_A := r_A) j c) :=
  Or.inr ⟨⟨128 + 256 * j.val + 200 + c.val, by unfold rChain; omega⟩,
    Or.inr ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩

theorem kiSavedAbove_succ_ne_kiCapReg {r_A : ℕ} (j : Fin 8) (c : Fin 5)
    {rg : Fin (linkRegs rChain r_A)} (h : KiSavedAbove (j.val + 1) rg) :
    rg ≠ kiCapReg (r_A := r_A) j c := by
  intro hEq; subst hEq
  rcases h.1 with h0 | h1 | h2 | ⟨cls, _, h3⟩ | ⟨i, hi, h4⟩
  · exact sysReg_ne_fR 0 (by decide) _ h0.symm
  · exact sysReg_ne_fR 1 (by decide) _ h1.symm
  · exact sysReg_ne_fR 2 (by decide) _ h2.symm
  · exact capReg_ne_fR cls _ h3.symm
  · have hv := congrArg Fin.val (fR_injective h4)
    dsimp [kiCapReg] at hv
    rcases hi with ⟨_, hlt⟩ | hge <;> omega

theorem isSavedBelow_ne_kiCapReg {r_A : ℕ} (j : Fin 8) (c : Fin 5)
    {rg : Fin (linkRegs rChain r_A)} (h : IsSavedBelow j.val rg) :
    rg ≠ kiCapReg (r_A := r_A) j c := by
  intro hEq; subst hEq
  rcases h with ⟨k, hA⟩ | ⟨i, hi, hR⟩
  · exact fR_ne_fA _ k hA
  · have hv := congrArg Fin.val (fR_injective hR)
    dsimp [kiCapReg] at hv
    rcases hi with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> omega

theorem isHubSavedReg_kiCapReg {r_A : ℕ} (j : Fin 8) (c : Fin 5) (cls : Fin 4) :
    IsHubSavedReg (r_A := r_A) hrChain cls (kiCapReg j c) :=
  isHubSavedReg_fR hrChain cls ⟨128 + 256 * j.val + 200 + c.val, by unfold rChain; omega⟩
    (by dsimp; omega) (by dsimp; omega)

/-- Helper: bit `i < min w bs.length` of `mem addr` equals `bs[i]` when `unpackWords w mem addr len = bs`. -/
private theorem mem_testBit_of_unpackWords {w addr len i : ℕ} {mem : ℕ → ℕ} {bs : List Bool}
    (hiw : i < w) (hibs : i < bs.length) (hUnp : unpackWords w mem addr len = bs) :
    (mem addr).testBit i = bs[i] := by
  have hw0 : 0 < w := by omega
  have hLen : len = bs.length := by
    have := congrArg List.length hUnp
    rw [unpackWords_length hw0] at this
    exact this
  have hGet := unpackWords_getElem hw0 mem addr len i (by omega)
  have hDiv : i / w = 0 := Nat.div_eq_of_lt hiw
  have hMod : i % w = i := Nat.mod_eq_of_lt hiw
  simp only [hDiv, Nat.add_zero, hMod] at hGet
  simpa only [hUnp] using hGet.symm

/-- Helper: word-0 bit-mask equality from exact prefix of length `k ≤ w`. -/
private theorem mem_and_eq_of_prefix {w addr len k mask val : ℕ} {mem : ℕ → ℕ} {pfx tl : List Bool}
    (hkw : k ≤ w) (hLen : pfx.length = k)
    (hUnp : unpackWords w mem addr len = pfx ++ tl)
    (hMaskHi : ∀ i, k ≤ i → mask.testBit i = false ∧ val.testBit i = false)
    (hBits : ∀ (i : ℕ) (hi : i < k),
      (pfx[i]'(by omega) && mask.testBit i) = val.testBit i) :
    mem addr &&& mask = val := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have htb := mem_testBit_of_unpackWords (i := i) (by omega)
      (by simp [hLen]; omega) hUnp
    rw [htb, List.getElem_append_left (by omega)]
    exact hBits i hi
  · obtain ⟨hm, hv⟩ := hMaskHi i (by omega)
    rw [hm, hv, Bool.and_false]

/-- Helper: word-0 bit-mask inequality from a single mismatching bit `i < min w pfx.length`. -/
private theorem mem_and_ne_of_bit {w addr len i mask val : ℕ} {mem : ℕ → ℕ} {pfx tl : List Bool}
    (hiw : i < w) (hip : i < pfx.length)
    (hUnp : unpackWords w mem addr len = pfx ++ tl)
    (hNe : (pfx[i]'hip && mask.testBit i) ≠ val.testBit i) :
    mem addr &&& mask ≠ val := by
  intro hEq
  have htb := congrArg (fun n => n.testBit i) hEq
  rw [Nat.testBit_and,
    mem_testBit_of_unpackWords (i := i) hiw (by simp; omega) hUnp,
    List.getElem_append_left hip] at htb
  exact hNe htb

private theorem mask_hi_zero {k mask val : ℕ} (hm : mask < 2 ^ k) (hv : val < 2 ^ k) :
    ∀ i, k ≤ i → mask.testBit i = false ∧ val.testBit i = false := fun i hi =>
  ⟨Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hi)),
   Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hi))⟩

private theorem mem_and_false_of_pfx {w addr len mask val : ℕ} {mem : ℕ → ℕ} {pfx tl : List Bool}
    (hpw : pfx.length ≤ w) (hUnp : unpackWords w mem addr len = pfx ++ tl)
    (hBad : ∃ i : Fin pfx.length, (pfx[i.val] && mask.testBit i.val) ≠ val.testBit i.val) :
    mem addr &&& mask = val ↔ False :=
  ⟨fun hEq => by
    obtain ⟨i, hi⟩ := hBad
    exact mem_and_ne_of_bit (i := i.val) (by omega) i.isLt hUnp hi hEq, False.elim⟩

private theorem mem_and_true_of_pfx {w addr len k mask val : ℕ} {mem : ℕ → ℕ} {pfx tl : List Bool}
    (hkw : k ≤ w) (hLen : pfx.length = k) (hUnp : unpackWords w mem addr len = pfx ++ tl)
    (hm : mask < 2 ^ k) (hv : val < 2 ^ k)
    (hOk : ∀ i : Fin k, (pfx[i.val]'(by omega) && mask.testBit i.val) = val.testBit i.val) :
    mem addr &&& mask = val ↔ True :=
  ⟨fun _ => trivial, fun _ => mem_and_eq_of_prefix hkw hLen hUnp (mask_hi_zero hm hv) (fun i hi => hOk ⟨i, hi⟩)⟩

private def kiMaskPfxCheck (pfx : List Bool) (k mask pat : ℕ) (b : Bool) : Bool :=
  if b then
    pfx.length == k &&
      (List.range k).all fun i => (pfx[i]?.getD false && mask.testBit i) == pat.testBit i
  else
    (List.range pfx.length).any fun i => (pfx[i]?.getD false && mask.testBit i) != pat.testBit i

private theorem kiMaskPfxCheck_iff {w : ℕ} {mem : ℕ → ℕ} {addr len k mask pat : ℕ}
    {pfx tl : List Bool} {b : Bool} (hkw : k ≤ w) (hLw : pfx.length ≤ w)
    (hU : unpackWords w mem addr len = pfx ++ tl)
    (hm : mask < 2 ^ k) (hv : pat < 2 ^ k)
    (hChk : kiMaskPfxCheck pfx k mask pat b = true) :
    mem addr &&& mask = pat ↔ b = true := by
  cases b with
  | false =>
      simp only [kiMaskPfxCheck, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
        List.mem_range, bne_iff_ne, ne_eq] at hChk
      obtain ⟨i, hi, hne⟩ := hChk
      have hi' : (pfx[i] && mask.testBit i) ≠ pat.testBit i := by
        simpa [List.getElem?_eq_getElem hi] using hne
      simpa using mem_and_false_of_pfx hLw hU ⟨⟨i, hi⟩, hi'⟩
  | true =>
      simp only [kiMaskPfxCheck, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        List.mem_range] at hChk
      obtain ⟨hlen, hall⟩ := hChk
      simpa using mem_and_true_of_pfx hkw hlen hU hm hv fun i => by
        have h := hall i.val i.isLt
        simpa [List.getElem?_eq_getElem (by omega : i.val < pfx.length)] using h

/-- Exact `w ≥ 11` word-0 bit-mask classification across all 14 `KeyIndQuery S` constructors on
`true :: BitCodec.encode kq`:
1. `(mem addr &&& 2047 = 431) ↔ isKeyIndRoQuery (.inr kq)`
2. `(mem addr &&& 507 = 107) ↔ isKeyIndSendQuery (.inr kq)`
3. `(mem addr &&& 507 = 123) ↔ isKeyIndRecvQuery (.inr kq)`. -/
theorem ki_mask_classify_canon {S : Setup} {w : ℕ} {mem : ℕ → ℕ} {addr len : ℕ}
    (hw : 11 ≤ w) (kq : KeyIndQuery S)
    (hUnp : unpackWords w mem addr len = true :: BitCodec.encode kq) :
    (mem addr &&& 2047 = 431 ↔ isKeyIndRoQuery (.inr kq)) ∧
    (mem addr &&& 507 = 107 ↔ isKeyIndSendQuery (.inr kq)) ∧
    (mem addr &&& 507 = 123 ↔ isKeyIndRecvQuery (.inr kq)) := by
  have hCheck : ∀ (pfx tl : List Bool) (r s rv : Bool), pfx.length ≤ 11 →
      unpackWords w mem addr len = pfx ++ tl →
      kiMaskPfxCheck pfx 11 2047 431 r = true →
      kiMaskPfxCheck pfx 9 507 107 s = true →
      kiMaskPfxCheck pfx 9 507 123 rv = true →
      (mem addr &&& 2047 = 431 ↔ (r = true)) ∧
      (mem addr &&& 507 = 107 ↔ (s = true)) ∧
      (mem addr &&& 507 = 123 ↔ (rv = true)) := fun pfx tl r s rv hL hU hr hs hrv =>
    ⟨kiMaskPfxCheck_iff hw (by omega) hU (by decide) (by decide) hr,
     kiMaskPfxCheck_iff (by omega) (by omega) hU (by decide) (by decide) hs,
     kiMaskPfxCheck_iff (by omega) (by omega) hU (by decide) (by decide) hrv⟩
  cases kq with
  | initPrin u => simpa [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery] using hCheck [true, false, false] _ false false false (by decide) (by simpa [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits] using hUnp) rfl rfl rfl
  | corruptIK u => simpa [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery] using hCheck [true, true, true, false, false] _ false false false (by decide) (by simpa [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits] using hUnp) rfl rfl rfl
  | genSPK u j => simpa [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery] using hCheck [true, true, false, true, true, false, false] _ false false false (by decide) (by simpa [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits, List.append_assoc] using hUnp) rfl rfl rfl
  | genOPK u j o => simpa [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery] using hCheck [true, true, true, true, true, false, false] _ false false false (by decide) (by simpa [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits, List.append_assoc] using hUnp) rfl rfl rfl
  | initiateOPK u i b => simpa [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery] using hCheck [true, true, false, true, false, true, true, false, false] _ false true false (by decide) (by simpa [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits, List.append_assoc] using hUnp) rfl rfl rfl
  | initiateNoOPK u i b => simpa [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery] using hCheck [true, true, true, true, false, true, true, false, false] _ false true false (by decide) (by simpa [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits, List.append_assoc] using hUnp) rfl rfl rfl
  | acceptOPK k j o h => simpa [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery] using hCheck [true, true, false, true, true, true, true, false, false] _ false false true (by decide) (by simpa [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits, List.append_assoc] using hUnp) rfl rfl rfl
  | acceptNoOPK k j l h => simpa [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery] using hCheck [true, true, true, true, true, true, true, false, false] _ false false true (by decide) (by simpa [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits, List.append_assoc] using hUnp) rfl rfl rfl
  | testSession sid => simpa [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery] using hCheck [true, true, false, true, false, true, false, true, true, false, false] _ false false false (by decide) (by simpa [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits, List.append_assoc] using hUnp) rfl rfl rfl
  | roQuery s => simpa [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery] using hCheck [true, true, true, true, false, true, false, true, true, false, false] _ true false false (by decide) (by simpa [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits, List.append_assoc] using hUnp) rfl rfl rfl
  | revealDhSecrets => simpa [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery] using hCheck [true, true, false, true, true, true, false, true, true, false, false] [] false false false (by decide) (by simpa [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits, List.append_assoc] using hUnp) rfl rfl rfl
  | revealSessionKey sid => simpa [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery] using hCheck [true, true, true, true, true, true, false, true, true, false, false] _ false false false (by decide) (by simpa [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits, List.append_assoc] using hUnp) rfl rfl rfl
  | registerKey sk => simpa [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery] using hCheck [true, true, false, true, false, true, true, true, true, false, false] _ false false false (by decide) (by simpa [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits, List.append_assoc] using hUnp) rfl rfl rfl
  | revealSpkSk u j => simpa [isKeyIndRoQuery, isKeyIndSendQuery, isKeyIndRecvQuery] using hCheck [true, true, true, true, false, true, true, true, true, false, false] _ false false false (by decide) (by simpa [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits, List.append_assoc] using hUnp) rfl rfl rfl

/-- 5-cap vector `(cTot, cOn, cRo, cSend, cRecv)` enforced on `KeyIndQuery S` emissions. -/
abbrev KiCaps := Fin 5 → ℕ

/-- Initial 5-cap vector from `(S, b_ki)`. -/
@[expose] def kiInitCaps (S : Setup) (b_ki : QueryBudget) : KiCaps :=
  ![b_ki.q_total, min b_ki.q_on b_ki.q_total, min b_ki.q_ro b_ki.q_total,
    min S.N_send_tot b_ki.q_total, min S.N_recv_tot b_ki.q_total]

theorem kiInitCaps_le_q_total (S : Setup) (b_ki : QueryBudget) (k : Fin 5) :
    kiInitCaps S b_ki k ≤ b_ki.q_total := by
  fin_cases k <;> simp [kiInitCaps]

/-- Exact 1-step semantic transition of `kiCap5GuardCode` on `KeyIndQuery S`. -/
@[expose] def kiCapStep {S : Setup} (nMax : ℕ) (caps : KiCaps) (kq : KeyIndQuery S) :
    Option KiCaps :=
  if (BitCodec.encode kq).length ≤ nMax then
    if caps 0 = 0 then none
    else
      let c0 := Function.update caps 0 (caps 0 - 1)
      if isKeyIndRoQuery (.inr kq) then
        if c0 2 = 0 then none else some (Function.update c0 2 (c0 2 - 1))
      else if c0 1 = 0 then none
      else
        let c1 := Function.update c0 1 (c0 1 - 1)
        if isKeyIndSendQuery (.inr kq) then
          if c1 3 = 0 then none else some (Function.update c1 3 (c1 3 - 1))
        else if isKeyIndRecvQuery (.inr kq) then
          if c1 4 = 0 then none else some (Function.update c1 4 (c1 4 - 1))
        else
          some c1
  else
    none

theorem kiCapStep_le_and_dec {S : Setup} {nMax : ℕ} {caps caps' : KiCaps} {kq : KeyIndQuery S}
    (h : kiCapStep nMax caps kq = some caps') :
    (BitCodec.encode kq).length ≤ nMax ∧
    0 < caps 0 ∧ caps' 0 = caps 0 - 1 ∧
    (∀ i : Fin 5, caps' i ≤ caps i) ∧
    (isKeyIndRoQuery (.inr kq) → 0 < caps 2 ∧ caps' 2 = caps 2 - 1) ∧
    (isKeyIndOnlineQuery (.inr kq) → 0 < caps 1 ∧ caps' 1 = caps 1 - 1) ∧
    (isKeyIndSendQuery (.inr kq) → 0 < caps 3 ∧ caps' 3 = caps 3 - 1) ∧
    (isKeyIndRecvQuery (.inr kq) → 0 < caps 4 ∧ caps' 4 = caps 4 - 1) := by
  unfold kiCapStep at h
  by_cases hLen : (BitCodec.encode kq).length ≤ nMax
  · simp only [hLen, ↓reduceIte] at h
    by_cases hZ0 : caps 0 = 0
    · simp only [hZ0, ↓reduceIte] at h; cases h
    · simp only [hZ0, ↓reduceIte] at h
      by_cases hRo : isKeyIndRoQuery (.inr kq)
      · simp only [hRo, ↓reduceIte] at h
        by_cases hZ2 : (Function.update caps 0 (caps 0 - 1)) 2 = 0
        · simp only [hZ2, ↓reduceIte] at h; cases h
        · simp only [hZ2, ↓reduceIte, Option.some.injEq] at h
          subst h
          refine ⟨hLen, by omega, by simp, fun i => by fin_cases i <;> simp,
            fun _ => ⟨by simp at hZ2; omega, by simp⟩,
            fun hOn => by cases kq <;> simp [isKeyIndRoQuery, isKeyIndOnlineQuery] at hRo hOn,
            fun hS => by cases kq <;> simp [isKeyIndRoQuery, isKeyIndSendQuery] at hRo hS,
            fun hR => by cases kq <;> simp [isKeyIndRoQuery, isKeyIndRecvQuery] at hRo hR⟩
      · simp only [hRo, ↓reduceIte] at h
        by_cases hZ1 : (Function.update caps 0 (caps 0 - 1)) 1 = 0
        · simp only [hZ1, ↓reduceIte] at h; cases h
        · simp only [hZ1, ↓reduceIte] at h
          by_cases hSend : isKeyIndSendQuery (.inr kq)
          · simp only [hSend, ↓reduceIte] at h
            by_cases hZ3 : (Function.update (Function.update caps 0 (caps 0 - 1)) 1
                ((Function.update caps 0 (caps 0 - 1)) 1 - 1)) 3 = 0
            · simp only [hZ3, ↓reduceIte] at h; cases h
            · simp only [hZ3, ↓reduceIte, Option.some.injEq] at h
              subst h
              refine ⟨hLen, by omega, by simp, fun i => by fin_cases i <;> simp,
                fun hR => absurd hR hRo,
                fun _ => ⟨by simp at hZ1; omega, by simp⟩,
                fun _ => ⟨by simp at hZ3; omega, by simp⟩,
                fun hR => by cases kq <;> simp [isKeyIndSendQuery, isKeyIndRecvQuery] at hSend hR⟩
          · simp only [hSend, ↓reduceIte] at h
            by_cases hRecv : isKeyIndRecvQuery (.inr kq)
            · simp only [hRecv, ↓reduceIte] at h
              by_cases hZ4 : (Function.update (Function.update caps 0 (caps 0 - 1)) 1
                  ((Function.update caps 0 (caps 0 - 1)) 1 - 1)) 4 = 0
              · simp only [hZ4, ↓reduceIte] at h; cases h
              · simp only [hZ4, ↓reduceIte, Option.some.injEq] at h
                subst h
                refine ⟨hLen, by omega, by simp, fun i => by fin_cases i <;> simp,
                  fun hR => absurd hR hRo,
                  fun _ => ⟨by simp at hZ1; omega, by simp⟩,
                  fun hS => absurd hS hSend,
                  fun _ => ⟨by simp at hZ4; omega, by simp⟩⟩
            · simp only [hRecv, ↓reduceIte, Option.some.injEq] at h
              subst h
              refine ⟨hLen, by omega, by simp, fun i => by fin_cases i <;> simp,
                fun hR => absurd hR hRo,
                fun _ => ⟨by simp at hZ1; omega, by simp⟩,
                fun hS => absurd hS hSend,
                fun hR => absurd hR hRecv⟩
  · simp only [hLen, ↓reduceIte] at h; cases h

/-- 5-instruction initializer for `kiCapReg j 0..4`. -/
@[expose] def kiCap5InitCode {r_A : ℕ} (j : Fin 8) (caps : KiCaps) :
    RAMProgram (linkRegs rChain r_A) :=
  [ .const (kiCapReg j 0) (caps 0),
    .const (kiCapReg j 1) (caps 1),
    .const (kiCapReg j 2) (caps 2),
    .const (kiCapReg j 3) (caps 3),
    .const (kiCapReg j 4) (caps 4) ]

@[simp] theorem kiCap5InitCode_length {r_A : ℕ} (j : Fin 8) (caps : KiCaps) :
    (kiCap5InitCode (r_A := r_A) j caps).length = 5 := rfl

theorem kiCap5InitCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (j : Fin 8) (caps : KiCaps) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (kiCap5InitCode j caps) := by
  simp [kiCap5InitCode, ProgAllowed, InstrAllowed, isProtectedCapReg_kiCapReg]

theorem kiCap5InitCode_progSmallC {r_A : ℕ} (j : Fin 8) (caps : KiCaps)
    (hSmall : ∀ c : Fin 5, caps c < immCapC) :
    ProgSmallC (kiCap5InitCode (r_A := r_A) j caps) := by
  simp [kiCap5InitCode, ProgSmallC, InstrSmallC, regSmall_kiCapReg, hSmall]

theorem kiCap5InitCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime basePC : ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (j : Fin 8) (caps : KiCaps)
    (hFit : ∀ c : Fin 5, Fits w (caps c))
    (hProg : ProgAt p basePC (kiCap5InitCode j caps))
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = basePC) (hGInv : GlobalStateInv w c)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      c'.pc = basePC + 5 ∧
      (∀ k : Fin 5, c'.data.regs (kiCapReg j k) = caps k) ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.time = c.time + 5 ∧
      (∀ rg : Fin (linkRegs rChain r_A), (∀ k : Fin 5, rg ≠ kiCapReg j k) →
        c'.data.regs rg = c.data.regs rg) := by
  let pairs : List (Fin (linkRegs rChain r_A) × ℕ) :=
    [(kiCapReg j 0, caps 0), (kiCapReg j 1, caps 1), (kiCapReg j 2, caps 2),
     (kiCapReg j 3, caps 3), (kiCapReg j 4, caps 4)]
  have hD := AutoFlatlinkStep.constInstrs_dnq (w := w) (maxTime := maxTime) pairs c hProg hpc
    (by simp [pairs, hFit]) hTime
  have hNe : ∀ a b : Fin 5, a ≠ b → kiCapReg (r_A := r_A) j a ≠ kiCapReg j b :=
    fun _ _ h => (kiCapReg_injective j).ne h
  have hFr : ∀ rg : Fin (linkRegs rChain r_A), (∀ k : Fin 5, rg ≠ kiCapReg j k) →
      AutoFlatlinkStep.applyConsts c.data.regs pairs rg = c.data.regs rg := fun rg hrg =>
    AutoFlatlinkStep.applyConsts_eq_of_not_mem c.data.regs pairs rg (by
      rintro ⟨a, v⟩ hm; simp only [pairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hrg _)
  refine ⟨_, hD.ramExec_eq,
    ki_mkGInv_frame (P := fun rg => ∀ k : Fin 5, rg ≠ kiCapReg j k) hGInv hFr
      (fun _ => reg_ne_of_val (by kikc_val)) (fun _ => reg_ne_of_val (by kikc_val))
      (fun _ => reg_ne_of_val (by kikc_val)) (fun cls _ => capReg_ne_fR cls _)
      hGInv.hMemFits hGInv.hTouched,
    rfl, fun k => ?_, rfl, rfl, rfl, hFr⟩
  fin_cases k <;>
    simp [pairs, AutoFlatlinkStep.applyConsts, Function.update_of_ne, hNe]

/-- 28-instruction 5-cap + wire-length guard for `KeyIndQuery S` at stage `j` (max `21` steps on
every path): enforces `regALen ≤ nMax + 1` and decrements active `kiCapReg j 0..4` matching
`kiCapStep nMax caps kq`, jumping to `abortPC` on failure or `passPC` on success. -/
@[expose] def kiCap5GuardCode {r_A : ℕ} (j : Fin 8) (nMax basePC abortPC passPC : ℕ) :
    RAMProgram (linkRegs rChain r_A) :=
  [ .const regTmp1 (nMax + 1),
    .branch (.lt regTmp1 regALen) abortPC,
    .branch (.eq (kiCapReg j 0) regZero) abortPC,
    .bin .sub (kiCapReg j 0) (kiCapReg j 0) regOne,
    .load regTmp1 regAPtr,
    .const regTmp2 2047,
    .bin .and regTmp2 regTmp1 regTmp2,
    .const regTmp1 431,
    .branch (.eq regTmp2 regTmp1) (basePC + 25),
    .branch (.eq (kiCapReg j 1) regZero) abortPC,
    .bin .sub (kiCapReg j 1) (kiCapReg j 1) regOne,
    .load regTmp1 regAPtr,
    .const regTmp2 507,
    .bin .and regTmp2 regTmp1 regTmp2,
    .const regTmp1 107,
    .branch (.eq regTmp2 regTmp1) (basePC + 22),
    .const regTmp1 123,
    .branch (.eq regTmp2 regTmp1) (basePC + 19),
    .jump passPC,
    .branch (.eq (kiCapReg j 4) regZero) abortPC,
    .bin .sub (kiCapReg j 4) (kiCapReg j 4) regOne,
    .jump passPC,
    .branch (.eq (kiCapReg j 3) regZero) abortPC,
    .bin .sub (kiCapReg j 3) (kiCapReg j 3) regOne,
    .jump passPC,
    .branch (.eq (kiCapReg j 2) regZero) abortPC,
    .bin .sub (kiCapReg j 2) (kiCapReg j 2) regOne,
    .jump passPC ]

@[simp] theorem kiCap5GuardCode_length {r_A : ℕ} (j : Fin 8) (nMax basePC abortPC passPC : ℕ) :
    (kiCap5GuardCode (r_A := r_A) j nMax basePC abortPC passPC).length = 28 := rfl

theorem kiCap5GuardCode_progAllowed {r_A : ℕ} {tgtOK : ℕ → Prop} (j : Fin 8)
    (nMax basePC abortPC passPC : ℕ)
    (hAb : tgtOK abortPC) (hPass : tgtOK passPC)
    (h19 : tgtOK (basePC + 19)) (h22 : tgtOK (basePC + 22)) (h25 : tgtOK (basePC + 25)) :
    ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
      (kiCap5GuardCode j nMax basePC abortPC passPC) := by
  have p16 : isProtectedCapReg (regTmp1 (r_R := rChain) (r_A := r_A)) = false := rfl
  have p17 : isProtectedCapReg (regTmp2 (r_R := rChain) (r_A := r_A)) = false := rfl
  simp [kiCap5GuardCode, ProgAllowed, InstrAllowed, p16, p17, isProtectedCapReg_kiCapReg,
    hAb, hPass, h19, h22, h25]

theorem kiCap5GuardCode_progSmallC {r_A : ℕ} (j : Fin 8) (nMax basePC abortPC passPC : ℕ)
    (hN : nMax + 1 < immCapC) (hEnd : basePC + 28 < immCapC)
    (hAb : abortPC < immCapC) (hPass : passPC < immCapC) :
    ProgSmallC (kiCap5GuardCode (r_A := r_A) j nMax basePC abortPC passPC) := by
  have h2047 : (2047 : ℕ) < immCapC := by unfold immCapC; decide
  have h431 : (431 : ℕ) < immCapC := by unfold immCapC; decide
  have h507 : (507 : ℕ) < immCapC := by unfold immCapC; decide
  have h107 : (107 : ℕ) < immCapC := by unfold immCapC; decide
  have h123 : (123 : ℕ) < immCapC := by unfold immCapC; decide
  have h19 : basePC + 19 < immCapC := by omega
  have h22 : basePC + 22 < immCapC := by omega
  have h25 : basePC + 25 < immCapC := by omega
  have hR0  : RegSmall (regZero (r_R := rChain) (r_A := r_A)) = true := rfl
  have hR1  : RegSmall (regOne (r_R := rChain) (r_A := r_A)) = true := rfl
  have hR10 : RegSmall (regAPtr (r_R := rChain) (r_A := r_A)) = true := rfl
  have hR11 : RegSmall (regALen (r_R := rChain) (r_A := r_A)) = true := rfl
  have hR16 : RegSmall (regTmp1 (r_R := rChain) (r_A := r_A)) = true := rfl
  have hR17 : RegSmall (regTmp2 (r_R := rChain) (r_A := r_A)) = true := rfl
  simp [kiCap5GuardCode, ProgSmallC, InstrSmallC, hN, h2047, h431, h507, h107, h123,
    h19, h22, h25, hAb, hPass, hR0, hR1, hR10, hR11, hR16, hR17, regSmall_kiCapReg]

set_option maxHeartbeats 800000 in
/-- Exact execution theorem for `kiCap5GuardCode` (`≤ 21` steps on every path):
* When `kiCapStep nMax caps kq = some caps'`, reaches `passPC` with `kiCapReg j k = caps' k`.
* When `kiCapStep nMax caps kq = none`, reaches `abortPC`.
In both cases `GlobalStateInv`, memory, queries, and all registers outside `{regTmp1, regTmp2}` ∪
`{kiCapReg j 0..4}` are preserved. -/
theorem kiCap5GuardCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {r_A w slotWords maxTime nMax basePC abortPC passPC : ℕ}
    {p : RAMProgram (linkRegs rChain r_A)}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hFitN1 : Fits w (nMax + 1))
    (hProg : ProgAt p basePC (kiCap5GuardCode j nMax basePC abortPC passPC))
    (kq : KeyIndQuery S) (caps : KiCaps)
    (c : RAMCfg (linkRegs rChain r_A))
    (hpc : c.pc = basePC)
    (hGInv : GlobalStateInv w c)
    (hCaps : ∀ k : Fin 5, c.data.regs (kiCapReg j k) = caps k)
    (hFitCaps : ∀ k : Fin 5, Fits w (caps k))
    (hALen : c.data.regs regALen = (BitCodec.encode kq).length + 1)
    (hAPFit : c.data.regs regAPtr < 15 * bankSz w)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) =
      true :: BitCodec.encode kq)
    (hTime : c.time + 21 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧
      (match kiCapStep nMax caps kq with
       | some caps' => c'.pc = passPC ∧ ∀ k : Fin 5, c'.data.regs (kiCapReg j k) = caps' k
       | none => c'.pc = abortPC) ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.time ≤ c.time + 21 ∧
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ≠ regTmp1 → rg ≠ regTmp2 → (∀ k : Fin 5, rg ≠ kiCapReg j k) →
        c'.data.regs rg = c.data.regs rg) := by
  have hw64 : 64 ≤ w := G_geom.hw_lo
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hAt : ∀ i (hi : i < 28),
      p[basePC + i]? = some (kiCap5GuardCode (r_A := r_A) j nMax basePC abortPC passPC)[i] :=
    fun i hi => by simpa [kiCap5GuardCode] using hProg i hi
  have hSlice : ∀ (off : ℕ) (sub : RAMProgram (linkRegs rChain r_A)) (hLe : off + sub.length ≤ 28),
      (∀ i (hi : i < sub.length),
        (kiCap5GuardCode (r_A := r_A) j nMax basePC abortPC passPC)[off + i]'(by simp [kiCap5GuardCode_length]; omega) = sub[i]'hi) →
      ProgAt p (basePC + off) sub := fun off sub hLe hEq i hi => by
    rw [Nat.add_assoc, hAt (off + i) (by omega)]; exact congrArg some (hEq i hi)
  obtain ⟨hRoIff, hSendIff, hRecvIff⟩ := ki_mask_classify_canon (by omega) kq hUnp
  have hNeCap : ∀ a b : Fin 5, a ≠ b → kiCapReg (r_A := r_A) j a ≠ kiCapReg j b :=
    fun _ _ h => (kiCapReg_injective j).ne h
  have hFitAnd : ∀ a b : ℕ, Fits w b → Fits w (a &&& b) := fun _ _ hb =>
    lt_of_le_of_lt Nat.and_le_right hb
  have hFitSub1 : ∀ a : ℕ, Fits w a → Fits w (a - 1) := fun _ ha => by unfold Fits at ha ⊢; omega
  have hT12 : (regTmp1 (r_R := rChain) (r_A := r_A)) ≠ regTmp2 := sysReg_ne (by decide)
  have mkGInv : ∀ (c' : RAMCfg (linkRegs rChain r_A)),
      c'.data.mem = c.data.mem →
      (∀ rg : Fin (linkRegs rChain r_A),
        rg ≠ regTmp1 → rg ≠ regTmp2 → (∀ k : Fin 5, rg ≠ kiCapReg j k) →
        c'.data.regs rg = c.data.regs rg) →
      (∀ a ∈ c'.touched, a < 15 * bankSz w) → GlobalStateInv w c' := fun c' hm hfr ht =>
    ki_mkGInv_frame (P := fun rg => rg ≠ regTmp1 ∧ rg ≠ regTmp2 ∧ ∀ k : Fin 5, rg ≠ kiCapReg j k)
      hGInv (fun rg h => hfr rg h.1 h.2.1 h.2.2)
      ⟨reg_ne_of_val (by kikc_val), reg_ne_of_val (by kikc_val), fun _ => reg_ne_of_val (by kikc_val)⟩
      ⟨reg_ne_of_val (by kikc_val), reg_ne_of_val (by kikc_val), fun _ => reg_ne_of_val (by kikc_val)⟩
      ⟨reg_ne_of_val (by kikc_val), reg_ne_of_val (by kikc_val), fun _ => reg_ne_of_val (by kikc_val)⟩
      (fun cls => ⟨reg_ne_of_val (by kikc_val), reg_ne_of_val (by kikc_val), fun _ => capReg_ne_fR cls _⟩)
      (hm ▸ hGInv.hMemFits) ht
  let w0 := c.data.mem (c.data.regs regAPtr)
  have loadMask : ∀ (off mask cmp : ℕ) (cIn : RAMCfg (linkRegs rChain r_A)),
      p[basePC + off]? = some (.load regTmp1 regAPtr) →
      p[basePC + (off + 1)]? = some (.const regTmp2 mask) →
      p[basePC + (off + 2)]? = some (.bin .and regTmp2 regTmp1 regTmp2) →
      p[basePC + (off + 3)]? = some (.const regTmp1 cmp) →
      Fits w mask → Fits w cmp → cIn.pc = basePC + off →
      cIn.data.regs regAPtr = c.data.regs regAPtr → cIn.data.mem = c.data.mem →
      cIn.queries = c.queries → (∀ a ∈ cIn.touched, a < 15 * bankSz w) → cIn.time + 4 ≤ maxTime →
      ∃ cOut : RAMCfg (linkRegs rChain r_A),
        AutoFlatlinkStep.DetNonQuery w p maxTime cIn cOut ∧
        cOut.pc = basePC + (off + 4) ∧ cOut.data.mem = c.data.mem ∧ cOut.queries = c.queries ∧
        cOut.time = cIn.time + 4 ∧ (∀ a ∈ cOut.touched, a < 15 * bankSz w) ∧
        cOut.data.regs regTmp1 = cmp ∧ cOut.data.regs regTmp2 = w0 &&& mask ∧
        (∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → cOut.data.regs rg = cIn.data.regs rg) := by
    intro off mask cmp cIn hP0 hP1 hP2 hP3 hFm hFc hpcI hAPI hmI hqI htI htmI
    have d0123 :=
      ((((AutoFlatlinkStep.dnq_load (w := w) (maxTime := maxTime) cIn (by rw [hpcI]; exact hP0) hAPI (by rw [hmI]) (by omega)).trans
        (AutoFlatlinkStep.dnq_const _ (by dsimp; rw [hpcI, Nat.add_assoc]; exact hP1) hFm (by dsimp; omega))).trans
        (AutoFlatlinkStep.dnq_bin (v := w0 &&& mask) _ (by dsimp; rw [hpcI, Nat.add_assoc]; exact hP2)
          (by simp [RAMData.set, Function.update_of_ne hT12, RAMBinOp.eval, w0]) (hFitAnd _ _ hFm) (by dsimp; omega))).trans
        (AutoFlatlinkStep.dnq_const _ (by dsimp; rw [hpcI, Nat.add_assoc]; exact hP3) hFc (by dsimp; omega)))
    refine ⟨_, d0123, by simp [hpcI]; omega, hmI, hqI, by simp,
      fun a ha => by rcases Finset.mem_insert.1 ha with rfl | h; exact hAPFit; exact htI a h,
      by simp [RAMData.set], by simp [RAMData.set, Function.update_of_ne hT12.symm],
      fun rg h1 h2 => by simp [RAMData.set, Function.update_of_ne h1, Function.update_of_ne h2]⟩
  have finishTail : ∀ (k : Fin 5) (off : ℕ) (curCaps : KiCaps) (cIn : RAMCfg (linkRegs rChain r_A)),
      AutoFlatlinkStep.DetNonQuery w p maxTime c cIn →
      ProgAt p (basePC + off) [.branch (.eq (kiCapReg j k) regZero) abortPC,
        .bin .sub (kiCapReg j k) (kiCapReg j k) regOne, .jump passPC] →
      cIn.pc = basePC + off → cIn.data.mem = c.data.mem → cIn.queries = c.queries →
      cIn.time + 3 ≤ c.time + 21 → (∀ a ∈ cIn.touched, a < 15 * bankSz w) →
      (∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → (∀ m : Fin 5, rg ≠ kiCapReg j m) → cIn.data.regs rg = c.data.regs rg) →
      (∀ m : Fin 5, cIn.data.regs (kiCapReg j m) = curCaps m) →
      Fits w (curCaps k - 1) →
      kiCapStep nMax caps kq = (if curCaps k = 0 then none else some (Function.update curCaps k (curCaps k - 1))) →
      ∃ c' : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        GlobalStateInv w c' ∧
        (match kiCapStep nMax caps kq with
         | some caps' => c'.pc = passPC ∧ ∀ m : Fin 5, c'.data.regs (kiCapReg j m) = caps' m
         | none => c'.pc = abortPC) ∧
        c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.time ≤ c.time + 21 ∧
        (∀ rg : Fin (linkRegs rChain r_A), rg ≠ regTmp1 → rg ≠ regTmp2 →
          (∀ m : Fin 5, rg ≠ kiCapReg j m) → c'.data.regs rg = c.data.regs rg) := by
    intro k off curCaps cIn hRun hPT hpcI hmI hqI htmI htI hFrI hCapsI hFk hStep
    have hZ := (hFrI regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))
      fun m => (kiCapReg_ne_sys j m 0 (by decide)).symm).trans hGInv.hZero
    have h1 := (hFrI regOne (sysReg_ne (by decide)) (sysReg_ne (by decide))
      fun m => (kiCapReg_ne_sys j m 1 (by decide)).symm).trans hGInv.hOne
    have hDec := AutoFlatlinkStep.capDecJump_dnq (maxTime := maxTime) (kiCapReg j k) regZero regOne cIn hPT hpcI hZ h1
      (by rw [hCapsI k]; exact hFk) (by omega)
    rw [hCapsI k] at hDec
    by_cases hZk : curCaps k = 0
    · simp only [hZk, ↓reduceIte] at hDec hStep
      exact ⟨_, (hRun.trans hDec).ramExec_eq, mkGInv _ hmI hFrI htI, by rw [hStep], hmI, hqI, by dsimp; omega, hFrI⟩
    · simp only [hZk, ↓reduceIte] at hDec hStep
      have hFrE : ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → (∀ m : Fin 5, rg ≠ kiCapReg j m) →
          (cIn.data.set (kiCapReg j k) (curCaps k - 1)).regs rg = c.data.regs rg := fun rg h1 h2 hm => by
        simp [RAMData.set, Function.update_of_ne (hm k), hFrI rg h1 h2 hm]
      refine ⟨_, (hRun.trans hDec).ramExec_eq, mkGInv _ hmI hFrE htI, ?_, hmI, hqI, by dsimp; omega, hFrE⟩
      rw [hStep]
      refine ⟨rfl, fun m => ?_⟩
      by_cases hmk : m = k
      · subst hmk; simp [RAMData.set]
      · simp [RAMData.set, Function.update_of_ne (hNeCap m k hmk), Function.update_of_ne hmk, hCapsI m]
  -- Step 0: regTmp1 := nMax + 1
  have d0 := AutoFlatlinkStep.dnq_const (maxTime := maxTime) c (by rw [hpc]; exact hAt 0 (by decide)) hFitN1 (by omega)
  let c1 : RAMCfg (linkRegs rChain r_A) := ⟨c.pc + 1, c.data.set regTmp1 (nMax + 1), c.time + 1, c.queries, c.touched⟩
  have hFr1 : ∀ rg, rg ≠ regTmp1 → c1.data.regs rg = c.data.regs rg := fun rg h => by
    simp [c1, RAMData.set, Function.update_of_ne h]
  by_cases hLen : (BitCodec.encode kq).length ≤ nMax
  · have d1 := AutoFlatlinkStep.dnq_branch_lt_false (w := w) (maxTime := maxTime) c1
      (by simp [c1, hpc]; exact hAt 1 (by decide))
      (by rw [hFr1 regALen (sysReg_ne (by decide)), hALen]; simp [c1, RAMData.set]; omega) (by dsimp [c1]; omega)
    let c2 : RAMCfg (linkRegs rChain r_A) := ⟨c1.pc + 1, c1.data, c1.time + 1, c1.queries, c1.touched⟩
    have hD2 : AutoFlatlinkStep.DetNonQuery w p maxTime c c2 := d0.trans d1
    have hDec0 := AutoFlatlinkStep.capDecFall_dnq (w := w) (maxTime := maxTime) (abortPC := abortPC) (kiCapReg j 0) regZero regOne c2
      (hSlice 2 _ (by simp) fun idx hi => by simp only [List.length_cons, List.length_nil] at hi; interval_cases idx <;> rfl)
      (by simp [c2, c1, hpc])
      ((hFr1 regZero (sysReg_ne (by decide))).trans hGInv.hZero)
      ((hFr1 regOne (sysReg_ne (by decide))).trans hGInv.hOne)
      (by rw [show c2.data.regs (kiCapReg j 0) = caps 0 from (hFr1 _ (kiCapReg_ne_sys j 0 16 (by decide))).trans (hCaps 0)]
          exact hFitSub1 _ (hFitCaps 0)) (by dsimp [c2, c1]; omega)
    have hCap0Eq : c2.data.regs (kiCapReg j 0) = caps 0 :=
      (hFr1 _ (kiCapReg_ne_sys j 0 16 (by decide))).trans (hCaps 0)
    rw [hCap0Eq] at hDec0
    by_cases hZ0 : caps 0 = 0
    · simp only [hZ0, ↓reduceIte] at hDec0
      exact ⟨_, (hD2.trans hDec0).ramExec_eq, mkGInv _ rfl (fun rg h1 _ _ => hFr1 rg h1) hGInv.hTouched,
        by simp [kiCapStep, hLen, hZ0], rfl, rfl, by dsimp [c2, c1]; omega, fun rg h1 _ _ => hFr1 rg h1⟩
    · simp only [hZ0, ↓reduceIte] at hDec0
      let cap0 : KiCaps := Function.update caps 0 (caps 0 - 1)
      let c4 : RAMCfg (linkRegs rChain r_A) := ⟨basePC + 2 + 2, c2.data.set (kiCapReg j 0) (caps 0 - 1), c2.time + 2, c2.queries, c2.touched⟩
      have hD4 : AutoFlatlinkStep.DetNonQuery w p maxTime c c4 := hD2.trans hDec0
      have hFr4 : ∀ rg, rg ≠ regTmp1 → rg ≠ kiCapReg j 0 → c4.data.regs rg = c.data.regs rg := fun rg h1 h0 => by
        simp [c4, c2, RAMData.set, Function.update_of_ne h0, hFr1 rg h1]
      have hCaps4 : ∀ m : Fin 5, c4.data.regs (kiCapReg j m) = cap0 m := fun m => by
        by_cases hm : m = 0
        · subst hm; simp [c4, cap0, RAMData.set]
        · simp [cap0, Function.update_of_ne hm, hFr4 _ (kiCapReg_ne_sys j m 16 (by decide)) (hNeCap m 0 hm), hCaps m]
      obtain ⟨c8, hD48, hpc8, hm8, hq8, ht8, htc8, hT1_8, hT2_8, hFr8⟩ := loadMask 4 2047 431 c4
        (hAt 4 (by decide)) (hAt 5 (by decide)) (hAt 6 (by decide)) (hAt 7 (by decide))
        (by unfold Fits; omega) (by unfold Fits; omega) (by dsimp [c4])
        (hFr4 regAPtr (sysReg_ne (by decide)) (kiCapReg_ne_sys j 0 10 (by decide)).symm)
        rfl rfl hGInv.hTouched (by dsimp [c4, c2, c1]; omega)
      have hD8 := hD4.trans hD48
      have hFr8All : ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → (∀ m : Fin 5, rg ≠ kiCapReg j m) →
          c8.data.regs rg = c.data.regs rg := fun rg h1 h2 hm => (hFr8 rg h1 h2).trans (hFr4 rg h1 (hm 0))
      have hCaps8 : ∀ m : Fin 5, c8.data.regs (kiCapReg j m) = cap0 m := fun m =>
        (hFr8 _ (kiCapReg_ne_sys j m 16 (by decide)) (kiCapReg_ne_sys j m 17 (by decide))).trans (hCaps4 m)
      by_cases hRo : isKeyIndRoQuery (.inr kq)
      · have d8 := AutoFlatlinkStep.dnq_branch_eq_true (w := w) (maxTime := maxTime) c8
          (by rw [hpc8]; exact hAt 8 (by decide)) (by rw [hT2_8, hT1_8, hRoIff.2 hRo]) (by dsimp [c4, c2, c1] at ht8; omega)
        exact finishTail 2 25 cap0 _ (hD8.trans d8)
          (hSlice 25 _ (by simp) fun idx hi => by simp only [List.length_cons, List.length_nil] at hi; interval_cases idx <;> rfl)
          rfl hm8 hq8 (by dsimp [c4, c2, c1] at ht8 ⊢; omega) htc8 hFr8All hCaps8
          (hFitSub1 _ (by simpa [cap0] using hFitCaps 2))
          (by unfold kiCapStep; simp only [hLen, hZ0, hRo, ↓reduceIte]; rfl)
      · have d8 := AutoFlatlinkStep.dnq_branch_eq_false (w := w) (maxTime := maxTime) c8
          (by rw [hpc8]; exact hAt 8 (by decide)) (by rw [hT2_8, hT1_8]; exact fun h => hRo (hRoIff.1 h))
          (by dsimp [c4, c2, c1] at ht8; omega)
        let c9 : RAMCfg (linkRegs rChain r_A) := ⟨c8.pc + 1, c8.data, c8.time + 1, c8.queries, c8.touched⟩
        have hD9 : AutoFlatlinkStep.DetNonQuery w p maxTime c c9 := hD8.trans d8
        have hDec1 := AutoFlatlinkStep.capDecFall_dnq (w := w) (maxTime := maxTime) (abortPC := abortPC) (kiCapReg j 1) regZero regOne c9
          (hSlice 9 _ (by simp) fun idx hi => by simp only [List.length_cons, List.length_nil] at hi; interval_cases idx <;> rfl)
          (by simp [c9, hpc8])
          ((hFr8All regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))
            fun m => (kiCapReg_ne_sys j m 0 (by decide)).symm).trans hGInv.hZero)
          ((hFr8All regOne (sysReg_ne (by decide)) (sysReg_ne (by decide))
            fun m => (kiCapReg_ne_sys j m 1 (by decide)).symm).trans hGInv.hOne)
          (by rw [show c9.data.regs (kiCapReg j 1) = cap0 1 from hCaps8 1]; exact hFitSub1 _ (by simpa [cap0] using hFitCaps 1))
          (by dsimp [c9, c4, c2, c1] at ht8 ⊢; omega)
        rw [show c9.data.regs (kiCapReg j 1) = cap0 1 from hCaps8 1] at hDec1
        by_cases hZ1 : cap0 1 = 0
        · simp only [hZ1, ↓reduceIte] at hDec1
          have hStep : kiCapStep nMax caps kq = none := by
            unfold kiCapStep; simp only [hLen, hZ0, hRo, ↓reduceIte]
            change (if cap0 1 = 0 then none else _) = none; simp [hZ1]
          exact ⟨_, (hD9.trans hDec1).ramExec_eq, mkGInv _ hm8 hFr8All htc8, by rw [hStep],
            hm8, hq8, by dsimp [c9, c4, c2, c1] at ht8 ⊢; omega, hFr8All⟩
        · simp only [hZ1, ↓reduceIte] at hDec1
          let cap1 : KiCaps := Function.update cap0 1 (cap0 1 - 1)
          let c11 : RAMCfg (linkRegs rChain r_A) := ⟨basePC + 9 + 2, c9.data.set (kiCapReg j 1) (cap0 1 - 1), c9.time + 2, c9.queries, c9.touched⟩
          have hD11 : AutoFlatlinkStep.DetNonQuery w p maxTime c c11 := hD9.trans hDec1
          have hFr11 : ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → (∀ m : Fin 5, rg ≠ kiCapReg j m) →
              c11.data.regs rg = c.data.regs rg := fun rg h1 h2 hm => by
            simp [c11, c9, RAMData.set, Function.update_of_ne (hm 1), hFr8All rg h1 h2 hm]
          have hCaps11 : ∀ m : Fin 5, c11.data.regs (kiCapReg j m) = cap1 m := fun m => by
            by_cases hm : m = 1
            · subst hm; simp [c11, cap1, RAMData.set]
            · simp [c11, c9, cap1, RAMData.set, Function.update_of_ne (hNeCap m 1 hm), Function.update_of_ne hm, hCaps8 m]
          obtain ⟨c15, hD115, hpc15, hm15, hq15, ht15, htc15, hT1_15, hT2_15, hFr15⟩ := loadMask 11 507 107 c11
            (hAt 11 (by decide)) (hAt 12 (by decide)) (hAt 13 (by decide)) (hAt 14 (by decide))
            (by unfold Fits; omega) (by unfold Fits; omega) (by dsimp [c11])
            (hFr11 regAPtr (sysReg_ne (by decide)) (sysReg_ne (by decide)) fun m => (kiCapReg_ne_sys j m 10 (by decide)).symm)
            hm8 hq8 htc8 (by dsimp [c11, c9, c4, c2, c1] at ht8 ⊢; omega)
          have hD15 := hD11.trans hD115
          have hFr15All : ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → (∀ m : Fin 5, rg ≠ kiCapReg j m) →
              c15.data.regs rg = c.data.regs rg := fun rg h1 h2 hm => (hFr15 rg h1 h2).trans (hFr11 rg h1 h2 hm)
          have hCaps15 : ∀ m : Fin 5, c15.data.regs (kiCapReg j m) = cap1 m := fun m =>
            (hFr15 _ (kiCapReg_ne_sys j m 16 (by decide)) (kiCapReg_ne_sys j m 17 (by decide))).trans (hCaps11 m)
          by_cases hSend : isKeyIndSendQuery (.inr kq)
          · have d15 := AutoFlatlinkStep.dnq_branch_eq_true (w := w) (maxTime := maxTime) c15
              (by rw [hpc15]; exact hAt 15 (by decide)) (by rw [hT2_15, hT1_15, hSendIff.2 hSend])
              (by dsimp [c11, c9, c4, c2, c1] at ht8 ht15 ⊢; omega)
            exact finishTail 3 22 cap1 _ (hD15.trans d15)
              (hSlice 22 _ (by simp) fun idx hi => by simp only [List.length_cons, List.length_nil] at hi; interval_cases idx <;> rfl)
              rfl hm15 hq15 (by dsimp [c11, c9, c4, c2, c1] at ht8 ht15 ⊢; omega) htc15 hFr15All hCaps15
              (hFitSub1 _ (by simpa [cap1, cap0] using hFitCaps 3))
              (by unfold kiCapStep; simp only [hLen, hZ0, hRo, ↓reduceIte]
                  change (if cap0 1 = 0 then none else if isKeyIndSendQuery (.inr kq) then _ else _) = _
                  simp only [hZ1, hSend, ↓reduceIte]; rfl)
          · have d15 := AutoFlatlinkStep.dnq_branch_eq_false (w := w) (maxTime := maxTime) c15
              (by rw [hpc15]; exact hAt 15 (by decide)) (by rw [hT2_15, hT1_15]; exact fun h => hSend (hSendIff.1 h))
              (by dsimp [c11, c9, c4, c2, c1] at ht8 ht15 ⊢; omega)
            let c16 : RAMCfg (linkRegs rChain r_A) := ⟨c15.pc + 1, c15.data, c15.time + 1, c15.queries, c15.touched⟩
            have d16 := AutoFlatlinkStep.dnq_const (w := w) (maxTime := maxTime) (d := regTmp1) (v := 123) c16
              (by dsimp [c16]; rw [hpc15]; exact hAt 16 (by decide))
              (by unfold Fits; omega) (by dsimp [c16, c11, c9, c4, c2, c1] at ht8 ht15 ⊢; omega)
            let c17 : RAMCfg (linkRegs rChain r_A) :=
              ⟨c15.pc + 1 + 1, c15.data.set regTmp1 123, c15.time + 1 + 1, c15.queries, c15.touched⟩
            have hD17 : AutoFlatlinkStep.DetNonQuery w p maxTime c c17 := (hD15.trans d15).trans d16
            have hFr17All : ∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → (∀ m : Fin 5, rg ≠ kiCapReg j m) →
                c17.data.regs rg = c.data.regs rg := fun rg h1 h2 hm => by
              simp [c17, RAMData.set, Function.update_of_ne h1, hFr15All rg h1 h2 hm]
            have hCaps17 : ∀ m : Fin 5, c17.data.regs (kiCapReg j m) = cap1 m := fun m => by
              simp [c17, RAMData.set, Function.update_of_ne (kiCapReg_ne_sys j m 16 (by decide)), hCaps15 m]
            have hT2_17 : c17.data.regs regTmp2 = w0 &&& 507 := by
              simp [c17, RAMData.set, Function.update_of_ne hT12.symm, hT2_15]
            have hT1_17 : c17.data.regs regTmp1 = 123 := by simp [c17, RAMData.set]
            by_cases hRecv : isKeyIndRecvQuery (.inr kq)
            · have d17 := AutoFlatlinkStep.dnq_branch_eq_true (w := w) (maxTime := maxTime) c17
                (by simp [c17, hpc15]; exact hAt 17 (by decide)) (by rw [hT2_17, hT1_17, hRecvIff.2 hRecv])
                (by dsimp [c17, c11, c9, c4, c2, c1] at ht8 ht15 ⊢; omega)
              exact finishTail 4 19 cap1 _ (hD17.trans d17)
                (hSlice 19 _ (by simp) fun idx hi => by simp only [List.length_cons, List.length_nil] at hi; interval_cases idx <;> rfl)
                rfl hm15 hq15 (by dsimp [c17, c11, c9, c4, c2, c1] at ht8 ht15 ⊢; omega) htc15 hFr17All hCaps17
                (hFitSub1 _ (by simpa [cap1, cap0] using hFitCaps 4))
                (by unfold kiCapStep; simp only [hLen, hZ0, hRo, ↓reduceIte]
                    change (if cap0 1 = 0 then none else if isKeyIndSendQuery (.inr kq) then _ else if isKeyIndRecvQuery (.inr kq) then _ else _) = _
                    simp only [hZ1, hSend, hRecv, ↓reduceIte]; rfl)
            · have d17 := AutoFlatlinkStep.dnq_branch_eq_false (w := w) (maxTime := maxTime) c17
                (by simp [c17, hpc15]; exact hAt 17 (by decide)) (by rw [hT2_17, hT1_17]; exact fun h => hRecv (hRecvIff.1 h))
                (by dsimp [c17, c11, c9, c4, c2, c1] at ht8 ht15 ⊢; omega)
              let c18 : RAMCfg (linkRegs rChain r_A) := ⟨c17.pc + 1, c17.data, c17.time + 1, c17.queries, c17.touched⟩
              have d18 := AutoFlatlinkStep.dnq_jump (w := w) (maxTime := maxTime) c18
                (by dsimp [c18, c17]; rw [hpc15]; exact hAt 18 (by decide))
                (by dsimp [c18, c17, c11, c9, c4, c2, c1] at ht8 ht15 ⊢; omega)
              have hStep : kiCapStep nMax caps kq = some cap1 := by
                unfold kiCapStep; simp only [hLen, hZ0, hRo, ↓reduceIte]
                change (if cap0 1 = 0 then none else if isKeyIndSendQuery (.inr kq) then _ else if isKeyIndRecvQuery (.inr kq) then _ else some cap1) = _
                simp [hZ1, hSend, hRecv]
              exact ⟨_, ((hD17.trans d17).trans d18).ramExec_eq, mkGInv _ hm15 hFr17All htc15,
                by rw [hStep]; exact ⟨rfl, hCaps17⟩, hm15, hq15,
                by dsimp [c18, c17, c11, c9, c4, c2, c1] at ht8 ht15 ⊢; omega, hFr17All⟩
  · have d1 := AutoFlatlinkStep.dnq_branch_lt_true (w := w) (maxTime := maxTime) c1
      (by simp [c1, hpc]; exact hAt 1 (by decide))
      (by rw [hFr1 regALen (sysReg_ne (by decide)), hALen]; simp [c1, RAMData.set]; omega) (by dsimp [c1]; omega)
    exact ⟨_, (d0.trans d1).ramExec_eq, mkGInv _ rfl (fun rg h1 _ _ => hFr1 rg h1) hGInv.hTouched,
      by simp [kiCapStep, hLen], rfl, rfl, by dsimp [c1]; omega, fun rg h1 _ _ => hFr1 rg h1⟩

end KiCap5Guard2

/-! ## §2. Semantic `kiFilterTree`, `kindUnfilteredEval`, `kiKindEval`, & Observational Bridge -/

section KiFilterSemantics

private theorem lawful_bhRange_ki (S : Setup) (ℓ : ℕ) (t : (BhG S ℓ).Domain) :
    @LawfulBitCodec ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t) := by
  rcases t with (kq | ⟨_⟩) | ⟨_, (((_ | _) | _) | _) | _⟩
  · exact Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_keyIndResponse
  · lawful_codec
  · lawful_codec
  · lawful_codec
  · lawful_codec
  · lawful_codec
  · have := lawful_party; have := lawful_publicKey; have := lawful_identityKey
    lawful_codec

private theorem bhGA_pair_encode_eq_append (S : Setup) (ℓ : ℕ)
    (gq : (BhGA S ℓ).Domain) (ans : (BhGA S ℓ).Range gq) :
    BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
      BitCodec.encode gq ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec gq) ans := by
  rcases gq with (kq | ⟨_⟩) | ⟨i, (((trq | chq) | dlq) | ijq) | crq⟩
  · rfl
  · rfl
  · exact congrArg (true :: ·) (List.append_assoc (BitCodec.encode i)
      (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inl trq))) : (CryptoVerification.E2E.RAM.SessG ℓ).Domain))
      (@BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec
        (Sum.inr (i, Sum.inl (Sum.inl (Sum.inl (Sum.inl trq)))) : (BhGA S ℓ).Domain)) ans)).symm
  · exact congrArg (true :: ·) (List.append_assoc (BitCodec.encode i)
      (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inr chq))) : (CryptoVerification.E2E.RAM.SessG ℓ).Domain))
      (@BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec
        (Sum.inr (i, Sum.inl (Sum.inl (Sum.inl (Sum.inr chq)))) : (BhGA S ℓ).Domain)) ans)).symm
  · exact congrArg (true :: ·) (List.append_assoc (BitCodec.encode i)
      (BitCodec.encode (Sum.inl (Sum.inl (Sum.inr dlq)) : (CryptoVerification.E2E.RAM.SessG ℓ).Domain))
      (@BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec
        (Sum.inr (i, Sum.inl (Sum.inl (Sum.inr dlq))) : (BhGA S ℓ).Domain)) ans)).symm
  · exact congrArg (true :: ·) (List.append_assoc (BitCodec.encode i)
      (BitCodec.encode (Sum.inl (Sum.inr ijq) : (CryptoVerification.E2E.RAM.SessG ℓ).Domain))
      (@BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec
        (Sum.inr (i, Sum.inl (Sum.inr ijq)) : (BhGA S ℓ).Domain)) ans)).symm
  · exact congrArg (true :: ·) (List.append_assoc (BitCodec.encode i)
      (BitCodec.encode (Sum.inr crq : (CryptoVerification.E2E.RAM.SessG ℓ).Domain))
      (@BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec
        (Sum.inr (i, Sum.inr crq) : (BhGA S ℓ).Domain)) ans)).symm

/-- If `BitCodec.encode ⟨gq, ans⟩ = BitCodec.encode gq ++ outBits`, then
`(bhGame S ℓ).decR gq outBits = ans`. -/
theorem bhGame_decR_of_pair_encode {S : Setup} {ℓ : ℕ}
    {gq : (BhGA S ℓ).Domain} {ans : (BhGA S ℓ).Range gq} {outBits : List Bool}
    (hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
      BitCodec.encode gq ++ outBits) :
    (bhGame S ℓ).decR gq outBits = ans := by
  rw [bhGA_pair_encode_eq_append] at hEnc
  have hOut : outBits = @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec gq) ans :=
    (List.append_cancel_left hEnc).symm
  rw [hOut]
  have hL := lawful_bhRange_ki S ℓ gq
  dsimp only [bhGame, MainSecurity.nativeGameCodecR, MainSecurity.nativeGameCodec,
    MainSecurity.nativeWire, MainSecurity.WireCodec.decodeOut]
  have hDec := @Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.dec_enc
    ((BhG S ℓ).Range gq) (_root_.MainSecurity.OracleRangeCodec.codec gq) hL ans []
  rw [List.append_nil] at hDec
  rw [hDec]

/-! ### 2A. 5-Cap Semantic Filters (`kiFilterTree` & `kiFilterKI`) -/

/-- Semantic 5-cap + `nMax`-length filter over `unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)`,
matching `kiCap5GuardCode` 1-to-1 on every `KeyIndQuery S` emission and forwarding `MPrimGA`
unchanged. -/
@[expose] def kiFilterTree {ℓ : ℕ} {Pt : Type} {S : Setup} {α β : Type}
    (nMax : ℕ) (dflt : β) (t : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α) :
    KiCaps → (α → KiCaps → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) β) →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) β :=
  t.construct
    (fun a caps K => K a caps)
    (fun q _ ih caps K => match q with
      | .inl u =>
          (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl u)) :
            OracleComp _ _) >>= fun v => ih v caps K
      | .inr (.inl mp) =>
          (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inl mp))) :
            OracleComp _ _) >>= fun a => ih a caps K
      | .inr (.inr kq) =>
          match kiCapStep nMax caps kq with
          | none => pure dflt
          | some caps' =>
              (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr kq))) :
                OracleComp _ _) >>= fun a => ih a caps' K)

@[simp] theorem kiFilterTree_pure {ℓ : ℕ} {Pt : Type} {S : Setup} {α β : Type}
    (nMax : ℕ) (dflt : β) (a : α) (caps : KiCaps)
    (K : α → KiCaps → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) β) :
    kiFilterTree (ℓ := ℓ) (Pt := Pt) (S := S) nMax dflt (pure a) caps K = K a caps := rfl

theorem kiFilterTree_bind {ℓ : ℕ} {Pt : Type} {S : Setup} {α β γ : Type}
    (nMax : ℕ) (dflt : γ) (t : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α)
    (f : α → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) β)
    (caps : KiCaps)
    (K : β → KiCaps → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) γ) :
    kiFilterTree (ℓ := ℓ) (Pt := Pt) (S := S) nMax dflt (t >>= f) caps K =
      kiFilterTree nMax dflt t caps (fun a caps' => kiFilterTree nMax dflt (f a) caps' K) := by
  induction t using OracleComp.inductionOn generalizing caps with
  | pure a => rfl
  | query_bind q mx ih =>
      rcases q with u | (mp | kq)
      · simp only [bind_assoc, kiFilterTree, OracleComp.construct_query_bind]
        exact bind_congr fun v => ih v caps
      · simp only [bind_assoc, kiFilterTree, OracleComp.construct_query_bind]
        exact bind_congr fun a => ih a caps
      · simp only [bind_assoc, kiFilterTree, OracleComp.construct_query_bind]
        cases kiCapStep nMax caps kq with
        | none => rfl
        | some caps' => exact bind_congr fun a => ih a caps'

theorem kiFilterTree_allGameQueriesShortWhere {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {α β : Type} (ansG : KeyIndQuery S → ℕ) (nMax : ℕ) (dflt : β)
    (t : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α)
    (caps : KiCaps)
    (K : α → KiCaps → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) β)
    (hK : ∀ a caps', AllGameQueriesShortWhere (MPrimGA ℓ Pt) (keyIndSpec S)
      (mprimAnsBudget ℓ) ansG nMax (fun _ => True) (K a caps')) :
    AllGameQueriesShortWhere (MPrimGA ℓ Pt) (keyIndSpec S)
      (mprimAnsBudget ℓ) ansG nMax (fun _ => True)
      (kiFilterTree nMax dflt t caps K) := by
  induction t using OracleComp.inductionOn generalizing caps with
  | pure a => exact hK a caps
  | query_bind q mx ih =>
      rcases q with u | (mp | kq)
      · simp only [kiFilterTree, OracleComp.construct_query_bind]
        intro v; exact ih v caps
      · simp only [kiFilterTree, OracleComp.construct_query_bind]
        intro a _; exact ih a caps
      · simp only [kiFilterTree, OracleComp.construct_query_bind]
        cases hSt : kiCapStep nMax caps kq with
        | none => simp [AllGameQueriesShortWhere]
        | some caps' =>
            have hLen := (kiCapStep_le_and_dec hSt).1
            simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind]
            exact ⟨trivial, hLen, fun a _ => ih a caps'⟩

/-- Pure `keyIndSpec S` counterpart of `kiFilterTree` (after `simMPrimAdv` eliminates `MPrimGA`). -/
@[expose] def kiFilterKI {S : Setup} {α β : Type}
    (nMax : ℕ) (dflt : β) (t : OracleComp (unifSpec + keyIndSpec S) α) :
    KiCaps → (α → KiCaps → OracleComp (unifSpec + keyIndSpec S) β) →
      OracleComp (unifSpec + keyIndSpec S) β :=
  t.construct
    (fun a caps K => K a caps)
    (fun q _ ih caps K => match q with
      | .inl u =>
          (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) :
            OracleComp _ _) >>= fun v => ih v caps K
      | .inr kq =>
          match kiCapStep nMax caps kq with
          | none => pure dflt
          | some caps' =>
              (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) :
                OracleComp _ _) >>= fun a => ih a caps' K)

@[simp] theorem kiFilterKI_pure {S : Setup} {α β : Type}
    (nMax : ℕ) (dflt : β) (a : α) (caps : KiCaps)
    (K : α → KiCaps → OracleComp (unifSpec + keyIndSpec S) β) :
    kiFilterKI (S := S) nMax dflt (pure a) caps K = K a caps := rfl

theorem kiFilterKI_bind {S : Setup} {α β γ : Type}
    (nMax : ℕ) (dflt : γ) (t : OracleComp (unifSpec + keyIndSpec S) α)
    (f : α → OracleComp (unifSpec + keyIndSpec S) β)
    (caps : KiCaps)
    (K : β → KiCaps → OracleComp (unifSpec + keyIndSpec S) γ) :
    kiFilterKI (S := S) nMax dflt (t >>= f) caps K =
      kiFilterKI nMax dflt t caps (fun a caps' => kiFilterKI nMax dflt (f a) caps' K) := by
  induction t using OracleComp.inductionOn generalizing caps with
  | pure a => rfl
  | query_bind q mx ih =>
      rcases q with u | kq
      · simp only [bind_assoc, kiFilterKI, OracleComp.construct_query_bind]
        exact bind_congr fun v => ih v caps
      · simp only [bind_assoc, kiFilterKI, OracleComp.construct_query_bind]
        cases kiCapStep nMax caps kq with
        | none => rfl
        | some caps' => exact bind_congr fun a => ih a caps'

private theorem kiFilterKI_query_bind_inl {S : Setup} {α β : Type}
    (nMax : ℕ) (dflt : β) (u : ℕ) (mx : Fin (u + 1) → OracleComp (unifSpec + keyIndSpec S) α)
    (caps : KiCaps) (K : α → KiCaps → OracleComp (unifSpec + keyIndSpec S) β) :
    kiFilterKI (S := S) nMax dflt
      ((liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) : OracleComp _ _) >>= mx)
      caps K =
      (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) : OracleComp _ _) >>=
        fun v => kiFilterKI nMax dflt (mx v) caps K := rfl

private theorem kiFilterKI_query_bind_inr {S : Setup} {α β : Type}
    (nMax : ℕ) (dflt : β) (kq : KeyIndQuery S)
    (mx : KeyIndResponse → OracleComp (unifSpec + keyIndSpec S) α)
    (caps : KiCaps) (K : α → KiCaps → OracleComp (unifSpec + keyIndSpec S) β) :
    kiFilterKI (S := S) nMax dflt
      ((liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) : OracleComp _ _) >>= mx)
      caps K =
      match kiCapStep nMax caps kq with
      | none => pure dflt
      | some caps' =>
          (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) : OracleComp _ _) >>=
            fun a => kiFilterKI nMax dflt (mx a) caps' K := rfl

private theorem kiFilterKI_query_inl {S : Setup} {β : Type}
    (nMax : ℕ) (dflt : β) (u : ℕ) (caps : KiCaps)
    (K : Fin (u + 1) → KiCaps → OracleComp (unifSpec + keyIndSpec S) β) :
    kiFilterKI (S := S) nMax dflt
      (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) : OracleComp _ _) caps K =
      (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) : OracleComp _ _) >>=
        fun v => K v caps := rfl

private theorem kiFilterKI_query_inr {S : Setup} {β : Type}
    (nMax : ℕ) (dflt : β) (kq : KeyIndQuery S) (caps : KiCaps)
    (K : KeyIndResponse → KiCaps → OracleComp (unifSpec + keyIndSpec S) β) :
    kiFilterKI (S := S) nMax dflt
      (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) : OracleComp _ _) caps K =
      match kiCapStep nMax caps kq with
      | none => pure dflt
      | some caps' =>
          (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) : OracleComp _ _) >>=
            fun a => K a caps' := rfl

private theorem kiFilterKI_of_probComp {S : Setup} {α β : Type}
    (nMax : ℕ) (dflt : β) (oa : ProbComp α) (caps : KiCaps)
    (K : α → KiCaps → OracleComp (unifSpec + keyIndSpec S) β) :
    kiFilterKI nMax dflt (liftM oa : OracleComp (unifSpec + keyIndSpec S) α) caps K =
      ((liftM oa : OracleComp (unifSpec + keyIndSpec S) α) >>= fun a => K a caps) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind u mx ih =>
      rw [liftM_bind, bind_assoc]
      change kiFilterKI nMax dflt
        ((liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) : OracleComp _ _) >>=
          fun v => (liftM (mx v) : OracleComp (unifSpec + keyIndSpec S) α)) caps K = _
      rw [kiFilterKI_bind, kiFilterKI_query_inl]
      exact bind_congr fun v => ih v

/-- `simMPrimAdv` commutes exactly with `kiFilterTree → kiFilterKI` on free trees. -/
theorem kiFilterTree_simMPrimAdv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {α β : Type}
    (MP : ModelPrimBundle ℓ Pt) (nMax : ℕ) (dflt : β)
    (t : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α) (caps : KiCaps)
    (K : α → KiCaps → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) β) :
    simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (kiFilterTree nMax dflt t caps K) =
      kiFilterKI nMax dflt (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) t) caps
        (fun a caps' => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (K a caps')) := by
  induction t using OracleComp.inductionOn generalizing caps with
  | pure a => rfl
  | query_bind q mx ih =>
      rcases q with u | (mp | kq)
      · simp only [kiFilterTree, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simMPrimAdv]
        change (liftM ((unifSpec + keyIndSpec S).query (.inl u)) >>= _) =
          kiFilterKI nMax dflt
            ((liftM ((unifSpec + keyIndSpec S).query (.inl u)) : OracleComp _ _) >>=
              fun v => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx v)) caps _
        rw [kiFilterKI_bind, kiFilterKI_query_inl]
        exact bind_congr fun v => ih v caps
      · simp only [kiFilterTree, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simMPrimAdv]
        rw [kiFilterKI_bind]
        rcases mp with pq | spq
        · simp only [kiFilterKI_of_probComp]
          exact bind_congr fun a => ih a caps
        · simp only [kiFilterKI_of_probComp]
          exact bind_congr fun a => ih a caps
      · simp only [kiFilterTree, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simMPrimAdv]
        change _ = kiFilterKI nMax dflt
          ((liftM ((unifSpec + keyIndSpec S).query (.inr kq)) : OracleComp _ _) >>=
            fun a => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a)) caps _
        rw [kiFilterKI_bind, kiFilterKI_query_inr]
        cases kiCapStep nMax caps kq with
        | none => simp
        | some caps' =>
            simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, simMPrimAdv]
            exact bind_congr fun a => ih a caps'

private theorem kiFilterKI_isQueryBoundP_aux {S : Setup} {α β : Type}
    (nMax : ℕ) (dflt : β) (idx : Fin 5)
    (P : (unifSpec + keyIndSpec S).Domain → Prop) [DecidablePred P]
    (hPUnif : ∀ u, ¬ P (.inl u))
    (hPDec : ∀ caps caps' kq, kiCapStep nMax caps kq = some caps' →
      (P (.inr kq) → 0 < caps idx ∧ caps' idx = caps idx - 1) ∧ caps' idx ≤ caps idx)
    (t : OracleComp (unifSpec + keyIndSpec S) α)
    (caps : KiCaps)
    (K : α → KiCaps → OracleComp (unifSpec + keyIndSpec S) β)
    (hK : ∀ a caps', IsQueryBoundP (K a caps') P (caps' idx)) :
    IsQueryBoundP (kiFilterKI nMax dflt t caps K) P (caps idx) := by
  induction t using OracleComp.inductionOn generalizing caps with
  | pure a => exact hK a caps
  | query_bind q mx ih =>
      rcases q with u | kq
      · simp only [kiFilterKI, OracleComp.construct_query_bind]
        rw [isQueryBoundP_query_bind_iff]
        simp only [hPUnif u, not_false_eq_true, true_or, ↓reduceIte, true_and]
        exact fun v => ih v caps
      · simp only [kiFilterKI, OracleComp.construct_query_bind]
        cases hSt : kiCapStep nMax caps kq with
        | none => exact isQueryBoundP_pure _ _ _
        | some caps' =>
            obtain ⟨hDec, hLe⟩ := hPDec caps caps' kq hSt
            rw [isQueryBoundP_query_bind_iff]
            by_cases hP : P (.inr kq)
            · obtain ⟨hPos, hEq⟩ := hDec hP
              simp only [hP, not_true_eq_false, false_or, ↓reduceIte]
              exact ⟨hPos, fun a => hEq ▸ ih a caps'⟩
            · simp only [hP, not_false_eq_true, true_or, ↓reduceIte, true_and]
              exact fun a => isQueryBoundP_mono_nat (ih a caps') hLe

/-- Unconditional `QueryBounded` (all 5 predicates of `HasQueryBound (KeyIndAdversary S)`) for
`kiFilterKI` initialized with `kiInitCaps S b_ki`. -/
theorem kiFilterKI_queryBounded {S : Setup} (b_ki : QueryBudget) (nMax : ℕ)
    (t : OracleComp (unifSpec + keyIndSpec S) Bool) :
    QueryBounded (⟨kiFilterKI nMax false t (kiInitCaps S b_ki) (fun b _ => pure b)⟩ :
      KeyIndAdversary S) b_ki := by
  have hPure : ∀ (P : (unifSpec + keyIndSpec S).Domain → Prop) [DecidablePred P] (b : Bool) (c : ℕ),
      IsQueryBoundP (pure b : OracleComp (unifSpec + keyIndSpec S) Bool) P c :=
    fun _ _ _ _ => isQueryBoundP_pure _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact isQueryBoundP_mono_nat
      (kiFilterKI_isQueryBoundP_aux nMax false 2 isKeyIndRoQuery
        (fun _ => by simp [isKeyIndRoQuery])
        (fun _ _ _ h => ⟨(kiCapStep_le_and_dec h).2.2.2.2.1, (kiCapStep_le_and_dec h).2.2.2.1 2⟩)
        t (kiInitCaps S b_ki) (fun b _ => pure b) (fun b c => hPure _ b (c 2)))
      (Nat.min_le_left _ _)
  · exact isQueryBoundP_mono_nat
      (kiFilterKI_isQueryBoundP_aux nMax false 3 isKeyIndSendQuery
        (fun _ => by simp [isKeyIndSendQuery])
        (fun _ _ _ h => ⟨(kiCapStep_le_and_dec h).2.2.2.2.2.2.1, (kiCapStep_le_and_dec h).2.2.2.1 3⟩)
        t (kiInitCaps S b_ki) (fun b _ => pure b) (fun b c => hPure _ b (c 3)))
      (Nat.min_le_left _ _)
  · exact isQueryBoundP_mono_nat
      (kiFilterKI_isQueryBoundP_aux nMax false 4 isKeyIndRecvQuery
        (fun _ => by simp [isKeyIndRecvQuery])
        (fun _ _ _ h => ⟨(kiCapStep_le_and_dec h).2.2.2.2.2.2.2, (kiCapStep_le_and_dec h).2.2.2.1 4⟩)
        t (kiInitCaps S b_ki) (fun b _ => pure b) (fun b c => hPure _ b (c 4)))
      (Nat.min_le_left _ _)
  · exact kiFilterKI_isQueryBoundP_aux nMax false 0 (fun q => isGameQuery q = true)
      (fun _ => by simp [isGameQuery])
      (fun _ _ _ h => ⟨fun _ => ⟨(kiCapStep_le_and_dec h).2.1, (kiCapStep_le_and_dec h).2.2.1⟩,
        (kiCapStep_le_and_dec h).2.2.2.1 0⟩)
      t (kiInitCaps S b_ki) (fun b _ => pure b) (fun b c => hPure _ b (c 0))
  · exact isQueryBoundP_mono_nat
      (kiFilterKI_isQueryBoundP_aux nMax false 1 isKeyIndOnlineQuery
        (fun _ => by simp [isKeyIndOnlineQuery])
        (fun _ _ _ h => ⟨(kiCapStep_le_and_dec h).2.2.2.2.2.1, (kiCapStep_le_and_dec h).2.2.2.1 1⟩)
        t (kiInitCaps S b_ki) (fun b _ => pure b) (fun b c => hPure _ b (c 1)))
      (Nat.min_le_left _ _)

/-- Unconditional `AllQueriesFit nMax` for `kiFilterKI`. -/
theorem kiFilterKI_allQueriesFit {S : Setup} {α β : Type} (nMax : ℕ) (dflt : β)
    (t : OracleComp (unifSpec + keyIndSpec S) α) (caps : KiCaps)
    (K : α → KiCaps → OracleComp (unifSpec + keyIndSpec S) β)
    (hK : ∀ a caps', AllQueriesFit nMax (K a caps')) :
    AllQueriesFit nMax (kiFilterKI nMax dflt t caps K) := by
  induction t using OracleComp.inductionOn generalizing caps with
  | pure a => exact hK a caps
  | query_bind q mx ih =>
      rcases q with u | kq
      · simp only [kiFilterKI, OracleComp.construct_query_bind, AllQueriesFit]
        exact fun v => ih v caps
      · simp only [kiFilterKI, OracleComp.construct_query_bind]
        cases hSt : kiCapStep nMax caps kq with
        | none => simp [AllQueriesFit]
        | some caps' =>
            simp only [AllQueriesFit, OracleComp.construct_query_bind]
            exact ⟨(kiCapStep_le_and_dec hSt).1, fun a => ih a caps'⟩

/-- If `oa` already obeys `caps` and `AllGameQueriesFit nMax`, `kiFilterKI` is the exact identity! -/
theorem kiFilterKI_eq_id_of_bounds {S : Setup} (nMax : ℕ) (dflt : Bool)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (caps : KiCaps)
    (hTot : IsQueryBoundP oa (fun q => isGameQuery q = true) (caps 0))
    (hOn : IsQueryBoundP oa isKeyIndOnlineQuery (caps 1))
    (hRo : IsQueryBoundP oa isKeyIndRoQuery (caps 2))
    (hSend : IsQueryBoundP oa isKeyIndSendQuery (caps 3))
    (hRecv : IsQueryBoundP oa isKeyIndRecvQuery (caps 4))
    (hFit : AllGameQueriesFit nMax oa) :
    kiFilterKI nMax dflt oa caps (fun b _ => pure b) = oa := by
  induction oa using OracleComp.inductionOn generalizing caps with
  | pure b => rfl
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hTot hOn hRo hSend hRecv
      rcases q with u | kq
      · simp only [isGameQuery, isKeyIndOnlineQuery, isKeyIndRoQuery, isKeyIndSendQuery,
          isKeyIndRecvQuery, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
          true_and] at hTot hOn hRo hSend hRecv
        simp only [AllGameQueriesFit, OracleComp.construct_query_bind] at hFit
        simp only [kiFilterKI, OracleComp.construct_query_bind]
        exact bind_congr fun v => ih v caps (hTot v) (hOn v) (hRo v) (hSend v) (hRecv v) (hFit v)
      · simp only [AllGameQueriesFit, OracleComp.construct_query_bind] at hFit
        obtain ⟨hLen, hFit'⟩ := hFit
        have hIsGame : isGameQuery (Sum.inr kq : (unifSpec + keyIndSpec S).Domain) = true := rfl
        simp only [hIsGame, not_true_eq_false, false_or, ↓reduceIte] at hTot
        obtain ⟨hPos0, hTot'⟩ := hTot
        have hZ0 : caps 0 ≠ 0 := by omega
        simp only [kiFilterKI, OracleComp.construct_query_bind]
        have hNotBothRoOn : isKeyIndRoQuery (.inr kq) → ¬ isKeyIndOnlineQuery (.inr kq) := by
          cases kq <;> simp [isKeyIndRoQuery, isKeyIndOnlineQuery]
        have hOnOfNotRo : ¬ isKeyIndRoQuery (.inr kq) → isKeyIndOnlineQuery (.inr kq) := by
          cases kq <;> simp [isKeyIndRoQuery, isKeyIndOnlineQuery]
        have hNotSendOfRo : isKeyIndRoQuery (.inr kq) → ¬ isKeyIndSendQuery (.inr kq) := by
          cases kq <;> simp [isKeyIndRoQuery, isKeyIndSendQuery]
        have hNotRecvOfRo : isKeyIndRoQuery (.inr kq) → ¬ isKeyIndRecvQuery (.inr kq) := by
          cases kq <;> simp [isKeyIndRoQuery, isKeyIndRecvQuery]
        have hNotRecvOfSend : isKeyIndSendQuery (.inr kq) → ¬ isKeyIndRecvQuery (.inr kq) := by
          cases kq <;> simp [isKeyIndSendQuery, isKeyIndRecvQuery]
        by_cases hR : isKeyIndRoQuery (.inr kq)
        · simp only [hR, not_true_eq_false, false_or, ↓reduceIte] at hRo
          simp only [hNotBothRoOn hR, hNotSendOfRo hR, hNotRecvOfRo hR, not_false_eq_true,
            true_or, ↓reduceIte, true_and] at hOn hSend hRecv
          let c0 := Function.update caps 0 (caps 0 - 1)
          have hC02 : c0 2 = caps 2 := Function.update_of_ne (by decide) _ _
          have hZ2 : c0 2 ≠ 0 := by rw [hC02]; omega
          have hStep : kiCapStep nMax caps kq = some (Function.update c0 2 (c0 2 - 1)) := by
            unfold kiCapStep
            simp only [hLen, hZ0, hR, ↓reduceIte]
            change (if c0 2 = 0 then none else some (Function.update c0 2 (c0 2 - 1))) = _
            simp only [hZ2, ↓reduceIte]
          rw [hStep]
          exact bind_congr fun a => ih a _
            (by simpa [c0] using hTot' a)
            (by simpa [c0] using hOn a)
            (by simpa [c0, hC02] using hRo.2 a)
            (by simpa [c0] using hSend a)
            (by simpa [c0] using hRecv a)
            (hFit' a)
        · have hOnK := hOnOfNotRo hR
          simp only [hR, not_false_eq_true, true_or, ↓reduceIte, true_and] at hRo
          simp only [hOnK, not_true_eq_false, false_or, ↓reduceIte] at hOn
          let c0 := Function.update caps 0 (caps 0 - 1)
          have hC01 : c0 1 = caps 1 := Function.update_of_ne (by decide) _ _
          have hZ1 : c0 1 ≠ 0 := by rw [hC01]; omega
          let c1 := Function.update c0 1 (c0 1 - 1)
          by_cases hSnd : isKeyIndSendQuery (.inr kq)
          · simp only [hSnd, not_true_eq_false, false_or, ↓reduceIte] at hSend
            simp only [hNotRecvOfSend hSnd, not_false_eq_true, true_or, ↓reduceIte, true_and] at hRecv
            have hC13 : c1 3 = caps 3 := by simp [c1, c0]
            have hZ3 : c1 3 ≠ 0 := by rw [hC13]; omega
            have hStep : kiCapStep nMax caps kq = some (Function.update c1 3 (c1 3 - 1)) := by
              unfold kiCapStep
              simp only [hLen, hZ0, hR, ↓reduceIte]
              change (if c0 1 = 0 then none else
                if isKeyIndSendQuery (.inr kq) then
                  (if c1 3 = 0 then none else some (Function.update c1 3 (c1 3 - 1)))
                else _) = _
              simp only [hZ1, hSnd, hZ3, ↓reduceIte]
            rw [hStep]
            exact bind_congr fun a => ih a _
              (by simpa [c1, c0] using hTot' a)
              (by simpa [c1, c0, hC01] using hOn.2 a)
              (by simpa [c1, c0] using hRo a)
              (by simpa [c1, c0, hC13] using hSend.2 a)
              (by simpa [c1, c0] using hRecv a)
              (hFit' a)
          · simp only [hSnd, not_false_eq_true, true_or, ↓reduceIte, true_and] at hSend
            by_cases hRcv : isKeyIndRecvQuery (.inr kq)
            · simp only [hRcv, not_true_eq_false, false_or, ↓reduceIte] at hRecv
              have hC14 : c1 4 = caps 4 := by simp [c1, c0]
              have hZ4 : c1 4 ≠ 0 := by rw [hC14]; omega
              have hStep : kiCapStep nMax caps kq = some (Function.update c1 4 (c1 4 - 1)) := by
                unfold kiCapStep
                simp only [hLen, hZ0, hR, ↓reduceIte]
                change (if c0 1 = 0 then none else
                  if isKeyIndSendQuery (.inr kq) then _ else
                  if isKeyIndRecvQuery (.inr kq) then
                    (if c1 4 = 0 then none else some (Function.update c1 4 (c1 4 - 1)))
                  else _) = _
                simp only [hZ1, hSnd, hRcv, hZ4, ↓reduceIte]
              rw [hStep]
              exact bind_congr fun a => ih a _
                (by simpa [c1, c0] using hTot' a)
                (by simpa [c1, c0, hC01] using hOn.2 a)
                (by simpa [c1, c0] using hRo a)
                (by simpa [c1, c0] using hSend a)
                (by simpa [c1, c0, hC14] using hRecv.2 a)
                (hFit' a)
            · simp only [hRcv, not_false_eq_true, true_or, ↓reduceIte, true_and] at hRecv
              have hStep : kiCapStep nMax caps kq = some c1 := by
                unfold kiCapStep
                simp only [hLen, hZ0, hR, ↓reduceIte]
                change (if c0 1 = 0 then none else
                  if isKeyIndSendQuery (.inr kq) then _ else
                  if isKeyIndRecvQuery (.inr kq) then _ else some c1) = _
                simp only [hZ1, hSnd, hRcv, ↓reduceIte]
              rw [hStep]
              exact bind_congr fun a => ih a _
                (by simpa [c1, c0] using hTot' a)
                (by simpa [c1, c0, hC01] using hOn.2 a)
                (by simpa [c1, c0] using hRo a)
                (by simpa [c1, c0] using hSend a)
                (by simpa [c1, c0] using hRecv a)
                (hFit' a)

/-! ### 2B. Stage-2 Semantic Evaluator (`kindUnfilteredLoop`, `kindUnfilteredEval`, `kiKindEval`) -/

/-- Unfiltered Stage-2 `R_kind` handle loop with `(qTot, c0, c1)` enforcement and `outBits = []`
abort semantics. -/
@[expose] def kindUnfilteredLoop {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    (w nIO : ℕ) (R : OracleRAMTransducer) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool →
    ℕ → ℕ → ℕ → RAMSnapshot R.r →
    OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (Option (Bool × RAMSnapshot R.r))
  | oa => oa.construct
      (fun b _ _ _ snap => pure (some (b, snap)))
      (fun q _ ih fuel c0 c1 snap => match q with
        | .inl u =>
            (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl u)) :
              OracleComp _ _) >>= fun v => ih v fuel c0 c1 snap
        | .inr (.inl mp) =>
            (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inl mp))) :
              OracleComp _ _) >>= fun a => ih a fuel c0 c1 snap
        | .inr (.inr gq) =>
            match fuel with
            | 0 => pure none
            | fuel' + 1 =>
                if (BitCodec.encode gq).length ≤ nIO then
                  if bhQueryKind gq = 1 then
                    if c1 = 0 then pure none
                    else
                      evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                        R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap
                        (BitCodec.encode gq) >>= fun res =>
                      if res.1 = [] then pure none
                      else ih ((bhGame S ℓ).decR gq res.1) fuel' c0 (c1 - 1) res.2
                  else
                    if c0 = 0 then pure none
                    else
                      evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                        R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap
                        (BitCodec.encode gq) >>= fun res =>
                      if res.1 = [] then pure none
                      else ih ((bhGame S ℓ).decR gq res.1) fuel' (c0 - 1) c1 res.2
                else pure none)

/-- Unfiltered Stage-2 `R_kind` evaluator (init → `kindUnfilteredLoop` → finish). -/
@[expose] def kindUnfilteredEval {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    (w nIO : ℕ) (R : OracleRAMTransducer) (qTot cnt0 cnt1 : ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool :=
  evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.initP R.tInit
      (RAMSnapshot.empty R.r) [] >>= fun res₀ =>
  kindUnfilteredLoop w nIO R oa qTot cnt0 cnt1 res₀.2 >>= fun res =>
  match res with
  | none => pure false
  | some (bOut, snapF) =>
      evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.finishP R.tFin
          snapF [bOut] >>= fun resF =>
      pure (decodeOrDefault false resF.1)

private theorem kindUnfilteredLoop_query_bind_inl {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    (w nIO : ℕ) (R : OracleRAMTransducer) (u : ℕ)
    (mx : Fin (u + 1) → OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool)
    (fuel c0 c1 : ℕ) (snap : RAMSnapshot R.r) :
    kindUnfilteredLoop w nIO R
      ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (.inl u)) :
        OracleComp _ _) >>= mx) fuel c0 c1 snap =
      (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl u)) :
        OracleComp _ _) >>= fun v => kindUnfilteredLoop w nIO R (mx v) fuel c0 c1 snap := rfl

private theorem kindUnfilteredLoop_query_bind_inr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    (w nIO : ℕ) (R : OracleRAMTransducer) (gq : (BhGA S ℓ).Domain)
    (mx : (BhGA S ℓ).Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool)
    (fuel c0 c1 : ℕ) (snap : RAMSnapshot R.r) :
    kindUnfilteredLoop w nIO R
      ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (.inr (.inr gq))) :
        OracleComp _ _) >>= mx) fuel c0 c1 snap =
      match fuel with
      | 0 => pure none
      | fuel' + 1 =>
          if (BitCodec.encode gq).length ≤ nIO then
            if bhQueryKind gq = 1 then
              if c1 = 0 then pure none
              else
                evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                  R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap
                  (BitCodec.encode gq) >>= fun res =>
                if res.1 = [] then pure none
                else kindUnfilteredLoop w nIO R (mx ((bhGame S ℓ).decR gq res.1)) fuel' c0 (c1 - 1) res.2
            else
              if c0 = 0 then pure none
              else
                evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                  R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap
                  (BitCodec.encode gq) >>= fun res =>
                if res.1 = [] then pure none
                else kindUnfilteredLoop w nIO R (mx ((bhGame S ℓ).decR gq res.1)) fuel' (c0 - 1) c1 res.2
          else pure none := rfl

/-- 5-cap + `nMax`-filtered Stage-2 `R_kind` evaluator (exact machine semantics of `kindMkCode`). -/
@[expose] def kiKindEval {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    (w nIO nMax : ℕ) (R : OracleRAMTransducer) (qTot cnt0 cnt1 : ℕ) (caps : KiCaps)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool :=
  kiFilterTree nMax false (kindUnfilteredEval w nIO R qTot cnt0 cnt1 oa) caps (fun b _ => pure b)

/-- Unconditional `AllGameQueriesShortWhere` (`≤ nMax` bits) for `kiKindEval`. -/
theorem kiKindEval_allGameQueriesShortWhere {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    (ansG : KeyIndQuery S → ℕ) (w nIO nMax : ℕ) (R : OracleRAMTransducer)
    (qTot cnt0 cnt1 : ℕ) (caps : KiCaps)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool) :
    AllGameQueriesShortWhere (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansG nMax
      (fun _ => True) (kiKindEval w nIO nMax R qTot cnt0 cnt1 caps oa) :=
  kiFilterTree_allGameQueriesShortWhere ansG nMax false _ caps _ (fun _ _ => by simp [AllGameQueriesShortWhere])

/-- Unconditional `QueryBounded B b_ki ∧ AllQueriesFit nMax B.run` for
`B := ⟨simulateQ (simMPrimAdv ...) (kiKindEval ...)⟩`. -/
theorem kiKindEval_queryBounded_and_fit {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup}
    (MP : ModelPrimBundle ℓ Pt) (b_ki : QueryBudget) (w nIO nMax : ℕ)
    (R : OracleRAMTransducer) (qTot cnt0 cnt1 : ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool) :
    let B : KeyIndAdversary S :=
      ⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (kiKindEval w nIO nMax R qTot cnt0 cnt1 (kiInitCaps S b_ki) oa)⟩
    QueryBounded B b_ki ∧ AllQueriesFit nMax B.run := by
  dsimp only [kiKindEval]
  rw [kiFilterTree_simMPrimAdv]
  refine ⟨?_, ?_⟩
  · simpa only [simulateQ_pure] using
      kiFilterKI_queryBounded b_ki nMax
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (kindUnfilteredEval w nIO R qTot cnt0 cnt1 oa))
  · simpa only [simulateQ_pure] using
      kiFilterKI_allQueriesFit nMax false
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (kindUnfilteredEval w nIO R qTot cnt0 cnt1 oa))
        (kiInitCaps S b_ki) (fun b _ => pure b) (fun _ _ => by simp [AllQueriesFit])

/-! ### 2C. `MPrimGA` Query-Count Bound from `KindChainWithin` -/

private theorem simulateQ_restrictAnsAt_inl_ki {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansB : spec.Domain → ℕ) (u : ℕ) :
    simulateQ (restrictAnsAt (spec := spec) ansB)
      (query (spec := unifSpec + spec) (.inl u) : OracleComp _ _) =
      (query (spec := unifSpec + specAnsAt spec ansB) (.inl u) : OracleComp _ _) := rfl

private theorem simulateQ_restrictAnsAt_inr_ki {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansB : spec.Domain → ℕ) (q : spec.Domain) :
    simulateQ (restrictAnsAt (spec := spec) ansB)
      (query (spec := unifSpec + spec) (.inr q) : OracleComp _ _) =
      Subtype.val <$> (query (spec := unifSpec + specAnsAt spec ansB) (.inr q) : OracleComp _ _) := rfl

private theorem supportAnsAt_mono_ans_ki {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) {x : α}
    (hx : x ∈ supportAnsAt (spec := spec) ans₁ oa) :
    x ∈ supportAnsAt (spec := spec) ans₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact hx
  | query_bind q mx ih =>
      rcases q with u | s
      · unfold supportAnsAt at hx ⊢
        rw [simulateQ_bind, mem_support_bind_iff] at hx ⊢
        obtain ⟨v, hv, h2⟩ := hx
        exact ⟨v, hv, ih v h2⟩
      · unfold supportAnsAt at hx ⊢
        rw [simulateQ_bind, mem_support_bind_iff] at hx ⊢
        obtain ⟨a, ha, h2⟩ := hx
        change a ∈ support (simulateQ (restrictAnsAt (spec := spec) ans₁)
          (query (spec := unifSpec + spec) (.inr s) : OracleComp _ _)) at ha
        rw [simulateQ_restrictAnsAt_inr_ki, support_map, Set.mem_image] at ha
        obtain ⟨⟨a', hSh⟩, _, rfl⟩ := ha
        refine ⟨a', ?_, ih a' h2⟩
        change a' ∈ support (simulateQ (restrictAnsAt (spec := spec) ans₂)
          (query (spec := unifSpec + spec) (.inr s) : OracleComp _ _))
        rw [simulateQ_restrictAnsAt_inr_ki, support_map, Set.mem_image]
        exact ⟨⟨a', le_trans hSh (Nat.add_le_add_left (hLe s) _)⟩, by simp, rfl⟩

theorem ramRunHaltsAt_mono_ans_ki {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q Sp : ℕ} {p : RAMProgram r}
    {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p T Q Sp ans₂ memOK post fuel c →
      ramRunHaltsAt spec w p T Q Sp ans₁ memOK post fuel c
  | 0, _, hH => hH
  | fuel + 1, c, ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have hst' := h6 st (supportAnsAt_mono_ans_ki hLe _ hst)
        cases st with
        | next c' => exact ramRunHaltsAt_mono_ans_ki hLe hst'
        | halt out c' => exact hst'
        | fault => exact hst'⟩

theorem ramMPrimCountAt_mono_ans_ki {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r}
    {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q) :
    ∀ {fuel c_rem : ℕ} {c : RAMCfg r},
      ramMPrimCountAt spec w p T ans₂ fuel c_rem c →
      ramMPrimCountAt spec w p T ans₁ fuel c_rem c
  | 0, _, _, _ => trivial
  | fuel + 1, c_rem, c, hCnt => fun st hst => by
      have h' := hCnt st (supportAnsAt_mono_ans_ki hLe _ hst)
      cases st with
      | next c' =>
          cases hp : p[c.pc]? with
          | none => simpa [hp] using ramMPrimCountAt_mono_ans_ki hLe (by simpa [hp] using h')
          | some ins =>
              cases ins with
              | query ptr len outR outLen =>
                  simp only [hp] at h' ⊢
                  split_ifs at h' ⊢ with hHd
                  · exact ⟨h'.1, ramMPrimCountAt_mono_ans_ki hLe h'.2⟩
                  · exact ramMPrimCountAt_mono_ans_ki hLe h'
              | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _
              | rand _ _ | «macro» _ _ _ _ _ | halt _ _ =>
                  simpa [hp] using ramMPrimCountAt_mono_ans_ki hLe (by simpa [hp] using h')
      | halt _ _ => trivial
      | fault => trivial

theorem ramMPrimWordsAt_mono_ans_ki {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r}
    {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q) :
    ∀ {fuel W_rem : ℕ} {c : RAMCfg r},
      ramMPrimWordsAt spec w p T ans₂ fuel W_rem c →
      ramMPrimWordsAt spec w p T ans₁ fuel W_rem c
  | 0, _, _, _ => trivial
  | fuel + 1, W_rem, c, hW => fun st hst => by
      have h' := hW st (supportAnsAt_mono_ans_ki hLe _ hst)
      cases st with
      | next c' =>
          cases hp : p[c.pc]? with
          | none => simpa [hp] using ramMPrimWordsAt_mono_ans_ki hLe (by simpa [hp] using h')
          | some ins =>
              cases ins with
              | query ptr len outR outLen =>
                  simp only [hp] at h' ⊢
                  split_ifs at h' ⊢ with hHd
                  · exact ⟨h'.1, ramMPrimWordsAt_mono_ans_ki hLe h'.2⟩
                  · exact ramMPrimWordsAt_mono_ans_ki hLe h'
              | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _
              | rand _ _ | «macro» _ _ _ _ _ | halt _ _ =>
                  simpa [hp] using ramMPrimWordsAt_mono_ans_ki hLe (by simpa [hp] using h')
      | halt _ _ => trivial
      | fault => trivial

theorem ramCanonQueriesWhere_mono_ans_ki {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {qBufOK : ℕ → List Bool → Prop}
    {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramCanonQueriesWhere spec w qBufOK p T ans₂ fuel c →
      ramCanonQueriesWhere spec w qBufOK p T ans₁ fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, ⟨h1, h2⟩ =>
      ⟨h1, fun st hst => by
        have h' := h2 st (supportAnsAt_mono_ans_ki hLe _ hst)
        cases st with
        | next c' => exact ramCanonQueriesWhere_mono_ans_ki hLe h'
        | halt _ _ => trivial
        | fault => trivial⟩

private theorem kiFilterTree_mprim_bound {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {α β : Type} {ansG : KeyIndQuery S → ℕ}
    {P : (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG)).Domain → Prop} [DecidablePred P]
    (hPUnif : ∀ u, ¬ P (.inl u))
    (hPGame : ∀ kq, ¬ P (.inr (.inr kq)))
    (nMax : ℕ) (dflt : β)
    (t : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α)
    (caps : KiCaps)
    (K : α → KiCaps → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) β)
    {c₁ c₂ : ℕ}
    (ht : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG)) t) P c₁)
    (hK : ∀ a ∈ support (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG)) t), ∀ caps',
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG)) (K a caps')) P c₂) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG)) (kiFilterTree nMax dflt t caps K))
      P (c₁ + c₂) := by
  let ansB := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S) (mprimAnsBudget ℓ (Pt := Pt)) ansG
  induction t using OracleComp.inductionOn generalizing caps c₁ with
  | pure a =>
      exact isQueryBoundP_mono_nat (hK a (by simp) caps) (Nat.le_add_left c₂ c₁)
  | query_bind q mx ih =>
      rcases q with u | (mp | kq)
      · simp only [kiFilterTree, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, restrictAnsAt] at ht ⊢
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt _ ansB).query (.inl u)) >>= _) P c₁ at ht
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt _ ansB).query (.inl u)) >>= _) P (c₁ + c₂)
        rw [isQueryBoundP_query_bind_iff] at ht ⊢
        simp only [hPUnif u, not_false_eq_true, true_or, ↓reduceIte, true_and] at ht ⊢
        exact fun v => ih v caps (ht v) fun a ha =>
          hK a (by rw [simulateQ_bind, mem_support_bind_iff]; exact ⟨v, by simp [restrictAnsAt], ha⟩)
      · simp only [kiFilterTree, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at ht ⊢
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt _ ansB).query (.inr (.inl mp))) >>= _) P c₁ at ht
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt _ ansB).query (.inr (.inl mp))) >>= _) P (c₁ + c₂)
        rw [isQueryBoundP_query_bind_iff] at ht ⊢
        by_cases hP : P (.inr (.inl mp))
        · simp only [hP, not_true_eq_false, false_or, ↓reduceIte] at ht ⊢
          refine ⟨by omega, fun a => ?_⟩
          have hSub : c₁ + c₂ - 1 = (c₁ - 1) + c₂ := by omega
          rw [hSub]
          exact ih a.1 caps (ht.2 a) fun b hb => hK b (by
            rw [simulateQ_bind, mem_support_bind_iff]
            exact ⟨a.1, by simp [restrictAnsAt], hb⟩)
        · simp only [hP, not_false_eq_true, true_or, ↓reduceIte, true_and] at ht ⊢
          exact fun a => ih a.1 caps (ht a) fun b hb => hK b (by
            rw [simulateQ_bind, mem_support_bind_iff]
            exact ⟨a.1, by simp [restrictAnsAt], hb⟩)
      · simp only [kiFilterTree, OracleComp.construct_query_bind]
        cases kiCapStep nMax caps kq with
        | none => simp only [simulateQ_pure]; exact isQueryBoundP_pure _ _ _
        | some caps' =>
            simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
              Function.comp_apply, pure_bind] at ht ⊢
            change IsQueryBoundP (liftM ((unifSpec + specAnsAt _ ansB).query (.inr (.inr kq))) >>= _) P c₁ at ht
            change IsQueryBoundP (liftM ((unifSpec + specAnsAt _ ansB).query (.inr (.inr kq))) >>= _) P (c₁ + c₂)
            rw [isQueryBoundP_query_bind_iff] at ht ⊢
            simp only [hPGame kq, not_false_eq_true, true_or, ↓reduceIte, true_and] at ht ⊢
            exact fun a => ih a.1 caps' (ht a) fun b hb => hK b (by
              rw [simulateQ_bind, mem_support_bind_iff]
              exact ⟨a.1, by simp [restrictAnsAt], hb⟩)

private theorem ramExec_eq_of_time_mono_ki {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T₁ T₂ Q Sp : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hLe : T₁ ≤ T₂) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p T₁ Q Sp ansB memOK post fuel c →
      simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p T₂ c) =
      simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p T₁ c)
  | 0, _, hH => False.elim hH
  | fuel + 1, c, hH => by
      have hNoFault : ∀ {st : RAMStep r},
          ramStepWithin (spec := spec) w RAMMacros.none T₁ p c = pure st → st ≠ .fault :=
        fun hSW hEq => hH.2.2.2.2.2 .fault (by rw [hEq] at hSW; rw [hSW]; simp [supportAnsAt])
      have hLt₁ : c.time < T₁ := by
        by_contra hGe
        exact hNoFault (Computational.Proofs.WordRAM.Link.NativeRelocCap.ramStepWithin_eq_fault_of_le
          (Nat.le_of_not_lt hGe)) rfl
      have hLt₂ : c.time < T₂ := lt_of_lt_of_le hLt₁ hLe
      rw [ramExec_step w p T₂ c hLt₂, ramExec_step w p T₁ c hLt₁, simulateQ_bind, simulateQ_bind]
      have hStepEq :
          simulateQ (restrictAnsAt (spec := spec) ansB)
            (ramStepWithin (spec := spec) w RAMMacros.none T₂ p c) =
          simulateQ (restrictAnsAt (spec := spec) ansB)
            (ramStepWithin (spec := spec) w RAMMacros.none T₁ p c) := by
        have hpc_lt := Computational.Proofs.WordRAM.Link.TransducerLink2.pc_lt_length_of_ramRunHaltsAt
          spec hH
        have hp_eq : p[c.pc]? = some p[c.pc] := List.getElem?_eq_getElem hpc_lt
        cases hIns : p[c.pc] with
        | query ptr len outR outLen =>
            have hp : p[c.pc]? = some (.query ptr len outR outLen) := hIns ▸ hp_eq
            have h1 : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T₁ := by
              by_contra h; exact hNoFault (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, h]) rfl
            have h1' : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T₂ := le_trans h1 hLe
            have hFitIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) := by
              by_contra h; exact hNoFault (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, h1, h]) rfl
            cases hDec : BitCodec.decode (α := spec.Domain)
                (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
            | none => exact False.elim (hNoFault (by
                unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, h1, hFitIn, hDec]) rfl)
            | some qr =>
                rcases qr with ⟨q, rem⟩
                unfold ramStepWithin ramStep
                simp only [hp, ramInstrPreCost, h1, h1', hFitIn, hDec, ↓reduceIte,
                  simulateQ_bind, simulateQ_restrictAnsAt_inr_ki, map_eq_bind_pure_comp,
                  bind_assoc, Function.comp_apply, pure_bind]
                refine bind_congr fun a => ?_
                let bits := BitCodec.encode (⟨q, a.1⟩ : Σ q', spec.Range q')
                have hCond : Fits w bits.length ∧ Fits w (c.data.regs outR + (packBits w bits).length) ∧
                    c.time + 1 + wordsFor w (c.data.regs len) + (packBits w bits).length ≤ T₁ := by
                  by_contra hBad
                  have hFlt : RAMStep.fault ∈ supportAnsAt (spec := spec) ansB
                      (ramStepWithin (spec := spec) w RAMMacros.none T₁ p c) := by
                    unfold supportAnsAt ramStepWithin ramStep
                    simp only [hp, ramInstrPreCost, h1, hFitIn, hDec, ↓reduceIte, bind_assoc,
                      simulateQ_bind, simulateQ_restrictAnsAt_inr_ki, map_eq_bind_pure_comp,
                      Function.comp_apply, pure_bind, mem_support_bind_iff]
                    refine ⟨a, by simp, ?_⟩
                    by_cases hF1 : Fits w bits.length ∧ Fits w (c.data.regs outR + (packBits w bits).length)
                    · have hTBad : ¬ (c.time + 1 + wordsFor w (c.data.regs len) + (packBits w bits).length ≤ T₁) :=
                        fun hT => hBad ⟨hF1.1, hF1.2, hT⟩
                      simp [bits, hF1.1, hF1.2, hTBad]
                    · simp [bits, hF1]
                  exact hH.2.2.2.2.2 .fault hFlt
                have hCond₂ : Fits w bits.length ∧ Fits w (c.data.regs outR + (packBits w bits).length) ∧
                    c.time + 1 + wordsFor w (c.data.regs len) + (packBits w bits).length ≤ T₂ :=
                  ⟨hCond.1, hCond.2.1, le_trans hCond.2.2 hLe⟩
                simp only [bits, hCond.1, hCond.2.1, and_self, ↓reduceIte, simulateQ_pure, pure_bind,
                  hCond.2.2, hCond₂.2.2]
        | rand d s =>
            have hp : p[c.pc]? = some (.rand d s) := hIns ▸ hp_eq
            have h1 : c.time + 1 ≤ T₁ := by
              by_contra h; exact hNoFault (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, h]) rfl
            have h1' : c.time + 1 ≤ T₂ := le_trans h1 hLe
            unfold ramStepWithin ramStep
            simp only [hp, ramInstrPreCost, h1, h1', ↓reduceIte, bind_assoc, simulateQ_bind,
              simulateQ_restrictAnsAt_inl_ki]
            refine bind_congr fun v => ?_
            split_ifs <;> simp only [simulateQ_pure, pure_bind, h1, h1', ↓reduceIte]
        | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _
        | «macro» _ _ _ _ _ | halt _ _ =>
            have hp : p[c.pc]? = some p[c.pc] := hp_eq
            have hPre : c.time + ramInstrPreCost w RAMMacros.none p[c.pc] c.data.regs ≤ T₁ := by
              by_contra h
              exact hNoFault (by unfold ramStepWithin; simp [hp, h]) rfl
            have hPre' : c.time + ramInstrPreCost w RAMMacros.none p[c.pc] c.data.regs ≤ T₂ :=
              le_trans hPre hLe
            have hStepPure : ∃ st : RAMStep r, ramStep (spec := spec) w RAMMacros.none p c = pure st := by
              rw [hIns] at hp
              unfold ramStep
              cases hIns' : p[c.pc] <;> simp [hIns] at hIns'
              simp only [hp]
              repeat (first | exact ⟨_, rfl⟩ | split_ifs)
            obtain ⟨st, hSt⟩ := hStepPure
            cases st with
            | fault =>
                have hW1 : ramStepWithin (spec := spec) w RAMMacros.none T₁ p c = pure .fault := by
                  unfold ramStepWithin; rw [hp]; simp [hPre, hSt]
                have hW2 : ramStepWithin (spec := spec) w RAMMacros.none T₂ p c = pure .fault := by
                  unfold ramStepWithin; rw [hp]; simp [hPre', hSt]
                rw [hW1, hW2]
            | next c' =>
                have hW1 : ramStepWithin (spec := spec) w RAMMacros.none T₁ p c =
                    if c'.time ≤ T₁ then pure (.next c') else pure .fault := by
                  unfold ramStepWithin; rw [hp]; simp [hPre, hSt]
                have hW2 : ramStepWithin (spec := spec) w RAMMacros.none T₂ p c =
                    if c'.time ≤ T₂ then pure (.next c') else pure .fault := by
                  unfold ramStepWithin; rw [hp]; simp [hPre', hSt]
                have hc' : c'.time ≤ T₁ := by
                  by_contra h; exact hNoFault (by rw [hW1]; simp [h]) rfl
                rw [hW1, hW2]; simp [hc', le_trans hc' hLe]
            | halt out c' =>
                have hW1 : ramStepWithin (spec := spec) w RAMMacros.none T₁ p c =
                    if c'.time ≤ T₁ then pure (.halt out c') else pure .fault := by
                  unfold ramStepWithin; rw [hp]; simp [hPre, hSt]
                have hW2 : ramStepWithin (spec := spec) w RAMMacros.none T₂ p c =
                    if c'.time ≤ T₂ then pure (.halt out c') else pure .fault := by
                  unfold ramStepWithin; rw [hp]; simp [hPre', hSt]
                have hc' : c'.time ≤ T₁ := by
                  by_contra h; exact hNoFault (by rw [hW1]; simp [h]) rfl
                rw [hW1, hW2]; simp [hc', le_trans hc' hLe]
      rw [hStepEq]
      refine bind_congr_of_forall_mem_support _ fun st hst => ?_
      have hH' := hH.2.2.2.2.2 st hst
      cases st with
      | next c' => exact ramExec_eq_of_time_mono_ki hLe hH'
      | halt _ _ => rfl
      | fault => exact False.elim hH'

private theorem evalRAMPhase_mprim_bound_and_post_ki {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {r w T_act T_decl Q Sp c_mp : ℕ} {p : RAMProgram r}
    {ansG : KeyIndQuery S → ℕ}
    (hAnsLe : ∀ kq, ansG kq ≤ 2 ^ 20)
    (hNE : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt
      (MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) ansG))
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hTLe : T_act ≤ T_decl)
    (hHalts : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + keyIndSpec S) w p T_act Q Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)) memOK post snap bs)
    (hCnt : RAMPhaseMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) w p T_act c_mp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)) snap bs)
    {P : (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG)).Domain → Prop} [DecidablePred P]
    (hPUnif : ∀ u, ¬ P (.inl u))
    (hPGame : ∀ kq, ¬ P (.inr (.inr kq))) :
    let ansB := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S) (mprimAnsBudget ℓ (Pt := Pt)) ansG
    let phase := simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
      (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none p T_decl snap bs)
    IsQueryBoundP phase P c_mp ∧ ∀ res ∈ support phase, post res.1 res.2 := by
  intro ansB phase
  have hLeB : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20) q := by
    rintro (mp | kq)
    · exact le_rfl
    · exact hAnsLe kq
  obtain ⟨c₀, hLoad, hH₀⟩ := hHalts
  have hH_ans := ramRunHaltsAt_mono_ans_ki hLeB hH₀
  have hC_ans := ramMPrimCountAt_mono_ans_ki hLeB (hCnt c₀ hLoad)
  have hPhaseEq : phase =
      ((fun o => match o with | some (out, cEnd) => (out, ⟨cEnd.data, cEnd.touched⟩) | none => ([], RAMSnapshot.empty r)) <$>
        simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p T_act c₀)) := by
    dsimp only [phase]
    unfold evalRAMPhase
    rw [Computational.Proofs.WordRAM.Link.NativeRelocCap.ramRunPhase_eq_ramExec, hLoad]
    simp only [simulateQ_bind, map_eq_bind_pure_comp]
    rw [ramExec_eq_of_time_mono_ki hTLe hH_ans]
    refine bind_congr fun o => by cases o <;> simp
  refine ⟨?_, ?_⟩
  · rw [hPhaseEq, isQueryBoundP_map_iff]
    exact aflIsQueryBoundP_of_ramMPrimCountAt hNE hPUnif hPGame hH_ans hC_ans
  · intro res hRes
    rw [hPhaseEq, support_map, Set.mem_image] at hRes
    obtain ⟨o, ho, rfl⟩ := hRes
    obtain ⟨out, cEnd, rfl, hPost⟩ :=
      support_restrictAnsAt_ramExec_of_halts hH_ans o ho
    exact hPost

/-- **`MPrimGA` query-count bound for `kiKindEval` (`kiKindEval_mprim_bound`):**
whenever `KindChainWithin` holds at `(c_R_exec, W_R_exec)`, `∀ kq, ansG kq ≤ 2 ^ 20`, and child
`oa` emits `0` `MPrimGA` queries under `restrictAnsAt (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))`,
`kiKindEval` emits `≤ c_R_exec` `MPrimGA` queries under `restrictAnsAt (ansBudgetSum (mprimAnsBudget ℓ) ansG)`. -/
theorem kiKindEval_mprim_bound {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {w nIO nMax qTot cnt0 cnt1 S_R T_R c_R W_R : ℕ} {R : OracleRAMTransducer}
    {ansG : KeyIndQuery S → ℕ}
    (hAnsLe : ∀ kq, ansG kq ≤ 2 ^ 20)
    (hNE : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt
      (MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) ansG))
    (hChain : KindChainWithin (Pt := Pt) S ℓ w nIO qTot cnt0 cnt1 S_R T_R c_R W_R R)
    (caps : KiCaps)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool)
    (hZeroOA : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) oa)
      (fun q => q matches .inr (.inl _)) 0) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) ansG))
        (kiKindEval w nIO nMax R qTot cnt0 cnt1 caps oa))
      (fun q => q matches .inr (.inl _)) c_R := by
  let ansB := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S) (mprimAnsBudget ℓ (Pt := Pt)) ansG
  let P : (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB).Domain → Prop :=
    fun q => q matches .inr (.inl _)
  have hPUnif : ∀ u, ¬ P (.inl u) := fun _ => by simp [P]
  have hPGame : ∀ kq, ¬ P (.inr (.inr kq)) := fun _ => by simp [P]
  suffices hUnf : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
        (kindUnfilteredEval w nIO R qTot cnt0 cnt1 oa)) P c_R by
    have hRes := kiFilterTree_mprim_bound (ansG := ansG) (P := P) (c₂ := 0) hPUnif hPGame nMax false
      (kindUnfilteredEval w nIO R qTot cnt0 cnt1 oa) caps (fun b _ => pure b) hUnf
      (fun _ _ _ => by simp only [simulateQ_pure]; exact isQueryBoundP_pure _ _ 0)
    rw [Nat.add_zero] at hRes
    exact aflIsQueryBoundP_mono_pred (fun q hq => by rcases q with _ | (_ | _) <;> exact hq) _ hRes
  obtain ⟨tI, cI, wI, htILe, _, hcILe, _, hHI, _, hCntI, _⟩ := hChain
  have hEncU : BitCodec.encode () = ([] : List Bool) := rfl
  rw [hEncU] at hHI hCntI
  obtain ⟨hQBI, hPostI⟩ :=
    evalRAMPhase_mprim_bound_and_post_ki hAnsLe hNE htILe hHI hCntI hPUnif hPGame
  dsimp only [kindUnfilteredEval]
  rw [simulateQ_bind]
  have hLoopAndFin : ∀ (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool)
      {fuel c0 c1 T_rem c_rem W_rem : ℕ} {snap : RAMSnapshot R.r},
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) X)
        (fun q => q matches .inr (.inl _)) 0 →
      KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R fuel c0 c1 T_rem c_rem W_rem snap →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (kindUnfilteredLoop w nIO R X fuel c0 c1 snap >>= fun res =>
            match res with
            | none => pure false
            | some (bOut, snapF) =>
                evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.finishP R.tFin
                    snapF [bOut] >>= fun resF =>
                pure (decodeOrDefault false resF.1)))
        P c_rem := by
    intro X
    induction X using OracleComp.inductionOn with
    | pure bOut =>
        intro fuel c0 c1 T_rem c_rem W_rem snap _ hLoop
        simp only [kindUnfilteredLoop, OracleComp.construct_pure, pure_bind, simulateQ_bind]
        have hFinSpec : ∃ tF cF wF : ℕ, tF ≤ R.tFin ∧ cF ≤ c_rem ∧
            RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + keyIndSpec S) w R.finishP tF tF S_R
              (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20))
              (fun s => ∀ a ∈ s, a < S_R) (fun _ _ => True) snap [bOut] ∧
            RAMPhaseMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) w R.finishP tF cF
              (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)) snap [bOut] := by
          cases fuel with
          | zero =>
              obtain ⟨tF, cF, wF, h1, _, h2, _, h3, _, h4, _⟩ := hLoop bOut
              exact ⟨tF, cF, wF, h1, h2, h3, h4⟩
          | succ _ =>
              obtain ⟨tF, cF, wF, h1, _, h2, _, h3, _, h4, _⟩ := hLoop.1 bOut
              exact ⟨tF, cF, wF, h1, h2, h3, h4⟩
        obtain ⟨tF, cF, _, htFLe, hcFLe, hHF, hCntF⟩ := hFinSpec
        obtain ⟨hQBF, _⟩ :=
          evalRAMPhase_mprim_bound_and_post_ki hAnsLe hNE htFLe hHF hCntF hPUnif hPGame
        have hAdd := aflIsQueryBoundP_bind_add (f := fun resF : List Bool × RAMSnapshot R.r =>
            (pure (decodeOrDefault false resF.1) : OracleComp _ Bool)) (n₂ := 0) hQBF
          (fun _ _ => isQueryBoundP_pure _ _ 0)
        simpa only [Nat.add_zero, simulateQ_pure] using isQueryBoundP_mono_nat hAdd hcFLe
    | query_bind q mx ih =>
        intro fuel c0 c1 T_rem c_rem W_rem snap hZ hLoop
        let specBh := unifSpec + specAnsAt (MPrimGA ℓ Pt + BhGA S ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ))
        rcases q with u | (mp | gq)
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, restrictAnsAt] at hZ
          change IsQueryBoundP ((liftM (specBh.query (.inl u)) : OracleComp _ _) >>= _) _ 0 at hZ
          rw [isQueryBoundP_query_bind_iff] at hZ
          simp only [Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hZ
          rw [kindUnfilteredLoop_query_bind_inl, bind_assoc, simulateQ_bind]
          change IsQueryBoundP ((liftM ((unifSpec + specAnsAt _ ansB).query (.inl u)) : OracleComp _ _) >>= _) P c_rem
          rw [isQueryBoundP_query_bind_iff]
          simp only [hPUnif u, not_false_eq_true, true_or, ↓reduceIte, true_and]
          exact fun v => ih v (hZ v) hLoop
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
            Function.comp_apply, pure_bind] at hZ
          change IsQueryBoundP ((liftM (specBh.query (.inr (.inl mp))) : OracleComp _ _) >>= _) _ 0 at hZ
          rw [isQueryBoundP_query_bind_iff] at hZ
          simp only [↓reduceIte, not_true_eq_false, false_or] at hZ
          exact absurd hZ.1 (by omega)
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
            Function.comp_apply, pure_bind] at hZ
          change IsQueryBoundP ((liftM (specBh.query (.inr (.inr gq))) : OracleComp _ _) >>= _) _ 0 at hZ
          rw [isQueryBoundP_query_bind_iff] at hZ
          simp only [Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hZ
          rw [kindUnfilteredLoop_query_bind_inr]
          cases fuel with
          | zero => simp only [pure_bind, simulateQ_pure]; exact isQueryBoundP_pure _ _ _
          | succ fuel' =>
              by_cases hLen : (BitCodec.encode gq).length ≤ nIO
              · have hBranch : ∀ (hPos : if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0),
                    let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
                    let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
                    IsQueryBoundP
                      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
                        ((evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                            R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap
                            (BitCodec.encode gq) >>= fun res =>
                          if res.1 = [] then pure none
                          else kindUnfilteredLoop w nIO R (mx ((bhGame S ℓ).decR gq res.1))
                            fuel' c0' c1' res.2) >>= fun res =>
                          match res with
                          | none => pure false
                          | some (bOut, snapF) =>
                              evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                                  R.finishP R.tFin snapF [bOut] >>= fun resF =>
                              pure (decodeOrDefault false resF.1))) P c_rem := by
                  intro hPos c0' c1'
                  obtain ⟨tH, cH, wH, htHLe, _, hcHLe, _, hHH, _, hCntH, _⟩ := hLoop.2 gq hLen hPos
                  obtain ⟨hQBH, hPostH⟩ :=
                    evalRAMPhase_mprim_bound_and_post_ki hAnsLe hNE htHLe hHH hCntH hPUnif hPGame
                  rw [bind_assoc, simulateQ_bind]
                  refine isQueryBoundP_mono_nat
                    (aflIsQueryBoundP_bind_add (n₂ := c_rem - cH) hQBH fun res hRes => ?_) (by omega)
                  · by_cases hNil : res.1 = []
                    · simp only [hNil, ↓reduceIte, pure_bind, simulateQ_pure]
                      exact isQueryBoundP_pure _ _ _
                    · simp only [hNil, ↓reduceIte]
                      obtain ⟨⟨ans, hPairEnc⟩, hOutLen, _, hLoop'⟩ := hPostH res hRes hNil
                      have hDecEq : (bhGame S ℓ).decR gq res.1 = ans :=
                        bhGame_decR_of_pair_encode hPairEnc
                      have hShAns : ShortAnsAt (MPrimGA ℓ Pt + BhGA S ℓ)
                          (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
                          (.inr gq) ((bhGame S ℓ).decR gq res.1) := by
                        rw [hDecEq]
                        unfold ShortAnsAt
                        change (true :: BitCodec.encode (⟨gq, ans⟩ : Σ q, (BhGA S ℓ).Range q)).length ≤
                          (true :: BitCodec.encode gq).length + bhAnsBudgetTight S ℓ gq
                        rw [hPairEnc, List.length_cons, List.length_cons, List.length_append]
                        omega
                      exact ih ((bhGame S ℓ).decR gq res.1) (hZ ⟨(bhGame S ℓ).decR gq res.1, hShAns⟩) hLoop'
                by_cases hk : bhQueryKind gq = 1
                · by_cases hc1 : c1 = 0
                  · simp only [hLen, hk, hc1, ↓reduceIte, pure_bind, simulateQ_pure]
                    exact isQueryBoundP_pure _ _ _
                  · simpa only [hLen, hk, hc1, ↓reduceIte] using hBranch (by simp [hk]; omega)
                · by_cases hc0 : c0 = 0
                  · simp only [hLen, hk, hc0, ↓reduceIte, pure_bind, simulateQ_pure]
                    exact isQueryBoundP_pure _ _ _
                  · simpa only [hLen, hk, hc0, ↓reduceIte] using hBranch (by simp [hk]; omega)
              · simp only [hLen, ↓reduceIte, pure_bind, simulateQ_pure]
                exact isQueryBoundP_pure _ _ _
  have hFinal := aflIsQueryBoundP_bind_add (n₂ := c_R - cI) hQBI fun res₀ hRes₀ =>
    hLoopAndFin oa hZeroOA (hPostI res₀ hRes₀)
  exact isQueryBoundP_mono_nat hFinal (by omega)

/-! ### 2D. Observational Bridge (`kiObsState` + `deqOnAnsAt_stateT_of_deqOnAnsPred` → `KeyInd1KeyRoAdvantage`) -/

private theorem deqS_coin_const_ki {ι : Type} (W' : OracleSpec ι) {α : Type} (n : ℕ) (v₀ : α) :
    DEqS (advCoin W')
      ((OracleSpec.query (spec := unifSpec + W') (.inl n) :
        OracleComp (unifSpec + W') (Fin (n + 1))) >>= fun _ => pure v₀)
      (pure v₀) := by
  intro σ impl hc s
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_pure]
  have hc_n : (impl (.inl n)).run s =ᵈ ((fun u => (u, s)) <$> $[0..n]) := by
    have hcu := hc n s
    rw [advCoin, simulateQ_HasQuery_query] at hcu
    exact hcu
  have hConst : (((fun u => (u, s)) <$> ($[0..n] : ProbComp (Fin (n + 1)))) >>=
      fun p => (pure (v₀, p.2) : ProbComp (α × σ))) =ᵈ (pure (v₀, s) : ProbComp (α × σ)) := by
    simp only [bind_map_left]
    exact OracleComp.EvalDistEq.bind_const _ _
  exact (EvalDistEq.bind hc_n fun p => EvalDistEq.refl (pure (v₀, p.2) : ProbComp _)).trans hConst

private theorem deqS_stateT_absorbing_const_ki {ι₁ ι₂ τ α β : Type}
    {G' : OracleSpec ι₁} {W' : OracleSpec ι₂}
    (H_abs : QueryImpl G' (StateT τ (OracleComp (unifSpec + W'))))
    (s_abs : τ) (dflt : (gq : G'.Domain) → G'.Range gq)
    (hAbsH : ∀ gq, (H_abs gq).run s_abs = pure (dflt gq, s_abs))
    {K_abs : α × τ → OracleComp (unifSpec + W') β}
    (v₀ : β) (hAbsK : ∀ a, K_abs (a, s_abs) = pure v₀)
    (X_rem : OracleComp (unifSpec + G') α) :
    DEqS (advCoin W') (pure v₀)
      (((simulateQ
          ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + W'))).liftTarget
            (StateT τ (OracleComp (unifSpec + W'))) + H_abs)
          X_rem).run s_abs) >>= K_abs) := by
  induction X_rem using OracleComp.inductionOn with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, pure_bind, hAbsK]
      exact DEqS.refl _
  | query_bind q mx ih =>
      rcases q with n | gq
      · simp [StateT.run_monadLift, bind_assoc]
        exact (deqS_coin_const_ki W' n v₀).symm.trans
          (DEqS.bind (DEqS.refl _) fun u => ih u)
      · simp [hAbsH]
        exact ih (dflt gq)

private abbrev KiObsState (R : OracleRAMTransducer) :=
  Option (RAMSnapshot R.r × KiCaps × ℕ × ℕ × ℕ)

private def kiObsInv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w nIO : ℕ) (R : OracleRAMTransducer) : KiObsState R → Prop
  | none => True
  | some (snap, _, fuel, c0, c1) => KindObsLoop S ℓ MP w nIO R fuel c0 c1 snap

private def kiObsInit {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w nMax qTot cnt0 cnt1 : ℕ) (R : OracleRAMTransducer) (initCaps : KiCaps) :
    OracleComp (unifSpec + keyIndSpec S) (KiObsState R) :=
  kiFilterKI nMax none
    (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
      (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.initP R.tInit
        (RAMSnapshot.empty R.r) []))
    initCaps
    (fun p caps₁ => pure (some (p.2, caps₁, qTot, cnt0, cnt1)))

private def kiObsHandle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w nIO nMax : ℕ) (R : OracleRAMTransducer) :
    QueryImpl (BhG S ℓ) (StateT (KiObsState R) (OracleComp (unifSpec + keyIndSpec S))) :=
  fun gq => StateT.mk fun st =>
    match st with
    | none => pure (bhDfltWF S ℓ gq, none)
    | some (snap, caps, fuel, c0, c1) =>
        match fuel with
        | 0 => pure (bhDfltWF S ℓ gq, none)
        | fuel' + 1 =>
            if (BitCodec.encode gq).length ≤ nIO then
              if bhQueryKind gq = 1 then
                if c1 = 0 then pure (bhDfltWF S ℓ gq, none)
                else
                  kiFilterKI nMax (bhDfltWF S ℓ gq, none)
                    (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                      (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                        R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap
                        (BitCodec.encode gq)))
                    caps
                    (fun p caps' =>
                      if p.1 = [] then pure (bhDfltWF S ℓ gq, none)
                      else pure ((bhGame S ℓ).decR gq p.1, some (p.2, caps', fuel', c0, c1 - 1)))
              else
                if c0 = 0 then pure (bhDfltWF S ℓ gq, none)
                else
                  kiFilterKI nMax (bhDfltWF S ℓ gq, none)
                    (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                      (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                        R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap
                        (BitCodec.encode gq)))
                    caps
                    (fun p caps' =>
                      if p.1 = [] then pure (bhDfltWF S ℓ gq, none)
                      else pure ((bhGame S ℓ).decR gq p.1, some (p.2, caps', fuel', c0 - 1, c1)))
            else pure (bhDfltWF S ℓ gq, none)

private def kiObsFin {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w nMax : ℕ) (R : OracleRAMTransducer) :
    Bool × KiObsState R → OracleComp (unifSpec + keyIndSpec S) Bool
  | (_, none) => pure false
  | (bOut, some (snap, caps, _, _, _)) =>
      kiFilterKI nMax false
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
            R.finishP R.tFin snap [bOut]))
        caps
        (fun p _ => pure (decodeOrDefault false p.1))

private theorem support_restrictAnsAt_kiFilterKI_subset {S : Setup} {α β : Type}
    (ansK : KeyIndQuery S → ℕ) (nMax : ℕ) (dflt : β)
    (t : OracleComp (unifSpec + keyIndSpec S) α) (caps : KiCaps)
    (K : α → KiCaps → OracleComp (unifSpec + keyIndSpec S) β) {y : β}
    (hy : y ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
      (kiFilterKI nMax dflt t caps K))) :
    y = dflt ∨ ∃ a ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) t),
      ∃ caps', y ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (K a caps')) := by
  induction t using OracleComp.inductionOn generalizing caps with
  | pure a => exact Or.inr ⟨a, by simp, caps, hy⟩
  | query_bind q mx ih =>
      rcases q with u | kq
      · rw [kiFilterKI_query_bind_inl, simulateQ_bind, mem_support_bind_iff] at hy
        obtain ⟨v, hv, h2⟩ := hy
        rcases ih v caps h2 with rfl | ⟨a, ha, caps', hK⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, by rw [simulateQ_bind, mem_support_bind_iff]; exact ⟨v, hv, ha⟩, caps', hK⟩
      · rw [kiFilterKI_query_bind_inr] at hy
        cases hSt : kiCapStep nMax caps kq with
        | none =>
            simp only [hSt, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hy
            exact Or.inl hy
        | some caps' =>
            simp only [hSt, simulateQ_bind, mem_support_bind_iff] at hy
            obtain ⟨a, ha, h2⟩ := hy
            rcases ih a caps' h2 with rfl | ⟨b, hb, caps'', hK⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨b, by rw [simulateQ_bind, mem_support_bind_iff]; exact ⟨a, ha, hb⟩, caps'', hK⟩

private theorem simulateQ_restrictAnsAt_kiFilterKI_bind_deq {S : Setup} {α β γ : Type}
    (ansK : KeyIndQuery S → ℕ) (nMax : ℕ) (dflt₁ : β) (dflt₂ : γ)
    (t : OracleComp (unifSpec + keyIndSpec S) α) (caps : KiCaps)
    (K₁ : α → KiCaps → OracleComp (unifSpec + keyIndSpec S) β)
    (F : β → OracleComp (unifSpec + keyIndSpec S) γ)
    (K₂ : α → KiCaps → OracleComp (unifSpec + keyIndSpec S) γ)
    (hDflt : DEqS (advCoin (specAnsAt (keyIndSpec S) ansK))
      (pure dflt₂) (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (F dflt₁)))
    (hCont : ∀ a ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) t), ∀ caps',
      DEqS (advCoin (specAnsAt (keyIndSpec S) ansK))
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (K₂ a caps'))
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (K₁ a caps' >>= F))) :
    DEqS (advCoin (specAnsAt (keyIndSpec S) ansK))
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (kiFilterKI nMax dflt₂ t caps K₂))
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (kiFilterKI nMax dflt₁ t caps K₁ >>= F)) := by
  induction t using OracleComp.inductionOn generalizing caps with
  | pure a => exact hCont a (by simp) caps
  | query_bind q mx ih =>
      rcases q with u | kq
      · rw [kiFilterKI_query_bind_inl, kiFilterKI_query_bind_inl, bind_assoc,
          simulateQ_bind, simulateQ_bind]
        exact DEqS.bind (DEqS.refl _) fun v =>
          ih v caps fun a ha => hCont a (by
            rw [simulateQ_bind, mem_support_bind_iff]
            exact ⟨v, by simp [restrictAnsAt], ha⟩)
      · rw [kiFilterKI_query_bind_inr, kiFilterKI_query_bind_inr]
        cases kiCapStep nMax caps kq with
        | none =>
            simp only [pure_bind, simulateQ_pure]
            exact hDflt
        | some caps' =>
            simp only [bind_assoc, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, restrictAnsAt, map_eq_bind_pure_comp,
              Function.comp_apply, pure_bind, id_eq]
            refine DEqS.bind (DEqS.refl _) fun a => ?_
            rw [← simulateQ_bind]
            exact ih a.1 caps' fun b hb => hCont b (by
              rw [simulateQ_bind, mem_support_bind_iff]
              exact ⟨a.1, by simp [restrictAnsAt], hb⟩)

private theorem kiObs_none_absorbing {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (MP : ModelPrimBundle ℓ Pt) (w nIO nMax : ℕ) (R : OracleRAMTransducer)
    (X : OracleComp (unifSpec + BhG S ℓ) Bool) :
    let ansK := keyIndAnsBudget S
    DEqS (advCoin (specAnsAt (keyIndSpec S) ansK)) (pure false)
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (((simulateQ
            ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + keyIndSpec S))).liftTarget
              (StateT (KiObsState R) (OracleComp (unifSpec + keyIndSpec S))) +
              kiObsHandle S MP w nIO nMax R) X).run none) >>=
          kiObsFin S MP w nMax R)) := by
  intro ansK
  let W' := specAnsAt (keyIndSpec S) ansK
  let H_k : QueryImpl (BhG S ℓ) (StateT (KiObsState R) (OracleComp (unifSpec + W'))) :=
    fun gq => StateT.mk fun st =>
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) ((kiObsHandle S MP w nIO nMax R gq).run st)
  have hPush : ∀ (Y : OracleComp (unifSpec + BhG S ℓ) Bool) (st : KiObsState R),
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        ((simulateQ
            ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + keyIndSpec S))).liftTarget
              (StateT (KiObsState R) (OracleComp (unifSpec + keyIndSpec S))) +
              kiObsHandle S MP w nIO nMax R) Y).run st) =
      ((simulateQ
          ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + W'))).liftTarget
            (StateT (KiObsState R) (OracleComp (unifSpec + W'))) + H_k) Y).run st) := by
    intro Y
    induction Y using OracleComp.inductionOn with
    | pure b => intro st; simp
    | query_bind q mx ih =>
        intro st
        rcases q with u | gq
        · simp [StateT.run_monadLift, restrictAnsAt, OracleComp.liftM_eq_liftM_liftM]
          exact bind_congr fun v => ih v st
        · simp [H_k]
          exact bind_congr fun p => ih p.1 p.2
  rw [simulateQ_bind, hPush X none]
  exact deqS_stateT_absorbing_const_ki H_k none (bhDfltWF S ℓ)
    (fun gq => by simp [H_k, kiObsHandle])
    false (fun b => by simp [kiObsFin]) X

private theorem kiObsInit_inv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    {w nIO nMax qTot cnt0 cnt1 : ℕ} {R : OracleRAMTransducer} {initCaps : KiCaps}
    (hObs : KindObsChain S ℓ MP w nIO qTot cnt0 cnt1 R)
    {st : KiObsState R}
    (hst : st ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
      (kiObsInit S MP w nMax qTot cnt0 cnt1 R initCaps))) :
    kiObsInv S MP w nIO R st := by
  rcases support_restrictAnsAt_kiFilterKI_subset (keyIndAnsBudget S) nMax none _ initCaps _ hst with
    rfl | ⟨p, hp, caps₁, hK⟩
  · trivial
  · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hK
    subst hK
    exact hObs p hp

private theorem kiObsHandle_fit_inv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    {w nIO nMax : ℕ} {R : OracleRAMTransducer}
    (gq : (BhG S ℓ).Domain) (st : KiObsState R) (hInv : kiObsInv S MP w nIO R st) :
    ∀ x ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
      ((kiObsHandle S MP w nIO nMax R gq).run st)),
      bhGoodAns w S ℓ gq x.1 ∧ kiObsInv S MP w nIO R x.2 := by
  have hDflt : bhGoodAns w S ℓ gq (bhDfltWF S ℓ gq) := bhDfltWF_short_and_wf w S ℓ gq
  intro x hx
  cases st with
  | none =>
      simp only [kiObsHandle, StateT.run_mk, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact ⟨hDflt, trivial⟩
  | some lv =>
      rcases lv with ⟨snap, caps, fuel, c0, c1⟩
      cases fuel with
      | zero =>
          simp only [kiObsHandle, StateT.run_mk, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
          subst hx; exact ⟨hDflt, trivial⟩
      | succ fuel' =>
          dsimp only [kiObsHandle, StateT.run_mk] at hx
          have hArm : ∀ (hLen : (BitCodec.encode gq).length ≤ nIO)
              (hPos : if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0),
              let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
              let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
              x ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                (kiFilterKI nMax (bhDfltWF S ℓ gq, none)
                  (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                    (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                      R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap
                      (BitCodec.encode gq)))
                  caps
                  (fun p caps' =>
                    if p.1 = [] then pure (bhDfltWF S ℓ gq, none)
                    else pure ((bhGame S ℓ).decR gq p.1, some (p.2, caps', fuel', c0', c1'))))) →
              bhGoodAns w S ℓ gq x.1 ∧ kiObsInv S MP w nIO R x.2 := by
            intro hLen hPos c0' c1' hx'
            rcases support_restrictAnsAt_kiFilterKI_subset (keyIndAnsBudget S) nMax _ _ caps _ hx' with
              rfl | ⟨p, hp, caps', hK⟩
            · exact ⟨hDflt, trivial⟩
            · split_ifs at hK with hNil
              · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hK
                subst hK; exact ⟨hDflt, trivial⟩
              · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hK
                subst hK
                obtain ⟨_, ⟨ans, hPairEnc, hDecEq⟩, hOLe, hWF, hLoop'⟩ := hInv gq hLen hPos p hp
                refine ⟨⟨?_, hWF⟩, hLoop'⟩
                unfold ShortAnsAt
                rw [hDecEq, hPairEnc, List.length_append]
                omega
          by_cases hLen : (BitCodec.encode gq).length ≤ nIO
          · by_cases hk : bhQueryKind gq = 1
            · by_cases hc1 : c1 = 0
              · simp only [hLen, hk, hc1, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hx
                subst hx; exact ⟨hDflt, trivial⟩
              · simp only [hLen, hk, hc1, ↓reduceIte] at hx
                exact hArm hLen (by simp [hk]; omega) (by simpa [hk] using hx)
            · by_cases hc0 : c0 = 0
              · simp only [hLen, hk, hc0, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hx
                subst hx; exact ⟨hDflt, trivial⟩
              · simp only [hLen, hk, hc0, ↓reduceIte] at hx
                exact hArm hLen (by simp [hk]; omega) (by simpa [hk] using hx)
          · simp only [hLen, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx
            subst hx; exact ⟨hDflt, trivial⟩

private theorem kiKindEval_deq_kiObs {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup}
    (MP : ModelPrimBundle ℓ Pt) {w nIO nMax qTot cnt0 cnt1 : ℕ}
    {R : OracleRAMTransducer} {initCaps : KiCaps}
    (hObs : KindObsChain S ℓ MP w nIO qTot cnt0 cnt1 R)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool)
    (hZeroOA : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) oa)
      (fun q => q matches .inr (.inl _)) 0) :
    deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (kiKindEval w nIO nMax R qTot cnt0 cnt1 initCaps oa))
      (kiObsInit S MP w nMax qTot cnt0 cnt1 R initCaps >>= fun st₀ =>
        ((simulateQ
            ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + keyIndSpec S))).liftTarget
              (StateT (KiObsState R) (OracleComp (unifSpec + keyIndSpec S))) +
              kiObsHandle S MP w nIO nMax R)
            (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) oa)).run st₀) >>=
          kiObsFin S MP w nMax R) := by
  let ansK := keyIndAnsBudget S
  let simKI := simMPrimAdv ℓ Pt MP (keyIndSpec S)
  let simBh := simMPrimAdv ℓ Pt MP (BhGA S ℓ)
  let runObs : OracleComp (unifSpec + BhG S ℓ) Bool → KiObsState R →
      OracleComp (unifSpec + keyIndSpec S) Bool := fun X st =>
    ((simulateQ
        ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + keyIndSpec S))).liftTarget
          (StateT (KiObsState R) (OracleComp (unifSpec + keyIndSpec S))) +
          kiObsHandle S MP w nIO nMax R) X).run st) >>= kiObsFin S MP w nMax R
  have hLoopDeq : ∀ (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool)
      {fuel c0 c1 : ℕ} {snap : RAMSnapshot R.r} {caps : KiCaps},
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
            (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) X)
        (fun q => q matches .inr (.inl _)) 0 →
      KindObsLoop S ℓ MP w nIO R fuel c0 c1 snap →
      DEqS (advCoin (specAnsAt (keyIndSpec S) ansK))
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
          (kiFilterKI nMax false
            (simulateQ simKI
              (kindUnfilteredLoop w nIO R X fuel c0 c1 snap >>= fun res =>
                match res with
                | none => pure false
                | some (bOut, snapF) =>
                    evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                        R.finishP R.tFin snapF [bOut] >>= fun resF =>
                    pure (decodeOrDefault false resF.1)))
            caps (fun b _ => pure b)))
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
          (runObs (simulateQ simBh X) (some (snap, caps, fuel, c0, c1)))) := by
    intro X
    induction X using OracleComp.inductionOn with
    | pure bOut =>
        intro fuel c0 c1 snap caps _ _
        simp only [kindUnfilteredLoop, OracleComp.construct_pure, pure_bind, simulateQ_bind,
          simulateQ_pure, kiFilterKI_bind, kiFilterKI_pure, runObs, StateT.run_pure, kiObsFin]
        exact DEqS.refl _
    | query_bind q mx ih =>
        intro fuel c0 c1 snap caps hZ hObsL
        let specBh := unifSpec + specAnsAt (MPrimGA ℓ Pt + BhGA S ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ))
        rcases q with u | (mp | gq)
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, restrictAnsAt] at hZ
          change IsQueryBoundP ((liftM (specBh.query (.inl u)) : OracleComp _ _) >>= _) _ 0 at hZ
          rw [isQueryBoundP_query_bind_iff] at hZ
          simp only [Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hZ
          rw [kindUnfilteredLoop_query_bind_inl, bind_assoc, simulateQ_bind]
          have hLhsQ : simulateQ simKI (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl u)) : OracleComp _ _) =
              (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) : OracleComp _ _) := rfl
          rw [hLhsQ, kiFilterKI_query_bind_inl]
          have hRhsU :
              runObs (simulateQ simBh ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (.inl u)) :
                OracleComp _ _) >>= mx)) (some (snap, caps, fuel, c0, c1)) =
              ((liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) : OracleComp _ _) >>=
                fun v => runObs (simulateQ simBh (mx v)) (some (snap, caps, fuel, c0, c1))) := by
            simp only [runObs, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, simBh, simMPrimAdv, StateT.run_bind, bind_assoc]
            have hStepU :
                (simulateQ
                  ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + keyIndSpec S))).liftTarget
                    (StateT (KiObsState R) (OracleComp (unifSpec + keyIndSpec S))) +
                    kiObsHandle S MP w nIO nMax R)
                  (query (spec := unifSpec + BhG S ℓ) (.inl u) : OracleComp _ _)).run
                    (some (snap, caps, fuel, c0, c1)) =
                ((liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) :
                  OracleComp (unifSpec + keyIndSpec S) (Fin (u + 1))) >>=
                    fun v => pure (v, some (snap, caps, fuel, c0, c1))) := by
              simp [map_eq_bind_pure_comp]
              rfl
            rw [hStepU]
            simp only [bind_assoc, pure_bind]
            rfl
          rw [hRhsU, simulateQ_bind, simulateQ_bind]
          exact DEqS.bind (DEqS.refl _) fun v => ih v (hZ v) hObsL
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
            Function.comp_apply, pure_bind] at hZ
          change IsQueryBoundP ((liftM (specBh.query (.inr (.inl mp))) : OracleComp _ _) >>= _) _ 0 at hZ
          rw [isQueryBoundP_query_bind_iff] at hZ
          simp only [↓reduceIte, not_true_eq_false, false_or] at hZ
          exact absurd hZ.1 (by omega)
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
            Function.comp_apply, pure_bind] at hZ
          change IsQueryBoundP ((liftM (specBh.query (.inr (.inr gq))) : OracleComp _ _) >>= _) _ 0 at hZ
          rw [isQueryBoundP_query_bind_iff] at hZ
          simp only [Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hZ
          have hRhsQuery :
              runObs (simulateQ simBh (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ))
                (.inr (.inr gq)) >>= mx)) (some (snap, caps, fuel, c0, c1)) =
              ((kiObsHandle S MP w nIO nMax R gq).run (some (snap, caps, fuel, c0, c1)) >>=
                fun p => runObs (simulateQ simBh (mx p.1)) p.2) := by
            simp only [runObs, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, simBh, simMPrimAdv, StateT.run_bind, bind_assoc]
            have hStepG :
                simulateQ
                  ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + keyIndSpec S))).liftTarget
                    (StateT (KiObsState R) (OracleComp (unifSpec + keyIndSpec S))) +
                    kiObsHandle S MP w nIO nMax R)
                  (query (spec := unifSpec + BhG S ℓ) (.inr gq) : OracleComp _ _) =
                kiObsHandle S MP w nIO nMax R gq := by
              simp
            rw [hStepG]
            congr 1
          rw [hRhsQuery, kindUnfilteredLoop_query_bind_inr]
          cases fuel with
          | zero =>
              simp only [pure_bind, simulateQ_pure, kiFilterKI_pure, kiObsHandle, StateT.run_mk]
              exact kiObs_none_absorbing S MP w nIO nMax R (simulateQ simBh (mx (bhDfltWF S ℓ gq)))
          | succ fuel' =>
              have hStep : ∀ (hLen : (BitCodec.encode gq).length ≤ nIO)
                  (hPos : if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0),
                  let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
                  let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
                  DEqS (advCoin (specAnsAt (keyIndSpec S) ansK))
                    (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                      (kiFilterKI nMax false
                        (simulateQ simKI
                          ((evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                              R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap
                              (BitCodec.encode gq) >>= fun res =>
                            if res.1 = [] then pure none
                            else kindUnfilteredLoop w nIO R (mx ((bhGame S ℓ).decR gq res.1))
                              fuel' c0' c1' res.2) >>= fun res =>
                            match res with
                            | none => pure false
                            | some (bOut, snapF) =>
                                evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                                    R.finishP R.tFin snapF [bOut] >>= fun resF =>
                                pure (decodeOrDefault false resF.1)))
                        caps (fun b _ => pure b)))
                    (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                      (kiFilterKI nMax (bhDfltWF S ℓ gq, none)
                        (simulateQ simKI
                          (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                            R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap
                            (BitCodec.encode gq)))
                        caps
                        (fun p caps' =>
                          if p.1 = [] then pure (bhDfltWF S ℓ gq, none)
                          else pure ((bhGame S ℓ).decR gq p.1, some (p.2, caps', fuel', c0', c1'))) >>=
                        fun p => runObs (simulateQ simBh (mx p.1)) p.2)) := by
                intro hLen hPos c0' c1'
                rw [bind_assoc, simulateQ_bind, kiFilterKI_bind]
                refine simulateQ_restrictAnsAt_kiFilterKI_bind_deq ansK nMax
                  (bhDfltWF S ℓ gq, none) false _ caps _ _ _
                  (kiObs_none_absorbing S MP w nIO nMax R (simulateQ simBh (mx (bhDfltWF S ℓ gq))))
                  fun p hp caps' => ?_
                obtain ⟨hNe, ⟨ans, hPairEnc, hDecEq⟩, hOLe, _, hObs'⟩ := hObsL gq hLen hPos p hp
                simp only [hNe, ↓reduceIte, pure_bind]
                have hShAns : ShortAnsAt (MPrimGA ℓ Pt + BhGA S ℓ)
                    (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
                    (.inr gq) ((bhGame S ℓ).decR gq p.1) := by
                  rw [hDecEq]
                  unfold ShortAnsAt
                  change (true :: BitCodec.encode (⟨gq, ans⟩ : Σ q, (BhGA S ℓ).Range q)).length ≤
                    (true :: BitCodec.encode gq).length + bhAnsBudgetTight S ℓ gq
                  rw [hPairEnc, List.length_cons, List.length_cons, List.length_append]
                  omega
                exact ih ((bhGame S ℓ).decR gq p.1) (hZ ⟨(bhGame S ℓ).decR gq p.1, hShAns⟩) hObs'
              by_cases hLen : (BitCodec.encode gq).length ≤ nIO
              · by_cases hk : bhQueryKind gq = 1
                · by_cases hc1 : c1 = 0
                  · simp only [hLen, hk, hc1, ↓reduceIte, pure_bind, simulateQ_pure, kiFilterKI_pure,
                      kiObsHandle, StateT.run_mk]
                    exact kiObs_none_absorbing S MP w nIO nMax R (simulateQ simBh (mx (bhDfltWF S ℓ gq)))
                  · simp only [hLen, hk, hc1, ↓reduceIte, kiObsHandle, StateT.run_mk]
                    simpa only [hk, ↓reduceIte] using hStep hLen (by simp [hk]; omega)
                · by_cases hc0 : c0 = 0
                  · simp only [hLen, hk, hc0, ↓reduceIte, pure_bind, simulateQ_pure, kiFilterKI_pure,
                      kiObsHandle, StateT.run_mk]
                    exact kiObs_none_absorbing S MP w nIO nMax R (simulateQ simBh (mx (bhDfltWF S ℓ gq)))
                  · simp only [hLen, hk, hc0, ↓reduceIte, kiObsHandle, StateT.run_mk]
                    simpa only [hk, ↓reduceIte] using hStep hLen (by simp [hk]; omega)
              · simp only [hLen, ↓reduceIte, pure_bind, simulateQ_pure, kiFilterKI_pure,
                  kiObsHandle, StateT.run_mk]
                exact kiObs_none_absorbing S MP w nIO nMax R (simulateQ simBh (mx (bhDfltWF S ℓ gq)))
  -- Combine `initP` with `hLoopDeq`:
  unfold deqOnAnsAt
  dsimp only [kiKindEval, kindUnfilteredEval, kiObsInit]
  rw [kiFilterTree_simMPrimAdv, simulateQ_bind, kiFilterKI_bind]
  simp only [simulateQ_pure]
  change DEqS _ _ (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
    (kiFilterKI nMax none _ initCaps _ >>= fun st₀ => runObs (simulateQ simBh oa) st₀))
  refine simulateQ_restrictAnsAt_kiFilterKI_bind_deq ansK nMax none false _ initCaps _
    (fun st₀ => runObs (simulateQ simBh oa) st₀) _
    (by simpa only [runObs] using kiObs_none_absorbing S MP w nIO nMax R (simulateQ simBh oa))
    fun p₀ hp₀ caps₁ => ?_
  simp only [pure_bind]
  exact hLoopDeq oa hZeroOA (hObs p₀ hp₀)

private def liftBhToMPrim {ℓ : ℕ} {Pt : Type} {S : Setup} :
    QueryImpl (unifSpec + BhGA S ℓ) (OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)))
  | .inl u => (query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (.inl u) : OracleComp _ _)
  | .inr gq => (query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (.inr (.inr gq)) : OracleComp _ _)

private theorem kiObs_B_A_eq_evalKernel {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup}
    (MP : ModelPrimBundle ℓ Pt) {w nIO nMax qTot cnt0 cnt1 : ℕ}
    {R : OracleRAMTransducer} (b_ki : QueryBudget)
    (hObs : KindObsChain S ℓ MP w nIO qTot cnt0 cnt1 R)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hQTot : IsQueryBoundP B_A (fun q => (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) q = true) qTot)
    (hK1 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true) cnt1)
    (hK0 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true) cnt0)
    (hFitIO : AllGameQueriesFit nIO B_A)
    (oa_resamp : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hQB_res : QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary S) b_ki)
    (hFit_res : AllGameQueriesFit nMax oa_resamp)
    (hEq_res : eqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) oa_resamp
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (R.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot))) :
    deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
      (kiObsInit S MP w nMax qTot cnt0 cnt1 R (kiInitCaps S b_ki) >>= fun st₀ =>
        ((simulateQ
            ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + keyIndSpec S))).liftTarget
              (StateT (KiObsState R) (OracleComp (unifSpec + keyIndSpec S))) +
              kiObsHandle S MP w nIO nMax R) B_A).run st₀) >>=
          kiObsFin S MP w nMax R)
      oa_resamp := by
  let ansK := keyIndAnsBudget S
  let simKI := simMPrimAdv ℓ Pt MP (keyIndSpec S)
  let liftB : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool :=
    simulateQ (liftBhToMPrim (ℓ := ℓ) (Pt := Pt) (S := S)) B_A
  have hSimLift : simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) liftB = B_A := by
    suffices hAll : ∀ X : OracleComp (unifSpec + BhG S ℓ) Bool,
        simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
          (simulateQ (liftBhToMPrim (ℓ := ℓ) (Pt := Pt) (S := S)) X) = X from hAll B_A
    intro X
    induction X using OracleComp.inductionOn with
    | pure b => simp
    | query_bind q mx ih =>
        rcases q with u | gq
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, liftBhToMPrim]
          have hQ : simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
              (query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (.inl u) : OracleComp _ _) =
              (liftM ((unifSpec + BhG S ℓ).query (.inl u)) : OracleComp _ _) := rfl
          rw [hQ]
          exact bind_congr fun v => ih v
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, liftBhToMPrim]
          have hQ : simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
              (query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (.inr (.inr gq)) : OracleComp _ _) =
              (liftM ((unifSpec + BhG S ℓ).query (.inr gq)) : OracleComp _ _) := rfl
          rw [hQ]
          exact bind_congr fun a => ih a
  have hZeroLift : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) liftB)
      (fun q => q matches .inr (.inl _)) 0 := by
    let ansBh := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := BhGA S ℓ)
      (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)
    let specBh := unifSpec + specAnsAt (MPrimGA ℓ Pt + BhGA S ℓ) ansBh
    suffices hAll : ∀ X : OracleComp (unifSpec + BhG S ℓ) Bool,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ) ansBh)
            (simulateQ (liftBhToMPrim (ℓ := ℓ) (Pt := Pt) (S := S)) X))
          (fun q => q matches .inr (.inl _)) 0 from hAll B_A
    intro X
    induction X using OracleComp.inductionOn with
    | pure b => simp only [simulateQ_pure]; exact isQueryBoundP_pure _ _ _
    | query_bind q mx ih =>
        rcases q with u | gq
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, id_map, liftBhToMPrim, simulateQ_restrictAnsAt_inl_ki]
          change IsQueryBoundP ((liftM (specBh.query (.inl u)) : OracleComp _ _) >>= _) _ 0
          rw [isQueryBoundP_query_bind_iff]
          simp only [Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
          exact fun v => ih v
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
            OracleQuery.cont_query, liftBhToMPrim, simulateQ_restrictAnsAt_inr_ki,
            map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
          change IsQueryBoundP ((liftM (specBh.query (.inr (.inr gq))) : OracleComp _ _) >>= _) _ 0
          rw [isQueryBoundP_query_bind_iff]
          simp only [Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
          exact fun a => ih a.1
  -- Step 1: `kiObs` on `B_A` = `kiKindEval` on `liftB` (under `deqOnAnsAt ansK`)
  have h1 : deqOnAnsAt (spec := keyIndSpec S) ansK
      (kiObsInit S MP w nMax qTot cnt0 cnt1 R (kiInitCaps S b_ki) >>= fun st₀ =>
        ((simulateQ
            ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + keyIndSpec S))).liftTarget
              (StateT (KiObsState R) (OracleComp (unifSpec + keyIndSpec S))) +
              kiObsHandle S MP w nIO nMax R) B_A).run st₀) >>=
          kiObsFin S MP w nMax R)
      (simulateQ simKI (kiKindEval w nIO nMax R qTot cnt0 cnt1 (kiInitCaps S b_ki) liftB)) := by
    rw [← hSimLift]
    exact (kiKindEval_deq_kiObs MP hObs liftB hZeroLift).symm
  -- Step 2: Under `restrictAnsAt ansK`, `kindUnfilteredEval` on `liftB` equals `R.evalKernel ... B_A`!
  have hUnfEq :
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (simulateQ simKI (kindUnfilteredEval w nIO R qTot cnt0 cnt1 liftB)) =
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (simulateQ simKI
          (R.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot)) := by
    have hLoopEq : ∀ (X : OracleComp (unifSpec + BhG S ℓ) Bool) {fuel c0 c1 : ℕ} {snap : RAMSnapshot R.r},
        IsQueryBoundP X (fun q => (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) q = true) fuel →
        IsQueryBoundP X (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true) c1 →
        IsQueryBoundP X (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true) c0 →
        AllGameQueriesFit nIO X →
        KindObsLoop S ℓ MP w nIO R fuel c0 c1 snap →
        simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
          (simulateQ simKI
            (kindUnfilteredLoop w nIO R
                (simulateQ (liftBhToMPrim (ℓ := ℓ) (Pt := Pt) (S := S)) X) fuel c0 c1 snap >>= fun res =>
              match res with
              | none => pure false
              | some (bOut, snapF) =>
                  evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                      R.finishP R.tFin snapF [bOut] >>= fun resF =>
                  pure (decodeOrDefault false resF.1))) =
        simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
          (simulateQ simKI
            (MainSecurity.runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ)) (bhGame S ℓ)
                (kindWire S ℓ Pt).cAOut X fuel snap >>= fun p =>
              evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                  R.finishP R.tFin p.2 ((kindWire S ℓ Pt).cAOut.encode p.1) >>= fun resF =>
              pure ((kindWire S ℓ Pt).cOut.decodeOut resF.1))) := by
      intro X
      induction X using OracleComp.inductionOn with
      | pure bOut =>
          intro fuel c0 c1 snap _ _ _ _ _
          simp only [simulateQ_pure, kindUnfilteredLoop, MainSecurity.runRAMHandleLoop,
            OracleComp.construct_pure, pure_bind]
          rfl
      | query_bind q mx ih =>
          intro fuel c0 c1 snap hQT hQ1 hQ0 hFit hObsL
          rw [isQueryBoundP_query_bind_iff] at hQT hQ1 hQ0
          rcases q with u | gq
          · have hIGu : (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) (.inl u) = false := rfl
            have hLP1u : liftPred (fun gq' => decide (bhQueryKind gq' = 1)) (.inl u : ℕ ⊕ (BhG S ℓ).Domain) = false := rfl
            have hLP0u : liftPred (fun gq' => decide (bhQueryKind gq' ≠ 1)) (.inl u : ℕ ⊕ (BhG S ℓ).Domain) = false := rfl
            simp only [hIGu, hLP1u, hLP0u, Bool.false_eq_true, not_false_eq_true, true_or,
              ↓reduceIte, true_and] at hQT hQ1 hQ0
            simp only [AllGameQueriesFit, OracleComp.construct_query_bind] at hFit
            have hLU : simulateQ (liftBhToMPrim (ℓ := ℓ) (Pt := Pt) (S := S))
                ((liftM ((unifSpec + BhG S ℓ).query (.inl u)) : OracleComp _ _) >>= mx) =
                ((liftM ((unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)).query (.inl u)) : OracleComp _ _) >>=
                  fun v => simulateQ (liftBhToMPrim (ℓ := ℓ) (Pt := Pt) (S := S)) (mx v)) := rfl
            rw [hLU, kindUnfilteredLoop_query_bind_inl]
            have hRU : MainSecurity.runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ)) (bhGame S ℓ)
                (kindWire S ℓ Pt).cAOut
                ((liftM ((unifSpec + BhG S ℓ).query (.inl u)) : OracleComp _ _) >>= mx) fuel snap =
                ((liftM ((unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)).query (.inl u)) : OracleComp _ _) >>=
                  fun v => MainSecurity.runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                    R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ)) (bhGame S ℓ)
                    (kindWire S ℓ Pt).cAOut (mx v) fuel snap) := rfl
            rw [hRU, bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind,
              simulateQ_bind, simulateQ_bind]
            exact bind_congr fun v => ih v (hQT v) (hQ1 v) (hQ0 v) (hFit v) hObsL
          · have hIGg : (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) (.inr gq) = true := rfl
            simp only [hIGg, not_true_eq_false, false_or, ↓reduceIte] at hQT
            simp only [AllGameQueriesFit, OracleComp.construct_query_bind] at hFit
            obtain ⟨hLen, hFit'⟩ := hFit
            cases fuel with
            | zero => exact absurd hQT.1 (by omega)
            | succ fuel' =>
                have hLG : simulateQ (liftBhToMPrim (ℓ := ℓ) (Pt := Pt) (S := S))
                    ((liftM ((unifSpec + BhG S ℓ).query (.inr gq)) : OracleComp _ _) >>= mx) =
                    ((liftM ((unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)).query (.inr (.inr gq))) : OracleComp _ _) >>=
                      fun a => simulateQ (liftBhToMPrim (ℓ := ℓ) (Pt := Pt) (S := S)) (mx a)) := rfl
                rw [hLG, kindUnfilteredLoop_query_bind_inr]
                have hRG : MainSecurity.runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                    R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ)) (bhGame S ℓ)
                    (kindWire S ℓ Pt).cAOut
                    ((liftM ((unifSpec + BhG S ℓ).query (.inr gq)) : OracleComp _ _) >>= mx) (fuel' + 1) snap =
                    (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                      R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap ((bhGame S ℓ).encQ gq) >>=
                      fun res => MainSecurity.runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + keyIndSpec S)
                        w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ))
                        (bhGame S ℓ) (kindWire S ℓ Pt).cAOut (mx ((bhGame S ℓ).decR gq res.1))
                        fuel' res.2) := rfl
                rw [hRG]
                have hBody : ∀ (hPos : if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0),
                    let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
                    let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
                    simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                      (simulateQ simKI
                        ((evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                            R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap
                            (BitCodec.encode gq) >>= fun res =>
                          if res.1 = [] then pure none
                          else kindUnfilteredLoop w nIO R
                            (simulateQ (liftBhToMPrim (ℓ := ℓ) (Pt := Pt) (S := S)) (mx ((bhGame S ℓ).decR gq res.1)))
                            fuel' c0' c1' res.2) >>= fun res =>
                          match res with
                          | none => pure false
                          | some (bOut, snapF) =>
                              evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                                  R.finishP R.tFin snapF [bOut] >>= fun resF =>
                              pure (decodeOrDefault false resF.1))) =
                    simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                      (simulateQ simKI
                        ((evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                            R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap
                            ((bhGame S ℓ).encQ gq) >>= fun res =>
                          MainSecurity.runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + keyIndSpec S)
                            w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ))
                            (bhGame S ℓ) (kindWire S ℓ Pt).cAOut (mx ((bhGame S ℓ).decR gq res.1))
                            fuel' res.2) >>= fun p =>
                          evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                              R.finishP R.tFin p.2 ((kindWire S ℓ Pt).cAOut.encode p.1) >>= fun resF =>
                          pure ((kindWire S ℓ Pt).cOut.decodeOut resF.1))) := by
                  intro hPos c0' c1'
                  have hEncEq : (bhGame S ℓ).encQ gq = BitCodec.encode gq := rfl
                  rw [hEncEq, bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind,
                    simulateQ_bind, simulateQ_bind]
                  refine bind_congr_of_forall_mem_support _ fun res hRes => ?_
                  obtain ⟨hNe, _, _, _, hObs'⟩ := hObsL gq hLen hPos res hRes
                  simp only [hNe, ↓reduceIte]
                  have hLP1g : liftPred (fun gq' => decide (bhQueryKind gq' = 1)) (.inr gq : ℕ ⊕ (BhG S ℓ).Domain) =
                      decide (bhQueryKind gq = 1) := rfl
                  have hLP0g : liftPred (fun gq' => decide (bhQueryKind gq' ≠ 1)) (.inr gq : ℕ ⊕ (BhG S ℓ).Domain) =
                      decide (bhQueryKind gq ≠ 1) := rfl
                  have hQ1' : IsQueryBoundP (mx ((bhGame S ℓ).decR gq res.1))
                      (fun q => liftPred (fun gq' => decide (bhQueryKind gq' = 1)) q = true) c1' := by
                    by_cases hk : bhQueryKind gq = 1
                    · simp only [hLP1g, hk, decide_true, not_true_eq_false, false_or, ↓reduceIte] at hQ1
                      simpa [c1', hk] using hQ1.2 ((bhGame S ℓ).decR gq res.1)
                    · simp only [hLP1g, hk, decide_false, Bool.false_eq_true, not_false_eq_true,
                        true_or, ↓reduceIte, true_and] at hQ1
                      simpa [c1', hk] using hQ1 ((bhGame S ℓ).decR gq res.1)
                  have hQ0' : IsQueryBoundP (mx ((bhGame S ℓ).decR gq res.1))
                      (fun q => liftPred (fun gq' => decide (bhQueryKind gq' ≠ 1)) q = true) c0' := by
                    by_cases hk : bhQueryKind gq = 1
                    · simp only [hLP0g, hk, ne_eq, not_true_eq_false, decide_false,
                        Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hQ0
                      simpa [c0', hk] using hQ0 ((bhGame S ℓ).decR gq res.1)
                    · simp only [hLP0g, hk, ne_eq, not_false_eq_true, decide_true,
                        not_true_eq_false, false_or, ↓reduceIte] at hQ0
                      simpa [c0', hk] using hQ0.2 ((bhGame S ℓ).decR gq res.1)
                  exact ih ((bhGame S ℓ).decR gq res.1) (hQT.2 _) hQ1' hQ0' (hFit' _) hObs'
                have hLP1g : liftPred (fun gq' => decide (bhQueryKind gq' = 1)) (.inr gq : ℕ ⊕ (BhG S ℓ).Domain) =
                    decide (bhQueryKind gq = 1) := rfl
                have hLP0g : liftPred (fun gq' => decide (bhQueryKind gq' ≠ 1)) (.inr gq : ℕ ⊕ (BhG S ℓ).Domain) =
                    decide (bhQueryKind gq ≠ 1) := rfl
                by_cases hk : bhQueryKind gq = 1
                · simp only [hLP1g, hk, decide_true, not_true_eq_false, false_or, ↓reduceIte] at hQ1
                  have hc1 : c1 ≠ 0 := by omega
                  simp only [hLen, hk, hc1, ↓reduceIte]
                  simpa only [hk, ↓reduceIte] using hBody (by simp [hk]; omega)
                · simp only [hLP0g, hk, ne_eq, not_false_eq_true, decide_true,
                    not_true_eq_false, false_or, ↓reduceIte] at hQ0
                  have hc0 : c0 ≠ 0 := by omega
                  simp only [hLen, hk, hc0, ↓reduceIte]
                  simpa only [hk, ↓reduceIte] using hBody (by simp [hk]; omega)
    dsimp only [kindUnfilteredEval, OracleRAMTransducer.evalKernel]
    have hEncU : (kindWire S ℓ Pt).cIn.encode () = [] := rfl
    rw [hEncU, simulateQ_bind, simulateQ_bind, simulateQ_bind, simulateQ_bind]
    refine bind_congr_of_forall_mem_support _ fun res₀ hRes₀ => ?_
    have hGameEq : (kindWire S ℓ Pt).game = bhGame S ℓ := rfl
    rw [hGameEq]
    exact hLoopEq B_A hQTot hK1 hK0 hFitIO (hObs res₀ hRes₀)
  -- Step 3: `kiFilterKI` under `restrictAnsAt ansK` only depends on `simulateQ (restrictAnsAt ansK) t`!
  have hFilterEqOn : ∀ (t₁ t₂ : OracleComp (unifSpec + keyIndSpec S) Bool) (caps : KiCaps),
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) t₁ =
        simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) t₂ →
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (kiFilterKI nMax false t₁ caps (fun b _ => pure b)) =
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (kiFilterKI nMax false t₂ caps (fun b _ => pure b)) := by
    have hComm : ∀ (t : OracleComp (unifSpec + keyIndSpec S) Bool) (caps : KiCaps),
        simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
          (kiFilterKI nMax false t caps (fun b _ => pure b)) =
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) t).construct
          (fun b _ => pure b)
          (fun q _ ih caps' => match q with
            | .inl u => (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (keyIndSpec S) ansK) (.inl u)) :
                OracleComp _ _) >>= fun v => ih v caps'
            | .inr kq =>
                match kiCapStep nMax caps' kq with
                | none => pure false
                | some caps'' =>
                    (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (keyIndSpec S) ansK) (.inr kq)) :
                      OracleComp _ _) >>= fun a => ih a caps'')
          caps := by
      intro t
      induction t using OracleComp.inductionOn with
      | pure b => intro caps; simp
      | query_bind q mx ih =>
          intro caps
          rcases q with u | kq
          · rw [kiFilterKI_query_bind_inl]
            simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, restrictAnsAt]
            exact bind_congr fun v => ih v caps
          · rw [kiFilterKI_query_bind_inr]
            simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
              Function.comp_apply, pure_bind, id_eq]
            cases hSt : kiCapStep nMax caps kq with
            | none =>
                simp only [simulateQ_pure]
                change pure false = match kiCapStep nMax caps kq with
                  | none => pure false
                  | some caps'' => _
                rw [hSt]
            | some caps' =>
                simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
                  OracleQuery.cont_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc,
                  Function.comp_apply, pure_bind, id_eq]
                change ((liftM ((unifSpec + specAnsAt (keyIndSpec S) ansK).query (.inr kq)) : OracleComp _ _) >>= _) =
                  match kiCapStep nMax caps kq with
                  | none => pure false
                  | some caps'' =>
                      (liftM ((unifSpec + specAnsAt (keyIndSpec S) ansK).query (.inr kq)) : OracleComp _ _) >>= _
                rw [hSt]
                exact bind_congr fun a => ih a.1 caps'
    intro t₁ t₂ caps hEq
    rw [hComm t₁ caps, hComm t₂ caps, hEq]
  have h2 : eqOnAnsAt (spec := keyIndSpec S) ansK
      (simulateQ simKI (kiKindEval w nIO nMax R qTot cnt0 cnt1 (kiInitCaps S b_ki) liftB))
      oa_resamp := by
    unfold eqOnAnsAt
    dsimp only [kiKindEval]
    rw [kiFilterTree_simMPrimAdv]
    simp only [simulateQ_pure]
    rw [hFilterEqOn _ oa_resamp (kiInitCaps S b_ki) (hUnfEq.trans hEq_res.symm)]
    have hMinQ : ∀ {P : (unifSpec + keyIndSpec S).Domain → Prop} [DecidablePred P] {k₁ k₂ : ℕ},
        IsQueryBoundP oa_resamp P k₁ → IsQueryBoundP oa_resamp P k₂ →
        IsQueryBoundP oa_resamp P (min k₁ k₂) := by
      intro P _ k₁ k₂ h1 h2
      rcases le_total k₁ k₂ with h | h
      · rwa [Nat.min_eq_left h]
      · rwa [Nat.min_eq_right h]
    have hMonoQ : ∀ {P : (unifSpec + keyIndSpec S).Domain → Prop} [DecidablePred P],
        (∀ q, P q → isGameQuery q = true) →
        ∀ (X : OracleComp (unifSpec + keyIndSpec S) Bool) {k : ℕ},
          IsQueryBoundP X (fun q => isGameQuery q = true) k → IsQueryBoundP X P k := by
      intro P _ hImp X
      induction X using OracleComp.inductionOn with
      | pure _ => intro _ _; exact isQueryBoundP_pure _ _ _
      | query_bind q mx ih =>
          intro k hG
          rw [isQueryBoundP_query_bind_iff] at hG ⊢
          by_cases hP : P q
          · have hGq := hImp q hP
            simp only [hP, hGq, not_true_eq_false, false_or, ↓reduceIte] at hG ⊢
            exact ⟨hG.1, fun a => ih a (hG.2 a)⟩
          · simp only [hP, not_false_eq_true, true_or, ↓reduceIte, true_and]
            intro a
            by_cases hGq : isGameQuery q = true
            · simp only [hGq, ↓reduceIte] at hG
              exact ih a (isQueryBoundP_mono_nat (hG.2 a) (Nat.sub_le _ _))
            · simp only [hGq] at hG
              exact ih a (hG.2 a)
    have hOnMin : IsQueryBoundP oa_resamp isKeyIndOnlineQuery (min b_ki.q_on b_ki.q_total) :=
      hMinQ hQB_res.2.2.2.2
        (hMonoQ (fun q hq => by rcases q with _ | _ <;> [simp [isKeyIndOnlineQuery] at hq; rfl])
          oa_resamp hQB_res.2.2.2.1)
    have hRoMin : IsQueryBoundP oa_resamp isKeyIndRoQuery (min b_ki.q_ro b_ki.q_total) :=
      hMinQ hQB_res.1
        (hMonoQ (fun q hq => by rcases q with _ | _ <;> [simp [isKeyIndRoQuery] at hq; rfl])
          oa_resamp hQB_res.2.2.2.1)
    have hSendMin : IsQueryBoundP oa_resamp isKeyIndSendQuery (min S.N_send_tot b_ki.q_total) :=
      hMinQ hQB_res.2.1
        (hMonoQ (fun q hq => by rcases q with _ | _ <;> [simp [isKeyIndSendQuery] at hq; rfl])
          oa_resamp hQB_res.2.2.2.1)
    have hRecvMin : IsQueryBoundP oa_resamp isKeyIndRecvQuery (min S.N_recv_tot b_ki.q_total) :=
      hMinQ hQB_res.2.2.1
        (hMonoQ (fun q hq => by rcases q with _ | _ <;> [simp [isKeyIndRecvQuery] at hq; rfl])
          oa_resamp hQB_res.2.2.2.1)
    rw [kiFilterKI_eq_id_of_bounds nMax false oa_resamp (kiInitCaps S b_ki)
      hQB_res.2.2.2.1 hOnMin hRoMin hSendMin hRecvMin hFit_res]
  exact h1.trans (deqOnAnsAt.of_eqOnAnsAt h2)

/-- **Master Semantic Advantage Theorem (`kiKindEval_adv_eq`):**
bridges ANY `oa_in` with `0` `MPrimGA` queries whose `simMPrimAdv` image is
`deqOnAnsPred (bhGoodAns w S ℓ)`-equivalent to `B_A` directly to exact `KeyInd1KeyRoAdvantage`
equality with `Re.kindRed.eval (fun _ => B_A) ()` (works uniformly for BOTH Model and CLI!). -/
theorem kiKindEval_adv_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup}
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    {w nIO nMax : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    {R : OracleRAMTransducer} (b_ki : QueryBudget)
    (hObs : KindObsChain S ℓ MP w nIO
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) 0)
      (bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) 1) R)
    (oa_in : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool)
    (hZeroOA : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) oa_in)
      (fun q => q matches .inr (.inl _)) 0)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs)
    (hFitIO : AllGameQueriesFit nIO B_A)
    (hDeqBA : deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ)
      B_A (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) oa_in))
    (oa_resamp oa_re : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hQB_res : QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary S) b_ki)
    (hFit_res : AllGameQueriesFit nMax oa_resamp)
    (hEq_res : eqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) oa_resamp
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (R.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) ()
          (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k))))
    (hDeqRe : deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) oa_re oa_resamp) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let cnt := bhKindCounts b qStart qDR
    _root_.SignalPqxdh.KeyInd1KeyRoAdvantage S MP.P
        ⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (kiKindEval w nIO nMax R qTot (cnt 0) (cnt 1) (kiInitCaps S b_ki) oa_in)⟩ =
      _root_.SignalPqxdh.KeyInd1KeyRoAdvantage S MP.P ⟨oa_re⟩ := by
  intro qDR qTot cnt
  have hQBA :
      IsQueryBoundP B_A (fun q => (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) q = true) qTot ∧
      IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true) (cnt 1) ∧
      IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true) (cnt 0) := by
    have hOrAdd : ∀ {ι : Type} {G : OracleSpec ι}
        {P₁ P₂ P₃ : (unifSpec + G).Domain → Prop} [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
        {n₁ n₂ : ℕ} (hImp : ∀ q, P₁ q → P₂ q ∨ P₃ q) (X : OracleComp (unifSpec + G) Bool),
        IsQueryBoundP X P₂ n₁ → IsQueryBoundP X P₃ n₂ → IsQueryBoundP X P₁ (n₁ + n₂) := by
      intro ι G P₁ P₂ P₃ _ _ _ n₁ n₂ hImp X
      induction X using OracleComp.inductionOn generalizing n₁ n₂ with
      | pure b => intro _ _; exact isQueryBoundP_pure _ _ _
      | query_bind q mx ih =>
          intro h2 h3
          rw [isQueryBoundP_query_bind_iff] at h2 h3 ⊢
          by_cases h1 : P₁ q
          · simp only [h1, not_true_eq_false, false_or, ↓reduceIte]
            rcases hImp q h1 with h2q | h3q
            · simp only [h2q, not_true_eq_false, false_or, ↓reduceIte] at h2
              refine ⟨by omega, fun a => ?_⟩
              have hSub : n₁ + n₂ - 1 = (n₁ - 1) + n₂ := by omega
              rw [hSub]
              by_cases h3q : P₃ q
              · simp only [h3q, not_true_eq_false, false_or, ↓reduceIte] at h3
                exact ih a (h2.2 a) (isQueryBoundP_mono_nat (h3.2 a) (Nat.sub_le _ _))
              · simp only [h3q, not_false_eq_true, true_or, ↓reduceIte, true_and] at h3
                exact ih a (h2.2 a) (h3 a)
            · simp only [h3q, not_true_eq_false, false_or, ↓reduceIte] at h3
              refine ⟨by omega, fun a => ?_⟩
              have hSub : n₁ + n₂ - 1 = n₁ + (n₂ - 1) := by omega
              rw [hSub]
              by_cases h2q : P₂ q
              · simp only [h2q, not_true_eq_false, false_or, ↓reduceIte] at h2
                exact ih a (isQueryBoundP_mono_nat (h2.2 a) (Nat.sub_le _ _)) (h3.2 a)
              · simp only [h2q, not_false_eq_true, true_or, ↓reduceIte, true_and] at h2
                exact ih a (h2 a) (h3.2 a)
          · simp only [h1, not_false_eq_true, true_or, ↓reduceIte, true_and]
            intro a
            have h2a : IsQueryBoundP (mx a) P₂ n₁ := by
              by_cases h2q : P₂ q
              · simp only [h2q, not_true_eq_false, false_or, ↓reduceIte] at h2
                exact isQueryBoundP_mono_nat (h2.2 a) (Nat.sub_le _ _)
              · simp only [h2q, not_false_eq_true, true_or, ↓reduceIte, true_and] at h2; exact h2 a
            have h3a : IsQueryBoundP (mx a) P₃ n₂ := by
              by_cases h3q : P₃ q
              · simp only [h3q, not_true_eq_false, false_or, ↓reduceIte] at h3
                exact isQueryBoundP_mono_nat (h3.2 a) (Nat.sub_le _ _)
              · simp only [h3q, not_false_eq_true, true_or, ↓reduceIte, true_and] at h3; exact h3 a
            exact ih a h2a h3a
    have hMin : ∀ {ι : Type} {G : OracleSpec ι} {P : (unifSpec + G).Domain → Prop} [DecidablePred P]
        {n₁ n₂ : ℕ} {X : OracleComp (unifSpec + G) Bool},
        IsQueryBoundP X P n₁ → IsQueryBoundP X P n₂ → IsQueryBoundP X P (min n₁ n₂) := by
      intro ι G P _ n₁ n₂ X h1 h2
      rcases le_total n₁ n₂ with h | h
      · rwa [Nat.min_eq_left h]
      · rwa [Nat.min_eq_right h]
    have hMonoP : ∀ {ι : Type} {G : OracleSpec ι}
        {P₁ P₂ : (unifSpec + G).Domain → Prop} [DecidablePred P₁] [DecidablePred P₂]
        {n : ℕ} (hImp : ∀ q, P₁ q → P₂ q) (X : OracleComp (unifSpec + G) Bool),
        IsQueryBoundP X P₂ n → IsQueryBoundP X P₁ n := by
      intro ι G P₁ P₂ _ _ n hImp X
      induction X using OracleComp.inductionOn generalizing n with
      | pure b => intro _; exact isQueryBoundP_pure _ _ _
      | query_bind q mx ih =>
          intro h2
          rw [isQueryBoundP_query_bind_iff] at h2 ⊢
          by_cases h1 : P₁ q
          · have h2q := hImp q h1
            simp only [h1, h2q, not_true_eq_false, false_or, ↓reduceIte] at h2 ⊢
            exact ⟨h2.1, fun a => ih a (h2.2 a)⟩
          · simp only [h1, not_false_eq_true, true_or, ↓reduceIte, true_and]
            intro a
            by_cases h2q : P₂ q
            · simp only [h2q, not_true_eq_false, false_or, ↓reduceIte] at h2
              exact ih a (isQueryBoundP_mono_nat (h2.2 a) (Nat.sub_le _ _))
            · simp only [h2q, not_false_eq_true, true_or, ↓reduceIte, true_and] at h2
              exact ih a (h2 a)
    refine ⟨?_, ?_, ?_⟩
    · exact hOrAdd (fun q hq => by
          rcases q with u | ((kq | cq) | ⟨i, sq⟩)
          · simp [isGameQuery] at hq
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr rfl)
        B_A (hOrAdd (fun _ h => h) B_A hBh.tot hBh.start) hBh.dr
    · exact hMin
        (hMonoP (fun q hq => by
          rcases q with u | ((kq | cq) | ⟨i, sq⟩)
          · simp [liftPred] at hq
          · cases kq <;> [simp [bhQueryKind, liftPred] at hq; simp [bhQueryKind, liftPred] at hq;
              simp [bhQueryKind, liftPred] at hq; simp [bhQueryKind, liftPred] at hq;
              simp [bhQueryKind, liftPred] at hq; simp [bhQueryKind, liftPred] at hq;
              simp [bhQueryKind, liftPred] at hq; simp [bhQueryKind, liftPred] at hq;
              simp [bhQueryKind, liftPred] at hq; rfl;
              simp [bhQueryKind, liftPred] at hq; simp [bhQueryKind, liftPred] at hq;
              simp [bhQueryKind, liftPred] at hq; simp [bhQueryKind, liftPred] at hq]
          · simp [bhQueryKind, liftPred] at hq
          · simp [bhQueryKind, liftPred] at hq) B_A hBh.ro)
        (hMonoP (fun q hq => by
          rcases q with u | ((kq | cq) | ⟨i, sq⟩)
          · simp [liftPred] at hq
          · rfl
          · simp [bhQueryKind, liftPred] at hq
          · simp [bhQueryKind, liftPred] at hq) B_A hBh.tot)
    · have hKiOn := hMin hBh.on
        (hMonoP (fun q hq => by
          rcases q with u | ((kq | cq) | ⟨i, sq⟩)
          · cases hq
          · rfl
          · cases hq
          · cases hq) B_A hBh.tot)
      exact hOrAdd (P₂ := fun q =>
          CryptoVerification.E2E.bhClassifyTarget
            (fun kq => !(kq matches .roQuery _)) (fun _ => false) (fun _ => false) q = true ∨
          CryptoVerification.E2E.bhClassifyTarget
            (fun _ => false) (fun _ => true) (fun _ => false) q = true)
        (fun q hq => by
          rcases q with u | ((kq | cq) | ⟨i, sq⟩)
          · simp [liftPred] at hq
          · left; left
            cases kq <;> [rfl; rfl; rfl; rfl; rfl; rfl; rfl; rfl; rfl;
              simp [bhQueryKind, liftPred] at hq; rfl; rfl; rfl; rfl]
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr rfl)
        B_A (hOrAdd (fun _ h => h) B_A hKiOn hBh.start) hBh.dr
  have h1 := kiKindEval_deq_kiObs MP (nMax := nMax) (initCaps := kiInitCaps S b_ki) hObs oa_in hZeroOA
  have h2 : deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
      (kiObsInit S MP w nMax qTot (cnt 0) (cnt 1) R (kiInitCaps S b_ki) >>= fun st₀ =>
        ((simulateQ
            ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + keyIndSpec S))).liftTarget
              (StateT (KiObsState R) (OracleComp (unifSpec + keyIndSpec S))) +
              kiObsHandle S MP w nIO nMax R) B_A).run st₀) >>=
          kiObsFin S MP w nMax R)
      (kiObsInit S MP w nMax qTot (cnt 0) (cnt 1) R (kiInitCaps S b_ki) >>= fun st₀ =>
        ((simulateQ
            ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + keyIndSpec S))).liftTarget
              (StateT (KiObsState R) (OracleComp (unifSpec + keyIndSpec S))) +
              kiObsHandle S MP w nIO nMax R)
            (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) oa_in)).run st₀) >>=
          kiObsFin S MP w nMax R) := by
    have hDeqBindSupp : ∀ {ι : Type} {α β : Type} {T : OracleSpec ι}
        {coin : QueryImpl unifSpec (OracleComp T)}
        (x : OracleComp T α) {f g : α → OracleComp T β},
        (∀ a ∈ support x, DEqS coin (f a) (g a)) → DEqS coin (x >>= f) (x >>= g) := by
      intro ι α β T coin x f g hfg
      induction x using OracleComp.inductionOn with
      | pure a => simp only [pure_bind]; exact hfg a (by simp)
      | query_bind q mx ih =>
          rw [bind_assoc, bind_assoc]
          exact DEqS.bind (DEqS.refl _) fun v => ih v fun a ha =>
            hfg a (by rw [mem_support_bind_iff]; exact ⟨v, by simp, ha⟩)
    unfold deqOnAnsAt
    rw [simulateQ_bind, simulateQ_bind]
    refine hDeqBindSupp _ fun st₀ hst₀ => ?_
    have hInv₀ := kiObsInit_inv hObs hst₀
    exact deqOnAnsAt_stateT_of_deqOnAnsPred (bhGoodAns w S ℓ) (keyIndAnsBudget S)
      (kiObsInv S MP w nIO R) (kiObsHandle S MP w nIO nMax R)
      (kiObsHandle_fit_inv (w := w) (nIO := nIO) (nMax := nMax) (R := R))
      hDeqBA st₀ hInv₀ (fun x _ => DEqS.refl _)
  have h3 := kiObs_B_A_eq_evalKernel MP b_ki hObs B_A hQBA.1 hQBA.2.1 hQBA.2.2 hFitIO
    oa_resamp hQB_res hFit_res hEq_res
  exact keyInd1KeyRo_advantage_eq_of_deqOnAnsAt hP
    ((h1.trans h2.symm).trans (h3.trans hDeqRe.symm))

end KiFilterSemantics

/-! ## §3. Resumable 5-Cap + `MPrim`-Words Stage-2 Phase Execution Engine (`kiKindPhase_*`) -/

section KindPhaseExec

/-- Canonical query-buffer predicate exported by `KindChainWithin` / `KindLoopWithin`:
`MPrimGA` queries start with `false`; `KeyIndQuery` queries are exact `true :: BitCodec.encode kq`. -/
@[expose] def kiKindQBufOK (S : Setup) : ℕ → List Bool → Prop :=
  fun _ qbs =>
    match qbs with
    | false :: _ => True
    | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq

/-- Per-`KeyIndQuery` glue budget at stage `j` (stub + router + 5-cap guard + rawQBridge + rawQRet
+ disp2, using `dfMax` upper bound on `advDispFuel` across the 3 phases). -/
@[expose] def kiGameQueryGlue (w dfMax nMax : ℕ) : ℕ :=
  26 * nMax + 42 * w + 2 * dfMax + 160

/-- Per-phase non-game execution budget from `(tRem, cRem, wRem)` at `(subNumCallers, dfMax)`. -/
@[expose] def kiPhaseOwnBudget (_w subNumCallers dfMax tRem cRem wRem : ℕ) : ℕ :=
  2 * tRem + cRem * (170 + 2 * (subNumCallers + 6) + 2 * dfMax) + 34 * wRem + 80

private theorem ramStepWithin_pure_mono_ki {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T₁ T₂ : ℕ} {p : RAMProgram r} {c : RAMCfg r} {st : RAMStep r}
    (hLe : T₁ ≤ T₂)
    (hSW : ramStepWithin (spec := spec) w RAMMacros.none T₁ p c = pure st)
    (hNF : st ≠ .fault) :
    ramStepWithin (spec := spec) w RAMMacros.none T₂ p c = pure st := by
  unfold ramStepWithin at hSW ⊢
  cases hp : p[c.pc]? with
  | none =>
      simp only [hp] at hSW
      injection hSW with hEq; exact False.elim (hNF hEq.symm)
  | some ins =>
      simp only [hp] at hSW ⊢
      split_ifs at hSW with h1
      · simp only [le_trans h1 hLe, ↓reduceIte]
        cases hRS : ramStep (spec := spec) w RAMMacros.none p c with
        | pure s =>
            have hP : (PFunctor.FreeM.pure s : OracleComp (unifSpec + spec) (RAMStep r)) =
                pure s := rfl
            rw [hRS] at hSW
            rw [hP, pure_bind] at hSW ⊢
            cases s with
            | next c' =>
                dsimp only at hSW ⊢
                split_ifs at hSW with h2
                · simp only [le_trans h2 hLe, ↓reduceIte]; exact hSW
                · injection hSW with hEq; exact False.elim (hNF hEq.symm)
            | halt out c' =>
                dsimp only at hSW ⊢
                split_ifs at hSW with h2
                · simp only [le_trans h2 hLe, ↓reduceIte]; exact hSW
                · injection hSW with hEq; exact False.elim (hNF hEq.symm)
            | fault =>
                dsimp only at hSW
                injection hSW with hEq; exact False.elim (hNF hEq.symm)
        | queryBind q mx =>
            have hQB : (OracleComp.queryBind q mx >>= fun s : RAMStep r => match s with
                | RAMStep.next c' => if c'.time ≤ T₁ then pure (RAMStep.next c') else pure RAMStep.fault
                | RAMStep.halt out c' => if c'.time ≤ T₁ then pure (RAMStep.halt out c') else pure RAMStep.fault
                | RAMStep.fault => pure RAMStep.fault) =
              OracleComp.queryBind q (fun a => mx a >>= fun s => match s with
                | RAMStep.next c' => if c'.time ≤ T₁ then pure (RAMStep.next c') else pure RAMStep.fault
                | RAMStep.halt out c' => if c'.time ≤ T₁ then pure (RAMStep.halt out c') else pure RAMStep.fault
                | RAMStep.fault => pure RAMStep.fault) := rfl
            rw [hRS] at hSW
            have hContra : OracleComp.queryBind q (fun a => mx a >>= fun s => match s with
                | RAMStep.next c' => if c'.time ≤ T₁ then pure (RAMStep.next c') else pure RAMStep.fault
                | RAMStep.halt out c' => if c'.time ≤ T₁ then pure (RAMStep.halt out c') else pure RAMStep.fault
                | RAMStep.fault => pure RAMStep.fault) = pure st := hQB.symm.trans hSW
            cases hContra
      · injection hSW with hEq; exact False.elim (hNF hEq.symm)

private theorem kiFilterTree_query_bind_inl {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {α β : Type} (nMax : ℕ) (dflt : β) (u : ℕ)
    (mx : Fin (u + 1) → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α)
    (caps : KiCaps)
    (K : α → KiCaps → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) β) :
    kiFilterTree nMax dflt
      ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl u)) :
        OracleComp _ _) >>= mx) caps K =
    (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl u)) :
      OracleComp _ _) >>= fun v => kiFilterTree nMax dflt (mx v) caps K := rfl

private theorem kiFilterTree_query_bind_inr_inl {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {α β : Type} (nMax : ℕ) (dflt : β) (mpq : (MPrimGA ℓ Pt).Domain)
    (mx : (MPrimGA ℓ Pt).Range mpq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α)
    (caps : KiCaps)
    (K : α → KiCaps → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) β) :
    kiFilterTree nMax dflt
      ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inl mpq))) :
        OracleComp _ _) >>= mx) caps K =
    (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inl mpq))) :
      OracleComp _ _) >>= fun a => kiFilterTree nMax dflt (mx a) caps K := rfl

private theorem kiFilterTree_query_bind_inr_inr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {α β : Type} (nMax : ℕ) (dflt : β) (kq : KeyIndQuery S)
    (mx : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α)
    (caps : KiCaps)
    (K : α → KiCaps → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) β) :
    kiFilterTree nMax dflt
      ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr kq))) :
        OracleComp _ _) >>= mx) caps K =
    match kiCapStep nMax caps kq with
    | none => pure dflt
    | some caps' =>
        (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr (.inr kq))) :
          OracleComp _ _) >>= fun a => kiFilterTree nMax dflt (mx a) caps' K := rfl

private theorem ramStepWithin_pure_next_not_query {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hSW : ramStepWithin (spec := spec) w RAMMacros.none T p c = pure (.next c'))
    (ptr len outR outLen : Fin r) :
    p[c.pc]? ≠ some (.query ptr len outR outLen) := by
  intro hp
  unfold ramStepWithin ramStep at hSW
  simp only [hp, ramInstrPreCost] at hSW
  split_ifs at hSW with h1 h2
  · cases hDec : BitCodec.decode (α := spec.Domain)
        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
    | none => simp [hDec] at hSW
    | some qr =>
        simp only [hDec] at hSW
        cases hSW
  · simp at hSW
  · simp at hSW

private theorem decode_inl_head_false_ki {α β : Type} [BitCodec α] [BitCodec β]
    {bs rem : List Bool} {a : α}
    (hDec : BitCodec.decode (α := α ⊕ β) bs = some (.inl a, rem)) :
    ∃ tl : List Bool, bs = false :: tl := by
  rcases bs with _ | ⟨b0, tl⟩
  · simp [BitCodec.decode] at hDec
  · cases b0
    · exact ⟨tl, rfl⟩
    · simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec
      obtain ⟨⟨_, _⟩, _, hEq⟩ := hDec
      cases hEq

private theorem decode_inr_of_kiKindQBufOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    (hLawOut : LawfulBitCodec (KeyIndQuery S))
    {rawLen : ℕ} {bs rem : List Bool} {kq : KeyIndQuery S}
    (hQB : kiKindQBufOK S rawLen bs)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain) bs = some (.inr kq, rem)) :
    bs = true :: BitCodec.encode kq ∧ rem = [] := by
  rcases bs with _ | ⟨b0, tl⟩
  · simp [BitCodec.decode] at hDec
  · cases b0
    · simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec
      obtain ⟨⟨_, _⟩, _, hEq⟩ := hDec
      cases hEq
    · dsimp only [kiKindQBufOK] at hQB
      obtain ⟨kq', hEq⟩ := hQB
      injection hEq with _ hTl
      subst hTl
      change Option.map (fun p : KeyIndQuery S × List Bool => (Sum.inr p.1, p.2))
        (BitCodec.decode (α := KeyIndQuery S) (BitCodec.encode kq')) = some (.inr kq, rem) at hDec
      have hLaw := hLawOut kq' []
      rw [List.append_nil] at hLaw
      rw [hLaw] at hDec
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at hDec
      obtain ⟨rfl, rfl⟩ := hDec
      exact ⟨rfl, rfl⟩

/-- Paused mid-phase state context for a Stage-2 `R_kind` phase at `qUpPC` (resumable across
Stage-1 → Stage-2 snapshots for `KemShCr`). -/
structure KiKindPhasePausedCtx (r₀ : ℕ) where
  c₀ : RAMCfg r₀
  ptr : Fin r₀
  len : Fin r₀
  outR : Fin r₀
  outLen : Fin r₀
  k : ℕ
  cRem : ℕ
  wRem : ℕ
  capsKi : KiCaps

/-- Paused Stage-2 phase invariant (`kiKindPhasePaused`) at `c.pc = qUpPC` (and transported to `cRet`
via `kiKindPhasePaused_ext` for `kiKindPhase_resume`). -/
@[expose] def kiKindPhasePaused {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    (nMax w slotWords subNumCallers dfMax phIdx T_act T_decl Q₀ Sp₀ c_act w_act qKi₀ : ℕ)
    {r₀ r_A : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 160) (p₀ : RAMProgram r₀)
    (post₀ : List Bool → RAMSnapshot r₀ → Prop)
    (postReserve : ℕ)
    (localInv : RAMCfg (linkRegs rChain r_A) → Prop)
    (K_tree : (List Bool × RAMSnapshot r₀) → KiCaps →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (kq : KeyIndQuery S)
    (cont : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (bRem : ℕ) (ctx : KiKindPhasePausedCtx r₀) (c : RAMCfg (linkRegs rChain r_A)) : Prop :=
  let ansB := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S) (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => nMax)
  let qBits := BitCodec.encode kq
  ∃ (hk : ctx.k < (advQuerySitesAux 0 p₀).length),
    (advQuerySitesAux 0 p₀)[ctx.k]? = some (ctx.c₀.pc, ctx.ptr, ctx.len, ctx.outR, ctx.outLen) ∧
    p₀[ctx.c₀.pc]? = some (.query ctx.ptr ctx.len ctx.outR ctx.outLen) ∧
    RAMDataFits w ctx.c₀.data ∧
    ctx.c₀.time + 1 + wordsFor w (ctx.c₀.data.regs ctx.len) ≤ T_act ∧
    ctx.cRem ≤ c_act ∧ ctx.wRem ≤ w_act ∧ ctx.capsKi 0 + 1 ≤ qKi₀ ∧
    qBits.length ≤ nMax ∧
    BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
      (unpackWords w ctx.c₀.data.mem (ctx.c₀.data.regs ctx.ptr) (ctx.c₀.data.regs ctx.len)) =
      some (.inr kq, []) ∧
    (∀ x ∈ Finset.Ico (ctx.c₀.data.regs ctx.ptr)
      (ctx.c₀.data.regs ctx.ptr + wordsFor w (ctx.c₀.data.regs ctx.len)), x < bankSz w) ∧
    (∀ ans : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => nMax) kq a },
      let bits := BitCodec.encode
        (⟨.inr kq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
          (MPrimGA ℓ Pt + keyIndSpec S).Range q')
      let ws := packBits w bits
      let cNext : RAMCfg r₀ :=
        { pc := ctx.c₀.pc + 1
          data := ⟨Function.update ctx.c₀.data.regs ctx.outLen bits.length,
                   writeWords ctx.c₀.data.mem (ctx.c₀.data.regs ctx.outR) ws⟩
          time := ctx.c₀.time + 1 + wordsFor w (ctx.c₀.data.regs ctx.len) + ws.length
          queries := ctx.c₀.queries + 1
          touched := ctx.c₀.touched ∪
            Finset.Ico (ctx.c₀.data.regs ctx.ptr)
              (ctx.c₀.data.regs ctx.ptr + wordsFor w (ctx.c₀.data.regs ctx.len)) ∪
            Finset.Ico (ctx.c₀.data.regs ctx.outR) (ctx.c₀.data.regs ctx.outR + ws.length) }
      cNext.time ≤ T_act ∧
      Fits w bits.length ∧
      (∀ x ∈ Finset.Ico (ctx.c₀.data.regs ctx.outR)
        (ctx.c₀.data.regs ctx.outR + ws.length), x < bankSz w) ∧
      (∃ fuelNext : ℕ,
        RAMDataFits w cNext.data ∧
        ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p₀ T_act Q₀ Sp₀ ansB
          (fun s => ∀ x ∈ s, x < bankSz w) post₀ fuelNext cNext ∧
        ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w (kiKindQBufOK S) p₀ T_act
          ansB fuelNext cNext ∧
        ramMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) w p₀ T_act ansB fuelNext ctx.cRem cNext ∧
        ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) w p₀ T_act ansB fuelNext ctx.wRem cNext) ∧
      cont ans.1 =
        kiFilterTree nMax false
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p₀ T_decl cNext)
          ctx.capsKi (fun o c' => K_tree (ramPhaseToPair o) c')) ∧
    c.data.regs (sBank j) = stageBank w j ∧
    c.data.regs (sSavePh j) = phIdx ∧
    c.data.regs (sSaveQLen j) = qBits.length ∧
    c.data.regs (sSaveOut j) =
      (if ctx.c₀.data.regs ctx.outR < bankSz w then ctx.c₀.data.regs ctx.outR + stageBank w j
       else stageBank w j) ∧
    c.data.regs (sSaveRet j) = ctx.k ∧
    (∀ k : Fin 5, c.data.regs (kiCapReg j k) = ctx.capsKi k) ∧
    (∀ k : Fin 5, Fits w (ctx.capsKi k)) ∧
    unpackWords w c.data.mem (sRawQSlot w slotWords j) qBits.length = qBits ∧
    (∀ idx : Fin r₀, c.data.regs (fR (embStage j (by omega : r₀ ≤ 256) idx)) = ctx.c₀.data.regs idx) ∧
    (∀ u < bankSz w, c.data.mem (stageBank w j + u) = ctx.c₀.data.mem u) ∧
    localInv c ∧
    bRem = kiPhaseOwnBudget w subNumCallers dfMax (T_act - ctx.c₀.time) ctx.cRem ctx.wRem +
      ctx.capsKi 0 * kiGameQueryGlue w dfMax nMax +
      (24 * nMax + 21 * w + 2 * dfMax + 60) + postReserve

/-- Transport `kiKindPhasePaused` across any outer call preserving `IsSavedBelow (j + 1)` and
`IsSavedMemBelow (j + 1)` (automatically preserving all 5 `kiCapReg j k` registers!). -/
theorem kiKindPhasePaused_ext {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {nMax w slotWords subNumCallers dfMax phIdx T_act T_decl Q₀ Sp₀ c_act w_act qKi₀ : ℕ}
    {r₀ r_A : ℕ} {j : Fin 8} {hr₀ : r₀ ≤ 160} {p₀ : RAMProgram r₀}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {postReserve : ℕ} {localInv : RAMCfg (linkRegs rChain r_A) → Prop}
    {K_tree : (List Bool × RAMSnapshot r₀) → KiCaps →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hSlotOut : wordsFor w nMax ≤ slotWords)
    (hLocalPres : ∀ {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      localInv c₁ →
      (∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
      c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j) →
      c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j) →
      c₂.data.regs (sMode j) = c₁.data.regs (sMode j) →
      c₂.data.regs (sBit j) = c₁.data.regs (sBit j) →
      localInv c₂)
    {kq cont bRem ctx c₁ c₂}
    (hP : kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
      nMax w slotWords subNumCallers dfMax phIdx T_act T_decl Q₀ Sp₀ c_act w_act qKi₀
      j hr₀ p₀ post₀ postReserve localInv K_tree kq cont bRem ctx c₁)
    (hReg : ∀ rg, IsSavedBelow (j.val + 1) rg → c₂.data.regs rg = c₁.data.regs rg)
    (hMem : ∀ addr, IsSavedMemBelow w slotWords (j.val + 1) addr → c₂.data.mem addr = c₁.data.mem addr) :
    kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
      nMax w slotWords subNumCallers dfMax phIdx T_act T_decl Q₀ Sp₀ c_act w_act qKi₀
      j hr₀ p₀ post₀ postReserve localInv K_tree kq cont bRem ctx c₂ := by
  have hj8 := j.isLt
  obtain ⟨hk, h1, h2, h3, h4, h5, h6, h7, hQL, h8, h9, h10,
    hBk, hPh, hSL, hSO, hSR, hCapsKi, hFitCapsKi, hRaw, hEmb, hBm, hLoc, hBR⟩ := hP
  refine ⟨hk, h1, h2, h3, h4, h5, h6, h7, hQL, h8, h9, h10,
    ?_, ?_, ?_, ?_, ?_, ?_, hFitCapsKi, ?_, ?_, ?_, ?_, hBR⟩
  · rw [hReg (sBank j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sBank]; omega, by dsimp [sBank]; omega⟩, rfl⟩), hBk]
  · rw [hReg (sSavePh j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sSavePh]; omega, by dsimp [sSavePh]; omega⟩, rfl⟩), hPh]
  · rw [hReg (sSaveQLen j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sSaveQLen]; omega, by dsimp [sSaveQLen]; omega⟩, rfl⟩), hSL]
  · rw [hReg (sSaveOut j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sSaveOut]; omega, by dsimp [sSaveOut]; omega⟩, rfl⟩), hSO]
  · rw [hReg (sSaveRet j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sSaveRet]; omega, by dsimp [sSaveRet]; omega⟩, rfl⟩), hSR]
  · intro k; rw [hReg (kiCapReg j k) (isSavedBelow_kiCapReg j k), hCapsKi k]
  · have hSlotQ : wordsFor w (BitCodec.encode kq).length ≤ slotWords :=
      le_trans (wordsFor_mono w hQL) hSlotOut
    refine (unpackWords_congr w (sRawQSlot w slotWords j) (BitCodec.encode kq).length fun idx hidx => ?_).trans hRaw
    exact hMem _ (Or.inr ⟨by unfold sRawQSlot slotBase; omega, by
      unfold sRawQSlot slotBase
      have h1' : idx < slotWords := lt_of_lt_of_le hidx hSlotQ
      have h2' : (4 + 3 * j.val + 1) * slotWords ≤ (3 + 3 * (j.val + 1)) * slotWords :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h2'
      omega⟩)
  · intro idx
    have hi := idx.isLt
    rw [hReg (fR (embStage j (by omega : r₀ ≤ 256) idx)) (Or.inr ⟨embStage j (by omega : r₀ ≤ 256) idx,
      Or.inr ⟨by dsimp [embStage]; omega, by dsimp [embStage]; omega⟩, rfl⟩), hEmb idx]
  · intro u hu
    have hBelow1 : IsSavedMemBelow w slotWords (j.val + 1) (stageBank w j + u) := by
      left; unfold stageBank
      have : (4 + j.val) * bankSz w + bankSz w = (4 + (j.val + 1)) * bankSz w := by ring
      omega
    rw [hMem _ hBelow1, hBm u hu]
  · exact hLocalPres hLoc
      (fun rg hB => hReg rg (isSavedBelow_mono (Nat.le_succ _) hB))
      (fun addr hM => hMem addr (isSavedMemBelow_mono (Nat.le_succ _) hM))
      (hReg (sFuel1 j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sFuel1]; omega, by dsimp [sFuel1]; omega⟩, rfl⟩))
      (hReg (sFuel2 j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sFuel2]; omega, by dsimp [sFuel2]; omega⟩, rfl⟩))
      (hReg (sMode j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sMode]; omega, by dsimp [sMode]; omega⟩, rfl⟩))
      (hReg (sBit j) (Or.inr ⟨_, Or.inl ⟨by dsimp [sBit]; omega, by dsimp [sBit]; omega⟩, rfl⟩))

/-- Upper bound on the remaining time reserve `bRem` of a paused Stage-2 phase. -/
theorem kiKindPhasePaused_bRem_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {nMax w slotWords subNumCallers dfMax phIdx T_act T_decl Q₀ Sp₀ c_act w_act qKi₀ : ℕ}
    {r₀ r_A : ℕ} {j : Fin 8} {hr₀ : r₀ ≤ 160} {p₀ : RAMProgram r₀}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {postReserve : ℕ} {localInv : RAMCfg (linkRegs rChain r_A) → Prop}
    {K_tree : (List Bool × RAMSnapshot r₀) → KiCaps →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    {kq cont bRem ctx c}
    (hP : kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
      nMax w slotWords subNumCallers dfMax phIdx T_act T_decl Q₀ Sp₀ c_act w_act qKi₀
      j hr₀ p₀ post₀ postReserve localInv K_tree kq cont bRem ctx c) :
    bRem ≤ kiPhaseOwnBudget w subNumCallers dfMax T_act c_act w_act +
      qKi₀ * kiGameQueryGlue w dfMax nMax + postReserve := by
  obtain ⟨_, _, _, _, _, hCLe, hWLe, hQLe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBR⟩ := hP
  have h1 : ctx.cRem * (170 + 2 * (subNumCallers + 6) + 2 * dfMax) ≤
      c_act * (170 + 2 * (subNumCallers + 6) + 2 * dfMax) :=
    Nat.mul_le_mul_right _ hCLe
  have h2 : (ctx.capsKi 0 + 1) * kiGameQueryGlue w dfMax nMax ≤
      qKi₀ * kiGameQueryGlue w dfMax nMax :=
    Nat.mul_le_mul_right _ hQLe
  rw [Nat.add_mul, Nat.one_mul] at h2
  unfold kiPhaseOwnBudget at hBR ⊢
  unfold kiGameQueryGlue at hBR h2 ⊢
  omega

/-- Bundled phase-execution environment for Stage-2 `R_kind` (`kiKindPhase_exec` / `kiKindPhase_resume`). -/
structure KiKindPhaseEnv {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    {r₀ r_A w slotWords maxTime : ℕ} {σ_ext β : Type} where
  hLawOut : LawfulBitCodec (KeyIndQuery S)
  hNE_mp : ∀ mpq : (MPrimGA ℓ Pt).Domain, ∃ a, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a
  abortPC : ℕ
  dPC : ℕ
  faultPC : ℕ
  unitPC : ℕ
  routerPC : ℕ
  cap5GuardPC : ℕ
  stageAbortPC : ℕ
  rawBridgePC : ℕ
  qUpPC : ℕ
  exitPC : ℕ
  subNumCallers : ℕ
  dfMax : ℕ
  phIdx : ℕ
  nMax : ℕ
  T_act : ℕ
  T_decl : ℕ
  Q₀ : ℕ
  Sp₀ : ℕ
  c_act : ℕ
  w_act : ℕ
  qKi₀ : ℕ
  phaseDispPCs : List ℕ
  subRets : List ℕ
  extraRets : List ℕ
  p : RAMProgram (linkRegs rChain r_A)
  j : Fin 8
  hr₀ : r₀ ≤ 160
  p₀ : RAMProgram r₀
  post₀ : List Bool → RAMSnapshot r₀ → Prop
  G_geom : BankGeom w slotWords
  hMode : ModeSpec mode spec_out w clsP
  hSubRetsLen : subRets.length = subNumCallers
  hPhLt : phIdx < phaseDispPCs.length
  hPhLe6 : phaseDispPCs.length ≤ 6
  hPhDisp : phaseDispPCs[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀
  H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
    ((subRets ++ phaseDispPCs) ++ extraRets) faultPC p
  hCallerFit : Fits w ((subNumCallers + phaseDispPCs.length) + extraRets.length)
  hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w
  hDf : advDispFuel (advQuerySitesAux 0 p₀).length ≤ dfMax
  hT₀Bank : T_act ≤ bankSz w
  hwT₀ : w * T_act < 2 ^ w
  hTLe : T_act ≤ T_decl
  hSlotOut : wordsFor w nMax ≤ slotWords
  hFitTotOut : Fits w (2 * nMax + 1)
  hBufOut : wordsFor w (2 * nMax) ≤ bankSz w
  hProgUnit : ProgAt p unitPC
    (relocCallUnit2 (r_A := r_A) (embStage j (by omega : r₀ ≤ 256)) (sBank j) (stageBank w j)
      (bankSz w) unitPC routerPC exitPC faultPC p₀)
  hProgRouter : ProgAt p routerPC
    (stagePhaseRouterCode j phIdx (subNumCallers + phIdx)
      (PE.midPrimHubPC (dPC + queryDispatchLen mode)) cap5GuardPC)
  hProgCap5 : ProgAt p cap5GuardPC
    (kiCap5GuardCode j nMax cap5GuardPC stageAbortPC rawBridgePC)
  hProgRawBr : ProgAt p rawBridgePC
    (stageRawQBridgeAndRetCode w slotWords j rawBridgePC qUpPC phaseDispPCs faultPC)
  Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop
  parentReserve : σ_ext → ℕ
  parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop
  hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
    parentInv st c₁ →
    (∀ rg, KiSavedAbove (j.val + 1) rg → c₂.data.regs rg = c₁.data.regs rg) →
    (∀ addr, IsSavedMemAbove w slotWords (j.val + 1) addr → c₂.data.mem addr = c₁.data.mem addr) →
    parentInv st c₂
  localInv : RAMCfg (linkRegs rChain r_A) → Prop
  hLocalPres : ∀ {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
    localInv c₁ →
    (∀ rg, IsSavedBelow j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
    (∀ addr, IsSavedMemBelow w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
    c₂.data.regs (sFuel1 j) = c₁.data.regs (sFuel1 j) →
    c₂.data.regs (sFuel2 j) = c₁.data.regs (sFuel2 j) →
    c₂.data.regs (sMode j) = c₁.data.regs (sMode j) →
    c₂.data.regs (sBit j) = c₁.data.regs (sBit j) →
    localInv c₂
  K_tree : (List Bool × RAMSnapshot r₀) → KiCaps →
    OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool
  postReserve : ℕ
  stepGame : (kq : KeyIndQuery S) →
    ((keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) →
    σ_ext →
    (({ a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => nMax) kq a } → σ_ext →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
      OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
  K_final : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β
  hAbort : ∀ (st : σ_ext) (caps : Fin 4 → ℕ) (c_ab : RAMCfg (linkRegs rChain r_A)),
    GlobalStateInv w c_ab → parentInv st c_ab →
    (∀ cls : Fin 4, c_ab.data.regs (capReg cls) = caps cls) →
    c_ab.pc = stageAbortPC → c_ab.time + 20 + parentReserve st ≤ maxTime →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_ab))
      (K_final false st)
  hStepGame : ∀ (kq : KeyIndQuery S)
    (cont : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (st : σ_ext) (caps : Fin 4 → ℕ) (bRem : ℕ) (pCtx : KiKindPhasePausedCtx r₀)
    (c_up : RAMCfg (linkRegs rChain r_A))
    (K_after : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => nMax) kq a } →
      σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β),
    (BitCodec.encode kq).length ≤ nMax →
    GlobalStateInv w c_up → parentInv st c_up →
    kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
      nMax w slotWords subNumCallers dfMax phIdx T_act T_decl Q₀ Sp₀ c_act w_act qKi₀
      j hr₀ p₀ post₀ postReserve localInv K_tree kq cont bRem pCtx c_up →
    (∀ cls : Fin 4, c_up.data.regs (capReg cls) = caps cls) →
    c_up.pc = qUpPC →
    c_up.data.regs regOutPtr = upGQSlot w slotWords (j.val + 1) →
    c_up.data.regs regOutLen = (BitCodec.encode kq).length →
    unpackWords w c_up.data.mem (upGQSlot w slotWords (j.val + 1)) (BitCodec.encode kq).length =
      BitCodec.encode kq →
    c_up.time + bRem + parentReserve st ≤ maxTime →
    (∀ (ans : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => nMax) kq a })
       (ansBits : List Bool) (st' : σ_ext) (caps' : Fin 4 → ℕ)
       (cRet : RAMCfg (linkRegs rChain r_A)),
      BitCodec.encode (⟨kq, ans.1⟩ : Σ q', (keyIndSpec S).Range q') = BitCodec.encode kq ++ ansBits →
      ansBits.length ≤ nMax → GlobalStateInv w cRet → parentInv st' cRet →
      (∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps' cls) →
      cRet.pc = rawBridgePC + 58 → cRet.data.regs regALen = ansBits.length →
      unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
      (4 + (j.val + 1)) * bankSz w ≤ cRet.data.regs regAPtr →
      (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
        (slotBase w slotWords (4 + 3 * (j.val + 1)) ≤ cRet.data.regs regAPtr ∧
          cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
      (∀ rg, IsSavedBelow (j.val + 1) rg → cRet.data.regs rg = c_up.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords (j.val + 1) addr → cRet.data.mem addr = c_up.data.mem addr) →
      cRet.time + bRem + parentReserve st' ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime cRet))
        (K_after ans st')) →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_up))
      (stepGame kq cont st K_after)
  hExit : ∀ (out₀ : List Bool) (snap' : RAMSnapshot r₀) (caps_ki' : KiCaps)
    (st : σ_ext) (caps' : Fin 4 → ℕ) (c_ex : RAMCfg (linkRegs rChain r_A)),
    RAMDataFits w snap'.data → post₀ out₀ snap' → GlobalStateInv w c_ex → parentInv st c_ex →
    localInv c_ex → (∀ cls : Fin 4, c_ex.data.regs (capReg cls) = caps' cls) →
    (∀ k : Fin 5, c_ex.data.regs (kiCapReg j k) = caps_ki' k) →
    (∀ k : Fin 5, Fits w (caps_ki' k)) → caps_ki' 0 ≤ qKi₀ →
    c_ex.data.regs (sBank j) = stageBank w j → c_ex.pc = exitPC →
    (c_ex.data.regs regALen = out₀.length ∧ Fits w out₀.length) →
    stageBank w j ≤ c_ex.data.regs regAPtr →
    c_ex.data.regs regAPtr + wordsFor w out₀.length ≤ stageBank w j + bankSz w →
    unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) out₀.length = out₀ →
    (∀ i : Fin r₀, c_ex.data.regs (fR (embStage j (by omega : r₀ ≤ 256) i)) = snap'.data.regs i) →
    (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = snap'.data.mem u) →
    c_ex.time + caps_ki' 0 * kiGameQueryGlue w dfMax nMax + postReserve + parentReserve st ≤ maxTime →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_ex))
      (kiFold PE.simMPrim stepGame K_final (K_tree (out₀, snap') caps_ki') st)

private theorem kiKind_outBank_le {w bankBase outR wsLen : ℕ}
    (hIco : ∀ x ∈ Finset.Ico outR (outR + wsLen), x < bankSz w) :
    (if outR < bankSz w then outR + bankBase else bankBase) + wsLen ≤ bankBase + bankSz w := by
  by_cases hOLt : outR < bankSz w <;> simp only [hOLt, ↓reduceIte]
  · by_cases hZ : wsLen = 0
    · omega
    · have := hIco (outR + wsLen - 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩); omega
  · by_cases hZ : wsLen = 0
    · omega
    · exact absurd (hIco outR (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)) hOLt

private theorem kiKind_bankEnd12 {w : ℕ} (j : Fin 8) :
    stageBank w j + bankSz w ≤ 12 * bankSz w := by
  have hj8 := j.isLt; unfold stageBank
  have : (4 + j.val + 1) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at this; exact this

private theorem kiKind_inv_step {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {r₀ r_A w slotWords maxTime : ℕ} {σ_ext β : Type}
    (E : KiKindPhaseEnv (S := S) PE (r₀ := r₀) (r_A := r_A) (w := w) (slotWords := slotWords)
      (maxTime := maxTime) (σ_ext := σ_ext) (β := β))
    {st₀ : σ_ext} {caps₀ : Fin 4 → ℕ} {caps_ki₀ : KiCaps} {d₀' : RAMData r₀}
    {c_start c_L' : RAMCfg (linkRegs rChain r_A)}
    (hFits' : RAMDataFits w d₀')
    (hGStart : GlobalStateInv w c_start) (hPStart : E.parentInv st₀ c_start) (hLStart : E.localInv c_start)
    (hCapsStart : ∀ cls : Fin 4, c_start.data.regs (capReg cls) = caps₀ cls)
    (hKiCapsStart : ∀ k : Fin 5, c_start.data.regs (kiCapReg E.j k) = caps_ki₀ k)
    (hBankStart : c_start.data.regs (sBank E.j) = stageBank w E.j)
    (hMem' : ∀ u < bankSz w, c_L'.data.mem (stageBank w E.j + u) = d₀'.mem u)
    (hMemO : ∀ addr, (addr < stageBank w E.j ∨ stageBank w E.j + bankSz w ≤ addr) →
      c_L'.data.mem addr = c_start.data.mem addr)
    (hTc' : ∀ addr ∈ c_L'.touched, addr < 15 * bankSz w)
    (hFr : ∀ rg : Fin (linkRegs rChain r_A),
      rg ≠ regTmp1 → rg ≠ regAPtr → rg ≠ regALen →
      (∀ idx : Fin r₀, rg ≠ fR (embStage E.j (by have := E.hr₀; omega) idx)) →
      c_L'.data.regs rg = c_start.data.regs rg) :
    GlobalStateInv w c_L' ∧ E.parentInv st₀ c_L' ∧ E.localInv c_L' ∧
      (∀ cls : Fin 4, c_L'.data.regs (capReg cls) = caps₀ cls) ∧
      (∀ k : Fin 5, c_L'.data.regs (kiCapReg E.j k) = caps_ki₀ k) ∧
      c_L'.data.regs (sBank E.j) = stageBank w E.j := by
  have hj8 := E.j.isLt; have hr₀ := E.hr₀
  have hPow := E.G_geom.pow_eq; have hSF := E.G_geom.hSlot_fit
  have hBankEnd12 := kiKind_bankEnd12 (w := w) E.j
  have hCtrlFr : ∀ rC : Fin (linkRegs rChain r_A),
      (rC = sFuel1 E.j ∨ rC = sFuel2 E.j ∨ rC = sMode E.j ∨ rC = sBit E.j ∨ rC = sBank E.j) →
      c_L'.data.regs rC = c_start.data.regs rC := fun rC hrC => by
    rcases hrC with rfl | rfl | rfl | rfl | rfl <;>
      exact hFr _ (reg_ne_of_val (by kikc_val)) (reg_ne_of_val (by kikc_val))
        (reg_ne_of_val (by kikc_val)) fun idx => by have := idx.isLt; exact reg_ne_of_val (by kikc_val)
  have hCapFr : ∀ cls : Fin 4, c_L'.data.regs (capReg cls) = c_start.data.regs (capReg cls) := fun cls =>
    hFr (capReg cls) (reg_ne_of_val (by kikc_val)) (reg_ne_of_val (by kikc_val))
      (reg_ne_of_val (by kikc_val)) (fun _ => capReg_ne_fR cls _)
  refine ⟨kiStagePhase_mkGInv hFits' hMem'
      ((hFr regZero (reg_ne_of_val (by kikc_val)) (reg_ne_of_val (by kikc_val)) (reg_ne_of_val (by kikc_val)) fun _ => reg_ne_of_val (by kikc_val)).trans hGStart.hZero)
      ((hFr regOne (reg_ne_of_val (by kikc_val)) (reg_ne_of_val (by kikc_val)) (reg_ne_of_val (by kikc_val)) fun _ => reg_ne_of_val (by kikc_val)).trans hGStart.hOne)
      ((hFr regW (reg_ne_of_val (by kikc_val)) (reg_ne_of_val (by kikc_val)) (reg_ne_of_val (by kikc_val)) fun _ => reg_ne_of_val (by kikc_val)).trans hGStart.hW)
      (fun addr hOut => by rw [hMemO addr hOut]; exact hGStart.hMemFits addr)
      hTc' (fun cls => by rw [hCapFr cls]; exact hGStart.hCapsFit cls),
    E.hParentPres hPStart
      (fun rg hS => hFr rg (ki_savedAbove_ne_sys hS (by decide) (by decide))
        (ki_savedAbove_ne_sys hS (by decide) (by decide)) (ki_savedAbove_ne_sys hS (by decide) (by decide))
        (fun idx => isSavedAbove_ne_embStage hS.1 E.j (Nat.lt_succ_self _) (by omega) idx))
      (fun addr hM => hMemO addr (by
        rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · dsimp [stageBank]; right
          have : (4 + E.j.val) * bankSz w + bankSz w = (4 + (E.j.val + 1)) * bankSz w := by ring
          omega
        · unfold slotBase at h1; right; omega
        · unfold slotBase at h1; right; omega)),
    E.hLocalPres hLStart
      (fun rg hB => hFr rg (isSavedBelow_ne_sys hB (by decide)) (isSavedBelow_ne_sys hB (by decide))
        (isSavedBelow_ne_sys hB (by decide)) (fun idx => isSavedBelow_ne_embStage hB E.j le_rfl (by omega) idx))
      (fun addr hM => hMemO addr (isSavedMemBelow_not_stageBank E.j le_rfl hM))
      (hCtrlFr _ (Or.inl rfl)) (hCtrlFr _ (Or.inr (Or.inl rfl)))
      (hCtrlFr _ (Or.inr (Or.inr (Or.inl rfl)))) (hCtrlFr _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    fun cls => (hCapFr cls).trans (hCapsStart cls),
    fun k => (hFr (kiCapReg E.j k) (kiCapReg_ne_sys E.j k 16 (by decide)) (kiCapReg_ne_sys E.j k 10 (by decide))
      (kiCapReg_ne_sys E.j k 11 (by decide)) (fun idx => kiCapReg_ne_embStage E.j hr₀ k idx)).trans (hKiCapsStart k),
    (hCtrlFr _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hBankStart⟩

private theorem kiKind_disp_step {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {r₀ r_A w slotWords maxTime : ℕ} {σ_ext β : Type}
    (E : KiKindPhaseEnv (S := S) PE (r₀ := r₀) (r_A := r_A) (w := w) (slotWords := slotWords)
      (maxTime := maxTime) (σ_ext := σ_ext) (β := β))
    {c₀ : RAMCfg r₀} {ptr len outR outLen : Fin r₀} {k bitLen : ℕ}
    {st' : σ_ext} {caps' : Fin 4 → ℕ} {caps_ki' : KiCaps} {c_d : RAMCfg (linkRegs rChain r_A)}
    (hk : k < (advQuerySitesAux 0 E.p₀).length)
    (hSite : (advQuerySitesAux 0 E.p₀)[k]'hk = (c₀.pc, ptr, len, outR, outLen))
    (hGD : GlobalStateInv w c_d) (hPD : E.parentInv st' c_d) (hLD : E.localInv c_d)
    (hCapsD : ∀ cls : Fin 4, c_d.data.regs (capReg cls) = caps' cls)
    (hKiCapsD : ∀ k' : Fin 5, c_d.data.regs (kiCapReg E.j k') = caps_ki' k')
    (hBkD : c_d.data.regs (sBank E.j) = stageBank w E.j)
    (hpcD : c_d.pc = relocCallDispPC2 E.unitPC E.p₀)
    (hRID : c_d.data.regs regRetIdx = k)
    (hOLD : c_d.data.regs regOutLen = bitLen)
    (hEmbD : ∀ i : Fin r₀, i ≠ outLen →
      c_d.data.regs (fR (embStage E.j (by have := E.hr₀; omega) i)) = c₀.data.regs i)
    (hTimeD : c_d.time + (2 * advDispFuel (advQuerySitesAux 0 E.p₀).length + 2) ≤ maxTime) :
    ∃ c_L' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec_out) w E.p maxTime c_d = ramExec (spec := spec_out) w E.p maxTime c_L' ∧
      GlobalStateInv w c_L' ∧ E.parentInv st' c_L' ∧ E.localInv c_L' ∧
      (∀ cls : Fin 4, c_L'.data.regs (capReg cls) = caps' cls) ∧
      (∀ k' : Fin 5, c_L'.data.regs (kiCapReg E.j k') = caps_ki' k') ∧
      c_L'.data.regs (sBank E.j) = stageBank w E.j ∧
      c_L'.pc = E.unitPC + callOff2 E.p₀ (c₀.pc + 1) ∧
      (∀ i : Fin r₀, c_L'.data.regs (fR (embStage E.j (by have := E.hr₀; omega) i)) =
        Function.update c₀.data.regs outLen bitLen i) ∧
      c_L'.data.mem = c_d.data.mem ∧
      c_L'.time ≤ c_d.time + (2 * advDispFuel (advQuerySitesAux 0 E.p₀).length + 2) := by
  have hr₀ := E.hr₀
  let emb := embStage E.j (by omega : r₀ ≤ 256)
  have hInj : Function.Injective emb := embStage_injective E.j (by omega : r₀ ≤ 256)
  obtain ⟨c_L', hExDisp, hpcDisp, hmemDisp, _, htcDisp, htDisp, hOLSet, hFrDisp⟩ :=
    relocCallDisp2_exec (spec := spec_out) (maxTime := maxTime) emb (sBank E.j) (stageBank w E.j) (bankSz w)
      E.unitPC E.routerPC E.exitPC E.faultPC E.p₀ E.hProgUnit hk hSite (by unfold Fits; exact E.hSitesLt)
      c_d hpcD hRID hTimeD
  have hG' : GlobalStateInv w c_L' :=
    ki_mkGInv_frame (P := fun rg => rg ≠ regTmp1 ∧ rg ≠ fR (emb outLen)) hGD (fun rg h => hFrDisp rg h.1 h.2)
      ⟨reg_ne_of_val (by kikc_val), reg_ne_of_val (by kikc_val)⟩
      ⟨reg_ne_of_val (by kikc_val), reg_ne_of_val (by kikc_val)⟩
      ⟨reg_ne_of_val (by kikc_val), reg_ne_of_val (by kikc_val)⟩
      (fun cls => ⟨reg_ne_of_val (by kikc_val), capReg_ne_fR cls _⟩)
      (hmemDisp ▸ hGD.hMemFits) (htcDisp ▸ hGD.hTouched)
  have hCtrlD : ∀ rC : Fin (linkRegs rChain r_A),
      (rC = sFuel1 E.j ∨ rC = sFuel2 E.j ∨ rC = sMode E.j ∨ rC = sBit E.j ∨ rC = sBank E.j) →
      c_L'.data.regs rC = c_d.data.regs rC := fun rC hrC => by
    have := outLen.isLt
    rcases hrC with rfl | rfl | rfl | rfl | rfl <;>
      exact hFrDisp _ (reg_ne_of_val (by kikc_val)) (reg_ne_of_val (by dsimp only [emb]; kikc_val))
  refine ⟨c_L', hExDisp, hG',
    E.hParentPres hPD
      (fun rg hS => hFrDisp rg (ki_savedAbove_ne_sys hS (by decide) (by decide))
        (isSavedAbove_ne_embStage hS.1 E.j (Nat.lt_succ_self _) (by omega) outLen))
      (fun _ _ => by rw [hmemDisp]),
    E.hLocalPres hLD
      (fun rg hB => hFrDisp rg (isSavedBelow_ne_sys hB (by decide)) (isSavedBelow_ne_embStage hB E.j le_rfl (by omega) outLen))
      (fun _ _ => by rw [hmemDisp])
      (hCtrlD _ (Or.inl rfl)) (hCtrlD _ (Or.inr (Or.inl rfl)))
      (hCtrlD _ (Or.inr (Or.inr (Or.inl rfl)))) (hCtrlD _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    fun cls => (hFrDisp (capReg cls) (reg_ne_of_val (by kikc_val)) (capReg_ne_fR cls _)).trans (hCapsD cls),
    fun k' => (hFrDisp (kiCapReg E.j k') (kiCapReg_ne_sys E.j k' 16 (by decide)) (kiCapReg_ne_embStage E.j hr₀ k' outLen)).trans (hKiCapsD k'),
    (hCtrlD _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hBkD, hpcDisp,
    fun i => by
      by_cases hi : i = outLen
      · subst hi; rw [hOLSet, hOLD, Function.update_self]
      · rw [hFrDisp (fR (emb i)) (sysReg_ne_fR 16 (by decide) _).symm ((fR_injective.comp hInj).ne hi),
          hEmbD i hi, Function.update_of_ne hi],
    hmemDisp, htDisp⟩

private theorem kiKind_ret_step {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {r₀ r_A w slotWords maxTime : ℕ} {σ_ext β : Type}
    (E : KiKindPhaseEnv (S := S) PE (r₀ := r₀) (r_A := r_A) (w := w) (slotWords := slotWords)
      (maxTime := maxTime) (σ_ext := σ_ext) (β := β))
    {kq : KeyIndQuery S}
    {cont : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    {bRem : ℕ} {pCtx : KiKindPhasePausedCtx r₀}
    {ans : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => E.nMax) kq a }}
    {ansBits : List Bool} {st₀ : σ_ext} {caps₀ : Fin 4 → ℕ} {cRet : RAMCfg (linkRegs rChain r_A)}
    (hPairEnc : BitCodec.encode (⟨kq, ans.1⟩ : Σ q', (keyIndSpec S).Range q') = BitCodec.encode kq ++ ansBits)
    (hAnsBitsLe : ansBits.length ≤ E.nMax)
    (hGRet : GlobalStateInv w cRet) (hPRet : E.parentInv st₀ cRet)
    (hPaused : kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
      E.nMax w slotWords E.subNumCallers E.dfMax E.phIdx E.T_act E.T_decl E.Q₀ E.Sp₀ E.c_act E.w_act E.qKi₀
      E.j E.hr₀ E.p₀ E.post₀ E.postReserve E.localInv E.K_tree kq cont bRem pCtx cRet)
    (hCapsRet : ∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps₀ cls)
    (hpcRet : cRet.pc = E.rawBridgePC + 58)
    (hALRet : cRet.data.regs regALen = ansBits.length)
    (hUnpRet : unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits)
    (hAnsLoc : cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
      (slotBase w slotWords (4 + 3 * (E.j.val + 1)) ≤ cRet.data.regs regAPtr ∧
        cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w))
    (hTimeRet : cRet.time + bRem + E.parentReserve st₀ ≤ maxTime) :
    let bits := BitCodec.encode (⟨.inr kq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
    let ws := packBits w bits
    let cNext : RAMCfg r₀ :=
      { pc := pCtx.c₀.pc + 1
        data := ⟨Function.update pCtx.c₀.data.regs pCtx.outLen bits.length,
          writeWords pCtx.c₀.data.mem (pCtx.c₀.data.regs pCtx.outR) ws⟩
        time := pCtx.c₀.time + 1 + wordsFor w (pCtx.c₀.data.regs pCtx.len) + ws.length
        queries := pCtx.c₀.queries + 1
        touched := pCtx.c₀.touched ∪
          Finset.Ico (pCtx.c₀.data.regs pCtx.ptr) (pCtx.c₀.data.regs pCtx.ptr + wordsFor w (pCtx.c₀.data.regs pCtx.len)) ∪
          Finset.Ico (pCtx.c₀.data.regs pCtx.outR) (pCtx.c₀.data.regs pCtx.outR + ws.length) }
    ∃ (c_L' : RAMCfg (linkRegs rChain r_A)) (fuelNext : ℕ),
      ramExec (spec := spec_out) w E.p maxTime cRet = ramExec (spec := spec_out) w E.p maxTime c_L' ∧
      RAMDataFits w cNext.data ∧
      ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_act E.Q₀ E.Sp₀
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax))
        (fun s => ∀ x ∈ s, x < bankSz w) E.post₀ fuelNext cNext ∧
      ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w (kiKindQBufOK S) E.p₀ E.T_act
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax)) fuelNext cNext ∧
      ramMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_act
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax)) fuelNext pCtx.cRem cNext ∧
      ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_act
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax)) fuelNext pCtx.wRem cNext ∧
      pCtx.cRem ≤ E.c_act ∧ pCtx.wRem ≤ E.w_act ∧ pCtx.capsKi 0 ≤ E.qKi₀ ∧
      (∀ k' : Fin 5, Fits w (pCtx.capsKi k')) ∧
      GlobalStateInv w c_L' ∧ E.parentInv st₀ c_L' ∧ E.localInv c_L' ∧
      (∀ cls : Fin 4, c_L'.data.regs (capReg cls) = caps₀ cls) ∧
      (∀ k' : Fin 5, c_L'.data.regs (kiCapReg E.j k') = pCtx.capsKi k') ∧
      c_L'.data.regs (sBank E.j) = stageBank w E.j ∧
      c_L'.pc = E.unitPC + callOff2 E.p₀ cNext.pc ∧
      (∀ i : Fin r₀, c_L'.data.regs (fR (embStage E.j (by have := E.hr₀; omega) i)) = cNext.data.regs i) ∧
      (∀ u < bankSz w, c_L'.data.mem (stageBank w E.j + u) = cNext.data.mem u) ∧
      c_L'.time + kiPhaseOwnBudget w E.subNumCallers E.dfMax (E.T_act - cNext.time) pCtx.cRem pCtx.wRem +
        pCtx.capsKi 0 * kiGameQueryGlue w E.dfMax E.nMax + E.postReserve + E.parentReserve st₀ ≤ maxTime ∧
      cont ans.1 = kiFilterTree E.nMax false
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_decl cNext)
        pCtx.capsKi (fun o c' => E.K_tree (ramPhaseToPair o) c') := by
  have hj8 := E.j.isLt; have hPow := E.G_geom.pow_eq
  have hBankEnd12 := kiKind_bankEnd12 (w := w) E.j
  have hFitPh : Fits w E.phIdx := by
    have hCF := E.hCallerFit; have hPL := E.hPhLt; unfold Fits at hCF ⊢; omega
  obtain ⟨hk, hSite?, _, _, _, hCLe, hWLe, hQLe, hQLenLe, _, _, hAnsAll,
    hBkRet, hPhRet, hSLRet, hSORet, hSRRet, hKiCapsRet, hFitCapsKi, hRawSaveRet, hEmbRet,
    hBankMemRet, hLRet, hBR⟩ := hPaused
  have hSite : (advQuerySitesAux 0 E.p₀)[pCtx.k]'hk = (pCtx.c₀.pc, pCtx.ptr, pCtx.len, pCtx.outR, pCtx.outLen) := by
    rw [List.getElem?_eq_getElem hk] at hSite?; exact Option.some.inj hSite?
  obtain ⟨_, _, hIcoAns, ⟨fuelNext, hFitsNext, hHNext, hCNext, hCntNext, hWNext⟩, hContEq⟩ := hAnsAll ans
  let qBits := BitCodec.encode kq
  let bits := BitCodec.encode (⟨.inr kq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
  let ws := packBits w bits
  let cNext : RAMCfg r₀ :=
    { pc := pCtx.c₀.pc + 1
      data := ⟨Function.update pCtx.c₀.data.regs pCtx.outLen bits.length,
        writeWords pCtx.c₀.data.mem (pCtx.c₀.data.regs pCtx.outR) ws⟩
      time := pCtx.c₀.time + 1 + wordsFor w (pCtx.c₀.data.regs pCtx.len) + ws.length
      queries := pCtx.c₀.queries + 1
      touched := pCtx.c₀.touched ∪
        Finset.Ico (pCtx.c₀.data.regs pCtx.ptr) (pCtx.c₀.data.regs pCtx.ptr + wordsFor w (pCtx.c₀.data.regs pCtx.len)) ∪
        Finset.Ico (pCtx.c₀.data.regs pCtx.outR) (pCtx.c₀.data.regs pCtx.outR + ws.length) }
  have hSlotQ : wordsFor w qBits.length ≤ slotWords := le_trans (wordsFor_mono w hQLenLe) E.hSlotOut
  have hBitsEqFull : bits = true :: (qBits ++ ansBits) := by
    change true :: BitCodec.encode (⟨kq, ans.1⟩ : Σ q', (keyIndSpec S).Range q') = _; rw [hPairEnc]
  have hOutBankRet : cRet.data.regs (sSaveOut E.j) + (packBits w (true :: (qBits ++ ansBits))).length ≤
      stageBank w E.j + bankSz w := by
    rw [hSORet, ← hBitsEqFull]; exact kiKind_outBank_le hIcoAns
  obtain ⟨c_d, hExRet, hGD, hpcD, hOLD, hRID, hMemWD, _, htD, hFrD⟩ :=
    stageRawQRet_exec (spec := spec_out) (maxTime := maxTime) E.j qBits ansBits E.G_geom
      E.hPhLt hFitPh E.hProgRawBr cRet hpcRet hGRet hPhRet hRawSaveRet hSLRet hALRet hUnpRet
      hAnsLoc (by omega) hSlotQ
      (by have := E.hFitTotOut; dsimp only [qBits]; unfold Fits at this ⊢; omega)
      (le_trans (wordsFor_mono w (by dsimp only [qBits]; omega)) E.hBufOut)
      (by rw [hBR] at hTimeRet; have := E.hPhLt; have := E.hPhLe6; dsimp only [qBits]; omega)
  have hBankEq := writeWords_bank_eq (bankBase := stageBank w E.j) (bankSize := bankSz w)
    (outR := pCtx.c₀.data.regs pCtx.outR) (mem_R := pCtx.c₀.data.mem) (mem_L := cRet.data.mem)
    (ws := ws) hBankMemRet hIcoAns
  dsimp only at hBankEq; rw [← hSORet] at hBankEq
  have hPD : E.parentInv st₀ c_d :=
    E.hParentPres hPRet (fun rg hS => hFrD rg (ki_savedAbove_not_mem_retRegs hS)) fun addr hM => by
      rw [hMemWD addr (by have := isSavedMemAbove_not_hub E.G_geom hM; unfold hubBuf1Addr hubBuf2Addr at this; unfold hubBuf1Addr; omega), ← hBitsEqFull]
      exact hBankEq.2 addr (by
        rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · dsimp [stageBank]; right
          have : (4 + E.j.val) * bankSz w + bankSz w = (4 + (E.j.val + 1)) * bankSz w := by ring
          omega
        · unfold slotBase at h1; right; omega
        · unfold slotBase at h1; right; omega)
  have hLD : E.localInv c_d :=
    E.hLocalPres hLRet (fun rg hB => hFrD rg (ki_savedBelow_not_mem_retRegs hB))
      (fun addr hM => by
        rw [hMemWD addr (by have := isSavedMemBelow_not_hub (by omega) hM; unfold hubBuf1Addr hubBuf2Addr at this; unfold hubBuf1Addr; omega),
          ← hBitsEqFull, hBankEq.2 addr (isSavedMemBelow_not_stageBank E.j le_rfl hM)])
      (hFrD (sFuel1 E.j) (ki_fR_not_mem_retRegs _)) (hFrD (sFuel2 E.j) (ki_fR_not_mem_retRegs _))
      (hFrD (sMode E.j) (ki_fR_not_mem_retRegs _)) (hFrD (sBit E.j) (ki_fR_not_mem_retRegs _))
  have hTSubLe : E.T_act - cNext.time ≤ E.T_act - pCtx.c₀.time :=
    Nat.sub_le_sub_left (by dsimp [cNext]; omega) E.T_act
  have hTimeD : c_d.time + (2 * advDispFuel (advQuerySitesAux 0 E.p₀).length + 2) +
      kiPhaseOwnBudget w E.subNumCallers E.dfMax (E.T_act - cNext.time) pCtx.cRem pCtx.wRem +
      pCtx.capsKi 0 * kiGameQueryGlue w E.dfMax E.nMax + E.postReserve + E.parentReserve st₀ ≤ maxTime := by
    rw [hBR] at hTimeRet; unfold kiPhaseOwnBudget at hTimeRet ⊢
    have := E.hPhLt; have := E.hPhLe6; have := E.hDf; dsimp only [qBits] at htD; omega
  obtain ⟨c_L', hExDisp, hG', hP', hL', hCaps', hKiCaps', hBk', hpcDisp, hRegs', hMemDisp, htDisp⟩ :=
    kiKind_disp_step E hk hSite hGD hPD hLD
      (fun cls => (hFrD (capReg cls) (ki_capReg_not_mem_retRegs cls)).trans (hCapsRet cls))
      (fun k' => (hFrD (kiCapReg E.j k') (ki_fR_not_mem_retRegs _)).trans (hKiCapsRet k'))
      ((hFrD (sBank E.j) (ki_fR_not_mem_retRegs _)).trans hBkRet)
      (hpcD.trans E.hPhDisp) (hRID.trans hSRRet) (by rw [hOLD, ← hBitsEqFull])
      (fun i _ => (hFrD _ (ki_fR_not_mem_retRegs _)).trans (hEmbRet i)) (by omega)
  refine ⟨c_L', fuelNext, hExRet.trans hExDisp, hFitsNext, hHNext, hCNext, hCntNext, hWNext,
    hCLe, hWLe, by omega, hFitCapsKi, hG', hP', hL', hCaps', hKiCaps', hBk', hpcDisp, hRegs',
    fun u hu => by rw [hMemDisp, hMemWD (stageBank w E.j + u) (Or.inl (by unfold hubBuf1Addr; omega)), ← hBitsEqFull]; exact hBankEq.1 u hu,
    by dsimp only [cNext, ws, bits] at hTimeD ⊢; clear * - hTimeD htDisp; omega, hContEq⟩

set_option maxHeartbeats 1200000 in
/-- **Resumable Stage-2 `R_kind` phase engine (`kiKindPhase_exec_from`):**
couples `relocCallUnit2` + `stagePhaseRouterCode` + `kiCap5GuardCode` + `stageRawQBridgeAndRetCode`
against `kiFold PE.simMPrim E.stepGame E.K_final (kiFilterTree E.nMax false (ramExec w E.p₀ E.T_decl c₀)
caps_ki₀ (fun o c' => E.K_tree (ramPhaseToPair o) c')) st₀`. -/
private theorem kiKindPhase_exec_from {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {r₀ r_A w slotWords maxTime : ℕ} {σ_ext β : Type}
    (E : KiKindPhaseEnv (S := S) PE (r₀ := r₀) (r_A := r_A) (w := w) (slotWords := slotWords)
      (maxTime := maxTime) (σ_ext := σ_ext) (β := β))
    {fuel cRem wRem : ℕ} {caps_ki₀ : KiCaps} {st₀ : σ_ext} {caps₀ : Fin 4 → ℕ}
    {c₀ : RAMCfg r₀} {c_start : RAMCfg (linkRegs rChain r_A)}
    (hFits₀ : RAMDataFits w c₀.data)
    (hHalts : ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_act E.Q₀ E.Sp₀
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax))
      (fun s => ∀ x ∈ s, x < bankSz w) E.post₀ fuel c₀)
    (hCanon : ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w (kiKindQBufOK S) E.p₀ E.T_act
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax)) fuel c₀)
    (hCnt : ramMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_act
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax)) fuel cRem c₀)
    (hWords : ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_act
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax)) fuel wRem c₀)
    (hCLe : cRem ≤ E.c_act) (hWLe : wRem ≤ E.w_act) (hQKiLe : caps_ki₀ 0 ≤ E.qKi₀)
    (hFitCapsKi : ∀ k : Fin 5, Fits w (caps_ki₀ k))
    (hGStart : GlobalStateInv w c_start) (hPStart : E.parentInv st₀ c_start) (hLStart : E.localInv c_start)
    (hCapsStart : ∀ cls : Fin 4, c_start.data.regs (capReg cls) = caps₀ cls)
    (hKiCapsStart : ∀ k : Fin 5, c_start.data.regs (kiCapReg E.j k) = caps_ki₀ k)
    (hBankStart : c_start.data.regs (sBank E.j) = stageBank w E.j)
    (hpcStart : c_start.pc = E.unitPC + callOff2 E.p₀ c₀.pc)
    (hRegsStart : ∀ i : Fin r₀, c_start.data.regs (fR (embStage E.j (by have := E.hr₀; omega) i)) = c₀.data.regs i)
    (hMemStart : ∀ u < bankSz w, c_start.data.mem (stageBank w E.j + u) = c₀.data.mem u)
    (hTimeStart : c_start.time +
      kiPhaseOwnBudget w E.subNumCallers E.dfMax (E.T_act - c₀.time) cRem wRem +
      caps_ki₀ 0 * kiGameQueryGlue w E.dfMax E.nMax + E.postReserve + E.parentReserve st₀ ≤ maxTime) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) E.Rel_final caps₀
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w E.p maxTime c_start))
      (kiFold PE.simMPrim E.stepGame E.K_final
        (kiFilterTree E.nMax false
          (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_decl c₀)
          caps_ki₀ (fun o c' => E.K_tree (ramPhaseToPair o) c')) st₀) := by
  have hw0 : 0 < w := by have := E.G_geom.hw_lo; omega
  have hHalts' := ki_ramRunHaltsAt_out_fits hw0 hFits₀ hHalts
  clear hHalts
  induction fuel generalizing cRem wRem caps_ki₀ st₀ caps₀ c₀ c_start with
  | zero => exact False.elim hHalts'
  | succ fuel ih =>
      have hw2 : 2 ≤ w := by have := E.G_geom.hw_lo; omega
      have hw1 : 1 ≤ w := by omega
      have hj8 := E.j.isLt; have hr₀ := E.hr₀
      have hPow := E.G_geom.pow_eq; have hSF := E.G_geom.hSlot_fit
      have hPosB : 0 < bankSz w := Nat.two_pow_pos (w - 4)
      let emb := embStage E.j (by omega : r₀ ≤ 256)
      have hInj : Function.Injective emb := embStage_injective E.j (by omega : r₀ ≤ 256)
      let bankBase := stageBank w E.j
      have hBankEnd12 : bankBase + bankSz w ≤ 12 * bankSz w := kiKind_bankEnd12 E.j
      have hEndBank : bankBase + bankSz w ≤ 2 ^ w := by omega
      have hFitBank : Fits w bankBase := by unfold Fits; omega
      have hFitBankSz : Fits w (bankSz w) := by unfold Fits; omega
      have hFitN1 : Fits w (E.nMax + 1) := by have := E.hFitTotOut; unfold Fits at this ⊢; omega
      have hCallerLt : E.subNumCallers + E.phIdx < ((E.subRets ++ E.phaseDispPCs) ++ E.extraRets).length := by
        have := E.hPhLt; simp only [List.length_append, E.hSubRetsLen]; omega
      have hCallerTgt : ((E.subRets ++ E.phaseDispPCs) ++ E.extraRets)[E.subNumCallers + E.phIdx]'hCallerLt =
          relocCallDispPC2 E.unitPC E.p₀ := by
        rw [List.getElem_append_left (by have := E.hPhLt; simp [E.hSubRetsLen]; omega),
          List.getElem_append_right (by rw [E.hSubRetsLen]; omega)]
        simpa [E.hSubRetsLen, Nat.add_sub_cancel_left] using E.hPhDisp
      have hFitCaller : Fits w (E.subNumCallers + E.phIdx) := by
        have hCF := E.hCallerFit; have hPL := E.hPhLt; unfold Fits at hCF ⊢; omega
      have hFitPh : Fits w E.phIdx := by unfold Fits at hFitCaller ⊢; omega
      have hCtrlNeStage : ∀ rC : Fin (linkRegs rChain r_A),
          (rC = sFuel1 E.j ∨ rC = sFuel2 E.j ∨ rC = sMode E.j ∨ rC = sBit E.j ∨ rC = sBank E.j) →
          rC ≠ sSavePh E.j ∧ rC ≠ sSaveOut E.j ∧ rC ≠ sSaveRet E.j ∧ rC ≠ sSaveQLen E.j ∧
            rC ≠ regHubCaller hrChain := fun rC hrC => by
        rcases hrC with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨reg_ne_of_val (by kikc_val), reg_ne_of_val (by kikc_val), reg_ne_of_val (by kikc_val),
            reg_ne_of_val (by kikc_val), reg_ne_of_val (by kikc_val)⟩
      have hKiCapNeStage : ∀ k : Fin 5,
          kiCapReg (r_A := r_A) E.j k ≠ sSavePh E.j ∧ kiCapReg (r_A := r_A) E.j k ≠ sSaveOut E.j ∧
          kiCapReg (r_A := r_A) E.j k ≠ sSaveRet E.j ∧ kiCapReg (r_A := r_A) E.j k ≠ sSaveQLen E.j ∧
          kiCapReg (r_A := r_A) E.j k ≠ regHubCaller hrChain := fun _ =>
        ⟨reg_ne_of_val (by kikc_val), reg_ne_of_val (by kikc_val), reg_ne_of_val (by kikc_val),
          reg_ne_of_val (by kikc_val), reg_ne_of_val (by kikc_val)⟩
      have hKiCapNeCtrl : ∀ (k : Fin 5) (rC : Fin (linkRegs rChain r_A)),
          (rC = sFuel1 E.j ∨ rC = sFuel2 E.j ∨ rC = sMode E.j ∨ rC = sBit E.j ∨ rC = sBank E.j) →
          rC ≠ kiCapReg E.j k := fun _ rC hrC => by
        rcases hrC with rfl | rfl | rfl | rfl | rfl <;> exact reg_ne_of_val (by kikc_val)
      let ansB := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S) (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => E.nMax)
      have hc₀T : c₀.time ≤ E.T_act := hHalts'.1
      obtain ⟨hCanonHere, hCanonNext⟩ := hCanon
      have hOwnPos : 80 ≤ kiPhaseOwnBudget w E.subNumCallers E.dfMax (E.T_act - c₀.time) cRem wRem := by
        unfold kiPhaseOwnBudget; omega
      rcases relocCall2_step_classify (MPrimGA ℓ Pt + keyIndSpec S) spec_out emb hInj
          (maxTime_L := maxTime) hw0 hEndBank hFitBank hFitBankSz E.hProgUnit hHalts' hpcStart
          hGStart.hZero hRegsStart hMemStart hBankStart with
        ⟨c₀', hSW, hH', hts, _, hStepL⟩ |
        ⟨d, s, c₀_next, hp₀, hPre0, hSW, hHv, hTQv, hStepL⟩ |
        ⟨ptr, len, outR, outLen, k, q_src, rem, hp₀, ⟨hk, hSite⟩, hPreQ, hPreT, hFitIn₀,
          hIcoIn, hDec, hAns₀, hStubL⟩ |
        ⟨ptr, len, outBits, c₀', hp₀, hSW, hts, hPreT, hFitH, _, ⟨hFitOut, hPostEnd⟩, hStubL⟩
      · -- 1. `detStep`
        obtain ⟨c_L', hExL, hpcL', hRegs', hFrR, hMem', hMemO, htL', _, hTcL'⟩ := hStepL (by omega)
        have hc₀T_lt : c₀.time < E.T_act := by
          cases fuel with | zero => exact False.elim hH' | succ _ => have := hH'.1; omega
        have hSW_decl : ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
            E.T_decl E.p₀ c₀ = pure (.next c₀') := ramStepWithin_pure_mono_ki E.hTLe hSW (by simp)
        have hEx₀ : ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_decl c₀ =
            ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_decl c₀' := by
          rw [ramExec_step w E.p₀ E.T_decl c₀ (lt_of_lt_of_le hc₀T_lt E.hTLe), hSW_decl, pure_bind]
        have hMemS : RAMStep.next c₀' ∈ supportAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB
            (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none E.T_act E.p₀ c₀) := by
          rw [hSW]; simp [supportAnsAt]
        have hNotQ : ∀ ptr len outR outLen, E.p₀[c₀.pc]? ≠ some (.query ptr len outR outLen) :=
          fun ptr len outR outLen hp => ramStepWithin_pure_next_not_query hSW ptr len outR outLen hp
        have hCnt' : ramMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_act ansB fuel cRem c₀' := by
          have h1 := hCnt (.next c₀') hMemS
          cases hp : E.p₀[c₀.pc]? with
          | none => simpa [hp] using h1
          | some ins => cases ins with | query ptr len outR outLen => exact absurd hp (hNotQ ptr len outR outLen) | _ => simpa [hp] using h1
        have hW' : ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_act ansB fuel wRem c₀' := by
          have h1 := hWords (.next c₀') hMemS
          cases hp : E.p₀[c₀.pc]? with
          | none => simpa [hp] using h1
          | some ins => cases ins with | query ptr len outR outLen => exact absurd hp (hNotQ ptr len outR outLen) | _ => simpa [hp] using h1
        have hFits' : RAMDataFits w c₀'.data := ramDataFits_of_stepWithin_ki hFits₀ (by rw [hSW]; simp)
        obtain ⟨hG', hP', hL', hCaps', hKiCaps', hBk'⟩ := kiKind_inv_step E hFits' hGStart hPStart hLStart
          hCapsStart hKiCapsStart hBankStart hMem' hMemO
          (fun a ha => by rcases Finset.mem_union.1 (hTcL' ha) with ha0 | haI; exact hGStart.hTouched a ha0; simp only [Finset.mem_Ico] at haI; omega)
          (fun rg hT1 _ _ hE => hFrR rg hT1 hE)
        rw [hExL, hEx₀]
        exact ih hFits' (hCanonNext (.next c₀') hMemS) hCnt' hW' hCLe hWLe hQKiLe hFitCapsKi hG' hP' hL'
          hCaps' hKiCaps' hBk' hpcL' hRegs' hMem' (by unfold kiPhaseOwnBudget at hTimeStart ⊢; omega) hH'
      · -- 2. `randStep`
        obtain ⟨c_L_next, hExL, hBrL⟩ := hStepL (by omega)
        have hc₀T_lt : c₀.time < E.T_act := by omega
        have hSimL : simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w E.p maxTime c_start) =
            ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl (c₀.data.regs s))) : OracleComp _ _) >>= fun v =>
              simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w E.p maxTime (c_L_next v))) := by
          rw [hExL, simulateQ_bind]; change (restrictAnsAt (spec := spec_out) ansOut (.inl (c₀.data.regs s)) >>= _) = _; simp [restrictAnsAt]
        have hSW_decl : ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none E.T_decl E.p₀ c₀ =
            (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl (c₀.data.regs s))) >>= fun v => pure (RAMStep.next (c₀_next v))) := by
          have hSW' := hSW; unfold ramStepWithin MainSecurity.ramStep at hSW' ⊢
          simp only [hp₀, MainSecurity.ramInstrPreCost, hPre0, show c₀.time + 1 ≤ E.T_decl by have := E.hTLe; omega,
            ↓reduceIte, bind_assoc, pure_bind] at hSW' ⊢
          rw [← hSW']; refine bind_congr fun v => ?_
          by_cases hv : Fits w v.val <;> simp only [hv, ↓reduceIte, hPre0, show c₀.time + 1 ≤ E.T_decl by have := E.hTLe; omega]
        have hEx₀ : ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_decl c₀ =
            ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl (c₀.data.regs s))) : OracleComp _ _) >>= fun v =>
              ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_decl (c₀_next v)) := by
          rw [ramExec_step w E.p₀ E.T_decl c₀ (lt_of_lt_of_le hc₀T_lt E.hTLe), hSW_decl, bind_assoc]; simp only [pure_bind]
        rw [hSimL, hEx₀, kiFilterTree_query_bind_inl]
        change CoupPureQB4 _ E.Rel_final caps₀ _
          ((liftM (OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl (c₀.data.regs s))) : OracleComp _ _) >>= fun v =>
            kiFold PE.simMPrim E.stepGame E.K_final
              (kiFilterTree E.nMax false (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_decl (c₀_next v))
                caps_ki₀ (fun o c' => E.K_tree (ramPhaseToPair o) c')) st₀)
        refine CoupPureQB4.query_inl (c₀.data.regs s) (fun _ => rfl) _ _ fun v => ?_
        obtain ⟨htv, _, hMem₀v⟩ := hTQv v
        obtain ⟨hpcLv, hRegsv, hFrv, hMemv, htLv, _, hTcLv⟩ := hBrL v
        have hMemSv : RAMStep.next (c₀_next v) ∈ supportAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB
            (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none E.T_act E.p₀ c₀) := by
          rw [hSW, supportAnsAt, simulateQ_bind]
          change _ ∈ support (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) (.inl (c₀.data.regs s))) >>= _)
          rw [mem_support_bind_iff]; exact ⟨v, by simp, by simp⟩
        have hFitsv : RAMDataFits w (c₀_next v).data := ramDataFits_of_stepWithin_ki hFits₀ (supportAnsAt_subset_support _ _ hMemSv)
        obtain ⟨hGv, hPv, hLv, hCapsv, hKiCapsv, hBkv⟩ := kiKind_inv_step E hFitsv hGStart hPStart hLStart
          hCapsStart hKiCapsStart hBankStart (fun u hu => by rw [hMemv, hMem₀v]; exact hMemStart u hu)
          (fun _ _ => congrFun hMemv _) (by rw [hTcLv]; exact hGStart.hTouched) (fun rg _ _ _ hE => hFrv rg hE)
        exact ih hFitsv (hCanonNext (.next (c₀_next v)) hMemSv) (by simpa [hp₀] using hCnt (.next (c₀_next v)) hMemSv)
          (by simpa [hp₀] using hWords (.next (c₀_next v)) hMemSv) hCLe hWLe hQKiLe hFitCapsKi hGv hPv hLv
          hCapsv hKiCapsv hBkv hpcLv hRegsv (fun u hu => by rw [hMemv, hMem₀v]; exact hMemStart u hu)
          (by unfold kiPhaseOwnBudget at hTimeStart ⊢; omega) (hHv v)
      · -- 3. `querySite`
        obtain ⟨c_q, hExQ, hpcQ, hmemQ, _, htcQ, htQ, hALQ, hAP_lo, hAP_hi, hUnpQ, hAOQ, hRIQ, hFrQ⟩ :=
          hStubL (by unfold Fits; exact lt_trans hk E.hSitesLt) (by omega)
        have hQB : kiKindQBufOK S (c₀.data.regs len) (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) := by
          rw [hp₀] at hCanonHere; exact hCanonHere hPreT
        have hc₀T_lt : c₀.time < E.T_act := by omega
        let c₀_next : (a : (MPrimGA ℓ Pt + keyIndSpec S).Range q_src) → RAMCfg r₀ := fun a =>
          let bits := BitCodec.encode (⟨q_src, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
          { pc := c₀.pc + 1
            data := ⟨Function.update c₀.data.regs outLen bits.length, writeWords c₀.data.mem (c₀.data.regs outR) (packBits w bits)⟩
            time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
            queries := c₀.queries + 1
            touched := c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
              Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + (packBits w bits).length) }
        have hEx₀ : ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_decl c₀ =
            ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inr q_src)) : OracleComp _ _) >>= fun a =>
              let bits := BitCodec.encode (⟨q_src, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
              let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
              if Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) ∧ tNext ≤ E.T_decl then
                ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_decl (c₀_next a)
              else pure none) := by
          rw [ramExec_step w E.p₀ E.T_decl c₀ (lt_of_lt_of_le hc₀T_lt E.hTLe)]
          have hPre' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ E.T_decl := by have := E.hTLe; omega
          unfold ramStepWithin MainSecurity.ramStep
          simp only [hp₀, MainSecurity.ramInstrPreCost, hPre', hFitIn₀, hDec, ↓reduceIte, bind_assoc]
          refine bind_congr fun a => ?_
          by_cases h1 : Fits w (BitCodec.encode (⟨q_src, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')).length ∧
              Fits w (c₀.data.regs outR + (packBits w (BitCodec.encode (⟨q_src, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q'))).length)
          · simp only [h1, true_and, ↓reduceIte, pure_bind]
            by_cases h2 : c₀.time + 1 + wordsFor w (c₀.data.regs len) +
                (packBits w (BitCodec.encode (⟨q_src, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q'))).length ≤ E.T_decl
            · simp only [h2, ↓reduceIte, pure_bind, c₀_next]
            · simp only [h2, ↓reduceIte, pure_bind]
          · have h1' : ¬(Fits w (BitCodec.encode (⟨q_src, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')).length ∧
                Fits w (c₀.data.regs outR + (packBits w (BitCodec.encode (⟨q_src, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q'))).length) ∧
                c₀.time + 1 + wordsFor w (c₀.data.regs len) +
                  (packBits w (BitCodec.encode (⟨q_src, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q'))).length ≤ E.T_decl) :=
              fun h => h1 ⟨h.1, h.2.1⟩
            simp only [h1, h1', ↓reduceIte, pure_bind]
        have hStepQ₀ : simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
            (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none E.T_act E.p₀ c₀) =
            ((OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) (.inr q_src) :
              OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) _) >>=
              fun a => pure (RAMStep.next (c₀_next a.1))) := by
          have hPre' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ E.T_act := by omega
          unfold ramStepWithin MainSecurity.ramStep
          simp only [hp₀, MainSecurity.ramInstrPreCost, hPre', hFitIn₀, hDec, ↓reduceIte, bind_assoc, simulateQ_bind]
          change (Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) (.inr q_src) :
              OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) _)) >>= _ = _
          rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_apply, pure_bind]
          refine bind_congr fun ans => ?_
          obtain ⟨hFB, hFO, hTA, _, _⟩ := hAns₀ ans.1 ans.2
          have hTA' : c₀.time + 1 + wordsFor w (c₀.data.regs len) +
              (packBits w (BitCodec.encode (⟨q_src, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q'))).length ≤ E.T_act := hTA
          simp only [hFB, hFO, hTA', and_self, ↓reduceIte, pure_bind, simulateQ_pure, c₀_next]
        have hMemAns : ∀ (a : (MPrimGA ℓ Pt + keyIndSpec S).Range q_src)
            (hS : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB q_src a),
            RAMStep.next (c₀_next a) ∈ supportAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB
              (ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none E.T_act E.p₀ c₀) := fun a hS => by
          rw [supportAnsAt, hStepQ₀, mem_support_bind_iff]; exact ⟨⟨a, hS⟩, by simp, by simp⟩
        have hCondShort : ∀ (a : (MPrimGA ℓ Pt + keyIndSpec S).Range q_src),
            ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB q_src a →
            (let bits := BitCodec.encode (⟨q_src, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
             let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
             if Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) ∧ tNext ≤ E.T_decl then
               ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_decl (c₀_next a)
             else pure none) = ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_decl (c₀_next a) := fun a ha => by
          obtain ⟨hFB, hFO, hTA, _, _⟩ := hAns₀ a ha; simp only [hFB, hFO, le_trans hTA E.hTLe, and_self, ↓reduceIte]
        have hFitsAns : ∀ (a : (MPrimGA ℓ Pt + keyIndSpec S).Range q_src),
            ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB q_src a → RAMDataFits w (c₀_next a).data := fun a ha => by
          obtain ⟨hFBAns, _, _, _, _⟩ := hAns₀ a ha
          refine ⟨fun i => by dsimp [c₀_next]; by_cases hi : i = outLen; (subst hi; simpa [Fits] using hFBAns); simp [Function.update_of_ne hi, hFits₀.1 i],
            fun addr => by
              dsimp [c₀_next]; unfold writeWords; split_ifs with hR
              · have hlt : addr - c₀.data.regs outR < (packBits w (BitCodec.encode (⟨q_src, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q'))).length := by omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact packBits_mem_lt _ (List.getElem_mem hlt)
              · exact hFits₀.2 addr⟩
        have hGQ : GlobalStateInv w c_q :=
          kiStagePhase_mkGInv hFits₀ (fun u hu => by rw [hmemQ]; exact hMemStart u hu)
            ((hFrQ regZero (by simp [sysReg, Fin.ext_iff])).trans hGStart.hZero)
            ((hFrQ regOne (by simp [sysReg, Fin.ext_iff])).trans hGStart.hOne)
            ((hFrQ regW (by simp [sysReg, Fin.ext_iff])).trans hGStart.hW)
            (fun addr _ => by rw [hmemQ]; exact hGStart.hMemFits addr)
            (by rw [htcQ]; exact hGStart.hTouched)
            (fun cls => by rw [hFrQ (capReg cls) (ki_capReg_not_mem_qRegs cls)]; exact hGStart.hCapsFit cls)
        have hRegsQ : ∀ i : Fin r₀, c_q.data.regs (fR (emb i)) = c₀.data.regs i := fun i =>
          (hFrQ (fR (emb i)) (ki_fR_not_mem_qRegs _)).trans (hRegsStart i)
        have hKiCapsQ : ∀ k : Fin 5, c_q.data.regs (kiCapReg E.j k) = caps_ki₀ k := fun k =>
          (hFrQ (kiCapReg E.j k) (ki_fR_not_mem_qRegs _)).trans (hKiCapsStart k)
        have hRawLen0 : (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).length = c₀.data.regs len :=
          unpackWords_length hw0 _ _ _
        rw [hExQ, hEx₀]
        rcases q_src with mpq | kq
        · -- 3A. `MPrimGA` query (`.inl mpq`)
          obtain ⟨tl_mp, hBsFalse⟩ := decode_inl_head_false_ki hDec
          have hHdFalse : (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? = some false := by rw [hBsFalse]; rfl
          have hBsEq : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = false :: tl_mp := hUnpQ.trans hBsFalse
          have hWFPosP : 1 ≤ wordsFor w (c_q.data.regs regALen) := by
            have hLenPos : 1 ≤ c₀.data.regs len := by rw [← hRawLen0, hBsFalse]; simp
            rw [hALQ]; unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) hw0
          obtain ⟨a₀_mp, ha₀_mp⟩ := E.hNE_mp mpq
          have hS0 : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB (.inl mpq) a₀_mp :=
            (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax) mpq a₀_mp).2 ha₀_mp
          have hCnt0 := hCnt (.next (c₀_next a₀_mp)) (hMemAns a₀_mp hS0); simp only [hp₀, hHdFalse, ↓reduceIte] at hCnt0
          have hcRemPos : 1 ≤ cRem := hCnt0.1
          have hW0 := hWords (.next (c₀_next a₀_mp)) (hMemAns a₀_mp hS0); simp only [hp₀, hHdFalse, ↓reduceIte] at hW0
          have hReqWordsLeW : wordsFor w (c₀.data.regs len) ≤ wRem := by have h1 := hW0.1; dsimp only [c₀_next] at h1; omega
          have hCSplit : cRem * (170 + 2 * (E.subNumCallers + 6) + 2 * E.dfMax) =
              (cRem - 1) * (170 + 2 * (E.subNumCallers + 6) + 2 * E.dfMax) + (170 + 2 * (E.subNumCallers + 6) + 2 * E.dfMax) := by
            cases cRem with | zero => omega | succ m => simp [Nat.succ_mul]
          obtain ⟨c_rt, hExRt, hGRt, hpcRt, _, hHCRt, hFrRt, hmemRt, _, htRt⟩ :=
            stagePhaseRouterCode_exec (spec := spec_out) (maxTime := maxTime) E.j E.G_geom hFitPh hFitCaller
              E.hProgRouter c_q hpcQ hGQ (by clear * - hAP_hi hBankEnd12 hWFPosP; omega) hBsEq
              (by unfold kiPhaseOwnBudget at hTimeStart; omega)
          simp only [Bool.false_eq_true, ↓reduceIte] at hpcRt
          have hAPRt : c_rt.data.regs regAPtr = c_q.data.regs regAPtr := hFrRt regAPtr (sysReg_ne_fR 10 (by decide) _) (sysReg_ne_fR 10 (by decide) _) (sysReg_ne (by decide))
          have hALRt : c_rt.data.regs regALen = c_q.data.regs regALen := hFrRt regALen (sysReg_ne_fR 11 (by decide) _) (sysReg_ne_fR 11 (by decide) _) (sysReg_ne (by decide))
          have hAORt : c_rt.data.regs regAOut = c_q.data.regs regAOut := hFrRt regAOut (sysReg_ne_fR 12 (by decide) _) (sysReg_ne_fR 12 (by decide) _) (sysReg_ne (by decide))
          have hRIRt : c_rt.data.regs regRetIdx = c_q.data.regs regRetIdx := hFrRt regRetIdx (sysReg_ne_fR 13 (by decide) _) (sysReg_ne_fR 13 (by decide) _) (sysReg_ne (by decide))
          have hCapsRt : ∀ cls : Fin 4, c_rt.data.regs (capReg cls) = caps₀ cls := fun cls => by
            rw [hFrRt (capReg cls) (capReg_ne_fR cls _) (capReg_ne_fR cls _) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)),
              hFrQ (capReg cls) (ki_capReg_not_mem_qRegs cls)]; exact hCapsStart cls
          have hKiCapsRt : ∀ k : Fin 5, c_rt.data.regs (kiCapReg E.j k) = caps_ki₀ k := fun k => by
            rw [hFrRt (kiCapReg E.j k) (hKiCapNeStage k).1 (hKiCapNeStage k).2.2.2.2 (kiCapReg_ne_sys E.j k 16 (by decide))]; exact hKiCapsQ k
          obtain ⟨hFitLen1, hWLen1⟩ := fits_succ_and_wordsFor_succ_of_wordsFor_lt (m := c₀.data.regs len) hw2 E.hT₀Bank E.hwT₀ (by omega)
          rw [kiFilterTree_query_bind_inr_inl]
          change CoupPureQB4 _ E.Rel_final caps₀ _ (PE.simMPrim mpq >>= fun ans =>
            kiFold PE.simMPrim E.stepGame E.K_final
              (kiFilterTree E.nMax false
                (let bits := BitCodec.encode (⟨.inl mpq, ans.1⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
                 let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
                 if Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) ∧ tNext ≤ E.T_decl then
                   ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_decl (c₀_next ans.1)
                 else pure none)
                caps_ki₀ (fun o c' => E.K_tree (ramPhaseToPair o) c')) st₀)
          intro hQB_all
          obtain ⟨hCapPos, hNextQB⟩ := PE.hSimQB mpq _ caps₀ hQB_all
          obtain ⟨nextC, hSimP, hPropsP⟩ :=
            PE.exec_midMPrim (G := keyIndSpec S) E.G_geom E.hMode hCallerLt E.H mpq c_rt hGRt hpcRt hHCRt (by rw [hCapsRt]; exact hCapPos)
              (by rw [hAPRt, hALRt]; omega) (by rw [hALRt, hALQ]; exact hFitLen1) (by rw [hALRt, hALQ]; exact hWLen1)
              (by rw [hmemRt, hAPRt, hALRt, hUnpQ]; exact hDec)
              (fun a ha => by
                have hS : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB (.inl mpq) a :=
                  (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax) mpq a).2 ha
                obtain ⟨_, _, hTAns, hIcoAns, _⟩ := hAns₀ a hS
                have hWa := hWords (.next (c₀_next a)) (hMemAns a hS); simp only [hp₀, hHdFalse, ↓reduceIte] at hWa
                have hWUse : wordsFor w (c₀.data.regs len) + (packBits w (BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q'))).length ≤ wRem := by
                  have h1 := hWa.1; dsimp only [c₀_next] at h1; omega
                let callerAns := BitCodec.encode (⟨.inl mpq, a⟩ : Σ q' : (MPrimGA ℓ Pt + keyIndSpec S).Domain, (MPrimGA ℓ Pt + keyIndSpec S).Range q')
                obtain ⟨hFA1, hWA1⟩ := fits_succ_and_wordsFor_succ_of_wordsFor_lt (m := callerAns.length) hw2 E.hT₀Bank E.hwT₀
                  (by rw [← packBits_length hw0 callerAns]; dsimp only [callerAns, c₀_next] at hTAns ⊢; omega)
                have hOutBankAns : c_rt.data.regs regAOut + (packBits w callerAns).length ≤ bankBase + bankSz w := by
                  rw [hAORt, hAOQ]; exact kiKind_outBank_le hIcoAns
                refine ⟨hFA1, hWA1, le_trans hOutBankAns hBankEnd12, ?_⟩
                rw [hALRt, hALQ]; unfold kiPhaseOwnBudget at hTimeStart; have := E.hPhLt; have := E.hPhLe6; omega)
              (by rw [hALRt, hALQ]; unfold kiPhaseOwnBudget at hTimeStart; omega)
          rw [hExRt, hSimP]
          refine CoupPure.bind (CoupPure.refl (PE.simMPrim mpq)) fun ans₁ ans₂ hEqAns => ?_
          subst hEqAns
          obtain ⟨hGNext, hpcNext, hOLNext, _, hCapNext, hSavedNext, hInNext, hOutNext, _, htNext⟩ := hPropsP ans₁
          have hS₁ : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB (.inl mpq) ans₁.1 :=
            (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax) mpq ans₁.1).2 ans₁.2
          obtain ⟨_, _, hTAns, hIcoAns, hHAns⟩ := hAns₀ ans₁.1 hS₁
          have hCnt1 := hCnt (.next (c₀_next ans₁.1)) (hMemAns ans₁.1 hS₁); simp only [hp₀, hHdFalse, ↓reduceIte] at hCnt1
          have hW1 := hWords (.next (c₀_next ans₁.1)) (hMemAns ans₁.1 hS₁); simp only [hp₀, hHdFalse, ↓reduceIte] at hW1
          let bits := BitCodec.encode (⟨.inl mpq, ans₁.1⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
          let ws := packBits w bits
          let usedW := wordsFor w (c₀.data.regs len) + ws.length
          have hUsedWEq : (c₀_next ans₁.1).time - c₀.time - 1 = usedW := by dsimp only [c₀_next, usedW, ws, bits]; omega
          have hUsedWLe : usedW ≤ wRem := by rw [← hUsedWEq]; exact hW1.1
          have hOutBankAns : c_rt.data.regs regAOut + ws.length ≤ bankBase + bankSz w := by
            rw [hAORt, hAOQ]; exact kiKind_outBank_le hIcoAns
          have hNextMemW : ∀ addr, (addr < hubBuf1Addr w ∨ hubBuf2Addr w + bankSz w ≤ addr) →
              (nextC ans₁).data.mem addr = (writeWords c_rt.data.mem (c_rt.data.regs regAOut) ws) addr := fun addr hNotHub => by
            by_cases hInW : c_rt.data.regs regAOut ≤ addr ∧ addr < c_rt.data.regs regAOut + ws.length
            · have hj : addr - c_rt.data.regs regAOut < ws.length := by omega
              rw [show addr = c_rt.data.regs regAOut + (addr - c_rt.data.regs regAOut) by omega, hInNext _ hj, writeWords_in _ _ _ _ hj]
            · dsimp only [ws, bits] at hInW
              rw [hOutNext addr hNotHub (by omega), writeWords_out _ _ _ _ (by dsimp only [ws, bits]; omega)]
          have hBankEq := writeWords_bank_eq (bankBase := bankBase) (bankSize := bankSz w)
            (outR := c₀.data.regs outR) (mem_R := c₀.data.mem) (mem_L := c_rt.data.mem) (ws := ws)
            (fun u hu => by rw [hmemRt, hmemQ]; exact hMemStart u hu) hIcoAns
          dsimp only at hBankEq; rw [show (if c₀.data.regs outR < bankSz w then c₀.data.regs outR + bankBase else bankBase) = c_rt.data.regs regAOut by rw [hAORt, hAOQ]] at hBankEq
          have hCtrlNext : ∀ rC : Fin (linkRegs rChain r_A),
              (rC = sFuel1 E.j ∨ rC = sFuel2 E.j ∨ rC = sMode E.j ∨ rC = sBit E.j ∨ rC = sBank E.j) →
              (nextC ans₁).data.regs rC = c_start.data.regs rC := fun rC hrC => by
            obtain ⟨n1, _, _, _, nHC⟩ := hCtrlNeStage rC hrC
            rcases hrC with rfl | rfl | rfl | rfl | rfl <;>
              (dsimp only [sFuel1, sFuel2, sMode, sBit, sBank] at n1 nHC ⊢;
               rw [hSavedNext _ (isHubSavedReg_fR hrChain (mprimCls mpq) _ (by dsimp; omega) (by dsimp; omega)),
                 hFrRt _ n1 nHC (sysReg_ne_fR 16 (by decide) _).symm, hFrQ _ (ki_fR_not_mem_qRegs _)])
          have hPNext : E.parentInv st₀ (nextC ans₁) :=
            E.hParentPres hPStart
              (fun rg hS => by
                rw [hSavedNext rg (isHubSavedReg_of_kiSavedAbove hS mpq),
                  hFrRt rg (ki_savedAbove_ne_sSavePh hS) (ki_savedAbove_ne_hubCaller hS) (ki_savedAbove_ne_sys hS (by decide) (by decide)),
                  hFrQ rg (ki_savedAbove_not_mem_qRegs hS)])
              (fun addr hM => by
                rw [hNextMemW addr (isSavedMemAbove_not_hub E.G_geom hM), writeWords_out _ _ _ _ (by
                  rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                  · dsimp [bankBase, stageBank] at hOutBankAns
                    have : (4 + E.j.val) * bankSz w + bankSz w = (4 + (E.j.val + 1)) * bankSz w := by ring
                    omega
                  · unfold slotBase at h1; omega
                  · unfold slotBase at h1; omega), hmemRt, hmemQ])
          have hLNext : E.localInv (nextC ans₁) :=
            E.hLocalPres hLStart
              (fun rg hB => by
                rw [hSavedNext rg (isHubSavedReg_of_isSavedBelow (mprimCls mpq) hB),
                  hFrRt rg (ki_savedBelow_ne_sSavePh hB) (ki_savedBelow_ne_hubCaller hB) (isSavedBelow_ne_sys hB (by decide)),
                  hFrQ rg (ki_savedBelow_not_mem_qRegs hB)])
              (fun addr hM => by
                have hOutB := isSavedMemBelow_not_stageBank E.j le_rfl hM
                have hAO_ge : bankBase ≤ c_rt.data.regs regAOut := by rw [hAORt, hAOQ]; split_ifs <;> omega
                rw [hNextMemW addr (isSavedMemBelow_not_hub (by omega) hM), writeWords_out _ _ _ _ (by omega), hmemRt, hmemQ])
              (hCtrlNext _ (Or.inl rfl)) (hCtrlNext _ (Or.inr (Or.inl rfl)))
              (hCtrlNext _ (Or.inr (Or.inr (Or.inl rfl)))) (hCtrlNext _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          have hTSubLeP : E.T_act - (c₀_next ans₁.1).time ≤ E.T_act - c₀.time := Nat.sub_le_sub_left (by dsimp [c₀_next]; omega) E.T_act
          rw [hALRt, hALQ] at htNext
          have hTimeNext : (nextC ans₁).time + (2 * advDispFuel (advQuerySitesAux 0 E.p₀).length + 2) +
              kiPhaseOwnBudget w E.subNumCallers E.dfMax (E.T_act - (c₀_next ans₁.1).time) (cRem - 1) (wRem - usedW) +
              caps_ki₀ 0 * kiGameQueryGlue w E.dfMax E.nMax + E.postReserve + E.parentReserve st₀ ≤ maxTime := by
            unfold kiPhaseOwnBudget at hTimeStart ⊢; dsimp only [usedW, ws, bits] at hUsedWLe htNext ⊢
            have := E.hPhLt; have := E.hPhLe6; have := E.hDf; omega
          obtain ⟨c_L', hExD, hG', hP', hL', hCaps', hKiCaps', hBk', hpcD', hRegs', hMemD', htD'⟩ :=
            kiKind_disp_step E (caps' := Function.update caps₀ (mprimCls mpq) (caps₀ (mprimCls mpq) - 1))
              hk hSite hGNext hPNext hLNext
              (fun cls => by by_cases hEq : cls = mprimCls mpq; (subst hEq; rw [Function.update_self, hCapNext, hCapsRt]); rw [Function.update_of_ne hEq, hSavedNext (capReg cls) (isHubSavedReg_otherCap hrChain hEq), hCapsRt])
              (fun k => (hSavedNext (kiCapReg E.j k) (isHubSavedReg_kiCapReg E.j k (mprimCls mpq))).trans (hKiCapsRt k))
              ((hCtrlNext _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hBankStart)
              (hpcNext.trans hCallerTgt)
              ((hSavedNext regRetIdx (isHubSavedReg_regRetIdx hrChain (mprimCls mpq))).trans (hRIRt.trans hRIQ))
              hOLNext
              (fun i _ => by
                rw [hSavedNext (fR (emb i)) (isHubSavedReg_fR hrChain (mprimCls mpq) _ (by dsimp [emb, embStage]; omega) (by dsimp [emb, embStage]; omega)),
                  hFrRt _ (fun h => by have := congrArg Fin.val (fR_injective h); dsimp [sSavePh, emb, embStage] at this; omega)
                    (fun h => by have := congrArg Fin.val (fR_injective h); dsimp [regHubCaller, emb, embStage] at this; omega)
                    (sysReg_ne_fR 16 (by decide) _).symm, hRegsQ i])
              (by omega)
          have hCS := hCondShort ans₁.1 hS₁; dsimp only at hCS ⊢; rw [hExD, hCS]
          exact ih (wRem := wRem - usedW) (hFitsAns ans₁.1 hS₁) (hCanonNext (.next (c₀_next ans₁.1)) (hMemAns ans₁.1 hS₁))
            hCnt1.2 (by rw [← hUsedWEq]; exact hW1.2) (by omega) (by omega) hQKiLe hFitCapsKi hG' hP' hL' hCaps' hKiCaps' hBk'
            hpcD' hRegs' (fun u hu => by rw [hMemD', hNextMemW (bankBase + u) (Or.inl (by unfold hubBuf1Addr; omega))]; exact hBankEq.1 u hu)
            (by clear * - hTimeNext htD'; omega) hHAns (by simpa only [hCS] using hNextQB ans₁)
        · -- 3B. `KeyIndQuery` (`.inr kq`)
          obtain ⟨hBsTrue, hRemNil⟩ := decode_inr_of_kiKindQBufOK E.hLawOut hQB hDec
          subst hRemNil
          let qBits := BitCodec.encode kq
          have hHdTrue : (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)).head? = some true := by rw [hBsTrue]; rfl
          have hUnpQTrue : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = true :: qBits := hUnpQ.trans hBsTrue
          have hALQEq : c_q.data.regs regALen = qBits.length + 1 := by rw [hALQ, ← hRawLen0, hBsTrue, List.length_cons]
          have hWFPosG : 1 ≤ wordsFor w (c_q.data.regs regALen) := by
            unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) hw0
          obtain ⟨c_rt, hExRt, hGRt, hpcRt, hPhRt, _, hFrRt, hmemRt, _, htRt⟩ :=
            stagePhaseRouterCode_exec (spec := spec_out) (maxTime := maxTime) E.j E.G_geom hFitPh hFitCaller
              E.hProgRouter c_q hpcQ hGQ (by clear * - hAP_hi hBankEnd12 hWFPosG; omega) hUnpQTrue
              (by unfold kiPhaseOwnBudget at hTimeStart; omega)
          simp only [↓reduceIte] at hpcRt
          have hAPRt : c_rt.data.regs regAPtr = c_q.data.regs regAPtr := hFrRt regAPtr (sysReg_ne_fR 10 (by decide) _) (sysReg_ne_fR 10 (by decide) _) (sysReg_ne (by decide))
          have hALRt : c_rt.data.regs regALen = qBits.length + 1 := (hFrRt regALen (sysReg_ne_fR 11 (by decide) _) (sysReg_ne_fR 11 (by decide) _) (sysReg_ne (by decide))).trans hALQEq
          have hAORt : c_rt.data.regs regAOut = c_q.data.regs regAOut := hFrRt regAOut (sysReg_ne_fR 12 (by decide) _) (sysReg_ne_fR 12 (by decide) _) (sysReg_ne (by decide))
          have hRIRt : c_rt.data.regs regRetIdx = c_q.data.regs regRetIdx := hFrRt regRetIdx (sysReg_ne_fR 13 (by decide) _) (sysReg_ne_fR 13 (by decide) _) (sysReg_ne (by decide))
          have hCapsRt : ∀ cls : Fin 4, c_rt.data.regs (capReg cls) = caps₀ cls := fun cls => by
            rw [hFrRt (capReg cls) (capReg_ne_fR cls _) (capReg_ne_fR cls _) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)),
              hFrQ (capReg cls) (ki_capReg_not_mem_qRegs cls)]; exact hCapsStart cls
          have hKiCapsRt : ∀ k : Fin 5, c_rt.data.regs (kiCapReg E.j k) = caps_ki₀ k := fun k => by
            rw [hFrRt (kiCapReg E.j k) (hKiCapNeStage k).1 (hKiCapNeStage k).2.2.2.2 (kiCapReg_ne_sys E.j k 16 (by decide))]; exact hKiCapsQ k
          obtain ⟨c_gd, hExGd, hGGd, hStepGd, hmemGd, _, htGd, hFrGd⟩ :=
            kiCap5GuardCode_exec (spec := spec_out) (maxTime := maxTime) E.j E.G_geom hFitN1 E.hProgCap5
              kq caps_ki₀ c_rt hpcRt hGRt hKiCapsRt hFitCapsKi hALRt
              (by rw [hAPRt]; clear * - hAP_hi hBankEnd12 hWFPosG; omega)
              (by rw [hmemRt, hAPRt, hALRt, ← hALQEq]; exact hUnpQTrue)
              (by unfold kiPhaseOwnBudget at hTimeStart; omega)
          rw [kiFilterTree_query_bind_inr_inr]
          cases hCapSt : kiCapStep E.nMax caps_ki₀ kq with
          | none =>
              rw [hCapSt] at hStepGd; dsimp only at hStepGd
              have hPGd : E.parentInv st₀ c_gd :=
                E.hParentPres hPStart
                  (fun rg hS => by
                    rw [hFrGd rg (ki_savedAbove_ne_sys hS (by decide) (by decide))
                        (ki_savedAbove_ne_sys hS (by decide) (by decide)) (fun k => kiSavedAbove_succ_ne_kiCapReg E.j k hS),
                      hFrRt rg (ki_savedAbove_ne_sSavePh hS) (ki_savedAbove_ne_hubCaller hS) (ki_savedAbove_ne_sys hS (by decide) (by decide)),
                      hFrQ rg (ki_savedAbove_not_mem_qRegs hS)])
                  (fun _ _ => by rw [hmemGd, hmemRt, hmemQ])
              have hCapsGd : ∀ cls : Fin 4, c_gd.data.regs (capReg cls) = caps₀ cls := fun cls =>
                (hFrGd (capReg cls) (reg_ne_of_val (by kikc_val)) (reg_ne_of_val (by kikc_val)) (fun _ => capReg_ne_fR cls _)).trans (hCapsRt cls)
              rw [hExRt, hExGd, kiFold_pure]
              exact E.hAbort st₀ caps₀ c_gd hGGd hPGd hCapsGd hStepGd (by unfold kiPhaseOwnBudget at hTimeStart; omega)
          | some caps_ki' =>
              rw [hCapSt] at hStepGd; obtain ⟨hpcGd, hKiCapsGd⟩ := hStepGd
              obtain ⟨hQLenLe, hCap0Pos, hCap0Dec, hCapLe⟩ := kiCapStep_le_and_dec hCapSt
              have hFitCapsKi' : ∀ k : Fin 5, Fits w (caps_ki' k) := fun k => by
                have h1 := hFitCapsKi k; have h2 := hCapLe.1 k; unfold Fits at h1 ⊢; omega
              have hQKiSplit : caps_ki₀ 0 * kiGameQueryGlue w E.dfMax E.nMax =
                  caps_ki' 0 * kiGameQueryGlue w E.dfMax E.nMax + kiGameQueryGlue w E.dfMax E.nMax := by
                rw [show caps_ki₀ 0 = caps_ki' 0 + 1 by omega, Nat.add_mul, Nat.one_mul]
              have hAPGd : c_gd.data.regs regAPtr = c_q.data.regs regAPtr := (hFrGd regAPtr (sysReg_ne (by decide)) (sysReg_ne (by decide)) (fun k => (kiCapReg_ne_sys E.j k 10 (by decide)).symm)).trans hAPRt
              have hALGd : c_gd.data.regs regALen = qBits.length + 1 := (hFrGd regALen (sysReg_ne (by decide)) (sysReg_ne (by decide)) (fun k => (kiCapReg_ne_sys E.j k 11 (by decide)).symm)).trans hALRt
              have hAOGd : c_gd.data.regs regAOut = c_q.data.regs regAOut := (hFrGd regAOut (sysReg_ne (by decide)) (sysReg_ne (by decide)) (fun k => (kiCapReg_ne_sys E.j k 12 (by decide)).symm)).trans hAORt
              have hRIGd : c_gd.data.regs regRetIdx = c_q.data.regs regRetIdx := (hFrGd regRetIdx (sysReg_ne (by decide)) (sysReg_ne (by decide)) (fun k => (kiCapReg_ne_sys E.j k 13 (by decide)).symm)).trans hRIRt
              have hPhGd : c_gd.data.regs (sSavePh E.j) = E.phIdx := (hFrGd (sSavePh E.j) (sysReg_ne_fR 16 (by decide) _).symm (sysReg_ne_fR 17 (by decide) _).symm (fun k => (hKiCapNeStage k).1.symm)).trans hPhRt
              have hSlotQ : wordsFor w qBits.length ≤ slotWords := le_trans (wordsFor_mono w hQLenLe) E.hSlotOut
              obtain ⟨c_up, hExBr, hGUp, hpcUp, hSOUp, hSRUp, hSLUp, hOPUp, hOLUp, hRawUnpUp, hUpUnpUp, hMemOUp, _, htUp, hFrUp⟩ :=
                stageRawQBridge_exec (spec := spec_out) (maxTime := maxTime) E.j qBits E.G_geom E.hProgRawBr
                  c_gd hpcGd hGGd hALGd (by rw [hmemGd, hmemRt, hAPGd, hALGd, ← hALQEq]; exact hUnpQTrue)
                  (by rw [hAPGd, hALGd, ← hALQEq]; exact le_trans hAP_hi hBankEnd12)
                  (by have hF := E.hFitTotOut; unfold Fits at hF ⊢; dsimp only [qBits] at hQLenLe ⊢; omega) hSlotQ
                  (by rw [hQKiSplit] at hTimeStart; unfold kiGameQueryGlue at hTimeStart; dsimp only [qBits] at hQLenLe ⊢; omega)
              have hCtrlUp : ∀ rC : Fin (linkRegs rChain r_A),
                  (rC = sFuel1 E.j ∨ rC = sFuel2 E.j ∨ rC = sMode E.j ∨ rC = sBit E.j ∨ rC = sBank E.j) →
                  c_up.data.regs rC = c_start.data.regs rC := fun rC hrC => by
                obtain ⟨n1, n2, n3, n4, nHC⟩ := hCtrlNeStage rC hrC; have nGd := fun k => hKiCapNeCtrl k rC hrC
                rcases hrC with rfl | rfl | rfl | rfl | rfl <;>
                  (dsimp only [sFuel1, sFuel2, sMode, sBit, sBank] at n1 n2 n3 n4 nHC nGd ⊢;
                   rw [hFrUp _ (ki_fR_not_mem_upRegs E.j _ n2 n3 n4), hFrGd _ (sysReg_ne_fR 16 (by decide) _).symm (sysReg_ne_fR 17 (by decide) _).symm nGd,
                     hFrRt _ n1 nHC (sysReg_ne_fR 16 (by decide) _).symm, hFrQ _ (ki_fR_not_mem_qRegs _)])
              have hPUp : E.parentInv st₀ c_up :=
                E.hParentPres hPStart
                  (fun rg hS => by
                    rw [hFrUp rg (ki_savedAbove_not_mem_upRegs hS),
                      hFrGd rg (ki_savedAbove_ne_sys hS (by decide) (by decide)) (ki_savedAbove_ne_sys hS (by decide) (by decide))
                        (fun k => kiSavedAbove_succ_ne_kiCapReg E.j k hS),
                      hFrRt rg (ki_savedAbove_ne_sSavePh hS) (ki_savedAbove_ne_hubCaller hS) (ki_savedAbove_ne_sys hS (by decide) (by decide)),
                      hFrQ rg (ki_savedAbove_not_mem_qRegs hS)])
                  (fun addr hM => by
                    have hRawB : sRawQSlot w slotWords E.j + slotWords ≤ slotBase w slotWords (4 + 3 * (E.j.val + 1)) := by
                      unfold sRawQSlot slotBase; have := Nat.mul_le_mul_right slotWords (show 4 + 3 * E.j.val + 1 ≤ 4 + 3 * (E.j.val + 1) by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
                    have hUpB : upGQSlot w slotWords (E.j.val + 1) + slotWords ≤ slotBase w slotWords (4 + 3 * (E.j.val + 1)) := by
                      unfold upGQSlot slotBase; have := Nat.mul_le_mul_right slotWords (show 3 + 3 * (E.j.val + 1) + 1 ≤ 4 + 3 * (E.j.val + 1) by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
                    have hCR : slotBase w slotWords 2 ≤ sRawQSlot w slotWords E.j := by unfold sRawQSlot slotBase; have := Nat.mul_le_mul_right slotWords (show 2 ≤ 4 + 3 * E.j.val by omega); omega
                    have hCU : slotBase w slotWords 2 ≤ upGQSlot w slotWords (E.j.val + 1) := by unfold upGQSlot slotBase; have := Nat.mul_le_mul_right slotWords (show 2 ≤ 3 + 3 * (E.j.val + 1) by omega); omega
                    rw [hMemOUp addr (by rcases hM with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩; (unfold sRawQSlot slotBase; left; omega); (left; omega); (right; omega))
                      (by rcases hM with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩; (unfold upGQSlot slotBase; left; omega); (left; omega); (right; omega)),
                      hmemGd, hmemRt, hmemQ])
              have hLUp : E.localInv c_up :=
                E.hLocalPres hLStart
                  (fun rg hB => by
                    rw [hFrUp rg (ki_savedBelow_not_mem_upRegs hB),
                      hFrGd rg (isSavedBelow_ne_sys hB (by decide)) (isSavedBelow_ne_sys hB (by decide)) (fun k => isSavedBelow_ne_kiCapReg E.j k hB),
                      hFrRt rg (ki_savedBelow_ne_sSavePh hB) (ki_savedBelow_ne_hubCaller hB) (isSavedBelow_ne_sys hB (by decide)),
                      hFrQ rg (ki_savedBelow_not_mem_qRegs hB)])
                  (fun addr hM => by
                    have hLtS := isSavedMemBelow_not_highSlot (by omega) hM
                    rw [hMemOUp addr
                      (Or.inl (by unfold sRawQSlot; unfold slotBase at hLtS ⊢; have := Nat.mul_le_mul_right slotWords (show 3 + 3 * E.j.val ≤ 4 + 3 * E.j.val by omega); omega))
                      (Or.inl (by unfold upGQSlot; unfold slotBase at hLtS ⊢; have := Nat.mul_le_mul_right slotWords (show 3 + 3 * E.j.val ≤ 3 + 3 * (E.j.val + 1) by omega); omega)),
                      hmemGd, hmemRt, hmemQ])
                  (hCtrlUp _ (Or.inl rfl)) (hCtrlUp _ (Or.inr (Or.inl rfl)))
                  (hCtrlUp _ (Or.inr (Or.inr (Or.inl rfl)))) (hCtrlUp _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
              let bRem := kiPhaseOwnBudget w E.subNumCallers E.dfMax (E.T_act - c₀.time) cRem wRem +
                caps_ki' 0 * kiGameQueryGlue w E.dfMax E.nMax + (24 * E.nMax + 21 * w + 2 * E.dfMax + 60) + E.postReserve
              let pCtx : KiKindPhasePausedCtx r₀ := ⟨c₀, ptr, len, outR, outLen, k, cRem, wRem, caps_ki'⟩
              let contF : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool :=
                fun a => kiFilterTree E.nMax false
                  (let bits := BitCodec.encode (⟨.inr kq, a⟩ : Σ q', (MPrimGA ℓ Pt + keyIndSpec S).Range q')
                   let tNext := c₀.time + 1 + wordsFor w (c₀.data.regs len) + (packBits w bits).length
                   if Fits w bits.length ∧ Fits w (c₀.data.regs outR + (packBits w bits).length) ∧ tNext ≤ E.T_decl then
                     ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_decl (c₀_next a)
                   else pure none)
                  caps_ki' (fun o c' => E.K_tree (ramPhaseToPair o) c')
              have hPausedUp : kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
                  E.nMax w slotWords E.subNumCallers E.dfMax E.phIdx E.T_act E.T_decl E.Q₀ E.Sp₀ E.c_act E.w_act E.qKi₀
                  E.j E.hr₀ E.p₀ E.post₀ E.postReserve E.localInv E.K_tree kq contF bRem pCtx c_up := by
                refine ⟨hk, by rw [List.getElem?_eq_getElem hk, hSite], hp₀, hFits₀, hPreT,
                  hCLe, hWLe, by dsimp only [pCtx]; omega, hQLenLe, hDec, hIcoIn, ?_,
                  (hCtrlUp _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans hBankStart,
                  (hFrUp (sSavePh E.j) (ki_fR_not_mem_upRegs E.j _
                    (reg_ne_of_val (by kikc_val)) (reg_ne_of_val (by kikc_val)) (reg_ne_of_val (by kikc_val)))).trans hPhGd,
                  hSLUp, by rw [hSOUp, hAOGd, hAOQ], by rw [hSRUp, hRIGd, hRIQ],
                  fun k => (hFrUp (kiCapReg E.j k) (ki_fR_not_mem_upRegs E.j _ (hKiCapNeStage k).2.1 (hKiCapNeStage k).2.2.1 (hKiCapNeStage k).2.2.2.1)).trans (hKiCapsGd k),
                  hFitCapsKi', hRawUnpUp,
                  fun idx => by
                    have := idx.isLt
                    rw [hFrUp (fR (emb idx)) (ki_fR_not_mem_upRegs E.j _ (reg_ne_of_val (by dsimp only [emb]; kikc_val)) (reg_ne_of_val (by dsimp only [emb]; kikc_val)) (reg_ne_of_val (by dsimp only [emb]; kikc_val))),
                      hFrGd (fR (emb idx)) (reg_ne_of_val (by kikc_val)) (reg_ne_of_val (by kikc_val)) (fun k => (kiCapReg_ne_embStage E.j hr₀ k idx).symm),
                      hFrRt (fR (emb idx)) (reg_ne_of_val (by dsimp only [emb]; kikc_val)) (reg_ne_of_val (by dsimp only [emb]; kikc_val)) (reg_ne_of_val (by kikc_val))]; exact hRegsQ idx,
                  fun u hu => by
                    rw [hMemOUp _ (Or.inl (by unfold sRawQSlot slotBase; dsimp [bankBase] at hBankEnd12; omega))
                        (Or.inl (by unfold upGQSlot slotBase; dsimp [bankBase] at hBankEnd12; omega)),
                      hmemGd, hmemRt, hmemQ]; exact hMemStart u hu,
                  hLUp, rfl⟩
                intro ans
                have hS : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB (.inr kq) ans.1 :=
                  (shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax) kq ans.1).2 ans.2
                obtain ⟨hFB, _, hTA, hIco, hHAns⟩ := hAns₀ ans.1 hS
                have hCntA := hCnt (.next (c₀_next ans.1)) (hMemAns ans.1 hS); simp only [hp₀, hHdTrue] at hCntA
                have hWA := hWords (.next (c₀_next ans.1)) (hMemAns ans.1 hS); simp only [hp₀, hHdTrue] at hWA
                have hCS := hCondShort ans.1 hS; dsimp only [contF, pCtx] at hCS ⊢
                exact ⟨hTA, hFB, hIco, ⟨fuel, hFitsAns ans.1 hS, ki_ramRunHaltsAt_mono (fun _ _ h => h.2) hHAns,
                  hCanonNext (.next (c₀_next ans.1)) (hMemAns ans.1 hS), hCntA, hWA⟩, by rw [hCS]⟩
              rw [hExRt, hExGd, hExBr]
              change CoupPureQB4 _ E.Rel_final caps₀ _ (E.stepGame kq contF st₀ fun ans st' => kiFold PE.simMPrim E.stepGame E.K_final (contF ans.1) st')
              refine E.hStepGame kq contF st₀ caps₀ bRem pCtx c_up _ hQLenLe hGUp hPUp hPausedUp
                (fun cls => by rw [hFrUp (capReg cls) (ki_capReg_not_mem_upRegs E.j cls),
                  hFrGd (capReg cls) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))
                    (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide)) (fun _ => capReg_ne_fR cls _)]; exact hCapsRt cls)
                hpcUp hOPUp hOLUp hUpUnpUp
                (by rw [hQKiSplit] at hTimeStart; dsimp only [bRem]; unfold kiGameQueryGlue at hTimeStart ⊢; dsimp only [qBits] at hQLenLe htUp ⊢; omega) ?_
              intro ans ansBits st' caps' cRet hPairEnc hAnsBitsLe hGRet hPRet hCapsRet hpcRet
                hALRet hUnpRet _ hAnsLoc hSavedBRet hSavedMBRet hTimeRet
              have hPausedRet := kiKindPhasePaused_ext E.hSlotOut E.hLocalPres hPausedUp hSavedBRet hSavedMBRet
              obtain ⟨c_L', _, hExRet, hFitsN, _, _, _, _, _, _, _, _,
                hG', hP', hL', hCaps', hKiCaps', hBk', hpcDisp, hRegs', hMemBank', hTime', hContEq⟩ :=
                kiKind_ret_step E hPairEnc hAnsBitsLe hGRet hPRet hPausedRet hCapsRet hpcRet hALRet hUnpRet hAnsLoc hTimeRet
              have hS : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB (.inr kq) ans.1 :=
                (shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax) kq ans.1).2 ans.2
              obtain ⟨_, _, _, _, hHAns⟩ := hAns₀ ans.1 hS
              have hCntA := hCnt (.next (c₀_next ans.1)) (hMemAns ans.1 hS); simp only [hp₀, hHdTrue] at hCntA
              have hWA := hWords (.next (c₀_next ans.1)) (hMemAns ans.1 hS); simp only [hp₀, hHdTrue] at hWA
              rw [hExRet, hContEq]
              exact ih hFitsN (hCanonNext (.next (c₀_next ans.1)) (hMemAns ans.1 hS)) hCntA hWA
                hCLe hWLe (by omega) hFitCapsKi' hG' hP' hL' hCaps' hKiCaps' hBk'
                hpcDisp hRegs' hMemBank' hTime' hHAns
      · -- 4. `haltSite`
        obtain ⟨c_ex, hExH, hpcEx, hmemEx, _, htcEx, htEx, hALEx, hAPEx_lo, hAPEx_hi, hUnpEx, hFrEx⟩ := hStubL (by omega)
        have hc₀T_lt : c₀.time < E.T_act := by omega
        have hSW_decl : ramStepWithin (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none E.T_decl E.p₀ c₀ = pure (.halt outBits c₀') :=
          ramStepWithin_pure_mono_ki E.hTLe hSW (by simp)
        have hSimH : ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_decl c₀ = pure (some (outBits, c₀')) := by
          rw [ramExec_step w E.p₀ E.T_decl c₀ (lt_of_lt_of_le hc₀T_lt E.hTLe), hSW_decl]; simp
        have hOutLen : c_ex.data.regs regALen = outBits.length := by rw [hALEx, hts, unpackWords_length hw0]
        have hc₀_data : c₀'.data = c₀.data := by
          unfold ramStepWithin MainSecurity.ramStep at hSW
          have hPre' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ E.T_act := by omega
          simp only [hp₀, MainSecurity.ramInstrPreCost, hPre', ↓reduceIte, hFitH, pure_bind, hPreT] at hSW
          injection hSW with hEq; cases hEq; rfl
        obtain ⟨hGEx, hPEx, hLEx, hCapsEx, hKiCapsEx, hBkEx⟩ := kiKind_inv_step E (hc₀_data ▸ hFits₀)
          hGStart hPStart hLStart hCapsStart hKiCapsStart hBankStart
          (fun u hu => by rw [hmemEx, hc₀_data]; exact hMemStart u hu)
          (fun _ _ => congrFun hmemEx _) (by rw [htcEx]; exact hGStart.hTouched)
          (fun rg _ hAP hAL _ => hFrEx rg (by simp [hAP, hAL]))
        have hRegsEx : ∀ i : Fin r₀, c_ex.data.regs (fR (emb i)) = c₀'.data.regs i := fun i => by
          rw [hc₀_data]; exact (hFrEx (fR (emb i)) (by simp [(sysReg_ne_fR 10 (by decide) _).symm, (sysReg_ne_fR 11 (by decide) _).symm])).trans (hRegsStart i)
        rw [hExH, hSimH, kiFilterTree_pure]
        exact E.hExit outBits ⟨c₀'.data, c₀'.touched⟩ caps_ki₀ st₀ caps₀ c_ex
          (hc₀_data ▸ hFits₀) hPostEnd hGEx hPEx hLEx hCapsEx hKiCapsEx hFitCapsKi hQKiLe
          hBkEx hpcEx ⟨hOutLen, hFitOut⟩ hAPEx_lo (by rw [← hOutLen]; exact hAPEx_hi)
          (by rw [← hOutLen]; exact hUnpEx) hRegsEx
          (fun u hu => by rw [hmemEx, hc₀_data]; exact hMemStart u hu)
          (by unfold kiPhaseOwnBudget at hTimeStart; omega)

/-- Start-of-phase Stage-2 `R_kind` runner (`evalRAMPhase w RAMMacros.none E.p₀ E.T_decl snap bs`),
automatically downgrading `KindChainWithin`'s `2 ^ 20` answer budget to `E.nMax ≤ 2 ^ 20`. -/
theorem kiKindPhase_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {r₀ r_A w slotWords maxTime : ℕ} {σ_ext β : Type}
    (E : KiKindPhaseEnv (S := S) PE (r₀ := r₀) (r_A := r_A) (w := w) (slotWords := slotWords)
      (maxTime := maxTime) (σ_ext := σ_ext) (β := β))
    (hnMax20 : E.nMax ≤ 2 ^ 20)
    {snap : RAMSnapshot r₀} {bs : List Bool} {caps_ki₀ : KiCaps} {st₀ : σ_ext} {caps₀ : Fin 4 → ℕ}
    {c_start : RAMCfg (linkRegs rChain r_A)}
    (hSnapFits : RAMDataFits w snap.data)
    (hHalts : RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_act E.Q₀ E.Sp₀
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20))
      (fun s => ∀ x ∈ s, x < bankSz w) E.post₀ snap bs)
    (hCanon : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w (kiKindQBufOK S) E.p₀ E.T_act
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)) snap bs)
    (hCnt : RAMPhaseMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_act E.c_act
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)) snap bs)
    (hWords : RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_act E.w_act
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)) snap bs)
    (hQKiLe : caps_ki₀ 0 ≤ E.qKi₀) (hFitCapsKi : ∀ k : Fin 5, Fits w (caps_ki₀ k))
    (hGStart : GlobalStateInv w c_start) (hPStart : E.parentInv st₀ c_start) (hLStart : E.localInv c_start)
    (hCapsStart : ∀ cls : Fin 4, c_start.data.regs (capReg cls) = caps₀ cls)
    (hKiCapsStart : ∀ k : Fin 5, c_start.data.regs (kiCapReg E.j k) = caps_ki₀ k)
    (hBankStart : c_start.data.regs (sBank E.j) = stageBank w E.j)
    (hpcStart : c_start.pc = E.unitPC)
    (hRegsStart : ∀ i : Fin r₀, c_start.data.regs (fR (embStage E.j (by have := E.hr₀; omega) i)) = snap.data.regs i)
    (hMemStart : ∀ u < bankSz w, c_start.data.mem (stageBank w E.j + u) =
      (writeWords snap.data.mem 0 (bs.length :: packBits w bs)) u)
    (hTimeStart : c_start.time +
      kiPhaseOwnBudget w E.subNumCallers E.dfMax E.T_act E.c_act E.w_act +
      caps_ki₀ 0 * kiGameQueryGlue w E.dfMax E.nMax + E.postReserve + E.parentReserve st₀ ≤ maxTime) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) E.Rel_final caps₀
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w E.p maxTime c_start))
      (kiFold PE.simMPrim E.stepGame E.K_final
        (kiFilterTree E.nMax false
          (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none E.p₀ E.T_decl snap bs)
          caps_ki₀ E.K_tree) st₀) := by
  have hAnsLe : ∀ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => E.nMax) q ≤
      ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20) q := by
    rintro (_ | _); exact le_rfl; exact hnMax20
  obtain ⟨c₀, hLoad, hH₀⟩ := hHalts
  have hc₀Props : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.data.regs = snap.data.regs ∧
      c₀.data.mem = writeWords snap.data.mem 0 (bs.length :: packBits w bs) := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad
    injection hLoad with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl⟩
  have hEvalEq : evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none E.p₀ E.T_decl snap bs =
      (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w E.p₀ E.T_decl c₀ >>= fun o => pure (ramPhaseToPair o)) := by
    unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only
    exact bind_congr fun o => by cases o <;> rfl
  rw [hEvalEq, kiFilterTree_bind]
  have hKeq : (fun o c' => kiFilterTree E.nMax false (pure (ramPhaseToPair o)) c' E.K_tree) =
      (fun o c' => E.K_tree (ramPhaseToPair o) c') := by funext o c'; exact kiFilterTree_pure ..
  rw [hKeq]
  exact kiKindPhase_exec_from E (ramDataFits_ramLoad hSnapFits hLoad)
    (ramRunHaltsAt_mono_ans_ki hAnsLe hH₀) (ramCanonQueriesWhere_mono_ans_ki hAnsLe (hCanon c₀ hLoad))
    (ramMPrimCountAt_mono_ans_ki hAnsLe (hCnt c₀ hLoad)) (ramMPrimWordsAt_mono_ans_ki hAnsLe (hWords c₀ hLoad))
    le_rfl le_rfl hQKiLe hFitCapsKi hGStart hPStart hLStart hCapsStart hKiCapsStart hBankStart
    (by rw [hc₀Props.1, callOff2_zero, Nat.add_zero]; exact hpcStart)
    (fun i => by rw [hc₀Props.2.2.1]; exact hRegsStart i)
    (fun u hu => by rw [hc₀Props.2.2.2]; exact hMemStart u hu)
    (by rw [hc₀Props.2.1, Nat.sub_zero]; exact hTimeStart)

/-- Cross-program Stage-2 phase resume (`kiKindPhase_resume`): given `kiKindPhasePaused ... pCtx cRet`
at `E.rawBridgePC + 58`, runs `kiKind_ret_step` + `kiKindPhase_exec_from` to resume `cont ans.1`! -/
theorem kiKindPhase_resume {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {r₀ r_A w slotWords maxTime : ℕ} {σ_ext β : Type}
    (E : KiKindPhaseEnv (S := S) PE (r₀ := r₀) (r_A := r_A) (w := w) (slotWords := slotWords)
      (maxTime := maxTime) (σ_ext := σ_ext) (β := β))
    {kq : KeyIndQuery S}
    {cont : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    {bRem : ℕ} {pCtx : KiKindPhasePausedCtx r₀}
    {ans : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => E.nMax) kq a }}
    {ansBits : List Bool} {st₀ : σ_ext} {caps₀ : Fin 4 → ℕ} {cRet : RAMCfg (linkRegs rChain r_A)}
    (hPairEnc : BitCodec.encode (⟨kq, ans.1⟩ : Σ q', (keyIndSpec S).Range q') = BitCodec.encode kq ++ ansBits)
    (hAnsBitsLe : ansBits.length ≤ E.nMax)
    (hGRet : GlobalStateInv w cRet) (hPRet : E.parentInv st₀ cRet)
    (hPaused : kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
      E.nMax w slotWords E.subNumCallers E.dfMax E.phIdx E.T_act E.T_decl E.Q₀ E.Sp₀ E.c_act E.w_act E.qKi₀
      E.j E.hr₀ E.p₀ E.post₀ E.postReserve E.localInv E.K_tree kq cont bRem pCtx cRet)
    (hCapsRet : ∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps₀ cls)
    (hpcRet : cRet.pc = E.rawBridgePC + 58)
    (hALRet : cRet.data.regs regALen = ansBits.length)
    (hUnpRet : unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits)
    (hAnsLoc : cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
      (slotBase w slotWords (4 + 3 * (E.j.val + 1)) ≤ cRet.data.regs regAPtr ∧
        cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w))
    (hTimeRet : cRet.time + bRem + E.parentReserve st₀ ≤ maxTime) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) E.Rel_final caps₀
      (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w E.p maxTime cRet))
      (kiFold PE.simMPrim E.stepGame E.K_final (cont ans.1) st₀) := by
  obtain ⟨c_L', _, hExRet, hFitsN, hHN, hCN, hCntN, hWN, hCLe, hWLe, hQLe, hFitKi,
    hG', hP', hL', hCaps', hKiCaps', hBk', hpcDisp, hRegs', hMemBank', hTime', hContEq⟩ :=
    kiKind_ret_step E hPairEnc hAnsBitsLe hGRet hPRet hPaused hCapsRet hpcRet hALRet hUnpRet hAnsLoc hTimeRet
  rw [hExRet, hContEq]
  exact kiKindPhase_exec_from E hFitsN hHN hCN hCntN hWN hCLe hWLe hQLe hFitKi hG' hP' hL'
    hCaps' hKiCaps' hBk' hpcDisp hRegs' hMemBank' hTime'

end KindPhaseExec

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKindCore
