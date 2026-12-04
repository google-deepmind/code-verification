/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.TransducerLink1 -- proof-setup: allow-public-import Link1Params, ModeSpec, FallbackSpec
import Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec
import Computational.Proofs.WordRAM.Link.AutoLinkNativeTactics

/-!
# Native Word-RAM Transducer Composition & 2-Stage Collapse (`TransducerCompose`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `Session` imports). Parametric in a
primitive oracle `Prim : OracleSpec ιP` so the same combinators serve Lemma 2
(`Prim = sessPrimSpec ℓ Pt`) and Lemma 3 / Main CLI (`Prim = MPrimGA ℓ Pt`):

1. **`wordShiftLeft1Code` (§1)**: word-level 1-bit left-shift gadget (`26` instructions,
   `≤ 11 * (srcLen / w) + 16` steps, `0` `.query`s) writing `packBits w (tagBit :: bs)` to a
   disjoint buffer `dstBase` with exact zero-padded last word.
2. **Bank-`0` 1-to-1 phase embedding & input adapters (`constInTransducer`,
   `prependInTransducer`, §2)**: embeds an arbitrary `RAMProgram r_R` 1-to-1 at bank `0` with
   zero `.load`/`.store` expansion (`≤ 2×` `ramProgramBits`), and adapts static / prefix inputs
   (`In = BitVec 256 → Unit` and `In = α × β → β`).
3. **`collapseTwoStage` (§3)**: collapses any `TwoStageRAMTransducer` at `x₂ = ()` (`cIn₂.encode () = []`)
   into a 1-stage `OracleRAMTransducer` over persistent stage register `fA 0` and scratch area
   `≥ S_R` using `wordShiftRight1Code`, with linear `descBits` (`≤ 4 * R.descBits + O(w)`) and
   `eqOnAnsAt` kernel agreement against `eval1Kernel >>= eval2Kernel` whenever `oa` makes `≤ qF`
   game queries.
4. **Single-relocation transducer composition (`composePrimAdv`, `composePrimCoin`, §4)** &
   **one-shot native linkers (§5)**: added next in this module.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Link.TransducerCompose

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec Fits RAMBinOp RAMCond RAMInstr RAMData RAMCfg
  RAMStep RAMMacros RAMProgram RAMSnapshot WireCodec GameWireCodec TransducerWireSpec
  TwoStageWireSpec OracleRAMTransducer TwoStageRAMTransducer RAMTransducerMid stepFuel
  natToBits bitsToNat natFieldBits ramInstrBits ramProgramBits wordsFor packBits wordBits
  unpackWords writeWords ramStep ramInstrPreCost ramStepWithin ramRunWithin ramLoad ramRunPhase
  evalRAMPhase runRAMHandleLoop runRAMStage1Loop evalOracleRAM capQ
  ShortAnsAt ShortAns specAnsAt restrictAnsAt supportAnsAt eqOnAnsAt eqOnAnsLe AllQueriesFit
  ramQueryPreOK ramRunHaltsAt RAMPhaseHaltsStepAt
  ramCanonQueriesWhere ramCanonQueriesAt RAMPhaseCanonQueriesWhere RAMPhaseCanonQueriesAt
  RAMComputesWithinCanonWhere GameAdvRAMWithinAt TargetRAMWithin decodeOrDefault
  ramLinkFactor linkOverhead ansBudgetSum)
open Computational.Proofs.MainSecurity.BitCodecProofs (bitsToNat_lt_two_pow)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ramExec ramExec_step
  ramExec_det_next ramExec_det_halt ramRunWithin_eq_ramExec ramRunPhase_eq_ramExec
  ramRunWithin_mono isQueryBoundP_mono_nat natFieldBits_le_of_lt_pow natFieldBits_mono
  liftPred binTreeAux binTreeAux_length_le binTreeAux_exec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (linkRegs sysReg sysReg_ne fR fA fR_ne_fA
  sysReg_ne_fR sysReg_ne_fA fR_injective fA_injective regZero regOne regW regBank regBankSz
  regStage regCap0 regCap1 regCap2 regCap3 capReg regAPtr regALen regAOut regRetIdx
  regOutPtr regOutLen regTmp1 regTmp2 regTmp3 regCur regSrcB regPaused
  exec_const exec_copy exec_bin exec_load exec_store exec_jump exec_branch_eq_true
  exec_branch_eq_false exec_branch_lt_true exec_branch_lt_false
  packBits_nil packBits_length packBits_getElem writeWords_nil writeWords_in
  writeWords_cons writeWords_out unpackWords_length unpackWords_getElem unpackWords_congr
  wordsFor_zero wordsFor_mono wordsFor_le_self wordsFor_succ wordsFor_gt_div_of_lt
  copyWordsMem copyWordsCode copyWordsCode_length CopyWordsRegs copyWordsCode_exec
  streamAppendCode streamAppendCode_length StreamAppendRegs streamAppendCode_exec
  ramLoadAtBankCode ramLoadAtBankCode_length ramLoadAtBankCode_exec
  concatPackToACode concatPackToACode_length concatPackToACode_exec
  CapMode modeNumClasses ModeSpec modeSpec_one modeSpec_twoSum clsPredOne clsPredTwoSum
  leafBitTag leafOff capLeafCode queryDispatchLen queryDispatchCode queryDispatchCode_length
  queryDispatch_tree_exec
  and_one_eq_zero_iff fits_min_two_pow_sub_one natFieldBits_min_two_pow_sub_one_le
  constBootHeader constBootHeader_length constBootHeader_exec ConstBootInv bootPrefixOK_const
  boot_step_pc_const ValidCapTarget CapInertInstr DEntry
  WellFormedDispatchProg WellFormedCapProg isQueryBoundP_evalOracleRAM_of_wellFormed
  isProtectedCapReg not_isProtectedCapReg_fR not_isProtectedCapReg_fA not_isProtectedCapReg_sys
  capReg_ne_fR capReg_ne_fA capReg_ne_sys
  RAMDataFits ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStep packBits_mem_lt
  ShortAnsNonemptyAt ramRunHaltsAt_of_supportAnsAt
  unpackWords_bank_eq writeWords_bank_eq ramInstrBits_ge_six natFieldBits_pos_two)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (AllQueriesFitShortAt
  allQueriesFitShortAt_of_allQueriesFit
  eqOnAnsAt_pure_left eqOnAnsAt_queryBind_inl_left eqOnAnsAt_queryBind_inr_left
  capQ_eq_self mapCond advQuerySitesAux advHaltSitesAux compileAdvBodyAux
  compileAdvBodyAux_length compileAdvBodyAux_getElem compileAdvBodyAux_end
  compileQueryStub compileQueryStubsAux compileQueryStubsAux_length
  compileHaltStub compileHaltStubs compileHaltStubs_length
  exec_advQueryStub exec_advHaltStub pc_lt_length_of_ramRunHaltsAt
  wordShiftRight1Code wordShiftRight1Code_length wordShiftRight1Code_progAllowed
  wordShiftRight1Code_exec InstrAllowed ProgAllowed progAllowed_nil progAllowed_cons
  progAllowed_append ProgAt.instrAllowed_of_range binTreeAux_progAllowed
  CoupPure CoupPure.pure CoupPure.refl CoupPure.of_eq CoupPure.eq CoupPure.mono CoupPure.map
  CoupPure.bind CoupPure.query_inl
  AdvStepOutcomeAt adv_step_classify_at
  advDispFuel le_two_pow_advDispFuel advDispFuel_le_of_lt_pow
  compileAdvUnit advDispBasePC compileAdvUnit_length_le compileAdvUnit_progAllowed
  writeConstWordsCode writeConstWordsCode_length writeConstWordsCode_progAllowed
  writeConstWordsCode_exec unpackWords_writeWords_packBits
  capInertInstr_of_instrAllowed streamAppendCode_progAllowed np_ramRunHaltsAt_iff)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (FallbackSpec Link1Params
  supportHonest specHonest restrictHonest)
open Computational.Proofs.WordRAM.Link.AutoLinkNativeRamExec (ramExec_straight
  ramExec_straight_jump straightData straightTouched straightData_regs_of_not_mem
  straightData_mem_of_no_store)

private theorem writeWords_append_singleton (m : ℕ → ℕ) (dst : ℕ) (xs : List ℕ) (v : ℕ) :
    Function.update (writeWords m dst xs) (dst + xs.length) v = writeWords m dst (xs ++ [v]) := by
  funext x
  by_cases hx : x = dst + xs.length
  · subst hx; rw [Function.update_self, writeWords_in m dst _ xs.length (by simp), List.getElem_append_right le_rfl]; simp
  · rw [Function.update_of_ne hx]
    by_cases hin : dst ≤ x ∧ x < dst + xs.length
    · obtain ⟨j, rfl⟩ : ∃ j, x = dst + j := ⟨x - dst, by omega⟩
      have hj : j < xs.length := by omega
      rw [writeWords_in m dst _ j hj, writeWords_in m dst _ j (by simp; omega), List.getElem_append_left hj]
    · rw [writeWords_out m dst _ x (by omega), writeWords_out m dst _ x (by simp; omega)]

local macro "tc_upd" : tactic =>
  `(tactic| (
    try dsimp only [straightData, straightTouched, RAMData.set, RAMBinOp.eval]
    repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (sysReg_ne (by decide))])))

local macro "tc_upd_at" h:ident : tactic =>
  `(tactic| (
    try dsimp only [straightData, straightTouched, RAMData.set, RAMBinOp.eval] at $h:ident
    repeat (first | rw [Function.update_self] at $h:ident | rw [Function.update_of_ne (sysReg_ne (by decide))] at $h:ident)))

/-! ## §1. Word-level 1-bit left-shift gadget (`wordShiftLeft1Code`) -/

section WordShiftLeft1

private theorem bitsToNat_ofFn_testBit :
    ∀ (m v : ℕ), bitsToNat (List.ofFn fun j : Fin m => v.testBit j.val) = v % 2 ^ m
  | 0, v => by simp [bitsToNat, Nat.mod_one]
  | m + 1, v => by
      rw [List.ofFn_succ, bitsToNat, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
      have ih : bitsToNat (List.ofFn fun j : Fin m => (v / 2).testBit j.val) = (v / 2) % 2 ^ m :=
        bitsToNat_ofFn_testBit m (v / 2)
      have hfn : (List.ofFn fun i : Fin m => v.testBit i.succ.val) =
          (List.ofFn fun j : Fin m => (v / 2).testBit j.val) := by
        refine List.ext_getElem (by simp) fun j h1 h2 => ?_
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

private theorem and_sub_one_eq_mod (v m : ℕ) :
    v &&& (2 ^ m - 1) = v % 2 ^ m :=
  Nat.and_two_pow_sub_one_eq_mod v m

private theorem shift1_or_carry_eq (lo carry : ℕ) (b : Bool)
    (hc : carry = if b then 1 else 0) :
    (lo <<< 1) ||| carry = (if b then 1 else 0) + 2 * lo := by
  subst hc
  cases b
  · simp [Nat.shiftLeft_eq, Nat.mul_comm]
  · simp only [↓reduceIte]
    have h := Nat.shiftLeft_add_eq_or_of_lt (a := lo) (b := 1) (by decide : 1 < 2 ^ 1)
    rw [← h, Nat.shiftLeft_eq, Nat.pow_one]
    omega

private theorem div_two_pow_pred_eq_msb {w v : ℕ} (hw : 1 ≤ w) (hv : v < 2 ^ w) :
    v / 2 ^ (w - 1) = if v.testBit (w - 1) then 1 else 0 := by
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

/-- `k`-th packed word (`0 ≤ k ≤ srcLen / w`) of `packBits w (tagBit :: unpackWords w m0 srcBase srcLen)`:
equals `((packBits w (tagBit :: bs))[k])`. -/
@[expose] def shiftLeftWordAt (w : ℕ) (m0 : ℕ → ℕ) (srcBase srcLen : ℕ) (tagBit : Bool) (k : ℕ) : ℕ :=
  let bs := unpackWords w m0 srcBase srcLen
  bitsToNat (((tagBit :: bs).drop (k * w)).take w)

private theorem packBits_cons_eq_ofFn {w : ℕ} (hw : 1 ≤ w) (m0 : ℕ → ℕ) (srcBase srcLen : ℕ)
    (tagBit : Bool) :
    packBits w (tagBit :: unpackWords w m0 srcBase srcLen) =
      List.ofFn fun k : Fin (srcLen / w + 1) =>
        shiftLeftWordAt w m0 srcBase srcLen tagBit k.val := by
  have hw0 : 0 < w := by omega
  let bs := unpackWords w m0 srcBase srcLen
  have hbs : bs.length = srcLen := unpackWords_length hw0 m0 srcBase srcLen
  have hlen : (packBits w (tagBit :: bs)).length = srcLen / w + 1 := by
    rw [packBits_length hw0, List.length_cons, hbs, wordsFor_succ hw0]
  refine List.ext_getElem (by rw [hlen, List.length_ofFn]) fun k h1 h2 => ?_
  rw [packBits_getElem (tagBit :: bs) k h1, List.getElem_ofFn]
  rfl

private theorem shiftLeftWordAt_full {w : ℕ} (hw : 2 ≤ w) (m0 : ℕ → ℕ) (srcBase srcLen : ℕ)
    (tagBit : Bool) {k : ℕ} (hk : k < srcLen / w) :
    let cBit : Bool := if k = 0 then tagBit else (m0 (srcBase + (k - 1))).testBit (w - 1)
    let v := m0 (srcBase + k)
    shiftLeftWordAt w m0 srcBase srcLen tagBit k =
      (((v &&& (2 ^ (w - 1) - 1)) <<< 1) ||| (if cBit then 1 else 0)) := by
  dsimp only
  have hw0 : 0 < w := by omega
  let bs := unpackWords w m0 srcBase srcLen
  have hbs : bs.length = srcLen := unpackWords_length hw0 m0 srcBase srcLen
  let cBit : Bool := if k = 0 then tagBit else (m0 (srcBase + (k - 1))).testBit (w - 1)
  have hkw_le : k * w + w ≤ srcLen := by
    have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at this
    have hle := Nat.div_mul_le_self srcLen w
    omega
  have hslice : ((tagBit :: bs).drop (k * w)).take w =
      cBit :: List.ofFn (fun j : Fin (w - 1) => (m0 (srcBase + k)).testBit j.val) := by
    have hlenL : (((tagBit :: bs).drop (k * w)).take w).length = w := by
      rw [List.length_take, List.length_drop, List.length_cons, hbs]
      omega
    have hlenR : (cBit :: List.ofFn (fun j : Fin (w - 1) => (m0 (srcBase + k)).testBit j.val)).length = w := by
      simp; omega
    refine List.ext_getElem (hlenL.trans hlenR.symm) fun i hi1 hi2 => ?_
    rw [List.getElem_take, List.getElem_drop]
    cases i with
    | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        cases k with
        | zero => simp [cBit]
        | succ k' =>
            have hidx : k' * w + (w - 1) < srcLen := by
              rw [Nat.succ_mul] at hkw_le; omega
            have hpos : (k' + 1) * w = (k' * w + (w - 1)) + 1 := by
              rw [Nat.succ_mul]; omega
            simp only [hpos, List.getElem_cons_succ, cBit, Nat.succ_ne_zero, ↓reduceIte,
              Nat.add_sub_cancel]
            have hget := unpackWords_getElem hw0 m0 srcBase srcLen (k' * w + (w - 1)) hidx
            have hdiv : (k' * w + (w - 1)) / w = k' := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega),
                Nat.zero_add]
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
  change bitsToNat (((tagBit :: bs).drop (k * w)).take w) = _
  rw [hslice, bitsToNat, bitsToNat_ofFn_testBit, ← and_sub_one_eq_mod,
    shift1_or_carry_eq _ _ cBit rfl]

private theorem shiftLeftWordAt_tail {w : ℕ} (hw : 2 ≤ w) (m0 : ℕ → ℕ) (srcBase srcLen : ℕ)
    (tagBit : Bool) :
    let q := srcLen / w
    let rem := srcLen % w
    let cBit : Bool := if q = 0 then tagBit else (m0 (srcBase + (q - 1))).testBit (w - 1)
    shiftLeftWordAt w m0 srcBase srcLen tagBit q =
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
  let cBit : Bool := if q = 0 then tagBit else (m0 (srcBase + (q - 1))).testBit (w - 1)
  have hslice : ((tagBit :: bs).drop (q * w)).take w =
      cBit :: List.ofFn (fun j : Fin rem => (m0 (srcBase + q)).testBit j.val) := by
    have hlen_drop : ((tagBit :: bs).drop (q * w)).length = rem + 1 := by
      rw [List.length_drop, List.length_cons, hbs, Nat.mul_comm q w]; omega
    rw [List.take_of_length_le (by rw [hlen_drop]; omega)]
    have hlenR : (cBit :: List.ofFn (fun j : Fin rem => (m0 (srcBase + q)).testBit j.val)).length =
        rem + 1 := by simp
    refine List.ext_getElem (hlen_drop.trans hlenR.symm) fun i hi1 hi2 => ?_
    rw [List.getElem_drop]
    cases i with
    | zero =>
        simp only [Nat.add_zero]
        cases hq : srcLen / w with
        | zero => simp [cBit, q, hq]
        | succ k' =>
            have hidx : k' * w + (w - 1) < srcLen := by
              dsimp [q] at hdm; rw [hq, Nat.mul_succ] at hdm; rw [Nat.mul_comm]; omega
            have hpos : (k' + 1) * w = (k' * w + (w - 1)) + 1 := by
              rw [Nat.succ_mul]; omega
            simp only [q, hq, hpos, List.getElem_cons_succ, List.getElem_cons_zero, cBit,
              Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have hget := unpackWords_getElem hw0 m0 srcBase srcLen (k' * w + (w - 1)) hidx
            have hdiv : (k' * w + (w - 1)) / w = k' := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega),
                Nat.zero_add]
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
  change bitsToNat (((tagBit :: bs).drop (q * w)).take w) = _
  rw [hslice, bitsToNat, bitsToNat_ofFn_testBit]
  by_cases hr0 : srcLen % w = 0
  · have hrem0 : rem = 0 := hr0
    simp [hrem0, hr0, cBit, q, Nat.mod_one]
  · have hrem0 : rem ≠ 0 := hr0
    simp only [hr0, ↓reduceIte]
    change (if cBit then 1 else 0) + 2 * (m0 (srcBase + q) % 2 ^ rem) =
      ((m0 (srcBase + q) &&& (2 ^ rem - 1)) <<< 1) ||| (if cBit then 1 else 0)
    rw [← and_sub_one_eq_mod, shift1_or_carry_eq _ _ cBit rfl]

/-- Word-level 1-bit left-shift gadget (`26` instructions, `≤ 11 * (srcLen / w) + 16` steps):
reads `srcLen := regs regOutLen` bits from `srcBase := regs regOutPtr`, prepends `tagBit` from
`regs regPaused` (`if tagBit then 1 else 0`), and writes `packBits w (tagBit :: bs)` into
`dstBase := regs regStage`, leaving `srcLen + 1` in `regSrcB` and `dstBase` in `regStage`. -/
@[expose] def wordShiftLeft1Code {r_R r_A : ℕ} (basePC : ℕ) :
    RAMProgram (linkRegs r_R r_A) :=
  [ .bin .sub regTmp3 regW regOne,
    .bin .shiftLeft regTmp3 regOne regTmp3,
    .bin .div regSrcB regOutLen regW,
    .bin .add regSrcB regOutPtr regSrcB,
    .copy regCur regStage,
    -- Loop at `basePC + 5 .. basePC + 15` (11 instructions)
    .branch (.eq regOutPtr regSrcB) (basePC + 16),
    .load regTmp1 regOutPtr,
    .bin .sub regTmp2 regTmp3 regOne,
    .bin .and regTmp2 regTmp1 regTmp2,
    .bin .shiftLeft regTmp2 regTmp2 regOne,
    .bin .or regTmp2 regTmp2 regPaused,
    .store regCur regTmp2,
    .bin .div regPaused regTmp1 regTmp3,
    .bin .add regOutPtr regOutPtr regOne,
    .bin .add regCur regCur regOne,
    .jump (basePC + 5),
    -- Tail at `basePC + 16 .. basePC + 25` (10 instructions)
    .bin .mod regTmp2 regOutLen regW,
    .branch (.eq regTmp2 regZero) (basePC + 24),
    .load regTmp1 regOutPtr,
    .bin .shiftLeft regTmp2 regOne regTmp2,
    .bin .sub regTmp2 regTmp2 regOne,
    .bin .and regTmp1 regTmp1 regTmp2,
    .bin .shiftLeft regTmp1 regTmp1 regOne,
    .bin .or regPaused regTmp1 regPaused,
    .store regCur regPaused,
    .bin .add regSrcB regOutLen regOne ]

@[simp] theorem wordShiftLeft1Code_length {r_R r_A : ℕ} (basePC : ℕ) :
    (wordShiftLeft1Code (r_R := r_R) (r_A := r_A) basePC).length = 26 := rfl

theorem wordShiftLeft1Code_progAllowed {r_R r_A : ℕ} {tgtOK : ℕ → Prop} (basePC : ℕ)
    (h5 : tgtOK (basePC + 5)) (h16 : tgtOK (basePC + 16)) (h24 : tgtOK (basePC + 24)) :
    ProgAllowed (fun x : Fin (linkRegs r_R r_A) => !isProtectedCapReg x) tgtOK
      (wordShiftLeft1Code basePC) := by
  have okS : ∀ {k : ℕ} {hk : k < 22},
      k ≠ 0 → k ≠ 1 → k ≠ 6 → k ≠ 7 → k ≠ 8 → k ≠ 9 →
      (!isProtectedCapReg (sysReg (r_R := r_R) (r_A := r_A) k hk)) = true :=
    fun h0 h1 h6 h7 h8 h9 => by rw [not_isProtectedCapReg_sys h0 h1 h6 h7 h8 h9]; rfl
  have r14 : (!isProtectedCapReg (regOutPtr (r_R := r_R) (r_A := r_A))) = true :=
    okS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r16 : (!isProtectedCapReg (regTmp1   (r_R := r_R) (r_A := r_A))) = true :=
    okS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r17 : (!isProtectedCapReg (regTmp2   (r_R := r_R) (r_A := r_A))) = true :=
    okS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r18 : (!isProtectedCapReg (regTmp3   (r_R := r_R) (r_A := r_A))) = true :=
    okS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r19 : (!isProtectedCapReg (regCur    (r_R := r_R) (r_A := r_A))) = true :=
    okS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r20 : (!isProtectedCapReg (regSrcB   (r_R := r_R) (r_A := r_A))) = true :=
    okS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r21 : (!isProtectedCapReg (regPaused (r_R := r_R) (r_A := r_A))) = true :=
    okS (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp [wordShiftLeft1Code, InstrAllowed, r14, r16, r17, r18, r19, r20, r21, h5, h16, h24]

private theorem wordShiftLeft1Code_loop {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)} {basePC : ℕ}
    (hw : 2 ≤ w)
    (hProg : ProgAt p basePC (wordShiftLeft1Code basePC))
    (m0 : ℕ → ℕ) (srcBase srcLen dstBase : ℕ) (tagBit : Bool) (t0 : Finset ℕ)
    (hDisj : srcBase + wordsFor w srcLen ≤ dstBase ∨
      dstBase + (srcLen / w + 1) ≤ srcBase)
    (hWordsFit : ∀ j < wordsFor w srcLen, m0 (srcBase + j) < 2 ^ w)
    (hFitSrcEnd : Fits w (srcBase + wordsFor w srcLen))
    (hFitDstEnd : Fits w (dstBase + (srcLen / w + 1))) :
    let q := srcLen / w
    ∀ (rem k : ℕ) (c : RAMCfg (linkRegs r_R r_A)),
      k + rem = q →
      c.pc = basePC + 5 →
      c.data.regs regOne = 1 →
      c.data.regs regTmp3 = 2 ^ (w - 1) →
      c.data.regs regSrcB = srcBase + q →
      c.data.regs regOutPtr = srcBase + k →
      c.data.regs regCur = dstBase + k →
      c.data.regs regPaused =
        (if (if k = 0 then tagBit else (m0 (srcBase + (k - 1))).testBit (w - 1)) then 1 else 0) →
      c.data.mem = writeWords m0 dstBase
        ((List.range k).map (shiftLeftWordAt w m0 srcBase srcLen tagBit)) →
      c.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
        Finset.Ico dstBase (dstBase + (q + 1)) →
      c.time + (11 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg (linkRegs r_R r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 16 ∧
        c'.data.regs regOutPtr = srcBase + q ∧
        c'.data.regs regCur = dstBase + q ∧
        c'.data.regs regPaused =
          (if (if q = 0 then tagBit else (m0 (srcBase + (q - 1))).testBit (w - 1)) then 1 else 0) ∧
        c'.data.mem = writeWords m0 dstBase
          ((List.range q).map (shiftLeftWordAt w m0 srcBase srcLen tagBit)) ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
          Finset.Ico dstBase (dstBase + (q + 1)) ∧
        c'.time ≤ c.time + (11 * rem + 1) ∧
        ∀ rg : Fin (linkRegs r_R r_A),
          rg ∉ [regOutPtr, regCur, regPaused, regTmp1, regTmp2] →
          c'.data.regs rg = c.data.regs rg := by
  intro q
  have hw0 : 0 < w := by omega
  have hp5 : p[basePC + 5]? = some (.branch (.eq regOutPtr regSrcB) (basePC + 16)) := hProg 5 (by simp)
  let body : RAMProgram (linkRegs r_R r_A) :=
    [ .load regTmp1 regOutPtr, .bin .sub regTmp2 regTmp3 regOne, .bin .and regTmp2 regTmp1 regTmp2,
      .bin .shiftLeft regTmp2 regTmp2 regOne, .bin .or regTmp2 regTmp2 regPaused, .store regCur regTmp2,
      .bin .div regPaused regTmp1 regTmp3, .bin .add regOutPtr regOutPtr regOne, .bin .add regCur regCur regOne ]
  have hPBody : ProgAt p (basePC + 6) (body ++ [RAMInstr.jump (basePC + 5)]) := fun j hj => by
    have hL : (body ++ [RAMInstr.jump (basePC + 5)]).length = 10 := rfl
    rw [hL] at hj
    have h := hProg (6 + j) (by rw [wordShiftLeft1Code_length]; omega)
    rw [show basePC + (6 + j) = basePC + 6 + j by omega] at h
    rw [h]; congr 1
    interval_cases j <;> rfl
  intro rem
  induction rem with
  | zero =>
      intro k c hkrem hpc _ _ hSB hOP hCur hCarry hMem hTc hTime
      have hk : k = q := by omega
      subst hk
      let c₁ := RAMCfg.mk (basePC + 16) c.data (c.time + 1) c.queries c.touched
      exact ⟨c₁, exec_branch_eq_true c (by rw [hpc]; exact hp5) (by rw [hOP, hSB]) (by omega),
        rfl, hOP, hCur, hCarry, hMem, rfl, hTc, by dsimp [c₁]; omega, fun _ _ => rfl⟩
  | succ rem' ih =>
      intro k c hkrem hpc hOne hT3 hSB hOP hCur hCarry hMem hTc hTime
      have hk_lt : k < srcLen / w := by dsimp [q] at hkrem; omega
      have hkw_lt : k * w < srcLen := by
        have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hk_lt); rw [Nat.succ_mul] at this
        have hle := Nat.div_mul_le_self srcLen w; omega
      have hk_wf : k < wordsFor w srcLen := by
        have h1 := wordsFor_gt_div_of_lt hw0 hkw_lt; have hdiv : (k * w) / w = k := Nat.mul_div_cancel k hw0; omega
      let v := m0 (srcBase + k)
      have hv_lt : v < 2 ^ w := hWordsFit k hk_wf
      have hReadSrc : c.data.mem (srcBase + k) = v := by
        rw [hMem, writeWords_out]; rw [List.length_map, List.length_range]; rcases hDisj with hd | hd <;> [left; right] <;> omega
      have hpow_lt : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
      let mask := 2 ^ (w - 1) - 1
      have hFitMask : Fits w mask := by unfold Fits; omega
      let lo := v &&& mask
      have hlo_lt : lo < 2 ^ (w - 1) := by dsimp [lo, mask]; rw [and_sub_one_eq_mod]; exact Nat.mod_lt v (by positivity)
      let lo2 := lo <<< 1
      have hpow2 : 2 ^ w = 2 * 2 ^ (w - 1) := by conv_lhs => rw [show w = (w - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hFitLo2 : Fits w lo2 := by unfold Fits; dsimp [lo2]; rw [Nat.shiftLeft_eq, Nat.pow_one]; omega
      let cBit : Bool := if k = 0 then tagBit else (m0 (srcBase + (k - 1))).testBit (w - 1)
      let outW := lo2 ||| (if cBit then 1 else 0)
      have houtW_eq : outW = shiftLeftWordAt w m0 srcBase srcLen tagBit k := (shiftLeftWordAt_full hw m0 srcBase srcLen tagBit hk_lt).symm
      have hFitOutW : Fits w outW := by rw [houtW_eq]; exact lt_of_lt_of_le (bitsToNat_lt_two_pow _) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
      let nextCarry := v / 2 ^ (w - 1)
      have hnextCarry_eq : nextCarry = if v.testBit (w - 1) then 1 else 0 := div_two_pow_pred_eq_msb (by omega) hv_lt
      have hFitNextCarry : Fits w nextCarry := by unfold Fits; rw [hnextCarry_eq]; split <;> [exact Nat.one_lt_two_pow (by omega); exact Nat.two_pow_pos w]
      have hFitSrc1 : Fits w (srcBase + k + 1) := by unfold Fits at hFitSrcEnd ⊢; omega
      have hFitDst1 : Fits w (dstBase + k + 1) := by unfold Fits at hFitDstEnd ⊢; omega
      let c₁ := RAMCfg.mk (basePC + 6) c.data (c.time + 1) c.queries c.touched
      have hs1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
        simpa [c₁, hpc] using exec_branch_eq_false (spec := spec) c (by rw [hpc]; exact hp5) (by rw [hOP, hSB]; omega) (by omega)
      have hsBody := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := body) hPBody (c := c₁) rfl
        ⟨by dsimp [c₁, body]; tc_upd; rw [hT3, hOne]; exact hFitMask,
         by dsimp [c₁, body]; tc_upd; rw [hOP, hReadSrc, hT3, hOne]; exact lt_trans hlo_lt hpow_lt,
         by dsimp [c₁, body]; tc_upd; rw [hOP, hReadSrc, hT3, hOne]; exact hFitLo2,
         by dsimp [c₁, body]; tc_upd; rw [hOP, hReadSrc, hT3, hOne, hCarry]; exact hFitOutW,
         by dsimp [c₁, body]; tc_upd; rw [hOP, hReadSrc, hT3]; exact hFitNextCarry,
         by dsimp [c₁, body]; tc_upd; rw [hOP, hOne]; exact hFitSrc1,
         by dsimp [c₁, body]; tc_upd; rw [hCur, hOne]; exact hFitDst1, trivial⟩ (by dsimp [c₁, body]; omega)
      let c₁₁ : RAMCfg (linkRegs r_R r_A) :=
        ⟨basePC + 5, straightData body c₁.data, c₁.time + body.length + 1, c₁.queries, straightTouched body c₁.data c₁.touched⟩
      have hFr11 : ∀ rg : Fin (linkRegs r_R r_A), rg ∉ [regOutPtr, regCur, regPaused, regTmp1, regTmp2] → c₁₁.data.regs rg = c.data.regs rg :=
        fun rg hrg => straightData_regs_of_not_mem body c₁.data rg (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          dsimp [body, AutoLinkNativeRamExec.straightWrittenRegs]; simp [hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.1, hrg.2.2.2.2])
      have hMem11 : c₁₁.data.mem = writeWords m0 dstBase ((List.range (k + 1)).map (shiftLeftWordAt w m0 srcBase srcLen tagBit)) := by
        dsimp [c₁₁, c₁, body]; tc_upd; rw [hCur, hOP, hReadSrc, hT3, hOne, hCarry, hMem]
        change Function.update (writeWords m0 dstBase _) (dstBase + k) outW = _
        rw [houtW_eq, List.range_succ, List.map_append, List.map_singleton]
        simpa [List.length_map, List.length_range] using writeWords_append_singleton m0 dstBase ((List.range k).map (shiftLeftWordAt w m0 srcBase srcLen tagBit)) (shiftLeftWordAt w m0 srcBase srcLen tagBit k)
      have hTc11 : c₁₁.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪ Finset.Ico dstBase (dstBase + (q + 1)) := fun x hx => by
        dsimp [c₁₁, c₁, body] at hx; tc_upd_at hx; rw [hCur, hOP] at hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
        · exact hTc hx
      obtain ⟨c', hc', hpc', hOP', hCur', hCarry', hMem', hq', hTc', ht', hFr'⟩ :=
        ih (k + 1) c₁₁ (by omega) rfl
          ((hFr11 regOne (by simp [sysReg, Fin.ext_iff])).trans hOne)
          ((hFr11 regTmp3 (by simp [sysReg, Fin.ext_iff])).trans hT3)
          ((hFr11 regSrcB (by simp [sysReg, Fin.ext_iff])).trans hSB)
          (by dsimp [c₁₁, c₁, body]; tc_upd; rw [hOP, hOne, Nat.add_assoc])
          (by dsimp [c₁₁, c₁, body]; tc_upd; rw [hCur, hOne, Nat.add_assoc])
          (by dsimp [c₁₁, c₁, body]; tc_upd; rw [hOP, hReadSrc, hT3]; change nextCarry = _; rw [hnextCarry_eq]; simp [v]; rfl)
          hMem11 hTc11 (by dsimp [c₁₁, c₁, body]; omega)
      exact ⟨c', hs1.trans (hsBody.trans hc'), hpc', hOP', hCur', hCarry', hMem', hq', hTc',
        by dsimp [c₁₁, c₁, body] at ht'; omega, fun rg hrg => (hFr' rg hrg).trans (hFr11 rg hrg)⟩

/-- **Complete execution spec of `wordShiftLeft1Code`**: writes `packBits w (tagBit :: bs)` into
`dstBase := regs regStage` in `≤ 11 * (srcLen / w) + 16` steps, leaving `srcLen + 1` in `regSrcB`
and `dstBase` in `regStage`. -/
theorem wordShiftLeft1Code_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)} {basePC : ℕ}
    (hw : 2 ≤ w)
    (hProg : ProgAt p basePC (wordShiftLeft1Code basePC))
    (tagBit : Bool) (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0)
    (hOne : c.data.regs regOne = 1)
    (hW : c.data.regs regW = w)
    (hTag : c.data.regs regPaused = if tagBit then 1 else 0)
    (hFitLen1 : Fits w (c.data.regs regOutLen + 1))
    (hWordsFit : ∀ j < wordsFor w (c.data.regs regOutLen),
      c.data.mem (c.data.regs regOutPtr + j) < 2 ^ w)
    (hDisj : c.data.regs regOutPtr + wordsFor w (c.data.regs regOutLen) ≤ c.data.regs regStage ∨
      c.data.regs regStage + (c.data.regs regOutLen / w + 1) ≤ c.data.regs regOutPtr)
    (hFitSrc : Fits w (c.data.regs regOutPtr + wordsFor w (c.data.regs regOutLen)))
    (hFitDst : Fits w (c.data.regs regStage + (c.data.regs regOutLen / w + 1)))
    (hTime : c.time + (11 * (c.data.regs regOutLen / w) + 16) ≤ maxTime) :
    let srcBase := c.data.regs regOutPtr
    let srcLen := c.data.regs regOutLen
    let dstBase := c.data.regs regStage
    let bs := unpackWords w c.data.mem srcBase srcLen
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 26 ∧
      c'.data.regs regStage = dstBase ∧
      c'.data.regs regSrcB = srcLen + 1 ∧
      c'.data.mem = writeWords c.data.mem dstBase (packBits w (tagBit :: bs)) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
        Finset.Ico dstBase (dstBase + (srcLen / w + 1)) ∧
      c'.time ≤ c.time + (11 * (srcLen / w) + 16) ∧
      ∀ rg : Fin (linkRegs r_R r_A),
        rg ∉ [regTmp3, regSrcB, regCur, regOutPtr, regPaused, regTmp1, regTmp2] →
        c'.data.regs rg = c.data.regs rg := by
  dsimp only
  have hw0 : 0 < w := by omega
  set srcBase := c.data.regs regOutPtr
  set srcLen := c.data.regs regOutLen
  set dstBase := c.data.regs regStage
  set q := srcLen / w
  let pre5 : RAMProgram (linkRegs r_R r_A) :=
    [ .bin .sub regTmp3 regW regOne, .bin .shiftLeft regTmp3 regOne regTmp3, .bin .div regSrcB regOutLen regW,
      .bin .add regSrcB regOutPtr regSrcB, .copy regCur regStage ]
  have hPre5 : ProgAt p basePC pre5 := fun j hj => by
    have hL : pre5.length = 5 := rfl; rw [hL] at hj; have h := hProg j (by rw [wordShiftLeft1Code_length]; omega)
    rw [h]; congr 1; interval_cases j <;> rfl
  have hp16 : p[basePC + 16]? = some (.bin .mod regTmp2 regOutLen regW) := hProg 16 (by simp)
  have hp17 : p[basePC + 17]? = some (.branch (.eq regTmp2 regZero) (basePC + 24)) := hProg 17 (by simp)
  let tail6 : RAMProgram (linkRegs r_R r_A) :=
    [ .load regTmp1 regOutPtr, .bin .shiftLeft regTmp2 regOne regTmp2, .bin .sub regTmp2 regTmp2 regOne,
      .bin .and regTmp1 regTmp1 regTmp2, .bin .shiftLeft regTmp1 regTmp1 regOne, .bin .or regPaused regTmp1 regPaused ]
  have hTail6 : ProgAt p (basePC + 18) tail6 := fun j hj => by
    have hL : tail6.length = 6 := rfl; rw [hL] at hj; have h := hProg (18 + j) (by rw [wordShiftLeft1Code_length]; omega)
    rw [show basePC + (18 + j) = basePC + 18 + j by omega] at h; rw [h]; congr 1; interval_cases j <;> rfl
  let epi2 : RAMProgram (linkRegs r_R r_A) := [ .store regCur regPaused, .bin .add regSrcB regOutLen regOne ]
  have hEpi2 : ProgAt p (basePC + 24) epi2 := fun j hj => by
    have hL : epi2.length = 2 := rfl; rw [hL] at hj; have h := hProg (24 + j) (by rw [wordShiftLeft1Code_length]; omega)
    rw [show basePC + (24 + j) = basePC + 24 + j by omega] at h; rw [h]; congr 1; interval_cases j <;> rfl
  have hlt_pow : w < 2 ^ w := Nat.lt_two_pow_self
  have hFitW1 : Fits w (w - 1) := by unfold Fits; omega
  have hPowW1 : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have hFitPowW1 : Fits w (1 <<< (w - 1)) := by unfold Fits; simpa [Nat.one_shiftLeft] using hPowW1
  have hq_le_wf : q ≤ wordsFor w srcLen := NativePhaseReloc.wordsFor_ge hw0 srcLen
  have hFitQ : Fits w q := by unfold Fits at hFitSrc ⊢; omega
  have hFitSrcQ : Fits w (srcBase + q) := by unfold Fits at hFitSrc ⊢; omega
  have hsPre := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := pre5) hPre5 hpc
    ⟨by tc_upd; rw [hW, hOne]; exact hFitW1,
     by tc_upd; rw [hW, hOne]; exact hFitPowW1,
     by tc_upd; rw [hW]; exact hFitQ,
     by tc_upd; rw [hW]; exact hFitSrcQ, trivial⟩ (by dsimp [pre5]; omega)
  let c₅ : RAMCfg (linkRegs r_R r_A) := ⟨basePC + 5, straightData pre5 c.data, c.time + 5, c.queries, c.touched⟩
  have hsPre' : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₅ := hsPre
  have hFrame5 : ∀ rg : Fin (linkRegs r_R r_A), rg ∉ [regTmp3, regSrcB, regCur] → c₅.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightData_regs_of_not_mem pre5 c.data rg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      dsimp [pre5, AutoLinkNativeRamExec.straightWrittenRegs]; simp [hrg.1, hrg.2.1, hrg.2.2])
  obtain ⟨cL, hsL, hpcL, hOPL, hCurL, hCarryL, hMemL, hqL, hTcL, htL, hFrL⟩ :=
    wordShiftLeft1Code_loop (spec := spec) (maxTime := maxTime) hw hProg c.data.mem
      srcBase srcLen dstBase tagBit c.touched hDisj hWordsFit hFitSrc hFitDst q 0 c₅
      (Nat.zero_add q) rfl
      ((hFrame5 regOne (by simp [sysReg, Fin.ext_iff])).trans hOne)
      (by dsimp [c₅, pre5]; tc_upd; rw [hW, hOne, Nat.one_shiftLeft])
      (by dsimp [c₅, pre5]; tc_upd; rw [hW])
      (by simpa [Nat.add_zero] using hFrame5 regOutPtr (by simp [sysReg, Fin.ext_iff]))
      (by dsimp [c₅, pre5]; tc_upd)
      (by simpa using (hFrame5 regPaused (by simp [sysReg, Fin.ext_iff])).trans hTag)
      (by dsimp [c₅]; rw [straightData_mem_of_no_store pre5 c.data rfl]; simp [writeWords_nil])
      (Finset.subset_union_left.trans Finset.subset_union_left) (by dsimp [c₅]; omega)
  have hFrameL : ∀ rg : Fin (linkRegs r_R r_A),
      rg ∉ [regTmp3, regSrcB, regCur, regOutPtr, regPaused, regTmp1, regTmp2] → cL.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrg
    exact (hFrL rg (by simp [h4, h3, h5, h6, h7])).trans (hFrame5 rg (by simp [h1, h2, h3]))
  have hOL_L : cL.data.regs regOutLen = srcLen := hFrameL regOutLen (by simp [sysReg, Fin.ext_iff])
  have hW_L : cL.data.regs regW = w := (hFrameL regW (by simp [sysReg, Fin.ext_iff])).trans hW
  have hZ_L : cL.data.regs regZero = 0 := (hFrameL regZero (by simp [sysReg, Fin.ext_iff])).trans hZero
  have hO_L : cL.data.regs regOne = 1 := (hFrameL regOne (by simp [sysReg, Fin.ext_iff])).trans hOne
  let rem := srcLen % w
  have hrem_lt : rem < w := Nat.mod_lt srcLen hw0
  let c₁₆ := RAMCfg.mk (basePC + 17) (cL.data.set regTmp2 rem) (cL.time + 1) cL.queries cL.touched
  have hs16 : ramExec (spec := spec) w p maxTime cL = ramExec (spec := spec) w p maxTime c₁₆ := by
    simpa [c₁₆, hpcL] using exec_bin (spec := spec) cL (by rw [hpcL]; exact hp16) (by simp [RAMBinOp.eval, hOL_L, hW_L]; rfl) (lt_trans hrem_lt hlt_pow) (by dsimp [c₅] at htL; omega)
  let tailWord := shiftLeftWordAt w c.data.mem srcBase srcLen tagBit q
  have hTailEq := shiftLeftWordAt_tail hw c.data.mem srcBase srcLen tagBit
  change tailWord = _ at hTailEq
  have hTailBranch : ∃ c₂₄ : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c₁₆ = ramExec (spec := spec) w p maxTime c₂₄ ∧
      c₂₄.pc = basePC + 24 ∧ c₂₄.data.mem = cL.data.mem ∧ c₂₄.queries = cL.queries ∧
      c₂₄.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪ Finset.Ico dstBase (dstBase + (q + 1)) ∧
      c₂₄.time ≤ cL.time + 8 ∧ c₂₄.data.regs regCur = dstBase + q ∧ c₂₄.data.regs regPaused = tailWord ∧
      c₂₄.data.regs regOutLen = srcLen ∧ c₂₄.data.regs regOne = 1 ∧
      ∀ rg : Fin (linkRegs r_R r_A), rg ∉ [regTmp3, regSrcB, regCur, regOutPtr, regPaused, regTmp1, regTmp2] → c₂₄.data.regs rg = c.data.regs rg := by
    by_cases hr0 : rem = 0
    · let c₂₄ := RAMCfg.mk (basePC + 24) c₁₆.data (c₁₆.time + 1) c₁₆.queries c₁₆.touched
      refine ⟨c₂₄, exec_branch_eq_true c₁₆ hp17 (by dsimp [c₁₆]; tc_upd; rw [hZ_L, hr0]) (by dsimp [c₁₆]; dsimp [c₅] at htL; omega),
        rfl, rfl, rfl, hTcL, by dsimp [c₂₄, c₁₆]; omega,
        by dsimp [c₂₄, c₁₆]; tc_upd; exact hCurL,
        by dsimp [c₂₄, c₁₆]; tc_upd; rw [hCarryL, hTailEq]; simp [rem, hr0],
        by dsimp [c₂₄, c₁₆]; tc_upd; exact hOL_L, by dsimp [c₂₄, c₁₆]; tc_upd; exact hO_L,
        fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; simpa [c₂₄, c₁₆, RAMData.set, Function.update_of_ne hrg.2.2.2.2.2.2] using hFrameL rg (by simp [hrg])⟩
    · have hq_lt_wf : q < wordsFor w srcLen := NativePhaseReloc.wordsFor_of_mod_ne hw0 srcLen hr0
      have hReadTail : cL.data.mem (srcBase + q) = c.data.mem (srcBase + q) := by
        rw [hMemL, writeWords_out]; rw [List.length_map, List.length_range]; rcases hDisj with hd | hd <;> [left; right] <;> omega
      have hPowRem : 2 ^ rem < 2 ^ w := Nat.pow_lt_pow_right (by decide) hrem_lt
      have hFitPowRem : Fits w (1 <<< rem) := by unfold Fits; simpa [Nat.one_shiftLeft] using hPowRem
      have hFitMaskRem : Fits w ((1 <<< rem) - 1) := by unfold Fits; rw [Nat.one_shiftLeft]; omega
      let vq := c.data.mem (srcBase + q)
      let loq := vq &&& ((1 <<< rem) - 1)
      have hloq_lt : loq < 2 ^ rem := by dsimp [loq]; rw [Nat.one_shiftLeft, and_sub_one_eq_mod]; exact Nat.mod_lt vq (by positivity)
      have hpow_rem1 : 2 * 2 ^ rem ≤ 2 ^ w := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hrem_lt); rwa [Nat.pow_succ, Nat.mul_comm] at this
      have hFitLoq : Fits w loq := lt_of_lt_of_le hloq_lt (le_of_lt hPowRem)
      have hFitLoq2 : Fits w (loq <<< 1) := by unfold Fits; rw [Nat.shiftLeft_eq, Nat.pow_one]; omega
      have hTailVal : (loq <<< 1) ||| cL.data.regs regPaused = tailWord := by rw [hCarryL, hTailEq]; simp only [rem, hr0, ↓reduceIte]; dsimp [loq, vq]; rw [Nat.one_shiftLeft]
      have hFitTail : Fits w tailWord := by dsimp [tailWord, shiftLeftWordAt]; exact lt_of_lt_of_le (bitsToNat_lt_two_pow _) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
      let s18 := RAMCfg.mk (basePC + 18) c₁₆.data (c₁₆.time + 1) c₁₆.queries c₁₆.touched
      have e17 : ramExec (spec := spec) w p maxTime c₁₆ = ramExec (spec := spec) w p maxTime s18 :=
        exec_branch_eq_false c₁₆ hp17 (by dsimp [c₁₆]; tc_upd; rw [hZ_L]; exact hr0) (by dsimp [c₁₆]; dsimp [c₅] at htL; omega)
      have hsTail := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := tail6) hTail6 (c := s18) rfl
        ⟨by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hO_L]; exact hFitPowRem,
         by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hO_L]; exact hFitMaskRem,
         by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hOPL, hReadTail, hO_L]; exact hFitLoq,
         by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hOPL, hReadTail, hO_L]; exact hFitLoq2,
         by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hOPL, hReadTail, hO_L, hTailVal]; exact hFitTail, trivial⟩ (by dsimp [s18, c₁₆, tail6]; dsimp [c₅] at htL; omega)
      let s24 : RAMCfg (linkRegs r_R r_A) := ⟨basePC + 24, straightData tail6 s18.data, s18.time + 6, s18.queries, straightTouched tail6 s18.data s18.touched⟩
      have hFrT : ∀ rg, rg ∉ ([regTmp1, regTmp2, regPaused] : List _) → s24.data.regs rg = cL.data.regs rg := fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        rw [straightData_regs_of_not_mem tail6 s18.data rg (by dsimp [tail6, AutoLinkNativeRamExec.straightWrittenRegs]; simp [hrg.1, hrg.2.1, hrg.2.2])]
        dsimp [s18, c₁₆, RAMData.set]; rw [Function.update_of_ne hrg.2.1]
      refine ⟨s24, e17.trans hsTail, rfl, straightData_mem_of_no_store tail6 s18.data rfl, rfl,
        fun x hx => by
          dsimp [s24, s18, c₁₆, tail6] at hx; tc_upd_at hx; rw [hOPL] at hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
          · exact hTcL hx,
        by dsimp [s24, s18, c₁₆]; omega,
        (hFrT regCur (by simp [sysReg, Fin.ext_iff])).trans hCurL,
        by dsimp [s24, s18, c₁₆, tail6]; tc_upd; rw [hOPL, hReadTail, hO_L, hTailVal],
        (hFrT regOutLen (by simp [sysReg, Fin.ext_iff])).trans hOL_L,
        (hFrT regOne (by simp [sysReg, Fin.ext_iff])).trans hO_L,
        fun rg hrg => by
          have hrg' : rg ∉ ([regTmp1, regTmp2, regPaused] : List _) := by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg ⊢; exact ⟨hrg.2.2.2.2.2.1, hrg.2.2.2.2.2.2, hrg.2.2.2.2.1⟩
          exact (hFrT rg hrg').trans (hFrameL rg hrg)⟩
  obtain ⟨c₂₄, hs24, hpc24, hMem24, hq24, hTc24, ht24, hCur24, hP24, hOL24, hO24, hFr24⟩ := hTailBranch
  have hsEpi := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := epi2) hEpi2 hpc24
    ⟨by dsimp [epi2]; tc_upd; rw [hOL24, hO24]; exact hFitLen1, trivial⟩ (by dsimp [epi2]; dsimp [c₅] at htL; omega)
  let c₂₆ : RAMCfg (linkRegs r_R r_A) := ⟨basePC + 26, straightData epi2 c₂₄.data, c₂₄.time + 2, c₂₄.queries, straightTouched epi2 c₂₄.data c₂₄.touched⟩
  have hMemFinal : c₂₆.data.mem = writeWords c.data.mem dstBase (packBits w (tagBit :: unpackWords w c.data.mem srcBase srcLen)) := by
    dsimp [c₂₆, epi2]; tc_upd; rw [hCur24, hP24, hMem24, hMemL, packBits_cons_eq_ofFn (by omega) c.data.mem srcBase srcLen tagBit]
    have hofFn : (List.ofFn fun k : Fin (q + 1) => shiftLeftWordAt w c.data.mem srcBase srcLen tagBit k.val) =
        (List.range q).map (shiftLeftWordAt w c.data.mem srcBase srcLen tagBit) ++ [tailWord] := by
      refine List.ext_getElem (by simp) fun i hi1 _ => ?_; rw [List.getElem_ofFn]
      by_cases hlt : i < q
      · rw [List.getElem_append_left (by simp; exact hlt)]; simp
      · have hiq : i = q := by simp at hi1; omega
        subst hiq; rw [List.getElem_append_right (by simp)]; simp [tailWord]
    change Function.update (writeWords c.data.mem dstBase _) (dstBase + q) tailWord = writeWords c.data.mem dstBase (List.ofFn _)
    rw [hofFn]; simpa [List.length_map, List.length_range] using writeWords_append_singleton c.data.mem dstBase ((List.range q).map (shiftLeftWordAt w c.data.mem srcBase srcLen tagBit)) tailWord
  refine ⟨c₂₆, hsPre'.trans (hsL.trans (hs16.trans (hs24.trans hsEpi))), rfl,
    by rw [straightData_regs_of_not_mem epi2 c₂₄.data regStage (by dsimp [epi2, AutoLinkNativeRamExec.straightWrittenRegs]; simp [sysReg, Fin.ext_iff])]; exact hFr24 regStage (by simp [sysReg, Fin.ext_iff]),
    by dsimp [c₂₆, epi2]; tc_upd; rw [hOL24, hO24],
    hMemFinal, hq24.trans hqL,
    fun x hx => by
      dsimp [c₂₆, epi2] at hx; tc_upd_at hx; rw [hCur24] at hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      · exact hTc24 hx,
    by dsimp [c₂₆]; dsimp [c₅] at htL; omega,
    fun rg hrg => by
      have hneSB : rg ≠ regSrcB := by simp only [List.mem_cons, not_or] at hrg; exact hrg.2.1
      rw [straightData_regs_of_not_mem epi2 c₂₄.data rg (by dsimp [epi2, AutoLinkNativeRamExec.straightWrittenRegs]; simp [hneSB])]
      exact hFr24 rg hrg⟩

end WordShiftLeft1

/-! ## §2. Single-relocation bank-embedded phase unit (`relocCallUnit`) -/

section RelocCallUnit

/-- Per-instruction inline body length in `relocCallUnit`: `3` for `.load`/`.store`, `1` otherwise. -/
@[expose] def callInstrLen {r₀ : ℕ} : RAMInstr r₀ → ℕ
  | .load _ _ | .store _ _ => 3
  | _ => 1

theorem callInstrLen_le_three {r₀ : ℕ} (instr : RAMInstr r₀) : callInstrLen instr ≤ 3 := by
  cases instr <;> simp [callInstrLen]

/-- Cumulative PC offset of instruction `t` inside `compileCallBodyAux`. -/
@[expose] def callOff {r₀ : ℕ} (p : RAMProgram r₀) (t : ℕ) : ℕ :=
  ((p.take t).map callInstrLen).sum

@[simp] theorem callOff_zero {r₀ : ℕ} (p : RAMProgram r₀) : callOff p 0 = 0 := by
  simp [callOff]

theorem callOff_succ {r₀ : ℕ} (p : RAMProgram r₀) {i : ℕ} (hi : i < p.length) :
    callOff p (i + 1) = callOff p i + callInstrLen p[i] := by
  unfold callOff
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]

theorem callOff_le_sum {r₀ : ℕ} (p : RAMProgram r₀) (t : ℕ) :
    callOff p t ≤ (p.map callInstrLen).sum := by
  unfold callOff
  conv_rhs => rw [← List.take_append_drop t p, List.map_append, List.sum_append]
  omega

theorem sum_callInstrLen_le {r₀ : ℕ} :
    ∀ (xs : List (RAMInstr r₀)), (xs.map callInstrLen).sum ≤ 3 * xs.length
  | [] => by simp
  | instr :: rest => by
      have h1 := callInstrLen_le_three instr
      have h2 := sum_callInstrLen_le rest
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- Inline instruction translation in `relocCallUnit` at `bankBase`. -/
@[expose] def compileCallInstr {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀)
    (qOrd hOrd : ℕ) (instr : RAMInstr r₀) : RAMProgram (linkRegs r_R r_A) :=
  let regOf : Fin r₀ → Fin (linkRegs r_R r_A) := fun i => fR (emb i)
  let safeT : ℕ → ℕ := fun t => if t < p.length then basePC + callOff p t else faultPC
  match instr with
  | .const d v => [.const (regOf d) v]
  | .copy d s => [.copy (regOf d) (regOf s)]
  | .bin op d j₁ j₂ => [.bin op (regOf d) (regOf j₁) (regOf j₂)]
  | .load d a =>
      [ .const regTmp1 bankBase,
        .bin .add regTmp1 (regOf a) regTmp1,
        .load (regOf d) regTmp1 ]
  | .store a s =>
      [ .const regTmp1 bankBase,
        .bin .add regTmp1 (regOf a) regTmp1,
        .store regTmp1 (regOf s) ]
  | .jump t => [.jump (safeT t)]
  | .branch cnd t => [.branch (mapCond regOf cnd) (safeT t)]
  | .rand d s => [.rand (regOf d) (regOf s)]
  | .macro _ _ _ _ _ => [.jump faultPC]
  | .query _ _ _ _ => [.jump (qStubsBase + 11 * qOrd)]
  | .halt _ _ => [.jump (hStubsBase + 5 * hOrd)]

@[simp] theorem compileCallInstr_length {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀)
    (qOrd hOrd : ℕ) (instr : RAMInstr r₀) :
    (compileCallInstr (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase faultPC p
        qOrd hOrd instr).length = callInstrLen instr := by
  cases instr <;> rfl

/-- Compile `xs` inline at `bankBase`, routing `.query` and `.halt` to parameterized stubs. -/
@[expose] def compileCallBodyAux {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀) :
    ℕ → ℕ → List (RAMInstr r₀) → RAMProgram (linkRegs r_R r_A)
  | _, _, [] => [.jump faultPC]
  | qOrd, hOrd, instr :: rest =>
      let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
      let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
      compileCallInstr emb bankBase basePC qStubsBase hStubsBase faultPC p qOrd hOrd instr ++
        compileCallBodyAux emb bankBase basePC qStubsBase hStubsBase faultPC p qOrd' hOrd' rest

@[simp] theorem compileCallBodyAux_length {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase basePC qStubsBase hStubsBase faultPC : ℕ) (p : RAMProgram r₀) :
    ∀ (qOrd hOrd : ℕ) (xs : List (RAMInstr r₀)),
      (compileCallBodyAux (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase faultPC p
          qOrd hOrd xs).length = (xs.map callInstrLen).sum + 1
  | _, _, [] => rfl
  | qOrd, hOrd, instr :: rest => by
      simp [compileCallBodyAux, compileCallBodyAux_length _ _ _ _ _ _ _ _ _ rest, Nat.add_assoc]

theorem compileCallBodyAux_progAt {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase basePC qStubsBase hStubsBase faultPC : ℕ) (p₀ : RAMProgram r₀)
    {p : RAMProgram (linkRegs r_R r_A)} :
    ∀ (off pc qOrd hOrd : ℕ) (xs : List (RAMInstr r₀))
      (_hP : ProgAt p off
        (compileCallBodyAux (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase faultPC p₀
          qOrd hOrd xs))
      (i : ℕ) (hi : i < xs.length),
      let curOff := off + ((xs.take i).map callInstrLen).sum
      match xs[i] with
      | .query ptr len outR outLen =>
          ∃ (k : ℕ) (hk : k < (advQuerySitesAux pc xs).length),
            ProgAt p curOff [.jump (qStubsBase + 11 * (qOrd + k))] ∧
            (advQuerySitesAux pc xs)[k] = (pc + i, ptr, len, outR, outLen)
      | .halt ptr len =>
          ∃ (m : ℕ) (hm : m < (advHaltSitesAux pc xs).length),
            ProgAt p curOff [.jump (hStubsBase + 5 * (hOrd + m))] ∧
            (advHaltSitesAux pc xs)[m] = (pc + i, ptr, len)
      | instr =>
          ProgAt p curOff
            (compileCallInstr (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase faultPC p₀
              0 0 instr)
  | _, _, _, _, [], _, _, hi => by simp at hi
  | off, pc, qOrd, hOrd, instr :: rest, hP, 0, _ => by
      obtain ⟨hHead, -⟩ := ProgAt.split_append hP
      dsimp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.getElem_cons_zero]
      cases instr with
      | query ptr len outR outLen =>
          exact ⟨0, Nat.zero_lt_succ _, by simpa [compileCallInstr] using hHead,
            by simp [advQuerySitesAux]⟩
      | halt ptr len =>
          exact ⟨0, Nat.zero_lt_succ _, by simpa [compileCallInstr] using hHead,
            by simp [advHaltSitesAux]⟩
      | _ => simpa [compileCallInstr] using hHead
  | off, pc, qOrd, hOrd, instr :: rest, hP, i + 1, hi => by
      obtain ⟨-, hTail⟩ := ProgAt.split_append hP
      have hi' : i < rest.length := by simp at hi; omega
      let qOrd' := match instr with | .query _ _ _ _ => qOrd + 1 | _ => qOrd
      let hOrd' := match instr with | .halt _ _ => hOrd + 1 | _ => hOrd
      have hTail' : ProgAt p (off + callInstrLen instr)
          (compileCallBodyAux (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase faultPC p₀
            qOrd' hOrd' rest) := by
        rw [← compileCallInstr_length (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase
          faultPC p₀ qOrd hOrd instr]
        exact hTail
      have ih := compileCallBodyAux_progAt emb bankBase basePC qStubsBase hStubsBase faultPC p₀
        (off + callInstrLen instr) (pc + 1) qOrd' hOrd' rest hTail' i hi'
      have hOffEq : off + ((List.take (i + 1) (instr :: rest)).map callInstrLen).sum =
          (off + callInstrLen instr) + ((rest.take i).map callInstrLen).sum := by
        simp [Nat.add_assoc]
      dsimp only at ih ⊢
      simp only [List.getElem_cons_succ, hOffEq]
      cases hxi : rest[i] with
      | query ptr len outR outLen =>
          rw [hxi] at ih
          obtain ⟨k', hk', hPr, hSite⟩ := ih
          cases instr with
          | query _ _ _ _ =>
              refine ⟨k' + 1, Nat.succ_lt_succ hk', ?_, ?_⟩
              · convert hPr using 3; dsimp [qOrd']; omega
              · simpa [advQuerySitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite
          | _ =>
              refine ⟨k', hk', hPr, ?_⟩
              simpa [advQuerySitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite
      | halt ptr len =>
          rw [hxi] at ih
          obtain ⟨m', hm', hPr, hSite⟩ := ih
          cases instr with
          | halt _ _ =>
              refine ⟨m' + 1, Nat.succ_lt_succ hm', ?_, ?_⟩
              · convert hPr using 3; dsimp [hOrd']; omega
              · simpa [advHaltSitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite
          | _ =>
              refine ⟨m', hm', hPr, ?_⟩
              simpa [advHaltSitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite
      | _ => rw [hxi] at ih; exact ih

/-- 11-instruction bank-relocated `.query` call stub (`len == 0` and `outR ≥ bankSize`-safe). -/
@[expose] def compileCallQStub {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase bankSize qCallPC off k : ℕ) (site : ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀) :
    RAMProgram (linkRegs r_R r_A) :=
  let (_, ptr, len, outR, _) := site
  [ .const regAPtr bankBase,
    .copy regALen (fR (emb len)),
    .branch (.eq regALen regZero) (off + 4),
    .bin .add regAPtr regAPtr (fR (emb ptr)),
    .const regAOut bankBase,
    .const regTmp1 bankSize,
    .branch (.lt (fR (emb outR)) regTmp1) (off + 8),
    .jump (off + 9),
    .bin .add regAOut regAOut (fR (emb outR)),
    .const regRetIdx k,
    .jump qCallPC ]

@[expose] def compileCallQStubsAux {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase bankSize qCallPC : ℕ) :
    ℕ → ℕ → List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀) → RAMProgram (linkRegs r_R r_A)
  | _, _, [] => []
  | off, k₀, site :: rest =>
      compileCallQStub emb bankBase bankSize qCallPC off k₀ site ++
        compileCallQStubsAux emb bankBase bankSize qCallPC (off + 11) (k₀ + 1) rest

@[simp] theorem compileCallQStubsAux_length {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase bankSize qCallPC : ℕ) :
    ∀ (off k₀ : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)),
      (compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC off k₀ sites).length =
        11 * sites.length
  | _, _, [] => rfl
  | off, k₀, _ :: rest => by
      simp [compileCallQStubsAux, compileCallQStub,
        compileCallQStubsAux_length _ _ _ _ (off + 11) (k₀ + 1) rest]
      omega

theorem compileCallQStubsAux_progAt {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase bankSize qCallPC : ℕ) {p : RAMProgram (linkRegs r_R r_A)} :
    ∀ (off k₀ : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀))
      (_hP : ProgAt p off
        (compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC off k₀ sites))
      (k : ℕ) (hk : k < sites.length),
      ProgAt p (off + 11 * k)
        (compileCallQStub (r_A := r_A) emb bankBase bankSize qCallPC (off + 11 * k) (k₀ + k)
          sites[k])
  | _, _, [], _, _, hk => by simp at hk
  | off, k₀, _ :: _, hP, 0, _ => by
      obtain ⟨hHead, -⟩ := ProgAt.split_append hP
      simpa using hHead
  | off, k₀, _ :: rest, hP, k + 1, hk => by
      obtain ⟨-, hTail⟩ := ProgAt.split_append hP
      have hk' : k < rest.length := by simp at hk; omega
      have hSub := compileCallQStubsAux_progAt emb bankBase bankSize qCallPC (off + 11) (k₀ + 1)
        rest (by simpa [compileCallQStub] using hTail) k hk'
      have hOff : off + 11 + 11 * k = off + 11 * (k + 1) := by omega
      have hK : k₀ + 1 + k = k₀ + (k + 1) := by omega
      rw [hOff, hK] at hSub
      exact hSub

/-- 5-instruction bank-relocated `.halt` stub (`len == 0`-safe). -/
@[expose] def compileCallHStub {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase exitPC off : ℕ) (site : ℕ × Fin r₀ × Fin r₀) : RAMProgram (linkRegs r_R r_A) :=
  let (_, ptr, len) := site
  [ .const regAPtr bankBase,
    .copy regALen (fR (emb len)),
    .branch (.eq regALen regZero) (off + 4),
    .bin .add regAPtr regAPtr (fR (emb ptr)),
    .jump exitPC ]

@[expose] def compileCallHStubsAux {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase exitPC : ℕ) :
    ℕ → List (ℕ × Fin r₀ × Fin r₀) → RAMProgram (linkRegs r_R r_A)
  | _, [] => []
  | off, site :: rest =>
      compileCallHStub emb bankBase exitPC off site ++
        compileCallHStubsAux emb bankBase exitPC (off + 5) rest

@[simp] theorem compileCallHStubsAux_length {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase exitPC : ℕ) :
    ∀ (off : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀)),
      (compileCallHStubsAux (r_A := r_A) emb bankBase exitPC off sites).length = 5 * sites.length
  | _, [] => rfl
  | off, _ :: rest => by
      simp [compileCallHStubsAux, compileCallHStub,
        compileCallHStubsAux_length _ _ _ (off + 5) rest]
      omega

theorem compileCallHStubsAux_progAt {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase exitPC : ℕ) {p : RAMProgram (linkRegs r_R r_A)} :
    ∀ (off : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀))
      (_hP : ProgAt p off (compileCallHStubsAux (r_A := r_A) emb bankBase exitPC off sites))
      (m : ℕ) (hm : m < sites.length),
      ProgAt p (off + 5 * m)
        (compileCallHStub (r_A := r_A) emb bankBase exitPC (off + 5 * m) sites[m])
  | _, [], _, _, hm => by simp at hm
  | off, _ :: _, hP, 0, _ => by
      obtain ⟨hHead, -⟩ := ProgAt.split_append hP
      simpa using hHead
  | off, _ :: rest, hP, m + 1, hm => by
      obtain ⟨-, hTail⟩ := ProgAt.split_append hP
      have hm' : m < rest.length := by simp at hm; omega
      have hSub := compileCallHStubsAux_progAt emb bankBase exitPC (off + 5) rest
        (by simpa [compileCallHStub] using hTail) m hm'
      have hOff : off + 5 + 5 * m = off + 5 * (m + 1) := by omega
      rw [hOff] at hSub
      exact hSub

/-- Return-dispatch leaves for `relocCallUnit`: leaf `k` sets `fR (emb outLen_k) := regOutLen` and
jumps to `basePC + callOff p (pc_k + 1)`. -/
@[expose] def callDispLeaves {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R) (basePC : ℕ)
    (p : RAMProgram r₀) (qSites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)) :
    List (Fin (linkRegs r_R r_A) × ℕ) :=
  qSites.map fun (pc, _, _, _, outLen) => (fR (emb outLen), basePC + callOff p (pc + 1))

/-- Entry PC of `relocCallUnit`'s `binTreeAux` return dispatcher. -/
@[expose] def relocCallDispPC {r₀ : ℕ} (basePC : ℕ) (p : RAMProgram r₀) : ℕ :=
  basePC + (p.map callInstrLen).sum + 1 + 11 * (advQuerySitesAux 0 p).length +
    5 * (advHaltSitesAux 0 p).length

/-- Complete single-relocation bank-embedded phase unit placed at `basePC`:
relocates `p` to `[bankBase, bankBase + bankSize)` over register slice `fR ∘ emb`, routing `.query`
sites to `qCallPC` (returning via `relocCallDispPC basePC p`) and `.halt` sites to `exitPC`, with
`0` inline `.query` or `.halt` instructions (`≤ 252 * ramProgramBits p` bits). -/
@[expose] def relocCallUnit {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀) :
    RAMProgram (linkRegs r_R r_A) :=
  let qSites := advQuerySitesAux 0 p
  let hSites := advHaltSitesAux 0 p
  let qStubsBase := basePC + (p.map callInstrLen).sum + 1
  let hStubsBase := qStubsBase + 11 * qSites.length
  let dispBase := hStubsBase + 5 * hSites.length
  let leaves := callDispLeaves (r_A := r_A) emb basePC p qSites
  (((compileCallBodyAux emb bankBase basePC qStubsBase hStubsBase faultPC p 0 0 p ++
      compileCallQStubsAux emb bankBase bankSize qCallPC qStubsBase 0 qSites) ++
    compileCallHStubsAux emb bankBase exitPC hStubsBase hSites) ++
    binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0 dispBase leaves)

theorem relocCallUnit_length_le {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀) :
    (relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC exitPC faultPC p).length ≤
      3 * p.length + 17 * (advQuerySitesAux 0 p).length +
        5 * (advHaltSitesAux 0 p).length + 2 := by
  dsimp only [relocCallUnit]
  simp only [List.length_append, compileCallBodyAux_length, compileCallQStubsAux_length,
    compileCallHStubsAux_length]
  have hSum := sum_callInstrLen_le p
  have hbt := binTreeAux_length_le (r := linkRegs r_R r_A) regRetIdx regTmp1 regOutLen
    (advDispFuel (advQuerySitesAux 0 p).length) 0 (relocCallDispPC basePC p)
    (callDispLeaves emb basePC p (advQuerySitesAux 0 p))
  have hLL : (callDispLeaves (r_A := r_A) emb basePC p (advQuerySitesAux 0 p)).length =
      (advQuerySitesAux 0 p).length := by simp [callDispLeaves]
  rw [hLL] at hbt
  change _ + _ + _ + (binTreeAux regRetIdx regTmp1 regOutLen
    (advDispFuel (advQuerySitesAux 0 p).length) 0 (relocCallDispPC basePC p)
    (callDispLeaves emb basePC p (advQuerySitesAux 0 p))).length ≤ _
  omega

private theorem advQuerySitesAux_len_le {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => by simp [advQuerySitesAux]
  | pc, instr :: rest => by
      have ih := advQuerySitesAux_len_le (pc + 1) rest
      cases instr <;> simp [advQuerySitesAux] <;> omega

private theorem advHaltSitesAux_len_le {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)), (advHaltSitesAux pc xs).length ≤ xs.length
  | _, [] => by simp [advHaltSitesAux]
  | pc, instr :: rest => by
      have ih := advHaltSitesAux_len_le (pc + 1) rest
      cases instr <;> simp [advHaltSitesAux] <;> omega

private theorem advQuerySitesAux_pc_lt {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)) (s : ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀),
      s ∈ advQuerySitesAux pc xs → s.1 < pc + xs.length
  | _, [], _, h => by simp [advQuerySitesAux] at h
  | pc, instr :: rest, s, h => by
      cases instr with
      | query ptr len outR outLen =>
          simp only [advQuerySitesAux, List.mem_cons] at h
          rcases h with rfl | h'
          · simp
          · have ih := advQuerySitesAux_pc_lt (pc + 1) rest s h'
            simp; omega
      | _ =>
          have ih := advQuerySitesAux_pc_lt (pc + 1) rest s h
          simp; omega

theorem relocCallUnit_length_le_linear {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀) :
    (relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC exitPC faultPC p).length ≤
      25 * p.length + 2 := by
  have h1 := relocCallUnit_length_le (r_A := r_A) emb bankBase bankSize basePC qCallPC exitPC
    faultPC p
  have h2 := advQuerySitesAux_len_le 0 p
  have h3 := advHaltSitesAux_len_le 0 p
  omega

/-- Execute `.jump (qStubsBase + 11 * k)` followed by `compileCallQStub` in `≤ 11` deterministic
steps, landing at `qCallPC` with `(regAPtr, regALen, regAOut, regRetIdx)` loaded (`len == 0` and
`outR ≥ bankSize`-safe). -/
theorem exec_callQStub {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r₀ r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    (emb : Fin r₀ → Fin r_R)
    (bankBase bankSize qStubsBase qCallPC k curPC pc_k : ℕ) (ptr len outR outLen : Fin r₀)
    (hFitAll : bankBase + bankSize ≤ 2 ^ w)
    (hBankFit : Fits w bankBase)
    (hBankSzFit : Fits w bankSize)
    (hFitsK : Fits w k)
    (hJump : ProgAt p curPC [.jump (qStubsBase + 11 * k)])
    (hStub : ProgAt p (qStubsBase + 11 * k)
      (compileCallQStub (r_A := r_A) emb bankBase bankSize qCallPC (qStubsBase + 11 * k) k
        (pc_k, ptr, len, outR, outLen)))
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = curPC)
    (hZero : c.data.regs regZero = 0)
    (hPtrC : c.data.regs (fR (emb len)) ≠ 0 → c.data.regs (fR (emb ptr)) < bankSize)
    (hTime : c.time + 11 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = qCallPC ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∧
      c'.time ≤ c.time + 11 ∧
      c'.data.regs regALen = c.data.regs (fR (emb len)) ∧
      c'.data.regs regAPtr =
        (if c.data.regs (fR (emb len)) = 0 then bankBase
         else c.data.regs (fR (emb ptr)) + bankBase) ∧
      c'.data.regs regAOut =
        (if c.data.regs (fR (emb outR)) < bankSize then c.data.regs (fR (emb outR)) + bankBase
         else bankBase) ∧
      c'.data.regs regRetIdx = k ∧
      ∀ rg : Fin (linkRegs r_R r_A),
        rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List (Fin (linkRegs r_R r_A))) →
        c'.data.regs rg = c.data.regs rg := by
  let sb := qStubsBase + 11 * k
  have hj   : p[curPC]?   = some (.jump sb) := hJump 0 (by simp)
  have hs2  : p[sb + 2]?  = some (.branch (.eq regALen regZero) (sb + 4)) := hStub 2 (by simp [compileCallQStub])
  have hs3  : p[sb + 3]?  = some (.bin .add regAPtr regAPtr (fR (emb ptr))) := hStub 3 (by simp [compileCallQStub])
  have hs6  : p[sb + 6]?  = some (.branch (.lt (fR (emb outR)) regTmp1) (sb + 8)) := hStub 6 (by simp [compileCallQStub])
  have hs7  : p[sb + 7]?  = some (.jump (sb + 9)) := hStub 7 (by simp [compileCallQStub])
  have hs8  : p[sb + 8]?  = some (.bin .add regAOut regAOut (fR (emb outR))) := hStub 8 (by simp [compileCallQStub])
  let b01 : RAMProgram (linkRegs r_R r_A) := [.const regAPtr bankBase, .copy regALen (fR (emb len))]
  let b45 : RAMProgram (linkRegs r_R r_A) := [.const regAOut bankBase, .const regTmp1 bankSize]
  let b910 : RAMProgram (linkRegs r_R r_A) := [.const regRetIdx k]
  have hP01 : ProgAt p sb b01 := fun j hj => by have hL : b01.length = 2 := rfl; rw [hL] at hj; rw [hStub j (by simp [compileCallQStub]; omega)]; congr 1; interval_cases j <;> rfl
  have hP45 : ProgAt p (sb + 4) b45 := fun j hj => by have hL : b45.length = 2 := rfl; rw [hL] at hj; have h := hStub (4 + j) (by simp [compileCallQStub]; omega); rw [show sb + (4 + j) = sb + 4 + j by omega] at h; rw [h]; congr 1; interval_cases j <;> rfl
  have hP910 : ProgAt p (sb + 9) (b910 ++ [RAMInstr.jump qCallPC]) := fun j hj => by have hL : (b910 ++ [RAMInstr.jump qCallPC]).length = 2 := rfl; rw [hL] at hj; have h := hStub (9 + j) (by simp [compileCallQStub]; omega); rw [show sb + (9 + j) = sb + 9 + j by omega] at h; rw [h]; congr 1; interval_cases j <;> rfl
  let c₀ := RAMCfg.mk sb c.data (c.time + 1) c.queries c.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₀ := by
    simpa [c₀, hpc] using exec_jump (spec := spec) c (by rw [hpc]; exact hj) (by omega)
  have e12 := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := b01) hP01 (c := c₀) rfl ⟨hBankFit, trivial⟩ (by dsimp [c₀, b01]; omega)
  let c₂ : RAMCfg (linkRegs r_R r_A) := ⟨sb + 2, straightData b01 c.data, c.time + 3, c.queries, c.touched⟩
  have hFr2 : ∀ rg, rg ∉ ([regAPtr, regALen] : List _) → c₂.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightData_regs_of_not_mem b01 c.data rg (by dsimp [b01, AutoLinkNativeRamExec.straightWrittenRegs]; exact hrg)
  have hAL2 : c₂.data.regs regALen = c.data.regs (fR (emb len)) := by
    dsimp [c₂, b01]; tc_upd; rw [Function.update_of_ne (sysReg_ne_fR 10 (by decide) (emb len)).symm]
  have hAP2 : c₂.data.regs regAPtr = bankBase := by dsimp [c₂, b01]; tc_upd
  have hZ2 : c₂.data.regs regZero = 0 := (hFr2 regZero (by simp [sysReg, Fin.ext_iff])).trans hZero
  have hBr1 : ∃ c₄ : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c₂ = ramExec (spec := spec) w p maxTime c₄ ∧
      c₄.pc = sb + 4 ∧ c₄.data.mem = c.data.mem ∧ c₄.queries = c.queries ∧ c₄.touched = c.touched ∧
      c₄.time ≤ c.time + 5 ∧ c₄.data.regs regALen = c.data.regs (fR (emb len)) ∧
      c₄.data.regs regAPtr = (if c.data.regs (fR (emb len)) = 0 then bankBase else c.data.regs (fR (emb ptr)) + bankBase) ∧
      ∀ rg, rg ∉ ([regAPtr, regALen] : List _) → c₄.data.regs rg = c.data.regs rg := by
    by_cases hlen0 : c.data.regs (fR (emb len)) = 0
    · let c₄ := RAMCfg.mk (sb + 4) c₂.data (c₂.time + 1) c₂.queries c₂.touched
      exact ⟨c₄, exec_branch_eq_true c₂ hs2 (by rw [hAL2, hZ2, hlen0]) (by dsimp [c₂]; omega), rfl, rfl, rfl, rfl,
        by dsimp [c₄, c₂]; omega, hAL2, by dsimp [c₄]; simp [hAP2, hlen0], hFr2⟩
    · have hplt := hPtrC hlen0
      have hFP : Fits w (c.data.regs (fR (emb ptr)) + bankBase) := by unfold Fits; omega
      let c₃ := RAMCfg.mk (sb + 3) c₂.data (c₂.time + 1) c₂.queries c₂.touched
      let c₄ := RAMCfg.mk (sb + 4) (c₃.data.set regAPtr (c.data.regs (fR (emb ptr)) + bankBase)) (c₃.time + 1) c₃.queries c₃.touched
      have eb := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c₂ hs2 (by rw [hAL2, hZ2]; exact hlen0) (by dsimp [c₂]; omega)
      have ea := exec_bin (spec := spec) (w := w) (maxTime := maxTime) c₃ hs3
        (by dsimp [c₃, RAMBinOp.eval]; rw [hAP2, hFr2 _ (by simp [(sysReg_ne_fR 10 (by decide) _).symm, (sysReg_ne_fR 11 (by decide) _).symm]), Nat.add_comm]) hFP (by dsimp [c₃, c₂]; omega)
      exact ⟨c₄, eb.trans ea, rfl, rfl, rfl, rfl, by dsimp [c₄, c₃, c₂]; omega,
        by dsimp [c₄, c₃, RAMData.set]; rw [Function.update_of_ne (sysReg_ne (by decide)), hAL2],
        by simp [c₄, RAMData.set, hlen0],
        fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; dsimp [c₄, c₃, RAMData.set]; rw [Function.update_of_ne hrg.1]; exact hFr2 rg (by simp [hrg])⟩
  obtain ⟨c₄, e34, hpc4, hmem4, hq4, htc4, ht4, hAL4, hAP4, hFr4⟩ := hBr1
  have e45 := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := b45) hP45 hpc4 ⟨hBankFit, hBankSzFit, trivial⟩ (by dsimp [b45]; omega)
  let c₆ : RAMCfg (linkRegs r_R r_A) := ⟨sb + 6, straightData b45 c₄.data, c₄.time + 2, c₄.queries, c₄.touched⟩
  have hFr6 : ∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regTmp1] : List _) → c₆.data.regs rg = c.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rw [straightData_regs_of_not_mem b45 c₄.data rg (by dsimp [b45, AutoLinkNativeRamExec.straightWrittenRegs]; simp [hrg.2.2.1, hrg.2.2.2])]
    exact hFr4 rg (by simp [hrg.1, hrg.2.1])
  have hOut6 : c₆.data.regs (fR (emb outR)) = c.data.regs (fR (emb outR)) :=
    hFr6 _ (by simp [(sysReg_ne_fR 10 (by decide) _).symm, (sysReg_ne_fR 11 (by decide) _).symm, (sysReg_ne_fR 12 (by decide) _).symm, (sysReg_ne_fR 16 (by decide) _).symm])
  have hAL6 : c₆.data.regs regALen = c.data.regs (fR (emb len)) := (straightData_regs_of_not_mem b45 c₄.data regALen (by dsimp [b45, AutoLinkNativeRamExec.straightWrittenRegs]; simp [sysReg, Fin.ext_iff])).trans hAL4
  have hAP6 : c₆.data.regs regAPtr = (if c.data.regs (fR (emb len)) = 0 then bankBase else c.data.regs (fR (emb ptr)) + bankBase) :=
    (straightData_regs_of_not_mem b45 c₄.data regAPtr (by dsimp [b45, AutoLinkNativeRamExec.straightWrittenRegs]; simp [sysReg, Fin.ext_iff])).trans hAP4
  have hAO6 : c₆.data.regs regAOut = bankBase := by dsimp [c₆, b45]; tc_upd
  have hT16 : c₆.data.regs regTmp1 = bankSize := by dsimp [c₆, b45]; tc_upd
  have hBr2 : ∃ c₉ : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c₆ = ramExec (spec := spec) w p maxTime c₉ ∧
      c₉.pc = sb + 9 ∧ c₉.data.mem = c.data.mem ∧ c₉.queries = c.queries ∧ c₉.touched = c.touched ∧
      c₉.time ≤ c.time + 9 ∧ c₉.data.regs regALen = c.data.regs (fR (emb len)) ∧
      c₉.data.regs regAPtr = (if c.data.regs (fR (emb len)) = 0 then bankBase else c.data.regs (fR (emb ptr)) + bankBase) ∧
      c₉.data.regs regAOut = (if c.data.regs (fR (emb outR)) < bankSize then c.data.regs (fR (emb outR)) + bankBase else bankBase) ∧
      ∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regTmp1] : List _) → c₉.data.regs rg = c.data.regs rg := by
    by_cases houtLt : c.data.regs (fR (emb outR)) < bankSize
    · have hFO : Fits w (c.data.regs (fR (emb outR)) + bankBase) := by unfold Fits; omega
      let c₈ := RAMCfg.mk (sb + 8) c₆.data (c₆.time + 1) c₆.queries c₆.touched
      let c₉ := RAMCfg.mk (sb + 9) (c₈.data.set regAOut (c.data.regs (fR (emb outR)) + bankBase)) (c₈.time + 1) c₈.queries c₈.touched
      have eb := exec_branch_lt_true (spec := spec) (w := w) (maxTime := maxTime) c₆ hs6 (by rw [hOut6, hT16]; exact houtLt) (by dsimp [c₆]; omega)
      have ea := exec_bin (spec := spec) (w := w) (maxTime := maxTime) c₈ hs8 (by dsimp [c₈, RAMBinOp.eval]; rw [hAO6, hOut6, Nat.add_comm]) hFO (by dsimp [c₈, c₆]; omega)
      exact ⟨c₉, eb.trans ea, rfl, hmem4, hq4, htc4, by dsimp [c₉, c₈, c₆]; omega,
        by dsimp [c₉, c₈, RAMData.set]; rw [Function.update_of_ne (sysReg_ne (by decide)), hAL6],
        by dsimp [c₉, c₈, RAMData.set]; rw [Function.update_of_ne (sysReg_ne (by decide)), hAP6],
        by simp [c₉, RAMData.set, houtLt],
        fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; dsimp [c₉, c₈, RAMData.set]; rw [Function.update_of_ne hrg.2.2.1]; exact hFr6 rg (by simp [hrg])⟩
    · let c₇ := RAMCfg.mk (sb + 7) c₆.data (c₆.time + 1) c₆.queries c₆.touched
      let c₉ := RAMCfg.mk (sb + 9) c₇.data (c₇.time + 1) c₇.queries c₇.touched
      have eb := exec_branch_lt_false (spec := spec) (w := w) (maxTime := maxTime) c₆ hs6 (by rw [hOut6, hT16]; omega) (by dsimp [c₆]; omega)
      have ej := exec_jump (spec := spec) (w := w) (maxTime := maxTime) c₇ hs7 (by dsimp [c₇, c₆]; omega)
      exact ⟨c₉, eb.trans ej, rfl, hmem4, hq4, htc4, by dsimp [c₉, c₇, c₆]; omega, hAL6, hAP6,
        by rw [hAO6, ite_eq_right_iff.2 fun h => absurd h houtLt], hFr6⟩
  obtain ⟨c₉, e69, hpc9, hmem9, hq9, htc9, ht9, hAL9, hAP9, hAO9, hFr9⟩ := hBr2
  have e910 := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := b910) hP910 hpc9 ⟨hFitsK, trivial⟩ (by dsimp [b910]; omega)
  let cF : RAMCfg (linkRegs r_R r_A) := ⟨qCallPC, straightData b910 c₉.data, c₉.time + 2, c₉.queries, c₉.touched⟩
  exact ⟨cF, e0.trans (e12.trans (e34.trans (e45.trans (e69.trans e910)))), rfl, hmem9, hq9, htc9, by dsimp [cF]; omega,
    (straightData_regs_of_not_mem b910 c₉.data regALen (by dsimp [b910, AutoLinkNativeRamExec.straightWrittenRegs]; simp [sysReg, Fin.ext_iff])).trans hAL9,
    (straightData_regs_of_not_mem b910 c₉.data regAPtr (by dsimp [b910, AutoLinkNativeRamExec.straightWrittenRegs]; simp [sysReg, Fin.ext_iff])).trans hAP9,
    (straightData_regs_of_not_mem b910 c₉.data regAOut (by dsimp [b910, AutoLinkNativeRamExec.straightWrittenRegs]; simp [sysReg, Fin.ext_iff])).trans hAO9,
    by dsimp [cF, b910]; tc_upd,
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rw [straightData_regs_of_not_mem b910 c₉.data rg (by dsimp [b910, AutoLinkNativeRamExec.straightWrittenRegs]; simp [hrg.2.2.2.1])]
      exact hFr9 rg (by simp [hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2.2])⟩

/-- Execute `.jump (hStubsBase + 5 * m)` followed by `compileCallHStub` in `≤ 6` deterministic steps,
landing at `exitPC` with `(regAPtr, regALen)` loaded (`len == 0`-safe). -/
theorem exec_callHStub {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r₀ r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    (emb : Fin r₀ → Fin r_R)
    (bankBase hStubsBase exitPC m curPC pc_m : ℕ) (ptr len : Fin r₀)
    (hBankFit : Fits w bankBase)
    (hJump : ProgAt p curPC [.jump (hStubsBase + 5 * m)])
    (hStub : ProgAt p (hStubsBase + 5 * m)
      (compileCallHStub (r_A := r_A) emb bankBase exitPC (hStubsBase + 5 * m) (pc_m, ptr, len)))
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = curPC)
    (hZero : c.data.regs regZero = 0)
    (hPtrFit : c.data.regs (fR (emb len)) ≠ 0 → Fits w (bankBase + c.data.regs (fR (emb ptr))))
    (hTime : c.time + 6 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = exitPC ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∧
      c'.time ≤ c.time + 6 ∧
      c'.data.regs regALen = c.data.regs (fR (emb len)) ∧
      c'.data.regs regAPtr =
        (if c.data.regs (fR (emb len)) = 0 then bankBase
         else c.data.regs (fR (emb ptr)) + bankBase) ∧
      ∀ rg : Fin (linkRegs r_R r_A),
        rg ∉ ([regAPtr, regALen] : List (Fin (linkRegs r_R r_A))) →
        c'.data.regs rg = c.data.regs rg := by
  let hb := hStubsBase + 5 * m
  have hj  : p[curPC]?  = some (.jump hb) := hJump 0 (by simp)
  have hs2 : p[hb + 2]? = some (.branch (.eq regALen regZero) (hb + 4)) := hStub 2 (by simp [compileCallHStub])
  have hs3 : p[hb + 3]? = some (.bin .add regAPtr regAPtr (fR (emb ptr))) := hStub 3 (by simp [compileCallHStub])
  have hs4 : p[hb + 4]? = some (.jump exitPC) := hStub 4 (by simp [compileCallHStub])
  let b01 : RAMProgram (linkRegs r_R r_A) := [.const regAPtr bankBase, .copy regALen (fR (emb len))]
  have hP01 : ProgAt p hb b01 := fun j hj => by have hL : b01.length = 2 := rfl; rw [hL] at hj; rw [hStub j (by simp [compileCallHStub]; omega)]; congr 1; interval_cases j <;> rfl
  let c₀ := RAMCfg.mk hb c.data (c.time + 1) c.queries c.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₀ := by
    simpa [c₀, hpc] using exec_jump (spec := spec) c (by rw [hpc]; exact hj) (by omega)
  have e12 := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := b01) hP01 (c := c₀) rfl ⟨hBankFit, trivial⟩ (by dsimp [c₀, b01]; omega)
  let c₂ : RAMCfg (linkRegs r_R r_A) := ⟨hb + 2, straightData b01 c.data, c.time + 3, c.queries, c.touched⟩
  have hFr2 : ∀ rg, rg ∉ ([regAPtr, regALen] : List _) → c₂.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightData_regs_of_not_mem b01 c.data rg (by dsimp [b01, AutoLinkNativeRamExec.straightWrittenRegs]; exact hrg)
  have hAL2 : c₂.data.regs regALen = c.data.regs (fR (emb len)) := by
    dsimp [c₂, b01]; tc_upd; rw [Function.update_of_ne (sysReg_ne_fR 10 (by decide) (emb len)).symm]
  have hAP2 : c₂.data.regs regAPtr = bankBase := by dsimp [c₂, b01]; tc_upd
  have hZ2 : c₂.data.regs regZero = 0 := (hFr2 regZero (by simp [sysReg, Fin.ext_iff])).trans hZero
  by_cases hlen0 : c.data.regs (fR (emb len)) = 0
  · let c₄ := RAMCfg.mk (hb + 4) c₂.data (c₂.time + 1) c₂.queries c₂.touched
    let c₅ := RAMCfg.mk exitPC c₄.data (c₄.time + 1) c₄.queries c₄.touched
    have eb := exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c₂ hs2 (by rw [hAL2, hZ2, hlen0]) (by dsimp [c₂]; omega)
    have ej := exec_jump (spec := spec) (w := w) (maxTime := maxTime) c₄ hs4 (by dsimp [c₄, c₂]; omega)
    exact ⟨c₅, e0.trans (e12.trans (eb.trans ej)), rfl, rfl, rfl, rfl, by dsimp [c₅, c₄, c₂]; omega, hAL2, by dsimp [c₅, c₄]; simp [hAP2, hlen0], hFr2⟩
  · have hFP : Fits w (c.data.regs (fR (emb ptr)) + bankBase) := by rw [Nat.add_comm]; exact hPtrFit hlen0
    let c₃ := RAMCfg.mk (hb + 3) c₂.data (c₂.time + 1) c₂.queries c₂.touched
    let c₄ := RAMCfg.mk (hb + 4) (c₃.data.set regAPtr (c.data.regs (fR (emb ptr)) + bankBase)) (c₃.time + 1) c₃.queries c₃.touched
    let c₅ := RAMCfg.mk exitPC c₄.data (c₄.time + 1) c₄.queries c₄.touched
    have eb := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c₂ hs2 (by rw [hAL2, hZ2]; exact hlen0) (by dsimp [c₂]; omega)
    have ea := exec_bin (spec := spec) (w := w) (maxTime := maxTime) c₃ hs3
      (by dsimp [c₃, RAMBinOp.eval]; rw [hAP2, hFr2 _ (by simp [(sysReg_ne_fR 10 (by decide) _).symm, (sysReg_ne_fR 11 (by decide) _).symm]), Nat.add_comm])
      hFP (by dsimp [c₃, c₂]; omega)
    have ej := exec_jump (spec := spec) (w := w) (maxTime := maxTime) c₄ hs4 (by dsimp [c₄, c₃, c₂]; omega)
    exact ⟨c₅, e0.trans (e12.trans (eb.trans (ea.trans ej))), rfl, rfl, rfl, rfl, by dsimp [c₅, c₄, c₃, c₂]; omega,
      by dsimp [c₅, c₄, c₃, RAMData.set]; rw [Function.update_of_ne (sysReg_ne (by decide)), hAL2],
      by simp [c₅, c₄, RAMData.set, hlen0],
      fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; dsimp [c₅, c₄, c₃, RAMData.set]; rw [Function.update_of_ne hrg.1]; exact hFr2 rg (by simp [hrg])⟩

/-- Return-dispatcher execution for `relocCallUnit`: from `relocCallDispPC basePC p₀` with
`regRetIdx = k`, sets `fR (emb outLen_k) := regOutLen` and jumps to `basePC + callOff p₀ (pc_k + 1)`
in `≤ 2 * advDispFuel qSites.length + 2` deterministic steps. -/
theorem relocCallDisp_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r₀ r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    (emb : Fin r₀ → Fin r_R)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    (hProg : ProgAt p basePC
      (relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    {k pc_k : ℕ} {ptr len outR outLen : Fin r₀}
    (hk : k < (advQuerySitesAux 0 p₀).length)
    (hSite : (advQuerySitesAux 0 p₀)[k] = (pc_k, ptr, len, outR, outLen))
    (hFitsN : Fits w (advQuerySitesAux 0 p₀).length)
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = relocCallDispPC basePC p₀)
    (hRet : c.data.regs regRetIdx = k)
    (hTime : c.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + callOff p₀ (pc_k + 1) ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = c.touched ∧
      c'.time ≤ c.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ∧
      c'.data.regs (fR (emb outLen)) = c.data.regs regOutLen ∧
      ∀ rg : Fin (linkRegs r_R r_A),
        rg ≠ regTmp1 → rg ≠ fR (emb outLen) → c'.data.regs rg = c.data.regs rg := by
  obtain ⟨_, hTree0⟩ := ProgAt.split_append hProg
  let qSites := advQuerySitesAux 0 p₀
  let leaves := callDispLeaves (r_A := r_A) emb basePC p₀ qSites
  have hDispOff : basePC +
      (((compileCallBodyAux (r_A := r_A) emb bankBase basePC
            (basePC + (p₀.map callInstrLen).sum + 1)
            (basePC + (p₀.map callInstrLen).sum + 1 + 11 * qSites.length) faultPC p₀ 0 0 p₀ ++
          compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC
            (basePC + (p₀.map callInstrLen).sum + 1) 0 qSites) ++
        compileCallHStubsAux (r_A := r_A) emb bankBase exitPC
          (basePC + (p₀.map callInstrLen).sum + 1 + 11 * qSites.length)
          (advHaltSitesAux 0 p₀))).length =
      relocCallDispPC basePC p₀ := by
    simp [relocCallDispPC, qSites]
    omega
  have hTree : ProgAt p (relocCallDispPC basePC p₀)
      (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel qSites.length) 0
        (relocCallDispPC basePC p₀) leaves) := by
    simpa only [hDispOff, relocCallDispPC, qSites, leaves] using hTree0
  have hLL : leaves.length = qSites.length := by simp [leaves, callDispLeaves]
  have hkL : k < leaves.length := hLL ▸ hk
  have hLeafEq : leaves[k]'hkL = (fR (emb outLen), basePC + callOff p₀ (pc_k + 1)) := by
    simp only [leaves, callDispLeaves, List.getElem_map]
    rw [hSite]
  obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hval', hfr'⟩ :=
    binTreeAux_exec (spec := spec) (w := w) (maxTime := maxTime)
      regRetIdx regTmp1 regOutLen
      (sysReg_ne (by decide)) (sysReg_ne (by decide))
      (advDispFuel qSites.length) 0 (relocCallDispPC basePC p₀) leaves k hkL
      (hLL ▸ le_two_pow_advDispFuel qSites.length)
      (by simpa [hLL] using hFitsN)
      hTree c hpc (by simpa using hRet) hTime
  rw [hLeafEq] at hpc' hval' hfr'
  exact ⟨c', hc', hpc', hmem', hq', htc', ht', hval', hfr'⟩

/-- Single-step classification of `relocCallUnit` against `ramRunHaltsAt` on `p₀`. -/
inductive RelocCallStepOutcome {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (w T₀ Q₀ Sp₀ : ℕ) (ansBudget₀ : G.Domain → ℕ)
    (bankBase bankSize maxTime_L basePC qCallPC exitPC : ℕ)
    (p₀ : RAMProgram r₀) (p : RAMProgram (linkRegs r_R r_A))
    (post₀ : List Bool → RAMSnapshot r₀ → Prop)
    (fuel : ℕ) (c₀ : RAMCfg r₀) (c_L : RAMCfg (linkRegs r_R r_A)) : Prop where
  | detStep (c₀' : RAMCfg r₀) :
      ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') →
      ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀' →
      c₀'.time = c₀.time + 1 →
      c₀'.queries = c₀.queries →
      (c_L.time + 3 ≤ maxTime_L →
        ∃ c_L' : RAMCfg (linkRegs r_R r_A),
          ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c_L' ∧
          c_L'.pc = basePC + callOff p₀ c₀'.pc ∧
          (∀ i : Fin r₀, c_L'.data.regs (fR (emb i)) = c₀'.data.regs i) ∧
          (∀ rg : Fin (linkRegs r_R r_A),
            rg ≠ regTmp1 → (∀ i, rg ≠ fR (emb i)) → c_L'.data.regs rg = c_L.data.regs rg) ∧
          (∀ a < bankSize, c_L'.data.mem (bankBase + a) = c₀'.data.mem a) ∧
          (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
            c_L'.data.mem addr = c_L.data.mem addr) ∧
          c_L'.time ≤ c_L.time + 3 ∧
          c_L'.queries = c_L.queries ∧
          c_L'.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize)) →
      RelocCallStepOutcome G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
        basePC qCallPC exitPC p₀ p post₀ fuel c₀ c_L
  | randStep (d s : Fin r₀) (c₀_next : Fin (c₀.data.regs s + 1) → RAMCfg r₀) :
      p₀[c₀.pc]? = some (.rand d s) →
      c₀.time + 1 ≤ T₀ →
      ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
        ((OracleSpec.query (spec := unifSpec + G) (.inl (c₀.data.regs s)) :
            OracleComp (unifSpec + G) (Fin (c₀.data.regs s + 1))) >>=
          fun v => pure (.next (c₀_next v))) →
      (∀ v, ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun x => ∀ a ∈ x, a < bankSize)
        post₀ fuel (c₀_next v)) →
      (∀ v, (c₀_next v).time = c₀.time + 1 ∧ (c₀_next v).queries = c₀.queries ∧
        (c₀_next v).data.mem = c₀.data.mem) →
      (c_L.time + 1 ≤ maxTime_L →
        ∃ c_L_next : Fin (c₀.data.regs s + 1) → RAMCfg (linkRegs r_R r_A),
          ramExec (spec := W) w p maxTime_L c_L =
            ((OracleSpec.query (spec := unifSpec + W) (.inl (c₀.data.regs s)) :
                OracleComp (unifSpec + W) (Fin (c₀.data.regs s + 1))) >>=
              fun v => ramExec (spec := W) w p maxTime_L (c_L_next v)) ∧
          ∀ v,
            (c_L_next v).pc = basePC + callOff p₀ (c₀_next v).pc ∧
            (∀ i : Fin r₀, (c_L_next v).data.regs (fR (emb i)) = (c₀_next v).data.regs i) ∧
            (∀ rg : Fin (linkRegs r_R r_A),
              (∀ i, rg ≠ fR (emb i)) → (c_L_next v).data.regs rg = c_L.data.regs rg) ∧
            (c_L_next v).data.mem = c_L.data.mem ∧
            (c_L_next v).time = c_L.time + 1 ∧
            (c_L_next v).queries = c_L.queries ∧
            (c_L_next v).touched = c_L.touched) →
      RelocCallStepOutcome G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
        basePC qCallPC exitPC p₀ p post₀ fuel c₀ c_L
  | querySite (ptr len outR outLen : Fin r₀) (k : ℕ) (gq : G.Domain) (rem : List Bool) :
      p₀[c₀.pc]? = some (.query ptr len outR outLen) →
      (∃ hk : k < (advQuerySitesAux 0 p₀).length,
        (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen)) →
      c₀.queries + 1 ≤ Q₀ →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)),
        x < bankSize) →
      BitCodec.decode (α := G.Domain)
        (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (gq, rem) →
      (∀ ans : G.Range gq, ShortAnsAt G ansBudget₀ gq ans →
        let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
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
        Fits w bits.length ∧
        Fits w (c₀.data.regs outR + ws.length) ∧
        c₀'.time ≤ T₀ ∧
        (∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length), x < bankSize) ∧
        ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize)
          post₀ fuel c₀') →
      (Fits w k → c_L.time + 11 ≤ maxTime_L →
        ∃ c_L' : RAMCfg (linkRegs r_R r_A),
          ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c_L' ∧
          c_L'.pc = qCallPC ∧
          c_L'.data.mem = c_L.data.mem ∧
          c_L'.queries = c_L.queries ∧
          c_L'.touched = c_L.touched ∧
          c_L'.time ≤ c_L.time + 11 ∧
          c_L'.data.regs regALen = c₀.data.regs len ∧
          bankBase ≤ c_L'.data.regs regAPtr ∧
          c_L'.data.regs regAPtr + wordsFor w (c_L'.data.regs regALen) ≤ bankBase + bankSize ∧
          unpackWords w c_L'.data.mem (c_L'.data.regs regAPtr) (c_L'.data.regs regALen) =
            unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) ∧
          c_L'.data.regs regAOut =
            (if c₀.data.regs outR < bankSize then c₀.data.regs outR + bankBase else bankBase) ∧
          c_L'.data.regs regRetIdx = k ∧
          ∀ rg : Fin (linkRegs r_R r_A),
            rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List (Fin (linkRegs r_R r_A))) →
            c_L'.data.regs rg = c_L.data.regs rg) →
      RelocCallStepOutcome G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
        basePC qCallPC exitPC p₀ p post₀ fuel c₀ c_L
  | haltSite (ptr len : Fin r₀) (outBits : List Bool) (c₀' : RAMCfg r₀) :
      p₀[c₀.pc]? = some (.halt ptr len) →
      ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.halt outBits c₀') →
      outBits = unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ →
      Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) →
      (∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)),
        x < bankSize) →
      post₀ outBits ⟨c₀'.data, c₀'.touched⟩ →
      (c_L.time + 6 ≤ maxTime_L →
        ∃ c_L' : RAMCfg (linkRegs r_R r_A),
          ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c_L' ∧
          c_L'.pc = exitPC ∧
          c_L'.data.mem = c_L.data.mem ∧
          c_L'.queries = c_L.queries ∧
          c_L'.touched = c_L.touched ∧
          c_L'.time ≤ c_L.time + 6 ∧
          c_L'.data.regs regALen = c₀.data.regs len ∧
          bankBase ≤ c_L'.data.regs regAPtr ∧
          c_L'.data.regs regAPtr + wordsFor w (c_L'.data.regs regALen) ≤ bankBase + bankSize ∧
          unpackWords w c_L'.data.mem (c_L'.data.regs regAPtr) (c_L'.data.regs regALen) = outBits ∧
          ∀ rg : Fin (linkRegs r_R r_A),
            rg ∉ ([regAPtr, regALen] : List (Fin (linkRegs r_R r_A))) →
            c_L'.data.regs rg = c_L.data.regs rg) →
      RelocCallStepOutcome G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
        basePC qCallPC exitPC p₀ p post₀ fuel c₀ c_L

private theorem mem_supportAnsAt_pure_c {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansBudget : G.Domain → ℕ) {α : Type} (x : α) :
    x ∈ supportAnsAt (spec := G) ansBudget (pure x) := by
  simp [supportAnsAt]

private theorem mem_supportAnsAt_inl_c {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansBudget : G.Domain → ℕ} {α : Type} (u : ℕ)
    (k : Fin (u + 1) → OracleComp (unifSpec + G) α) (v : Fin (u + 1)) {x : α}
    (hx : x ∈ supportAnsAt (spec := G) ansBudget (k v)) :
    x ∈ supportAnsAt (spec := G) ansBudget
      ((OracleSpec.query (spec := unifSpec + G) (.inl u) :
        OracleComp (unifSpec + G) (Fin (u + 1))) >>= k) := by
  simp only [supportAnsAt, simulateQ_bind] at hx ⊢
  rw [mem_support_bind_iff]
  exact ⟨v, by simp [restrictAnsAt], hx⟩

private theorem mem_supportAnsAt_inr_c {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansBudget : G.Domain → ℕ} {α : Type} (gq : G.Domain)
    (k : G.Range gq → OracleComp (unifSpec + G) α) (ans : G.Range gq)
    (hShort : ShortAnsAt G ansBudget gq ans) {x : α}
    (hx : x ∈ supportAnsAt (spec := G) ansBudget (k ans)) :
    x ∈ supportAnsAt (spec := G) ansBudget
      ((OracleSpec.query (spec := unifSpec + G) (.inr gq) :
        OracleComp (unifSpec + G) (G.Range gq)) >>= k) := by
  simp only [supportAnsAt, simulateQ_bind] at hx ⊢
  rw [mem_support_bind_iff]
  refine ⟨ans, ?_, hx⟩
  change ans ∈ support (restrictAnsAt (spec := G) ansBudget (.inr gq))
  simp only [restrictAnsAt, support_map, Set.mem_image]
  exact ⟨⟨ans, hShort⟩, by simp, rfl⟩

private def evalCondC {r : ℕ} (cnd : RAMCond r) (regs : Fin r → ℕ) : Bool :=
  match cnd with
  | .eq i j => decide (regs i = regs j)
  | .lt i j => decide (regs i < regs j)

/-- **Universal single-step classifier for `relocCallUnit` (`relocCall_step_classify`)**:
steps `c₀` and `c_L` in lockstep across `[bankBase, bankBase + bankSize)`. -/
theorem relocCall_step_classify {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R) (hInj : Function.Injective emb)
    {w T₀ Q₀ Sp₀ : ℕ} {ansBudget₀ : G.Domain → ℕ}
    {bankBase bankSize maxTime_L basePC qCallPC exitPC faultPC : ℕ}
    {p₀ : RAMProgram r₀} {p : RAMProgram (linkRegs r_R r_A)}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {fuel : ℕ} {c₀ : RAMCfg r₀} {c_L : RAMCfg (linkRegs r_R r_A)}
    (hw : 0 < w)
    (hFitAll : bankBase + bankSize ≤ 2 ^ w)
    (hBankFit : Fits w bankBase)
    (hBankSzFit : Fits w bankSize)
    (hProg : ProgAt p basePC
      (relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC exitPC faultPC p₀))
    (hHalts : ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize)
      post₀ (fuel + 1) c₀)
    (hpcL : c_L.pc = basePC + callOff p₀ c₀.pc)
    (hZero : c_L.data.regs regZero = 0)
    (hRegs : ∀ i : Fin r₀, c_L.data.regs (fR (emb i)) = c₀.data.regs i)
    (hMem : ∀ a < bankSize, c_L.data.mem (bankBase + a) = c₀.data.mem a) :
    RelocCallStepOutcome G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
      basePC qCallPC exitPC p₀ p post₀ fuel c₀ c_L := by
  have hInjFR : Function.Injective (fun i : Fin r₀ => fR (r_A := r_A) (emb i)) :=
    fR_injective.comp hInj
  have hpc_lt : c₀.pc < p₀.length := pc_lt_length_of_ramRunHaltsAt G hHalts
  obtain ⟨_, _, _, _, hPreQ, hStep⟩ := hHalts
  obtain ⟨hP012, _⟩ := ProgAt.split_append hProg
  obtain ⟨hP01, hPHStubs0⟩ := ProgAt.split_append hP012
  obtain ⟨hPBody, hPQStubs0⟩ := ProgAt.split_append hP01
  let qStubsBase := basePC + (p₀.map callInstrLen).sum + 1
  let hStubsBase := qStubsBase + 11 * (advQuerySitesAux 0 p₀).length
  have hPQStubs : ProgAt p qStubsBase
      (compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC qStubsBase 0
        (advQuerySitesAux 0 p₀)) := by
    have hOffQ : basePC + ((p₀.map callInstrLen).sum + 1) = qStubsBase := by
      dsimp [qStubsBase]; omega
    simpa [hOffQ] using hPQStubs0
  have hPHStubs : ProgAt p hStubsBase
      (compileCallHStubsAux (r_A := r_A) emb bankBase exitPC hStubsBase
        (advHaltSitesAux 0 p₀)) := by
    have hOffH : basePC + (((p₀.map callInstrLen).sum + 1) +
        11 * (advQuerySitesAux 0 p₀).length) = hStubsBase := by
      dsimp [hStubsBase, qStubsBase]; omega
    simpa [hOffH] using hPHStubs0
  have hBodyAt := compileCallBodyAux_progAt (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase
    faultPC p₀ basePC 0 0 0 p₀ hPBody c₀.pc hpc_lt
  have hNotFault : ¬ (ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure .fault) := by
    intro hEqF
    apply hStep .fault
    rw [hEqF]
    exact mem_supportAnsAt_pure_c ansBudget₀ RAMStep.fault
  have hp₀_some : p₀[c₀.pc]? = some p₀[c₀.pc] := List.getElem?_eq_getElem hpc_lt
  have hCallSucc := callOff_succ p₀ hpc_lt
  dsimp only [callOff] at hpcL hCallSucc ⊢
  dsimp only at hBodyAt
  have mkPre1 : ramInstrPreCost w RAMMacros.none p₀[c₀.pc] c₀.data.regs = 1 → c₀.time + 1 ≤ T₀ := fun hC => by
    by_contra hNP; apply hNotFault; unfold ramStepWithin; simp [hp₀_some, hC, hNP]
  have mkH : ∀ c₀', ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') →
      ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀' := fun c₀' hSW =>
    hStep (.next c₀') (hSW ▸ mem_supportAnsAt_pure_c ansBudget₀ (RAMStep.next c₀'))
  have mkRegSet : ∀ (d : Fin r₀) (val : ℕ),
      (∀ i, (c_L.data.set (fR (emb d)) val).regs (fR (emb i)) = (c₀.data.set d val).regs i) ∧
      (∀ rg, rg ≠ regTmp1 → (∀ i, rg ≠ fR (emb i)) → (c_L.data.set (fR (emb d)) val).regs rg = c_L.data.regs rg) := fun d val =>
    ⟨fun i => by
        by_cases hi : i = d
        · subst hi; simp [RAMData.set]
        · simp [RAMData.set, Function.update_of_ne hi, Function.update_of_ne (hInjFR.ne hi), hRegs i],
     fun rg _ hrg => by simp [RAMData.set, Function.update_of_ne (hrg d)]⟩
  cases hInstr : p₀[c₀.pc] with
  | const d v =>
      have hPre0 := mkPre1 (by rw [hInstr]; rfl)
      rw [hInstr] at hBodyAt hp₀_some hCallSucc
      have hpL : p[c_L.pc]? = some (.const (fR (emb d)) v) := by rw [hpcL]; exact hBodyAt 0 (by simp [compileCallInstr])
      have hFV : Fits w v := by by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, hNF]
      let c₀' : RAMCfg r₀ := { c₀ with pc := c₀.pc + 1, data := c₀.data.set d v, time := c₀.time + 1 }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') := by unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, hFV, c₀']
      refine .detStep c₀' hSW (mkH c₀' hSW) rfl rfl fun hTL => ?_
      let c_L' : RAMCfg (linkRegs r_R r_A) := { c_L with pc := c_L.pc + 1, data := c_L.data.set (fR (emb d)) v, time := c_L.time + 1 }
      exact ⟨c_L', exec_const c_L hpL hFV (by omega), by dsimp [c_L', c₀', callOff]; simp only [callInstrLen] at hCallSucc; omega,
        (mkRegSet d v).1, (mkRegSet d v).2, hMem, fun _ _ => rfl, by dsimp [c_L']; omega, rfl, Finset.subset_union_left⟩
  | copy d s =>
      have hPre0 := mkPre1 (by rw [hInstr]; rfl)
      rw [hInstr] at hBodyAt hp₀_some hCallSucc
      have hpL : p[c_L.pc]? = some (.copy (fR (emb d)) (fR (emb s))) := by rw [hpcL]; exact hBodyAt 0 (by simp [compileCallInstr])
      let c₀' : RAMCfg r₀ := { c₀ with pc := c₀.pc + 1, data := c₀.data.set d (c₀.data.regs s), time := c₀.time + 1 }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') := by unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, c₀']
      refine .detStep c₀' hSW (mkH c₀' hSW) rfl rfl fun hTL => ?_
      let c_L' : RAMCfg (linkRegs r_R r_A) := { c_L with pc := c_L.pc + 1, data := c_L.data.set (fR (emb d)) (c₀.data.regs s), time := c_L.time + 1 }
      exact ⟨c_L', exec_copy c_L hpL (hRegs s) (by omega), by dsimp [c_L', c₀', callOff]; simp only [callInstrLen] at hCallSucc; omega,
        (mkRegSet d _).1, (mkRegSet d _).2, hMem, fun _ _ => rfl, by dsimp [c_L']; omega, rfl, Finset.subset_union_left⟩
  | bin f d j₁ j₂ =>
      have hPre0 := mkPre1 (by rw [hInstr]; rfl)
      rw [hInstr] at hBodyAt hp₀_some hCallSucc
      have hpL : p[c_L.pc]? = some (.bin f (fR (emb d)) (fR (emb j₁)) (fR (emb j₂))) := by rw [hpcL]; exact hBodyAt 0 (by simp [compileCallInstr])
      let res := f.eval (c₀.data.regs j₁) (c₀.data.regs j₂)
      have hFR : Fits w res := by by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, res, hNF]
      let c₀' : RAMCfg r₀ := { c₀ with pc := c₀.pc + 1, data := c₀.data.set d res, time := c₀.time + 1 }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') := by unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, res, hFR, c₀']
      refine .detStep c₀' hSW (mkH c₀' hSW) rfl rfl fun hTL => ?_
      let c_L' : RAMCfg (linkRegs r_R r_A) := { c_L with pc := c_L.pc + 1, data := c_L.data.set (fR (emb d)) res, time := c_L.time + 1 }
      exact ⟨c_L', exec_bin c_L hpL (by simp [RAMBinOp.eval, hRegs j₁, hRegs j₂]; rfl) hFR (by omega),
        by dsimp [c_L', c₀', callOff]; simp only [callInstrLen] at hCallSucc; omega,
        (mkRegSet d res).1, (mkRegSet d res).2, hMem, fun _ _ => rfl, by dsimp [c_L']; omega, rfl, Finset.subset_union_left⟩
  | load d a =>
      have hPre0 := mkPre1 (by rw [hInstr]; rfl)
      rw [hInstr] at hBodyAt hp₀_some hCallSucc
      let addr := c₀.data.regs a
      let c₀' : RAMCfg r₀ := RAMCfg.mk (c₀.pc + 1) (c₀.data.set d (c₀.data.mem addr)) (c₀.time + 1) c₀.queries (insert addr c₀.touched)
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') := by unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, addr, c₀']
      have hH' := mkH c₀' hSW
      have hAddrLt : addr < bankSize := by cases fuel with | zero => exact False.elim hH' | succ _ => exact hH'.2.2.2.1 addr (Finset.mem_insert_self _ _)
      have hFitAddr : Fits w (bankBase + addr) := by unfold Fits; omega
      refine .detStep c₀' hSW hH' rfl rfl fun hTL => ?_
      let bL : RAMProgram (linkRegs r_R r_A) := [.const regTmp1 bankBase, .bin .add regTmp1 (fR (emb a)) regTmp1, .load (fR (emb d)) regTmp1]
      have hPL : ProgAt p c_L.pc bL := by rw [hpcL]; simpa [compileCallInstr, bL] using hBodyAt
      have hsL := ramExec_straight (spec := W) (w := w) (maxTime := maxTime_L) (is := bL) hPL rfl
        ⟨hBankFit, by tc_upd; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm, hRegs a, Nat.add_comm]; exact hFitAddr, trivial⟩ (by dsimp [bL]; omega)
      refine ⟨_, hsL, by dsimp [c₀', callOff, bL]; simp only [callInstrLen] at hCallSucc; omega,
        fun i => by
          dsimp [bL, c₀']; tc_upd; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm, hRegs a, Nat.add_comm, hMem addr hAddrLt]
          by_cases hi : i = d
          · subst hi; simp [Function.update_self]
          · rw [Function.update_of_ne (hInjFR.ne hi), Function.update_of_ne hi, Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm, Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm, hRegs i],
        fun rg hnT1 hrg => straightData_regs_of_not_mem bL c_L.data rg (by dsimp [bL, AutoLinkNativeRamExec.straightWrittenRegs]; simp [hnT1, hrg d]),
        hMem, fun _ _ => rfl, by dsimp [bL]; omega, rfl,
        fun x hx => by
          dsimp [bL] at hx; tc_upd_at hx; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm, hRegs a, Nat.add_comm] at hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          · exact Finset.mem_union_left _ hx⟩
  | store a s =>
      have hPre0 := mkPre1 (by rw [hInstr]; rfl)
      rw [hInstr] at hBodyAt hp₀_some hCallSucc
      let addr := c₀.data.regs a; let val := c₀.data.regs s
      let c₀' : RAMCfg r₀ := RAMCfg.mk (c₀.pc + 1) ⟨c₀.data.regs, Function.update c₀.data.mem addr val⟩ (c₀.time + 1) c₀.queries (insert addr c₀.touched)
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') := by unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, addr, val, c₀']
      have hH' := mkH c₀' hSW
      have hAddrLt : addr < bankSize := by cases fuel with | zero => exact False.elim hH' | succ _ => exact hH'.2.2.2.1 addr (Finset.mem_insert_self _ _)
      have hFitAddr : Fits w (bankBase + addr) := by unfold Fits; omega
      refine .detStep c₀' hSW hH' rfl rfl fun hTL => ?_
      let bS : RAMProgram (linkRegs r_R r_A) := [.const regTmp1 bankBase, .bin .add regTmp1 (fR (emb a)) regTmp1, .store regTmp1 (fR (emb s))]
      have hPS : ProgAt p c_L.pc bS := by rw [hpcL]; simpa [compileCallInstr, bS] using hBodyAt
      have hsS := ramExec_straight (spec := W) (w := w) (maxTime := maxTime_L) (is := bS) hPS rfl
        ⟨hBankFit, by tc_upd; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm, hRegs a, Nat.add_comm]; exact hFitAddr, trivial⟩ (by dsimp [bS]; omega)
      refine ⟨_, hsS, by dsimp [c₀', callOff, bS]; simp only [callInstrLen] at hCallSucc; omega,
        fun i => (straightData_regs_of_not_mem bS c_L.data _ (by dsimp [bS, AutoLinkNativeRamExec.straightWrittenRegs]; simp [(sysReg_ne_fR 16 (by decide) _).symm])).trans (hRegs i),
        fun rg hnT1 _ => straightData_regs_of_not_mem bS c_L.data rg (by dsimp [bS, AutoLinkNativeRamExec.straightWrittenRegs]; simp [hnT1]),
        fun x hx => by
          dsimp [bS, c₀']; tc_upd; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm, Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm, Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm, hRegs a, hRegs s, Nat.add_comm]
          by_cases hxa : x = addr
          · subst hxa; simp [addr, val]
          · rw [Function.update_of_ne (by omega : bankBase + x ≠ bankBase + addr), Function.update_of_ne hxa, hMem x hx],
        fun x hx => by
          dsimp [bS]; tc_upd; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm, Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm, Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm, hRegs a, Nat.add_comm]
          exact Function.update_of_ne (by omega) _ _,
        by dsimp [bS]; omega, rfl,
        fun x hx => by
          dsimp [bS] at hx; tc_upd_at hx; rw [Function.update_of_ne (sysReg_ne_fR 16 (by decide) _).symm, hRegs a, Nat.add_comm] at hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          · exact Finset.mem_union_left _ hx⟩
  | jump t =>
      have hPre0 := mkPre1 (by rw [hInstr]; rfl)
      rw [hInstr] at hBodyAt hp₀_some hCallSucc
      have hpL : p[c_L.pc]? = some (.jump (if t < p₀.length then basePC + callOff p₀ t else faultPC)) := by rw [hpcL]; exact hBodyAt 0 (by simp [compileCallInstr])
      let c₀' : RAMCfg r₀ := { c₀ with pc := t, time := c₀.time + 1 }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') := by unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, c₀']
      have hH' := mkH c₀' hSW
      have ht_lt : t < p₀.length := pc_lt_length_of_ramRunHaltsAt G hH'
      simp only [ht_lt, ↓reduceIte] at hpL
      refine .detStep c₀' hSW hH' rfl rfl fun hTL =>
        ⟨{ c_L with pc := basePC + callOff p₀ t, time := c_L.time + 1 }, exec_jump c_L hpL (by omega), rfl,
          hRegs, fun _ _ _ => rfl, hMem, fun _ _ => rfl, by dsimp only; omega, rfl, Finset.subset_union_left⟩
  | branch cnd t =>
      have hPre0 := mkPre1 (by rw [hInstr]; rfl)
      rw [hInstr] at hBodyAt hp₀_some hCallSucc
      have hpL : p[c_L.pc]? = some (.branch (mapCond (fun i => fR (emb i)) cnd) (if t < p₀.length then basePC + callOff p₀ t else faultPC)) := by
        rw [hpcL]; exact hBodyAt 0 (by simp [compileCallInstr])
      let bVal : Bool := evalCondC cnd c₀.data.regs
      let nextPC₀ := if bVal then t else c₀.pc + 1
      let c₀' : RAMCfg r₀ := { c₀ with pc := nextPC₀, time := c₀.time + 1 }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') := by
        unfold ramStepWithin ramStep; cases cnd <;> simp [hp₀_some, ramInstrPreCost, hPre0, bVal, evalCondC, nextPC₀, c₀']
      have hH' := mkH c₀' hSW
      have hNextLt : nextPC₀ < p₀.length := pc_lt_length_of_ramRunHaltsAt G hH'
      refine .detStep c₀' hSW hH' rfl rfl fun hTL => ?_
      let c_L' : RAMCfg (linkRegs r_R r_A) := { c_L with pc := basePC + callOff p₀ nextPC₀, time := c_L.time + 1 }
      refine ⟨c_L', ramExec_det_next hpL (by simp [ramInstrPreCost]; omega) ?_ (by dsimp [c_L']; omega),
        rfl, hRegs, fun _ _ _ => rfl, hMem, fun _ _ => rfl, by dsimp [c_L']; omega, rfl, Finset.subset_union_left⟩
      cases cnd with
      | eq i j | lt i j =>
          unfold ramStep; rw [hpL]; dsimp only [mapCond]; simp only [hRegs i, hRegs j]
          have hbEq : decide _ = bVal := rfl
          rw [hbEq]; cases hb : bVal
          · simp only [c_L', nextPC₀, hb, Bool.false_eq_true, ↓reduceIte, hpcL, callOff]; simp only [callInstrLen] at hCallSucc; rw [hCallSucc, Nat.add_assoc]
          · have ht_lt : t < p₀.length := by simpa [nextPC₀, hb] using hNextLt
            simp [c_L', nextPC₀, hb, ht_lt]
  | rand d s =>
      rw [hInstr] at hBodyAt hp₀_some hCallSucc
      have hpL : p[c_L.pc]? = some (.rand (fR (emb d)) (fR (emb s))) := by
        rw [hpcL]; exact hBodyAt 0 (by simp [compileCallInstr])
      have hPre0 : c₀.time + 1 ≤ T₀ := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin; simp [hp₀_some, ramInstrPreCost, hNP]
      let c₀_next : Fin (c₀.data.regs s + 1) → RAMCfg r₀ := fun v =>
        { c₀ with pc := c₀.pc + 1, data := c₀.data.set d v.val, time := c₀.time + 1 }
      have hRandEq : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
          ((OracleSpec.query (spec := unifSpec + G) (.inl (c₀.data.regs s)) :
              OracleComp (unifSpec + G) (Fin (c₀.data.regs s + 1))) >>=
            fun v => if Fits w v.val then pure (.next (c₀_next v)) else pure .fault) := by
        unfold ramStepWithin ramStep
        simp only [hp₀_some, ramInstrPreCost, hPre0, ↓reduceIte, bind_assoc]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
        by_cases hF : Fits w v.val <;> simp [hF, hPre0, c₀_next]
      have hFitV : ∀ v : Fin (c₀.data.regs s + 1), Fits w v.val := by
        intro v
        by_contra hNF
        apply hStep .fault
        rw [hRandEq]
        refine mem_supportAnsAt_inl_c (c₀.data.regs s) _ v ?_
        simp only [hNF, ↓reduceIte]
        exact mem_supportAnsAt_pure_c ansBudget₀ RAMStep.fault
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
          ((OracleSpec.query (spec := unifSpec + G) (.inl (c₀.data.regs s)) :
              OracleComp (unifSpec + G) (Fin (c₀.data.regs s + 1))) >>=
            fun v => pure (.next (c₀_next v))) := by
        rw [hRandEq]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
        simp [hFitV v]
      have hHV : ∀ v, ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀
          (fun x => ∀ a ∈ x, a < bankSize) post₀ fuel (c₀_next v) := by
        intro v
        apply hStep (.next (c₀_next v))
        rw [hSW]
        exact mem_supportAnsAt_inl_c (c₀.data.regs s) _ v (mem_supportAnsAt_pure_c ansBudget₀ _)
      refine .randStep d s c₀_next hp₀_some hPre0 hSW hHV (fun _ => ⟨rfl, rfl, rfl⟩) fun hTL => ?_
      let c_L_next : Fin (c₀.data.regs s + 1) → RAMCfg (linkRegs r_R r_A) := fun v =>
        RAMCfg.mk (basePC + callOff p₀ (c₀.pc + 1)) (c_L.data.set (fR (emb d)) v.val)
          (c_L.time + 1) c_L.queries c_L.touched
      refine ⟨c_L_next, ?_, fun v => ⟨rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩⟩
      · rw [ramExec_step w p maxTime_L c_L (by omega)]
        unfold ramStepWithin ramStep
        simp only [hpL, ramInstrPreCost, hTL, ↓reduceIte, bind_assoc]
        rw [hRegs s]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun v _ => ?_
        simp only [hFitV v, ↓reduceIte, pure_bind, hTL]
        congr 1
        dsimp [c_L_next, callOff]
        simp only [callInstrLen] at hCallSucc
        congr 1; omega
      · intro i; by_cases hi : i = d
        · subst hi; simp [c_L_next, c₀_next, RAMData.set]
        · simp [c_L_next, c₀_next, RAMData.set, Function.update_of_ne hi,
            Function.update_of_ne (hInjFR.ne hi), hRegs i]
      · intro rg hrg; simp [c_L_next, RAMData.set, Function.update_of_ne (hrg d)]
  | «macro» m p₁ p₂ p₃ p₄ =>
      rw [hInstr] at hp₀_some
      exfalso
      apply hNotFault
      unfold ramStepWithin ramStep
      rw [hp₀_some]
      dsimp only
      split_ifs <;> simp [RAMMacros.none]
  | query ptr len outR outLen =>
      rw [hInstr] at hBodyAt hp₀_some
      obtain ⟨k, hk, hOutJump, hSiteEq⟩ := hBodyAt
      simp only [Nat.zero_add] at hOutJump hSiteEq
      unfold ramQueryPreOK at hPreQ
      rw [hp₀_some] at hPreQ
      obtain ⟨hQA, _, hMemPre⟩ := hPreQ
      have hIco : ∀ x ∈ Finset.Ico (c₀.data.regs ptr)
          (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize :=
        fun x hx => hMemPre x (Finset.mem_union_right _ hx)
      have hPreT : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin
        simp only [hp₀_some, ramInstrPreCost]
        have : ¬ (c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀) := by omega
        simp [this]
      have hFitQ : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
        by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep
        have hPreT' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
        simp [hp₀_some, ramInstrPreCost, hPreT', hNF]
      rcases hDec : BitCodec.decode (α := G.Domain)
          (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) with _ | ⟨gq, rem⟩
      · exfalso; apply hNotFault; unfold ramStepWithin ramStep
        have hPreT' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
        simp [hp₀_some, ramInstrPreCost, hPreT', hFitQ, hDec]
      · refine .querySite ptr len outR outLen k gq rem hp₀_some ⟨hk, hSiteEq⟩ hQA hPreT hFitQ
          hIco hDec ?_ ?_
        · intro ans hShort
          let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
          let ws := packBits w bits
          have hPreT' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
          let kAns : G.Range gq → OracleComp (unifSpec + G) (RAMStep r₀) := fun a =>
            let b := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')
            let wL := packBits w b
            let cN : RAMCfg r₀ :=
              { pc := c₀.pc + 1
                data := ⟨Function.update c₀.data.regs outLen b.length,
                  writeWords c₀.data.mem (c₀.data.regs outR) wL⟩
                time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + wL.length
                queries := c₀.queries + 1
                touched := c₀.touched ∪
                  Finset.Ico (c₀.data.regs ptr)
                    (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                  Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + wL.length) }
            if Fits w b.length ∧ Fits w (c₀.data.regs outR + wL.length) then
              if cN.time ≤ T₀ then pure (.next cN) else pure .fault
            else pure .fault
          have hQSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
              ((OracleSpec.query (spec := unifSpec + G) (.inr gq) :
                  OracleComp (unifSpec + G) (G.Range gq)) >>= kAns) := by
            unfold ramStepWithin ramStep
            simp only [hp₀_some, ramInstrPreCost, hPreT', ↓reduceIte, hFitQ, hDec, bind_assoc]
            refine OracleComp.bind_congr_of_forall_mem_support _ fun a _ => ?_
            dsimp only [kAns]
            by_cases h1 : Fits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q')).length ∧
                Fits w (c₀.data.regs outR +
                  (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length)
            · by_cases h2 : c₀.time + 1 + wordsFor w (c₀.data.regs len) +
                  (packBits w (BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'))).length ≤ T₀
              · simp [h1, h2, Finset.union_assoc]
              · simp [h1, h2]
            · simp [h1]
          have hFitBoth : Fits w bits.length ∧ Fits w (c₀.data.regs outR + ws.length) := by
            by_contra hNFO
            apply hStep .fault
            rw [hQSW]
            refine mem_supportAnsAt_inr_c gq kAns ans hShort ?_
            have hkF : kAns ans = pure .fault := by
              dsimp only [kAns]; exact ite_eq_right_iff.2 fun h => absurd h hNFO
            rw [hkF]; exact mem_supportAnsAt_pure_c ansBudget₀ RAMStep.fault
          have hTimeOut : c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ := by
            by_contra hNTO
            apply hStep .fault
            rw [hQSW]
            refine mem_supportAnsAt_inr_c gq kAns ans hShort ?_
            have hkF : kAns ans = pure .fault := by
              dsimp only [kAns]
              rw [ite_eq_left_iff.2 fun h => absurd hFitBoth h]
              exact ite_eq_right_iff.2 fun h => absurd h hNTO
            rw [hkF]; exact mem_supportAnsAt_pure_c ansBudget₀ RAMStep.fault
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
          have hHAns : ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀
              (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀' := by
            apply hStep (.next c₀')
            rw [hQSW]
            refine mem_supportAnsAt_inr_c gq kAns ans hShort ?_
            have hkN : kAns ans = pure (.next c₀') := by
              dsimp only [kAns]
              rw [ite_eq_left_iff.2 fun h => absurd hFitBoth h]
              exact ite_eq_left_iff.2 fun h => absurd hTimeOut h
            rw [hkN]; exact mem_supportAnsAt_pure_c ansBudget₀ (RAMStep.next c₀')
          have hOutIco : ∀ x ∈ Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + ws.length),
              x < bankSize := by
            cases fuel with
            | zero => exact False.elim hHAns
            | succ _ => exact fun x hx => hHAns.2.2.2.1 x (Finset.mem_union_right _ hx)
          exact ⟨hFitBoth.1, hFitBoth.2, hTimeOut, hOutIco, hHAns⟩
        · intro hFitK hTL
          have hStubK := compileCallQStubsAux_progAt (r_A := r_A) emb bankBase bankSize qCallPC
            qStubsBase 0 (advQuerySitesAux 0 p₀) hPQStubs k hk
          simp only [Nat.zero_add, hSiteEq] at hStubK
          have hPtrLt : c_L.data.regs (fR (emb len)) ≠ 0 →
              c_L.data.regs (fR (emb ptr)) < bankSize := by
            rw [hRegs len, hRegs ptr]
            intro hne
            have hwf_pos : 0 < wordsFor w (c₀.data.regs len) := by
              have h := wordsFor_gt_div_of_lt hw (by omega : 0 < c₀.data.regs len)
              rw [Nat.zero_div] at h
              omega
            exact hIco (c₀.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
          obtain ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hAL, hAP, hAO, hRI, hFr⟩ :=
            exec_callQStub (spec := W) emb bankBase bankSize qStubsBase qCallPC k
              (basePC + ((p₀.take c₀.pc).map callInstrLen).sum) c₀.pc ptr len outR outLen
              hFitAll hBankFit hBankSzFit hFitK hOutJump hStubK c_L hpcL hZero hPtrLt hTL
          rw [hRegs len] at hAL hAP
          rw [hRegs ptr] at hAP
          rw [hRegs outR] at hAO
          have hAP_lo : bankBase ≤ c_L'.data.regs regAPtr := by
            rw [hAP]; split_ifs <;> omega
          have hAP_hi : c_L'.data.regs regAPtr + wordsFor w (c_L'.data.regs regALen) ≤
              bankBase + bankSize := by
            rw [hAP, hAL]
            by_cases hl0 : c₀.data.regs len = 0
            · simp [hl0, wordsFor_zero]
            · simp only [hl0, ↓reduceIte]
              have hwf_pos : 0 < wordsFor w (c₀.data.regs len) := by
                have h := wordsFor_gt_div_of_lt hw (by omega : 0 < c₀.data.regs len)
                rw [Nat.zero_div] at h
                omega
              have hlast := hIco (c₀.data.regs ptr + (wordsFor w (c₀.data.regs len) - 1))
                (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
              omega
          have hUnp : unpackWords w c_L'.data.mem (c_L'.data.regs regAPtr)
              (c_L'.data.regs regALen) =
              unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len) := by
            rw [hmem', hAP, hAL]
            exact unpackWords_bank_eq hMem hIco
          exact ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hAL, hAP_lo, hAP_hi, hUnp, hAO, hRI, hFr⟩
  | halt ptr len =>
      rw [hInstr] at hBodyAt hp₀_some
      obtain ⟨m, hm, hOutJump, hSiteEq⟩ := hBodyAt
      simp only [Nat.zero_add] at hOutJump hSiteEq
      have hPreT : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin
        simp only [hp₀_some, ramInstrPreCost]
        have : ¬ (c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀) := by omega
        simp [this]
      have hPreT' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
      have hFitH : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
        by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep
        simp [hp₀_some, ramInstrPreCost, hPreT', hNF]
      let outBits := unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
      let c₀' : RAMCfg r₀ :=
        { c₀ with time := c₀.time + 1 + wordsFor w (c₀.data.regs len)
                  touched := c₀.touched ∪
                    Finset.Ico (c₀.data.regs ptr)
                      (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) }
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
          pure (.halt outBits c₀') := by
        unfold ramStepWithin ramStep
        simp [hp₀_some, ramInstrPreCost, hPreT', hPreT, hFitH, outBits, c₀']
      have hPostAll : c₀'.time ≤ T₀ ∧ c₀'.queries ≤ Q₀ ∧ c₀'.touched.card ≤ Sp₀ ∧
          (∀ x ∈ c₀'.touched, x < bankSize) ∧ post₀ outBits ⟨c₀'.data, c₀'.touched⟩ := by
        have hMemS := mem_supportAnsAt_pure_c ansBudget₀ (RAMStep.halt outBits c₀')
        rw [← hSW] at hMemS
        exact hStep (.halt outBits c₀') hMemS
      have hIco : ∀ x ∈ Finset.Ico (c₀.data.regs ptr)
          (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize :=
        fun x hx => hPostAll.2.2.2.1 x (Finset.mem_union_right _ hx)
      refine .haltSite ptr len outBits c₀' hp₀_some hSW rfl hPreT hFitH hIco
        hPostAll.2.2.2.2 fun hTL => ?_
      have hStubM := compileCallHStubsAux_progAt (r_A := r_A) emb bankBase exitPC hStubsBase
        (advHaltSitesAux 0 p₀) hPHStubs m hm
      rw [hSiteEq] at hStubM
      have hPtrFit : c_L.data.regs (fR (emb len)) ≠ 0 →
          Fits w (bankBase + c_L.data.regs (fR (emb ptr))) := by
        rw [hRegs len, hRegs ptr]
        intro hne
        have hwf_pos : 0 < wordsFor w (c₀.data.regs len) := by
          have h := wordsFor_gt_div_of_lt hw (by omega : 0 < c₀.data.regs len)
          rw [Nat.zero_div] at h
          omega
        have hpLt := hIco (c₀.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
        unfold Fits; omega
      obtain ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hAL, hAP, hFr⟩ :=
        exec_callHStub (spec := W) emb bankBase hStubsBase exitPC m
          (basePC + ((p₀.take c₀.pc).map callInstrLen).sum) c₀.pc ptr len
          hBankFit hOutJump hStubM c_L hpcL hZero hPtrFit hTL
      rw [hRegs len] at hAL hAP
      rw [hRegs ptr] at hAP
      have hAP_lo : bankBase ≤ c_L'.data.regs regAPtr := by
        rw [hAP]; split_ifs <;> omega
      have hAP_hi : c_L'.data.regs regAPtr + wordsFor w (c_L'.data.regs regALen) ≤
          bankBase + bankSize := by
        rw [hAP, hAL]
        by_cases hl0 : c₀.data.regs len = 0
        · simp [hl0, wordsFor_zero]
        · simp only [hl0, ↓reduceIte]
          have hwf_pos : 0 < wordsFor w (c₀.data.regs len) := by
            have h := wordsFor_gt_div_of_lt hw (by omega : 0 < c₀.data.regs len)
            rw [Nat.zero_div] at h
            omega
          have hlast := hIco (c₀.data.regs ptr + (wordsFor w (c₀.data.regs len) - 1))
            (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
          omega
      have hUnp : unpackWords w c_L'.data.mem (c_L'.data.regs regAPtr)
          (c_L'.data.regs regALen) = outBits := by
        rw [hmem', hAP, hAL]
        exact unpackWords_bank_eq hMem hIco
      exact ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hAL, hAP_lo, hAP_hi, hUnp, hFr⟩

end RelocCallUnit

/-! ## §3a. `CoupPure` Halting Bridge, `ProgAllowed` Certificates, `ramLoadCtxCode`,
`queryDispatch_exec_short`, and `relocCallUnit_exec_coup` -/

section PhaseCouplingEngine

/-- Every left-marginal support element of a `CoupPure` coupling is related to some right-marginal
support element. -/
theorem CoupPure.forall_support_left {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {Rel : α → β → Prop} {x : OracleComp spec α} {y : OracleComp spec β}
    (h : CoupPure Rel x y) :
    ∀ a ∈ support x, ∃ b ∈ support y, Rel a b := by
  obtain ⟨J, rfl, rfl, hJR⟩ := h
  intro a ha
  rw [support_map, Set.mem_image] at ha
  obtain ⟨⟨a', b⟩, hp, rfl⟩ := ha
  refine ⟨b, ?_, hJR (a', b) hp⟩
  rw [support_map, Set.mem_image]
  exact ⟨(a', b), hp, rfl⟩

/-- **Unified `CoupPure` → `RAMPhaseHaltsStepAt` + `eqOnAnsAt` bridge:**
proving a single `CoupPure` between `simulateQ (restrictAnsAt ansBudget) (ramExec w p T c₀)` and
`simulateQ (restrictAnsAt ansBudget) (f x)` simultaneously yields `RAMPhaseHaltsStepAt` (via
`ramRunHaltsAt_of_supportAnsAt` at space ceiling `addrMax`) and `eqOnAnsAt` on `evalOracleRAM`! -/
theorem halts_and_eqOnAnsAt_of_coup {ι : Type} (spec : OracleSpec ι)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q addrMax : ℕ} {ansBudget : spec.Domain → ℕ}
    (hNE : ShortAnsNonemptyAt spec ansBudget)
    (p : RAMProgram r) (dOut : Out) (f : In → OracleComp (unifSpec + spec) Out)
    (x : In) {c₀ : RAMCfg r}
    (hLoad : ramLoad w (RAMSnapshot.empty r) (BitCodec.encode x) = some c₀)
    (hCoup : CoupPure
      (fun o_L y =>
        ∃ (out : List Bool) (c_end : RAMCfg r) (y' : Out) (rem : List Bool),
          o_L = some (out, c_end) ∧
          c_end.time ≤ T ∧
          c_end.queries ≤ Q ∧
          (∀ a ∈ c_end.touched, a < addrMax) ∧
          BitCodec.decode (α := Out) out = some (y', rem) ∧
          y' = y)
      (simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p T c₀))
      (simulateQ (restrictAnsAt (spec := spec) ansBudget) (f x))) :
    RAMPhaseHaltsStepAt spec w p T Q addrMax ansBudget (fun _ => True)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Out) out = some (y, rem))
      (RAMSnapshot.empty r) (BitCodec.encode x) ∧
    eqOnAnsAt (spec := spec) ansBudget
      (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x) (f x) := by
  refine ⟨⟨c₀, hLoad, ?_⟩, ?_⟩
  · rw [← np_ramRunHaltsAt_iff]
    refine ramRunHaltsAt_of_supportAnsAt spec hNE (fun _ _ => trivial) fun o ho => ?_
    have ho' : o ∈ support (simulateQ (restrictAnsAt (spec := spec) ansBudget)
        (ramExec (spec := spec) w p T c₀)) := by
      dsimp only [NativePhaseReloc.supportAnsAt] at ho
      rwa [ramRunWithin_eq_ramExec w p T T c₀ (by omega)] at ho
    obtain ⟨_, -, out, c_end, y', rem, rfl, ht, hq, hAd, hDec, -⟩ :=
      CoupPure.forall_support_left hCoup o ho'
    have hSub : c_end.touched ⊆ Finset.range addrMax :=
      fun a ha => Finset.mem_range.2 (hAd a ha)
    have hCard : c_end.touched.card ≤ addrMax :=
      le_trans (Finset.card_le_card hSub) (by simp)
    exact ⟨out, c_end, rfl, ht, hq, hCard, ⟨y', rem, hDec⟩, trivial⟩
  · unfold eqOnAnsAt evalOracleRAM
    rw [ramRunPhase_eq_ramExec, hLoad]
    dsimp only
    have hL : simulateQ (restrictAnsAt (spec := spec) ansBudget)
        (ramExec (spec := spec) w p T c₀ >>= fun o =>
          match o with
          | some (out, _) =>
              match BitCodec.decode (α := Out) out with
              | some (y, _) => pure y
              | none => pure dOut
          | none => pure dOut) =
      (fun o : Option (List Bool × RAMCfg r) =>
        match o with
        | some (out, _) => decodeOrDefault dOut out
        | none => dOut) <$>
      simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p T c₀) := by
      rw [simulateQ_bind, map_eq_bind_pure_comp]
      refine bind_congr fun o => ?_
      cases o with
      | none => simp
      | some oc =>
          dsimp only [Function.comp, decodeOrDefault]
          cases BitCodec.decode (α := Out) oc.1 <;> simp
    have hMapCoup : CoupPure Eq
        ((fun o : Option (List Bool × RAMCfg r) =>
          match o with | some (out, _) => decodeOrDefault dOut out | none => dOut) <$>
          simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p T c₀))
        (simulateQ (restrictAnsAt (spec := spec) ansBudget) (f x)) := by
      simpa only [id_map] using
        (CoupPure.map
          (Rel' := Eq)
          (fun o : Option (List Bool × RAMCfg r) =>
            match o with | some (out, _) => decodeOrDefault dOut out | none => dOut)
          id hCoup fun o y ⟨out, c_end, y', rem, hO, _, _, _, hDec, hY⟩ => by
            subst hO hY
            simp [decodeOrDefault, hDec])
    exact hL.trans (CoupPure.eq hMapCoup)

/-! ### `ProgAllowed` certificates for `concatPackToACode`, `binTreeAux`, and `relocCallUnit` -/

theorem concatPackToACode_progAllowed {r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop} (basePC : ℕ)
    (hSB : regOK regSrcB = true) (hCur : regOK regCur = true)
    (hT1 : regOK regTmp1 = true) (hT2 : regOK regTmp2 = true) (hT3 : regOK regTmp3 = true)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 45 → tgtOK t) :
    ProgAllowed regOK tgtOK (concatPackToACode (r_R := r_R) (r_A := r_A) basePC) := by
  refine progAllowed_append (progAllowed_append ?_ ?_) ?_
  · simp [InstrAllowed, hSB]
  · exact streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ (basePC + 1) hSB hCur hT1 hT2 hT3
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  · exact streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ (basePC + 23) hSB hCur hT1 hT2 hT3
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
      (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))

private theorem compileCallBodyAux_progAllowed {r₀ r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (emb : Fin r₀ → Fin r_R) (bankBase basePC qStubsBase hStubsBase faultPC : ℕ)
    (p₀ : RAMProgram r₀)
    (hEmb : ∀ i, regOK (fR (emb i)) = true)
    (hT1 : regOK regTmp1 = true)
    (hFault : tgtOK faultPC)
    (hQGe : basePC ≤ qStubsBase) (hHGe : basePC ≤ hStubsBase)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) :
    ∀ (qIdx hIdx : ℕ) (rem : RAMProgram r₀),
      ProgAllowed regOK tgtOK
        (compileCallBodyAux (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase faultPC
          p₀ qIdx hIdx rem)
  | _, _, [] => by simp [compileCallBodyAux, InstrAllowed, hFault]
  | qIdx, hIdx, instr :: rest => by
      cases instr with
      | const d _ | copy d _ | bin _ d _ _ | rand d _ =>
          simp only [compileCallBodyAux, compileCallInstr]
          exact progAllowed_append (by simp [InstrAllowed, hEmb d])
            (compileCallBodyAux_progAllowed emb bankBase basePC qStubsBase hStubsBase faultPC p₀
              hEmb hT1 hFault hQGe hHGe hGe qIdx hIdx rest)
      | load d _ =>
          simp only [compileCallBodyAux, compileCallInstr]
          exact progAllowed_append (by simp [InstrAllowed, hT1, hEmb d])
            (compileCallBodyAux_progAllowed emb bankBase basePC qStubsBase hStubsBase faultPC p₀
              hEmb hT1 hFault hQGe hHGe hGe qIdx hIdx rest)
      | store _ _ =>
          simp only [compileCallBodyAux, compileCallInstr]
          exact progAllowed_append (by simp [InstrAllowed, hT1])
            (compileCallBodyAux_progAllowed emb bankBase basePC qStubsBase hStubsBase faultPC p₀
              hEmb hT1 hFault hQGe hHGe hGe qIdx hIdx rest)
      | «macro» _ _ _ _ _ =>
          simp only [compileCallBodyAux, compileCallInstr]
          exact progAllowed_append (by simp [InstrAllowed, hFault])
            (compileCallBodyAux_progAllowed emb bankBase basePC qStubsBase hStubsBase faultPC p₀
              hEmb hT1 hFault hQGe hHGe hGe qIdx hIdx rest)
      | jump t =>
          simp only [compileCallBodyAux, compileCallInstr]
          have hT : tgtOK (if t < p₀.length then basePC + callOff p₀ t else faultPC) := by
            split_ifs with ht <;> [exact hGe _ (by omega); exact hFault]
          exact progAllowed_append (by simp [InstrAllowed, hT])
            (compileCallBodyAux_progAllowed emb bankBase basePC qStubsBase hStubsBase faultPC p₀
              hEmb hT1 hFault hQGe hHGe hGe qIdx hIdx rest)
      | branch _ t =>
          simp only [compileCallBodyAux, compileCallInstr]
          have hT : tgtOK (if t < p₀.length then basePC + callOff p₀ t else faultPC) := by
            split_ifs with ht <;> [exact hGe _ (by omega); exact hFault]
          exact progAllowed_append (by simp [InstrAllowed, hT])
            (compileCallBodyAux_progAllowed emb bankBase basePC qStubsBase hStubsBase faultPC p₀
              hEmb hT1 hFault hQGe hHGe hGe qIdx hIdx rest)
      | query _ _ _ _ =>
          simp only [compileCallBodyAux, compileCallInstr]
          exact progAllowed_append (by simp [InstrAllowed, hGe (qStubsBase + 11 * qIdx) (by omega)])
            (compileCallBodyAux_progAllowed emb bankBase basePC qStubsBase hStubsBase faultPC p₀
              hEmb hT1 hFault hQGe hHGe hGe (qIdx + 1) hIdx rest)
      | halt _ _ =>
          simp only [compileCallBodyAux, compileCallInstr]
          exact progAllowed_append (by simp [InstrAllowed, hGe (hStubsBase + 5 * hIdx) (by omega)])
            (compileCallBodyAux_progAllowed emb bankBase basePC qStubsBase hStubsBase faultPC p₀
              hEmb hT1 hFault hQGe hHGe hGe qIdx (hIdx + 1) rest)

private theorem compileCallQStubsAux_progAllowed {r₀ r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (emb : Fin r₀ → Fin r_R) (bankBase bankSize qCallPC : ℕ)
    (hAP : regOK regAPtr = true) (hAL : regOK regALen = true)
    (hAO : regOK regAOut = true) (hRI : regOK regRetIdx = true) (hT1 : regOK regTmp1 = true)
    (hQCall : tgtOK qCallPC) :
    ∀ (stubPC k : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀ × Fin r₀ × Fin r₀)),
      (∀ t, stubPC ≤ t → tgtOK t) →
      ProgAllowed regOK tgtOK
        (compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC stubPC k sites)
  | _, _, [], _ => by simp [compileCallQStubsAux]
  | stubPC, k, (_, _, _, _, _) :: rest, hGe => by
      simp only [compileCallQStubsAux]
      refine progAllowed_append ?_
        (compileCallQStubsAux_progAllowed emb bankBase bankSize qCallPC hAP hAL hAO hRI hT1 hQCall
          (stubPC + 11) (k + 1) rest fun t ht => hGe t (by omega))
      simp [compileCallQStub, InstrAllowed, hAP, hAL, hAO, hRI, hT1, hQCall,
        hGe (stubPC + 4) (by omega), hGe (stubPC + 8) (by omega), hGe (stubPC + 9) (by omega)]

private theorem compileCallHStubsAux_progAllowed {r₀ r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (emb : Fin r₀ → Fin r_R) (bankBase exitPC : ℕ)
    (hAP : regOK regAPtr = true) (hAL : regOK regALen = true)
    (hExit : tgtOK exitPC) :
    ∀ (stubPC : ℕ) (sites : List (ℕ × Fin r₀ × Fin r₀)),
      (∀ t, stubPC ≤ t → tgtOK t) →
      ProgAllowed regOK tgtOK (compileCallHStubsAux (r_A := r_A) emb bankBase exitPC stubPC sites)
  | _, [], _ => by simp [compileCallHStubsAux]
  | stubPC, (_, _, _) :: rest, hGe => by
      simp only [compileCallHStubsAux]
      refine progAllowed_append ?_
        (compileCallHStubsAux_progAllowed emb bankBase exitPC hAP hAL hExit (stubPC + 5) rest
          fun t ht => hGe t (by omega))
      simp [compileCallHStub, InstrAllowed, hAP, hAL, hExit, hGe (stubPC + 4) (by omega)]

/-- **`ProgAllowed` certificate for `relocCallUnit`:** contains zero `.query`s, writes no protected
cap register, and jumps only to `≥ basePC` or `{qCallPC, exitPC, faultPC}`. -/
theorem relocCallUnit_progAllowed {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p₀ : RAMProgram r₀)
    {tgtOK : ℕ → Prop}
    (hQCall : tgtOK qCallPC) (hExit : tgtOK exitPC) (hFault : tgtOK faultPC)
    (hGe : ∀ t, basePC ≤ t → tgtOK t) :
    ProgAllowed (fun rg => !isProtectedCapReg rg) tgtOK
      (relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC exitPC faultPC p₀) := by
  have hEmb : ∀ i, (!isProtectedCapReg (fR (r_A := r_A) (emb i))) = true := by
    intro i; simp [not_isProtectedCapReg_fR]
  have hAP : (!isProtectedCapReg (regAPtr (r_R := r_R) (r_A := r_A))) = true := rfl
  have hAL : (!isProtectedCapReg (regALen (r_R := r_R) (r_A := r_A))) = true := rfl
  have hAO : (!isProtectedCapReg (regAOut (r_R := r_R) (r_A := r_A))) = true := rfl
  have hRI : (!isProtectedCapReg (regRetIdx (r_R := r_R) (r_A := r_A))) = true := rfl
  have hT1 : (!isProtectedCapReg (regTmp1 (r_R := r_R) (r_A := r_A))) = true := rfl
  dsimp only [relocCallUnit]
  refine progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_
  · exact compileCallBodyAux_progAllowed (regOK := fun rg => !isProtectedCapReg rg)
      emb bankBase basePC _ _ faultPC p₀ hEmb hT1 hFault (by omega) (by omega) hGe 0 0 p₀
  · exact compileCallQStubsAux_progAllowed (regOK := fun rg => !isProtectedCapReg rg)
      emb bankBase bankSize qCallPC hAP hAL hAO hRI hT1 hQCall _ 0 _ fun t ht => hGe t (by omega)
  · exact compileCallHStubsAux_progAllowed (regOK := fun rg => !isProtectedCapReg rg)
      emb bankBase exitPC hAP hAL hExit _ _ fun t ht => hGe t (by omega)
  · refine binTreeAux_progAllowed (regOK := fun rg => !isProtectedCapReg rg)
      regRetIdx regTmp1 regOutLen hT1 _ 0 _ _ ?_ fun t ht => hGe t (by omega)
    intro x hx
    dsimp only [callDispLeaves] at hx
    obtain ⟨⟨pc, _, _, _, outLen⟩, _, rfl⟩ := List.mem_map.1 hx
    exact ⟨hEmb outLen, hGe _ (by omega)⟩

/-! ### `ramLoadCtxCode`: `ctxBits ++ srcBits` bank input loader via `concatPackToACode` -/

/-- Load `ctxBits ++ srcBits` (`ctxBits = unpackWords w mem ctxPtr ctxLen`,
`srcBits = unpackWords w mem (regs regOutPtr) (regs regOutLen)`) into `mem[regs regBank ..]` in
`ramLoad` layout `(ctxLen + srcLen) :: packBits w (ctxBits ++ srcBits)` (`50` instructions,
`≤ 21 * (ctxLen + srcLen) + 10` steps, `0` `.query`s). -/
@[expose] def ramLoadCtxCode {r_R r_A : ℕ} (ctxPtr ctxLen : ℕ) (basePC : ℕ) :
    RAMProgram (linkRegs r_R r_A) :=
  [ .const regStage ctxPtr,
    .const regALen ctxLen,
    .bin .add regTmp1 regALen regOutLen,
    .store regBank regTmp1,
    .bin .add regAOut regBank regOne ] ++
  concatPackToACode (basePC + 5)

@[simp] theorem ramLoadCtxCode_length {r_R r_A : ℕ} (ctxPtr ctxLen basePC : ℕ) :
    (ramLoadCtxCode (r_R := r_R) (r_A := r_A) ctxPtr ctxLen basePC).length = 50 := rfl

theorem ramLoadCtxCode_progAllowed {r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (ctxPtr ctxLen basePC : ℕ)
    (hStg : regOK regStage = true) (hAL : regOK regALen = true) (hAO : regOK regAOut = true)
    (hSB : regOK regSrcB = true) (hCur : regOK regCur = true)
    (hT1 : regOK regTmp1 = true) (hT2 : regOK regTmp2 = true) (hT3 : regOK regTmp3 = true)
    (hIn : ∀ t, basePC ≤ t → t ≤ basePC + 50 → tgtOK t) :
    ProgAllowed regOK tgtOK (ramLoadCtxCode (r_R := r_R) (r_A := r_A) ctxPtr ctxLen basePC) := by
  refine progAllowed_append (by simp [InstrAllowed, hStg, hAL, hAO, hT1]) ?_
  exact concatPackToACode_progAllowed (basePC + 5) hSB hCur hT1 hT2 hT3
    fun t ht1 ht2 => hIn t (by omega) (by omega)

theorem ramLoadCtxCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w maxTime ctxPtr ctxLen basePC : ℕ}
    {p : RAMProgram (linkRegs r_R r_A)}
    (hw : 0 < w)
    (hProg : ProgAt p basePC (ramLoadCtxCode (r_R := r_R) (r_A := r_A) ctxPtr ctxLen basePC))
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1) (hW : c.data.regs regW = w)
    (hFitCPtr : Fits w ctxPtr) (hFitCLen : Fits w ctxLen)
    (hFitCAddr : Fits w (ctxPtr + wordsFor w ctxLen))
    (hFitSLen : Fits w (c.data.regs regOutLen))
    (hFitSAddr : Fits w (c.data.regs regOutPtr + wordsFor w (c.data.regs regOutLen)))
    (hFitTotLen : Fits w (ctxLen + c.data.regs regOutLen))
    (hFitBank : Fits w (c.data.regs regBank + 1 + wordsFor w (ctxLen + c.data.regs regOutLen)))
    (hDisjC : ctxPtr + wordsFor w ctxLen ≤ c.data.regs regBank ∨
      c.data.regs regBank + 1 + wordsFor w ctxLen ≤ ctxPtr)
    (hDisjS : c.data.regs regOutPtr + wordsFor w (c.data.regs regOutLen) ≤ c.data.regs regBank ∨
      c.data.regs regBank + 1 + wordsFor w (ctxLen + c.data.regs regOutLen) ≤ c.data.regs regOutPtr)
    (hTime : c.time + (21 * (ctxLen + c.data.regs regOutLen) + 10) ≤ maxTime) :
    let ctxBits := unpackWords w c.data.mem ctxPtr ctxLen
    let srcBits := unpackWords w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen)
    let allBits := ctxBits ++ srcBits
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 50 ∧
      c'.data.mem = writeWords c.data.mem (c.data.regs regBank) (allBits.length :: packBits w allBits) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ insert (c.data.regs regBank) c.touched ∪
        Finset.Ico ctxPtr (ctxPtr + wordsFor w ctxLen) ∪
        Finset.Ico (c.data.regs regOutPtr)
          (c.data.regs regOutPtr + wordsFor w (c.data.regs regOutLen)) ∪
        Finset.Ico (c.data.regs regBank + 1)
          (c.data.regs regBank + 1 + wordsFor w (ctxLen + c.data.regs regOutLen)) ∧
      c'.time ≤ c.time + (21 * (ctxLen + c.data.regs regOutLen) + 10) ∧
      ∀ rg : Fin (linkRegs r_R r_A),
        rg ∉ ([regStage, regALen, regAOut, regSrcB, regCur, regTmp1, regTmp2, regTmp3] :
          List (Fin (linkRegs r_R r_A))) →
        c'.data.regs rg = c.data.regs rg := by
  obtain ⟨hPre, hCat⟩ := ProgAt.split_append hProg
  have hFitB1 : Fits w (c.data.regs regBank + 1) := by unfold Fits at hFitBank ⊢; omega
  let pre5 : RAMProgram (linkRegs r_R r_A) :=
    [ .const regStage ctxPtr, .const regALen ctxLen, .bin .add regTmp1 regALen regOutLen,
      .store regBank regTmp1, .bin .add regAOut regBank regOne ]
  have hsPre := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := pre5) hPre hpc
    ⟨hFitCPtr, hFitCLen, by tc_upd; exact hFitTotLen, by tc_upd; rw [hOne]; exact hFitB1, trivial⟩ (by dsimp [pre5]; omega)
  let c₅ : RAMCfg (linkRegs r_R r_A) := ⟨basePC + 5, straightData pre5 c.data, c.time + 5, c.queries, insert (c.data.regs regBank) c.touched⟩
  have hTc5 : straightTouched pre5 c.data c.touched = insert (c.data.regs regBank) c.touched := by dsimp [pre5]; tc_upd
  have hsPre' : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₅ := by rw [hsPre, hTc5]; rfl
  have hFr5 : ∀ rg, rg ∉ ([regStage, regALen, regTmp1, regAOut] : List _) → c₅.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightData_regs_of_not_mem pre5 c.data rg (by dsimp [pre5, AutoLinkNativeRamExec.straightWrittenRegs]; exact hrg)
  have hStg5 : c₅.data.regs regStage = ctxPtr := by dsimp [c₅, pre5]; tc_upd
  have hAL5 : c₅.data.regs regALen = ctxLen := by dsimp [c₅, pre5]; tc_upd
  have hAO5 : c₅.data.regs regAOut = c.data.regs regBank + 1 := by dsimp [c₅, pre5]; tc_upd; rw [hOne]
  have hOP5 : c₅.data.regs regOutPtr = c.data.regs regOutPtr := hFr5 regOutPtr (by simp [sysReg, Fin.ext_iff])
  have hOL5 : c₅.data.regs regOutLen = c.data.regs regOutLen := hFr5 regOutLen (by simp [sysReg, Fin.ext_iff])
  have hZ5 : c₅.data.regs regZero = 0 := (hFr5 regZero (by simp [sysReg, Fin.ext_iff])).trans hZero
  have hO5 : c₅.data.regs regOne = 1 := (hFr5 regOne (by simp [sysReg, Fin.ext_iff])).trans hOne
  have hW5 : c₅.data.regs regW = w := (hFr5 regW (by simp [sysReg, Fin.ext_iff])).trans hW
  have hMem5 : c₅.data.mem = Function.update c.data.mem (c.data.regs regBank) (ctxLen + c.data.regs regOutLen) := by dsimp [c₅, pre5]; tc_upd
  have hUnpC : unpackWords w c₅.data.mem ctxPtr ctxLen = unpackWords w c.data.mem ctxPtr ctxLen :=
    unpackWords_congr w ctxPtr ctxLen fun j hj => by rw [hMem5]; exact Function.update_of_ne (by rcases hDisjC with h | h <;> omega) _ _
  have hUnpS : unpackWords w c₅.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) = unpackWords w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) :=
    unpackWords_congr w (c.data.regs regOutPtr) (c.data.regs regOutLen) fun j hj => by
      have hle : wordsFor w ctxLen ≤ wordsFor w (ctxLen + c.data.regs regOutLen) := wordsFor_mono w (Nat.le_add_right _ _)
      rw [hMem5]; exact Function.update_of_ne (by rcases hDisjS with h | h <;> omega) _ _
  obtain ⟨c', hc', hpc', _, hmem', hq', htc', ht', hrg'⟩ :=
    concatPackToACode_exec (spec := spec) (w := w) (maxTime := maxTime) hw (by simpa using hCat) c₅ rfl hZ5 hO5 hW5
      (by rw [hStg5, hAL5, hAO5]; rcases hDisjC with h | h <;> [left; right] <;> omega)
      (by rw [hOP5, hOL5, hAO5, hAL5]; rcases hDisjS with h | h <;> [left; right] <;> omega)
      (by rw [hAL5]; exact hFitCLen) (by rw [hStg5, hAL5]; exact hFitCAddr) (by rw [hOL5]; exact hFitSLen)
      (by rw [hOP5, hOL5]; exact hFitSAddr) (by rw [hAL5, hOL5]; exact hFitTotLen)
      (by rw [hAO5, hAL5, hOL5]; simpa [Nat.add_assoc] using hFitBank) (by rw [hAL5, hOL5]; dsimp [c₅]; omega)
  dsimp only
  let ctxBits := unpackWords w c.data.mem ctxPtr ctxLen; let srcBits := unpackWords w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen)
  have hLenAll : (ctxBits ++ srcBits).length = ctxLen + c.data.regs regOutLen := by rw [List.length_append, unpackWords_length hw, unpackWords_length hw]
  refine ⟨c', hsPre'.trans hc', by omega, ?_, hq', by rw [hStg5, hAL5, hOP5, hOL5, hAO5] at htc'; simpa [c₅, Finset.union_assoc] using htc',
    by rw [hAL5, hOL5] at ht'; dsimp [c₅] at ht'; omega, fun rg hrg => ?_⟩
  · rw [hmem', hStg5, hAL5, hOP5, hOL5, hAO5, hUnpC, hUnpS, hMem5, ← hLenAll, ← writeWords_cons]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rw [hrg' rg (by simp [hrg])]; exact hFr5 rg (by simp [hrg])

/-! ### `queryDispatch_exec_short`: executing `queryDispatchCode w (2 ^ w - 1) mode` under `0 < cap` -/

theorem queryDispatch_exec_short {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w maxTime abortPC dPC : ℕ} {mode : CapMode}
    {p : RAMProgram (linkRegs r_R r_A)} {clsL : Fin 4}
    {q : spec.Domain} {rem : List Bool} {ansBudget : spec.Domain → ℕ}
    (hw : 2 ≤ w)
    (hNotU : mode ≠ .uncapped)
    (hCls : clsL.val < modeNumClasses mode)
    (hProg : ProgAt p dPC (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC dPC))
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = dPC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (hCapPos : 0 < c.data.regs (capReg clsL))
    (hCapFit : Fits w (c.data.regs (capReg clsL)))
    (hLenFit : Fits w (c.data.regs regALen))
    (hInFit : Fits w (c.data.regs regTmp1 + wordsFor w (c.data.regs regALen)))
    (hMemW0 : c.data.mem (c.data.regs regTmp1) < 2 ^ w)
    (hTag : leafBitTag mode clsL (c.data.mem (c.data.regs regTmp1)))
    (hDec : BitCodec.decode (α := spec.Domain)
      (unpackWords w c.data.mem (c.data.regs regTmp1) (c.data.regs regALen)) = some (q, rem))
    (hAnsFit : ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
      let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      Fits w bits.length ∧ Fits w (c.data.regs regTmp2 + (packBits w bits).length) ∧
      c.time + 12 + wordsFor w (c.data.regs regALen) + (packBits w bits).length ≤ maxTime)
    (hPreTime : c.time + 12 + wordsFor w (c.data.regs regALen) ≤ maxTime) :
    ∃ nextC : { a : spec.Range q // ShortAnsAt spec ansBudget q a } →
        RAMCfg (linkRegs r_R r_A),
      simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p maxTime c) =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
          OracleComp (unifSpec + specAnsAt spec ansBudget)
            { a : spec.Range q // ShortAnsAt spec ansBudget q a }) >>= fun ans =>
          simulateQ (restrictAnsAt (spec := spec) ansBudget)
            (ramExec (spec := spec) w p maxTime (nextC ans))) ∧
      ∀ ans : { a : spec.Range q // ShortAnsAt spec ansBudget q a },
        let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
        (nextC ans).pc = dPC + queryDispatchLen mode ∧
        (nextC ans).data.regs regOutLen = bits.length ∧
        (nextC ans).data.regs (capReg clsL) = c.data.regs (capReg clsL) - 1 ∧
        (∀ rg : Fin (linkRegs r_R r_A),
          rg ∉ ([regOutLen, capReg clsL, regCur, regTmp3] : List _) →
          (nextC ans).data.regs rg = c.data.regs rg) ∧
        (nextC ans).data.mem = writeWords c.data.mem (c.data.regs regTmp2) (packBits w bits) ∧
        (nextC ans).queries = c.queries + 1 ∧
        (nextC ans).touched ⊆ insert (c.data.regs regTmp1) c.touched ∪
          Finset.Ico (c.data.regs regTmp1)
            (c.data.regs regTmp1 + wordsFor w (c.data.regs regALen)) ∪
          Finset.Ico (c.data.regs regTmp2)
            (c.data.regs regTmp2 + (packBits w bits).length) ∧
        (nextC ans).time ≤ c.time + 12 + wordsFor w (c.data.regs regALen) +
          (packBits w bits).length := by
  have hd0 : p[dPC]? = some (.const regTmp3 (min (2 ^ w - 1) (2 ^ w - 1))) := by
    have h := hProg 0 (by rw [queryDispatchCode_length]; cases mode <;> decide)
    rw [Nat.add_zero] at h
    cases mode <;> simpa [queryDispatchCode] using h
  have hd1 : p[dPC + 1]? = some (.branch (.lt regTmp3 regALen) abortPC) := by
    have h := hProg 1 (by rw [queryDispatchCode_length]; cases mode <;> decide)
    cases mode <;> simpa [queryDispatchCode] using h
  let c₁ := RAMCfg.mk (dPC + 1) (c.data.set regTmp3 (2 ^ w - 1)) (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
    rw [Nat.min_self] at hd0
    have hF : Fits w (2 ^ w - 1) := by unfold Fits; have := Nat.two_pow_pos w; omega
    simpa [c₁, hpc] using exec_const (spec := spec) c (by rw [hpc]; exact hd0) hF (by omega)
  have hNotLt : ¬ (2 ^ w - 1 < c.data.regs regALen) := by unfold Fits at hLenFit; omega
  let c₂ := RAMCfg.mk (dPC + 2) c₁.data (c₁.time + 1) c₁.queries c₁.touched
  have hs1 : ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ := by
    have h := exec_branch_lt_false (spec := spec) (w := w) (maxTime := maxTime) c₁ hd1
      (by simp [c₁, RAMData.set,
            Function.update_of_ne (sysReg_ne (by decide) : regALen ≠ regTmp3), hNotLt])
      (by dsimp [c₁]; omega)
    simpa [c₂, show dPC + 1 + 1 = dPC + 2 by omega] using h
  obtain ⟨c₃, hs2, hpc3, hLeafP, hmem3, hq3, htc3, ht3, hrg3⟩ :=
    queryDispatch_tree_exec (spec := spec) (w := w) (n_q := 2 ^ w - 1) (maxTime := maxTime)
      hw hNotU hCls hProg c₂ rfl (by dsimp [c₂, c₁]; omega)
      (by simp [c₂, c₁, RAMData.set,
            Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp3), hZero])
      (by simp [c₂, c₁, RAMData.set,
            Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp3), hOne])
      (by simp [c₂, c₁, RAMData.set,
            Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regTmp3), hMemW0])
      (by simpa [c₂, c₁, RAMData.set,
            Function.update_of_ne (sysReg_ne (by decide) : regTmp1 ≠ regTmp3)] using hTag)
  have hRegKeep : ∀ rg : Fin (linkRegs r_R r_A), rg ≠ regCur → rg ≠ regTmp3 →
      c₃.data.regs rg = c.data.regs rg := by
    intro rg h1 h2
    rw [hrg3 rg h1 h2]
    simp [c₂, c₁, RAMData.set, Function.update_of_ne h2]
  have hCap3 : c₃.data.regs (capReg clsL) = c.data.regs (capReg clsL) :=
    hRegKeep (capReg clsL)
      (capReg_ne_sys clsL (k := 19) (by decide) (by decide) (by decide) (by decide))
      (capReg_ne_sys clsL (k := 18) (by decide) (by decide) (by decide) (by decide))
  have hZ3 : c₃.data.regs regZero = 0 :=
    (hRegKeep regZero (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hZero
  have hO3 : c₃.data.regs regOne = 1 :=
    (hRegKeep regOne (sysReg_ne (by decide)) (sysReg_ne (by decide))).trans hOne
  have hT1_3 : c₃.data.regs regTmp1 = c.data.regs regTmp1 :=
    hRegKeep regTmp1 (sysReg_ne (by decide)) (sysReg_ne (by decide))
  have hT2_3 : c₃.data.regs regTmp2 = c.data.regs regTmp2 :=
    hRegKeep regTmp2 (sysReg_ne (by decide)) (sysReg_ne (by decide))
  have hAL3 : c₃.data.regs regALen = c.data.regs regALen :=
    hRegKeep regALen (sysReg_ne (by decide)) (sysReg_ne (by decide))
  have hMem3Eq : c₃.data.mem = c.data.mem := hmem3
  let lPC := dPC + leafOff mode clsL
  have hl0 : p[lPC]? = some (.branch (.eq (capReg clsL) regZero) abortPC) := hLeafP 0 (by simp)
  have hl1 : p[lPC + 1]? = some (.bin .sub (capReg clsL) (capReg clsL) regOne) := hLeafP 1 (by simp)
  have hl2 : p[lPC + 2]? = some (.query regTmp1 regALen regTmp2 regOutLen) := hLeafP 2 (by simp)
  have hl3 : p[lPC + 3]? = some (.jump (dPC + queryDispatchLen mode)) := hLeafP 3 (by simp)
  let c₄ := RAMCfg.mk (lPC + 1) c₃.data (c₃.time + 1) c₃.queries c₃.touched
  have hs3 : ramExec (spec := spec) w p maxTime c₃ = ramExec (spec := spec) w p maxTime c₄ := by
    have hne : c₃.data.regs (capReg clsL) ≠ c₃.data.regs regZero := by rw [hCap3, hZ3]; omega
    simpa [c₄, hpc3, lPC] using exec_branch_eq_false (spec := spec) c₃
      (by rw [hpc3]; exact hl0) hne (by dsimp [c₂, c₁] at ht3; omega)
  let c₅ := RAMCfg.mk (lPC + 2) (c₄.data.set (capReg clsL) (c.data.regs (capReg clsL) - 1))
    (c₄.time + 1) c₄.queries c₄.touched
  have hSubFit : Fits w (c.data.regs (capReg clsL) - 1) := by
    unfold Fits at hCapFit ⊢; omega
  have hs4 : ramExec (spec := spec) w p maxTime c₄ = ramExec (spec := spec) w p maxTime c₅ :=
    exec_bin c₄ hl1 (by simp [c₄, RAMBinOp.eval, hCap3, hO3]) hSubFit
      (by dsimp [c₄, c₂, c₁] at ht3 ⊢; omega)
  have hT1_5 : c₅.data.regs regTmp1 = c.data.regs regTmp1 := by
    change Function.update c₃.data.regs (capReg clsL) _ regTmp1 = _
    rw [Function.update_of_ne
      ((capReg_ne_sys clsL (k := 16) (by decide) (by decide) (by decide) (by decide)).symm), hT1_3]
  have hT2_5 : c₅.data.regs regTmp2 = c.data.regs regTmp2 := by
    change Function.update c₃.data.regs (capReg clsL) _ regTmp2 = _
    rw [Function.update_of_ne
      ((capReg_ne_sys clsL (k := 17) (by decide) (by decide) (by decide) (by decide)).symm), hT2_3]
  have hAL_5 : c₅.data.regs regALen = c.data.regs regALen := by
    change Function.update c₃.data.regs (capReg clsL) _ regALen = _
    rw [Function.update_of_ne
      ((capReg_ne_sys clsL (k := 11) (by decide) (by decide) (by decide) (by decide)).symm), hAL3]
  have hMem5 : c₅.data.mem = c.data.mem := hMem3Eq
  have hTime5 : c₅.time ≤ c.time + 10 := by dsimp [c₅, c₄, c₂, c₁] at ht3 ⊢; omega
  let nw := wordsFor w (c.data.regs regALen)
  let c₆ : { a : spec.Range q // ShortAnsAt spec ansBudget q a } → RAMCfg (linkRegs r_R r_A) :=
    fun ans =>
      let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
      let ws := packBits w bits
      { pc := lPC + 3
        data := ⟨Function.update c₅.data.regs regOutLen bits.length,
          writeWords c.data.mem (c.data.regs regTmp2) ws⟩
        time := c₅.time + 1 + nw + ws.length
        queries := c₅.queries + 1
        touched := c₅.touched ∪ Finset.Ico (c.data.regs regTmp1) (c.data.regs regTmp1 + nw) ∪
          Finset.Ico (c.data.regs regTmp2) (c.data.regs regTmp2 + ws.length) }
  let nextC : { a : spec.Range q // ShortAnsAt spec ansBudget q a } → RAMCfg (linkRegs r_R r_A) :=
    fun ans => { c₆ ans with pc := dPC + queryDispatchLen mode, time := (c₆ ans).time + 1 }
  have hStepQ : simulateQ (restrictAnsAt (spec := spec) ansBudget)
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c₅) =
    ((OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
      OracleComp (unifSpec + specAnsAt spec ansBudget)
        { a : spec.Range q // ShortAnsAt spec ansBudget q a }) >>= fun ans =>
      pure (.next (c₆ ans))) := by
    have hPre5 : c₅.time + (1 + nw) ≤ maxTime := by omega
    have hpc5 : c₅.pc = lPC + 2 := rfl
    unfold ramStepWithin ramStep
    simp only [hpc5, hl2, ramInstrPreCost, hAL_5, nw, hPre5, ↓reduceIte, hT1_5, hT2_5, hMem5,
      hInFit, hDec, bind_assoc, simulateQ_bind]
    change (Subtype.val <$>
        (OracleSpec.query (spec := unifSpec + specAnsAt spec ansBudget) (.inr q) :
          OracleComp (unifSpec + specAnsAt spec ansBudget)
            { a : spec.Range q // ShortAnsAt spec ansBudget q a })) >>= _ = _
    rw [map_eq_bind_pure_comp, bind_assoc]
    simp only [Function.comp_apply, pure_bind]
    refine bind_congr fun ans => ?_
    obtain ⟨hFB, hFO, hTAns⟩ := hAnsFit ans
    have hPostT : c₅.time + 1 + nw +
        (packBits w (BitCodec.encode (⟨q, ans.1⟩ : Σ q', spec.Range q'))).length ≤ maxTime := by
      omega
    simp [hFB, hFO, hPostT, c₆, c₅, nw]
  refine ⟨nextC, ?_, fun ans => ?_⟩
  · have hc5_lt : c₅.time < maxTime := by omega
    rw [hs0, hs1, hs2, hs3, hs4, ramExec_step w p maxTime c₅ hc5_lt, simulateQ_bind, hStepQ,
      bind_assoc]
    refine bind_congr fun ans => ?_
    obtain ⟨_, _, hTAns⟩ := hAnsFit ans
    rw [pure_bind]
    have hjmp : ramExec (spec := spec) w p maxTime (c₆ ans) =
        ramExec (spec := spec) w p maxTime (nextC ans) :=
      exec_jump (c₆ ans) (by simpa [c₆] using hl3) (by dsimp [c₆, nw]; omega)
    dsimp only
    rw [hjmp]
  · obtain ⟨_, _, hTAns⟩ := hAnsFit ans
    dsimp only at hTAns ⊢
    let bits := BitCodec.encode (⟨q, ans.1⟩ : Σ q' : spec.Domain, spec.Range q')
    have hCapNeOL : capReg (r_R := r_R) (r_A := r_A) clsL ≠ regOutLen :=
      capReg_ne_sys clsL (k := 15) (by decide) (by decide) (by decide) (by decide)
    refine ⟨rfl, by simp [nextC, c₆],
      by simp [nextC, c₆, c₅, c₄, RAMData.set, Function.update_of_ne hCapNeOL],
      fun rg hrg => ?_, rfl, by simp [nextC, c₆, c₅, c₄, hq3, c₂, c₁],
      ?_, by dsimp [nextC, c₆, nw]; omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rcases hrg with ⟨hOL, hCap, hCur, hT3⟩
      simp [nextC, c₆, c₅, c₄, RAMData.set, Function.update_of_ne hOL,
        Function.update_of_ne hCap, hRegKeep rg hCur hT3]
    · intro x hx
      dsimp [nextC, c₆, c₅, c₄] at hx
      rcases Finset.mem_union.1 hx with hx1 | hx2
      · rcases Finset.mem_union.1 hx1 with hx0 | hxI
        · have hx0' := htc3 hx0
          dsimp [c₂, c₁] at hx0'
          exact Finset.mem_union_left _ (Finset.mem_union_left _ hx0')
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxI)
      · exact Finset.mem_union_right _ hx2

/-- `ShortAnsAt` on the left summand of `W₁ + W₂` under `ansBudgetSum`. -/
theorem shortAnsAt_sum_inl_iff {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitCodec W₂.Domain]
    [BitCodec (Σ q : W₁.Domain, W₁.Range q)] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    (b₁ : W₁.Domain → ℕ) (b₂ : W₂.Domain → ℕ) (q : W₁.Domain) (a : W₁.Range q) :
    ShortAnsAt (W₁ + W₂) (ansBudgetSum b₁ b₂) (.inl q) a ↔ ShortAnsAt W₁ b₁ q a := by
  unfold ShortAnsAt ansBudgetSum
  change (false :: BitCodec.encode (⟨q, a⟩ : Σ q', W₁.Range q')).length ≤
      (false :: BitCodec.encode q).length + b₁ q ↔ _
  simp only [List.length_cons]
  omega

/-- `ShortAnsAt` on the right summand of `W₁ + W₂` under `ansBudgetSum`. -/
theorem shortAnsAt_sum_inr_iff {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitCodec W₂.Domain]
    [BitCodec (Σ q : W₁.Domain, W₁.Range q)] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    (b₁ : W₁.Domain → ℕ) (b₂ : W₂.Domain → ℕ) (q : W₂.Domain) (a : W₂.Range q) :
    ShortAnsAt (W₁ + W₂) (ansBudgetSum b₁ b₂) (.inr q) a ↔ ShortAnsAt W₂ b₂ q a := by
  unfold ShortAnsAt ansBudgetSum
  change (true :: BitCodec.encode (⟨q, a⟩ : Σ q', W₂.Range q')).length ≤
      (true :: BitCodec.encode q).length + b₂ q ↔ _
  simp only [List.length_cons]
  omega

/-- **Universal single-hub `WellFormedDispatchProg` builder**:
any program `constBootHeader w cap0 cap1 0 0 ++ preBody ++ queryDispatchCode ... ++ postBody`
whose `preBody` and `postBody` satisfy `ProgAllowed` outside `(dPC, dPC + dLen)` is syntactically
well-formed with `dBlocks = [(dPC, regALen, regOutLen, abortPC)]`. -/
theorem wellFormedDispatchProg_singleHub {r_R r_A : ℕ} (w cap0 cap1 abortPC : ℕ) (mode : CapMode)
    (preBody postBody : RAMProgram (linkRegs r_R r_A))
    (hAbortGe : 6 + preBody.length + queryDispatchLen mode ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length]) postBody) :
    let dPC := 6 + preBody.length
    let p := constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC dPC ++ postBody
    WellFormedDispatchProg w (2 ^ w - 1) mode p 6 [(dPC, regALen, regOutLen, abortPC)] := by
  intro dPC p
  have hPAll : ProgAt p 0 p := fun i hi => by
    rw [Nat.zero_add, List.getElem?_eq_getElem hi]
  obtain ⟨hP012, hPPost0⟩ := ProgAt.split_append hPAll
  obtain ⟨hP01, hPDisp0⟩ := ProgAt.split_append hP012
  obtain ⟨hPBoot, hPPre0⟩ := ProgAt.split_append hP01
  have hPPre : ProgAt p 6 preBody := by simpa using hPPre0
  have hPDisp : ProgAt p dPC
      (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC dPC) := by
    have hOff : 0 + (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 0 0 ++ preBody).length =
        dPC := by simp [dPC]
    simpa [hOff] using hPDisp0
  have hPPost : ProgAt p (dPC + queryDispatchLen mode) postBody := by
    have hOff : 0 + (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
        queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC dPC).length =
        dPC + queryDispatchLen mode := by
      simp [dPC, queryDispatchCode_length]; omega
    exact hOff ▸ hPPost0
  have hLenP : p.length = dPC + queryDispatchLen mode + postBody.length := by
    simp [p, dPC, queryDispatchCode_length]; omega
  refine
    { bootDone_pos := by decide
      no_boot_query := fun pc hpc ptr len o ol hp => by
        have hAt := hPBoot pc (by simp; exact hpc)
        rw [Nat.zero_add] at hAt
        rcases pc with _ | _ | _ | _ | _ | _ | _
        any_goals omega
        all_goals (simp [constBootHeader] at hAt; rw [hp] at hAt; cases hAt)
      boot_step_pc := fun hpc hst => boot_step_pc_const hPBoot hpc hst
      blocks_ge := by
        intro blk hmem
        simp only [List.mem_singleton] at hmem
        subst hmem; dsimp [dPC]; omega
      blocks_disj := by simp
      blocks_ok := by
        intro blk hmem
        simp only [List.mem_singleton] at hmem
        subst hmem
        refine ⟨hPDisp, rfl, sysReg_ne (by decide), sysReg_ne (by decide), rfl, ?_⟩
        simp only [List.map_cons, List.map_nil, ValidCapTarget, List.mem_singleton]
        refine ⟨by omega, fun d hd => ?_⟩
        subst hd; omega
      inert_outside := fun pc hpc hge hOut => by
        have hNotIn : ¬ (dPC ≤ pc ∧ pc < dPC + queryDispatchLen mode) :=
          hOut dPC (by simp)
        apply capInertInstr_of_instrAllowed
        by_cases hlt : pc < dPC
        · exact ProgAt.instrAllowed_of_range hPPre hPreAllow hpc hge (by dsimp [dPC] at hlt; exact hlt)
        · have hgePost : dPC + queryDispatchLen mode ≤ pc := by omega
          exact ProgAt.instrAllowed_of_range hPPost hPostAllow hpc hgePost (by omega) }

/-- Syntactic `IsQueryBoundP` for `CapMode.one` on a single-hub program. -/
theorem singleHub_isQueryBoundP_one {ι : Type} (spec : OracleSpec ι)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w cap0 abortPC T : ℕ}
    {preBody postBody : RAMProgram (linkRegs r_R r_A)}
    (hw : 1 ≤ w)
    (hAbortGe : 6 + preBody.length + queryDispatchLen .one ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .one) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .one) [6 + preBody.length]) postBody)
    (dOut : Out) (x : In) :
    let dPC := 6 + preBody.length
    let p := constBootHeader (r_R := r_R) (r_A := r_A) w cap0 0 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC dPC ++ postBody
    IsQueryBoundP (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x)
      (fun q => q.isRight = true) cap0 := by
  intro dPC p
  have hPBoot : ProgAt p 0 (constBootHeader w cap0 0 0 0) := by
    have hAll : ProgAt p 0 p := fun i hi => by
      rw [Nat.zero_add, List.getElem?_eq_getElem hi]
    obtain ⟨h012, _⟩ := ProgAt.split_append hAll
    obtain ⟨h01, _⟩ := ProgAt.split_append h012
    exact (ProgAt.split_append h01).1
  let caps : Fin 4 → ℕ := ![cap0, 0, 0, 0]
  have hCap : WellFormedCapProg spec w (2 ^ w - 1) T .one p 6
      [(dPC, regALen, regOutLen, abortPC)] clsPredOne 0 (caps 0) (ConstBootInv 0 (caps 0)) :=
    { wf_dispatch := wellFormedDispatchProg_singleHub w cap0 0 abortPC .one preBody postBody
        hAbortGe hPreAllow hPostAllow
      boot_ok := bootPrefixOK_const spec w T p caps 0 hPBoot
      mode_ok := modeSpec_one spec hw
      cls_lt := by decide }
  have hQB := isQueryBoundP_evalOracleRAM_of_wellFormed hCap dOut x
  have hPred : (fun t : (unifSpec + spec).Domain => liftPred (clsPredOne 0) t = true) =
      (fun q => q.isRight = true) := by
    funext q; cases q <;> rfl
  simpa [hPred, caps] using hQB

private theorem isQueryBoundP_congr_pred {ι : Type} {spec : OracleSpec ι} {α : Type}
    (oa : OracleComp spec α) {P₁ P₂ : spec.Domain → Prop} [d₁ : DecidablePred P₁]
    [d₂ : DecidablePred P₂] (hP : P₁ = P₂) {n : ℕ}
    (h : IsQueryBoundP oa P₁ n) : IsQueryBoundP oa P₂ n := by
  subst hP
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  subst hd
  exact h

/-- Syntactic `IsQueryBoundP` for `CapMode.twoSum` class `0` (`.inl` / `Prim`) on a single-hub program. -/
theorem singleHub_isQueryBoundP_twoSum_inl {ι₀ ι₁ : Type}
    (S₀ : OracleSpec ι₀) (S₁ : OracleSpec ι₁)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec S₀.Domain] [BitCodec S₁.Domain]
    [BitCodec (Σ q : S₀.Domain, S₀.Range q)] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    {r_R r_A : ℕ} {w cap0 cap1 abortPC T : ℕ}
    {preBody postBody : RAMProgram (linkRegs r_R r_A)}
    (hw : 1 ≤ w)
    (hAbortGe : 6 + preBody.length + queryDispatchLen .twoSum ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + preBody.length]) postBody)
    (dOut : Out) (x : In) :
    let dPC := 6 + preBody.length
    let p := constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC dPC ++ postBody
    IsQueryBoundP (evalOracleRAM (spec := S₀ + S₁) w RAMMacros.none p dOut T x)
      (fun q => q matches .inr (.inl _)) cap0 := by
  intro dPC p
  have hPBoot : ProgAt p 0 (constBootHeader w cap0 cap1 0 0) := by
    have hAll : ProgAt p 0 p := fun i hi => by
      rw [Nat.zero_add, List.getElem?_eq_getElem hi]
    obtain ⟨h012, _⟩ := ProgAt.split_append hAll
    obtain ⟨h01, _⟩ := ProgAt.split_append h012
    exact (ProgAt.split_append h01).1
  let caps : Fin 4 → ℕ := ![cap0, cap1, 0, 0]
  have hCap : WellFormedCapProg (S₀ + S₁) w (2 ^ w - 1) T .twoSum p 6
      [(dPC, regALen, regOutLen, abortPC)] clsPredTwoSum 0 (caps 0) (ConstBootInv 0 (caps 0)) :=
    { wf_dispatch := wellFormedDispatchProg_singleHub w cap0 cap1 abortPC .twoSum preBody postBody
        hAbortGe hPreAllow hPostAllow
      boot_ok := bootPrefixOK_const (S₀ + S₁) w T p caps 0 hPBoot
      mode_ok := modeSpec_twoSum S₀ S₁ hw
      cls_lt := by decide }
  have hQB : IsQueryBoundP (evalOracleRAM (spec := S₀ + S₁) w RAMMacros.none p dOut T x)
      (fun t => liftPred (clsPredTwoSum 0) t = true) cap0 :=
    isQueryBoundP_evalOracleRAM_of_wellFormed hCap dOut x
  refine isQueryBoundP_congr_pred _ ?_ hQB
  funext q
  rcases q with _ | (_ | _) <;> rfl

/-- Syntactic `IsQueryBoundP` for `CapMode.twoSum` class `1` (`.inr` / `W_leaf`) on a single-hub program. -/
theorem singleHub_isQueryBoundP_twoSum_inr {ι₀ ι₁ : Type}
    (S₀ : OracleSpec ι₀) (S₁ : OracleSpec ι₁)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec S₀.Domain] [BitCodec S₁.Domain]
    [BitCodec (Σ q : S₀.Domain, S₀.Range q)] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    {r_R r_A : ℕ} {w cap0 cap1 abortPC T : ℕ}
    {preBody postBody : RAMProgram (linkRegs r_R r_A)}
    (hw : 1 ≤ w)
    (hAbortGe : 6 + preBody.length + queryDispatchLen .twoSum ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen .twoSum) [6 + preBody.length]) postBody)
    (dOut : Out) (x : In) :
    let dPC := 6 + preBody.length
    let p := constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) .twoSum regALen regOutLen abortPC dPC ++ postBody
    IsQueryBoundP (evalOracleRAM (spec := S₀ + S₁) w RAMMacros.none p dOut T x)
      (fun q => q matches .inr (.inr _)) cap1 := by
  intro dPC p
  have hPBoot : ProgAt p 0 (constBootHeader w cap0 cap1 0 0) := by
    have hAll : ProgAt p 0 p := fun i hi => by
      rw [Nat.zero_add, List.getElem?_eq_getElem hi]
    obtain ⟨h012, _⟩ := ProgAt.split_append hAll
    obtain ⟨h01, _⟩ := ProgAt.split_append h012
    exact (ProgAt.split_append h01).1
  let caps : Fin 4 → ℕ := ![cap0, cap1, 0, 0]
  have hCap : WellFormedCapProg (S₀ + S₁) w (2 ^ w - 1) T .twoSum p 6
      [(dPC, regALen, regOutLen, abortPC)] clsPredTwoSum 1 (caps 1) (ConstBootInv 1 (caps 1)) :=
    { wf_dispatch := wellFormedDispatchProg_singleHub w cap0 cap1 abortPC .twoSum preBody postBody
        hAbortGe hPreAllow hPostAllow
      boot_ok := bootPrefixOK_const (S₀ + S₁) w T p caps 1 hPBoot
      mode_ok := modeSpec_twoSum S₀ S₁ hw
      cls_lt := by decide }
  have hQB : IsQueryBoundP (evalOracleRAM (spec := S₀ + S₁) w RAMMacros.none p dOut T x)
      (fun t => liftPred (clsPredTwoSum 1) t = true) cap1 :=
    isQueryBoundP_evalOracleRAM_of_wellFormed hCap dOut x
  refine isQueryBoundP_congr_pred _ ?_ hQB
  funext q
  rcases q with _ | (_ | _) <;> rfl

/-! ### Hub pass-through & bit-shift query shims -/

@[expose] def shiftRightWordAt (w : ℕ) (m0 : ℕ → ℕ) (srcBase srcLen k : ℕ) : ℕ :=
  let bs := unpackWords w m0 srcBase srcLen
  bitsToNat (((bs.drop 1).drop (k * w)).take w)

private theorem packBits_drop1_eq_ofFn {w : ℕ} (hw : 1 ≤ w) (m0 : ℕ → ℕ) (srcBase srcLen : ℕ) :
    packBits w ((unpackWords w m0 srcBase srcLen).drop 1) =
      List.ofFn fun k : Fin (wordsFor w (srcLen - 1)) =>
        shiftRightWordAt w m0 srcBase srcLen k.val := by
  have hw0 : 0 < w := by omega
  let bs := unpackWords w m0 srcBase srcLen
  have hbs : (bs.drop 1).length = srcLen - 1 := by
    rw [List.length_drop, unpackWords_length hw0 m0 srcBase srcLen]
  have hlen : (packBits w (bs.drop 1)).length = wordsFor w (srcLen - 1) := by
    rw [packBits_length hw0, hbs]
  refine List.ext_getElem (by rw [hlen, List.length_ofFn]) fun k h1 _ => ?_
  rw [packBits_getElem (bs.drop 1) k h1, List.getElem_ofFn]
  rfl

private theorem shiftRightWordAt_full {w : ℕ} (hw : 2 ≤ w) (m0 : ℕ → ℕ) (srcBase srcLen : ℕ)
    (hPos : 1 ≤ srcLen) {k : ℕ} (hk : k < (srcLen - 1) / w)
    (hv0 : m0 (srcBase + k) < 2 ^ w) :
    shiftRightWordAt w m0 srcBase srcLen k =
      ((m0 (srcBase + k) >>> 1) ||| ((m0 (srcBase + k + 1) &&& 1) <<< (w - 1))) := by
  have hw0 : 0 < w := by omega
  let bs := unpackWords w m0 srcBase srcLen
  have hbs : bs.length = srcLen := unpackWords_length hw0 m0 srcBase srcLen
  let outW := (m0 (srcBase + k) >>> 1) ||| ((m0 (srcBase + k + 1) &&& 1) <<< (w - 1))
  have hShrLt : m0 (srcBase + k) >>> 1 < 2 ^ w := by
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hv0
  have hCarryLt : ((m0 (srcBase + k + 1) &&& 1) <<< (w - 1)) < 2 ^ w := by
    rw [Nat.shiftLeft_eq]
    have h1 : (m0 (srcBase + k + 1) &&& 1) ≤ 1 := Nat.and_le_right
    have h2 : (2 : ℕ) ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
    have hmul := Nat.mul_le_mul_right (2 ^ (w - 1)) h1
    omega
  have hOutLt : outW < 2 ^ w := Nat.or_lt_two_pow hShrLt hCarryLt
  have hkw_le : (k + 1) * w ≤ srcLen - 1 :=
    calc (k + 1) * w ≤ ((srcLen - 1) / w) * w := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hk)
      _ ≤ srcLen - 1 := Nat.div_mul_le_self (srcLen - 1) w
  have hslice : (((bs.drop 1).drop (k * w)).take w) =
      List.ofFn (fun j : Fin w => outW.testBit j.val) := by
    have hlenL : (((bs.drop 1).drop (k * w)).take w).length = w := by
      rw [List.length_take, List.length_drop, List.length_drop, hbs]
      rw [Nat.succ_mul] at hkw_le
      omega
    refine List.ext_getElem (by rw [hlenL, List.length_ofFn]) fun j hj1 _ => ?_
    have hj : j < w := by rw [hlenL] at hj1; exact hj1
    rw [List.getElem_take, List.getElem_drop, List.getElem_drop, List.getElem_ofFn]
    have hidx : 1 + (k * w + j) < srcLen := by rw [Nat.succ_mul] at hkw_le; omega
    have hget := unpackWords_getElem hw0 m0 srcBase srcLen (1 + (k * w + j)) hidx
    dsimp only [bs]
    rw [hget]
    dsimp only [outW]
    rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    by_cases hlast : j < w - 1
    · have hdiv : (1 + (k * w + j)) / w = k := by
        rw [show 1 + (k * w + j) = (j + 1) + k * w by omega,
          Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod : (1 + (k * w + j)) % w = 1 + j := by
        rw [show 1 + (k * w + j) = (1 + j) + k * w by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hdec : decide (w - 1 ≤ j) = false := decide_eq_false (by omega)
      rw [hdiv, hmod, hdec, Bool.false_and, Bool.or_false]
    · have hj_eq : j = w - 1 := by omega
      subst hj_eq
      have hpos : 1 + (k * w + (w - 1)) = (k + 1) * w := by rw [Nat.succ_mul]; omega
      have hdiv : ((k + 1) * w) / w = k + 1 := Nat.mul_div_cancel (k + 1) hw0
      have hmod : ((k + 1) * w) % w = 0 := Nat.mul_mod_left (k + 1) w
      have hTopFalse : (m0 (srcBase + k)).testBit (1 + (w - 1)) = false := by
        rw [show 1 + (w - 1) = w by omega]
        exact Nat.testBit_lt_two_pow hv0
      rw [hpos, hdiv, hmod, hTopFalse, Bool.false_or, decide_eq_true le_rfl, Bool.true_and,
        Nat.sub_self, Nat.testBit_and, show (1 : ℕ).testBit 0 = true by decide, Bool.and_true,
        Nat.add_assoc]
  change bitsToNat (((bs.drop 1).drop (k * w)).take w) = outW
  rw [hslice, bitsToNat_ofFn_testBit, Nat.mod_eq_of_lt hOutLt]

private theorem shiftRightWordAt_tail {w : ℕ} (hw : 2 ≤ w) (m0 : ℕ → ℕ) (srcBase srcLen : ℕ)
    (hPos : 1 ≤ srcLen) (_hRemPos : (srcLen - 1) % w ≠ 0) :
    let q := (srcLen - 1) / w
    let rem := (srcLen - 1) % w
    shiftRightWordAt w m0 srcBase srcLen q =
      ((m0 (srcBase + q) >>> 1) &&& (2 ^ rem - 1)) := by
  dsimp only
  have hw0 : 0 < w := by omega
  let bs := unpackWords w m0 srcBase srcLen
  have hbs : bs.length = srcLen := unpackWords_length hw0 m0 srcBase srcLen
  let chLen := srcLen - 1
  let q := chLen / w
  let rem := chLen % w
  have hdm : w * q + rem = chLen := Nat.div_add_mod chLen w
  have hrem_lt : rem < w := Nat.mod_lt chLen hw0
  have hslice : (((bs.drop 1).drop (q * w)).take w) =
      List.ofFn (fun j : Fin rem => (m0 (srcBase + q) >>> 1).testBit j.val) := by
    have hlen_drop : ((bs.drop 1).drop (q * w)).length = rem := by
      rw [List.length_drop, List.length_drop, hbs, Nat.mul_comm q w]; omega
    rw [List.take_of_length_le (by rw [hlen_drop]; omega)]
    refine List.ext_getElem (by rw [hlen_drop, List.length_ofFn]) fun j hj1 _ => ?_
    have hj : j < rem := by rw [hlen_drop] at hj1; exact hj1
    rw [List.getElem_drop, List.getElem_drop, List.getElem_ofFn, Nat.testBit_shiftRight]
    have hidx : 1 + (q * w + j) < srcLen := by rw [Nat.mul_comm q w]; omega
    have hget := unpackWords_getElem hw0 m0 srcBase srcLen (1 + (q * w + j)) hidx
    have hdiv : (1 + (q * w + j)) / w = q := by
      rw [show 1 + (q * w + j) = (1 + j) + q * w by omega,
        Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hmod : (1 + (q * w + j)) % w = 1 + j := by
      rw [show 1 + (q * w + j) = (1 + j) + q * w by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    dsimp only [bs]
    rw [hget, hdiv, hmod]
  change bitsToNat (((bs.drop 1).drop (q * w)).take w) = _
  rw [hslice, bitsToNat_ofFn_testBit, ← and_sub_one_eq_mod]

/-- Word-level 1-bit right-shift gadget (`24` instructions, `≤ 11 * ((srcLen - 1) / w) + 14` steps,
two-sided disjointness): strips bit `0` from `unpackWords w mem (regs regOutPtr) (regs regOutLen)`
and writes exact zero-padded `packBits w (bs.drop 1)` (`< 2 ^ w` per word!) into
`dstBase := regs regStage`, leaving `srcLen - 1` in `regSrcB` and `dstBase` in `regStage`. -/
@[expose] def wordShiftRight1PackCode {r_R r_A : ℕ} (basePC : ℕ) :
    RAMProgram (linkRegs r_R r_A) :=
  [ .bin .sub regSrcB regOutLen regOne,
    .bin .sub regTmp3 regW regOne,
    .bin .div regPaused regSrcB regW,
    .bin .add regPaused regOutPtr regPaused,
    .copy regCur regStage,
    -- Loop at `basePC + 5 .. basePC + 15` (11 instructions)
    .branch (.eq regOutPtr regPaused) (basePC + 16),
    .load regTmp1 regOutPtr,
    .bin .shiftRight regTmp1 regTmp1 regOne,
    .bin .add regOutPtr regOutPtr regOne,
    .load regTmp2 regOutPtr,
    .bin .and regTmp2 regTmp2 regOne,
    .bin .shiftLeft regTmp2 regTmp2 regTmp3,
    .bin .or regTmp1 regTmp1 regTmp2,
    .store regCur regTmp1,
    .bin .add regCur regCur regOne,
    .jump (basePC + 5),
    -- Tail at `basePC + 16 .. basePC + 23` (8 instructions)
    .bin .mod regTmp2 regSrcB regW,
    .branch (.eq regTmp2 regZero) (basePC + 24),
    .load regTmp1 regOutPtr,
    .bin .shiftRight regTmp1 regTmp1 regOne,
    .bin .shiftLeft regTmp2 regOne regTmp2,
    .bin .sub regTmp2 regTmp2 regOne,
    .bin .and regTmp1 regTmp1 regTmp2,
    .store regCur regTmp1 ]

@[simp] theorem wordShiftRight1PackCode_length {r_R r_A : ℕ} (basePC : ℕ) :
    (wordShiftRight1PackCode (r_R := r_R) (r_A := r_A) basePC).length = 24 := rfl

theorem wordShiftRight1PackCode_progAllowed {r_R r_A : ℕ} {tgtOK : ℕ → Prop} (basePC : ℕ)
    (h5 : tgtOK (basePC + 5)) (h16 : tgtOK (basePC + 16)) (h24 : tgtOK (basePC + 24)) :
    ProgAllowed (fun rg : Fin (linkRegs r_R r_A) => !isProtectedCapReg rg) tgtOK
      (wordShiftRight1PackCode basePC) := by
  have r14 : (!isProtectedCapReg (regOutPtr (r_R := r_R) (r_A := r_A))) = true := rfl
  have r16 : (!isProtectedCapReg (regTmp1   (r_R := r_R) (r_A := r_A))) = true := rfl
  have r17 : (!isProtectedCapReg (regTmp2   (r_R := r_R) (r_A := r_A))) = true := rfl
  have r18 : (!isProtectedCapReg (regTmp3   (r_R := r_R) (r_A := r_A))) = true := rfl
  have r19 : (!isProtectedCapReg (regCur    (r_R := r_R) (r_A := r_A))) = true := rfl
  have r20 : (!isProtectedCapReg (regSrcB   (r_R := r_R) (r_A := r_A))) = true := rfl
  have r21 : (!isProtectedCapReg (regPaused (r_R := r_R) (r_A := r_A))) = true := rfl
  simp [wordShiftRight1PackCode, InstrAllowed, r14, r16, r17, r18, r19, r20, r21, h5, h16, h24]

private theorem wordShiftRight1PackCode_loop {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)} {basePC : ℕ}
    (hw : 2 ≤ w)
    (hProg : ProgAt p basePC (wordShiftRight1PackCode basePC))
    (m0 : ℕ → ℕ) (srcBase srcLen dstBase : ℕ) (t0 : Finset ℕ)
    (hPos : 1 ≤ srcLen)
    (hDisj : srcBase + wordsFor w srcLen ≤ dstBase ∨
      dstBase + wordsFor w (srcLen - 1) ≤ srcBase)
    (hWordsFit : ∀ j < wordsFor w srcLen, m0 (srcBase + j) < 2 ^ w)
    (hFitSrcEnd : Fits w (srcBase + wordsFor w srcLen))
    (hFitDstEnd : Fits w (dstBase + wordsFor w (srcLen - 1))) :
    let q := (srcLen - 1) / w
    ∀ (rem k : ℕ) (c : RAMCfg (linkRegs r_R r_A)),
      k + rem = q →
      c.pc = basePC + 5 →
      c.data.regs regOne = 1 →
      c.data.regs regTmp3 = w - 1 →
      c.data.regs regPaused = srcBase + q →
      c.data.regs regOutPtr = srcBase + k →
      c.data.regs regCur = dstBase + k →
      c.data.mem = writeWords m0 dstBase
        ((List.range k).map (shiftRightWordAt w m0 srcBase srcLen)) →
      c.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
        Finset.Ico dstBase (dstBase + wordsFor w (srcLen - 1)) →
      c.time + (11 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg (linkRegs r_R r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 16 ∧
        c'.data.regs regOutPtr = srcBase + q ∧
        c'.data.regs regCur = dstBase + q ∧
        c'.data.mem = writeWords m0 dstBase
          ((List.range q).map (shiftRightWordAt w m0 srcBase srcLen)) ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
          Finset.Ico dstBase (dstBase + wordsFor w (srcLen - 1)) ∧
        c'.time ≤ c.time + (11 * rem + 1) ∧
        ∀ rg : Fin (linkRegs r_R r_A),
          rg ∉ ([regOutPtr, regCur, regTmp1, regTmp2] : List _) →
          c'.data.regs rg = c.data.regs rg := by
  intro q
  have hw0 : 0 < w := by omega
  have hp5 : p[basePC + 5]? = some (.branch (.eq regOutPtr regPaused) (basePC + 16)) := hProg 5 (by simp)
  let body : RAMProgram (linkRegs r_R r_A) :=
    [ .load regTmp1 regOutPtr, .bin .shiftRight regTmp1 regTmp1 regOne, .bin .add regOutPtr regOutPtr regOne,
      .load regTmp2 regOutPtr, .bin .and regTmp2 regTmp2 regOne, .bin .shiftLeft regTmp2 regTmp2 regTmp3,
      .bin .or regTmp1 regTmp1 regTmp2, .store regCur regTmp1, .bin .add regCur regCur regOne ]
  have hPBody : ProgAt p (basePC + 6) (body ++ [RAMInstr.jump (basePC + 5)]) := fun j hj => by
    have hL : (body ++ [RAMInstr.jump (basePC + 5)]).length = 10 := rfl
    rw [hL] at hj
    have h := hProg (6 + j) (by rw [wordShiftRight1PackCode_length]; omega)
    rw [show basePC + (6 + j) = basePC + 6 + j by omega] at h; rw [h]; congr 1; interval_cases j <;> rfl
  intro rem
  induction rem with
  | zero =>
      intro k c hkrem hpc _ _ hPs hOP hCur hMem hTc hTime
      have hk : k = q := by omega
      subst hk
      let c₁ := RAMCfg.mk (basePC + 16) c.data (c.time + 1) c.queries c.touched
      exact ⟨c₁, exec_branch_eq_true c (by rw [hpc]; exact hp5) (by rw [hOP, hPs]) (by omega),
        rfl, hOP, hCur, hMem, rfl, hTc, by dsimp [c₁]; omega, fun _ _ => rfl⟩
  | succ rem' ih =>
      intro k c hkrem hpc hOne hT3 hPs hOP hCur hMem hTc hTime
      have hk_lt : k < (srcLen - 1) / w := by dsimp [q] at hkrem; omega
      have hkw_le : (k + 1) * w ≤ srcLen - 1 := le_trans (Nat.mul_le_mul_right w (Nat.succ_le_of_lt hk_lt)) (Nat.div_mul_le_self _ _)
      have hk1_wf : k + 1 < wordsFor w srcLen := by have h1 := wordsFor_gt_div_of_lt hw0 (by omega : (k + 1) * w < srcLen); rwa [Nat.mul_div_cancel (k + 1) hw0] at h1
      have hk_wf : k < wordsFor w srcLen := by omega
      have hk_dst : k < wordsFor w (srcLen - 1) := by have h1 := wordsFor_gt_div_of_lt hw0 (by rw [Nat.succ_mul] at hkw_le; omega : k * w < srcLen - 1); rwa [Nat.mul_div_cancel k hw0] at h1
      let v0 := m0 (srcBase + k); let v1 := m0 (srcBase + k + 1)
      have hv0_lt : v0 < 2 ^ w := hWordsFit k hk_wf
      have hRead0 : c.data.mem (srcBase + k) = v0 := by rw [hMem, writeWords_out]; rw [List.length_map, List.length_range]; rcases hDisj with hd | hd <;> [left; right] <;> omega
      have hRead1 : c.data.mem (srcBase + k + 1) = v1 := by rw [hMem, writeWords_out]; rw [List.length_map, List.length_range]; rcases hDisj with hd | hd <;> [left; right] <;> omega
      have hShrLt : v0 >>> 1 < 2 ^ w := by rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hv0_lt
      have hPow2 : 4 ≤ 2 ^ w := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw)
      have hB0Lt : v1 &&& 1 < 2 ^ w := lt_of_le_of_lt Nat.and_le_right (by omega)
      have hCarryLt : (v1 &&& 1) <<< (w - 1) < 2 ^ w := by
        rw [Nat.shiftLeft_eq]; have h1 : v1 &&& 1 ≤ 1 := Nat.and_le_right; have h2 : (2 : ℕ) ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
        have := Nat.mul_le_mul_right (2 ^ (w - 1)) h1; omega
      let outW := (v0 >>> 1) ||| ((v1 &&& 1) <<< (w - 1))
      have hOutLt : outW < 2 ^ w := Nat.or_lt_two_pow hShrLt hCarryLt
      have hOutEq : outW = shiftRightWordAt w m0 srcBase srcLen k := (shiftRightWordAt_full hw m0 srcBase srcLen hPos hk_lt hv0_lt).symm
      have hFitSrc1 : Fits w (srcBase + k + 1) := by unfold Fits at hFitSrcEnd ⊢; omega
      have hFitDst1 : Fits w (dstBase + k + 1) := by unfold Fits at hFitDstEnd ⊢; omega
      let s6 := RAMCfg.mk (basePC + 6) c.data (c.time + 1) c.queries c.touched
      have e5 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime s6 := by
        simpa [s6, hpc] using exec_branch_eq_false (spec := spec) c (by rw [hpc]; exact hp5) (by rw [hOP, hPs]; omega) (by omega)
      have hsBody := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := body) hPBody (c := s6) rfl
        ⟨by dsimp [s6, body]; tc_upd; rw [hOP, hRead0, hOne]; exact hShrLt,
         by dsimp [s6, body]; tc_upd; rw [hOP, hOne]; exact hFitSrc1,
         by dsimp [s6, body]; tc_upd; rw [hOP, hOne, hRead1]; exact hB0Lt,
         by dsimp [s6, body]; tc_upd; rw [hOP, hOne, hRead1, hT3]; exact hCarryLt,
         by dsimp [s6, body]; tc_upd; rw [hOP, hOne, hRead0, hRead1, hT3]; exact hOutLt,
         by dsimp [s6, body]; tc_upd; rw [hCur, hOne]; exact hFitDst1, trivial⟩ (by dsimp [s6, body]; omega)
      let sNext : RAMCfg (linkRegs r_R r_A) :=
        ⟨basePC + 5, straightData body s6.data, s6.time + body.length + 1, s6.queries, straightTouched body s6.data s6.touched⟩
      have hFrNext : ∀ rg : Fin (linkRegs r_R r_A), rg ∉ ([regOutPtr, regCur, regTmp1, regTmp2] : List _) → sNext.data.regs rg = c.data.regs rg :=
        fun rg hrg => straightData_regs_of_not_mem body s6.data rg (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
          dsimp [body, AutoLinkNativeRamExec.straightWrittenRegs]; simp [hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2])
      have hMemNext : sNext.data.mem = writeWords m0 dstBase ((List.range (k + 1)).map (shiftRightWordAt w m0 srcBase srcLen)) := by
        dsimp [sNext, s6, body]; tc_upd; rw [hCur, hOP, hOne, hRead0, hRead1, hT3, hMem]
        change Function.update (writeWords m0 dstBase _) (dstBase + k) outW = _
        rw [hOutEq, List.range_succ, List.map_append, List.map_singleton]
        simpa [List.length_map, List.length_range] using writeWords_append_singleton m0 dstBase ((List.range k).map (shiftRightWordAt w m0 srcBase srcLen)) (shiftRightWordAt w m0 srcBase srcLen k)
      have hTcNext : sNext.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪ Finset.Ico dstBase (dstBase + wordsFor w (srcLen - 1)) := fun x hx => by
        dsimp [sNext, s6, body] at hx; tc_upd_at hx; rw [hCur, hOP, hOne] at hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | rfl | hx
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
        · exact hTc hx
      obtain ⟨c', hc', hpc', hOP', hCur', hMem', hq', hTc', ht', hFr'⟩ :=
        ih (k + 1) sNext (by omega) rfl
          ((hFrNext regOne (by simp [sysReg, Fin.ext_iff])).trans hOne)
          ((hFrNext regTmp3 (by simp [sysReg, Fin.ext_iff])).trans hT3)
          ((hFrNext regPaused (by simp [sysReg, Fin.ext_iff])).trans hPs)
          (by dsimp [sNext, s6, body]; tc_upd; rw [hOP, hOne, Nat.add_assoc])
          (by dsimp [sNext, s6, body]; tc_upd; rw [hCur, hOne, Nat.add_assoc])
          hMemNext hTcNext (by dsimp [sNext, s6, body]; omega)
      exact ⟨c', e5.trans (hsBody.trans hc'), hpc', hOP', hCur', hMem', hq', hTc',
        by dsimp [sNext, s6, body] at ht'; omega, fun rg hrg => (hFr' rg hrg).trans (hFrNext rg hrg)⟩

/-- **Complete execution spec of `wordShiftRight1PackCode`**: strips bit `0` from
`bs := unpackWords w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen)` (`1 ≤ srcLen`)
and writes exact zero-padded `packBits w (bs.drop 1)` to `dstBase := c.data.regs regStage` in
`≤ 11 * ((srcLen - 1) / w) + 14` steps with two-sided disjointness! -/
theorem wordShiftRight1PackCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A w maxTime basePC : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    (hw : 2 ≤ w)
    (hProg : ProgAt p basePC (wordShiftRight1PackCode basePC))
    (c : RAMCfg (linkRegs r_R r_A))
    (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0)
    (hOne : c.data.regs regOne = 1)
    (hW : c.data.regs regW = w)
    (hPos : 1 ≤ c.data.regs regOutLen)
    (hFitLen : Fits w (c.data.regs regOutLen))
    (hWordsFit : ∀ j < wordsFor w (c.data.regs regOutLen),
      c.data.mem (c.data.regs regOutPtr + j) < 2 ^ w)
    (hDisj : c.data.regs regOutPtr + wordsFor w (c.data.regs regOutLen) ≤ c.data.regs regStage ∨
      c.data.regs regStage + wordsFor w (c.data.regs regOutLen - 1) ≤ c.data.regs regOutPtr)
    (hFitSrc : Fits w (c.data.regs regOutPtr + wordsFor w (c.data.regs regOutLen)))
    (hFitDst : Fits w (c.data.regs regStage + wordsFor w (c.data.regs regOutLen - 1)))
    (hTime : c.time + (11 * ((c.data.regs regOutLen - 1) / w) + 14) ≤ maxTime) :
    let srcBase := c.data.regs regOutPtr
    let srcLen := c.data.regs regOutLen
    let dstBase := c.data.regs regStage
    let bs := unpackWords w c.data.mem srcBase srcLen
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 24 ∧
      c'.data.regs regStage = dstBase ∧
      c'.data.regs regSrcB = srcLen - 1 ∧
      c'.data.mem = writeWords c.data.mem dstBase (packBits w (bs.drop 1)) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
        Finset.Ico dstBase (dstBase + wordsFor w (srcLen - 1)) ∧
      c'.time ≤ c.time + (11 * ((srcLen - 1) / w) + 14) ∧
      ∀ rg : Fin (linkRegs r_R r_A),
        rg ∉ ([regSrcB, regTmp3, regPaused, regCur, regOutPtr, regTmp1, regTmp2] : List _) →
        c'.data.regs rg = c.data.regs rg := by
  dsimp only
  have hw0 : 0 < w := by omega
  set srcBase := c.data.regs regOutPtr
  set srcLen := c.data.regs regOutLen
  set dstBase := c.data.regs regStage
  set chLen := srcLen - 1
  set q := chLen / w
  let pre5 : RAMProgram (linkRegs r_R r_A) :=
    [ .bin .sub regSrcB regOutLen regOne, .bin .sub regTmp3 regW regOne, .bin .div regPaused regSrcB regW,
      .bin .add regPaused regOutPtr regPaused, .copy regCur regStage ]
  have hPre5 : ProgAt p basePC pre5 := fun j hj => by
    have hL : pre5.length = 5 := rfl; rw [hL] at hj; have h := hProg j (by rw [wordShiftRight1PackCode_length]; omega); rw [h]; congr 1; interval_cases j <;> rfl
  have hp16 : p[basePC + 16]? = some (.bin .mod regTmp2 regSrcB regW) := hProg 16 (by simp)
  have hp17 : p[basePC + 17]? = some (.branch (.eq regTmp2 regZero) (basePC + 24)) := hProg 17 (by simp)
  let tail6 : RAMProgram (linkRegs r_R r_A) :=
    [ .load regTmp1 regOutPtr, .bin .shiftRight regTmp1 regTmp1 regOne, .bin .shiftLeft regTmp2 regOne regTmp2,
      .bin .sub regTmp2 regTmp2 regOne, .bin .and regTmp1 regTmp1 regTmp2, .store regCur regTmp1 ]
  have hTail6 : ProgAt p (basePC + 18) tail6 := fun j hj => by
    have hL : tail6.length = 6 := rfl; rw [hL] at hj; have h := hProg (18 + j) (by rw [wordShiftRight1PackCode_length]; omega)
    rw [show basePC + (18 + j) = basePC + 18 + j by omega] at h; rw [h]; congr 1; interval_cases j <;> rfl
  have hlt_pow : w < 2 ^ w := Nat.lt_two_pow_self
  have hFitChLen : Fits w chLen := by unfold Fits at hFitLen ⊢; omega
  have hFitW1 : Fits w (w - 1) := by unfold Fits; omega
  have hq_le_wf : q ≤ wordsFor w srcLen := le_trans (NativePhaseReloc.wordsFor_ge hw0 chLen) (wordsFor_mono w (Nat.sub_le srcLen 1))
  have hFitQ : Fits w q := by unfold Fits at hFitSrc ⊢; omega
  have hFitSrcQ : Fits w (srcBase + q) := by unfold Fits at hFitSrc ⊢; omega
  have hsPre := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := pre5) hPre5 hpc
    ⟨by tc_upd; rw [hOne]; exact hFitChLen,
     by tc_upd; rw [hW, hOne]; exact hFitW1,
     by tc_upd; rw [hW, hOne]; exact hFitQ,
     by tc_upd; rw [hW, hOne]; exact hFitSrcQ, trivial⟩ (by dsimp [pre5]; omega)
  let c₅ : RAMCfg (linkRegs r_R r_A) := ⟨basePC + 5, straightData pre5 c.data, c.time + 5, c.queries, c.touched⟩
  have hFr5 : ∀ rg : Fin (linkRegs r_R r_A), rg ∉ ([regSrcB, regTmp3, regPaused, regCur] : List _) → c₅.data.regs rg = c.data.regs rg :=
    fun rg hrg => straightData_regs_of_not_mem pre5 c.data rg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      dsimp [pre5, AutoLinkNativeRamExec.straightWrittenRegs]; simp [hrg.1, hrg.2.1, hrg.2.2.1, hrg.2.2.2])
  obtain ⟨cL, hsL, hpcL, hOPL, hCurL, hMemL, hqL, hTcL, htL, hFrL⟩ :=
    wordShiftRight1PackCode_loop (spec := spec) (maxTime := maxTime) hw hProg c.data.mem
      srcBase srcLen dstBase c.touched hPos hDisj hWordsFit hFitSrc hFitDst q 0 c₅
      (Nat.zero_add q) rfl
      ((hFr5 regOne (by simp [sysReg, Fin.ext_iff])).trans hOne)
      (by dsimp [c₅, pre5]; tc_upd; rw [hW, hOne])
      (by dsimp [c₅, pre5]; tc_upd; rw [hW, hOne])
      (by simpa [Nat.add_zero] using hFr5 regOutPtr (by simp [sysReg, Fin.ext_iff]))
      (by dsimp [c₅, pre5]; tc_upd)
      (by dsimp [c₅]; rw [straightData_mem_of_no_store pre5 c.data rfl]; simp [writeWords_nil])
      (Finset.subset_union_left.trans Finset.subset_union_left) (by dsimp [c₅]; omega)
  have hSBL : cL.data.regs regSrcB = chLen := (hFrL regSrcB (by simp [sysReg, Fin.ext_iff])).trans (by dsimp [c₅, pre5]; tc_upd; rw [hOne])
  have hStgL : cL.data.regs regStage = dstBase := (hFrL regStage (by simp [sysReg, Fin.ext_iff])).trans (hFr5 regStage (by simp [sysReg, Fin.ext_iff]))
  have hWL : cL.data.regs regW = w := (hFrL regW (by simp [sysReg, Fin.ext_iff])).trans ((hFr5 regW (by simp [sysReg, Fin.ext_iff])).trans hW)
  have hZL : cL.data.regs regZero = 0 := (hFrL regZero (by simp [sysReg, Fin.ext_iff])).trans ((hFr5 regZero (by simp [sysReg, Fin.ext_iff])).trans hZero)
  have hOL : cL.data.regs regOne = 1 := (hFrL regOne (by simp [sysReg, Fin.ext_iff])).trans ((hFr5 regOne (by simp [sysReg, Fin.ext_iff])).trans hOne)
  let rem := chLen % w
  have hrem_lt : rem < w := Nat.mod_lt chLen hw0
  let c₁₆ := RAMCfg.mk (basePC + 17) (cL.data.set regTmp2 rem) (cL.time + 1) cL.queries cL.touched
  have hs16 : ramExec (spec := spec) w p maxTime cL = ramExec (spec := spec) w p maxTime c₁₆ := by
    simpa [c₁₆, hpcL] using exec_bin (spec := spec) cL (by rw [hpcL]; exact hp16) (by simp [RAMBinOp.eval, hSBL, hWL]; rfl) (lt_trans hrem_lt hlt_pow) (by dsimp [c₅] at htL; omega)
  have hPreAll : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁₆ := hsPre.trans (hsL.trans hs16)
  by_cases hr0 : rem = 0
  · have hwf_eq : wordsFor w chLen = q := by
      have hdm : w * q + rem = chLen := Nat.div_add_mod chLen w; rw [hr0, Nat.add_zero] at hdm
      unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
      by_cases hc0 : chLen = 0
      · have hq0 : q = 0 := by dsimp [q]; rw [hc0]; simp
        rw [hc0, hq0, show 0 + w - 1 = w - 1 by omega, Nat.div_eq_of_lt (by omega)]
      · have hq_pos : 1 ≤ q := by
          by_contra hnq
          have hq0 : q = 0 := by omega
          rw [hq0, Nat.mul_zero] at hdm
          exact hc0 hdm.symm
        rw [← hdm, show w * q + w - 1 = (w - 1) + q * w by rw [Nat.mul_comm]; omega, Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    let cEnd := RAMCfg.mk (basePC + 24) c₁₆.data (c₁₆.time + 1) c₁₆.queries c₁₆.touched
    have hs17 := exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c₁₆ hp17 (by dsimp [c₁₆]; tc_upd; rw [hZL, hr0]) (by dsimp [c₁₆]; dsimp [c₅] at htL; omega)
    have hPackEq : packBits w ((unpackWords w c.data.mem srcBase srcLen).drop 1) = (List.range q).map (shiftRightWordAt w c.data.mem srcBase srcLen) := by
      rw [packBits_drop1_eq_ofFn (by omega) c.data.mem srcBase srcLen]; change List.ofFn (fun k : Fin (wordsFor w chLen) => _) = _; rw [hwf_eq]
      exact List.ext_getElem (by simp) fun k _ _ => by simp
    exact ⟨cEnd, hPreAll.trans hs17, rfl, by dsimp [cEnd, c₁₆]; tc_upd; exact hStgL, by dsimp [cEnd, c₁₆]; tc_upd; exact hSBL,
      by dsimp [cEnd, c₁₆, RAMData.set]; rw [hMemL, hPackEq], hqL, hTcL, by dsimp [cEnd, c₁₆]; dsimp [c₅] at htL; omega,
      fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        rcases hrg with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        simp only [cEnd, c₁₆, RAMData.set, Function.update_of_ne h7]
        exact (hFrL rg (by simp [h5, h4, h6, h7])).trans (hFr5 rg (by simp [h1, h2, h3, h4]))⟩
  · have hwf_eq : wordsFor w chLen = q + 1 := by
      have hdm := Nat.div_add_mod chLen w; dsimp only [rem, q] at hr0 hdm
      unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
      rw [← hdm, show w * q + chLen % w + w - 1 = (chLen % w - 1) + (q + 1) * w by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm w q]; omega,
        Nat.add_mul_div_right _ _ hw0, Nat.div_eq_of_lt (by have := Nat.mod_lt chLen hw0; omega), Nat.zero_add]
    have hq_lt_src : q < wordsFor w srcLen := lt_of_lt_of_le (NativePhaseReloc.wordsFor_of_mod_ne hw0 chLen hr0) (wordsFor_mono w (Nat.sub_le srcLen 1))
    have hReadQ : cL.data.mem (srcBase + q) = c.data.mem (srcBase + q) := by
      rw [hMemL, writeWords_out]; rw [List.length_map, List.length_range, show (srcLen - 1) / w = q from rfl]; rcases hDisj with hd | hd <;> [left; right] <;> omega
    let vq := c.data.mem (srcBase + q)
    have hShrQ : vq >>> 1 < 2 ^ w := by rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (hWordsFit q hq_lt_src)
    have hPowRem : 2 ^ rem < 2 ^ w := Nat.pow_lt_pow_right (by decide) hrem_lt
    have hFitPowRem : Fits w (1 <<< rem) := by unfold Fits; simpa [Nat.one_shiftLeft] using hPowRem
    have hFitMaskRem : Fits w ((1 <<< rem) - 1) := by unfold Fits; rw [Nat.one_shiftLeft]; omega
    let tailW := (vq >>> 1) &&& ((1 <<< rem) - 1)
    have hTailLt : tailW < 2 ^ w := by dsimp [tailW]; rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]; exact lt_trans (Nat.mod_lt _ (by positivity)) hPowRem
    have hTailEq : tailW = shiftRightWordAt w c.data.mem srcBase srcLen q := by dsimp [tailW, vq, rem, q, chLen]; rw [Nat.one_shiftLeft]; exact (shiftRightWordAt_tail hw c.data.mem srcBase srcLen hPos hr0).symm
    let s18 := RAMCfg.mk (basePC + 18) c₁₆.data (c₁₆.time + 1) c₁₆.queries c₁₆.touched
    have e17 := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c₁₆ hp17 (by dsimp [c₁₆]; tc_upd; rw [hZL]; exact hr0) (by dsimp [c₁₆]; dsimp [c₅] at htL; omega)
    have hsTail := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := tail6) hTail6 (c := s18) rfl
      ⟨by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hOPL, hReadQ, hOL]; exact hShrQ,
       by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hOL]; exact hFitPowRem,
       by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hOL]; exact hFitMaskRem,
       by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hOPL, hReadQ, hOL]; exact hTailLt, trivial⟩ (by dsimp [s18, c₁₆, tail6]; dsimp [c₅] at htL; omega)
    let s24 : RAMCfg (linkRegs r_R r_A) := ⟨basePC + 24, straightData tail6 s18.data, s18.time + 6, s18.queries, straightTouched tail6 s18.data s18.touched⟩
    have hFrT : ∀ rg, rg ∉ ([regTmp1, regTmp2] : List _) → s24.data.regs rg = cL.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      rw [straightData_regs_of_not_mem tail6 s18.data rg (by dsimp [tail6, AutoLinkNativeRamExec.straightWrittenRegs]; simp [hrg.1, hrg.2])]
      dsimp [s18, c₁₆, RAMData.set]; rw [Function.update_of_ne hrg.2]
    have hMemEnd : s24.data.mem = writeWords c.data.mem dstBase (packBits w ((unpackWords w c.data.mem srcBase srcLen).drop 1)) := by
      dsimp [s24, s18, c₁₆, tail6]; tc_upd; rw [hCurL, hOPL, hReadQ, hOL, hMemL, packBits_drop1_eq_ofFn (by omega) c.data.mem srcBase srcLen]
      have hOfFnEq : (List.ofFn fun k : Fin (wordsFor w chLen) => shiftRightWordAt w c.data.mem srcBase srcLen k.val) =
          (List.range q).map (shiftRightWordAt w c.data.mem srcBase srcLen) ++ [tailW] := by
        rw [hTailEq]; refine List.ext_getElem (by simp [hwf_eq]) fun k h1 _ => ?_; rw [List.getElem_ofFn]
        by_cases hkq : k < q
        · rw [List.getElem_append_left (by simp [hkq]), List.getElem_map, List.getElem_range]
        · have hk_eq : k = q := by rw [List.length_ofFn, hwf_eq] at h1; omega
          subst hk_eq; simp
      change Function.update (writeWords c.data.mem dstBase _) (dstBase + q) tailW = writeWords c.data.mem dstBase (List.ofFn _)
      rw [hOfFnEq]; simpa [List.length_map, List.length_range] using writeWords_append_singleton c.data.mem dstBase ((List.range q).map (shiftRightWordAt w c.data.mem srcBase srcLen)) tailW
    exact ⟨s24, hPreAll.trans (e17.trans hsTail), rfl,
      (hFrT regStage (by simp [sysReg, Fin.ext_iff])).trans hStgL, (hFrT regSrcB (by simp [sysReg, Fin.ext_iff])).trans hSBL,
      hMemEnd, hqL,
      fun x hx => by
        dsimp [s24, s18, c₁₆, tail6] at hx; tc_upd_at hx; rw [hCurL, hOPL] at hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by rw [hwf_eq]; exact Nat.lt_succ_self q) dstBase⟩)
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hq_lt_src srcBase⟩))
          · exact hTcL hx,
      by dsimp [s24, s18, c₁₆]; dsimp [c₅] at htL; omega,
      fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        rcases hrg with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        exact (hFrT rg (by simp [h6, h7])).trans ((hFrL rg (by simp [h5, h4, h6, h7])).trans (hFr5 rg (by simp [h1, h2, h3, h4])))⟩

/-! ### Index-keyed jump tables & stage micro-gadgets -/

/-- Index-keyed jump table (`2 * tgts.length + 1` instructions): compares `regKey` against
`startIdx + i` for each `tgts[i]` using scratch `regTmp`, falling through to `faultPC`. -/
@[expose] def idxTableCode {r : ℕ} (regKey regTmp : Fin r) :
    ℕ → List ℕ → ℕ → RAMProgram r
  | _, [], faultPC => [.jump faultPC]
  | idx, tgtPC :: rest, faultPC =>
      [ .const regTmp idx,
        .branch (.eq regKey regTmp) tgtPC ] ++
      idxTableCode regKey regTmp (idx + 1) rest faultPC

@[simp] theorem idxTableCode_length {r : ℕ} (regKey regTmp : Fin r) :
    ∀ (startIdx : ℕ) (tgts : List ℕ) (faultPC : ℕ),
      (idxTableCode regKey regTmp startIdx tgts faultPC).length = 2 * tgts.length + 1
  | _, [], _ => rfl
  | idx, _ :: rest, faultPC => by
      simp only [idxTableCode, List.length_append, List.length_cons, List.length_nil,
        idxTableCode_length regKey regTmp (idx + 1) rest faultPC]
      omega

theorem idxTableCode_progAllowed {r : ℕ} {regOK : Fin r → Bool} {tgtOK : ℕ → Prop} {faultPC : ℕ}
    (regKey regTmp : Fin r) (hTmp : regOK regTmp = true) (hFault : tgtOK faultPC) :
    ∀ (startIdx : ℕ) (tgts : List ℕ),
      (∀ t ∈ tgts, tgtOK t) →
      ProgAllowed regOK tgtOK (idxTableCode regKey regTmp startIdx tgts faultPC)
  | _, [], _ => by simp [idxTableCode, InstrAllowed, hFault]
  | idx, tgtPC :: rest, hTgts => by
      simp only [idxTableCode]
      exact progAllowed_append
        (by simp [InstrAllowed, hTmp, hTgts tgtPC (List.mem_cons_self ..)])
        (idxTableCode_progAllowed regKey regTmp hTmp hFault (idx + 1) rest
          fun t ht => hTgts t (List.mem_cons_of_mem _ ht))

theorem idxTableCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {regKey regTmp : Fin r} (hNe : regKey ≠ regTmp) :
    ∀ (startIdx i basePC faultPC : ℕ) (tgts : List ℕ) (hi : i < tgts.length),
      ProgAt p basePC (idxTableCode regKey regTmp startIdx tgts faultPC) →
      ∀ (c : RAMCfg r),
        c.pc = basePC →
        c.data.regs regKey = startIdx + i →
        Fits w (startIdx + i) →
        c.time + 2 * (i + 1) ≤ maxTime →
        ∃ c' : RAMCfg r,
          ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
          c'.pc = tgts[i]'hi ∧
          (∀ rg : Fin r, rg ≠ regTmp → c'.data.regs rg = c.data.regs rg) ∧
          c'.data.mem = c.data.mem ∧
          c'.queries = c.queries ∧
          c'.touched = c.touched ∧
          c'.time = c.time + 2 * (i + 1)
  | _, _, _, _, [], hi, _, _, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | startIdx, 0, basePC, faultPC, tgtPC :: rest, _, hProg, c, hpc, hKey, hFit, hTime => by
      obtain ⟨hHead, _⟩ := ProgAt.split_append hProg
      have hp0 : p[basePC]? = some (.const regTmp startIdx) := hHead 0 (by simp)
      have hp1 : p[basePC + 1]? = some (.branch (.eq regKey regTmp) tgtPC) := hHead 1 (by simp)
      let c₁ := RAMCfg.mk (basePC + 1) (c.data.set regTmp startIdx) (c.time + 1) c.queries c.touched
      have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
        simpa [c₁, hpc] using exec_const (spec := spec) c (by rw [hpc]; exact hp0)
          (by simpa using hFit) (by omega)
      let c₂ := RAMCfg.mk tgtPC c₁.data (c₁.time + 1) c₁.queries c₁.touched
      have hs1 : ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ :=
        exec_branch_eq_true c₁ hp1
          (by simp [c₁, RAMData.set, Function.update_of_ne hNe, hKey])
          (by dsimp [c₁]; omega)
      exact ⟨c₂, hs0.trans hs1, rfl,
        fun rg hrg => by simp [c₂, c₁, RAMData.set, Function.update_of_ne hrg],
        rfl, rfl, rfl, by dsimp [c₂, c₁]⟩
  | startIdx, i + 1, basePC, faultPC, tgtPC :: rest, hi, hProg, c, hpc, hKey, hFit, hTime => by
      obtain ⟨hHead, hRest0⟩ := ProgAt.split_append hProg
      have hRest : ProgAt p (basePC + 2)
          (idxTableCode regKey regTmp (startIdx + 1) rest faultPC) := by
        simpa [Nat.add_assoc] using hRest0
      have hp0 : p[basePC]? = some (.const regTmp startIdx) := hHead 0 (by simp)
      have hp1 : p[basePC + 1]? = some (.branch (.eq regKey regTmp) tgtPC) := hHead 1 (by simp)
      let c₁ := RAMCfg.mk (basePC + 1) (c.data.set regTmp startIdx) (c.time + 1) c.queries c.touched
      have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
        simpa [c₁, hpc] using exec_const (spec := spec) c (by rw [hpc]; exact hp0)
          (by unfold Fits at hFit ⊢; omega) (by omega)
      let c₂ := RAMCfg.mk (basePC + 2) c₁.data (c₁.time + 1) c₁.queries c₁.touched
      have hNeKey : c₁.data.regs regKey ≠ c₁.data.regs regTmp := by
        simp only [c₁, RAMData.set, Function.update_of_ne hNe, Function.update_self, hKey]
        omega
      have hs1 : ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ :=
        exec_branch_eq_false c₁ hp1 hNeKey (by dsimp [c₁]; omega)
      have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
      have hKey2 : c₂.data.regs regKey = (startIdx + 1) + i := by
        simp only [c₂, c₁, RAMData.set, Function.update_of_ne hNe, hKey]
        omega
      have hFit2 : Fits w ((startIdx + 1) + i) := by unfold Fits at hFit ⊢; omega
      have hTime2 : c₂.time + 2 * (i + 1) ≤ maxTime := by dsimp [c₂, c₁]; omega
      obtain ⟨c', hc', hpc', hrg', hmem', hq', htc', ht'⟩ :=
        idxTableCode_exec (spec := spec) (maxTime := maxTime) hNe (startIdx + 1) i (basePC + 2)
          faultPC rest hi' hRest c₂ rfl hKey2 hFit2 hTime2
      refine ⟨c', hs0.trans (hs1.trans hc'), hpc',
        fun rg hrg => (hrg' rg hrg).trans (by simp [c₂, c₁, RAMData.set, Function.update_of_ne hrg]),
        hmem', hq', htc', by dsimp [c₂, c₁] at ht'; omega⟩

/-- Extract `decodeOrDefault false (unpackWords w mem (regs regAPtr) (regs regALen))` as `0`/`1`
into `regBit` (`5` instructions, `≤ 5` steps, `0` `.query`s). -/
@[expose] def extractBoolBitCode {r_R r_A : ℕ} (regBit : Fin (linkRegs r_R r_A)) (basePC : ℕ) :
    RAMProgram (linkRegs r_R r_A) :=
  [ .const regBit 0,
    .branch (.eq regALen regZero) (basePC + 5),
    .load regBit regAPtr,
    .bin .and regBit regBit regOne,
    .jump (basePC + 5) ]

@[simp] theorem extractBoolBitCode_length {r_R r_A : ℕ}
    (regBit : Fin (linkRegs r_R r_A)) (basePC : ℕ) :
    (extractBoolBitCode regBit basePC).length = 5 := rfl

theorem extractBoolBitCode_progAllowed {r_R r_A : ℕ} {tgtOK : ℕ → Prop}
    (regBit : Fin (linkRegs r_R r_A)) (basePC : ℕ)
    (hBit : (!isProtectedCapReg regBit) = true)
    (hEnd : tgtOK (basePC + 5)) :
    ProgAllowed (fun rg => !isProtectedCapReg rg) tgtOK (extractBoolBitCode regBit basePC) := by
  simp [extractBoolBitCode, InstrAllowed, hBit, hEnd]

theorem extractBoolBitCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A w maxTime basePC : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    {regBit : Fin (linkRegs r_R r_A)}
    (hw : 1 ≤ w)
    (hNeZ : regZero ≠ regBit) (hNeO : regOne ≠ regBit)
    (hNeAP : regAPtr ≠ regBit) (hNeAL : regALen ≠ regBit)
    (hProg : ProgAt p basePC (extractBoolBitCode regBit basePC))
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    (hTime : c.time + 5 ≤ maxTime) :
    let bs := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    let b := decodeOrDefault false bs
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 5 ∧
      c'.data.regs regBit = (if b then 1 else 0) ∧
      (∀ rg : Fin (linkRegs r_R r_A), rg ≠ regBit → c'.data.regs rg = c.data.regs rg) ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      (c.data.regs regALen = 0 → c'.touched = c.touched) ∧
      c'.touched ⊆ insert (c.data.regs regAPtr) c.touched ∧
      c'.time ≤ c.time + 5 := by
  dsimp only
  have hp0 : p[basePC]? = some (.const regBit 0) := hProg 0 (by simp)
  have hp1 : p[basePC + 1]? = some (.branch (.eq regALen regZero) (basePC + 5)) := hProg 1 (by simp)
  have hp2 : p[basePC + 2]? = some (.load regBit regAPtr) := hProg 2 (by simp)
  have hp3 : p[basePC + 3]? = some (.bin .and regBit regBit regOne) := hProg 3 (by simp)
  have hp4 : p[basePC + 4]? = some (.jump (basePC + 5)) := hProg 4 (by simp)
  let c₁ := RAMCfg.mk (basePC + 1) (c.data.set regBit 0) (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
    simpa [c₁, hpc] using exec_const (spec := spec) c (by rw [hpc]; exact hp0)
      (Nat.two_pow_pos w) (by omega)
  by_cases hAL0 : c.data.regs regALen = 0
  · let c₂ := RAMCfg.mk (basePC + 5) c₁.data (c₁.time + 1) c₁.queries c₁.touched
    have hs1 : ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ :=
      exec_branch_eq_true c₁ hp1
        (by simp [c₁, RAMData.set, Function.update_of_ne hNeAL, Function.update_of_ne hNeZ,
          hAL0, hZero])
        (by dsimp [c₁]; omega)
    have hbs0 : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = [] := by
      rw [hAL0]
      exact List.eq_nil_of_length_eq_zero (unpackWords_length (by omega : 0 < w) _ _ 0)
    refine ⟨c₂, hs0.trans hs1, rfl, ?_,
      fun rg hrg => by simp [c₂, c₁, RAMData.set, Function.update_of_ne hrg],
      rfl, rfl, fun _ => rfl, Finset.subset_insert _ _, by dsimp [c₂, c₁]; omega⟩
    rw [hbs0]
    have hDecNil : decodeOrDefault false ([] : List Bool) = false := by
      unfold decodeOrDefault; rfl
    rw [hDecNil]
    simp [c₂, c₁, RAMData.set]
  · let v := c.data.mem (c.data.regs regAPtr)
    let c₂ := RAMCfg.mk (basePC + 2) c₁.data (c₁.time + 1) c₁.queries c₁.touched
    have hs1 : ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ :=
      exec_branch_eq_false c₁ hp1
        (by simp [c₁, RAMData.set, Function.update_of_ne hNeAL, Function.update_of_ne hNeZ,
          hZero, hAL0])
        (by dsimp [c₁]; omega)
    let c₃ := RAMCfg.mk (basePC + 3) (c₂.data.set regBit v) (c₂.time + 1) c₂.queries
      (insert (c.data.regs regAPtr) c₂.touched)
    have hs2 : ramExec (spec := spec) w p maxTime c₂ = ramExec (spec := spec) w p maxTime c₃ :=
      exec_load c₂ hp2
        (by simp [c₂, c₁, RAMData.set, Function.update_of_ne hNeAP])
        rfl (by dsimp [c₂, c₁]; omega)
    let bitVal := v &&& 1
    have hFitBV : Fits w bitVal := by
      unfold Fits
      have hle : bitVal ≤ 1 := Nat.and_le_right
      have h2 : 2 ≤ 2 ^ w := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
      omega
    let c₄ := RAMCfg.mk (basePC + 4) (c₃.data.set regBit bitVal) (c₃.time + 1) c₃.queries c₃.touched
    have hs3 : ramExec (spec := spec) w p maxTime c₃ = ramExec (spec := spec) w p maxTime c₄ :=
      exec_bin c₃ hp3
        (by simp [c₃, c₂, c₁, RAMData.set, RAMBinOp.eval, Function.update_of_ne hNeO, hOne, bitVal])
        hFitBV (by dsimp [c₃, c₂, c₁]; omega)
    let c₅ := RAMCfg.mk (basePC + 5) c₄.data (c₄.time + 1) c₄.queries c₄.touched
    have hs4 : ramExec (spec := spec) w p maxTime c₄ = ramExec (spec := spec) w p maxTime c₅ :=
      exec_jump c₄ hp4 (by dsimp [c₄, c₃, c₂, c₁]; omega)
    have hBitEq : bitVal =
        if decodeOrDefault false
            (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) then 1 else 0 := by
      set bs := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
      have hbs_len : bs.length = c.data.regs regALen :=
        unpackWords_length (by omega) c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
      have hbs_pos : 0 < bs.length := by omega
      have hget0 : bs[0]'hbs_pos = v.testBit 0 := by
        have h := unpackWords_getElem (by omega : 0 < w) c.data.mem (c.data.regs regAPtr)
          (c.data.regs regALen) 0 (by omega)
        simpa using h
      rcases hbs_hd : bs with _ | ⟨hd, tl⟩
      · simp [hbs_hd] at hbs_pos
      · simp only [hbs_hd, List.getElem_cons_zero] at hget0
        have hDec : decodeOrDefault false (hd :: tl) = hd := rfl
        rw [hDec, hget0]
        dsimp [bitVal]
        rw [Nat.and_one_is_mod, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one v with hm | hm <;> simp [hm]
    refine ⟨c₅, hs0.trans (hs1.trans (hs2.trans (hs3.trans hs4))), rfl,
      by simp [c₅, c₄, RAMData.set, hBitEq],
      fun rg hrg => by simp [c₅, c₄, c₃, c₂, c₁, RAMData.set, Function.update_of_ne hrg],
      rfl, rfl, fun h0 => absurd h0 hAL0, Finset.Subset.rfl, by dsimp [c₅, c₄, c₃, c₂, c₁]; omega⟩

/-- Write `[1, regs regBit]` (`ramLoad w snap [b]` at `regs regBank`) in `3` instructions. -/
@[expose] def loadBoolAtBankCode {r_R r_A : ℕ} (regBit : Fin (linkRegs r_R r_A)) :
    RAMProgram (linkRegs r_R r_A) :=
  [ .store regBank regOne,
    .bin .add regTmp1 regBank regOne,
    .store regTmp1 regBit ]

@[simp] theorem loadBoolAtBankCode_length {r_R r_A : ℕ} (regBit : Fin (linkRegs r_R r_A)) :
    (loadBoolAtBankCode regBit).length = 3 := rfl

theorem loadBoolAtBankCode_progAllowed {r_R r_A : ℕ} {tgtOK : ℕ → Prop}
    (regBit : Fin (linkRegs r_R r_A)) :
    ProgAllowed (fun rg => !isProtectedCapReg rg) tgtOK (loadBoolAtBankCode regBit) := by
  have r16 : (!isProtectedCapReg (regTmp1 (r_R := r_R) (r_A := r_A))) = true := rfl
  simp [loadBoolAtBankCode, InstrAllowed, r16]

theorem packBits_singleton_bool {w : ℕ} (hw : 1 ≤ w) (b : Bool) :
    packBits w [b] = [if b then 1 else 0] := by
  have hw0 : 0 < w := by omega
  have hlen : (packBits w [b]).length = 1 := by
    rw [packBits_length hw0, List.length_singleton]
    unfold wordsFor
    simp only [show ¬ w = 0 by omega, ↓reduceIte, show 1 + w - 1 = w by omega, Nat.div_self hw0]
  refine List.ext_getElem (by simp [hlen]) fun i hi1 _ => ?_
  have hi0 : i = 0 := by omega
  subst hi0
  rw [packBits_getElem [b] 0 hi1]
  simp only [Nat.zero_mul, List.drop_zero, List.take_of_length_le (by simp; omega : ([b]).length ≤ w)]
  simp [bitsToNat]

theorem loadBoolAtBankCode_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r₀ r_R r_A w maxTime bankBase bankSize basePC : ℕ}
    {p : RAMProgram (linkRegs r_R r_A)} {regBit : Fin (linkRegs r_R r_A)}
    (hw : 2 ≤ w)
    (hNeT1 : regBit ≠ regTmp1)
    (hBank2 : 2 ≤ bankSize)
    (hEndBank : bankBase + bankSize ≤ 2 ^ w)
    (hProg : ProgAt p basePC (loadBoolAtBankCode regBit))
    (snap : RAMSnapshot r₀) (b : Bool)
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC)
    (hOne : c.data.regs regOne = 1)
    (hBank : c.data.regs regBank = bankBase)
    (hBit : c.data.regs regBit = (if b then 1 else 0))
    (hMemSnap : ∀ u < bankSize, c.data.mem (bankBase + u) = snap.data.mem u)
    (hTime : c.time + 3 ≤ maxTime) :
    ∃ (c₀ : RAMCfg r₀) (c' : RAMCfg (linkRegs r_R r_A)),
      ramLoad w snap [b] = some c₀ ∧
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + 3 ∧
      c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧
      c₀.data.regs = snap.data.regs ∧
      (∀ u < bankSize, c'.data.mem (bankBase + u) = c₀.data.mem u) ∧
      (∀ addr, (addr < bankBase ∨ bankBase + 2 ≤ addr) → c'.data.mem addr = c.data.mem addr) ∧
      (∀ addr, c.data.mem addr < 2 ^ w → c'.data.mem addr < 2 ^ w) ∧
      (∀ rg : Fin (linkRegs r_R r_A), rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg) ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.Ico bankBase (bankBase + 2) ∧
      c'.time = c.time + 3 := by
  have hPow2 : 4 ≤ 2 ^ w := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw)
  have hFit1 : Fits w 1 := by unfold Fits; omega
  have hFit2 : Fits w 2 := by unfold Fits; omega
  have hFitB1 : Fits w (bankBase + 1) := by unfold Fits; omega
  have hLoad : ramLoad w snap [b] = some { pc := 0, data := ⟨snap.data.regs, writeWords snap.data.mem 0 [1, if b then 1 else 0]⟩, time := 0, queries := 0, touched := snap.touched ∪ Finset.range 2 } := by
    unfold ramLoad; simp [packBits_singleton_bool (w := w) (by omega) b, hFit1, hFit2]
  have hs := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := loadBoolAtBankCode regBit) hProg hpc
    ⟨by tc_upd; rw [hBank, hOne]; exact hFitB1, trivial⟩ (by simp; omega)
  have hMemEq : (straightData (loadBoolAtBankCode regBit) c.data).mem = Function.update (Function.update c.data.mem bankBase 1) (bankBase + 1) (if b then 1 else 0) := by
    dsimp [loadBoolAtBankCode]; tc_upd; rw [Function.update_of_ne hNeT1, hBank, hOne, hBit]
  refine ⟨_, _, hLoad, hs, rfl, rfl, rfl, rfl, rfl,
    fun u hu => by
      rw [hMemEq]; rcases u with _ | _ | u'
      · simp [writeWords_cons, writeWords_nil]
      · simp [writeWords_cons, writeWords_nil]
      · dsimp only; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hMemSnap _ hu, writeWords_out snap.data.mem 0 [1, if b then 1 else 0] (u' + 1 + 1) (by simp)],
    fun addr hOut => by rw [hMemEq, Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
    fun addr hLt => by
      rw [hMemEq]
      by_cases h1 : addr = bankBase + 1
      · subst h1; rw [Function.update_self]; split <;> omega
      · rw [Function.update_of_ne h1]
        by_cases h0 : addr = bankBase
        · subst h0; rw [Function.update_self]; omega
        · rw [Function.update_of_ne h0]; exact hLt,
    fun rg hrg => straightData_regs_of_not_mem (loadBoolAtBankCode regBit) c.data rg (by dsimp [loadBoolAtBankCode, AutoLinkNativeRamExec.straightWrittenRegs]; simp [hrg]),
    rfl, fun x hx => by
      dsimp [loadBoolAtBankCode] at hx; tc_upd_at hx; rw [hBank, hOne] at hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        · exact Finset.mem_union_left _ hx,
    rfl⟩

/-- `5`-instruction 2-way query router for `Adv` stages: sets `regHubCaller := callerID`, inspects
bit `0` of `mem[regAPtr]`, branches to `primCallPC` if `false` (`.inl`), else jumps to `chalCallPC`
(`.inr`). -/
@[expose] def qRouter2Code {r_R r_A : ℕ}
    (regHubCaller : Fin (linkRegs r_R r_A))
    (callerID primCallPC chalCallPC : ℕ) : RAMProgram (linkRegs r_R r_A) :=
  [ .const regHubCaller callerID,
    .load regTmp1 regAPtr,
    .bin .and regTmp1 regTmp1 regOne,
    .branch (.eq regTmp1 regZero) primCallPC,
    .jump chalCallPC ]

@[simp] theorem qRouter2Code_length {r_R r_A : ℕ}
    (regHubCaller : Fin (linkRegs r_R r_A)) (callerID primCallPC chalCallPC : ℕ) :
    (qRouter2Code regHubCaller callerID primCallPC chalCallPC).length = 5 := rfl

theorem qRouter2Code_progAllowed {r_R r_A : ℕ} {tgtOK : ℕ → Prop}
    (regHubCaller : Fin (linkRegs r_R r_A)) (callerID primCallPC chalCallPC : ℕ)
    (hHC : (!isProtectedCapReg regHubCaller) = true)
    (hPrim : tgtOK primCallPC) (hChal : tgtOK chalCallPC) :
    ProgAllowed (fun rg => !isProtectedCapReg rg) tgtOK
      (qRouter2Code regHubCaller callerID primCallPC chalCallPC) := by
  have r16 : (!isProtectedCapReg (regTmp1 (r_R := r_R) (r_A := r_A))) = true := rfl
  simp [qRouter2Code, InstrAllowed, hHC, r16, hPrim, hChal]

theorem qRouter2Code_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A w maxTime callerID primCallPC chalCallPC basePC : ℕ}
    {p : RAMProgram (linkRegs r_R r_A)} {regHubCaller : Fin (linkRegs r_R r_A)}
    (hw : 1 ≤ w)
    (hHC_Z : regZero ≠ regHubCaller) (hHC_O : regOne ≠ regHubCaller)
    (hHC_AP : regAPtr ≠ regHubCaller) (hHC_T1 : regHubCaller ≠ regTmp1)
    (hFitID : Fits w callerID)
    (hProg : ProgAt p basePC (qRouter2Code regHubCaller callerID primCallPC chalCallPC))
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = basePC)
    (hZero : c.data.regs regZero = 0) (hOne : c.data.regs regOne = 1)
    {hd : Bool} {tl : List Bool}
    (hBs : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = hd :: tl)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = (if hd then chalCallPC else primCallPC) ∧
      c'.data.regs regHubCaller = callerID ∧
      (∀ rg : Fin (linkRegs r_R r_A),
        rg ≠ regHubCaller → rg ≠ regTmp1 → c'.data.regs rg = c.data.regs rg) ∧
      c'.data.mem = c.data.mem ∧
      c'.queries = c.queries ∧
      c'.touched = insert (c.data.regs regAPtr) c.touched ∧
      c'.time ≤ c.time + 5 := by
  have hp0 : p[basePC]? = some (.const regHubCaller callerID) := hProg 0 (by simp)
  have hp1 : p[basePC + 1]? = some (.load regTmp1 regAPtr) := hProg 1 (by simp)
  have hp2 : p[basePC + 2]? = some (.bin .and regTmp1 regTmp1 regOne) := hProg 2 (by simp)
  have hp3 : p[basePC + 3]? = some (.branch (.eq regTmp1 regZero) primCallPC) := hProg 3 (by simp)
  have hp4 : p[basePC + 4]? = some (.jump chalCallPC) := hProg 4 (by simp)
  let v := c.data.mem (c.data.regs regAPtr)
  have hHdEq : v.testBit 0 = hd := by
    have hlen := unpackWords_length (by omega : 0 < w) c.data.mem (c.data.regs regAPtr)
      (c.data.regs regALen)
    have hpos : 0 < c.data.regs regALen := by rw [← hlen, hBs]; simp
    have h0 := unpackWords_getElem (by omega : 0 < w) c.data.mem (c.data.regs regAPtr)
      (c.data.regs regALen) 0 hpos
    have hhd0 : (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen))[0]? =
        some hd := by rw [hBs]; rfl
    have hposL : 0 < (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)).length := by
      rw [hlen]; exact hpos
    rw [List.getElem?_eq_getElem hposL, Option.some.injEq] at hhd0
    rw [hhd0] at h0
    simpa using h0.symm
  let c₁ := RAMCfg.mk (basePC + 1) (c.data.set regHubCaller callerID) (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
    simpa [c₁, hpc] using exec_const (spec := spec) c (by rw [hpc]; exact hp0) hFitID (by omega)
  let c₂ := RAMCfg.mk (basePC + 2) (c₁.data.set regTmp1 v) (c₁.time + 1) c₁.queries
    (insert (c.data.regs regAPtr) c₁.touched)
  have hs1 : ramExec (spec := spec) w p maxTime c₁ = ramExec (spec := spec) w p maxTime c₂ :=
    exec_load c₁ hp1 (by simp [c₁, RAMData.set, Function.update_of_ne hHC_AP]) rfl
      (by dsimp [c₁]; omega)
  let bitVal := v &&& 1
  have hBV : bitVal = if hd then 1 else 0 := by
    dsimp [bitVal]
    rw [Nat.and_one_is_mod, ← hHdEq, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one v with hm | hm <;> simp [hm]
  have hFitBV : Fits w bitVal := by
    unfold Fits; rw [hBV]
    have h2 : 2 ≤ 2 ^ w := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw)
    split <;> omega
  let c₃ := RAMCfg.mk (basePC + 3) (c₂.data.set regTmp1 bitVal) (c₂.time + 1) c₂.queries c₂.touched
  have hs2 : ramExec (spec := spec) w p maxTime c₂ = ramExec (spec := spec) w p maxTime c₃ :=
    exec_bin c₂ hp2
      (by simp [c₂, c₁, RAMData.set, RAMBinOp.eval,
        Function.update_of_ne (sysReg_ne (by decide) : regOne ≠ regTmp1),
        Function.update_of_ne hHC_O, hOne, bitVal])
      hFitBV (by dsimp [c₂, c₁]; omega)
  cases hd
  · let c₄ := RAMCfg.mk primCallPC c₃.data (c₃.time + 1) c₃.queries c₃.touched
    have hs3 : ramExec (spec := spec) w p maxTime c₃ = ramExec (spec := spec) w p maxTime c₄ :=
      exec_branch_eq_true c₃ hp3
        (by simp [c₃, c₂, c₁, RAMData.set,
          Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1),
          Function.update_of_ne hHC_Z, hZero, hBV])
        (by dsimp [c₃, c₂, c₁]; omega)
    exact ⟨c₄, hs0.trans (hs1.trans (hs2.trans hs3)), rfl,
      by simp [c₄, c₃, c₂, c₁, RAMData.set, Function.update_of_ne hHC_T1],
      fun rg h1 h2 => by simp [c₄, c₃, c₂, c₁, RAMData.set,
        Function.update_of_ne h1, Function.update_of_ne h2],
      rfl, rfl, rfl, by dsimp [c₄, c₃, c₂, c₁]; omega⟩
  · let c₄ := RAMCfg.mk (basePC + 4) c₃.data (c₃.time + 1) c₃.queries c₃.touched
    have hs3 : ramExec (spec := spec) w p maxTime c₃ = ramExec (spec := spec) w p maxTime c₄ :=
      exec_branch_eq_false c₃ hp3
        (by simp [c₃, c₂, c₁, RAMData.set,
          Function.update_of_ne (sysReg_ne (by decide) : regZero ≠ regTmp1),
          Function.update_of_ne hHC_Z, hZero, hBV])
        (by dsimp [c₃, c₂, c₁]; omega)
    let c₅ := RAMCfg.mk chalCallPC c₄.data (c₄.time + 1) c₄.queries c₄.touched
    have hs4 : ramExec (spec := spec) w p maxTime c₄ = ramExec (spec := spec) w p maxTime c₅ :=
      exec_jump c₄ hp4 (by dsimp [c₄, c₃, c₂, c₁]; omega)
    exact ⟨c₅, hs0.trans (hs1.trans (hs2.trans (hs3.trans hs4))), rfl,
      by simp [c₅, c₄, c₃, c₂, c₁, RAMData.set, Function.update_of_ne hHC_T1],
      fun rg h1 h2 => by simp [c₅, c₄, c₃, c₂, c₁, RAMData.set,
        Function.update_of_ne h1, Function.update_of_ne h2],
      rfl, rfl, rfl, by dsimp [c₅, c₄, c₃, c₂, c₁]; omega⟩

/-! ### Global `PrimHub` registers (`fR 0..2`) & unified `primHubTailCode` -/

/-- Caller return-target index register (`fR 0`). -/
@[expose] def regHubCaller {r_R r_A : ℕ} (hr : 3 ≤ r_R) : Fin (linkRegs r_R r_A) :=
  fR ⟨0, by omega⟩

/-- Post-query wrapper selector register (`fR 1`: `0 = pass`, `1 = stripFalse`, `2 = liftInr2`,
`3 = liftInrRaw`, `4 = flipTag`). -/
@[expose] def regHubWrap {r_R r_A : ℕ} (hr : 3 ≤ r_R) : Fin (linkRegs r_R r_A) :=
  fR ⟨1, by omega⟩

/-- Saved caller `regAOut` register (`fR 2`) across pre/post query shims. -/
@[expose] def regHubSaveOut {r_R r_A : ℕ} (hr : 3 ≤ r_R) : Fin (linkRegs r_R r_A) :=
  fR ⟨2, by omega⟩

/-- Fixed entry PCs of the 5 `primHubTailCode` caller entry points (at `afterDPC := dPC + queryDispatchLen mode`). -/
@[expose] def hubPassEntryPC      (afterDPC : ℕ) : ℕ := afterDPC + 11
@[expose] def hubStripFalseEntryPC (afterDPC : ℕ) : ℕ := afterDPC + 15
@[expose] def hubLiftInr2EntryPC  (afterDPC : ℕ) : ℕ := afterDPC + 81
@[expose] def hubLiftInrRawEntryPC (afterDPC : ℕ) : ℕ := afterDPC + 260
@[expose] def hubFlipTagEntryPC   (afterDPC : ℕ) : ℕ := afterDPC + 325
@[expose] def hubRetTreePC        (afterDPC : ℕ) : ℕ := afterDPC + 447

@[expose] def hubPassEntryCode {r_R r_A : ℕ} (hr : 3 ≤ r_R) (dPC : ℕ) :
    RAMProgram (linkRegs r_R r_A) :=
  [ .const (regHubWrap hr) 0,
    .copy regTmp1 regAPtr,
    .copy regTmp2 regAOut,
    .jump dPC ]

@[simp] theorem hubPassEntryCode_length {r_R r_A : ℕ} (hr : 3 ≤ r_R) (dPC : ℕ) :
    (hubPassEntryCode (r_A := r_A) hr dPC).length = 4 := rfl

@[expose] def hubStripFalsePairCode {r_R r_A : ℕ} (hr : 3 ≤ r_R)
    (hubBuf1 hubBuf2 dPC afterDPC : ℕ) : RAMProgram (linkRegs r_R r_A) :=
  let rHW := regHubWrap (r_A := r_A) hr
  let rSO := regHubSaveOut (r_A := r_A) hr
  let retPC := hubRetTreePC afterDPC
  ( [ .copy rSO regAOut,
      .const rHW 1,
      .copy regOutPtr regAPtr,
      .copy regOutLen regALen,
      .const regStage hubBuf1,
      .store regStage regZero ] ++
    wordShiftRight1PackCode (afterDPC + 21) ++
    [ .const regTmp1 hubBuf1,
      .copy regALen regSrcB,
      .const regTmp2 hubBuf2,
      .jump dPC ] ) ++
  ( [ .const regOutPtr hubBuf2,
      .copy regStage rSO,
      .const regPaused 0 ] ++
    wordShiftLeft1Code (afterDPC + 52) ++
    [ .copy regOutLen regSrcB,
      .copy regAOut rSO,
      .jump retPC ] )

@[simp] theorem hubStripFalsePairCode_length {r_R r_A : ℕ} (hr : 3 ≤ r_R)
    (hubBuf1 hubBuf2 dPC afterDPC : ℕ) :
    (hubStripFalsePairCode (r_A := r_A) hr hubBuf1 hubBuf2 dPC afterDPC).length = 66 := by
  simp [hubStripFalsePairCode]

@[expose] def hubLiftInr2PreSubCode {r_R r_A : ℕ} (hr : 3 ≤ r_R)
    (hubBuf1 hubBuf2 dPC afterDPC : ℕ) : RAMProgram (linkRegs r_R r_A) :=
  let rHW := regHubWrap (r_A := r_A) hr
  let rSO := regHubSaveOut (r_A := r_A) hr
  ( [ .copy rSO regAOut,
      .const rHW 2,
      .copy regOutPtr regAPtr,
      .copy regOutLen regALen,
      .const regStage hubBuf1 ] ++
    wordShiftRight1PackCode (afterDPC + 86) ) ++
  ( [ .const regOutPtr hubBuf1,
      .copy regOutLen regSrcB,
      .const regStage hubBuf2,
      .const regPaused 1 ] ++
    wordShiftLeft1Code (afterDPC + 114) ) ++
  ( [ .const regOutPtr hubBuf2,
      .copy regOutLen regSrcB,
      .const regStage hubBuf1,
      .const regPaused 0 ] ++
    wordShiftLeft1Code (afterDPC + 144) ++
    [ .const regTmp1 hubBuf1,
      .copy regALen regSrcB,
      .const regTmp2 hubBuf2,
      .jump dPC ] )

@[simp] theorem hubLiftInr2PreSubCode_length {r_R r_A : ℕ} (hr : 3 ≤ r_R)
    (hubBuf1 hubBuf2 dPC afterDPC : ℕ) :
    (hubLiftInr2PreSubCode (r_A := r_A) hr hubBuf1 hubBuf2 dPC afterDPC).length = 93 := by
  simp [hubLiftInr2PreSubCode]

@[expose] def hubLiftInr2PostSubCode {r_R r_A : ℕ} (hr : 3 ≤ r_R)
    (hubBuf1 hubBuf2 afterDPC : ℕ) : RAMProgram (linkRegs r_R r_A) :=
  let rSO := regHubSaveOut (r_A := r_A) hr
  let retPC := hubRetTreePC afterDPC
  ( [ .const regOutPtr hubBuf2,
      .const regStage hubBuf1 ] ++
    wordShiftRight1PackCode (afterDPC + 176) ) ++
  ( [ .const regOutPtr hubBuf1,
      .copy regOutLen regSrcB,
      .const regStage hubBuf2 ] ++
    wordShiftRight1PackCode (afterDPC + 203) ) ++
  ( [ .const regOutPtr hubBuf2,
      .copy regOutLen regSrcB,
      .copy regStage rSO,
      .const regPaused 0 ] ++
    wordShiftLeft1Code (afterDPC + 231) ++
    [ .copy regOutLen regSrcB,
      .copy regAOut rSO,
      .jump retPC ] )

@[simp] theorem hubLiftInr2PostSubCode_length {r_R r_A : ℕ} (hr : 3 ≤ r_R)
    (hubBuf1 hubBuf2 afterDPC : ℕ) :
    (hubLiftInr2PostSubCode (r_A := r_A) hr hubBuf1 hubBuf2 afterDPC).length = 86 := by
  simp [hubLiftInr2PostSubCode]

@[expose] def hubLiftInrRawPairCode {r_R r_A : ℕ} (hr : 3 ≤ r_R)
    (hubBuf1 hubBuf2 dPC afterDPC : ℕ) : RAMProgram (linkRegs r_R r_A) :=
  let rHW := regHubWrap (r_A := r_A) hr
  let rSO := regHubSaveOut (r_A := r_A) hr
  let retPC := hubRetTreePC afterDPC
  ( [ .copy rSO regAOut,
      .const rHW 3,
      .copy regOutPtr regAPtr,
      .copy regOutLen regALen,
      .const regStage hubBuf2,
      .const regPaused 1 ] ++
    wordShiftLeft1Code (afterDPC + 266) ++
    [ .const regTmp1 hubBuf2,
      .copy regALen regSrcB,
      .const regTmp2 hubBuf1,
      .jump dPC ] ) ++
  ( [ .const regOutPtr hubBuf1,
      .copy regStage rSO ] ++
    wordShiftRight1PackCode (afterDPC + 298) ++
    [ .copy regOutLen regSrcB,
      .copy regAOut rSO,
      .jump retPC ] )

@[simp] theorem hubLiftInrRawPairCode_length {r_R r_A : ℕ} (hr : 3 ≤ r_R)
    (hubBuf1 hubBuf2 dPC afterDPC : ℕ) :
    (hubLiftInrRawPairCode (r_A := r_A) hr hubBuf1 hubBuf2 dPC afterDPC).length = 65 := by
  simp [hubLiftInrRawPairCode]

@[expose] def hubFlipTagPairCode {r_R r_A : ℕ} (hr : 3 ≤ r_R)
    (hubBuf1 hubBuf2 dPC afterDPC : ℕ) : RAMProgram (linkRegs r_R r_A) :=
  let rHW := regHubWrap (r_A := r_A) hr
  let rSO := regHubSaveOut (r_A := r_A) hr
  let retPC := hubRetTreePC afterDPC
  ( ( [ .copy rSO regAOut,
        .const rHW 4,
        .copy regOutPtr regAPtr,
        .copy regOutLen regALen,
        .const regStage hubBuf1 ] ++
      wordShiftRight1PackCode (afterDPC + 330) ) ++
    ( [ .const regOutPtr hubBuf1,
        .copy regOutLen regSrcB,
        .const regStage hubBuf2,
        .const regPaused 1 ] ++
      wordShiftLeft1Code (afterDPC + 358) ++
      [ .const regTmp1 hubBuf2,
        .copy regALen regSrcB,
        .const regTmp2 hubBuf1,
        .jump dPC ] ) ) ++
  ( ( [ .const regOutPtr hubBuf1,
        .const regStage hubBuf2 ] ++
      wordShiftRight1PackCode (afterDPC + 390) ) ++
    ( [ .const regOutPtr hubBuf2,
        .copy regOutLen regSrcB,
        .copy regStage rSO,
        .const regPaused 0 ] ++
      wordShiftLeft1Code (afterDPC + 418) ++
      [ .copy regOutLen regSrcB,
        .copy regAOut rSO,
        .jump retPC ] ) )

@[simp] theorem hubFlipTagPairCode_length {r_R r_A : ℕ} (hr : 3 ≤ r_R)
    (hubBuf1 hubBuf2 dPC afterDPC : ℕ) :
    (hubFlipTagPairCode (r_A := r_A) hr hubBuf1 hubBuf2 dPC afterDPC).length = 122 := by
  simp [hubFlipTagPairCode]

/-- Unified post-`queryDispatchCode` hub body (`448 + 2 * retTargets.length` instructions, `0` `.query`s),
providing all 5 `O(words)` hub shims (`pass`, `stripFalse`, `liftInr2`, `liftInrRaw`, `flipTag`)
and the `retTargets` return jump table around a single `queryDispatchCode` at `dPC`. -/
@[expose] def primHubTailCode {r_R r_A : ℕ} (hr : 3 ≤ r_R)
    (hubBuf1 hubBuf2 dPC afterDPC : ℕ) (retTargets : List ℕ) (faultPC : ℕ) :
    RAMProgram (linkRegs r_R r_A) :=
  idxTableCode (regHubWrap hr) regTmp1 0
    [hubRetTreePC afterDPC, afterDPC + 49, afterDPC + 174, afterDPC + 296, afterDPC + 388] faultPC ++
  hubPassEntryCode hr dPC ++
  hubStripFalsePairCode hr hubBuf1 hubBuf2 dPC afterDPC ++
  hubLiftInr2PreSubCode hr hubBuf1 hubBuf2 dPC afterDPC ++
  hubLiftInr2PostSubCode hr hubBuf1 hubBuf2 afterDPC ++
  hubLiftInrRawPairCode hr hubBuf1 hubBuf2 dPC afterDPC ++
  hubFlipTagPairCode hr hubBuf1 hubBuf2 dPC afterDPC ++
  idxTableCode (regHubCaller hr) regTmp1 0 retTargets faultPC

@[simp] theorem primHubTailCode_length {r_R r_A : ℕ} (hr : 3 ≤ r_R)
    (hubBuf1 hubBuf2 dPC afterDPC : ℕ) (retTargets : List ℕ) (faultPC : ℕ) :
    (primHubTailCode (r_A := r_A) hr hubBuf1 hubBuf2 dPC afterDPC retTargets faultPC).length =
      448 + 2 * retTargets.length := by
  simp only [primHubTailCode, List.length_append, idxTableCode_length, hubPassEntryCode_length,
    hubStripFalsePairCode_length, hubLiftInr2PreSubCode_length, hubLiftInr2PostSubCode_length,
    hubLiftInrRawPairCode_length, hubFlipTagPairCode_length, List.length_cons, List.length_nil]
  omega

theorem primHubTailCode_progAllowed {r_R r_A : ℕ} {tgtOK : ℕ → Prop} (hr : 3 ≤ r_R)
    (hubBuf1 hubBuf2 dPC afterDPC : ℕ) (retTargets : List ℕ) (faultPC : ℕ)
    (hd : tgtOK dPC) (hFault : tgtOK faultPC)
    (hIn : ∀ t, afterDPC ≤ t → t ≤ afterDPC + 447 → tgtOK t)
    (hRets : ∀ t ∈ retTargets, tgtOK t) :
    ProgAllowed (fun rg : Fin (linkRegs r_R r_A) => !isProtectedCapReg rg) tgtOK
      (primHubTailCode hr hubBuf1 hubBuf2 dPC afterDPC retTargets faultPC) := by
  let regOK : Fin (linkRegs r_R r_A) → Bool := fun rg => !isProtectedCapReg rg
  have okHW : regOK (regHubWrap (r_A := r_A) hr) = true := by
    simp [regOK, regHubWrap, not_isProtectedCapReg_fR]
  have okSO : regOK (regHubSaveOut (r_A := r_A) hr) = true := by
    simp [regOK, regHubSaveOut, not_isProtectedCapReg_fR]
  have r5  : regOK (regStage  (r_R := r_R) (r_A := r_A)) = true := rfl
  have r11 : regOK (regALen   (r_R := r_R) (r_A := r_A)) = true := rfl
  have r12 : regOK (regAOut   (r_R := r_R) (r_A := r_A)) = true := rfl
  have r14 : regOK (regOutPtr (r_R := r_R) (r_A := r_A)) = true := rfl
  have r15 : regOK (regOutLen (r_R := r_R) (r_A := r_A)) = true := rfl
  have r16 : regOK (regTmp1   (r_R := r_R) (r_A := r_A)) = true := rfl
  have r17 : regOK (regTmp2   (r_R := r_R) (r_A := r_A)) = true := rfl
  have r21 : regOK (regPaused (r_R := r_R) (r_A := r_A)) = true := rfl
  have hRet : tgtOK (hubRetTreePC afterDPC) := hIn (afterDPC + 447) (by omega) (by omega)
  have hIn3 : ∀ t, afterDPC ≤ t → t + 26 ≤ afterDPC + 447 →
      tgtOK (t + 5) ∧ tgtOK (t + 16) ∧ tgtOK (t + 24) := fun t h1 h2 =>
    ⟨hIn _ (by omega) (by omega), hIn _ (by omega) (by omega), hIn _ (by omega) (by omega)⟩
  have hSR : ∀ t, afterDPC ≤ t → t + 24 ≤ afterDPC + 447 → ProgAllowed regOK tgtOK (wordShiftRight1PackCode t) := fun t h1 h2 =>
    wordShiftRight1PackCode_progAllowed t (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  have hSL : ∀ t, afterDPC ≤ t → t + 26 ≤ afterDPC + 447 → ProgAllowed regOK tgtOK (wordShiftLeft1Code t) := fun t h1 h2 =>
    let ⟨a, b, c⟩ := hIn3 t h1 h2; wordShiftLeft1Code_progAllowed t a b c
  have h0 := idxTableCode_progAllowed (regHubWrap (r_A := r_A) hr) regTmp1 r16 hFault 0
    [hubRetTreePC afterDPC, afterDPC + 49, afterDPC + 174, afterDPC + 296, afterDPC + 388] fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> [exact hRet; exact hIn _ (by omega) (by omega); exact hIn _ (by omega) (by omega); exact hIn _ (by omega) (by omega); exact hIn _ (by omega) (by omega)]
  have h1 : ProgAllowed regOK tgtOK (hubPassEntryCode hr dPC) := by simp [hubPassEntryCode, InstrAllowed, okHW, r16, r17, hd]
  have h2 : ProgAllowed regOK tgtOK (hubStripFalsePairCode hr hubBuf1 hubBuf2 dPC afterDPC) :=
    progAllowed_append
      (progAllowed_append (progAllowed_append (by simp [InstrAllowed, okSO, okHW, r14, r15, r5]) (hSR _ (by omega) (by omega))) (by simp [InstrAllowed, r16, r11, r17, hd]))
      (progAllowed_append (progAllowed_append (by simp [InstrAllowed, r14, r5, r21]) (hSL _ (by omega) (by omega))) (by simp [InstrAllowed, r15, r12, hRet]))
  have h3 : ProgAllowed regOK tgtOK (hubLiftInr2PreSubCode hr hubBuf1 hubBuf2 dPC afterDPC) :=
    progAllowed_append (progAllowed_append
      (progAllowed_append (by simp [InstrAllowed, okSO, okHW, r14, r15, r5]) (hSR _ (by omega) (by omega)))
      (progAllowed_append (by simp [InstrAllowed, r14, r15, r5, r21]) (hSL _ (by omega) (by omega))))
      (progAllowed_append (progAllowed_append (by simp [InstrAllowed, r14, r15, r5, r21]) (hSL _ (by omega) (by omega))) (by simp [InstrAllowed, r16, r11, r17, hd]))
  have h4 : ProgAllowed regOK tgtOK (hubLiftInr2PostSubCode hr hubBuf1 hubBuf2 afterDPC) :=
    progAllowed_append (progAllowed_append
      (progAllowed_append (by simp [InstrAllowed, r14, r5]) (hSR _ (by omega) (by omega)))
      (progAllowed_append (by simp [InstrAllowed, r14, r15, r5]) (hSR _ (by omega) (by omega))))
      (progAllowed_append (progAllowed_append (by simp [InstrAllowed, r14, r15, r5, r21]) (hSL _ (by omega) (by omega))) (by simp [InstrAllowed, r15, r12, hRet]))
  have h5 : ProgAllowed regOK tgtOK (hubLiftInrRawPairCode hr hubBuf1 hubBuf2 dPC afterDPC) :=
    progAllowed_append
      (progAllowed_append (progAllowed_append (by simp [InstrAllowed, okSO, okHW, r14, r15, r5, r21]) (hSL _ (by omega) (by omega))) (by simp [InstrAllowed, r16, r11, r17, hd]))
      (progAllowed_append (progAllowed_append (by simp [InstrAllowed, r14, r5]) (hSR _ (by omega) (by omega))) (by simp [InstrAllowed, r15, r12, hRet]))
  have h6 : ProgAllowed regOK tgtOK (hubFlipTagPairCode hr hubBuf1 hubBuf2 dPC afterDPC) :=
    progAllowed_append
      (progAllowed_append (progAllowed_append (by simp [InstrAllowed, okSO, okHW, r14, r15, r5]) (hSR _ (by omega) (by omega)))
        (progAllowed_append (progAllowed_append (by simp [InstrAllowed, r14, r15, r5, r21]) (hSL _ (by omega) (by omega))) (by simp [InstrAllowed, r16, r11, r17, hd])))
      (progAllowed_append (progAllowed_append (by simp [InstrAllowed, r14, r5]) (hSR _ (by omega) (by omega)))
        (progAllowed_append (progAllowed_append (by simp [InstrAllowed, r14, r15, r5, r21]) (hSL _ (by omega) (by omega))) (by simp [InstrAllowed, r15, r12, hRet])))
  have h7 := idxTableCode_progAllowed (regHubCaller (r_A := r_A) hr) regTmp1 r16 hFault 0 retTargets hRets
  exact progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append h0 h1) h2) h3) h4) h5) h6) h7

end PhaseCouplingEngine

/-! ## §4.1. `Prim`-Parametric Lifted Kernel Semantics & Exact `simulateQ` Commutation -/

section LiftedKernel

/-- Stateless `QueryImpl` answering `Prim` via `primImpl : QueryImpl Prim ProbComp` and forwarding
coins and challenger `W` queries unchanged. -/
@[expose] def simPrimAdv {ιP ιW : Type} {Prim : OracleSpec ιP} (primImpl : QueryImpl Prim ProbComp)
    (W : OracleSpec ιW) :
    QueryImpl (unifSpec + (Prim + W)) (OracleComp (unifSpec + W))
  | .inl u => (OracleSpec.query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u))
  | .inr (.inl p) => liftM (primImpl p)
  | .inr (.inr t) => (OracleSpec.query (spec := unifSpec + W) (.inr t) :
      OracleComp (unifSpec + W) (W.Range t))

/-- Stateless `QueryImpl` answering `Prim` via `primImpl` and forwarding coins unchanged. -/
@[expose] def simPrimCoin {ιP : Type} {Prim : OracleSpec ιP} (primImpl : QueryImpl Prim ProbComp) :
    QueryImpl (unifSpec + Prim) ProbComp
  | .inl u => (OracleSpec.query (spec := unifSpec) u : ProbComp (unifSpec.Range u))
  | .inr p => primImpl p

/-- Lift `unifSpec + (Prim + W)` into `unifSpec + ((Prim₀ + Prim) + W)` along `.inr : Prim → Prim₀ + Prim`. -/
@[expose] def liftPrimInrAdv {ιP₀ ιP ιW : Type} (Prim₀ : OracleSpec ιP₀) (Prim : OracleSpec ιP)
    (W : OracleSpec ιW) :
    QueryImpl (unifSpec + (Prim + W)) (OracleComp (unifSpec + ((Prim₀ + Prim) + W)))
  | .inl u => (OracleSpec.query (spec := unifSpec + ((Prim₀ + Prim) + W)) (.inl u) :
      OracleComp (unifSpec + ((Prim₀ + Prim) + W)) (unifSpec.Range u))
  | .inr (.inl p) =>
      (OracleSpec.query (spec := unifSpec + ((Prim₀ + Prim) + W)) (.inr (.inl (.inr p))) :
        OracleComp (unifSpec + ((Prim₀ + Prim) + W)) (Prim.Range p))
  | .inr (.inr t) =>
      (OracleSpec.query (spec := unifSpec + ((Prim₀ + Prim) + W)) (.inr (.inr t)) :
        OracleComp (unifSpec + ((Prim₀ + Prim) + W)) (W.Range t))

/-- Lift `unifSpec + Prim` into `unifSpec + (Prim₀ + Prim)` along `.inr : Prim → Prim₀ + Prim`. -/
@[expose] def liftPrimInrCoin {ιP₀ ιP : Type} (Prim₀ : OracleSpec ιP₀) (Prim : OracleSpec ιP) :
    QueryImpl (unifSpec + Prim) (OracleComp (unifSpec + (Prim₀ + Prim)))
  | .inl u => (OracleSpec.query (spec := unifSpec + (Prim₀ + Prim)) (.inl u) :
      OracleComp (unifSpec + (Prim₀ + Prim)) (unifSpec.Range u))
  | .inr p => (OracleSpec.query (spec := unifSpec + (Prim₀ + Prim)) (.inr (.inr p)) :
      OracleComp (unifSpec + (Prim₀ + Prim)) (Prim.Range p))

theorem simulateQ_liftPrimInrAdv_comm {ιP₀ ιP ιW : Type} {Prim₀ : OracleSpec ιP₀}
    {Prim : OracleSpec ιP} {W : OracleSpec ιW} {α : Type}
    (impl₀ : QueryImpl Prim₀ ProbComp) (impl : QueryImpl Prim ProbComp)
    (X : OracleComp (unifSpec + (Prim + W)) α) :
    simulateQ (simPrimAdv (Prim := Prim₀ + Prim)
        (fun q => match q with | .inl p₀ => impl₀ p₀ | .inr p => impl p) W)
      (simulateQ (liftPrimInrAdv Prim₀ Prim W) X) =
    simulateQ (simPrimAdv impl W) X := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | (p | t) <;>
        simp only [simulateQ_bind, simulateQ_spec_query, liftPrimInrAdv, simPrimAdv] <;>
        exact bind_congr fun r => ih r

/-- `Prim`-preserving 1-stage `Adv` handle loop: forwards both coin draws (`.inl u`) and inner
`Prim` queries (`.inr (.inl pq)`) without decrementing `fuel` or mutating `snap`, and handles
`.inr (.inr t)` game queries via `handleP` over `Prim + W_out`. -/
@[expose] def liftHandleLoop {ιP ιG ιW : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    {W_out : OracleSpec ιW} {aOut : Type}
    [BitCodec (Prim + W_out).Domain]
    [BitCodec (Σ q : (Prim + W_out).Domain, (Prim + W_out).Range q)]
    {r : ℕ} (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + (Prim + G)) aOut) :
    ℕ → RAMSnapshot r → OracleComp (unifSpec + (Prim + W_out)) (aOut × RAMSnapshot r) :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot r →
      OracleComp (unifSpec + (Prim + W_out)) (aOut × RAMSnapshot r))
    (fun b _ snap => pure (b, snap))
    (fun q _ rec fuel snap =>
      match q with
      | .inl u => do
          let r ← (OracleSpec.query (spec := unifSpec + (Prim + W_out)) (.inl u) :
            OracleComp (unifSpec + (Prim + W_out)) (unifSpec.Range u))
          rec r fuel snap
      | .inr (.inl pq) => do
          let r ← (OracleSpec.query (spec := unifSpec + (Prim + W_out)) (.inr (.inl pq)) :
            OracleComp (unifSpec + (Prim + W_out)) (Prim.Range pq))
          rec r fuel snap
      | .inr (.inr t) =>
          match fuel with
          | 0 => pure (cAOut.defaultVal, snap)
          | fuel' + 1 => do
              let (outBits, snap') ←
                evalRAMPhase (spec := Prim + W_out) w M handleP (tStep t) snap (game.encQ t)
              rec (game.decR t outBits) fuel' snap')
    oa

/-- `Prim`-preserving 1-stage `Coin` handle loop: forwards coin draws (`.inl u`) and inner `Prim`
queries (`.inr (.inl pq)`) into `unifSpec + Prim`, and handles `.inr (.inr t)` game queries via
`handleP` over `Prim`. -/
@[expose] def liftCoinHandleLoop {ιP ιG : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    {aOut : Type} [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {r : ℕ} (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + (Prim + G)) aOut) :
    ℕ → RAMSnapshot r → OracleComp (unifSpec + Prim) (aOut × RAMSnapshot r) :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot r → OracleComp (unifSpec + Prim) (aOut × RAMSnapshot r))
    (fun b _ snap => pure (b, snap))
    (fun q _ rec fuel snap =>
      match q with
      | .inl u => do
          let r ← (OracleSpec.query (spec := unifSpec + Prim) (.inl u) :
            OracleComp (unifSpec + Prim) (unifSpec.Range u))
          rec r fuel snap
      | .inr (.inl pq) => do
          let r ← (OracleSpec.query (spec := unifSpec + Prim) (.inr pq) :
            OracleComp (unifSpec + Prim) (Prim.Range pq))
          rec r fuel snap
      | .inr (.inr t) =>
          match fuel with
          | 0 => pure (cAOut.defaultVal, snap)
          | fuel' + 1 => do
              let (outBits, snap') ←
                evalRAMPhase (spec := Prim) w M handleP (tStep t) snap (game.encQ t)
              rec (game.decR t outBits) fuel' snap')
    oa

/-- `Prim`-preserving Stage-1 loop for a 2-stage `Adv` transducer (`W_chal₁ = Prim + W_out`). -/
@[expose] def liftStage1Loop {ιP ιG ιW : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    {W_out : OracleSpec ιW} {Ch aOut : Type}
    [BitCodec (Prim + W_out).Domain]
    [BitCodec (Σ q : (Prim + W_out).Domain, (Prim + W_out).Range q)]
    {r : ℕ} (w : ℕ) (M : RAMMacros)
    (handlePreP : RAMProgram r) (tPre : G.Domain → ℕ) (chDoneP : RAMProgram r) (tCD : ℕ)
    (game : GameWireCodec G) (cCh : WireCodec Ch) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + (Prim + G)) aOut) :
    ℕ → RAMSnapshot r →
      OracleComp (unifSpec + (Prim + W_out)) (Ch × RAMTransducerMid (Prim + G) aOut r) :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot r →
      OracleComp (unifSpec + (Prim + W_out)) (Ch × RAMTransducerMid (Prim + G) aOut r))
    (fun b _ snap => do
      let (chBits, snap') ←
        evalRAMPhase (spec := Prim + W_out) w M chDoneP tCD snap (cAOut.encode b)
      pure (cCh.decodeOut chBits, .done b snap'))
    (fun q cont rec fuel snap =>
      match q with
      | .inl u => do
          let r ← (OracleSpec.query (spec := unifSpec + (Prim + W_out)) (.inl u) :
            OracleComp (unifSpec + (Prim + W_out)) (unifSpec.Range u))
          rec r fuel snap
      | .inr (.inl pq) => do
          let r ← (OracleSpec.query (spec := unifSpec + (Prim + W_out)) (.inr (.inl pq)) :
            OracleComp (unifSpec + (Prim + W_out)) (Prim.Range pq))
          rec r fuel snap
      | .inr (.inr t) =>
          match fuel with
          | 0 => do
              let (chBits, snap') ←
                evalRAMPhase (spec := Prim + W_out) w M chDoneP tCD snap
                  (cAOut.encode cAOut.defaultVal)
              pure (cCh.decodeOut chBits, .done cAOut.defaultVal snap')
          | fuel' + 1 => do
              let (outBits, snap') ←
                evalRAMPhase (spec := Prim + W_out) w M handlePreP (tPre t) snap (game.encQ t)
              match outBits with
              | true :: chBits => pure (cCh.decodeOut chBits, .paused (.inr t) snap' cont)
              | false :: respBits => rec (game.decR t respBits) fuel' snap'
              | [] => rec (game.decR t []) fuel' snap')
    oa

/-- `Prim`-preserving Stage-1 loop for a 2-stage `Coin` transducer (`W_chal₁ = Prim`). -/
@[expose] def liftCoinStage1Loop {ιP ιG : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    {Ch aOut : Type} [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {r : ℕ} (w : ℕ) (M : RAMMacros)
    (handlePreP : RAMProgram r) (tPre : G.Domain → ℕ) (chDoneP : RAMProgram r) (tCD : ℕ)
    (game : GameWireCodec G) (cCh : WireCodec Ch) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + (Prim + G)) aOut) :
    ℕ → RAMSnapshot r →
      OracleComp (unifSpec + Prim) (Ch × RAMTransducerMid (Prim + G) aOut r) :=
  OracleComp.construct
    (C := fun _ => ℕ → RAMSnapshot r →
      OracleComp (unifSpec + Prim) (Ch × RAMTransducerMid (Prim + G) aOut r))
    (fun b _ snap => do
      let (chBits, snap') ← evalRAMPhase (spec := Prim) w M chDoneP tCD snap (cAOut.encode b)
      pure (cCh.decodeOut chBits, .done b snap'))
    (fun q cont rec fuel snap =>
      match q with
      | .inl u => do
          let r ← (OracleSpec.query (spec := unifSpec + Prim) (.inl u) :
            OracleComp (unifSpec + Prim) (unifSpec.Range u))
          rec r fuel snap
      | .inr (.inl pq) => do
          let r ← (OracleSpec.query (spec := unifSpec + Prim) (.inr pq) :
            OracleComp (unifSpec + Prim) (Prim.Range pq))
          rec r fuel snap
      | .inr (.inr t) =>
          match fuel with
          | 0 => do
              let (chBits, snap') ←
                evalRAMPhase (spec := Prim) w M chDoneP tCD snap (cAOut.encode cAOut.defaultVal)
              pure (cCh.decodeOut chBits, .done cAOut.defaultVal snap')
          | fuel' + 1 => do
              let (outBits, snap') ←
                evalRAMPhase (spec := Prim) w M handlePreP (tPre t) snap (game.encQ t)
              match outBits with
              | true :: chBits => pure (cCh.decodeOut chBits, .paused (.inr t) snap' cont)
              | false :: respBits => rec (game.decR t respBits) fuel' snap'
              | [] => rec (game.decR t []) fuel' snap')
    oa

/-- Lifted 1-stage `Adv` evaluation over `unifSpec + (Prim + W_out)`. -/
@[expose] def liftEval1 {ιP ιG ιW ιT : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    {W_out : OracleSpec ιW} {T : OracleSpec ιT} {In aIn aOut Out : Type}
    [BitCodec (Prim + W_out).Domain]
    [BitCodec (Σ q : (Prim + W_out).Domain, (Prim + W_out).Range q)]
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G (Prim + W_out) T In aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (Prim + G)) aOut) (x : In) (qFuel : ℕ) :
    OracleComp (unifSpec + (Prim + W_out)) Out := do
  let (aBits, snap₀) ←
    evalRAMPhase (spec := Prim + W_out) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
      (ws.cIn.encode x)
  let (b, snap₁) ←
    liftHandleLoop wd M R.handleP (stepFuel wd R.tStep R.tStepK ws.game) ws.game ws.cAOut
      (A (ws.cAIn.decodeOut aBits)) qFuel snap₀
  let (outBits, _) ←
    evalRAMPhase (spec := Prim + W_out) wd M R.finishP R.tFin snap₁ (ws.cAOut.encode b)
  pure (ws.cOut.decodeOut outBits)

/-- Lifted 1-stage `Coin` evaluation over `unifSpec + Prim`. -/
@[expose] def liftCoin1 {ιP ιG ιT : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    {T : OracleSpec ιT} {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G Prim T In aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (Prim + G)) aOut) (x : In) (qFuel : ℕ) :
    OracleComp (unifSpec + Prim) Out := do
  let (aBits, snap₀) ←
    evalRAMPhase (spec := Prim) wd M R.initP R.tInit (RAMSnapshot.empty R.r) (ws.cIn.encode x)
  let (b, snap₁) ←
    liftCoinHandleLoop wd M R.handleP (stepFuel wd R.tStep R.tStepK ws.game) ws.game ws.cAOut
      (A (ws.cAIn.decodeOut aBits)) qFuel snap₀
  let (outBits, _) ←
    evalRAMPhase (spec := Prim) wd M R.finishP R.tFin snap₁ (ws.cAOut.encode b)
  pure (ws.cOut.decodeOut outBits)

/-- Lifted 2-stage `Adv` evaluation (`Ch = Unit, In₂ = Unit`) over `unifSpec + (Prim + W_out)`. -/
@[expose] def liftEval2 {ιP ιG ιW ιT : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    {W_out : OracleSpec ιW} {T : OracleSpec ιT} {In aIn aOut Out : Type}
    [BitCodec (Prim + W_out).Domain]
    [BitCodec (Σ q : (Prim + W_out).Domain, (Prim + W_out).Range q)]
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G (Prim + W_out) (Prim + W_out) T In Unit Unit aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (Prim + G)) aOut) (x : In) (qFuel₁ qFuel₂ : ℕ) :
    OracleComp (unifSpec + (Prim + W_out)) Out := do
  let (aBits, snap₀) ←
    evalRAMPhase (spec := Prim + W_out) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
      (ws.cIn₁.encode x)
  let (_, mid) ←
    liftStage1Loop wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game) R.chDoneP R.tCD
      ws.game ws.cCh ws.cAOut (A (ws.cAIn.decodeOut aBits)) qFuel₁ snap₀
  match mid with
  | .done b snap =>
      let (outBits, _) ←
        evalRAMPhase (spec := Prim + W_out) wd M R.finishP R.tFin snap
          (ws.cAOut.encode b ++ ws.cIn₂.encode ())
      pure (ws.cOut.decodeOut outBits)
  | .paused (.inr t) snap cont =>
      let (respBits, snap₁) ←
        evalRAMPhase (spec := Prim + W_out) wd M R.resumeP R.tRes snap (ws.cIn₂.encode ())
      let (b, snap₂) ←
        liftHandleLoop wd M R.handlePostP (stepFuel wd R.tPost R.tPostK ws.game) ws.game ws.cAOut
          (cont (ws.game.decR t respBits)) qFuel₂ snap₁
      let (outBits, _) ←
        evalRAMPhase (spec := Prim + W_out) wd M R.finishP R.tFin snap₂
          (ws.cAOut.encode b ++ ws.cIn₂.encode ())
      pure (ws.cOut.decodeOut outBits)
  | .paused (.inl _) _ _ => pure ws.cOut.defaultVal

/-- Lifted 2-stage `Coin` evaluation (`Ch = Unit, In₂ = Unit`) over `unifSpec + Prim`. -/
@[expose] def liftCoin2 {ιP ιG ιT : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    {T : OracleSpec ιT} {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G Prim Prim T In Unit Unit aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (Prim + G)) aOut) (x : In) (qFuel₁ qFuel₂ : ℕ) :
    OracleComp (unifSpec + Prim) Out := do
  let (aBits, snap₀) ←
    evalRAMPhase (spec := Prim) wd M R.initP R.tInit (RAMSnapshot.empty R.r) (ws.cIn₁.encode x)
  let (_, mid) ←
    liftCoinStage1Loop wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game) R.chDoneP R.tCD
      ws.game ws.cCh ws.cAOut (A (ws.cAIn.decodeOut aBits)) qFuel₁ snap₀
  match mid with
  | .done b snap =>
      let (outBits, _) ←
        evalRAMPhase (spec := Prim) wd M R.finishP R.tFin snap
          (ws.cAOut.encode b ++ ws.cIn₂.encode ())
      pure (ws.cOut.decodeOut outBits)
  | .paused (.inr t) snap cont =>
      let (respBits, snap₁) ←
        evalRAMPhase (spec := Prim) wd M R.resumeP R.tRes snap (ws.cIn₂.encode ())
      let (b, snap₂) ←
        liftCoinHandleLoop wd M R.handlePostP (stepFuel wd R.tPost R.tPostK ws.game) ws.game
          ws.cAOut (cont (ws.game.decR t respBits)) qFuel₂ snap₁
      let (outBits, _) ←
        evalRAMPhase (spec := Prim) wd M R.finishP R.tFin snap₂
          (ws.cAOut.encode b ++ ws.cIn₂.encode ())
      pure (ws.cOut.decodeOut outBits)
  | .paused (.inl _) _ _ => pure ws.cOut.defaultVal

private theorem runRAMHandleLoop_liftM_bind {ιG ιW : Type} {G : OracleSpec ιG}
    {W_chal : OracleSpec ιW} {α aOut : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : ℕ} (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (m : ProbComp α) (k : α → OracleComp (unifSpec + G) aOut) (fuel : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
        ((liftM m : OracleComp (unifSpec + G) α) >>= k) fuel snap =
      (liftM m : OracleComp (unifSpec + W_chal) α) >>= fun a =>
        runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut (k a) fuel snap := by
  induction m using OracleComp.inductionOn with
  | pure a =>
      simp
  | query_bind u mx ih =>
      change runRAMHandleLoop w M handleP tStep game cAOut
          ((OracleSpec.query (spec := unifSpec + G) (.inl u) :
              OracleComp (unifSpec + G) (unifSpec.Range u)) >>=
            fun v => (liftM (mx v) : OracleComp (unifSpec + G) α) >>= k) fuel snap =
        ((OracleSpec.query (spec := unifSpec + W_chal) (.inl u) :
            OracleComp (unifSpec + W_chal) (unifSpec.Range u)) >>=
          fun v => (liftM (mx v) : OracleComp (unifSpec + W_chal) α) >>= fun a =>
            runRAMHandleLoop w M handleP tStep game cAOut (k a) fuel snap)
      dsimp only [runRAMHandleLoop]
      simp only [OracleComp.construct_query_bind]
      exact bind_congr fun v => ih v

private theorem runRAMStage1Loop_liftM_bind {ιG ιW₁ : Type} {G : OracleSpec ιG}
    {W_chal₁ : OracleSpec ιW₁} {α Ch aOut : Type}
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    {r : ℕ} (w : ℕ) (M : RAMMacros)
    (handlePreP : RAMProgram r) (tPre : G.Domain → ℕ) (chDoneP : RAMProgram r) (tCD : ℕ)
    (game : GameWireCodec G) (cCh : WireCodec Ch) (cAOut : WireCodec aOut)
    (m : ProbComp α) (k : α → OracleComp (unifSpec + G) aOut) (fuel : ℕ) (snap : RAMSnapshot r) :
    runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game cCh cAOut
        ((liftM m : OracleComp (unifSpec + G) α) >>= k) fuel snap =
      (liftM m : OracleComp (unifSpec + W_chal₁) α) >>= fun a =>
        runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game cCh cAOut
          (k a) fuel snap := by
  induction m using OracleComp.inductionOn with
  | pure a =>
      simp
  | query_bind u mx ih =>
      change runRAMStage1Loop w M handlePreP tPre chDoneP tCD game cCh cAOut
          ((OracleSpec.query (spec := unifSpec + G) (.inl u) :
              OracleComp (unifSpec + G) (unifSpec.Range u)) >>=
            fun v => (liftM (mx v) : OracleComp (unifSpec + G) α) >>= k) fuel snap =
        ((OracleSpec.query (spec := unifSpec + W_chal₁) (.inl u) :
            OracleComp (unifSpec + W_chal₁) (unifSpec.Range u)) >>=
          fun v => (liftM (mx v) : OracleComp (unifSpec + W_chal₁) α) >>= fun a =>
            runRAMStage1Loop w M handlePreP tPre chDoneP tCD game cCh cAOut (k a) fuel snap)
      dsimp only [runRAMStage1Loop]
      simp only [OracleComp.construct_query_bind]
      exact bind_congr fun v => ih v

private theorem simulateQ_simPrimAdv_liftM {ιP ιW α : Type} {Prim : OracleSpec ιP}
    (primImpl : QueryImpl Prim ProbComp) (W : OracleSpec ιW) (m : ProbComp α) :
    simulateQ (simPrimAdv primImpl W) (liftM m : OracleComp (unifSpec + (Prim + W)) α) =
      (liftM m : OracleComp (unifSpec + W) α) := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      change simulateQ (simPrimAdv primImpl W)
          ((OracleSpec.query (spec := unifSpec + (Prim + W)) (.inl u) :
              OracleComp (unifSpec + (Prim + W)) (unifSpec.Range u)) >>=
            fun v => (liftM (mx v) : OracleComp (unifSpec + (Prim + W)) α)) =
        ((OracleSpec.query (spec := unifSpec + W) (.inl u) :
            OracleComp (unifSpec + W) (unifSpec.Range u)) >>=
          fun v => (liftM (mx v) : OracleComp (unifSpec + W) α))
      simp only [simulateQ_bind, simulateQ_spec_query, simPrimAdv]
      exact bind_congr fun v => ih v

private theorem simulateQ_simPrimCoin_liftM {ιP α : Type} {Prim : OracleSpec ιP}
    (primImpl : QueryImpl Prim ProbComp) (m : ProbComp α) :
    simulateQ (simPrimCoin primImpl) (liftM m : OracleComp (unifSpec + Prim) α) = m := by
  induction m using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      change simulateQ (simPrimCoin primImpl)
          ((OracleSpec.query (spec := unifSpec + Prim) (.inl u) :
              OracleComp (unifSpec + Prim) (unifSpec.Range u)) >>=
            fun v => (liftM (mx v) : OracleComp (unifSpec + Prim) α)) = _
      simp only [simulateQ_bind, simulateQ_spec_query, simPrimCoin]
      exact bind_congr fun v => ih v

theorem simulateQ_simPrimAdv_liftHandleLoop {ιP ιG ιW : Type} {Prim : OracleSpec ιP}
    {G : OracleSpec ιG} {W_out : OracleSpec ιW} {aOut : Type}
    [BitCodec (Prim + W_out).Domain]
    [BitCodec (Σ q : (Prim + W_out).Domain, (Prim + W_out).Range q)]
    {r : ℕ} (primImpl : QueryImpl Prim ProbComp)
    (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + (Prim + G)) aOut) :
    ∀ (fuel : ℕ) (snap : RAMSnapshot r),
      simulateQ (simPrimAdv primImpl W_out)
          (liftHandleLoop w M handleP tStep game cAOut oa fuel snap) =
        simulateQ (simPrimAdv primImpl W_out)
          (runRAMHandleLoop (W_chal := Prim + W_out) w M handleP tStep game cAOut
            (simulateQ (simPrimAdv primImpl G) oa) fuel snap) := by
  induction oa with
  | pure b =>
      intro fuel snap
      rfl
  | queryBind q mx ih =>
      intro fuel snap
      rcases q with u | (pq | t)
      · change simulateQ (simPrimAdv primImpl W_out)
            ((OracleSpec.query (spec := unifSpec + (Prim + W_out)) (.inl u) :
              OracleComp (unifSpec + (Prim + W_out)) (unifSpec.Range u)) >>=
              fun r => liftHandleLoop w M handleP tStep game cAOut (mx r) fuel snap) =
          simulateQ (simPrimAdv primImpl W_out)
            (runRAMHandleLoop w M handleP tStep game cAOut
              (simPrimAdv primImpl G (.inl u) >>=
                fun r => simulateQ (simPrimAdv primImpl G) (mx r)) fuel snap)
        dsimp only [simPrimAdv]
        change (simulateQ (simPrimAdv primImpl W_out)
            ((OracleSpec.query (spec := unifSpec + (Prim + W_out)) (.inl u) :
              OracleComp (unifSpec + (Prim + W_out)) (unifSpec.Range u)) >>=
              fun r => liftHandleLoop w M handleP tStep game cAOut (mx r) fuel snap)) =
          simulateQ (simPrimAdv primImpl W_out)
            ((OracleSpec.query (spec := unifSpec + (Prim + W_out)) (.inl u) :
              OracleComp (unifSpec + (Prim + W_out)) (unifSpec.Range u)) >>=
              fun r => runRAMHandleLoop w M handleP tStep game cAOut
                (simulateQ (simPrimAdv primImpl G) (mx r)) fuel snap)
        simp only [simulateQ_bind]
        exact bind_congr fun r => ih r fuel snap
      · change simulateQ (simPrimAdv primImpl W_out)
            ((OracleSpec.query (spec := unifSpec + (Prim + W_out)) (.inr (.inl pq)) :
              OracleComp (unifSpec + (Prim + W_out)) (Prim.Range pq)) >>=
              fun r => liftHandleLoop w M handleP tStep game cAOut (mx r) fuel snap) =
          simulateQ (simPrimAdv primImpl W_out)
            (runRAMHandleLoop w M handleP tStep game cAOut
              ((liftM (primImpl pq) : OracleComp (unifSpec + G) _) >>=
                fun r => simulateQ (simPrimAdv primImpl G) (mx r)) fuel snap)
        rw [runRAMHandleLoop_liftM_bind, simulateQ_bind, simulateQ_bind,
            simulateQ_spec_query, simPrimAdv, simulateQ_simPrimAdv_liftM]
        exact bind_congr fun r => ih r fuel snap
      · cases fuel with
        | zero => rfl
        | succ fuel' =>
            change simulateQ (simPrimAdv primImpl W_out)
                (evalRAMPhase (spec := Prim + W_out) w M handleP (tStep t) snap (game.encQ t) >>=
                  fun p => liftHandleLoop w M handleP tStep game cAOut
                    (mx (game.decR t p.1)) fuel' p.2) =
              simulateQ (simPrimAdv primImpl W_out)
                (evalRAMPhase (spec := Prim + W_out) w M handleP (tStep t) snap (game.encQ t) >>=
                  fun p => runRAMHandleLoop w M handleP tStep game cAOut
                    (simulateQ (simPrimAdv primImpl G) (mx (game.decR t p.1))) fuel' p.2)
            simp only [simulateQ_bind]
            exact bind_congr fun p => ih (game.decR t p.1) fuel' p.2

theorem simulateQ_simPrimCoin_liftCoinHandleLoop {ιP ιG : Type} {Prim : OracleSpec ιP}
    {G : OracleSpec ιG} {aOut : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    {r : ℕ} (primImpl : QueryImpl Prim ProbComp)
    (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + (Prim + G)) aOut) :
    ∀ (fuel : ℕ) (snap : RAMSnapshot r),
      simulateQ (simPrimCoin primImpl)
          (liftCoinHandleLoop w M handleP tStep game cAOut oa fuel snap) =
        simulateQ (simPrimCoin primImpl)
          (runRAMHandleLoop (W_chal := Prim) w M handleP tStep game cAOut
            (simulateQ (simPrimAdv primImpl G) oa) fuel snap) := by
  induction oa with
  | pure b =>
      intro fuel snap
      rfl
  | queryBind q mx ih =>
      intro fuel snap
      rcases q with u | (pq | t)
      · change simulateQ (simPrimCoin primImpl)
            ((OracleSpec.query (spec := unifSpec + Prim) (.inl u) :
              OracleComp (unifSpec + Prim) (unifSpec.Range u)) >>=
              fun r => liftCoinHandleLoop w M handleP tStep game cAOut (mx r) fuel snap) =
          simulateQ (simPrimCoin primImpl)
            ((OracleSpec.query (spec := unifSpec + Prim) (.inl u) :
              OracleComp (unifSpec + Prim) (unifSpec.Range u)) >>=
              fun r => runRAMHandleLoop w M handleP tStep game cAOut
                (simulateQ (simPrimAdv primImpl G) (mx r)) fuel snap)
        simp only [simulateQ_bind]
        exact bind_congr fun r => ih r fuel snap
      · change simulateQ (simPrimCoin primImpl)
            ((OracleSpec.query (spec := unifSpec + Prim) (.inr pq) :
              OracleComp (unifSpec + Prim) (Prim.Range pq)) >>=
              fun r => liftCoinHandleLoop w M handleP tStep game cAOut (mx r) fuel snap) =
          simulateQ (simPrimCoin primImpl)
            (runRAMHandleLoop w M handleP tStep game cAOut
              ((liftM (primImpl pq) : OracleComp (unifSpec + G) _) >>=
                fun r => simulateQ (simPrimAdv primImpl G) (mx r)) fuel snap)
        rw [runRAMHandleLoop_liftM_bind, simulateQ_bind, simulateQ_bind,
            simulateQ_spec_query, simPrimCoin, simulateQ_simPrimCoin_liftM]
        exact bind_congr fun r => ih r fuel snap
      · cases fuel with
        | zero => rfl
        | succ fuel' =>
            change simulateQ (simPrimCoin primImpl)
                (evalRAMPhase (spec := Prim) w M handleP (tStep t) snap (game.encQ t) >>=
                  fun p => liftCoinHandleLoop w M handleP tStep game cAOut
                    (mx (game.decR t p.1)) fuel' p.2) =
              simulateQ (simPrimCoin primImpl)
                (evalRAMPhase (spec := Prim) w M handleP (tStep t) snap (game.encQ t) >>=
                  fun p => runRAMHandleLoop w M handleP tStep game cAOut
                    (simulateQ (simPrimAdv primImpl G) (mx (game.decR t p.1))) fuel' p.2)
            simp only [simulateQ_bind]
            exact bind_congr fun p => ih (game.decR t p.1) fuel' p.2

/-- **Exact `=` commutation for `liftEval1`**: running `liftEval1` over `unifSpec + (Prim + W_out)`
and then simulating `Prim` via `simPrimAdv primImpl` equals running `R.evalKernel` on the
already-simulated inner adversary `fun a => simulateQ (simPrimAdv primImpl G) (A a)`. -/
theorem simulateQ_simPrimAdv_liftEval1 {ιP ιG ιW ιT : Type} {Prim : OracleSpec ιP}
    {G : OracleSpec ιG} {W_out : OracleSpec ιW} {T : OracleSpec ιT} {In aIn aOut Out : Type}
    [BitCodec (Prim + W_out).Domain]
    [BitCodec (Σ q : (Prim + W_out).Domain, (Prim + W_out).Range q)]
    (primImpl : QueryImpl Prim ProbComp)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G (Prim + W_out) T In aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (Prim + G)) aOut) (x : In) (qFuel : ℕ) :
    simulateQ (simPrimAdv primImpl W_out) (liftEval1 R wd M ws A x qFuel) =
      simulateQ (simPrimAdv primImpl W_out)
        (R.evalKernel wd M ws (fun a => simulateQ (simPrimAdv primImpl G) (A a)) x qFuel) := by
  unfold liftEval1 OracleRAMTransducer.evalKernel
  simp only [simulateQ_bind]
  refine bind_congr fun ⟨aBits, snap₀⟩ => ?_
  rw [simulateQ_simPrimAdv_liftHandleLoop]

/-- **Exact `=` commutation for `liftCoin1`**. -/
theorem simulateQ_simPrimCoin_liftCoin1 {ιP ιG ιT : Type} {Prim : OracleSpec ιP}
    {G : OracleSpec ιG} {T : OracleSpec ιT} {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (primImpl : QueryImpl Prim ProbComp)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TransducerWireSpec G Prim T In aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (Prim + G)) aOut) (x : In) (qFuel : ℕ) :
    simulateQ (simPrimCoin primImpl) (liftCoin1 R wd M ws A x qFuel) =
      simulateQ (simPrimCoin primImpl)
        (R.evalKernel wd M ws (fun a => simulateQ (simPrimAdv primImpl G) (A a)) x qFuel) := by
  unfold liftCoin1 OracleRAMTransducer.evalKernel
  simp only [simulateQ_bind]
  refine bind_congr fun ⟨aBits, snap₀⟩ => ?_
  rw [simulateQ_simPrimCoin_liftCoinHandleLoop]

private theorem simulateQ_liftStage1Loop_eval2_gen {ιP ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG} {W_tot : OracleSpec ιW}
    {OutSpec : OracleSpec ιOut} {T : OracleSpec ιT} {In aIn aOut Out : Type}
    [BitCodec W_tot.Domain] [BitCodec (Σ q : W_tot.Domain, W_tot.Range q)]
    (primImpl : QueryImpl Prim ProbComp)
    (simOut : QueryImpl (unifSpec + W_tot) (OracleComp OutSpec))
    (liftUnif : ∀ {α}, ProbComp α → OracleComp OutSpec α)
    (hSimLiftM : ∀ {α} (X : ProbComp α), simulateQ simOut (liftM X : OracleComp (unifSpec + W_tot) α) =
      liftUnif X)
    (liftP : ∀ pq : Prim.Domain, OracleComp (unifSpec + W_tot) (Prim.Range pq))
    (hSimLiftP : ∀ pq, simulateQ simOut (liftP pq) = liftUnif (primImpl pq))
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G W_tot W_tot T In Unit Unit aIn aOut Out)
    (liftH : OracleComp (unifSpec + (Prim + G)) aOut → ℕ → RAMSnapshot R.r →
      OracleComp (unifSpec + W_tot) (aOut × RAMSnapshot R.r))
    (hLiftH : ∀ oa fuel snap, simulateQ simOut (liftH oa fuel snap >>= fun (b, s) =>
        evalRAMPhase (spec := W_tot) wd M R.finishP R.tFin s (ws.cAOut.encode b ++ ws.cIn₂.encode ()) >>=
          fun (o, _) => pure (ws.cOut.decodeOut o)) =
      simulateQ simOut (runRAMHandleLoop wd M R.handlePostP (stepFuel wd R.tPost R.tPostK ws.game)
        ws.game ws.cAOut (simulateQ (simPrimAdv primImpl G) oa) fuel snap >>= fun (b, s) =>
        evalRAMPhase (spec := W_tot) wd M R.finishP R.tFin s (ws.cAOut.encode b ++ ws.cIn₂.encode ()) >>=
          fun (o, _) => pure (ws.cOut.decodeOut o)))
    (liftS1 : OracleComp (unifSpec + (Prim + G)) aOut → ℕ → RAMSnapshot R.r →
      OracleComp (unifSpec + W_tot) (Unit × RAMTransducerMid (Prim + G) aOut R.r))
    (hS1Pure : ∀ b fuel snap, liftS1 (.pure b) fuel snap =
      evalRAMPhase (spec := W_tot) wd M R.chDoneP R.tCD snap (ws.cAOut.encode b) >>=
        fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done b p.2))
    (hS1Unif : ∀ u mx fuel snap, liftS1 (.queryBind (.inl u) mx) fuel snap =
      ((OracleSpec.query (spec := unifSpec + W_tot) (.inl u) : OracleComp (unifSpec + W_tot) (unifSpec.Range u)) >>=
        fun r => liftS1 (mx r) fuel snap))
    (hS1Prim : ∀ pq mx fuel snap, liftS1 (.queryBind (.inr (.inl pq)) mx) fuel snap =
      (liftP pq >>= fun r => liftS1 (mx r) fuel snap))
    (hS1Zero : ∀ t mx snap, liftS1 (.queryBind (.inr (.inr t)) mx) 0 snap =
      evalRAMPhase (spec := W_tot) wd M R.chDoneP R.tCD snap (ws.cAOut.encode ws.cAOut.defaultVal) >>=
        fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done ws.cAOut.defaultVal p.2))
    (hS1Succ : ∀ t mx fuel' snap, liftS1 (.queryBind (.inr (.inr t)) mx) (fuel' + 1) snap =
      evalRAMPhase (spec := W_tot) wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game t) snap (ws.game.encQ t) >>=
        fun (outBits, snap') => match outBits with
        | true :: chBits => pure (ws.cCh.decodeOut chBits, .paused (.inr t) snap' mx)
        | false :: respBits => liftS1 (mx (ws.game.decR t respBits)) fuel' snap'
        | [] => liftS1 (mx (ws.game.decR t [])) fuel' snap')
    (qFuel₂ : ℕ) (oa : OracleComp (unifSpec + (Prim + G)) aOut) :
    ∀ (qFuel₁ : ℕ) (snap₀ : RAMSnapshot R.r),
      simulateQ simOut
          (liftS1 oa qFuel₁ snap₀ >>= fun (_, mid) =>
            match mid with
            | .done b snap =>
                evalRAMPhase (spec := W_tot) wd M R.finishP R.tFin snap
                  (ws.cAOut.encode b ++ ws.cIn₂.encode ()) >>= fun (outBits, _) =>
                pure (ws.cOut.decodeOut outBits)
            | .paused (.inr t) snap cont =>
                evalRAMPhase (spec := W_tot) wd M R.resumeP R.tRes snap
                  (ws.cIn₂.encode ()) >>= fun (respBits, snap₁) =>
                liftH (cont (ws.game.decR t respBits)) qFuel₂ snap₁ >>= fun (b, snap₂) =>
                evalRAMPhase (spec := W_tot) wd M R.finishP R.tFin snap₂
                  (ws.cAOut.encode b ++ ws.cIn₂.encode ()) >>= fun (outBits, _) =>
                pure (ws.cOut.decodeOut outBits)
            | .paused (.inl _) _ _ => pure ws.cOut.defaultVal) =
        simulateQ simOut
          (runRAMStage1Loop wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game)
            R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
            (simulateQ (simPrimAdv primImpl G) oa) qFuel₁ snap₀ >>=
            fun r => R.eval2Kernel wd M ws r.2 () qFuel₂) := by
  have hDone : ∀ b snap₀,
      simulateQ simOut ((evalRAMPhase (spec := W_tot) wd M R.chDoneP R.tCD snap₀ (ws.cAOut.encode b) >>=
        fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done (G := Prim + G) b p.2)) >>= fun (_, mid) =>
          match mid with
          | .done b' snap => evalRAMPhase (spec := W_tot) wd M R.finishP R.tFin snap (ws.cAOut.encode b' ++ ws.cIn₂.encode ()) >>= fun (o, _) => pure (ws.cOut.decodeOut o)
          | .paused (.inr t) snap cont => evalRAMPhase (spec := W_tot) wd M R.resumeP R.tRes snap (ws.cIn₂.encode ()) >>= fun (rb, s1) => liftH (cont (ws.game.decR t rb)) qFuel₂ s1 >>= fun (b', s2) => evalRAMPhase (spec := W_tot) wd M R.finishP R.tFin s2 (ws.cAOut.encode b' ++ ws.cIn₂.encode ()) >>= fun (o, _) => pure (ws.cOut.decodeOut o)
          | .paused (.inl _) _ _ => pure ws.cOut.defaultVal) =
      simulateQ simOut ((evalRAMPhase (spec := W_tot) wd M R.chDoneP R.tCD snap₀ (ws.cAOut.encode b) >>=
        fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done (G := G) b p.2)) >>=
          fun r => R.eval2Kernel wd M ws r.2 () qFuel₂) := fun b snap₀ => by
    rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind]
    refine bind_congr fun ⟨_, _⟩ => ?_
    dsimp only [TwoStageRAMTransducer.eval2Kernel]; simp only [pure_bind, simulateQ_bind]
  induction oa with
  | pure b => intro _ snap₀; rw [hS1Pure]; exact hDone b snap₀
  | queryBind q mx ih =>
      intro qFuel₁ snap₀; rcases q with u | (pq | t)
      · rw [hS1Unif]; change simulateQ simOut (_ >>= _) = simulateQ simOut
          (((OracleSpec.query (spec := unifSpec + W_tot) (.inl u) : OracleComp (unifSpec + W_tot) (unifSpec.Range u)) >>=
            fun r => runRAMStage1Loop wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
              (simulateQ (simPrimAdv primImpl G) (mx r)) qFuel₁ snap₀) >>= _)
        rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind, simulateQ_spec_query]
        exact bind_congr fun r => ih r qFuel₁ snap₀
      · rw [hS1Prim]; change simulateQ simOut ((liftP pq >>= _) >>= _) = simulateQ simOut
          (runRAMStage1Loop wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
            ((liftM (primImpl pq) : OracleComp (unifSpec + G) _) >>= fun r => simulateQ (simPrimAdv primImpl G) (mx r)) qFuel₁ snap₀ >>= _)
        rw [runRAMStage1Loop_liftM_bind, bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind, hSimLiftP, hSimLiftM]
        exact bind_congr fun r => ih r qFuel₁ snap₀
      · cases qFuel₁ with
        | zero => rw [hS1Zero]; exact hDone ws.cAOut.defaultVal snap₀
        | succ fuel' =>
            rw [hS1Succ]; change simulateQ simOut (_ >>= _) = simulateQ simOut
              ((evalRAMPhase (spec := W_tot) wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game t) snap₀ (ws.game.encQ t) >>=
                fun (outBits, snap') => match outBits with
                | true :: chBits => pure (ws.cCh.decodeOut chBits, .paused t snap' (fun r => simulateQ (simPrimAdv primImpl G) (mx r)))
                | false :: respBits => runRAMStage1Loop wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
                    (simulateQ (simPrimAdv primImpl G) (mx (ws.game.decR t respBits))) fuel' snap'
                | [] => runRAMStage1Loop wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
                    (simulateQ (simPrimAdv primImpl G) (mx (ws.game.decR t []))) fuel' snap') >>= _)
            rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind]
            refine bind_congr fun ⟨outBits, snap'⟩ => ?_
            rcases outBits with _ | ⟨hd, tl⟩
            · exact ih (ws.game.decR t []) fuel' snap'
            · cases hd
              · exact ih (ws.game.decR t tl) fuel' snap'
              · dsimp only [TwoStageRAMTransducer.eval2Kernel]
                simp only [pure_bind]
                rw [simulateQ_bind, simulateQ_bind]
                exact bind_congr fun ⟨respBits, snap₁⟩ => hLiftH _ qFuel₂ snap₁

/-- **Exact `=` commutation for 2-stage `liftEval2`**. -/
theorem simulateQ_simPrimAdv_liftEval2 {ιP ιG ιW ιT : Type} {Prim : OracleSpec ιP}
    {G : OracleSpec ιG} {W_out : OracleSpec ιW} {T : OracleSpec ιT} {In aIn aOut Out : Type}
    [BitCodec (Prim + W_out).Domain]
    [BitCodec (Σ q : (Prim + W_out).Domain, (Prim + W_out).Range q)]
    (primImpl : QueryImpl Prim ProbComp)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G (Prim + W_out) (Prim + W_out) T In Unit Unit aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (Prim + G)) aOut) (x : In) (qFuel₁ qFuel₂ : ℕ) :
    simulateQ (simPrimAdv primImpl W_out) (liftEval2 R wd M ws A x qFuel₁ qFuel₂) =
      simulateQ (simPrimAdv primImpl W_out)
        (R.eval1Kernel wd M ws (fun a => simulateQ (simPrimAdv primImpl G) (A a)) x qFuel₁ >>=
          fun r => R.eval2Kernel wd M ws r.2 () qFuel₂) := by
  unfold liftEval2 TwoStageRAMTransducer.eval1Kernel
  rw [bind_assoc, simulateQ_bind, simulateQ_bind]
  refine bind_congr fun ⟨aBits, snap₀⟩ => ?_
  exact simulateQ_liftStage1Loop_eval2_gen primImpl (simPrimAdv primImpl W_out)
    (fun X => (liftM X : OracleComp (unifSpec + W_out) _))
    (fun X => simulateQ_simPrimAdv_liftM primImpl W_out X)
    (fun pq => (OracleSpec.query (spec := unifSpec + (Prim + W_out)) (.inr (.inl pq)) : OracleComp (unifSpec + (Prim + W_out)) (Prim.Range pq)))
    (fun pq => by rw [simulateQ_spec_query]; rfl) R wd M ws
    (liftHandleLoop wd M R.handlePostP (stepFuel wd R.tPost R.tPostK ws.game) ws.game ws.cAOut)
    (fun oa f s => by rw [simulateQ_bind, simulateQ_bind, simulateQ_simPrimAdv_liftHandleLoop])
    (liftStage1Loop wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    qFuel₂ (A (ws.cAIn.decodeOut aBits)) qFuel₁ snap₀

/-- **Exact `=` commutation for 2-stage `liftCoin2`**. -/
theorem simulateQ_simPrimCoin_liftCoin2 {ιP ιG ιT : Type} {Prim : OracleSpec ιP}
    {G : OracleSpec ιG} {T : OracleSpec ιT} {In aIn aOut Out : Type}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    (primImpl : QueryImpl Prim ProbComp)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G Prim Prim T In Unit Unit aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + (Prim + G)) aOut) (x : In) (qFuel₁ qFuel₂ : ℕ) :
    simulateQ (simPrimCoin primImpl) (liftCoin2 R wd M ws A x qFuel₁ qFuel₂) =
      simulateQ (simPrimCoin primImpl)
        (R.eval1Kernel wd M ws (fun a => simulateQ (simPrimAdv primImpl G) (A a)) x qFuel₁ >>=
          fun r => R.eval2Kernel wd M ws r.2 () qFuel₂) := by
  unfold liftCoin2 TwoStageRAMTransducer.eval1Kernel
  rw [bind_assoc, simulateQ_bind, simulateQ_bind]
  refine bind_congr fun ⟨aBits, snap₀⟩ => ?_
  exact simulateQ_liftStage1Loop_eval2_gen primImpl (simPrimCoin primImpl)
    (fun X => X)
    (fun X => simulateQ_simPrimCoin_liftM primImpl X)
    (fun pq => (OracleSpec.query (spec := unifSpec + Prim) (.inr pq) : OracleComp (unifSpec + Prim) (Prim.Range pq)))
    (fun pq => by rw [simulateQ_spec_query]; rfl) R wd M ws
    (liftCoinHandleLoop wd M R.handlePostP (stepFuel wd R.tPost R.tPostK ws.game) ws.game ws.cAOut)
    (fun oa f s => by rw [simulateQ_bind, simulateQ_bind, simulateQ_simPrimCoin_liftCoinHandleLoop])
    (liftCoinStage1Loop wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game) R.chDoneP R.tCD ws.game ws.cCh ws.cAOut)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    qFuel₂ (A (ws.cAIn.decodeOut aBits)) qFuel₁ snap₀

end LiftedKernel

end Computational.Proofs.WordRAM.Link.TransducerCompose


