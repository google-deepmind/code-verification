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
  queryDispatch_tree_exec queryDispatch_exec_capped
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
  mapCond advQuerySitesAux advHaltSitesAux compileAdvBodyAux
  compileAdvBodyAux_length compileAdvBodyAux_getElem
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
  ramExec_straight_jump ramExec_straight_noMem ramExec_straight_jump_noMem
  straightData straightTouched straightData_regs_of_not_mem straightData_mem_of_no_store)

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

private theorem writeWords_range_succ (m0 : ℕ → ℕ) (dst : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    Function.update (writeWords m0 dst ((List.range k).map f)) (dst + k) (f k) =
      writeWords m0 dst ((List.range (k + 1)).map f) := by
  rw [List.range_succ, List.map_append, List.map_singleton]
  simpa [List.length_map, List.length_range] using writeWords_append_singleton m0 dst ((List.range k).map f) (f k)

private theorem writeWords_range_out {m0 : ℕ → ℕ} {dst len : ℕ} {f : ℕ → ℕ} {a : ℕ}
    (h : a < dst ∨ dst + len ≤ a) : writeWords m0 dst ((List.range len).map f) a = m0 a :=
  writeWords_out m0 dst _ a (by simpa [List.length_map, List.length_range] using h)

private theorem ofFn_succ_eq_range_append {α : Type} (q : ℕ) (f : ℕ → α) :
    (List.ofFn fun k : Fin (q + 1) => f k.val) = (List.range q).map f ++ [f q] := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [List.getElem_ofFn]
  by_cases hlt : i < q
  · rw [List.getElem_append_left (by simp; exact hlt)]; simp
  · have hiq : i = q := by simp at hi; omega
    subst hiq; rw [List.getElem_append_right (by simp)]; simp

private theorem wordsFor_eq_div_of_mod_zero {w m : ℕ} (hw : 0 < w) (h0 : m % w = 0) :
    wordsFor w m = m / w := by
  have hdm := Nat.div_add_mod m w; rw [h0, Nat.add_zero] at hdm
  unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
  rcases Nat.eq_zero_or_pos (m / w) with hq | hq
  · have hm : m = 0 := by rw [hq, Nat.mul_zero] at hdm; exact hdm.symm
    rw [hm, show 0 + w - 1 = w - 1 by omega, Nat.div_eq_of_lt (by omega)]; simp
  · conv_lhs => rw [← hdm]
    rw [show w * (m / w) + w - 1 = (w - 1) + (m / w) * w by rw [Nat.mul_comm]; omega,
      Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt (by omega), Nat.zero_add]

private theorem wordsFor_eq_div_succ_of_mod_ne {w m : ℕ} (hw : 0 < w) (hne : m % w ≠ 0) :
    wordsFor w m = m / w + 1 := by
  have hdm := Nat.div_add_mod m w; have hlt := Nat.mod_lt m hw
  unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]
  conv_lhs => rw [← hdm]
  rw [show w * (m / w) + m % w + w - 1 = (m % w - 1) + (m / w + 1) * w by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm w (m / w)]; omega,
    Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt (by omega), Nat.zero_add]

private theorem progAt_sub {r : ℕ} {p seg sub : RAMProgram r} {b off : ℕ}
    (h : ProgAt p b seg) (hEq : (seg.drop off).take sub.length = sub)
    (hLe : off + sub.length ≤ seg.length) : ProgAt p (b + off) sub := fun j hj => by
  have h1 := h (off + j) (by omega)
  rw [show b + (off + j) = b + off + j by omega] at h1; rw [h1]; congr 1
  have h2 := congrArg (fun l => l[j]?) hEq
  simpa [List.getElem?_take, List.getElem?_drop, hj,
    List.getElem?_eq_getElem (by omega : off + j < seg.length)] using h2

private theorem straight_fr {r : ℕ} (is : RAMProgram r) (d : RAMData r) {ws : List (Fin r)}
    (hSub : ∀ x ∈ AutoLinkNativeRamExec.straightWrittenRegs is, x ∈ ws) :
    ∀ rg, rg ∉ ws → (straightData is d).regs rg = d.regs rg :=
  fun rg hrg => straightData_regs_of_not_mem is d rg fun h => hrg (hSub rg h)

private theorem fr_comp {r : ℕ} {f g h : Fin r → ℕ} {xs ys zs : List (Fin r)}
    (h1 : ∀ rg, rg ∉ xs → f rg = g rg) (h2 : ∀ rg, rg ∉ ys → g rg = h rg)
    (hS1 : ∀ x ∈ xs, x ∈ zs) (hS2 : ∀ x ∈ ys, x ∈ zs) :
    ∀ rg, rg ∉ zs → f rg = h rg :=
  fun rg hrg => (h1 rg fun hm => hrg (hS1 rg hm)).trans (h2 rg fun hm => hrg (hS2 rg hm))

local macro "tc_upd" : tactic =>
  `(tactic| (
    try dsimp only [straightData, straightTouched, RAMData.set, RAMBinOp.eval]
    repeat (first
      | rw [Function.update_self]
      | rw [Function.update_of_ne (sysReg_ne (by decide))]
      | rw [Function.update_of_ne (sysReg_ne_fR _ (by decide) _)]
      | rw [Function.update_of_ne (sysReg_ne_fR _ (by decide) _).symm])))

local macro "tc_upd_at" h:ident : tactic =>
  `(tactic| (
    try dsimp only [straightData, straightTouched, RAMData.set, RAMBinOp.eval] at $h:ident
    repeat (first
      | rw [Function.update_self] at $h:ident
      | rw [Function.update_of_ne (sysReg_ne (by decide))] at $h:ident
      | rw [Function.update_of_ne (sysReg_ne_fR _ (by decide) _)] at $h:ident
      | rw [Function.update_of_ne (sysReg_ne_fR _ (by decide) _).symm] at $h:ident)))

/-! ## §1. Word-level 1-bit left-shift gadget (`wordShiftLeft1Code`) -/

section WordShiftLeft1

private theorem bitsToNat_ofFn_testBit :
    ∀ (m v : ℕ), bitsToNat (List.ofFn fun j : Fin m => v.testBit j.val) = v % 2 ^ m
  | 0, _ => by simp [bitsToNat, Nat.mod_one]
  | m + 1, v => by
      rw [List.ofFn_succ, bitsToNat, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
      have hfn : (List.ofFn fun i : Fin m => v.testBit i.succ.val) =
          (List.ofFn fun j : Fin m => (v / 2).testBit j.val) :=
        List.ext_getElem (by simp) fun j _ _ => by simp [Nat.testBit_succ]
      rw [hfn, bitsToNat_ofFn_testBit m (v / 2)]
      have h0 : (if v.testBit (0 : Fin (m + 1)).val then 1 else 0) = v % 2 := by
        simp only [Fin.val_zero, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]
      rw [h0]
      have hr0 : v % 2 < 2 := Nat.mod_lt v (by decide)
      have hr1 : (v / 2) % 2 ^ m < 2 ^ m := Nat.mod_lt (v / 2) (by positivity)
      have heq : v = (v % 2 + 2 * ((v / 2) % 2 ^ m)) + (2 * 2 ^ m) * ((v / 2) / 2 ^ m) := by
        have h1 := Nat.div_add_mod v 2; have h2 := Nat.div_add_mod (v / 2) (2 ^ m); linarith
      conv_rhs => rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem and_sub_one_eq_mod (v m : ℕ) : v &&& (2 ^ m - 1) = v % 2 ^ m :=
  Nat.and_two_pow_sub_one_eq_mod v m

private theorem shift1_or_carry_eq (lo carry : ℕ) (b : Bool)
    (hc : carry = if b then 1 else 0) :
    (lo <<< 1) ||| carry = (if b then 1 else 0) + 2 * lo := by
  subst hc; cases b
  · simp [Nat.shiftLeft_eq, Nat.mul_comm]
  · simp only [↓reduceIte]
    have h := Nat.shiftLeft_add_eq_or_of_lt (a := lo) (b := 1) (by decide : 1 < 2 ^ 1)
    rw [← h, Nat.shiftLeft_eq, Nat.pow_one]; omega

private theorem div_two_pow_pred_eq_msb {w v : ℕ} (hw : 1 ≤ w) (hv : v < 2 ^ w) :
    v / 2 ^ (w - 1) = if v.testBit (w - 1) then 1 else 0 := by
  have hpow : 2 ^ w = 2 ^ (w - 1) * 2 := by
    conv_lhs => rw [show w = (w - 1) + 1 by omega, Nat.pow_succ]
  have hq : v / 2 ^ (w - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases hd : v / 2 ^ (w - 1) with _ | _ | _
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
  have hlen : (packBits w (tagBit :: unpackWords w m0 srcBase srcLen)).length = srcLen / w + 1 := by
    rw [packBits_length hw0, List.length_cons, unpackWords_length hw0, wordsFor_succ hw0]
  refine List.ext_getElem (by rw [hlen, List.length_ofFn]) fun k h1 _ => ?_
  rw [packBits_getElem _ k h1, List.getElem_ofFn]; rfl

private theorem unpackWords_word_bit {w : ℕ} (hw : 0 < w) (m0 : ℕ → ℕ) (srcBase srcLen k j : ℕ)
    (hj : j < w) (hidx : k * w + j < srcLen) :
    (unpackWords w m0 srcBase srcLen)[k * w + j]'(by rw [unpackWords_length hw]; exact hidx) =
      (m0 (srcBase + k)).testBit j := by
  rw [unpackWords_getElem hw m0 srcBase srcLen (k * w + j) hidx]
  have hdiv : (k * w + j) / w = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : (k * w + j) % w = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [hdiv, hmod]

private theorem shiftLeftWordAt_slice {w : ℕ} (hw : 2 ≤ w) (m0 : ℕ → ℕ) (srcBase srcLen : ℕ)
    (tagBit : Bool) (k m : ℕ) (hm : m < w) (hkw : k * w + m ≤ srcLen)
    (hlen : (((tagBit :: unpackWords w m0 srcBase srcLen).drop (k * w)).take w).length = m + 1) :
    let cBit : Bool := if k = 0 then tagBit else (m0 (srcBase + (k - 1))).testBit (w - 1)
    ((tagBit :: unpackWords w m0 srcBase srcLen).drop (k * w)).take w =
      cBit :: List.ofFn (fun j : Fin m => (m0 (srcBase + k)).testBit j.val) := by
  have hw0 : 0 < w := by omega
  refine List.ext_getElem (by simp [hlen]) fun i hi1 _ => ?_
  rw [List.getElem_take, List.getElem_drop]
  cases i with
  | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      cases k with
      | zero => simp
      | succ k' =>
          have hidx : k' * w + (w - 1) < srcLen := by rw [Nat.succ_mul] at hkw; omega
          have hpos : (k' + 1) * w = (k' * w + (w - 1)) + 1 := by rw [Nat.succ_mul]; omega
          simp only [hpos, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          exact unpackWords_word_bit hw0 m0 srcBase srcLen k' (w - 1) (by omega) hidx
  | succ j =>
      have hj : j < m := by rw [hlen] at hi1; omega
      simp only [show k * w + (j + 1) = (k * w + j) + 1 by omega, List.getElem_cons_succ, List.getElem_ofFn]
      exact unpackWords_word_bit hw0 m0 srcBase srcLen k j (by omega) (by omega)

private theorem shiftLeftWordAt_full {w : ℕ} (hw : 2 ≤ w) (m0 : ℕ → ℕ) (srcBase srcLen : ℕ)
    (tagBit : Bool) {k : ℕ} (hk : k < srcLen / w) :
    let cBit : Bool := if k = 0 then tagBit else (m0 (srcBase + (k - 1))).testBit (w - 1)
    let v := m0 (srcBase + k)
    shiftLeftWordAt w m0 srcBase srcLen tagBit k =
      (((v &&& (2 ^ (w - 1) - 1)) <<< 1) ||| (if cBit then 1 else 0)) := by
  have hkw : (k + 1) * w ≤ srcLen := le_trans (Nat.mul_le_mul_right w hk) (Nat.div_mul_le_self _ _)
  have hlen : (((tagBit :: unpackWords w m0 srcBase srcLen).drop (k * w)).take w).length = (w - 1) + 1 := by
    rw [List.length_take, List.length_drop, List.length_cons, unpackWords_length (by omega), Nat.succ_mul] at *; omega
  dsimp only [shiftLeftWordAt]
  rw [shiftLeftWordAt_slice hw m0 srcBase srcLen tagBit k (w - 1) (by omega) (by rw [Nat.succ_mul] at hkw; omega) hlen,
    bitsToNat, bitsToNat_ofFn_testBit, ← and_sub_one_eq_mod, shift1_or_carry_eq _ _ _ rfl]

private theorem shiftLeftWordAt_tail {w : ℕ} (hw : 2 ≤ w) (m0 : ℕ → ℕ) (srcBase srcLen : ℕ)
    (tagBit : Bool) :
    let q := srcLen / w
    let rem := srcLen % w
    let cBit : Bool := if q = 0 then tagBit else (m0 (srcBase + (q - 1))).testBit (w - 1)
    shiftLeftWordAt w m0 srcBase srcLen tagBit q =
      if rem = 0 then (if cBit then 1 else 0)
      else (((m0 (srcBase + q) &&& (2 ^ rem - 1)) <<< 1) ||| (if cBit then 1 else 0)) := by
  have hw0 : 0 < w := by omega
  have hdm := Nat.div_add_mod srcLen w
  have hrem_lt : srcLen % w < w := Nat.mod_lt srcLen hw0
  have hlen : (((tagBit :: unpackWords w m0 srcBase srcLen).drop (srcLen / w * w)).take w).length =
      srcLen % w + 1 := by
    rw [List.length_take, List.length_drop, List.length_cons, unpackWords_length hw0, Nat.mul_comm (srcLen / w) w]
    omega
  dsimp only [shiftLeftWordAt]
  rw [shiftLeftWordAt_slice hw m0 srcBase srcLen tagBit (srcLen / w) (srcLen % w) hrem_lt
      (by rw [Nat.mul_comm]; omega) hlen, bitsToNat, bitsToNat_ofFn_testBit]
  by_cases hr0 : srcLen % w = 0
  · simp [hr0, Nat.mod_one]
  · simp only [hr0, ↓reduceIte, ← and_sub_one_eq_mod, shift1_or_carry_eq _ _ _ rfl]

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
  simp [wordShiftLeft1Code, InstrAllowed, isProtectedCapReg, sysReg,
    regOutPtr, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused, h5, h16, h24]

private theorem wordShiftLeft1Code_loop {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)} {basePC : ℕ}
    (hw : 2 ≤ w) (hProg : ProgAt p basePC (wordShiftLeft1Code basePC))
    (m0 : ℕ → ℕ) (srcBase srcLen dstBase : ℕ) (tagBit : Bool) (t0 : Finset ℕ)
    (hDisj : srcBase + wordsFor w srcLen ≤ dstBase ∨ dstBase + (srcLen / w + 1) ≤ srcBase)
    (hWordsFit : ∀ j < wordsFor w srcLen, m0 (srcBase + j) < 2 ^ w)
    (hFitSrcEnd : Fits w (srcBase + wordsFor w srcLen))
    (hFitDstEnd : Fits w (dstBase + (srcLen / w + 1))) :
    let q := srcLen / w
    ∀ (rem k : ℕ) (c : RAMCfg (linkRegs r_R r_A)),
      k + rem = q → c.pc = basePC + 5 →
      c.data.regs regOne = 1 → c.data.regs regTmp3 = 2 ^ (w - 1) →
      c.data.regs regSrcB = srcBase + q → c.data.regs regOutPtr = srcBase + k →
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
        c'.pc = basePC + 16 ∧ c'.data.regs regOutPtr = srcBase + q ∧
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
  intro q; have hw0 : 0 < w := by omega
  have hp5 : p[basePC + 5]? = some (.branch (.eq regOutPtr regSrcB) (basePC + 16)) := hProg 5 (by simp)
  let body : RAMProgram (linkRegs r_R r_A) :=
    [ .load regTmp1 regOutPtr, .bin .sub regTmp2 regTmp3 regOne, .bin .and regTmp2 regTmp1 regTmp2,
      .bin .shiftLeft regTmp2 regTmp2 regOne, .bin .or regTmp2 regTmp2 regPaused, .store regCur regTmp2,
      .bin .div regPaused regTmp1 regTmp3, .bin .add regOutPtr regOutPtr regOne, .bin .add regCur regCur regOne ]
  have hPBody : ProgAt p (basePC + 6) (body ++ [RAMInstr.jump (basePC + 5)]) :=
    progAt_sub hProg rfl (by dsimp [body]; simp)
  intro rem
  induction rem with
  | zero =>
      intro k c hkrem hpc _ _ hSB hOP hCur hCarry hMem hTc hTime
      obtain rfl : k = q := by omega
      exact ⟨⟨basePC + 16, c.data, c.time + 1, c.queries, c.touched⟩,
        exec_branch_eq_true c (hpc ▸ hp5) (by rw [hOP, hSB]) (by omega),
        rfl, hOP, hCur, hCarry, hMem, rfl, hTc, by dsimp; omega, fun _ _ => rfl⟩
  | succ rem' ih =>
      intro k c hkrem hpc hOne hT3 hSB hOP hCur hCarry hMem hTc hTime
      have hk_lt : k < srcLen / w := by dsimp [q] at hkrem; omega
      have hkw_lt : k * w < srcLen := by
        have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hk_lt); rw [Nat.succ_mul] at this
        have := Nat.div_mul_le_self srcLen w; omega
      have hk_wf : k < wordsFor w srcLen := by
        have h1 := wordsFor_gt_div_of_lt hw0 hkw_lt; rwa [Nat.mul_div_cancel k hw0] at h1
      let v := m0 (srcBase + k)
      have hv_lt : v < 2 ^ w := hWordsFit k hk_wf
      have hReadSrc : c.data.mem (srcBase + k) = v := by
        rw [hMem]; exact writeWords_range_out (by rcases hDisj with hd | hd <;> [left; right] <;> omega)
      have hpow_lt : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
      have hlo_lt : v &&& (2 ^ (w - 1) - 1) < 2 ^ (w - 1) := by
        rw [and_sub_one_eq_mod]; exact Nat.mod_lt v (by positivity)
      have hpow2 : 2 ^ w = 2 * 2 ^ (w - 1) := by
        conv_lhs => rw [show w = (w - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have houtW_eq := (shiftLeftWordAt_full hw m0 srcBase srcLen tagBit hk_lt).symm
      have hFitOutW : Fits w (shiftLeftWordAt w m0 srcBase srcLen tagBit k) :=
        lt_of_lt_of_le (bitsToNat_lt_two_pow _) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
      have hnextCarry_eq := div_two_pow_pred_eq_msb (by omega) hv_lt
      let c₁ := RAMCfg.mk (basePC + 6) c.data (c.time + 1) c.queries c.touched
      have hs1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
        simpa [c₁, hpc] using exec_branch_eq_false (spec := spec) c (hpc ▸ hp5) (by rw [hOP, hSB]; omega) (by omega)
      have hsBody := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := body) hPBody (c := c₁) rfl
        ⟨by dsimp [c₁, body]; tc_upd; rw [hT3, hOne]; unfold Fits; omega,
         by dsimp [c₁, body]; tc_upd; rw [hOP, hReadSrc, hT3, hOne]; exact lt_trans hlo_lt hpow_lt,
         by dsimp [c₁, body]; tc_upd; rw [hOP, hReadSrc, hT3, hOne]; unfold Fits; rw [Nat.shiftLeft_eq, Nat.pow_one]; omega,
         by dsimp [c₁, body]; tc_upd; rw [hOP, hReadSrc, hT3, hOne, hCarry]; exact houtW_eq ▸ hFitOutW,
         by dsimp [c₁, body]; tc_upd; rw [hOP, hReadSrc, hT3]; unfold Fits; rw [hnextCarry_eq]; split <;> [exact Nat.one_lt_two_pow (by omega); exact Nat.two_pow_pos w],
         by dsimp [c₁, body]; tc_upd; rw [hOP, hOne]; unfold Fits at hFitSrcEnd ⊢; omega,
         by dsimp [c₁, body]; tc_upd; rw [hCur, hOne]; unfold Fits at hFitDstEnd ⊢; omega, trivial⟩
        (by dsimp [c₁, body]; omega)
      let c₁₁ : RAMCfg (linkRegs r_R r_A) :=
        ⟨basePC + 5, straightData body c₁.data, c₁.time + body.length + 1, c₁.queries, straightTouched body c₁.data c₁.touched⟩
      have hFr11 : ∀ rg, rg ∉ [regOutPtr, regCur, regPaused, regTmp1, regTmp2] → c₁₁.data.regs rg = c.data.regs rg :=
        straight_fr body c₁.data (by simp [body, AutoLinkNativeRamExec.straightWrittenRegs])
      obtain ⟨c', hc', hpc', hOP', hCur', hCarry', hMem', hq', hTc', ht', hFr'⟩ :=
        ih (k + 1) c₁₁ (by omega) rfl
          ((hFr11 regOne (by ram_not_mem)).trans hOne)
          ((hFr11 regTmp3 (by ram_not_mem)).trans hT3)
          ((hFr11 regSrcB (by ram_not_mem)).trans hSB)
          (by dsimp [c₁₁, c₁, body]; tc_upd; rw [hOP, hOne, Nat.add_assoc])
          (by dsimp [c₁₁, c₁, body]; tc_upd; rw [hCur, hOne, Nat.add_assoc])
          (by dsimp [c₁₁, c₁, body]; tc_upd; rw [hOP, hReadSrc, hT3, hnextCarry_eq]; simp [v]; rfl)
          (by dsimp [c₁₁, c₁, body]; tc_upd; rw [hCur, hOP, hReadSrc, hT3, hOne, hCarry, hMem, houtW_eq]
              exact writeWords_range_succ m0 dstBase _ k)
          (fun x hx => by
            dsimp [c₁₁, c₁, body] at hx; tc_upd_at hx; rw [hCur, hOP] at hx
            simp only [Finset.mem_insert] at hx
            rcases hx with rfl | rfl | hx
            · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
            · exact hTc hx)
          (by dsimp [c₁₁, c₁, body]; omega)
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
  dsimp only; have hw0 : 0 < w := by omega
  set srcBase := c.data.regs regOutPtr; set srcLen := c.data.regs regOutLen
  set dstBase := c.data.regs regStage; set q := srcLen / w
  let pre5 : RAMProgram (linkRegs r_R r_A) :=
    [ .bin .sub regTmp3 regW regOne, .bin .shiftLeft regTmp3 regOne regTmp3, .bin .div regSrcB regOutLen regW,
      .bin .add regSrcB regOutPtr regSrcB, .copy regCur regStage ]
  let tail6 : RAMProgram (linkRegs r_R r_A) :=
    [ .load regTmp1 regOutPtr, .bin .shiftLeft regTmp2 regOne regTmp2, .bin .sub regTmp2 regTmp2 regOne,
      .bin .and regTmp1 regTmp1 regTmp2, .bin .shiftLeft regTmp1 regTmp1 regOne, .bin .or regPaused regTmp1 regPaused ]
  let epi2 : RAMProgram (linkRegs r_R r_A) := [ .store regCur regPaused, .bin .add regSrcB regOutLen regOne ]
  have hPre5 : ProgAt p basePC pre5 := by simpa using progAt_sub hProg (off := 0) rfl (by dsimp [pre5]; simp)
  have hp16 : p[basePC + 16]? = some (.bin .mod regTmp2 regOutLen regW) := hProg 16 (by simp)
  have hp17 : p[basePC + 17]? = some (.branch (.eq regTmp2 regZero) (basePC + 24)) := hProg 17 (by simp)
  have hTail6 : ProgAt p (basePC + 18) tail6 := progAt_sub hProg rfl (by dsimp [tail6]; simp)
  have hEpi2 : ProgAt p (basePC + 24) epi2 := progAt_sub hProg rfl (by dsimp [epi2]; simp)
  have hlt_pow : w < 2 ^ w := Nat.lt_two_pow_self
  have hPowW1 : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
  have hq_le_wf : q ≤ wordsFor w srcLen := NativePhaseReloc.wordsFor_ge hw0 srcLen
  have hsPre := ramExec_straight_noMem (spec := spec) (w := w) (maxTime := maxTime) (is := pre5) hPre5 hpc rfl
    ⟨by tc_upd; rw [hW, hOne]; unfold Fits; omega,
     by tc_upd; rw [hW, hOne]; unfold Fits; simpa [Nat.one_shiftLeft] using hPowW1,
     by tc_upd; rw [hW]; change Fits w q; unfold Fits at hFitSrc ⊢; omega,
     by tc_upd; rw [hW]; change Fits w (srcBase + q); unfold Fits at hFitSrc ⊢; omega, trivial⟩ (by dsimp [pre5]; omega)
  let c₅ : RAMCfg (linkRegs r_R r_A) := ⟨basePC + 5, ⟨(straightData pre5 c.data).regs, c.data.mem⟩, c.time + 5, c.queries, c.touched⟩
  have hFr5 : ∀ rg, rg ∉ [regTmp3, regSrcB, regCur] → c₅.data.regs rg = c.data.regs rg :=
    straight_fr pre5 c.data (by simp [pre5, AutoLinkNativeRamExec.straightWrittenRegs])
  obtain ⟨cL, hsL, hpcL, hOPL, hCurL, hCarryL, hMemL, hqL, hTcL, htL, hFrL⟩ :=
    wordShiftLeft1Code_loop (spec := spec) (maxTime := maxTime) hw hProg c.data.mem
      srcBase srcLen dstBase tagBit c.touched hDisj hWordsFit hFitSrc hFitDst q 0 c₅ (Nat.zero_add q) rfl
      ((hFr5 regOne (by ram_not_mem)).trans hOne)
      (by dsimp [c₅, pre5]; tc_upd; rw [hW, hOne, Nat.one_shiftLeft])
      (by dsimp [c₅, pre5]; tc_upd; rw [hW])
      (by simpa [Nat.add_zero] using hFr5 regOutPtr (by ram_not_mem))
      (by dsimp [c₅, pre5]; tc_upd)
      (by simpa using (hFr5 regPaused (by ram_not_mem)).trans hTag)
      (by dsimp [c₅]; simp [writeWords_nil])
      (Finset.subset_union_left.trans Finset.subset_union_left) (by dsimp [c₅]; omega)
  have hFrameL := fr_comp hFrL hFr5 (zs := [regTmp3, regSrcB, regCur, regOutPtr, regPaused, regTmp1, regTmp2]) (by simp) (by simp)
  have hOL_L : cL.data.regs regOutLen = srcLen := hFrameL regOutLen (by ram_not_mem)
  have hW_L : cL.data.regs regW = w := (hFrameL regW (by ram_not_mem)).trans hW
  have hZ_L : cL.data.regs regZero = 0 := (hFrameL regZero (by ram_not_mem)).trans hZero
  have hO_L : cL.data.regs regOne = 1 := (hFrameL regOne (by ram_not_mem)).trans hOne
  let rem := srcLen % w; have hrem_lt : rem < w := Nat.mod_lt srcLen hw0
  let c₁₆ := RAMCfg.mk (basePC + 17) (cL.data.set regTmp2 rem) (cL.time + 1) cL.queries cL.touched
  have hs16 : ramExec (spec := spec) w p maxTime cL = ramExec (spec := spec) w p maxTime c₁₆ := by
    simpa [c₁₆, hpcL] using exec_bin (spec := spec) cL (hpcL ▸ hp16) (by simp [RAMBinOp.eval, hOL_L, hW_L]; rfl) (lt_trans hrem_lt hlt_pow) (by dsimp [c₅] at htL; omega)
  let tailWord := shiftLeftWordAt w c.data.mem srcBase srcLen tagBit q
  have hTailEq : tailWord = _ := shiftLeftWordAt_tail hw c.data.mem srcBase srcLen tagBit
  have hTailBranch : ∃ c₂₄ : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c₁₆ = ramExec (spec := spec) w p maxTime c₂₄ ∧
      c₂₄.pc = basePC + 24 ∧ c₂₄.data.mem = cL.data.mem ∧ c₂₄.queries = cL.queries ∧
      c₂₄.touched ⊆ c.touched ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪ Finset.Ico dstBase (dstBase + (q + 1)) ∧
      c₂₄.time ≤ cL.time + 8 ∧ c₂₄.data.regs regCur = dstBase + q ∧ c₂₄.data.regs regPaused = tailWord ∧
      c₂₄.data.regs regOutLen = srcLen ∧ c₂₄.data.regs regOne = 1 ∧
      ∀ rg, rg ∉ [regTmp3, regSrcB, regCur, regOutPtr, regPaused, regTmp1, regTmp2] → c₂₄.data.regs rg = c.data.regs rg := by
    by_cases hr0 : rem = 0
    · refine ⟨⟨basePC + 24, c₁₆.data, c₁₆.time + 1, c₁₆.queries, c₁₆.touched⟩,
        exec_branch_eq_true c₁₆ hp17 (by dsimp [c₁₆]; tc_upd; rw [hZ_L, hr0]) (by dsimp [c₁₆, c₅] at htL ⊢; omega),
        rfl, rfl, rfl, hTcL, by dsimp [c₁₆]; omega,
        by dsimp [c₁₆]; tc_upd; exact hCurL, by dsimp [c₁₆]; tc_upd; rw [hCarryL, hTailEq]; simp [rem, hr0],
        by dsimp [c₁₆]; tc_upd; exact hOL_L, by dsimp [c₁₆]; tc_upd; exact hO_L,
        fr_comp (xs := [regTmp2]) (fun rg hrg => by dsimp [c₁₆, RAMData.set]; rw [Function.update_of_ne (by simp_all)]) hFrameL (by simp) (by simp)⟩
    · have hq_lt_wf : q < wordsFor w srcLen := NativePhaseReloc.wordsFor_of_mod_ne hw0 srcLen hr0
      have hReadTail : cL.data.mem (srcBase + q) = c.data.mem (srcBase + q) := by
        rw [hMemL]; exact writeWords_range_out (by rcases hDisj with hd | hd <;> [left; right] <;> omega)
      have hPowRem : 2 ^ rem < 2 ^ w := Nat.pow_lt_pow_right (by decide) hrem_lt
      have hloq_lt : c.data.mem (srcBase + q) &&& ((1 <<< rem) - 1) < 2 ^ rem := by
        rw [Nat.one_shiftLeft, and_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
      have hpow_rem1 : 2 * 2 ^ rem ≤ 2 ^ w := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hrem_lt); rwa [Nat.pow_succ, Nat.mul_comm] at this
      have hTailVal : ((c.data.mem (srcBase + q) &&& ((1 <<< rem) - 1)) <<< 1) ||| cL.data.regs regPaused = tailWord := by
        rw [hCarryL, hTailEq]; simp only [rem, q, hr0, ↓reduceIte, Nat.one_shiftLeft]
      have hFitTail : Fits w tailWord :=
        lt_of_lt_of_le (bitsToNat_lt_two_pow _) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
      let s18 := RAMCfg.mk (basePC + 18) c₁₆.data (c₁₆.time + 1) c₁₆.queries c₁₆.touched
      have e17 := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c₁₆ hp17 (by dsimp [c₁₆]; tc_upd; rw [hZ_L]; exact hr0) (by dsimp [c₁₆, c₅] at htL ⊢; omega)
      have hsTail := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := tail6) hTail6 (c := s18) rfl
        ⟨by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hO_L]; unfold Fits; simpa [Nat.one_shiftLeft] using hPowRem,
         by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hO_L]; unfold Fits; rw [Nat.one_shiftLeft]; omega,
         by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hOPL, hReadTail, hO_L]; exact lt_trans hloq_lt hPowRem,
         by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hOPL, hReadTail, hO_L]; unfold Fits; rw [Nat.shiftLeft_eq, Nat.pow_one]; omega,
         by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hOPL, hReadTail, hO_L, hTailVal]; exact hFitTail, trivial⟩
        (by dsimp [s18, c₁₆, tail6, c₅] at htL ⊢; omega)
      let s24 : RAMCfg (linkRegs r_R r_A) := ⟨basePC + 24, straightData tail6 s18.data, s18.time + 6, s18.queries, straightTouched tail6 s18.data s18.touched⟩
      have hFrT := fr_comp (straight_fr tail6 s18.data (ws := [regTmp1, regTmp2, regPaused]) (by simp [tail6, AutoLinkNativeRamExec.straightWrittenRegs]))
        (fun rg (hrg : rg ∉ [regTmp2]) => (by dsimp [s18, c₁₆, RAMData.set]; exact Function.update_of_ne (by simp_all) _ _ : s18.data.regs rg = cL.data.regs rg))
        (zs := [regTmp1, regTmp2, regPaused]) (by simp) (by simp)
      refine ⟨s24, e17.trans hsTail, rfl, straightData_mem_of_no_store tail6 s18.data rfl, rfl,
        fun x hx => by
          dsimp [s24, s18, c₁₆, tail6] at hx; tc_upd_at hx; rw [hOPL] at hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
          · exact hTcL hx,
        by dsimp [s24, s18, c₁₆]; omega,
        (hFrT regCur (by ram_not_mem)).trans hCurL,
        by dsimp [s24, s18, c₁₆, tail6]; tc_upd; rw [hOPL, hReadTail, hO_L, hTailVal],
        (hFrT regOutLen (by ram_not_mem)).trans hOL_L,
        (hFrT regOne (by ram_not_mem)).trans hO_L,
        fr_comp hFrT hFrameL (by simp) (by simp)⟩
  obtain ⟨c₂₄, hs24, hpc24, hMem24, hq24, hTc24, ht24, hCur24, hP24, hOL24, hO24, hFr24⟩ := hTailBranch
  have hsEpi := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := epi2) hEpi2 hpc24
    ⟨by dsimp [epi2]; tc_upd; rw [hOL24, hO24]; exact hFitLen1, trivial⟩ (by dsimp [epi2, c₅] at htL ⊢; omega)
  let c₂₆ : RAMCfg (linkRegs r_R r_A) := ⟨basePC + 26, straightData epi2 c₂₄.data, c₂₄.time + 2, c₂₄.queries, straightTouched epi2 c₂₄.data c₂₄.touched⟩
  have hFrEpi : ∀ rg, rg ∉ [regSrcB] → c₂₆.data.regs rg = c₂₄.data.regs rg :=
    straight_fr epi2 c₂₄.data (by simp [epi2, AutoLinkNativeRamExec.straightWrittenRegs])
  refine ⟨c₂₆, hsPre.trans (hsL.trans (hs16.trans (hs24.trans hsEpi))), rfl,
    (hFrEpi regStage (by ram_not_mem)).trans (hFr24 regStage (by ram_not_mem)),
    by dsimp [c₂₆, epi2]; tc_upd; rw [hOL24, hO24],
    by dsimp [c₂₆, epi2]; tc_upd; rw [hCur24, hP24, hMem24, hMemL, packBits_cons_eq_ofFn (by omega), ofFn_succ_eq_range_append]
       simpa [List.length_map, List.length_range] using writeWords_append_singleton c.data.mem dstBase ((List.range q).map (shiftLeftWordAt w c.data.mem srcBase srcLen tagBit)) tailWord,
    hq24.trans hqL,
    fun x hx => by
      dsimp [c₂₆, epi2] at hx; tc_upd_at hx; rw [hCur24] at hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      · exact hTc24 hx,
    by dsimp [c₂₆, c₅] at htL ⊢; omega, fr_comp hFrEpi hFr24 (by simp) (by simp)⟩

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

theorem compileCallBodyAux_progAt_gen {r₀ r_R r_A : ℕ}
    (instrLen : RAMInstr r₀ → ℕ)
    (compileInstr : ℕ → ℕ → RAMInstr r₀ → RAMProgram (linkRegs r_R r_A))
    (compileBody : ℕ → ℕ → List (RAMInstr r₀) → RAMProgram (linkRegs r_R r_A))
    (qStubsBase hStubsBase : ℕ) {p : RAMProgram (linkRegs r_R r_A)}
    (hLen : ∀ q h ins, (compileInstr q h ins).length = instrLen ins)
    (hCons : ∀ q h ins rest, compileBody q h (ins :: rest) =
      compileInstr q h ins ++
        compileBody (match ins with | .query _ _ _ _ => q + 1 | _ => q)
          (match ins with | .halt _ _ => h + 1 | _ => h) rest)
    (hQ : ∀ q h ptr len outR outLen,
      compileInstr q h (.query ptr len outR outLen) = [.jump (qStubsBase + 11 * q)])
    (hH : ∀ q h ptr len,
      compileInstr q h (.halt ptr len) = [.jump (hStubsBase + 5 * h)])
    (hOther : ∀ q h ins, (∀ ptr len outR outLen, ins ≠ .query ptr len outR outLen) →
      (∀ ptr len, ins ≠ .halt ptr len) → compileInstr q h ins = compileInstr 0 0 ins) :
    ∀ (off pc qOrd hOrd : ℕ) (xs : List (RAMInstr r₀))
      (_hP : ProgAt p off (compileBody qOrd hOrd xs)) (i : ℕ) (hi : i < xs.length),
      let curOff := off + ((xs.take i).map instrLen).sum
      match xs[i] with
      | .query ptr len outR outLen =>
          ∃ (k : ℕ) (hk : k < (advQuerySitesAux pc xs).length),
            ProgAt p curOff [.jump (qStubsBase + 11 * (qOrd + k))] ∧
            (advQuerySitesAux pc xs)[k] = (pc + i, ptr, len, outR, outLen)
      | .halt ptr len =>
          ∃ (m : ℕ) (hm : m < (advHaltSitesAux pc xs).length),
            ProgAt p curOff [.jump (hStubsBase + 5 * (hOrd + m))] ∧
            (advHaltSitesAux pc xs)[m] = (pc + i, ptr, len)
      | instr => ProgAt p curOff (compileInstr 0 0 instr)
  | _, _, _, _, [], _, _, hi => by simp at hi
  | off, pc, qOrd, hOrd, instr :: rest, hP, 0, _ => by
      rw [hCons] at hP; obtain ⟨hHead, -⟩ := ProgAt.split_append hP
      dsimp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.getElem_cons_zero]
      cases instr with
      | query _ _ _ _ => rw [hQ] at hHead; exact ⟨0, Nat.zero_lt_succ _, by simpa using hHead, by simp [advQuerySitesAux]⟩
      | halt _ _ => rw [hH] at hHead; exact ⟨0, Nat.zero_lt_succ _, by simpa using hHead, by simp [advHaltSitesAux]⟩
      | _ => rwa [hOther qOrd hOrd _ (by intro _ _ _ _ h; cases h) (by intro _ _ h; cases h)] at hHead
  | off, pc, qOrd, hOrd, instr :: rest, hP, i + 1, hi => by
      rw [hCons] at hP; obtain ⟨-, hTail⟩ := ProgAt.split_append hP; rw [hLen] at hTail
      have hi' : i < rest.length := by simp at hi; omega
      have ih := compileCallBodyAux_progAt_gen instrLen compileInstr compileBody qStubsBase hStubsBase
        hLen hCons hQ hH hOther (off + instrLen instr) (pc + 1) _ _ rest hTail i hi'
      have hOffEq : off + ((List.take (i + 1) (instr :: rest)).map instrLen).sum =
          (off + instrLen instr) + ((rest.take i).map instrLen).sum := by simp [Nat.add_assoc]
      dsimp only at ih ⊢; simp only [List.getElem_cons_succ, hOffEq]
      cases hxi : rest[i] with
      | query _ _ _ _ =>
          rw [hxi] at ih; obtain ⟨k', hk', hPr, hSite⟩ := ih
          cases instr with
          | query _ _ _ _ => exact ⟨k' + 1, Nat.succ_lt_succ hk', by convert hPr using 3; dsimp only; omega, by simpa [advQuerySitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite⟩
          | _ => exact ⟨k', hk', hPr, by simpa [advQuerySitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite⟩
      | halt _ _ =>
          rw [hxi] at ih; obtain ⟨m', hm', hPr, hSite⟩ := ih
          cases instr with
          | halt _ _ => exact ⟨m' + 1, Nat.succ_lt_succ hm', by convert hPr using 3; dsimp only; omega, by simpa [advHaltSitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite⟩
          | _ => exact ⟨m', hm', hPr, by simpa [advHaltSitesAux, Nat.add_right_comm, Nat.add_assoc] using hSite⟩
      | _ => rw [hxi] at ih; exact ih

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
              0 0 instr) :=
  compileCallBodyAux_progAt_gen callInstrLen
    (compileCallInstr (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase faultPC p₀)
    (compileCallBodyAux (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase faultPC p₀)
    qStubsBase hStubsBase
    (fun _ _ ins => compileCallInstr_length _ _ _ _ _ _ _ _ _ ins)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ ins hq hh => by cases ins <;> first | rfl | exact absurd rfl (hq _ _ _ _) | exact absurd rfl (hh _ _))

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

theorem advQuerySitesAux_len_le {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => by simp [advQuerySitesAux]
  | pc, instr :: rest => by
      have ih := advQuerySitesAux_len_le (pc + 1) rest
      cases instr <;> simp [advQuerySitesAux] <;> omega

theorem advHaltSitesAux_len_le {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)), (advHaltSitesAux pc xs).length ≤ xs.length
  | _, [] => by simp [advHaltSitesAux]
  | pc, instr :: rest => by
      have ih := advHaltSitesAux_len_le (pc + 1) rest
      cases instr <;> simp [advHaltSitesAux] <;> omega

theorem relocCallUnit_length_le_linear {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (bankBase bankSize basePC qCallPC exitPC faultPC : ℕ) (p : RAMProgram r₀) :
    (relocCallUnit (r_A := r_A) emb bankBase bankSize basePC qCallPC exitPC faultPC p).length ≤
      25 * p.length + 2 := by
  have h1 := relocCallUnit_length_le (r_A := r_A) emb bankBase bankSize basePC qCallPC exitPC
    faultPC p
  have h2 := advQuerySitesAux_len_le 0 p
  have h3 := advHaltSitesAux_len_le 0 p
  omega

private theorem exec_callStub_ptrLen {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r₀ r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    (emb : Fin r₀ → Fin r_R) (bankBase sb curPC : ℕ) (ptr len : Fin r₀)
    (hBankFit : Fits w bankBase) (hJump : ProgAt p curPC [.jump sb])
    (hp0 : p[sb]? = some (.const regAPtr bankBase))
    (hp1 : p[sb + 1]? = some (.copy regALen (fR (emb len))))
    (hp2 : p[sb + 2]? = some (.branch (.eq regALen regZero) (sb + 4)))
    (hp3 : p[sb + 3]? = some (.bin .add regAPtr regAPtr (fR (emb ptr))))
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = curPC) (hZero : c.data.regs regZero = 0)
    (hPtrFit : c.data.regs (fR (emb len)) ≠ 0 → Fits w (c.data.regs (fR (emb ptr)) + bankBase))
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ c₄ : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₄ ∧
      c₄.pc = sb + 4 ∧ c₄.data.mem = c.data.mem ∧ c₄.queries = c.queries ∧ c₄.touched = c.touched ∧
      c₄.time ≤ c.time + 5 ∧ c₄.data.regs regALen = c.data.regs (fR (emb len)) ∧
      c₄.data.regs regAPtr =
        (if c.data.regs (fR (emb len)) = 0 then bankBase else c.data.regs (fR (emb ptr)) + bankBase) ∧
      ∀ rg, rg ∉ ([regAPtr, regALen] : List _) → c₄.data.regs rg = c.data.regs rg := by
  let b01 : RAMProgram (linkRegs r_R r_A) := [.const regAPtr bankBase, .copy regALen (fR (emb len))]
  have hP01 : ProgAt p sb b01 := fun j hj => by
    have : j < 2 := hj; interval_cases j <;> simpa [b01] using ‹_›
  let c₀ := RAMCfg.mk sb c.data (c.time + 1) c.queries c.touched
  have e0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₀ := by
    simpa [c₀, hpc] using exec_jump (spec := spec) c (hpc ▸ hJump 0 (by simp)) (by omega)
  have e12 := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := b01) hP01
    (c := c₀) rfl ⟨hBankFit, trivial⟩ (by dsimp [c₀, b01]; omega)
  let c₂ : RAMCfg (linkRegs r_R r_A) := ⟨sb + 2, straightData b01 c.data, c.time + 3, c.queries, c.touched⟩
  have hFr2 : ∀ rg, rg ∉ ([regAPtr, regALen] : List _) → c₂.data.regs rg = c.data.regs rg :=
    straight_fr b01 c.data (by simp [b01, AutoLinkNativeRamExec.straightWrittenRegs])
  have hAL2 : c₂.data.regs regALen = c.data.regs (fR (emb len)) := by dsimp [c₂, b01]; tc_upd
  have hAP2 : c₂.data.regs regAPtr = bankBase := by dsimp [c₂, b01]; tc_upd
  have hZ2 : c₂.data.regs regZero = 0 := (hFr2 regZero (by ram_not_mem)).trans hZero
  by_cases hlen0 : c.data.regs (fR (emb len)) = 0
  · exact ⟨⟨sb + 4, c₂.data, c₂.time + 1, c₂.queries, c₂.touched⟩,
      e0.trans (e12.trans (exec_branch_eq_true c₂ hp2 (by rw [hAL2, hZ2, hlen0]) (by dsimp [c₂]; omega))),
      rfl, rfl, rfl, rfl, by dsimp [c₂]; omega, hAL2, by simp [hAP2, hlen0], hFr2⟩
  · let c₃ := RAMCfg.mk (sb + 3) c₂.data (c₂.time + 1) c₂.queries c₂.touched
    let c₄ := RAMCfg.mk (sb + 4) (c₃.data.set regAPtr (c.data.regs (fR (emb ptr)) + bankBase)) (c₃.time + 1) c₃.queries c₃.touched
    have eb := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c₂ hp2 (by rw [hAL2, hZ2]; exact hlen0) (by dsimp [c₂]; omega)
    have ea := exec_bin (spec := spec) (w := w) (maxTime := maxTime) c₃ hp3 (by dsimp [c₃, RAMBinOp.eval]; rw [hAP2, hFr2 _ (by ram_not_mem), Nat.add_comm])
      (hPtrFit hlen0) (by dsimp [c₃, c₂]; omega)
    exact ⟨c₄, e0.trans (e12.trans (eb.trans ea)), rfl, rfl, rfl, rfl, by dsimp [c₄, c₃, c₂]; omega,
      by dsimp [c₄, c₃]; tc_upd; exact hAL2, by simp [c₄, RAMData.set, hlen0],
      fr_comp (xs := [regAPtr]) (fun rg hrg => by dsimp [c₄, c₃, RAMData.set]; rw [Function.update_of_ne (by simp_all)]) hFr2 (by simp) (by simp)⟩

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
  obtain ⟨c₄, e04, hpc4, hmem4, hq4, htc4, ht4, hAL4, hAP4, hFr4⟩ :=
    exec_callStub_ptrLen (spec := spec) (maxTime := maxTime) emb bankBase sb curPC ptr len hBankFit hJump
      (by simpa [compileCallQStub] using hStub 0 (by simp [compileCallQStub]))
      (hStub 1 (by simp [compileCallQStub])) (hStub 2 (by simp [compileCallQStub]))
      (hStub 3 (by simp [compileCallQStub])) c hpc hZero
      (fun hne => by have := hPtrC hne; unfold Fits; omega) (by omega)
  let b45 : RAMProgram (linkRegs r_R r_A) := [.const regAOut bankBase, .const regTmp1 bankSize]
  let b910 : RAMProgram (linkRegs r_R r_A) := [.const regRetIdx k]
  have hP45 : ProgAt p (sb + 4) b45 := progAt_sub hStub rfl (by dsimp [b45]; simp [compileCallQStub])
  have hP910 : ProgAt p (sb + 9) (b910 ++ [RAMInstr.jump qCallPC]) := progAt_sub hStub rfl (by dsimp [b910]; simp [compileCallQStub])
  have e45 := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := b45) hP45 hpc4
    ⟨hBankFit, hBankSzFit, trivial⟩ (by dsimp [b45]; omega)
  let c₆ : RAMCfg (linkRegs r_R r_A) := ⟨sb + 6, straightData b45 c₄.data, c₄.time + 2, c₄.queries, c₄.touched⟩
  have hFr45 : ∀ rg, rg ∉ ([regAOut, regTmp1] : List _) → c₆.data.regs rg = c₄.data.regs rg :=
    straight_fr b45 c₄.data (by simp [b45, AutoLinkNativeRamExec.straightWrittenRegs])
  have hFr6 := fr_comp hFr45 hFr4 (zs := [regAPtr, regALen, regAOut, regTmp1]) (by simp) (by simp)
  have hOut6 : c₆.data.regs (fR (emb outR)) = c.data.regs (fR (emb outR)) := hFr6 _ (by ram_not_mem)
  have hAL6 : c₆.data.regs regALen = c.data.regs (fR (emb len)) := (hFr45 regALen (by ram_not_mem)).trans hAL4
  have hAP6 := (hFr45 regAPtr (by ram_not_mem)).trans hAP4
  have hAO6 : c₆.data.regs regAOut = bankBase := by dsimp [c₆, b45]; tc_upd
  have hT16 : c₆.data.regs regTmp1 = bankSize := by dsimp [c₆, b45]; tc_upd
  have hBr2 : ∃ c₉ : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c₆ = ramExec (spec := spec) w p maxTime c₉ ∧
      c₉.pc = sb + 9 ∧ c₉.data.mem = c.data.mem ∧ c₉.queries = c.queries ∧ c₉.touched = c.touched ∧
      c₉.time ≤ c.time + 9 ∧ c₉.data.regs regALen = c.data.regs (fR (emb len)) ∧
      c₉.data.regs regAPtr = (if c.data.regs (fR (emb len)) = 0 then bankBase else c.data.regs (fR (emb ptr)) + bankBase) ∧
      c₉.data.regs regAOut = (if c.data.regs (fR (emb outR)) < bankSize then c.data.regs (fR (emb outR)) + bankBase else bankBase) ∧
      ∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regTmp1] : List _) → c₉.data.regs rg = c.data.regs rg := by
    have hs6 := hStub 6 (by simp [compileCallQStub])
    by_cases houtLt : c.data.regs (fR (emb outR)) < bankSize
    · let c₈ := RAMCfg.mk (sb + 8) c₆.data (c₆.time + 1) c₆.queries c₆.touched
      let c₉ := RAMCfg.mk (sb + 9) (c₈.data.set regAOut (c.data.regs (fR (emb outR)) + bankBase)) (c₈.time + 1) c₈.queries c₈.touched
      have eb := exec_branch_lt_true (spec := spec) (w := w) (maxTime := maxTime) c₆ hs6 (by rw [hOut6, hT16]; exact houtLt) (by dsimp [c₆]; omega)
      have ea := exec_bin (spec := spec) (w := w) (maxTime := maxTime) (v := c.data.regs (fR (emb outR)) + bankBase) c₈
        (hStub 8 (by simp [compileCallQStub])) (by dsimp [c₈, RAMBinOp.eval]; rw [hAO6, hOut6, Nat.add_comm])
        (by unfold Fits; omega) (by dsimp [c₈, c₆]; omega)
      exact ⟨c₉, eb.trans ea, rfl, hmem4, hq4, htc4, by dsimp [c₉, c₈, c₆]; omega,
        by dsimp [c₉, c₈]; tc_upd; exact hAL6, by dsimp [c₉, c₈]; tc_upd; exact hAP6,
        by simp [c₉, RAMData.set, houtLt],
        fr_comp (xs := [regAOut]) (fun rg hrg => by dsimp [c₉, c₈, RAMData.set]; rw [Function.update_of_ne (by simp_all)]) hFr6 (by simp) (by simp)⟩
    · let c₇ := RAMCfg.mk (sb + 7) c₆.data (c₆.time + 1) c₆.queries c₆.touched
      have eb := exec_branch_lt_false (spec := spec) (w := w) (maxTime := maxTime) c₆ hs6 (by rw [hOut6, hT16]; omega) (by dsimp [c₆]; omega)
      have ej := exec_jump (spec := spec) (w := w) (maxTime := maxTime) c₇ (hStub 7 (by simp [compileCallQStub])) (by dsimp [c₇, c₆]; omega)
      exact ⟨_, eb.trans ej, rfl, hmem4, hq4, htc4, by dsimp [c₇, c₆]; omega, hAL6, hAP6,
        by rw [hAO6, ite_eq_right_iff.2 fun h => absurd h houtLt], hFr6⟩
  obtain ⟨c₉, e69, hpc9, hmem9, hq9, htc9, ht9, hAL9, hAP9, hAO9, hFr9⟩ := hBr2
  have e910 := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := b910) hP910 hpc9 ⟨hFitsK, trivial⟩ (by dsimp [b910]; omega)
  let cF : RAMCfg (linkRegs r_R r_A) := ⟨qCallPC, straightData b910 c₉.data, c₉.time + 2, c₉.queries, c₉.touched⟩
  have hFrF : ∀ rg, rg ∉ ([regRetIdx] : List _) → cF.data.regs rg = c₉.data.regs rg :=
    straight_fr b910 c₉.data (by simp [b910, AutoLinkNativeRamExec.straightWrittenRegs])
  exact ⟨cF, e04.trans (e45.trans (e69.trans e910)), rfl, hmem9, hq9, htc9, by dsimp [cF]; omega,
    (hFrF regALen (by ram_not_mem)).trans hAL9, (hFrF regAPtr (by ram_not_mem)).trans hAP9,
    (hFrF regAOut (by ram_not_mem)).trans hAO9, by dsimp [cF, b910]; tc_upd,
    fr_comp hFrF hFr9 (by simp) (by simp)⟩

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
  obtain ⟨c₄, e04, hpc4, hmem4, hq4, htc4, ht4, hAL4, hAP4, hFr4⟩ :=
    exec_callStub_ptrLen (spec := spec) (maxTime := maxTime) emb bankBase (hStubsBase + 5 * m) curPC ptr len hBankFit hJump
      (by simpa [compileCallHStub] using hStub 0 (by simp [compileCallHStub]))
      (hStub 1 (by simp [compileCallHStub])) (hStub 2 (by simp [compileCallHStub]))
      (hStub 3 (by simp [compileCallHStub])) c hpc hZero
      (fun hne => by rw [Nat.add_comm]; exact hPtrFit hne) (by omega)
  exact ⟨⟨exitPC, c₄.data, c₄.time + 1, c₄.queries, c₄.touched⟩,
    e04.trans (exec_jump (spec := spec) c₄ (hpc4 ▸ hStub 4 (by simp [compileCallHStub])) (by omega)),
    rfl, hmem4, hq4, htc4, by dsimp; omega, hAL4, hAP4, hFr4⟩

/-- Generic return-dispatcher execution for relocated call units (`callOff` / `callOff2`). -/
theorem relocCallDisp_exec_gen {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r₀ r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)}
    (emb : Fin r₀ → Fin r_R) (stepOff : ℕ → ℕ) (basePC dispPC : ℕ) (p₀ : RAMProgram r₀)
    (hTree : ProgAt p dispPC
      (binTreeAux regRetIdx regTmp1 regOutLen (advDispFuel (advQuerySitesAux 0 p₀).length) 0 dispPC
        ((advQuerySitesAux 0 p₀).map fun (pc, _, _, _, outLen) => (fR (emb outLen), basePC + stepOff (pc + 1)))))
    {k pc_k : ℕ} {ptr len outR outLen : Fin r₀}
    (hk : k < (advQuerySitesAux 0 p₀).length)
    (hSite : (advQuerySitesAux 0 p₀)[k] = (pc_k, ptr, len, outR, outLen))
    (hFitsN : Fits w (advQuerySitesAux 0 p₀).length)
    (c : RAMCfg (linkRegs r_R r_A)) (hpc : c.pc = dispPC) (hRet : c.data.regs regRetIdx = k)
    (hTime : c.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs r_R r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      c'.pc = basePC + stepOff (pc_k + 1) ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.touched = c.touched ∧
      c'.time ≤ c.time + (2 * advDispFuel (advQuerySitesAux 0 p₀).length + 2) ∧
      c'.data.regs (fR (emb outLen)) = c.data.regs regOutLen ∧
      ∀ rg : Fin (linkRegs r_R r_A),
        rg ≠ regTmp1 → rg ≠ fR (emb outLen) → c'.data.regs rg = c.data.regs rg := by
  let qSites := advQuerySitesAux 0 p₀
  let leaves := qSites.map fun (pc, _, _, _, outLen) => (fR (r_A := r_A) (emb outLen), basePC + stepOff (pc + 1))
  have hLL : leaves.length = qSites.length := by simp [leaves]
  have hkL : k < leaves.length := hLL ▸ hk
  have hLeafEq : leaves[k]'hkL = (fR (emb outLen), basePC + stepOff (pc_k + 1)) := by
    simp only [leaves, List.getElem_map]; rw [hSite]
  obtain ⟨c', hc', hpc', hmem', hq', htc', ht', hval', hfr'⟩ :=
    binTreeAux_exec (spec := spec) (w := w) (maxTime := maxTime)
      regRetIdx regTmp1 regOutLen (sysReg_ne (by decide)) (sysReg_ne (by decide))
      (advDispFuel qSites.length) 0 dispPC leaves k hkL
      (hLL ▸ le_two_pow_advDispFuel qSites.length) (by simpa [hLL] using hFitsN)
      hTree c hpc (by simpa using hRet) hTime
  rw [hLeafEq] at hpc' hval' hfr'
  exact ⟨c', hc', hpc', hmem', hq', htc', ht', hval', hfr'⟩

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
  have hDispOff : basePC +
      (((compileCallBodyAux (r_A := r_A) emb bankBase basePC
            (basePC + (p₀.map callInstrLen).sum + 1)
            (basePC + (p₀.map callInstrLen).sum + 1 + 11 * (advQuerySitesAux 0 p₀).length) faultPC p₀ 0 0 p₀ ++
          compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC
            (basePC + (p₀.map callInstrLen).sum + 1) 0 (advQuerySitesAux 0 p₀)) ++
        compileCallHStubsAux (r_A := r_A) emb bankBase exitPC
          (basePC + (p₀.map callInstrLen).sum + 1 + 11 * (advQuerySitesAux 0 p₀).length)
          (advHaltSitesAux 0 p₀))).length = relocCallDispPC basePC p₀ := by
    simp [relocCallDispPC]; omega
  exact relocCallDisp_exec_gen emb (callOff p₀) basePC (relocCallDispPC basePC p₀) p₀
    (by simpa only [hDispOff, relocCallDispPC, callDispLeaves] using hTree0)
    hk hSite hFitsN c hpc hRet hTime

/-- Parameterized single-step outcome for `relocCallUnit` (`stepOff := callOff p₀`, `stepCost := 3`)
and `relocCallUnit2` (`stepOff := callOff2 p₀`, `stepCost := 2`). -/
inductive RelocCallStepGen {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (w T₀ Q₀ Sp₀ : ℕ) (ansBudget₀ : G.Domain → ℕ)
    (bankBase bankSize maxTime_L basePC qCallPC exitPC : ℕ)
    (stepOff : ℕ → ℕ) (stepCost : ℕ)
    (p₀ : RAMProgram r₀) (p : RAMProgram (linkRegs r_R r_A))
    (post₀ : List Bool → RAMSnapshot r₀ → Prop)
    (fuel : ℕ) (c₀ : RAMCfg r₀) (c_L : RAMCfg (linkRegs r_R r_A)) : Prop where
  | detStep (c₀' : RAMCfg r₀) :
      ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') →
      ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀' →
      c₀'.time = c₀.time + 1 →
      c₀'.queries = c₀.queries →
      (c_L.time + stepCost ≤ maxTime_L →
        ∃ c_L' : RAMCfg (linkRegs r_R r_A),
          ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c_L' ∧
          c_L'.pc = basePC + stepOff c₀'.pc ∧
          (∀ i : Fin r₀, c_L'.data.regs (fR (emb i)) = c₀'.data.regs i) ∧
          (∀ rg : Fin (linkRegs r_R r_A),
            rg ≠ regTmp1 → (∀ i, rg ≠ fR (emb i)) → c_L'.data.regs rg = c_L.data.regs rg) ∧
          (∀ a < bankSize, c_L'.data.mem (bankBase + a) = c₀'.data.mem a) ∧
          (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) →
            c_L'.data.mem addr = c_L.data.mem addr) ∧
          c_L'.time ≤ c_L.time + stepCost ∧
          c_L'.queries = c_L.queries ∧
          c_L'.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize)) →
      RelocCallStepGen G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
        basePC qCallPC exitPC stepOff stepCost p₀ p post₀ fuel c₀ c_L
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
            (c_L_next v).pc = basePC + stepOff (c₀_next v).pc ∧
            (∀ i : Fin r₀, (c_L_next v).data.regs (fR (emb i)) = (c₀_next v).data.regs i) ∧
            (∀ rg : Fin (linkRegs r_R r_A),
              (∀ i, rg ≠ fR (emb i)) → (c_L_next v).data.regs rg = c_L.data.regs rg) ∧
            (c_L_next v).data.mem = c_L.data.mem ∧
            (c_L_next v).time = c_L.time + 1 ∧
            (c_L_next v).queries = c_L.queries ∧
            (c_L_next v).touched = c_L.touched) →
      RelocCallStepGen G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
        basePC qCallPC exitPC stepOff stepCost p₀ p post₀ fuel c₀ c_L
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
      RelocCallStepGen G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
        basePC qCallPC exitPC stepOff stepCost p₀ p post₀ fuel c₀ c_L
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
      RelocCallStepGen G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
        basePC qCallPC exitPC stepOff stepCost p₀ p post₀ fuel c₀ c_L

/-- Single-step classification of `relocCallUnit` against `ramRunHaltsAt` on `p₀`. -/
abbrev RelocCallStepOutcome {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R)
    (w T₀ Q₀ Sp₀ : ℕ) (ansBudget₀ : G.Domain → ℕ)
    (bankBase bankSize maxTime_L basePC qCallPC exitPC : ℕ)
    (p₀ : RAMProgram r₀) (p : RAMProgram (linkRegs r_R r_A))
    (post₀ : List Bool → RAMSnapshot r₀ → Prop)
    (fuel : ℕ) (c₀ : RAMCfg r₀) (c_L : RAMCfg (linkRegs r_R r_A)) : Prop :=
  RelocCallStepGen G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
    basePC qCallPC exitPC (callOff p₀) 3 p₀ p post₀ fuel c₀ c_L

private theorem mem_supportAnsAt_pure_c {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    (ansBudget : G.Domain → ℕ) {α : Type} (x : α) :
    x ∈ supportAnsAt (spec := G) ansBudget (pure x) := by simp [supportAnsAt]

private theorem mem_supportAnsAt_inl_c {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {ansBudget : G.Domain → ℕ} {α : Type} (u : ℕ)
    (k : Fin (u + 1) → OracleComp (unifSpec + G) α) (v : Fin (u + 1)) {x : α}
    (hx : x ∈ supportAnsAt (spec := G) ansBudget (k v)) :
    x ∈ supportAnsAt (spec := G) ansBudget
      ((OracleSpec.query (spec := unifSpec + G) (.inl u) :
        OracleComp (unifSpec + G) (Fin (u + 1))) >>= k) := by
  simp only [supportAnsAt, simulateQ_bind] at hx ⊢
  rw [mem_support_bind_iff]; exact ⟨v, by simp [restrictAnsAt], hx⟩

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
  exact ⟨ans, by change ans ∈ support (restrictAnsAt (spec := G) ansBudget (.inr gq)); simp only [restrictAnsAt, support_map, Set.mem_image]; exact ⟨⟨ans, hShort⟩, by simp, rfl⟩, hx⟩

private def evalCondC {r : ℕ} (cnd : RAMCond r) (regs : Fin r → ℕ) : Bool :=
  match cnd with | .eq i j => decide (regs i = regs j) | .lt i j => decide (regs i < regs j)

private theorem callStub_ptrRange {w bankBase bankSize ptr len : ℕ} (hw : 0 < w)
    (hIco : ∀ x ∈ Finset.Ico ptr (ptr + wordsFor w len), x < bankSize) :
    (len ≠ 0 → ptr < bankSize) ∧
    (if len = 0 then bankBase else ptr + bankBase) + wordsFor w len ≤ bankBase + bankSize := by
  have hwf_pos : len ≠ 0 → 0 < wordsFor w len := fun hne => by
    have h := wordsFor_gt_div_of_lt hw (by omega : 0 < len); rw [Nat.zero_div] at h; omega
  refine ⟨fun hne => hIco ptr (Finset.mem_Ico.2 ⟨le_rfl, by have := hwf_pos hne; omega⟩), ?_⟩
  by_cases hl0 : len = 0
  · simp [hl0, wordsFor_zero]
  · simp only [hl0, ↓reduceIte]
    have hpos := hwf_pos hl0
    have hlast := hIco (ptr + (wordsFor w len - 1)) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
    omega

/-- Generic single-step classifier shared by `relocCallUnit` (`stepCost = 3`) and
`relocCallUnit2` (`stepCost = 2`). Only `.load` and `.store` execution depend on the unit. -/
theorem relocCall_step_classify_gen {ιG ιW : Type} (G : OracleSpec ιG) (W : OracleSpec ιW)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r₀ r_R r_A : ℕ} (emb : Fin r₀ → Fin r_R) (hInj : Function.Injective emb)
    {w T₀ Q₀ Sp₀ : ℕ} {ansBudget₀ : G.Domain → ℕ}
    {bankBase bankSize maxTime_L basePC qCallPC exitPC qStubsBase hStubsBase faultPC : ℕ}
    (instrLen : RAMInstr r₀ → ℕ) (stepCost : ℕ) (hCost1 : 1 ≤ stepCost)
    (compileInstr : ℕ → ℕ → RAMInstr r₀ → RAMProgram (linkRegs r_R r_A))
    {p₀ : RAMProgram r₀} {p : RAMProgram (linkRegs r_R r_A)}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop}
    {fuel : ℕ} {c₀ : RAMCfg r₀} {c_L : RAMCfg (linkRegs r_R r_A)}
    (hw : 0 < w) (hFitAll : bankBase + bankSize ≤ 2 ^ w)
    (hBankFit : Fits w bankBase) (hBankSzFit : Fits w bankSize)
    (hHalts : ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize)
      post₀ (fuel + 1) c₀)
    (hLenNonMem : ∀ ins, (∀ d a, ins ≠ .load d a) → (∀ a s, ins ≠ .store a s) → instrLen ins = 1)
    (hCompileConst : ∀ d v, compileInstr 0 0 (.const d v) = [.const (fR (emb d)) v])
    (hCompileCopy : ∀ d s, compileInstr 0 0 (.copy d s) = [.copy (fR (emb d)) (fR (emb s))])
    (hCompileBin : ∀ op d j₁ j₂, compileInstr 0 0 (.bin op d j₁ j₂) = [.bin op (fR (emb d)) (fR (emb j₁)) (fR (emb j₂))])
    (hCompileJump : ∀ t, compileInstr 0 0 (.jump t) =
      [.jump (if t < p₀.length then basePC + ((p₀.take t).map instrLen).sum else faultPC)])
    (hCompileBranch : ∀ cnd t, compileInstr 0 0 (.branch cnd t) =
      [.branch (mapCond (fun i => fR (emb i)) cnd) (if t < p₀.length then basePC + ((p₀.take t).map instrLen).sum else faultPC)])
    (hCompileRand : ∀ d s, compileInstr 0 0 (.rand d s) = [.rand (fR (emb d)) (fR (emb s))])
    (hBodyAt : let curOff := basePC + ((p₀.take c₀.pc).map instrLen).sum
      match p₀[c₀.pc]'(pc_lt_length_of_ramRunHaltsAt G hHalts) with
      | .query ptr len outR outLen =>
          ∃ (k : ℕ) (hk : k < (advQuerySitesAux 0 p₀).length),
            ProgAt p curOff [.jump (qStubsBase + 11 * k)] ∧
            (advQuerySitesAux 0 p₀)[k] = (c₀.pc, ptr, len, outR, outLen)
      | .halt ptr len =>
          ∃ (m : ℕ) (hm : m < (advHaltSitesAux 0 p₀).length),
            ProgAt p curOff [.jump (hStubsBase + 5 * m)] ∧
            (advHaltSitesAux 0 p₀)[m] = (c₀.pc, ptr, len)
      | instr => ProgAt p curOff (compileInstr 0 0 instr))
    (hPQStubs : ProgAt p qStubsBase
      (compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC qStubsBase 0 (advQuerySitesAux 0 p₀)))
    (hPHStubs : ProgAt p hStubsBase
      (compileCallHStubsAux (r_A := r_A) emb bankBase exitPC hStubsBase (advHaltSitesAux 0 p₀)))
    (hpcL : c_L.pc = basePC + ((p₀.take c₀.pc).map instrLen).sum)
    (hZero : c_L.data.regs regZero = 0)
    (hRegs : ∀ i : Fin r₀, c_L.data.regs (fR (emb i)) = c₀.data.regs i)
    (hMem : ∀ a < bankSize, c_L.data.mem (bankBase + a) = c₀.data.mem a)
    (hLoadExec : ∀ (d a : Fin r₀), p₀[c₀.pc]'(pc_lt_length_of_ramRunHaltsAt G hHalts) = .load d a →
      ProgAt p c_L.pc (compileInstr 0 0 (.load d a)) →
      c₀.data.regs a < bankSize → Fits w (bankBase + c₀.data.regs a) → c_L.time + stepCost ≤ maxTime_L →
      ∃ c_L' : RAMCfg (linkRegs r_R r_A),
        ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c_L' ∧
        c_L'.pc = basePC + ((p₀.take (c₀.pc + 1)).map instrLen).sum ∧
        (∀ i : Fin r₀, c_L'.data.regs (fR (emb i)) = (c₀.data.set d (c₀.data.mem (c₀.data.regs a))).regs i) ∧
        (∀ rg, rg ≠ regTmp1 → (∀ i, rg ≠ fR (emb i)) → c_L'.data.regs rg = c_L.data.regs rg) ∧
        (∀ u < bankSize, c_L'.data.mem (bankBase + u) = c₀.data.mem u) ∧
        (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) → c_L'.data.mem addr = c_L.data.mem addr) ∧
        c_L'.time ≤ c_L.time + stepCost ∧ c_L'.queries = c_L.queries ∧
        c_L'.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize))
    (hStoreExec : ∀ (a s : Fin r₀), p₀[c₀.pc]'(pc_lt_length_of_ramRunHaltsAt G hHalts) = .store a s →
      ProgAt p c_L.pc (compileInstr 0 0 (.store a s)) →
      c₀.data.regs a < bankSize → Fits w (bankBase + c₀.data.regs a) → c_L.time + stepCost ≤ maxTime_L →
      ∃ c_L' : RAMCfg (linkRegs r_R r_A),
        ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L c_L' ∧
        c_L'.pc = basePC + ((p₀.take (c₀.pc + 1)).map instrLen).sum ∧
        (∀ i : Fin r₀, c_L'.data.regs (fR (emb i)) = c₀.data.regs i) ∧
        (∀ rg, rg ≠ regTmp1 → (∀ i, rg ≠ fR (emb i)) → c_L'.data.regs rg = c_L.data.regs rg) ∧
        (∀ u < bankSize, c_L'.data.mem (bankBase + u) = Function.update c₀.data.mem (c₀.data.regs a) (c₀.data.regs s) u) ∧
        (∀ addr, (addr < bankBase ∨ bankBase + bankSize ≤ addr) → c_L'.data.mem addr = c_L.data.mem addr) ∧
        c_L'.time ≤ c_L.time + stepCost ∧ c_L'.queries = c_L.queries ∧
        c_L'.touched ⊆ c_L.touched ∪ Finset.Ico bankBase (bankBase + bankSize)) :
    RelocCallStepGen G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
      basePC qCallPC exitPC (fun t => ((p₀.take t).map instrLen).sum) stepCost p₀ p post₀ fuel c₀ c_L := by
  have hInjFR : Function.Injective (fun i : Fin r₀ => fR (r_A := r_A) (emb i)) := fR_injective.comp hInj
  have hpc_lt : c₀.pc < p₀.length := pc_lt_length_of_ramRunHaltsAt G hHalts
  obtain ⟨_, _, _, _, hPreQ, hStep⟩ := hHalts
  have hNotFault : ¬ (ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure .fault) :=
    fun hEqF => hStep .fault (hEqF ▸ mem_supportAnsAt_pure_c ansBudget₀ RAMStep.fault)
  have hp₀_some : p₀[c₀.pc]? = some p₀[c₀.pc] := List.getElem?_eq_getElem hpc_lt
  have hOffSucc : ((p₀.take (c₀.pc + 1)).map instrLen).sum =
      ((p₀.take c₀.pc).map instrLen).sum + instrLen p₀[c₀.pc] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hpc_lt, Option.toList_some, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]
  dsimp only at hBodyAt
  have mkPre1 : ramInstrPreCost w RAMMacros.none p₀[c₀.pc] c₀.data.regs = 1 → c₀.time + 1 ≤ T₀ := fun hC => by
    by_contra hNP; apply hNotFault; unfold ramStepWithin; simp [hp₀_some, hC, hNP]
  have mkH : ∀ c₀', ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next c₀') →
      ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀' :=
    fun c₀' hSW => hStep (.next c₀') (hSW ▸ mem_supportAnsAt_pure_c ansBudget₀ (RAMStep.next c₀'))
  have mkRegSet : ∀ (d : Fin r₀) (val : ℕ),
      (∀ i, (c_L.data.set (fR (emb d)) val).regs (fR (emb i)) = (c₀.data.set d val).regs i) ∧
      (∀ rg, rg ≠ regTmp1 → (∀ i, rg ≠ fR (emb i)) → (c_L.data.set (fR (emb d)) val).regs rg = c_L.data.regs rg) := fun d val =>
    ⟨fun i => by
        by_cases hi : i = d
        · subst hi; simp [RAMData.set]
        · simp [RAMData.set, Function.update_of_ne hi, Function.update_of_ne (hInjFR.ne hi), hRegs i],
     fun rg _ hrg => by simp [RAMData.set, Function.update_of_ne (hrg d)]⟩
  have hLen1 : ∀ (ins : RAMInstr r₀), p₀[c₀.pc] = ins → (∀ d a, ins ≠ .load d a) → (∀ a s, ins ≠ .store a s) →
      c_L.pc + 1 = basePC + ((p₀.take (c₀.pc + 1)).map instrLen).sum := fun ins hI hNL hNS => by
    rw [hOffSucc, hI, hLenNonMem ins hNL hNS, hpcL, Nat.add_assoc]
  have mkRegStep : ∀ (d : Fin r₀) (v : ℕ) (hPre : c₀.time + 1 ≤ T₀)
      (hPc : c_L.pc + 1 = basePC + ((p₀.take (c₀.pc + 1)).map instrLen).sum)
      (hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
        pure (.next { c₀ with pc := c₀.pc + 1, data := c₀.data.set d v, time := c₀.time + 1 }))
      (hEx : ∀ hTL : c_L.time + stepCost ≤ maxTime_L,
        ramExec (spec := W) w p maxTime_L c_L = ramExec (spec := W) w p maxTime_L
          { c_L with pc := c_L.pc + 1, data := c_L.data.set (fR (emb d)) v, time := c_L.time + 1 }),
      RelocCallStepGen G W emb w T₀ Q₀ Sp₀ ansBudget₀ bankBase bankSize maxTime_L
        basePC qCallPC exitPC (fun t => ((p₀.take t).map instrLen).sum) stepCost p₀ p post₀ fuel c₀ c_L :=
    fun d v _ hPc hSW hEx =>
      .detStep _ hSW (mkH _ hSW) rfl rfl fun hTL =>
        ⟨_, hEx hTL, hPc, (mkRegSet d v).1, (mkRegSet d v).2, hMem, fun _ _ => rfl,
          by dsimp only; omega, rfl, Finset.subset_union_left⟩
  have mkQHPre : ∀ ptr len,
      ramInstrPreCost w RAMMacros.none p₀[c₀.pc] c₀.data.regs = 1 + wordsFor w (c₀.data.regs len) →
      (c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ →
        ¬ Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) →
        ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure .fault) →
      c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ ∧ Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) :=
    fun ptr len hC hF => by
      have hT : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by
        by_contra hNP; apply hNotFault; unfold ramStepWithin; simp [hp₀_some, hC, hNP]
      exact ⟨by omega, by by_contra hNF; exact hNotFault (hF hT hNF)⟩
  have mkMemStep : ∀ (a : Fin r₀) (d' : RAMData r₀),
      ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
        pure (.next (RAMCfg.mk (c₀.pc + 1) d' (c₀.time + 1) c₀.queries (insert (c₀.data.regs a) c₀.touched))) →
      let c₀' := RAMCfg.mk (c₀.pc + 1) d' (c₀.time + 1) c₀.queries (insert (c₀.data.regs a) c₀.touched)
      ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel c₀' ∧
      c₀.data.regs a < bankSize := fun a d' hSW => by
    have hH' := mkH _ hSW
    exact ⟨hH', by cases fuel with | zero => exact False.elim hH' | succ _ => exact hH'.2.2.2.1 _ (Finset.mem_insert_self _ _)⟩
  cases hInstr : p₀[c₀.pc] with
  | const d v =>
      have hPre0 := mkPre1 (by rw [hInstr]; rfl)
      have hPc1 := hLen1 _ hInstr (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      rw [hInstr] at hBodyAt hp₀_some; dsimp only at hBodyAt; rw [hCompileConst] at hBodyAt
      have hpL : p[c_L.pc]? = some (.const (fR (emb d)) v) := hpcL ▸ hBodyAt 0 (by simp)
      have hFV : Fits w v := by by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, hNF]
      exact mkRegStep d v hPre0 hPc1 (by unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, hFV])
        fun hTL => exec_const c_L hpL hFV (by omega)
  | copy d s =>
      have hPre0 := mkPre1 (by rw [hInstr]; rfl)
      have hPc1 := hLen1 _ hInstr (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      rw [hInstr] at hBodyAt hp₀_some; dsimp only at hBodyAt; rw [hCompileCopy] at hBodyAt
      have hpL : p[c_L.pc]? = some (.copy (fR (emb d)) (fR (emb s))) := hpcL ▸ hBodyAt 0 (by simp)
      exact mkRegStep d (c₀.data.regs s) hPre0 hPc1 (by unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0])
        fun hTL => exec_copy c_L hpL (hRegs s) (by omega)
  | bin f d j₁ j₂ =>
      have hPre0 := mkPre1 (by rw [hInstr]; rfl)
      have hPc1 := hLen1 _ hInstr (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      rw [hInstr] at hBodyAt hp₀_some; dsimp only at hBodyAt; rw [hCompileBin] at hBodyAt
      have hpL : p[c_L.pc]? = some (.bin f (fR (emb d)) (fR (emb j₁)) (fR (emb j₂))) := hpcL ▸ hBodyAt 0 (by simp)
      let res := f.eval (c₀.data.regs j₁) (c₀.data.regs j₂)
      have hFR : Fits w res := by by_contra hNF; apply hNotFault; unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, res, hNF]
      exact mkRegStep d res hPre0 hPc1 (by unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0, res, hFR])
        fun hTL => exec_bin c_L hpL (by simp [RAMBinOp.eval, hRegs j₁, hRegs j₂]; rfl) hFR (by omega)
  | load d a =>
      have hPre0 := mkPre1 (by rw [hInstr]; rfl); rw [hInstr] at hBodyAt hp₀_some; dsimp only at hBodyAt
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
          pure (.next (RAMCfg.mk (c₀.pc + 1) (c₀.data.set d (c₀.data.mem (c₀.data.regs a))) (c₀.time + 1) c₀.queries (insert (c₀.data.regs a) c₀.touched))) := by
        unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0]
      obtain ⟨hH', hAddrLt⟩ := mkMemStep a _ hSW
      exact .detStep _ hSW hH' rfl rfl fun hTL => hLoadExec d a hInstr (by rwa [hpcL]) hAddrLt (by unfold Fits; omega) hTL
  | store a s =>
      have hPre0 := mkPre1 (by rw [hInstr]; rfl); rw [hInstr] at hBodyAt hp₀_some; dsimp only at hBodyAt
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
          pure (.next (RAMCfg.mk (c₀.pc + 1) ⟨c₀.data.regs, Function.update c₀.data.mem (c₀.data.regs a) (c₀.data.regs s)⟩ (c₀.time + 1) c₀.queries (insert (c₀.data.regs a) c₀.touched))) := by
        unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0]
      obtain ⟨hH', hAddrLt⟩ := mkMemStep a _ hSW
      exact .detStep _ hSW hH' rfl rfl fun hTL => hStoreExec a s hInstr (by rwa [hpcL]) hAddrLt (by unfold Fits; omega) hTL
  | jump t =>
      have hPre0 := mkPre1 (by rw [hInstr]; rfl)
      rw [hInstr] at hBodyAt hp₀_some; dsimp only at hBodyAt; rw [hCompileJump] at hBodyAt
      have hpL : p[c_L.pc]? = some (.jump (if t < p₀.length then basePC + ((p₀.take t).map instrLen).sum else faultPC)) := hpcL ▸ hBodyAt 0 (by simp)
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next { c₀ with pc := t, time := c₀.time + 1 }) := by
        unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPre0]
      have hH' := mkH _ hSW
      simp only [pc_lt_length_of_ramRunHaltsAt G hH', ↓reduceIte] at hpL
      exact .detStep _ hSW hH' rfl rfl fun hTL =>
        ⟨{ c_L with pc := basePC + ((p₀.take t).map instrLen).sum, time := c_L.time + 1 },
          exec_jump c_L hpL (by omega), rfl, hRegs, fun _ _ _ => rfl, hMem, fun _ _ => rfl, by dsimp only; omega, rfl, Finset.subset_union_left⟩
  | branch cnd t =>
      have hPre0 := mkPre1 (by rw [hInstr]; rfl)
      have hPc1 := hLen1 _ hInstr (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      rw [hInstr] at hBodyAt hp₀_some; dsimp only at hBodyAt; rw [hCompileBranch] at hBodyAt
      have hpL : p[c_L.pc]? = some (.branch (mapCond (fun i => fR (emb i)) cnd) (if t < p₀.length then basePC + ((p₀.take t).map instrLen).sum else faultPC)) := hpcL ▸ hBodyAt 0 (by simp)
      let bVal := evalCondC cnd c₀.data.regs; let nextPC₀ := if bVal then t else c₀.pc + 1
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.next { c₀ with pc := nextPC₀, time := c₀.time + 1 }) := by
        unfold ramStepWithin ramStep; cases cnd <;> simp [hp₀_some, ramInstrPreCost, hPre0, bVal, evalCondC, nextPC₀]
      have hH' := mkH _ hSW; have hNextLt := pc_lt_length_of_ramRunHaltsAt G hH'
      refine .detStep _ hSW hH' rfl rfl fun hTL =>
        ⟨{ c_L with pc := basePC + ((p₀.take nextPC₀).map instrLen).sum, time := c_L.time + 1 },
          ramExec_det_next hpL (by simp [ramInstrPreCost]; omega) ?_ (by dsimp; omega),
          rfl, hRegs, fun _ _ _ => rfl, hMem, fun _ _ => rfl, by dsimp; omega, rfl, Finset.subset_union_left⟩
      cases cnd with
      | eq i j | lt i j =>
          unfold ramStep; rw [hpL]; dsimp only [mapCond]; simp only [hRegs i, hRegs j]
          change pure (RAMStep.next { c_L with pc := if bVal then _ else c_L.pc + 1, time := c_L.time + 1 }) = _
          cases hb : bVal
          · simp only [nextPC₀, hb, Bool.false_eq_true, ↓reduceIte, hPc1]
          · simp [nextPC₀, hb, show t < p₀.length by simpa [nextPC₀, hb] using hNextLt]
  | rand d s =>
      have hPre0 := mkPre1 (by rw [hInstr]; rfl)
      have hPc1 := hLen1 _ hInstr (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      rw [hInstr] at hBodyAt hp₀_some; dsimp only at hBodyAt; rw [hCompileRand] at hBodyAt
      have hpL : p[c_L.pc]? = some (.rand (fR (emb d)) (fR (emb s))) := hpcL ▸ hBodyAt 0 (by simp)
      let c₀_next : Fin (c₀.data.regs s + 1) → RAMCfg r₀ := fun v => { c₀ with pc := c₀.pc + 1, data := c₀.data.set d v.val, time := c₀.time + 1 }
      have hRandEq : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
          ((OracleSpec.query (spec := unifSpec + G) (.inl (c₀.data.regs s)) : OracleComp (unifSpec + G) _) >>=
            fun v => if Fits w v.val then pure (.next (c₀_next v)) else pure .fault) := by
        unfold ramStepWithin ramStep; simp only [hp₀_some, ramInstrPreCost, hPre0, ↓reduceIte, bind_assoc]
        exact OracleComp.bind_congr_of_forall_mem_support _ fun v _ => by by_cases hF : Fits w v.val <;> simp [hF, hPre0, c₀_next]
      have hFitV : ∀ v : Fin (c₀.data.regs s + 1), Fits w v.val := fun v => by
        by_contra hNF; apply hStep .fault; rw [hRandEq]
        exact mem_supportAnsAt_inl_c _ _ v (by simp only [hNF, ↓reduceIte]; exact mem_supportAnsAt_pure_c ansBudget₀ RAMStep.fault)
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
          ((OracleSpec.query (spec := unifSpec + G) (.inl (c₀.data.regs s)) : OracleComp (unifSpec + G) _) >>= fun v => pure (.next (c₀_next v))) := by
        rw [hRandEq]; exact OracleComp.bind_congr_of_forall_mem_support _ fun v _ => by simp [hFitV v]
      have hHV : ∀ v, ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun x => ∀ a ∈ x, a < bankSize) post₀ fuel (c₀_next v) :=
        fun v => hStep (.next (c₀_next v)) (hSW ▸ mem_supportAnsAt_inl_c _ _ v (mem_supportAnsAt_pure_c ansBudget₀ _))
      refine .randStep d s c₀_next hp₀_some hPre0 hSW hHV (fun _ => ⟨rfl, rfl, rfl⟩) fun hTL =>
        ⟨fun v => RAMCfg.mk (basePC + ((p₀.take (c₀.pc + 1)).map instrLen).sum) (c_L.data.set (fR (emb d)) v.val) (c_L.time + 1) c_L.queries c_L.touched,
          ?_, fun v => ⟨rfl, (mkRegSet d v.val).1, fun rg hrg => by simp [RAMData.set, Function.update_of_ne (hrg d)], rfl, rfl, rfl, rfl⟩⟩
      rw [ramExec_step w p maxTime_L c_L (by omega)]; unfold ramStepWithin ramStep
      simp only [hpL, ramInstrPreCost, hTL, ↓reduceIte, bind_assoc]; rw [hRegs s]
      exact OracleComp.bind_congr_of_forall_mem_support _ fun v _ => by simp only [hFitV v, ↓reduceIte, pure_bind, hTL, hPc1]
  | «macro» _ _ _ _ _ =>
      rw [hInstr] at hp₀_some; exfalso; apply hNotFault; unfold ramStepWithin ramStep; rw [hp₀_some]; dsimp only; split_ifs <;> simp [RAMMacros.none]
  | query ptr len outR outLen =>
      obtain ⟨hPreT, hFitQ⟩ := mkQHPre ptr len (by rw [hInstr]; rfl) (fun hT hNF => by
        rw [hInstr] at hp₀_some; unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hT, hNF])
      rw [hInstr] at hBodyAt hp₀_some; dsimp only at hBodyAt; obtain ⟨k, hk, hOutJump, hSiteEq⟩ := hBodyAt
      unfold ramQueryPreOK at hPreQ; rw [hp₀_some] at hPreQ; obtain ⟨hQA, _, hMemPre⟩ := hPreQ
      have hIco : ∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize :=
        fun x hx => hMemPre x (Finset.mem_union_right _ hx)
      have hPreT' : c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ := by omega
      rcases hDec : BitCodec.decode (α := G.Domain) (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) with _ | ⟨gq, rem⟩
      · exfalso; apply hNotFault; unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hPreT', hFitQ, hDec]
      · refine .querySite ptr len outR outLen k gq rem hp₀_some ⟨hk, hSiteEq⟩ hQA hPreT hFitQ hIco hDec ?_ ?_
        · intro ans hShort
          let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'); let ws := packBits w bits
          let mkCN : G.Range gq → RAMCfg r₀ := fun a =>
            let b := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'); let wL := packBits w b
            { pc := c₀.pc + 1, data := ⟨Function.update c₀.data.regs outLen b.length, writeWords c₀.data.mem (c₀.data.regs outR) wL⟩,
              time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + wL.length, queries := c₀.queries + 1,
              touched := c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                Finset.Ico (c₀.data.regs outR) (c₀.data.regs outR + wL.length) }
          let kAns : G.Range gq → OracleComp (unifSpec + G) (RAMStep r₀) := fun a =>
            let b := BitCodec.encode (⟨gq, a⟩ : Σ q', G.Range q'); let wL := packBits w b
            if Fits w b.length ∧ Fits w (c₀.data.regs outR + wL.length) then if (mkCN a).time ≤ T₀ then pure (.next (mkCN a)) else pure .fault else pure .fault
          have hQSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ =
              ((OracleSpec.query (spec := unifSpec + G) (.inr gq) : OracleComp (unifSpec + G) _) >>= kAns) := by
            unfold ramStepWithin ramStep; simp only [hp₀_some, ramInstrPreCost, hPreT', ↓reduceIte, hFitQ, hDec, bind_assoc]
            exact OracleComp.bind_congr_of_forall_mem_support _ fun a _ => by
              dsimp only [kAns, mkCN]; simp only [Nat.add_assoc, Finset.union_assoc]; split_ifs <;> simp <;> omega
          have hFitBoth : Fits w bits.length ∧ Fits w (c₀.data.regs outR + ws.length) := by
            by_contra hNFO; apply hStep .fault; rw [hQSW]
            exact mem_supportAnsAt_inr_c gq kAns ans hShort (by dsimp only [kAns]; rw [ite_eq_right_iff.2 fun h => absurd h hNFO]; exact mem_supportAnsAt_pure_c ansBudget₀ _)
          have hTimeOut : c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ := by
            by_contra hNTO; apply hStep .fault; rw [hQSW]
            exact mem_supportAnsAt_inr_c gq kAns ans hShort (by
              have hkF : kAns ans = pure .fault := by dsimp only [kAns, mkCN]; rw [ite_eq_left_iff.2 fun h => absurd hFitBoth h]; exact ite_eq_right_iff.2 fun h => absurd h hNTO
              rw [hkF]; exact mem_supportAnsAt_pure_c ansBudget₀ _)
          have hHAns : ramRunHaltsAt G w p₀ T₀ Q₀ Sp₀ ansBudget₀ (fun s => ∀ x ∈ s, x < bankSize) post₀ fuel (mkCN ans) := by
            apply hStep (.next (mkCN ans)); rw [hQSW]; refine mem_supportAnsAt_inr_c gq kAns ans hShort ?_
            have hkN : kAns ans = pure (.next (mkCN ans)) := by dsimp only [kAns, mkCN]; rw [ite_eq_left_iff.2 fun h => absurd hFitBoth h]; exact ite_eq_left_iff.2 fun h => absurd hTimeOut h
            rw [hkN]; exact mem_supportAnsAt_pure_c ansBudget₀ _
          exact ⟨hFitBoth.1, hFitBoth.2, hTimeOut,
            fun x hx => by cases fuel with | zero => exact False.elim hHAns | succ _ => exact hHAns.2.2.2.1 x (Finset.mem_union_right _ hx), hHAns⟩
        · intro hFitK hTL
          have hStubK := compileCallQStubsAux_progAt (r_A := r_A) emb bankBase bankSize qCallPC qStubsBase 0 (advQuerySitesAux 0 p₀) hPQStubs k hk
          simp only [Nat.zero_add, hSiteEq] at hStubK
          obtain ⟨hPtrLt0, hAPHi0⟩ := callStub_ptrRange (bankBase := bankBase) hw hIco
          obtain ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hAL, hAP, hAO, hRI, hFr⟩ :=
            exec_callQStub (spec := W) emb bankBase bankSize qStubsBase qCallPC k
              (basePC + ((p₀.take c₀.pc).map instrLen).sum) c₀.pc ptr len outR outLen
              hFitAll hBankFit hBankSzFit hFitK hOutJump hStubK c_L hpcL hZero (by rw [hRegs len, hRegs ptr]; exact hPtrLt0) hTL
          rw [hRegs len] at hAL hAP; rw [hRegs ptr] at hAP; rw [hRegs outR] at hAO
          exact ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hAL, by rw [hAP]; split_ifs <;> omega,
            by rw [hAP, hAL]; exact hAPHi0, by rw [hmem', hAP, hAL]; exact unpackWords_bank_eq hMem hIco, hAO, hRI, hFr⟩
  | halt ptr len =>
      obtain ⟨hPreT, hFitH⟩ := mkQHPre ptr len (by rw [hInstr]; rfl) (fun hT hNF => by
        rw [hInstr] at hp₀_some; unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, hT, hNF])
      rw [hInstr] at hBodyAt hp₀_some; dsimp only at hBodyAt; obtain ⟨m, hm, hOutJump, hSiteEq⟩ := hBodyAt
      let outBits := unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)
      let c₀' : RAMCfg r₀ := RAMCfg.mk c₀.pc c₀.data (c₀.time + 1 + wordsFor w (c₀.data.regs len)) c₀.queries
        (c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)))
      have hSW : ramStepWithin (spec := G) w RAMMacros.none T₀ p₀ c₀ = pure (.halt outBits c₀') := by
        unfold ramStepWithin ramStep; simp [hp₀_some, ramInstrPreCost, show c₀.time + (1 + wordsFor w (c₀.data.regs len)) ≤ T₀ by omega, hPreT, hFitH, outBits, c₀']
      have hPostAll := hStep (.halt outBits c₀') (hSW ▸ mem_supportAnsAt_pure_c ansBudget₀ _)
      have hIco : ∀ x ∈ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)), x < bankSize :=
        fun x hx => hPostAll.2.2.2.1 x (Finset.mem_union_right _ hx)
      refine .haltSite ptr len outBits c₀' hp₀_some hSW rfl hPreT hFitH hIco hPostAll.2.2.2.2 fun hTL => ?_
      have hStubM := compileCallHStubsAux_progAt (r_A := r_A) emb bankBase exitPC hStubsBase (advHaltSitesAux 0 p₀) hPHStubs m hm
      rw [hSiteEq] at hStubM; obtain ⟨hPtrLt0, hAPHi0⟩ := callStub_ptrRange (bankBase := bankBase) hw hIco
      obtain ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hAL, hAP, hFr⟩ :=
        exec_callHStub (spec := W) emb bankBase hStubsBase exitPC m
          (basePC + ((p₀.take c₀.pc).map instrLen).sum) c₀.pc ptr len
          hBankFit hOutJump hStubM c_L hpcL hZero (by rw [hRegs len, hRegs ptr]; intro hne; have := hPtrLt0 hne; unfold Fits; omega) hTL
      rw [hRegs len] at hAL hAP; rw [hRegs ptr] at hAP
      exact ⟨c_L', hEx, hpc', hmem', hq', htc', ht', hAL, by rw [hAP]; split_ifs <;> omega,
        by rw [hAP, hAL]; exact hAPHi0, by rw [hmem', hAP, hAL]; exact unpackWords_bank_eq hMem hIco, hFr⟩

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
  have hInjFR : Function.Injective (fun i : Fin r₀ => fR (r_A := r_A) (emb i)) := fR_injective.comp hInj
  have hpc_lt : c₀.pc < p₀.length := pc_lt_length_of_ramRunHaltsAt G hHalts
  obtain ⟨hP012, _⟩ := ProgAt.split_append hProg
  obtain ⟨hP01, hPHStubs0⟩ := ProgAt.split_append hP012
  obtain ⟨hPBody, hPQStubs0⟩ := ProgAt.split_append hP01
  let qStubsBase := basePC + (p₀.map callInstrLen).sum + 1
  let hStubsBase := qStubsBase + 11 * (advQuerySitesAux 0 p₀).length
  have hPQStubs : ProgAt p qStubsBase (compileCallQStubsAux (r_A := r_A) emb bankBase bankSize qCallPC qStubsBase 0 (advQuerySitesAux 0 p₀)) := by
    have hOffQ : basePC + ((p₀.map callInstrLen).sum + 1) = qStubsBase := by dsimp [qStubsBase]; omega
    simpa [hOffQ] using hPQStubs0
  have hPHStubs : ProgAt p hStubsBase (compileCallHStubsAux (r_A := r_A) emb bankBase exitPC hStubsBase (advHaltSitesAux 0 p₀)) := by
    have hOffH : basePC + (((p₀.map callInstrLen).sum + 1) + 11 * (advQuerySitesAux 0 p₀).length) = hStubsBase := by dsimp [hStubsBase, qStubsBase]; omega
    simpa [hOffH] using hPHStubs0
  have hCallSucc := callOff_succ p₀ hpc_lt
  refine relocCall_step_classify_gen G W emb hInj callInstrLen 3 (by decide)
    (compileCallInstr (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase faultPC p₀)
    hw hFitAll hBankFit hBankSzFit hHalts
    (fun ins hNL hNS => by cases ins <;> first | rfl | exact absurd rfl (hNL _ _) | exact absurd rfl (hNS _ _))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (by simpa [Nat.zero_add] using compileCallBodyAux_progAt (r_A := r_A) emb bankBase basePC qStubsBase hStubsBase faultPC p₀ basePC 0 0 0 p₀ hPBody c₀.pc hpc_lt)
    hPQStubs hPHStubs hpcL hZero hRegs hMem ?_ ?_
  · intro d a hI hPL hAddrLt hFitAddr hTL
    let bL : RAMProgram (linkRegs r_R r_A) := [.const regTmp1 bankBase, .bin .add regTmp1 (fR (emb a)) regTmp1, .load (fR (emb d)) regTmp1]
    have hsL := ramExec_straight (spec := W) (w := w) (maxTime := maxTime_L) (is := bL) hPL rfl
      ⟨hBankFit, by tc_upd; rw [hRegs a, Nat.add_comm]; exact hFitAddr, trivial⟩ (by dsimp [bL]; omega)
    refine ⟨_, hsL, by rw [hI] at hCallSucc; dsimp [callOff, callInstrLen, bL] at hCallSucc hpcL ⊢; omega,
      fun i => by
        dsimp [bL]; tc_upd; rw [hRegs a, Nat.add_comm, hMem _ hAddrLt]
        by_cases hi : i = d
        · subst hi; simp [Function.update_self]
        · rw [Function.update_of_ne (hInjFR.ne hi), Function.update_of_ne hi]; tc_upd; exact hRegs i,
      fun rg hnT1 hrg => straightData_regs_of_not_mem bL c_L.data rg (by dsimp [bL, AutoLinkNativeRamExec.straightWrittenRegs]; simp [hnT1, hrg d]),
      hMem, fun _ _ => rfl, by dsimp [bL]; omega, rfl,
      fun x hx => by
        dsimp [bL] at hx; tc_upd_at hx; rw [hRegs a, Nat.add_comm] at hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        · exact Finset.mem_union_left _ hx⟩
  · intro a s hI hPS hAddrLt hFitAddr hTL
    let bS : RAMProgram (linkRegs r_R r_A) := [.const regTmp1 bankBase, .bin .add regTmp1 (fR (emb a)) regTmp1, .store regTmp1 (fR (emb s))]
    have hsS := ramExec_straight (spec := W) (w := w) (maxTime := maxTime_L) (is := bS) hPS rfl
      ⟨hBankFit, by tc_upd; rw [hRegs a, Nat.add_comm]; exact hFitAddr, trivial⟩ (by dsimp [bS]; omega)
    refine ⟨_, hsS, by rw [hI] at hCallSucc; dsimp [callOff, callInstrLen, bS] at hCallSucc hpcL ⊢; omega,
      fun i => (straightData_regs_of_not_mem bS c_L.data _ (by dsimp [bS, AutoLinkNativeRamExec.straightWrittenRegs]; ram_not_mem)).trans (hRegs i),
      fun rg hnT1 _ => straightData_regs_of_not_mem bS c_L.data rg (by dsimp [bS, AutoLinkNativeRamExec.straightWrittenRegs]; simp [hnT1]),
      fun x hx => by
        dsimp [bS]; tc_upd; rw [hRegs a, hRegs s, Nat.add_comm]
        by_cases hxa : x = c₀.data.regs a
        · subst hxa; simp
        · rw [Function.update_of_ne (by omega : bankBase + x ≠ bankBase + c₀.data.regs a), Function.update_of_ne hxa, hMem x hx],
      fun x hx => by dsimp [bS]; tc_upd; rw [hRegs a, Nat.add_comm]; exact Function.update_of_ne (by omega) _ _,
      by dsimp [bS]; omega, rfl,
      fun x hx => by
        dsimp [bS] at hx; tc_upd_at hx; rw [hRegs a, Nat.add_comm] at hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
        · exact Finset.mem_union_left _ hx⟩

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
    have ho' : o ∈ support (simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p T c₀)) := by
      dsimp only [NativePhaseReloc.supportAnsAt] at ho; rwa [ramRunWithin_eq_ramExec w p T T c₀ (by omega)] at ho
    obtain ⟨_, -, out, c_end, y', rem, rfl, ht, hq, hAd, hDec, -⟩ := CoupPure.forall_support_left hCoup o ho'
    exact ⟨out, c_end, rfl, ht, hq, le_trans (Finset.card_le_card fun a ha => Finset.mem_range.2 (hAd a ha)) (by simp), ⟨y', rem, hDec⟩, trivial⟩
  · unfold eqOnAnsAt evalOracleRAM; rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only
    let dec : Option (List Bool × RAMCfg r) → Out := fun o => match o with | some (out, _) => decodeOrDefault dOut out | none => dOut
    have hL : simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p T c₀ >>= fun o =>
        match o with | some (out, _) => (match BitCodec.decode (α := Out) out with | some (y, _) => pure y | none => pure dOut) | none => pure dOut) =
        dec <$> simulateQ (restrictAnsAt (spec := spec) ansBudget) (ramExec (spec := spec) w p T c₀) := by
      rw [simulateQ_bind, map_eq_bind_pure_comp]
      exact bind_congr fun o => by cases o with | none => simp [dec] | some oc => dsimp only [Function.comp, dec, decodeOrDefault]; cases BitCodec.decode (α := Out) oc.1 <;> simp
    exact hL.trans (CoupPure.eq (by simpa only [id_map] using (CoupPure.map (Rel' := Eq) dec id hCoup
      fun o y ⟨out, _, _, _, hO, _, _, _, hDec, hY⟩ => by subst hO hY; simp [dec, decodeOrDefault, hDec])))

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

theorem compileCallBodyAux_progAllowed_gen {r₀ r_R r_A : ℕ}
    {regOK : Fin (linkRegs r_R r_A) → Bool} {tgtOK : ℕ → Prop}
    (compileInstr : ℕ → ℕ → RAMInstr r₀ → RAMProgram (linkRegs r_R r_A))
    (compileBody : ℕ → ℕ → List (RAMInstr r₀) → RAMProgram (linkRegs r_R r_A))
    (faultPC : ℕ)
    (hNil : ∀ q h, compileBody q h [] = [.jump faultPC])
    (hCons : ∀ q h ins rest, compileBody q h (ins :: rest) =
      compileInstr q h ins ++
        compileBody (match ins with | .query _ _ _ _ => q + 1 | _ => q)
          (match ins with | .halt _ _ => h + 1 | _ => h) rest)
    (hFault : tgtOK faultPC)
    (hInstr : ∀ q h ins, ProgAllowed regOK tgtOK (compileInstr q h ins)) :
    ∀ (qIdx hIdx : ℕ) (rem : RAMProgram r₀), ProgAllowed regOK tgtOK (compileBody qIdx hIdx rem)
  | qIdx, hIdx, [] => by rw [hNil]; simp [InstrAllowed, hFault]
  | qIdx, hIdx, instr :: rest => by
      rw [hCons]
      exact progAllowed_append (hInstr qIdx hIdx instr)
        (compileCallBodyAux_progAllowed_gen compileInstr compileBody faultPC hNil hCons hFault hInstr _ _ rest)

theorem compileCallQStubsAux_progAllowed {r₀ r_R r_A : ℕ}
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

theorem compileCallHStubsAux_progAllowed {r₀ r_R r_A : ℕ}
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
  have hEmb : ∀ i, (!isProtectedCapReg (fR (r_A := r_A) (emb i))) = true := fun _ => by simp [not_isProtectedCapReg_fR]
  dsimp only [relocCallUnit]
  refine progAllowed_append (progAllowed_append (progAllowed_append ?_ ?_) ?_) ?_
  · let qB := basePC + (p₀.map callInstrLen).sum + 1
    let hB := qB + 11 * (advQuerySitesAux 0 p₀).length
    refine compileCallBodyAux_progAllowed_gen (regOK := fun rg => !isProtectedCapReg rg)
      (compileCallInstr (r_A := r_A) emb bankBase basePC qB hB faultPC p₀)
      (compileCallBodyAux (r_A := r_A) emb bankBase basePC qB hB faultPC p₀)
      faultPC (fun _ _ => rfl) (fun _ _ _ _ => rfl) hFault (fun q h ins => ?_) 0 0 p₀
    cases ins with
    | const d _ | copy d _ | bin _ d _ _ | rand d _ => simp [compileCallInstr, InstrAllowed, hEmb d]
    | load d _ => simp [compileCallInstr, InstrAllowed, hEmb d, show (!isProtectedCapReg (regTmp1 (r_R := r_R) (r_A := r_A))) = true from rfl]
    | store _ _ => simp [compileCallInstr, InstrAllowed, show (!isProtectedCapReg (regTmp1 (r_R := r_R) (r_A := r_A))) = true from rfl]
    | «macro» _ _ _ _ _ => simp [compileCallInstr, InstrAllowed, hFault]
    | jump t | branch _ t =>
        have hT : tgtOK (if t < p₀.length then basePC + callOff p₀ t else faultPC) := by split_ifs <;> [exact hGe _ (by omega); exact hFault]
        simp [compileCallInstr, InstrAllowed, hT]
    | query _ _ _ _ => simp [compileCallInstr, InstrAllowed, hGe (qB + 11 * q) (by dsimp [qB]; omega)]
    | halt _ _ => simp [compileCallInstr, InstrAllowed, hGe (hB + 5 * h) (by dsimp [hB, qB]; omega)]
  · exact compileCallQStubsAux_progAllowed (regOK := fun rg => !isProtectedCapReg rg)
      emb bankBase bankSize qCallPC rfl rfl rfl rfl rfl hQCall _ 0 _ fun t ht => hGe t (by omega)
  · exact compileCallHStubsAux_progAllowed (regOK := fun rg => !isProtectedCapReg rg)
      emb bankBase exitPC rfl rfl hExit _ _ fun t ht => hGe t (by omega)
  · refine binTreeAux_progAllowed (regOK := fun rg => !isProtectedCapReg rg)
      regRetIdx regTmp1 regOutLen rfl _ 0 _ _ ?_ fun t ht => hGe t (by omega)
    intro x hx; dsimp only [callDispLeaves] at hx
    obtain ⟨⟨_, _, _, _, outLen⟩, _, rfl⟩ := List.mem_map.1 hx
    exact ⟨hEmb outLen, hGe _ (by dsimp only; omega)⟩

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
  let pre5 : RAMProgram (linkRegs r_R r_A) :=
    [ .const regStage ctxPtr, .const regALen ctxLen, .bin .add regTmp1 regALen regOutLen,
      .store regBank regTmp1, .bin .add regAOut regBank regOne ]
  have hsPre := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := pre5) hPre hpc
    ⟨hFitCPtr, hFitCLen, by tc_upd; exact hFitTotLen, by tc_upd; rw [hOne]; exact (by unfold Fits at hFitBank ⊢; omega : Fits w (c.data.regs regBank + 1)), trivial⟩ (by dsimp [pre5]; omega)
  let c₅ : RAMCfg (linkRegs r_R r_A) := ⟨basePC + 5, straightData pre5 c.data, c.time + 5, c.queries, insert (c.data.regs regBank) c.touched⟩
  have hTc5 : straightTouched pre5 c.data c.touched = insert (c.data.regs regBank) c.touched := by dsimp [pre5]; tc_upd
  have hsPre' : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₅ := by rw [hsPre, hTc5]; rfl
  have hFr5 : ∀ rg, rg ∉ ([regStage, regALen, regTmp1, regAOut] : List _) → c₅.data.regs rg = c.data.regs rg :=
    straight_fr pre5 c.data (by simp [pre5, AutoLinkNativeRamExec.straightWrittenRegs])
  have hStg5 : c₅.data.regs regStage = ctxPtr := by dsimp [c₅, pre5]; tc_upd
  have hAL5 : c₅.data.regs regALen = ctxLen := by dsimp [c₅, pre5]; tc_upd
  have hAO5 : c₅.data.regs regAOut = c.data.regs regBank + 1 := by dsimp [c₅, pre5]; tc_upd; rw [hOne]
  have hOP5 : c₅.data.regs regOutPtr = c.data.regs regOutPtr := hFr5 regOutPtr (by ram_not_mem)
  have hOL5 : c₅.data.regs regOutLen = c.data.regs regOutLen := hFr5 regOutLen (by ram_not_mem)
  have hMem5 : c₅.data.mem = Function.update c.data.mem (c.data.regs regBank) (ctxLen + c.data.regs regOutLen) := by dsimp [c₅, pre5]; tc_upd
  have hUnpC : unpackWords w c₅.data.mem ctxPtr ctxLen = unpackWords w c.data.mem ctxPtr ctxLen :=
    unpackWords_congr w ctxPtr ctxLen fun j hj => by rw [hMem5]; exact Function.update_of_ne (by rcases hDisjC with h | h <;> omega) _ _
  have hUnpS : unpackWords w c₅.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) = unpackWords w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen) :=
    unpackWords_congr w (c.data.regs regOutPtr) (c.data.regs regOutLen) fun j hj => by
      have := wordsFor_mono w (Nat.le_add_right ctxLen (c.data.regs regOutLen))
      rw [hMem5]; exact Function.update_of_ne (by rcases hDisjS with h | h <;> omega) _ _
  obtain ⟨c', hc', hpc', _, hmem', hq', htc', ht', hrg'⟩ :=
    concatPackToACode_exec (spec := spec) (w := w) (maxTime := maxTime) hw (by simpa using hCat) c₅ rfl
      ((hFr5 regZero (by ram_not_mem)).trans hZero) ((hFr5 regOne (by ram_not_mem)).trans hOne) ((hFr5 regW (by ram_not_mem)).trans hW)
      (by rw [hStg5, hAL5, hAO5]; rcases hDisjC with h | h <;> [left; right] <;> omega)
      (by rw [hOP5, hOL5, hAO5, hAL5]; rcases hDisjS with h | h <;> [left; right] <;> omega)
      (by rw [hAL5]; exact hFitCLen) (by rw [hStg5, hAL5]; exact hFitCAddr) (by rw [hOL5]; exact hFitSLen)
      (by rw [hOP5, hOL5]; exact hFitSAddr) (by rw [hAL5, hOL5]; exact hFitTotLen)
      (by rw [hAO5, hAL5, hOL5]; simpa [Nat.add_assoc] using hFitBank) (by rw [hAL5, hOL5]; dsimp [c₅]; omega)
  dsimp only
  have hLenAll : (unpackWords w c.data.mem ctxPtr ctxLen ++ unpackWords w c.data.mem (c.data.regs regOutPtr) (c.data.regs regOutLen)).length =
      ctxLen + c.data.regs regOutLen := by rw [List.length_append, unpackWords_length hw, unpackWords_length hw]
  refine ⟨c', hsPre'.trans hc', by omega,
    by rw [hmem', hStg5, hAL5, hOP5, hOL5, hAO5, hUnpC, hUnpS, hMem5, ← hLenAll, ← writeWords_cons],
    hq', by rw [hStg5, hAL5, hOP5, hOL5, hAO5] at htc'; simpa [c₅, Finset.union_assoc] using htc',
    by rw [hAL5, hOL5] at ht'; dsimp [c₅] at ht'; omega, fr_comp hrg' hFr5 (by simp) (by simp)⟩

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
          (packBits w bits).length :=
  queryDispatch_exec_capped hw hNotU hCls (sysReg_ne (by decide)) (sysReg_ne (by decide))
    (capReg_ne_sys clsL (by decide) (by decide) (by decide) (by decide)).symm
    (capReg_ne_sys clsL (by decide) (by decide) (by decide) (by decide))
    hProg c hpc hZero hOne (by rw [Nat.min_self]; unfold Fits at hLenFit; change c.data.regs regALen ≤ 2 ^ w - 1; omega)
    hCapPos hCapFit hInFit hMemW0 hTag hDec hAnsFit hPreTime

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
  obtain ⟨hP012, hPPost0⟩ := ProgAt.split_append (show ProgAt p 0 p from fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi])
  obtain ⟨hP01, hPDisp0⟩ := ProgAt.split_append hP012
  obtain ⟨hPBoot, hPPre0⟩ := ProgAt.split_append hP01
  have hPPre : ProgAt p 6 preBody := by simpa using hPPre0
  have hPDisp : ProgAt p dPC (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC dPC) := by
    simpa [show 0 + (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 0 0 ++ preBody).length = dPC by simp [dPC]] using hPDisp0
  have hPPost : ProgAt p (dPC + queryDispatchLen mode) postBody :=
    (show 0 + (constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC dPC).length = dPC + queryDispatchLen mode by simp [dPC, queryDispatchCode_length]; omega) ▸ hPPost0
  have hLenP : p.length = dPC + queryDispatchLen mode + postBody.length := by simp [p, dPC, queryDispatchCode_length]; omega
  refine ⟨by decide, fun pc hpc _ _ _ _ hp => by
      have hAt := hPBoot pc (by simp; exact hpc); rw [Nat.zero_add] at hAt
      rcases pc with _ | _ | _ | _ | _ | _ | _ <;> first | omega | (simp [constBootHeader] at hAt; rw [hp] at hAt; cases hAt),
    fun hpc hst => boot_step_pc_const hPBoot hpc hst,
    fun blk hm => by simp only [List.mem_singleton] at hm; subst hm; dsimp [dPC]; omega,
    by simp, fun blk hm => by
      simp only [List.mem_singleton] at hm; subst hm
      refine ⟨hPDisp, rfl, sysReg_ne (by decide), sysReg_ne (by decide), rfl, ?_⟩
      simp only [List.map_cons, List.map_nil, ValidCapTarget, List.mem_singleton]
      exact ⟨by omega, fun d hd => by subst hd; omega⟩,
    fun pc hpc hge hOut => by
      have hNotIn : ¬ (dPC ≤ pc ∧ pc < dPC + queryDispatchLen mode) := hOut dPC (by simp)
      apply capInertInstr_of_instrAllowed
      by_cases hlt : pc < dPC
      · exact ProgAt.instrAllowed_of_range hPPre hPreAllow hpc hge (by dsimp [dPC] at hlt; exact hlt)
      · exact ProgAt.instrAllowed_of_range hPPost hPostAllow hpc (by omega) (by omega)⟩

private theorem isQueryBoundP_congr_pred {ι : Type} {spec : OracleSpec ι} {α : Type}
    (oa : OracleComp spec α) {P₁ P₂ : spec.Domain → Prop} [d₁ : DecidablePred P₁]
    [d₂ : DecidablePred P₂] (hP : P₁ = P₂) {n : ℕ}
    (h : IsQueryBoundP oa P₁ n) : IsQueryBoundP oa P₂ n := by
  subst hP; have hd : d₁ = d₂ := Subsingleton.elim _ _; subst hd; exact h

private theorem singleHub_isQueryBoundP_gen {ι : Type} (spec : OracleSpec ι)
    {In Out : Type} [BitCodec In] [BitCodec Out]
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A : ℕ} {w cap0 cap1 abortPC T : ℕ} (mode : CapMode)
    (clsPred : Fin 4 → spec.Domain → Bool) (cls : Fin 4) (hCls : cls.val < modeNumClasses mode)
    (hMode : ModeSpec mode spec w clsPred)
    {preBody postBody : RAMProgram (linkRegs r_R r_A)}
    (hAbortGe : 6 + preBody.length + queryDispatchLen mode ≤ abortPC)
    (hPreAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length]) preBody)
    (hPostAllow : ProgAllowed (fun rg => !isProtectedCapReg rg)
      (ValidCapTarget 6 (queryDispatchLen mode) [6 + preBody.length]) postBody)
    {P : (unifSpec + spec).Domain → Prop} [DecidablePred P]
    (hPred : (fun t : (unifSpec + spec).Domain => liftPred (clsPred cls) t = true) = P)
    (dOut : Out) (x : In) :
    let dPC := 6 + preBody.length
    let p := constBootHeader (r_R := r_R) (r_A := r_A) w cap0 cap1 0 0 ++ preBody ++
      queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC dPC ++ postBody
    IsQueryBoundP (evalOracleRAM (spec := spec) w RAMMacros.none p dOut T x) P (![cap0, cap1, 0, 0] cls) := by
  intro dPC p
  have hPBoot : ProgAt p 0 (constBootHeader w cap0 cap1 0 0) := by
    have hAll : ProgAt p 0 p := fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi]
    exact (ProgAt.split_append (ProgAt.split_append (ProgAt.split_append hAll).1).1).1
  let caps : Fin 4 → ℕ := ![cap0, cap1, 0, 0]
  have hCap : WellFormedCapProg spec w (2 ^ w - 1) T mode p 6
      [(dPC, regALen, regOutLen, abortPC)] clsPred cls (caps cls) (ConstBootInv cls (caps cls)) :=
    { wf_dispatch := wellFormedDispatchProg_singleHub w cap0 cap1 abortPC mode preBody postBody hAbortGe hPreAllow hPostAllow
      boot_ok := bootPrefixOK_const spec w T p caps cls hPBoot
      mode_ok := hMode, cls_lt := hCls }
  exact isQueryBoundP_congr_pred _ hPred (isQueryBoundP_evalOracleRAM_of_wellFormed hCap dOut x)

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
      (fun q => q.isRight = true) cap0 :=
  singleHub_isQueryBoundP_gen spec .one clsPredOne 0 (by decide) (modeSpec_one spec hw)
    hAbortGe hPreAllow hPostAllow (funext fun q => by cases q <;> rfl) dOut x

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
      (fun q => q matches .inr (.inl _)) cap0 :=
  singleHub_isQueryBoundP_gen (S₀ + S₁) .twoSum clsPredTwoSum 0 (by decide) (modeSpec_twoSum S₀ S₁ hw)
    hAbortGe hPreAllow hPostAllow (funext fun q => by rcases q with _ | (_ | _) <;> rfl) dOut x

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
      (fun q => q matches .inr (.inr _)) cap1 :=
  singleHub_isQueryBoundP_gen (S₀ + S₁) .twoSum clsPredTwoSum 1 (by decide) (modeSpec_twoSum S₀ S₁ hw)
    hAbortGe hPreAllow hPostAllow (funext fun q => by rcases q with _ | (_ | _) <;> rfl) dOut x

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
  let outW := (m0 (srcBase + k) >>> 1) ||| ((m0 (srcBase + k + 1) &&& 1) <<< (w - 1))
  have hCarryLt : ((m0 (srcBase + k + 1) &&& 1) <<< (w - 1)) < 2 ^ w := by
    rw [Nat.shiftLeft_eq]
    have h1 : (m0 (srcBase + k + 1) &&& 1) ≤ 1 := Nat.and_le_right
    have h2 : (2 : ℕ) ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul_right (2 ^ (w - 1)) h1; omega
  have hOutLt : outW < 2 ^ w := Nat.or_lt_two_pow
    (by rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hv0) hCarryLt
  have hkw_le : (k + 1) * w ≤ srcLen - 1 :=
    le_trans (Nat.mul_le_mul_right w (Nat.succ_le_of_lt hk)) (Nat.div_mul_le_self _ _)
  have hlenL : ((((unpackWords w m0 srcBase srcLen).drop 1).drop (k * w)).take w).length = w := by
    rw [List.length_take, List.length_drop, List.length_drop, unpackWords_length hw0, Nat.succ_mul] at *; omega
  have hslice : (((unpackWords w m0 srcBase srcLen).drop 1).drop (k * w)).take w =
      List.ofFn (fun j : Fin w => outW.testBit j.val) := by
    refine List.ext_getElem (by rw [hlenL, List.length_ofFn]) fun j hj1 _ => ?_
    have hj : j < w := hlenL ▸ hj1
    rw [List.getElem_take, List.getElem_drop, List.getElem_drop, List.getElem_ofFn]
    dsimp only [outW]; rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    by_cases hlast : j < w - 1
    · have hpos : 1 + (k * w + j) = k * w + (1 + j) := by omega
      simp only [hpos, decide_eq_false (by omega : ¬ w - 1 ≤ j), Bool.false_and, Bool.or_false]
      exact unpackWords_word_bit hw0 m0 srcBase srcLen k (1 + j) (by omega) (by rw [Nat.succ_mul] at hkw_le; omega)
    · have hj_eq : j = w - 1 := by omega
      subst hj_eq
      have hpos : 1 + (k * w + (w - 1)) = (k + 1) * w + 0 := by rw [Nat.succ_mul]; omega
      have hTopFalse : (m0 (srcBase + k)).testBit (1 + (w - 1)) = false := by
        rw [show 1 + (w - 1) = w by omega]; exact Nat.testBit_lt_two_pow hv0
      simp only [hpos, hTopFalse, Bool.false_or, decide_eq_true le_rfl, Bool.true_and, Nat.sub_self,
        Nat.testBit_and, show (1 : ℕ).testBit 0 = true by decide, Bool.and_true, Nat.add_assoc]
      exact unpackWords_word_bit hw0 m0 srcBase srcLen (k + 1) 0 hw0 (by omega)
  dsimp only [shiftRightWordAt]; rw [hslice, bitsToNat_ofFn_testBit, Nat.mod_eq_of_lt hOutLt]

private theorem shiftRightWordAt_tail {w : ℕ} (hw : 2 ≤ w) (m0 : ℕ → ℕ) (srcBase srcLen : ℕ)
    (hPos : 1 ≤ srcLen) (_hRemPos : (srcLen - 1) % w ≠ 0) :
    let q := (srcLen - 1) / w
    let rem := (srcLen - 1) % w
    shiftRightWordAt w m0 srcBase srcLen q =
      ((m0 (srcBase + q) >>> 1) &&& (2 ^ rem - 1)) := by
  dsimp only; have hw0 : 0 < w := by omega
  have hdm : w * ((srcLen - 1) / w) + (srcLen - 1) % w = srcLen - 1 := Nat.div_add_mod (srcLen - 1) w
  have hrem_lt : (srcLen - 1) % w < w := Nat.mod_lt _ hw0
  have hlen_drop : (((unpackWords w m0 srcBase srcLen).drop 1).drop (((srcLen - 1) / w) * w)).length =
      (srcLen - 1) % w := by
    rw [List.length_drop, List.length_drop, unpackWords_length hw0, Nat.mul_comm _ w]; omega
  have hslice : (((unpackWords w m0 srcBase srcLen).drop 1).drop (((srcLen - 1) / w) * w)).take w =
      List.ofFn (fun j : Fin ((srcLen - 1) % w) => (m0 (srcBase + (srcLen - 1) / w) >>> 1).testBit j.val) := by
    rw [List.take_of_length_le (by rw [hlen_drop]; omega)]
    refine List.ext_getElem (by rw [hlen_drop, List.length_ofFn]) fun j hj1 _ => ?_
    have hj : j < (srcLen - 1) % w := hlen_drop ▸ hj1
    rw [List.getElem_drop, List.getElem_drop, List.getElem_ofFn, Nat.testBit_shiftRight]
    have hpos : 1 + ((srcLen - 1) / w * w + j) = (srcLen - 1) / w * w + (1 + j) := by omega
    simp only [hpos]
    exact unpackWords_word_bit hw0 m0 srcBase srcLen ((srcLen - 1) / w) (1 + j) (by omega)
      (by rw [Nat.mul_comm _ w]; omega)
  dsimp only [shiftRightWordAt]; rw [hslice, bitsToNat_ofFn_testBit, ← and_sub_one_eq_mod]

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
  simp [wordShiftRight1PackCode, InstrAllowed, isProtectedCapReg, sysReg,
    regOutPtr, regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused, h5, h16, h24]

private theorem wordShiftRight1PackCode_loop {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_A w maxTime : ℕ} {p : RAMProgram (linkRegs r_R r_A)} {basePC : ℕ}
    (hw : 2 ≤ w) (hProg : ProgAt p basePC (wordShiftRight1PackCode basePC))
    (m0 : ℕ → ℕ) (srcBase srcLen dstBase : ℕ) (t0 : Finset ℕ) (hPos : 1 ≤ srcLen)
    (hDisj : srcBase + wordsFor w srcLen ≤ dstBase ∨ dstBase + wordsFor w (srcLen - 1) ≤ srcBase)
    (hWordsFit : ∀ j < wordsFor w srcLen, m0 (srcBase + j) < 2 ^ w)
    (hFitSrcEnd : Fits w (srcBase + wordsFor w srcLen))
    (hFitDstEnd : Fits w (dstBase + wordsFor w (srcLen - 1))) :
    let q := (srcLen - 1) / w
    ∀ (rem k : ℕ) (c : RAMCfg (linkRegs r_R r_A)),
      k + rem = q → c.pc = basePC + 5 →
      c.data.regs regOne = 1 → c.data.regs regTmp3 = w - 1 →
      c.data.regs regPaused = srcBase + q → c.data.regs regOutPtr = srcBase + k →
      c.data.regs regCur = dstBase + k →
      c.data.mem = writeWords m0 dstBase
        ((List.range k).map (shiftRightWordAt w m0 srcBase srcLen)) →
      c.touched ⊆ t0 ∪ Finset.Ico srcBase (srcBase + wordsFor w srcLen) ∪
        Finset.Ico dstBase (dstBase + wordsFor w (srcLen - 1)) →
      c.time + (11 * rem + 1) ≤ maxTime →
      ∃ c' : RAMCfg (linkRegs r_R r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
        c'.pc = basePC + 16 ∧ c'.data.regs regOutPtr = srcBase + q ∧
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
  intro q; have hw0 : 0 < w := by omega
  have hp5 : p[basePC + 5]? = some (.branch (.eq regOutPtr regPaused) (basePC + 16)) := hProg 5 (by simp)
  let body : RAMProgram (linkRegs r_R r_A) :=
    [ .load regTmp1 regOutPtr, .bin .shiftRight regTmp1 regTmp1 regOne, .bin .add regOutPtr regOutPtr regOne,
      .load regTmp2 regOutPtr, .bin .and regTmp2 regTmp2 regOne, .bin .shiftLeft regTmp2 regTmp2 regTmp3,
      .bin .or regTmp1 regTmp1 regTmp2, .store regCur regTmp1, .bin .add regCur regCur regOne ]
  have hPBody : ProgAt p (basePC + 6) (body ++ [RAMInstr.jump (basePC + 5)]) := progAt_sub hProg rfl (by dsimp [body]; simp)
  intro rem
  induction rem with
  | zero =>
      intro k c hkrem hpc _ _ hPs hOP hCur hMem hTc hTime
      obtain rfl : k = q := by omega
      exact ⟨⟨basePC + 16, c.data, c.time + 1, c.queries, c.touched⟩,
        exec_branch_eq_true c (hpc ▸ hp5) (by rw [hOP, hPs]) (by omega),
        rfl, hOP, hCur, hMem, rfl, hTc, by dsimp; omega, fun _ _ => rfl⟩
  | succ rem' ih =>
      intro k c hkrem hpc hOne hT3 hPs hOP hCur hMem hTc hTime
      have hk_lt : k < (srcLen - 1) / w := by dsimp [q] at hkrem; omega
      have hkw_le : (k + 1) * w ≤ srcLen - 1 := le_trans (Nat.mul_le_mul_right w (Nat.succ_le_of_lt hk_lt)) (Nat.div_mul_le_self _ _)
      have hk1_wf : k + 1 < wordsFor w srcLen := by have h1 := wordsFor_gt_div_of_lt hw0 (by omega : (k + 1) * w < srcLen); rwa [Nat.mul_div_cancel (k + 1) hw0] at h1
      have hk_dst : k < wordsFor w (srcLen - 1) := by have h1 := wordsFor_gt_div_of_lt hw0 (by rw [Nat.succ_mul] at hkw_le; omega : k * w < srcLen - 1); rwa [Nat.mul_div_cancel k hw0] at h1
      have hv0_lt : m0 (srcBase + k) < 2 ^ w := hWordsFit k (by omega)
      have hRead0 : c.data.mem (srcBase + k) = m0 (srcBase + k) := by rw [hMem]; exact writeWords_range_out (by rcases hDisj with hd | hd <;> [left; right] <;> omega)
      have hRead1 : c.data.mem (srcBase + k + 1) = m0 (srcBase + k + 1) := by rw [hMem]; exact writeWords_range_out (by rcases hDisj with hd | hd <;> [left; right] <;> omega)
      have hShrLt : m0 (srcBase + k) >>> 1 < 2 ^ w := by rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hv0_lt
      have hPow2 : 4 ≤ 2 ^ w := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw)
      have hCarryLt : (m0 (srcBase + k + 1) &&& 1) <<< (w - 1) < 2 ^ w := by
        rw [Nat.shiftLeft_eq]; have h1 : m0 (srcBase + k + 1) &&& 1 ≤ 1 := Nat.and_le_right
        have h2 : (2 : ℕ) ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by omega)
        have := Nat.mul_le_mul_right (2 ^ (w - 1)) h1; omega
      have hOutEq := (shiftRightWordAt_full hw m0 srcBase srcLen hPos hk_lt hv0_lt).symm
      let s6 := RAMCfg.mk (basePC + 6) c.data (c.time + 1) c.queries c.touched
      have e5 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime s6 := by
        simpa [s6, hpc] using exec_branch_eq_false (spec := spec) c (hpc ▸ hp5) (by rw [hOP, hPs]; omega) (by omega)
      have hsBody := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := body) hPBody (c := s6) rfl
        ⟨by dsimp [s6, body]; tc_upd; rw [hOP, hRead0, hOne]; exact hShrLt,
         by dsimp [s6, body]; tc_upd; rw [hOP, hOne]; unfold Fits at hFitSrcEnd ⊢; omega,
         by dsimp [s6, body]; tc_upd; rw [hOP, hOne, hRead1]; exact lt_of_le_of_lt Nat.and_le_right (by omega),
         by dsimp [s6, body]; tc_upd; rw [hOP, hOne, hRead1, hT3]; exact hCarryLt,
         by dsimp [s6, body]; tc_upd; rw [hOP, hOne, hRead0, hRead1, hT3]; exact Nat.or_lt_two_pow hShrLt hCarryLt,
         by dsimp [s6, body]; tc_upd; rw [hCur, hOne]; unfold Fits at hFitDstEnd ⊢; omega, trivial⟩
        (by dsimp [s6, body]; omega)
      let sNext : RAMCfg (linkRegs r_R r_A) :=
        ⟨basePC + 5, straightData body s6.data, s6.time + body.length + 1, s6.queries, straightTouched body s6.data s6.touched⟩
      have hFrNext : ∀ rg, rg ∉ ([regOutPtr, regCur, regTmp1, regTmp2] : List _) → sNext.data.regs rg = c.data.regs rg :=
        straight_fr body s6.data (by simp [body, AutoLinkNativeRamExec.straightWrittenRegs])
      obtain ⟨c', hc', hpc', hOP', hCur', hMem', hq', hTc', ht', hFr'⟩ :=
        ih (k + 1) sNext (by omega) rfl
          ((hFrNext regOne (by ram_not_mem)).trans hOne)
          ((hFrNext regTmp3 (by ram_not_mem)).trans hT3)
          ((hFrNext regPaused (by ram_not_mem)).trans hPs)
          (by dsimp [sNext, s6, body]; tc_upd; rw [hOP, hOne, Nat.add_assoc])
          (by dsimp [sNext, s6, body]; tc_upd; rw [hCur, hOne, Nat.add_assoc])
          (by dsimp [sNext, s6, body]; tc_upd; rw [hCur, hOP, hOne, hRead0, hRead1, hT3, hMem, hOutEq]
              exact writeWords_range_succ m0 dstBase _ k)
          (fun x hx => by
            dsimp [sNext, s6, body] at hx; tc_upd_at hx; rw [hCur, hOP, hOne] at hx
            simp only [Finset.mem_insert] at hx
            rcases hx with rfl | rfl | rfl | hx
            · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩))
            · exact hTc hx)
          (by dsimp [sNext, s6, body]; omega)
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
  dsimp only; have hw0 : 0 < w := by omega
  set srcBase := c.data.regs regOutPtr; set srcLen := c.data.regs regOutLen
  set dstBase := c.data.regs regStage; set chLen := srcLen - 1; set q := chLen / w
  let pre5 : RAMProgram (linkRegs r_R r_A) :=
    [ .bin .sub regSrcB regOutLen regOne, .bin .sub regTmp3 regW regOne, .bin .div regPaused regSrcB regW,
      .bin .add regPaused regOutPtr regPaused, .copy regCur regStage ]
  let tail6 : RAMProgram (linkRegs r_R r_A) :=
    [ .load regTmp1 regOutPtr, .bin .shiftRight regTmp1 regTmp1 regOne, .bin .shiftLeft regTmp2 regOne regTmp2,
      .bin .sub regTmp2 regTmp2 regOne, .bin .and regTmp1 regTmp1 regTmp2, .store regCur regTmp1 ]
  have hPre5 : ProgAt p basePC pre5 := by simpa using progAt_sub hProg (off := 0) rfl (by dsimp [pre5]; simp)
  have hp16 : p[basePC + 16]? = some (.bin .mod regTmp2 regSrcB regW) := hProg 16 (by simp)
  have hp17 : p[basePC + 17]? = some (.branch (.eq regTmp2 regZero) (basePC + 24)) := hProg 17 (by simp)
  have hTail6 : ProgAt p (basePC + 18) tail6 := progAt_sub hProg rfl (by dsimp [tail6]; simp)
  have hlt_pow : w < 2 ^ w := Nat.lt_two_pow_self
  have hq_le_wf : q ≤ wordsFor w srcLen := le_trans (NativePhaseReloc.wordsFor_ge hw0 chLen) (wordsFor_mono w (Nat.sub_le srcLen 1))
  have hsPre := ramExec_straight_noMem (spec := spec) (w := w) (maxTime := maxTime) (is := pre5) hPre5 hpc rfl
    ⟨by tc_upd; rw [hOne]; unfold Fits at hFitLen ⊢; omega,
     by tc_upd; rw [hW, hOne]; unfold Fits; omega,
     by tc_upd; rw [hW, hOne]; change Fits w q; unfold Fits at hFitSrc ⊢; omega,
     by tc_upd; rw [hW, hOne]; change Fits w (srcBase + q); unfold Fits at hFitSrc ⊢; omega, trivial⟩ (by dsimp [pre5]; omega)
  let c₅ : RAMCfg (linkRegs r_R r_A) := ⟨basePC + 5, ⟨(straightData pre5 c.data).regs, c.data.mem⟩, c.time + 5, c.queries, c.touched⟩
  have hFr5 : ∀ rg, rg ∉ ([regSrcB, regTmp3, regPaused, regCur] : List _) → c₅.data.regs rg = c.data.regs rg :=
    straight_fr pre5 c.data (by simp [pre5, AutoLinkNativeRamExec.straightWrittenRegs])
  obtain ⟨cL, hsL, hpcL, hOPL, hCurL, hMemL, hqL, hTcL, htL, hFrL⟩ :=
    wordShiftRight1PackCode_loop (spec := spec) (maxTime := maxTime) hw hProg c.data.mem
      srcBase srcLen dstBase c.touched hPos hDisj hWordsFit hFitSrc hFitDst q 0 c₅ (Nat.zero_add q) rfl
      ((hFr5 regOne (by ram_not_mem)).trans hOne)
      (by dsimp [c₅, pre5]; tc_upd; rw [hW, hOne])
      (by dsimp [c₅, pre5]; tc_upd; rw [hW, hOne])
      (by simpa [Nat.add_zero] using hFr5 regOutPtr (by ram_not_mem))
      (by dsimp [c₅, pre5]; tc_upd)
      (by dsimp [c₅]; simp [writeWords_nil])
      (Finset.subset_union_left.trans Finset.subset_union_left) (by dsimp [c₅]; omega)
  have hFrAll := fr_comp hFrL hFr5 (zs := [regSrcB, regTmp3, regPaused, regCur, regOutPtr, regTmp1, regTmp2]) (by simp) (by simp)
  have hSBL : cL.data.regs regSrcB = chLen := (hFrL regSrcB (by ram_not_mem)).trans (by dsimp [c₅, pre5]; tc_upd; rw [hOne])
  have hStgL : cL.data.regs regStage = dstBase := hFrAll regStage (by ram_not_mem)
  have hWL : cL.data.regs regW = w := (hFrAll regW (by ram_not_mem)).trans hW
  have hZL : cL.data.regs regZero = 0 := (hFrAll regZero (by ram_not_mem)).trans hZero
  have hOL : cL.data.regs regOne = 1 := (hFrAll regOne (by ram_not_mem)).trans hOne
  let rem := chLen % w; have hrem_lt : rem < w := Nat.mod_lt chLen hw0
  let c₁₆ := RAMCfg.mk (basePC + 17) (cL.data.set regTmp2 rem) (cL.time + 1) cL.queries cL.touched
  have hs16 : ramExec (spec := spec) w p maxTime cL = ramExec (spec := spec) w p maxTime c₁₆ := by
    simpa [c₁₆, hpcL] using exec_bin (spec := spec) cL (hpcL ▸ hp16) (by simp [RAMBinOp.eval, hSBL, hWL]; rfl) (lt_trans hrem_lt hlt_pow) (by dsimp [c₅] at htL; omega)
  have hPreAll := hsPre.trans (hsL.trans hs16)
  by_cases hr0 : rem = 0
  · have hwf_eq : wordsFor w chLen = q := wordsFor_eq_div_of_mod_zero hw0 hr0
    have hs17 := exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c₁₆ hp17 (by dsimp [c₁₆]; tc_upd; rw [hZL, hr0]) (by dsimp [c₁₆, c₅] at htL ⊢; omega)
    have hPackEq : packBits w ((unpackWords w c.data.mem srcBase srcLen).drop 1) = (List.range q).map (shiftRightWordAt w c.data.mem srcBase srcLen) := by
      rw [packBits_drop1_eq_ofFn (by omega)]; change List.ofFn (fun k : Fin (wordsFor w chLen) => _) = _
      rw [hwf_eq]; exact List.ext_getElem (by simp) fun k _ _ => by simp
    exact ⟨⟨basePC + 24, c₁₆.data, c₁₆.time + 1, c₁₆.queries, c₁₆.touched⟩, hPreAll.trans hs17, rfl,
      by dsimp [c₁₆]; tc_upd; exact hStgL, by dsimp [c₁₆]; tc_upd; exact hSBL,
      by dsimp [c₁₆, RAMData.set]; rw [hMemL, hPackEq], hqL, hTcL, by dsimp [c₁₆, c₅] at htL ⊢; omega,
      fr_comp (xs := [regTmp2]) (fun rg hrg => by dsimp [c₁₆, RAMData.set]; rw [Function.update_of_ne (by simp_all)]) hFrAll (by simp) (by simp)⟩
  · have hwf_eq : wordsFor w chLen = q + 1 := wordsFor_eq_div_succ_of_mod_ne hw0 hr0
    have hq_lt_src : q < wordsFor w srcLen := lt_of_lt_of_le (NativePhaseReloc.wordsFor_of_mod_ne hw0 chLen hr0) (wordsFor_mono w (Nat.sub_le srcLen 1))
    have hReadQ : cL.data.mem (srcBase + q) = c.data.mem (srcBase + q) := by
      rw [hMemL]; exact writeWords_range_out (by change srcBase + q < dstBase ∨ dstBase + q ≤ srcBase + q; rcases hDisj with hd | hd <;> [left; right] <;> omega)
    have hShrQ : c.data.mem (srcBase + q) >>> 1 < 2 ^ w := by rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (hWordsFit q hq_lt_src)
    have hPowRem : 2 ^ rem < 2 ^ w := Nat.pow_lt_pow_right (by decide) hrem_lt
    have hTailLt : (c.data.mem (srcBase + q) >>> 1) &&& ((1 <<< rem) - 1) < 2 ^ w := by
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]; exact lt_trans (Nat.mod_lt _ (by positivity)) hPowRem
    have hTailEq : (c.data.mem (srcBase + q) >>> 1) &&& ((1 <<< rem) - 1) = shiftRightWordAt w c.data.mem srcBase srcLen q := by
      dsimp [rem, q, chLen]; rw [Nat.one_shiftLeft]; exact (shiftRightWordAt_tail hw c.data.mem srcBase srcLen hPos hr0).symm
    let s18 := RAMCfg.mk (basePC + 18) c₁₆.data (c₁₆.time + 1) c₁₆.queries c₁₆.touched
    have e17 := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c₁₆ hp17 (by dsimp [c₁₆]; tc_upd; rw [hZL]; exact hr0) (by dsimp [c₁₆, c₅] at htL ⊢; omega)
    have hsTail := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := tail6) hTail6 (c := s18) rfl
      ⟨by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hOPL, hReadQ, hOL]; exact hShrQ,
       by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hOL]; unfold Fits; simpa [Nat.one_shiftLeft] using hPowRem,
       by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hOL]; unfold Fits; rw [Nat.one_shiftLeft]; omega,
       by dsimp [s18, c₁₆, tail6]; tc_upd; rw [hOPL, hReadQ, hOL]; exact hTailLt, trivial⟩
      (by dsimp [s18, c₁₆, tail6, c₅] at htL ⊢; omega)
    let s24 : RAMCfg (linkRegs r_R r_A) := ⟨basePC + 24, straightData tail6 s18.data, s18.time + 6, s18.queries, straightTouched tail6 s18.data s18.touched⟩
    have hFrT := fr_comp (straight_fr tail6 s18.data (ws := [regTmp1, regTmp2]) (by simp [tail6, AutoLinkNativeRamExec.straightWrittenRegs]))
      (fun rg (hrg : rg ∉ [regTmp2]) => (by dsimp [s18, c₁₆, RAMData.set]; exact Function.update_of_ne (by simp_all) _ _ : s18.data.regs rg = cL.data.regs rg))
      (zs := [regTmp1, regTmp2]) (by simp) (by simp)
    exact ⟨s24, hPreAll.trans (e17.trans hsTail), rfl,
      (hFrT regStage (by ram_not_mem)).trans hStgL, (hFrT regSrcB (by ram_not_mem)).trans hSBL,
      by dsimp [s24, s18, c₁₆, tail6]; tc_upd; rw [hCurL, hOPL, hReadQ, hOL, hMemL, packBits_drop1_eq_ofFn (by omega)]
         change Function.update (writeWords c.data.mem dstBase _) (dstBase + q) _ = writeWords c.data.mem dstBase (List.ofFn fun k : Fin (wordsFor w chLen) => _)
         rw [hwf_eq, ofFn_succ_eq_range_append, hTailEq]
         simpa [List.length_map, List.length_range] using writeWords_append_singleton c.data.mem dstBase ((List.range q).map (shiftRightWordAt w c.data.mem srcBase srcLen)) _,
      hqL,
      fun x hx => by
        dsimp [s24, s18, c₁₆, tail6] at hx; tc_upd_at hx; rw [hCurL, hOPL] at hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by rw [hwf_eq]; exact Nat.lt_succ_self q) dstBase⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hq_lt_src srcBase⟩))
        · exact hTcL hx,
      by dsimp [s24, s18, c₁₆, c₅] at htL ⊢; omega, fr_comp hFrT hFrAll (by simp) (by simp)⟩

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
      let c₁ := RAMCfg.mk (basePC + 1) (c.data.set regTmp startIdx) (c.time + 1) c.queries c.touched
      have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
        simpa [c₁, hpc] using exec_const (spec := spec) (w := w) (maxTime := maxTime) c (hpc ▸ hHead 0 (by simp)) (by simpa using hFit) (by omega)
      exact ⟨_, hs0.trans (exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c₁ (hHead 1 (by simp))
        (by simp [c₁, RAMData.set, Function.update_of_ne hNe, hKey]) (by dsimp [c₁]; omega)), rfl,
        fun rg hrg => by simp [c₁, RAMData.set, Function.update_of_ne hrg], rfl, rfl, rfl, by dsimp [c₁]⟩
  | startIdx, i + 1, basePC, faultPC, tgtPC :: rest, hi, hProg, c, hpc, hKey, hFit, hTime => by
      obtain ⟨hHead, hRest0⟩ := ProgAt.split_append hProg
      let c₁ := RAMCfg.mk (basePC + 1) (c.data.set regTmp startIdx) (c.time + 1) c.queries c.touched
      let c₂ := RAMCfg.mk (basePC + 2) c₁.data (c₁.time + 1) c₁.queries c₁.touched
      have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
        simpa [c₁, hpc] using exec_const (spec := spec) (w := w) (maxTime := maxTime) c (hpc ▸ hHead 0 (by simp)) (by unfold Fits at hFit ⊢; omega) (by omega)
      have hs1 := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c₁ (hHead 1 (by simp))
        (by simp only [c₁, RAMData.set, Function.update_of_ne hNe, Function.update_self, hKey]; omega) (by dsimp [c₁]; omega)
      obtain ⟨c', hc', hpc', hrg', hmem', hq', htc', ht'⟩ :=
        idxTableCode_exec (spec := spec) (w := w) (maxTime := maxTime) hNe (startIdx + 1) i (basePC + 2)
          faultPC rest (Nat.lt_of_succ_lt_succ hi) (by simpa [Nat.add_assoc] using hRest0) c₂ rfl
          (by simp only [c₂, c₁, RAMData.set, Function.update_of_ne hNe, hKey]; omega)
          (by unfold Fits at hFit ⊢; omega) (by dsimp [c₂, c₁]; omega)
      exact ⟨c', hs0.trans (hs1.trans hc'), hpc',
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
  let c₁ := RAMCfg.mk (basePC + 1) (c.data.set regBit 0) (c.time + 1) c.queries c.touched
  have hs0 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c₁ := by
    simpa [c₁, hpc] using exec_const (spec := spec) c (hpc ▸ hProg 0 (by simp)) (Nat.two_pow_pos w) (by omega)
  by_cases hAL0 : c.data.regs regALen = 0
  · have hs1 := exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime) c₁ (hProg 1 (by simp))
      (by simp [c₁, RAMData.set, Function.update_of_ne hNeAL, Function.update_of_ne hNeZ, hAL0, hZero]) (by dsimp [c₁]; omega)
    have hbs0 : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) = [] := by
      rw [hAL0]; exact List.eq_nil_of_length_eq_zero (unpackWords_length (by omega : 0 < w) _ _ 0)
    exact ⟨⟨basePC + 5, c₁.data, c₁.time + 1, c₁.queries, c₁.touched⟩, hs0.trans hs1, rfl, by rw [hbs0]; simp [c₁, RAMData.set, decodeOrDefault],
      fun rg hrg => by simp [c₁, RAMData.set, Function.update_of_ne hrg], rfl, rfl, fun _ => rfl, Finset.subset_insert _ _, by dsimp [c₁]; omega⟩
  · let v := c.data.mem (c.data.regs regAPtr)
    have hFitBV : Fits w (v &&& 1) := by
      unfold Fits; have : v &&& 1 ≤ 1 := Nat.and_le_right
      have : 2 ≤ 2 ^ w := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw); omega
    let c₂ := RAMCfg.mk (basePC + 2) c₁.data (c₁.time + 1) c₁.queries c₁.touched
    have hs1 := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c₁ (hProg 1 (by simp))
      (by simp [c₁, RAMData.set, Function.update_of_ne hNeAL, Function.update_of_ne hNeZ, hZero, hAL0]) (by dsimp [c₁]; omega)
    let b2 : RAMProgram (linkRegs r_R r_A) := [.load regBit regAPtr, .bin .and regBit regBit regOne]
    have hP2 : ProgAt p (basePC + 2) (b2 ++ [RAMInstr.jump (basePC + 5)]) := progAt_sub hProg rfl (by dsimp [b2]; simp)
    have hs2 := ramExec_straight_jump (spec := spec) (w := w) (maxTime := maxTime) (is := b2) hP2 (c := c₂) rfl
      ⟨by dsimp [c₂, c₁, b2, straightData, RAMData.set, RAMBinOp.eval]; rw [Function.update_of_ne hNeAP, Function.update_self, Function.update_of_ne hNeO, Function.update_of_ne hNeO, hOne]; exact hFitBV, trivial⟩ (by dsimp [c₂, c₁, b2]; omega)
    have hBitEq : (v &&& 1) = if decodeOrDefault false (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) then 1 else 0 := by
      set bs := unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
      have hbs_pos : 0 < bs.length := by rw [unpackWords_length (by omega)]; omega
      have hget0 : bs[0]'hbs_pos = v.testBit 0 := by simpa using unpackWords_getElem (by omega : 0 < w) c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) 0 (by omega)
      rcases hbs_hd : bs with _ | ⟨hd, tl⟩
      · simp [hbs_hd] at hbs_pos
      · simp only [hbs_hd, List.getElem_cons_zero] at hget0; change v &&& 1 = if hd then 1 else 0
        rw [hget0, Nat.and_one_is_mod, Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one v with hm | hm <;> simp [hm]
    refine ⟨_, hs0.trans (hs1.trans hs2), rfl,
      by dsimp [c₂, c₁, b2, straightData, RAMData.set, RAMBinOp.eval]; rw [Function.update_self, Function.update_of_ne hNeAP, Function.update_self, Function.update_of_ne hNeO, Function.update_of_ne hNeO, hOne, hBitEq],
      fun rg hrg => by rw [straightData_regs_of_not_mem b2 c₂.data rg (by dsimp [b2, AutoLinkNativeRamExec.straightWrittenRegs]; simp [hrg])]; simp [c₂, c₁, RAMData.set, Function.update_of_ne hrg],
      rfl, rfl, fun h0 => absurd h0 hAL0,
      by dsimp [c₂, c₁, b2, straightTouched, straightData, RAMData.set]; rw [Function.update_of_ne hNeAP],
      by dsimp [c₂, c₁, b2]; omega⟩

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
  have hLoad : ramLoad w snap [b] = some { pc := 0, data := ⟨snap.data.regs, writeWords snap.data.mem 0 [1, if b then 1 else 0]⟩, time := 0, queries := 0, touched := snap.touched ∪ Finset.range 2 } := by
    unfold ramLoad; simp [packBits_singleton_bool (w := w) (by omega) b, show Fits w 1 by unfold Fits; omega, show Fits w 2 by unfold Fits; omega]
  have hMemEq : (straightData (loadBoolAtBankCode regBit) c.data).mem = Function.update (Function.update c.data.mem bankBase 1) (bankBase + 1) (if b then 1 else 0) := by
    dsimp [loadBoolAtBankCode]; tc_upd; rw [Function.update_of_ne hNeT1, hBank, hOne, hBit]
  refine ⟨_, _, hLoad,
    ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := loadBoolAtBankCode regBit) hProg hpc
      ⟨by tc_upd; rw [hBank, hOne]; unfold Fits; omega, trivial⟩ (by simp; omega),
    rfl, rfl, rfl, rfl, rfl,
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
      · rw [Function.update_of_ne h1]; by_cases h0 : addr = bankBase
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
  let v := c.data.mem (c.data.regs regAPtr)
  have hHdEq : v.testBit 0 = hd := by
    have hlen := unpackWords_length (by omega : 0 < w) c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)
    have hpos : 0 < c.data.regs regALen := by rw [← hlen, hBs]; simp
    have h0 := unpackWords_getElem (by omega : 0 < w) c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) 0 hpos
    simpa [hBs] using h0.symm
  have hBV : v &&& 1 = if hd then 1 else 0 := by
    rw [Nat.and_one_is_mod, ← hHdEq, Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one v with hm | hm <;> simp [hm]
  have hFitBV : Fits w (v &&& 1) := by
    unfold Fits; rw [hBV]; have : 2 ≤ 2 ^ w := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw); split <;> omega
  let b3 : RAMProgram (linkRegs r_R r_A) := [.const regHubCaller callerID, .load regTmp1 regAPtr, .bin .and regTmp1 regTmp1 regOne]
  have hP3 : ProgAt p basePC b3 := by simpa using progAt_sub hProg (off := 0) rfl (by dsimp [b3]; simp)
  have hs02 := ramExec_straight (spec := spec) (w := w) (maxTime := maxTime) (is := b3) hP3 hpc
    ⟨hFitID, by dsimp [b3, straightData, RAMData.set, RAMBinOp.eval]; rw [Function.update_self, Function.update_of_ne hHC_AP, Function.update_of_ne (by ram_ne : regOne ≠ regTmp1), Function.update_of_ne hHC_O, hOne]; exact hFitBV, trivial⟩ (by dsimp [b3]; omega)
  let c₃ : RAMCfg (linkRegs r_R r_A) := ⟨basePC + 3, straightData b3 c.data, c.time + 3, c.queries, straightTouched b3 c.data c.touched⟩
  have hT1_3 : c₃.data.regs regTmp1 = if hd then 1 else 0 := by
    dsimp [c₃, b3, straightData, RAMData.set, RAMBinOp.eval]
    rw [Function.update_self, Function.update_of_ne hHC_AP, Function.update_of_ne (by ram_ne : regOne ≠ regTmp1), Function.update_of_ne hHC_O, hOne, Function.update_self, hBV]
  have hHC3 : c₃.data.regs regHubCaller = callerID := by
    dsimp [c₃, b3, straightData, RAMData.set]; rw [Function.update_of_ne hHC_T1, Function.update_of_ne hHC_T1, Function.update_self]
  have hFr3 : ∀ rg, rg ≠ regHubCaller → rg ≠ regTmp1 → c₃.data.regs rg = c.data.regs rg := fun rg h1 h2 =>
    straightData_regs_of_not_mem b3 c.data rg (by dsimp [b3, AutoLinkNativeRamExec.straightWrittenRegs]; simp [h1, h2])
  have hZ3 : c₃.data.regs regZero = 0 := (hFr3 regZero hHC_Z (by ram_ne)).trans hZero
  have hTc3 : c₃.touched = insert (c.data.regs regAPtr) c.touched := by
    dsimp [c₃, b3, straightTouched, straightData, RAMData.set]; rw [Function.update_of_ne hHC_AP]
  cases hd
  · exact ⟨⟨primCallPC, c₃.data, c₃.time + 1, c₃.queries, c₃.touched⟩,
      hs02.trans (exec_branch_eq_true c₃ (hProg 3 (by simp)) (by rw [hT1_3, hZ3]; rfl) (by dsimp [c₃]; omega)),
      rfl, hHC3, hFr3, rfl, rfl, hTc3, by dsimp [c₃]; omega⟩
  · let c₄ := RAMCfg.mk (basePC + 4) c₃.data (c₃.time + 1) c₃.queries c₃.touched
    have hs3 := exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime) c₃ (hProg 3 (by simp)) (by rw [hT1_3, hZ3]; decide) (by dsimp [c₃]; omega)
    exact ⟨⟨chalCallPC, c₄.data, c₄.time + 1, c₄.queries, c₄.touched⟩,
      hs02.trans (hs3.trans (exec_jump (spec := spec) c₄ (hProg 4 (by simp)) (by dsimp [c₄, c₃]; omega))),
      rfl, hHC3, hFr3, rfl, rfl, hTc3, by dsimp [c₄, c₃]; omega⟩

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
  have okHW : regOK (regHubWrap (r_A := r_A) hr) = true := by simp [regOK, regHubWrap, not_isProtectedCapReg_fR]
  have okSO : regOK (regHubSaveOut (r_A := r_A) hr) = true := by simp [regOK, regHubSaveOut, not_isProtectedCapReg_fR]
  have r5  : regOK (regStage  (r_R := r_R) (r_A := r_A)) = true := rfl
  have r11 : regOK (regALen   (r_R := r_R) (r_A := r_A)) = true := rfl
  have r12 : regOK (regAOut   (r_R := r_R) (r_A := r_A)) = true := rfl
  have r14 : regOK (regOutPtr (r_R := r_R) (r_A := r_A)) = true := rfl
  have r15 : regOK (regOutLen (r_R := r_R) (r_A := r_A)) = true := rfl
  have r16 : regOK (regTmp1   (r_R := r_R) (r_A := r_A)) = true := rfl
  have r17 : regOK (regTmp2   (r_R := r_R) (r_A := r_A)) = true := rfl
  have r21 : regOK (regPaused (r_R := r_R) (r_A := r_A)) = true := rfl
  have hRet : tgtOK (hubRetTreePC afterDPC) := hIn (afterDPC + 447) (by omega) (by omega)
  have hSR : ∀ t, afterDPC ≤ t → t + 24 ≤ afterDPC + 447 → ProgAllowed regOK tgtOK (wordShiftRight1PackCode t) := fun t _ _ =>
    wordShiftRight1PackCode_progAllowed t (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
  have hSL : ∀ t, afterDPC ≤ t → t + 26 ≤ afterDPC + 447 → ProgAllowed regOK tgtOK (wordShiftLeft1Code t) := fun t _ _ =>
    wordShiftLeft1Code_progAllowed t (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega)) (hIn _ (by omega) (by omega))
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
    QueryImpl (unifSpec + (Prim + W)) (OracleComp (unifSpec + W)) where
  toFun
  | .inl u => (OracleSpec.query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u))
  | .inr (.inl p) => liftM (primImpl p)
  | .inr (.inr t) => (OracleSpec.query (spec := unifSpec + W) (.inr t) :
      OracleComp (unifSpec + W) (W.Range t))

/-- Stateless `QueryImpl` answering `Prim` via `primImpl` and forwarding coins unchanged. -/
@[expose] def simPrimCoin {ιP : Type} {Prim : OracleSpec ιP} (primImpl : QueryImpl Prim ProbComp) :
    QueryImpl (unifSpec + Prim) ProbComp where
  toFun
  | .inl u => (OracleSpec.query (spec := unifSpec) u : ProbComp (unifSpec.Range u))
  | .inr p => primImpl p

/-- Lift `unifSpec + (Prim + W)` into `unifSpec + ((Prim₀ + Prim) + W)` along `.inr : Prim → Prim₀ + Prim`. -/
@[expose] def liftPrimInrAdv {ιP₀ ιP ιW : Type} (Prim₀ : OracleSpec ιP₀) (Prim : OracleSpec ιP)
    (W : OracleSpec ιW) :
    QueryImpl (unifSpec + (Prim + W)) (OracleComp (unifSpec + ((Prim₀ + Prim) + W))) where
  toFun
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
    QueryImpl (unifSpec + Prim) (OracleComp (unifSpec + (Prim₀ + Prim))) where
  toFun
  | .inl u => (OracleSpec.query (spec := unifSpec + (Prim₀ + Prim)) (.inl u) :
      OracleComp (unifSpec + (Prim₀ + Prim)) (unifSpec.Range u))
  | .inr p => (OracleSpec.query (spec := unifSpec + (Prim₀ + Prim)) (.inr (.inr p)) :
      OracleComp (unifSpec + (Prim₀ + Prim)) (Prim.Range p))

theorem simulateQ_liftPrimInrAdv_comm {ιP₀ ιP ιW : Type} {Prim₀ : OracleSpec ιP₀}
    {Prim : OracleSpec ιP} {W : OracleSpec ιW} {α : Type}
    (impl₀ : QueryImpl Prim₀ ProbComp) (impl : QueryImpl Prim ProbComp)
    (X : OracleComp (unifSpec + (Prim + W)) α) :
    simulateQ (simPrimAdv (Prim := Prim₀ + Prim)
        (QueryImpl.mk fun q => match q with | .inl p₀ => impl₀ p₀ | .inr p => impl p) W)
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

private theorem construct_liftM_bind {ιG : Type} {G : OracleSpec ιG} {α β γ : Type}
    (F : OracleComp (unifSpec + G) β → γ)
    (step : ∀ (u : unifSpec.Domain), (unifSpec.Range u → γ) → γ)
    (hStep : ∀ u mx, F ((OracleSpec.query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) _) >>= mx) = step u (fun v => F (mx v)))
    (m : ProbComp α) (k : α → OracleComp (unifSpec + G) β)
    (H : ProbComp α → (α → γ) → γ)
    (hHPure : ∀ a f, H (pure a) f = f a)
    (hHBind : ∀ (u : unifSpec.Domain) mx f, H (liftM (OracleSpec.query (spec := unifSpec) u) >>= mx) f = step u (fun v => H (mx v) f)) :
    F ((liftM m : OracleComp (unifSpec + G) α) >>= k) = H m (fun a => F (k a)) := by
  induction m using OracleComp.inductionOn with
  | pure a => rw [hHPure]; simp
  | query_bind u mx ih =>
      rw [hHBind]
      exact (hStep u fun v => (liftM (mx v) : OracleComp (unifSpec + G) α) >>= k).trans (congrArg (step u) (funext ih))

private theorem runRAMHandleLoop_liftM_bind {ιG ιW : Type} {G : OracleSpec ιG}
    {W_chal : OracleSpec ιW} {α aOut : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : ℕ} (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (m : ProbComp α) (k : α → OracleComp (unifSpec + G) aOut) (fuel : ℕ) (snap : RAMSnapshot r) :
    runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
        ((liftM m : OracleComp (unifSpec + G) α) >>= k) fuel snap =
      (liftM m : OracleComp (unifSpec + W_chal) α) >>= fun a =>
        runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut (k a) fuel snap :=
  construct_liftM_bind (fun x => runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut x fuel snap)
    (fun u f => (OracleSpec.query (spec := unifSpec + W_chal) (.inl u) : OracleComp (unifSpec + W_chal) _) >>= f)
    (fun _ _ => by dsimp only [runRAMHandleLoop]; simp only [OracleComp.construct_query_bind]; rfl)
    m k (fun x f => (liftM x : OracleComp (unifSpec + W_chal) α) >>= f) (fun _ _ => by simp) (fun _ _ _ => rfl)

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
        runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game cCh cAOut (k a) fuel snap :=
  construct_liftM_bind (fun x => runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game cCh cAOut x fuel snap)
    (fun u f => (OracleSpec.query (spec := unifSpec + W_chal₁) (.inl u) : OracleComp (unifSpec + W_chal₁) _) >>= f)
    (fun _ _ => by dsimp only [runRAMStage1Loop]; simp only [OracleComp.construct_query_bind]; rfl)
    m k (fun x f => (liftM x : OracleComp (unifSpec + W_chal₁) α) >>= f) (fun _ _ => by simp) (fun _ _ _ => rfl)

private theorem simulateQ_liftM_gen {ι₁ ι₂ α : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (sim : QueryImpl (unifSpec + S₁) (OracleComp S₂)) (lift : ProbComp α → OracleComp S₂ α)
    (hPure : ∀ a, lift (pure a) = pure a)
    (hBind : ∀ (u : unifSpec.Domain) (mx : unifSpec.Range u → ProbComp α),
      lift (liftM (OracleSpec.query (spec := unifSpec) u) >>= mx) = sim (.inl u) >>= fun v => lift (mx v))
    (m : ProbComp α) :
    simulateQ sim (liftM m : OracleComp (unifSpec + S₁) α) = lift m := by
  induction m using OracleComp.inductionOn with
  | pure a => rw [hPure]; simp
  | query_bind u mx ih =>
      rw [hBind]
      change simulateQ sim ((OracleSpec.query (spec := unifSpec + S₁) (.inl u) : OracleComp (unifSpec + S₁) _) >>=
        fun v => (liftM (mx v) : OracleComp (unifSpec + S₁) α)) = _
      rw [simulateQ_bind, simulateQ_spec_query]; exact bind_congr ih

private theorem simulateQ_simPrimAdv_liftM {ιP ιW α : Type} {Prim : OracleSpec ιP}
    (primImpl : QueryImpl Prim ProbComp) (W : OracleSpec ιW) (m : ProbComp α) :
    simulateQ (simPrimAdv primImpl W) (liftM m : OracleComp (unifSpec + (Prim + W)) α) =
      (liftM m : OracleComp (unifSpec + W) α) :=
  simulateQ_liftM_gen _ (fun x => (liftM x : OracleComp (unifSpec + W) α)) (fun _ => by simp) (fun _ _ => rfl) m

private theorem simulateQ_simPrimCoin_liftM {ιP α : Type} {Prim : OracleSpec ιP}
    (primImpl : QueryImpl Prim ProbComp) (m : ProbComp α) :
    simulateQ (simPrimCoin primImpl) (liftM m : OracleComp (unifSpec + Prim) α) = m :=
  simulateQ_liftM_gen _ id (fun _ => rfl) (fun _ _ => rfl) m

private theorem simulateQ_liftHandleLoop_gen {ιP ιG ιW ιOut : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG} {W_tot : OracleSpec ιW}
    {OutSpec : OracleSpec ιOut} {aOut : Type}
    [BitCodec W_tot.Domain] [BitCodec (Σ q : W_tot.Domain, W_tot.Range q)]
    {r : ℕ} (primImpl : QueryImpl Prim ProbComp)
    (simOut : QueryImpl (unifSpec + W_tot) (OracleComp OutSpec))
    (liftUnif : ∀ {α}, ProbComp α → OracleComp OutSpec α)
    (hSimLiftM : ∀ {α} (X : ProbComp α), simulateQ simOut (liftM X : OracleComp (unifSpec + W_tot) α) = liftUnif X)
    (liftP : ∀ pq : Prim.Domain, OracleComp (unifSpec + W_tot) (Prim.Range pq))
    (hSimLiftP : ∀ pq, simulateQ simOut (liftP pq) = liftUnif (primImpl pq))
    (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (liftH : OracleComp (unifSpec + (Prim + G)) aOut → ℕ → RAMSnapshot r → OracleComp (unifSpec + W_tot) (aOut × RAMSnapshot r))
    (hHPure : ∀ b f s, liftH (.pure b) f s = pure (b, s))
    (hHUnif : ∀ u mx f s, liftH (.queryBind (.inl u) mx) f s =
      ((OracleSpec.query (spec := unifSpec + W_tot) (.inl u) :
        OracleComp (unifSpec + W_tot) (unifSpec.Range u)) >>= fun r => liftH (mx r) f s))
    (hHPrim : ∀ pq mx f s, liftH (.queryBind (.inr (.inl pq)) mx) f s = (liftP pq >>= fun r => liftH (mx r) f s))
    (hHZero : ∀ t mx s, liftH (.queryBind (.inr (.inr t)) mx) 0 s = pure (cAOut.defaultVal, s))
    (hHSucc : ∀ t mx f' s, liftH (.queryBind (.inr (.inr t)) mx) (f' + 1) s =
      (evalRAMPhase (spec := W_tot) w M handleP (tStep t) s (game.encQ t) >>= fun p => liftH (mx (game.decR t p.1)) f' p.2))
    (oa : OracleComp (unifSpec + (Prim + G)) aOut) :
    ∀ (fuel : ℕ) (snap : RAMSnapshot r),
      simulateQ simOut (liftH oa fuel snap) =
        simulateQ simOut (runRAMHandleLoop (W_chal := W_tot) w M handleP tStep game cAOut
          (simulateQ (simPrimAdv primImpl G) oa) fuel snap) := by
  induction oa with
  | pure b => intro f s; rw [hHPure]; rfl
  | queryBind q mx ih =>
      intro fuel snap; rcases q with u | (pq | t)
      · rw [hHUnif]
        change simulateQ simOut (_ >>= _) = simulateQ simOut
          ((OracleSpec.query (spec := unifSpec + W_tot) (.inl u) :
            OracleComp (unifSpec + W_tot) (unifSpec.Range u)) >>=
            fun r => runRAMHandleLoop w M handleP tStep game cAOut (simulateQ (simPrimAdv primImpl G) (mx r)) fuel snap)
        simp only [simulateQ_bind]; exact bind_congr fun r => ih r fuel snap
      · rw [hHPrim]
        change simulateQ simOut (_ >>= _) = simulateQ simOut
          (runRAMHandleLoop w M handleP tStep game cAOut
            ((liftM (primImpl pq) : OracleComp (unifSpec + G) _) >>= fun r => simulateQ (simPrimAdv primImpl G) (mx r)) fuel snap)
        rw [runRAMHandleLoop_liftM_bind, simulateQ_bind, simulateQ_bind, hSimLiftP, hSimLiftM]
        exact bind_congr fun r => ih r fuel snap
      · cases fuel with
        | zero => rw [hHZero]; rfl
        | succ fuel' =>
            rw [hHSucc]
            change simulateQ simOut (_ >>= _) = simulateQ simOut
              (evalRAMPhase (spec := W_tot) w M handleP (tStep t) snap (game.encQ t) >>=
                fun p => runRAMHandleLoop w M handleP tStep game cAOut (simulateQ (simPrimAdv primImpl G) (mx (game.decR t p.1))) fuel' p.2)
            simp only [simulateQ_bind]; exact bind_congr fun p => ih (game.decR t p.1) fuel' p.2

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
            (simulateQ (simPrimAdv primImpl G) oa) fuel snap) :=
  simulateQ_liftHandleLoop_gen primImpl (simPrimAdv primImpl W_out)
    (fun X => (liftM X : OracleComp (unifSpec + W_out) _))
    (fun X => simulateQ_simPrimAdv_liftM primImpl W_out X)
    (fun pq => (OracleSpec.query (spec := unifSpec + (Prim + W_out)) (.inr (.inl pq)) :
      OracleComp (unifSpec + (Prim + W_out)) (Prim.Range pq)))
    (fun pq => by rw [simulateQ_spec_query]; rfl) w M handleP tStep game cAOut
    (liftHandleLoop w M handleP tStep game cAOut)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) oa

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
            (simulateQ (simPrimAdv primImpl G) oa) fuel snap) :=
  simulateQ_liftHandleLoop_gen primImpl (simPrimCoin primImpl) (fun X => X)
    (fun X => simulateQ_simPrimCoin_liftM primImpl X)
    (fun pq => (OracleSpec.query (spec := unifSpec + Prim) (.inr pq) :
      OracleComp (unifSpec + Prim) (Prim.Range pq)))
    (fun pq => by rw [simulateQ_spec_query]; rfl) w M handleP tStep game cAOut
    (liftCoinHandleLoop w M handleP tStep game cAOut)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) oa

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

private abbrev eval2Cont {ιP ιG ιW ιT : Type} {Prim : OracleSpec ιP} {G : OracleSpec ιG}
    {W_tot : OracleSpec ιW} {T : OracleSpec ιT} {In aIn aOut Out : Type}
    [BitCodec W_tot.Domain] [BitCodec (Σ q : W_tot.Domain, W_tot.Range q)]
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (ws : TwoStageWireSpec G W_tot W_tot T In Unit Unit aIn aOut Out)
    (liftH : OracleComp (unifSpec + (Prim + G)) aOut → ℕ → RAMSnapshot R.r →
      OracleComp (unifSpec + W_tot) (aOut × RAMSnapshot R.r))
    (qFuel₂ : ℕ) (mid : RAMTransducerMid (Prim + G) aOut R.r) :
    OracleComp (unifSpec + W_tot) Out :=
  match mid with
  | .done b snap =>
      evalRAMPhase (spec := W_tot) wd M R.finishP R.tFin snap
        (ws.cAOut.encode b ++ ws.cIn₂.encode ()) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)
  | .paused (.inr t) snap cont =>
      evalRAMPhase (spec := W_tot) wd M R.resumeP R.tRes snap (ws.cIn₂.encode ()) >>= fun (respBits, snap₁) =>
      liftH (cont (ws.game.decR t respBits)) qFuel₂ snap₁ >>= fun (b, snap₂) =>
      evalRAMPhase (spec := W_tot) wd M R.finishP R.tFin snap₂
        (ws.cAOut.encode b ++ ws.cIn₂.encode ()) >>= fun (outBits, _) => pure (ws.cOut.decodeOut outBits)
  | .paused (.inl _) _ _ => pure ws.cOut.defaultVal

private theorem simulateQ_liftStage1Loop_eval2_gen {ιP ιG ιW ιOut ιT : Type}
    {Prim : OracleSpec ιP} {G : OracleSpec ιG} {W_tot : OracleSpec ιW}
    {OutSpec : OracleSpec ιOut} {T : OracleSpec ιT} {In aIn aOut Out : Type}
    [BitCodec W_tot.Domain] [BitCodec (Σ q : W_tot.Domain, W_tot.Range q)]
    (primImpl : QueryImpl Prim ProbComp)
    (simOut : QueryImpl (unifSpec + W_tot) (OracleComp OutSpec))
    (liftUnif : ∀ {α}, ProbComp α → OracleComp OutSpec α)
    (hSimLiftM : ∀ {α} (X : ProbComp α), simulateQ simOut (liftM X : OracleComp (unifSpec + W_tot) α) = liftUnif X)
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
      simulateQ simOut (liftS1 oa qFuel₁ snap₀ >>= fun (_, mid) => eval2Cont R wd M ws liftH qFuel₂ mid) =
        simulateQ simOut
          (runRAMStage1Loop wd M R.handlePreP (stepFuel wd R.tPre R.tPreK ws.game)
            R.chDoneP R.tCD ws.game ws.cCh ws.cAOut
            (simulateQ (simPrimAdv primImpl G) oa) qFuel₁ snap₀ >>=
            fun r => R.eval2Kernel wd M ws r.2 () qFuel₂) := by
  have hDone : ∀ b snap₀,
      simulateQ simOut ((evalRAMPhase (spec := W_tot) wd M R.chDoneP R.tCD snap₀ (ws.cAOut.encode b) >>=
        fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done (G := Prim + G) b p.2)) >>=
          fun (_, mid) => eval2Cont R wd M ws liftH qFuel₂ mid) =
      simulateQ simOut ((evalRAMPhase (spec := W_tot) wd M R.chDoneP R.tCD snap₀ (ws.cAOut.encode b) >>=
        fun p => pure (ws.cCh.decodeOut p.1, RAMTransducerMid.done (G := G) b p.2)) >>=
          fun r => R.eval2Kernel wd M ws r.2 () qFuel₂) := fun b snap₀ => by
    rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind]
    refine bind_congr fun ⟨_, _⟩ => ?_
    dsimp only [eval2Cont, TwoStageRAMTransducer.eval2Kernel]; simp only [pure_bind, simulateQ_bind]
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
              · dsimp only [eval2Cont, TwoStageRAMTransducer.eval2Kernel]
                simp only [pure_bind]; rw [simulateQ_bind, simulateQ_bind]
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


