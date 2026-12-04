/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseKeyDet -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseValDet -- proof-setup: allow-public-import

/-!
# Pure Potential-Step & Telescoped Loop Bound for `spqrParseBlock` (`SpqrStateParsePotStep`)

Untrusted. Proves the per-iteration potential inequality `spqrBodyStepBound_le_pot` and the
telescoped parser-loop + V1-list-materialization bound `spqrLoop_steps_le` (`≤ 50 * bs.length + 1140`)
for `.spqrStateSplit` at `64 ≤ w`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePotStep

open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT loopT_zero loopT_succ)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SliceRef FlatPqState
  slotsToFlat setSlot clearRange v1MaxBytesTag v1EncTag v1DecTag SpqrMState spqrMInit spqrMFail
  spqrSkipNonEnd spqrEnterSub spqrFinishVal spqrDispatchSchema spqrFinishKey spqrMStep
  spqrMRunAux spqrMDecode)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (spqrV1ListCost
  spqrStateListCost spqrV1ListCost_slotsToFlat OrderedEnds orderedEnds_le_top ValidMsgTiers
  validMsgTiers_len ValidModeTarget SpqrMInv spqrMInv_curEnd_le spqrMInv_msgDepth_le
  spqrMInit_inv spqrMStep_preserves spqrPopAll spqrPopAll_preserves spqrMacroStep
  spqrMacroStep_preserves spqrMacroRem spqrMacroRem_step spqrMacroIter spqrMacroIter_succ_right
  spqrMacroIter_spec spqrMacroIter_full_eq spqrAuthInv spqrMStep_authInv spqrMacroIter_authInv
  spqrUcSliceInv spqrMStep_ucSliceInv spqrMacroIter_ucSliceInv spqrTargetCtxInv
  spqrMInit_targetCtxInv spqrMStep_targetCtxInv spqrMacroIter_targetCtxInv spqrFusedInv
  spqrMInit_fusedInv spqrMacroIter_fusedInv word_cross_step word_cross_mono)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseKeyDet (popRemSteps
  popTailStepBound keyDispStepBound)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseValDet (valDispStepBound
  spqrValRamOut spqrValRamOut_eq_finishVal spqrValRamOut_mode_zero spqrPopAll_valRamOut_eq
  spqrValRamOut_all_invs)

/-! ## 1. Exact shared body step bound and potential function `spqrPotTight` -/

/-- Exact Word-RAM step bound of one iteration of `spqrLoopBody` on parser state `s`. -/
@[expose] def spqrBodyStepBound (w : Nat) (bs : Bytes) (s : SpqrMState) : Nat :=
  let b := (bs.getD s.pos 0#8).toNat
  let p1 := s.pos + 1
  let rb := if 9 < w - (9 * s.pos) % w then 10 else 20
  if 128 ≤ b then
    rb + 1 + (if s.shift = 63 then 18 else 15) +
      popTailStepBound bs bs.length (spqrMStep bs bs.length s)
  else if s.shift = 63 ∧ 1 < b then
    rb + 61
  else
    let mergeSteps := if s.shift = 0 then 1 else if s.shift = 63 then 15 else 11
    let val := s.acc ||| (b <<< s.shift)
    if s.mode = 0 then
      let s1 := spqrFinishKey bs.length p1 val s
      let b2 := (bs.getD p1 0#8).toNat
      if s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd ∧ b2 < 128 then
        rb + 5 + mergeSteps + keyDispStepBound w bs val s + valDispStepBound b2 s1 +
          popTailStepBound bs bs.length (spqrValRamOut bs.length (p1 + 1) b2 s1)
      else
        let sMid := if s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd then
                      spqrMStep bs bs.length s1
                    else s1
        rb + 6 + mergeSteps + keyDispStepBound w bs val s +
          popTailStepBound bs bs.length sMid
    else
      rb + 6 + mergeSteps + valDispStepBound val s +
        popTailStepBound bs bs.length (spqrValRamOut bs.length p1 val s)

/-- Varint-continuation potential stored when `s.shift > 0`. -/
@[expose] def varintPotTight (mode shift : Nat) : Nat :=
  if shift = 0 then 0
  else if mode = 0 then (if shift = 63 then 23 else 19)
  else if mode ≤ 2 then (if shift = 63 then 29 else 25)
  else (if shift = 63 then 52 else 48)

/-- Base potential of parser state `s` (before adding `spqrStateListCost s`). -/
@[expose] def spqrBasePotTight (w topEnd : Nat) (s : SpqrMState) : Nat :=
  48 * (topEnd - s.pos) +
  10 * ((9 * topEnd) / w - (9 * s.pos) / w) +
  varintPotTight s.mode s.shift +
  16 * s.msgStk.length +
  8 * (100 - s.grpDepth) +
  16 * (4 - s.slots 19) +
  24 * (if s.pos < topEnd then 1 else 0) +
  200 * (1 - s.err)

/-- Full potential `Ψ(s) = spqrBasePotTight w topEnd s + spqrStateListCost s`. -/
@[expose] def spqrPotTight (w topEnd : Nat) (s : SpqrMState) : Nat :=
  spqrBasePotTight w topEnd s + spqrStateListCost s

theorem spqrPotTight_init_le {w : Nat} (hw : 64 ≤ w) (n : Nat) :
    spqrPotTight w n (spqrMInit n) ≤ 50 * n + 1139 := by
  unfold spqrPotTight spqrBasePotTight varintPotTight spqrStateListCost spqrMInit
  simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.sub_zero, Nat.mul_zero,
    Nat.zero_div, ↓reduceIte]
  have hq : (9 * n) / w ≤ (9 * n) / 64 := Nat.div_le_div_left hw (by decide)
  have hq64 : 64 * ((9 * n) / 64) ≤ 9 * n := Nat.mul_div_le (9 * n) 64
  split_ifs <;> omega

theorem spqrStateListCost_le_potTight (w topEnd : Nat) (s : SpqrMState) :
    spqrStateListCost s ≤ spqrPotTight w topEnd s :=
  Nat.le_add_left _ _

private theorem spqrPotTight_fail_drop {w topEnd : Nat} {s s0 : SpqrMState}
    (herr : s.err = 0) (hpos : s.pos < topEnd)
    (hgd : s.grpDepth ≤ s0.grpDepth + 1) (h19 : s.slots 19 ≤ s0.slots 19)
    (hlc : spqrStateListCost s0 ≤ spqrStateListCost s) :
    spqrPotTight w topEnd (spqrMFail topEnd s0) + 216 +
      48 * (topEnd - s.pos) + 10 * ((9 * topEnd) / w - (9 * s.pos) / w) +
      varintPotTight s.mode s.shift + 16 * s.msgStk.length ≤
    spqrPotTight w topEnd s := by
  have hlc_f : spqrStateListCost (spqrMFail topEnd s0) = spqrStateListCost s0 := rfl
  unfold spqrPotTight; rw [hlc_f]
  unfold spqrBasePotTight spqrMFail
  simp only [varintPotTight, List.length_nil, Nat.sub_self, Nat.mul_zero, lt_self_iff_false,
    hpos, herr, ↓reduceIte]
  omega

private theorem spqrPopAll_fail (bs : Bytes) (topEnd k : Nat) (s0 : SpqrMState) :
    spqrPopAll bs topEnd k (spqrMFail topEnd s0) = spqrMFail topEnd s0 := by
  cases k <;> simp [spqrPopAll, spqrMFail]

/-! ## 2. Submessage pop-tail potential bound (`popTail_pot_le`) -/

private theorem spqrMStep_pop_eq (bs : Bytes) {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hnlt : ¬ s.pos < s.curEnd) (hmd : 0 < s.msgDepth)
    (hok : s.shift = 0 ∧ s.mode = 0 ∧ s.grpDepth = 0) :
    ∃ pCtx pEnd rest, s.msgStk = (pCtx, pEnd) :: rest ∧
      spqrMStep bs topEnd s =
        { s with ctx := pCtx, curEnd := if pEnd ≤ topEnd then pEnd else topEnd,
                 msgDepth := s.msgDepth - 1, msgStk := rest } := by
  have hlen := validMsgTiers_len hinv.tiers_ok
  rcases hstk : s.msgStk with _ | ⟨⟨pCtx, pEnd⟩, rest⟩
  · rw [hstk] at hlen; simp at hlen; omega
  exact ⟨pCtx, pEnd, rest, rfl, by
    unfold spqrMStep; rw [ite_eq_right hnlt, ite_eq_left hok, hstk]; rfl⟩

private theorem spqrPopAll_nonfail_keep (bs : Bytes) {topEnd : Nat} :
    ∀ (k : Nat) {s : SpqrMState},
      SpqrMInv topEnd s → s.err = 0 →
      (s.pos < s.curEnd ∨ s.msgDepth = 0 ∨ (s.shift = 0 ∧ s.mode = 0 ∧ s.grpDepth = 0)) →
      let sOut := spqrPopAll bs topEnd k s
      sOut.err = 0 ∧ sOut.pos = s.pos ∧ sOut.mode = s.mode ∧ sOut.shift = s.shift ∧
        sOut.grpDepth = s.grpDepth ∧ sOut.slots = s.slots ∧
        spqrStateListCost sOut = spqrStateListCost s
  | 0, _, _, herr, _ => ⟨herr, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | k + 1, s, hinv, herr, hcond => by
    dsimp only [spqrPopAll]
    by_cases hp : ¬ s.pos < s.curEnd ∧ 0 < s.msgDepth
    · rw [ite_eq_left hp]
      have hok : s.shift = 0 ∧ s.mode = 0 ∧ s.grpDepth = 0 := by
        rcases hcond with hlt | hmd0 | hok
        · exact absurd hlt hp.1
        · omega
        · exact hok
      obtain ⟨_, _, _, _, hs1⟩ := spqrMStep_pop_eq bs hinv hp.1 hp.2 hok
      have hinv1 := (spqrMStep_preserves bs hinv (Or.inr hp.2)).1
      obtain ⟨he, hpo, hmo, hsh, hgd, hsl, hlc⟩ :=
        spqrPopAll_nonfail_keep bs k hinv1 (by rw [hs1]; exact herr) (Or.inr (Or.inr (by rw [hs1]; exact hok)))
      exact ⟨he, hpo.trans (by rw [hs1]), hmo.trans (by rw [hs1]), hsh.trans (by rw [hs1]),
        hgd.trans (by rw [hs1]), hsl.trans (by rw [hs1]), hlc.trans (by rw [hs1]; rfl)⟩
    · rw [ite_eq_right hp]; exact ⟨herr, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem msgDepth_zero_pos_eq_top {topEnd : Nat} {s : SpqrMState}
    (hinv : SpqrMInv topEnd s) (hnlt : ¬ s.pos < s.curEnd) (hmd0 : s.msgDepth = 0) :
    s.pos = topEnd := by
  have hnil : s.msgStk = [] :=
    List.eq_nil_of_length_eq_zero (by rw [validMsgTiers_len hinv.tiers_ok, hmd0])
  have hord := hinv.ends_ord; rw [hnil] at hord; dsimp only [OrderedEnds] at hord
  have := hinv.pos_le; omega

private theorem popRemSteps_pot_bound (bs : Bytes) {topEnd : Nat} :
    ∀ (k : Nat) {s : SpqrMState},
      SpqrMInv topEnd s → s.err = 0 →
      ¬ s.pos < s.curEnd → 0 < s.msgDepth → s.msgDepth ≤ k + 1 →
      s.shift = 0 → s.mode = 0 → s.grpDepth = 0 →
      let sOut := spqrPopAll bs topEnd (k + 1) s
      popRemSteps bs topEnd k s + 16 * sOut.msgStk.length +
        24 * (if sOut.pos < topEnd then 1 else 0) + 10 ≤
      16 * s.msgStk.length + (if s.pos < topEnd then 24 else 5)
  | 0, s, hinv, _, hnlt, hmd_pos, _, hsh, hmo, hgd => by
    obtain ⟨_, _, _, hstk, hs1⟩ := spqrMStep_pop_eq bs hinv hnlt hmd_pos ⟨hsh, hmo, hgd⟩
    simp only [spqrPopAll, hnlt, hmd_pos, not_false_eq_true, and_self, ↓reduceIte,
      popRemSteps, hs1, hstk, List.length_cons]
    split_ifs <;> omega
  | k + 1, s, hinv, herr, hnlt, hmd_pos, hmd_le, hsh, hmo, hgd => by
    obtain ⟨_, _, _, hstk, hs1⟩ := spqrMStep_pop_eq bs hinv hnlt hmd_pos ⟨hsh, hmo, hgd⟩
    have hinv1 := (spqrMStep_preserves bs hinv (Or.inr hmd_pos)).1
    set s1 := spqrMStep bs topEnd s
    have hlen1 : s1.msgStk.length + 1 = s.msgStk.length := by rw [hs1, hstk, List.length_cons]
    have hpos1 : s1.pos = s.pos := by rw [hs1]
    simp only [spqrPopAll, hnlt, hmd_pos, not_false_eq_true, and_self, ↓reduceIte, popRemSteps]
    change (if s1.pos < s1.curEnd then 6
      else if 0 < s1.msgDepth then 6 + popRemSteps bs topEnd k s1 else 7) +
      16 * (spqrPopAll bs topEnd (k + 1) s1).msgStk.length +
      24 * (if (spqrPopAll bs topEnd (k + 1) s1).pos < topEnd then 1 else 0) + 10 ≤ _
    by_cases hlt1 : s1.pos < s1.curEnd
    · have hce1 := spqrMInv_curEnd_le hinv1
      rw [ite_eq_left hlt1]
      simp only [spqrPopAll, hlt1, not_true_eq_false, false_and, ↓reduceIte]
      rw [hpos1, ite_eq_left (by omega : s.pos < topEnd), ite_eq_left (by omega : s.pos < topEnd)]
      omega
    · rw [ite_eq_right hlt1]
      by_cases hmd1 : 0 < s1.msgDepth
      · rw [ite_eq_left hmd1]
        have ih := popRemSteps_pot_bound bs k hinv1 (by rw [hs1]; exact herr) hlt1 hmd1
          (by rw [hs1]; dsimp only; omega) (by rw [hs1]; exact hsh)
          (by rw [hs1]; exact hmo) (by rw [hs1]; exact hgd)
        dsimp only at ih; rw [hpos1] at ih; omega
      · have hmd1_z : s1.msgDepth = 0 := by omega
        have htop := msgDepth_zero_pos_eq_top hinv1 hlt1 hmd1_z
        rw [ite_eq_right hmd1]
        simp only [spqrPopAll, hmd1_z, lt_self_iff_false, and_false, ↓reduceIte, htop,
          show ¬ s.pos < topEnd by omega]
        omega

private theorem popTail_pot_le (bs : Bytes) {w topEnd : Nat} {sMid : SpqrMState}
    (hinv : SpqrMInv topEnd sMid) (herr : sMid.err = 0) :
    popTailStepBound bs topEnd sMid +
      spqrPotTight w topEnd (spqrPopAll bs topEnd 4 sMid) ≤
    25 + 48 * (topEnd - sMid.pos) + 10 * ((9 * topEnd) / w - (9 * sMid.pos) / w) +
      varintPotTight sMid.mode sMid.shift + 16 * sMid.msgStk.length +
      8 * (100 - sMid.grpDepth) + 16 * (4 - sMid.slots 19) + 200 + spqrStateListCost sMid := by
  unfold popTailStepBound; rw [ite_eq_right (not_not.mpr herr)]
  by_cases hlt : sMid.pos < sMid.curEnd
  · simp only [hlt, spqrPopAll, not_true_eq_false, false_and, ↓reduceIte]
    unfold spqrPotTight spqrBasePotTight; rw [herr]; split_ifs <;> omega
  · rw [ite_eq_right hlt]
    by_cases hmd0 : sMid.msgDepth = 0
    · have hptop := msgDepth_zero_pos_eq_top hinv hlt hmd0
      simp only [hmd0, hlt, spqrPopAll, lt_self_iff_false, and_false, ↓reduceIte]
      unfold spqrPotTight spqrBasePotTight; rw [herr, hptop]
      simp only [lt_self_iff_false, ↓reduceIte, Nat.mul_zero]; omega
    · rw [ite_eq_right hmd0]
      have hmd_pos : 0 < sMid.msgDepth := by omega
      by_cases hok : sMid.shift = 0 ∧ sMid.mode = 0 ∧ sMid.grpDepth = 0
      · rw [ite_eq_right (not_not.mpr hok)]
        have hrem := popRemSteps_pot_bound bs 3 hinv herr hlt hmd_pos (spqrMInv_msgDepth_le hinv)
          hok.1 hok.2.1 hok.2.2
        obtain ⟨he', hpo', hmo', hsh', hgd', hsl', hlc'⟩ :=
          spqrPopAll_nonfail_keep bs 4 hinv herr (Or.inr (Or.inr hok))
        dsimp only at hrem; rw [show (3 + 1 : Nat) = 4 from rfl, hpo'] at hrem
        unfold spqrPotTight spqrBasePotTight
        rw [he', hpo', hmo', hsh', hgd', hsl', hlc']
        split_ifs at * <;> omega
      · rw [ite_eq_left hok]
        have hpfail : spqrPopAll bs topEnd 4 sMid = spqrMFail topEnd sMid := by
          simp only [spqrPopAll, hlt, not_false_eq_true, hmd_pos, and_self, ↓reduceIte]
          rw [show spqrMStep bs topEnd sMid = spqrMFail topEnd sMid by
            unfold spqrMStep; rw [ite_eq_right hlt, ite_eq_right hok]]
          exact spqrPopAll_fail bs topEnd 3 sMid
        have hlc_f : spqrStateListCost (spqrMFail topEnd sMid) = spqrStateListCost sMid := rfl
        rw [hpfail]; unfold spqrPotTight; rw [hlc_f]
        unfold spqrBasePotTight spqrMFail
        simp only [varintPotTight, List.length_nil, Nat.sub_self, Nat.mul_zero, lt_self_iff_false, ↓reduceIte]
        omega

/-! ## 3. Value-dispatch + pop-tail potential bound (`valDisp_and_pop_pot_le`) -/

private theorem spqrEnterSub_slots19_listCost {p1 val : Nat} {s0 : SpqrMState}
    (h19_le : s0.slots 19 ≤ 4) :
    let s1 := spqrEnterSub p1 val s0
    spqrStateListCost s1 ≤ spqrStateListCost s0 ∧
    (if s0.target = 6 ∧ s0.slots 19 < 4 then
       16 * (4 - s1.slots 19) + 16 = 16 * (4 - s0.slots 19)
     else
       s1.slots 19 = s0.slots 19) := by
  unfold spqrEnterSub; dsimp only
  rcases (show s0.target = 1 ∨ s0.target = 2 ∨ s0.target = 3 ∨ s0.target = 4 ∨ s0.target = 5 ∨
      s0.target = 6 ∨ s0.target = 7 ∨ s0.target = 8 ∨ s0.target = 9 ∨ s0.target = 10 ∨
      s0.target = 11 ∨ s0.target = 12 ∨ (s0.target = 0 ∨ 13 ≤ s0.target) by omega) with
    h | h | h | h | h | h | h | h | h | h | h | h | h
  · simp [h, spqrStateListCost, setSlot]
  · simp [h, spqrStateListCost, setSlot]
  · simp [h, spqrStateListCost, setSlot]
  · simp [h, spqrStateListCost, setSlot]
  · simp [h, spqrStateListCost, setSlot]
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, true_and, spqrStateListCost, le_refl, clearRange, setSlot,
      Function.update_apply]
    split_ifs <;> omega
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, false_and]
    split_ifs <;> simp [spqrStateListCost, setSlot, clearRange]
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, false_and, spqrStateListCost, le_refl, true_and, setSlot]
    exact Function.update_of_ne (by omega) _ _
  · simp only [h, Nat.reduceEqDiff, ↓reduceIte, false_and, spqrStateListCost, le_refl, true_and, setSlot]
    exact Function.update_of_ne (by omega) _ _
  · simp [h, spqrStateListCost, setSlot]
  · simp [h, spqrStateListCost, setSlot]
  · simp [h, spqrStateListCost, setSlot]
  · have hne : ∀ k, 1 ≤ k → k ≤ 12 → s0.target ≠ k := fun k h1 h2 => by omega
    simp [hne 1 (by decide) (by decide), hne 2 (by decide) (by decide), hne 3 (by decide) (by decide),
      hne 4 (by decide) (by decide), hne 5 (by decide) (by decide), hne 6 (by decide) (by decide),
      hne 7 (by decide) (by decide), hne 8 (by decide) (by decide), hne 9 (by decide) (by decide),
      hne 10 (by decide) (by decide), hne 11 (by decide) (by decide), hne 12 (by decide) (by decide),
      spqrStateListCost, setSlot]

private theorem spqrEnterSub_basic_fields (p1 val : Nat) (s0 : SpqrMState) :
    (spqrEnterSub p1 val s0).err = s0.err ∧ (spqrEnterSub p1 val s0).pos = p1 ∧
    (spqrEnterSub p1 val s0).curEnd = p1 + val ∧ (spqrEnterSub p1 val s0).shift = s0.shift ∧
    (spqrEnterSub p1 val s0).grpDepth = s0.grpDepth ∧
    (spqrEnterSub p1 val s0).msgStk.length = s0.msgStk.length + 1 := by
  unfold spqrEnterSub; dsimp only
  rcases (show s0.target = 1 ∨ s0.target = 2 ∨ s0.target = 3 ∨ s0.target = 4 ∨ s0.target = 5 ∨
      s0.target = 6 ∨ s0.target = 7 ∨ s0.target = 8 ∨ s0.target = 9 ∨ s0.target = 10 ∨
      s0.target = 11 ∨ s0.target = 12 ∨ (s0.target = 0 ∨ 13 ≤ s0.target) by omega) with
    h | h | h | h | h | h | h | h | h | h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]; split_ifs <;> simp
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · have hne : ∀ k, 1 ≤ k → k ≤ 12 → s0.target ≠ k := fun k h1 h2 => by omega
    simp [hne 1 (by decide) (by decide), hne 2 (by decide) (by decide), hne 3 (by decide) (by decide),
      hne 4 (by decide) (by decide), hne 5 (by decide) (by decide), hne 6 (by decide) (by decide),
      hne 7 (by decide) (by decide), hne 8 (by decide) (by decide), hne 9 (by decide) (by decide),
      hne 10 (by decide) (by decide), hne 11 (by decide) (by decide), hne 12 (by decide) (by decide)]

private theorem valDisp_fail_le {w : Nat} (bs : Bytes) {sPre : SpqrMState} {val : Nat}
    (hvd : valDispStepBound val sPre ≤ 26)
    (hsV : spqrValRamOut bs.length (sPre.pos + 1) val sPre =
      spqrMFail bs.length { sPre with pos := sPre.pos + 1, acc := 0, shift := 0, mode := 0 }) :
    valDispStepBound val sPre +
      popTailStepBound bs bs.length (spqrValRamOut bs.length (sPre.pos + 1) val sPre) +
      spqrPotTight w bs.length (spqrPopAll bs bs.length 4
        (spqrValRamOut bs.length (sPre.pos + 1) val sPre)) ≤
    (if sPre.mode ≤ 2 then 45 else 80) + 48 * (bs.length - (sPre.pos + 1)) +
      10 * ((9 * bs.length) / w - (9 * (sPre.pos + 1)) / w) + 16 * sPre.msgStk.length +
      8 * (100 - sPre.grpDepth) + 16 * (4 - sPre.slots 19) + 200 + spqrStateListCost sPre := by
  rw [hsV, spqrPopAll_fail]
  have hpt : popTailStepBound bs bs.length (spqrMFail bs.length
      { sPre with pos := sPre.pos + 1, acc := 0, shift := 0, mode := 0 }) = 6 := by
    simp [popTailStepBound, spqrMFail]
  rw [hpt]; unfold spqrPotTight spqrBasePotTight
  dsimp only [spqrMFail, spqrStateListCost]
  simp only [varintPotTight, List.length_nil, Nat.sub_self, Nat.mul_zero, lt_self_iff_false, ↓reduceIte]
  split_ifs <;> omega

private theorem valDisp_pop_close {w : Nat} (bs : Bytes) {sPre : SpqrMState} {val adv dl : Nat}
    (hInvV : SpqrMInv bs.length (spqrValRamOut bs.length (sPre.pos + 1) val sPre))
    (herrV : (spqrValRamOut bs.length (sPre.pos + 1) val sPre).err = 0)
    (hposV : (spqrValRamOut bs.length (sPre.pos + 1) val sPre).pos = sPre.pos + 1 + adv)
    (hadv : sPre.pos + 1 + adv ≤ bs.length)
    (hshV : (spqrValRamOut bs.length (sPre.pos + 1) val sPre).shift = 0)
    (hgdV : (spqrValRamOut bs.length (sPre.pos + 1) val sPre).grpDepth = sPre.grpDepth)
    (hstkV : (spqrValRamOut bs.length (sPre.pos + 1) val sPre).msgStk = sPre.msgStk)
    (hs19V : (spqrValRamOut bs.length (sPre.pos + 1) val sPre).slots 19 = sPre.slots 19)
    (hlcV : spqrStateListCost (spqrValRamOut bs.length (sPre.pos + 1) val sPre) ≤
      spqrStateListCost sPre + dl)
    (hd : valDispStepBound val sPre + 25 + dl ≤ (if sPre.mode ≤ 2 then 45 else 80) + 48 * adv) :
    valDispStepBound val sPre +
      popTailStepBound bs bs.length (spqrValRamOut bs.length (sPre.pos + 1) val sPre) +
      spqrPotTight w bs.length (spqrPopAll bs bs.length 4
        (spqrValRamOut bs.length (sPre.pos + 1) val sPre)) ≤
    (if sPre.mode ≤ 2 then 45 else 80) + 48 * (bs.length - (sPre.pos + 1)) +
      10 * ((9 * bs.length) / w - (9 * (sPre.pos + 1)) / w) + 16 * sPre.msgStk.length +
      8 * (100 - sPre.grpDepth) + 16 * (4 - sPre.slots 19) + 200 + spqrStateListCost sPre := by
  have hpop := popTail_pot_le bs (w := w) hInvV herrV
  rw [hposV, spqrValRamOut_mode_zero, hshV, hgdV, hstkV, hs19V] at hpop
  simp only [varintPotTight, ↓reduceIte] at hpop
  have hwc := word_cross_mono (w := w) (topEnd := bs.length) (p1 := sPre.pos + 1)
    (p2 := sPre.pos + 1 + adv) (by omega)
  omega

private theorem valDisp_and_pop_pot_le (bs : Bytes) {w : Nat} {sPre : SpqrMState} (val : Nat)
    (hInv : SpqrMInv bs.length sPre)
    (hF_inv : SpqrMInv bs.length (spqrFinishVal bs.length (sPre.pos + 1) val sPre))
    (hF_auth : spqrAuthInv (spqrFinishVal bs.length (sPre.pos + 1) val sPre))
    (hF_uc : spqrUcSliceInv (spqrFinishVal bs.length (sPre.pos + 1) val sPre))
    (hF_tc : spqrTargetCtxInv (spqrFinishVal bs.length (sPre.pos + 1) val sPre))
    (herr : sPre.err = 0) (hm_ne0 : sPre.mode ≠ 0) (hlt : sPre.pos < sPre.curEnd) :
    valDispStepBound val sPre +
      popTailStepBound bs bs.length (spqrValRamOut bs.length (sPre.pos + 1) val sPre) +
      spqrPotTight w bs.length (spqrPopAll bs bs.length 4
        (spqrValRamOut bs.length (sPre.pos + 1) val sPre)) ≤
    (if sPre.mode ≤ 2 then 45 else 80) + 48 * (bs.length - (sPre.pos + 1)) +
      10 * ((9 * bs.length) / w - (9 * (sPre.pos + 1)) / w) + 16 * sPre.msgStk.length +
      8 * (100 - sPre.grpDepth) + 16 * (4 - sPre.slots 19) + 200 + spqrStateListCost sPre := by
  set p1 := sPre.pos + 1
  set sV := spqrValRamOut bs.length p1 val sPre
  have hce := spqrMInv_curEnd_le hInv
  have hmt := hInv.mt_ok
  have hInvV : SpqrMInv bs.length sV :=
    (spqrValRamOut_all_invs bs hInv hF_inv hF_auth hF_uc hF_tc).1
  have hm_le8 : sPre.mode ≤ 8 := hmt.1
  rcases (show sPre.mode = 1 ∨ sPre.mode = 2 ∨ sPre.mode = 3 ∨ sPre.mode = 4 ∨
      sPre.mode = 5 ∨ sPre.mode = 6 ∨ sPre.mode = 7 ∨ sPre.mode = 8 by omega) with
    hm | hm | hm | hm | hm | hm | hm | hm
  · have hsV : spqrValRamOut bs.length (sPre.pos + 1) val sPre = { sPre with pos := p1, acc := 0, shift := 0, mode := 0 } := by
      simp [spqrValRamOut, spqrFinishVal, hm, p1]
    exact valDisp_pop_close bs (adv := 0) (dl := 0) hInvV (by rw [hsV]; exact herr)
      (by rw [hsV]) (by omega) (by rw [hsV]) (by rw [hsV]) (by rw [hsV]) (by rw [hsV])
      (by rw [hsV]; exact le_rfl) (by simp [valDispStepBound, hm])
  · by_cases hov : sPre.curEnd - p1 < val
    · exact valDisp_fail_le bs (by simp [valDispStepBound, hm, hov, p1])
        (by simp [spqrValRamOut, spqrFinishVal, hm, hov, p1])
    · have hsV : spqrValRamOut bs.length (sPre.pos + 1) val sPre = { sPre with pos := p1 + val, acc := 0, shift := 0, mode := 0 } := by
        simp [spqrValRamOut, spqrFinishVal, hm, hov, p1]
      exact valDisp_pop_close bs (adv := val) (dl := 0) hInvV (by rw [hsV]; exact herr)
        (by rw [hsV]) (by omega) (by rw [hsV]) (by rw [hsV]) (by rw [hsV]) (by rw [hsV])
        (by rw [hsV]; exact le_rfl) (by simp [valDispStepBound, hm, hov, p1]; split_ifs <;> omega)
  · by_cases hov : sPre.curEnd - p1 < val
    · exact valDisp_fail_le bs (by simp [valDispStepBound, hm, hov, p1])
        (by simp [spqrValRamOut, spqrFinishVal, hm, hov, p1])
    · set s0 := { sPre with pos := p1, acc := 0, shift := 0, mode := 0 }
      obtain ⟨hlc_ent, hs19_ent⟩ := spqrEnterSub_slots19_listCost (p1 := p1) (val := val)
        (s0 := s0) hInv.link_cnt.1
      obtain ⟨herr_ent, hpos_ent, hce_ent, hsh_ent, hgd_ent, hstk_ent⟩ :=
        spqrEnterSub_basic_fields p1 val s0
      have hfv3 : spqrFinishVal bs.length p1 val sPre = spqrEnterSub p1 val s0 := by
        simp [spqrFinishVal, hm, hov, s0]
      by_cases hv0 : val = 0
      · have hsV : sV =
            { spqrEnterSub p1 val s0 with ctx := sPre.ctx, curEnd := sPre.curEnd, msgDepth := sPre.msgDepth, msgStk := sPre.msgStk } := by
          dsimp only [sV, spqrValRamOut]; rw [ite_eq_left ⟨hm, hov, hv0⟩, hfv3]
        have hpop := popTail_pot_le bs (w := w) hInvV (by rw [hsV]; exact herr_ent.trans herr)
        have hlcV : spqrStateListCost sV = spqrStateListCost (spqrEnterSub p1 val s0) := by rw [hsV]; rfl
        rw [show sV.pos = p1 by rw [hsV]; exact hpos_ent, spqrValRamOut_mode_zero,
          show sV.shift = 0 by rw [hsV]; exact hsh_ent,
          show sV.grpDepth = sPre.grpDepth by rw [hsV]; exact hgd_ent,
          show sV.msgStk = sPre.msgStk by rw [hsV],
          show sV.slots 19 = (spqrEnterSub p1 val s0).slots 19 by rw [hsV], hlcV] at hpop
        simp only [varintPotTight, ↓reduceIte] at hpop
        have hvd_le : valDispStepBound val sPre ≤ if sPre.target = 6 ∧ sPre.slots 19 < 4 then 34 else 33 := by
          simp [valDispStepBound, hm, hv0]; split_ifs <;> omega
        rw [hm]; simp only [Nat.reduceLeDiff, ↓reduceIte]
        change spqrStateListCost (spqrEnterSub p1 val s0) ≤ spqrStateListCost sPre at hlc_ent
        rw [show s0.slots 19 = sPre.slots 19 from rfl, show s0.target = sPre.target from rfl] at hs19_ent
        split_ifs at hs19_ent hvd_le <;> omega
      · have hsV : sV = spqrEnterSub p1 val s0 := by
          dsimp only [sV]; rw [spqrValRamOut_eq_finishVal (fun h => hv0 h.2.2), hfv3]
        have hltV : sV.pos < sV.curEnd := by rw [hsV, hpos_ent, hce_ent]; omega
        have herrV : sV.err = 0 := by rw [hsV]; exact herr_ent.trans herr
        have hptV : popTailStepBound bs bs.length sV = 1 := by
          unfold popTailStepBound; rw [ite_eq_right (not_not.mpr herrV), ite_eq_left hltV]
        rw [show spqrPopAll bs bs.length 4 sV = sV by simp [spqrPopAll, hltV], hptV]
        unfold spqrPotTight spqrBasePotTight
        rw [herrV, show sV.pos = p1 by rw [hsV]; exact hpos_ent, spqrValRamOut_mode_zero,
          show sV.shift = 0 by rw [hsV]; exact hsh_ent,
          show sV.grpDepth = sPre.grpDepth by rw [hsV]; exact hgd_ent,
          show sV.msgStk.length = sPre.msgStk.length + 1 by rw [hsV]; exact hstk_ent, hsV]
        simp only [varintPotTight, ↓reduceIte]
        have hvd_le : valDispStepBound val sPre ≤ if sPre.target = 6 ∧ sPre.slots 19 < 4 then 40 else 39 := by
          simp [valDispStepBound, hm]; split_ifs <;> omega
        rw [hm]; simp only [Nat.reduceLeDiff, ↓reduceIte]
        change spqrStateListCost (spqrEnterSub p1 val s0) ≤ spqrStateListCost sPre at hlc_ent
        rw [show s0.slots 19 = sPre.slots 19 from rfl, show s0.target = sPre.target from rfl] at hs19_ent
        split_ifs at hs19_ent hvd_le ⊢ <;> omega
  · have htne : sPre.target ≠ 19 := by have := hmt.2.2.2.1 hm; omega
    have hsV : spqrValRamOut bs.length (sPre.pos + 1) val sPre =
        { sPre with pos := p1, acc := 0, shift := 0, mode := 0, slots := setSlot sPre.slots sPre.target (val % 2 ^ 32) } := by
      simp [spqrValRamOut, spqrFinishVal, hm, p1]
    exact valDisp_pop_close bs (adv := 0) (dl := 0) hInvV (by rw [hsV]; exact herr)
      (by rw [hsV]) (by omega) (by rw [hsV]) (by rw [hsV]) (by rw [hsV])
      (by rw [hsV]; exact Function.update_of_ne htne.symm _ _) (by rw [hsV]; exact le_rfl)
      (by simp [valDispStepBound, hm])
  · have htne : sPre.target ≠ 19 := by have := hmt.2.2.2.2.1 hm; omega
    have hsV : spqrValRamOut bs.length (sPre.pos + 1) val sPre =
        { sPre with pos := p1, acc := 0, shift := 0, mode := 0, slots := setSlot sPre.slots sPre.target val } := by
      simp [spqrValRamOut, spqrFinishVal, hm, p1]
    exact valDisp_pop_close bs (adv := 0) (dl := 0) hInvV (by rw [hsV]; exact herr)
      (by rw [hsV]) (by omega) (by rw [hsV]) (by rw [hsV]) (by rw [hsV])
      (by rw [hsV]; exact Function.update_of_ne htne.symm _ _) (by rw [hsV]; exact le_rfl)
      (by simp [valDispStepBound, hm])
  · have htne : sPre.target ≠ 19 := by have := hmt.2.2.2.2.2.1 hm; omega
    have hsV : spqrValRamOut bs.length (sPre.pos + 1) val sPre =
        { sPre with pos := p1, acc := 0, shift := 0, mode := 0, slots := setSlot sPre.slots sPre.target (if val = 0 then 0 else 1) } := by
      simp [spqrValRamOut, spqrFinishVal, hm, p1]
    exact valDisp_pop_close bs (adv := 0) (dl := 0) hInvV (by rw [hsV]; exact herr)
      (by rw [hsV]) (by omega) (by rw [hsV]) (by rw [hsV]) (by rw [hsV])
      (by rw [hsV]; exact Function.update_of_ne htne.symm _ _) (by rw [hsV]; exact le_rfl)
      (by simp [valDispStepBound, hm])
  · by_cases hov : sPre.curEnd - p1 < val
    · exact valDisp_fail_le bs (by simp [valDispStepBound, hm, hov, p1])
        (by simp [spqrValRamOut, spqrFinishVal, hm, hov, p1])
    · have htne : sPre.target ≠ 19 ∧ sPre.target + 1 ≠ 19 := by have := hmt.2.2.2.2.2.2.1 hm; omega
      have hsV : spqrValRamOut bs.length (sPre.pos + 1) val sPre =
          { sPre with pos := p1 + val, acc := 0, shift := 0, mode := 0, slots := setSlot (setSlot sPre.slots sPre.target p1) (sPre.target + 1) val } := by
        simp [spqrValRamOut, spqrFinishVal, hm, hov, p1]
      exact valDisp_pop_close bs (adv := val) (dl := 0) hInvV (by rw [hsV]; exact herr)
        (by rw [hsV]) (by omega) (by rw [hsV]) (by rw [hsV]) (by rw [hsV])
        (by rw [hsV]; dsimp only [setSlot]; rw [Function.update_of_ne htne.2.symm, Function.update_of_ne htne.1.symm])
        (by rw [hsV]; exact le_rfl) (by simp [valDispStepBound, hm, hov, p1]; split_ifs <;> omega)
  · by_cases hov : sPre.curEnd - p1 < val
    · exact valDisp_fail_le bs (by simp [valDispStepBound, hm, hov, p1])
        (by simp [spqrValRamOut, spqrFinishVal, hm, hov, p1])
    · have hsV : spqrValRamOut bs.length (sPre.pos + 1) val sPre =
          let s0 := { sPre with pos := p1, acc := 0, shift := 0, mode := 0 }
          let sl : SliceRef := ⟨p1, val⟩
          if sPre.target = 0 then { s0 with pos := p1 + val, encPtsRev := sl :: sPre.encPtsRev }
          else if sPre.target = 1 then { s0 with pos := p1 + val, encPolysRev := sl :: sPre.encPolysRev }
          else { s0 with pos := p1 + val, decPtsRev := sl :: sPre.decPtsRev } := by
        rw [show sPre.pos + 1 = p1 from rfl, spqrValRamOut_eq_finishVal (by omega)]
        simp [spqrFinishVal, hm, hov]
      exact valDisp_pop_close bs (adv := val) (dl := 17 + val) hInvV
        (by rw [hsV]; dsimp only; split_ifs <;> exact herr)
        (by rw [hsV]; dsimp only; split_ifs <;> rfl) (by omega)
        (by rw [hsV]; dsimp only; split_ifs <;> rfl)
        (by rw [hsV]; dsimp only; split_ifs <;> rfl)
        (by rw [hsV]; dsimp only; split_ifs <;> rfl)
        (by rw [hsV]; dsimp only; split_ifs <;> rfl)
        (by rw [hsV]; dsimp only; split_ifs <;> (simp only [spqrStateListCost, List.length_cons, List.map_cons, List.sum_cons]; omega))
        (by simp [valDispStepBound, hm, hov, p1]; split_ifs <;> omega)

/-! ## 4. Key-dispatch structural facts -/

private theorem spqrSkipNonEnd_mode_le_two' {topEnd p1 tag wt : Nat} {s0 : SpqrMState}
    (hm0 : s0.mode = 0) :
    (spqrSkipNonEnd topEnd p1 tag wt s0).mode ≤ 2 := by
  unfold spqrSkipNonEnd; split_ifs <;> simp [spqrMFail, hm0]

private theorem spqrDispatchSchema_cases {topEnd p1 tag wt : Nat} {s0 : SpqrMState} :
    (∃ m tgt vt,
      spqrDispatchSchema topEnd p1 tag wt s0 =
        { s0 with mode := m, target := tgt, nextVarTag := vt } ∧ 3 ≤ m ∧ tag ≤ 11) ∨
    spqrDispatchSchema topEnd p1 tag wt s0 = spqrMFail topEnd s0 ∨
    (wt ≠ 4 ∧ spqrDispatchSchema topEnd p1 tag wt s0 = spqrSkipNonEnd topEnd p1 tag wt s0) := by
  have het : v1EncTag (s0.slots 81) ≤ 2 := by unfold v1EncTag; split <;> decide
  have hdt : v1DecTag (s0.slots 81) ≤ 3 := by unfold v1DecTag; split <;> decide
  have hmt : v1MaxBytesTag (s0.slots 81) ≤ 11 := by unfold v1MaxBytesTag; split <;> decide
  let P (r : SpqrMState) : Prop :=
    (∃ m tgt vt, r = { s0 with mode := m, target := tgt, nextVarTag := vt } ∧ 3 ≤ m ∧ tag ≤ 11) ∨
    r = spqrMFail topEnd s0 ∨ (wt ≠ 4 ∧ r = spqrSkipNonEnd topEnd p1 tag wt s0)
  change P (spqrDispatchSchema topEnd p1 tag wt s0)
  have hskip : P (if wt = 4 then spqrMFail topEnd s0
      else if s0.msgDepth + s0.grpDepth = 100 then spqrMFail topEnd s0
      else spqrSkipNonEnd topEnd p1 tag wt s0) := by
    split_ifs with h4 h100
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨h4, rfl⟩)
  have hrv : ∀ m tgt, 3 ≤ m → tag ≤ 11 →
      P (if wt = 0 then { s0 with mode := m, target := tgt } else spqrMFail topEnd s0) :=
    fun m tgt hm ht => by split_ifs <;> [exact Or.inl ⟨m, tgt, s0.nextVarTag, rfl, hm, ht⟩; exact Or.inr (Or.inl rfl)]
  have hrl : ∀ m tgt, 3 ≤ m → tag ≤ 11 →
      P (if wt = 2 then { s0 with mode := m, target := tgt } else spqrMFail topEnd s0) :=
    fun m tgt hm ht => by split_ifs <;> [exact Or.inl ⟨m, tgt, s0.nextVarTag, rfl, hm, ht⟩; exact Or.inr (Or.inl rfl)]
  have hite : ∀ {c : Prop} [Decidable c] {a b : SpqrMState}, (c → P a) → (¬ c → P b) → P (if c then a else b) :=
    fun ha hb => by split_ifs with h; exact ha h; exact hb h
  unfold spqrDispatchSchema; dsimp only
  repeat' (first
    | exact hskip
    | exact hrv _ _ (by decide) (by omega)
    | exact hrl _ _ (by decide) (by omega)
    | exact Or.inl ⟨_, _, _, rfl, by decide, by omega⟩
    | exact Or.inr (Or.inl rfl)
    | (apply hite <;> intro _))

private theorem spqrFinishKey_cases {topEnd p1 key : Nat} {s : SpqrMState} :
    let s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }
    let s1 := spqrFinishKey topEnd p1 key s
    s1 = spqrMFail topEnd s0 ∨
    (s.grpDepth = 0 ∧ ∃ m tgt vt,
      s1 = { s0 with mode := m, target := tgt, nextVarTag := vt } ∧ 3 ≤ m ∧ key < 126) ∨
    (s.grpDepth ≠ 0 ∧ (key &&& 7) = 4 ∧ s1 = { s0 with grpDepth := s.grpDepth - 1, grpStk := s.grpStk.tail }) ∨
    ((key &&& 7) ≤ 5 ∧ (key &&& 7) ≠ 4 ∧ s1 = spqrSkipNonEnd topEnd p1 (key >>> 3) (key &&& 7) s0) := by
  dsimp only; unfold spqrFinishKey; dsimp only
  split_ifs with hk8 hhi hwt hgd hwt4 htag hd100
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · rcases spqrDispatchSchema_cases (topEnd := topEnd) (p1 := p1) (tag := key >>> 3)
        (wt := key &&& 7) (s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }) with
      ⟨m, tgt, vt, hd, hm3, htag11⟩ | hd | ⟨hne4, hd⟩
    · have hdiv : key >>> 3 = key / 8 := by rw [Nat.shiftRight_eq_div_pow]
      have hmod : key &&& 7 = key % 8 := by simpa using and_two_pow_sub_one key 3
      exact Or.inr (Or.inl ⟨hgd, m, tgt, vt, hd, hm3, by omega⟩)
    · exact Or.inl hd
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, hne4, hd⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hgd, hwt4, rfl⟩))
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, hwt4, rfl⟩))

private theorem spqrFinishKey_key_lt126_of_mode_ge3 {topEnd p1 key : Nat} {s : SpqrMState}
    (hm3 : 3 ≤ (spqrFinishKey topEnd p1 key s).mode) : key < 126 := by
  rcases spqrFinishKey_cases (topEnd := topEnd) (p1 := p1) (key := key) (s := s) with
    h | ⟨_, _, _, _, h, _, hk⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · rw [h] at hm3; simp [spqrMFail] at hm3
  · exact hk
  · rw [h] at hm3; simp at hm3
  · rw [h] at hm3
    have := spqrSkipNonEnd_mode_le_two' (topEnd := topEnd) (p1 := p1) (tag := key >>> 3)
      (wt := key &&& 7) (s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }) rfl
    omega

private theorem spqrFinishKey_key_lt126_of_lt128 {topEnd p1 key : Nat} {s : SpqrMState}
    (hk128 : key < 128) (herr : (spqrFinishKey topEnd p1 key s).err = 0) : key < 126 := by
  by_contra hge
  rcases (show key = 126 ∨ key = 127 by omega) with rfl | rfl <;>
    simp [spqrFinishKey, spqrMFail] at herr

private theorem spqrFinishKey_wt_ne34_of_grp_pos {topEnd p1 key : Nat} {s : SpqrMState}
    (hgd0 : s.grpDepth ≠ 0) (hm_ne : (spqrFinishKey topEnd p1 key s).mode ≠ 0) :
    (key &&& 7) ≠ 4 ∧ (key &&& 7) ≠ 3 := by
  rcases spqrFinishKey_cases (topEnd := topEnd) (p1 := p1) (key := key) (s := s) with
    h | ⟨hg, _⟩ | ⟨_, _, h⟩ | ⟨_, hne4, h⟩
  · rw [h] at hm_ne; simp [spqrMFail] at hm_ne
  · exact absurd hg hgd0
  · rw [h] at hm_ne; simp at hm_ne
  · rw [h] at hm_ne; refine ⟨hne4, fun hw3 => ?_⟩; simp [spqrSkipNonEnd, hw3] at hm_ne

private theorem spqrFinishKey_nonfail_keep {topEnd p1 key : Nat} {s : SpqrMState}
    (herr : (spqrFinishKey topEnd p1 key s).err = 0) :
    let s1 := spqrFinishKey topEnd p1 key s
    s1.curEnd = s.curEnd ∧ s1.msgDepth = s.msgDepth ∧ s1.msgStk = s.msgStk ∧
      s1.shift = 0 ∧ s1.slots = s.slots ∧ spqrStateListCost s1 = spqrStateListCost s := by
  dsimp only
  rcases spqrFinishKey_cases (topEnd := topEnd) (p1 := p1) (key := key) (s := s) with
    h | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · rw [h] at herr; simp [spqrMFail] at herr
  · rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [h] at herr ⊢; unfold spqrSkipNonEnd at herr ⊢
    split_ifs at herr ⊢ <;> first | (simp [spqrMFail] at herr; done) | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem spqrFinishKey_mode_ne0_keep {topEnd p1 key : Nat} {s : SpqrMState}
    (hm_ne : (spqrFinishKey topEnd p1 key s).mode ≠ 0) :
    (spqrFinishKey topEnd p1 key s).pos = p1 ∧ (spqrFinishKey topEnd p1 key s).grpDepth = s.grpDepth := by
  rcases spqrFinishKey_cases (topEnd := topEnd) (p1 := p1) (key := key) (s := s) with
    h | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · rw [h] at hm_ne; simp [spqrMFail] at hm_ne
  · rw [h]; exact ⟨rfl, rfl⟩
  · rw [h] at hm_ne; simp at hm_ne
  · rw [h] at hm_ne ⊢; unfold spqrSkipNonEnd at hm_ne ⊢
    split_ifs at hm_ne ⊢ <;> first | exact ⟨rfl, rfl⟩ | (simp [spqrMFail] at hm_ne; done)

private theorem spqrFinishKey_err_ne0_eq_fail {topEnd p1 key : Nat} {s : SpqrMState}
    (herr0 : s.err = 0) (herr1 : (spqrFinishKey topEnd p1 key s).err ≠ 0) :
    spqrFinishKey topEnd p1 key s =
      spqrMFail topEnd { s with pos := p1, acc := 0, shift := 0, mode := 0 } := by
  rcases spqrFinishKey_cases (topEnd := topEnd) (p1 := p1) (key := key) (s := s) with
    h | ⟨_, _, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact h
  · rw [h] at herr1; exact absurd herr0 herr1
  · rw [h] at herr1; exact absurd herr0 herr1
  · rw [h] at herr1 ⊢; unfold spqrSkipNonEnd at herr1 ⊢
    split_ifs at herr1 ⊢ <;> first | rfl | exact absurd herr0 herr1

private theorem spqrFinishKey_mode0_cases {topEnd p1 key : Nat} {s : SpqrMState}
    (herr : (spqrFinishKey topEnd p1 key s).err = 0)
    (hm0 : (spqrFinishKey topEnd p1 key s).mode = 0) :
    let s1 := spqrFinishKey topEnd p1 key s
    let wt := key &&& 7
    (wt = 3 ∧ s1.pos = p1 ∧ s1.grpDepth = s.grpDepth + 1) ∨
    (wt = 4 ∧ 0 < s.grpDepth ∧ s1.pos = p1 ∧ s1.grpDepth + 1 = s.grpDepth) ∨
    (wt = 5 ∧ p1 + 4 ≤ s.curEnd ∧ s1.pos = p1 + 4 ∧ s1.grpDepth = s.grpDepth) ∨
    (wt = 1 ∧ p1 + 8 ≤ s.curEnd ∧ s1.pos = p1 + 8 ∧ s1.grpDepth = s.grpDepth) := by
  dsimp only
  rcases spqrFinishKey_cases (topEnd := topEnd) (p1 := p1) (key := key) (s := s) with
    h | ⟨_, _, _, _, h, hm3, _⟩ | ⟨hgd, hwt4, h⟩ | ⟨hwt5, hne4, h⟩
  · rw [h] at herr; simp [spqrMFail] at herr
  · rw [h] at hm0; dsimp only at hm0; omega
  · rw [h]; right; left; exact ⟨hwt4, by omega, rfl, by dsimp only; omega⟩
  · rw [h] at herr hm0 ⊢; unfold spqrSkipNonEnd at herr hm0 ⊢
    split_ifs at herr hm0 ⊢
    all_goals dsimp only at *
    all_goals first
      | (simp [spqrMFail] at herr; done)
      | (simp at hm0; done)
      | (left; exact ⟨by omega, rfl, rfl⟩)
      | (right; right; left; exact ⟨by omega, by omega, rfl, rfl⟩)
      | (right; right; right; exact ⟨by omega, by omega, rfl, rfl⟩)

/-! ## 5. Main per-iteration theorem `spqrBodyStepBound_le_pot` -/

private theorem spqrBodyStepBound_key_unfused {w : Nat} (bs : Bytes) (s : SpqrMState)
    {val : Nat} (hInv : SpqrMInv bs.length s) (herr : s.err = 0) (hlt : s.pos < s.curEnd)
    (hm0 : s.mode = 0)
    (hs1_eq : spqrMStep bs bs.length s = spqrFinishKey bs.length (s.pos + 1) val s)
    (herr1 : (spqrFinishKey bs.length (s.pos + 1) val s).err = 0)
    (hlk_sh0 : s.shift = 0 → val < 126)
    (hf2 : ¬ ((spqrFinishKey bs.length (s.pos + 1) val s).err = 0 ∧
              (spqrFinishKey bs.length (s.pos + 1) val s).mode ≠ 0 ∧
              s.pos + 1 < (spqrFinishKey bs.length (s.pos + 1) val s).curEnd))
    (hw : 64 ≤ w) :
    (if 9 < w - (9 * s.pos) % w then 10 else 20) + 6 +
      (if s.shift = 0 then 1 else if s.shift = 63 then 15 else 11) +
      keyDispStepBound w bs val s +
      popTailStepBound bs bs.length (spqrFinishKey bs.length (s.pos + 1) val s) + 2 +
      spqrPotTight w bs.length (spqrMacroStep bs bs.length s) ≤
    spqrPotTight w bs.length s := by
  have hce := spqrMInv_curEnd_le hInv
  have hpos_top : s.pos < bs.length := lt_of_lt_of_le hlt hce
  set p1 := s.pos + 1
  set rb1 := if 9 < w - (9 * s.pos) % w then 10 else 20
  have hrb1_le : rb1 ≤ 20 := by dsimp only [rb1]; split <;> decide
  have hwc1 := word_cross_step (w := w) (topEnd := bs.length) (pos := s.pos) hw hpos_top
  have h19_le := hInv.link_cnt.1
  have hgd_le := hInv.depth_le
  set s1 := spqrFinishKey bs.length p1 val s
  have hInv1 : SpqrMInv bs.length s1 := hs1_eq ▸ (spqrMStep_preserves bs hInv (Or.inl hlt)).1
  obtain ⟨hce1_eq, _, hstk1_eq, hsh1_z, hsl1_eq, hlc1_eq⟩ := spqrFinishKey_nonfail_keep herr1
  have hpop := popTail_pot_le bs (w := w) hInv1 herr1
  rw [hstk1_eq, hsl1_eq, hlc1_eq, hsh1_z] at hpop
  by_cases hm1_z : s1.mode = 0
  · rw [show spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 s1 by
      unfold spqrMacroStep; rw [hs1_eq]; simp [hm1_z]]
    rw [hm1_z] at hpop; simp only [varintPotTight, ↓reduceIte] at hpop
    generalize spqrPotTight w bs.length (spqrPopAll bs bs.length 4 s1) = potOut at hpop ⊢
    generalize popTailStepBound bs bs.length s1 = ptOut at hpop ⊢
    have hkd_m0 : keyDispStepBound w bs val s =
        if s.grpDepth = 0 then
          (if (val &&& 7) = 3 then 20 else if (val &&& 7) = 5 then 37 else 38) +
            (if val < 126 then 0 else 12)
        else if (val &&& 7) = 4 then 12 else if (val &&& 7) = 3 then 27
          else if (val &&& 7) = 5 then 57 else 58 := by
      unfold keyDispStepBound; dsimp only
      simp only [show spqrFinishKey bs.length (s.pos + 1) val s = s1 from rfl,
        herr1, hm1_z, ne_eq, not_true_eq_false, ↓reduceIte]
      split_ifs <;> omega
    rw [hkd_m0]
    conv_rhs => unfold spqrPotTight spqrBasePotTight varintPotTight
    rw [hm0, ite_eq_left hpos_top, herr]
    rcases spqrFinishKey_mode0_cases herr1 hm1_z with
      ⟨hwt3, hpos1, hgd1⟩ | ⟨hwt4, hgd_pos, hpos1, hgd1⟩ |
      ⟨hwt5, hp5_le, hpos1, hgd1⟩ | ⟨hwt1, hp9_le, hpos1, hgd1⟩
    · change s1.pos = p1 at hpos1; change s1.grpDepth = s.grpDepth + 1 at hgd1
      have hdl := hInv1.depth_le
      conv at hpop => rhs; rw [hpos1, hgd1]
      dsimp only [p1] at hpop; rw [hwt3]; simp +decide only [↓reduceIte]
      by_cases hsh0 : s.shift = 0
      · have := hlk_sh0 hsh0; split_ifs <;> omega
      · split_ifs <;> omega
    · change s1.pos = p1 at hpos1; change s1.grpDepth + 1 = s.grpDepth at hgd1
      conv at hpop => rhs; rw [hpos1]
      dsimp only [p1] at hpop; rw [hwt4]; simp +decide only [↓reduceIte]; split_ifs <;> omega
    · change s1.pos = p1 + 4 at hpos1; change s1.grpDepth = s.grpDepth at hgd1
      have hwc5 := word_cross_mono (w := w) (topEnd := bs.length) (p1 := p1) (p2 := p1 + 4) (by omega)
      conv at hpop => rhs; rw [hpos1, hgd1]
      dsimp only [p1] at hpop hwc5; rw [hwt5]; simp +decide only [↓reduceIte]; split_ifs <;> omega
    · change s1.pos = p1 + 8 at hpos1; change s1.grpDepth = s.grpDepth at hgd1
      have hwc9 := word_cross_mono (w := w) (topEnd := bs.length) (p1 := p1) (p2 := p1 + 8) (by omega)
      conv at hpop => rhs; rw [hpos1, hgd1]
      dsimp only [p1] at hpop hwc9; rw [hwt1]; simp +decide only [↓reduceIte]; split_ifs <;> omega
  · have hnlt1 : ¬ p1 < s1.curEnd := fun hp => hf2 ⟨herr1, hm1_z, hp⟩
    obtain ⟨hs1_pos, hs1_gd⟩ := spqrFinishKey_mode_ne0_keep hm1_z
    have hnlt_s1 : ¬ s1.pos < s1.curEnd := by rw [hs1_pos]; exact hnlt1
    have hnlt_s : ¬ p1 < s.curEnd := by rw [← hce1_eq]; exact hnlt1
    rw [show spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 s1 by
      unfold spqrMacroStep; rw [hs1_eq]; simp [hnlt_s1]]
    have hkd_end : keyDispStepBound w bs val s ≤ 34 := by
      unfold keyDispStepBound; dsimp only
      rw [ite_eq_right (not_not.mpr herr1)]
      by_cases hgd0 : s.grpDepth = 0
      · rw [ite_eq_left hgd0, ite_eq_left hm1_z, ite_eq_left hnlt_s]; split_ifs <;> omega
      · have hne34 := spqrFinishKey_wt_ne34_of_grp_pos hgd0 hm1_z
        rw [ite_eq_right hgd0, ite_eq_right hne34.1, ite_eq_right hne34.2,
          ite_eq_left hm1_z, ite_eq_left hnlt_s]
    by_cases hmd1_z : s1.msgDepth = 0
    · have htop1 := msgDepth_zero_pos_eq_top hInv1 hnlt_s1 hmd1_z
      rw [show popTailStepBound bs bs.length s1 = 6 by
          unfold popTailStepBound; rw [ite_eq_right (not_not.mpr herr1), ite_eq_right hnlt_s1, ite_eq_left hmd1_z],
        show spqrPopAll bs bs.length 4 s1 = s1 by simp [spqrPopAll, hnlt_s1, hmd1_z]]
      unfold spqrPotTight; rw [hlc1_eq]; unfold spqrBasePotTight varintPotTight
      rw [herr1, hsh1_z, hstk1_eq, hs1_gd, hsl1_eq, htop1, hm0, ite_eq_left hpos_top, herr]
      simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, Nat.mul_zero]
      rw [show s.pos + 1 = bs.length from hs1_pos.symm.trans htop1, Nat.sub_self, Nat.mul_zero] at hwc1
      split_ifs <;> omega
    · have hnok1 : ¬ (s1.shift = 0 ∧ s1.mode = 0 ∧ s1.grpDepth = 0) := fun h => hm1_z h.2.1
      rw [show popTailStepBound bs bs.length s1 = 26 by
          unfold popTailStepBound
          rw [ite_eq_right (not_not.mpr herr1), ite_eq_right hnlt_s1, ite_eq_right hmd1_z, ite_eq_left hnok1],
        show spqrPopAll bs bs.length 4 s1 = spqrMFail bs.length s1 by
          simp only [spqrPopAll, hnlt_s1, not_false_eq_true, show 0 < s1.msgDepth by omega, and_self, ↓reduceIte]
          rw [show spqrMStep bs bs.length s1 = spqrMFail bs.length s1 by
            unfold spqrMStep; rw [ite_eq_right hnlt_s1, ite_eq_right hnok1]]
          exact spqrPopAll_fail bs bs.length 3 s1]
      have hfail := spqrPotTight_fail_drop (w := w) herr hpos_top (s0 := s1)
        (by rw [hs1_gd]; omega) (by rw [hsl1_eq]) (by rw [hlc1_eq])
      unfold varintPotTight at hfail; rw [hm0] at hfail; split_ifs at hfail ⊢ <;> omega

private theorem keyDisp_fused_eq {w : Nat} (bs : Bytes) {val : Nat} {s : SpqrMState}
    (herr1 : (spqrFinishKey bs.length (s.pos + 1) val s).err = 0)
    (hm1_ne : (spqrFinishKey bs.length (s.pos + 1) val s).mode ≠ 0)
    (hp1_lt : s.pos + 1 < s.curEnd) :
    let rb2 := if 9 < w - (9 * (s.pos + 1)) % w then 10 else 20
    let b2 := (bs.getD (s.pos + 1) 0#8).toNat
    keyDispStepBound w bs val s =
      (if s.grpDepth = 0 then (if b2 < 128 then 11 else 18) + (if val < 126 then 0 else 12) + rb2
       else (if b2 < 128 then 34 else 41) + rb2) := by
  dsimp only; unfold keyDispStepBound; dsimp only
  rw [ite_eq_right (not_not.mpr herr1)]
  by_cases hgd0 : s.grpDepth = 0
  · rw [ite_eq_left hgd0, ite_eq_left hgd0, ite_eq_left hm1_ne, ite_eq_right (not_not.mpr hp1_lt)]
    split_ifs <;> omega
  · have hne34 := spqrFinishKey_wt_ne34_of_grp_pos hgd0 hm1_ne
    rw [ite_eq_right hgd0, ite_eq_right hgd0, ite_eq_right hne34.1, ite_eq_right hne34.2,
      ite_eq_left hm1_ne, ite_eq_right (not_not.mpr hp1_lt)]
    split_ifs <;> omega

set_option maxHeartbeats 400000 in
/-- Every active parser macro-step (`s.pos < s.curEnd`) pays `spqrBodyStepBound w bs s + 2`
out of `spqrPotTight`. -/
theorem spqrBodyStepBound_le_pot {w : Nat} (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w) (hInv : SpqrMInv bs.length s) (hAuth : spqrAuthInv s)
    (hUc : spqrUcSliceInv s) (hTc : spqrTargetCtxInv s) (hFused : spqrFusedInv s)
    (hlt : s.pos < s.curEnd) :
    spqrBodyStepBound w bs s + 2 + spqrPotTight w bs.length (spqrMacroStep bs bs.length s) ≤
      spqrPotTight w bs.length s := by
  have herr : s.err = 0 := by
    by_contra hne
    have hf := hInv.fail_state (by have := hInv.err_le; omega)
    omega
  have hce := spqrMInv_curEnd_le hInv
  have hpos_top : s.pos < bs.length := lt_of_lt_of_le hlt hce
  set b := (bs.getD s.pos 0#8).toNat
  set p1 := s.pos + 1
  set rb1 := if 9 < w - (9 * s.pos) % w then 10 else 20
  have hrb1_le : rb1 ≤ 20 := by dsimp only [rb1]; split <;> decide
  have hwc1 := word_cross_step (w := w) (topEnd := bs.length) (pos := s.pos) hw hpos_top
  obtain ⟨vi, hvi, hsh_vi, hacc_z⟩ := hInv.shift_ok
  unfold spqrBodyStepBound; dsimp only
  change (if 128 ≤ b then _ else _) + 2 + _ ≤ _
  by_cases hb128 : 128 ≤ b
  · rw [ite_eq_left hb128]
    have hb_nlt : ¬ b < 128 := by omega
    by_cases hsh63 : s.shift = 63
    · rw [ite_eq_left hsh63]
      have hs1 : spqrMStep bs bs.length s = spqrMFail bs.length s := by
        unfold spqrMStep; rw [ite_eq_left hlt]; dsimp only; rw [ite_eq_right hb_nlt, ite_eq_left hsh63]
      have hmac : spqrMacroStep bs bs.length s = spqrMFail bs.length s := by
        unfold spqrMacroStep; dsimp only; rw [hs1, ite_eq_right (by simp [spqrMFail])]
        exact spqrPopAll_fail bs bs.length 4 s
      rw [hs1, hmac, show popTailStepBound bs bs.length (spqrMFail bs.length s) = 6 by
        simp [popTailStepBound, spqrMFail]]
      have hfail := spqrPotTight_fail_drop (w := w) herr hpos_top (s0 := s) (by omega) le_rfl le_rfl
      omega
    · rw [ite_eq_right hsh63]
      have hs1 : spqrMStep bs bs.length s =
          { s with pos := p1, acc := s.acc ||| ((b &&& 127) <<< s.shift), shift := s.shift + 7 } := by
        unfold spqrMStep; rw [ite_eq_left hlt]; dsimp only; rw [ite_eq_right hb_nlt, ite_eq_right hsh63]
      have hmac : spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 (spqrMStep bs bs.length s) := by
        unfold spqrMacroStep; by_cases hm0 : s.mode = 0
        · simp [show (spqrMStep bs bs.length s).mode = 0 by rw [hs1]; exact hm0]
        · simp [hm0]
      have hpop := popTail_pot_le bs (w := w) (spqrMStep_preserves bs hInv (Or.inl hlt)).1 (by rw [hs1]; exact herr)
      rw [hmac]
      conv at hpop => rhs; rw [show spqrStateListCost (spqrMStep bs bs.length s) = spqrStateListCost s by rw [hs1]; rfl, hs1]; dsimp only
      have hv_diff : varintPotTight s.mode (s.shift + 7) ≤ varintPotTight s.mode s.shift + 19 := by
        by_cases hm0 : s.mode = 0
        · unfold varintPotTight; rw [hm0]; split_ifs <;> omega
        · have := hFused hlt hm0; unfold varintPotTight; split_ifs <;> omega
      conv_rhs => unfold spqrPotTight spqrBasePotTight
      dsimp only [p1] at hpop; rw [ite_eq_left hpos_top, herr]; omega
  · rw [ite_eq_right hb128]
    have hb_lt128 : b < 128 := by omega
    by_cases hovf : s.shift = 63 ∧ 1 < b
    · rw [ite_eq_left hovf]
      have hs1 : spqrMStep bs bs.length s = spqrMFail bs.length s := by
        unfold spqrMStep; rw [ite_eq_left hlt]; dsimp only
        rw [ite_eq_left hb_lt128, ite_eq_right (by omega : s.shift ≠ 0), ite_eq_left hovf]
      rw [show spqrMacroStep bs bs.length s = spqrMFail bs.length s by
        unfold spqrMacroStep; dsimp only; rw [hs1, ite_eq_right (by simp [spqrMFail])]
        exact spqrPopAll_fail bs bs.length 4 s]
      have hfail := spqrPotTight_fail_drop (w := w) herr hpos_top (s0 := s) (by omega) le_rfl le_rfl
      omega
    · rw [ite_eq_right hovf]
      set val := s.acc ||| (b <<< s.shift)
      have hval_sh0 : s.shift = 0 → val = b := fun hsh0 => by
        simp [val, hacc_z (by omega), hsh0]
      have hs1_step_eq : spqrMStep bs bs.length s =
          if s.mode = 0 then spqrFinishKey bs.length p1 val s else spqrFinishVal bs.length p1 val s := by
        unfold spqrMStep; rw [ite_eq_left hlt]; dsimp only; rw [ite_eq_left hb_lt128]
        by_cases hsh0 : s.shift = 0
        · rw [ite_eq_left hsh0, hval_sh0 hsh0]
        · rw [ite_eq_right hsh0, ite_eq_right hovf]
      by_cases hm0 : s.mode = 0
      · rw [ite_eq_left hm0]
        set s1 := spqrFinishKey bs.length p1 val s
        set b2 := (bs.getD p1 0#8).toNat
        have hs1_eq : spqrMStep bs bs.length s = s1 := by rw [hs1_step_eq, ite_eq_left hm0]
        have hInv1 : SpqrMInv bs.length s1 := hs1_eq ▸ (spqrMStep_preserves bs hInv (Or.inl hlt)).1
        have hauth1 : spqrAuthInv s1 := hs1_eq ▸ spqrMStep_authInv bs hInv hAuth (Or.inl hlt)
        have huc1 : spqrUcSliceInv s1 := hs1_eq ▸ spqrMStep_ucSliceInv bs hInv hUc (Or.inl hlt)
        have htc1 : spqrTargetCtxInv s1 := hs1_eq ▸ spqrMStep_targetCtxInv bs hInv hTc (Or.inl hlt)
        by_cases herr1 : s1.err = 0
        · obtain ⟨hce1_eq, _, hstk1_eq, hsh1_z, hsl1_eq, hlc1_eq⟩ := spqrFinishKey_nonfail_keep herr1
          have hlk_sh0 : s.shift = 0 → val < 126 := fun hsh0 => by
            rw [hval_sh0 hsh0]
            exact spqrFinishKey_key_lt126_of_lt128 hb_lt128 (by rw [← hval_sh0 hsh0]; exact herr1)
          by_cases hfused1 : s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd ∧ b2 < 128
          · rw [ite_eq_left hfused1]
            obtain ⟨_, hm1_ne, hp1_lt, hb2_lt⟩ := hfused1
            obtain ⟨hs1_pos, hs1_gd⟩ := spqrFinishKey_mode_ne0_keep hm1_ne
            have hp1_lt_s1 : s1.pos < s1.curEnd := by rw [hs1_pos]; exact hp1_lt
            have hp1_top : p1 < bs.length := by rw [hce1_eq] at hp1_lt; exact lt_of_lt_of_le hp1_lt hce
            have hwc2 := word_cross_step (w := w) (topEnd := bs.length) (pos := p1) hw hp1_top
            have hs2_fv : spqrMStep bs bs.length s1 = spqrFinishVal bs.length (s1.pos + 1) b2 s1 := by
              unfold spqrMStep; rw [ite_eq_left hp1_lt_s1]; dsimp only
              rw [show (bs.getD s1.pos 0#8).toNat = b2 by rw [hs1_pos],
                ite_eq_left hb2_lt, ite_eq_left hsh1_z, ite_eq_right hm1_ne]
            rw [show spqrMacroStep bs bs.length s =
                spqrPopAll bs bs.length 4 (spqrValRamOut bs.length (p1 + 1) b2 s1) by
              dsimp only [spqrMacroStep]; rw [hs1_eq, ite_eq_left ⟨hm0, hm1_ne, hp1_lt_s1⟩, hs2_fv,
                show p1 + 1 = s1.pos + 1 by rw [hs1_pos]]
              exact (spqrPopAll_valRamOut_eq bs hInv1 herr1).symm]
            have hvp := valDisp_and_pop_pot_le bs (w := w) (sPre := s1) b2 hInv1
              (hs2_fv ▸ (spqrMStep_preserves bs hInv1 (Or.inl hp1_lt_s1)).1)
              (hs2_fv ▸ spqrMStep_authInv bs hInv1 hauth1 (Or.inl hp1_lt_s1))
              (hs2_fv ▸ spqrMStep_ucSliceInv bs hInv1 huc1 (Or.inl hp1_lt_s1))
              (hs2_fv ▸ spqrMStep_targetCtxInv bs hInv1 htc1 (Or.inl hp1_lt_s1))
              herr1 hm1_ne hp1_lt_s1
            rw [show s1.pos + 1 = p1 + 1 by rw [hs1_pos], hstk1_eq, hs1_gd, hsl1_eq, hlc1_eq] at hvp
            rw [keyDisp_fused_eq bs herr1 hm1_ne (by rw [← hce1_eq]; exact hp1_lt)]
            have hm3_gd0 : 3 ≤ s1.mode → s.grpDepth = 0 ∧ val < 126 := fun hm3 =>
              ⟨hs1_gd ▸ hInv1.mt_ok.2.1 hm3, spqrFinishKey_key_lt126_of_mode_ge3 hm3⟩
            conv_rhs => unfold spqrPotTight spqrBasePotTight varintPotTight
            rw [hm0, ite_eq_left hpos_top, herr]
            generalize spqrPotTight w bs.length
              (spqrPopAll bs bs.length 4 (spqrValRamOut bs.length (p1 + 1) b2 s1)) = potOut at hvp ⊢
            generalize popTailStepBound bs bs.length (spqrValRamOut bs.length (p1 + 1) b2 s1) = ptOut at hvp ⊢
            generalize valDispStepBound b2 s1 = vdOut at hvp ⊢
            dsimp only [rb1, p1] at hwc1 hwc2 hvp ⊢
            have hb2' : (bs.getD (s.pos + 1) 0#8).toNat < 128 := hb2_lt
            simp only [hb2', ↓reduceIte]
            generalize (if 9 < w - 9 * s.pos % w then 10 else 20) = c1 at hwc1 ⊢
            generalize (if 9 < w - 9 * (s.pos + 1) % w then 10 else 20) = c2 at hwc2 ⊢
            by_cases hm_le2 : s1.mode ≤ 2
            · rw [ite_eq_left hm_le2] at hvp
              by_cases hsh0 : s.shift = 0
              · have hv126 := hlk_sh0 hsh0
                rw [ite_eq_left hsh0, ite_eq_left hv126, ite_eq_left hsh0]
                split_ifs <;> omega
              · rw [ite_eq_right hsh0, ite_eq_right hsh0]
                split_ifs <;> omega
            · rw [ite_eq_right hm_le2] at hvp
              obtain ⟨hgd0, hv126⟩ := hm3_gd0 (by omega)
              rw [ite_eq_left hgd0, ite_eq_left hv126]
              split_ifs <;> omega
          · rw [ite_eq_right hfused1]
            by_cases hf2 : s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd
            · rw [ite_eq_left hf2]
              obtain ⟨_, hm1_ne, hp1_lt⟩ := hf2
              have hb2_nlt : ¬ b2 < 128 := fun h => hfused1 ⟨herr1, hm1_ne, hp1_lt, h⟩
              obtain ⟨hs1_pos, hs1_gd⟩ := spqrFinishKey_mode_ne0_keep hm1_ne
              have hp1_lt_s1 : s1.pos < s1.curEnd := by rw [hs1_pos]; exact hp1_lt
              have hp1_top : p1 < bs.length := by rw [hce1_eq] at hp1_lt; exact lt_of_lt_of_le hp1_lt hce
              have hwc2 := word_cross_step (w := w) (topEnd := bs.length) (pos := p1) hw hp1_top
              set s2 := spqrMStep bs bs.length s1
              have hs2_eq : s2 =
                  { s1 with pos := p1 + 1, acc := s1.acc ||| ((b2 &&& 127) <<< 0), shift := 7 } := by
                unfold s2 spqrMStep; rw [ite_eq_left hp1_lt_s1]; dsimp only
                rw [hs1_pos, ite_eq_right hb2_nlt, hsh1_z]; rfl
              rw [show spqrMacroStep bs bs.length s = spqrPopAll bs bs.length 4 s2 by
                dsimp only [spqrMacroStep]; rw [hs1_eq, ite_eq_left ⟨hm0, hm1_ne, hp1_lt_s1⟩]]
              have hpop := popTail_pot_le bs (w := w) (sMid := s2)
                (spqrMStep_preserves bs hInv1 (Or.inl hp1_lt_s1)).1 (by rw [hs2_eq]; exact herr1)
              conv at hpop =>
                rhs; rw [show spqrStateListCost s2 = spqrStateListCost s by rw [hs2_eq]; exact hlc1_eq,
                  hs2_eq]; dsimp only; rw [hstk1_eq, hs1_gd, hsl1_eq]; unfold varintPotTight
              rw [keyDisp_fused_eq bs herr1 hm1_ne (by rw [← hce1_eq]; exact hp1_lt)]
              have hm3_gd0 : 3 ≤ s1.mode → s.grpDepth = 0 ∧ val < 126 := fun hm3 =>
                ⟨hs1_gd ▸ hInv1.mt_ok.2.1 hm3, spqrFinishKey_key_lt126_of_mode_ge3 hm3⟩
              conv_rhs => unfold spqrPotTight spqrBasePotTight varintPotTight
              rw [hm0, ite_eq_left hpos_top, herr]
              generalize spqrPotTight w bs.length (spqrPopAll bs bs.length 4 s2) = potOut at hpop ⊢
              generalize popTailStepBound bs bs.length s2 = ptOut at hpop ⊢
              dsimp only [rb1, p1] at hwc1 hwc2 hpop ⊢
              have hb2' : ¬ (bs.getD (s.pos + 1) 0#8).toNat < 128 := hb2_nlt
              simp only [hb2', ↓reduceIte]
              generalize (if 9 < w - 9 * s.pos % w then 10 else 20) = c1 at hwc1 ⊢
              generalize (if 9 < w - 9 * (s.pos + 1) % w then 10 else 20) = c2 at hwc2 ⊢
              simp only [hm1_ne, Nat.reduceEqDiff, ↓reduceIte] at hpop
              by_cases hm_le2 : s1.mode ≤ 2
              · rw [ite_eq_left hm_le2] at hpop
                by_cases hsh0 : s.shift = 0
                · have hv126 := hlk_sh0 hsh0
                  rw [ite_eq_left hsh0, ite_eq_left hv126, ite_eq_left hsh0]
                  split_ifs <;> omega
                · rw [ite_eq_right hsh0, ite_eq_right hsh0]
                  split_ifs <;> omega
              · rw [ite_eq_right hm_le2] at hpop
                obtain ⟨hgd0, hv126⟩ := hm3_gd0 (by omega)
                rw [ite_eq_left hgd0, ite_eq_left hv126]
                split_ifs <;> omega
            · rw [ite_eq_right hf2]
              exact spqrBodyStepBound_key_unfused bs s hInv herr hlt hm0 hs1_eq herr1 hlk_sh0 hf2 hw
        · rw [ite_eq_right (show ¬ (s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd ∧ b2 < 128) from fun h => herr1 h.1),
            ite_eq_right (show ¬ (s1.err = 0 ∧ s1.mode ≠ 0 ∧ p1 < s1.curEnd) from fun h => herr1 h.1)]
          have hs1_fail : s1 = spqrMFail bs.length { s with pos := p1, acc := 0, shift := 0, mode := 0 } :=
            spqrFinishKey_err_ne0_eq_fail herr herr1
          rw [show keyDispStepBound w bs val s = 54 by unfold keyDispStepBound; dsimp only; exact ite_eq_left herr1,
            show spqrMacroStep bs bs.length s = s1 by
              unfold spqrMacroStep; dsimp only; rw [hs1_eq, hs1_fail, ite_eq_right (by simp [spqrMFail])]
              exact spqrPopAll_fail bs bs.length 4 _,
            hs1_fail,
            show popTailStepBound bs bs.length (spqrMFail bs.length _) = 6 by simp [popTailStepBound, spqrMFail]]
          have hfail := spqrPotTight_fail_drop (w := w) herr hpos_top
            (s0 := { s with pos := p1, acc := 0, shift := 0, mode := 0 }) (by dsimp only; omega) le_rfl le_rfl
          unfold varintPotTight at hfail; rw [hm0] at hfail; split_ifs at hfail ⊢ <;> omega
      · rw [ite_eq_right hm0]
        have hsh_nz : s.shift ≠ 0 := hFused hlt hm0
        have hs1_fv : spqrMStep bs bs.length s = spqrFinishVal bs.length p1 val s := by
          rw [hs1_step_eq, ite_eq_right hm0]
        rw [show spqrMacroStep bs bs.length s =
            spqrPopAll bs bs.length 4 (spqrValRamOut bs.length p1 val s) by
          dsimp only [spqrMacroStep]; rw [ite_eq_right (fun h => hm0 h.1), hs1_fv]
          exact (spqrPopAll_valRamOut_eq bs hInv herr).symm]
        have hvp := valDisp_and_pop_pot_le bs (w := w) (sPre := s) val hInv
          (hs1_fv ▸ (spqrMStep_preserves bs hInv (Or.inl hlt)).1)
          (hs1_fv ▸ spqrMStep_authInv bs hInv hAuth (Or.inl hlt))
          (hs1_fv ▸ spqrMStep_ucSliceInv bs hInv hUc (Or.inl hlt))
          (hs1_fv ▸ spqrMStep_targetCtxInv bs hInv hTc (Or.inl hlt)) herr hm0 hlt
        conv_rhs => unfold spqrPotTight spqrBasePotTight varintPotTight
        rw [ite_eq_left hpos_top, herr]
        generalize spqrPotTight w bs.length
          (spqrPopAll bs bs.length 4 (spqrValRamOut bs.length p1 val s)) = potOut at hvp ⊢
        generalize popTailStepBound bs bs.length (spqrValRamOut bs.length p1 val s) = ptOut at hvp ⊢
        generalize valDispStepBound val s = vdOut at hvp ⊢
        split_ifs at hwc1 hvp ⊢ <;> omega

/-! ## 6. Telescoped parser-loop + V1-list-materialization bound (`spqrLoop_steps_le`) -/

private theorem loopT_le_pot (f P : Nat → Nat) (K : Nat)
    (hstep : ∀ d, d < K → f d + 2 + P (d + 1) ≤ P d) :
    ∀ n, n ≤ K → loopT (fun k => f (K - (k + 1))) n + P K ≤ P (K - n) + 1
  | 0, _ => by simp [loopT_zero]; omega
  | n + 1, hn => by
    have ih := loopT_le_pot f P K hstep n (by omega)
    have hd := hstep (K - (n + 1)) (by omega)
    rw [loopT_succ]; rw [show K - n = K - (n + 1) + 1 by omega] at ih; omega

/-- Complete telescoped step bound over all `K = spqrMacroRem bs bs.length s0` iterations of
`spqrLoopBody` plus downstream V1 list-reversal and payload-copy reservation `spqrV1ListCost`. -/
theorem spqrLoop_steps_le {w : Nat} (bs : Bytes) (hw : 64 ≤ w) :
    let s0 := spqrMInit bs.length
    let K := spqrMacroRem bs bs.length s0
    loopT (fun k => spqrBodyStepBound w bs (spqrMacroIter bs bs.length (K - (k + 1)) s0)) K +
      (match spqrMDecode bs with | some st => spqrV1ListCost st | none => 0) ≤
    50 * bs.length + 1140 := by
  dsimp only
  set s0 := spqrMInit bs.length
  set K := spqrMacroRem bs bs.length s0
  let P (d : Nat) : Nat := spqrPotTight w bs.length (spqrMacroIter bs bs.length d s0)
  have hinv0 := spqrMInit_inv bs.length
  have hauth0 : spqrAuthInv s0 := ⟨fun _ h => by simp [s0, spqrMInit] at h, fun _ _ _ _ => rfl⟩
  have htel := loopT_le_pot (fun d => spqrBodyStepBound w bs (spqrMacroIter bs bs.length d s0)) P K
    (fun d hd => by
      have hd_le := Nat.le_of_lt hd
      obtain ⟨hinvD, _, _, _, hltD⟩ := spqrMacroIter_spec bs d hinv0 (fun _ => rfl) hd_le
      dsimp only [P]; rw [spqrMacroIter_succ_right]
      exact spqrBodyStepBound_le_pot bs _ hw hinvD
        (spqrMacroIter_authInv bs d hinv0 hauth0 hd_le)
        (spqrMacroIter_ucSliceInv bs d hinv0 (fun _ _ _ _ => rfl) hd_le)
        (spqrMacroIter_targetCtxInv bs d hinv0 (spqrMInit_targetCtxInv bs.length) hd_le)
        (spqrMacroIter_fusedInv bs d hinv0 (spqrMInit_fusedInv bs.length) hd_le) (hltD hd))
    K le_rfl
  rw [Nat.sub_self] at htel
  have hP0 : P 0 ≤ 50 * bs.length + 1139 := spqrPotTight_init_le hw bs.length
  have hlist_le : (match spqrMDecode bs with | some st => spqrV1ListCost st | none => 0) ≤ P K := by
    dsimp only [P]; rw [spqrMacroIter_full_eq bs]; unfold spqrMDecode; dsimp only
    split_ifs
    · dsimp only; rw [spqrV1ListCost_slotsToFlat]; exact spqrStateListCost_le_potTight w bs.length _
    · exact Nat.zero_le _
  omega

end Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePotStep
