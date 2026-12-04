/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.RadixMemVm
public import BugInjection.Proofs.Spec.CliExec.RadixMemMmap
public import BugInjection.Proofs.Spec.CliExec.RadixMemVmBatchedA

/-!
# 64-Byte Line-Batched Unmap, SetPerm, and MapZero Loops

Line-batched `unmapLinesLoop`, `setPermLinesLoop`, and `mapZeroLinesLoop` loops and agreement proofs
with per-byte `FastMem` VM operations.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.RadixMemVmBatched

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm

def delLineSlice (onlyWritable : Bool) (ln : Line64) (lo : Nat) : Nat → Bool × Line64
  | 0 => (false, ln)
  | k + 1 =>
    if rawOptCellShouldDel onlyWritable (btGet 6 ln lo) then
      match btDel 6 ln lo with
      | .empty => (true, .empty)
      | ln1 => (true, (delLineSlice onlyWritable ln1 (Nat.add lo 1) k).2)
    else
      delLineSlice onlyWritable ln (Nat.add lo 1) k

def unmapLineStep (onlyWritable : Bool) (lines : BinTree Line64) (hi lo step : Nat) :
    BinTree Line64 :=
  match btGet 58 lines hi with
  | none => lines
  | some ln =>
    match delLineSlice onlyWritable ln lo step with
    | (false, _) => lines
    | (true, .empty) => btDel 58 lines hi
    | (true, ln') => btSet58Line lines hi ln'

theorem unmapLoop_add (ow : Bool) :
    ∀ (n1 n2 : Nat) (fm : FastMem) (a : BitVec 64),
      fm.unmapLoop ow a (n1 + n2) =
        (fm.unmapLoop ow a n1).unmapLoop ow (a + BitVec.ofNat 64 n1) n2
  | 0, n2, fm, a => by simp [FastMem.unmapLoop]
  | n1 + 1, n2, fm, a => by
    have h1 : (n1 + 1) + n2 = (n1 + n2) + 1 := by omega
    rw [h1]
    dsimp only [FastMem.unmapLoop]
    rw [unmapLoop_add ow n1 n2 _ (a + 1#64)]
    have hbv : a + 1#64 + BitVec.ofNat 64 n1 = a + BitVec.ofNat 64 (n1 + 1) := by bv_omega
    rw [hbv]

private theorem unmapLoop_empty_line (ow : Bool) :
    ∀ (k addr : Nat) (lines : BinTree Line64) (sb top : Nat),
      btGet 58 lines (addr / 64) = none →
      addr % 64 + k ≤ 64 →
      addr + k ≤ 2 ^ 64 →
      FastMem.unmapLoop ow ⟨lines, sb, top⟩ (BitVec.ofNat 64 addr) k = ⟨lines, sb, top⟩
  | 0, _, lines, sb, top, _, _, _ => rfl
  | k + 1, addr, lines, sb, top, hnone, hlo, hwrap => by
    dsimp only [FastMem.unmapLoop]
    have had : addr < 2 ^ 64 := by omega
    have hto : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt had
    have hdel_noop : (⟨lines, sb, top⟩ : FastMem).delCellDisjoint (BitVec.ofNat 64 addr) =
        ⟨lines, sb, top⟩ := by
      simp only [FastMem.delCellDisjoint, withForcedBinTree_eq, hto, delRawCell]
      have hd : Nat.div addr 64 = addr / 64 := rfl
      rw [hd, hnone]
    have hfm' : (if (if ow then ((⟨lines, sb, top⟩ : FastMem).perm (BitVec.ofNat 64 addr)).w
        else !((⟨lines, sb, top⟩ : FastMem).perm (BitVec.ofNat 64 addr)).frozen) then
          (⟨lines, sb, top⟩ : FastMem).delCellDisjoint (BitVec.ofNat 64 addr)
        else ⟨lines, sb, top⟩) = ⟨lines, sb, top⟩ := by
      by_cases hc : (if ow then ((⟨lines, sb, top⟩ : FastMem).perm (BitVec.ofNat 64 addr)).w
          else !((⟨lines, sb, top⟩ : FastMem).perm (BitVec.ofNat 64 addr)).frozen) = true <;>
        simp [hc, hdel_noop]
    rw [hfm', bv_ofNat_succ]
    by_cases hk0 : k = 0
    · subst hk0; rfl
    · have hdiv : (addr + 1) / 64 = addr / 64 := by omega
      exact unmapLoop_empty_line ow k (addr + 1) lines sb top
        (by rw [hdiv]; exact hnone) (by omega) (by omega)

private theorem delLineSlice_false_eq (ow : Bool) :
    ∀ (k lo : Nat) (ln ln' : Line64),
      delLineSlice ow ln lo k = (false, ln') → ln' = ln
  | 0, _, ln, ln', h => by injection h with _ h2; exact h2.symm
  | k + 1, lo, ln, ln', h => by
    unfold delLineSlice at h
    split at h
    · split at h <;> simp at h
    · exact delLineSlice_false_eq ow k (Nat.add lo 1) ln ln' h

private theorem unmapLoop_some_line (ow : Bool) :
    ∀ (k addr : Nat) (lines : BinTree Line64) (sb top : Nat) (ln : Line64),
      btGet 58 lines (addr / 64) = some ln →
      addr % 64 + k ≤ 64 →
      addr + k ≤ 2 ^ 64 →
      (∀ x : Nat, addr ≤ x → x < addr + k → ¬ (sb ≤ x ∧ x < top)) →
      FastMem.unmapLoop ow ⟨lines, sb, top⟩ (BitVec.ofNat 64 addr) k =
        ⟨match delLineSlice ow ln (addr % 64) k with
         | (false, _) => lines
         | (true, .empty) => btDel 58 lines (addr / 64)
         | (true, ln') => btSet 58 lines (addr / 64) ln', sb, top⟩
  | 0, _, lines, sb, top, ln, _, _, _, _ => by simp [FastMem.unmapLoop, delLineSlice]
  | k + 1, addr, lines, sb, top, ln, h58, hlo, hwrap, hdisj => by
    dsimp only [FastMem.unmapLoop, delLineSlice]
    have had : addr < 2 ^ 64 := by omega
    have hto : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt had
    have hdisj0 : ¬ (sb ≤ addr ∧ addr < top) := hdisj addr (Nat.le_refl _) (by omega)
    have hperm_eq : (⟨lines, sb, top⟩ : FastMem).perm (BitVec.ofNat 64 addr) =
        rawOptCellPerm (btGet 6 ln (addr % 64)) := by
      simp only [FastMem.perm, FastMem.cellAt, rawCellAt, hto, h58, rawOptCellPerm]
      cases btGet 6 ln (addr % 64) with
      | none =>
        have hst : (decide (sb ≤ addr) && decide (addr < top)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp [hst]
      | some c => rcases c with ⟨_ | p, _⟩ <;> rfl
    have hsd_eq : (if ow then ((⟨lines, sb, top⟩ : FastMem).perm (BitVec.ofNat 64 addr)).w
        else !((⟨lines, sb, top⟩ : FastMem).perm (BitVec.ofNat 64 addr)).frozen) =
        rawOptCellShouldDel ow (btGet 6 ln (addr % 64)) := by
      rw [hperm_eq]; rfl
    rw [hsd_eq, bv_ofNat_succ]
    have hdisj' : ∀ x : Nat, addr + 1 ≤ x → x < addr + 1 + k → ¬ (sb ≤ x ∧ x < top) :=
      fun x hx1 hx2 => hdisj x (by omega) (by omega)
    cases hsd : rawOptCellShouldDel ow (btGet 6 ln (addr % 64))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk0 : k = 0
      · subst hk0; simp [FastMem.unmapLoop, delLineSlice]
      · have hdiv : (addr + 1) / 64 = addr / 64 := by omega
        have hmod : (addr + 1) % 64 = Nat.add (addr % 64) 1 := by
          change (addr + 1) % 64 = addr % 64 + 1; omega
        rw [unmapLoop_some_line ow k (addr + 1) lines sb top ln
          (by rw [hdiv]; exact h58) (by omega) (by omega) hdisj', hdiv, hmod]
    · simp only [↓reduceIte, FastMem.delCellDisjoint, withForcedBinTree_eq, hto, delRawCell]
      have hd : Nat.div addr 64 = addr / 64 := rfl
      have hm : Nat.mod addr 64 = addr % 64 := rfl
      rw [hd, hm, h58]
      dsimp only
      cases hdel6 : btDel 6 ln (addr % 64) with
      | empty =>
        dsimp only
        by_cases hk0 : k = 0
        · subst hk0; rfl
        · have hdiv : (addr + 1) / 64 = addr / 64 := by omega
          exact unmapLoop_empty_line ow k (addr + 1) (btDel 58 lines (addr / 64)) sb top
            (by rw [hdiv]; exact btGet_btDel_same 58 lines (addr / 64)) (by omega) (by omega)
      | twig j u =>
        dsimp only
        rw [btSet58Line_eq]
        by_cases hk0 : k = 0
        · subst hk0; simp [FastMem.unmapLoop, delLineSlice]
        · have hdiv : (addr + 1) / 64 = addr / 64 := by omega
          have hmod : (addr + 1) % 64 = Nat.add (addr % 64) 1 := by
            change (addr + 1) % 64 = addr % 64 + 1; omega
          rw [unmapLoop_some_line ow k (addr + 1) (btSet 58 lines (addr / 64) (.twig j u)) sb top
            (.twig j u) (by rw [hdiv]; exact btGet_btSet_same' 58 (addr / 64) lines _)
            (by omega) (by omega) hdisj', hdiv, hmod]
          cases hres : delLineSlice ow (.twig j u) (Nat.add (addr % 64) 1) k with
          | mk ch ln2 =>
            cases ch
            · have heq := delLineSlice_false_eq ow k _ _ _ hres
              subst heq; rfl
            · cases ln2 with
              | empty =>
                dsimp only
                rw [btDel_btSet_of_btGet_eq_some 58 lines (addr / 64) ln (.twig j u) h58]
              | twig j2 u2 =>
                dsimp only
                rw [btSet_btSet_same 58 lines (addr / 64) (.twig j u) (.twig j2 u2)]
              | branch x2 y2 =>
                dsimp only
                rw [btSet_btSet_same 58 lines (addr / 64) (.twig j u) (.branch x2 y2)]
      | branch x y =>
        dsimp only
        rw [btSet58Line_eq]
        by_cases hk0 : k = 0
        · subst hk0; simp [FastMem.unmapLoop, delLineSlice]
        · have hdiv : (addr + 1) / 64 = addr / 64 := by omega
          have hmod : (addr + 1) % 64 = Nat.add (addr % 64) 1 := by
            change (addr + 1) % 64 = addr % 64 + 1; omega
          rw [unmapLoop_some_line ow k (addr + 1) (btSet 58 lines (addr / 64) (.branch x y)) sb top
            (.branch x y) (by rw [hdiv]; exact btGet_btSet_same' 58 (addr / 64) lines _)
            (by omega) (by omega) hdisj', hdiv, hmod]
          cases hres : delLineSlice ow (.branch x y) (Nat.add (addr % 64) 1) k with
          | mk ch ln2 =>
            cases ch
            · have heq := delLineSlice_false_eq ow k _ _ _ hres
              subst heq; rfl
            · cases ln2 with
              | empty =>
                dsimp only
                rw [btDel_btSet_of_btGet_eq_some 58 lines (addr / 64) ln (.branch x y) h58]
              | twig j2 u2 =>
                dsimp only
                rw [btSet_btSet_same 58 lines (addr / 64) (.branch x y) (.twig j2 u2)]
              | branch x2 y2 =>
                dsimp only
                rw [btSet_btSet_same 58 lines (addr / 64) (.branch x y) (.branch x2 y2)]

theorem unmapLineStep_eq (ow : Bool) (lines : BinTree Line64) (sb top addr step : Nat)
    (hlo : addr % 64 + step ≤ 64) (hwrap : addr + step ≤ 2 ^ 64)
    (hdisj : ∀ x : Nat, addr ≤ x → x < addr + step → ¬ (sb ≤ x ∧ x < top)) :
    (⟨unmapLineStep ow lines (addr / 64) (addr % 64) step, sb, top⟩ : FastMem) =
      FastMem.unmapLoop ow ⟨lines, sb, top⟩ (BitVec.ofNat 64 addr) step := by
  unfold unmapLineStep
  cases h58 : btGet 58 lines (addr / 64) with
  | none =>
    exact (unmapLoop_empty_line ow step addr lines sb top h58 hlo hwrap).symm
  | some ln =>
    dsimp only
    rw [unmapLoop_some_line ow step addr lines sb top ln h58 hlo hwrap hdisj]
    cases delLineSlice ow ln (addr % 64) step with
    | mk ch ln' =>
      cases ch
      · rfl
      · cases ln' <;> simp [btSet58Line_eq]

def unmapLinesLoop (onlyWritable : Bool) : Nat → BinTree Line64 → Nat → Nat → BinTree Line64
  | _, lines, _, 0 => lines
  | 0, lines, _, _ + 1 => lines
  | fuel + 1, lines, addr, rem =>
    let hi := Nat.div addr 64
    let lo := Nat.mod addr 64
    let step := min rem (Nat.sub 64 lo)
    withForcedBinTree (unmapLineStep onlyWritable lines hi lo step) fun lines' =>
    withForcedNat (Nat.add addr step) fun addr' =>
    withForcedNat (Nat.sub rem step) fun rem' =>
      unmapLinesLoop onlyWritable fuel lines' addr' rem'

theorem unmapLinesLoop_eq (ow : Bool) :
    ∀ (fuel : Nat) (lines : BinTree Line64) (sb top addr rem : Nat),
      lineSpanFuel addr rem ≤ fuel →
      addr + rem ≤ 2 ^ 64 →
      (∀ x : Nat, addr ≤ x → x < addr + rem → ¬ (sb ≤ x ∧ x < top)) →
      (⟨unmapLinesLoop ow fuel lines addr rem, sb, top⟩ : FastMem) =
        FastMem.unmapLoop ow ⟨lines, sb, top⟩ (BitVec.ofNat 64 addr) rem
  | fuel, lines, sb, top, _, 0, _, _, _ => by cases fuel <;> rfl
  | 0, _, _, _, _, rem + 1, hf, _, _ =>
    absurd (Nat.le_trans (lineSpanFuel_pos (Nat.succ_pos rem)) hf) (by omega)
  | fuel + 1, lines, sb, top, addr, rem + 1, hf, hwrap, hdisj => by
    unfold unmapLinesLoop
    have hd : Nat.div addr 64 = addr / 64 := rfl
    have hm : Nat.mod addr 64 = addr % 64 := rfl
    have hs : Nat.sub 64 (addr % 64) = 64 - addr % 64 := rfl
    dsimp only
    simp only [withForcedBinTree_eq, withForcedNat_eq]
    rw [hd, hm, hs]
    set step := min (rem + 1) (64 - addr % 64)
    have hlo_le : addr % 64 + step ≤ 64 := by omega
    have hrem_split : rem + 1 = step + (rem + 1 - step) := by omega
    have hdisj1 : ∀ x : Nat, addr ≤ x → x < addr + step → ¬ (sb ≤ x ∧ x < top) :=
      fun x hx1 hx2 => hdisj x hx1 (by omega)
    have hdisj2 : ∀ x : Nat, addr + step ≤ x → x < (addr + step) + (rem + 1 - step) →
        ¬ (sb ≤ x ∧ x < top) :=
      fun x hx1 hx2 => hdisj x (by omega) (by omega)
    have ha_add : Nat.add addr step = addr + step := rfl
    have hr_sub : Nat.sub (rem + 1) step = rem + 1 - step := rfl
    rw [ha_add, hr_sub]
    rcases lineSpanFuel_step (Nat.succ_pos rem) hf with hzero | hnext
    · have hz : rem + 1 - step = 0 := hzero
      have hstep_eq : step = rem + 1 := by omega
      rw [hz, hstep_eq]
      have h0 : unmapLinesLoop ow fuel
          (unmapLineStep ow lines (addr / 64) (addr % 64) (rem + 1)) (addr + (rem + 1)) 0 =
          unmapLineStep ow lines (addr / 64) (addr % 64) (rem + 1) := by
        cases fuel <;> rfl
      rw [h0]
      exact unmapLineStep_eq ow lines sb top addr (rem + 1) (by omega) hwrap hdisj
    · rw [unmapLinesLoop_eq ow fuel _ sb top (addr + step) (rem + 1 - step) hnext (by omega) hdisj2,
        unmapLineStep_eq ow lines sb top addr step hlo_le (by omega) hdisj1,
        ← bv_ofNat_add, ← unmapLoop_add ow step (rem + 1 - step) ⟨lines, sb, top⟩ (BitVec.ofNat 64 addr),
        ← hrem_split]

theorem prepareUnmapFastMem_disj_nat (fm : FastMem) (base : BitVec 64) (clen : Nat)
    (_hwrap : base.toNat + clen ≤ 2 ^ 64) :
    ∀ x : Nat, base.toNat ≤ x → x < base.toNat + clen →
      ¬ ((FastMem.prepareUnmapFastMem fm base clen).stackBase ≤ x ∧
         x < (FastMem.prepareUnmapFastMem fm base clen).stackTop) := by
  intro x hx1 hx2
  unfold FastMem.prepareUnmapFastMem
  split
  · omega
  · split
    · rename_i _ h2
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
      omega
    · intro hst
      unfold materializeStackFallback at hst
      dsimp only at hst
      split at hst <;> simp at hst

def setPermLineSlice (p : Perm) (ln : Line64) (lo : Nat) : Nat → Bool × Line64
  | 0 => (false, ln)
  | k + 1 =>
    match btGet 6 ln lo with
    | some (some (q, v), b) =>
      if !(some q : Option Perm).frozen then
        let ln1 := btSet6Cell ln lo (some (p, v)) b
        (true, (setPermLineSlice p ln1 (Nat.add lo 1) k).2)
      else
        setPermLineSlice p ln (Nat.add lo 1) k
    | _ =>
      setPermLineSlice p ln (Nat.add lo 1) k

def setPermLineStep (p : Perm) (lines : BinTree Line64) (hi lo step : Nat) : BinTree Line64 :=
  match btGet 58 lines hi with
  | none => lines
  | some ln =>
    match setPermLineSlice p ln lo step with
    | (false, _) => lines
    | (true, ln') => btSet58Line lines hi ln'

theorem setPermLoop_add (p : Perm) :
    ∀ (n1 n2 : Nat) (fm : FastMem) (a : BitVec 64),
      fm.setPermLoop p a (n1 + n2) =
        (fm.setPermLoop p a n1).setPermLoop p (a + BitVec.ofNat 64 n1) n2
  | 0, n2, fm, a => by simp [FastMem.setPermLoop]
  | n1 + 1, n2, fm, a => by
    have h1 : (n1 + 1) + n2 = (n1 + n2) + 1 := by omega
    rw [h1]
    dsimp only [FastMem.setPermLoop]
    rw [setPermLoop_add p n1 n2 _ (a + 1#64)]
    have hbv : a + 1#64 + BitVec.ofNat 64 n1 = a + BitVec.ofNat 64 (n1 + 1) := by bv_omega
    rw [hbv]

private theorem setPermLineSlice_false_eq (p : Perm) :
    ∀ (k lo : Nat) (ln ln' : Line64),
      setPermLineSlice p ln lo k = (false, ln') → ln' = ln
  | 0, _, ln, ln', h => by injection h with _ h2; exact h2.symm
  | k + 1, lo, ln, ln', h => by
    unfold setPermLineSlice at h
    cases h6 : btGet 6 ln lo with
    | none =>
      simp only [h6] at h
      exact setPermLineSlice_false_eq p k (Nat.add lo 1) ln ln' h
    | some c =>
      rcases c with ⟨_ | ⟨q, v⟩, b⟩
      · simp only [h6] at h
        exact setPermLineSlice_false_eq p k (Nat.add lo 1) ln ln' h
      · simp only [h6] at h
        cases hfr : q.frozen
        · simp [Option.frozen, hfr] at h
        · simp [Option.frozen, hfr] at h
          exact setPermLineSlice_false_eq p k (lo + 1) ln ln' h

private theorem setPermLoop_empty_line (p : Perm) :
    ∀ (k addr : Nat) (lines : BinTree Line64) (sb top : Nat),
      btGet 58 lines (addr / 64) = none →
      addr % 64 + k ≤ 64 →
      addr + k ≤ 2 ^ 64 →
      (∀ x : Nat, addr ≤ x → x < addr + k → ¬ (sb ≤ x ∧ x < top)) →
      FastMem.setPermLoop p ⟨lines, sb, top⟩ (BitVec.ofNat 64 addr) k = ⟨lines, sb, top⟩
  | 0, _, lines, sb, top, _, _, _, _ => rfl
  | k + 1, addr, lines, sb, top, hnone, hlo, hwrap, hdisj => by
    dsimp only [FastMem.setPermLoop]
    have had : addr < 2 ^ 64 := by omega
    have hto : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt had
    have hdisj0 : ¬ (sb ≤ addr ∧ addr < top) := hdisj addr (Nat.le_refl _) (by omega)
    have hpm : ((⟨lines, sb, top⟩ : FastMem).perm (BitVec.ofNat 64 addr)).mapped = false := by
      simp only [FastMem.perm, FastMem.cellAt, rawCellAt, hto, hnone]
      have hst : (decide (sb ≤ addr) && decide (addr < top)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp [hst]
    simp only [hpm, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bv_ofNat_succ]
    by_cases hk0 : k = 0
    · subst hk0; rfl
    · have hdiv : (addr + 1) / 64 = addr / 64 := by omega
      exact setPermLoop_empty_line p k (addr + 1) lines sb top (by rw [hdiv]; exact hnone)
        (by omega) (by omega) (fun x hx1 hx2 => hdisj x (by omega) (by omega))

private theorem setPermLoop_some_line (p : Perm) :
    ∀ (k addr : Nat) (lines : BinTree Line64) (sb top : Nat) (ln : Line64),
      btGet 58 lines (addr / 64) = some ln →
      addr % 64 + k ≤ 64 →
      addr + k ≤ 2 ^ 64 →
      (∀ x : Nat, addr ≤ x → x < addr + k → ¬ (sb ≤ x ∧ x < top)) →
      FastMem.setPermLoop p ⟨lines, sb, top⟩ (BitVec.ofNat 64 addr) k =
        ⟨match setPermLineSlice p ln (addr % 64) k with
         | (false, _) => lines
         | (true, ln') => btSet 58 lines (addr / 64) ln', sb, top⟩
  | 0, _, lines, sb, top, ln, _, _, _, _ => by simp [FastMem.setPermLoop, setPermLineSlice]
  | k + 1, addr, lines, sb, top, ln, h58, hlo, hwrap, hdisj => by
    dsimp only [FastMem.setPermLoop, setPermLineSlice]
    have had : addr < 2 ^ 64 := by omega
    have hto : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt had
    have hdisj0 : ¬ (sb ≤ addr ∧ addr < top) := hdisj addr (Nat.le_refl _) (by omega)
    have hst : (decide (sb ≤ addr) && decide (addr < top)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hcell : (⟨lines, sb, top⟩ : FastMem).cellAt (BitVec.ofNat 64 addr) =
        btGet 6 ln (addr % 64) := by
      simp only [FastMem.cellAt, rawCellAt, hto, h58]
      cases btGet 6 ln (addr % 64) <;> simp [hst]
    have hread : (⟨lines, sb, top⟩ : FastMem).read8 (BitVec.ofNat 64 addr) =
        match btGet 6 ln (addr % 64) with | some (_, b) => b | none => 0#8 := by
      simp only [FastMem.read8, rawCellAt, hto, h58]
      cases btGet 6 ln (addr % 64) <;> rfl
    have hdisj' : ∀ x : Nat, addr + 1 ≤ x → x < addr + 1 + k → ¬ (sb ≤ x ∧ x < top) :=
      fun x hx1 hx2 => hdisj x (by omega) (by omega)
    rw [bv_ofNat_succ]
    cases h6 : btGet 6 ln (addr % 64) with
    | none =>
      have hcond : (((⟨lines, sb, top⟩ : FastMem).perm (BitVec.ofNat 64 addr)).mapped &&
          !((⟨lines, sb, top⟩ : FastMem).perm (BitVec.ofNat 64 addr)).frozen) = false := by
        simp [FastMem.perm, hcell, h6]
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk0 : k = 0
      · subst hk0; simp [FastMem.setPermLoop, setPermLineSlice]
      · have hdiv : (addr + 1) / 64 = addr / 64 := by omega
        have hmod : (addr + 1) % 64 = Nat.add (addr % 64) 1 := by
          change (addr + 1) % 64 = addr % 64 + 1; omega
        rw [setPermLoop_some_line p k (addr + 1) lines sb top ln
          (by rw [hdiv]; exact h58) (by omega) (by omega) hdisj', hdiv, hmod]
    | some c =>
      rcases c with ⟨_ | ⟨q, ⟨lf, an⟩⟩, b⟩
      · have hcond : (((⟨lines, sb, top⟩ : FastMem).perm (BitVec.ofNat 64 addr)).mapped &&
            !((⟨lines, sb, top⟩ : FastMem).perm (BitVec.ofNat 64 addr)).frozen) = false := by
          simp [FastMem.perm, hcell, h6]
        rw [hcond]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hk0 : k = 0
        · subst hk0; simp [FastMem.setPermLoop, setPermLineSlice]
        · have hdiv : (addr + 1) / 64 = addr / 64 := by omega
          have hmod : (addr + 1) % 64 = Nat.add (addr % 64) 1 := by
            change (addr + 1) % 64 = addr % 64 + 1; omega
          rw [setPermLoop_some_line p k (addr + 1) lines sb top ln
            (by rw [hdiv]; exact h58) (by omega) (by omega) hdisj', hdiv, hmod]
      · dsimp only
        have hperm_q : (⟨lines, sb, top⟩ : FastMem).perm (BitVec.ofNat 64 addr) = some q := by
          simp [FastMem.perm, hcell, h6]
        have hlf_q : (⟨lines, sb, top⟩ : FastMem).isLazyFree (BitVec.ofNat 64 addr) = lf := by
          simp [FastMem.isLazyFree, hcell, h6]
        have han_q : (⟨lines, sb, top⟩ : FastMem).isAnon (BitVec.ofNat 64 addr) = an := by
          simp [FastMem.isAnon, hcell, h6]
        have hrd_b : (⟨lines, sb, top⟩ : FastMem).read8 (BitVec.ofNat 64 addr) = b := by
          simp [hread, h6]
        rw [hperm_q, hlf_q, han_q, hrd_b]
        have hcond_eq : ((some q : Option Perm).mapped && !(some q : Option Perm).frozen) =
            !(some q : Option Perm).frozen := rfl
        rw [hcond_eq]
        cases hmf : !(some q : Option Perm).frozen
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hk0 : k = 0
          · subst hk0; simp [FastMem.setPermLoop, setPermLineSlice]
          · have hdiv : (addr + 1) / 64 = addr / 64 := by omega
            have hmod : (addr + 1) % 64 = Nat.add (addr % 64) 1 := by
              change (addr + 1) % 64 = addr % 64 + 1; omega
            rw [setPermLoop_some_line p k (addr + 1) lines sb top ln
              (by rw [hdiv]; exact h58) (by omega) (by omega) hdisj', hdiv, hmod]
        · simp only [↓reduceIte, FastMem.setCell, setRawCell, withForcedCell_eq,
            withForcedBinTree_eq, hto, h58, Option.getD_some, btSet6Cell_eq]
          set cNew : Cell := (some (p, { lazyFree := lf, anon := an }), b)
          set ln1 := btSet 6 ln (addr % 64) cNew
          by_cases hk0 : k = 0
          · subst hk0; simp [FastMem.setPermLoop, setPermLineSlice]
          · have hdiv : (addr + 1) / 64 = addr / 64 := by omega
            have hmod : (addr + 1) % 64 = Nat.add (addr % 64) 1 := by
              change (addr + 1) % 64 = addr % 64 + 1; omega
            rw [setPermLoop_some_line p k (addr + 1) (btSet 58 lines (addr / 64) ln1) sb top ln1
              (by rw [hdiv]; exact btGet_btSet_same' 58 (addr / 64) lines ln1)
              (by omega) (by omega) hdisj', hdiv, hmod]
            cases hres : setPermLineSlice p ln1 (Nat.add (addr % 64) 1) k with
            | mk ch ln2 =>
              cases ch
              · have heq := setPermLineSlice_false_eq p k _ _ _ hres
                subst heq; rfl
              · dsimp only
                rw [btSet_btSet_same 58 lines (addr / 64) ln1 ln2]

theorem setPermLineStep_eq (p : Perm) (lines : BinTree Line64) (sb top addr step : Nat)
    (hlo : addr % 64 + step ≤ 64) (hwrap : addr + step ≤ 2 ^ 64)
    (hdisj : ∀ x : Nat, addr ≤ x → x < addr + step → ¬ (sb ≤ x ∧ x < top)) :
    (⟨setPermLineStep p lines (addr / 64) (addr % 64) step, sb, top⟩ : FastMem) =
      FastMem.setPermLoop p ⟨lines, sb, top⟩ (BitVec.ofNat 64 addr) step := by
  unfold setPermLineStep
  cases h58 : btGet 58 lines (addr / 64) with
  | none =>
    exact (setPermLoop_empty_line p step addr lines sb top h58 hlo hwrap hdisj).symm
  | some ln =>
    dsimp only
    rw [setPermLoop_some_line p step addr lines sb top ln h58 hlo hwrap hdisj]
    cases setPermLineSlice p ln (addr % 64) step with
    | mk ch ln' =>
      cases ch
      · rfl
      · simp [btSet58Line_eq]

def setPermLinesLoop (p : Perm) : Nat → BinTree Line64 → Nat → Nat → BinTree Line64
  | _, lines, _, 0 => lines
  | 0, lines, _, _ + 1 => lines
  | fuel + 1, lines, addr, rem =>
    let hi := Nat.div addr 64
    let lo := Nat.mod addr 64
    let step := min rem (Nat.sub 64 lo)
    withForcedBinTree (setPermLineStep p lines hi lo step) fun lines' =>
    withForcedNat (Nat.add addr step) fun addr' =>
    withForcedNat (Nat.sub rem step) fun rem' =>
      setPermLinesLoop p fuel lines' addr' rem'

theorem setPermLinesLoop_eq (p : Perm) :
    ∀ (fuel : Nat) (lines : BinTree Line64) (sb top addr rem : Nat),
      lineSpanFuel addr rem ≤ fuel →
      addr + rem ≤ 2 ^ 64 →
      (∀ x : Nat, addr ≤ x → x < addr + rem → ¬ (sb ≤ x ∧ x < top)) →
      (⟨setPermLinesLoop p fuel lines addr rem, sb, top⟩ : FastMem) =
        FastMem.setPermLoop p ⟨lines, sb, top⟩ (BitVec.ofNat 64 addr) rem
  | fuel, lines, sb, top, _, 0, _, _, _ => by cases fuel <;> rfl
  | 0, _, _, _, _, rem + 1, hf, _, _ =>
    absurd (Nat.le_trans (lineSpanFuel_pos (Nat.succ_pos rem)) hf) (by omega)
  | fuel + 1, lines, sb, top, addr, rem + 1, hf, hwrap, hdisj => by
    unfold setPermLinesLoop
    have hd : Nat.div addr 64 = addr / 64 := rfl
    have hm : Nat.mod addr 64 = addr % 64 := rfl
    have hs : Nat.sub 64 (addr % 64) = 64 - addr % 64 := rfl
    dsimp only
    simp only [withForcedBinTree_eq, withForcedNat_eq]
    rw [hd, hm, hs]
    set step := min (rem + 1) (64 - addr % 64)
    have hlo_le : addr % 64 + step ≤ 64 := by omega
    have hrem_split : rem + 1 = step + (rem + 1 - step) := by omega
    have hdisj1 : ∀ x : Nat, addr ≤ x → x < addr + step → ¬ (sb ≤ x ∧ x < top) :=
      fun x hx1 hx2 => hdisj x hx1 (by omega)
    have hdisj2 : ∀ x : Nat, addr + step ≤ x → x < (addr + step) + (rem + 1 - step) →
        ¬ (sb ≤ x ∧ x < top) :=
      fun x hx1 hx2 => hdisj x (by omega) (by omega)
    have ha_add : Nat.add addr step = addr + step := rfl
    have hr_sub : Nat.sub (rem + 1) step = rem + 1 - step := rfl
    rw [ha_add, hr_sub]
    rcases lineSpanFuel_step (Nat.succ_pos rem) hf with hzero | hnext
    · have hz : rem + 1 - step = 0 := hzero
      have hstep_eq : step = rem + 1 := by omega
      rw [hz, hstep_eq]
      have h0 : setPermLinesLoop p fuel
          (setPermLineStep p lines (addr / 64) (addr % 64) (rem + 1)) (addr + (rem + 1)) 0 =
          setPermLineStep p lines (addr / 64) (addr % 64) (rem + 1) := by
        cases fuel <;> rfl
      rw [h0]
      exact setPermLineStep_eq p lines sb top addr (rem + 1) (by omega) hwrap hdisj
    · rw [setPermLinesLoop_eq p fuel _ sb top (addr + step) (rem + 1 - step) hnext (by omega) hdisj2,
        setPermLineStep_eq p lines sb top addr step hlo_le (by omega) hdisj1,
        ← bv_ofNat_add, ← setPermLoop_add p step (rem + 1 - step) ⟨lines, sb, top⟩ (BitVec.ofNat 64 addr),
        ← hrem_split]

/-- Balanced full binary tree of depth `d` with shared left and right subtrees (`d + 1` nodes). -/
def mkFullTree {α : Type} (v : α) : Nat → BinTree α
  | 0 => .twig 0 v
  | d + 1 =>
    let sub := mkFullTree v d
    .branch sub sub

/-- Uniform 64-byte `(some (Perm.rw, {}), 0#8)` cache line represented as a 7-node DAG. -/
def rwZeroLine64 : Line64 :=
  mkFullTree (some (Perm.rw, {}), 0#8) 6

@[inline] def mapZeroNewCell (lnOpt : Option Line64) (lo : Nat) : Cell :=
  match lnOpt with
  | some ln =>
    match btGet 6 ln lo with
    | some (some q, b) => (some q, b)
    | _ => (some (Perm.rw, {}), 0#8)
  | none => (some (Perm.rw, {}), 0#8)

def mapZeroLineSlice (lnOpt : Option Line64) (curLine : Line64) (lo : Nat) : Nat → Line64
  | 0 => curLine
  | k + 1 =>
    let cell := mapZeroNewCell lnOpt lo
    mapZeroLineSlice lnOpt (btSet6Cell curLine lo cell.1 cell.2) (Nat.add lo 1) k

theorem mapZeroLineSlice_empty_64 :
    mapZeroLineSlice none .empty 0 64 = rwZeroLine64 :=
  rfl

def mapZeroLineStep (lines : BinTree Line64) (hi lo step : Nat) : BinTree Line64 :=
  match btGet 58 lines hi with
  | none =>
    if Nat.beq step 64 then
      btSet58Line lines hi rwZeroLine64
    else
      btSet58Line lines hi (mapZeroLineSlice none .empty lo step)
  | some ln =>
    btSet58Line lines hi (mapZeroLineSlice (some ln) ln lo step)

def mapZeroLinesLoop : Nat → BinTree Line64 → Nat → Nat → BinTree Line64
  | _, lines, _, 0 => lines
  | 0, lines, _, _ + 1 => lines
  | fuel + 1, lines, addr, rem =>
    let hi := Nat.div addr 64
    let lo := Nat.mod addr 64
    let step := min rem (Nat.sub 64 lo)
    withForcedBinTree (mapZeroLineStep lines hi lo step) fun lines' =>
    withForcedNat (Nat.add addr step) fun addr' =>
    withForcedNat (Nat.sub rem step) fun rem' =>
      mapZeroLinesLoop fuel lines' addr' rem'

private theorem mapZeroCell_eq (fm : FastMem) (addr : Nat) (lnOpt : Option Line64) :
    (match FastMem.cellAtWithLine fm addr lnOpt with
     | some (some q, b) => (some q, b)
     | some (none, _) => (some (Perm.rw, {}), 0#8)
     | none => (some (Perm.rw, {}), 0#8)) =
    mapZeroNewCell lnOpt (addr % 64) := by
  unfold FastMem.cellAtWithLine mapZeroNewCell
  cases lnOpt with
  | none =>
    dsimp only
    cases decide (fm.stackBase ≤ addr) && decide (addr < fm.stackTop) <;> rfl
  | some ln =>
    dsimp only
    cases btGet 6 ln (addr % 64) with
    | none =>
      dsimp only
      cases decide (fm.stackBase ≤ addr) && decide (addr < fm.stackTop) <;> rfl
    | some c =>
      rcases c with ⟨_ | q, b⟩ <;> rfl

private theorem buildMapCells_mapZero_succ (fm : FastMem) (curHi : Nat)
    (curLine : Option Line64) (addr n : Nat) :
    FastMem.buildMapCells fm true Perm.rw curHi curLine addr (n + 1) =
      let hi := addr / 64
      let lineOpt := if hi == curHi then curLine else btGet 58 fm.lines hi
      let cell := mapZeroNewCell lineOpt (addr % 64)
      cell :: FastMem.buildMapCells fm true Perm.rw hi lineOpt (addr + 1) n := by
  conv => lhs; unfold FastMem.buildMapCells
  dsimp only
  simp only [withForcedNat_eq, ↓reduceIte]
  congr 1
  exact mapZeroCell_eq fm addr _

private theorem flushAndSetCells_cons_same (lines : BinTree Line64) (curHi : Nat)
    (curLine : Line64) {addr : Nat} (had : addr < 2 ^ 64) (hdiv : addr / 64 = curHi)
    (c : Cell) (cs : List Cell) :
    flushAndSetCells lines curHi curLine addr (c :: cs) =
      flushAndSetCells lines curHi (btSet6Cell curLine (addr % 64) c.1 c.2) (addr + 1) cs := by
  rcases c with ⟨p, b⟩
  conv => lhs; unfold flushAndSetCells
  have hblt : Nat.blt addr (2 ^ 64) = true := Nat.blt_eq.mpr had
  simp only [hblt, ↓reduceIte, hdiv, beq_self_eq_true]

private theorem flushAndSetCells_cons_diff (lines : BinTree Line64) (curHi : Nat)
    (curLine : Line64) {addr : Nat} (had : addr < 2 ^ 64) (hne : addr / 64 ≠ curHi)
    (c : Cell) (cs : List Cell) :
    flushAndSetCells lines curHi curLine addr (c :: cs) =
      setCellsAt (btSet58Line lines curHi curLine) addr (c :: cs) := by
  rcases c with ⟨p, b⟩
  unfold flushAndSetCells setCellsAt
  have hblt : Nat.blt addr (2 ^ 64) = true := Nat.blt_eq.mpr had
  have hbeq : (addr / 64 == curHi) = false := Bool.eq_false_iff.mpr (fun h => hne (beq_iff_eq.mp h))
  simp only [hblt, ↓reduceIte, hbeq, Bool.false_eq_true]
  cases btSet58Line lines curHi curLine <;> rfl

private theorem setCellsAt_cons (lines : BinTree Line64) {addr : Nat} (had : addr < 2 ^ 64)
    (c : Cell) (rest : List Cell) :
    setCellsAt lines addr (c :: rest) =
      flushAndSetCells lines (addr / 64)
        (btSet6Cell ((btGet 58 lines (addr / 64)).getD .empty) (addr % 64) c.1 c.2)
        (addr + 1) rest := by
  rcases c with ⟨p, b⟩
  unfold setCellsAt
  have hblt : Nat.blt addr (2 ^ 64) = true := Nat.blt_eq.mpr had
  simp only [hblt, ↓reduceIte]

private theorem flushAndSetCells_mapZero_slice (fm : FastMem) :
    ∀ (k : Nat) (lines : BinTree Line64) (hi addr : Nat) (lnOpt : Option Line64)
      (curLine : Line64) (remAfter : Nat),
      addr / 64 = hi →
      lnOpt = btGet 58 fm.lines hi →
      addr % 64 + k ≤ 64 →
      (0 < remAfter → addr % 64 + k = 64) →
      addr + k + remAfter ≤ 2 ^ 64 →
      flushAndSetCells lines hi curLine addr
          (FastMem.buildMapCells fm true Perm.rw hi lnOpt addr (k + remAfter)) =
        if remAfter == 0 then
          btSet58Line lines hi (mapZeroLineSlice lnOpt curLine (addr % 64) k)
        else
          setCellsAt (btSet58Line lines hi (mapZeroLineSlice lnOpt curLine (addr % 64) k))
            (addr + k)
            (FastMem.buildMapCells fm true Perm.rw (hi + 1) (btGet 58 fm.lines (hi + 1))
              (addr + k) remAfter)
  | 0, lines, hi, addr, lnOpt, curLine, remAfter, hdiv, hln, hlo, hfull, hwrap => by
    dsimp only [mapZeroLineSlice, Nat.add_zero]
    cases remAfter with
    | zero =>
      rfl
    | succ r =>
      have h64 : addr % 64 + 0 = 64 := hfull (Nat.succ_pos r)
      omega
  | k + 1, lines, hi, addr, lnOpt, curLine, remAfter, hdiv, hln, hlo, hfull, hwrap => by
    have had : addr < 2 ^ 64 := by omega
    have hsum : (k + 1) + remAfter = (k + remAfter) + 1 := by omega
    rw [hsum, buildMapCells_mapZero_succ]
    dsimp only
    simp only [hdiv, beq_self_eq_true, ↓reduceIte]
    rw [flushAndSetCells_cons_same lines hi curLine had hdiv]
    dsimp only [mapZeroLineSlice]
    set cell := mapZeroNewCell lnOpt (addr % 64)
    set curLine1 := btSet6Cell curLine (addr % 64) cell.1 cell.2
    by_cases hk0 : k = 0
    · subst hk0
      dsimp only [mapZeroLineSlice]
      rw [Nat.zero_add]
      cases remAfter with
      | zero =>
        rfl
      | succ r =>
        have h64 : addr % 64 + 1 = 64 := hfull (Nat.succ_pos r)
        have ha1_div : (addr + 1) / 64 = hi + 1 := by omega
        have ha1_lt : addr + 1 < 2 ^ 64 := by omega
        have hr0 : (r + 1 == 0) = false := rfl
        simp only [hr0, Bool.false_eq_true, ↓reduceIte]
        rw [buildMapCells_mapZero_succ, buildMapCells_mapZero_succ]
        dsimp only
        have hne_hi : (hi + 1 == hi) = false := Bool.eq_false_iff.mpr (by simp)
        simp only [ha1_div, hne_hi, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
        exact flushAndSetCells_cons_diff lines hi curLine1 ha1_lt (by omega) _ _
    · have ha1_div : (addr + 1) / 64 = hi := by omega
      have ha1_mod : (addr + 1) % 64 = Nat.add (addr % 64) 1 := by
        change (addr + 1) % 64 = addr % 64 + 1; omega
      have ih := flushAndSetCells_mapZero_slice fm k lines hi (addr + 1) lnOpt curLine1 remAfter
        ha1_div hln (by omega) (fun hr => by have := hfull hr; omega) (by omega)
      have hadd_assoc : addr + 1 + k = addr + (k + 1) := by omega
      rw [ha1_mod, hadd_assoc] at ih
      exact ih

private theorem setCellsAt_mapZero_step (fm : FastMem) (lines : BinTree Line64)
    (addr step remAfter : Nat)
    (hstep_pos : 0 < step)
    (hlo : addr % 64 + step ≤ 64)
    (hfull : 0 < remAfter → addr % 64 + step = 64)
    (hwrap : addr + step + remAfter ≤ 2 ^ 64)
    (hge : ∀ h : Nat, addr / 64 ≤ h → h < 2 ^ 58 → btGet 58 lines h = btGet 58 fm.lines h) :
    setCellsAt lines addr
        (FastMem.buildMapCells fm true Perm.rw (addr / 64) (btGet 58 fm.lines (addr / 64))
          addr (step + remAfter)) =
      let lines' := mapZeroLineStep lines (addr / 64) (addr % 64) step
      if remAfter == 0 then
        lines'
      else
        setCellsAt lines' (addr + step)
          (FastMem.buildMapCells fm true Perm.rw ((addr + step) / 64)
            (btGet 58 fm.lines ((addr + step) / 64)) (addr + step) remAfter) := by
  obtain ⟨k, rfl⟩ : ∃ k, step = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have had : addr < 2 ^ 64 := by omega
  have hsum : (k + 1) + remAfter = (k + remAfter) + 1 := by omega
  have hline_eq : btGet 58 lines (addr / 64) = btGet 58 fm.lines (addr / 64) :=
    hge (addr / 64) (Nat.le_refl _) (div64_lt_2pow58 had)
  have hstep_line :
      btSet58Line lines (addr / 64)
        (mapZeroLineSlice (btGet 58 fm.lines (addr / 64))
          ((btGet 58 lines (addr / 64)).getD .empty) (addr % 64) (k + 1)) =
      mapZeroLineStep lines (addr / 64) (addr % 64) (k + 1) := by
    unfold mapZeroLineStep
    rw [← hline_eq]
    cases btGet 58 lines (addr / 64) with
    | some ln => rfl
    | none =>
      dsimp only [Option.getD_none]
      cases hbeq : Nat.beq (k + 1) 64
      · rfl
      · have h64 : k + 1 = 64 := Nat.beq_eq.mp hbeq
        have hlo0 : addr % 64 = 0 := by omega
        simp only [↓reduceIte, h64, hlo0, mapZeroLineSlice_empty_64]
  have hmain := flushAndSetCells_mapZero_slice fm (k + 1) lines (addr / 64) addr
    (btGet 58 fm.lines (addr / 64)) ((btGet 58 lines (addr / 64)).getD .empty) remAfter
    rfl rfl hlo hfull hwrap
  rw [hsum, buildMapCells_mapZero_succ] at hmain ⊢
  dsimp only at hmain ⊢
  simp only [beq_self_eq_true, ↓reduceIte] at hmain ⊢
  rw [flushAndSetCells_cons_same _ _ _ had rfl] at hmain
  rw [setCellsAt_cons _ had, hmain, hstep_line]
  cases hrem0 : (remAfter == 0)
  · have hrpos : 0 < remAfter := by
      cases remAfter with
      | zero => simp at hrem0
      | succ r => exact Nat.succ_pos r
    have h64 := hfull hrpos
    have hdiv_next : (addr + (k + 1)) / 64 = addr / 64 + 1 := by omega
    rw [hdiv_next]
  · rfl

theorem mapZeroLinesLoop_eq (fm : FastMem) :
    ∀ (fuel : Nat) (lines : BinTree Line64) (addr rem : Nat),
      0 < rem →
      lineSpanFuel addr rem ≤ fuel →
      addr + rem ≤ 2 ^ 64 →
      (∀ h : Nat, addr / 64 ≤ h → h < 2 ^ 58 → btGet 58 lines h = btGet 58 fm.lines h) →
      mapZeroLinesLoop fuel lines addr rem =
        setCellsAt lines addr
          (FastMem.buildMapCells fm true Perm.rw (addr / 64) (btGet 58 fm.lines (addr / 64))
            addr rem)
  | 0, _, _, rem, hpos, hf, _, _ =>
    absurd (Nat.le_trans (lineSpanFuel_pos hpos) hf) (by omega)
  | fuel + 1, lines, addr, rem, hpos, hf, hwrap, hge => by
    unfold mapZeroLinesLoop
    have hd : Nat.div addr 64 = addr / 64 := rfl
    have hm : Nat.mod addr 64 = addr % 64 := rfl
    have hs : Nat.sub 64 (addr % 64) = 64 - addr % 64 := rfl
    cases rem with
    | zero => exact absurd hpos (Nat.lt_irrefl 0)
    | succ r =>
      dsimp only
      simp only [withForcedBinTree_eq, withForcedNat_eq]
      rw [hd, hm, hs]
      set step := min (r + 1) (64 - addr % 64)
      have hstep_pos : 0 < step := by omega
      have hlo_le : addr % 64 + step ≤ 64 := by omega
      have hrem_split : r + 1 = step + (r + 1 - step) := by omega
      have hfull : 0 < r + 1 - step → addr % 64 + step = 64 := by intro _; omega
      have ha_add : Nat.add addr step = addr + step := rfl
      have hr_sub : Nat.sub (r + 1) step = r + 1 - step := rfl
      rw [ha_add, hr_sub]
      have hstep_eq := setCellsAt_mapZero_step fm lines addr step (r + 1 - step)
        hstep_pos hlo_le hfull (by omega) hge
      rw [← hrem_split] at hstep_eq
      rw [hstep_eq]
      dsimp only
      rcases lineSpanFuel_step (Nat.succ_pos r) hf with hzero | hnext
      · rw [hzero]
        simp only [beq_self_eq_true, ↓reduceIte]
        cases fuel <;> rfl
      · by_cases hz : r + 1 - step = 0
        · rw [hz]
          simp only [beq_self_eq_true, ↓reduceIte]
          cases fuel <;> rfl
        · have hrpos : 0 < r + 1 - step := by omega
          have hzf : (r + 1 - step == 0) = false := beq_false_of_ne hz
          rw [hzf]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h64 := hfull hrpos
          have hge' : ∀ h : Nat, (addr + step) / 64 ≤ h → h < 2 ^ 58 →
              btGet 58 (mapZeroLineStep lines (addr / 64) (addr % 64) step) h =
                btGet 58 fm.lines h := by
            intro h hh hlt58
            have hne_hi : addr / 64 ≠ h := by omega
            have hhi_lt : addr / 64 < 2 ^ 58 := div64_lt_2pow58 (by omega)
            unfold mapZeroLineStep
            cases h58 : btGet 58 lines (addr / 64) with
            | some ln =>
              dsimp only
              rw [btSet58Line_eq, btGet_btSet_ne 58 (addr / 64) h lines _ hhi_lt hlt58 hne_hi]
              exact hge h (by omega) hlt58
            | none =>
              dsimp only
              cases Nat.beq step 64 <;>
                (simp only [↓reduceIte, Bool.false_eq_true, btSet58Line_eq];
                 rw [btGet_btSet_ne 58 (addr / 64) h lines _ hhi_lt hlt58 hne_hi];
                 exact hge h (by omega) hlt58)
          exact mapZeroLinesLoop_eq fm fuel _ (addr + step) (r + 1 - step) hrpos hnext
            (by omega) hge'


end Symbolic.BugInjection.Proofs.CliExec.RadixMemVmBatched
