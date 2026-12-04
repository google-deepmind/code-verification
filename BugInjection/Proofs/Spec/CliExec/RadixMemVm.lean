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
public import BugInjection.Proofs.Spec.CliExec.RadixMemLine

/-!
# Virtual Memory Operations on `FastMem`

Provides computable `FastMem` counterparts and `Arm64.Memory` agreement theorems for Linux virtual
memory and path syscalls (`brk`, `munmap`, `mmap`, `mprotect`, `mremap`, `openat`), backed by
`BinTree` key deletion (`btDel`) and on-demand materialization of the lazy stack fallback. Supports `brk`, `munmap`, and `mprotect` over `FastMem`.
-/

@[expose] public section

namespace Symbolic.BugInjection.Proofs.CliExec.RadixMemVm

set_option autoImplicit false

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem

/-- `btDel d tr k` deletes key `k` at depth `d` in `tr` and collapses empty branches. -/
def btDel {α : Type} : Nat → BinTree α → Nat → BinTree α
  | _, .empty, _ => .empty
  | _, .twig kj v, k => if Nat.beq k kj then .empty else .twig kj v
  | 0, .branch _ _, _ => .empty
  | d + 1, .branch lo hi, k =>
    if Nat.beq (Nat.mod k 2) 0 then
      let lo' := btDel d lo (Nat.div k 2)
      match lo', hi with
      | .empty, .empty => .empty
      | _, _ => mkBranchL lo' hi
    else
      let hi' := btDel d hi (Nat.div k 2)
      match lo, hi' with
      | .empty, .empty => .empty
      | _, _ => mkBranchR lo hi'

theorem btGet_btDel_same {α : Type} :
    ∀ (d : Nat) (tr : BinTree α) (k : Nat), btGet d (btDel d tr k) k = none
  | d, .empty, _ => by cases d <;> rfl
  | d, .twig kj v, k => by
    unfold btDel
    by_cases h : Nat.beq k kj = true
    · simp [h]
    · simp [h]
  | 0, .branch _ _, _ => rfl
  | d + 1, .branch lo hi, k => by
    dsimp only [btDel]
    by_cases hm : Nat.beq (Nat.mod k 2) 0 = true
    · simp only [hm, ↓reduceIte]
      generalize hlo : btDel d lo (Nat.div k 2) = lo'
      have ih := btGet_btDel_same d lo (Nat.div k 2)
      rw [hlo] at ih
      cases lo' <;> cases hi <;> simp [btGet, hm, ih]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      generalize hhi : btDel d hi (Nat.div k 2) = hi'
      have ih := btGet_btDel_same d hi (Nat.div k 2)
      rw [hhi] at ih
      cases lo <;> cases hi' <;> simp [btGet, hm, ih]

theorem btGet_btDel_ne {α : Type} :
    ∀ (d : Nat) (tr : BinTree α) (k j : Nat),
      k < 2 ^ d → j < 2 ^ d → j ≠ k → btGet d (btDel d tr k) j = btGet d tr j
  | d, .empty, _, _, _, _, _ => by cases d <;> rfl
  | d, .twig kj v, k, j, _, _, hne => by
    unfold btDel
    by_cases hk : Nat.beq k kj = true
    · have hkj : k = kj := Nat.beq_eq.mp hk
      subst hkj
      have hjk : Nat.beq j k = false := Bool.eq_false_iff.mpr fun h => hne (Nat.beq_eq.mp h)
      simp [hjk]
    · simp [hk]
  | 0, .branch _ _, k, j, hk, hj, hne => by omega
  | d + 1, .branch lo hi, k, j, hk, hj, hne => by
    have hk2 : Nat.div k 2 < 2 ^ d := by
      change k / 2 < 2 ^ d
      rw [Nat.pow_succ] at hk
      omega
    have hj2 : Nat.div j 2 < 2 ^ d := by
      change j / 2 < 2 ^ d
      rw [Nat.pow_succ] at hj
      omega
    dsimp only [btDel]
    by_cases hmk : Nat.beq (Nat.mod k 2) 0 = true
    · simp only [hmk, ↓reduceIte]
      generalize hlo : btDel d lo (Nat.div k 2) = lo'
      have hbr : btGet (d + 1)
          (match lo', hi with
           | .empty, .empty => .empty
           | _, _ => mkBranchL lo' hi) j =
          btGet (d + 1) (.branch lo' hi) j := by
        cases lo' <;> cases hi <;> simp [btGet]
      refine hbr.trans ?_
      rw [← hlo]
      dsimp only [btGet]
      by_cases hmj : Nat.beq (Nat.mod j 2) 0 = true
      · simp only [hmj, ↓reduceIte]
        have hne2 : Nat.div j 2 ≠ Nat.div k 2 := by
          change j / 2 ≠ k / 2
          have hm1 : k % 2 = 0 := Nat.beq_eq.mp hmk
          have hm2 : j % 2 = 0 := Nat.beq_eq.mp hmj
          omega
        exact btGet_btDel_ne d lo (Nat.div k 2) (Nat.div j 2) hk2 hj2 hne2
      · simp only [hmj, Bool.false_eq_true, ↓reduceIte]
    · simp only [hmk, Bool.false_eq_true, ↓reduceIte]
      generalize hhi : btDel d hi (Nat.div k 2) = hi'
      have hbr : btGet (d + 1)
          (match lo, hi' with
           | .empty, .empty => .empty
           | _, _ => mkBranchR lo hi') j =
          btGet (d + 1) (.branch lo hi') j := by
        cases lo <;> cases hi' <;> simp [btGet]
      refine hbr.trans ?_
      rw [← hhi]
      dsimp only [btGet]
      by_cases hmj : Nat.beq (Nat.mod j 2) 0 = true
      · simp only [hmj, ↓reduceIte]
      · simp only [hmj, Bool.false_eq_true, ↓reduceIte]
        have hne2 : Nat.div j 2 ≠ Nat.div k 2 := by
          change j / 2 ≠ k / 2
          have hm1 : k % 2 ≠ 0 := fun h => hmk (Nat.beq_eq.mpr h)
          have hm2 : j % 2 ≠ 0 := fun h => hmj (Nat.beq_eq.mpr h)
          omega
        exact btGet_btDel_ne d hi (Nat.div k 2) (Nat.div j 2) hk2 hj2 hne2

/-- Delete the byte cell at `addr < 2 ^ 64` from `lines`, and prune the outer line entry if empty. -/
def delRawCell (lines : BinTree Line64) (addr : Nat) : BinTree Line64 :=
  let hi := Nat.div addr 64
  let lo := Nat.mod addr 64
  match btGet 58 lines hi with
  | none => lines
  | some ln =>
    match btDel 6 ln lo with
    | .empty => btDel 58 lines hi
    | ln' => btSet58Line lines hi ln'

theorem rawCellAt_delRawCell_same (lines : BinTree Line64) {addr : Nat} (_h : addr < 2 ^ 64) :
    rawCellAt (delRawCell lines addr) addr = none := by
  dsimp only [delRawCell, rawCellAt]
  have hd : Nat.div addr 64 = addr / 64 := rfl
  have hm : Nat.mod addr 64 = addr % 64 := rfl
  rw [hd, hm]
  cases h58 : btGet 58 lines (addr / 64) with
  | none => simp [h58]
  | some ln =>
    dsimp only
    generalize hdel : btDel 6 ln (addr % 64) = ln'
    have h6 := btGet_btDel_same 6 ln (addr % 64)
    rw [hdel] at h6
    cases ln' with
    | empty => dsimp only; simp [btGet_btDel_same]
    | twig j u => dsimp only; simp [btSet58Line_eq, btGet_btSet_same', h6]
    | branch x y => dsimp only; simp [btSet58Line_eq, btGet_btSet_same', h6]

theorem rawCellAt_delRawCell_ne (lines : BinTree Line64) {addr a : Nat}
    (haddr : addr < 2 ^ 64) (ha : a < 2 ^ 64) (hne : a ≠ addr) :
    rawCellAt (delRawCell lines addr) a = rawCellAt lines a := by
  dsimp only [delRawCell, rawCellAt]
  have hd : Nat.div addr 64 = addr / 64 := rfl
  have hm : Nat.mod addr 64 = addr % 64 := rfl
  rw [hd, hm]
  cases h58 : btGet 58 lines (addr / 64) with
  | none => rfl
  | some ln =>
    dsimp only
    have hhi_addr : addr / 64 < 2 ^ 58 := div64_lt_2pow58 haddr
    have hhi_a : a / 64 < 2 ^ 58 := div64_lt_2pow58 ha
    by_cases hhieq : a / 64 = addr / 64
    · have hlo_ne : a % 64 ≠ addr % 64 := by omega
      have h6ne := btGet_btDel_ne 6 ln (addr % 64) (a % 64)
        (mod64_lt_2pow6 addr) (mod64_lt_2pow6 a) hlo_ne
      rw [hhieq, h58]
      cases hdel : btDel 6 ln (addr % 64) with
      | empty =>
        dsimp only
        rw [hdel] at h6ne
        simp [btGet_btDel_same, ← h6ne]
      | twig j u =>
        dsimp only
        rw [hdel] at h6ne
        simp [btSet58Line_eq, btGet_btSet_same', h6ne]
      | branch x y =>
        dsimp only
        rw [hdel] at h6ne
        simp [btSet58Line_eq, btGet_btSet_same', h6ne]
    · cases hdel : btDel 6 ln (addr % 64) with
      | empty =>
        dsimp only
        rw [btGet_btDel_ne 58 lines (addr / 64) (a / 64) hhi_addr hhi_a hhieq]
      | twig j u =>
        dsimp only
        rw [btSet58Line_eq, btGet_btSet_ne 58 (addr / 64) (a / 64) lines _ hhi_addr hhi_a
          (Ne.symm hhieq)]
      | branch x y =>
        dsimp only
        rw [btSet58Line_eq, btGet_btSet_ne 58 (addr / 64) (a / 64) lines _ hhi_addr hhi_a
          (Ne.symm hhieq)]

/-- Materialize untouched stack-fallback bytes in `[sb, sb + cnt)` (`sb + cnt ≤ 2 ^ 64`). -/
def materializeStackLoop (lines : BinTree Line64) (sb : Nat) : Nat → BinTree Line64
  | 0 => lines
  | k + 1 =>
    let addr := sb + k
    match rawCellAt lines addr with
    | some _ => materializeStackLoop lines sb k
    | none =>
      withForcedBinTree (setRawCell lines addr (some (Perm.rw, {}), 0#8)) fun lines' =>
        materializeStackLoop lines' sb k

theorem rawCellAt_materializeStackLoop (lines : BinTree Line64) (sb cnt : Nat)
    (htop : sb + cnt ≤ 2 ^ 64) (a : Nat) (ha : a < 2 ^ 64) :
    rawCellAt (materializeStackLoop lines sb cnt) a =
      match rawCellAt lines a with
      | some c => some c
      | none => if sb ≤ a && a < sb + cnt then some (some (Perm.rw, {}), 0#8) else none := by
  induction cnt generalizing lines with
  | zero =>
    dsimp only [materializeStackLoop]
    cases rawCellAt lines a with
    | some _ => rfl
    | none => simp
  | succ k ih =>
    dsimp only [materializeStackLoop]
    have htop' : sb + k ≤ 2 ^ 64 := by omega
    have haddr_lt : sb + k < 2 ^ 64 := by omega
    cases hcur : rawCellAt lines (sb + k) with
    | some c0 =>
      rw [ih lines htop']
      by_cases heq : a = sb + k
      · subst heq; simp [hcur]
      · cases rawCellAt lines a with
        | some c => rfl
        | none =>
          have hiff : (sb ≤ a ∧ a < sb + k) ↔ (sb ≤ a ∧ a < sb + (k + 1)) := by omega
          by_cases hr : sb ≤ a ∧ a < sb + k
          · have hr2 := hiff.mp hr
            simp [hr, hr2]
          · have hr2 : ¬ (sb ≤ a ∧ a < sb + (k + 1)) := fun h => hr (hiff.mpr h)
            simp [hr, hr2]
    | none =>
      simp only [withForcedBinTree_eq]
      rw [ih (setRawCell lines (sb + k) (some (Perm.rw, {}), 0#8)) htop']
      by_cases heq : a = sb + k
      · subst heq
        rw [rawCellAt_setRawCell_same]
        have hr : sb ≤ sb + k ∧ sb + k < sb + (k + 1) := by omega
        simp [hcur, hr]
      · rw [rawCellAt_setRawCell_ne lines _ haddr_lt ha heq]
        cases rawCellAt lines a with
        | some c => rfl
        | none =>
          have hiff : (sb ≤ a ∧ a < sb + k) ↔ (sb ≤ a ∧ a < sb + (k + 1)) := by omega
          by_cases hr : sb ≤ a ∧ a < sb + k
          · have hr2 := hiff.mp hr
            simp [hr, hr2]
          · have hr2 : ¬ (sb ≤ a ∧ a < sb + (k + 1)) := fun h => hr (hiff.mpr h)
            simp [hr, hr2]

/-- Materialize `fm`'s lazy zero-stack fallback so `stackBase = 0 ∧ stackTop = 0`. -/
def materializeStackFallback (fm : FastMem) : FastMem :=
  let top' := min fm.stackTop (2 ^ 64)
  if top' ≤ fm.stackBase then
    { lines := fm.lines, stackBase := 0, stackTop := 0 }
  else
    { lines := materializeStackLoop fm.lines fm.stackBase (top' - fm.stackBase)
      stackBase := 0
      stackTop := 0 }

theorem materializeStackFallback_cellAt (fm : FastMem) (a : BitVec 64) :
    (materializeStackFallback fm).cellAt a = fm.cellAt a := by
  unfold materializeStackFallback
  set top' := min fm.stackTop (2 ^ 64)
  have ha := a.isLt
  have hlt_iff : a.toNat < top' ↔ a.toNat < fm.stackTop := by omega
  by_cases hle : top' ≤ fm.stackBase
  · simp only [hle, ↓reduceIte, FastMem.cellAt]
    cases rawCellAt fm.lines a.toNat with
    | some c => rfl
    | none =>
      have hnot : ¬ (fm.stackBase ≤ a.toNat ∧ a.toNat < fm.stackTop) := by omega
      simp [hnot]
  · simp only [hle, ↓reduceIte, FastMem.cellAt]
    have hsub : fm.stackBase + (top' - fm.stackBase) = top' := by omega
    have htop_le : fm.stackBase + (top' - fm.stackBase) ≤ 2 ^ 64 := by omega
    rw [rawCellAt_materializeStackLoop fm.lines fm.stackBase (top' - fm.stackBase) htop_le
      a.toNat ha, hsub]
    cases rawCellAt fm.lines a.toNat with
    | some c => rfl
    | none =>
      by_cases hr : fm.stackBase ≤ a.toNat ∧ a.toNat < top'
      · have hr' : fm.stackBase ≤ a.toNat ∧ a.toNat < fm.stackTop := ⟨hr.1, hlt_iff.mp hr.2⟩
        simp [hr, hr']
      · have hr' : ¬ (fm.stackBase ≤ a.toNat ∧ a.toNat < fm.stackTop) :=
          fun h => hr ⟨h.1, hlt_iff.mpr h.2⟩
        simp [hr, hr']

end Symbolic.BugInjection.Proofs.CliExec.RadixMemVm

namespace Symbolic.BugInjection.Proofs.CliExec.RadixMem.FastMem

set_option autoImplicit false

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm

/-- Check that `[addr, addr + n)` is mapped anonymous (`Memory.allAnon`). -/
def allAnon (fm : FastMem) (addr : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => fm.isAnon addr && fm.allAnon (addr + 1#64) n

theorem allAnon_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) :
    ∀ (n : Nat) (addr : BitVec 64), fm.allAnon addr n = m.allAnon addr n
  | 0, _ => rfl
  | n + 1, addr => by
    simp only [allAnon, Mem.allAnon, fm.isAnon_eq h addr, allAnon_eq h n (addr + 1#64)]

/-- Count bytes in `[addr, addr + n)` whose `perm` satisfies `pred` (`Mem.countPerm`). -/
def countPerm (fm : FastMem) (pred : Option Perm → Bool) (addr : BitVec 64) : Nat → Nat
  | 0 => 0
  | n + 1 => (if pred (fm.perm addr) then 1 else 0) + fm.countPerm pred (addr + 1#64) n

theorem countPerm_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (pred : Option Perm → Bool) :
    ∀ (n : Nat) (addr : BitVec 64), fm.countPerm pred addr n = m.countPerm pred addr n
  | 0, _ => rfl
  | n + 1, addr => by
    simp only [countPerm, Mem.countPerm, fm.perm_eq h addr, countPerm_eq h pred n (addr + 1#64)]

def countRw (fm : FastMem) (addr : BitVec 64) (n : Nat) : Nat :=
  fm.countPerm (· == some Perm.rw) addr n

theorem countRw_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (addr : BitVec 64) (n : Nat) :
    fm.countRw addr n = m.countRw addr n :=
  fm.countPerm_eq h (· == some Perm.rw) n addr

/-- Delete cell `a` from `fm.lines` when `a` lies outside `[stackBase, stackTop)`. -/
def delCellDisjoint (fm : FastMem) (a : BitVec 64) : FastMem :=
  match fm with
  | ⟨lines, sb, top⟩ =>
    withForcedBinTree (delRawCell lines a.toNat) fun lines' => ⟨lines', sb, top⟩

def unmapLoop (onlyWritable : Bool) (fm : FastMem) (addr : BitVec 64) : Nat → FastMem
  | 0 => fm
  | rem + 1 =>
    let shouldDel :=
      if onlyWritable then (fm.perm addr).w else !(fm.perm addr).frozen
    let fm' := if shouldDel then fm.delCellDisjoint addr else fm
    unmapLoop onlyWritable fm' (addr + 1#64) rem

theorem unmapLoop_cellAt (onlyWritable : Bool) :
    ∀ (rem : Nat) (fm : FastMem) (base a : BitVec 64),
      rem ≤ 2 ^ 64 →
      (∀ x : BitVec 64, (x - base).toNat < rem → ¬ (fm.stackBase ≤ x.toNat ∧ x.toNat < fm.stackTop)) →
      (unmapLoop onlyWritable fm base rem).cellAt a =
        if (a - base).toNat < rem &&
            (if onlyWritable then (fm.perm a).w else !(fm.perm a).frozen) then
          none
        else
          fm.cellAt a
  | 0, fm, base, a, _, _ => by simp [unmapLoop]
  | rem + 1, fm, base, a, hrem, hdisj => by
    dsimp only [unmapLoop]
    set shouldDel := if onlyWritable then (fm.perm base).w else !(fm.perm base).frozen
    set fm' := if shouldDel then fm.delCellDisjoint base else fm
    have hdisj_base : ¬ (fm.stackBase ≤ base.toNat ∧ base.toNat < fm.stackTop) :=
      hdisj base (by simp)
    have hfm'_same : shouldDel = true → fm'.cellAt base = none := by
      intro hsd
      rcases fm with ⟨lines, sb, top⟩
      dsimp only [fm', delCellDisjoint]
      simp only [hsd, ↓reduceIte, withForcedBinTree_eq]
      dsimp only [cellAt]
      rw [rawCellAt_delRawCell_same lines base.isLt]
      simp [hdisj_base]
    have hfm'_other : ∀ x : BitVec 64, x ≠ base → fm'.cellAt x = fm.cellAt x := by
      intro x hne
      by_cases hsd : shouldDel = true
      · rcases fm with ⟨lines, sb, top⟩
        dsimp only [fm', delCellDisjoint]
        simp only [hsd, ↓reduceIte, withForcedBinTree_eq]
        dsimp only [cellAt]
        have hne_nat : x.toNat ≠ base.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
        rw [rawCellAt_delRawCell_ne lines base.isLt x.isLt hne_nat]
      · simp [fm', hsd]
    have hdisj' : ∀ x : BitVec 64, (x - (base + 1#64)).toNat < rem →
        ¬ (fm'.stackBase ≤ x.toNat ∧ x.toNat < fm'.stackTop) := by
      intro x hx
      have hsb_eq : fm'.stackBase = fm.stackBase ∧ fm'.stackTop = fm.stackTop := by
        rcases fm with ⟨lines, sb, top⟩
        by_cases hsd : shouldDel = true <;> simp [fm', hsd, delCellDisjoint, withForcedBinTree_eq]
      rw [hsb_eq.1, hsb_eq.2]
      apply hdisj x
      by_cases hxb : x = base
      · subst hxb; simp
      · have hstep := toNat_sub_succ_base hxb
        omega
    rw [unmapLoop_cellAt onlyWritable rem fm' (base + 1#64) a (by omega) hdisj']
    by_cases hab : a = base
    · subst hab
      have hnot_rem : ¬ ((a - (a + 1#64)).toNat < rem) := by
        have hsub : a - (a + 1#64) = BitVec.ofNat 64 (2 ^ 64 - 1) := by bv_omega
        rw [hsub]; simp; omega
      have hz : (a - a).toNat < rem + 1 := by simp
      have hlhs : (decide ((a - (a + 1#64)).toNat < rem) &&
          (if onlyWritable then (fm'.perm a).w else !(fm'.perm a).frozen)) = false := by
        simp only [decide_eq_false hnot_rem, Bool.false_and]
      rw [hlhs]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change fm'.cellAt a = if decide ((a - a).toNat < rem + 1) && shouldDel then none else fm.cellAt a
      rw [decide_eq_true hz, Bool.true_and]
      by_cases hsd : shouldDel = true
      · simp only [hsd, ↓reduceIte, hfm'_same hsd]
      · simp [fm', hsd]
    · have hc_eq := hfm'_other a hab
      have hp_eq : fm'.perm a = fm.perm a := by simp only [perm, hc_eq]
      rw [hc_eq, hp_eq]
      have hstep := toNat_sub_succ_base hab
      have hiff : ((a - (base + 1#64)).toNat < rem) ↔ ((a - base).toNat < rem + 1) := by omega
      by_cases hlt : (a - (base + 1#64)).toNat < rem
      · simp only [hlt, hiff.mp hlt, decide_true, Bool.true_and]
      · have hlt2 : ¬ ((a - base).toNat < rem + 1) := fun h => hlt (hiff.mpr h)
        simp only [hlt, hlt2, decide_false, Bool.false_and]

/-- Materialize the lazy stack fallback if `[base, base + clen)` can overlap `[stackBase, stackTop)`. -/
def prepareUnmapFastMem (fm : FastMem) (base : BitVec 64) (clen : Nat) : FastMem :=
  if fm.stackTop ≤ fm.stackBase then
    fm
  else if base.toNat + clen ≤ 2 ^ 64 &&
      (base.toNat + clen ≤ fm.stackBase || fm.stackTop ≤ base.toNat) then
    fm
  else
    materializeStackFallback fm

theorem prepareUnmapFastMem_spec (fm : FastMem) (base : BitVec 64) (clen : Nat) :
    (∀ a : BitVec 64, (prepareUnmapFastMem fm base clen).cellAt a = fm.cellAt a) ∧
    (∀ x : BitVec 64, (x - base).toNat < clen →
      ¬ ((prepareUnmapFastMem fm base clen).stackBase ≤ x.toNat ∧
         x.toNat < (prepareUnmapFastMem fm base clen).stackTop)) := by
  unfold prepareUnmapFastMem
  split
  · exact ⟨fun _ => rfl, fun _ _ h => by omega⟩
  · split
    · rename_i _ h2
      refine ⟨fun _ => rfl, fun x hx hst => ?_⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
      have hrng := (sub_lt_iff_range h2.1).mp hx
      omega
    · refine ⟨materializeStackFallback_cellAt fm, fun x _ hst => ?_⟩
      unfold materializeStackFallback at hst
      dsimp only at hst
      split at hst <;> simp at hst

/-- Unmap writable bytes in `[base, base + len)`. -/
def unmapWritable (fm : FastMem) (base : BitVec 64) (len : Nat) : FastMem :=
  let clen := min len (2 ^ 64)
  let fm0 := prepareUnmapFastMem fm base clen
  unmapLoop true fm0 base clen

/-- Unmap non-frozen bytes in `[base, base + len)` (`Memory.unmapNonFrozen`). -/
def unmapNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat) : FastMem :=
  let clen := min len (2 ^ 64)
  let fm0 := prepareUnmapFastMem fm base clen
  unmapLoop false fm0 base clen

theorem unmapNonFrozen_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (base : BitVec 64) (len : Nat) :
    (fm.unmapNonFrozen base len).Agrees (m.unmapNonFrozen base len) := by
  intro a
  dsimp only [unmapNonFrozen, Mem.unmapNonFrozen]
  set clen := min len (2 ^ 64)
  obtain ⟨hcell0, hdisj0⟩ := prepareUnmapFastMem_spec fm base clen
  rw [unmapLoop_cellAt false clen _ base a (Nat.min_le_right _ _) hdisj0]
  have hp0 : (prepareUnmapFastMem fm base clen).perm a = m.perm a := by
    rw [← fm.perm_eq h a]; simp only [perm, hcell0 a]
  rw [hp0, hcell0 a, h a]
  have hclen_iff : (a - base).toNat < clen ↔ (a - base).toNat < len := by
    have := (a - base).isLt; omega
  by_cases hl : (a - base).toNat < clen
  · simp only [hl, hclen_iff.mp hl, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  · have hl2 : ¬ ((a - base).toNat < len) := fun h' => hl (hclen_iff.mpr h')
    simp only [hl, hl2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

def setPermLoop (p : Perm) (fm : FastMem) (addr : BitVec 64) : Nat → FastMem
  | 0 => fm
  | rem + 1 =>
    let fm' :=
      if (fm.perm addr).mapped && !(fm.perm addr).frozen then
        fm.setCell addr (some (p, { lazyFree := fm.isLazyFree addr, anon := fm.isAnon addr }),
          fm.read8 addr)
      else
        fm
    setPermLoop p fm' (addr + 1#64) rem

theorem setPermLoop_cellAt (p : Perm) :
    ∀ (rem : Nat) (fm : FastMem) (base a : BitVec 64),
      rem ≤ 2 ^ 64 →
      (setPermLoop p fm base rem).cellAt a =
        if (a - base).toNat < rem && (fm.perm a).mapped && !(fm.perm a).frozen then
          some (some (p, { lazyFree := fm.isLazyFree a, anon := fm.isAnon a }), fm.read8 a)
        else
          fm.cellAt a
  | 0, fm, base, a, _ => by simp [setPermLoop]
  | rem + 1, fm, base, a, hrem => by
    dsimp only [setPermLoop]
    set cond := ((fm.perm base).mapped && !(fm.perm base).frozen)
    set newC : Cell := (some (p, { lazyFree := fm.isLazyFree base, anon := fm.isAnon base }),
      fm.read8 base)
    set fm' := if cond then fm.setCell base newC else fm
    have hfm'_other : ∀ x : BitVec 64, x ≠ base → fm'.cellAt x = fm.cellAt x := by
      intro x hne
      by_cases hc : cond = true
      · simp only [fm', hc, ↓reduceIte, cellAt_setCell_ne fm newC hne]
      · simp [fm', hc]
    rw [setPermLoop_cellAt p rem fm' (base + 1#64) a (by omega)]
    by_cases hab : a = base
    · subst hab
      have hnot_rem : ¬ ((a - (a + 1#64)).toNat < rem) := by
        have hsub : a - (a + 1#64) = BitVec.ofNat 64 (2 ^ 64 - 1) := by bv_omega
        rw [hsub]; simp; omega
      have hz : (a - a).toNat < rem + 1 := by simp
      have hlhs : (decide ((a - (a + 1#64)).toNat < rem) && (fm'.perm a).mapped && !(fm'.perm a).frozen) = false := by
        simp only [decide_eq_false hnot_rem, Bool.false_and]
      rw [hlhs]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change fm'.cellAt a = if decide ((a - a).toNat < rem + 1) && (fm.perm a).mapped && !(fm.perm a).frozen then some newC else fm.cellAt a
      rw [decide_eq_true hz, Bool.true_and]
      change fm'.cellAt a = if cond then some newC else fm.cellAt a
      by_cases hc : cond = true
      · simp only [hc, ↓reduceIte, fm', cellAt_setCell_same]
      · simp [hc, fm']
    · have hc_eq := hfm'_other a hab
      have hp_eq : fm'.perm a = fm.perm a := by simp only [perm, hc_eq]
      have hlf_eq : fm'.isLazyFree a = fm.isLazyFree a := by simp only [isLazyFree, hc_eq]
      have han_eq : fm'.isAnon a = fm.isAnon a := by simp only [isAnon, hc_eq]
      have hr_eq : fm'.read8 a = fm.read8 a := by
        rw [read8_eq_of_cellAt, read8_eq_of_cellAt, hc_eq]
      rw [hc_eq, hp_eq, hlf_eq, han_eq, hr_eq]
      have hstep := toNat_sub_succ_base hab
      have hiff : ((a - (base + 1#64)).toNat < rem) ↔ ((a - base).toNat < rem + 1) := by omega
      by_cases hlt : (a - (base + 1#64)).toNat < rem
      · simp only [hlt, hiff.mp hlt, decide_true, Bool.true_and]
      · have hlt2 : ¬ ((a - base).toNat < rem + 1) := fun h => hlt (hiff.mpr h)
        simp only [hlt, hlt2, decide_false, Bool.false_and]

/-- Set permission of non-frozen mapped bytes in `[base, base + len)` to `p` (`Memory.setPermNonFrozen`). -/
def setPermNonFrozen (fm : FastMem) (base : BitVec 64) (len : Nat) (p : Perm) : FastMem :=
  let clen := min len (2 ^ 64)
  setPermLoop p fm base clen

theorem setPermNonFrozen_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (base : BitVec 64) (len : Nat) (p : Perm) :
    (fm.setPermNonFrozen base len p).Agrees (m.setPermNonFrozen base len p) := by
  intro a
  dsimp only [setPermNonFrozen, Mem.setPermNonFrozen]
  set clen := min len (2 ^ 64)
  rw [setPermLoop_cellAt p clen fm base a (Nat.min_le_right _ _),
    fm.perm_eq h a, fm.isLazyFree_eq h a, fm.isAnon_eq h a, fm.read8_eq h a, h a]
  have hclen_iff : (a - base).toNat < clen ↔ (a - base).toNat < len := by
    have := (a - base).isLt; omega
  by_cases hl : (a - base).toNat < clen
  · simp only [hl, hclen_iff.mp hl, decide_true, Bool.true_and]
  · have hl2 : ¬ ((a - base).toNat < len) := fun h' => hl (hclen_iff.mpr h')
    simp only [hl, hl2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]


end Symbolic.BugInjection.Proofs.CliExec.RadixMem.FastMem
