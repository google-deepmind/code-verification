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
public import BugInjection.Proofs.Spec.CliExec.RadixMemVmBatchedB

/-!
# 64-Byte Line-Batched `FastMem` VM Operations

Exposes `FastMem.allPermB`, `canMapB`, `allAnonB`, `countPermB`, `countRwB`, `unmapWritableB`,
`unmapNonFrozenB`, `mapZeroB`, `setPermNonFrozenB`, and `sanitizeMmapAddrFastB` with value-level
equality (`=`) to the per-byte `FastMem` VM operations.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.RadixMemVmBatched

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm

theorem findMappedByteFast_add (fm : FastMem) (base : BitVec 64) :
    ∀ (n1 n2 curOff : Nat),
      findMappedByteFast fm base curOff (n1 + n2) =
        match findMappedByteFast fm base curOff n1 with
        | some off => some off
        | none => findMappedByteFast fm base (curOff + n1) n2
  | 0, n2, curOff => by simp [findMappedByteFast]
  | n1 + 1, n2, curOff => by
    have h1 : (n1 + 1) + n2 = (n1 + n2) + 1 := by omega
    rw [h1]
    dsimp only [findMappedByteFast]
    split
    · rfl
    · rw [findMappedByteFast_add fm base n1 n2 (curOff + 1)]
      have hadd : curOff + 1 + n1 = curOff + (n1 + 1) := by omega
      rw [hadd]

def lineSliceFindMapped (sb top : Nat) (lnOpt : Option Line64) (addr lo curOff : Nat) :
    Nat → Option Nat
  | 0 => none
  | k + 1 =>
    if (optCellPerm sb top addr lnOpt lo).mapped then
      some curOff
    else
      lineSliceFindMapped sb top lnOpt (Nat.add addr 1) (Nat.add lo 1) (Nat.add curOff 1) k

theorem lineSliceFindMapped_eq (fm : FastMem) (base : BitVec 64) :
    ∀ (k curOff : Nat) (lnOpt : Option Line64),
      let addr := base.toNat + curOff
      lnOpt = btGet 58 fm.lines (addr / 64) →
      addr % 64 + k ≤ 64 →
      addr + k ≤ 2 ^ 64 →
      lineSliceFindMapped fm.stackBase fm.stackTop lnOpt addr (addr % 64) curOff k =
        findMappedByteFast fm base curOff k
  | 0, _, _, _, _, _ => rfl
  | k + 1, curOff, lnOpt, hln, hlo, hwrap => by
    dsimp only [lineSliceFindMapped, findMappedByteFast]
    set addr := base.toNat + curOff
    have had : addr < 2 ^ 64 := by omega
    have hbv_eq : base + BitVec.ofNat 64 curOff = BitVec.ofNat 64 addr := by
      have hb : BitVec.ofNat 64 base.toNat = base := by simp
      rw [← hb, bv_ofNat_add]
    rw [hln, optCellPerm_eq fm addr had, hbv_eq]
    cases (fm.perm (BitVec.ofNat 64 addr)).mapped
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · have hdiv : (base.toNat + (curOff + 1)) / 64 = addr / 64 := by omega
        have hmod : (base.toNat + (curOff + 1)) % 64 = addr % 64 + 1 := by omega
        have ha1 : Nat.add addr 1 = base.toNat + (curOff + 1) := by
          change addr + 1 = base.toNat + (curOff + 1); omega
        have hlo1 : Nat.add (addr % 64) 1 = (base.toNat + (curOff + 1)) % 64 := by
          change addr % 64 + 1 = _; omega
        have hc1 : Nat.add curOff 1 = curOff + 1 := rfl
        rw [ha1, hlo1, hc1]
        exact lineSliceFindMapped_eq fm base k (curOff + 1) _
          (congrArg (btGet 58 fm.lines) hdiv.symm) (by omega) (by omega)
    · rfl

theorem findMappedByteFast_unmapped_slice (fm : FastMem) (base : BitVec 64) :
    ∀ (k curOff : Nat),
      let addr := base.toNat + curOff
      btGet 58 fm.lines (addr / 64) = none →
      addr % 64 + k ≤ 64 →
      addr + k ≤ 2 ^ 64 →
      (addr + k ≤ fm.stackBase ∨ fm.stackTop ≤ addr) →
      findMappedByteFast fm base curOff k = none
  | 0, _, _, _, _, _ => rfl
  | k + 1, curOff, hnone, hlo, hwrap, hdisj => by
    dsimp only [findMappedByteFast]
    set addr := base.toNat + curOff
    have had : addr < 2 ^ 64 := by omega
    have hbv_eq : base + BitVec.ofNat 64 curOff = BitVec.ofNat 64 addr := by
      have hb : BitVec.ofNat 64 base.toNat = base := by simp
      rw [← hb, bv_ofNat_add]
    have hto : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt had
    have hpm : (fm.perm (BitVec.ofNat 64 addr)).mapped = false := by
      simp only [FastMem.perm, FastMem.cellAt, rawCellAt, hto, hnone]
      have hst : (decide (fm.stackBase ≤ addr) && decide (addr < fm.stackTop)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp [hst]
    rw [hbv_eq, hpm]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0; rfl
    · have hdiv : (base.toNat + (curOff + 1)) / 64 = addr / 64 := by omega
      exact findMappedByteFast_unmapped_slice fm base k (curOff + 1)
        (by rw [hdiv]; exact hnone) (by omega) (by omega) (by omega)

def findMappedByteLinesLoop (fm : FastMem) : Nat → Nat → Nat → Nat → Option Nat
  | _, _, _, 0 => none
  | 0, _, _, _ + 1 => none
  | fuel + 1, addr, curOff, rem =>
    let hi := Nat.div addr 64
    let lo := Nat.mod addr 64
    let step := min rem (Nat.sub 64 lo)
    let lnOpt := btGet 58 fm.lines hi
    let sliceHit :=
      match lnOpt with
      | none =>
        if Nat.ble (Nat.add addr step) fm.stackBase || Nat.ble fm.stackTop addr then
          none
        else
          lineSliceFindMapped fm.stackBase fm.stackTop none addr lo curOff step
      | some ln =>
        lineSliceFindMapped fm.stackBase fm.stackTop (some ln) addr lo curOff step
    match sliceHit with
    | some off => some off
    | none =>
      withForcedNat (Nat.add addr step) fun addr' =>
      withForcedNat (Nat.add curOff step) fun curOff' =>
      withForcedNat (Nat.sub rem step) fun rem' =>
        findMappedByteLinesLoop fm fuel addr' curOff' rem'

theorem findMappedByteLinesLoop_eq (fm : FastMem) (base : BitVec 64) :
    ∀ (fuel curOff rem : Nat),
      let addr := base.toNat + curOff
      lineSpanFuel addr rem ≤ fuel →
      addr + rem ≤ 2 ^ 64 →
      findMappedByteLinesLoop fm fuel addr curOff rem =
        findMappedByteFast fm base curOff rem
  | fuel, _, 0, _, _ => by cases fuel <;> rfl
  | 0, curOff, rem + 1, hf, _ =>
    absurd (Nat.le_trans (lineSpanFuel_pos (Nat.succ_pos rem)) hf) (by omega)
  | fuel + 1, curOff, rem + 1, hf, hwrap => by
    set addr := base.toNat + curOff
    unfold findMappedByteLinesLoop
    have hd : Nat.div addr 64 = addr / 64 := rfl
    have hm : Nat.mod addr 64 = addr % 64 := rfl
    have hs : Nat.sub 64 (addr % 64) = 64 - addr % 64 := rfl
    dsimp only
    rw [hd, hm, hs]
    set step := min (rem + 1) (64 - addr % 64)
    have hlo_le : addr % 64 + step ≤ 64 := by omega
    have hrem_split : rem + 1 = step + (rem + 1 - step) := by omega
    have hslice_eq :
        (match btGet 58 fm.lines (addr / 64) with
         | none =>
           if Nat.ble (Nat.add addr step) fm.stackBase || Nat.ble fm.stackTop addr then
             none
           else
             lineSliceFindMapped fm.stackBase fm.stackTop none addr (addr % 64) curOff step
         | some ln =>
           lineSliceFindMapped fm.stackBase fm.stackTop (some ln) addr (addr % 64) curOff step) =
        findMappedByteFast fm base curOff step := by
      cases h58 : btGet 58 fm.lines (addr / 64) with
      | some ln =>
        exact lineSliceFindMapped_eq fm base step curOff (some ln) h58.symm hlo_le (by omega)
      | none =>
        dsimp only
        have ha_add : Nat.add addr step = addr + step := rfl
        rw [ha_add, batched_ble_eq_decide, batched_ble_eq_decide]
        by_cases hdisj : (decide (addr + step ≤ fm.stackBase) || decide (fm.stackTop ≤ addr)) = true
        · simp only [hdisj, ↓reduceIte]
          have hdisj' : addr + step ≤ fm.stackBase ∨ fm.stackTop ≤ addr := by
            simpa [Bool.or_eq_true, decide_eq_true_eq] using hdisj
          exact (findMappedByteFast_unmapped_slice fm base step curOff h58 hlo_le
            (by omega) hdisj').symm
        · simp only [hdisj, Bool.false_eq_true, ↓reduceIte]
          exact lineSliceFindMapped_eq fm base step curOff none h58.symm hlo_le (by omega)
    rw [hslice_eq, hrem_split, findMappedByteFast_add fm base step (rem + 1 - step) curOff]
    cases findMappedByteFast fm base curOff step with
    | some off => rfl
    | none =>
      dsimp only
      simp only [withForcedNat_eq]
      have ha_add : Nat.add addr step = base.toNat + (curOff + step) := by
        change addr + step = base.toNat + (curOff + step); omega
      have hc_add : Nat.add curOff step = curOff + step := rfl
      have hr_sub : Nat.sub (rem + 1) step = rem + 1 - step := rfl
      rw [ha_add, hc_add, hr_sub]
      rcases lineSpanFuel_step (Nat.succ_pos rem) hf with hzero | hnext
      · rw [hzero]
        cases fuel <;> rfl
      · have hnext' : lineSpanFuel (base.toNat + (curOff + step)) (rem + 1 - step) ≤ fuel := by
          have heq_a : base.toNat + (curOff + step) = addr + step := by omega
          rwa [heq_a]
        exact findMappedByteLinesLoop_eq fm base fuel (curOff + step) (rem + 1 - step)
          hnext' (by omega)

def findMappedByteFastB (fm : FastMem) (base : BitVec 64) (curOff rem : Nat) : Option Nat :=
  if base.toNat + curOff + rem ≤ 2 ^ 64 then
    let addr := base.toNat + curOff
    findMappedByteLinesLoop fm (lineSpanFuel addr rem) addr curOff rem
  else
    findMappedByteFast fm base curOff rem

theorem findMappedByteFast_eq_batched (fm : FastMem) (base : BitVec 64) (curOff rem : Nat) :
    findMappedByteFast fm base curOff rem = findMappedByteFastB fm base curOff rem := by
  unfold findMappedByteFastB
  split
  · rename_i hwrap
    exact (findMappedByteLinesLoop_eq fm base _ curOff rem (Nat.le_refl _) hwrap).symm
  · rfl

end Symbolic.BugInjection.Proofs.CliExec.RadixMemVmBatched

namespace Symbolic.BugInjection.Proofs.CliExec.RadixMem.FastMem

set_option autoImplicit false

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVmBatched

/-- 64-byte line-batched counterpart of `FastMem.allPerm`. -/
def allPermB (fm : FastMem) (pred : Option Perm → Bool) (addr : BitVec 64) (n : Nat) : Bool :=
  if n == 0 then true
  else if addr.toNat + n ≤ 2 ^ 64 then
    allPermLinesLoop fm pred (pred none) (lineSpanFuel addr.toNat n) addr.toNat n
  else
    fm.allPerm pred addr n

theorem allPerm_eq_batched (fm : FastMem) (pred : Option Perm → Bool) (addr : BitVec 64) (n : Nat) :
    fm.allPerm pred addr n = fm.allPermB pred addr n := by
  unfold allPermB
  by_cases hn : (n == 0) = true
  · have hn0 : n = 0 := beq_iff_eq.mp hn
    subst hn0; simp [allPerm]
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hwrap
      rw [fm.allPerm_eq (m := ⟨fm.cellAt⟩) (fun _ => rfl),
        allPermLinesLoop_eq fm pred _ addr.toNat n (Nat.le_refl _) hwrap, BitVec.ofNat_toNat]
      simp
    · rfl

def canMapB (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  fm.allPermB (fun p => !p.mapped) addr n

theorem canMap_eq_batched (fm : FastMem) (addr : BitVec 64) (n : Nat) :
    fm.canMap addr n = fm.canMapB addr n :=
  fm.allPerm_eq_batched (fun p => !p.mapped) addr n

def allAnonB (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  if n == 0 then true
  else if addr.toNat + n ≤ 2 ^ 64 then
    allAnonLinesLoop fm (lineSpanFuel addr.toNat n) addr.toNat n
  else
    fm.allAnon addr n

theorem allAnon_eq_batched (fm : FastMem) (addr : BitVec 64) (n : Nat) :
    fm.allAnon addr n = fm.allAnonB addr n := by
  unfold allAnonB
  by_cases hn : (n == 0) = true
  · have hn0 : n = 0 := beq_iff_eq.mp hn
    subst hn0; rfl
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hwrap
      rw [fm.allAnon_eq (m := ⟨fm.cellAt⟩) (fun _ => rfl),
        allAnonLinesLoop_eq fm _ addr.toNat n (Nat.le_refl _) hwrap, BitVec.ofNat_toNat]
      simp
    · rfl

def countPermB (fm : FastMem) (pred : Option Perm → Bool) (addr : BitVec 64) (n : Nat) : Nat :=
  if n == 0 then 0
  else if addr.toNat + n ≤ 2 ^ 64 then
    countPermLinesLoop fm pred (pred none) (lineSpanFuel addr.toNat n) addr.toNat n 0
  else
    fm.countPerm pred addr n

theorem countPerm_eq_batched (fm : FastMem) (pred : Option Perm → Bool) (addr : BitVec 64) (n : Nat) :
    fm.countPerm pred addr n = fm.countPermB pred addr n := by
  unfold countPermB
  by_cases hn : (n == 0) = true
  · have hn0 : n = 0 := beq_iff_eq.mp hn
    subst hn0; rfl
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hwrap
      rw [fm.countPerm_eq (m := ⟨fm.cellAt⟩) (fun _ => rfl),
        countPermLinesLoop_eq fm pred _ addr.toNat n 0 (Nat.le_refl _) hwrap,
        Nat.zero_add, BitVec.ofNat_toNat]
      simp
    · rfl

def countRwB (fm : FastMem) (addr : BitVec 64) (n : Nat) : Nat :=
  fm.countPermB (· == some Perm.rw) addr n

theorem countRw_eq_batched (fm : FastMem) (addr : BitVec 64) (n : Nat) :
    fm.countRw addr n = fm.countRwB addr n :=
  fm.countPerm_eq_batched (· == some Perm.rw) addr n

def unmapWritableB (fm : FastMem) (base : BitVec 64) (len : Nat) : FastMem :=
  let clen := min len (2 ^ 64)
  if base.toNat + clen ≤ 2 ^ 64 then
    let fm0 := prepareUnmapFastMem fm base clen
    match fm0 with
    | ⟨lines, sb, top⟩ =>
      withForcedBinTree (unmapLinesLoop true (lineSpanFuel base.toNat clen) lines base.toNat clen)
        fun lines' => ⟨lines', sb, top⟩
  else
    fm.unmapWritable base len

theorem unmapWritable_eq_batched (fm : FastMem) (base : BitVec 64) (len : Nat) :
    fm.unmapWritable base len = fm.unmapWritableB base len := by
  unfold unmapWritableB
  dsimp only
  set clen := min len (2 ^ 64)
  split
  · rename_i hwrap
    change unmapLoop true (prepareUnmapFastMem fm base clen) base clen = _
    have hdisj := prepareUnmapFastMem_disj_nat fm base clen hwrap
    generalize hfm0 : prepareUnmapFastMem fm base clen = fm0 at hdisj ⊢
    rcases fm0 with ⟨lines, sb, top⟩
    simp only [withForcedBinTree_eq]
    have hloop := (unmapLinesLoop_eq true (lineSpanFuel base.toNat clen) lines sb top base.toNat clen
      (Nat.le_refl _) hwrap hdisj).symm
    have hbv : BitVec.ofNat 64 base.toNat = base := by simp
    rw [hbv] at hloop
    exact hloop
  · rfl

def unmapNonFrozenB (fm : FastMem) (base : BitVec 64) (len : Nat) : FastMem :=
  let clen := min len (2 ^ 64)
  if base.toNat + clen ≤ 2 ^ 64 then
    let fm0 := prepareUnmapFastMem fm base clen
    match fm0 with
    | ⟨lines, sb, top⟩ =>
      withForcedBinTree (unmapLinesLoop false (lineSpanFuel base.toNat clen) lines base.toNat clen)
        fun lines' => ⟨lines', sb, top⟩
  else
    fm.unmapNonFrozen base len

theorem unmapNonFrozen_eq_batched (fm : FastMem) (base : BitVec 64) (len : Nat) :
    fm.unmapNonFrozen base len = fm.unmapNonFrozenB base len := by
  unfold unmapNonFrozenB
  dsimp only
  set clen := min len (2 ^ 64)
  split
  · rename_i hwrap
    change unmapLoop false (prepareUnmapFastMem fm base clen) base clen = _
    have hdisj := prepareUnmapFastMem_disj_nat fm base clen hwrap
    generalize hfm0 : prepareUnmapFastMem fm base clen = fm0 at hdisj ⊢
    rcases fm0 with ⟨lines, sb, top⟩
    simp only [withForcedBinTree_eq]
    have hloop := (unmapLinesLoop_eq false (lineSpanFuel base.toNat clen) lines sb top base.toNat clen
      (Nat.le_refl _) hwrap hdisj).symm
    have hbv : BitVec.ofNat 64 base.toNat = base := by simp
    rw [hbv] at hloop
    exact hloop
  · rfl

/-- 64-byte line-batched counterpart of `FastMem.mapZero` that updates lines in place without
allocating an intermediate cell list. -/
def mapZeroB (fm : FastMem) (base : BitVec 64) (len : Nat) : FastMem :=
  let clen := min len (2 ^ 64)
  if clen == 0 then fm
  else if base.toNat + clen ≤ 2 ^ 64 then
    match fm with
    | ⟨lines, sb, top⟩ =>
      withForcedBinTree (mapZeroLinesLoop (lineSpanFuel base.toNat clen) lines base.toNat clen)
        fun lines' => ⟨lines', sb, top⟩
  else
    fm.mapRangeSlow true Perm.rw base clen

theorem mapZero_eq_batched (fm : FastMem) (base : BitVec 64) (len : Nat) :
    fm.mapZero base len = fm.mapZeroB base len := by
  unfold mapZero mapZeroB
  set clen := min len (2 ^ 64)
  by_cases hz : (clen == 0) = true
  · simp [hz]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hwrap
      rcases fm with ⟨lines, sb, top⟩
      simp only [withForcedBinTree_eq]
      have hpos : 0 < clen := by
        cases hcl : clen with
        | zero => simp [hcl] at hz
        | succ k => exact Nat.succ_pos k
      rw [mapZeroLinesLoop_eq ⟨lines, sb, top⟩ _ lines base.toNat clen hpos
        (Nat.le_refl _) hwrap (fun _ _ _ => rfl)]
    · rfl

def setPermNonFrozenB (fm : FastMem) (base : BitVec 64) (len : Nat) (p : Perm) : FastMem :=
  let clen := min len (2 ^ 64)
  if base.toNat + clen ≤ 2 ^ 64 &&
      (fm.stackTop ≤ fm.stackBase || base.toNat + clen ≤ fm.stackBase || fm.stackTop ≤ base.toNat) then
    match fm with
    | ⟨lines, sb, top⟩ =>
      withForcedBinTree (setPermLinesLoop p (lineSpanFuel base.toNat clen) lines base.toNat clen)
        fun lines' => ⟨lines', sb, top⟩
  else
    fm.setPermNonFrozen base len p

theorem setPermNonFrozen_eq_batched (fm : FastMem) (base : BitVec 64) (len : Nat) (p : Perm) :
    fm.setPermNonFrozen base len p = fm.setPermNonFrozenB base len p := by
  unfold setPermNonFrozenB
  dsimp only
  set clen := min len (2 ^ 64)
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨hwrap, hdisj_or⟩
    rcases fm with ⟨lines, sb, top⟩
    dsimp only at hdisj_or
    change setPermLoop p ⟨lines, sb, top⟩ base clen = _
    simp only [withForcedBinTree_eq]
    have hdisj : ∀ x : Nat, base.toNat ≤ x → x < base.toNat + clen → ¬ (sb ≤ x ∧ x < top) := by
      intro x hx1 hx2; omega
    have hloop := (setPermLinesLoop_eq p (lineSpanFuel base.toNat clen) lines sb top base.toNat clen
      (Nat.le_refl _) hwrap hdisj).symm
    have hbv : BitVec.ofNat 64 base.toNat = base := by simp
    rw [hbv] at hloop
    exact hloop
  · rfl

end Symbolic.BugInjection.Proofs.CliExec.RadixMem.FastMem

namespace Symbolic.BugInjection.Proofs.CliExec.RadixMemVmBatched

set_option autoImplicit false

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm

def findUnmappedAreaLoopFastB (fm : FastMem) (size : Nat) : Nat → Nat → Option (BitVec 64)
  | 0, _ => none
  | fuel + 1, addr =>
    if !decide (addr + size ≤ USER_VA_LIMIT) then
      none
    else
      let base := BitVec.ofNat 64 addr
      match findMappedByteFastB fm base 0 size with
      | none => some base
      | some off =>
        let nextPage := ((addr + off) / PAGE_SIZE + 1) * PAGE_SIZE
        findUnmappedAreaLoopFastB fm size fuel nextPage

theorem findUnmappedAreaLoopFast_eq_batched (fm : FastMem) (size : Nat) :
    ∀ (fuel addr : Nat),
      findUnmappedAreaLoopFast fm size fuel addr = findUnmappedAreaLoopFastB fm size fuel addr
  | 0, _ => rfl
  | fuel + 1, addr => by
    unfold findUnmappedAreaLoopFast findUnmappedAreaLoopFastB
    split
    · rfl
    · dsimp only
      rw [← findMappedByteFast_eq_batched]
      cases findMappedByteFast fm (BitVec.ofNat 64 addr) 0 size with
      | none => rfl
      | some off => exact findUnmappedAreaLoopFast_eq_batched fm size fuel _

def findUnmappedAreaFastB (fm : FastMem) (size : Nat) : Option (BitVec 64) :=
  if size == 0 || size % PAGE_SIZE != 0 then
    none
  else
    findUnmappedAreaLoopFastB fm size ((USER_VA_LIMIT - MMAP_MIN_ADDR) / PAGE_SIZE + 1) MMAP_MIN_ADDR

theorem findUnmappedAreaFast_eq_batched (fm : FastMem) (size : Nat) :
    findUnmappedAreaFast fm size = findUnmappedAreaFastB fm size := by
  unfold findUnmappedAreaFast findUnmappedAreaFastB
  rw [findUnmappedAreaLoopFast_eq_batched]

def sanitizeMmapAddrFastB (fm : FastMem) (cand : BitVec 64) (size : Nat) : Option (BitVec 64) :=
  if size == 0 || size % PAGE_SIZE != 0 then
    none
  else if decide (MMAP_MIN_ADDR ≤ cand.toNat) && cand.toNat % PAGE_SIZE == 0 &&
      decide (cand.toNat + size ≤ USER_VA_LIMIT) && fm.canMapB cand size then
    some cand
  else
    findUnmappedAreaFastB fm size

theorem sanitizeMmapAddrFast_eq_batched (fm : FastMem) (cand : BitVec 64) (size : Nat) :
    sanitizeMmapAddrFast fm cand size = sanitizeMmapAddrFastB fm cand size := by
  unfold sanitizeMmapAddrFast sanitizeMmapAddrFastB
  rw [fm.canMap_eq_batched, findUnmappedAreaFast_eq_batched]

end Symbolic.BugInjection.Proofs.CliExec.RadixMemVmBatched

