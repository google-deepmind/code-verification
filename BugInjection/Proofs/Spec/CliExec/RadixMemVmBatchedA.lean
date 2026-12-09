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

/-!
# 64-Byte Line-Batched VM Operations

Defines 64-byte cache-line-batched counterparts (`allPermB`, `canMapB`, `allAnonB`, `countPermB`,
`countRwB`, `unmapWritableB`, `unmapNonFrozenB`, `mapZeroB`, `setPermNonFrozenB`, and
`sanitizeMmapAddrFastB`) of the per-byte `FastMem` VM operations in `RadixMem` and
`RadixMemVm`, and proves value-level equality (`=`) with each per-byte definition.
-/

@[expose] public section

namespace Symbolic.BugInjection.Proofs.CliExec.RadixMemVmBatched

set_option autoImplicit false

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm

theorem btSet_twig_same {α : Type} (d k : Nat) (v1 v2 : α) :
    btSet d (.twig k v1) k v2 = .twig k v2 := by
  cases d <;> simp [btSet, mkTwig_eq, Nat.beq_refl]

theorem btSet_btSet_same {α : Type} :
    ∀ (d : Nat) (tr : BinTree α) (k : Nat) (v1 v2 : α),
      btSet d (btSet d tr k v1) k v2 = btSet d tr k v2
  | 0, _, _, _, _ => rfl
  | d + 1, .empty, k, v1, v2 => by
    simp [btSet, mkTwig_eq, Nat.beq_refl]
  | d + 1, .twig kj u, k, v1, v2 => by
    dsimp only [btSet]
    simp only [bool_rec_eq, nat_rec_mod2_eq]
    cases hk : Nat.beq k kj
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hkj2 : Nat.beq (Nat.mod kj 2) 0 <;> cases hk2 : Nat.beq (Nat.mod k 2) 0 <;>
        simp [mkTwig_eq, mkBranchL_eq, mkBranchR_eq, btSet, nat_rec_mod2_eq,
          hk2, btSet_twig_same, btSet_btSet_same d]
    · have heq : k = kj := Nat.beq_eq.mp hk
      subst heq
      simp [btSet, Nat.beq_refl]
  | d + 1, .branch lo hi, k, v1, v2 => by
    dsimp only [btSet]
    rw [nat_rec_mod2_eq]
    cases hk2 : Nat.beq (Nat.mod k 2) 0 <;>
      simp [mkBranchL_eq, mkBranchR_eq, btSet, nat_rec_mod2_eq, hk2, btSet_btSet_same d]

theorem btDel_btSet_of_btGet_eq_some {α : Type} :
    ∀ (d : Nat) (tr : BinTree α) (k : Nat) (v0 v1 : α),
      btGet d tr k = some v0 → btDel d (btSet d tr k v1) k = btDel d tr k
  | _, .empty, _, _, _, h => by simp at h
  | d, .twig kj u, k, _, v1, h => by
    rw [btGet_twig] at h
    cases hk : Nat.beq k kj
    · simp [hk] at h
    · have heq : k = kj := Nat.beq_eq.mp hk
      subst heq
      cases d <;> simp [btSet, btDel, mkTwig_eq, Nat.beq_refl]
  | 0, .branch _ _, _, _, _, h => by simp [btGet] at h
  | d + 1, .branch lo hi, k, v0, v1, h => by
    dsimp only [btGet, btSet] at h ⊢
    rw [nat_rec_mod2_eq]
    cases hk2 : Nat.beq (Nat.mod k 2) 0
    · simp only [hk2, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [mkBranchR_eq]
      dsimp only [btDel]
      simp only [hk2, Bool.false_eq_true, ↓reduceIte,
        btDel_btSet_of_btGet_eq_some d hi (Nat.div k 2) v0 v1 h]
    · simp only [hk2, ↓reduceIte] at h ⊢
      rw [mkBranchL_eq]
      dsimp only [btDel]
      simp only [hk2, ↓reduceIte,
        btDel_btSet_of_btGet_eq_some d lo (Nat.div k 2) v0 v1 h]

/-- Number of 64-byte cache-line slices spanned by `[addr, addr + rem)`. -/
@[inline] def lineSpanFuel (addr rem : Nat) : Nat :=
  Nat.div (Nat.add (Nat.add (Nat.mod addr 64) rem) 63) 64

theorem lineSpanFuel_pos {addr rem : Nat} (hpos : 0 < rem) :
    1 ≤ lineSpanFuel addr rem := by
  unfold lineSpanFuel
  change 1 ≤ (addr % 64 + rem + 63) / 64
  omega

theorem lineSpanFuel_step {addr rem f : Nat} (_hpos : 0 < rem)
    (hf : lineSpanFuel addr rem ≤ f + 1) :
    let step := min rem (64 - addr % 64)
    rem - step = 0 ∨ lineSpanFuel (addr + step) (rem - step) ≤ f := by
  dsimp only
  unfold lineSpanFuel at hf ⊢
  change (addr % 64 + rem + 63) / 64 ≤ f + 1 at hf
  by_cases hle : rem ≤ 64 - addr % 64
  · left; omega
  · right
    have hstep : min rem (64 - addr % 64) = 64 - addr % 64 := by omega
    rw [hstep]
    have hmod : (addr + (64 - addr % 64)) % 64 = 0 := by omega
    change ((addr + (64 - addr % 64)) % 64 + (rem - (64 - addr % 64)) + 63) / 64 ≤ f
    rw [hmod]
    omega

theorem bv_ofNat_add (a k : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 k = BitVec.ofNat 64 (a + k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem bv_ofNat_succ (a : Nat) :
    BitVec.ofNat 64 a + 1#64 = BitVec.ofNat 64 (a + 1) :=
  bv_ofNat_add a 1

theorem batched_ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq]

theorem batched_blt_eq_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr; simp [Nat.blt_eq]

theorem memory_allPerm_add (m : Memory) (pred : Option Perm → Bool) :
    ∀ (n1 n2 : Nat) (a : BitVec 64),
      m.allPerm pred a (n1 + n2) =
        (m.allPerm pred a n1 && m.allPerm pred (a + BitVec.ofNat 64 n1) n2)
  | 0, n2, a => by simp [Mem.allPerm]
  | n1 + 1, n2, a => by
    have h1 : (n1 + 1) + n2 = (n1 + n2) + 1 := by omega
    rw [h1]
    dsimp only [Mem.allPerm]
    rw [memory_allPerm_add m pred n1 n2 (a + 1#64), Bool.and_assoc]
    have hbv : a + 1#64 + BitVec.ofNat 64 n1 = a + BitVec.ofNat 64 (n1 + 1) := by bv_omega
    rw [hbv]

theorem memory_allAnon_add (m : Memory) :
    ∀ (n1 n2 : Nat) (a : BitVec 64),
      m.allAnon a (n1 + n2) =
        (m.allAnon a n1 && m.allAnon (a + BitVec.ofNat 64 n1) n2)
  | 0, n2, a => by simp [Mem.allAnon]
  | n1 + 1, n2, a => by
    have h1 : (n1 + 1) + n2 = (n1 + n2) + 1 := by omega
    rw [h1]
    dsimp only [Mem.allAnon]
    rw [memory_allAnon_add m n1 n2 (a + 1#64), Bool.and_assoc]
    have hbv : a + 1#64 + BitVec.ofNat 64 n1 = a + BitVec.ofNat 64 (n1 + 1) := by bv_omega
    rw [hbv]

theorem memory_countPerm_add (m : Memory) (pred : Option Perm → Bool) :
    ∀ (n1 n2 : Nat) (a : BitVec 64),
      m.countPerm pred a (n1 + n2) =
        m.countPerm pred a n1 + m.countPerm pred (a + BitVec.ofNat 64 n1) n2
  | 0, n2, a => by simp [Mem.countPerm]
  | n1 + 1, n2, a => by
    have h1 : (n1 + 1) + n2 = (n1 + n2) + 1 := by omega
    rw [h1]
    dsimp only [Mem.countPerm]
    rw [memory_countPerm_add m pred n1 n2 (a + 1#64), ← Nat.add_assoc]
    have hbv : a + 1#64 + BitVec.ofNat 64 n1 = a + BitVec.ofNat 64 (n1 + 1) := by bv_omega
    rw [hbv]

@[inline] def optCellPerm (sb top addr : Nat) (lnOpt : Option Line64) (lo : Nat) : Option Perm :=
  match lnOpt with
  | some ln =>
    match btGet 6 ln lo with
    | some (some (q, _), _) => some q
    | some (none, _) => none
    | none => if Nat.ble sb addr && Nat.blt addr top then some Perm.rw else none
  | none =>
    if Nat.ble sb addr && Nat.blt addr top then some Perm.rw else none

theorem optCellPerm_eq (fm : FastMem) (addr : Nat) (had : addr < 2 ^ 64) :
    optCellPerm fm.stackBase fm.stackTop addr (btGet 58 fm.lines (addr / 64)) (addr % 64) =
      fm.perm (BitVec.ofNat 64 addr) := by
  have hto : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt had
  simp only [optCellPerm, FastMem.perm, FastMem.cellAt, rawCellAt, hto, batched_ble_eq_decide, batched_blt_eq_decide]
  cases h58 : btGet 58 fm.lines (addr / 64) with
  | none =>
    dsimp only
    cases decide (fm.stackBase ≤ addr) && decide (addr < fm.stackTop) <;> rfl
  | some ln =>
    dsimp only
    cases h6 : btGet 6 ln (addr % 64) with
    | none =>
      dsimp only
      cases decide (fm.stackBase ≤ addr) && decide (addr < fm.stackTop) <;> rfl
    | some c => rcases c with ⟨_ | ⟨q, v⟩, _⟩ <;> rfl

@[inline] def optCellAnon (sb top addr : Nat) (lnOpt : Option Line64) (lo : Nat) : Bool :=
  match lnOpt with
  | some ln =>
    match btGet 6 ln lo with
    | some (some (_, v), _) => v.anon
    | some (none, _) => false
    | none => if Nat.ble sb addr && Nat.blt addr top then true else false
  | none =>
    if Nat.ble sb addr && Nat.blt addr top then true else false

theorem optCellAnon_eq (fm : FastMem) (addr : Nat) (had : addr < 2 ^ 64) :
    optCellAnon fm.stackBase fm.stackTop addr (btGet 58 fm.lines (addr / 64)) (addr % 64) =
      fm.isAnon (BitVec.ofNat 64 addr) := by
  have hto : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt had
  simp only [optCellAnon, FastMem.isAnon, FastMem.cellAt, rawCellAt, hto, batched_ble_eq_decide, batched_blt_eq_decide]
  cases h58 : btGet 58 fm.lines (addr / 64) with
  | none =>
    dsimp only
    cases decide (fm.stackBase ≤ addr) && decide (addr < fm.stackTop) <;> rfl
  | some ln =>
    dsimp only
    cases h6 : btGet 6 ln (addr % 64) with
    | none =>
      dsimp only
      cases decide (fm.stackBase ≤ addr) && decide (addr < fm.stackTop) <;> rfl
    | some c => rcases c with ⟨_ | ⟨q, v⟩, _⟩ <;> rfl

def lineSliceAllPerm (sb top : Nat) (pred : Option Perm → Bool) (lnOpt : Option Line64)
    (addr lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if pred (optCellPerm sb top addr lnOpt lo) then
      lineSliceAllPerm sb top pred lnOpt (Nat.add addr 1) (Nat.add lo 1) k
    else
      false

theorem lineSliceAllPerm_eq (fm : FastMem) (pred : Option Perm → Bool) :
    ∀ (k addr : Nat) (lnOpt : Option Line64),
      lnOpt = btGet 58 fm.lines (addr / 64) →
      addr % 64 + k ≤ 64 →
      addr + k ≤ 2 ^ 64 →
      lineSliceAllPerm fm.stackBase fm.stackTop pred lnOpt addr (addr % 64) k =
        Mem.allPerm ⟨fm.cellAt⟩ pred (BitVec.ofNat 64 addr) k
  | 0, _, _, _, _, _ => rfl
  | k + 1, addr, lnOpt, hln, hlo, hwrap => by
    dsimp only [lineSliceAllPerm, Mem.allPerm]
    have had : addr < 2 ^ 64 := by omega
    rw [hln, optCellPerm_eq fm addr had]
    have hperm_self : (⟨fm.cellAt⟩ : Memory).perm (BitVec.ofNat 64 addr) = fm.perm (BitVec.ofNat 64 addr) :=
      (fm.perm_eq (fun _ => rfl) (BitVec.ofNat 64 addr)).symm
    rw [hperm_self]
    cases hp : pred (fm.perm (BitVec.ofNat 64 addr))
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · have hdiv : (addr + 1) / 64 = addr / 64 := by omega
        have hmod : (addr + 1) % 64 = addr % 64 + 1 := by omega
        change lineSliceAllPerm fm.stackBase fm.stackTop pred (btGet 58 fm.lines (addr / 64))
            (addr + 1) (addr % 64 + 1) k =
          Mem.allPerm ⟨fm.cellAt⟩ pred (BitVec.ofNat 64 addr + 1#64) k
        rw [← hmod, bv_ofNat_succ]
        exact lineSliceAllPerm_eq fm pred k (addr + 1) _
          (congrArg (btGet 58 fm.lines) hdiv.symm) (by omega) (by omega)

theorem memory_allPerm_unmapped_slice (fm : FastMem) (pred : Option Perm → Bool) :
    ∀ (k addr : Nat),
      0 < k →
      btGet 58 fm.lines (addr / 64) = none →
      addr % 64 + k ≤ 64 →
      addr + k ≤ 2 ^ 64 →
      (addr + k ≤ fm.stackBase ∨ fm.stackTop ≤ addr) →
      Mem.allPerm ⟨fm.cellAt⟩ pred (BitVec.ofNat 64 addr) k = pred none
  | 0, _, hpos, _, _, _, _ => absurd hpos (Nat.lt_irrefl 0)
  | 1, addr, _, hnone, _, hwrap, hdisj => by
    dsimp only [Mem.allPerm]
    have had : addr < 2 ^ 64 := by omega
    have hto : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt had
    have hp : (⟨fm.cellAt⟩ : Memory).perm (BitVec.ofNat 64 addr) = none := by
      rw [← fm.perm_eq (fun _ => rfl)]
      simp only [FastMem.perm, FastMem.cellAt, rawCellAt, hto, hnone]
      have hst : (decide (fm.stackBase ≤ addr) && decide (addr < fm.stackTop)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp [hst]
    simp [hp]
  | k + 2, addr, _, hnone, hlo, hwrap, hdisj => by
    change (pred ((⟨fm.cellAt⟩ : Memory).perm (BitVec.ofNat 64 addr)) &&
      Mem.allPerm ⟨fm.cellAt⟩ pred (BitVec.ofNat 64 addr + 1#64) (k + 1)) = pred none
    have had : addr < 2 ^ 64 := by omega
    have hto : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt had
    have hp : (⟨fm.cellAt⟩ : Memory).perm (BitVec.ofNat 64 addr) = none := by
      rw [← fm.perm_eq (fun _ => rfl)]
      simp only [FastMem.perm, FastMem.cellAt, rawCellAt, hto, hnone]
      have hst : (decide (fm.stackBase ≤ addr) && decide (addr < fm.stackTop)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp [hst]
    have hdiv : (addr + 1) / 64 = addr / 64 := by omega
    rw [hp, bv_ofNat_succ,
      memory_allPerm_unmapped_slice fm pred (k + 1) (addr + 1) (by omega)
        (by rw [hdiv]; exact hnone) (by omega) (by omega) (by omega)]
    cases pred none <;> rfl

def allPermLinesLoop (fm : FastMem) (pred : Option Perm → Bool) (predNone : Bool) :
    Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | 0, _, _ + 1 => true
  | fuel + 1, addr, rem =>
    let hi := Nat.div addr 64
    let lo := Nat.mod addr 64
    let step := min rem (Nat.sub 64 lo)
    let lnOpt := btGet 58 fm.lines hi
    let sliceOk :=
      match lnOpt with
      | none =>
        if Nat.ble (Nat.add addr step) fm.stackBase || Nat.ble fm.stackTop addr then
          predNone
        else
          lineSliceAllPerm fm.stackBase fm.stackTop pred none addr lo step
      | some ln =>
        lineSliceAllPerm fm.stackBase fm.stackTop pred (some ln) addr lo step
    if sliceOk then
      withForcedNat (Nat.add addr step) fun addr' =>
      withForcedNat (Nat.sub rem step) fun rem' =>
        allPermLinesLoop fm pred predNone fuel addr' rem'
    else
      false

theorem allPermLinesLoop_eq (fm : FastMem) (pred : Option Perm → Bool) :
    ∀ (fuel addr rem : Nat),
      lineSpanFuel addr rem ≤ fuel →
      addr + rem ≤ 2 ^ 64 →
      allPermLinesLoop fm pred (pred none) fuel addr rem =
        Mem.allPerm ⟨fm.cellAt⟩ pred (BitVec.ofNat 64 addr) rem
  | _, addr, 0, _, _ => by simp [allPermLinesLoop, Mem.allPerm]
  | 0, addr, rem + 1, hf, _ => absurd (Nat.le_trans (lineSpanFuel_pos (Nat.succ_pos rem)) hf) (by omega)
  | fuel + 1, addr, rem + 1, hf, hwrap => by
    unfold allPermLinesLoop
    have hd : Nat.div addr 64 = addr / 64 := rfl
    have hm : Nat.mod addr 64 = addr % 64 := rfl
    have hs : Nat.sub 64 (addr % 64) = 64 - addr % 64 := rfl
    dsimp only
    rw [hd, hm, hs]
    set step := min (rem + 1) (64 - addr % 64)
    have hstep_pos : 0 < step := by omega
    have hstep_le : step ≤ rem + 1 := Nat.min_le_left _ _
    have hlo_le : addr % 64 + step ≤ 64 := by omega
    have hrem_split : rem + 1 = step + (rem + 1 - step) := by omega
    have hslice_eq :
        (match btGet 58 fm.lines (addr / 64) with
         | none =>
           if Nat.ble (Nat.add addr step) fm.stackBase || Nat.ble fm.stackTop addr then
             pred none
           else
             lineSliceAllPerm fm.stackBase fm.stackTop pred none addr (addr % 64) step
         | some ln =>
           lineSliceAllPerm fm.stackBase fm.stackTop pred (some ln) addr (addr % 64) step) =
        Mem.allPerm ⟨fm.cellAt⟩ pred (BitVec.ofNat 64 addr) step := by
      cases h58 : btGet 58 fm.lines (addr / 64) with
      | some ln =>
        exact lineSliceAllPerm_eq fm pred step addr (some ln) h58.symm hlo_le (by omega)
      | none =>
        dsimp only
        have ha_add : Nat.add addr step = addr + step := rfl
        rw [ha_add, batched_ble_eq_decide, batched_ble_eq_decide]
        by_cases hdisj : (decide (addr + step ≤ fm.stackBase) || decide (fm.stackTop ≤ addr)) = true
        · simp only [hdisj, ↓reduceIte]
          have hdisj' : addr + step ≤ fm.stackBase ∨ fm.stackTop ≤ addr := by
            simpa [Bool.or_eq_true, decide_eq_true_eq] using hdisj
          exact (memory_allPerm_unmapped_slice fm pred step addr hstep_pos h58 hlo_le
            (by omega) hdisj').symm
        · simp only [hdisj, Bool.false_eq_true, ↓reduceIte]
          exact lineSliceAllPerm_eq fm pred step addr none h58.symm hlo_le (by omega)
    rw [hslice_eq]
    conv => rhs; rw [hrem_split]
    rw [memory_allPerm_add ⟨fm.cellAt⟩ pred step (rem + 1 - step) (BitVec.ofNat 64 addr)]
    cases Mem.allPerm ⟨fm.cellAt⟩ pred (BitVec.ofNat 64 addr) step
    · simp
    · simp only [↓reduceIte, Bool.true_and, withForcedNat_eq]
      have ha_add : Nat.add addr step = addr + step := rfl
      have hr_sub : Nat.sub (rem + 1) step = rem + 1 - step := rfl
      rw [ha_add, hr_sub, bv_ofNat_add]
      rcases lineSpanFuel_step (Nat.succ_pos rem) hf with hzero | hnext
      · have hz : rem + 1 - step = 0 := hzero
        rw [hz]
        cases fuel <;> rfl
      · exact allPermLinesLoop_eq fm pred fuel (addr + step) (rem + 1 - step) hnext (by omega)

def lineSliceAllAnon (sb top : Nat) (lnOpt : Option Line64) (addr lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if optCellAnon sb top addr lnOpt lo then
      lineSliceAllAnon sb top lnOpt (Nat.add addr 1) (Nat.add lo 1) k
    else
      false

theorem lineSliceAllAnon_eq (fm : FastMem) :
    ∀ (k addr : Nat) (lnOpt : Option Line64),
      lnOpt = btGet 58 fm.lines (addr / 64) →
      addr % 64 + k ≤ 64 →
      addr + k ≤ 2 ^ 64 →
      lineSliceAllAnon fm.stackBase fm.stackTop lnOpt addr (addr % 64) k =
        Mem.allAnon ⟨fm.cellAt⟩ (BitVec.ofNat 64 addr) k
  | 0, _, _, _, _, _ => rfl
  | k + 1, addr, lnOpt, hln, hlo, hwrap => by
    dsimp only [lineSliceAllAnon, Mem.allAnon]
    have had : addr < 2 ^ 64 := by omega
    rw [hln, optCellAnon_eq fm addr had]
    have han_self : (⟨fm.cellAt⟩ : Memory).isAnon (BitVec.ofNat 64 addr) = fm.isAnon (BitVec.ofNat 64 addr) :=
      (fm.isAnon_eq (fun _ => rfl) (BitVec.ofNat 64 addr)).symm
    rw [han_self]
    cases fm.isAnon (BitVec.ofNat 64 addr)
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · have hdiv : (addr + 1) / 64 = addr / 64 := by omega
        have hmod : (addr + 1) % 64 = addr % 64 + 1 := by omega
        change lineSliceAllAnon fm.stackBase fm.stackTop (btGet 58 fm.lines (addr / 64))
            (addr + 1) (addr % 64 + 1) k =
          Mem.allAnon ⟨fm.cellAt⟩ (BitVec.ofNat 64 addr + 1#64) k
        rw [← hmod, bv_ofNat_succ]
        exact lineSliceAllAnon_eq fm k (addr + 1) _
          (congrArg (btGet 58 fm.lines) hdiv.symm) (by omega) (by omega)

def allAnonLinesLoop (fm : FastMem) : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | 0, _, _ + 1 => true
  | fuel + 1, addr, rem =>
    let hi := Nat.div addr 64
    let lo := Nat.mod addr 64
    let step := min rem (Nat.sub 64 lo)
    let lnOpt := btGet 58 fm.lines hi
    let sliceOk :=
      match lnOpt with
      | none =>
        if Nat.ble (Nat.add addr step) fm.stackBase || Nat.ble fm.stackTop addr then
          false
        else
          lineSliceAllAnon fm.stackBase fm.stackTop none addr lo step
      | some ln =>
        lineSliceAllAnon fm.stackBase fm.stackTop (some ln) addr lo step
    if sliceOk then
      withForcedNat (Nat.add addr step) fun addr' =>
      withForcedNat (Nat.sub rem step) fun rem' =>
        allAnonLinesLoop fm fuel addr' rem'
    else
      false

theorem allAnonLinesLoop_eq (fm : FastMem) :
    ∀ (fuel addr rem : Nat),
      lineSpanFuel addr rem ≤ fuel →
      addr + rem ≤ 2 ^ 64 →
      allAnonLinesLoop fm fuel addr rem =
        Mem.allAnon ⟨fm.cellAt⟩ (BitVec.ofNat 64 addr) rem
  | _, _, 0, _, _ => by simp [allAnonLinesLoop, Mem.allAnon]
  | 0, _, rem + 1, hf, _ => absurd (Nat.le_trans (lineSpanFuel_pos (Nat.succ_pos rem)) hf) (by omega)
  | fuel + 1, addr, rem + 1, hf, hwrap => by
    unfold allAnonLinesLoop
    have hd : Nat.div addr 64 = addr / 64 := rfl
    have hm : Nat.mod addr 64 = addr % 64 := rfl
    have hs : Nat.sub 64 (addr % 64) = 64 - addr % 64 := rfl
    dsimp only
    rw [hd, hm, hs]
    set step := min (rem + 1) (64 - addr % 64)
    have hstep_pos : 0 < step := by omega
    have hlo_le : addr % 64 + step ≤ 64 := by omega
    have hrem_split : rem + 1 = step + (rem + 1 - step) := by omega
    have hslice_eq :
        (match btGet 58 fm.lines (addr / 64) with
         | none =>
           if Nat.ble (Nat.add addr step) fm.stackBase || Nat.ble fm.stackTop addr then
             false
           else
             lineSliceAllAnon fm.stackBase fm.stackTop none addr (addr % 64) step
         | some ln =>
           lineSliceAllAnon fm.stackBase fm.stackTop (some ln) addr (addr % 64) step) =
        Mem.allAnon ⟨fm.cellAt⟩ (BitVec.ofNat 64 addr) step := by
      cases h58 : btGet 58 fm.lines (addr / 64) with
      | some ln =>
        exact lineSliceAllAnon_eq fm step addr (some ln) h58.symm hlo_le (by omega)
      | none =>
        dsimp only
        have ha_add : Nat.add addr step = addr + step := rfl
        rw [ha_add, batched_ble_eq_decide, batched_ble_eq_decide]
        by_cases hdisj : (decide (addr + step ≤ fm.stackBase) || decide (fm.stackTop ≤ addr)) = true
        · simp only [hdisj, ↓reduceIte]
          have hdisj' : addr + step ≤ fm.stackBase ∨ fm.stackTop ≤ addr := by
            simpa [Bool.or_eq_true, decide_eq_true_eq] using hdisj
          obtain ⟨step1, hstep1⟩ : ∃ s, step = s + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
          rw [hstep1]
          dsimp only [Mem.allAnon]
          have had : addr < 2 ^ 64 := by omega
          have hto : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt had
          have han0 : (⟨fm.cellAt⟩ : Memory).isAnon (BitVec.ofNat 64 addr) = false := by
            rw [← fm.isAnon_eq (fun _ => rfl)]
            simp only [FastMem.isAnon, FastMem.cellAt, rawCellAt, hto, h58]
            have hst : (decide (fm.stackBase ≤ addr) && decide (addr < fm.stackTop)) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            simp [hst]
          simp [han0]
        · simp only [hdisj, Bool.false_eq_true, ↓reduceIte]
          exact lineSliceAllAnon_eq fm step addr none h58.symm hlo_le (by omega)
    rw [hslice_eq]
    conv => rhs; rw [hrem_split]
    rw [memory_allAnon_add ⟨fm.cellAt⟩ step (rem + 1 - step) (BitVec.ofNat 64 addr)]
    cases Mem.allAnon ⟨fm.cellAt⟩ (BitVec.ofNat 64 addr) step
    · simp
    · simp only [↓reduceIte, Bool.true_and, withForcedNat_eq]
      have ha_add : Nat.add addr step = addr + step := rfl
      have hr_sub : Nat.sub (rem + 1) step = rem + 1 - step := rfl
      rw [ha_add, hr_sub, bv_ofNat_add]
      rcases lineSpanFuel_step (Nat.succ_pos rem) hf with hzero | hnext
      · have hz : rem + 1 - step = 0 := hzero
        rw [hz]
        cases fuel <;> rfl
      · exact allAnonLinesLoop_eq fm fuel (addr + step) (rem + 1 - step) hnext (by omega)

def lineSliceCountPerm (sb top : Nat) (pred : Option Perm → Bool) (lnOpt : Option Line64)
    (addr lo : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let inc := if pred (optCellPerm sb top addr lnOpt lo) then 1 else 0
    withForcedNat (Nat.add acc inc) fun acc' =>
      lineSliceCountPerm sb top pred lnOpt (Nat.add addr 1) (Nat.add lo 1) k acc'

theorem lineSliceCountPerm_eq (fm : FastMem) (pred : Option Perm → Bool) :
    ∀ (k addr acc : Nat) (lnOpt : Option Line64),
      lnOpt = btGet 58 fm.lines (addr / 64) →
      addr % 64 + k ≤ 64 →
      addr + k ≤ 2 ^ 64 →
      lineSliceCountPerm fm.stackBase fm.stackTop pred lnOpt addr (addr % 64) k acc =
        acc + Mem.countPerm ⟨fm.cellAt⟩ pred (BitVec.ofNat 64 addr) k
  | 0, _, acc, _, _, _, _ => by simp [lineSliceCountPerm, Mem.countPerm]
  | k + 1, addr, acc, lnOpt, hln, hlo, hwrap => by
    dsimp only [lineSliceCountPerm, Mem.countPerm]
    simp only [withForcedNat_eq]
    have had : addr < 2 ^ 64 := by omega
    rw [hln, optCellPerm_eq fm addr had]
    have hperm_self : (⟨fm.cellAt⟩ : Memory).perm (BitVec.ofNat 64 addr) = fm.perm (BitVec.ofNat 64 addr) :=
      (fm.perm_eq (fun _ => rfl) (BitVec.ofNat 64 addr)).symm
    rw [hperm_self]
    set inc := if pred (fm.perm (BitVec.ofNat 64 addr)) then 1 else 0
    have hacc_add : Nat.add acc inc = acc + inc := rfl
    rw [hacc_add]
    by_cases hk0 : k = 0
    · subst hk0
      simp [lineSliceCountPerm, Mem.countPerm]
    · have hdiv : (addr + 1) / 64 = addr / 64 := by omega
      have hmod : (addr + 1) % 64 = addr % 64 + 1 := by omega
      change lineSliceCountPerm fm.stackBase fm.stackTop pred (btGet 58 fm.lines (addr / 64))
          (addr + 1) (addr % 64 + 1) k (acc + inc) =
        acc + (inc + Mem.countPerm ⟨fm.cellAt⟩ pred (BitVec.ofNat 64 addr + 1#64) k)
      rw [← hmod, bv_ofNat_succ,
        lineSliceCountPerm_eq fm pred k (addr + 1) (acc + inc) _
          (congrArg (btGet 58 fm.lines) hdiv.symm) (by omega) (by omega)]
      omega

theorem memory_countPerm_unmapped_slice (fm : FastMem) (pred : Option Perm → Bool) :
    ∀ (k addr : Nat),
      btGet 58 fm.lines (addr / 64) = none →
      addr % 64 + k ≤ 64 →
      addr + k ≤ 2 ^ 64 →
      (addr + k ≤ fm.stackBase ∨ fm.stackTop ≤ addr) →
      Mem.countPerm ⟨fm.cellAt⟩ pred (BitVec.ofNat 64 addr) k =
        if pred none then k else 0
  | 0, _, _, _, _, _ => by simp [Mem.countPerm]
  | k + 1, addr, hnone, hlo, hwrap, hdisj => by
    dsimp only [Mem.countPerm]
    have had : addr < 2 ^ 64 := by omega
    have hto : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt had
    have hp : (⟨fm.cellAt⟩ : Memory).perm (BitVec.ofNat 64 addr) = none := by
      rw [← fm.perm_eq (fun _ => rfl)]
      simp only [FastMem.perm, FastMem.cellAt, rawCellAt, hto, hnone]
      have hst : (decide (fm.stackBase ≤ addr) && decide (addr < fm.stackTop)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp [hst]
    rw [hp, bv_ofNat_succ]
    by_cases hk0 : k = 0
    · subst hk0
      cases pred none <;> simp [Mem.countPerm]
    · have hdiv : (addr + 1) / 64 = addr / 64 := by omega
      rw [memory_countPerm_unmapped_slice fm pred k (addr + 1) (by rw [hdiv]; exact hnone)
        (by omega) (by omega) (by omega)]
      cases pred none
      · simp
      · simp; omega

def countPermLinesLoop (fm : FastMem) (pred : Option Perm → Bool) (predNone : Bool) :
    Nat → Nat → Nat → Nat → Nat
  | _, _, 0, acc => acc
  | 0, _, _ + 1, acc => acc
  | fuel + 1, addr, rem, acc =>
    let hi := Nat.div addr 64
    let lo := Nat.mod addr 64
    let step := min rem (Nat.sub 64 lo)
    let lnOpt := btGet 58 fm.lines hi
    let nextAcc :=
      match lnOpt with
      | none =>
        if Nat.ble (Nat.add addr step) fm.stackBase || Nat.ble fm.stackTop addr then
          Nat.add acc (if predNone then step else 0)
        else
          lineSliceCountPerm fm.stackBase fm.stackTop pred none addr lo step acc
      | some ln =>
        lineSliceCountPerm fm.stackBase fm.stackTop pred (some ln) addr lo step acc
    withForcedNat nextAcc fun acc' =>
    withForcedNat (Nat.add addr step) fun addr' =>
    withForcedNat (Nat.sub rem step) fun rem' =>
      countPermLinesLoop fm pred predNone fuel addr' rem' acc'

theorem countPermLinesLoop_eq (fm : FastMem) (pred : Option Perm → Bool) :
    ∀ (fuel addr rem acc : Nat),
      lineSpanFuel addr rem ≤ fuel →
      addr + rem ≤ 2 ^ 64 →
      countPermLinesLoop fm pred (pred none) fuel addr rem acc =
        acc + Mem.countPerm ⟨fm.cellAt⟩ pred (BitVec.ofNat 64 addr) rem
  | _, _, 0, acc, _, _ => by simp [countPermLinesLoop, Mem.countPerm]
  | 0, _, rem + 1, _, hf, _ => absurd (Nat.le_trans (lineSpanFuel_pos (Nat.succ_pos rem)) hf) (by omega)
  | fuel + 1, addr, rem + 1, acc, hf, hwrap => by
    unfold countPermLinesLoop
    have hd : Nat.div addr 64 = addr / 64 := rfl
    have hm : Nat.mod addr 64 = addr % 64 := rfl
    have hs : Nat.sub 64 (addr % 64) = 64 - addr % 64 := rfl
    dsimp only
    simp only [withForcedNat_eq]
    rw [hd, hm, hs]
    set step := min (rem + 1) (64 - addr % 64)
    have hlo_le : addr % 64 + step ≤ 64 := by omega
    have hrem_split : rem + 1 = step + (rem + 1 - step) := by omega
    have hslice_eq :
        (match btGet 58 fm.lines (addr / 64) with
         | none =>
           if Nat.ble (Nat.add addr step) fm.stackBase || Nat.ble fm.stackTop addr then
             Nat.add acc (if pred none then step else 0)
           else
             lineSliceCountPerm fm.stackBase fm.stackTop pred none addr (addr % 64) step acc
         | some ln =>
           lineSliceCountPerm fm.stackBase fm.stackTop pred (some ln) addr (addr % 64) step acc) =
        acc + Mem.countPerm ⟨fm.cellAt⟩ pred (BitVec.ofNat 64 addr) step := by
      cases h58 : btGet 58 fm.lines (addr / 64) with
      | some ln =>
        exact lineSliceCountPerm_eq fm pred step addr acc (some ln) h58.symm hlo_le (by omega)
      | none =>
        dsimp only
        have ha_add : Nat.add addr step = addr + step := rfl
        rw [ha_add, batched_ble_eq_decide, batched_ble_eq_decide]
        by_cases hdisj : (decide (addr + step ≤ fm.stackBase) || decide (fm.stackTop ≤ addr)) = true
        · simp only [hdisj, ↓reduceIte]
          have hdisj' : addr + step ≤ fm.stackBase ∨ fm.stackTop ≤ addr := by
            simpa [Bool.or_eq_true, decide_eq_true_eq] using hdisj
          rw [memory_countPerm_unmapped_slice fm pred step addr h58 hlo_le (by omega) hdisj']
          rfl
        · simp only [hdisj, Bool.false_eq_true, ↓reduceIte]
          exact lineSliceCountPerm_eq fm pred step addr acc none h58.symm hlo_le (by omega)
    rw [hslice_eq]
    have ha_add : Nat.add addr step = addr + step := rfl
    have hr_sub : Nat.sub (rem + 1) step = rem + 1 - step := rfl
    rw [ha_add, hr_sub]
    rcases lineSpanFuel_step (Nat.succ_pos rem) hf with hzero | hnext
    · have hz : rem + 1 - step = 0 := hzero
      have hstep_eq : step = rem + 1 := by omega
      rw [hz, hstep_eq]
      cases fuel <;> simp [countPermLinesLoop]
    · rw [countPermLinesLoop_eq fm pred fuel (addr + step) (rem + 1 - step) _ hnext (by omega)]
      conv => rhs; rw [hrem_split]
      rw [memory_countPerm_add ⟨fm.cellAt⟩ pred step (rem + 1 - step) (BitVec.ofNat 64 addr),
        bv_ofNat_add]
      exact Nat.add_assoc _ _ _

@[inline] def rawOptCellPerm : Option Cell → Option Perm
  | some (some (p, _), _) => some p
  | _ => none

@[inline] def rawOptCellShouldDel (onlyWritable : Bool) (oc : Option Cell) : Bool :=
  let p := rawOptCellPerm oc
  if onlyWritable then p.w else !p.frozen


end Symbolic.BugInjection.Proofs.CliExec.RadixMemVmBatched
