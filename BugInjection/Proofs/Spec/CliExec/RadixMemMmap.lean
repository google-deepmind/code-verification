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
public import BugInjection.Proofs.Spec.CliExec.RadixMemVm

/-!
# `FastMem` Remap, Unmapped-Area Search, and C-String Resolution

Computable `FastMem` counterparts and `Arm64.Memory` agreement theorems for `remapRw`,
`findUnmappedArea` / `sanitizeMmapAddr`, and `readCString` (`openat` path resolution).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.RadixMem.FastMem

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm

/-- Copy and zero-fill loop for `remapRw` from the pre-unmap snapshot `fmSrc` into `fmCur`. -/
def remapWriteLoop (fmSrc : FastMem) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (fmCur : FastMem) (curOff : Nat) : Nat → FastMem
  | 0 => fmCur
  | rem + 1 =>
    let dst := newBase + BitVec.ofNat 64 curOff
    let fmNext :=
      if (fmSrc.perm dst).frozen then
        fmCur
      else
        let src := oldBase + BitVec.ofNat 64 curOff
        let b := if curOff < oldSize then fmSrc.read8 src else 0#8
        let vm : LinuxVmMeta :=
          if curOff < oldSize then
            { lazyFree := fmSrc.isLazyFree src, anon := fmSrc.isAnon src }
          else
            {}
        fmCur.setCell dst (some (Perm.rw, vm), b)
    remapWriteLoop fmSrc oldBase oldSize newBase fmNext (curOff + 1) rem

private theorem remapWriteLoop_cellAt (fmSrc : FastMem) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) :
    ∀ (rem curOff : Nat) (fmCur : FastMem) (a : BitVec 64),
      curOff + rem ≤ 2 ^ 64 →
      (remapWriteLoop fmSrc oldBase oldSize newBase fmCur curOff rem).cellAt a =
        let off := (a - newBase).toNat
        if curOff ≤ off && off < curOff + rem && !(fmSrc.perm a).frozen then
          let src := oldBase + BitVec.ofNat 64 off
          let b := if off < oldSize then fmSrc.read8 src else 0#8
          let vm : LinuxVmMeta :=
            if off < oldSize then
              { lazyFree := fmSrc.isLazyFree src, anon := fmSrc.isAnon src }
            else
              {}
          some (some (Perm.rw, vm), b)
        else
          fmCur.cellAt a
  | 0, curOff, fmCur, a, _ => by
    dsimp only [remapWriteLoop]
    have hfalse : (decide (curOff ≤ (a - newBase).toNat) &&
        decide ((a - newBase).toNat < curOff + 0)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    rw [hfalse]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | rem + 1, curOff, fmCur, a, hbound => by
    dsimp only [remapWriteLoop]
    set dst := newBase + BitVec.ofNat 64 curOff
    set src0 := oldBase + BitVec.ofNat 64 curOff
    set b0 : BitVec 8 := if curOff < oldSize then fmSrc.read8 src0 else 0#8
    set vm0 : LinuxVmMeta :=
      if curOff < oldSize then
        { lazyFree := fmSrc.isLazyFree src0, anon := fmSrc.isAnon src0 }
      else {}
    set fmNext := if (fmSrc.perm dst).frozen then fmCur else fmCur.setCell dst (some (Perm.rw, vm0), b0)
    rw [remapWriteLoop_cellAt fmSrc oldBase oldSize newBase rem (curOff + 1) fmNext a (by omega)]
    have hdst_off : (dst - newBase).toNat = curOff := by
      have hsub : dst - newBase = BitVec.ofNat 64 curOff := by dsimp only [dst]; bv_omega
      rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases hadst : a = dst
    · subst hadst
      dsimp only
      rw [hdst_off]
      have h1 : decide (curOff + 1 ≤ curOff) = false := decide_eq_false (by omega)
      have h2 : decide (curOff ≤ curOff) = true := decide_eq_true (Nat.le_refl _)
      have h3 : decide (curOff < curOff + (rem + 1)) = true := decide_eq_true (by omega)
      simp only [h1, h2, h3, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hfrz : (fmSrc.perm dst).frozen = true
      · simp [hfrz, fmNext]
      · simp [hfrz, fmNext, cellAt_setCell_same, src0, b0, vm0]
    · have hne_off : (a - newBase).toNat ≠ curOff := by
        intro heq
        apply hadst
        have h1 : a = newBase + (a - newBase) := by bv_omega
        have h2 : a - newBase = BitVec.ofNat 64 curOff := by
          apply BitVec.eq_of_toNat_eq
          rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [h2] at h1
        exact h1
      have hnext_eq : fmNext.cellAt a = fmCur.cellAt a := by
        by_cases hfrz : (fmSrc.perm dst).frozen = true
        · simp [fmNext, hfrz]
        · simp [fmNext, hfrz, cellAt_setCell_ne fmCur _ hadst]
      rw [hnext_eq]
      dsimp only
      have hiff : (curOff + 1 ≤ (a - newBase).toNat ∧ (a - newBase).toNat < curOff + 1 + rem) ↔
          (curOff ≤ (a - newBase).toNat ∧ (a - newBase).toNat < curOff + (rem + 1)) := by omega
      by_cases hr : curOff + 1 ≤ (a - newBase).toNat ∧ (a - newBase).toNat < curOff + 1 + rem
      · have hr2 := hiff.mp hr
        simp only [decide_eq_true hr.1, decide_eq_true hr.2, decide_eq_true hr2.1,
          decide_eq_true hr2.2, Bool.true_and]
      · have hb1 : (decide (curOff + 1 ≤ (a - newBase).toNat) &&
            decide ((a - newBase).toNat < curOff + 1 + rem)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        have hb2 : (decide (curOff ≤ (a - newBase).toNat) &&
            decide ((a - newBase).toNat < curOff + (rem + 1))) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [hb1, hb2]

/-- Relocate/resize `[oldBase, oldBase + oldSize)` to `[newBase, newBase + newSize)` (`Memory.remapRw`). -/
def remapRw (fm : FastMem) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) : FastMem :=
  let fmUnmapped := fm.unmapNonFrozen oldBase oldSize
  let cNewSize := min newSize (2 ^ 64)
  let copyLen := min cNewSize oldSize
  let fmCopied := remapWriteLoop fm oldBase oldSize newBase fmUnmapped 0 copyLen
  if copyLen < cNewSize then
    let zeroBase := newBase + BitVec.ofNat 64 copyLen
    let zeroLen := cNewSize - copyLen
    if !(fm.allPerm (fun p => !p.frozen) zeroBase zeroLen) ||
        !(fmCopied.canMap zeroBase zeroLen) then
      remapWriteLoop fm oldBase oldSize newBase fmCopied copyLen zeroLen
    else
      fmCopied.mapZero zeroBase zeroLen
  else
    fmCopied

theorem remapRw_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (oldBase : BitVec 64) (oldSize : Nat) (newBase : BitVec 64) (newSize : Nat) :
    (fm.remapRw oldBase oldSize newBase newSize).Agrees
      (m.remapRw oldBase oldSize newBase newSize) := by
  intro a
  dsimp only [remapRw]
  set fmUnmapped := fm.unmapNonFrozen oldBase oldSize
  set cNewSize := min newSize (2 ^ 64)
  set copyLen := min cNewSize oldSize
  have hunm := fm.unmapNonFrozen_agrees h oldBase oldSize
  have hfull_eq :
      (let fmCopied := remapWriteLoop fm oldBase oldSize newBase fmUnmapped 0 copyLen
       if copyLen < cNewSize then
         let zeroBase := newBase + BitVec.ofNat 64 copyLen
         let zeroLen := cNewSize - copyLen
         if !(fm.allPerm (fun p => !p.frozen) zeroBase zeroLen) ||
             !(fmCopied.canMap zeroBase zeroLen) then
           remapWriteLoop fm oldBase oldSize newBase fmCopied copyLen zeroLen
         else
           fmCopied.mapZero zeroBase zeroLen
       else
         fmCopied).cellAt a =
      (remapWriteLoop fm oldBase oldSize newBase fmUnmapped 0 cNewSize).cellAt a := by
    dsimp only
    set fmCopied := remapWriteLoop fm oldBase oldSize newBase fmUnmapped 0 copyLen
    have hsplit : ∀ (fm1 : FastMem) (k1 k2 : Nat),
        remapWriteLoop fm oldBase oldSize newBase (remapWriteLoop fm oldBase oldSize newBase fm1 0 k1) k1 k2 =
          remapWriteLoop fm oldBase oldSize newBase fm1 0 (k1 + k2) := by
      intro fm1 k1 k2
      have hgen : ∀ (s1 : Nat) (f0 : FastMem),
          remapWriteLoop fm oldBase oldSize newBase
            (remapWriteLoop fm oldBase oldSize newBase f0 s1 k1) (s1 + k1) k2 =
          remapWriteLoop fm oldBase oldSize newBase f0 s1 (k1 + k2) := by
        induction k1 with
        | zero => intro s1 f0; dsimp only [remapWriteLoop]; simp only [Nat.add_zero, Nat.zero_add]
        | succ n ih =>
          intro s1 f0
          simp only [remapWriteLoop, Nat.succ_add]
          have hadd : s1 + (n + 1) = (s1 + 1) + n := by omega
          rw [hadd]
          exact ih (s1 + 1) _
      simpa using hgen 0 fm1
    by_cases hlt : copyLen < cNewSize
    · simp only [hlt, ↓reduceIte]
      have hsum : copyLen + (cNewSize - copyLen) = cNewSize := by omega
      by_cases hcond : (!(fm.allPerm (fun p => !p.frozen) (newBase + BitVec.ofNat 64 copyLen) (cNewSize - copyLen)) ||
          !(fmCopied.canMap (newBase + BitVec.ofNat 64 copyLen) (cNewSize - copyLen))) = true
      · simp only [hcond, ↓reduceIte]
        rw [hsplit fmUnmapped copyLen (cNewSize - copyLen), hsum]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hfast : fm.allPerm (fun p => !p.frozen) (newBase + BitVec.ofNat 64 copyLen) (cNewSize - copyLen) = true ∧
            fmCopied.canMap (newBase + BitVec.ofNat 64 copyLen) (cNewSize - copyLen) = true := by
          revert hcond
          cases fm.allPerm (fun p => !p.frozen) (newBase + BitVec.ofNat 64 copyLen) (cNewSize - copyLen) <;>
            cases fmCopied.canMap (newBase + BitVec.ofNat 64 copyLen) (cNewSize - copyLen) <;> simp
        let mCopied : Memory := ⟨fmCopied.cellAt⟩
        have hagC : fmCopied.Agrees mCopied := fun _ => rfl
        have hmZero := fmCopied.mapZero_agrees hagC (newBase + BitVec.ofNat 64 copyLen) (cNewSize - copyLen) a
        rw [hmZero, ← hsum, ← hsplit fmUnmapped copyLen (cNewSize - copyLen)]
        rw [remapWriteLoop_cellAt fm oldBase oldSize newBase (cNewSize - copyLen) copyLen fmCopied a
          (by have : cNewSize ≤ 2 ^ 64 := Nat.min_le_right _ _; omega)]
        dsimp only [Mem.mapZero]
        set zeroBase := newBase + BitVec.ofNat 64 copyLen
        set zeroLen := cNewSize - copyLen
        have hoff_iff : ((a - zeroBase).toNat < zeroLen) ↔
            (copyLen ≤ (a - newBase).toNat ∧ (a - newBase).toNat < copyLen + zeroLen) := by
          have hc_lt : copyLen < 2 ^ 64 := by
            have : cNewSize ≤ 2 ^ 64 := Nat.min_le_right _ _; omega
          have hzb : a - zeroBase = (a - newBase) - BitVec.ofNat 64 copyLen := by
            simp only [zeroBase]; bv_omega
          rw [hzb, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc_lt]
          have han := (a - newBase).isLt
          have hcz : copyLen + zeroLen ≤ 2 ^ 64 := by
            have : cNewSize ≤ 2 ^ 64 := Nat.min_le_right _ _; omega
          omega
        by_cases hzr : (a - zeroBase).toNat < zeroLen
        · have hrng := hoff_iff.mp hzr
          have hmSrc : fm.Agrees ⟨fm.cellAt⟩ := fun _ => rfl
          have hall1 := fm.allPerm_eq hmSrc (fun p => !p.frozen) zeroBase zeroLen
          rw [hfast.1] at hall1
          have hstep_allPerm : ∀ (m0 : Memory) (pred : Option Perm → Bool) (b : BitVec 64) (n k : Nat),
              k < n → m0.allPerm pred b n = true → pred (m0.perm (b + BitVec.ofNat 64 k)) = true := by
            intro m0 pred b n
            induction n generalizing b with
            | zero => intro k hk; omega
            | succ n' ih =>
              intro k hk hall
              simp only [Mem.allPerm, Bool.and_eq_true] at hall
              cases k with
              | zero => simpa using hall.1
              | succ j =>
                have hj := ih (b + 1#64) j (by omega) hall.2
                have hb_add : b + 1#64 + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (j + 1) := by bv_omega
                rwa [hb_add] at hj
          have ha_eq : zeroBase + BitVec.ofNat 64 (a - zeroBase).toNat = a := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
          have hnfrz : (!(fm.perm a).frozen) = true := by
            have h1 := hstep_allPerm ⟨fm.cellAt⟩ (fun p => !p.frozen) zeroBase zeroLen
              (a - zeroBase).toNat hzr hall1.symm
            rwa [ha_eq, ← fm.perm_eq hmSrc a] at h1
          have hunmapC : (!(mCopied.perm a).mapped) = true := by
            have hcan := fmCopied.canMap_eq hagC zeroBase zeroLen
            rw [hfast.2] at hcan
            have h1 := hstep_allPerm mCopied (fun p => !p.mapped) zeroBase zeroLen
              (a - zeroBase).toNat hzr hcan.symm
            rwa [ha_eq] at h1
          have hge_old : ¬ ((a - newBase).toNat < oldSize) := by
            have : copyLen = oldSize := by
              dsimp only [copyLen] at hlt ⊢; omega
            omega
          simp only [mCopied, Nat.add_sub_cancel_left, decide_eq_true hzr, hunmapC, decide_eq_true hrng.1, decide_eq_true hrng.2,
            hnfrz, Bool.true_and, ↓reduceIte, hge_old]
          rfl
        · have hrng_b : (decide (copyLen ≤ (a - newBase).toNat) &&
              decide ((a - newBase).toNat < copyLen + zeroLen)) = false := by
            have hrng : ¬ (copyLen ≤ (a - newBase).toNat ∧ (a - newBase).toNat < copyLen + zeroLen) :=
              fun h => hzr (hoff_iff.mpr h)
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          rw [hrng_b]
          simp only [mCopied, Nat.add_sub_cancel_left, decide_eq_false hzr, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · have heq_len : copyLen = cNewSize := by
        have : copyLen ≤ cNewSize := Nat.min_le_left _ _; omega
      simp only [hlt, ↓reduceIte]
      simp only [fmCopied, heq_len]
  rw [hfull_eq, remapWriteLoop_cellAt fm oldBase oldSize newBase cNewSize 0 fmUnmapped a
    (by dsimp only [cNewSize]; have := Nat.min_le_right newSize (2 ^ 64); omega)]
  dsimp only [Mem.remapRw]
  rw [fm.perm_eq h a, hunm a]
  have hc_iff : (a - newBase).toNat < cNewSize ↔ (a - newBase).toNat < newSize := by
    have := (a - newBase).isLt; omega
  by_cases hfrz : (m.perm a).frozen = true
  · simp [hfrz, Mem.unmapNonFrozen]
  · simp only [Bool.not_eq_true] at hfrz
    simp only [hfrz, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true, Nat.zero_le,
      decide_true, Bool.true_and, Nat.zero_add]
    by_cases hnew : (a - newBase).toNat < cNewSize
    · simp only [hnew, hc_iff.mp hnew, decide_true, ↓reduceIte]
      set src := oldBase + BitVec.ofNat 64 (a - newBase).toNat
      rw [fm.read8_eq h src, fm.isLazyFree_eq h src, fm.isAnon_eq h src]
    · have hnew2 : ¬ ((a - newBase).toNat < newSize) := fun h' => hnew (hc_iff.mpr h')
      simp only [hnew, hnew2, decide_false, Bool.false_eq_true, ↓reduceIte, Mem.unmapNonFrozen,
        hfrz, Bool.not_false, Bool.and_true]
      simp

end Symbolic.BugInjection.Proofs.CliExec.RadixMem.FastMem

namespace Symbolic.BugInjection.Proofs.CliExec.RadixMemVm

set_option autoImplicit false

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemLine

def findMappedByteFast (fm : FastMem) (base : BitVec 64) (curOff : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if (fm.perm (base + BitVec.ofNat 64 curOff)).mapped then some curOff
    else findMappedByteFast fm base (curOff + 1) rem

theorem findMappedByteFast_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) :
    ∀ (rem : Nat) (base : BitVec 64) (curOff : Nat),
      findMappedByteFast fm base curOff rem = findMappedByte m base curOff rem
  | 0, _, _ => rfl
  | rem + 1, base, curOff => by
    simp only [findMappedByteFast, findMappedByte, fm.perm_eq h,
      findMappedByteFast_eq h rem base (curOff + 1)]

def findUnmappedAreaLoopFast (fm : FastMem) (size : Nat) : Nat → Nat → Option (BitVec 64)
  | 0, _ => none
  | fuel + 1, addr =>
    if !decide (addr + size ≤ USER_VA_LIMIT) then
      none
    else
      let base := BitVec.ofNat 64 addr
      match findMappedByteFast fm base 0 size with
      | none => some base
      | some off =>
        let nextPage := ((addr + off) / PAGE_SIZE + 1) * PAGE_SIZE
        findUnmappedAreaLoopFast fm size fuel nextPage

theorem findUnmappedAreaLoopFast_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (size : Nat) :
    ∀ (fuel addr : Nat),
      findUnmappedAreaLoopFast fm size fuel addr = findUnmappedAreaLoop m size fuel addr
  | 0, _ => rfl
  | fuel + 1, addr => by
    simp only [findUnmappedAreaLoopFast, findUnmappedAreaLoop, findMappedByteFast_eq h]
    split
    · rfl
    · cases findMappedByte m (BitVec.ofNat 64 addr) 0 size with
      | none => rfl
      | some off => exact findUnmappedAreaLoopFast_eq h size fuel _

def findUnmappedAreaFast (fm : FastMem) (size : Nat) : Option (BitVec 64) :=
  if size == 0 || size % PAGE_SIZE != 0 then
    none
  else
    findUnmappedAreaLoopFast fm size ((USER_VA_LIMIT - MMAP_MIN_ADDR) / PAGE_SIZE + 1) MMAP_MIN_ADDR

theorem findUnmappedAreaFast_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (size : Nat) :
    findUnmappedAreaFast fm size = findUnmappedArea m size := by
  simp only [findUnmappedAreaFast, findUnmappedArea, findUnmappedAreaLoopFast_eq h]

def sanitizeMmapAddrFast (fm : FastMem) (cand : BitVec 64) (size : Nat) : Option (BitVec 64) :=
  if size == 0 || size % PAGE_SIZE != 0 then
    none
  else if decide (MMAP_MIN_ADDR ≤ cand.toNat) && cand.toNat % PAGE_SIZE == 0 &&
      decide (cand.toNat + size ≤ USER_VA_LIMIT) && fm.canMap cand size then
    some cand
  else
    findUnmappedAreaFast fm size

theorem sanitizeMmapAddrFast_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (cand : BitVec 64) (size : Nat) :
    sanitizeMmapAddrFast fm cand size = sanitizeMmapAddr m cand size := by
  simp only [sanitizeMmapAddrFast, sanitizeMmapAddr, fm.canMap_eq h, findUnmappedAreaFast_eq h]

def readCStringAuxFast (fm : FastMem) (ptr : BitVec 64) : Nat → List Char → FsResolve String
  | 0, _ => .errno ENAMETOOLONG
  | fuel + 1, acc =>
    if !(fm.perm ptr).r then .errno 14#64
    else if !fm.canRead ptr 1 then .trap "openat path in lazy-free memory"
    else
      let b := fm.read8 ptr
      if b == 0#8 then .ok (String.ofList acc.reverse)
      else readCStringAuxFast fm (ptr + 1#64) fuel (Char.ofNat b.toNat :: acc)

theorem readCStringAuxFast_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) :
    ∀ (fuel : Nat) (ptr : BitVec 64) (acc : List Char),
      readCStringAuxFast fm ptr fuel acc = readCStringAux m ptr fuel acc
  | 0, _, _ => rfl
  | fuel + 1, ptr, acc => by
    simp only [readCStringAuxFast, readCStringAux, fm.perm_eq h ptr, fm.canRead_eq h ptr 1,
      fm.read8_eq h ptr, readCStringAuxFast_eq h fuel (ptr + 1#64)]

def readCStringFast (fm : FastMem) (ptr : BitVec 64) : FsResolve String :=
  readCStringAuxFast fm ptr PATH_MAX []

theorem readCStringFast_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (ptr : BitVec 64) :
    readCStringFast fm ptr = readCString m ptr :=
  readCStringAuxFast_eq h PATH_MAX ptr []


end Symbolic.BugInjection.Proofs.CliExec.RadixMemVm
