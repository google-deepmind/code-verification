/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted.Syscalls

/-!
# Expanded Linux AArch64 `mmap`, `mprotect`, `madvise`, `prctl`, `sched_yield`, & `newfstatat` Regressions

Kernel-checked regression theorems covering:
1. `Arm64.Syscall.standardTable` length (`64`), duplicate-free keys, and live dispatch of
   `SYS_NEWFSTATAT`, `SYS_SCHED_YIELD`, `SYS_PRCTL`, and `SYS_MADVISE`.
2. `Arm64.execMmapRel`: `MAP_FIXED_NOREPLACE` (unmapped `PROT_NONE`/`PROT_RW`, `-EEXIST` overlap,
   precedence over `MAP_FIXED`, unaligned `-EINVAL`, above `USER_VA_LIMIT` `-ENOMEM`), `len`
   overflow `-ENOMEM`, advisory flags (`MAP_NORESERVE`, `MAP_POPULATE`, `MAP_NONBLOCK`,
   `MAP_DENYWRITE`, `MAP_EXECUTABLE`, `MAP_FIXED | MAP_STACK`), `PROT_READ` frozen `Perm.ro`
   accounting, and fail-closed unmodeled flags (`MAP_HUGETLB`, `MAP_LOCKED`, `MAP_SHARED`).
3. `Arm64.execMprotect`: `PROT_READ` idempotence on `Perm.ro`, one-way freezes
   (`Perm.rw → Perm.ro` updating `dataVm`, `Perm.protNone → Perm.ro`), and fail-closed behavior on
   `lazyFree` and `Perm.rx` pages.
4. `Arm64.execMadvise` / `Arm64.execMadviseRel`: `MADV_DONTNEED_LOCKED`, no-op hints
   (`MADV_DONTFORK`, `MADV_DOFORK`, `MADV_COLD`, `MADV_PAGEOUT`), relational `MADV_MERGEABLE` /
   `MADV_UNMERGEABLE`, `MADV_COLLAPSE`, `MADV_POPULATE_READ` / `MADV_POPULATE_WRITE`, and
   fail-closed `MADV_GUARD_INSTALL` / `MADV_GUARD_REMOVE`.
5. `Arm64.execPrctlRel` (`PR_SET_VMA_ANON_NAME`), `Arm64.execSchedYield`, and `Arm64.execNewfstatat`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Arm64.Testing.Regression.ExpandedMmAndPrctl

open AsmCore Arm64

/-! ## Helpers & Symbolic Memory Lemmas -/

private abbrev pgBase  : BitVec 64 := 0x20000#64
private abbrev strBase : BitVec 64 := 0x40000#64
private abbrev bufBase : BitVec 64 := 0x50000#64

private def mkState (mem : Memory) (os : LinuxOsState := { physMemAvail := 65536 })
    (nr x0 x1 x2 x3 x4 x5 : BitVec 64 := 0#64) : State :=
  let s0 : State := { pc := 0x10000#64, mem := mem, status := .Running, os := os }
  (((((((s0.writeReg64 .x8 nr).writeReg64 .x0 x0).writeReg64 .x1 x1).writeReg64 .x2 x2).writeReg64
    .x3 x3).writeReg64 .x4 x4).writeReg64 .x5 x5)

private theorem arm64Args_mkState (mem : Memory) (os : LinuxOsState) (nr x0 x1 x2 x3 x4 x5 : BitVec 64) :
    arm64Args (mkState mem os nr x0 x1 x2 x3 x4 x5) =
      { a0 := x0, a1 := x1, a2 := x2, a3 := x3, a4 := x4, a5 := x5, sp := 0#64 } := rfl

private theorem mem_mkState (mem : Memory) (os : LinuxOsState) (nr x0 x1 x2 x3 x4 x5 : BitVec 64) :
    (mkState mem os nr x0 x1 x2 x3 x4 x5).mem = mem := rfl

private theorem os_mkState (mem : Memory) (os : LinuxOsState) (nr x0 x1 x2 x3 x4 x5 : BitVec 64) :
    (mkState mem os nr x0 x1 x2 x3 x4 x5).os = os := rfl

private theorem readReg64_x8_mkState (mem : Memory) (os : LinuxOsState) (nr x0 x1 x2 x3 x4 x5 : BitVec 64) :
    (mkState mem os nr x0 x1 x2 x3 x4 x5).readReg64 .x8 = nr := rfl

private theorem retState_eq_applySyscallResult (s : State) (v : BitVec 64) :
    (s.writeReg64 .x0 v).advancePC = applySyscallResult s (SyscallResult.retVal s.mem s.os v) := by
  cases s; rfl

private theorem readBytes_length {V : Type} (m : Mem V) (base : BitVec 64) (n : Nat) :
    (m.readBytes base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih => simp [Mem.readBytes, ih]

private theorem readAnonVmaNameAux_const_nonzero (base : BitVec 64) (n : Nat) (b : BitVec 8)
    (hb : b ≠ 0#8) (m : Memory)
    (hmem : ∀ i, i < n → m.cells (base + BitVec.ofNat 64 i) = some (some (Perm.rw, {}), b)) :
    ∀ acc, readAnonVmaNameAux m base n acc = .errno EINVAL := by
  induction n generalizing base with
  | zero => intro acc; rfl
  | succ k ih =>
    intro acc
    unfold readAnonVmaNameAux
    have h0 : m.cells base = some (some (Perm.rw, {}), b) := by simpa using hmem 0 (by omega)
    have hr : m.allPerm (·.r) base 1 = true := by simp [Mem.allPerm, Mem.perm, h0, Option.r]; rfl
    have hcr : m.canRead base 1 = true := by
      simp [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Mem.perm, Mem.metaReadable, h0,
        Option.r, VmMeta.readable]; rfl
    have hrd : m.read8 base = b := by simp [Mem.read8, h0]
    have hne : (b == 0#8) = false := beq_eq_false_iff_ne.mpr hb
    simp only [hr, hcr, hrd, hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ih (base + 1#64) (fun j hj => by
      have ha : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by bv_omega
      rw [ha]; exact hmem (j + 1) (by omega)) (b :: acc)

private theorem dispatch_iff {table : List (BitVec 64 × Syscall.SyscallRel)} {s s' : State}
    {nr : BitVec 64} {h : Syscall.SyscallRel}
    (hnr : s.readReg64 .x8 = nr) (hf : table.find? (·.1 == nr) = some (nr, h)) :
    Syscall.dispatch table s s' ↔ h s s' := by
  unfold Syscall.dispatch; rw [hnr, hf]

private def pageMem (base : BitVec 64) (p : Perm) (meta_ : LinuxVmMeta := {})
    (b : BitVec 8 := 0#8) : Memory :=
  ⟨fun a => if (a - base).toNat < PAGE_SIZE then some (some (p, meta_), b) else none⟩

private def overlayRwBytes (m : Memory) (base : BitVec 64) (bs : List (BitVec 8)) : Memory :=
  let arr := bs.toArray
  ⟨fun a =>
    let i := (a - base).toNat
    if h : i < arr.size then some (some (Perm.rw, {}), arr[i]) else m.cells a⟩

private def cstr (s : String) : List (BitVec 8) :=
  s.toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]

private theorem sub_add_lt_pageSize (base : BitVec 64) (i : Nat) (hi : i < 4096) :
    ((base + BitVec.ofNat 64 i) - base).toNat < PAGE_SIZE := by
  change ((base + BitVec.ofNat 64 i) - base).toNat < 4096; bv_omega

private theorem sub_self_lt_pageSize (base : BitVec 64) :
    (base - base).toNat < PAGE_SIZE := by
  change (base - base).toNat < 4096; bv_omega

private theorem allPerm_eq_true_of_forall {V : Type} (m : Mem V) (p : Option Perm → Bool)
    (base : BitVec 64) (n : Nat)
    (h : ∀ i, i < n → p (m.perm (base + BitVec.ofNat 64 i)) = true) :
    m.allPerm p base n = true := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [Mem.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (base + 1#64) fun j hj => ?_⟩
    have ha : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by bv_omega
    rw [ha]; exact h (j + 1) (by omega)

private theorem allPerm_eq_false_of_zero {V : Type} (m : Mem V) (p : Option Perm → Bool)
    (base : BitVec 64) (n : Nat) (hn : 0 < n) (h0 : p (m.perm base) = false) :
    m.allPerm p base n = false := by
  cases n with
  | zero => omega
  | succ k => simp [Mem.allPerm, h0]

private theorem allPerm_eq_false_of_index {V : Type} (m : Mem V) (p : Option Perm → Bool)
    (base : BitVec 64) (n i : Nat) (hi : i < n)
    (h : p (m.perm (base + BitVec.ofNat 64 i)) = false) :
    m.allPerm p base n = false := by
  induction i generalizing base n with
  | zero => exact allPerm_eq_false_of_zero m p base n (by omega) (by simpa using h)
  | succ k ih =>
    cases n with
    | zero => omega
    | succ m' =>
      simp only [Mem.allPerm, Bool.and_eq_false_iff]
      right
      refine ih (base + 1#64) m' (by omega) ?_
      have ha : base + 1#64 + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (k + 1) := by bv_omega
      rw [ha]; exact h

private theorem allMetaReadable_eq_true_of_forall (m : Memory) (base : BitVec 64) (n : Nat)
    (h : ∀ i, i < n → m.metaReadable (base + BitVec.ofNat 64 i) = true) :
    m.allMetaReadable base n = true := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [Mem.allMetaReadable, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (base + 1#64) fun j hj => ?_⟩
    have ha : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by bv_omega
    rw [ha]; exact h (j + 1) (by omega)

private theorem allMetaReadable_eq_false_of_zero (m : Memory) (base : BitVec 64) (n : Nat)
    (hn : 0 < n) (h0 : m.metaReadable base = false) :
    m.allMetaReadable base n = false := by
  cases n with
  | zero => omega
  | succ k => simp [Mem.allMetaReadable, h0]

private theorem allAnon_eq_true_of_forall (m : Memory) (base : BitVec 64) (n : Nat)
    (h : ∀ i, i < n → m.isAnon (base + BitVec.ofNat 64 i) = true) :
    m.allAnon base n = true := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [Mem.allAnon, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (base + 1#64) fun j hj => ?_⟩
    have ha : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by bv_omega
    rw [ha]; exact h (j + 1) (by omega)

private theorem allAnon_eq_false_of_zero (m : Memory) (base : BitVec 64) (n : Nat)
    (hn : 0 < n) (h0 : m.isAnon base = false) :
    m.allAnon base n = false := by
  cases n with
  | zero => omega
  | succ k => simp [Mem.allAnon, h0]

private theorem countPerm_const {V : Type} (m : Mem V) (p : Option Perm → Bool)
    (base : BitVec 64) (n : Nat) (b : Bool)
    (h : ∀ i, i < n → p (m.perm (base + BitVec.ofNat 64 i)) = b) :
    m.countPerm p base n = if b then n else 0 := by
  induction n generalizing base with
  | zero => simp [Mem.countPerm]
  | succ k ih =>
    simp only [Mem.countPerm]
    have h0 : p (m.perm base) = b := by simpa using h 0 (by omega)
    rw [h0, ih (base + 1#64) fun j hj => ?_]
    · cases b <;> simp <;> omega
    · have ha : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by bv_omega
      rw [ha]; exact h (j + 1) (by omega)

private theorem countDataRw_const (m : Memory) (base : BitVec 64) (n : Nat) (b : Bool)
    (h : ∀ i, i < n → (m.perm (base + BitVec.ofNat 64 i)).w = b) :
    m.countDataRw (fun _ => false) base n = if b then n else 0 := by
  induction n generalizing base with
  | zero => simp [Mem.countDataRw]
  | succ k ih =>
    simp only [Mem.countDataRw]
    have h0 : (m.perm base).w = b := by simpa using h 0 (by omega)
    have hrest : m.countDataRw (fun _ => false) (base + 1#64) k = if b then k else 0 :=
      ih (base + 1#64) fun j hj => by
        have ha : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by bv_omega
        rw [ha]; exact h (j + 1) (by omega)
    rw [hrest]
    cases hp : m.perm base with
    | none => rw [hp] at h0; simp only [Option.w] at h0; subst h0; simp
    | some p => rw [hp] at h0; simp only [Option.w] at h0; subst h0; cases hw : p.w <;> simp [hw] <;> omega

private theorem pageMem_perm_in (base : BitVec 64) (p : Perm) (meta_ : LinuxVmMeta) (b : BitVec 8)
    (i : Nat) (hi : i < 4096) :
    (pageMem base p meta_ b).perm (base + BitVec.ofNat 64 i) = some p := by
  have hd := sub_add_lt_pageSize base i hi
  simp only [Mem.perm, pageMem, hd, ↓reduceIte]

private theorem pageMem_perm_self (base : BitVec 64) (p : Perm) (meta_ : LinuxVmMeta) (b : BitVec 8) :
    (pageMem base p meta_ b).perm base = some p := by
  have hd := sub_self_lt_pageSize base
  simp only [Mem.perm, pageMem, hd, ↓reduceIte]

private theorem pageMem_allPerm (base : BitVec 64) (p : Perm) (meta_ : LinuxVmMeta) (b : BitVec 8)
    (q : Option Perm → Bool) (hq : q (some p) = true) :
    (pageMem base p meta_ b).allPerm q base 4096 = true :=
  allPerm_eq_true_of_forall _ q base 4096 fun i hi => by
    rw [pageMem_perm_in base p meta_ b i hi]; exact hq

private theorem pageMem_allMetaReadable (base : BitVec 64) (p : Perm) (b : BitVec 8) :
    (pageMem base p { lazyFree := false, anon := true } b).allMetaReadable base 4096 = true :=
  allMetaReadable_eq_true_of_forall _ base 4096 fun i hi => by
    have hd := sub_add_lt_pageSize base i hi
    simp only [Mem.metaReadable, pageMem, hd, ↓reduceIte, VmMeta.readable]; rfl

private theorem pageMem_allAnon (base : BitVec 64) (p : Perm) (lf : Bool) (b : BitVec 8) :
    (pageMem base p { lazyFree := lf, anon := true } b).allAnon base 4096 = true :=
  allAnon_eq_true_of_forall _ base 4096 fun i hi => by
    have hd := sub_add_lt_pageSize base i hi
    simp only [Mem.isAnon, pageMem, hd, ↓reduceIte]

private theorem empty_canMap (base : BitVec 64) (n : Nat) :
    (Mem.empty : Memory).canMap base n = true :=
  allPerm_eq_true_of_forall _ _ base n fun _ _ => rfl

/-! ## Zero-Branch Symbolic Core Evaluators (Opaque `m : Memory`) -/

private theorem arm64_mmap_noreplace (m : Memory) (os : LinuxOsState)
    (prot flags fd : BitVec 64)
    (hprot : (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE && prot != MMAP_PROT_READ) = false)
    (hflg : mmapFlagsSupported flags = true)
    (hnr : (flags &&& MAP_FIXED_NOREPLACE != 0#64) = true)
    (post : SyscallResult → Prop) :
    AsmCore.execMmapRel arm64Abi
      { a0 := pgBase, a1 := 4096#64, a2 := prot, a3 := flags, a4 := fd, a5 := 0#64, sp := 0#64 }
      m os post ↔
    (if !m.canMap pgBase 4096 then post (SyscallResult.retVal m os (-EEXIST))
     else post (AsmCore.execMmapAt m os pgBase 4096 prot)) := by
  unfold AsmCore.execMmapRel
  have hsz : pageAlignUp (4096#64).toNat = 4096 := by decide
  simp only [hsz]
  have h1 : (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE && prot != MMAP_PROT_READ ||
      !mmapFlagsSupported flags || 0#64 != 0#64) = false := by rw [hprot, hflg]; decide
  have h2 : ((4096#64).toNat == 0) = false := by decide
  have h3 : (!decide ((4096#64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false := by decide
  have h5 : (pgBase.toNat % PAGE_SIZE != 0) = false := by decide
  have h6 : ¬ (pgBase.toNat < MMAP_MIN_ADDR) := by decide
  have h7 : (!decide (pgBase.toNat + 4096 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = false := by decide
  simp only [h1, h2, h3, hnr, h5, h6, h7, Bool.false_eq_true, ↓reduceIte]

private theorem execMprotect_mkState_protRead (m : Memory) (os : LinuxOsState) :
    execMprotect (mkState m os SYS_MPROTECT pgBase 4096#64 MMAP_PROT_READ) =
    applySyscallResult (mkState m os SYS_MPROTECT pgBase 4096#64 MMAP_PROT_READ)
      (AsmCore.execMprotect arm64Abi
        { a0 := pgBase, a1 := 4096#64, a2 := MMAP_PROT_READ, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 }
        m os) := by
  unfold execMprotect execMprotectDirtySpan
  rw [arm64Args_mkState, mem_mkState, os_mkState]
  have hnotrx : (MMAP_PROT_READ == MMAP_PROT_RX) = false := by decide
  simp only [hnotrx, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem execMadvise_mkState (m : Memory) (os : LinuxOsState) (adv : BitVec 64) :
    execMadvise (mkState m os SYS_MADVISE pgBase 4096#64 adv) =
    applySyscallResult (mkState m os SYS_MADVISE pgBase 4096#64 adv)
      (AsmCore.execMadvise arm64Abi
        { a0 := pgBase, a1 := 4096#64, a2 := adv, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 }
        m os) := rfl

private theorem arm64_mprotect_protRead_base (m : Memory) (os : LinuxOsState)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMprotect arm64Abi
      { a0 := pgBase, a1 := 4096#64, a2 := MMAP_PROT_READ, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 }
      m os =
    (if m.allPerm (· == some Perm.ro) pgBase 4096 then SyscallResult.retVal m os 0#64
     else if m.allPerm (fun p => !p.frozen) pgBase 4096 then
       if !m.allMetaReadable pgBase 4096 then SyscallResult.trap m os "mprotect PROT_READ on lazy-free memory"
       else SyscallResult.retVal (m.setPermNonFrozen pgBase 4096 Perm.ro)
         (os.setVmAccounting os.totalVm (os.dataVm - m.countDataRw os.isStackByte pgBase 4096)) 0#64
     else SyscallResult.trap m os "mprotect on frozen memory") := by
  unfold AsmCore.execMprotect AsmCore.execMprotectMapped
  have hsz : pageAlignUp (4096#64).toNat = 4096 := by decide
  have hut : untaggedAddr pgBase = pgBase := by decide
  have hns : os.touchesUnfaultedStack m pgBase 4096 = false := by
    unfold LinuxOsState.touchesUnfaultedStack; simp [hFloor]
  simp only [hsz, hut, hns, hMap]
  have h1 : (MMAP_PROT_READ != MMAP_PROT_NONE && MMAP_PROT_READ != MMAP_PROT_READ &&
      MMAP_PROT_READ != MMAP_PROT_RW && MMAP_PROT_READ != MMAP_PROT_RX) = false := by decide
  have h2 : (pgBase.toNat % PAGE_SIZE != 0) = false := by decide
  have h3 : ((4096#64).toNat == 0) = false := by decide
  have h4 : (!decide ((4096#64).toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
      !decide (pgBase.toNat + 4096 < 2 ^ 64)) = false := by decide
  have h5 : (!decide (pgBase.toNat + 4096 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = false := by decide
  have h6 : (MMAP_PROT_READ == MMAP_PROT_RX) = false := by decide
  have h7 : (MMAP_PROT_READ == MMAP_PROT_READ) = true := by decide
  simp only [h1, h2, h3, h4, h5, h6, h7, Bool.false_eq_true, ↓reduceIte]

private theorem arm64_mprotect_ro (m : Memory) (os : LinuxOsState)
    (hro : m.allPerm (· == some Perm.ro) pgBase 4096 = true)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMprotect arm64Abi
      { a0 := pgBase, a1 := 4096#64, a2 := MMAP_PROT_READ, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os =
    SyscallResult.retVal m os 0#64 := by
  rw [arm64_mprotect_protRead_base _ _ hMap hFloor]; simp only [hro, ↓reduceIte]

private theorem arm64_mprotect_freeze (m : Memory) (os : LinuxOsState)
    (hNotRo : m.allPerm (· == some Perm.ro) pgBase 4096 = false)
    (_hNotCm : m.canMap pgBase 4096 = false)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hMr : m.allMetaReadable pgBase 4096 = true)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMprotect arm64Abi
      { a0 := pgBase, a1 := 4096#64, a2 := MMAP_PROT_READ, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os =
    SyscallResult.retVal (m.setPermNonFrozen pgBase 4096 Perm.ro)
      (os.setVmAccounting os.totalVm (os.dataVm - m.countDataRw os.isStackByte pgBase 4096)) 0#64 := by
  rw [arm64_mprotect_protRead_base _ _ hMap hFloor]
  simp only [hNotRo, hFrz, hMr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem arm64_mprotect_lazy_trap (m : Memory) (os : LinuxOsState)
    (hNotRo : m.allPerm (· == some Perm.ro) pgBase 4096 = false)
    (_hNotCm : m.canMap pgBase 4096 = false)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hNotMr : m.allMetaReadable pgBase 4096 = false)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMprotect arm64Abi
      { a0 := pgBase, a1 := 4096#64, a2 := MMAP_PROT_READ, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os =
    SyscallResult.trap m os "mprotect PROT_READ on lazy-free memory" := by
  rw [arm64_mprotect_protRead_base _ _ hMap hFloor]
  simp only [hNotRo, hFrz, hNotMr, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

private theorem arm64_mprotect_frozen_trap (m : Memory) (os : LinuxOsState)
    (hNotRo : m.allPerm (· == some Perm.ro) pgBase 4096 = false)
    (_hNotCm : m.canMap pgBase 4096 = false)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (hNotFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = false)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMprotect arm64Abi
      { a0 := pgBase, a1 := 4096#64, a2 := MMAP_PROT_READ, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os =
    SyscallResult.trap m os "mprotect on frozen memory" := by
  rw [arm64_mprotect_protRead_base _ _ hMap hFloor]
  simp only [hNotRo, hNotFrz, Bool.false_eq_true, ↓reduceIte]

private theorem arm64_madvise_det_base (m : Memory) (os : LinuxOsState) (adv : BitVec 64)
    (hadv : (adv.truncate 32).signExtend 64 = adv)
    (hval : (BitVec.ult adv 5#64 || (!BitVec.ult adv 8#64 && BitVec.ult adv 26#64) ||
      (!BitVec.ult adv 100#64 && BitVec.ult adv 104#64)) = true)
    (hmod : (!(adv == MADV_DONTNEED || adv == MADV_DONTNEED_LOCKED) && adv != MADV_FREE &&
      adv != MADV_WIPEONFORK &&
      !(adv == MADV_NORMAL || adv == MADV_RANDOM || adv == MADV_SEQUENTIAL ||
        adv == MADV_WILLNEED || adv == MADV_DONTFORK || adv == MADV_DOFORK ||
        adv == MADV_HUGEPAGE || adv == MADV_NOHUGEPAGE || adv == MADV_DONTDUMP ||
        adv == MADV_DODUMP || adv == MADV_KEEPONFORK || adv == MADV_COLD ||
        adv == MADV_PAGEOUT)) = false)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMadvise arm64Abi
      { a0 := pgBase, a1 := 4096#64, a2 := adv, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os =
    (if !m.allPerm (·.mapped) pgBase 4096 then
       if m.canMap pgBase 4096 then SyscallResult.retVal m os (-ENOMEM)
       else SyscallResult.trap m os "madvise on partially mapped range"
     else if ((adv == MADV_DONTNEED || adv == MADV_DONTNEED_LOCKED) || adv == MADV_FREE) &&
         !m.allAnon pgBase 4096 then
       SyscallResult.trap m os "madvise on non-anonymous memory"
     else if adv == MADV_WIPEONFORK && !m.allAnon pgBase 4096 then
       SyscallResult.retVal m os (-EINVAL)
     else if adv == MADV_DONTNEED || adv == MADV_DONTNEED_LOCKED then
       SyscallResult.retVal (m.zeroNonFrozen pgBase 4096) os 0#64
     else if adv == MADV_FREE then
       SyscallResult.retVal (m.madvFreeNonFrozen pgBase 4096) os 0#64
     else SyscallResult.retVal m os 0#64) := by
  unfold AsmCore.execMadvise
  have hsz : pageAlignUp (4096#64).toNat = 4096 := by decide
  have hut : untaggedAddr pgBase = pgBase := by decide
  have hns : os.touchesUnfaultedStack m pgBase 4096 = false := by
    unfold LinuxOsState.touchesUnfaultedStack; simp [hFloor]
  simp only [hsz, hut, hadv, hns]
  have h3 : (pgBase.toNat % PAGE_SIZE != 0 || !decide ((4096#64).toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
      !decide (pgBase.toNat + 4096 < 2 ^ 64)) = false := by decide
  have h4 : ((4096#64).toNat == 0) = false := by decide
  have h5 : (!decide (pgBase.toNat + 4096 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = false := by decide
  simp only [hval, hmod, h3, h4, h5, hFrz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem arm64_madvise_dontneed_locked_ok (m : Memory) (os : LinuxOsState)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (hAn : m.allAnon pgBase 4096 = true)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMadvise arm64Abi
      { a0 := pgBase, a1 := 4096#64, a2 := MADV_DONTNEED_LOCKED, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os =
    SyscallResult.retVal (m.zeroNonFrozen pgBase 4096) os 0#64 := by
  rw [arm64_madvise_det_base _ _ MADV_DONTNEED_LOCKED (by decide) (by decide) (by decide) hFrz hFloor]
  have hdn : (MADV_DONTNEED_LOCKED == MADV_DONTNEED || MADV_DONTNEED_LOCKED == MADV_DONTNEED_LOCKED) = true := by decide
  have hwf : (MADV_DONTNEED_LOCKED == MADV_WIPEONFORK) = false := by decide
  simp only [hMap, hAn, hdn, hwf, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem arm64_madvise_dontneed_locked_unmap (m : Memory) (os : LinuxOsState)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hNotMap : m.allPerm (·.mapped) pgBase 4096 = false)
    (hCm : m.canMap pgBase 4096 = true)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMadvise arm64Abi
      { a0 := pgBase, a1 := 4096#64, a2 := MADV_DONTNEED_LOCKED, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os =
    SyscallResult.retVal m os (-ENOMEM) := by
  rw [arm64_madvise_det_base _ _ MADV_DONTNEED_LOCKED (by decide) (by decide) (by decide) hFrz hFloor]
  simp only [hNotMap, hCm, Bool.not_false, ↓reduceIte]

private theorem arm64_madvise_noop_ok (m : Memory) (os : LinuxOsState) (adv : BitVec 64)
    (hadv : (adv.truncate 32).signExtend 64 = adv)
    (hval : (BitVec.ult adv 5#64 || (!BitVec.ult adv 8#64 && BitVec.ult adv 26#64) ||
      (!BitVec.ult adv 100#64 && BitVec.ult adv 104#64)) = true)
    (hmod : (!(adv == MADV_DONTNEED || adv == MADV_DONTNEED_LOCKED) && adv != MADV_FREE &&
      adv != MADV_WIPEONFORK &&
      !(adv == MADV_NORMAL || adv == MADV_RANDOM || adv == MADV_SEQUENTIAL ||
        adv == MADV_WILLNEED || adv == MADV_DONTFORK || adv == MADV_DOFORK ||
        adv == MADV_HUGEPAGE || adv == MADV_NOHUGEPAGE || adv == MADV_DONTDUMP ||
        adv == MADV_DODUMP || adv == MADV_KEEPONFORK || adv == MADV_COLD ||
        adv == MADV_PAGEOUT)) = false)
    (hdn : (adv == MADV_DONTNEED || adv == MADV_DONTNEED_LOCKED) = false)
    (hfr : (adv == MADV_FREE) = false)
    (hwf : (adv == MADV_WIPEONFORK) = false)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMadvise arm64Abi
      { a0 := pgBase, a1 := 4096#64, a2 := adv, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os =
    SyscallResult.retVal m os 0#64 := by
  rw [arm64_madvise_det_base _ _ adv hadv hval hmod hFrz hFloor]
  simp only [hMap, hdn, hfr, hwf, Bool.not_true, Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem arm64_madviseRel_base (m : Memory) (os : LinuxOsState) (adv : BitVec 64)
    (hadv : (adv.truncate 32).signExtend 64 = adv)
    (hrel : (adv == MADV_MERGEABLE || adv == MADV_UNMERGEABLE || adv == MADV_POPULATE_READ ||
      adv == MADV_POPULATE_WRITE || adv == MADV_COLLAPSE) = true)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (post : SyscallResult → Prop)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMadviseRel arm64Abi
      { a0 := pgBase, a1 := 4096#64, a2 := adv, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os post ↔
    (if adv == MADV_MERGEABLE || adv == MADV_UNMERGEABLE then
       post (SyscallResult.retVal m os 0#64) ∨ post (SyscallResult.retVal m os (-EINVAL)) ∨
       post (SyscallResult.retVal m os (-ENOMEM)) ∨ post (SyscallResult.retVal m os (-EAGAIN)) ∨
       post (SyscallResult.retVal m os (-EINTR))
     else if adv == MADV_COLLAPSE then
       post (SyscallResult.retVal m os 0#64) ∨ post (SyscallResult.retVal m os (-EINVAL)) ∨
       post (SyscallResult.retVal m os (-ENOMEM)) ∨ post (SyscallResult.retVal m os (-EBUSY)) ∨
       post (SyscallResult.retVal m os (-EAGAIN))
     else if adv == MADV_POPULATE_READ then
       if !m.allPerm (·.r) pgBase 4096 then post (SyscallResult.retVal m os (-EINVAL))
       else if !m.allMetaReadable pgBase 4096 then post (SyscallResult.trap m os "madvise MADV_POPULATE_READ on lazy-free memory")
       else post (SyscallResult.retVal m os 0#64) ∨ post (SyscallResult.retVal m os (-ENOMEM)) ∨
            post (SyscallResult.retVal m os (-EINTR))
     else
       if !m.allPerm (·.w) pgBase 4096 then post (SyscallResult.retVal m os (-EINVAL))
       else if !m.allMetaReadable pgBase 4096 then post (SyscallResult.trap m os "madvise MADV_POPULATE_WRITE on lazy-free memory")
       else post (SyscallResult.retVal m os 0#64) ∨ post (SyscallResult.retVal m os (-ENOMEM)) ∨
            post (SyscallResult.retVal m os (-EINTR))) := by
  unfold AsmCore.execMadviseRel
  have hsz : pageAlignUp (4096#64).toNat = 4096 := by decide
  have hut : untaggedAddr pgBase = pgBase := by decide
  have hns : os.touchesUnfaultedStack m pgBase 4096 = false := by
    unfold LinuxOsState.touchesUnfaultedStack; simp [hFloor]
  simp only [hsz, hut, hadv, hns]
  have h2 : (pgBase.toNat % PAGE_SIZE != 0 || !decide ((4096#64).toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
      !decide (pgBase.toNat + 4096 < 2 ^ 64)) = false := by decide
  have h3 : ((4096#64).toNat == 0) = false := by decide
  have h4 : (!decide (pgBase.toNat + 4096 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = false := by decide
  simp only [hrel, h2, h3, h4, hFrz, hMap, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem arm64_madviseRel_merge (m : Memory) (os : LinuxOsState) (adv : BitVec 64)
    (hadv : (adv.truncate 32).signExtend 64 = adv)
    (hmu : (adv == MADV_MERGEABLE || adv == MADV_UNMERGEABLE) = true)
    (hrel : (adv == MADV_MERGEABLE || adv == MADV_UNMERGEABLE || adv == MADV_POPULATE_READ ||
      adv == MADV_POPULATE_WRITE || adv == MADV_COLLAPSE) = true)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true) (post : SyscallResult → Prop)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMadviseRel arm64Abi
      { a0 := pgBase, a1 := 4096#64, a2 := adv, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os post ↔
    (post (SyscallResult.retVal m os 0#64) ∨ post (SyscallResult.retVal m os (-EINVAL)) ∨
     post (SyscallResult.retVal m os (-ENOMEM)) ∨ post (SyscallResult.retVal m os (-EAGAIN)) ∨
     post (SyscallResult.retVal m os (-EINTR))) := by
  rw [arm64_madviseRel_base _ _ adv hadv hrel hFrz hMap _ hFloor]
  simp only [hmu, ↓reduceIte]

private theorem arm64_madviseRel_collapse (m : Memory) (os : LinuxOsState)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true) (post : SyscallResult → Prop)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMadviseRel arm64Abi
      { a0 := pgBase, a1 := 4096#64, a2 := MADV_COLLAPSE, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os post ↔
    (post (SyscallResult.retVal m os 0#64) ∨ post (SyscallResult.retVal m os (-EINVAL)) ∨
     post (SyscallResult.retVal m os (-ENOMEM)) ∨ post (SyscallResult.retVal m os (-EBUSY)) ∨
     post (SyscallResult.retVal m os (-EAGAIN))) := by
  rw [arm64_madviseRel_base _ _ MADV_COLLAPSE (by decide) (by decide) hFrz hMap _ hFloor]
  have hmu : (MADV_COLLAPSE == MADV_MERGEABLE || MADV_COLLAPSE == MADV_UNMERGEABLE) = false := by decide
  have hcol : (MADV_COLLAPSE == MADV_COLLAPSE) = true := by decide
  simp only [hmu, hcol, Bool.false_eq_true, ↓reduceIte]

private theorem arm64_madviseRel_pop_read_fault (m : Memory) (os : LinuxOsState)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (hNoR : m.allPerm (·.r) pgBase 4096 = false) (post : SyscallResult → Prop)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMadviseRel arm64Abi
      { a0 := pgBase, a1 := 4096#64, a2 := MADV_POPULATE_READ, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os post ↔
    post (SyscallResult.retVal m os (-EINVAL)) := by
  rw [arm64_madviseRel_base _ _ MADV_POPULATE_READ (by decide) (by decide) hFrz hMap _ hFloor]
  have h1 : (MADV_POPULATE_READ == MADV_MERGEABLE || MADV_POPULATE_READ == MADV_UNMERGEABLE) = false := by decide
  have h2 : (MADV_POPULATE_READ == MADV_COLLAPSE) = false := by decide
  have h3 : (MADV_POPULATE_READ == MADV_POPULATE_READ) = true := by decide
  simp only [h1, h2, h3, hNoR, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

private theorem arm64_madviseRel_pop_write_fault (m : Memory) (os : LinuxOsState)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (hNoW : m.allPerm (·.w) pgBase 4096 = false) (post : SyscallResult → Prop)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMadviseRel arm64Abi
      { a0 := pgBase, a1 := 4096#64, a2 := MADV_POPULATE_WRITE, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os post ↔
    post (SyscallResult.retVal m os (-EINVAL)) := by
  rw [arm64_madviseRel_base _ _ MADV_POPULATE_WRITE (by decide) (by decide) hFrz hMap _ hFloor]
  have h1 : (MADV_POPULATE_WRITE == MADV_MERGEABLE || MADV_POPULATE_WRITE == MADV_UNMERGEABLE) = false := by decide
  have h2 : (MADV_POPULATE_WRITE == MADV_COLLAPSE) = false := by decide
  have h3 : (MADV_POPULATE_WRITE == MADV_POPULATE_READ) = false := by decide
  simp only [h1, h2, h3, hNoW, Bool.not_false, Bool.false_eq_true, ↓reduceIte]

private theorem arm64_madviseRel_pop_read_ok (m : Memory) (os : LinuxOsState)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (hR : m.allPerm (·.r) pgBase 4096 = true)
    (hMr : m.allMetaReadable pgBase 4096 = true) (post : SyscallResult → Prop)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMadviseRel arm64Abi
      { a0 := pgBase, a1 := 4096#64, a2 := MADV_POPULATE_READ, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os post ↔
    (post (SyscallResult.retVal m os 0#64) ∨ post (SyscallResult.retVal m os (-ENOMEM)) ∨
     post (SyscallResult.retVal m os (-EINTR))) := by
  rw [arm64_madviseRel_base _ _ MADV_POPULATE_READ (by decide) (by decide) hFrz hMap _ hFloor]
  have h1 : (MADV_POPULATE_READ == MADV_MERGEABLE || MADV_POPULATE_READ == MADV_UNMERGEABLE) = false := by decide
  have h2 : (MADV_POPULATE_READ == MADV_COLLAPSE) = false := by decide
  have h3 : (MADV_POPULATE_READ == MADV_POPULATE_READ) = true := by decide
  simp only [h1, h2, h3, hR, hMr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem arm64_madviseRel_pop_write_ok (m : Memory) (os : LinuxOsState)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (hW : m.allPerm (·.w) pgBase 4096 = true)
    (hMr : m.allMetaReadable pgBase 4096 = true) (post : SyscallResult → Prop)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMadviseRel arm64Abi
      { a0 := pgBase, a1 := 4096#64, a2 := MADV_POPULATE_WRITE, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os post ↔
    (post (SyscallResult.retVal m os 0#64) ∨ post (SyscallResult.retVal m os (-ENOMEM)) ∨
     post (SyscallResult.retVal m os (-EINTR))) := by
  rw [arm64_madviseRel_base _ _ MADV_POPULATE_WRITE (by decide) (by decide) hFrz hMap _ hFloor]
  have h1 : (MADV_POPULATE_WRITE == MADV_MERGEABLE || MADV_POPULATE_WRITE == MADV_UNMERGEABLE) = false := by decide
  have h2 : (MADV_POPULATE_WRITE == MADV_COLLAPSE) = false := by decide
  have h3 : (MADV_POPULATE_WRITE == MADV_POPULATE_READ) = false := by decide
  simp only [h1, h2, h3, hW, hMr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem arm64_prctl_base (m : Memory) (os : LinuxOsState) (namePtr : BitVec 64)
    (hname : (namePtr == 0#64) = true ∨
      ∃ bs, readAnonVmaNameAux m namePtr ANON_VMA_NAME_MAX_LEN [] = .ok bs ∧
        bs.all isValidAnonVmaNameChar = true)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (post : SyscallResult → Prop) :
    AsmCore.execPrctlRel arm64Abi
      { a0 := PR_SET_VMA.zeroExtend 64, a1 := PR_SET_VMA_ANON_NAME, a2 := pgBase,
        a3 := 4096#64, a4 := namePtr, a5 := 0#64, sp := 0#64 } m os post ↔
    (let checkR :=
      if !m.allPerm (·.mapped) pgBase 4096 then
        if m.canMap pgBase 4096 then
          post (SyscallResult.retVal m os (-ENOMEM)) ∨ post (SyscallResult.retVal m os (-EINVAL))
        else post (SyscallResult.trap m os "prctl PR_SET_VMA_ANON_NAME on partially mapped range")
      else if !m.allAnon pgBase 4096 then
        post (SyscallResult.retVal m os (-EBADF)) ∨ post (SyscallResult.retVal m os (-EINVAL))
      else
        post (SyscallResult.retVal m os 0#64) ∨ post (SyscallResult.retVal m os (-EINVAL)) ∨
        post (SyscallResult.retVal m os (-ENOMEM)) ∨ post (SyscallResult.retVal m os (-EAGAIN))
     if namePtr == 0#64 then checkR else checkR ∨ post (SyscallResult.retVal m os (-ENOMEM))) := by
  unfold AsmCore.execPrctlRel
  have hsz : ((4096#64).toNat + (4096 - 1)) / 4096 * 4096 = 4096 := by decide
  simp only [hsz]
  have h1 : (BitVec.truncate 32 (PR_SET_VMA.zeroExtend 64) != PR_SET_VMA) = false := by decide
  have h2 : (PR_SET_VMA_ANON_NAME != PR_SET_VMA_ANON_NAME) = false := by decide
  have h4 : (pgBase.toNat % 4096 != 0 || !decide ((4096#64).toNat ≤ 2 ^ 64 - 4096) ||
      !decide (pgBase.toNat + 4096 < 2 ^ 64)) = false := by decide
  have h5 : ((4096#64).toNat == 0) = false := by decide
  have h6 : (!decide (pgBase.toNat + 4096 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = false := by decide
  simp only [h1, h2, h4, h5, h6, hFrz, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases hname with h0 | ⟨bs, hread, hok⟩
  · simp only [h0, ↓reduceIte]
  · cases hnz : (namePtr == 0#64) with
    | true => simp only [↓reduceIte]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, hread, hok, Bool.not_true]

private theorem arm64_prctl_ok (m : Memory) (os : LinuxOsState) (namePtr : BitVec 64)
    (hname : (namePtr == 0#64) = true ∨
      ∃ bs, readAnonVmaNameAux m namePtr ANON_VMA_NAME_MAX_LEN [] = .ok bs ∧
        bs.all isValidAnonVmaNameChar = true)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (hAn : m.allAnon pgBase 4096 = true) (post : SyscallResult → Prop) :
    AsmCore.execPrctlRel arm64Abi
      { a0 := PR_SET_VMA.zeroExtend 64, a1 := PR_SET_VMA_ANON_NAME, a2 := pgBase,
        a3 := 4096#64, a4 := namePtr, a5 := 0#64, sp := 0#64 } m os post ↔
    (post (SyscallResult.retVal m os 0#64) ∨ post (SyscallResult.retVal m os (-EINVAL)) ∨
     post (SyscallResult.retVal m os (-ENOMEM)) ∨ post (SyscallResult.retVal m os (-EAGAIN))) := by
  rw [arm64_prctl_base _ _ namePtr hname hFrz]
  simp only [hMap, hAn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases (namePtr == 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro (h | h)
      · exact h
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl
  · simp only [↓reduceIte]

private theorem arm64_prctl_unmap (m : Memory) (os : LinuxOsState)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hNotMap : m.allPerm (·.mapped) pgBase 4096 = false)
    (hCm : m.canMap pgBase 4096 = true) (post : SyscallResult → Prop) :
    AsmCore.execPrctlRel arm64Abi
      { a0 := PR_SET_VMA.zeroExtend 64, a1 := PR_SET_VMA_ANON_NAME, a2 := pgBase,
        a3 := 4096#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os post ↔
    (post (SyscallResult.retVal m os (-ENOMEM)) ∨ post (SyscallResult.retVal m os (-EINVAL))) := by
  rw [arm64_prctl_base _ _ 0#64 (Or.inl rfl) hFrz]
  simp only [hNotMap, hCm, Bool.not_false, beq_self_eq_true, ↓reduceIte]

private theorem arm64_prctl_nonanon (m : Memory) (os : LinuxOsState)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (hNotAn : m.allAnon pgBase 4096 = false) (post : SyscallResult → Prop) :
    AsmCore.execPrctlRel arm64Abi
      { a0 := PR_SET_VMA.zeroExtend 64, a1 := PR_SET_VMA_ANON_NAME, a2 := pgBase,
        a3 := 4096#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os post ↔
    (post (SyscallResult.retVal m os (-EBADF)) ∨ post (SyscallResult.retVal m os (-EINVAL))) := by
  rw [arm64_prctl_base _ _ 0#64 (Or.inl rfl) hFrz]
  simp only [hMap, hNotAn, Bool.not_true, Bool.not_false, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]

/-! ## 1. `Arm64.Syscall.standardTable` Count & Live Dispatch -/

theorem standardTable_length_and_nodup :
    Arm64.Syscall.standardTable.length = 64 ∧
    (Arm64.Syscall.standardTable.map Prod.fst).Nodup :=
  ⟨rfl, by decide +kernel⟩

theorem standard_contains_newfstatat_sched_yield_prctl_madvise :
    (Arm64.Syscall.standardTable.any (·.1 == SYS_NEWFSTATAT) = true) ∧
    (Arm64.Syscall.standardTable.any (·.1 == SYS_SCHED_YIELD) = true) ∧
    (Arm64.Syscall.standardTable.any (·.1 == SYS_PRCTL) = true) ∧
    (Arm64.Syscall.standardTable.any (·.1 == SYS_MADVISE) = true) := by
  decide +kernel

theorem standard_dispatches_sched_yield_madvise_prctl_newfstatat :
    let sYield := mkState Mem.empty { physMemAvail := 4096 } SYS_SCHED_YIELD
    let sMadv  := mkState (pageMem pgBase Perm.rw) {} SYS_MADVISE pgBase 4096#64 MADV_COLD
    let sPrctl := mkState (pageMem pgBase Perm.rw) {} SYS_PRCTL
      (PR_SET_VMA.zeroExtend 64) PR_SET_VMA_ANON_NAME pgBase 4096#64 0#64
    let fs := ({} : FsState).setFile "f" (some (.file [0x41#8]))
    let mStat := overlayRwBytes (overlayRwBytes Mem.empty strBase (cstr "f")) bufBase (List.replicate 128 0#8)
    let sStat := mkState mStat { fs := fs } SYS_NEWFSTATAT (AT_FDCWD_W32.signExtend 64) strBase bufBase 0#64
    Arm64.Syscall.standard sYield ((sYield.writeReg64 .x0 0#64).advancePC) ∧
    Arm64.Syscall.standard sMadv ((sMadv.writeReg64 .x0 0#64).advancePC) ∧
    Arm64.Syscall.standard sPrctl ((sPrctl.writeReg64 .x0 0#64).advancePC) ∧
    Arm64.Syscall.standard sStat (execNewfstatat sStat) := by
  intro sYield sMadv sPrctl fs mStat sStat
  have hfrz := pageMem_allPerm pgBase Perm.rw {} 0#8 (fun p => !p.frozen) rfl
  have hmap := pageMem_allPerm pgBase Perm.rw {} 0#8 (·.mapped) rfl
  have han := pageMem_allAnon pgBase Perm.rw false 0#8
  have hfMadv : Arm64.Syscall.standardTable.find? (·.1 == SYS_MADVISE) =
      some (SYS_MADVISE, liftRel AsmCore.execMadviseRel) := rfl
  refine ⟨(dispatch_iff (readReg64_x8_mkState ..) rfl).mpr rfl, ?_, ?_,
    (dispatch_iff (readReg64_x8_mkState ..) rfl).mpr rfl⟩
  · refine (dispatch_iff (readReg64_x8_mkState ..) hfMadv).mpr ?_
    unfold liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    unfold AsmCore.execMadviseRel
    have hnr : let adv := (MADV_COLD.truncate 32).signExtend 64
        (adv == MADV_MERGEABLE || adv == MADV_UNMERGEABLE || adv == MADV_POPULATE_READ ||
         adv == MADV_POPULATE_WRITE || adv == MADV_COLLAPSE) = false := by decide
    simp only [hnr, Bool.false_eq_true, ↓reduceIte]
    rw [arm64_madvise_noop_ok _ _ MADV_COLD (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hfrz hmap]
    exact retState_eq_applySyscallResult sMadv 0#64
  · refine (dispatch_iff (readReg64_x8_mkState ..) rfl).mpr ?_
    unfold liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    rw [arm64_prctl_ok _ _ 0#64 (Or.inl rfl) hfrz hmap han]
    exact Or.inl (retState_eq_applySyscallResult sPrctl 0#64)

/-! ## 2. `mmap` (`Arm64.execMmapRel`): `MAP_FIXED_NOREPLACE`, Advisory Flags, `PROT_READ`, Unmodeled Flags -/

theorem mmap_fixed_noreplace_unmapped_prot_none_and_rw :
    let os0 : LinuxOsState := { physMemAvail := 8192 }
    let sNone := mkState Mem.empty os0 SYS_MMAP pgBase 4096#64 MMAP_PROT_NONE
      MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE 0xffffffffffffffff#64 0#64
    let sRw := mkState Mem.empty os0 SYS_MMAP pgBase 4096#64 MMAP_PROT_RW
      MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE 0xffffffffffffffff#64 0#64
    (∃ s', execMmapRel sNone s' ∧ s'.readReg64 .x0 = pgBase ∧
      s'.mem.perm pgBase = some Perm.protNone ∧ s'.mem.read8 pgBase = 0#8 ∧
      s'.os.physMemAvail = 8192) ∧
    (∃ s', execMmapRel sRw s' ∧ s'.readReg64 .x0 = pgBase ∧
      s'.mem.perm pgBase = some Perm.rw ∧ s'.mem.read8 pgBase = 0#8 ∧
      s'.os.physMemAvail = 4096) := by
  intro os0 sNone sRw
  have hcm := empty_canMap pgBase 4096
  constructor
  · refine ⟨execMmapAt sNone pgBase 4096 MMAP_PROT_NONE, ?_, rfl, rfl, rfl, rfl⟩
    unfold execMmapRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    rw [arm64_mmap_noreplace _ _ _ _ _ (by decide) (by decide) (by decide)]
    simp only [hcm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  · refine ⟨execMmapAt sRw pgBase 4096 MMAP_PROT_RW, ?_, rfl, rfl, rfl, rfl⟩
    unfold execMmapRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    rw [arm64_mmap_noreplace _ _ _ _ _ (by decide) (by decide) (by decide)]
    simp only [hcm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl

theorem mmap_fixed_noreplace_overlap_eexist_and_precedence :
    let m := pageMem pgBase Perm.rw {} 0x5a#8
    let sNoRep := mkState m { physMemAvail := 8192 } SYS_MMAP pgBase 4096#64 MMAP_PROT_RW
      MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE 0xffffffffffffffff#64 0#64
    let sBoth := mkState m { physMemAvail := 8192 } SYS_MMAP pgBase 4096#64 MMAP_PROT_RW
      (MMAP_FLAGS_PRIVATE_ANON_FIXED ||| MAP_FIXED_NOREPLACE) 0xffffffffffffffff#64 0#64
    (∀ s', execMmapRel sNoRep s' ↔ s' = (sNoRep.writeReg64 .x0 (-EEXIST)).advancePC) ∧
    (∀ s', execMmapRel sBoth s' ↔ s' = (sBoth.writeReg64 .x0 (-EEXIST)).advancePC) := by
  intro m sNoRep sBoth
  have hncm : m.canMap pgBase 4096 = false :=
    allPerm_eq_false_of_zero m (fun p => !p.mapped) pgBase 4096 (by decide) (by rw [pageMem_perm_self]; rfl)
  constructor
  · intro s'
    unfold execMmapRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    rw [arm64_mmap_noreplace _ _ _ _ _ (by decide) (by decide) (by decide)]
    simp only [hncm, Bool.not_false, ↓reduceIte, retState_eq_applySyscallResult]; rfl
  · intro s'
    unfold execMmapRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    rw [arm64_mmap_noreplace _ _ _ _ _ (by decide) (by decide) (by decide)]
    simp only [hncm, Bool.not_false, ↓reduceIte, retState_eq_applySyscallResult]; rfl

theorem mmap_fixed_noreplace_below_min_addr_overlap_and_unmapped :
    let minPage : BitVec 64 := BitVec.ofNat 64 MMAP_MIN_ADDR
    let belowPage : BitVec 64 := minPage - 4096#64
    let mOv := pageMem minPage Perm.protNone {} 0#8
    let sOv := mkState mOv {} SYS_MMAP belowPage 8192#64 MMAP_PROT_NONE
      MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE 0xffffffffffffffff#64 0#64
    let sUnmapped := mkState Mem.empty {} SYS_MMAP belowPage 4096#64 MMAP_PROT_NONE
      MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE 0xffffffffffffffff#64 0#64
    (∀ s', execMmapRel sOv s' ↔
      s' = (sOv.writeReg64 .x0 (-EPERM)).advancePC ∨
      s' = (sOv.writeReg64 .x0 (-EACCES)).advancePC ∨
      s' = (sOv.writeReg64 .x0 (-EEXIST)).advancePC) ∧
    (∀ s', execMmapRel sUnmapped s' ↔
      s' = sUnmapped.setStatus (.Exception "unmodeled MAP_FIXED_NOREPLACE address below MMAP_MIN_ADDR")) := by
  intro minPage belowPage mOv sOv sUnmapped
  have hncm : mOv.canMap belowPage 8192 = false :=
    allPerm_eq_false_of_index mOv (fun p => !p.mapped) belowPage 8192 4096 (by decide) (by
      have haddr : belowPage + BitVec.ofNat 64 4096 = minPage := by decide
      rw [haddr, pageMem_perm_self]; rfl)
  have hcm_empty : (Mem.empty : Memory).canMap belowPage 4096 = true :=
    allPerm_eq_true_of_forall (Mem.empty : Memory) (fun p => !p.mapped) belowPage 4096 fun _ _ => rfl
  constructor
  · intro s'
    unfold execMmapRel AsmCore.execMmapRel
    rw [arm64Args_mkState, mem_mkState, os_mkState]
    have h1 : ((MMAP_PROT_NONE != MMAP_PROT_RW && MMAP_PROT_NONE != MMAP_PROT_NONE &&
        MMAP_PROT_NONE != MMAP_PROT_READ) ||
        !mmapFlagsSupported MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE || 0#64 != 0#64) = false := by decide
    have h2 : ((8192#64).toNat == 0) = false := by decide
    have h3 : (!decide ((8192#64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false := by decide
    have h4 : ((MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE &&& MAP_FIXED_NOREPLACE) != 0#64) = true := by decide
    have h5 : (belowPage.toNat % PAGE_SIZE != 0) = false := by decide
    have h6 : (!decide (belowPage.toNat + 8192 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = false := by decide
    have h7 : belowPage.toNat < MMAP_MIN_ADDR := by decide
    have hsz : pageAlignUp (8192#64).toNat = 8192 := by decide
    simp only [h1, h2, h3, h4, h5, hsz, h6, h7, hncm, Bool.false_eq_true, Bool.not_false,
      ↓reduceIte, retState_eq_applySyscallResult]; rfl
  · intro s'
    unfold execMmapRel AsmCore.execMmapRel
    rw [arm64Args_mkState, mem_mkState, os_mkState]
    have h1 : ((MMAP_PROT_NONE != MMAP_PROT_RW && MMAP_PROT_NONE != MMAP_PROT_NONE &&
        MMAP_PROT_NONE != MMAP_PROT_READ) ||
        !mmapFlagsSupported MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE || 0#64 != 0#64) = false := by decide
    have h2 : ((4096#64).toNat == 0) = false := by decide
    have h3 : (!decide ((4096#64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false := by decide
    have h4 : ((MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE &&& MAP_FIXED_NOREPLACE) != 0#64) = true := by decide
    have h5 : (belowPage.toNat % PAGE_SIZE != 0) = false := by decide
    have h6 : (!decide (belowPage.toNat + 4096 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = false := by decide
    have h7 : belowPage.toNat < MMAP_MIN_ADDR := by decide
    have hsz : pageAlignUp (4096#64).toNat = 4096 := by decide
    simp only [h1, h2, h3, h4, h5, hsz, h6, h7, hcm_empty, Bool.false_eq_true, Bool.not_true,
      ↓reduceIte]; rfl

theorem mmap_fixed_noreplace_errors_and_len_overflow :
    let sUnal := mkState Mem.empty {} SYS_MMAP (pgBase + 1#64) 4096#64 MMAP_PROT_RW
      MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE 0#64 0#64
    let sHigh := mkState Mem.empty {} SYS_MMAP (BitVec.ofNat 64 USER_VA_LIMIT) 4096#64 MMAP_PROT_RW
      MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE 0#64 0#64
    let sHighUnal := mkState Mem.empty {} SYS_MMAP 0x0000fffffffff001#64 0x2000#64 MMAP_PROT_RW
      MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE 0#64 0#64
    let sOvfl := mkState Mem.empty {} SYS_MMAP pgBase 0xffffffffffffffff#64 MMAP_PROT_RW
      MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    (∀ s', execMmapRel sUnal s' ↔ s' = (sUnal.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execMmapRel sHigh s' ↔ s' = (sHigh.writeReg64 .x0 (-ENOMEM)).advancePC) ∧
    (∀ s', execMmapRel sHighUnal s' ↔ s' = (sHighUnal.writeReg64 .x0 (-ENOMEM)).advancePC) ∧
    (∀ s', execMmapRel sOvfl s' ↔ s' = (sOvfl.writeReg64 .x0 (-ENOMEM)).advancePC) := by
  intro sUnal sHigh sHighUnal sOvfl
  refine ⟨fun s' => ?_, fun s' => ?_, fun s' => ?_, fun s' => ?_⟩
  · unfold execMmapRel; rw [arm64Args_mkState, mem_mkState, os_mkState]; rfl
  · unfold execMmapRel; rw [arm64Args_mkState, mem_mkState, os_mkState]; rfl
  · unfold execMmapRel; rw [arm64Args_mkState, mem_mkState, os_mkState]; rfl
  · unfold execMmapRel; rw [arm64Args_mkState, mem_mkState, os_mkState]; rfl

theorem mmap_advisory_flags_supported_and_succeed :
    let base := MMAP_FLAGS_PRIVATE_ANON
    let allAdv := base ||| MAP_NORESERVE ||| MAP_POPULATE ||| MAP_NONBLOCK |||
      MAP_DENYWRITE ||| MAP_EXECUTABLE ||| MAP_FIXED ||| MAP_STACK
    mmapFlagsSupported (base ||| MAP_NORESERVE) = true ∧
    mmapFlagsSupported (base ||| MAP_POPULATE) = true ∧
    mmapFlagsSupported (base ||| MAP_NONBLOCK) = true ∧
    mmapFlagsSupported (base ||| MAP_DENYWRITE) = true ∧
    mmapFlagsSupported (base ||| MAP_EXECUTABLE) = true ∧
    mmapFlagsSupported (base ||| MAP_FIXED ||| MAP_STACK) = true ∧
    mmapFlagsSupported allAdv = true ∧
    let s := mkState Mem.empty { physMemAvail := 8192 } SYS_MMAP pgBase 4096#64 MMAP_PROT_RW allAdv 0#64 0#64
    ∃ s', execMmapRel s s' ∧ s'.readReg64 .x0 = pgBase := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro s
  have hfrz : (Mem.empty : Memory).allPerm (fun p => !p.frozen) pgBase 4096 = true :=
    allPerm_eq_true_of_forall _ _ pgBase 4096 fun _ _ => rfl
  have hcm := countPerm_const (Mem.empty : Memory) (·.mapped) pgBase 4096 false fun _ _ => rfl
  have hcr := countPerm_const (Mem.empty : Memory) (· == some Perm.rw) pgBase 4096 false fun _ _ => rfl
  have hcd := countDataRw_const (Mem.empty : Memory) pgBase 4096 false fun _ _ => rfl
  refine ⟨execMmapAt s pgBase 4096 MMAP_PROT_RW (Mem.empty.unmapNonFrozen pgBase 4096) 0 0 0, ?_, rfl⟩
  unfold execMmapRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
  unfold AsmCore.execMmapRel
  have hsz : pageAlignUp (4096#64).toNat = 4096 := by decide
  simp only [hsz]
  have h1 : (MMAP_PROT_RW != MMAP_PROT_RW && MMAP_PROT_RW != MMAP_PROT_NONE &&
      MMAP_PROT_RW != MMAP_PROT_READ ||
      !mmapFlagsSupported (MMAP_FLAGS_PRIVATE_ANON ||| MAP_NORESERVE ||| MAP_POPULATE |||
        MAP_NONBLOCK ||| MAP_DENYWRITE ||| MAP_EXECUTABLE ||| MAP_FIXED ||| MAP_STACK) ||
      0#64 != 0#64) = false := by decide
  have h2 : ((4096#64).toNat == 0) = false := by decide
  have h3 : (!decide ((4096#64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false := by decide
  have h4 : (((MMAP_FLAGS_PRIVATE_ANON ||| MAP_NORESERVE ||| MAP_POPULATE ||| MAP_NONBLOCK |||
      MAP_DENYWRITE ||| MAP_EXECUTABLE ||| MAP_FIXED ||| MAP_STACK) &&& MAP_FIXED_NOREPLACE) != 0#64) = false := by decide
  have h5 : (((MMAP_FLAGS_PRIVATE_ANON ||| MAP_NORESERVE ||| MAP_POPULATE ||| MAP_NONBLOCK |||
      MAP_DENYWRITE ||| MAP_EXECUTABLE ||| MAP_FIXED ||| MAP_STACK) &&& MAP_FIXED) != 0#64) = true := by decide
  have h6 : (pgBase.toNat % PAGE_SIZE != 0 || decide (pgBase.toNat < MMAP_MIN_ADDR) ||
      !decide (pgBase.toNat + 4096 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = false := by decide
  simp only [h1, h2, h3, h4, h5, h6, hfrz, Mem.countRw, hcm, hcr, hcd,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl

theorem mmap_prot_read_maps_frozen_ro_without_data_or_phys_charge :
    let os0 : LinuxOsState := { physMemAvail := 1234, totalVm := 4096, dataVm := 4096 }
    let s := mkState Mem.empty os0 SYS_MMAP pgBase 4096#64 MMAP_PROT_READ
      MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE 0xffffffffffffffff#64 0#64
    ∃ s', execMmapRel s s' ∧
      s'.readReg64 .x0 = pgBase ∧
      s'.mem.perm pgBase = some Perm.ro ∧
      (s'.mem.perm pgBase).frozen = true ∧
      s'.mem.read8 pgBase = 0#8 ∧
      s'.os.totalVm = 8192 ∧
      s'.os.dataVm = 4096 ∧
      s'.os.physMemAvail = 1234 := by
  intro os0 s
  have hcm := empty_canMap pgBase 4096
  refine ⟨execMmapAt s pgBase 4096 MMAP_PROT_READ, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold execMmapRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
  rw [arm64_mmap_noreplace _ _ _ _ _ (by decide) (by decide) (by decide)]
  simp only [hcm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl

theorem mmap_unmodeled_flags_fail_closed :
    let fHugetlb := MMAP_FLAGS_PRIVATE_ANON ||| 0x40000#64
    let fLocked  := MMAP_FLAGS_PRIVATE_ANON ||| 0x2000#64
    let fShared  := 0x1#64 ||| MAP_ANONYMOUS
    mmapFlagsSupported fHugetlb = false ∧
    mmapFlagsSupported fLocked = false ∧
    mmapFlagsSupported fShared = false ∧
    (∀ flags ∈ [fHugetlb, fLocked, fShared],
      let s := mkState Mem.empty {} SYS_MMAP pgBase 4096#64 MMAP_PROT_RW flags 0#64 0#64
      ∀ s', execMmapRel s s' → ∃ msg, s'.status = .Exception msg) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro flags hmem s s' hrel
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;>
  · unfold execMmapRel at hrel; rw [arm64Args_mkState, mem_mkState, os_mkState] at hrel
    rw [hrel]; exact ⟨_, rfl⟩

/-! ## 3. `mprotect` (`Arm64.execMprotect`): `PROT_READ` Idempotence, Freeze, & Fail-Closed Traps -/

theorem mprotect_prot_read_idempotent_on_ro :
    let s := mkState (pageMem pgBase Perm.ro {} 0x33#8) { totalVm := 4096, dataVm := 0 }
      SYS_MPROTECT pgBase 4096#64 MMAP_PROT_READ
    execMprotect s = (s.writeReg64 .x0 0#64).advancePC := by
  intro s
  have hro := pageMem_allPerm pgBase Perm.ro {} 0x33#8 (· == some Perm.ro) rfl
  have hmap := pageMem_allPerm pgBase Perm.ro {} 0x33#8 (·.mapped) rfl
  dsimp only [s]
  rw [execMprotect_mkState_protRead, arm64_mprotect_ro _ _ hro hmap]
  exact (retState_eq_applySyscallResult _ 0#64).symm

theorem mprotect_prot_read_freezes_rw_and_prot_none :
    let sRw := mkState (pageMem pgBase Perm.rw {} 0x42#8) { totalVm := 4096, dataVm := 4096 }
      SYS_MPROTECT pgBase 4096#64 MMAP_PROT_READ
    let sNone := mkState (pageMem pgBase Perm.protNone {} 0x19#8) { totalVm := 4096, dataVm := 0 }
      SYS_MPROTECT pgBase 4096#64 MMAP_PROT_READ
    let rRw := execMprotect sRw
    let rNone := execMprotect sNone
    rRw.readReg64 .x0 = 0#64 ∧ rRw.mem.perm pgBase = some Perm.ro ∧
      rRw.mem.read8 pgBase = 0x42#8 ∧ rRw.os.dataVm = 0 ∧
    rNone.readReg64 .x0 = 0#64 ∧ rNone.mem.perm pgBase = some Perm.ro ∧
      rNone.mem.read8 pgBase = 0x19#8 ∧ rNone.os.dataVm = 0 := by
  intro sRw sNone rRw rNone
  have hRwNotRo : (pageMem pgBase Perm.rw {} 0x42#8).allPerm (· == some Perm.ro) pgBase 4096 = false :=
    allPerm_eq_false_of_zero _ _ pgBase 4096 (by decide) (by rw [pageMem_perm_self]; rfl)
  have hRwNotCm : (pageMem pgBase Perm.rw {} 0x42#8).canMap pgBase 4096 = false :=
    allPerm_eq_false_of_zero _ _ pgBase 4096 (by decide) (by rw [pageMem_perm_self]; rfl)
  have hRwMap := pageMem_allPerm pgBase Perm.rw {} 0x42#8 (·.mapped) rfl
  have hRwFrz := pageMem_allPerm pgBase Perm.rw {} 0x42#8 (fun p => !p.frozen) rfl
  have hRwMr := pageMem_allMetaReadable pgBase Perm.rw 0x42#8
  have hRwData : (pageMem pgBase Perm.rw {} 0x42#8).countDataRw (fun _ => false) pgBase 4096 = 4096 :=
    countDataRw_const _ pgBase 4096 true fun i hi => by
      rw [pageMem_perm_in pgBase Perm.rw {} 0x42#8 i hi]; rfl
  have hNoneNotRo : (pageMem pgBase Perm.protNone {} 0x19#8).allPerm (· == some Perm.ro) pgBase 4096 = false :=
    allPerm_eq_false_of_zero _ _ pgBase 4096 (by decide) (by rw [pageMem_perm_self]; rfl)
  have hNoneNotCm : (pageMem pgBase Perm.protNone {} 0x19#8).canMap pgBase 4096 = false :=
    allPerm_eq_false_of_zero _ _ pgBase 4096 (by decide) (by rw [pageMem_perm_self]; rfl)
  have hNoneMap := pageMem_allPerm pgBase Perm.protNone {} 0x19#8 (·.mapped) rfl
  have hNoneFrz := pageMem_allPerm pgBase Perm.protNone {} 0x19#8 (fun p => !p.frozen) rfl
  have hNoneMr := pageMem_allMetaReadable pgBase Perm.protNone 0x19#8
  have hNoneData : (pageMem pgBase Perm.protNone {} 0x19#8).countDataRw (fun _ => false) pgBase 4096 = 0 :=
    countDataRw_const _ pgBase 4096 false fun i hi => by
      rw [pageMem_perm_in pgBase Perm.protNone {} 0x19#8 i hi]; rfl
  have hrRw : rRw = applySyscallResult sRw
      (SyscallResult.retVal ((pageMem pgBase Perm.rw {} 0x42#8).setPermNonFrozen pgBase 4096 Perm.ro)
        ({ totalVm := 4096, dataVm := 0 }) 0#64) := by
    dsimp only [rRw, sRw]
    rw [execMprotect_mkState_protRead, arm64_mprotect_freeze _ _ hRwNotRo hRwNotCm hRwMap hRwFrz hRwMr]
    have his : ({ totalVm := 4096, dataVm := 4096 } : LinuxOsState).isStackByte = fun _ => false := rfl
    rw [his, hRwData]; rfl
  have hrNone : rNone = applySyscallResult sNone
      (SyscallResult.retVal ((pageMem pgBase Perm.protNone {} 0x19#8).setPermNonFrozen pgBase 4096 Perm.ro)
        ({ totalVm := 4096, dataVm := 0 }) 0#64) := by
    dsimp only [rNone, sNone]
    rw [execMprotect_mkState_protRead, arm64_mprotect_freeze _ _ hNoneNotRo hNoneNotCm hNoneMap hNoneFrz hNoneMr]
    have his : ({ totalVm := 4096, dataVm := 0 } : LinuxOsState).isStackByte = fun _ => false := rfl
    rw [his, hNoneData]; rfl
  rw [hrRw, hrNone]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mprotect_prot_read_fails_closed_on_lazyfree_and_rx :
    let mLazy := pageMem pgBase Perm.rw { lazyFree := true, anon := true } 0xaa#8
    let mRx := pageMem pgBase Perm.rx {} 0x00#8
    let sLazy := mkState mLazy {} SYS_MPROTECT pgBase 4096#64 MMAP_PROT_READ
    let sRx := mkState mRx {} SYS_MPROTECT pgBase 4096#64 MMAP_PROT_READ
    (execMprotect sLazy).status = .Exception "mprotect PROT_READ on lazy-free memory" ∧
    (execMprotect sRx).status = .Exception "mprotect on frozen memory" := by
  intro mLazy mRx sLazy sRx
  have hd := sub_self_lt_pageSize pgBase
  have hLNotRo : mLazy.allPerm (· == some Perm.ro) pgBase 4096 = false :=
    allPerm_eq_false_of_zero _ _ pgBase 4096 (by decide) (by rw [pageMem_perm_self]; rfl)
  have hLNotCm : mLazy.canMap pgBase 4096 = false :=
    allPerm_eq_false_of_zero _ _ pgBase 4096 (by decide) (by rw [pageMem_perm_self]; rfl)
  have hLMap : mLazy.allPerm (·.mapped) pgBase 4096 = true :=
    pageMem_allPerm pgBase Perm.rw { lazyFree := true, anon := true } 0xaa#8 (·.mapped) rfl
  have hLFrz : mLazy.allPerm (fun p => !p.frozen) pgBase 4096 = true :=
    pageMem_allPerm pgBase Perm.rw { lazyFree := true, anon := true } 0xaa#8 (fun p => !p.frozen) rfl
  have hLMr : mLazy.allMetaReadable pgBase 4096 = false :=
    allMetaReadable_eq_false_of_zero _ pgBase 4096 (by decide) (by
      simp only [mLazy, Mem.metaReadable, pageMem, hd, ↓reduceIte, VmMeta.readable]; rfl)
  have hRNotRo : mRx.allPerm (· == some Perm.ro) pgBase 4096 = false :=
    allPerm_eq_false_of_zero _ _ pgBase 4096 (by decide) (by rw [pageMem_perm_self]; rfl)
  have hRNotCm : mRx.canMap pgBase 4096 = false :=
    allPerm_eq_false_of_zero _ _ pgBase 4096 (by decide) (by rw [pageMem_perm_self]; rfl)
  have hRMap : mRx.allPerm (·.mapped) pgBase 4096 = true :=
    pageMem_allPerm pgBase Perm.rx {} 0x00#8 (·.mapped) rfl
  have hRNotFrz : mRx.allPerm (fun p => !p.frozen) pgBase 4096 = false :=
    allPerm_eq_false_of_zero _ _ pgBase 4096 (by decide) (by rw [pageMem_perm_self]; rfl)
  constructor
  · dsimp only [sLazy]
    rw [execMprotect_mkState_protRead, arm64_mprotect_lazy_trap _ _ hLNotRo hLNotCm hLMap hLFrz hLMr]; rfl
  · dsimp only [sRx]
    rw [execMprotect_mkState_protRead, arm64_mprotect_frozen_trap _ _ hRNotRo hRNotCm hRMap hRNotFrz]; rfl

/-! ## 4. `madvise` (`Arm64.execMadvise` & `Arm64.execMadviseRel`) -/

theorem madvise_dontneed_locked_zeroes_clears_lazyfree_and_unmapped_enomem :
    let mLazy := pageMem pgBase Perm.rw { lazyFree := true, anon := true } 0x77#8
    let sHit := mkState mLazy {} SYS_MADVISE pgBase 4096#64 MADV_DONTNEED_LOCKED
    let sUnmap := mkState Mem.empty {} SYS_MADVISE pgBase 4096#64 MADV_DONTNEED_LOCKED
    let rHit := execMadvise sHit
    rHit.readReg64 .x0 = 0#64 ∧ rHit.mem.read8 pgBase = 0#8 ∧ rHit.mem.isLazyFree pgBase = false ∧
    execMadvise sUnmap = (sUnmap.writeReg64 .x0 (-ENOMEM)).advancePC := by
  intro mLazy sHit sUnmap rHit
  have hFrz : mLazy.allPerm (fun p => !p.frozen) pgBase 4096 = true :=
    pageMem_allPerm pgBase Perm.rw { lazyFree := true, anon := true } 0x77#8 (fun p => !p.frozen) rfl
  have hMap : mLazy.allPerm (·.mapped) pgBase 4096 = true :=
    pageMem_allPerm pgBase Perm.rw { lazyFree := true, anon := true } 0x77#8 (·.mapped) rfl
  have hAn : mLazy.allAnon pgBase 4096 = true := pageMem_allAnon pgBase Perm.rw true 0x77#8
  have hrHit : rHit = applySyscallResult sHit (SyscallResult.retVal (mLazy.zeroNonFrozen pgBase 4096) {} 0#64) := by
    dsimp only [rHit, sHit]
    rw [execMadvise_mkState, arm64_madvise_dontneed_locked_ok _ _ hFrz hMap hAn]
  have hEFrz : (Mem.empty : Memory).allPerm (fun p => !p.frozen) pgBase 4096 = true :=
    allPerm_eq_true_of_forall _ _ pgBase 4096 fun _ _ => rfl
  have hENotMap : (Mem.empty : Memory).allPerm (·.mapped) pgBase 4096 = false :=
    allPerm_eq_false_of_zero _ _ pgBase 4096 (by decide) rfl
  have hECm := empty_canMap pgBase 4096
  refine ⟨by rw [hrHit]; rfl, by rw [hrHit]; rfl, by rw [hrHit]; rfl, ?_⟩
  dsimp only [sUnmap]
  rw [execMadvise_mkState, arm64_madvise_dontneed_locked_unmap _ _ hEFrz hENotMap hECm]
  exact (retState_eq_applySyscallResult _ (-ENOMEM)).symm

theorem madvise_noop_hints_unchanged :
    ∀ adv ∈ [MADV_DONTFORK, MADV_DOFORK, MADV_COLD, MADV_PAGEOUT],
      let s := mkState (pageMem pgBase Perm.rw {} 0x55#8) {} SYS_MADVISE pgBase 4096#64 adv
      execMadvise s = (s.writeReg64 .x0 0#64).advancePC := by
  intro adv hmem s
  have hFrz := pageMem_allPerm pgBase Perm.rw {} 0x55#8 (fun p => !p.frozen) rfl
  have hMap := pageMem_allPerm pgBase Perm.rw {} 0x55#8 (·.mapped) rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;>
  · dsimp only [s]
    rw [execMadvise_mkState,
      arm64_madvise_noop_ok _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hFrz hMap]
    exact (retState_eq_applySyscallResult _ 0#64).symm

theorem madvise_rel_mergeable_unmergeable :
    let mAnon := pageMem pgBase Perm.rw { lazyFree := false, anon := true } 0#8
    let mFile := pageMem pgBase Perm.rw { lazyFree := false, anon := false } 0#8
    (∀ adv ∈ [MADV_MERGEABLE, MADV_UNMERGEABLE],
      let sA := mkState mAnon {} SYS_MADVISE pgBase 4096#64 adv
      ∀ ret ∈ [0#64, -EINVAL, -ENOMEM, -EAGAIN, -EINTR],
        execMadviseRel sA ((sA.writeReg64 .x0 ret).advancePC)) ∧
    (∀ adv ∈ [MADV_MERGEABLE, MADV_UNMERGEABLE],
      let sF := mkState mFile {} SYS_MADVISE pgBase 4096#64 adv
      ∀ ret ∈ [0#64, -EINVAL, -ENOMEM, -EAGAIN, -EINTR],
        execMadviseRel sF ((sF.writeReg64 .x0 ret).advancePC)) := by
  intro mAnon mFile
  have hAFrz : mAnon.allPerm (fun p => !p.frozen) pgBase 4096 = true :=
    pageMem_allPerm pgBase Perm.rw { lazyFree := false, anon := true } 0#8 (fun p => !p.frozen) rfl
  have hAMap : mAnon.allPerm (·.mapped) pgBase 4096 = true :=
    pageMem_allPerm pgBase Perm.rw { lazyFree := false, anon := true } 0#8 (·.mapped) rfl
  have hFFrz : mFile.allPerm (fun p => !p.frozen) pgBase 4096 = true :=
    pageMem_allPerm pgBase Perm.rw { lazyFree := false, anon := false } 0#8 (fun p => !p.frozen) rfl
  have hFMap : mFile.allPerm (·.mapped) pgBase 4096 = true :=
    pageMem_allPerm pgBase Perm.rw { lazyFree := false, anon := false } 0#8 (·.mapped) rfl
  constructor
  · intro adv hmem sA ret hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem hr
    rcases hmem with rfl | rfl <;>
    · unfold execMadviseRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
      rw [arm64_madviseRel_merge _ _ _ (by decide) (by decide) (by decide) hAFrz hAMap]
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (retState_eq_applySyscallResult sA 0#64)
      · exact Or.inr (Or.inl (retState_eq_applySyscallResult sA (-EINVAL)))
      · exact Or.inr (Or.inr (Or.inl (retState_eq_applySyscallResult sA (-ENOMEM))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (retState_eq_applySyscallResult sA (-EAGAIN)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (retState_eq_applySyscallResult sA (-EINTR)))))
  · intro adv hmem sF ret hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem hr
    rcases hmem with rfl | rfl <;>
    · unfold execMadviseRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
      rw [arm64_madviseRel_merge _ _ _ (by decide) (by decide) (by decide) hFFrz hFMap]
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (retState_eq_applySyscallResult sF 0#64)
      · exact Or.inr (Or.inl (retState_eq_applySyscallResult sF (-EINVAL)))
      · exact Or.inr (Or.inr (Or.inl (retState_eq_applySyscallResult sF (-ENOMEM))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (retState_eq_applySyscallResult sF (-EAGAIN)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (retState_eq_applySyscallResult sF (-EINTR)))))

theorem madvise_rel_collapse_admits_all_five :
    let s := mkState (pageMem pgBase Perm.rw) {} SYS_MADVISE pgBase 4096#64 MADV_COLLAPSE
    ∀ ret ∈ [0#64, -EINVAL, -ENOMEM, -EBUSY, -EAGAIN],
      execMadviseRel s ((s.writeReg64 .x0 ret).advancePC) := by
  intro s ret hmem
  have hFrz := pageMem_allPerm pgBase Perm.rw {} 0#8 (fun p => !p.frozen) rfl
  have hMap := pageMem_allPerm pgBase Perm.rw {} 0#8 (·.mapped) rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  unfold execMadviseRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
  rw [arm64_madviseRel_collapse _ _ hFrz hMap]
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (retState_eq_applySyscallResult s 0#64)
  · exact Or.inr (Or.inl (retState_eq_applySyscallResult s (-EINVAL)))
  · exact Or.inr (Or.inr (Or.inl (retState_eq_applySyscallResult s (-ENOMEM))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (retState_eq_applySyscallResult s (-EBUSY)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (retState_eq_applySyscallResult s (-EAGAIN)))))

theorem madvise_rel_populate_read_write_and_guard_fail_closed :
    let mNone := pageMem pgBase Perm.protNone
    let mRw := pageMem pgBase Perm.rw
    (∀ adv ∈ [MADV_POPULATE_READ, MADV_POPULATE_WRITE],
      let sN := mkState mNone {} SYS_MADVISE pgBase 4096#64 adv
      ∀ s', execMadviseRel sN s' ↔ s' = (sN.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ adv ∈ [MADV_POPULATE_READ, MADV_POPULATE_WRITE],
      let sR := mkState mRw {} SYS_MADVISE pgBase 4096#64 adv
      ∀ ret ∈ [0#64, -ENOMEM, -EINTR],
        execMadviseRel sR ((sR.writeReg64 .x0 ret).advancePC)) ∧
    (∀ adv ∈ [MADV_GUARD_INSTALL, MADV_GUARD_REMOVE],
      let sG := mkState mRw {} SYS_MADVISE pgBase 4096#64 adv
      (execMadvise sG).status = .Exception "unmodeled madvise advice" ∧
      ∀ s', execMadviseRel sG s' → s'.status = .Exception "unmodeled madvise advice") := by
  intro mNone mRw
  have hNFrz : mNone.allPerm (fun p => !p.frozen) pgBase 4096 = true :=
    pageMem_allPerm pgBase Perm.protNone {} 0#8 (fun p => !p.frozen) rfl
  have hNMap : mNone.allPerm (·.mapped) pgBase 4096 = true :=
    pageMem_allPerm pgBase Perm.protNone {} 0#8 (·.mapped) rfl
  have hNNoR : mNone.allPerm (·.r) pgBase 4096 = false :=
    allPerm_eq_false_of_zero _ _ pgBase 4096 (by decide) (by rw [pageMem_perm_self]; rfl)
  have hNNoW : mNone.allPerm (·.w) pgBase 4096 = false :=
    allPerm_eq_false_of_zero _ _ pgBase 4096 (by decide) (by rw [pageMem_perm_self]; rfl)
  have hRFrz : mRw.allPerm (fun p => !p.frozen) pgBase 4096 = true :=
    pageMem_allPerm pgBase Perm.rw {} 0#8 (fun p => !p.frozen) rfl
  have hRMap : mRw.allPerm (·.mapped) pgBase 4096 = true :=
    pageMem_allPerm pgBase Perm.rw {} 0#8 (·.mapped) rfl
  have hRR : mRw.allPerm (·.r) pgBase 4096 = true := pageMem_allPerm pgBase Perm.rw {} 0#8 (·.r) rfl
  have hRW : mRw.allPerm (·.w) pgBase 4096 = true := pageMem_allPerm pgBase Perm.rw {} 0#8 (·.w) rfl
  have hRMr : mRw.allMetaReadable pgBase 4096 = true := pageMem_allMetaReadable pgBase Perm.rw 0#8
  refine ⟨?_, ?_, ?_⟩
  · intro adv hmem sN s'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · unfold execMadviseRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
      rw [arm64_madviseRel_pop_read_fault _ _ hNFrz hNMap hNNoR, retState_eq_applySyscallResult]; rfl
    · unfold execMadviseRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
      rw [arm64_madviseRel_pop_write_fault _ _ hNFrz hNMap hNNoW, retState_eq_applySyscallResult]; rfl
  · intro adv hmem sR ret hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem hr
    rcases hmem with rfl | rfl
    · unfold execMadviseRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
      rw [arm64_madviseRel_pop_read_ok _ _ hRFrz hRMap hRR hRMr]
      rcases hr with rfl | rfl | rfl
      · exact Or.inl (retState_eq_applySyscallResult sR 0#64)
      · exact Or.inr (Or.inl (retState_eq_applySyscallResult sR (-ENOMEM)))
      · exact Or.inr (Or.inr (retState_eq_applySyscallResult sR (-EINTR)))
    · unfold execMadviseRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
      rw [arm64_madviseRel_pop_write_ok _ _ hRFrz hRMap hRW hRMr]
      rcases hr with rfl | rfl | rfl
      · exact Or.inl (retState_eq_applySyscallResult sR 0#64)
      · exact Or.inr (Or.inl (retState_eq_applySyscallResult sR (-ENOMEM)))
      · exact Or.inr (Or.inr (retState_eq_applySyscallResult sR (-EINTR)))
  · intro adv hmem sG
    have htrap : ∀ (a : BitVec 64), (a.truncate 32).signExtend 64 = a →
        (BitVec.ult a 5#64 || (!BitVec.ult a 8#64 && BitVec.ult a 26#64) ||
         (!BitVec.ult a 100#64 && BitVec.ult a 104#64)) = true →
        (!(a == MADV_DONTNEED || a == MADV_DONTNEED_LOCKED) && a != MADV_FREE &&
         a != MADV_WIPEONFORK &&
         !(a == MADV_NORMAL || a == MADV_RANDOM || a == MADV_SEQUENTIAL ||
           a == MADV_WILLNEED || a == MADV_DONTFORK || a == MADV_DOFORK ||
           a == MADV_HUGEPAGE || a == MADV_NOHUGEPAGE || a == MADV_DONTDUMP ||
           a == MADV_DODUMP || a == MADV_KEEPONFORK || a == MADV_COLD ||
           a == MADV_PAGEOUT)) = true →
        ∀ (m : Memory) (os : LinuxOsState),
          AsmCore.execMadvise arm64Abi
            { a0 := pgBase, a1 := 4096#64, a2 := a, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os =
          SyscallResult.trap m os "unmodeled madvise advice" := by
      intro a hadv hval hunm m os
      unfold AsmCore.execMadvise
      simp only [hadv, hval, hunm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · have ht := htrap MADV_GUARD_INSTALL (by decide) (by decide) (by decide) mRw {}
      refine ⟨?_, fun s' hrel => ?_⟩
      · unfold execMadvise liftHandler; rw [arm64Args_mkState, mem_mkState, os_mkState, ht]; rfl
      · unfold execMadviseRel liftRel at hrel; rw [arm64Args_mkState, mem_mkState, os_mkState] at hrel
        unfold AsmCore.execMadviseRel at hrel
        have hnr : let adv := (MADV_GUARD_INSTALL.truncate 32).signExtend 64
            (adv == MADV_MERGEABLE || adv == MADV_UNMERGEABLE || adv == MADV_POPULATE_READ ||
             adv == MADV_POPULATE_WRITE || adv == MADV_COLLAPSE) = false := by decide
        simp only [hnr, Bool.false_eq_true, ↓reduceIte, ht] at hrel
        rw [hrel]; rfl
    · have ht := htrap MADV_GUARD_REMOVE (by decide) (by decide) (by decide) mRw {}
      refine ⟨?_, fun s' hrel => ?_⟩
      · unfold execMadvise liftHandler; rw [arm64Args_mkState, mem_mkState, os_mkState, ht]; rfl
      · unfold execMadviseRel liftRel at hrel; rw [arm64Args_mkState, mem_mkState, os_mkState] at hrel
        unfold AsmCore.execMadviseRel at hrel
        have hnr : let adv := (MADV_GUARD_REMOVE.truncate 32).signExtend 64
            (adv == MADV_MERGEABLE || adv == MADV_UNMERGEABLE || adv == MADV_POPULATE_READ ||
             adv == MADV_POPULATE_WRITE || adv == MADV_COLLAPSE) = false := by decide
        simp only [hnr, Bool.false_eq_true, ↓reduceIte, ht] at hrel
        rw [hrel]; rfl

/-! ## 5. `prctl` (`PR_SET_VMA_ANON_NAME`), `sched_yield`, & `newfstatat` -/

theorem prctl_set_vma_anon_name_valid_and_null :
    let m := overlayRwBytes (pageMem pgBase Perm.rw) strBase (cstr "heap_buf")
    let sValid := mkState m {} SYS_PRCTL (PR_SET_VMA.zeroExtend 64) PR_SET_VMA_ANON_NAME pgBase 4096#64 strBase
    let sNull  := mkState m {} SYS_PRCTL (PR_SET_VMA.zeroExtend 64) PR_SET_VMA_ANON_NAME pgBase 4096#64 0#64
    execPrctlRel sValid ((sValid.writeReg64 .x0 0#64).advancePC) ∧
    execPrctlRel sValid ((sValid.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    execPrctlRel sNull ((sNull.writeReg64 .x0 0#64).advancePC) ∧
    execPrctlRel sNull ((sNull.writeReg64 .x0 (-EINVAL)).advancePC) := by
  intro m sValid sNull
  have hcell : ∀ i, i < 4096 →
      m.cells (pgBase + BitVec.ofNat 64 i) = some (some (Perm.rw, {}), 0#8) := fun i hi => by
    have hni : ¬ ((pgBase + BitVec.ofNat 64 i) - strBase).toNat < (cstr "heap_buf").toArray.size := by
      change ¬ ((0x20000#64 + BitVec.ofNat 64 i) - 0x40000#64).toNat < 9; bv_omega
    have hin := sub_add_lt_pageSize pgBase i hi
    simp only [m, overlayRwBytes, hni, ↓reduceDIte, pageMem, hin, ↓reduceIte]
  have hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true :=
    allPerm_eq_true_of_forall _ _ pgBase 4096 fun i hi => by simp only [Mem.perm, hcell i hi]; rfl
  have hMap : m.allPerm (·.mapped) pgBase 4096 = true :=
    allPerm_eq_true_of_forall _ _ pgBase 4096 fun i hi => by simp only [Mem.perm, hcell i hi]; rfl
  have hAn : m.allAnon pgBase 4096 = true :=
    allAnon_eq_true_of_forall _ pgBase 4096 fun i hi => by simp only [Mem.isAnon, hcell i hi]
  have hRead : readAnonVmaNameAux m strBase ANON_VMA_NAME_MAX_LEN [] =
      .ok (cstr "heap_buf").dropLast := by decide +kernel
  have hOk : (cstr "heap_buf").dropLast.all isValidAnonVmaNameChar = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold execPrctlRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    rw [arm64_prctl_ok _ _ strBase (Or.inr ⟨_, hRead, hOk⟩) hFrz hMap hAn]
    exact Or.inl (retState_eq_applySyscallResult sValid 0#64)
  · unfold execPrctlRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    rw [arm64_prctl_ok _ _ strBase (Or.inr ⟨_, hRead, hOk⟩) hFrz hMap hAn]
    exact Or.inr (Or.inl (retState_eq_applySyscallResult sValid (-EINVAL)))
  · unfold execPrctlRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    rw [arm64_prctl_ok _ _ 0#64 (Or.inl rfl) hFrz hMap hAn]
    exact Or.inl (retState_eq_applySyscallResult sNull 0#64)
  · unfold execPrctlRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    rw [arm64_prctl_ok _ _ 0#64 (Or.inl rfl) hFrz hMap hAn]
    exact Or.inr (Or.inl (retState_eq_applySyscallResult sNull (-EINVAL)))

theorem prctl_set_vma_anon_name_invalid_chars_too_long_unaligned_subopt_trap :
    let mBrk := overlayRwBytes (pageMem pgBase Perm.rw) strBase (cstr "a[b")
    let mNl  := overlayRwBytes (pageMem pgBase Perm.rw) strBase (cstr "a\nb")
    let m80  : Memory := ⟨fun a =>
      if (a - strBase).toNat < 80 then some (some (Perm.rw, {}), 0x61#8) else (pageMem pgBase Perm.rw).cells a⟩
    let sBrk := mkState mBrk {} SYS_PRCTL (PR_SET_VMA.zeroExtend 64) PR_SET_VMA_ANON_NAME pgBase 4096#64 strBase
    let sNl  := mkState mNl  {} SYS_PRCTL (PR_SET_VMA.zeroExtend 64) PR_SET_VMA_ANON_NAME pgBase 4096#64 strBase
    let s80  := mkState m80  {} SYS_PRCTL (PR_SET_VMA.zeroExtend 64) PR_SET_VMA_ANON_NAME pgBase 4096#64 strBase
    let sUnal := mkState (pageMem pgBase Perm.rw) {} SYS_PRCTL (PR_SET_VMA.zeroExtend 64) PR_SET_VMA_ANON_NAME (pgBase + 1#64) 4096#64 0#64
    let sSub  := mkState (pageMem pgBase Perm.rw) {} SYS_PRCTL (PR_SET_VMA.zeroExtend 64) 1#64 pgBase 4096#64 0#64
    let sOpt  := mkState (pageMem pgBase Perm.rw) {} SYS_PRCTL 15#64 0#64 0#64 0#64 0#64
    (∀ s', execPrctlRel sBrk s' ↔
      s' = (sBrk.writeReg64 .x0 (-EINVAL)).advancePC ∨
      s' = (sBrk.writeReg64 .x0 (-ENOMEM)).advancePC) ∧
    (∀ s', execPrctlRel sNl  s' ↔
      s' = (sNl.writeReg64 .x0 (-EINVAL)).advancePC ∨
      s' = (sNl.writeReg64 .x0 (-ENOMEM)).advancePC) ∧
    (∀ s', execPrctlRel s80  s' ↔
      s' = (s80.writeReg64 .x0 (-EINVAL)).advancePC ∨
      s' = (s80.writeReg64 .x0 (-ENOMEM)).advancePC) ∧
    (∀ s', execPrctlRel sUnal s' ↔ s' = (sUnal.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execPrctlRel sSub s' ↔ s' = (sSub.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execPrctlRel sOpt s' → s'.status = .Exception "unmodeled prctl option") := by
  intro mBrk mNl m80 sBrk sNl s80 sUnal sSub sOpt
  have hBrk : readAnonVmaNameAux mBrk strBase ANON_VMA_NAME_MAX_LEN [] = .ok [0x61#8, 0x5b#8, 0x62#8] := by
    decide +kernel
  have hNl : readAnonVmaNameAux mNl strBase ANON_VMA_NAME_MAX_LEN [] = .ok [0x61#8, 0x0a#8, 0x62#8] := by
    decide +kernel
  have h80 : readAnonVmaNameAux m80 strBase ANON_VMA_NAME_MAX_LEN [] = .errno EINVAL :=
    readAnonVmaNameAux_const_nonzero strBase 80 0x61#8 (by decide) m80 (fun i hi => by
      have hd : ((strBase + BitVec.ofNat 64 i) - strBase).toNat < 80 := by bv_omega
      simp only [m80, hd, ↓reduceIte]) []
  have h1 : (BitVec.truncate 32 (PR_SET_VMA.zeroExtend 64) != PR_SET_VMA) = false := by decide
  have h2 : (PR_SET_VMA_ANON_NAME != PR_SET_VMA_ANON_NAME) = false := by decide
  have hnz : (strBase == 0#64) = false := by decide
  refine ⟨fun s' => ?_, fun s' => ?_, fun s' => ?_, fun s' => ?_, fun s' => ?_, fun s' h => ?_⟩
  · unfold execPrctlRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    unfold AsmCore.execPrctlRel
    simp only [h1, h2, hnz, hBrk, Bool.false_eq_true, ↓reduceIte]
    have hbad : ([0x61#8, 0x5b#8, 0x62#8].all isValidAnonVmaNameChar) = false := by decide
    simp only [hbad, Bool.not_false, ↓reduceIte, retState_eq_applySyscallResult]; rfl
  · unfold execPrctlRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    unfold AsmCore.execPrctlRel
    simp only [h1, h2, hnz, hNl, Bool.false_eq_true, ↓reduceIte]
    have hbad : ([0x61#8, 0x0a#8, 0x62#8].all isValidAnonVmaNameChar) = false := by decide
    simp only [hbad, Bool.not_false, ↓reduceIte, retState_eq_applySyscallResult]; rfl
  · unfold execPrctlRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    unfold AsmCore.execPrctlRel
    simp only [h1, h2, hnz, h80, Bool.false_eq_true, ↓reduceIte, retState_eq_applySyscallResult]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · unfold execPrctlRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    unfold AsmCore.execPrctlRel
    have h0 : (0#64 == 0#64) = true := by decide
    have hu : ((pgBase + 1#64).toNat % 4096 != 0 || !decide ((4096#64).toNat ≤ 2 ^ 64 - 4096) ||
        !decide ((pgBase + 1#64).toNat + ((4096#64).toNat + (4096 - 1)) / 4096 * 4096 < 2 ^ 64)) = true := by decide
    simp only [h1, h2, h0, hu, Bool.false_eq_true, ↓reduceIte, retState_eq_applySyscallResult]; rfl
  · unfold execPrctlRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    unfold AsmCore.execPrctlRel
    have hsub : (1#64 != PR_SET_VMA_ANON_NAME) = true := by decide
    simp only [h1, hsub, Bool.false_eq_true, ↓reduceIte, retState_eq_applySyscallResult]; rfl
  · unfold execPrctlRel liftRel at h; rw [arm64Args_mkState, mem_mkState, os_mkState] at h
    unfold AsmCore.execPrctlRel at h
    have hopt : (BitVec.truncate 32 15#64 != PR_SET_VMA) = true := by decide
    simp only [hopt, ↓reduceIte] at h
    rw [h]; rfl

theorem prctl_set_vma_anon_name_unreadable_unmapped_nonanon :
    let sEfault := mkState (pageMem pgBase Perm.rw) {} SYS_PRCTL (PR_SET_VMA.zeroExtend 64)
      PR_SET_VMA_ANON_NAME pgBase 4096#64 strBase
    let sUnmap := mkState Mem.empty {} SYS_PRCTL (PR_SET_VMA.zeroExtend 64)
      PR_SET_VMA_ANON_NAME pgBase 4096#64 0#64
    let mFile := pageMem pgBase Perm.rw { lazyFree := false, anon := false } 0#8
    let sNonAnon := mkState mFile {} SYS_PRCTL (PR_SET_VMA.zeroExtend 64)
      PR_SET_VMA_ANON_NAME pgBase 4096#64 0#64
    (∀ s', execPrctlRel sEfault s' ↔
      s' = (sEfault.writeReg64 .x0 (-EFAULT)).advancePC ∨
      s' = (sEfault.writeReg64 .x0 (-EINVAL)).advancePC ∨
      s' = (sEfault.writeReg64 .x0 (-ENOMEM)).advancePC) ∧
    (∀ s', execPrctlRel sUnmap s' ↔
      s' = (sUnmap.writeReg64 .x0 (-ENOMEM)).advancePC ∨
      s' = (sUnmap.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execPrctlRel sNonAnon s' ↔
      s' = (sNonAnon.writeReg64 .x0 (-EBADF)).advancePC ∨
      s' = (sNonAnon.writeReg64 .x0 (-EINVAL)).advancePC) := by
  intro sEfault sUnmap mFile sNonAnon
  have hd := sub_self_lt_pageSize pgBase
  have hReadEf : readAnonVmaNameAux (pageMem pgBase Perm.rw) strBase ANON_VMA_NAME_MAX_LEN [] =
      .errno EFAULT := by decide +kernel
  have hEFrz : (Mem.empty : Memory).allPerm (fun p => !p.frozen) pgBase 4096 = true :=
    allPerm_eq_true_of_forall _ _ pgBase 4096 fun _ _ => rfl
  have hENotMap : (Mem.empty : Memory).allPerm (·.mapped) pgBase 4096 = false :=
    allPerm_eq_false_of_zero _ _ pgBase 4096 (by decide) rfl
  have hECm := empty_canMap pgBase 4096
  have hFFrz : mFile.allPerm (fun p => !p.frozen) pgBase 4096 = true :=
    pageMem_allPerm pgBase Perm.rw { lazyFree := false, anon := false } 0#8 (fun p => !p.frozen) rfl
  have hFMap : mFile.allPerm (·.mapped) pgBase 4096 = true :=
    pageMem_allPerm pgBase Perm.rw { lazyFree := false, anon := false } 0#8 (·.mapped) rfl
  have hFNotAn : mFile.allAnon pgBase 4096 = false :=
    allAnon_eq_false_of_zero _ pgBase 4096 (by decide) (by
      simp only [mFile, Mem.isAnon, pageMem, hd, ↓reduceIte])
  have h1 : (BitVec.truncate 32 (PR_SET_VMA.zeroExtend 64) != PR_SET_VMA) = false := by decide
  have h2 : (PR_SET_VMA_ANON_NAME != PR_SET_VMA_ANON_NAME) = false := by decide
  have hnz : (strBase == 0#64) = false := by decide
  refine ⟨fun s' => ?_, fun s' => ?_, fun s' => ?_⟩
  · unfold execPrctlRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    unfold AsmCore.execPrctlRel
    simp only [h1, h2, hnz, hReadEf, Bool.false_eq_true, ↓reduceIte, retState_eq_applySyscallResult]; rfl
  · unfold execPrctlRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    rw [arm64_prctl_unmap _ _ hEFrz hENotMap hECm]
    simp only [retState_eq_applySyscallResult]; rfl
  · unfold execPrctlRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
    rw [arm64_prctl_nonanon _ _ hFFrz hFMap hFNotAn]
    simp only [retState_eq_applySyscallResult]; rfl

theorem sched_yield_returns_zero_unchanged (s : State) :
    execSchedYield s = (s.writeReg64 .x0 0#64).advancePC := rfl

theorem newfstatat_stats_file_via_at_fdcwd_128B :
    let payload : List (BitVec 8) := [0x61#8, 0x62#8, 0x63#8, 0x64#8, 0x65#8]
    let fs := ({} : FsState).setFile "hello.txt" (some (.file payload))
    let m0 := overlayRwBytes (pageMem bufBase Perm.rw) strBase (cstr "hello.txt")
    let s := mkState m0 { fs := fs } SYS_NEWFSTATAT (AT_FDCWD_W32.signExtend 64) strBase bufBase 0#64
    let s' := execNewfstatat s
    (s'.readReg64 .x0 == 0#64 &&
     s'.mem.read64 (bufBase + 48#64) == 5#64 &&
     s'.mem.read32 (bufBase + 16#64) == 0x81a4#32 &&
     s'.mem.read32 (bufBase + 56#64) == 4096#32) = true ∧
    (s'.mem.readBytes bufBase 128).length = 128 := by
  intro payload fs m0 s s'
  refine ⟨by decide +kernel, readBytes_length s'.mem bufBase 128⟩

/-- Mm-#4: `prctl(PR_SET_VMA, PR_SET_VMA_ANON_NAME)` does NOT call `untagged_addr` on `addr`:
    passing a TBI-tagged `addr` (`(0x5a << 56) | pgBase`) traps as exceeding user VA space rather
    than untagging to the mapped low page `pgBase`. -/
theorem prctl_set_vma_anon_name_tbi_tagged_addr_traps :
    let taggedAddr : BitVec 64 := (0x5a#64 <<< 56) ||| pgBase
    let sTag := mkState (pageMem pgBase Perm.rw) {} SYS_PRCTL (PR_SET_VMA.zeroExtend 64)
      PR_SET_VMA_ANON_NAME taggedAddr 4096#64 0#64
    ∀ s', execPrctlRel sTag s' ↔
      s' = sTag.setStatus (.Exception "prctl PR_SET_VMA_ANON_NAME range exceeds user VA space") := by
  intro taggedAddr sTag s'
  unfold execPrctlRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
  unfold AsmCore.execPrctlRel
  have h1 : (BitVec.truncate 32 (PR_SET_VMA.zeroExtend 64) != PR_SET_VMA) = false := by decide
  have h2 : (PR_SET_VMA_ANON_NAME != PR_SET_VMA_ANON_NAME) = false := by decide
  have h0 : (0#64 == 0#64) = true := by decide
  have hsz : ((4096#64).toNat + (4096 - 1)) / 4096 * 4096 = 4096 := by decide
  have h4 : (taggedAddr.toNat % 4096 != 0 || !decide ((4096#64).toNat ≤ 2 ^ 64 - 4096) ||
      !decide (taggedAddr.toNat + 4096 < 2 ^ 64)) = false := by decide
  have h5 : ((4096#64).toNat == 0) = false := by decide
  have h6 : (!decide (taggedAddr.toNat + 4096 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = true := by decide
  simp only [h1, h2, h0, hsz, h4, h5, h6, Bool.false_eq_true, ↓reduceIte]; rfl

/-- Mm-#1: `madvise(addr, len, MADV_MERGEABLE)` permits `-EAGAIN`. -/
theorem madvise_mergeable_permits_eagain :
    let s := mkState (pageMem pgBase Perm.rw) {} SYS_MADVISE pgBase 4096#64 MADV_MERGEABLE
    execMadviseRel s ((s.writeReg64 .x0 (-EAGAIN)).advancePC) := by
  intro s
  have hFrz := pageMem_allPerm pgBase Perm.rw {} 0#8 (fun p => !p.frozen) rfl
  have hMap := pageMem_allPerm pgBase Perm.rw {} 0#8 (·.mapped) rfl
  unfold execMadviseRel liftRel; rw [arm64Args_mkState, mem_mkState, os_mkState]
  rw [arm64_madviseRel_merge _ _ _ (by decide) (by decide) (by decide) hFrz hMap]
  exact Or.inr (Or.inr (Or.inr (Or.inl (retState_eq_applySyscallResult s (-EAGAIN)))))

end Arm64.Testing.Regression.ExpandedMmAndPrctl
