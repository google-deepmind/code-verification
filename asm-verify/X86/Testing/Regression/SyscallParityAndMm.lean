/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import X86.Trusted.Syscalls
import X86.Trusted.Linux.Effects

/-!
# Linux x86-64 Syscall Parity & Expanded Virtual-Memory Regression Tests

Kernel-checked regressions covering:
1. Structural parity between `X86.Syscall.standardTable` (`69` entries) and the shared 64-entry
   `AsmCore.Syscall.standardTable X86.x86StandardNrs` (matching `Arm64.Syscall.standardTable`),
   exact per-family table lengths across all 10 families, and duplicate-free syscall numbers.
2. Live `X86.Syscall.standard` dispatch across newly unified families:
   - `eventfd2` (`290`), `epoll_create1` (`291`), and `epoll_ctl` (`233`) decoding the packed
     12-byte x86-64 `struct epoll_event` (`data` at `+4`);
   - `socket` (`41`, `AF_INET`, `SOCK_STREAM`) returning `fd ≥ 3`;
   - `umask` (`95`), `mkdirat` (`258`), `statx` (`332`), `sched_yield` (`24`), and `prctl` (`157`,
     `PR_SET_VMA_ANON_NAME`);
   - `mmap` (`9`) with `MAP_FIXED_NOREPLACE` (unmapped success + `-EEXIST` overlap) and `PROT_READ`
     (`Perm.ro`);
   - `mprotect` (`10`) with `PROT_READ` freeze (`Perm.rw → Perm.ro`);
   - `madvise` (`28`) with `MADV_DONTNEED_LOCKED` (`24`), `MADV_COLLAPSE` (`25`),
     `MADV_POPULATE_READ` (`22`), and fail-closed `MADV_GUARD_INSTALL` (`102`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace X86.Testing.Regression.SyscallParityAndMm

open AsmCore X86

/-! ## Helpers & Symbolic Memory Lemmas -/

private abbrev pgBase  : BitVec 64 := 0x20000#64
private abbrev strBase : BitVec 64 := 0x40000#64
private abbrev bufBase : BitVec 64 := 0x50000#64
private abbrev retRip  : BitVec 64 := 0x401002#64

private def mkX86State (mem : Memory) (os : LinuxOsState := { physMemAvail := 65536 })
    (nr rdi rsi rdx r10 r8 r9 : BitVec 64 := 0#64) : State :=
  let s0 : State := { rip := 0x401000#64, mem := mem, status := .Running, os := os }
  ((((((((s0.writeReg64 .rax nr).writeReg64 .rdi rdi).writeReg64 .rsi rsi).writeReg64
    .rdx rdx).writeReg64 .r10 r10).writeReg64 .r8 r8).writeReg64 .r9 r9).writeReg64 .rcx retRip)

private def retState (s : State) (ret : BitVec 64) : State :=
  (s.writeReg64 .rax ret).setRip (s.readReg64 .rcx)

private theorem retState_eq_applySyscallResult (s : State) (hst : s.status = .Running) (v : BitVec 64) :
    retState s v = applySyscallResult s (SyscallResult.retVal s.mem s.os v) := by
  cases s; cases hst; rfl

private theorem x86Args_mkX86State (mem : Memory) (os : LinuxOsState)
    (nr rdi rsi rdx r10 r8 r9 : BitVec 64) :
    x86Args (mkX86State mem os nr rdi rsi rdx r10 r8 r9) =
      { a0 := rdi, a1 := rsi, a2 := rdx, a3 := r10, a4 := r8, a5 := r9, sp := 0#64 } := rfl

private theorem mem_mkX86State (mem : Memory) (os : LinuxOsState)
    (nr rdi rsi rdx r10 r8 r9 : BitVec 64) :
    (mkX86State mem os nr rdi rsi rdx r10 r8 r9).mem = mem := rfl

private theorem os_mkX86State (mem : Memory) (os : LinuxOsState)
    (nr rdi rsi rdx r10 r8 r9 : BitVec 64) :
    (mkX86State mem os nr rdi rsi rdx r10 r8 r9).os = os := rfl

private theorem readReg64_rax_mkX86State (mem : Memory) (os : LinuxOsState)
    (nr rdi rsi rdx r10 r8 r9 : BitVec 64) :
    (mkX86State mem os nr rdi rsi rdx r10 r8 r9).readReg64 .rax = nr := rfl

private theorem dispatch_iff {table : List (BitVec 64 × Syscall.SyscallRel)} {s s' : State}
    {nr : BitVec 64} {h : Syscall.SyscallRel}
    (hnr : s.readReg64 .rax = nr) (hf : table.find? (·.1 == nr) = some (nr, h)) :
    Syscall.dispatch table s s' ↔ h s s' := by
  unfold Syscall.dispatch; rw [hnr, hf]

private def fsWithStdio : FsState :=
  let fs : FsState := {}
  let fs := fs.setFd 0#64 (some { accMode := .rdonly, kind := .stdio })
  let fs := fs.setFd 1#64 (some { accMode := .wronly, kind := .stdio })
  fs.setFd 2#64 (some { accMode := .wronly, kind := .stdio })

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

private theorem allPerm_eq_false_of_offset {V : Type} (m : Mem V) (p : Option Perm → Bool)
    (base : BitVec 64) (n i : Nat) (hi : i < n)
    (hf : p (m.perm (base + BitVec.ofNat 64 i)) = false) :
    m.allPerm p base n = false := by
  induction i generalizing base n with
  | zero =>
    have h0 : p (m.perm base) = false := by simpa using hf
    exact allPerm_eq_false_of_zero m p base n (by omega) h0
  | succ k ih =>
    cases n with
    | zero => omega
    | succ m' =>
      simp only [Mem.allPerm, Bool.and_eq_false_iff]
      right
      refine ih (base + 1#64) m' (by omega) ?_
      have ha : base + 1#64 + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (k + 1) := by bv_omega
      rwa [ha]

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
    | none =>
      rw [hp] at h0; simp only [Option.w] at h0; subst h0; simp
    | some p =>
      rw [hp] at h0; simp only [Option.w] at h0; subst h0
      cases hw : p.w <;> simp [hw] <;> omega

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

/-! ## 1. Structural ARM64 ↔ x86-64 Syscall Table Parity & No-Duplicate Keys -/

theorem x86_standardTable_and_shared_parity :
    X86.Syscall.standardTable.length = 69 ∧
    (AsmCore.Syscall.standardTable X86.x86StandardNrs).length = 64 ∧
    X86.Syscall.stdioTable.length = 6 ∧
    X86.Syscall.fileIoOnlyTable.length = 29 ∧
    X86.Syscall.pollTable.length = 2 ∧
    X86.Syscall.eventpollTable.length = 4 ∧
    X86.Syscall.allocTable.length = 6 ∧
    X86.Syscall.signalsTable.length = 5 ∧
    X86.Syscall.timeTable.length = 1 ∧
    X86.Syscall.randomTable.length = 1 ∧
    X86.Syscall.miscTable.length = 8 ∧
    X86.Syscall.netTable.length = 7 := by
  decide +kernel

theorem x86_standardTable_keys_nodup :
    (X86.Syscall.standardTable.map Prod.fst).Nodup := by
  decide +kernel

/-! ## 2. Live x86-64 `X86.Syscall.standard` Dispatch: Eventpoll (12-Byte Packed), Socket, FS, Misc -/

theorem x86_standard_eventfd2_epoll_create1_epoll_ctl_packed12 :
    let s0 := mkX86State Mem.empty { fs := fsWithStdio } __NR_eventfd2 7#64 0#64
    let s1 := liftHandler AsmCore.execEventfd2 s0
    let s1' := mkX86State Mem.empty s1.os __NR_epoll_create1 (EPOLL_CLOEXEC.zeroExtend 64)
    let s2 := liftHandler AsmCore.execEpollCreate1 s1'
    let packedEv : List (BitVec 8) := leBytes32 EPOLLIN ++ leBytes64 0x0123456789abcdef#64
    let mEv := overlayRwBytes Mem.empty bufBase packedEv
    let s2' := mkX86State mEv s2.os __NR_epoll_ctl 4#64 (EPOLL_CTL_ADD.zeroExtend 64) 3#64 bufBase
    let s3 := liftHandler AsmCore.execEpollCtl s2'
    X86.Syscall.standard s0 s1 ∧
    s1.readReg64 .rax = 3#64 ∧
    X86.Syscall.standard s1' s2 ∧
    s2.readReg64 .rax = 4#64 ∧
    X86.Syscall.standard s2' s3 ∧
    s3.readReg64 .rax = 0#64 ∧
    (match s3.os.fs.fds 4#64 with
     | some desc =>
       match desc.kind with
       | .epoll ep =>
         ep.find? 3#64 == some { events := EPOLLIN ||| EPOLLERR ||| EPOLLHUP, data := 0x0123456789abcdef#64 }
       | _ => false
     | none => false) = true := by
  intro s0 s1 s1' s2 packedEv mEv s2' s3
  refine ⟨(dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr rfl, by decide +kernel,
    (dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr rfl, by decide +kernel,
    (dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr rfl, by decide +kernel,
    by decide +kernel⟩

theorem x86_standard_socket_returns_fd_ge_3 :
    let s := mkX86State Mem.empty { fs := fsWithStdio } __NR_socket
      (AF_INET.zeroExtend 64) (SOCK_STREAM.zeroExtend 64) 0#64
    let s' := liftHandler AsmCore.execSocket s
    X86.Syscall.standard s s' ∧ (s'.readReg64 .rax).toNat ≥ 3 :=
  ⟨(dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr rfl, by decide +kernel⟩

theorem x86_standard_umask_mkdirat_statx_sched_yield :
    let sUm := mkX86State Mem.empty { fs := {} } __NR_umask 0o027#64
    let rUm := liftHandler AsmCore.execUmask sUm
    let mDir := overlayRwBytes Mem.empty strBase (cstr "sub")
    let sMk := mkX86State mDir rUm.os __NR_mkdirat (AT_FDCWD_W32.signExtend 64) strBase 0o755#64
    let rMk := liftHandler AsmCore.execMkdirat sMk
    let mSx := overlayRwBytes mDir bufBase (List.replicate 256 0#8)
    let sSx := mkX86State mSx rMk.os __NR_statx (AT_FDCWD_W32.signExtend 64) strBase 0#64
      (STATX_BASIC_STATS.zeroExtend 64) bufBase
    let rSx := liftHandler AsmCore.execStatx sSx
    let sYd := mkX86State Mem.empty {} __NR_sched_yield
    X86.Syscall.standard sUm rUm ∧ rUm.os.fs.umask = 0o027#16 ∧
    X86.Syscall.standard sMk rMk ∧ rMk.readReg64 .rax = 0#64 ∧
    X86.Syscall.standard sSx rSx ∧ rSx.readReg64 .rax = 0#64 ∧
      rSx.mem.read32 bufBase = STATX_BASIC_STATS ∧
    X86.Syscall.standard sYd (retState sYd 0#64) :=
  ⟨(dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr rfl, by decide +kernel,
   (dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr rfl, by decide +kernel,
   (dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr rfl, by decide +kernel,
   by decide +kernel,
   (dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr rfl⟩

/-! ## 3. Live x86-64 `X86.Syscall.standard` Dispatch: `prctl`, `mmap`, `mprotect`, `madvise` -/

private theorem execPrctlRel_x86_null_ok (m : Memory) (os : LinuxOsState) (post : SyscallResult → Prop)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (hAn  : m.allAnon pgBase 4096 = true) :
    AsmCore.execPrctlRel x86Abi
      { a0 := PR_SET_VMA.zeroExtend 64, a1 := PR_SET_VMA_ANON_NAME, a2 := pgBase,
        a3 := 4096#64, a4 := 0#64, a5 := 0#64, sp := 0#64 } m os post ↔
    (post (SyscallResult.retVal m os 0#64) ∨
     post (SyscallResult.retVal m os (-EINVAL)) ∨
     post (SyscallResult.retVal m os (-ENOMEM)) ∨
     post (SyscallResult.retVal m os (-EAGAIN))) := by
  unfold AsmCore.execPrctlRel
  have hsz : ((4096#64).toNat + (4096 - 1)) / 4096 * 4096 = 4096 := by decide
  simp only [hsz]
  have h1 : (BitVec.truncate 32 (PR_SET_VMA.zeroExtend 64) != PR_SET_VMA) = false := by decide
  have h2 : (PR_SET_VMA_ANON_NAME != PR_SET_VMA_ANON_NAME) = false := by decide
  have h3 : (0#64 == 0#64) = true := by decide
  have h4 : (pgBase.toNat % 4096 != 0 || !decide ((4096#64).toNat ≤ 2 ^ 64 - 4096) ||
      !decide (pgBase.toNat + 4096 < 2 ^ 64)) = false := by decide
  have h5 : ((4096#64).toNat == 0) = false := by decide
  have h6 : (!decide (pgBase.toNat + 4096 ≤ x86Abi.userVaLimit.toNat)) = false := by decide
  simp only [h1, h2, h3, h4, h5, h6, hFrz, hMap, hAn,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem x86_standard_prctl_anon_name :
    let s := mkX86State (pageMem pgBase Perm.rw) {} __NR_prctl
      (PR_SET_VMA.zeroExtend 64) PR_SET_VMA_ANON_NAME pgBase 4096#64 0#64
    X86.Syscall.standard s (retState s 0#64) ∧
    X86.Syscall.standard s (retState s (-EINVAL)) := by
  intro s
  have hFrz := pageMem_allPerm pgBase Perm.rw {} 0#8 (fun p => !p.frozen) rfl
  have hMap := pageMem_allPerm pgBase Perm.rw {} 0#8 (·.mapped) rfl
  have hAn := pageMem_allAnon pgBase Perm.rw false 0#8
  constructor
  · refine (dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr ?_
    unfold liftRel; rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
    rw [execPrctlRel_x86_null_ok _ _ _ hFrz hMap hAn]
    exact Or.inl (retState_eq_applySyscallResult s rfl _)
  · refine (dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr ?_
    unfold liftRel; rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
    rw [execPrctlRel_x86_null_ok _ _ _ hFrz hMap hAn]
    exact Or.inr (Or.inl (retState_eq_applySyscallResult s rfl _))

private theorem execMmapRel_x86_noreplace (m : Memory) (os : LinuxOsState) (prot : BitVec 64)
    (hprot : (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE && prot != MMAP_PROT_READ) = false)
    (post : SyscallResult → Prop) :
    AsmCore.execMmapRel x86Abi
      { a0 := pgBase, a1 := 4096#64, a2 := prot,
        a3 := MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE, a4 := 0xffffffffffffffff#64, a5 := 0#64, sp := 0#64 }
      m os post ↔
    (if !m.canMap pgBase 4096 then post (SyscallResult.retVal m os (-EEXIST))
     else post (AsmCore.execMmapAt m os pgBase 4096 prot)) := by
  unfold AsmCore.execMmapRel
  have hsz : pageAlignUp (4096#64).toNat = 4096 := by decide
  simp only [hsz]
  have h1 : (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE && prot != MMAP_PROT_READ ||
      !mmapFlagsSupported MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE || 0#64 != 0#64) = false := by
    rw [hprot]; decide
  have h2 : ((4096#64).toNat == 0) = false := by decide
  have h3 : (!decide ((4096#64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false := by decide
  have h4 : ((MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE &&& MAP_FIXED_NOREPLACE) != 0#64) = true := by decide
  have h5 : (pgBase.toNat % PAGE_SIZE != 0) = false := by decide
  have h6 : ¬ (pgBase.toNat < MMAP_MIN_ADDR) := by decide
  have h7 : (!decide (pgBase.toNat + 4096 ≤ x86Abi.userVaLimit.toNat)) = false := by decide
  simp only [h1, h2, h3, h4, h5, h6, h7, Bool.false_eq_true, ↓reduceIte]

theorem x86_standard_mmap_noreplace_and_prot_read :
    let sOk := mkX86State Mem.empty { physMemAvail := 8192 } __NR_mmap pgBase 4096#64
      MMAP_PROT_READ MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE 0xffffffffffffffff#64 0#64
    let sExist := mkX86State (pageMem pgBase Perm.rw) { physMemAvail := 8192 } __NR_mmap pgBase 4096#64
      MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE 0xffffffffffffffff#64 0#64
    (∃ s', X86.Syscall.standard sOk s' ∧ s'.readReg64 .rax = pgBase ∧
      s'.mem.perm pgBase = some Perm.ro ∧ s'.os.physMemAvail = 8192) ∧
    (∀ s', X86.Syscall.standard sExist s' ↔ s' = retState sExist (-EEXIST)) := by
  intro sOk sExist
  have hcm := empty_canMap pgBase 4096
  have hncm : (pageMem pgBase Perm.rw).canMap pgBase 4096 = false :=
    allPerm_eq_false_of_zero _ _ pgBase 4096 (by decide) (by rw [pageMem_perm_self]; rfl)
  constructor
  · refine ⟨execMmapAt sOk pgBase 4096 MMAP_PROT_READ, ?_, rfl, rfl, rfl⟩
    refine (dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr ?_
    unfold liftRel; rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
    rw [execMmapRel_x86_noreplace _ _ _ (by decide)]
    simp only [hcm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
  · intro s'
    refine (dispatch_iff (readReg64_rax_mkX86State ..) rfl).trans ?_
    unfold liftRel; rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
    rw [execMmapRel_x86_noreplace _ _ _ (by decide)]
    simp only [hncm, Bool.not_false, ↓reduceIte]; rfl

/-- `MAP_FIXED_NOREPLACE` errno precedence on x86-64 (`mm/mmap.c` `__get_unmapped_area`):
    a misaligned address whose range exceeds `X86_USER_VA_LIMIT` (`0x7ffffffff001`, `len = 0x2000`)
    returns `-ENOMEM` before page-alignment returns `-EINVAL`, whereas an in-range misaligned
    address (`pgBase + 1`, `len = 4096`) returns `-EINVAL`. -/
theorem x86_standard_mmap_noreplace_errno_order :
    let sHighUnal := mkX86State Mem.empty { physMemAvail := 8192 } __NR_mmap 0x7ffffffff001#64 0x2000#64
      MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE 0xffffffffffffffff#64 0#64
    let sInRangeUnal := mkX86State Mem.empty { physMemAvail := 8192 } __NR_mmap (pgBase + 1#64) 4096#64
      MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE 0xffffffffffffffff#64 0#64
    (∀ s', X86.Syscall.standard sHighUnal s' ↔ s' = retState sHighUnal (-ENOMEM)) ∧
    (∀ s', X86.Syscall.standard sInRangeUnal s' ↔ s' = retState sInRangeUnal (-EINVAL)) := by
  intro sHighUnal sInRangeUnal
  constructor
  · intro s'
    refine (dispatch_iff (readReg64_rax_mkX86State ..) rfl).trans ?_
    unfold liftRel; rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]; rfl
  · intro s'
    refine (dispatch_iff (readReg64_rax_mkX86State ..) rfl).trans ?_
    unfold liftRel; rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]; rfl

private theorem execMprotect_x86_protRead_freeze (m : Memory) (os : LinuxOsState)
    (hNotRo : m.allPerm (· == some Perm.ro) pgBase 4096 = false)
    (_hNotCm : m.canMap pgBase 4096 = false)
    (hMap   : m.allPerm (·.mapped) pgBase 4096 = true)
    (hFrz   : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hMr    : m.allMetaReadable pgBase 4096 = true)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMprotect x86Abi
      { a0 := pgBase, a1 := 4096#64, a2 := MMAP_PROT_READ, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 }
      m os =
    SyscallResult.retVal (m.setPermNonFrozen pgBase 4096 Perm.ro)
      (os.setVmAccounting os.totalVm (os.dataVm - m.countDataRw os.isStackByte pgBase 4096)) 0#64 := by
  unfold AsmCore.execMprotect AsmCore.execMprotectMapped
  have hsz : pageAlignUp (4096#64).toNat = 4096 := by decide
  have hut : x86Abi.untagAddr pgBase = pgBase := rfl
  have hns : os.touchesUnfaultedStack m pgBase 4096 = false := by
    unfold LinuxOsState.touchesUnfaultedStack; simp [hFloor]
  simp only [hsz, hut, hns]
  have h1 : (MMAP_PROT_READ != MMAP_PROT_NONE && MMAP_PROT_READ != MMAP_PROT_READ &&
      MMAP_PROT_READ != MMAP_PROT_RW && MMAP_PROT_READ != MMAP_PROT_RX) = false := by decide
  have h2 : (pgBase.toNat % PAGE_SIZE != 0) = false := by decide
  have h3 : ((4096#64).toNat == 0) = false := by decide
  have h4 : (!decide ((4096#64).toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
      !decide (pgBase.toNat + 4096 < 2 ^ 64)) = false := by decide
  have h5 : (!decide (pgBase.toNat + 4096 ≤ x86Abi.userVaLimit.toNat)) = false := by decide
  have h6 : (MMAP_PROT_READ == MMAP_PROT_RX) = false := by decide
  have h7 : (MMAP_PROT_READ == MMAP_PROT_READ) = true := by decide
  simp only [h1, h2, h3, h4, h5, h6, h7, hNotRo, hMap, hFrz, hMr,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem x86_standard_mprotect_prot_read_freeze :
    let s := mkX86State (pageMem pgBase Perm.rw {} 0x42#8) { totalVm := 4096, dataVm := 4096 }
      __NR_mprotect pgBase 4096#64 MMAP_PROT_READ
    let s' := applySyscallResult s
      (SyscallResult.retVal ((pageMem pgBase Perm.rw {} 0x42#8).setPermNonFrozen pgBase 4096 Perm.ro)
        ({ totalVm := 4096, dataVm := 0 }) 0#64)
    X86.Syscall.standard s s' ∧
    s'.readReg64 .rax = 0#64 ∧ s'.mem.perm pgBase = some Perm.ro ∧ s'.os.dataVm = 0 := by
  intro s s'
  have hNotRo : (pageMem pgBase Perm.rw {} 0x42#8).allPerm (· == some Perm.ro) pgBase 4096 = false :=
    allPerm_eq_false_of_zero _ _ pgBase 4096 (by decide) (by rw [pageMem_perm_self]; rfl)
  have hNotCm : (pageMem pgBase Perm.rw {} 0x42#8).canMap pgBase 4096 = false :=
    allPerm_eq_false_of_zero _ _ pgBase 4096 (by decide) (by rw [pageMem_perm_self]; rfl)
  have hMap := pageMem_allPerm pgBase Perm.rw {} 0x42#8 (·.mapped) rfl
  have hFrz := pageMem_allPerm pgBase Perm.rw {} 0x42#8 (fun p => !p.frozen) rfl
  have hMr := pageMem_allMetaReadable pgBase Perm.rw 0x42#8
  have hData : (pageMem pgBase Perm.rw {} 0x42#8).countDataRw (fun _ => false) pgBase 4096 = 4096 :=
    countDataRw_const _ pgBase 4096 true fun i hi => by
      rw [pageMem_perm_in pgBase Perm.rw {} 0x42#8 i hi]; rfl
  refine ⟨?_, rfl, rfl, rfl⟩
  refine (dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr ?_
  unfold liftRel SyscallHandlerRel.ofFn
  rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
  rw [execMprotect_x86_protRead_freeze _ _ hNotRo hNotCm hMap hFrz hMr]
  have his : ({ totalVm := 4096, dataVm := 4096 } : LinuxOsState).isStackByte = fun _ => false := rfl
  rw [his, hData]; rfl

theorem x86_standard_mprotect_partial_range :
    let mPrefix := pageMem pgBase Perm.protNone {} 0x42#8
    let sPrefix := mkX86State mPrefix { physMemAvail := 8192, totalVm := 4096, dataVm := 0 }
      __NR_mprotect pgBase 8192#64 MMAP_PROT_RW
    let sPrefix' := applySyscallResult sPrefix
      (SyscallResult.retVal (mPrefix.setPermNonFrozen pgBase 4096 Perm.rw)
        { physMemAvail := 4096, totalVm := 4096, dataVm := 4096 } (-ENOMEM))
    let mHoleFirst := pageMem (pgBase + 4096#64) Perm.rw {} 0x77#8
    let sHoleFirst := mkX86State mHoleFirst { physMemAvail := 8192, totalVm := 4096, dataVm := 4096 }
      __NR_mprotect pgBase 8192#64 MMAP_PROT_NONE
    (X86.Syscall.standard sPrefix sPrefix' ∧
      sPrefix'.readReg64 .rax = -ENOMEM ∧
      sPrefix'.mem.perm pgBase = some Perm.rw ∧
      sPrefix'.mem.read8 pgBase = 0x42#8 ∧
      sPrefix'.mem.perm (pgBase + 4096#64) = none ∧
      sPrefix'.os.physMemAvail = 4096 ∧
      sPrefix'.os.dataVm = 4096) ∧
    (X86.Syscall.standard sHoleFirst (retState sHoleFirst (-ENOMEM)) ∧
      (retState sHoleFirst (-ENOMEM)).mem.perm (pgBase + 4096#64) = some Perm.rw) := by
  intro mPrefix sPrefix sPrefix' mHoleFirst sHoleFirst
  have hP0Map : mPrefix.allPerm (·.mapped) pgBase 4096 = true :=
    pageMem_allPerm pgBase Perm.protNone {} 0x42#8 (·.mapped) rfl
  have hP1Unmap : ∀ i, i < 4096 → mPrefix.perm (pgBase + 4096#64 + BitVec.ofNat 64 i) = none := by
    intro i hi
    unfold mPrefix pageMem Mem.perm
    have hge : ¬ ((pgBase + 4096#64 + BitVec.ofNat 64 i) - pgBase).toNat < PAGE_SIZE := by
      change ¬ ((pgBase + 4096#64 + BitVec.ofNat 64 i) - pgBase).toNat < 4096; bv_omega
    simp only [hge, ↓reduceIte]
  have hP1NotMap : mPrefix.allPerm (·.mapped) (pgBase + 4096#64) 4096 = false :=
    allPerm_eq_false_of_zero _ _ _ 4096 (by decide) (by simpa using hP1Unmap 0 (by decide))
  have hP1CanMap : mPrefix.canMap (pgBase + 4096#64) 4096 = true :=
    allPerm_eq_true_of_forall _ _ _ 4096 fun i hi => by rw [hP1Unmap i hi]; rfl
  have hFullNotMap : mPrefix.allPerm (·.mapped) pgBase 8192 = false :=
    allPerm_eq_false_of_offset _ _ _ 8192 4096 (by decide) (by simpa using hP1Unmap 0 (by decide))
  have hFullNotCm : mPrefix.canMap pgBase 8192 = false :=
    allPerm_eq_false_of_zero _ _ _ 8192 (by decide) (by rw [pageMem_perm_self]; rfl)
  have hPref1 : AsmCore.mappedPagePrefix mPrefix pgBase 8192 = 4096 := by
    unfold AsmCore.mappedPagePrefix
    have hdiv : 8192 / PAGE_SIZE = 2 := by decide
    rw [hdiv]
    simp only [AsmCore.mappedPagePrefixAux, PAGE_SIZE, hP0Map, ↓reduceIte]
    have hP1NotMap' : mPrefix.allPerm (·.mapped) (pgBase + BitVec.ofNat 64 4096) 4096 = false := hP1NotMap
    simp only [hP1NotMap', Bool.false_eq_true, ↓reduceIte]
  have hFrz1 : mPrefix.allPerm (fun p => !p.frozen) pgBase 4096 = true :=
    pageMem_allPerm pgBase Perm.protNone {} 0x42#8 (fun p => !p.frozen) rfl
  have hRw1 : mPrefix.countRw pgBase 4096 = 0 := by
    have hloop : ∀ (base : BitVec 64) (n : Nat),
        (∀ i, i < n → mPrefix.perm (base + BitVec.ofNat 64 i) = some Perm.protNone) →
        mPrefix.countPerm (· == some Perm.rw) base n = 0 := by
      intro base n h
      induction n generalizing base with
      | zero => rfl
      | succ k ih =>
        simp only [Mem.countPerm]
        have h0 : mPrefix.perm base = some Perm.protNone := by simpa using h 0 (by omega)
        rw [h0, ih (base + 1#64) fun j hj => by
          have ha : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by bv_omega
          rw [ha]; exact h (j + 1) (by omega)]
        rfl
    exact hloop pgBase 4096 fun i hi => pageMem_perm_in pgBase Perm.protNone {} 0x42#8 i hi
  have hDataRw1 : mPrefix.countDataRw (fun _ => false) pgBase 4096 = 0 :=
    countDataRw_const _ pgBase 4096 false fun i hi => by
      rw [pageMem_perm_in pgBase Perm.protNone {} 0x42#8 i hi]; rfl
  have hDataMap1 : mPrefix.countDataMapped (fun _ => false) pgBase 4096 = 4096 := by
    have hloop : ∀ (base : BitVec 64) (n : Nat),
        (∀ i, i < n → (mPrefix.perm (base + BitVec.ofNat 64 i)).mapped = true) →
        mPrefix.countDataMapped (fun _ => false) base n = n := by
      intro base n h
      induction n generalizing base with
      | zero => rfl
      | succ k ih =>
        simp only [Mem.countDataMapped]
        have h0 : (mPrefix.perm base).mapped = true := by simpa using h 0 (by omega)
        rw [h0, ih (base + 1#64) fun j hj => by
          have ha : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by bv_omega
          rw [ha]; exact h (j + 1) (by omega)]
        simp [Nat.add_comm]
    exact hloop pgBase 4096 fun i hi => by
      rw [pageMem_perm_in pgBase Perm.protNone {} 0x42#8 i hi]; rfl
  constructor
  · refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine (dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr ?_
    unfold liftRel SyscallHandlerRel.ofFn
    rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
    apply congrArg (applySyscallResult sPrefix)
    symm
    unfold AsmCore.execMprotect AsmCore.execMprotectMapped
    have hsz : pageAlignUp (8192#64).toNat = 8192 := by decide
    have hut : x86Abi.untagAddr pgBase = pgBase := rfl
    have hns : ({ physMemAvail := 8192, totalVm := 4096, dataVm := 0 } : LinuxOsState).touchesUnfaultedStack mPrefix pgBase 8192 = false := rfl
    have h1 : (MMAP_PROT_RW != MMAP_PROT_NONE && MMAP_PROT_RW != MMAP_PROT_READ &&
        MMAP_PROT_RW != MMAP_PROT_RW && MMAP_PROT_RW != MMAP_PROT_RX) = false := by decide
    have h2 : (pgBase.toNat % PAGE_SIZE != 0) = false := by decide
    have h3 : ((8192#64).toNat == 0) = false := by decide
    have h4 : (!decide ((8192#64).toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
        !decide (pgBase.toNat + 8192 < 2 ^ 64)) = false := by decide
    have h5 : (!decide (pgBase.toNat + 8192 ≤ x86Abi.userVaLimit.toNat)) = false := by decide
    have h6 : (MMAP_PROT_RW == MMAP_PROT_RX) = false := by decide
    have h7 : (MMAP_PROT_RW == MMAP_PROT_READ) = false := by decide
    have h8 : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := by decide
    have hP1CanMap' : mPrefix.canMap (pgBase + BitVec.ofNat 64 4096) PAGE_SIZE = true := hP1CanMap
    have hrl : (decide (4096 - 0 > 0) &&
        ({ physMemAvail := 8192, totalVm := 4096, dataVm := 0 } : LinuxOsState).rlimitDataExceeded (4096 - 0)) = false := by decide
    have hph : (!decide (4096 - 0 ≤ 8192)) = false := by decide
    have hne0 : (4096 == 0) = false := by decide
    simp only [hsz, hut, hns, hFullNotMap, hFullNotCm, hPref1,
      h1, h2, h3, h4, h5, h6, h7, h8, hP1CanMap', hFrz1, hRw1, hDataRw1, hDataMap1,
      hrl, hph, hne0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · have hH0Unmap : ∀ i, i < 4096 → mHoleFirst.perm (pgBase + BitVec.ofNat 64 i) = none := by
      intro i hi
      unfold mHoleFirst pageMem Mem.perm
      have hge : ¬ ((pgBase + BitVec.ofNat 64 i) - (pgBase + 4096#64)).toNat < PAGE_SIZE := by
        change ¬ ((pgBase + BitVec.ofNat 64 i) - (pgBase + 4096#64)).toNat < 4096; bv_omega
      simp only [hge, ↓reduceIte]
    have hH0NotMap : mHoleFirst.allPerm (·.mapped) pgBase 4096 = false :=
      allPerm_eq_false_of_zero _ _ _ 4096 (by decide) (by simpa using hH0Unmap 0 (by decide))
    have hH0CanMap : mHoleFirst.canMap pgBase 4096 = true :=
      allPerm_eq_true_of_forall _ _ _ 4096 fun i hi => by rw [hH0Unmap i hi]; rfl
    have hHNotMap : mHoleFirst.allPerm (·.mapped) pgBase 8192 = false :=
      allPerm_eq_false_of_zero _ _ _ 8192 (by decide) (by simpa using hH0Unmap 0 (by decide))
    have hHNotCm : mHoleFirst.canMap pgBase 8192 = false :=
      allPerm_eq_false_of_offset _ _ _ 8192 4096 (by decide) (by
        change (mHoleFirst.perm (pgBase + 4096#64) == none) = false
        rw [pageMem_perm_self]; rfl)
    have hPref0 : AsmCore.mappedPagePrefix mHoleFirst pgBase 8192 = 0 := by
      unfold AsmCore.mappedPagePrefix
      have hdiv : 8192 / PAGE_SIZE = 2 := by decide
      rw [hdiv]
      simp only [AsmCore.mappedPagePrefixAux, PAGE_SIZE, hH0NotMap, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, rfl⟩
    refine (dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr ?_
    unfold liftRel SyscallHandlerRel.ofFn
    rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
    rw [retState_eq_applySyscallResult sHoleFirst rfl (-ENOMEM)]
    apply congrArg (applySyscallResult sHoleFirst)
    symm
    unfold AsmCore.execMprotect
    have hsz : pageAlignUp (8192#64).toNat = 8192 := by decide
    have hut : x86Abi.untagAddr pgBase = pgBase := rfl
    have hns : ({ physMemAvail := 8192, totalVm := 4096, dataVm := 4096 } : LinuxOsState).touchesUnfaultedStack mHoleFirst pgBase 8192 = false := rfl
    have hadd0 : pgBase + BitVec.ofNat 64 0 = pgBase := by decide
    have hH0CanMap' : mHoleFirst.canMap pgBase PAGE_SIZE = true := hH0CanMap
    have h1 : (MMAP_PROT_NONE != MMAP_PROT_NONE && MMAP_PROT_NONE != MMAP_PROT_READ &&
        MMAP_PROT_NONE != MMAP_PROT_RW && MMAP_PROT_NONE != MMAP_PROT_RX) = false := by decide
    have h2 : (pgBase.toNat % PAGE_SIZE != 0) = false := by decide
    have h3 : ((8192#64).toNat == 0) = false := by decide
    have h4 : (!decide ((8192#64).toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
        !decide (pgBase.toNat + 8192 < 2 ^ 64)) = false := by decide
    have h5 : (!decide (pgBase.toNat + 8192 ≤ x86Abi.userVaLimit.toNat)) = false := by decide
    simp only [hsz, hut, hns, hHNotMap, hHNotCm, hPref0, hadd0, hH0CanMap',
      h1, h2, h3, h4, h5, Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    rfl

private theorem execMadvise_x86_dontneed_locked (m : Memory) (os : LinuxOsState)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (hAn  : m.allAnon pgBase 4096 = true)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMadvise x86Abi
      { a0 := pgBase, a1 := 4096#64, a2 := MADV_DONTNEED_LOCKED, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 }
      m os = SyscallResult.retVal (m.zeroNonFrozen pgBase 4096) os 0#64 := by
  unfold AsmCore.execMadvise
  have hsz : pageAlignUp (4096#64).toNat = 4096 := by decide
  have hut : x86Abi.untagAddr pgBase = pgBase := rfl
  have hadv : (MADV_DONTNEED_LOCKED.truncate 32).signExtend 64 = MADV_DONTNEED_LOCKED := by decide
  have hns : os.touchesUnfaultedStack m pgBase 4096 = false := by
    unfold LinuxOsState.touchesUnfaultedStack; simp [hFloor]
  simp only [hsz, hut, hadv, hns]
  have h1 : (BitVec.ult MADV_DONTNEED_LOCKED 5#64 ||
      (!BitVec.ult MADV_DONTNEED_LOCKED 8#64 && BitVec.ult MADV_DONTNEED_LOCKED 26#64) ||
      (!BitVec.ult MADV_DONTNEED_LOCKED 100#64 && BitVec.ult MADV_DONTNEED_LOCKED 104#64)) = true := by decide
  have h2 : (MADV_DONTNEED_LOCKED == MADV_DONTNEED || MADV_DONTNEED_LOCKED == MADV_DONTNEED_LOCKED) = true := by decide
  have h3 : (pgBase.toNat % PAGE_SIZE != 0 || !decide ((4096#64).toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
      !decide (pgBase.toNat + 4096 < 2 ^ 64)) = false := by decide
  have h4 : ((4096#64).toNat == 0) = false := by decide
  have h5 : (!decide (pgBase.toNat + 4096 ≤ x86Abi.userVaLimit.toNat)) = false := by decide
  have h6 : (MADV_DONTNEED_LOCKED == MADV_WIPEONFORK) = false := by decide
  simp only [h1, h2, h3, h4, h5, h6, hFrz, hMap, hAn,
    Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem execMadviseRel_x86_collapse (m : Memory) (os : LinuxOsState)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (post : SyscallResult → Prop)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMadviseRel x86Abi
      { a0 := pgBase, a1 := 4096#64, a2 := MADV_COLLAPSE, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 }
      m os post ↔
    (post (SyscallResult.retVal m os 0#64) ∨ post (SyscallResult.retVal m os (-EINVAL)) ∨
     post (SyscallResult.retVal m os (-ENOMEM)) ∨ post (SyscallResult.retVal m os (-EBUSY)) ∨
     post (SyscallResult.retVal m os (-EAGAIN))) := by
  unfold AsmCore.execMadviseRel
  have hsz : pageAlignUp (4096#64).toNat = 4096 := by decide
  have hut : x86Abi.untagAddr pgBase = pgBase := rfl
  have hadv : (MADV_COLLAPSE.truncate 32).signExtend 64 = MADV_COLLAPSE := by decide
  have hns : os.touchesUnfaultedStack m pgBase 4096 = false := by
    unfold LinuxOsState.touchesUnfaultedStack; simp [hFloor]
  simp only [hsz, hut, hadv, hns]
  have h2 : (pgBase.toNat % PAGE_SIZE != 0 || !decide ((4096#64).toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
      !decide (pgBase.toNat + 4096 < 2 ^ 64)) = false := by decide
  have h3 : ((4096#64).toNat == 0) = false := by decide
  have h4 : (!decide (pgBase.toNat + 4096 ≤ x86Abi.userVaLimit.toNat)) = false := by decide
  have h5 : (MADV_COLLAPSE == MADV_MERGEABLE || MADV_COLLAPSE == MADV_UNMERGEABLE) = false := by decide
  have h6 : (MADV_COLLAPSE == MADV_COLLAPSE) = true := by decide
  simp only [h2, h3, h4, h5, h6, hFrz, hMap,
    Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem execMadviseRel_x86_populate_read (m : Memory) (os : LinuxOsState)
    (hFrz : m.allPerm (fun p => !p.frozen) pgBase 4096 = true)
    (hMap : m.allPerm (·.mapped) pgBase 4096 = true)
    (hR   : m.allPerm (·.r) pgBase 4096 = true)
    (hMr  : m.allMetaReadable pgBase 4096 = true)
    (post : SyscallResult → Prop)
    (hFloor : os.initStackFloor = 0 := by rfl) :
    AsmCore.execMadviseRel x86Abi
      { a0 := pgBase, a1 := 4096#64, a2 := MADV_POPULATE_READ, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 }
      m os post ↔
    (post (SyscallResult.retVal m os 0#64) ∨ post (SyscallResult.retVal m os (-ENOMEM)) ∨
     post (SyscallResult.retVal m os (-EINTR))) := by
  unfold AsmCore.execMadviseRel
  have hsz : pageAlignUp (4096#64).toNat = 4096 := by decide
  have hut : x86Abi.untagAddr pgBase = pgBase := rfl
  have hadv : (MADV_POPULATE_READ.truncate 32).signExtend 64 = MADV_POPULATE_READ := by decide
  have hns : os.touchesUnfaultedStack m pgBase 4096 = false := by
    unfold LinuxOsState.touchesUnfaultedStack; simp [hFloor]
  simp only [hsz, hut, hadv, hns]
  have h2 : (pgBase.toNat % PAGE_SIZE != 0 || !decide ((4096#64).toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
      !decide (pgBase.toNat + 4096 < 2 ^ 64)) = false := by decide
  have h3 : ((4096#64).toNat == 0) = false := by decide
  have h4 : (!decide (pgBase.toNat + 4096 ≤ x86Abi.userVaLimit.toNat)) = false := by decide
  have h5 : (MADV_POPULATE_READ == MADV_MERGEABLE || MADV_POPULATE_READ == MADV_UNMERGEABLE) = false := by decide
  have h6 : (MADV_POPULATE_READ == MADV_COLLAPSE) = false := by decide
  have h7 : (MADV_POPULATE_READ == MADV_POPULATE_READ) = true := by decide
  simp only [h2, h3, h4, h5, h6, h7, hFrz, hMap, hR, hMr,
    Bool.or_true, Bool.true_or, Bool.or_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem find_x86_madvise :
    X86.Syscall.standardTable.find? (·.1 == __NR_madvise) =
      some (__NR_madvise, liftRel AsmCore.execMadviseRel) := rfl

theorem x86_standard_madvise_dontneed_locked_and_collapse :
    let mLazy := pageMem pgBase Perm.rw { lazyFree := true, anon := true } 0x99#8
    let mRw := pageMem pgBase Perm.rw
    let sDn := mkX86State mLazy {} __NR_madvise pgBase 4096#64 MADV_DONTNEED_LOCKED
    let rDn := applySyscallResult sDn (SyscallResult.retVal (mLazy.zeroNonFrozen pgBase 4096) {} 0#64)
    let sCol := mkX86State mRw {} __NR_madvise pgBase 4096#64 MADV_COLLAPSE
    X86.Syscall.standard sDn rDn ∧ rDn.mem.read8 pgBase = 0#8 ∧ rDn.mem.isLazyFree pgBase = false ∧
    X86.Syscall.standard sCol (retState sCol 0#64) ∧
    X86.Syscall.standard sCol (retState sCol (-EBUSY)) := by
  intro mLazy mRw sDn rDn sCol
  have hLFrz := pageMem_allPerm pgBase Perm.rw { lazyFree := true, anon := true } 0x99#8 (fun p => !p.frozen) rfl
  have hLMap := pageMem_allPerm pgBase Perm.rw { lazyFree := true, anon := true } 0x99#8 (·.mapped) rfl
  have hLAn := pageMem_allAnon pgBase Perm.rw true 0x99#8
  have hRFrz := pageMem_allPerm pgBase Perm.rw {} 0#8 (fun p => !p.frozen) rfl
  have hRMap := pageMem_allPerm pgBase Perm.rw {} 0#8 (·.mapped) rfl
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · refine (dispatch_iff (readReg64_rax_mkX86State ..) find_x86_madvise).mpr ?_
    unfold liftRel; rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
    unfold AsmCore.execMadviseRel
    have hnotrel : let adv := (MADV_DONTNEED_LOCKED.truncate 32).signExtend 64
        (adv == MADV_MERGEABLE || adv == MADV_UNMERGEABLE || adv == MADV_POPULATE_READ ||
         adv == MADV_POPULATE_WRITE || adv == MADV_COLLAPSE) = false := by decide
    simp only [hnotrel, Bool.false_eq_true, ↓reduceIte]
    rw [execMadvise_x86_dontneed_locked _ _ hLFrz hLMap hLAn]
  · refine (dispatch_iff (readReg64_rax_mkX86State ..) find_x86_madvise).mpr ?_
    unfold liftRel; rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
    rw [execMadviseRel_x86_collapse _ _ hRFrz hRMap]
    exact Or.inl (retState_eq_applySyscallResult sCol rfl _)
  · refine (dispatch_iff (readReg64_rax_mkX86State ..) find_x86_madvise).mpr ?_
    unfold liftRel; rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
    rw [execMadviseRel_x86_collapse _ _ hRFrz hRMap]
    exact Or.inr (Or.inr (Or.inr (Or.inl (retState_eq_applySyscallResult sCol rfl _))))

theorem x86_standard_madvise_populate_read_and_guard_trap :
    let mRw := pageMem pgBase Perm.rw
    let sPop := mkX86State mRw {} __NR_madvise pgBase 4096#64 MADV_POPULATE_READ
    let sGrd := mkX86State mRw {} __NR_madvise pgBase 4096#64 MADV_GUARD_INSTALL
    X86.Syscall.standard sPop (retState sPop 0#64) ∧
    X86.Syscall.standard sPop (retState sPop (-EINTR)) ∧
    (∀ s', X86.Syscall.standard sGrd s' → s'.status = .Exception "unmodeled madvise advice") := by
  intro mRw sPop sGrd
  have hRFrz := pageMem_allPerm pgBase Perm.rw {} 0#8 (fun p => !p.frozen) rfl
  have hRMap := pageMem_allPerm pgBase Perm.rw {} 0#8 (·.mapped) rfl
  have hRR := pageMem_allPerm pgBase Perm.rw {} 0#8 (·.r) rfl
  have hRMr := pageMem_allMetaReadable pgBase Perm.rw 0#8
  refine ⟨?_, ?_, ?_⟩
  · refine (dispatch_iff (readReg64_rax_mkX86State ..) find_x86_madvise).mpr ?_
    unfold liftRel; rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
    rw [execMadviseRel_x86_populate_read _ _ hRFrz hRMap hRR hRMr]
    exact Or.inl (retState_eq_applySyscallResult sPop rfl _)
  · refine (dispatch_iff (readReg64_rax_mkX86State ..) find_x86_madvise).mpr ?_
    unfold liftRel; rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
    rw [execMadviseRel_x86_populate_read _ _ hRFrz hRMap hRR hRMr]
    exact Or.inr (Or.inr (retState_eq_applySyscallResult sPop rfl _))
  · intro s' hrel
    have h := (dispatch_iff (readReg64_rax_mkX86State ..) find_x86_madvise).mp hrel
    unfold liftRel at h; rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State] at h
    have htrap : ∀ (m : Memory) (os : LinuxOsState) (post : SyscallResult → Prop),
        AsmCore.execMadviseRel x86Abi
          { a0 := pgBase, a1 := 4096#64, a2 := MADV_GUARD_INSTALL, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0#64 }
          m os post ↔ post (SyscallResult.trap m os "unmodeled madvise advice") := by
      intro m os post
      unfold AsmCore.execMadviseRel AsmCore.execMadvise
      have hadv : (MADV_GUARD_INSTALL.truncate 32).signExtend 64 = MADV_GUARD_INSTALL := by decide
      simp only [hadv]
      have hnr : (MADV_GUARD_INSTALL == MADV_MERGEABLE || MADV_GUARD_INSTALL == MADV_UNMERGEABLE ||
          MADV_GUARD_INSTALL == MADV_POPULATE_READ || MADV_GUARD_INSTALL == MADV_POPULATE_WRITE ||
          MADV_GUARD_INSTALL == MADV_COLLAPSE) = false := by decide
      have hval : (BitVec.ult MADV_GUARD_INSTALL 5#64 ||
          (!BitVec.ult MADV_GUARD_INSTALL 8#64 && BitVec.ult MADV_GUARD_INSTALL 26#64) ||
          (!BitVec.ult MADV_GUARD_INSTALL 100#64 && BitVec.ult MADV_GUARD_INSTALL 104#64)) = true := by decide
      have hunm : (!(MADV_GUARD_INSTALL == MADV_DONTNEED || MADV_GUARD_INSTALL == MADV_DONTNEED_LOCKED) &&
          MADV_GUARD_INSTALL != MADV_FREE && MADV_GUARD_INSTALL != MADV_WIPEONFORK &&
          !(MADV_GUARD_INSTALL == MADV_NORMAL || MADV_GUARD_INSTALL == MADV_RANDOM ||
            MADV_GUARD_INSTALL == MADV_SEQUENTIAL || MADV_GUARD_INSTALL == MADV_WILLNEED ||
            MADV_GUARD_INSTALL == MADV_DONTFORK || MADV_GUARD_INSTALL == MADV_DOFORK ||
            MADV_GUARD_INSTALL == MADV_HUGEPAGE || MADV_GUARD_INSTALL == MADV_NOHUGEPAGE ||
            MADV_GUARD_INSTALL == MADV_DONTDUMP || MADV_GUARD_INSTALL == MADV_DODUMP ||
            MADV_GUARD_INSTALL == MADV_KEEPONFORK || MADV_GUARD_INSTALL == MADV_COLD ||
            MADV_GUARD_INSTALL == MADV_PAGEOUT)) = true := by decide
      simp only [hnr, hval, hunm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [htrap] at h
    rw [h]; rfl

/-! ## 4. x86-64 `fstat` `.stdio` 144-Byte Layout (FS-#1) & `newfstatat` `NULL` + `AT_EMPTY_PATH` (FS-#5) -/

/-- FS-#1: x86-64 `fstat(0|1|2, &st)` on `.stdio` `.pipe` and `.tty` streams serializes the exact
    144-byte x86-64 `struct stat` via `encodeX86DevStat` (`st_nlink = 1` at `+16`, `st_mode` at
    `+24`, `st_blksize = 4096` at `+56`, zero-filled tail `[128..143]` leaving `+144` untouched),
    not the 128-byte `asm-generic`/ARM64 layout. -/
theorem x86_standard_fstat_stdio_144b_layout :
    let m0 := pageMem bufBase Perm.rw {} 0xAA#8
    let fsPipe : FsState :=
      { fsWithStdio with kernel := { fsWithStdio.kernel with stdoutKind := .pipe, stderrKind := .tty } }
    let sPipe := mkX86State m0 { fs := fsPipe } __NR_fstat 1#64 bufBase
    let sTty  := mkX86State m0 { fs := fsPipe } __NR_fstat 2#64 bufBase
    let rPipe := applySyscallResult sPipe (AsmCore.execFstat x86Abi (x86Args sPipe) sPipe.mem sPipe.os)
    let rTty  := applySyscallResult sTty  (AsmCore.execFstat x86Abi (x86Args sTty)  sTty.mem  sTty.os)
    X86.Syscall.standard sPipe rPipe ∧
    rPipe.readReg64 .rax = 0#64 ∧
    rPipe.mem.read64 (bufBase + 16#64) = 1#64 ∧
    rPipe.mem.read32 (bufBase + 24#64) = 0x1180#32 ∧
    rPipe.mem.read64 (bufBase + 56#64) = 4096#64 ∧
    rPipe.mem.read8 (bufBase + 143#64) = 0#8 ∧
    rPipe.mem.read8 (bufBase + 144#64) = 0xAA#8 ∧
    X86.Syscall.standard sTty rTty ∧
    rTty.readReg64 .rax = 0#64 ∧
    rTty.mem.read64 (bufBase + 16#64) = 1#64 ∧
    rTty.mem.read32 (bufBase + 24#64) = 0x2190#32 ∧
    rTty.mem.read64 (bufBase + 56#64) = 4096#64 ∧
    rTty.mem.read8 (bufBase + 143#64) = 0#8 ∧
    rTty.mem.read8 (bufBase + 144#64) = 0xAA#8 := by
  intro m0 fsPipe sPipe sTty rPipe rTty
  refine ⟨(dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    (dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- FS-#5: x86-64 `newfstatat(fd, NULL, &st, AT_EMPTY_PATH)` succeeds on an open descriptor
    (matching Linux `vfs_fstatat` `filename_maybe_null`), writing the 144-byte x86-64 `struct stat`
    and returning `0`. -/
theorem x86_standard_newfstatat_null_at_empty_path :
    let m0 := pageMem bufBase Perm.rw {} 0xAA#8
    let fsPipe : FsState := { fsWithStdio with kernel := { fsWithStdio.kernel with stdoutKind := .pipe } }
    let s := mkX86State m0 { fs := fsPipe } __NR_newfstatat 1#64 0#64 bufBase
      (AsmCore.AT_EMPTY_PATH_W32.zeroExtend 64)
    let r := applySyscallResult s (AsmCore.execNewfstatat x86Abi (x86Args s) s.mem s.os)
    X86.Syscall.standard s r ∧
    r.readReg64 .rax = 0#64 ∧
    r.mem.read64 (bufBase + 16#64) = 1#64 ∧
    r.mem.read32 (bufBase + 24#64) = 0x1180#32 ∧
    r.mem.read64 (bufBase + 56#64) = 4096#64 ∧
    r.mem.read8 (bufBase + 143#64) = 0#8 ∧
    r.mem.read8 (bufBase + 144#64) = 0xAA#8 := by
  intro m0 fsPipe s r
  refine ⟨(dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-! ## 5. 2026-12-29 Trusted Audit Regressions (D3.A, S1, S2, S3) -/

private theorem find_x86_recvfrom :
    Syscall.standardTable.find? (·.1 == __NR_recvfrom) =
      some (__NR_recvfrom, liftRel AsmCore.execRecvfromRel) := rfl

/-- D3.A: On an `AF_INET` `SOCK_STREAM` socket in `.connectFailed _`, the first `recvfrom`
    (`sockErrCleared = false`) may report a pending `IsSocketErrno` (e.g. `-ECONNREFUSED`) or
    `-ENOTCONN` while setting `sockErrCleared := true`, and a subsequent `recvfrom` on the
    cleared descriptor must return `-ENOTCONN` (never a second pending socket error). -/
theorem x86_recvfrom_connectFailed_sk_err_once :
    let m0 := pageMem bufBase Perm.rw
    let peer : SockaddrIn := { addr := 0x7f000001#32, port := 80#16 }
    let desc0 : FdEntry :=
      { accMode := .rdwr, kind := .socket (.inet .stream (.connectFailed peer)),
        sockErrCleared := false }
    let desc1 : FdEntry := { desc0 with sockErrCleared := true }
    let os0 : LinuxOsState := { fs := ({} : FsState).setFd 3#64 (some desc0) }
    let os1 : LinuxOsState := { fs := ({} : FsState).setFd 3#64 (some desc1) }
    let s0 := mkX86State m0 os0 __NR_recvfrom 3#64 bufBase 8#64 0#64 0#64 0#64
    let s1 := mkX86State m0 os1 __NR_recvfrom 3#64 bufBase 8#64 0#64 0#64 0#64
    let rErr1 := applySyscallResult s0 (SyscallResult.retVal m0 os1 (-ECONNREFUSED))
    let rEnot1 := applySyscallResult s0 (SyscallResult.retVal m0 os1 (-ENOTCONN))
    let rEnot2 := applySyscallResult s1 (SyscallResult.retVal m0 os1 (-ENOTCONN))
    let rErr2 := applySyscallResult s1 (SyscallResult.retVal m0 os1 (-ECONNREFUSED))
    X86.Syscall.standard s0 rErr1 ∧
    X86.Syscall.standard s0 rEnot1 ∧
    X86.Syscall.standard s1 rEnot2 ∧
    ¬ X86.Syscall.standard s1 rErr2 := by
  intro m0 peer desc0 desc1 os0 os1 s0 s1 rErr1 rEnot1 rEnot2 rErr2
  have hfd0 : os0.fs.lookupFd ((3#64).truncate 32) = .ok (3#64, desc0) := by decide +kernel
  have hfd1 : os1.fs.lookupFd ((3#64).truncate 32) = .ok (3#64, desc1) := by decide +kernel
  have hosClr : os0.setFs (os0.fs.setFd 3#64 (some { desc0 with sockErrCleared := true })) = os1 := by
    have hfs : os0.fs.setFd 3#64 (some { desc0 with sockErrCleared := true }) = os1.fs := by
      simp only [os0, os1, desc1, FsState.setFd, FsState.openNewFd, ProcFsState.setSlot,
        KernelFsState.setOfd, KernelFsState.allocOfd, beq_self_eq_true, ↓reduceIte]
      congr 1
      · congr 1; funext x; by_cases h : x == 3#64 <;> simp [h]
      · congr 1; funext id; by_cases h : id = 3 <;> simp [h]
    simp only [LinuxOsState.setFs, hfs]; rfl
  have hrel0 : ∀ r, X86.Syscall.standard s0 r ↔
      (∃ e : BitVec 64, IsSocketErrno e ∧ r = applySyscallResult s0 (SyscallResult.retVal m0 os1 (-e))) ∨
      r = applySyscallResult s0 (SyscallResult.retVal m0 os1 (-ENOTCONN)) := by
    intro r
    unfold X86.Syscall.standard
    rw [dispatch_iff (readReg64_rax_mkX86State ..) find_x86_recvfrom]
    unfold liftRel AsmCore.execRecvfromRel
    rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
    have hva : (!decide (bufBase.toNat + min (8#64).toNat MAX_RW_COUNT ≤ x86Abi.userVaLimit.toNat)) = false := by decide
    have hfl : (((0#64).truncate 32 &&& ~~~(MSG_TRUNC ||| MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32) = false := by decide
    have htr : (((0#64).truncate 32 &&& MSG_TRUNC) != 0#32) = false := by decide
    simp only [hva, Bool.false_eq_true, ↓reduceIte, hfd0, desc0, hfl, htr, Bool.not_false, hosClr]
    exact Iff.rfl
  have hrel1 : ∀ r, X86.Syscall.standard s1 r ↔
      r = applySyscallResult s1 (SyscallResult.retVal m0 os1 (-ENOTCONN)) := by
    intro r
    unfold X86.Syscall.standard
    rw [dispatch_iff (readReg64_rax_mkX86State ..) find_x86_recvfrom]
    unfold liftRel AsmCore.execRecvfromRel
    rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
    have hva : (!decide (bufBase.toNat + min (8#64).toNat MAX_RW_COUNT ≤ x86Abi.userVaLimit.toNat)) = false := by decide
    have hfl : (((0#64).truncate 32 &&& ~~~(MSG_TRUNC ||| MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32) = false := by decide
    have htr : (((0#64).truncate 32 &&& MSG_TRUNC) != 0#32) = false := by decide
    simp only [hva, Bool.false_eq_true, ↓reduceIte, hfd1, desc1, desc0, hfl, htr, Bool.not_true]
    exact Iff.rfl
  refine ⟨(hrel0 _).mpr (Or.inl ⟨ECONNREFUSED, by simp [IsSocketErrno], rfl⟩),
    (hrel0 _).mpr (Or.inr rfl),
    (hrel1 _).mpr rfl,
    fun h => ?_⟩
  have heq := (hrel1 _).mp h
  have hrax := congrArg (fun st : State => st.readReg64 .rax) heq
  exact absurd hrax (by decide)

/-- S1: `X86.linuxSvcEffects` computes `recvfrom` (`45`) `-EFAULT`/`-EINVAL` `.memWrite` effects
    purely from guard conditions (no `s'.mem != s.mem` byte-diff check):
    1. Same-value overwrite on `AF_INET` `SOCK_DGRAM` `srcAddr` `-EFAULT` (`*addrlenPtr == 16`,
       `s'.mem == s.mem`) still records `.memWrite buf 8` and `.memWrite addrlenPtr 4`;
    2. Negative `*addrlenPtr` (`-EINVAL`) on connected `AF_INET` `SOCK_STREAM` with `s'.mem == s.mem`
       still records `.memWrite buf 8`;
    3. Unmapped `buf` with writable `srcAddr` (`-EFAULT`) records neither `.memWrite`. -/
theorem x86_recvfrom_efault_einval_guard_based_effects :
    let bufAddr : BitVec 64 := 0x20000#64
    let addrlenAddr : BitVec 64 := 0x21000#64
    let srcAddr : BitVec 64 := 0x22000#64
    let unmappedBuf : BitVec 64 := 0x23000#64
    let peer : SockaddrIn := { addr := 0x7f000001#32, port := 80#16 }
    let osDgram : LinuxOsState :=
      { fs := ({} : FsState).setFd 3#64
          (some { accMode := .rdwr, kind := .socket (.inet .dgram (.connected peer)) }) }
    let osStream : LinuxOsState :=
      { fs := ({} : FsState).setFd 3#64
          (some { accMode := .rdwr, kind := .socket (.inet .stream (.connected peer)) }) }
    let mBase : Memory := Mem.mapZero (Mem.mapZero Mem.empty bufAddr 4096) addrlenAddr 4096
    let m16 : Memory := mBase.writeBytes addrlenAddr (leBytes32 16#32)
    let mNeg : Memory := mBase.writeBytes addrlenAddr (leBytes32 (-1#32))
    let mBufFault : Memory := Mem.mapZero m16 srcAddr 4096
    let sSameVal := mkX86State m16 osDgram __NR_recvfrom 3#64 bufAddr 8#64 0#64 srcAddr addrlenAddr
    let sSameVal' := retState sSameVal (-EFAULT)
    let sEinval := mkX86State mNeg osStream __NR_recvfrom 3#64 bufAddr 8#64 0#64 srcAddr addrlenAddr
    let sEinval' := retState sEinval (-EINVAL)
    let sBufFault := mkX86State mBufFault osDgram __NR_recvfrom 3#64 unmappedBuf 8#64 0#64 srcAddr addrlenAddr
    let sBufFault' := retState sBufFault (-EFAULT)
    linuxSvcEffects sSameVal sSameVal' =
      [.varTime, .memRead addrlenAddr 4, .memWrite bufAddr 8, .memWrite addrlenAddr 4,
       .syscall (.recvfrom 3#32 (some (List.replicate 8 0#8)) 0#32 false (-EFAULT))] ∧
    linuxSvcEffects sEinval sEinval' =
      [.varTime, .memRead addrlenAddr 4, .memWrite bufAddr 8,
       .syscall (.recvfrom 3#32 (some (List.replicate 8 0#8)) 0#32 false (-EINVAL))] ∧
    linuxSvcEffects sBufFault sBufFault' =
      [.varTime, .memRead addrlenAddr 4,
       .syscall (.recvfrom 3#32 none 0#32 false (-EFAULT))] := by
  decide +kernel

/-- S2: `X86.linuxSvcEffects` for `prctl(PR_SET_VMA, PR_SET_VMA_ANON_NAME, ..., name)` (`157`)
    records the full scanned `.memRead` prefix via `readLogicalCStringLen`:
    1. 80 readable non-NUL bytes (no NUL terminator within 80 bytes) → `.memRead namePtr 80`;
    2. 5 readable non-NUL bytes followed by an unmapped page → `.memRead namePtr 5`;
    3. NUL-terminated `"hi\0"` → `.memRead namePtr 3`. -/
theorem x86_prctl_set_vma_anon_name_memRead_effects :
    let m80 := overlayRwBytes Mem.empty strBase (List.replicate 80 0x41#8)
    let mFault5 := overlayRwBytes Mem.empty strBase (List.replicate 5 0x42#8)
    let mHi := overlayRwBytes Mem.empty strBase (cstr "hi")
    let mkPrctl (m : Memory) : State :=
      mkX86State m {} __NR_prctl (PR_SET_VMA.zeroExtend 64) PR_SET_VMA_ANON_NAME pgBase 4096#64 strBase
    let s80 := mkPrctl m80
    let sFault5 := mkPrctl mFault5
    let sHi := mkPrctl mHi
    linuxSvcEffects s80 (retState s80 (-EINVAL)) = [.varTime, .memRead strBase 80] ∧
    linuxSvcEffects sFault5 (retState sFault5 (-EFAULT)) = [.varTime, .memRead strBase 5] ∧
    linuxSvcEffects sHi (retState sHi 0#64) = [.varTime, .memRead strBase 3] := by
  decide +kernel

/-- S3: x86-64 `rt_sigprocmask` (`14`), `sigaltstack` (`131`), `rt_sigaction` (`13`), and
    `utimensat` (`280`) enforce `x86Abi.userVaLimit` (`X86_USER_VA_LIMIT`), returning `-EFAULT`
    for non-null pointers at `X86_USER_VA_LIMIT` even when the page is mapped `Perm.rw` (would
    not fault under an unchecked `2 ^ 64` bound). -/
theorem x86_signal_utimes_userVaLimit_efault :
    let hiPtr : BitVec 64 := X86_USER_VA_LIMIT
    let mHi := pageMem hiPtr Perm.rw
    let sMask := mkX86State mHi {} __NR_rt_sigprocmask 0#64 hiPtr 0#64 8#64
    let sAlt  := mkX86State mHi {} __NR_sigaltstack hiPtr 0#64
    let sAct  := mkX86State mHi {} __NR_rt_sigaction 10#64 hiPtr 0#64 8#64
    let sUtim := mkX86State mHi {} __NR_utimensat 0#64 0#64 hiPtr 0#64
    X86.Syscall.standard sMask (retState sMask (-EFAULT)) ∧
    X86.Syscall.standard sAlt  (retState sAlt  (-EFAULT)) ∧
    X86.Syscall.standard sAct  (retState sAct  (-EFAULT)) ∧
    X86.Syscall.standard sUtim (retState sUtim (-EFAULT)) := by
  intro hiPtr mHi sMask sAlt sAct sUtim
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr ?_
    rw [retState_eq_applySyscallResult sMask rfl]
    unfold liftRel AsmCore.SyscallHandlerRel.ofFn AsmCore.execRtSigprocmask
    rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
    have h1 : (8#64 != 8#64) = false := by decide
    have h2 : (hiPtr != 0#64 && !decide (hiPtr.toNat + 8 ≤ x86Abi.userVaLimit.toNat)) = true := by decide
    simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]; rfl
  · refine (dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr ?_
    rw [retState_eq_applySyscallResult sAlt rfl]
    unfold liftRel AsmCore.SyscallHandlerRel.ofFn AsmCore.execSigaltstack
    rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
    have h1 : (hiPtr != 0#64 && (!decide (hiPtr.toNat + 24 ≤ x86Abi.userVaLimit.toNat) ||
        !mHi.allPerm (·.r) hiPtr 24)) = true := by decide
    simp only [h1, ↓reduceIte]; rfl
  · refine (dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr ?_
    rw [retState_eq_applySyscallResult sAct rfl]
    unfold liftRel AsmCore.SyscallHandlerRel.ofFn AsmCore.execRtSigaction
    rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
    have h1 : (8#64 != 8#64) = false := by decide
    have h2 : (hiPtr != 0#64 && (!decide (hiPtr.toNat + 32 ≤ x86Abi.userVaLimit.toNat) ||
        !mHi.allPerm (·.r) hiPtr 32)) = true := by decide
    simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]; rfl
  · refine (dispatch_iff (readReg64_rax_mkX86State ..) rfl).mpr ?_
    rw [retState_eq_applySyscallResult sUtim rfl]
    unfold liftRel AsmCore.SyscallHandlerRel.ofFn AsmCore.execUtimensat
    rw [x86Args_mkX86State, mem_mkX86State, os_mkX86State]
    have h1 : (hiPtr == 0#64) = false := by decide
    have h2 : (!decide (hiPtr.toNat + 16 ≤ x86Abi.userVaLimit.toNat)) = true := by decide
    simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]; rfl

end X86.Testing.Regression.SyscallParityAndMm
