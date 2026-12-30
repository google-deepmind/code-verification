/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted
import Arm64.Trusted.Process

/-!
# Relational Syscall Rejection, Determinism, & Demonic Nondeterminism Tests (`Arm64.Testing.Regression.RelationalSyscalls`)

Kernel-checked regression suite covering all 14 relational Linux AArch64 syscalls (`mmap`, `mremap`,
`getrandom`, `clock_gettime`, `sched_getaffinity`, `pread64`, `readlinkat`, `getdents64`, `ppoll`,
`connect`, `sendto`, `recvfrom`, `getsockopt`, `shutdown`):
1. **Negative rejection tests (`¬ exec*Rel s bad`)**: verify that invalid post-states (overlapping
   or misaligned mappings, out-of-range bases, wrong `physMemAvail`, non-zeroed pages, spurious OOM,
   wrong `getrandom` lengths/returns, `tv_nsec ≥ 10^9`, all-zero `cpumask`, `EINVAL`-vs-`ENOMEM`
   ordering, opaque `pread64` length/buffer/offset violations, opaque `readlinkat` NUL bytes/length,
   `getdents64` permutation acceptance and non-permutation rejection, `ppoll` zero-timeout probe
   invariants, `nfds = 0` positive-timeout outcomes, and bogus socket `revents`, `connect` invalid
   errno/TCP overwrite/peer mismatch, `sendto` length/memory invariance, `recvfrom` length/buffer
   bounds, `getsockopt` `optlen`/`soErr` invariants, and `shutdown` `AF_UNIX`/invalid `how`
   rejections) are strictly rejected by the trusted relations.
2. **Error-branch uniqueness tests (`∀ s', exec*Rel s s' → ...`)**: verify that deterministic
   `-errno` and fail-closed `.Exception` trap paths across all 14 handlers have a unique successor.
3. **Demonic `StepReaches` / `ProcessRunsTo` nondeterminism tests**: concrete AArch64 `SVC #0`
   programs proving both positive reachability when all branches are handled and negative
   disproofs (`¬ StepReaches` and `¬ ProcessRunsTo`) when even a single valid nondeterministic
   branch (`getrandom` byte value, `mremap` `-ENOMEM`, `connect` sync errno, `recvfrom` `MSG_TRUNC`,
   `ppoll` `-EINTR`) violates the postcondition or faults.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Arm64.Testing.Regression.RelationalSyscalls

open Arm64 Arm64.Process

/-! ## Shared Helpers -/

private def mkSyscallState (mem : Memory) (physMem : Nat)
    (nr x0 x1 x2 x3 x4 x5 : BitVec 64) : State :=
  let s0 : State := {
    pc := 0x10000#64
    mem := mem
    status := .Running
    os := { physMemAvail := physMem }
  }
  (((((((s0.writeReg64 .x8 nr).writeReg64 .x0 x0).writeReg64 .x1 x1).writeReg64 .x2 x2).writeReg64
    .x3 x3).writeReg64 .x4 x4).writeReg64 .x5 x5)

private def mkSyscallStateFs (mem : Memory) (fs : FsState) (physMem : Nat)
    (nr x0 x1 x2 x3 x4 x5 : BitVec 64) : State :=
  let s0 : State := {
    pc := 0x10000#64
    mem := mem
    status := .Running
    os := { physMemAvail := physMem, fs := fs }
  }
  (((((((s0.writeReg64 .x8 nr).writeReg64 .x0 x0).writeReg64 .x1 x1).writeReg64 .x2 x2).writeReg64
    .x3 x3).writeReg64 .x4 x4).writeReg64 .x5 x5)

private def MAX_ERRNO : BitVec 64 := 4095#64

private theorem isSocketErrno_bounds {e : BitVec 64} (he : IsSocketErrno e) :
    1 ≤ e.toNat ∧ e.toNat ≤ MAX_ERRNO.toNat := by
  unfold IsSocketErrno at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem neg_errno_msb {e : BitVec 64}
    (hlo : 1 ≤ e.toNat) (hhi : e.toNat ≤ MAX_ERRNO.toNat) :
    (-e).getLsbD 63 = true := by
  unfold MAX_ERRNO at hhi
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, BitVec.toNat_neg]
  have : (4095#64 : BitVec 64).toNat = 4095 := rfl
  have : (2 ^ 64 - e.toNat) % 2 ^ 64 / 2 ^ 63 % 2 = 1 := by omega
  simp [this]

private def loadRwBytes (base : BitVec 64) (bs : List (BitVec 8)) (m : Memory) : Memory :=
  let arr := bs.toArray
  ⟨fun a =>
    let i := (a - base).toNat
    if h : i < arr.size then some (some (Perm.rw, {}), arr[i]) else m.cells a⟩

private theorem neg_errno_ne_ofNat {e : BitVec 64} {n : Nat}
    (hlo : 1 ≤ e.toNat) (hhi : e.toNat ≤ MAX_ERRNO.toNat) (hn : n ≤ INT_MAX) :
    -e ≠ BitVec.ofNat 64 n := by
  unfold MAX_ERRNO at hhi
  unfold INT_MAX at hn
  bv_omega

private def loopbackPeer : SockaddrIn :=
  { addr := 0x7f000001#32, port := 0x1f90#16 }

private def loopbackSockaddrIn : List (BitVec 8) :=
  [2#8, 0#8, 0x1f#8, 0x90#8, 0x7f#8, 0x00#8, 0x00#8, 0x01#8,
   0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]

private def altPeer : SockaddrIn :=
  { addr := 0x0a000001#32, port := 0x270f#16 }

private theorem allPerm_iff_forall {V : Type} (m : Mem V) (p : Option Perm → Bool)
    (base : BitVec 64) (n : Nat) :
    m.allPerm p base n = true ↔
      ∀ i, i < n → p (m.perm (base + BitVec.ofNat 64 i)) = true := by
  induction n generalizing base with
  | zero => simp [Mem.allPerm]
  | succ k ih =>
    simp only [Mem.allPerm, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hrest⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ j =>
        have hstep := hrest j (by omega)
        have haddr : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by bv_omega
        rwa [haddr] at hstep
    · intro hall
      refine ⟨by simpa using hall 0 (by omega), fun j hj => ?_⟩
      have haddr : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by bv_omega
      rw [haddr]
      exact hall (j + 1) (by omega)

private theorem allPerm_eq_false_of_exists {V : Type} (m : Mem V) (p : Option Perm → Bool)
    (base : BitVec 64) (n i : Nat) (hi : i < n)
    (hfalse : p (m.perm (base + BitVec.ofNat 64 i)) = false) :
    m.allPerm p base n = false := by
  cases h : m.allPerm p base n
  · rfl
  · have ht := (allPerm_iff_forall m p base n).mp h i hi
    rw [hfalse] at ht; cases ht

private theorem allAnon_iff_forall (m : Memory) (base : BitVec 64) (n : Nat) :
    m.allAnon base n = true ↔
      ∀ i, i < n → m.isAnon (base + BitVec.ofNat 64 i) = true := by
  induction n generalizing base with
  | zero => simp [Mem.allAnon]
  | succ k ih =>
    simp only [Mem.allAnon, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hrest⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ j =>
        have hstep := hrest j (by omega)
        have haddr : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by bv_omega
        rwa [haddr] at hstep
    · intro hall
      refine ⟨by simpa using hall 0 (by omega), fun j hj => ?_⟩
      have haddr : base + 1#64 + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (j + 1) := by bv_omega
      rw [haddr]
      exact hall (j + 1) (by omega)

private theorem validMmapAddr_unmapped_at {m : Memory} {base : BitVec 64} {size : Nat}
    (hv : ValidMmapAddr m base size) {i : Nat} (hi : i < size) :
    (m.perm (base + BitVec.ofNat 64 i)).mapped = false := by
  have h := (allPerm_iff_forall m (fun p => !p.mapped) base size).mp hv.2.2.2.2.2 i hi
  simpa using h

private theorem perm_mapZero_empty (b : BitVec 64) (sz : Nat) (a : BitVec 64) :
    ((Mem.empty : Memory).mapZero b sz).perm a = if (a - b).toNat < sz then some Perm.rw else none := by
  by_cases h : (a - b).toNat < sz
  · simp only [Mem.mapZero, Mem.perm, Mem.empty, h, decide_true, Bool.true_and, ↓reduceIte]
    rfl
  · simp only [Mem.mapZero, Mem.perm, Mem.empty, h, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]

private theorem isAnon_mapZero_empty (b : BitVec 64) (sz : Nat) (a : BitVec 64) :
    ((Mem.empty : Memory).mapZero b sz).isAnon a = if (a - b).toNat < sz then true else false := by
  by_cases h : (a - b).toNat < sz
  · simp only [Mem.mapZero, Mem.isAnon, Mem.perm, Mem.empty, h, decide_true, Bool.true_and,
      ↓reduceIte, VmMeta.defaultMeta]
    rfl
  · simp only [Mem.mapZero, Mem.isAnon, Mem.perm, Mem.empty, h, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]

private theorem perm_mapZero_ne (m : Memory) (b : BitVec 64) (sz : Nat) (a : BitVec 64)
    (h : ¬ (a - b).toNat < sz) : (m.mapZero b sz).perm a = m.perm a := by
  simp only [Mem.mapZero, Mem.perm, h, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem isAnon_mapZero_ne (m : Memory) (b : BitVec 64) (sz : Nat) (a : BitVec 64)
    (h : ¬ (a - b).toNat < sz) : (m.mapZero b sz).isAnon a = m.isAnon a := by
  simp only [Mem.mapZero, Mem.isAnon, h, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem readReg64_writeReg64_advancePC_x0 (s : State) (v : BitVec 64) :
    ((s.writeReg64 .x0 v).advancePC).readReg64 .x0 = v := by
  simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]

private theorem mkSyscallState_readReg32_x1 (m : Memory) (pm : Nat) (nr x0 x1 x2 x3 x4 x5 : BitVec 64) :
    (mkSyscallState m pm nr x0 x1 x2 x3 x4 x5).readReg32 .x1 = x1.truncate 32 := by
  simp [mkSyscallState, CpuState.readReg32, CpuState.readReg64, CpuState.writeReg64,
    RegFile.read, RegFile.write]

private theorem canMap_empty (base : BitVec 64) (n : Nat) :
    (Mem.empty : Memory).canMap base n = true := by
  rw [Mem.canMap, allPerm_iff_forall]
  intro i _; rfl

private theorem execExit_def (s : State) :
    execExit s = s.setStatus (.Exited (s.readReg64 Reg.x0 &&& 0xff#64)) := rfl

private theorem execMmapAt_def (s : State) (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (baseMem : Memory := s.mem) (reclaimed : Nat := 0)
    (hrlim : s.os.rlimits = {} := by rfl) :
    execMmapAt s base size prot baseMem reclaimed =
      if prot == MMAP_PROT_NONE then
        let os1 := if reclaimed == 0 then s.os else s.os.setPhysMemAvail (s.physMemAvail + reclaimed)
        let os' := (os1.setVmAccounting (s.os.totalVm + size) (s.os.dataVm)).clearStackRange base size
        (({ (s.setMem ((baseMem.mapZero base size).setPermNonFrozen base size Perm.protNone)) with os := os' }).writeReg64 Reg.x0 base).advancePC
      else if prot == MMAP_PROT_READ then
        let os1 := if reclaimed == 0 then s.os else s.os.setPhysMemAvail (s.physMemAvail + reclaimed)
        let os' := (os1.setVmAccounting (s.os.totalVm + size) (s.os.dataVm)).clearStackRange base size
        (({ (s.setMem ((baseMem.mapZero base size).setPermNonFrozen base size Perm.ro)) with os := os' }).writeReg64 Reg.x0 base).advancePC
      else if !decide (size ≤ s.physMemAvail + reclaimed) then
        s.setStatus .OutOfMemory
      else
        let os' := ((s.os.setPhysMemAvail (s.physMemAvail + reclaimed - size)).setVmAccounting
          (s.os.totalVm + size) (s.os.dataVm + size)).clearStackRange base size
        (({ (s.setMem (baseMem.mapZero base size)) with os := os' }).writeReg64 Reg.x0 base).advancePC := by
  unfold execMmapAt AsmCore.execMmapAt
  have hAs : ∀ d, s.os.rlimitAsExceeded d = false := fun d => by
    simp [LinuxOsState.rlimitAsExceeded, hrlim]
  have hData : ∀ d, s.os.rlimitDataExceeded d = false := fun d => by
    simp [LinuxOsState.rlimitDataExceeded, hrlim]
  rw [show s.os.physMemAvail = s.physMemAvail from rfl]
  by_cases h1 : (prot == MMAP_PROT_NONE) = true
  · simp only [h1, ↓reduceIte, hAs, Bool.and_false, Bool.false_eq_true, Nat.sub_zero]
    by_cases h2 : (reclaimed == 0) = true <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · by_cases h1r : (prot == MMAP_PROT_READ) = true
    · simp only [h1, h1r, ↓reduceIte, hAs, Bool.and_false, Bool.false_eq_true, Nat.sub_zero]
      by_cases h2 : (reclaimed == 0) = true <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] <;> rfl
    · simp only [h1, h1r, Bool.false_eq_true, ↓reduceIte, hAs, hData, Bool.and_false, Bool.or_self, Nat.sub_zero]
      by_cases h2 : (!decide (size ≤ s.physMemAvail + reclaimed)) = true <;>
        simp only [h2, Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem execClockGettimeRel_def (s s' : State) :
    execClockGettimeRel s s' =
      let clk := s.readReg32 Reg.x0
      let tp  := s.readReg64 Reg.x1
      if clk.toNat > 7 then
        s' = s.setStatus (.Exception "unmodeled clock_gettime clockid")
      else if !decide (tp.toNat + 16 ≤ USER_VA_LIMIT) then
        s' = (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
      else if !s.mem.canWrite tp 16 then
        if s.mem.canWrite tp 1 then
          s' = s.setStatus (.Exception "unmodeled clock_gettime partial-fault tp")
        else
          s' = (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
      else
        ∃ ts : Timespec,
          s' = ((s.setMem (s.mem.writeBytes tp (encodeTimespec ts))).writeReg64 Reg.x0 0#64).advancePC := by
  unfold execClockGettimeRel AsmCore.execClockGettimeRel
  dsimp only [arm64Abi, arm64Args, CpuState.readReg32]
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  rfl

private theorem execGetrandomRel_def (s s' : State) :
    execGetrandomRel s s' =
      let buf   := s.readReg64 Reg.x0
      let count := s.readReg64 Reg.x1
      let flags := s.readReg32 Reg.x2
      if (flags &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
          (flags &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE) then
        s' = (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
      else if count.toNat > MAX_RW_COUNT then
        s' = s.setStatus (.Exception "unmodeled getrandom count > MAX_RW_COUNT (short read)")
      else if count == 0#64 then
        if !decide (buf.toNat ≤ USER_VA_LIMIT) then
          s' = (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
        else
          s' = (s.writeReg64 Reg.x0 0#64).advancePC
      else if !s.mem.canWrite buf count.toNat then
        if !s.mem.canWrite buf 1 then
          s' = (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
        else
          s' = s.setStatus (.Exception "unmodeled getrandom partial-fault short read")
      else
        ∃ bytes : List (BitVec 8), bytes.length = count.toNat ∧
          s' = ((s.setMem (s.mem.writeBytes buf bytes)).writeReg64 Reg.x0 count).advancePC := by
  unfold execGetrandomRel AsmCore.execGetrandomRel
  dsimp only [arm64Abi, arm64Args, CpuState.readReg32]
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  rfl

private theorem execSchedGetaffinityRel_def (s s' : State) :
    execSchedGetaffinityRel s s' =
      let pid   := s.readReg32 Reg.x0
      let len32 := s.readReg32 Reg.x1
      let mask  := s.readReg64 Reg.x2
      if (len32 * 8#32) == 0#32 || (len32 &&& 7#32) != 0#32 then
        s' = (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
      else
        ∃ nrCpuIds : Nat, 1 ≤ nrCpuIds ∧ nrCpuIds ≤ 8192 ∧
          if (len32 * 8#32).toNat < nrCpuIds then
            s' = (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
          else
            s' = (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC ∨
            if pid.slt 0#32 then
              s' = (s.writeReg64 Reg.x0 (-ESRCH)).advancePC
            else if pid != 0#32 && pid != 1#32 then
              s' = s.setStatus (.Exception "unmodeled sched_getaffinity pid")
            else
              s' = (s.writeReg64 Reg.x0 (-EPERM)).advancePC ∨
              let cpumaskSize := ((nrCpuIds + 63) / 64) * 8
              let retlen := min len32.toNat cpumaskSize
              if !decide (mask.toNat + retlen ≤ USER_VA_LIMIT) || !s.mem.canWrite mask retlen then
                if !decide (mask.toNat + retlen ≤ USER_VA_LIMIT) || !s.mem.canWrite mask 1 then
                  s' = (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
                else
                  s' = s.setStatus (.Exception "unmodeled sched_getaffinity partial-fault copy_to_user")
              else
                ∃ words : List (BitVec 64),
                  let outBytes := encodeSchedAffinityMask nrCpuIds words (retlen / 8)
                  s' = ((s.setMem (s.mem.writeBytes mask outBytes)).writeReg64
                    Reg.x0 (BitVec.ofNat 64 retlen)).advancePC := by
  unfold execSchedGetaffinityRel AsmCore.execSchedGetaffinityRel
  dsimp only [liftRel, arm64Abi, arm64Args, CpuState.readReg32]
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  rfl

private theorem execMmapRel_def (s s' : State) :
    execMmapRel s s' =
      let len := (s.readReg64 Reg.x1).toNat
      let prot := s.readReg64 Reg.x2
      let flags := s.readReg64 Reg.x3
      if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE && prot != MMAP_PROT_READ) ||
          !mmapFlagsSupported flags ||
          s.readReg64 Reg.x5 != 0#64 then
        s' = s.setStatus (.Exception "unmodeled mmap (only anonymous private mappings, PROT_NONE, PROT_READ, or PROT_READ|PROT_WRITE)")
      else if len == 0 then
        s' = (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
      else if !decide (len ≤ 2 ^ 64 - PAGE_SIZE) then
        s' = (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
      else if (flags &&& MAP_FIXED_NOREPLACE) != 0#64 then
        let addr := s.readReg64 Reg.x0
        let size := pageAlignUp len
        if !decide (addr.toNat + size ≤ 2 ^ 48) then
          s' = (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
        else if addr.toNat % PAGE_SIZE != 0 then
          s' = (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
        else if addr.toNat < MMAP_MIN_ADDR then
          if !s.mem.canMap addr size then
            s' = (s.writeReg64 Reg.x0 (-EPERM)).advancePC ∨
            s' = (s.writeReg64 Reg.x0 (-EACCES)).advancePC ∨
            s' = (s.writeReg64 Reg.x0 (-EEXIST)).advancePC
          else
            s' = s.setStatus (.Exception "unmodeled MAP_FIXED_NOREPLACE address below MMAP_MIN_ADDR")
        else if !s.mem.canMap addr size then
          s' = (s.writeReg64 Reg.x0 (-EEXIST)).advancePC
        else
          s' = execMmapAt s addr size prot
      else if (flags &&& MAP_FIXED) != 0#64 then
        let addr := s.readReg64 Reg.x0
        let size := pageAlignUp len
        if addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR ||
            !decide (addr.toNat + size ≤ 2 ^ 48) then
          s' = s.setStatus (.Exception "unmodeled MAP_FIXED address")
        else if !s.mem.allPerm (fun p => !p.frozen) addr size then
          s' = s.setStatus (.Exception "MAP_FIXED on frozen memory")
        else
          let oldMapped := s.mem.countPerm (fun p => p.mapped) addr size
          let oldData := s.mem.countDataRw s.os.isStackByte addr size
          let reclaimed := s.mem.countRw addr size
          s' = applySyscallResult s (AsmCore.execMmapAt s.mem s.os addr size prot (s.mem.unmapNonFrozen addr size) reclaimed oldMapped oldData)
      else
        let size := pageAlignUp len
        (∃ base, ValidMmapAddr s.mem base size ∧ s' = execMmapAt s base size prot) ∨
        ((¬ ∃ base, ValidMmapAddr s.mem base size) ∧ s' = s.setStatus .OutOfMemory) := rfl

private theorem execMremapRel_def (s s' : State) :
    execMremapRel s s' =
      let oldAddr := untaggedAddr (s.readReg64 Reg.x0)
      let oldLen  := (s.readReg64 Reg.x1).toNat
      let newLen  := (s.readReg64 Reg.x2).toNat
      let flags   := s.readReg64 Reg.x3
      if flags != 0#64 && flags != MREMAP_MAYMOVE then
        s' = s.setStatus (.Exception "unmodeled mremap flags")
      else if oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 || !decide (newLen ≤ USER_VA_LIMIT) then
        s' = (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
      else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - PAGE_SIZE) then
        s' = s.setStatus (.Exception "unmodeled mremap (old_size == 0)")
      else
        s' = (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC ∨
        let oldAligned := pageAlignUp oldLen
        let newAligned := pageAlignUp newLen
        if !decide (oldAddr.toNat + oldAligned ≤ USER_VA_LIMIT) then
          if !decide (oldAddr.toNat < USER_VA_LIMIT) || s.mem.canMap oldAddr PAGE_SIZE then
            s' = (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
          else if newAligned == oldAligned then
            s' = (s.writeReg64 Reg.x0 oldAddr).advancePC
          else if decide (newAligned < oldAligned) then
            s' = (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
          else
            s' = (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
        else if !s.mem.allPerm (fun p => !p.frozen) oldAddr oldAligned then
          s' = s.setStatus (.Exception "mremap on frozen memory")
        else if s.mem.canMap oldAddr oldAligned then
          s' = (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
        else if !s.mem.allPerm (· == some Perm.rw) oldAddr oldAligned then
          s' = s.setStatus (.Exception "unmodeled mremap (range not uniformly PROT_READ|PROT_WRITE)")
        else if !s.mem.allAnon oldAddr oldAligned then
          s' = s.setStatus (.Exception "unmodeled mremap on non-anonymous memory")
        else
          s' = (s.writeReg64 Reg.x0 EFAULT_RET).advancePC ∨
          let isStackVma := s.os.isStackByte oldAddr
          if flags == 0#64 then
            if decide (newAligned ≤ oldAligned) then
              let shrink := oldAligned - newAligned
              let shrinkData := s.mem.countDataRw s.os.isStackByte (oldAddr + BitVec.ofNat 64 newAligned) shrink
              let mem' := s.mem.remapRw oldAddr oldAligned oldAddr newAligned
              let os' := ((s.os.setPhysMemAvail (s.physMemAvail + oldAligned - newAligned)).setVmAccounting
                (s.os.totalVm - shrink) (s.os.dataVm - shrinkData)).clearStackRange (oldAddr + BitVec.ofNat 64 newAligned) shrink
              s' = (({ (s.setMem mem') with os := os' }).writeReg64 Reg.x0 oldAddr).advancePC
            else if !decide (oldAddr.toNat + newAligned ≤ USER_VA_LIMIT) ||
                !s.mem.canMap (oldAddr + BitVec.ofNat 64 oldAligned) (newAligned - oldAligned) then
              s' = (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
            else if s.os.rlimitAsExceeded (newAligned - oldAligned) ||
                (!isStackVma && s.os.rlimitDataExceeded (newAligned - oldAligned)) then
              s' = (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
            else if !decide (newAligned ≤ s.physMemAvail + oldAligned) then
              s' = s.setStatus .OutOfMemory
            else
              let delta := newAligned - oldAligned
              let dataDelta := if isStackVma then 0 else delta
              let mem' := s.mem.remapRw oldAddr oldAligned oldAddr newAligned
              let os' := ((s.os.setPhysMemAvail (s.physMemAvail + oldAligned - newAligned)).setVmAccounting
                (s.os.totalVm + delta) (s.os.dataVm + dataDelta)).remapStackRange oldAddr oldAligned oldAddr newAligned isStackVma
              s' = (({ (s.setMem mem') with os := os' }).writeReg64 Reg.x0 oldAddr).advancePC
          else if decide (oldAligned < newAligned) &&
              (s.os.rlimitAsExceeded (newAligned - oldAligned) ||
                (!isStackVma && s.os.rlimitDataExceeded (newAligned - oldAligned))) then
            s' = (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
          else
            let mUnmapped := s.mem.unmapNonFrozen oldAddr oldAligned
            let newTotal :=
              if decide (oldAligned ≤ newAligned) then s.os.totalVm + (newAligned - oldAligned)
              else s.os.totalVm - (oldAligned - newAligned)
            let newData :=
              if decide (oldAligned ≤ newAligned) then
                s.os.dataVm + (if isStackVma then 0 else newAligned - oldAligned)
              else
                s.os.dataVm - s.mem.countDataRw s.os.isStackByte (oldAddr + BitVec.ofNat 64 newAligned) (oldAligned - newAligned)
            (∃ newBase, ValidMmapAddr mUnmapped newBase newAligned ∧
              s' = (if !decide (newAligned ≤ s.physMemAvail + oldAligned) then
                s.setStatus .OutOfMemory
              else
                let mem' := s.mem.remapRw oldAddr oldAligned newBase newAligned
                let os' := ((s.os.setPhysMemAvail (s.physMemAvail + oldAligned - newAligned)).setVmAccounting
                  newTotal newData).remapStackRange oldAddr oldAligned newBase newAligned isStackVma
                (({ (s.setMem mem') with os := os' }).writeReg64 Reg.x0 newBase).advancePC)) ∨
            ((¬ ∃ newBase, ValidMmapAddr mUnmapped newBase newAligned) ∧
              s' = (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC) := by
  unfold execMremapRel AsmCore.execMremapRel
  dsimp only [arm64Abi, arm64Args]
  have h1 : ∀ (newBase : BitVec 64) (os' : LinuxOsState),
      applySyscallResult s
        (if !decide (pageAlignUp (s.readReg64 Reg.x2).toNat ≤ s.os.physMemAvail + pageAlignUp (s.readReg64 Reg.x1).toNat) then
          AsmCore.SyscallResult.oom s.mem s.os
        else
          AsmCore.SyscallResult.retVal
            (s.mem.remapRw (untaggedAddr (s.readReg64 Reg.x0)) (pageAlignUp (s.readReg64 Reg.x1).toNat)
              newBase (pageAlignUp (s.readReg64 Reg.x2).toNat))
            os'
            newBase) =
      (if !decide (pageAlignUp (s.readReg64 Reg.x2).toNat ≤ s.physMemAvail + pageAlignUp (s.readReg64 Reg.x1).toNat) then
        s.setStatus .OutOfMemory
      else
        (({ (s.setMem (s.mem.remapRw (untaggedAddr (s.readReg64 Reg.x0)) (pageAlignUp (s.readReg64 Reg.x1).toNat)
          newBase (pageAlignUp (s.readReg64 Reg.x2).toNat))) with os := os' }).writeReg64
          Reg.x0 newBase).advancePC) := fun newBase os' => by
    rw [show s.os.physMemAvail = s.physMemAvail from rfl]
    by_cases h2 : (!decide (pageAlignUp (s.readReg64 Reg.x2).toNat ≤
        s.physMemAvail + pageAlignUp (s.readReg64 Reg.x1).toNat)) = true <;>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] <;> rfl
  simp only [h1]
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  rfl

private theorem readReg64_execMmapAt_rw (s : State) (base : BitVec 64) (size : Nat)
    (hrun : s.status = .Running) (hmem : size ≤ s.physMemAvail)
    (hrlim : s.os.rlimits = {} := by rfl) :
    (execMmapAt s base size MMAP_PROT_RW).readReg64 .x0 = base ∧
    (execMmapAt s base size MMAP_PROT_RW).physMemAvail = s.physMemAvail - size ∧
    (execMmapAt s base size MMAP_PROT_RW).status = .Running := by
  have hne : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := by decide
  have hner : (MMAP_PROT_RW == MMAP_PROT_READ) = false := by decide
  have hle : (!decide (size ≤ s.physMemAvail + 0)) = false := by
    simp only [Nat.add_zero, hmem, decide_true, Bool.not_true]
  rw [execMmapAt_def (hrlim := hrlim)]
  simp only [hne, hner, Bool.false_eq_true, ↓reduceIte, hle]
  refine ⟨?_, ?_, ?_⟩
  · simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
  · change s.physMemAvail + 0 - size = s.physMemAvail - size; omega
  · simpa [CpuState.advancePC, CpuState.writeReg64, CpuState.setMem] using hrun

private theorem execMmapAt_rw_oom (s : State) (base : BitVec 64) (size : Nat)
    (hoom : ¬ size ≤ s.physMemAvail) (hrlim : s.os.rlimits = {} := by rfl) :
    execMmapAt s base size MMAP_PROT_RW = s.setStatus .OutOfMemory := by
  have hne : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := by decide
  have hner : (MMAP_PROT_RW == MMAP_PROT_READ) = false := by decide
  have hle : (!decide (size ≤ s.physMemAvail + 0)) = true := by
    simp only [Nat.add_zero, hoom, decide_false, Bool.not_false]
  rw [execMmapAt_def (hrlim := hrlim)]
  simp only [hne, hner, Bool.false_eq_true, ↓reduceIte, hle]

/-! ## 1. Negative Rejection Tests (`¬ exec*Rel s bad`) -/

/-! ### 1a. `execMmapRel` Rejections -/

private theorem execMmapRel_nonfixed_rw_elim {m : Memory} {physMem : Nat} {bad : State}
    (hrel : execMmapRel
      (mkSyscallState m physMem SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64)
      bad) :
    (∃ base, ValidMmapAddr m base 4096 ∧
      bad = execMmapAt
        (mkSyscallState m physMem SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64)
        base 4096 MMAP_PROT_RW) ∨
    ((¬ ∃ base, ValidMmapAddr m base 4096) ∧
      bad = (mkSyscallState m physMem SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64).setStatus .OutOfMemory) := by
  let s := mkSyscallState m physMem SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
  change execMmapRel s bad at hrel
  rw [execMmapRel_def] at hrel
  have hx1 : s.readReg64 .x1 = 4096#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx2 : s.readReg64 .x2 = MMAP_PROT_RW := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx3 : s.readReg64 .x3 = MMAP_FLAGS_PRIVATE_ANON := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx5 : s.readReg64 .x5 = 0#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hmem : s.mem = m := rfl
  have hsz : pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
  rw [hx1, hx2, hx3, hx5] at hrel
  simp only [
    show ((MMAP_PROT_RW != MMAP_PROT_RW && MMAP_PROT_RW != MMAP_PROT_NONE &&
        MMAP_PROT_RW != MMAP_PROT_READ) ||
      !mmapFlagsSupported MMAP_FLAGS_PRIVATE_ANON ||
      0#64 != 0#64) = false by decide,
    show ((4096#64 : BitVec 64).toNat == 0) = false by decide,
    show (!decide ((4096#64 : BitVec 64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false by decide,
    show ((MMAP_FLAGS_PRIVATE_ANON &&& MAP_FIXED_NOREPLACE) != 0#64) = false by decide,
    show ((MMAP_FLAGS_PRIVATE_ANON &&& MAP_FIXED) != 0#64) = false by decide,
    Bool.false_eq_true, ↓reduceIte, hsz, hmem] at hrel
  exact hrel

/-- `execMmapRel` rejects non-fixed placement overlapping an already-mapped page. -/
theorem mmap_rejects_overlapping :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let bad := execMmapAt s 0x20000#64 4096 MMAP_PROT_RW
    ¬ execMmapRel s bad := by
  intro m0 s bad hrel
  rcases execMmapRel_nonfixed_rw_elim hrel with ⟨base, hvalid, heq⟩ | ⟨_, hoom⟩
  · have hx0 : bad.readReg64 .x0 = 0x20000#64 := by decide
    rw [heq, (readReg64_execMmapAt_rw s base 4096 rfl (by decide)).1] at hx0
    subst hx0
    have hunmap := validMmapAddr_unmapped_at hvalid (i := 0) (by decide)
    have hmapped : (m0.perm (0x20000#64 + BitVec.ofNat 64 0)).mapped = true := by decide
    rw [hmapped] at hunmap; cases hunmap
  · have hstat : bad.status = .Running := by decide
    rw [hoom] at hstat; cases hstat

/-- `execMmapRel` rejects misaligned base address (`0x20001`). -/
theorem mmap_rejects_misaligned :
    let s := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let bad := execMmapAt s 0x20001#64 4096 MMAP_PROT_RW
    ¬ execMmapRel s bad := by
  intro s bad hrel
  rcases execMmapRel_nonfixed_rw_elim hrel with ⟨base, hvalid, heq⟩ | ⟨_, hoom⟩
  · have hx0 : bad.readReg64 .x0 = 0x20001#64 := by decide
    rw [heq, (readReg64_execMmapAt_rw s base 4096 rfl (by decide)).1] at hx0
    subst hx0
    have halign := hvalid.2.2.2.1; revert halign; decide
  · have hstat : bad.status = .Running := by decide
    rw [hoom] at hstat; cases hstat

/-- `execMmapRel` rejects base below `MMAP_MIN_ADDR` (`0x1000 < 0x10000`). -/
theorem mmap_rejects_below_min_addr :
    let s := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let bad := execMmapAt s 0x1000#64 4096 MMAP_PROT_RW
    ¬ execMmapRel s bad := by
  intro s bad hrel
  rcases execMmapRel_nonfixed_rw_elim hrel with ⟨base, hvalid, heq⟩ | ⟨_, hoom⟩
  · have hx0 : bad.readReg64 .x0 = 0x1000#64 := by decide
    rw [heq, (readReg64_execMmapAt_rw s base 4096 rfl (by decide)).1] at hx0
    subst hx0
    have hlo := hvalid.2.2.1; revert hlo; decide
  · have hstat : bad.status = .Running := by decide
    rw [hoom] at hstat; cases hstat

/-- `execMmapRel` rejects `base + size > USER_VA_LIMIT`. -/
theorem mmap_rejects_above_user_va_limit :
    let s := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let bad := execMmapAt s (BitVec.ofNat 64 USER_VA_LIMIT) 4096 MMAP_PROT_RW
    ¬ execMmapRel s bad := by
  intro s bad hrel
  rcases execMmapRel_nonfixed_rw_elim hrel with ⟨base, hvalid, heq⟩ | ⟨_, hoom⟩
  · have hx0 : bad.readReg64 .x0 = BitVec.ofNat 64 USER_VA_LIMIT := by decide
    rw [heq, (readReg64_execMmapAt_rw s base 4096 rfl (by decide)).1] at hx0
    subst hx0
    have hhi := hvalid.2.2.2.2.1; revert hhi; decide
  · have hstat : bad.status = .Running := by decide
    rw [hoom] at hstat; cases hstat

/-- `execMmapRel` rejects wrong `physMemAvail` deduction on `PROT_RW`. -/
theorem mmap_rejects_wrong_physMem :
    let s := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let bad := (execMmapAt s 0x20000#64 4096 MMAP_PROT_RW).setPhysMemAvail 65536
    ¬ execMmapRel s bad := by
  intro s bad hrel
  rcases execMmapRel_nonfixed_rw_elim hrel with ⟨base, _, heq⟩ | ⟨_, hoom⟩
  · have hpm : bad.physMemAvail = 65536 := rfl
    rw [heq, (readReg64_execMmapAt_rw s base 4096 rfl (by decide)).2.1] at hpm
    revert hpm; decide
  · have hstat : bad.status = .Running := by decide
    rw [hoom] at hstat; cases hstat

/-- `execMmapRel` rejects non-zeroed bytes in the newly mapped region. -/
theorem mmap_rejects_nonzero_bytes :
    let s := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let good := execMmapAt s 0x20000#64 4096 MMAP_PROT_RW
    let bad := good.setMem (good.mem.write8 0x20000#64 0x42#8)
    ¬ execMmapRel s bad := by
  intro s good bad hrel
  rcases execMmapRel_nonfixed_rw_elim hrel with ⟨base, _, heq⟩ | ⟨_, hoom⟩
  · have hx0 : bad.readReg64 .x0 = 0x20000#64 := by decide
    rw [heq, (readReg64_execMmapAt_rw s base 4096 rfl (by decide)).1] at hx0
    subst hx0
    have hb : bad.mem.read8 0x20000#64 = 0x42#8 := by decide
    rw [heq] at hb
    have hz : (execMmapAt s 0x20000#64 4096 MMAP_PROT_RW).mem.read8 0x20000#64 = 0#8 := by decide
    rw [hz] at hb; cases hb
  · have hstat : bad.status = .Running := by decide
    rw [hoom] at hstat; cases hstat

/-- `execMmapRel` rejects `.OutOfMemory` when a `ValidMmapAddr` exists and `size ≤ physMemAvail`. -/
theorem mmap_rejects_spurious_oom :
    let s := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    ¬ execMmapRel s (s.setStatus .OutOfMemory) := by
  intro s hrel
  rcases execMmapRel_nonfixed_rw_elim hrel with ⟨base, _, heq⟩ | ⟨hnone, _⟩
  · have hstat : (s.setStatus .OutOfMemory).status = .OutOfMemory := rfl
    rw [heq, (readReg64_execMmapAt_rw s base 4096 rfl (by decide)).2.2] at hstat
    cases hstat
  · exact hnone ⟨0x20000#64, by decide, by decide, by decide, by decide, by decide,
      canMap_empty 0x20000#64 4096⟩

/-- `execMmapRel` rejects `PROT_RW` succeeding when `size > physMemAvail`. -/
theorem mmap_rejects_rw_over_budget :
    let s := mkSyscallState Mem.empty 2048 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let bad := (((s.setMem (s.mem.mapZero 0x20000#64 4096)).setPhysMemAvail 0).writeReg64 .x0 0x20000#64).advancePC
    ¬ execMmapRel s bad := by
  intro s bad hrel
  rcases execMmapRel_nonfixed_rw_elim hrel with ⟨base, _, heq⟩ | ⟨_, hoom⟩
  · have hstat : bad.status = .Running := by decide
    rw [heq, execMmapAt_rw_oom s base 4096 (by decide)] at hstat
    cases hstat
  · have hstat : bad.status = .Running := by decide
    rw [hoom] at hstat; cases hstat

/-! ### 1b. `execMremapRel` Rejections -/

private theorem mremap_single_page_guards (m : Memory)
    (hpage : ∀ a, (a - 0x20000#64).toNat < 4096 → m.perm a = some Perm.rw ∧ m.isAnon a = true) :
    m.allPerm (fun p => !p.frozen) 0x20000#64 4096 = true ∧
    m.canMap 0x20000#64 4096 = false ∧
    m.allPerm (· == some Perm.rw) 0x20000#64 4096 = true ∧
    m.allAnon 0x20000#64 4096 = true := by
  have hlt : ∀ i, i < 4096 → ((0x20000#64 + BitVec.ofNat 64 i) - 0x20000#64).toNat < 4096 := by
    intro i hi
    have hsub : (0x20000#64 + BitVec.ofNat 64 i) - 0x20000#64 = BitVec.ofNat 64 i := by bv_omega
    rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [allPerm_iff_forall]; intro i hi
    rw [(hpage _ (hlt i hi)).1]; rfl
  · rw [Mem.canMap]
    apply allPerm_eq_false_of_exists _ _ 0x20000#64 4096 0 (by omega)
    rw [(hpage _ (hlt 0 (by omega))).1]; rfl
  · rw [allPerm_iff_forall]; intro i hi
    rw [(hpage _ (hlt i hi)).1]; rfl
  · rw [allAnon_iff_forall]; intro i hi
    exact (hpage _ (hlt i hi)).2

private theorem mremap_flags0_grow_elim {m : Memory} {bad : State}
    (hpage : ∀ a, (a - 0x20000#64).toNat < 4096 → m.perm a = some Perm.rw ∧ m.isAnon a = true)
    (hrel : execMremapRel
      (mkSyscallState m 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 0#64 0#64 0#64) bad) :
    let s := mkSyscallState m 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 0#64 0#64 0#64
    bad = (s.writeReg64 .x0 (-ENOMEM)).advancePC ∨
    bad = (s.writeReg64 .x0 EFAULT_RET).advancePC ∨
    (if !m.canMap 0x21000#64 4096 then
      bad = (s.writeReg64 .x0 (-ENOMEM)).advancePC
    else
      ∃ os', os'.physMemAvail = 65536 + 4096 - 8192 ∧
        bad = (({ (s.setMem (m.remapRw 0x20000#64 4096 0x20000#64 8192)) with os := os' }).writeReg64 .x0 0x20000#64).advancePC) := by
  let s := mkSyscallState m 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 0#64 0#64 0#64
  change execMremapRel s bad at hrel
  rw [execMremapRel_def] at hrel
  have hx0 : s.readReg64 .x0 = 0x20000#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx1 : s.readReg64 .x1 = 4096#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx2 : s.readReg64 .x2 = 8192#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx3 : s.readReg64 .x3 = 0#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hmem : s.mem = m := rfl
  have hpm : s.physMemAvail = 65536 := rfl
  have hu : untaggedAddr 0x20000#64 = 0x20000#64 := by decide
  have ha1 : pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
  have ha2 : pageAlignUp (8192#64 : BitVec 64).toNat = 8192 := by decide
  have ⟨hg1, hg2, hg3, hg4⟩ := mremap_single_page_guards m hpage
  rw [hx0, hx1, hx2, hx3] at hrel
  simp only [
    show (0#64 != 0#64 && 0#64 != MREMAP_MAYMOVE) = false by decide,
    hu,
    show ((0x20000#64 : BitVec 64).toNat % PAGE_SIZE != 0 || (8192#64 : BitVec 64).toNat == 0 ||
      !decide ((8192#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = false by decide,
    show ((4096#64 : BitVec 64).toNat == 0 || !decide ((4096#64 : BitVec 64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false by decide,
    Bool.false_eq_true, ↓reduceIte, ha1, ha2, hmem, hpm] at hrel
  rcases hrel with hen | hrest
  · exact Or.inl hen
  · simp only [
      show (!decide ((0x20000#64 : BitVec 64).toNat + 4096 ≤ USER_VA_LIMIT)) = false by decide,
      hg1, hg2, hg3, hg4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
    rcases hrest with hef | hok
    · exact Or.inr (Or.inl hef)
    · simp only [
        show ((0#64 : BitVec 64) == 0#64) = true by decide,
        show decide (8192 ≤ 4096) = false by decide,
        show (!decide ((0x20000#64 : BitVec 64).toNat + 8192 ≤ USER_VA_LIMIT)) = false by decide,
        show (0x20000#64 + BitVec.ofNat 64 4096) = 0x21000#64 by decide,
        show 8192 - 4096 = 4096 by decide,
        show s.os.rlimitAsExceeded 4096 = false from rfl,
        show s.os.rlimitDataExceeded 4096 = false from rfl,
        show (!decide (8192 ≤ 65536 + 4096)) = false by decide,
        Bool.and_false, Bool.or_self, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hcm : (!m.canMap 0x21000#64 4096) = true
      · simp only [hcm, ↓reduceIte] at hok ⊢
        exact Or.inr (Or.inr hok)
      · simp only [hcm, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        exact Or.inr (Or.inr ⟨_, rfl, hok⟩)

/-- `execMremapRel` with `flags = 0` rejects relocating to a different address (`0x40000 ≠ 0x20000`). -/
theorem mremap_flags0_rejects_relocation :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 0#64 0#64 0#64
    let bad := (((s.setMem (s.mem.remapRw 0x20000#64 4096 0x40000#64 8192)).setPhysMemAvail
      (65536 + 4096 - 8192)).writeReg64 .x0 0x40000#64).advancePC
    ¬ execMremapRel s bad := by
  intro m0 s bad hrel
  have hpage : ∀ a, (a - 0x20000#64).toNat < 4096 → m0.perm a = some Perm.rw ∧ m0.isAnon a = true := by
    intro a ha
    exact ⟨by rw [perm_mapZero_empty]; simp only [ha, ↓reduceIte],
      by rw [isAnon_mapZero_empty]; simp only [ha, ↓reduceIte]⟩
  have hret : bad.readReg64 .x0 = 0x40000#64 := readReg64_writeReg64_advancePC_x0 _ _
  rcases mremap_flags0_grow_elim hpage hrel with hen | hef | hok
  · rw [hen, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · rw [hef, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · generalize m0.canMap 0x21000#64 4096 = cm at hok
    cases cm
    · simp only [Bool.not_false, ↓reduceIte] at hok
      rw [hok, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨_, _, hok⟩
      rw [hok, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)

/-- `execMremapRel` with `flags = 0` rejects growing into adjacent mapped memory. -/
theorem mremap_flags0_rejects_grow_into_mapped :
    let m0 := (Mem.empty.mapZero 0x20000#64 4096).mapZero 0x21000#64 4096
    let s := mkSyscallState m0 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 0#64 0#64 0#64
    let bad := (((s.setMem (s.mem.remapRw 0x20000#64 4096 0x20000#64 8192)).setPhysMemAvail
      (65536 + 4096 - 8192)).writeReg64 .x0 0x20000#64).advancePC
    ¬ execMremapRel s bad := by
  intro m0 s bad hrel
  have hpage : ∀ a, (a - 0x20000#64).toNat < 4096 → m0.perm a = some Perm.rw ∧ m0.isAnon a = true := by
    intro a ha
    have hdisj : ¬ (a - 0x21000#64).toNat < 4096 := by bv_omega
    exact ⟨by rw [perm_mapZero_ne _ _ _ _ hdisj, perm_mapZero_empty]; simp only [ha, ↓reduceIte],
      by rw [isAnon_mapZero_ne _ _ _ _ hdisj, isAnon_mapZero_empty]; simp only [ha, ↓reduceIte]⟩
  have hblocked : m0.canMap 0x21000#64 4096 = false := by
    rw [Mem.canMap]
    apply allPerm_eq_false_of_exists _ _ 0x21000#64 4096 0 (by omega)
    decide
  have hret : bad.readReg64 .x0 = 0x20000#64 := readReg64_writeReg64_advancePC_x0 _ _
  rcases mremap_flags0_grow_elim hpage hrel with hen | hef | hok
  · rw [hen, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · rw [hef, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · simp only [hblocked, Bool.not_false, ↓reduceIte] at hok
    rw [hok, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)

private theorem mremap_maymove_elim {m : Memory} {bad : State}
    (hpage : ∀ a, (a - 0x20000#64).toNat < 4096 → m.perm a = some Perm.rw ∧ m.isAnon a = true)
    (hrel : execMremapRel
      (mkSyscallState m 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 MREMAP_MAYMOVE 0#64 0#64) bad) :
    let s := mkSyscallState m 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 MREMAP_MAYMOVE 0#64 0#64
    bad = (s.writeReg64 .x0 (-ENOMEM)).advancePC ∨
    bad = (s.writeReg64 .x0 EFAULT_RET).advancePC ∨
    (∃ newBase os', ValidMmapAddr (m.unmapNonFrozen 0x20000#64 4096) newBase 8192 ∧
      os'.physMemAvail = 65536 + 4096 - 8192 ∧
      bad = (({ (s.setMem (m.remapRw 0x20000#64 4096 newBase 8192)) with os := os' }).writeReg64 .x0 newBase).advancePC) := by
  let s := mkSyscallState m 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 MREMAP_MAYMOVE 0#64 0#64
  change execMremapRel s bad at hrel
  rw [execMremapRel_def] at hrel
  have hx0 : s.readReg64 .x0 = 0x20000#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx1 : s.readReg64 .x1 = 4096#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx2 : s.readReg64 .x2 = 8192#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx3 : s.readReg64 .x3 = MREMAP_MAYMOVE := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hmem : s.mem = m := rfl
  have hpm : s.physMemAvail = 65536 := rfl
  have hu : untaggedAddr 0x20000#64 = 0x20000#64 := by decide
  have ha1 : pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
  have ha2 : pageAlignUp (8192#64 : BitVec 64).toNat = 8192 := by decide
  have ⟨hg1, hg2, hg3, hg4⟩ := mremap_single_page_guards m hpage
  rw [hx0, hx1, hx2, hx3] at hrel
  simp only [
    show (MREMAP_MAYMOVE != 0#64 && MREMAP_MAYMOVE != MREMAP_MAYMOVE) = false by decide,
    hu,
    show ((0x20000#64 : BitVec 64).toNat % PAGE_SIZE != 0 || (8192#64 : BitVec 64).toNat == 0 ||
      !decide ((8192#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = false by decide,
    show ((4096#64 : BitVec 64).toNat == 0 || !decide ((4096#64 : BitVec 64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false by decide,
    Bool.false_eq_true, ↓reduceIte, ha1, ha2, hmem, hpm] at hrel
  rcases hrel with hen | hrest
  · exact Or.inl hen
  · simp only [
      show (!decide ((0x20000#64 : BitVec 64).toNat + 4096 ≤ USER_VA_LIMIT)) = false by decide,
      hg1, hg2, hg3, hg4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
    rcases hrest with hef | hok
    · exact Or.inr (Or.inl hef)
    · simp only [show (MREMAP_MAYMOVE == 0#64) = false by decide,
        show 8192 - 4096 = 4096 by decide,
        show s.os.rlimitAsExceeded 4096 = false from rfl,
        show s.os.rlimitDataExceeded 4096 = false from rfl,
        show (!decide (8192 ≤ 65536 + 4096)) = false by decide,
        Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨newBase, hvalid, heq⟩ | ⟨_, henomem⟩
      · exact Or.inr (Or.inr ⟨newBase, _, hvalid, rfl, heq⟩)
      · exact Or.inl henomem

/-- `execMremapRel` with `MREMAP_MAYMOVE` rejects landing on an overlapping page (`0x40000`). -/
theorem mremap_maymove_rejects_overlapping :
    let m0 := (Mem.empty.mapZero 0x20000#64 4096).mapZero 0x40000#64 4096
    let s := mkSyscallState m0 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 MREMAP_MAYMOVE 0#64 0#64
    let bad := (((s.setMem (s.mem.remapRw 0x20000#64 4096 0x40000#64 8192)).setPhysMemAvail
      (65536 + 4096 - 8192)).writeReg64 .x0 0x40000#64).advancePC
    ¬ execMremapRel s bad := by
  intro m0 s bad hrel
  have hpage : ∀ a, (a - 0x20000#64).toNat < 4096 → m0.perm a = some Perm.rw ∧ m0.isAnon a = true := by
    intro a ha
    have hdisj : ¬ (a - 0x40000#64).toNat < 4096 := by bv_omega
    exact ⟨by rw [perm_mapZero_ne _ _ _ _ hdisj, perm_mapZero_empty]; simp only [ha, ↓reduceIte],
      by rw [isAnon_mapZero_ne _ _ _ _ hdisj, isAnon_mapZero_empty]; simp only [ha, ↓reduceIte]⟩
  have hret : bad.readReg64 .x0 = 0x40000#64 := readReg64_writeReg64_advancePC_x0 _ _
  rcases mremap_maymove_elim hpage hrel with hen | hef | ⟨newBase, _, hvalid, _, heq⟩
  · rw [hen, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · rw [hef, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · rw [heq, readReg64_writeReg64_advancePC_x0] at hret; subst hret
    have hunmap := validMmapAddr_unmapped_at hvalid (i := 0) (by omega)
    have hmapped : ((m0.unmapNonFrozen 0x20000#64 4096).perm (0x40000#64 + BitVec.ofNat 64 0)).mapped = true := by
      decide
    rw [hmapped] at hunmap; cases hunmap

/-- `execMremapRel` with `MREMAP_MAYMOVE` rejects a misaligned destination (`0x40001`). -/
theorem mremap_maymove_rejects_misaligned :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 MREMAP_MAYMOVE 0#64 0#64
    let bad := (((s.setMem (s.mem.remapRw 0x20000#64 4096 0x40001#64 8192)).setPhysMemAvail
      (65536 + 4096 - 8192)).writeReg64 .x0 0x40001#64).advancePC
    ¬ execMremapRel s bad := by
  intro m0 s bad hrel
  have hpage : ∀ a, (a - 0x20000#64).toNat < 4096 → m0.perm a = some Perm.rw ∧ m0.isAnon a = true := by
    intro a ha
    exact ⟨by rw [perm_mapZero_empty]; simp only [ha, ↓reduceIte],
      by rw [isAnon_mapZero_empty]; simp only [ha, ↓reduceIte]⟩
  have hret : bad.readReg64 .x0 = 0x40001#64 := readReg64_writeReg64_advancePC_x0 _ _
  rcases mremap_maymove_elim hpage hrel with hen | hef | ⟨newBase, _, hvalid, _, heq⟩
  · rw [hen, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · rw [hef, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · rw [heq, readReg64_writeReg64_advancePC_x0] at hret; subst hret
    have halign := hvalid.2.2.2.1; revert halign; decide

/-- `execMremapRel` rejects wrong `physMemAvail` accounting on `MREMAP_MAYMOVE`. -/
theorem mremap_rejects_wrong_physMem :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_MREMAP 0x20000#64 4096#64 8192#64 MREMAP_MAYMOVE 0#64 0#64
    let bad := (((s.setMem (s.mem.remapRw 0x20000#64 4096 0x40000#64 8192)).setPhysMemAvail
      65536).writeReg64 .x0 0x40000#64).advancePC
    ¬ execMremapRel s bad := by
  intro m0 s bad hrel
  have hpage : ∀ a, (a - 0x20000#64).toNat < 4096 → m0.perm a = some Perm.rw ∧ m0.isAnon a = true := by
    intro a ha
    exact ⟨by rw [perm_mapZero_empty]; simp only [ha, ↓reduceIte],
      by rw [isAnon_mapZero_empty]; simp only [ha, ↓reduceIte]⟩
  have hret : bad.readReg64 .x0 = 0x40000#64 := readReg64_writeReg64_advancePC_x0 _ _
  have hpm : bad.physMemAvail = 65536 := rfl
  rcases mremap_maymove_elim hpage hrel with hen | hef | ⟨_, os', _, hpm', heq⟩
  · rw [hen, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · rw [hef, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · rw [heq] at hpm
    change os'.physMemAvail = 65536 at hpm
    omega

/-- `execMremapRel` checks `EINVAL` (unaligned `oldAddr`) strictly BEFORE the nondeterministic
    `-ENOMEM` branch. -/
theorem mremap_unaligned_rejects_enomem :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_MREMAP 0x20001#64 4096#64 4096#64 0#64 0#64 0#64
    let bad := (s.writeReg64 .x0 (-ENOMEM)).advancePC
    ¬ execMremapRel s bad := by
  intro m0 s bad hrel
  rw [execMremapRel_def] at hrel
  have hx0 : s.readReg64 .x0 = 0x20001#64 := by decide
  have hx2 : s.readReg64 .x2 = 4096#64 := by decide
  have hx3 : s.readReg64 .x3 = 0#64 := by decide
  rw [hx0, hx2, hx3] at hrel
  simp only [
    show (0#64 != 0#64 && 0#64 != MREMAP_MAYMOVE) = false by decide,
    show ((untaggedAddr 0x20001#64).toNat % PAGE_SIZE != 0 || (4096#64 : BitVec 64).toNat == 0 ||
      !decide ((4096#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = true by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  have hret : bad.readReg64 .x0 = -ENOMEM := by decide
  rw [hrel] at hret; revert hret; decide

/-! ### 1c. `execGetrandomRel` Rejections -/

private theorem writeBytes_read8_outside (m : Memory) (base a : BitVec 64) (bs : List (BitVec 8))
    (hout : ∀ i, i < bs.length → a ≠ base + BitVec.ofNat 64 i) :
    (m.writeBytes base bs).read8 a = m.read8 a := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih =>
    have h0 : a ≠ base := by simpa using hout 0 (by simp)
    have hrest : ∀ i, i < rest.length → a ≠ (base + 1#64) + BitVec.ofNat 64 i := by
      intro i hi
      have haddr : base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by bv_omega
      rw [haddr]
      exact hout (i + 1) (by simp; omega)
    simp only [Mem.writeBytes]
    rw [ih (m.write8 base b) (base + 1#64) hrest]
    simp [Mem.read8, Mem.write8, h0]

/-- `execGetrandomRel` rejects modifying bytes outside `[buf, buf + count)`. -/
theorem getrandom_rejects_extra_byte_written :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_GETRANDOM 0x20000#64 2#64 0#64 0#64 0#64 0#64
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 [1#8, 2#8, 3#8])).writeReg64 .x0 2#64).advancePC
    ¬ execGetrandomRel s bad := by
  intro m0 s bad hrel
  rw [execGetrandomRel_def] at hrel
  have hx0 : s.readReg64 .x0 = 0x20000#64 := by decide
  have hx1 : s.readReg64 .x1 = 2#64 := by decide
  have hx2 : s.readReg32 .x2 = 0#32 := by decide
  rw [hx0, hx1, hx2] at hrel
  simp only [
    show ((0#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (0#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = false by decide,
    show ¬ ((2#64 : BitVec 64).toNat > MAX_RW_COUNT) by decide,
    show ((2#64 : BitVec 64) == 0#64) = false by decide,
    show (!s.mem.canWrite 0x20000#64 (2#64 : BitVec 64).toNat) = false by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with ⟨bytes, hlen, heq⟩
  have hb2 : bad.mem.read8 0x20002#64 = 3#8 := by decide
  rw [heq] at hb2
  have hout : (s.mem.writeBytes 0x20000#64 bytes).read8 0x20002#64 = s.mem.read8 0x20002#64 := by
    apply writeBytes_read8_outside
    intro i hi
    have hi2 : i < 2 := by rw [hlen] at hi; simpa using hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
  have hzero : s.mem.read8 0x20002#64 = 0#8 := by decide
  change (s.mem.writeBytes 0x20000#64 bytes).read8 0x20002#64 = 3#8 at hb2
  rw [hout, hzero] at hb2; cases hb2

/-- `execGetrandomRel` rejects returning `X0 ≠ count`. -/
theorem getrandom_rejects_wrong_return :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_GETRANDOM 0x20000#64 4#64 0#64 0#64 0#64 0#64
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 [1#8, 2#8, 3#8, 4#8])).writeReg64 .x0 3#64).advancePC
    ¬ execGetrandomRel s bad := by
  intro m0 s bad hrel
  rw [execGetrandomRel_def] at hrel
  have hx0 : s.readReg64 .x0 = 0x20000#64 := by decide
  have hx1 : s.readReg64 .x1 = 4#64 := by decide
  have hx2 : s.readReg32 .x2 = 0#32 := by decide
  rw [hx0, hx1, hx2] at hrel
  simp only [
    show ((0#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (0#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = false by decide,
    show ¬ ((4#64 : BitVec 64).toNat > MAX_RW_COUNT) by decide,
    show ((4#64 : BitVec 64) == 0#64) = false by decide,
    show (!s.mem.canWrite 0x20000#64 (4#64 : BitVec 64).toNat) = false by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with ⟨bytes, _, heq⟩
  have hret : bad.readReg64 .x0 = 3#64 := by decide
  rw [heq] at hret
  have h4 : (((s.setMem (s.mem.writeBytes 0x20000#64 bytes)).writeReg64 .x0 4#64).advancePC).readReg64 .x0 = 4#64 := by
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
  rw [h4] at hret; cases hret

/-- `execGetrandomRel` rejects non-`EFAULT` return on an unwritable buffer. -/
theorem getrandom_rejects_non_efault_unwritable :
    let s := mkSyscallState Mem.empty 65536 SYS_GETRANDOM 0x20000#64 4#64 0#64 0#64 0#64 0#64
    let bad := (s.writeReg64 .x0 4#64).advancePC
    ¬ execGetrandomRel s bad := by
  intro s bad hrel
  rw [execGetrandomRel_def] at hrel
  have hx0 : s.readReg64 .x0 = 0x20000#64 := by decide
  have hx1 : s.readReg64 .x1 = 4#64 := by decide
  have hx2 : s.readReg32 .x2 = 0#32 := by decide
  rw [hx0, hx1, hx2] at hrel
  simp only [
    show ((0#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (0#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = false by decide,
    show ¬ ((4#64 : BitVec 64).toNat > MAX_RW_COUNT) by decide,
    show ((4#64 : BitVec 64) == 0#64) = false by decide,
    show (!s.mem.canWrite 0x20000#64 (4#64 : BitVec 64).toNat) = true by decide,
    show (!s.mem.canWrite 0x20000#64 1) = true by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  have hret : bad.readReg64 .x0 = 4#64 := by decide
  rw [hrel] at hret; revert hret; decide

/-! ### 1d. `execClockGettimeRel` Rejections -/

private theorem read8_write8_eq (m : Memory) (a : BitVec 64) (b : BitVec 8) :
    (m.write8 a b).read8 a = b := by
  simp [Mem.read8, Mem.write8]

private theorem read8_write8_ne (m : Memory) (a a' : BitVec 64) (b : BitVec 8) (h : a' ≠ a) :
    (m.write8 a b).read8 a' = m.read8 a' := by
  simp [Mem.read8, Mem.write8, h]

private theorem read64_writeBytes_leBytes64_single (m : Memory) (addr w : BitVec 64) :
    (m.writeBytes addr (leBytes64 w)).read64 addr = w := by
  have h1 : addr + 1#64 + 1#64 = addr + 2#64 := by bv_omega
  have h2 : addr + 2#64 + 1#64 = addr + 3#64 := by bv_omega
  have h3 : addr + 3#64 + 1#64 = addr + 4#64 := by bv_omega
  have h4 : addr + 4#64 + 1#64 = addr + 5#64 := by bv_omega
  have h5 : addr + 5#64 + 1#64 = addr + 6#64 := by bv_omega
  have h6 : addr + 6#64 + 1#64 = addr + 7#64 := by bv_omega
  have hwb : m.writeBytes addr (leBytes64 w) =
      ((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8)) := by
    simp only [leBytes64, Mem.writeBytes, h1, h2, h3, h4, h5, h6]
  unfold Mem.read64
  rw [hwb, BitVec.add_zero]
  have hb0 : (((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8))).read8 addr =
      w.extractLsb' 0 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_eq]
  have hb1 : (((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8))).read8 (addr + 1#64) =
      w.extractLsb' 8 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_eq]
  have hb2 : (((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8))).read8 (addr + 2#64) =
      w.extractLsb' 16 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_eq]
  have hb3 : (((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8))).read8 (addr + 3#64) =
      w.extractLsb' 24 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_eq]
  have hb4 : (((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8))).read8 (addr + 4#64) =
      w.extractLsb' 32 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_eq]
  have hb5 : (((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8))).read8 (addr + 5#64) =
      w.extractLsb' 40 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_eq]
  have hb6 : (((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8))).read8 (addr + 6#64) =
      w.extractLsb' 48 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_eq]
  have hb7 : (((((((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).write8
        (addr + 4#64) (w.extractLsb' 32 8)).write8 (addr + 5#64) (w.extractLsb' 40 8)).write8
        (addr + 6#64) (w.extractLsb' 48 8)).write8 (addr + 7#64) (w.extractLsb' 56 8))).read8 (addr + 7#64) =
      w.extractLsb' 56 8 := by
    rw [read8_write8_eq]
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  · by_cases h1 : i < 16
    · simp [h0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h2 : i < 24
      · simp [h0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega,
          show 16 + (i - 8 - 8) = i by omega]
      · by_cases h3 : i < 32
        · simp [h0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
            show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases h4 : i < 40
          · simp [h0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
              show ¬ i - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
              show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases h5 : i < 48
            · simp [h0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                show i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases h6 : i < 56
              · simp [h0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                  show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                  show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · simp [h0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                  show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                  show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                  show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem read64_writeBytes_encodeSchedAffinityMask_one (m : Memory) (addr : BitVec 64)
    (nrCpuIds : Nat) (words : List (BitVec 64)) :
    (m.writeBytes addr (encodeSchedAffinityMask nrCpuIds words 1)).read64 addr ≠ 0#64 := by
  unfold encodeSchedAffinityMask
  have hrange1 : List.range 1 = [0] := rfl
  rw [hrange1]
  simp only [List.map_cons, List.map_nil, Nat.zero_mul, Nat.sub_zero, List.all, Bool.and_true]
  generalize (words.getD 0 0#64 &&&
    if (nrCpuIds == 0) = true then 0#64
    else if nrCpuIds ≥ 64 then BitVec.allOnes 64 else (1#64 <<< nrCpuIds) - 1#64) = w0
  by_cases hw0 : w0 = 0#64
  · have hbeq : (w0 == 0#64) = true := beq_iff_eq.mpr hw0
    simp only [hbeq, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [read64_writeBytes_leBytes64_single, hw0]
    decide
  · have hbeq : (w0 == 0#64) = false := beq_eq_false_iff_ne.mpr hw0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [read64_writeBytes_leBytes64_single]
    exact hw0

private theorem writeBytes_append (m : Memory) (base : BitVec 64) (xs ys : List (BitVec 8)) :
    m.writeBytes base (xs ++ ys) = (m.writeBytes base xs).writeBytes (base + BitVec.ofNat 64 xs.length) ys := by
  induction xs generalizing m base with
  | nil => simp [Mem.writeBytes]
  | cons x rest ih =>
    simp only [List.cons_append, Mem.writeBytes, List.length_cons]
    rw [ih (m.write8 base x) (base + 1#64)]
    have hadd : base + 1#64 + BitVec.ofNat 64 rest.length = base + BitVec.ofNat 64 (rest.length + 1) := by
      bv_omega
    rw [hadd]

/-- `execClockGettimeRel` rejects `tv_nsec ≥ 1_000_000_000`. -/
theorem clock_gettime_rejects_nsec_overflow :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_CLOCK_GETTIME 1#64 0x20000#64 0#64 0#64 0#64 0#64
    let badBytes := leBytes64 123#64 ++ leBytes64 1000000000#64
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 badBytes)).writeReg64 .x0 0#64).advancePC
    ¬ execClockGettimeRel s bad := by
  intro m0 s badBytes bad hrel
  rw [execClockGettimeRel_def] at hrel
  have hx0 : s.readReg32 .x0 = 1#32 := by decide
  have hx1 : s.readReg64 .x1 = 0x20000#64 := by decide
  rw [hx0, hx1] at hrel
  simp only [
    show ¬ ((1#32 : BitVec 32).toNat > 7) by decide,
    show (!decide ((0x20000#64 : BitVec 64).toNat + 16 ≤ USER_VA_LIMIT)) = false by decide,
    show (!s.mem.canWrite 0x20000#64 16) = false by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with ⟨ts, heq⟩
  have hn : bad.mem.read64 (0x20000#64 + 8#64) = 1000000000#64 := by decide
  rw [heq] at hn
  change (s.mem.writeBytes 0x20000#64 (encodeTimespec ts)).read64 (0x20000#64 + 8#64) = 1000000000#64 at hn
  unfold encodeTimespec at hn
  rw [writeBytes_append] at hn
  have hlen8 : (leBytes64 ts.sec).length = 8 := rfl
  rw [hlen8, read64_writeBytes_leBytes64_single] at hn
  have hval := congrArg BitVec.toNat hn
  have hlt : ts.nsec.val < 1000000000 := ts.nsec.isLt
  simp [BitVec.toNat_ofNat] at hval; omega

/-- `execClockGettimeRel` rejects non-zero return value on a writable buffer. -/
theorem clock_gettime_rejects_nonzero_ret :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_CLOCK_GETTIME 0#64 0x20000#64 0#64 0#64 0#64 0#64
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 (encodeTimespec {}))).writeReg64 .x0 1#64).advancePC
    ¬ execClockGettimeRel s bad := by
  intro m0 s bad hrel
  rw [execClockGettimeRel_def] at hrel
  have hx0 : s.readReg32 .x0 = 0#32 := by decide
  have hx1 : s.readReg64 .x1 = 0x20000#64 := by decide
  rw [hx0, hx1] at hrel
  simp only [
    show ¬ ((0#32 : BitVec 32).toNat > 7) by decide,
    show (!decide ((0x20000#64 : BitVec 64).toNat + 16 ≤ USER_VA_LIMIT)) = false by decide,
    show (!s.mem.canWrite 0x20000#64 16) = false by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with ⟨ts, heq⟩
  have hret : bad.readReg64 .x0 = 1#64 := by decide
  rw [heq] at hret
  have h0 : (((s.setMem (s.mem.writeBytes 0x20000#64 (encodeTimespec ts))).writeReg64 .x0 0#64).advancePC).readReg64 .x0 = 0#64 := by
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
  rw [h0] at hret; cases hret

/-- `execClockGettimeRel` rejects non-`EFAULT` return on an unwritable buffer. -/
theorem clock_gettime_rejects_non_efault_unwritable :
    let s := mkSyscallState Mem.empty 65536 SYS_CLOCK_GETTIME 0#64 0x20000#64 0#64 0#64 0#64 0#64
    let bad := (s.writeReg64 .x0 0#64).advancePC
    ¬ execClockGettimeRel s bad := by
  intro s bad hrel
  rw [execClockGettimeRel_def] at hrel
  have hx0 : s.readReg32 .x0 = 0#32 := by decide
  have hx1 : s.readReg64 .x1 = 0x20000#64 := by decide
  rw [hx0, hx1] at hrel
  simp only [
    show ¬ ((0#32 : BitVec 32).toNat > 7) by decide,
    show (!decide ((0x20000#64 : BitVec 64).toNat + 16 ≤ USER_VA_LIMIT)) = false by decide,
    show (!s.mem.canWrite 0x20000#64 16) = true by decide,
    show (s.mem.canWrite 0x20000#64 1) = false by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  have hret : bad.readReg64 .x0 = 0#64 := by decide
  rw [hrel] at hret; revert hret; decide

/-! ### 1e. `execSchedGetaffinityRel` Rejections -/

/-- `execSchedGetaffinityRel` rejects an all-zero `cpumask` (at least one CPU bit must be set). -/
theorem sched_getaffinity_rejects_zero_cpumask :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_SCHED_GETAFFINITY 0#64 8#64 0x20000#64 0#64 0#64 0#64
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 (leBytes64 0#64))).writeReg64 .x0 8#64).advancePC
    ¬ execSchedGetaffinityRel s bad := by
  intro m0 s bad hrel
  rw [execSchedGetaffinityRel_def] at hrel
  have hx0 : s.readReg32 .x0 = 0#32 := by
    simp [s, mkSyscallState, CpuState.readReg32, CpuState.readReg64, CpuState.writeReg64,
      RegFile.read, RegFile.write]
  have hx1 : s.readReg32 .x1 = 8#32 := mkSyscallState_readReg32_x1 ..
  have hx2 : s.readReg64 .x2 = 0x20000#64 := by
    simp [s, mkSyscallState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  rw [hx0, hx1, hx2] at hrel
  have hret : bad.readReg64 .x0 = 8#64 := readReg64_writeReg64_advancePC_x0 _ _
  simp only [show (((8#32 : BitVec 32) * 8#32) == 0#32 || (8#32 &&& 7#32) != 0#32) = false by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with ⟨nrCpuIds, hlo, _, hbody⟩
  by_cases hlt : ((8#32 : BitVec 32) * 8#32).toNat < nrCpuIds
  · simp only [hlt, ↓reduceIte] at hbody
    rw [hbody, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
  · simp only [hlt, ↓reduceIte] at hbody
    rcases hbody with hen | hbody2
    · rw [hen, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
    · simp only [show ((0#32 : BitVec 32).slt 0#32) = false by decide,
        show ((0#32 : BitVec 32) != 0#32 && 0#32 != 1#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte] at hbody2
      rcases hbody2 with hep | hbody3
      · rw [hep, readReg64_writeReg64_advancePC_x0] at hret; exact absurd hret (by decide)
      · have hnrLe : nrCpuIds ≤ 64 := by
          have : ((8#32 : BitVec 32) * 8#32).toNat = 64 := by decide
          omega
        have hretlen : min (8#32 : BitVec 32).toNat (((nrCpuIds + 63) / 64) * 8) = 8 := by
          have h1 : (8#32 : BitVec 32).toNat = 8 := by decide
          have h2 : (nrCpuIds + 63) / 64 = 1 := by omega
          omega
        simp only [hretlen] at hbody3
        have hcw : s.mem.canWrite 0x20000#64 8 = true := by
          rw [Mem.canWrite, allPerm_iff_forall]
          intro i hi
          have hlt2 : ((0x20000#64 + BitVec.ofNat 64 i) - 0x20000#64).toNat < 4096 := by
            have hsub : (0x20000#64 + BitVec.ofNat 64 i) - 0x20000#64 = BitVec.ofNat 64 i := by bv_omega
            rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          change ((m0.perm (0x20000#64 + BitVec.ofNat 64 i)).w &&
            !(m0.perm (0x20000#64 + BitVec.ofNat 64 i)).x) = true
          rw [show m0.perm (0x20000#64 + BitVec.ofNat 64 i) = some Perm.rw by
            rw [perm_mapZero_empty]; simp only [hlt2, ↓reduceIte]]
          rfl
        simp only [hcw, show (!decide ((0x20000#64 : BitVec 64).toNat + 8 ≤ USER_VA_LIMIT)) = false by decide,
          Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hbody3
        rcases hbody3 with ⟨words, heq⟩
        have hword : bad.mem.read64 0x20000#64 = 0#64 :=
          read64_writeBytes_leBytes64_single s.mem 0x20000#64 0#64
        rw [heq] at hword
        exact read64_writeBytes_encodeSchedAffinityMask_one s.mem 0x20000#64 nrCpuIds words hword

/-- `execSchedGetaffinityRel` rejects wrong `retlen` (`X0 = 16` when `len32 = 8`). -/
theorem sched_getaffinity_rejects_wrong_retlen :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_SCHED_GETAFFINITY 0#64 8#64 0x20000#64 0#64 0#64 0#64
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 (leBytes64 1#64))).writeReg64 .x0 16#64).advancePC
    ¬ execSchedGetaffinityRel s bad := by
  intro m0 s bad hrel
  rw [execSchedGetaffinityRel_def] at hrel
  have hx0 : s.readReg32 .x0 = 0#32 := by decide
  have hx1 : s.readReg32 .x1 = 8#32 := by decide
  have hx2 : s.readReg64 .x2 = 0x20000#64 := by decide
  rw [hx0, hx1, hx2] at hrel
  have hret : bad.readReg64 .x0 = 16#64 := by decide
  simp only [show (((8#32 : BitVec 32) * 8#32) == 0#32 || (8#32 &&& 7#32) != 0#32) = false by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with ⟨nrCpuIds, hlo, _, hbody⟩
  by_cases hlt : ((8#32 : BitVec 32) * 8#32).toNat < nrCpuIds
  · simp only [hlt, ↓reduceIte] at hbody
    rw [hbody] at hret; revert hret; decide
  · simp only [hlt, ↓reduceIte] at hbody
    rcases hbody with hen | hbody2
    · rw [hen] at hret; revert hret; decide
    · simp only [show ((0#32 : BitVec 32).slt 0#32) = false by decide,
        show ((0#32 : BitVec 32) != 0#32 && 0#32 != 1#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte] at hbody2
      rcases hbody2 with hep | hbody3
      · rw [hep] at hret; revert hret; decide
      · have hnrLe : nrCpuIds ≤ 64 := by
          have : ((8#32 : BitVec 32) * 8#32).toNat = 64 := by decide
          omega
        have hretlen : min (8#32 : BitVec 32).toNat (((nrCpuIds + 63) / 64) * 8) = 8 := by
          have h1 : (8#32 : BitVec 32).toNat = 8 := by decide
          have h2 : (nrCpuIds + 63) / 64 = 1 := by omega
          omega
        simp only [hretlen] at hbody3
        simp only [show (!decide ((0x20000#64 : BitVec 64).toNat + 8 ≤ USER_VA_LIMIT) ||
          !s.mem.canWrite 0x20000#64 8) = false by decide, Bool.false_eq_true, ↓reduceIte] at hbody3
        rcases hbody3 with ⟨words, heq⟩
        rw [heq] at hret
        have h8 : (((s.setMem (s.mem.writeBytes 0x20000#64
            (encodeSchedAffinityMask nrCpuIds words (8 / 8)))).writeReg64 .x0 (BitVec.ofNat 64 8)).advancePC).readReg64 .x0 = 8#64 := by
          simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
        rw [h8] at hret; cases hret

/-- `execSchedGetaffinityRel` rejects returning `0` instead of `-EINVAL` on misaligned `len32 = 4`. -/
theorem sched_getaffinity_rejects_zero_on_misaligned :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_SCHED_GETAFFINITY 0#64 4#64 0x20000#64 0#64 0#64 0#64
    let bad := (s.writeReg64 .x0 0#64).advancePC
    ¬ execSchedGetaffinityRel s bad := by
  intro m0 s bad hrel
  rw [execSchedGetaffinityRel_def] at hrel
  have hx1 : s.readReg32 .x1 = 4#32 := by decide
  rw [hx1] at hrel
  simp only [show (((4#32 : BitVec 32) * 8#32) == 0#32 || (4#32 &&& 7#32) != 0#32) = true by decide,
    ↓reduceIte] at hrel
  have hret : bad.readReg64 .x0 = 0#64 := by decide
  rw [hrel] at hret; revert hret; decide

private theorem sched_getaffinity_einval_of_bad_len (s s' : State)
    (hlen : ((s.readReg32 .x1 * 8#32) == 0#32 || (s.readReg32 .x1 &&& 7#32) != 0#32) = true)
    (hrel : execSchedGetaffinityRel s s') :
    s' = (s.writeReg64 .x0 (-EINVAL)).advancePC := by
  rw [execSchedGetaffinityRel_def] at hrel
  simp only [hlen, ↓reduceIte] at hrel
  exact hrel

private theorem sched_getaffinity_rejects_zero_of_bad_len (s : State)
    (hlen : ((s.readReg32 .x1 * 8#32) == 0#32 || (s.readReg32 .x1 &&& 7#32) != 0#32) = true) :
    ¬ execSchedGetaffinityRel s (s.writeReg64 .x0 0#64).advancePC := by
  intro hrel
  have hbad := sched_getaffinity_einval_of_bad_len s _ hlen hrel
  have hret := congrArg (fun st => st.readReg64 .x0) hbad
  simp only [readReg64_writeReg64_advancePC_x0] at hret
  exact absurd hret (by decide)

/-- `execSchedGetaffinityRel` rejects returning `0` on wrap-to-zero `(len32 * 8#32) == 0#32`. -/
theorem sched_getaffinity_rejects_zero_on_wrap :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let s := mkSyscallState m0 65536 SYS_SCHED_GETAFFINITY 0#64 0x20000000#64 0x20000#64 0#64 0#64 0#64
    let bad := (s.writeReg64 .x0 0#64).advancePC
    ¬ execSchedGetaffinityRel s bad :=
  sched_getaffinity_rejects_zero_of_bad_len _ (by rw [mkSyscallState_readReg32_x1]; decide)

private theorem readReg64_applySyscallResult_retVal (s : State) (m : Memory) (os : LinuxOsState)
    (v : BitVec 64) :
    (applySyscallResult s (.retVal m os v)).readReg64 .x0 = v := by
  simp [AsmCore.SyscallResult.retVal, CpuState.readReg64, RegFile.read, RegFile.write]

private theorem read16_write16_eq (m : Memory) (addr : BitVec 64) (v : BitVec 16) :
    (m.write16 addr v).read16 addr = v := by
  unfold Mem.read16 Mem.write16
  rw [BitVec.add_zero]
  have hb0 : ((m.write8 addr (v.extractLsb' 0 8)).write8 (addr + 1#64) (v.extractLsb' 8 8)).read8 addr =
      v.extractLsb' 0 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_eq]
  have hb1 : ((m.write8 addr (v.extractLsb' 0 8)).write8 (addr + 1#64) (v.extractLsb' 8 8)).read8 (addr + 1#64) =
      v.extractLsb' 8 8 :=
    read8_write8_eq _ _ _
  rw [hb0, hb1]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  · simp [h0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]

private theorem read32_writeBytes_leBytes32 (m : Memory) (addr : BitVec 64) (w : BitVec 32) :
    (m.writeBytes addr (leBytes32 w)).read32 addr = w := by
  have h1 : addr + 1#64 + 1#64 = addr + 2#64 := by bv_omega
  have h2 : addr + 2#64 + 1#64 = addr + 3#64 := by bv_omega
  have hwb : m.writeBytes addr (leBytes32 w) =
      ((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
        (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)) := by
    simp only [leBytes32, Mem.writeBytes, h1, h2]
  unfold Mem.read32
  rw [hwb, BitVec.add_zero]
  have hb0 : ((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
      (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).read8 addr =
      w.extractLsb' 0 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_eq]
  have hb1 : ((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
      (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).read8 (addr + 1#64) =
      w.extractLsb' 8 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
      read8_write8_eq]
  have hb2 : ((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
      (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).read8 (addr + 2#64) =
      w.extractLsb' 16 8 := by
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_eq]
  have hb3 : ((((m.write8 addr (w.extractLsb' 0 8)).write8 (addr + 1#64) (w.extractLsb' 8 8)).write8
      (addr + 2#64) (w.extractLsb' 16 8)).write8 (addr + 3#64) (w.extractLsb' 24 8)).read8 (addr + 3#64) =
      w.extractLsb' 24 8 :=
    read8_write8_eq _ _ _
  rw [hb0, hb1, hb2, hb3]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  · by_cases h1 : i < 16
    · simp [h0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h2 : i < 24
      · simp [h0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega,
          show 16 + (i - 8 - 8) = i by omega]
      · simp [h0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
          show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

/-! ### 1f. `execPread64Rel` Acceptance & Rejections (`.opaqueFile`) -/

private def opaqueFileFs : FsState :=
  let fs1 : FsState :=
    FsState.ofTree (({} : FsState).tree.setInode 2 (some { mode := 0o644#16, content := .opaqueFile 10 }))
  fs1.setFd 3#64 (some { ino := 2, accMode := .rdonly, offset := 7, kind := .localFile })

private def pread64OpaqueState : State :=
  mkSyscallStateFs (Mem.empty.mapZero 0x20000#64 4096) opaqueFileFs 65536
    SYS_PREAD64 3#64 0x20000#64 4#64 2#64 0#64 0#64

private theorem pread64_opaque_elim {s' : State}
    (hrel : execPread64Rel pread64OpaqueState s') :
    ∃ outBytes : List (BitVec 8), outBytes.length = 4 ∧
      s' = applySyscallResult pread64OpaqueState
        (.retVal (pread64OpaqueState.mem.writeBytes 0x20000#64 outBytes) pread64OpaqueState.os 4#64) := by
  unfold execPread64Rel AsmCore.execPread64Rel at hrel
  have ha0 : (arm64Args pread64OpaqueState).a0 = 3#64 := by decide
  have ha1 : (arm64Args pread64OpaqueState).a1 = 0x20000#64 := by decide
  have ha2 : (arm64Args pread64OpaqueState).a2 = 4#64 := by decide
  have ha3 : (arm64Args pread64OpaqueState).a3 = 2#64 := by decide
  have hfd : pread64OpaqueState.os.fs.lookupFd ((3#64 : BitVec 64).truncate 32) =
      .ok (3#64, { ino := 2, accMode := .rdonly, offset := 7, kind := .localFile }) := by decide
  have hino : pread64OpaqueState.os.fs.tree.inodes 2 =
      some { mode := 0o644#16, content := .opaqueFile 10 } := rfl
  have hcw : pread64OpaqueState.mem.canWrite 0x20000#64 4 = true := by decide
  rw [ha0, ha1, ha2, ha3] at hrel
  dsimp only at hrel
  simp only [
    show ((2#64 : BitVec 64).slt 0#64) = false by decide,
    hfd, hino,
    show (FdKind.localFile == FdKind.oPath) = false by decide,
    show (FdKind.localFile == FdKind.stdio) = false by decide,
    show (FdKind.localFile == FdKind.localDir) = false by decide,
    show (FdKind.localFile == FdKind.localFile || FdKind.localFile == FdKind.memfd) = true by decide,
    show FdAccessMode.rdonly.canRead = true by decide,
    show decide ((0x20000#64 : BitVec 64).toNat + (4#64 : BitVec 64).toNat >
      arm64Abi.userVaLimit.toNat) = false by decide,
    show decide ((2#64 : BitVec 64).toNat + (4#64 : BitVec 64).toNat > MAX_LFS_FILESIZE) = false by decide,
    show min (min (4#64 : BitVec 64).toNat MAX_RW_COUNT) (10 - (2#64 : BitVec 64).toNat) = 4 by decide,
    hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with ⟨outBytes, hlen, heq⟩
  rw [hlen] at heq
  exact ⟨outBytes, hlen, heq⟩

/-- `execPread64Rel` on `.opaqueFile 10` relationally accepts any `outBytes` of length
    `n = min count (sz - pos) = 4` written to `buf`, returning `X0 = 4` with `os` unchanged. -/
theorem pread64_opaque_accepts_arbitrary_bytes (outBytes : List (BitVec 8))
    (hlen : outBytes.length = 4) :
    execPread64Rel pread64OpaqueState
      (applySyscallResult pread64OpaqueState
        (.retVal (pread64OpaqueState.mem.writeBytes 0x20000#64 outBytes)
          pread64OpaqueState.os 4#64)) := by
  unfold execPread64Rel AsmCore.execPread64Rel
  have ha0 : (arm64Args pread64OpaqueState).a0 = 3#64 := by decide
  have ha1 : (arm64Args pread64OpaqueState).a1 = 0x20000#64 := by decide
  have ha2 : (arm64Args pread64OpaqueState).a2 = 4#64 := by decide
  have ha3 : (arm64Args pread64OpaqueState).a3 = 2#64 := by decide
  have hfd : pread64OpaqueState.os.fs.lookupFd ((3#64 : BitVec 64).truncate 32) =
      .ok (3#64, { ino := 2, accMode := .rdonly, offset := 7, kind := .localFile }) := by decide
  have hino : pread64OpaqueState.os.fs.tree.inodes 2 =
      some { mode := 0o644#16, content := .opaqueFile 10 } := rfl
  have hcw : pread64OpaqueState.mem.canWrite 0x20000#64 4 = true := by decide
  rw [ha0, ha1, ha2, ha3]
  dsimp only
  simp only [
    show ((2#64 : BitVec 64).slt 0#64) = false by decide,
    hfd, hino,
    show (FdKind.localFile == FdKind.oPath) = false by decide,
    show (FdKind.localFile == FdKind.stdio) = false by decide,
    show (FdKind.localFile == FdKind.localDir) = false by decide,
    show (FdKind.localFile == FdKind.localFile || FdKind.localFile == FdKind.memfd) = true by decide,
    show FdAccessMode.rdonly.canRead = true by decide,
    show decide ((0x20000#64 : BitVec 64).toNat + (4#64 : BitVec 64).toNat >
      arm64Abi.userVaLimit.toNat) = false by decide,
    show decide ((2#64 : BitVec 64).toNat + (4#64 : BitVec 64).toNat > MAX_LFS_FILESIZE) = false by decide,
    show min (min (4#64 : BitVec 64).toNat MAX_RW_COUNT) (10 - (2#64 : BitVec 64).toNat) = 4 by decide,
    hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨outBytes, hlen, by rw [hlen]⟩

/-- `execPread64Rel` on `.opaqueFile` rejects returning the wrong byte count (`X0 = 3 ≠ 4`). -/
theorem pread64_opaque_rejects_wrong_retlen :
    let s := pread64OpaqueState
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 [1#8, 2#8, 3#8, 4#8])).writeReg64 .x0 3#64).advancePC
    ¬ execPread64Rel s bad := by
  intro s bad hrel
  rcases pread64_opaque_elim hrel with ⟨_, _, heq⟩
  have hret : bad.readReg64 .x0 = 3#64 := readReg64_writeReg64_advancePC_x0 _ _
  rw [heq, readReg64_applySyscallResult_retVal] at hret
  exact absurd hret (by decide)

/-- `execPread64Rel` on `.opaqueFile` rejects writing bytes past `[buf, buf + n)`. -/
theorem pread64_opaque_rejects_out_of_buf_write :
    let s := pread64OpaqueState
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 [1#8, 2#8, 3#8, 4#8, 5#8])).writeReg64 .x0 4#64).advancePC
    ¬ execPread64Rel s bad := by
  intro s bad hrel
  rcases pread64_opaque_elim hrel with ⟨outBytes, hlen, heq⟩
  have hb4 : bad.mem.read8 0x20004#64 = 5#8 := by decide
  rw [heq] at hb4
  change (s.mem.writeBytes 0x20000#64 outBytes).read8 0x20004#64 = 5#8 at hb4
  have hout : (s.mem.writeBytes 0x20000#64 outBytes).read8 0x20004#64 = s.mem.read8 0x20004#64 := by
    apply writeBytes_read8_outside
    intro i hi
    have hi4 : i < 4 := hlen ▸ hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hzero : s.mem.read8 0x20004#64 = 0#8 := by decide
  rw [hout, hzero] at hb4
  cases hb4

/-- `execPread64Rel` on `.opaqueFile` rejects mutating the descriptor file offset. -/
theorem pread64_opaque_rejects_offset_mutation :
    let s := pread64OpaqueState
    let fsMut := opaqueFileFs.setFd 3#64
      (some { ino := 2, accMode := .rdonly, offset := 11, kind := .localFile })
    let bad := (((s.setMem (s.mem.writeBytes 0x20000#64 [1#8, 2#8, 3#8, 4#8])).setFs fsMut).writeReg64 .x0 4#64).advancePC
    ¬ execPread64Rel s bad := by
  intro s fsMut bad hrel
  rcases pread64_opaque_elim hrel with ⟨outBytes, _, heq⟩
  have hoff : (bad.fs.fds 3#64).map (·.offset) = some 11 := by decide
  rw [heq] at hoff
  have horig : ((applySyscallResult s
      (.retVal (s.mem.writeBytes 0x20000#64 outBytes) s.os 4#64)).fs.fds 3#64).map (·.offset) = some 7 := by
    change (opaqueFileFs.fds 3#64).map (·.offset) = some 7
    decide
  rw [horig] at hoff
  cases hoff

/-! ### 1g. `execReadlinkatRel` Rejections (`.opaqueSymlink`) -/

private def opaqueSymlinkFs : FsState :=
  ({} : FsState).setFile "lnk" (some (.opaqueSymlink 4))

private def readlinkatOpaqueMem : Memory :=
  loadRwBytes 0x20100#64 [0x6c#8, 0x6e#8, 0x6b#8, 0#8] (Mem.empty.mapZero 0x20000#64 4096)

private def readlinkatOpaqueState : State :=
  mkSyscallStateFs readlinkatOpaqueMem opaqueSymlinkFs 65536
    SYS_READLINKAT (AT_FDCWD_W32.zeroExtend 64) 0x20100#64 0x20000#64 16#64 0#64 0#64

private theorem readlinkat_opaque_elim {s' : State}
    (hrel : execReadlinkatRel readlinkatOpaqueState s') :
    ∃ outBytes : List (BitVec 8), outBytes.length = 4 ∧ 0#8 ∉ outBytes ∧
      s' = applySyscallResult readlinkatOpaqueState
        (.retVal (readlinkatOpaqueState.mem.writeBytes 0x20000#64 outBytes)
          readlinkatOpaqueState.os 4#64) := by
  unfold execReadlinkatRel AsmCore.execReadlinkatRel at hrel
  have ha0 : (arm64Args readlinkatOpaqueState).a0 = AT_FDCWD_W32.zeroExtend 64 := by decide
  have ha1 : (arm64Args readlinkatOpaqueState).a1 = 0x20100#64 := by decide
  have ha2 : (arm64Args readlinkatOpaqueState).a2 = 0x20000#64 := by decide
  have ha3 : (arm64Args readlinkatOpaqueState).a3 = 16#64 := by decide
  have hrc : readCString readlinkatOpaqueState.mem 0x20100#64 = .ok "lnk" := by decide
  have hdfd : (AT_FDCWD_W32.zeroExtend 64).truncate 32 = AT_FDCWD_W32 := by decide
  have hres : resolveAtPath readlinkatOpaqueState.os.fs AT_FDCWD_W32
      "lnk" false false false false false true = .ok (some [], some ["lnk"], some 2) := by decide
  have hino : readlinkatOpaqueState.os.fs.tree.inodes 2 =
      some (FsInode.ofFsEntry (.opaqueSymlink 4)) := rfl
  have hcw : readlinkatOpaqueState.mem.canWrite 0x20000#64 4 = true := by decide
  rw [ha0, ha1, ha2, ha3] at hrel
  dsimp only at hrel
  simp only [
    show (((16#64 : BitVec 64).truncate 32).sle 0#32) = false by decide,
    Bool.false_eq_true, ↓reduceIte, hrc, hdfd, hres, hino, FsInode.ofFsEntry,
    show min ((16#64 : BitVec 64).truncate 32).toNat 4 = 4 by decide,
    show (!decide ((0x20000#64 : BitVec 64).toNat + 4 ≤ arm64Abi.userVaLimit.toNat)) = false by decide,
    hcw, Bool.not_true, Bool.false_or] at hrel
  exact hrel

/-- `execReadlinkatRel` on `.opaqueSymlink` rejects a NUL byte (`0#8`) in the target bytes. -/
theorem readlinkat_opaque_rejects_nul_byte :
    let s := readlinkatOpaqueState
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 [0x61#8, 0#8, 0x62#8, 0x63#8])).writeReg64 .x0 4#64).advancePC
    ¬ execReadlinkatRel s bad := by
  intro s bad hrel
  rcases readlinkat_opaque_elim hrel with ⟨outBytes, hlen, hnoNul, heq⟩
  rcases outBytes with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  have hb1 : bad.mem.read8 (0x20000#64 + 1#64) = 0#8 := by decide
  rw [heq] at hb1
  change (s.mem.writeBytes 0x20000#64 [b0, b1, b2, b3]).read8 (0x20000#64 + 1#64) = 0#8 at hb1
  have hread : (s.mem.writeBytes 0x20000#64 [b0, b1, b2, b3]).read8 (0x20000#64 + 1#64) = b1 := by
    simp only [Mem.writeBytes]
    rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_eq]
  rw [hread] at hb1
  subst hb1
  exact hnoNul (by simp)

/-- `execReadlinkatRel` on `.opaqueSymlink` rejects returning the wrong byte count (`X0 = 3 ≠ 4`). -/
theorem readlinkat_opaque_rejects_wrong_retlen :
    let s := readlinkatOpaqueState
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 [0x61#8, 0x62#8, 0x63#8, 0x64#8])).writeReg64 .x0 3#64).advancePC
    ¬ execReadlinkatRel s bad := by
  intro s bad hrel
  rcases readlinkat_opaque_elim hrel with ⟨_, _, _, heq⟩
  have hret : bad.readReg64 .x0 = 3#64 := readReg64_writeReg64_advancePC_x0 _ _
  rw [heq, readReg64_applySyscallResult_retVal] at hret
  exact absurd hret (by decide)

/-! ### 1h. `execPpollRel` Rejections -/

private def stdioProbeFs : FsState :=
  ((({} : FsState).setFd 0#64 (some { accMode := .rdonly, kind := .stdio })).setFd
    1#64 (some { accMode := .wronly, kind := .stdio })).setFd
    2#64 (some { accMode := .wronly, kind := .stdio })

private def stdioProbeMem : Memory :=
  let entries : List (BitVec 8) :=
    leBytes32 0#32 ++ leBytes16 0#16 ++ leBytes16 0#16 ++
    leBytes32 1#32 ++ leBytes16 0#16 ++ leBytes16 0#16 ++
    leBytes32 2#32 ++ leBytes16 0#16 ++ leBytes16 0#16
  loadRwBytes 0x20000#64 entries (Mem.empty.mapZero 0x20000#64 4096)

private def ppollStdioProbeState : State :=
  mkSyscallStateFs stdioProbeMem stdioProbeFs 65536
    SYS_PPOLL 0x20000#64 3#64 0x20100#64 0#64 8#64 0#64

private theorem ppoll_stdio_probe_unique {s' : State}
    (hrel : execPpollRel ppollStdioProbeState s') :
    let m' := ((stdioProbeMem.write16 (0x20000#64 + 6#64) 0#16).write16
      (0x20000#64 + 8#64 + 6#64) 0#16).write16 (0x20000#64 + 16#64 + 6#64) 0#16
    s' = applySyscallResult ppollStdioProbeState (.retVal m' ppollStdioProbeState.os 0#64) := by
  unfold execPpollRel AsmCore.execPpollRel at hrel
  have ha0 : (arm64Args ppollStdioProbeState).a0 = 0x20000#64 := by decide
  have ha1 : (arm64Args ppollStdioProbeState).a1 = 3#64 := by decide
  have ha2 : (arm64Args ppollStdioProbeState).a2 = 0x20100#64 := by decide
  have ha3 : (arm64Args ppollStdioProbeState).a3 = 0#64 := by decide
  have ha4 : (arm64Args ppollStdioProbeState).a4 = 8#64 := by decide
  have htsp : readTimespec ppollStdioProbeState.mem 0x20100#64 = .ok (0#64, 0#64) := by decide
  have hur : (!decide ((0x20000#64 : BitVec 64).toNat + 3 * 8 ≤ 2 ^ 64) ||
      !ppollStdioProbeState.mem.allPerm (·.r) 0x20000#64 (3 * 8)) = false := by decide
  have hucr : (!ppollStdioProbeState.mem.canRead 0x20000#64 (3 * 8)) = false := by decide
  have hrw : (!allPpollReventsWritable ppollStdioProbeState.mem 0x20000#64 3) = false := by decide
  have heval : evalPpollEntries ppollStdioProbeState.os.fs ppollStdioProbeState.mem 0x20000#64 3 0 0 =
      some (((stdioProbeMem.write16 (0x20000#64 + 6#64) 0#16).write16
        (0x20000#64 + 8#64 + 6#64) 0#16).write16 (0x20000#64 + 16#64 + 6#64) 0#16, 0) := by
    have hfd1 : (stdioProbeMem.write16 (0x20000#64 + 6#64) 0#16).read32
        (0x20000#64 + BitVec.ofNat 64 (1 * 8)) = 1#32 := by decide
    have hev1 : (stdioProbeMem.write16 (0x20000#64 + 6#64) 0#16).read16
        (0x20000#64 + BitVec.ofNat 64 (1 * 8) + 4#64) = 0#16 := by decide
    have hfd2 : ((stdioProbeMem.write16 (0x20000#64 + 6#64) 0#16).write16
        (0x20000#64 + 8#64 + 6#64) 0#16).read32 (0x20000#64 + BitVec.ofNat 64 (2 * 8)) = 2#32 := by decide
    have hev2 : ((stdioProbeMem.write16 (0x20000#64 + 6#64) 0#16).write16
        (0x20000#64 + 8#64 + 6#64) 0#16).read16 (0x20000#64 + BitVec.ofNat 64 (2 * 8) + 4#64) = 0#16 := by decide
    have hfs1 : stdioProbeFs.fds ((1#32 : BitVec 32).zeroExtend 64) =
        some { accMode := .wronly, kind := .stdio } := rfl
    have hfs2 : stdioProbeFs.fds ((2#32 : BitVec 32).zeroExtend 64) =
        some { accMode := .wronly, kind := .stdio } := rfl
    change evalPpollEntries stdioProbeFs stdioProbeMem 0x20000#64 3 0 0 = _
    unfold evalPpollEntries
    simp only [show (0x20000#64 + BitVec.ofNat 64 (0 * 8)) = 0x20000#64 by decide]
    unfold evalPpollEntries
    simp only [hfd1, hev1, hfs1,
      show ((1#32 : BitVec 32).slt 0#32) = false by decide,
      show ((1#32 != 0#32 && 1#32 != 1#32 && 1#32 != 2#32) || 0#16 != 0#16) = false by decide,
      show (FdKind.stdio == FdKind.stdio || FdKind.stdio == FdKind.localFile) = true by decide,
      show (0x20000#64 + BitVec.ofNat 64 (1 * 8)) = 0x20000#64 + 8#64 by decide,
      Bool.false_eq_true, ↓reduceIte]
    unfold evalPpollEntries
    simp only [hfd2, hev2, hfs2,
      show ((2#32 : BitVec 32).slt 0#32) = false by decide,
      show ((2#32 != 0#32 && 2#32 != 1#32 && 2#32 != 2#32) || 0#16 != 0#16) = false by decide,
      show (FdKind.stdio == FdKind.stdio || FdKind.stdio == FdKind.localFile) = true by decide,
      show (0x20000#64 + BitVec.ofNat 64 (2 * 8)) = 0x20000#64 + 16#64 by decide,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [ha0, ha1, ha2, ha3, ha4] at hrel
  dsimp only at hrel
  simp only [
    show ((0x20100#64 : BitVec 64) == 0#64) = false by decide,
    htsp,
    show ((0#64 : BitVec 64).slt 0#64 || (0#64 : BitVec 64).slt 0#64 ||
      !decide ((0#64 : BitVec 64).toNat < NSEC_PER_SEC)) = false by decide,
    show ((0#64 : BitVec 64) == 0#64 && (0#64 : BitVec 64) == 0#64) = true by decide,
    show ((0#64 : BitVec 64) != 0#64) = false by decide,
    show (((3#64 : BitVec 64).truncate 32).toNat) = 3 by decide,
    show ¬ (3 > FsState.maxOpenFds) by decide,
    show ((3 : Nat) == 0) = false by decide,
    hur, hucr, heval, hrw, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrel
  exact hrel

/-- Zero-timeout `{0, 1, 2}` `events = 0` `ppoll` probe rejects returning `-ENOMEM`. -/
theorem ppoll_zero_timeout_probe_rejects_enomem :
    let s := ppollStdioProbeState
    let bad := (s.writeReg64 .x0 (-ENOMEM)).advancePC
    ¬ execPpollRel s bad := by
  intro s bad hrel
  have heq := ppoll_stdio_probe_unique hrel
  have hret : bad.readReg64 .x0 = -ENOMEM := readReg64_writeReg64_advancePC_x0 _ _
  rw [heq, readReg64_applySyscallResult_retVal] at hret
  exact absurd hret (by decide)

/-- Zero-timeout `{0, 1, 2}` `events = 0` `ppoll` probe rejects returning `-EINTR`. -/
theorem ppoll_zero_timeout_probe_rejects_eintr :
    let s := ppollStdioProbeState
    let bad := (s.writeReg64 .x0 (-EINTR)).advancePC
    ¬ execPpollRel s bad := by
  intro s bad hrel
  have heq := ppoll_stdio_probe_unique hrel
  have hret : bad.readReg64 .x0 = -EINTR := readReg64_writeReg64_advancePC_x0 _ _
  rw [heq, readReg64_applySyscallResult_retVal] at hret
  exact absurd hret (by decide)

/-- Zero-timeout `{0, 1, 2}` `events = 0` `ppoll` probe rejects any mutation of `*tsp`. -/
theorem ppoll_zero_timeout_probe_rejects_tsp_mutation :
    let s := ppollStdioProbeState
    ∀ (bad : State) (a : BitVec 64),
      (a - 0x20100#64).toNat < TIMESPEC_SIZE →
      bad.mem.read8 a ≠ s.mem.read8 a →
      ¬ execPpollRel s bad := by
  intro s bad a ha hne hrel
  unfold TIMESPEC_SIZE at ha
  have heq := ppoll_stdio_probe_unique hrel
  apply hne
  rw [heq]
  change ((((stdioProbeMem.write16 (0x20000#64 + 6#64) 0#16).write16
    (0x20000#64 + 8#64 + 6#64) 0#16).write16 (0x20000#64 + 16#64 + 6#64) 0#16).read8 a) =
    stdioProbeMem.read8 a
  unfold Mem.write16
  rw [read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
    read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega),
    read8_write8_ne _ _ _ _ (by bv_omega), read8_write8_ne _ _ _ _ (by bv_omega)]

private def pollSockFs : FsState :=
  ({} : FsState).setFd 3#64 (some { accMode := .rdwr, kind := .socket (.unix .stream) })

private def pollSockMem : Memory :=
  loadRwBytes 0x20000#64 (leBytes32 3#32 ++ leBytes16 POLLIN ++ leBytes16 0#16)
    (Mem.empty.mapZero 0x20000#64 4096)

private def ppollLiveSockState : State :=
  mkSyscallStateFs pollSockMem pollSockFs 65536
    SYS_PPOLL 0x20000#64 1#64 0x20100#64 0#64 8#64 0#64

/-- Live pollable socket `ppoll` rejects setting bogus `revents` bits (`POLLOUT`) outside
    `(events & (POLLIN | POLLOUT)) | POLLERR | POLLHUP`. -/
theorem ppoll_live_socket_rejects_bogus_revents :
    let s := ppollLiveSockState
    let bad := ((s.setMem (s.mem.write16 (0x20000#64 + 6#64) POLLOUT)).writeReg64 .x0 1#64).advancePC
    ¬ execPpollRel s bad := by
  intro s bad hrel
  unfold execPpollRel AsmCore.execPpollRel at hrel
  have ha0 : (arm64Args s).a0 = 0x20000#64 := by decide
  have ha1 : (arm64Args s).a1 = 1#64 := by decide
  have ha2 : (arm64Args s).a2 = 0x20100#64 := by decide
  have ha3 : (arm64Args s).a3 = 0#64 := by decide
  have ha4 : (arm64Args s).a4 = 8#64 := by decide
  have htsp : readTimespec s.mem 0x20100#64 = .ok (0#64, 0#64) := by decide
  have hur : (!decide ((0x20000#64 : BitVec 64).toNat + 1 * 8 ≤ 2 ^ 64) ||
      !s.mem.allPerm (·.r) 0x20000#64 (1 * 8)) = false := by decide
  have hucr : (!s.mem.canRead 0x20000#64 (1 * 8)) = false := by decide
  have hrw : (!allPpollReventsWritable s.mem 0x20000#64 1) = false := by decide
  have hfd : s.mem.read32 0x20000#64 = 3#32 := by decide
  have hev : s.mem.read16 (0x20000#64 + 4#64) = POLLIN := by decide
  have heval : evalPpollEntries s.os.fs s.mem 0x20000#64 1 0 0 = none := by
    unfold evalPpollEntries
    simp only [show (0x20000#64 + BitVec.ofNat 64 (0 * 8)) = 0x20000#64 by decide, hfd, hev]
    decide
  rw [ha0, ha1, ha2, ha3, ha4] at hrel
  simp only [
    show ((0x20100#64 : BitVec 64) == 0#64) = false by decide,
    htsp,
    show ((0#64 : BitVec 64).slt 0#64 || (0#64 : BitVec 64).slt 0#64 ||
      !decide ((0#64 : BitVec 64).toNat < NSEC_PER_SEC)) = false by decide,
    show ((0#64 : BitVec 64) == 0#64 && (0#64 : BitVec 64) == 0#64) = true by decide,
    show ((0#64 : BitVec 64) != 0#64) = false by decide,
    show (((1#64 : BitVec 64).truncate 32).toNat) = 1 by decide,
    show ¬ (1 > FsState.maxOpenFds) by decide,
    show ((1 : Nat) == 0) = false by decide,
    hur, hucr, heval, hrw,
    show List.range 1 = [0] from rfl,
    List.all_cons, List.all_nil, List.any_cons, List.any_nil,
    show (0x20000#64 + BitVec.ofNat 64 (0 * 8)) = 0x20000#64 by decide,
    hfd, hev,
    show ((3#32 : BitVec 32).slt 0#32) = false by decide,
    show s.os.fs.fds ((3#32 : BitVec 32).zeroExtend 64) =
      some { accMode := .rdwr, kind := .socket (.unix .stream) } by decide,
    show SocketDesc.isPollable (.unix .stream) = true by decide,
    show ((POLLIN &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16) = true by decide,
    
    Bool.false_and, Bool.and_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with ⟨revs, hlen, hvalid, heq⟩
  rcases revs with _ | ⟨rev, _ | _⟩ <;> simp at hlen
  have hrev16 : bad.mem.read16 (0x20000#64 + 6#64) = POLLOUT :=
    read16_write16_eq s.mem (0x20000#64 + 6#64) POLLOUT
  rw [heq] at hrev16
  change (writePollRevents s.mem 0x20000#64 [rev]).read16 (0x20000#64 + 6#64) = POLLOUT at hrev16
  change (s.mem.write16 (0x20000#64 + 6#64) rev).read16 (0x20000#64 + 6#64) = POLLOUT at hrev16
  rw [read16_write16_eq] at hrev16
  subst hrev16
  unfold ValidPollRevents at hvalid
  simp only [hfd, hev,
    show ((3#32 : BitVec 32).slt 0#32) = false by decide,
    show s.os.fs.fds ((3#32 : BitVec 32).zeroExtend 64) =
      some { accMode := .rdwr, kind := .socket (.unix .stream) } by decide,
    Bool.false_eq_true, ↓reduceIte] at hvalid
  have hmask := hvalid.1.2
  revert hmask; decide

/-! ### 1i. `execConnectRel` Rejections -/

private def unconnTcpFs (nonblock : Bool := false) : FsState :=
  ({} : FsState).setFd 3#64
    (some { accMode := .rdwr, nonblock := nonblock, kind := .socket (.inet .stream .unconnected) })

private def connTcpFs (peer : SockaddrIn) : FsState :=
  ({} : FsState).setFd 3#64
    (some { accMode := .rdwr, kind := .socket (.inet .stream (.connected peer)) })

private def connectSockaddrMem : Memory :=
  loadRwBytes 0x20000#64 loopbackSockaddrIn (Mem.empty.mapZero 0x20000#64 4096)

private theorem connect_unconn_tcp_elim (nb : Bool) {s' : State}
    (hrel : execConnectRel
      (mkSyscallStateFs connectSockaddrMem (unconnTcpFs nb) 65536
        SYS_CONNECT 3#64 0x20000#64 16#64 0#64 0#64 0#64) s') :
    let s := mkSyscallStateFs connectSockaddrMem (unconnTcpFs nb) 65536
      SYS_CONNECT 3#64 0x20000#64 16#64 0#64 0#64 0#64
    let osConn := s.os.setFs (s.os.fs.setFd 3#64
      (some { accMode := .rdwr, nonblock := nb, kind := .socket (.inet .stream (.connected loopbackPeer)) }))
    let osConnecting := s.os.setFs (s.os.fs.setFd 3#64
      (some { accMode := .rdwr, nonblock := nb, kind := .socket (.inet .stream (.connecting loopbackPeer)) }))
    let osErr (e : BitVec 64) := s.os.setFs (s.os.fs.setFd 3#64
      (some { accMode := .rdwr, nonblock := nb,
              kind := .socket (.inet .stream (if e == EINTR || e == EAGAIN then .connecting loopbackPeer else .connectFailed loopbackPeer)) }))
    s' = applySyscallResult s (.retVal s.mem osConn 0#64) ∨
    (nb = true ∧ s' = applySyscallResult s (.retVal s.mem osConnecting (-EINPROGRESS))) ∨
    (∃ e : BitVec 64, IsSocketErrno e ∧ s' = applySyscallResult s (.retVal s.mem (osErr e) (-e))) := by
  let s := mkSyscallStateFs connectSockaddrMem (unconnTcpFs nb) 65536
    SYS_CONNECT 3#64 0x20000#64 16#64 0#64 0#64 0#64
  change execConnectRel s s' at hrel
  unfold execConnectRel AsmCore.execConnectRel at hrel
  have ha0 : (arm64Args s).a0 = 3#64 := by
    simp [s, mkSyscallStateFs, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have ha1 : (arm64Args s).a1 = 0x20000#64 := by
    simp [s, mkSyscallStateFs, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have ha2 : (arm64Args s).a2 = 16#64 := by
    simp [s, mkSyscallStateFs, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hmem : s.mem = connectSockaddrMem := rfl
  have hr : (!decide ((0x20000#64 : BitVec 64).toNat + 16 ≤ arm64Abi.userVaLimit.toNat) ||
      !connectSockaddrMem.allPerm (·.r) 0x20000#64 16) = false := by decide
  have hcr : (!connectSockaddrMem.canRead 0x20000#64 16) = false := by decide
  have hfam : (word16OfBytesLE (connectSockaddrMem.readBytes 0x20000#64 2) 0 == 0#16) = false := by decide
  have hdec : decodeSockaddrIn? (connectSockaddrMem.readBytes 0x20000#64 16) = some loopbackPeer := by decide
  rw [ha0, ha1, ha2] at hrel
  dsimp only at hrel
  simp only [
    
    
    hmem,
    show (((16#64 : BitVec 64).truncate 32).toNat) = 16 by decide,
    show (((16#64 : BitVec 64).truncate 32).slt 0#32) = false by decide,
    show decide (16 > 128) = false by decide,
    show decide (16 > 0) = true by decide,
    hr, hcr,
    show ¬ (16 < 2) by decide,
    hfam,
    show ¬ (16 < 16) by decide,
    hdec,
    Bool.false_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with h0 | ⟨hnb, _, hinp⟩ | herr
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨hnb, hinp⟩)
  · exact Or.inr (Or.inr herr)

/-- `execConnectRel` rejects an out-of-range errno (`-5000`, magnitude `> MAX_ERRNO`). -/
theorem connect_rejects_out_of_range_errno :
    let s := mkSyscallStateFs connectSockaddrMem (unconnTcpFs false) 65536
      SYS_CONNECT 3#64 0x20000#64 16#64 0#64 0#64 0#64
    let bad := (s.writeReg64 .x0 (-5000#64)).advancePC
    ¬ execConnectRel s bad := by
  intro s bad hrel
  have hret : bad.readReg64 .x0 = -5000#64 := readReg64_writeReg64_advancePC_x0 _ _
  rcases connect_unconn_tcp_elim false hrel with h0 | ⟨hnb, _⟩ | ⟨e, he, herr⟩
  · rw [h0, readReg64_applySyscallResult_retVal] at hret
    exact absurd hret (by decide)
  · cases hnb
  · rw [herr, readReg64_applySyscallResult_retVal] at hret
    have hhi := (isSocketErrno_bounds he).2
    have he5000 : e = 5000#64 := by bv_omega
    subst he5000
    revert hhi; decide

/-- `execConnectRel` rejects silently overwriting an already `.connected` TCP socket. -/
theorem connect_rejects_connected_tcp_overwrite :
    let s := mkSyscallStateFs connectSockaddrMem (connTcpFs altPeer) 65536
      SYS_CONNECT 3#64 0x20000#64 16#64 0#64 0#64 0#64
    let bad := ((s.setFs (connTcpFs loopbackPeer)).writeReg64 .x0 0#64).advancePC
    ¬ execConnectRel s bad := by
  intro s bad hrel
  unfold execConnectRel AsmCore.execConnectRel at hrel
  have ha0 : (arm64Args s).a0 = 3#64 := by decide
  have ha1 : (arm64Args s).a1 = 0x20000#64 := by decide
  have ha2 : (arm64Args s).a2 = 16#64 := by decide
  have hr : (!decide ((0x20000#64 : BitVec 64).toNat + 16 ≤ arm64Abi.userVaLimit.toNat) ||
      !s.mem.allPerm (·.r) 0x20000#64 16) = false := by decide
  have hcr : (!s.mem.canRead 0x20000#64 16) = false := by decide
  have hfam : (word16OfBytesLE (s.mem.readBytes 0x20000#64 2) 0 == 0#16) = false := by decide
  have hfd : s.os.fs.fds 3#64 =
      some { accMode := .rdwr, kind := .socket (.inet .stream (.connected altPeer)) } := rfl
  rw [ha0, ha1, ha2] at hrel
  dsimp only at hrel
  simp only [
    
    
    
    show (((16#64 : BitVec 64).truncate 32).toNat) = 16 by decide,
    show (((16#64 : BitVec 64).truncate 32).slt 0#32) = false by decide,
    show decide (16 > 128) = false by decide,
    show decide (16 > 0) = true by decide,
    hr, hcr,
    show ¬ (16 < 2) by decide,
    hfam, Bool.false_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hrel
  have hret : bad.readReg64 .x0 = 0#64 := readReg64_writeReg64_advancePC_x0 _ _
  rw [hrel, readReg64_applySyscallResult_retVal] at hret
  exact absurd hret (by decide)

/-- `execConnectRel` rejects transitioning to the wrong peer (`altPeer ≠ loopbackPeer`). -/
theorem connect_rejects_wrong_peer_transition :
    let s := mkSyscallStateFs connectSockaddrMem (unconnTcpFs false) 65536
      SYS_CONNECT 3#64 0x20000#64 16#64 0#64 0#64 0#64
    let bad := ((s.setFs (connTcpFs altPeer)).writeReg64 .x0 0#64).advancePC
    ¬ execConnectRel s bad := by
  intro s bad hrel
  have hret : bad.readReg64 .x0 = 0#64 := readReg64_writeReg64_advancePC_x0 _ _
  rcases connect_unconn_tcp_elim false hrel with h0 | ⟨hnb, _⟩ | ⟨e, he, herr⟩
  · have hfd : bad.fs.fds 3#64 =
        some { accMode := .rdwr, kind := .socket (.inet .stream (.connected altPeer)) } := by decide
    rw [h0] at hfd
    have hfd' : (applySyscallResult s (.retVal s.mem
        (s.os.setFs (s.os.fs.setFd 3#64
          (some { accMode := .rdwr, nonblock := false, kind := .socket (.inet .stream (.connected loopbackPeer)) })))
        0#64)).fs.fds 3#64 =
        some { accMode := .rdwr, kind := .socket (.inet .stream (.connected loopbackPeer)) } := rfl
    rw [hfd'] at hfd
    cases hfd
  · cases hnb
  · rw [herr, readReg64_applySyscallResult_retVal] at hret
    have ⟨hlo, hhi⟩ := isSocketErrno_bounds he
    exact neg_errno_ne_ofNat hlo hhi (by unfold INT_MAX; omega) hret

/-! ### 1j. `execSendtoRel` Rejections -/

private def sendtoStreamState : State :=
  mkSyscallStateFs (Mem.empty.mapZero 0x20000#64 4096) pollSockFs 65536
    SYS_SENDTO 3#64 0x20000#64 4#64 0#64 0#64 0#64

private theorem sendto_stream_elim {s' : State}
    (hrel : execSendtoRel sendtoStreamState s') :
    let s := sendtoStreamState
    (∃ n : Nat, (1 ≤ n ∧ n ≤ 4) ∧ s' = applySyscallResult s (.retVal s.mem s.os (BitVec.ofNat 64 n))) ∨
    (∃ e : BitVec 64, (IsSocketErrno e ∨ e = ENOTCONN ∨ e = EMSGSIZE) ∧
      s' = applySyscallResult s
        (if e == EPIPE then AsmCore.SyscallResult.halt s.mem s.os (.Signaled 13#7)
         else AsmCore.SyscallResult.retVal s.mem s.os (-e))) := by
  let s := sendtoStreamState
  change execSendtoRel s s' at hrel
  unfold execSendtoRel AsmCore.execSendtoRel at hrel
  have ha0 : (arm64Args s).a0 = 3#64 := by decide
  have ha1 : (arm64Args s).a1 = 0x20000#64 := by decide
  have ha2 : (arm64Args s).a2 = 4#64 := by decide
  have ha3 : (arm64Args s).a3 = 0#64 := by decide
  have ha4 : (arm64Args s).a4 = 0#64 := by decide
  have ha5 : (arm64Args s).a5 = 0#64 := by decide
  have hfd : s.os.fs.fds 3#64 =
      some { accMode := .rdwr, kind := .socket (.unix .stream) } := rfl
  have hr : (!s.mem.allPerm (·.r) 0x20000#64 4) = false := by decide
  have hcr : (!s.mem.canRead 0x20000#64 4) = false := by decide
  have hsigm : ((s.os.sigMask &&& (1#64 <<< 12)) != 0#64) = false := by decide
  have hact : (s.os.getSigAction 13#32).handler = 0#64 := by decide
  rw [ha0, ha1, ha2, ha3, ha4, ha5] at hrel
  dsimp only at hrel
  simp only [
    show min (4#64 : BitVec 64).toNat MAX_RW_COUNT = 4 by decide,
    show (!decide ((0x20000#64 : BitVec 64).toNat + 4 ≤ arm64Abi.userVaLimit.toNat)) = false by decide,
    
    
    
    show ((0#64 : BitVec 64) != 0#64) = false by decide,
    show (((0#64 : BitVec 64).truncate 32 &&& ~~~(MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32) = false by decide,
    show decide (4 > 0) = true by decide,
    hr, hcr,
    show (SocketType.stream == SocketType.stream) = true by decide,
    show ((4 : Nat) == 0) = false by decide,
    show (((0#64 : BitVec 64).truncate 32 &&& MSG_NOSIGNAL) != 0#32) = false by decide,
    hsigm, hact,
    show ((0#64 : BitVec 64) == 1#64) = false by decide,
    show ((0#64 : BitVec 64) == 0#64) = true by decide,
    Bool.false_and, Bool.true_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hrel
  exact hrel

/-- `execSendtoRel` rejects returning `ret > len` (`X0 = 5 > 4`). -/
theorem sendto_rejects_ret_gt_len :
    let s := sendtoStreamState
    let bad := (s.writeReg64 .x0 5#64).advancePC
    ¬ execSendtoRel s bad := by
  intro s bad hrel
  have hret : bad.readReg64 .x0 = 5#64 := readReg64_writeReg64_advancePC_x0 _ _
  have hrun : bad.status = .Running := rfl
  rcases sendto_stream_elim hrel with ⟨n, ⟨_, hle⟩, heq⟩ | ⟨e, he, herr⟩
  · rw [heq, readReg64_applySyscallResult_retVal] at hret
    have hnat := congrArg BitVec.toNat hret
    simp [BitVec.toNat_ofNat] at hnat
    omega
  · by_cases hep : (e == EPIPE) = true
    · simp only [hep, ↓reduceIte] at herr
      rw [herr] at hrun
      cases hrun
    · simp only [hep, Bool.false_eq_true, ↓reduceIte] at herr
      rw [herr, readReg64_applySyscallResult_retVal] at hret
      have hbounds : 1 ≤ e.toNat ∧ e.toNat ≤ MAX_ERRNO.toNat := by
        rcases he with hs | rfl | rfl
        · exact isSocketErrno_bounds hs
        · decide
        · decide
      exact neg_errno_ne_ofNat hbounds.1 hbounds.2 (by unfold INT_MAX; omega) hret

/-- `execSendtoRel` rejects any mutation to `mem`. -/
theorem sendto_rejects_mem_mutation :
    let s := sendtoStreamState
    ∀ bad : State, bad.mem ≠ s.mem → ¬ execSendtoRel s bad := by
  intro s bad hne hrel
  apply hne
  rcases sendto_stream_elim hrel with ⟨_, _, heq⟩ | ⟨e, _, herr⟩
  · rw [heq]; rfl
  · by_cases hep : (e == EPIPE) = true
    · simp only [hep, ↓reduceIte] at herr; rw [herr]; rfl
    · simp only [hep, Bool.false_eq_true, ↓reduceIte] at herr; rw [herr]; rfl

/-! ### 1k. `execRecvfromRel` Rejections -/

private def unixDgramFs : FsState :=
  ({} : FsState).setFd 3#64 (some { accMode := .rdwr, kind := .socket (.unix .dgram) })

private def recvfromNoTruncState : State :=
  mkSyscallStateFs (Mem.empty.mapZero 0x20000#64 4096) unixDgramFs 65536
    SYS_RECVFROM 3#64 0x20000#64 4#64 0#64 0#64 0#64

private theorem recvfrom_no_trunc_elim {s' : State}
    (hrel : execRecvfromRel recvfromNoTruncState s') :
    let s := recvfromNoTruncState
    (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
      (origLen ≤ 4 ∧ outBytes.length = origLen) ∧
      s' = applySyscallResult s (.retVal (s.mem.writeBytes 0x20000#64 outBytes) s.os (BitVec.ofNat 64 origLen))) ∨
    (∃ e : BitVec 64, (IsSocketErrno e ∨ e = ENOTCONN) ∧
      s' = applySyscallResult s (.retVal s.mem s.os (-e))) := by
  let s := recvfromNoTruncState
  change execRecvfromRel s s' at hrel
  unfold execRecvfromRel AsmCore.execRecvfromRel at hrel
  have ha0 : (arm64Args s).a0 = 3#64 := by decide
  have ha1 : (arm64Args s).a1 = 0x20000#64 := by decide
  have ha2 : (arm64Args s).a2 = 4#64 := by decide
  have ha3 : (arm64Args s).a3 = 0#64 := by decide
  have ha4 : (arm64Args s).a4 = 0#64 := by decide
  have hfd : s.os.fs.fds 3#64 =
      some { accMode := .rdwr, kind := .socket (.unix .dgram) } := rfl
  have hcw : (!s.mem.canWrite 0x20000#64 4) = false := by decide
  rw [ha0, ha1, ha2, ha3, ha4] at hrel
  dsimp only at hrel
  simp only [
    show min (4#64 : BitVec 64).toNat MAX_RW_COUNT = 4 by decide,
    show (!decide ((0x20000#64 : BitVec 64).toNat + 4 ≤ arm64Abi.userVaLimit.toNat)) = false by decide,
    
    
    
    show (((0#64 : BitVec 64).truncate 32 &&& ~~~(MSG_TRUNC ||| MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32) = false by decide,
    show (((0#64 : BitVec 64).truncate 32 &&& MSG_TRUNC) != 0#32) = false by decide,
    show decide (4 > 0) = true by decide,
    hcw,
    show ((0#64 : BitVec 64) == 0#64) = true by decide,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with hok | ⟨e, hs | hnc | ⟨_, hst, _⟩, herr⟩
  · exact Or.inl hok
  · exact Or.inr ⟨e, Or.inl hs, herr⟩
  · exact Or.inr ⟨e, Or.inr hnc, herr⟩
  · cases hst

/-- `execRecvfromRel` without `MSG_TRUNC` rejects returning `ret > len` (`X0 = 8 > 4`). -/
theorem recvfrom_rejects_ret_gt_len_without_msg_trunc :
    let s := recvfromNoTruncState
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 [1#8, 2#8, 3#8, 4#8])).writeReg64 .x0 8#64).advancePC
    ¬ execRecvfromRel s bad := by
  intro s bad hrel
  have hret : bad.readReg64 .x0 = 8#64 := readReg64_writeReg64_advancePC_x0 _ _
  rcases recvfrom_no_trunc_elim hrel with ⟨origLen, _, ⟨hle, _⟩, heq⟩ | ⟨e, he, herr⟩
  · rw [heq, readReg64_applySyscallResult_retVal] at hret
    have hnat := congrArg BitVec.toNat hret
    simp [BitVec.toNat_ofNat] at hnat
    omega
  · rw [herr, readReg64_applySyscallResult_retVal] at hret
    have hbounds : 1 ≤ e.toNat ∧ e.toNat ≤ MAX_ERRNO.toNat := by
      rcases he with hs | rfl
      · exact isSocketErrno_bounds hs
      · decide
    exact neg_errno_ne_ofNat hbounds.1 hbounds.2 (by unfold INT_MAX; omega) hret

/-- `execRecvfromRel` rejects writing bytes past `[buf, buf + len)`. -/
theorem recvfrom_rejects_out_of_buf_write :
    let s := recvfromNoTruncState
    let bad := ((s.setMem (s.mem.writeBytes 0x20000#64 [1#8, 2#8, 3#8, 4#8, 5#8])).writeReg64 .x0 4#64).advancePC
    ¬ execRecvfromRel s bad := by
  intro s bad hrel
  have hb4 : bad.mem.read8 0x20004#64 = 5#8 := by decide
  have hzero : s.mem.read8 0x20004#64 = 0#8 := by decide
  rcases recvfrom_no_trunc_elim hrel with ⟨origLen, outBytes, ⟨hle, hlen⟩, heq⟩ | ⟨_, _, herr⟩
  · rw [heq] at hb4
    change (s.mem.writeBytes 0x20000#64 outBytes).read8 0x20004#64 = 5#8 at hb4
    have hout : (s.mem.writeBytes 0x20000#64 outBytes).read8 0x20004#64 = s.mem.read8 0x20004#64 := by
      apply writeBytes_read8_outside
      intro i hi
      have hi4 : i < 4 := by omega
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
    rw [hout, hzero] at hb4
    cases hb4
  · rw [herr] at hb4
    change s.mem.read8 0x20004#64 = 5#8 at hb4
    rw [hzero] at hb4
    cases hb4

/-! ### 1l. `execGetsockoptRel` Rejections -/

private def getsockoptMem : Memory :=
  loadRwBytes 0x20010#64 (leBytes32 8#32) (Mem.empty.mapZero 0x20000#64 4096)

private def getsockoptState : State :=
  mkSyscallStateFs getsockoptMem (unconnTcpFs false) 65536
    SYS_GETSOCKOPT 3#64 (SOL_SOCKET.zeroExtend 64) (SO_ERROR.zeroExtend 64) 0x20000#64 0x20010#64 0#64

private theorem getsockopt_so_error_elim {s' : State}
    (hrel : execGetsockoptRel getsockoptState s') :
    let s := getsockoptState
    ∃ soErr : BitVec 32,
      (soErr = 0#32 ∨ IsSocketErrno (soErr.zeroExtend 64)) ∧
      s' = applySyscallResult s (.retVal
        ((s.mem.writeBytes 0x20000#64 (leBytes32 soErr)).writeBytes 0x20010#64 (leBytes32 4#32))
        s.os 0#64) := by
  let s := getsockoptState
  change execGetsockoptRel s s' at hrel
  unfold execGetsockoptRel AsmCore.execGetsockoptRel at hrel
  have ha0 : (arm64Args s).a0 = 3#64 := by decide
  have ha1 : (arm64Args s).a1 = SOL_SOCKET.zeroExtend 64 := by decide
  have ha2 : (arm64Args s).a2 = SO_ERROR.zeroExtend 64 := by decide
  have ha3 : (arm64Args s).a3 = 0x20000#64 := by decide
  have ha4 : (arm64Args s).a4 = 0x20010#64 := by decide
  have hfd : s.os.fs.fds 3#64 =
      some { accMode := .rdwr, nonblock := false, kind := .socket (.inet .stream .unconnected) } := rfl
  have hr : (!decide ((0x20010#64 : BitVec 64).toNat + 4 ≤ arm64Abi.userVaLimit.toNat) ||
      !s.mem.allPerm (·.r) 0x20010#64 4) = false := by decide
  have hcr : (!s.mem.canRead 0x20010#64 4) = false := by decide
  have hrl : s.mem.read32 0x20010#64 = 8#32 := by decide
  have hcw : (!decide ((0x20000#64 : BitVec 64).toNat + 4 ≤ arm64Abi.userVaLimit.toNat) ||
      !s.mem.canWrite 0x20000#64 4 || !s.mem.canWrite 0x20010#64 4) = false := by decide
  rw [ha0, ha1, ha2, ha3, ha4] at hrel
  dsimp only at hrel
  simp only [
    
    
    
    show ((SOL_SOCKET.zeroExtend 64).truncate 32 != SOL_SOCKET ||
      (SO_ERROR.zeroExtend 64).truncate 32 != SO_ERROR) = false by decide,
    hr, hcr, hrl,
    show ((8#32 : BitVec 32).slt 0#32) = false by decide,
    show min (8#32 : BitVec 32).toNat 4 = 4 by decide,
    hcw, Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with ⟨soErr, hok, heq⟩
  have htake : (leBytes32 soErr).take 4 = leBytes32 soErr := rfl
  rw [htake] at heq
  exact ⟨soErr, hok, heq⟩

/-- `execGetsockoptRel` rejects writing `*optlen ≠ min userLen 4` (`8 ≠ 4`). -/
theorem getsockopt_rejects_wrong_optlen :
    let s := getsockoptState
    let badMem := (s.mem.writeBytes 0x20000#64 (leBytes32 0#32)).writeBytes 0x20010#64 (leBytes32 8#32)
    let bad := ((s.setMem badMem).writeReg64 .x0 0#64).advancePC
    ¬ execGetsockoptRel s bad := by
  intro s badMem bad hrel
  rcases getsockopt_so_error_elim hrel with ⟨soErr, _, heq⟩
  have hlen : bad.mem.read32 0x20010#64 = 8#32 :=
    read32_writeBytes_leBytes32 _ 0x20010#64 8#32
  rw [heq] at hlen
  change ((s.mem.writeBytes 0x20000#64 (leBytes32 soErr)).writeBytes 0x20010#64 (leBytes32 4#32)).read32
    0x20010#64 = 8#32 at hlen
  rw [read32_writeBytes_leBytes32] at hlen
  exact absurd hlen (by decide)

/-- `execGetsockoptRel` rejects writing an invalid `soErr` (`5000`, neither `0` nor `IsSocketErrno`). -/
theorem getsockopt_rejects_invalid_soErr :
    let s := getsockoptState
    let badMem := (s.mem.writeBytes 0x20000#64 (leBytes32 5000#32)).writeBytes 0x20010#64 (leBytes32 4#32)
    let bad := ((s.setMem badMem).writeReg64 .x0 0#64).advancePC
    ¬ execGetsockoptRel s bad := by
  intro s badMem bad hrel
  rcases getsockopt_so_error_elim hrel with ⟨soErr, hok, heq⟩
  have hread_disj : ∀ (m : Memory) (w : BitVec 32),
      ((m.writeBytes 0x20000#64 (leBytes32 w)).writeBytes 0x20010#64 (leBytes32 4#32)).read32 0x20000#64 = w := by
    intro m w
    have hout : ∀ off : BitVec 64, off = 0#64 ∨ off = 1#64 ∨ off = 2#64 ∨ off = 3#64 →
        ((m.writeBytes 0x20000#64 (leBytes32 w)).writeBytes 0x20010#64 (leBytes32 4#32)).read8 (0x20000#64 + off) =
        (m.writeBytes 0x20000#64 (leBytes32 w)).read8 (0x20000#64 + off) := by
      intro off hoff
      apply writeBytes_read8_outside
      intro i hi
      have hi4 : i < 4 := hi
      rcases hoff with rfl | rfl | rfl | rfl <;>
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
    unfold Mem.read32
    rw [hout 0#64 (by simp), hout 1#64 (by simp), hout 2#64 (by simp), hout 3#64 (by simp)]
    exact read32_writeBytes_leBytes32 m 0x20000#64 w
  have herr : bad.mem.read32 0x20000#64 = 5000#32 := hread_disj s.mem 5000#32
  rw [heq] at herr
  change ((s.mem.writeBytes 0x20000#64 (leBytes32 soErr)).writeBytes 0x20010#64 (leBytes32 4#32)).read32
    0x20000#64 = 5000#32 at herr
  rw [hread_disj] at herr
  subst herr
  rcases hok with h0 | hsync
  · exact absurd h0 (by decide)
  · have hhi := (isSocketErrno_bounds hsync).2
    revert hhi; decide

/-! ### 1m. `execShutdownRel` Rejections -/

/-- `execShutdownRel` rejects `-ENOTCONN` on an `AF_UNIX` socket. -/
theorem shutdown_unix_rejects_enotconn :
    let s := mkSyscallStateFs Mem.empty pollSockFs 65536 SYS_SHUTDOWN 3#64 2#64 0#64 0#64 0#64 0#64
    let bad := (s.writeReg64 .x0 (-ENOTCONN)).advancePC
    ¬ execShutdownRel s bad := by
  intro s bad hrel
  unfold execShutdownRel AsmCore.execShutdownRel at hrel
  have ha0 : (arm64Args s).a0 = 3#64 := by decide
  have ha1 : (arm64Args s).a1 = 2#64 := by decide
  have hlk : s.os.fs.lookupFd ((3#64 : BitVec 64).truncate 32) =
      .ok (3#64, { accMode := .rdwr, kind := .socket (.unix .stream) }) := rfl
  rw [ha0, ha1] at hrel
  dsimp only at hrel
  rw [hlk] at hrel
  simp only [
    show (((2#64 : BitVec 64).truncate 32 != SHUT_RD &&
      (2#64 : BitVec 64).truncate 32 != SHUT_WR &&
      (2#64 : BitVec 64).truncate 32 != SHUT_RDWR)) = false by decide,
    Bool.false_eq_true, ↓reduceIte] at hrel
  have hret : bad.readReg64 .x0 = -ENOTCONN := readReg64_writeReg64_advancePC_x0 _ _
  rw [hrel, readReg64_applySyscallResult_retVal] at hret
  exact absurd hret (by decide)

/-- `execShutdownRel` rejects invalid `how = 3` succeeding with `0`. -/
theorem shutdown_rejects_how_3 :
    let s := mkSyscallStateFs Mem.empty (connTcpFs loopbackPeer) 65536
      SYS_SHUTDOWN 3#64 3#64 0#64 0#64 0#64 0#64
    let bad := (s.writeReg64 .x0 0#64).advancePC
    ¬ execShutdownRel s bad := by
  intro s bad hrel
  unfold execShutdownRel AsmCore.execShutdownRel at hrel
  have ha0 : (arm64Args s).a0 = 3#64 := by decide
  have ha1 : (arm64Args s).a1 = 3#64 := by decide
  have hlk : s.os.fs.lookupFd ((3#64 : BitVec 64).truncate 32) =
      .ok (3#64, { accMode := .rdwr, kind := .socket (.inet .stream (.connected loopbackPeer)) }) := rfl
  rw [ha0, ha1] at hrel
  dsimp only at hrel
  rw [hlk] at hrel
  simp only [
    show (((3#64 : BitVec 64).truncate 32 != SHUT_RD &&
      (3#64 : BitVec 64).truncate 32 != SHUT_WR &&
      (3#64 : BitVec 64).truncate 32 != SHUT_RDWR)) = true by decide,
    ↓reduceIte] at hrel
  have hret : bad.readReg64 .x0 = 0#64 := readReg64_writeReg64_advancePC_x0 _ _
  rw [hrel, readReg64_applySyscallResult_retVal] at hret
  exact absurd hret (by decide)

/-! ## 2. Error-Branch Uniqueness Tests (`∀ s', exec*Rel s s' → ...`) -/

/-- `getrandom` deterministic error/zero-length paths have unique successors. -/
theorem getrandom_error_uniqueness :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let sBadFlag := mkSyscallState m0 65536 SYS_GETRANDOM 0x20000#64 4#64 0x8#64 0#64 0#64 0#64
    let sMutexFlag := mkSyscallState m0 65536 SYS_GETRANDOM 0x20000#64 4#64 0x6#64 0#64 0#64 0#64
    let sEfault := mkSyscallState Mem.empty 65536 SYS_GETRANDOM 0x20000#64 4#64 0#64 0#64 0#64 0#64
    let sLen0 := mkSyscallState Mem.empty 65536 SYS_GETRANDOM 0x20000#64 0#64 0#64 0#64 0#64 0#64
    (∀ s', execGetrandomRel sBadFlag s' → s' = (sBadFlag.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execGetrandomRel sMutexFlag s' → s' = (sMutexFlag.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execGetrandomRel sEfault s' → s' = (sEfault.writeReg64 .x0 EFAULT_RET).advancePC) ∧
    (∀ s', execGetrandomRel sLen0 s' → s' = (sLen0.writeReg64 .x0 0#64).advancePC) := by
  intro m0 sBadFlag sMutexFlag sEfault sLen0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s' h; rw [execGetrandomRel_def] at h
    have hx2 : sBadFlag.readReg32 .x2 = 0x8#32 := by decide
    rw [hx2] at h
    simp only [show ((0x8#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (0x8#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = true by decide,
      ↓reduceIte] at h
    exact h
  · intro s' h; rw [execGetrandomRel_def] at h
    have hx2 : sMutexFlag.readReg32 .x2 = 0x6#32 := by decide
    rw [hx2] at h
    simp only [show ((0x6#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (0x6#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = true by decide,
      ↓reduceIte] at h
    exact h
  · intro s' h; rw [execGetrandomRel_def] at h
    have hx0 : sEfault.readReg64 .x0 = 0x20000#64 := by decide
    have hx1 : sEfault.readReg64 .x1 = 4#64 := by decide
    have hx2 : sEfault.readReg32 .x2 = 0#32 := by decide
    rw [hx0, hx1, hx2] at h
    simp only [show ((0#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
        (0#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = false by decide,
      show ¬ ((4#64 : BitVec 64).toNat > MAX_RW_COUNT) by decide,
      show ((4#64 : BitVec 64) == 0#64) = false by decide,
      show (!sEfault.mem.canWrite 0x20000#64 (4#64 : BitVec 64).toNat) = true by decide,
      show (!sEfault.mem.canWrite 0x20000#64 1) = true by decide,
      Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; rw [execGetrandomRel_def] at h
    have hx0 : sLen0.readReg64 .x0 = 0x20000#64 := by decide
    have hx1 : sLen0.readReg64 .x1 = 0#64 := by decide
    have hx2 : sLen0.readReg32 .x2 = 0#32 := by decide
    rw [hx0, hx1, hx2] at h
    simp only [show ((0#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
        (0#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = false by decide,
      show ¬ ((0#64 : BitVec 64).toNat > MAX_RW_COUNT) by decide,
      show ((0#64 : BitVec 64) == 0#64) = true by decide,
      show (!decide ((0x20000#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = false by decide,
      Bool.false_eq_true, ↓reduceIte] at h
    exact h

/-- `mmap` deterministic error/trap paths (bad prot, bad flags, `len = 0`, `MAP_FIXED` frozen). -/
theorem mmap_error_uniqueness :
    let mFrozen := Mem.empty.mapFresh 0x20000#64 4096 Perm.rx
    let sBadProt := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 4096#64 0x4#64 MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let sBadFlags := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW 0x1#64 0#64 0#64
    let sLen0 := mkSyscallState Mem.empty 65536 SYS_MMAP 0#64 0#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64
    let sFrozen := mkSyscallState mFrozen 65536 SYS_MMAP 0x20000#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON_FIXED 0#64 0#64
    (∀ s', execMmapRel sBadProt s' → s'.status ≠ .Running) ∧
    (∀ s', execMmapRel sBadFlags s' → s'.status ≠ .Running) ∧
    (∀ s', execMmapRel sLen0 s' → s' = (sLen0.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execMmapRel sFrozen s' → s' = sFrozen.setStatus (.Exception "MAP_FIXED on frozen memory")) := by
  intro mFrozen sBadProt sBadFlags sLen0 sFrozen
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s' h; rw [execMmapRel_def] at h
    have hx2 : sBadProt.readReg64 .x2 = 0x4#64 := by decide
    rw [hx2] at h
    simp only [show ((0x4#64 != MMAP_PROT_RW && 0x4#64 != MMAP_PROT_NONE && 0x4#64 != MMAP_PROT_READ) ||
      !mmapFlagsSupported (sBadProt.readReg64 .x3) ||
      sBadProt.readReg64 .x5 != 0#64) = true by decide, ↓reduceIte] at h
    rw [h]; decide
  · intro s' h; rw [execMmapRel_def] at h
    have hx2 : sBadFlags.readReg64 .x2 = MMAP_PROT_RW := by decide
    have hx3 : sBadFlags.readReg64 .x3 = 0x1#64 := by decide
    have hx5 : sBadFlags.readReg64 .x5 = 0#64 := by decide
    rw [hx2, hx3, hx5] at h
    simp only [show ((MMAP_PROT_RW != MMAP_PROT_RW && MMAP_PROT_RW != MMAP_PROT_NONE &&
        MMAP_PROT_RW != MMAP_PROT_READ) ||
      !mmapFlagsSupported 0x1#64 || 0#64 != 0#64) = true by decide, ↓reduceIte] at h
    rw [h]; decide
  · intro s' h; rw [execMmapRel_def] at h
    have hx1 : sLen0.readReg64 .x1 = 0#64 := by decide
    have hx2 : sLen0.readReg64 .x2 = MMAP_PROT_RW := by decide
    have hx3 : sLen0.readReg64 .x3 = MMAP_FLAGS_PRIVATE_ANON := by decide
    have hx5 : sLen0.readReg64 .x5 = 0#64 := by decide
    rw [hx1, hx2, hx3, hx5] at h
    simp only [show ((MMAP_PROT_RW != MMAP_PROT_RW && MMAP_PROT_RW != MMAP_PROT_NONE &&
          MMAP_PROT_RW != MMAP_PROT_READ) ||
        !mmapFlagsSupported MMAP_FLAGS_PRIVATE_ANON || 0#64 != 0#64) = false by decide,
      show ((0#64 : BitVec 64).toNat == 0) = true by decide, Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; rw [execMmapRel_def] at h
    have hx0 : sFrozen.readReg64 .x0 = 0x20000#64 := by decide
    have hx1 : sFrozen.readReg64 .x1 = 4096#64 := by decide
    have hx2 : sFrozen.readReg64 .x2 = MMAP_PROT_RW := by decide
    have hx3 : sFrozen.readReg64 .x3 = MMAP_FLAGS_PRIVATE_ANON_FIXED := by decide
    have hx5 : sFrozen.readReg64 .x5 = 0#64 := by decide
    have hsz : pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
    have hfroz : sFrozen.mem.allPerm (fun p => !p.frozen) 0x20000#64 4096 = false := by
      apply allPerm_eq_false_of_exists _ _ 0x20000#64 4096 0 (by omega)
      decide
    rw [hx0, hx1, hx2, hx3, hx5] at h
    simp only [show ((MMAP_PROT_RW != MMAP_PROT_RW && MMAP_PROT_RW != MMAP_PROT_NONE &&
          MMAP_PROT_RW != MMAP_PROT_READ) ||
        !mmapFlagsSupported MMAP_FLAGS_PRIVATE_ANON_FIXED || 0#64 != 0#64) = false by decide,
      show ((4096#64 : BitVec 64).toNat == 0) = false by decide,
      show (!decide ((4096#64 : BitVec 64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false by decide,
      show ((MMAP_FLAGS_PRIVATE_ANON_FIXED &&& MAP_FIXED_NOREPLACE) != 0#64) = false by decide,
      show ((MMAP_FLAGS_PRIVATE_ANON_FIXED &&& MAP_FIXED) != 0#64) = true by decide,
      hsz,
      show ((0x20000#64 : BitVec 64).toNat % PAGE_SIZE != 0 ||
        (0x20000#64 : BitVec 64).toNat < MMAP_MIN_ADDR ||
        !decide ((0x20000#64 : BitVec 64).toNat + 4096 ≤ 2 ^ 48)) = false by decide,
      hfroz, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h
    exact h

/-- `mremap` deterministic error/trap paths (bad flags, unaligned `oldAddr`, `newLen = 0`, `oldLen = 0`). -/
theorem mremap_error_uniqueness :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let sBadFlags := mkSyscallState m0 65536 SYS_MREMAP 0x20000#64 4096#64 4096#64 2#64 0#64 0#64
    let sUnalign := mkSyscallState m0 65536 SYS_MREMAP 0x20001#64 4096#64 4096#64 0#64 0#64 0#64
    let sNew0 := mkSyscallState m0 65536 SYS_MREMAP 0x20000#64 4096#64 0#64 0#64 0#64 0#64
    let sOld0 := mkSyscallState m0 65536 SYS_MREMAP 0x20000#64 0#64 4096#64 0#64 0#64 0#64
    (∀ s', execMremapRel sBadFlags s' → s' = sBadFlags.setStatus (.Exception "unmodeled mremap flags")) ∧
    (∀ s', execMremapRel sUnalign s' → s' = (sUnalign.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execMremapRel sNew0 s' → s' = (sNew0.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execMremapRel sOld0 s' → s' = sOld0.setStatus (.Exception "unmodeled mremap (old_size == 0)")) := by
  intro m0 sBadFlags sUnalign sNew0 sOld0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s' h; rw [execMremapRel_def] at h
    have hx3 : sBadFlags.readReg64 .x3 = 2#64 := by decide
    rw [hx3] at h
    simp only [show (2#64 != 0#64 && 2#64 != MREMAP_MAYMOVE) = true by decide, ↓reduceIte] at h
    exact h
  · intro s' h; rw [execMremapRel_def] at h
    have hx0 : sUnalign.readReg64 .x0 = 0x20001#64 := by decide
    have hx2 : sUnalign.readReg64 .x2 = 4096#64 := by decide
    have hx3 : sUnalign.readReg64 .x3 = 0#64 := by decide
    rw [hx0, hx2, hx3] at h
    simp only [show (0#64 != 0#64 && 0#64 != MREMAP_MAYMOVE) = false by decide,
      show ((untaggedAddr 0x20001#64).toNat % PAGE_SIZE != 0 || (4096#64 : BitVec 64).toNat == 0 ||
        !decide ((4096#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = true by decide,
      Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; rw [execMremapRel_def] at h
    have hx0 : sNew0.readReg64 .x0 = 0x20000#64 := by decide
    have hx2 : sNew0.readReg64 .x2 = 0#64 := by decide
    have hx3 : sNew0.readReg64 .x3 = 0#64 := by decide
    rw [hx0, hx2, hx3] at h
    simp only [show (0#64 != 0#64 && 0#64 != MREMAP_MAYMOVE) = false by decide,
      show ((untaggedAddr 0x20000#64).toNat % PAGE_SIZE != 0 || (0#64 : BitVec 64).toNat == 0 ||
        !decide ((0#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = true by decide,
      Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; rw [execMremapRel_def] at h
    have hx0 : sOld0.readReg64 .x0 = 0x20000#64 := by decide
    have hx1 : sOld0.readReg64 .x1 = 0#64 := by decide
    have hx2 : sOld0.readReg64 .x2 = 4096#64 := by decide
    have hx3 : sOld0.readReg64 .x3 = 0#64 := by decide
    rw [hx0, hx1, hx2, hx3] at h
    simp only [show (0#64 != 0#64 && 0#64 != MREMAP_MAYMOVE) = false by decide,
      show ((untaggedAddr 0x20000#64).toNat % PAGE_SIZE != 0 || (4096#64 : BitVec 64).toNat == 0 ||
        !decide ((4096#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = false by decide,
      show ((0#64 : BitVec 64).toNat == 0 || !decide ((0#64 : BitVec 64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = true by decide,
      Bool.false_eq_true, ↓reduceIte] at h
    exact h

/-- `clock_gettime` deterministic error/trap paths (bad `clockid`, `EFAULT`). -/
theorem clock_gettime_error_uniqueness :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let sBadClk := mkSyscallState m0 65536 SYS_CLOCK_GETTIME 8#64 0x20000#64 0#64 0#64 0#64 0#64
    let sEfault := mkSyscallState Mem.empty 65536 SYS_CLOCK_GETTIME 0#64 0x20000#64 0#64 0#64 0#64 0#64
    (∀ s', execClockGettimeRel sBadClk s' → s' = sBadClk.setStatus (.Exception "unmodeled clock_gettime clockid")) ∧
    (∀ s', execClockGettimeRel sEfault s' → s' = (sEfault.writeReg64 .x0 EFAULT_RET).advancePC) := by
  intro m0 sBadClk sEfault
  refine ⟨?_, ?_⟩
  · intro s' h; rw [execClockGettimeRel_def] at h
    have hx0 : sBadClk.readReg32 .x0 = 8#32 := by decide
    rw [hx0] at h
    simp only [show (8#32 : BitVec 32).toNat > 7 by decide, ↓reduceIte] at h
    exact h
  · intro s' h; rw [execClockGettimeRel_def] at h
    have hx0 : sEfault.readReg32 .x0 = 0#32 := by decide
    have hx1 : sEfault.readReg64 .x1 = 0x20000#64 := by decide
    rw [hx0, hx1] at h
    simp only [show ¬ ((0#32 : BitVec 32).toNat > 7) by decide,
      show (!decide ((0x20000#64 : BitVec 64).toNat + 16 ≤ USER_VA_LIMIT)) = false by decide,
      show (!sEfault.mem.canWrite 0x20000#64 16) = true by decide,
      show (sEfault.mem.canWrite 0x20000#64 1) = false by decide,
      Bool.false_eq_true, ↓reduceIte] at h
    exact h

/-- `sched_getaffinity` deterministic `-EINVAL` paths (misaligned `len`, wrap-to-zero `len`). -/
theorem sched_getaffinity_error_uniqueness :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let sMisalign := mkSyscallState m0 65536 SYS_SCHED_GETAFFINITY 0#64 4#64 0x20000#64 0#64 0#64 0#64
    let sWrap := mkSyscallState m0 65536 SYS_SCHED_GETAFFINITY 0#64 0x20000000#64 0x20000#64 0#64 0#64 0#64
    (∀ s', execSchedGetaffinityRel sMisalign s' → s' = (sMisalign.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execSchedGetaffinityRel sWrap s' → s' = (sWrap.writeReg64 .x0 (-EINVAL)).advancePC) :=
  ⟨fun _ => sched_getaffinity_einval_of_bad_len _ _ (by rw [mkSyscallState_readReg32_x1]; decide),
   fun _ => sched_getaffinity_einval_of_bad_len _ _ (by rw [mkSyscallState_readReg32_x1]; decide)⟩

private def customFdFs : FsState :=
  ({} : FsState).setFd 3#64 (some { accMode := .rdwr, kind := .custom 0 })

/-- `pread64` deterministic `-errno` and `.Exception` paths (negative `pos`, negative `fd`,
    socket `fd`, custom `fd`). -/
theorem pread64_error_uniqueness :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let sNegPos := mkSyscallStateFs m0 opaqueFileFs 65536 SYS_PREAD64 3#64 0x20000#64 4#64 (-1#64) 0#64 0#64
    let sBadFd := mkSyscallStateFs m0 opaqueFileFs 65536 SYS_PREAD64 (-1#64) 0x20000#64 4#64 0#64 0#64 0#64
    let sSockFd := mkSyscallStateFs m0 pollSockFs 65536 SYS_PREAD64 3#64 0x20000#64 4#64 0#64 0#64 0#64
    let sCustom := mkSyscallStateFs m0 customFdFs 65536 SYS_PREAD64 3#64 0x20000#64 4#64 0#64 0#64 0#64
    (∀ s', execPread64Rel sNegPos s' → s' = (sNegPos.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execPread64Rel sBadFd s' → s' = (sBadFd.writeReg64 .x0 (-EBADF)).advancePC) ∧
    (∀ s', execPread64Rel sSockFd s' → s' = (sSockFd.writeReg64 .x0 (-ESPIPE)).advancePC) ∧
    (∀ s', execPread64Rel sCustom s' → s' = sCustom.setStatus (.Exception "unmodeled non-file fd")) := by
  intro m0 sNegPos sBadFd sSockFd sCustom
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s' h; unfold execPread64Rel AsmCore.execPread64Rel at h
    have ha3 : (arm64Args sNegPos).a3 = -1#64 := by decide
    rw [ha3] at h; dsimp only at h
    simp only [show ((-1#64 : BitVec 64).slt 0#64) = true by decide, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execPread64Rel AsmCore.execPread64Rel at h
    have ha0 : (arm64Args sBadFd).a0 = -1#64 := by decide
    have ha3 : (arm64Args sBadFd).a3 = 0#64 := by decide
    rw [ha0, ha3] at h; dsimp only at h
    simp only [show ((0#64 : BitVec 64).slt 0#64) = false by decide,
      
      Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execPread64Rel AsmCore.execPread64Rel at h
    have ha0 : (arm64Args sSockFd).a0 = 3#64 := by decide
    have ha3 : (arm64Args sSockFd).a3 = 0#64 := by decide
    have hfd : sSockFd.os.fs.fds 3#64 = some { accMode := .rdwr, kind := .socket (.unix .stream) } := rfl
    rw [ha0, ha3] at h; dsimp only at h
    simp only [show ((0#64 : BitVec 64).slt 0#64) = false by decide,
      
      
      
      Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execPread64Rel AsmCore.execPread64Rel at h
    have ha0 : (arm64Args sCustom).a0 = 3#64 := by decide
    have ha3 : (arm64Args sCustom).a3 = 0#64 := by decide
    have hfd : sCustom.os.fs.fds 3#64 = some { accMode := .rdwr, kind := .custom 0 } := rfl
    rw [ha0, ha3] at h; dsimp only at h
    simp only [show ((0#64 : BitVec 64).slt 0#64) = false by decide,
      
      
      
      
      
      
      
      Bool.false_eq_true, ↓reduceIte] at h
    exact h

/-- `readlinkat` deterministic `-errno` and `.Exception` paths (`bufsiz ≤ 0`, non-symlink target,
    unwritable `buf`, partial-fault `copy_to_user`). -/
theorem readlinkat_error_uniqueness :
    let m0 := readlinkatOpaqueMem
    let fsReg := ({} : FsState).setFile "lnk" (some (.file [1#8]))
    let fsSym := ({} : FsState).setFile "lnk" (some (.symlink [0x61#8, 0x62#8]))
    let sBufsiz0 := mkSyscallStateFs m0 opaqueSymlinkFs 65536
      SYS_READLINKAT (AT_FDCWD_W32.zeroExtend 64) 0x20100#64 0x20000#64 0#64 0#64 0#64
    let sNotSym := mkSyscallStateFs m0 fsReg 65536
      SYS_READLINKAT (AT_FDCWD_W32.zeroExtend 64) 0x20100#64 0x20000#64 16#64 0#64 0#64
    let sEfault := mkSyscallStateFs m0 fsSym 65536
      SYS_READLINKAT (AT_FDCWD_W32.zeroExtend 64) 0x20100#64 0x30000#64 16#64 0#64 0#64
    let sPartial := mkSyscallStateFs m0 fsSym 65536
      SYS_READLINKAT (AT_FDCWD_W32.zeroExtend 64) 0x20100#64 0x20fff#64 16#64 0#64 0#64
    (∀ s', execReadlinkatRel sBufsiz0 s' → s' = (sBufsiz0.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execReadlinkatRel sNotSym s' → s' = (sNotSym.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execReadlinkatRel sEfault s' → s' = (sEfault.writeReg64 .x0 EFAULT_RET).advancePC) ∧
    (∀ s', execReadlinkatRel sPartial s' →
      s' = sPartial.setStatus (.Exception "unmodeled readlinkat partial-fault copy_to_user")) := by
  intro m0 fsReg fsSym sBufsiz0 sNotSym sEfault sPartial
  have hrc : readCString m0 0x20100#64 = .ok "lnk" := by decide
  have hdfd : (AT_FDCWD_W32.zeroExtend 64).truncate 32 = AT_FDCWD_W32 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s' h; unfold execReadlinkatRel AsmCore.execReadlinkatRel at h
    have ha3 : (arm64Args sBufsiz0).a3 = 0#64 := by decide
    rw [ha3] at h; dsimp only at h
    simp only [show (((0#64 : BitVec 64).truncate 32).sle 0#32) = true by decide, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execReadlinkatRel AsmCore.execReadlinkatRel at h
    have ha0 : (arm64Args sNotSym).a0 = AT_FDCWD_W32.zeroExtend 64 := by decide
    have ha1 : (arm64Args sNotSym).a1 = 0x20100#64 := by decide
    have ha3 : (arm64Args sNotSym).a3 = 16#64 := by decide
    have hres : resolveAtPath fsReg AT_FDCWD_W32 "lnk" false false false false false true =
        .ok (some [], some ["lnk"], some 2) := by decide
    have hino : fsReg.tree.inodes 2 = some (FsInode.ofFsEntry (.file [1#8])) := rfl
    have hmem : sNotSym.mem = m0 := rfl
    have hfs : sNotSym.os.fs = fsReg := rfl
    rw [ha0, ha1, ha3] at h; dsimp only at h
    simp only [show (((16#64 : BitVec 64).truncate 32).sle 0#32) = false by decide,
      hmem, hfs, hrc, hdfd, hres, hino, FsInode.ofFsEntry,
      show ("lnk" : String).isEmpty = false by decide, Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execReadlinkatRel AsmCore.execReadlinkatRel at h
    have ha0 : (arm64Args sEfault).a0 = AT_FDCWD_W32.zeroExtend 64 := by decide
    have ha1 : (arm64Args sEfault).a1 = 0x20100#64 := by decide
    have ha2 : (arm64Args sEfault).a2 = 0x30000#64 := by decide
    have ha3 : (arm64Args sEfault).a3 = 16#64 := by decide
    have hres : resolveAtPath fsSym AT_FDCWD_W32 "lnk" false false false false false true =
        .ok (some [], some ["lnk"], some 2) := by decide
    have hino : fsSym.tree.inodes 2 = some (FsInode.ofFsEntry (.symlink [0x61#8, 0x62#8])) := rfl
    have hmem : sEfault.mem = m0 := rfl
    have hfs : sEfault.os.fs = fsSym := rfl
    have hcw2 : m0.canWrite 0x30000#64 2 = false := by decide
    have hcw1 : m0.canWrite 0x30000#64 1 = false := by decide
    rw [ha0, ha1, ha2, ha3] at h; dsimp only at h
    simp only [show (((16#64 : BitVec 64).truncate 32).sle 0#32) = false by decide,
      hmem, hfs, hrc, hdfd, hres, hino, FsInode.ofFsEntry,
      show min ((16#64 : BitVec 64).truncate 32).toNat ([0x61#8, 0x62#8] : List (BitVec 8)).length = 2 by decide,
      show (!decide ((0x30000#64 : BitVec 64).toNat + 2 ≤ arm64Abi.userVaLimit.toNat)) = false by decide,
      hcw2, hcw1, Bool.not_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execReadlinkatRel AsmCore.execReadlinkatRel at h
    have ha0 : (arm64Args sPartial).a0 = AT_FDCWD_W32.zeroExtend 64 := by decide
    have ha1 : (arm64Args sPartial).a1 = 0x20100#64 := by decide
    have ha2 : (arm64Args sPartial).a2 = 0x20fff#64 := by decide
    have ha3 : (arm64Args sPartial).a3 = 16#64 := by decide
    have hres : resolveAtPath fsSym AT_FDCWD_W32 "lnk" false false false false false true =
        .ok (some [], some ["lnk"], some 2) := by decide
    have hino : fsSym.tree.inodes 2 = some (FsInode.ofFsEntry (.symlink [0x61#8, 0x62#8])) := rfl
    have hmem : sPartial.mem = m0 := rfl
    have hfs : sPartial.os.fs = fsSym := rfl
    have hcw2 : m0.canWrite 0x20fff#64 2 = false := by decide
    have hcw1 : m0.canWrite 0x20fff#64 1 = true := by decide
    rw [ha0, ha1, ha2, ha3] at h; dsimp only at h
    simp only [show (((16#64 : BitVec 64).truncate 32).sle 0#32) = false by decide,
      hmem, hfs, hrc, hdfd, hres, hino, FsInode.ofFsEntry,
      show min ((16#64 : BitVec 64).truncate 32).toNat ([0x61#8, 0x62#8] : List (BitVec 8)).length = 2 by decide,
      show (!decide ((0x20fff#64 : BitVec 64).toNat + 2 ≤ arm64Abi.userVaLimit.toNat)) = false by decide,
      hcw2, hcw1, Bool.not_false, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h
    exact h

private def badTspMem : Memory :=
  loadRwBytes 0x20100#64 (leBytes64 0#64 ++ leBytes64 1000000000#64) (Mem.empty.mapZero 0x20000#64 4096)

private theorem execPpollRel_bad_tsp_unique {s s' : State} {tvSec tvNsec : BitVec 64}
    (htsp : (s.readReg64 .x2 == 0#64) = false)
    (hread : readTimespec s.mem (s.readReg64 .x2) = .ok (tvSec, tvNsec))
    (hbad : (tvSec.slt 0#64 || tvNsec.slt 0#64 || !decide (tvNsec.toNat < NSEC_PER_SEC)) = true)
    (hrel : execPpollRel s s') :
    s' = (s.writeReg64 .x0 (-EINVAL)).advancePC := by
  unfold execPpollRel AsmCore.execPpollRel at hrel
  dsimp only [arm64Args] at hrel
  simp (config := { zeta := false }) only [htsp, hread, hbad, Bool.false_eq_true, ↓reduceIte] at hrel
  exact hrel

private theorem execPpollRel_null_tsp_head {s s' : State}
    (htsp : s.readReg64 .x2 = 0#64)
    (hrel : execPpollRel s s') :
    let ufds := s.readReg64 .x0
    let nfds := (s.readReg64 .x1 |>.truncate 32).toNat
    let sigmask := s.readReg64 .x3
    let sigsetsize := s.readReg64 .x4
    if sigmask != 0#64 && sigsetsize != 8#64 then
      s' = (s.writeReg64 .x0 (-EINVAL)).advancePC
    else if sigmask != 0#64 then
      if !decide (sigmask.toNat + 8 ≤ 2 ^ 64) || !s.mem.allPerm (·.r) sigmask 8 then
        s' = (s.writeReg64 .x0 EFAULT_RET).advancePC
      else
        s' = s.setStatus (.Exception "unmodeled ppoll (non-null sigmask)")
    else if nfds > FsState.maxOpenFds then
      s' = (s.writeReg64 .x0 (-EINVAL)).advancePC
    else if nfds == 0 then
      if !decide (ufds.toNat ≤ USER_VA_LIMIT) then
        s' = (s.writeReg64 .x0 EFAULT_RET).advancePC
      else
        s' = s.setStatus (.Exception "unmodeled ppoll (null timeout)")
    else True := by
  unfold execPpollRel AsmCore.execPpollRel at hrel
  dsimp only [arm64Args, arm64Abi] at hrel
  have hva : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := rfl
  simp (config := { zeta := false }) only [htsp, beq_self_eq_true, ↓reduceIte] at hrel
  by_cases h1 : (s.readReg64 .x3 != 0#64 && s.readReg64 .x4 != 8#64) = true
  · simp only [h1, ↓reduceIte] at hrel ⊢; exact hrel
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrel ⊢
    by_cases h2 : (s.readReg64 .x3 != 0#64) = true
    · simp only [h2, ↓reduceIte] at hrel ⊢
      by_cases h2a : (!decide ((s.readReg64 .x3).toNat + 8 ≤ 2 ^ 64) ||
          !s.mem.allPerm (·.r) (s.readReg64 .x3) 8) = true
      · simp only [h2a, ↓reduceIte] at hrel ⊢; exact hrel
      · simp only [h2a, Bool.false_eq_true, ↓reduceIte] at hrel ⊢; exact hrel
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hrel ⊢
      by_cases h3 : ((s.readReg64 .x1).truncate 32).toNat > FsState.maxOpenFds
      · simp only [h3, ↓reduceIte] at hrel ⊢; exact hrel
      · simp only [h3, ↓reduceIte] at hrel ⊢
        by_cases h4 : (((s.readReg64 .x1).truncate 32).toNat == 0) = true
        · simp only [h4, hva, ↓reduceIte] at hrel ⊢
          by_cases h4a : (!decide ((s.readReg64 .x0).toNat ≤ USER_VA_LIMIT)) = true
          · simp only [h4a, ↓reduceIte] at hrel ⊢; exact hrel
          · simp only [h4a, Bool.false_eq_true, ↓reduceIte] at hrel ⊢; exact hrel
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]

/-- `ppoll` deterministic `-errno` and `.Exception` paths (invalid `tv_nsec`, bad `sigsetsize`,
    `nfds > maxOpenFds`, non-null `sigmask`, null timeout with `nfds = 0`). -/
theorem ppoll_error_uniqueness :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let sBadTsp := mkSyscallStateFs badTspMem {} 65536 SYS_PPOLL 0x20000#64 0#64 0x20100#64 0#64 8#64 0#64
    let sBadSigSz := mkSyscallStateFs m0 {} 65536 SYS_PPOLL 0x20000#64 0#64 0#64 0x20200#64 4#64 0#64
    let sBigNfds := mkSyscallStateFs m0 {} 65536 SYS_PPOLL 0x20000#64 1025#64 0#64 0#64 8#64 0#64
    let sSigTrap := mkSyscallStateFs m0 {} 65536 SYS_PPOLL 0x20000#64 0#64 0#64 0x20200#64 8#64 0#64
    let sNullTmo := mkSyscallStateFs m0 {} 65536 SYS_PPOLL 0x20000#64 0#64 0#64 0#64 8#64 0#64
    (∀ s', execPpollRel sBadTsp s' → s' = (sBadTsp.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execPpollRel sBadSigSz s' → s' = (sBadSigSz.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execPpollRel sBigNfds s' → s' = (sBigNfds.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execPpollRel sSigTrap s' → s' = sSigTrap.setStatus (.Exception "unmodeled ppoll (non-null sigmask)")) ∧
    (∀ s', execPpollRel sNullTmo s' → s' = sNullTmo.setStatus (.Exception "unmodeled ppoll (null timeout)")) := by
  intro m0 sBadTsp sBadSigSz sBigNfds sSigTrap sNullTmo
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s' h
    have hx2 : sBadTsp.readReg64 .x2 = 0x20100#64 := by decide
    refine execPpollRel_bad_tsp_unique (tvSec := 0#64) (tvNsec := 1000000000#64) ?_ ?_ (by decide) h
    · rw [hx2]; decide
    · rw [hx2]; decide
  · intro s' h
    have hx2 : sBadSigSz.readReg64 .x2 = 0#64 := by decide
    have hhead := execPpollRel_null_tsp_head hx2 h
    have hx3 : sBadSigSz.readReg64 .x3 = 0x20200#64 := by decide
    have hx4 : sBadSigSz.readReg64 .x4 = 4#64 := by decide
    simp only [hx3, hx4,
      show ((0x20200#64 : BitVec 64) != 0#64 && (4#64 : BitVec 64) != 8#64) = true by decide,
      ↓reduceIte] at hhead
    exact hhead
  · intro s' h
    have hx2 : sBigNfds.readReg64 .x2 = 0#64 := by decide
    have hhead := execPpollRel_null_tsp_head hx2 h
    have hx1 : sBigNfds.readReg64 .x1 = 1025#64 := by decide
    have hx3 : sBigNfds.readReg64 .x3 = 0#64 := by decide
    have hx4 : sBigNfds.readReg64 .x4 = 8#64 := by decide
    simp only [hx1, hx3, hx4,
      show ((0#64 : BitVec 64) != 0#64) = false by decide,
      show (((1025#64 : BitVec 64).truncate 32).toNat > FsState.maxOpenFds) by decide,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hhead
    exact hhead
  · intro s' h
    have hx2 : sSigTrap.readReg64 .x2 = 0#64 := by decide
    have hhead := execPpollRel_null_tsp_head hx2 h
    have hx3 : sSigTrap.readReg64 .x3 = 0x20200#64 := by decide
    have hx4 : sSigTrap.readReg64 .x4 = 8#64 := by decide
    have hsr : (!decide ((0x20200#64 : BitVec 64).toNat + 8 ≤ 2 ^ 64) ||
        !sSigTrap.mem.allPerm (·.r) 0x20200#64 8) = false := by decide
    simp only [hx3, hx4,
      show ((0x20200#64 : BitVec 64) != 0#64) = true by decide,
      show ((8#64 : BitVec 64) != 8#64) = false by decide,
      hsr, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hhead
    exact hhead
  · intro s' h
    have hx2 : sNullTmo.readReg64 .x2 = 0#64 := by decide
    have hhead := execPpollRel_null_tsp_head hx2 h
    have hx0 : sNullTmo.readReg64 .x0 = 0x20000#64 := by decide
    have hx1 : sNullTmo.readReg64 .x1 = 0#64 := by decide
    have hx3 : sNullTmo.readReg64 .x3 = 0#64 := by decide
    have hx4 : sNullTmo.readReg64 .x4 = 8#64 := by decide
    simp only [hx0, hx1, hx3, hx4,
      show ((0#64 : BitVec 64) != 0#64) = false by decide,
      show (((0#64 : BitVec 64).truncate 32).toNat) = 0 by decide,
      show ¬ (0 > FsState.maxOpenFds) by decide,
      show ((0 : Nat) == 0) = true by decide,
      show (!decide ((0x20000#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = false by decide,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hhead
    exact hhead

/-- `connect` deterministic `-errno` and `.Exception` paths (bad `fd`, `addrlen > 128`,
    non-socket `fd`, `AF_UNIX` trap). -/
theorem connect_error_uniqueness :
    let m0 := connectSockaddrMem
    let sBadFd := mkSyscallStateFs m0 {} 65536 SYS_CONNECT (-1#64) 0x20000#64 16#64 0#64 0#64 0#64
    let sBadLen := mkSyscallStateFs m0 (unconnTcpFs false) 65536 SYS_CONNECT 3#64 0x20000#64 129#64 0#64 0#64 0#64
    let sNotSock := mkSyscallStateFs m0 opaqueFileFs 65536 SYS_CONNECT 3#64 0x20000#64 16#64 0#64 0#64 0#64
    let sUnixTrap := mkSyscallStateFs m0 pollSockFs 65536 SYS_CONNECT 3#64 0x20000#64 16#64 0#64 0#64 0#64
    (∀ s', execConnectRel sBadFd s' → s' = (sBadFd.writeReg64 .x0 (-EBADF)).advancePC) ∧
    (∀ s', execConnectRel sBadLen s' → s' = (sBadLen.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execConnectRel sNotSock s' → s' = (sNotSock.writeReg64 .x0 (-ENOTSOCK)).advancePC) ∧
    (∀ s', execConnectRel sUnixTrap s' →
      s' = sUnixTrap.setStatus (.Exception "unmodeled connect on AF_UNIX socket")) := by
  intro m0 sBadFd sBadLen sNotSock sUnixTrap
  have hr : (!decide ((0x20000#64 : BitVec 64).toNat + 16 ≤ arm64Abi.userVaLimit.toNat) ||
      !m0.allPerm (·.r) 0x20000#64 16) = false := by decide
  have hcr : (!m0.canRead 0x20000#64 16) = false := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s' h; unfold execConnectRel AsmCore.execConnectRel at h
    have ha0 : (arm64Args sBadFd).a0 = -1#64 := by decide
    have hlk : sBadFd.os.fs.lookupFd ((-1#64 : BitVec 64).truncate 32) = .errno 9#64 := by decide
    rw [ha0] at h; dsimp only at h; rw [hlk] at h
    exact h
  · intro s' h; unfold execConnectRel AsmCore.execConnectRel at h
    have ha0 : (arm64Args sBadLen).a0 = 3#64 := by decide
    have ha2 : (arm64Args sBadLen).a2 = 129#64 := by decide
    have hfd : sBadLen.os.fs.fds 3#64 =
        some { accMode := .rdwr, nonblock := false, kind := .socket (.inet .stream .unconnected) } := rfl
    rw [ha0, ha2] at h; dsimp only at h
    simp only [
      
      
      show (((129#64 : BitVec 64).truncate 32).slt 0#32 ||
        decide (((129#64 : BitVec 64).truncate 32).toNat > 128)) = true by decide,
      ↓reduceIte] at h
    exact h
  · intro s' h; unfold execConnectRel AsmCore.execConnectRel at h
    have ha0 : (arm64Args sNotSock).a0 = 3#64 := by decide
    have ha1 : (arm64Args sNotSock).a1 = 0x20000#64 := by decide
    have ha2 : (arm64Args sNotSock).a2 = 16#64 := by decide
    have hfd : sNotSock.os.fs.fds 3#64 =
        some { ino := 2, accMode := .rdonly, offset := 7, kind := .localFile } := rfl
    rw [ha0, ha1, ha2] at h; dsimp only at h
    simp only [
      
      
      show (((16#64 : BitVec 64).truncate 32).toNat) = 16 by decide,
      show (((16#64 : BitVec 64).truncate 32).slt 0#32) = false by decide,
      show decide (16 > 128) = false by decide,
      show decide (16 > 0) = true by decide,
      show sNotSock.mem = m0 from rfl, hr, hcr,
      Bool.false_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execConnectRel AsmCore.execConnectRel at h
    have ha0 : (arm64Args sUnixTrap).a0 = 3#64 := by decide
    have ha1 : (arm64Args sUnixTrap).a1 = 0x20000#64 := by decide
    have ha2 : (arm64Args sUnixTrap).a2 = 16#64 := by decide
    have hfd : sUnixTrap.os.fs.fds 3#64 =
        some { accMode := .rdwr, kind := .socket (.unix .stream) } := rfl
    rw [ha0, ha1, ha2] at h; dsimp only at h
    simp only [
      
      
      show (((16#64 : BitVec 64).truncate 32).toNat) = 16 by decide,
      show (((16#64 : BitVec 64).truncate 32).slt 0#32) = false by decide,
      show decide (16 > 128) = false by decide,
      show decide (16 > 0) = true by decide,
      show sUnixTrap.mem = m0 from rfl, hr, hcr,
      Bool.false_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h
    exact h

private def unconnUdpFs : FsState :=
  ({} : FsState).setFd 3#64 (some { accMode := .rdwr, kind := .socket (.inet .dgram .unconnected) })

/-- `sendto` deterministic `-errno` and `.Exception` paths (bad `fd`, non-socket `fd`,
    unconnected UDP without destination `-EDESTADDRREQ`, unmodeled flags). -/
theorem sendto_error_uniqueness :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let sBadFd := mkSyscallStateFs m0 {} 65536 SYS_SENDTO (-1#64) 0x20000#64 4#64 0#64 0#64 0#64
    let sNotSock := mkSyscallStateFs m0 opaqueFileFs 65536 SYS_SENDTO 3#64 0x20000#64 4#64 0#64 0#64 0#64
    let sUnconnUdp := mkSyscallStateFs m0 unconnUdpFs 65536 SYS_SENDTO 3#64 0x20000#64 4#64 0#64 0#64 0#64
    let sBadFlags := mkSyscallStateFs m0 pollSockFs 65536 SYS_SENDTO 3#64 0x20000#64 4#64 1#64 0#64 0#64
    (∀ s', execSendtoRel sBadFd s' → s' = (sBadFd.writeReg64 .x0 (-EBADF)).advancePC) ∧
    (∀ s', execSendtoRel sNotSock s' → s' = (sNotSock.writeReg64 .x0 (-ENOTSOCK)).advancePC) ∧
    (∀ s', execSendtoRel sUnconnUdp s' → s' = (sUnconnUdp.writeReg64 .x0 (-89#64)).advancePC) ∧
    (∀ s', execSendtoRel sBadFlags s' → s' = sBadFlags.setStatus (.Exception "unmodeled sendto flags")) := by
  intro m0 sBadFd sNotSock sUnconnUdp sBadFlags
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s' h; unfold execSendtoRel AsmCore.execSendtoRel at h
    have ha0 : (arm64Args sBadFd).a0 = -1#64 := by decide
    have ha1 : (arm64Args sBadFd).a1 = 0x20000#64 := by decide
    have ha2 : (arm64Args sBadFd).a2 = 4#64 := by decide
    rw [ha0, ha1, ha2] at h; dsimp only at h
    simp only [show min (4#64 : BitVec 64).toNat MAX_RW_COUNT = 4 by decide,
      show (!decide ((0x20000#64 : BitVec 64).toNat + 4 ≤ arm64Abi.userVaLimit.toNat)) = false by decide,
      
      Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execSendtoRel AsmCore.execSendtoRel at h
    have ha0 : (arm64Args sNotSock).a0 = 3#64 := by decide
    have ha1 : (arm64Args sNotSock).a1 = 0x20000#64 := by decide
    have ha2 : (arm64Args sNotSock).a2 = 4#64 := by decide
    have hfd : sNotSock.os.fs.fds 3#64 =
        some { ino := 2, accMode := .rdonly, offset := 7, kind := .localFile } := rfl
    rw [ha0, ha1, ha2] at h; dsimp only at h
    simp only [show min (4#64 : BitVec 64).toNat MAX_RW_COUNT = 4 by decide,
      show (!decide ((0x20000#64 : BitVec 64).toNat + 4 ≤ arm64Abi.userVaLimit.toNat)) = false by decide,
      
      
      Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execSendtoRel AsmCore.execSendtoRel at h
    have ha0 : (arm64Args sUnconnUdp).a0 = 3#64 := by decide
    have ha1 : (arm64Args sUnconnUdp).a1 = 0x20000#64 := by decide
    have ha2 : (arm64Args sUnconnUdp).a2 = 4#64 := by decide
    have ha3 : (arm64Args sUnconnUdp).a3 = 0#64 := by decide
    have ha4 : (arm64Args sUnconnUdp).a4 = 0#64 := by decide
    have hfd : sUnconnUdp.os.fs.fds 3#64 =
        some { accMode := .rdwr, kind := .socket (.inet .dgram .unconnected) } := rfl
    rw [ha0, ha1, ha2, ha3, ha4] at h; dsimp only at h
    simp only [show min (4#64 : BitVec 64).toNat MAX_RW_COUNT = 4 by decide,
      show (!decide ((0x20000#64 : BitVec 64).toNat + 4 ≤ arm64Abi.userVaLimit.toNat)) = false by decide,
      
      
      
      show ((0#64 : BitVec 64) != 0#64) = false by decide,
      show (((0#64 : BitVec 64).truncate 32 &&& ~~~(MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32) = false by decide,
      show ¬ (4 > 65535) by decide,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execSendtoRel AsmCore.execSendtoRel at h
    have ha0 : (arm64Args sBadFlags).a0 = 3#64 := by decide
    have ha1 : (arm64Args sBadFlags).a1 = 0x20000#64 := by decide
    have ha2 : (arm64Args sBadFlags).a2 = 4#64 := by decide
    have ha3 : (arm64Args sBadFlags).a3 = 1#64 := by decide
    have ha4 : (arm64Args sBadFlags).a4 = 0#64 := by decide
    have hfd : sBadFlags.os.fs.fds 3#64 =
        some { accMode := .rdwr, kind := .socket (.unix .stream) } := rfl
    rw [ha0, ha1, ha2, ha3, ha4] at h; dsimp only at h
    simp only [show min (4#64 : BitVec 64).toNat MAX_RW_COUNT = 4 by decide,
      show (!decide ((0x20000#64 : BitVec 64).toNat + 4 ≤ arm64Abi.userVaLimit.toNat)) = false by decide,
      
      
      
      show ((0#64 : BitVec 64) != 0#64) = false by decide,
      show (((1#64 : BitVec 64).truncate 32 &&& ~~~(MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32) = true by decide,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    exact h

/-- `recvfrom` deterministic `-errno` and `.Exception` paths (bad `fd`, non-socket `fd`,
    unconnected TCP `-ENOTCONN`, `MSG_TRUNC` on stream socket). -/
theorem recvfrom_error_uniqueness :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let sBadFd := mkSyscallStateFs m0 {} 65536 SYS_RECVFROM (-1#64) 0x20000#64 4#64 0#64 0#64 0#64
    let sNotSock := mkSyscallStateFs m0 opaqueFileFs 65536 SYS_RECVFROM 3#64 0x20000#64 4#64 0#64 0#64 0#64
    let sUnconnTcp := mkSyscallStateFs m0 (unconnTcpFs false) 65536 SYS_RECVFROM 3#64 0x20000#64 4#64 0#64 0#64 0#64
    let sTruncStr := mkSyscallStateFs m0 pollSockFs 65536
      SYS_RECVFROM 3#64 0x20000#64 4#64 (MSG_TRUNC.zeroExtend 64) 0#64 0#64
    (∀ s', execRecvfromRel sBadFd s' → s' = (sBadFd.writeReg64 .x0 (-EBADF)).advancePC) ∧
    (∀ s', execRecvfromRel sNotSock s' → s' = (sNotSock.writeReg64 .x0 (-ENOTSOCK)).advancePC) ∧
    (∀ s', execRecvfromRel sUnconnTcp s' → s' = (sUnconnTcp.writeReg64 .x0 (-ENOTCONN)).advancePC) ∧
    (∀ s', execRecvfromRel sTruncStr s' →
      s' = sTruncStr.setStatus (.Exception "unmodeled recvfrom MSG_TRUNC on stream socket")) := by
  intro m0 sBadFd sNotSock sUnconnTcp sTruncStr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s' h; unfold execRecvfromRel AsmCore.execRecvfromRel at h
    have ha0 : (arm64Args sBadFd).a0 = -1#64 := by decide
    have ha1 : (arm64Args sBadFd).a1 = 0x20000#64 := by decide
    have ha2 : (arm64Args sBadFd).a2 = 4#64 := by decide
    rw [ha0, ha1, ha2] at h; dsimp only at h
    simp only [show min (4#64 : BitVec 64).toNat MAX_RW_COUNT = 4 by decide,
      show (!decide ((0x20000#64 : BitVec 64).toNat + 4 ≤ arm64Abi.userVaLimit.toNat)) = false by decide,
      
      Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execRecvfromRel AsmCore.execRecvfromRel at h
    have ha0 : (arm64Args sNotSock).a0 = 3#64 := by decide
    have ha1 : (arm64Args sNotSock).a1 = 0x20000#64 := by decide
    have ha2 : (arm64Args sNotSock).a2 = 4#64 := by decide
    have hfd : sNotSock.os.fs.fds 3#64 =
        some { ino := 2, accMode := .rdonly, offset := 7, kind := .localFile } := rfl
    rw [ha0, ha1, ha2] at h; dsimp only at h
    simp only [show min (4#64 : BitVec 64).toNat MAX_RW_COUNT = 4 by decide,
      show (!decide ((0x20000#64 : BitVec 64).toNat + 4 ≤ arm64Abi.userVaLimit.toNat)) = false by decide,
      
      
      Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execRecvfromRel AsmCore.execRecvfromRel at h
    have ha0 : (arm64Args sUnconnTcp).a0 = 3#64 := by decide
    have ha1 : (arm64Args sUnconnTcp).a1 = 0x20000#64 := by decide
    have ha2 : (arm64Args sUnconnTcp).a2 = 4#64 := by decide
    have ha3 : (arm64Args sUnconnTcp).a3 = 0#64 := by decide
    have hfd : sUnconnTcp.os.fs.fds 3#64 =
        some { accMode := .rdwr, nonblock := false, kind := .socket (.inet .stream .unconnected) } := rfl
    rw [ha0, ha1, ha2, ha3] at h; dsimp only at h
    simp only [show min (4#64 : BitVec 64).toNat MAX_RW_COUNT = 4 by decide,
      show (!decide ((0x20000#64 : BitVec 64).toNat + 4 ≤ arm64Abi.userVaLimit.toNat)) = false by decide,
      
      
      
      show (((0#64 : BitVec 64).truncate 32 &&& ~~~(MSG_TRUNC ||| MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32) = false by decide,
      show (((0#64 : BitVec 64).truncate 32 &&& MSG_TRUNC) != 0#32) = false by decide,
      Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execRecvfromRel AsmCore.execRecvfromRel at h
    have ha0 : (arm64Args sTruncStr).a0 = 3#64 := by decide
    have ha1 : (arm64Args sTruncStr).a1 = 0x20000#64 := by decide
    have ha2 : (arm64Args sTruncStr).a2 = 4#64 := by decide
    have ha3 : (arm64Args sTruncStr).a3 = MSG_TRUNC.zeroExtend 64 := by decide
    have hfd : sTruncStr.os.fs.fds 3#64 =
        some { accMode := .rdwr, kind := .socket (.unix .stream) } := rfl
    rw [ha0, ha1, ha2, ha3] at h; dsimp only at h
    simp only [show min (4#64 : BitVec 64).toNat MAX_RW_COUNT = 4 by decide,
      show (!decide ((0x20000#64 : BitVec 64).toNat + 4 ≤ arm64Abi.userVaLimit.toNat)) = false by decide,
      
      
      
      show (((MSG_TRUNC.zeroExtend 64).truncate 32 &&& ~~~(MSG_TRUNC ||| MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32) = false by decide,
      show (((MSG_TRUNC.zeroExtend 64).truncate 32 &&& MSG_TRUNC) != 0#32) = true by decide,
      
      Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h
    exact h

private def negOptlenMem : Memory :=
  loadRwBytes 0x20010#64 (leBytes32 0xffffffff#32) (Mem.empty.mapZero 0x20000#64 4096)

/-- `getsockopt` deterministic `-errno` and `.Exception` paths (bad `fd`, non-socket `fd`,
    negative `*optlen`, unmodeled option name). -/
theorem getsockopt_error_uniqueness :
    let m0 := getsockoptMem
    let sBadFd := mkSyscallStateFs m0 {} 65536
      SYS_GETSOCKOPT (-1#64) (SOL_SOCKET.zeroExtend 64) (SO_ERROR.zeroExtend 64) 0x20000#64 0x20010#64 0#64
    let sNotSock := mkSyscallStateFs m0 opaqueFileFs 65536
      SYS_GETSOCKOPT 3#64 (SOL_SOCKET.zeroExtend 64) (SO_ERROR.zeroExtend 64) 0x20000#64 0x20010#64 0#64
    let sNegLen := mkSyscallStateFs negOptlenMem (unconnTcpFs false) 65536
      SYS_GETSOCKOPT 3#64 (SOL_SOCKET.zeroExtend 64) (SO_ERROR.zeroExtend 64) 0x20000#64 0x20010#64 0#64
    let sBadOpt := mkSyscallStateFs m0 (unconnTcpFs false) 65536
      SYS_GETSOCKOPT 3#64 (SOL_SOCKET.zeroExtend 64) 2#64 0x20000#64 0x20010#64 0#64
    (∀ s', execGetsockoptRel sBadFd s' → s' = (sBadFd.writeReg64 .x0 (-EBADF)).advancePC) ∧
    (∀ s', execGetsockoptRel sNotSock s' → s' = (sNotSock.writeReg64 .x0 (-ENOTSOCK)).advancePC) ∧
    (∀ s', execGetsockoptRel sNegLen s' → s' = (sNegLen.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execGetsockoptRel sBadOpt s' →
      s' = sBadOpt.setStatus (.Exception "unmodeled getsockopt level/optname")) := by
  intro m0 sBadFd sNotSock sNegLen sBadOpt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s' h; unfold execGetsockoptRel AsmCore.execGetsockoptRel at h
    have ha0 : (arm64Args sBadFd).a0 = -1#64 := by decide
    have hlk : sBadFd.os.fs.lookupFd ((-1#64 : BitVec 64).truncate 32) = .errno 9#64 := by decide
    rw [ha0] at h; dsimp only at h; rw [hlk] at h
    exact h
  · intro s' h; unfold execGetsockoptRel AsmCore.execGetsockoptRel at h
    have ha0 : (arm64Args sNotSock).a0 = 3#64 := by decide
    have hlk : sNotSock.os.fs.lookupFd ((3#64 : BitVec 64).truncate 32) =
        .ok (3#64, { ino := 2, accMode := .rdonly, offset := 7, kind := .localFile }) := rfl
    rw [ha0] at h; dsimp only at h; rw [hlk] at h
    exact h
  · intro s' h; unfold execGetsockoptRel AsmCore.execGetsockoptRel at h
    have ha0 : (arm64Args sNegLen).a0 = 3#64 := by decide
    have ha1 : (arm64Args sNegLen).a1 = SOL_SOCKET.zeroExtend 64 := by decide
    have ha2 : (arm64Args sNegLen).a2 = SO_ERROR.zeroExtend 64 := by decide
    have ha4 : (arm64Args sNegLen).a4 = 0x20010#64 := by decide
    have hfd : sNegLen.os.fs.fds 3#64 =
        some { accMode := .rdwr, nonblock := false, kind := .socket (.inet .stream .unconnected) } := rfl
    have hr : (!decide ((0x20010#64 : BitVec 64).toNat + 4 ≤ arm64Abi.userVaLimit.toNat) ||
        !sNegLen.mem.allPerm (·.r) 0x20010#64 4) = false := by decide
    have hcr : (!sNegLen.mem.canRead 0x20010#64 4) = false := by decide
    have hrl : sNegLen.mem.read32 0x20010#64 = 0xffffffff#32 := by decide
    rw [ha0, ha1, ha2, ha4] at h; dsimp only at h
    simp only [
      
      
      show ((SOL_SOCKET.zeroExtend 64).truncate 32 != SOL_SOCKET ||
        (SO_ERROR.zeroExtend 64).truncate 32 != SO_ERROR) = false by decide,
      hr, hcr, hrl,
      show ((0xffffffff#32 : BitVec 32).slt 0#32) = true by decide,
      Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execGetsockoptRel AsmCore.execGetsockoptRel at h
    have ha0 : (arm64Args sBadOpt).a0 = 3#64 := by decide
    have ha1 : (arm64Args sBadOpt).a1 = SOL_SOCKET.zeroExtend 64 := by decide
    have ha2 : (arm64Args sBadOpt).a2 = 2#64 := by decide
    have hfd : sBadOpt.os.fs.fds 3#64 =
        some { accMode := .rdwr, nonblock := false, kind := .socket (.inet .stream .unconnected) } := rfl
    rw [ha0, ha1, ha2] at h; dsimp only at h
    simp only [
      
      
      show ((SOL_SOCKET.zeroExtend 64).truncate 32 != SOL_SOCKET ||
        (2#64 : BitVec 64).truncate 32 != SO_ERROR) = true by decide,
      ↓reduceIte] at h
    exact h

/-- `shutdown` deterministic `-errno` and `.Exception` paths (bad `fd`, non-socket `fd`,
    invalid `how = 3`, unconnected `AF_INET`, custom `fd`). -/
theorem shutdown_error_uniqueness :
    let sBadFd := mkSyscallStateFs Mem.empty {} 65536 SYS_SHUTDOWN (-1#64) 2#64 0#64 0#64 0#64 0#64
    let sNotSock := mkSyscallStateFs Mem.empty opaqueFileFs 65536 SYS_SHUTDOWN 3#64 2#64 0#64 0#64 0#64 0#64
    let sBadHow := mkSyscallStateFs Mem.empty pollSockFs 65536 SYS_SHUTDOWN 3#64 3#64 0#64 0#64 0#64 0#64
    let sUnconn := mkSyscallStateFs Mem.empty (unconnTcpFs false) 65536 SYS_SHUTDOWN 3#64 2#64 0#64 0#64 0#64 0#64
    let osUnconnShut := sUnconn.os.setFs (sUnconn.os.fs.setFd 3#64
      (some { accMode := .rdwr, nonblock := false,
              kind := .socket (.inet .stream .unconnected), sockRcvShutdown := true }))
    let sCustom := mkSyscallStateFs Mem.empty customFdFs 65536 SYS_SHUTDOWN 3#64 0#64 0#64 0#64 0#64 0#64
    (∀ s', execShutdownRel sBadFd s' → s' = (sBadFd.writeReg64 .x0 (-EBADF)).advancePC) ∧
    (∀ s', execShutdownRel sNotSock s' → s' = (sNotSock.writeReg64 .x0 (-ENOTSOCK)).advancePC) ∧
    (∀ s', execShutdownRel sBadHow s' → s' = (sBadHow.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execShutdownRel sUnconn s' →
      s' = applySyscallResult sUnconn (AsmCore.SyscallResult.retVal sUnconn.mem osUnconnShut (-ENOTCONN))) ∧
    (∀ s', execShutdownRel sCustom s' → s' = sCustom.setStatus (.Exception "unmodeled custom fd")) := by
  intro sBadFd sNotSock sBadHow sUnconn osUnconnShut sCustom
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s' h; unfold execShutdownRel AsmCore.execShutdownRel at h
    have ha0 : (arm64Args sBadFd).a0 = -1#64 := by decide
    have hlk : sBadFd.os.fs.lookupFd ((-1#64 : BitVec 64).truncate 32) = .errno 9#64 := by decide
    rw [ha0] at h; dsimp only at h; rw [hlk] at h
    exact h
  · intro s' h; unfold execShutdownRel AsmCore.execShutdownRel at h
    have ha0 : (arm64Args sNotSock).a0 = 3#64 := by decide
    have hlk : sNotSock.os.fs.lookupFd ((3#64 : BitVec 64).truncate 32) =
        .ok (3#64, { ino := 2, accMode := .rdonly, offset := 7, kind := .localFile }) := rfl
    rw [ha0] at h; dsimp only at h; rw [hlk] at h
    exact h
  · intro s' h; unfold execShutdownRel AsmCore.execShutdownRel at h
    have ha0 : (arm64Args sBadHow).a0 = 3#64 := by decide
    have ha1 : (arm64Args sBadHow).a1 = 3#64 := by decide
    have hlk : sBadHow.os.fs.lookupFd ((3#64 : BitVec 64).truncate 32) =
        .ok (3#64, { accMode := .rdwr, kind := .socket (.unix .stream) }) := rfl
    rw [ha0, ha1] at h; dsimp only at h; rw [hlk] at h
    simp only [show (((3#64 : BitVec 64).truncate 32 != SHUT_RD &&
        (3#64 : BitVec 64).truncate 32 != SHUT_WR &&
        (3#64 : BitVec 64).truncate 32 != SHUT_RDWR)) = true by decide,
      ↓reduceIte] at h
    exact h
  · intro s' h; unfold execShutdownRel AsmCore.execShutdownRel at h
    have ha0 : (arm64Args sUnconn).a0 = 3#64 := by decide
    have ha1 : (arm64Args sUnconn).a1 = 2#64 := by decide
    have hlk : sUnconn.os.fs.lookupFd ((3#64 : BitVec 64).truncate 32) =
        .ok (3#64, { accMode := .rdwr, nonblock := false, kind := .socket (.inet .stream .unconnected) }) := rfl
    rw [ha0, ha1] at h; dsimp only at h; rw [hlk] at h
    simp only [show (((2#64 : BitVec 64).truncate 32 != SHUT_RD &&
        (2#64 : BitVec 64).truncate 32 != SHUT_WR &&
        (2#64 : BitVec 64).truncate 32 != SHUT_RDWR)) = false by decide,
      show (((2#64 : BitVec 64).truncate 32 == SHUT_RD ||
        (2#64 : BitVec 64).truncate 32 == SHUT_RDWR) && !false) = true by decide,
      Bool.false_eq_true, ↓reduceIte] at h
    exact h
  · intro s' h; unfold execShutdownRel AsmCore.execShutdownRel at h
    have ha0 : (arm64Args sCustom).a0 = 3#64 := by decide
    have hlk : sCustom.os.fs.lookupFd ((3#64 : BitVec 64).truncate 32) =
        .ok (3#64, { accMode := .rdwr, kind := .custom 0 }) := rfl
    rw [ha0] at h; dsimp only at h; rw [hlk] at h
    exact h

/-! ## 3. Demonic `StepReaches` & `ProcessRunsTo` Nondeterminism Tests -/

private def isSimpleInstr : Instr → Bool
  | .moveWide .. | .ldr .. | .str .. | .tbz .. | .cbz ..
  | .addSubImm .. | .addSubShift .. | .bCond .. | .b .. => true
  | _ => false

private def isSimpleSvcNr (nr : BitVec 64) : Bool :=
  nr == SYS_EXIT || nr == SYS_GETRANDOM || nr == SYS_MREMAP ||
  nr == SYS_PPOLL || nr == SYS_CONNECT || nr == SYS_RECVFROM

private def isSimpleSingleState (s : State) : Bool :=
  match Program.pureMem.fetchState s with
  | none => true
  | some (.system false 0#16) => isSimpleSvcNr (s.readReg64 .x8)
  | some inst => isSimpleInstr inst

private theorem toThreadSingle_ofSingle (s : State) :
    (MtState.ofSingle s).toThreadSingle (ThreadState.ofSingle s) = s := by
  cases s with | mk regs vregs sp pc pstate mem tpidrEl0 fpsr fpcr tbi0 dit exclFails exclMon cpu sve icache status os =>
  cases os
  rfl

private theorem procStatus_ofSingle (s : State) :
    (MtState.ofSingle s).procStatus = s.status := by
  cases h : s.status <;> simp [MtState.procStatus, MtState.ofSingle, SharedState.ofSingle, h]

private theorem applyThreadSingle_ofSingle {s : State} (hrun : s.status = .Running)
    (s' : State) (inv : Bool) :
    (MtState.ofSingle s).applyThreadSingle mainTid (ThreadState.ofSingle s) s' s'.exclMon inv =
      MtState.ofSingle s' := by
  apply MtState.ext
  · apply SharedState.ext
    all_goals
      try (simp [MtState.applyThreadSingle, MtState.ofSingle, SharedState.ofSingle]; done)
    cases h' : s'.status <;>
      simp [MtState.applyThreadSingle, MtState.ofSingle, SharedState.ofSingle, hrun, h']
  · funext t
    by_cases ht : t = mainTid
    · subst ht
      cases inv <;> simp [MtState.applyThreadSingle, MtState.ofSingle,
        MtState.invalidateOtherMonitors, ThreadState.ofSingle]
    · cases inv <;> simp [MtState.applyThreadSingle, MtState.ofSingle,
        MtState.invalidateOtherMonitors, ht]

private theorem noOtherLiveThreads_ofSingle (s : State) :
    (MtState.ofSingle s).noOtherLiveThreads mainTid := by
  intro t ts hne ht
  simp [MtState.ofSingle, hne] at ht

private theorem applyThreadExec_ofSingle {s : State} (hrun : s.status = .Running)
    (inst : Instr) (s' : State) :
    applyThreadExec (MtState.ofSingle s) mainTid (ThreadState.ofSingle s) inst s' =
      MtState.ofSingle s' := by
  unfold applyThreadExec
  exact applyThreadSingle_ofSingle hrun s' _

private theorem wrapSvcState_execExit (s : State) :
    wrapSvcState s (execExit s) = { execExit s with exclMon := none } := by
  have hmem : (⟨fun a => if (s.mem.perm a).frozen then s.mem.cells a else (execExit s).mem.cells a⟩ : Memory) = s.mem := by
    cases hm : s.mem with | mk cells =>
    congr 1; funext a
    simp [execExit_def, CpuState.setStatus, hm]
  have hic : (fun a => if ((s.mem.perm a).frozen && (s.icache a == .synced)) = true then ICacheState.synced else (execExit s).icache a) = s.icache := by
    funext a
    simp only [execExit_def, CpuState.setStatus]
    by_cases h : ((s.mem.perm a).frozen && (s.icache a == .synced)) = true
    · simp only [h, ↓reduceIte]
      have h2 := (Bool.and_eq_true _ _).mp h
      exact (beq_iff_eq.mp h2.2).symm
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  simp only [wrapSvcState, hmem, hic]
  simp [execExit_def, CpuState.setStatus]

private theorem standard_exit (s s' : State) (hnr : s.readReg64 .x8 = SYS_EXIT) :
    Syscall.standard s s' = (s' = execExit s) := by
  dsimp only [Syscall.standard, Syscall.dispatch]; rw [hnr]; rfl

private theorem evalSvcRel_exclMon_none {OsExt VmExt : Type}
    {svc : SvcRel OsExt VmExt} {s s' : CpuState OsExt VmExt}
    (h : evalSvcRel svc s s') : s'.exclMon = none := by
  rcases h with ⟨_, _, _, _, _, rfl⟩
  rfl

private theorem mtSvcStep_ofSingle_iff {s : State} (hrun : s.status = .Running)
    (hnr : isSimpleSvcNr (s.readReg64 .x8) = true) {ms' : MtState} :
    MtSvcStep Program.pureMem (MtState.ofSingle s) mainTid (ThreadState.ofSingle s) ms' ↔
      ∃ s', evalSvcRel Program.pureMem.svc s s' ∧ ms' = MtState.ofSingle s' := by
  unfold MtSvcStep
  simp only [toThreadSingle_ofSingle, Program.pureMem, Program.pureWithSvc]
  by_cases hexit : s.readReg64 .x8 = SYS_EXIT
  · have hnotclone : (SYS_EXIT == SYS_CLONE) = false := by decide
    simp only [hexit, hnotclone, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      MtExitThreadStep, toThreadSingle_ofSingle]
    constructor
    · rintro ⟨isLast, sve', hvl, hmp, hisLast, hms'⟩
      have hlast : isLast = true := hisLast.mpr (noOtherLiveThreads_ofSingle s)
      subst hlast
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hms'
      refine ⟨{ execExit s with exclMon := none, sve := sve' }, ?_, ?_⟩
      · refine ⟨execExit s, sve', ?_, hvl, hmp, by rw [wrapSvcState_execExit]⟩
        change Syscall.standard s (execExit s)
        exact (standard_exit s (execExit s) hexit).mpr rfl
      · rw [hms']
        apply MtState.ext
        · apply SharedState.ext <;>
            simp [MtState.ofSingle, SharedState.ofSingle, execExit_def, CpuState.setStatus]
        · funext t
          by_cases ht : t = mainTid
          · subst ht
            simp [MtState.ofSingle, ThreadState.ofSingle, execExit_def, CpuState.setStatus]
          · simp [MtState.ofSingle, ht]
    · rintro ⟨s', ⟨sRaw, sve', hrel, hvl, hmp, rfl⟩, rfl⟩
      change Syscall.standard s sRaw at hrel
      rw [standard_exit s sRaw hexit] at hrel
      subst hrel
      rw [wrapSvcState_execExit]
      refine ⟨true, sve', hvl, hmp, ⟨fun _ => noOtherLiveThreads_ofSingle s, fun _ => rfl⟩, ?_⟩
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      apply MtState.ext
      · apply SharedState.ext <;>
          simp [MtState.ofSingle, SharedState.ofSingle, execExit_def, CpuState.setStatus]
      · funext t
        by_cases ht : t = mainTid
        · subst ht
          simp [MtState.ofSingle, ThreadState.ofSingle, execExit_def, CpuState.setStatus]
        · simp [MtState.ofSingle, ht]
  · have hbeq_exit : (s.readReg64 .x8 == SYS_EXIT) = false := beq_false_of_ne hexit
    simp only [isSimpleSvcNr, hbeq_exit, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hnr
    have hmono : (MtState.ofSingle s).shared.monoNs = none := rfl
    have hnot_mt : ∀ nr,
        (nr = SYS_GETRANDOM ∨ nr = SYS_MREMAP ∨ nr = SYS_PPOLL ∨ nr = SYS_CONNECT ∨ nr = SYS_RECVFROM) →
        (nr == SYS_CLONE) = false ∧ (nr == SYS_EXIT) = false ∧ (nr == SYS_EXIT_GROUP) = false ∧
        (nr == SYS_GETTID) = false ∧ (nr == SYS_SET_TID_ADDRESS) = false ∧ (nr == SYS_FUTEX) = false ∧
        (nr == SYS_TGKILL) = false ∧ (nr == SYS_RT_SIGPROCMASK) = false ∧
        (nr == SYS_RT_SIGRETURN) = false ∧ (nr == SYS_RT_SIGACTION) = false ∧
        (nr == SYS_CLOCK_GETTIME) = false ∧ (nr == SYS_TKILL) = false := by
      intro nr h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
    have hnr' : s.readReg64 .x8 = SYS_GETRANDOM ∨ s.readReg64 .x8 = SYS_MREMAP ∨
        s.readReg64 .x8 = SYS_PPOLL ∨ s.readReg64 .x8 = SYS_CONNECT ∨
        s.readReg64 .x8 = SYS_RECVFROM := by
      rcases hnr with (((h | h) | h) | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    have ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12⟩ :=
      hnot_mt (s.readReg64 .x8) hnr'
    simp only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hmono,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨s', heval, rfl⟩
      have hmon := evalSvcRel_exclMon_none heval
      refine ⟨s', heval, ?_⟩
      rw [← hmon]
      exact applyThreadSingle_ofSingle hrun s' true
    · rintro ⟨s', heval, rfl⟩
      have hmon := evalSvcRel_exclMon_none heval
      refine ⟨s', heval, ?_⟩
      rw [← hmon]
      exact (applyThreadSingle_ofSingle hrun s' true).symm

private theorem execInstPure_os_of_isSimpleInstr {inst : Instr} {s : State}
    (h : isSimpleInstr inst = true) :
    (execInstPure inst s).os = s.os := by
  cases inst <;> simp only [isSimpleInstr] at h <;> try cases h
  all_goals
    simp only [execInstPure, execMoveWide, execLdr, execStr, execAddSubImm, execAddSubShift,
      CpuState.writeReg, CpuState.writeReg64, CpuState.storeMem,
      CpuState.setPState, CpuState.advancePC, CpuState.setPC, CpuState.setStatus]
    repeat (first | rfl | split)

private theorem execInst_os_of_isSimpleInstr {inst : Instr} {s s' : State}
    (h : isSimpleInstr inst = true) (hr : (execInst inst s).Rel s') :
    s'.os = s.os := by
  unfold execInst at hr
  cases hmp : s.sve.pendingMovprfx with
  | none =>
    simp only [hmp, execInstCore] at hr
    split at hr
    · simp [isSimpleInstr] at h
    · rw [ExecResult.Rel] at hr; rw [hr]; exact execInstPure_os_of_isSimpleInstr h
  | some mp =>
    simp only [hmp] at hr
    split at hr
    · simp only [execInstCore] at hr
      split at hr
      · simp [isSimpleInstr] at h
      · rw [ExecResult.Rel] at hr; rw [hr]; exact execInstPure_os_of_isSimpleInstr h
    · rw [ExecResult.Rel] at hr; rw [hr]; rfl

private theorem applySyscallResult_os (s : State) (r : AsmCore.SyscallResult) :
    (applySyscallResult s r).os = r.os := by
  unfold applySyscallResult
  split <;> rfl

private theorem execGetrandomRel_sigPending {abi args mem os} {post : SyscallResult → Prop}
    (h : AsmCore.execGetrandomRel abi args mem os post) :
    ∃ r, post r ∧ r.os.sigPending = os.sigPending := by
  unfold AsmCore.execGetrandomRel at h
  dsimp +zetaHave only at h
  split at h; · exact ⟨_, h, rfl⟩
  split at h; · exact ⟨_, h, rfl⟩
  split at h
  · split at h <;> exact ⟨_, h, rfl⟩
  split at h
  · split at h <;> exact ⟨_, h, rfl⟩
  rcases h with ⟨_, _, hp⟩; exact ⟨_, hp, rfl⟩

private theorem ite_elim {c : Prop} [inst : Decidable c] {A B Q : Prop}
    (h : if c then A else B) (hA : A → Q) (hB : B → Q) : Q := by
  cases inst with
  | isTrue _ => exact hA h
  | isFalse _ => exact hB h

private theorem execMremapRel_sigPending {abi args mem os} {post : SyscallResult → Prop}
    (h : AsmCore.execMremapRel abi args mem os post) :
    ∃ r, post r ∧ r.os.sigPending = os.sigPending := by
  unfold AsmCore.execMremapRel at h
  refine ite_elim h (fun h => ⟨_, h, rfl⟩) fun h => ?_
  refine ite_elim h (fun h => ⟨_, h, rfl⟩) fun h => ?_
  refine ite_elim h (fun h => ⟨_, h, rfl⟩) fun h => ?_
  rcases h with hp | h
  · exact ⟨_, hp, rfl⟩
  refine ite_elim h (fun h => ?_) fun h => ?_
  · refine ite_elim h (fun h => ⟨_, h, rfl⟩) fun h => ?_
    refine ite_elim h (fun h => ⟨_, h, rfl⟩) fun h => ?_
    exact ite_elim h (fun h => ⟨_, h, rfl⟩) (fun h => ⟨_, h, rfl⟩)
  refine ite_elim h (fun h => ⟨_, h, rfl⟩) fun h => ?_
  refine ite_elim h (fun h => ⟨_, h, rfl⟩) fun h => ?_
  refine ite_elim h (fun h => ⟨_, h, rfl⟩) fun h => ?_
  refine ite_elim h (fun h => ⟨_, h, rfl⟩) fun h => ?_
  rcases h with hp | h
  · exact ⟨_, hp, rfl⟩
  refine ite_elim h (fun h => ?_) fun h => ?_
  · refine ite_elim h (fun h => ⟨_, h, rfl⟩) fun h => ?_
    refine ite_elim h (fun h => ⟨_, h, rfl⟩) fun h => ?_
    refine ite_elim h (fun h => ⟨_, h, rfl⟩) fun h => ?_
    exact ite_elim h (fun h => ⟨_, h, rfl⟩) (fun h => ⟨_, h, rfl⟩)
  refine ite_elim h (fun h => ⟨_, h, rfl⟩) fun h => ?_
  rcases h with ⟨_, _, hp⟩ | ⟨_, hp⟩
  · exact ⟨_, hp, by split <;> rfl⟩
  · exact ⟨_, hp, rfl⟩

private theorem execPpollRel_sigPending {abi args mem os} {post : SyscallResult → Prop}
    (h : AsmCore.execPpollRel abi args mem os post) :
    ∃ r, post r ∧ r.os.sigPending = os.sigPending := by
  unfold AsmCore.execPpollRel at h
  have hFinish : ∀ (tvSec tvNsec : BitVec 64) (isZero : Bool) (m1 : Memory) (ret : BitVec 64),
      (if args.a2 == 0#64 || isZero then post (SyscallResult.retVal m1 os ret)
       else if !mem.canWrite args.a2 16 then
         if !mem.canWrite args.a2 1 then post (SyscallResult.retVal m1 os ret)
         else post (SyscallResult.trap mem os "unmodeled ppoll partial tsp writeback fault")
       else ∃ remSec remNsec : BitVec 64,
         !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
         (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
         post (SyscallResult.retVal (m1.writeBytes args.a2 (leBytes64 remSec ++ leBytes64 remNsec)) os ret)) →
      ∃ r, post r ∧ r.os.sigPending = os.sigPending := by
    intro tvSec tvNsec isZero m1 ret hf
    split at hf; · exact ⟨_, hf, rfl⟩
    split at hf
    · split at hf <;> exact ⟨_, hf, rfl⟩
    rcases hf with ⟨_, _, _, _, _, _, hp⟩; exact ⟨_, hp, rfl⟩
  have hCheck : ∀ (tvSec tvNsec : BitVec 64) (isZero : Bool),
      (let ufds := args.a0
       let nfds := (args.a1.truncate 32).toNat
       let tsp := args.a2
       let sigmask := args.a3
       let sigsetsize := args.a4
       let vaLim := abi.userVaLimit.toNat
       let finishTsp (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool) (m1 : Memory) (ret : BitVec 64) : Prop :=
         if tsp == 0#64 || isZeroTimeout then post (SyscallResult.retVal m1 os ret)
         else if !mem.canWrite tsp 16 then
           if !mem.canWrite tsp 1 then post (SyscallResult.retVal m1 os ret)
           else post (SyscallResult.trap mem os "unmodeled ppoll partial tsp writeback fault")
         else ∃ remSec remNsec : BitVec 64,
           !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
           (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
           post (SyscallResult.retVal (m1.writeBytes tsp (leBytes64 remSec ++ leBytes64 remNsec)) os ret)
       if sigmask != 0#64 && sigsetsize != 8#64 then post (SyscallResult.retVal mem os (-EINVAL))
       else if sigmask != 0#64 then
         if !decide (sigmask.toNat + 8 ≤ 2 ^ 64) || !mem.allPerm (·.r) sigmask 8 then
           post (SyscallResult.retVal mem os EFAULT_RET)
         else post (SyscallResult.trap mem os "unmodeled ppoll (non-null sigmask)")
       else if nfds > FsState.maxOpenFds then finishTsp tvSec tvNsec isZero mem (-EINVAL)
       else if nfds == 0 then
         if !decide (ufds.toNat ≤ vaLim) then finishTsp tvSec tvNsec isZero mem EFAULT_RET
         else if isZero then post (SyscallResult.retVal mem os 0#64)
         else if tsp == 0#64 then post (SyscallResult.trap mem os "unmodeled ppoll (null timeout)")
         else finishTsp tvSec tvNsec false mem 0#64 ∨ finishTsp tvSec tvNsec false mem (-EINTR)
       else if !decide (ufds.toNat + nfds * 8 ≤ 2 ^ 64) || !mem.allPerm (·.r) ufds (nfds * 8) then
         finishTsp tvSec tvNsec isZero mem EFAULT_RET
       else if !mem.canRead ufds (nfds * 8) then
         post (SyscallResult.trap mem os "ppoll ufds in lazy-free memory")
       else
         let runRel : Prop :=
           let allRelOk := (List.range nfds).all fun i =>
             let entry := ufds + BitVec.ofNat 64 (i * 8)
             let fd := mem.read32 entry
             let events := mem.read16 (entry + 4#64)
             if fd.slt 0#32 then true
             else match os.fs.fds (fd.zeroExtend 64) with
               | none => !decide (fd.toNat < 3) || os.fs.isStdioClosed fd.toNat
               | some desc => match desc.kind with
                 | .oPath => true
                 | .socket sock => sock.isPollable && (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
                 | _ => false
           let hasPollableSock := (List.range nfds).any fun i =>
             let fd := mem.read32 (ufds + BitVec.ofNat 64 (i * 8))
             if fd.slt 0#32 then false
             else match os.fs.fds (fd.zeroExtend 64) with
               | some desc => match desc.kind with | .socket sock => sock.isPollable | _ => false
               | none => false
           if allRelOk && hasPollableSock then
             if !allPpollReventsWritable mem ufds nfds then
               if !anyPpollReventsWritable mem ufds nfds then finishTsp tvSec tvNsec isZero mem EFAULT_RET
               else post (SyscallResult.trap mem os "unmodeled ppoll partial revents fault")
             else if isZero then
               ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents os.fs ufds mem revs ∧
                 post (SyscallResult.retVal (writePollRevents mem ufds revs) os (BitVec.ofNat 64 (revs.countP (· != 0#16))))
             else if tsp == 0#64 then
               post (SyscallResult.retVal (writePollRevents mem ufds (List.replicate nfds 0#16)) os (-EINTR)) ∨
               ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents os.fs ufds mem revs ∧
                 revs.countP (· != 0#16) > 0 ∧
                 post (SyscallResult.retVal (writePollRevents mem ufds revs) os (BitVec.ofNat 64 (revs.countP (· != 0#16))))
             else
               finishTsp tvSec tvNsec false (writePollRevents mem ufds (List.replicate nfds 0#16)) (-EINTR) ∨
               ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents os.fs ufds mem revs ∧
                 finishTsp tvSec tvNsec false (writePollRevents mem ufds revs) (BitVec.ofNat 64 (revs.countP (· != 0#16)))
           else if tsp == 0#64 then post (SyscallResult.trap mem os "unmodeled ppoll (null timeout)")
           else if !isZero then post (SyscallResult.trap mem os "unmodeled ppoll (non-zero timeout)")
           else post (SyscallResult.trap mem os "unmodeled ppoll")
         if isZero then
           match evalPpollEntries os.fs mem ufds nfds 0 0 with
           | some (m', count) =>
             if !allPpollReventsWritable mem ufds nfds then
               if !anyPpollReventsWritable mem ufds nfds then post (SyscallResult.retVal mem os EFAULT_RET)
               else post (SyscallResult.trap mem os "unmodeled ppoll partial revents fault")
             else post (SyscallResult.retVal m' os (BitVec.ofNat 64 count))
           | none => runRel
         else runRel) →
      ∃ r, post r ∧ r.os.sigPending = os.sigPending := by
    intro tvSec tvNsec isZero hc
    let ufds := args.a0
    let nfds := (args.a1.truncate 32).toNat
    let tsp := args.a2
    let sigmask := args.a3
    let sigsetsize := args.a4
    let vaLim := abi.userVaLimit.toNat
    let finishTsp (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool) (m1 : Memory) (ret : BitVec 64) : Prop :=
      if tsp == 0#64 || isZeroTimeout then post (SyscallResult.retVal m1 os ret)
      else if !mem.canWrite tsp 16 then
        if !mem.canWrite tsp 1 then post (SyscallResult.retVal m1 os ret)
        else post (SyscallResult.trap mem os "unmodeled ppoll partial tsp writeback fault")
      else ∃ remSec remNsec : BitVec 64,
        !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
        (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
        post (SyscallResult.retVal (m1.writeBytes tsp (leBytes64 remSec ++ leBytes64 remNsec)) os ret)
    let allRelOk := (List.range nfds).all fun i =>
      let entry := ufds + BitVec.ofNat 64 (i * 8)
      let fd := mem.read32 entry
      let events := mem.read16 (entry + 4#64)
      if fd.slt 0#32 then true
      else match os.fs.fds (fd.zeroExtend 64) with
        | none => !decide (fd.toNat < 3) || os.fs.isStdioClosed fd.toNat
        | some desc => match desc.kind with
          | .oPath => true
          | .socket sock => sock.isPollable && (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
          | _ => false
    let hasPollableSock := (List.range nfds).any fun i =>
      let fd := mem.read32 (ufds + BitVec.ofNat 64 (i * 8))
      if fd.slt 0#32 then false
      else match os.fs.fds (fd.zeroExtend 64) with
        | some desc => match desc.kind with | .socket sock => sock.isPollable | _ => false
        | none => false
    let runRel : Prop :=
      if allRelOk && hasPollableSock then
        if !allPpollReventsWritable mem ufds nfds then
          if !anyPpollReventsWritable mem ufds nfds then finishTsp tvSec tvNsec isZero mem EFAULT_RET
          else post (SyscallResult.trap mem os "unmodeled ppoll partial revents fault")
        else if isZero then
          ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents os.fs ufds mem revs ∧
            post (SyscallResult.retVal (writePollRevents mem ufds revs) os (BitVec.ofNat 64 (revs.countP (· != 0#16))))
        else if tsp == 0#64 then
          post (SyscallResult.retVal (writePollRevents mem ufds (List.replicate nfds 0#16)) os (-EINTR)) ∨
          ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents os.fs ufds mem revs ∧
            revs.countP (· != 0#16) > 0 ∧
            post (SyscallResult.retVal (writePollRevents mem ufds revs) os (BitVec.ofNat 64 (revs.countP (· != 0#16))))
        else
          finishTsp tvSec tvNsec false (writePollRevents mem ufds (List.replicate nfds 0#16)) (-EINTR) ∨
          ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents os.fs ufds mem revs ∧
            finishTsp tvSec tvNsec false (writePollRevents mem ufds revs) (BitVec.ofNat 64 (revs.countP (· != 0#16)))
      else if tsp == 0#64 then post (SyscallResult.trap mem os "unmodeled ppoll (null timeout)")
      else if !isZero then post (SyscallResult.trap mem os "unmodeled ppoll (non-zero timeout)")
      else post (SyscallResult.trap mem os "unmodeled ppoll")
    have hRun : runRel → ∃ r, post r ∧ r.os.sigPending = os.sigPending := by
      intro hrr
      dsimp only [runRel] at hrr
      split at hrr
      · split at hrr
        · split at hrr; · exact hFinish _ _ _ _ _ hrr
          · exact ⟨_, hrr, rfl⟩
        split at hrr; · rcases hrr with ⟨_, _, _, hp⟩; exact ⟨_, hp, rfl⟩
        split at hrr
        · rcases hrr with hp | ⟨_, _, _, _, hp⟩ <;> exact ⟨_, hp, rfl⟩
        · rcases hrr with hf | ⟨_, _, _, hf⟩ <;> exact hFinish _ _ _ _ _ hf
      · split at hrr; · exact ⟨_, hrr, rfl⟩
        split at hrr <;> exact ⟨_, hrr, rfl⟩
    change
      (if sigmask != 0#64 && sigsetsize != 8#64 then post (SyscallResult.retVal mem os (-EINVAL))
       else if sigmask != 0#64 then
         if !decide (sigmask.toNat + 8 ≤ 2 ^ 64) || !mem.allPerm (·.r) sigmask 8 then
           post (SyscallResult.retVal mem os EFAULT_RET)
         else post (SyscallResult.trap mem os "unmodeled ppoll (non-null sigmask)")
       else if nfds > FsState.maxOpenFds then finishTsp tvSec tvNsec isZero mem (-EINVAL)
       else if nfds == 0 then
         if !decide (ufds.toNat ≤ vaLim) then finishTsp tvSec tvNsec isZero mem EFAULT_RET
         else if isZero then post (SyscallResult.retVal mem os 0#64)
         else if tsp == 0#64 then post (SyscallResult.trap mem os "unmodeled ppoll (null timeout)")
         else finishTsp tvSec tvNsec false mem 0#64 ∨ finishTsp tvSec tvNsec false mem (-EINTR)
       else if !decide (ufds.toNat + nfds * 8 ≤ 2 ^ 64) || !mem.allPerm (·.r) ufds (nfds * 8) then
         finishTsp tvSec tvNsec isZero mem EFAULT_RET
       else if !mem.canRead ufds (nfds * 8) then
         post (SyscallResult.trap mem os "ppoll ufds in lazy-free memory")
       else if isZero then
         match evalPpollEntries os.fs mem ufds nfds 0 0 with
         | some (m', count) =>
           if !allPpollReventsWritable mem ufds nfds then
             if !anyPpollReventsWritable mem ufds nfds then post (SyscallResult.retVal mem os EFAULT_RET)
             else post (SyscallResult.trap mem os "unmodeled ppoll partial revents fault")
           else post (SyscallResult.retVal m' os (BitVec.ofNat 64 count))
         | none => runRel
       else runRel) at hc
    split at hc; · exact ⟨_, hc, rfl⟩
    split at hc; · split at hc <;> exact ⟨_, hc, rfl⟩
    split at hc; · exact hFinish _ _ _ _ _ hc
    split at hc
    · split at hc; · exact hFinish _ _ _ _ _ hc
      split at hc; · exact ⟨_, hc, rfl⟩
      split at hc; · exact ⟨_, hc, rfl⟩
      rcases hc with hf | hf <;> exact hFinish _ _ _ _ _ hf
    split at hc; · exact hFinish _ _ _ _ _ hc
    split at hc; · exact ⟨_, hc, rfl⟩
    split at hc
    · split at hc
      · split at hc
        · split at hc <;> exact ⟨_, hc, rfl⟩
        · exact ⟨_, hc, rfl⟩
      · exact hRun hc
    · exact hRun hc
  let checkPostTsp (tvSec tvNsec : BitVec 64) (isZero : Bool) : Prop :=
    let ufds := args.a0
    let nfds := (args.a1.truncate 32).toNat
    let tsp := args.a2
    let sigmask := args.a3
    let sigsetsize := args.a4
    let vaLim := abi.userVaLimit.toNat
    let finishTsp (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool) (m1 : Memory) (ret : BitVec 64) : Prop :=
      if tsp == 0#64 || isZeroTimeout then post (SyscallResult.retVal m1 os ret)
      else if !mem.canWrite tsp 16 then
        if !mem.canWrite tsp 1 then post (SyscallResult.retVal m1 os ret)
        else post (SyscallResult.trap mem os "unmodeled ppoll partial tsp writeback fault")
      else ∃ remSec remNsec : BitVec 64,
        !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
        (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
        post (SyscallResult.retVal (m1.writeBytes tsp (leBytes64 remSec ++ leBytes64 remNsec)) os ret)
    if sigmask != 0#64 && sigsetsize != 8#64 then post (SyscallResult.retVal mem os (-EINVAL))
    else if sigmask != 0#64 then
      if !decide (sigmask.toNat + 8 ≤ 2 ^ 64) || !mem.allPerm (·.r) sigmask 8 then
        post (SyscallResult.retVal mem os EFAULT_RET)
      else post (SyscallResult.trap mem os "unmodeled ppoll (non-null sigmask)")
    else if nfds > FsState.maxOpenFds then finishTsp tvSec tvNsec isZero mem (-EINVAL)
    else if nfds == 0 then
      if !decide (ufds.toNat ≤ vaLim) then finishTsp tvSec tvNsec isZero mem EFAULT_RET
      else if isZero then post (SyscallResult.retVal mem os 0#64)
      else if tsp == 0#64 then post (SyscallResult.trap mem os "unmodeled ppoll (null timeout)")
      else finishTsp tvSec tvNsec false mem 0#64 ∨ finishTsp tvSec tvNsec false mem (-EINTR)
    else if !decide (ufds.toNat + nfds * 8 ≤ 2 ^ 64) || !mem.allPerm (·.r) ufds (nfds * 8) then
      finishTsp tvSec tvNsec isZero mem EFAULT_RET
    else if !mem.canRead ufds (nfds * 8) then
      post (SyscallResult.trap mem os "ppoll ufds in lazy-free memory")
    else
      let runRel : Prop :=
        let allRelOk := (List.range nfds).all fun i =>
          let entry := ufds + BitVec.ofNat 64 (i * 8)
          let fd := mem.read32 entry
          let events := mem.read16 (entry + 4#64)
          if fd.slt 0#32 then true
          else match os.fs.fds (fd.zeroExtend 64) with
            | none => !decide (fd.toNat < 3) || os.fs.isStdioClosed fd.toNat
            | some desc => match desc.kind with
              | .oPath => true
              | .socket sock => sock.isPollable && (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
              | _ => false
        let hasPollableSock := (List.range nfds).any fun i =>
          let fd := mem.read32 (ufds + BitVec.ofNat 64 (i * 8))
          if fd.slt 0#32 then false
          else match os.fs.fds (fd.zeroExtend 64) with
            | some desc => match desc.kind with | .socket sock => sock.isPollable | _ => false
            | none => false
        if allRelOk && hasPollableSock then
          if !allPpollReventsWritable mem ufds nfds then
            if !anyPpollReventsWritable mem ufds nfds then finishTsp tvSec tvNsec isZero mem EFAULT_RET
            else post (SyscallResult.trap mem os "unmodeled ppoll partial revents fault")
          else if isZero then
            ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents os.fs ufds mem revs ∧
              post (SyscallResult.retVal (writePollRevents mem ufds revs) os (BitVec.ofNat 64 (revs.countP (· != 0#16))))
          else if tsp == 0#64 then
            post (SyscallResult.retVal (writePollRevents mem ufds (List.replicate nfds 0#16)) os (-EINTR)) ∨
            ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents os.fs ufds mem revs ∧
              revs.countP (· != 0#16) > 0 ∧
              post (SyscallResult.retVal (writePollRevents mem ufds revs) os (BitVec.ofNat 64 (revs.countP (· != 0#16))))
          else
            finishTsp tvSec tvNsec false (writePollRevents mem ufds (List.replicate nfds 0#16)) (-EINTR) ∨
            ∃ revs : List (BitVec 16), revs.length = nfds ∧ ValidPollRevents os.fs ufds mem revs ∧
              finishTsp tvSec tvNsec false (writePollRevents mem ufds revs) (BitVec.ofNat 64 (revs.countP (· != 0#16)))
        else if tsp == 0#64 then post (SyscallResult.trap mem os "unmodeled ppoll (null timeout)")
        else if !isZero then post (SyscallResult.trap mem os "unmodeled ppoll (non-zero timeout)")
        else post (SyscallResult.trap mem os "unmodeled ppoll")
      if isZero then
        match evalPpollEntries os.fs mem ufds nfds 0 0 with
        | some (m', count) =>
          if !allPpollReventsWritable mem ufds nfds then
            if !anyPpollReventsWritable mem ufds nfds then post (SyscallResult.retVal mem os EFAULT_RET)
            else post (SyscallResult.trap mem os "unmodeled ppoll partial revents fault")
          else post (SyscallResult.retVal m' os (BitVec.ofNat 64 count))
        | none => runRel
      else runRel
  change
    (if args.a2 == 0#64 then checkPostTsp 0#64 0#64 false
     else match readTimespec mem args.a2 with
       | .errno e => post (SyscallResult.retVal mem os (-e))
       | .trap msg => post (SyscallResult.trap mem os msg)
       | .ok (tvSec, tvNsec) =>
         if tvSec.slt 0#64 || tvNsec.slt 0#64 || !decide (tvNsec.toNat < NSEC_PER_SEC) then
           post (SyscallResult.retVal mem os (-EINVAL))
         else checkPostTsp tvSec tvNsec (tvSec == 0#64 && tvNsec == 0#64)) at h
  split at h; · exact hCheck _ _ _ h
  split at h; · exact ⟨_, h, rfl⟩
  · exact ⟨_, h, rfl⟩
  · split at h; · exact ⟨_, h, rfl⟩
    · exact hCheck _ _ _ h

private theorem execConnectRel_sigPending {abi args mem os} {post : SyscallResult → Prop}
    (h : AsmCore.execConnectRel abi args mem os post) :
    ∃ r, post r ∧ r.os.sigPending = os.sigPending := by
  unfold AsmCore.execConnectRel at h
  dsimp +zetaHave only at h
  split at h; · exact ⟨_, h, rfl⟩
  · exact ⟨_, h, rfl⟩
  · split at h; · exact ⟨_, h, rfl⟩
    split at h; · exact ⟨_, h, rfl⟩
    split at h; · exact ⟨_, h, rfl⟩
    split at h
    · exact ⟨_, h, rfl⟩
    · split at h
      · exact ⟨_, h, rfl⟩
      · split at h; · exact ⟨_, h, rfl⟩
        split at h; · exact ⟨_, h, rfl⟩
        split at h
        · exact ⟨_, h, rfl⟩
        · exact ⟨_, h, rfl⟩
        · exact ⟨_, h, rfl⟩
        · exact ⟨_, h, rfl⟩
        all_goals
          split at h; · exact ⟨_, h, rfl⟩
          split at h; · exact ⟨_, h, rfl⟩
          rcases h with hp | ⟨_, _, hp⟩ | ⟨_, _, hp⟩
          · exact ⟨_, hp, rfl⟩
          · exact ⟨_, hp, rfl⟩
          · exact ⟨_, hp, by split <;> rfl⟩
    · exact ⟨_, h, rfl⟩

private theorem execRecvfromRel_sigPending {abi args mem os} {post : SyscallResult → Prop}
    (h : AsmCore.execRecvfromRel abi args mem os post) :
    ∃ r, post r ∧ r.os.sigPending = os.sigPending := by
  unfold AsmCore.execRecvfromRel at h
  have hErr : ∀ {P : BitVec 64 → Prop},
      (∃ e : BitVec 64, P e ∧ post (SyscallResult.retVal mem os (-e))) →
      ∃ r, post r ∧ r.os.sigPending = os.sigPending :=
    fun ⟨_, _, hp⟩ => ⟨_, hp, rfl⟩
  have hFail : ∀ {P : BitVec 64 → Prop} (bw : Bool) (mBase : Memory) (errRet : BitVec 64),
      (if bw then
         (∃ outBytes : List (BitVec 8), outBytes.length ≤ min args.a2.toNat MAX_RW_COUNT ∧
           post (SyscallResult.retVal (mBase.writeBytes args.a1 outBytes) os errRet)) ∨
         (∃ e : BitVec 64, P e ∧ post (SyscallResult.retVal mem os (-e)))
       else
         post (SyscallResult.retVal mBase os EFAULT_RET) ∨
         post (SyscallResult.retVal mBase os errRet) ∨
         (∃ e : BitVec 64, P e ∧ post (SyscallResult.retVal mem os (-e)))) →
      ∃ r, post r ∧ r.os.sigPending = os.sigPending := by
    intro P bw mBase errRet hf
    refine ite_elim hf (fun hf => ?_) (fun hf => ?_)
    · rcases hf with ⟨_, _, hp⟩ | he
      · exact ⟨_, hp, rfl⟩
      · exact hErr he
    · rcases hf with hp | hp | he
      · exact ⟨_, hp, rfl⟩
      · exact ⟨_, hp, rfl⟩
      · exact hErr he
  have hCheck : ∀ (st : SocketType) (peer? : Option SockaddrIn) (bw : Bool),
      (if args.a4 == 0#64 then
         if bw then
           (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
             (if ((args.a3.truncate 32 &&& MSG_TRUNC) != 0#32) && (st == .dgram || st == .seqpacket) then
               origLen ≤ INT_MAX ∧ outBytes.length = min (min args.a2.toNat MAX_RW_COUNT) origLen
              else origLen ≤ min args.a2.toNat MAX_RW_COUNT ∧ outBytes.length = origLen) ∧
             post (SyscallResult.retVal (mem.writeBytes args.a1 outBytes) os (BitVec.ofNat 64 origLen))) ∨
           (∃ e : BitVec 64,
             (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
             post (SyscallResult.retVal mem os (-e)))
         else
           post (SyscallResult.retVal mem os EFAULT_RET) ∨
           (∃ e : BitVec 64,
             (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
             post (SyscallResult.retVal mem os (-e))) ∨
           post (SyscallResult.retVal mem os 0#64)
       else
         match peer? with
         | none => post (SyscallResult.trap mem os "unmodeled recvfrom srcAddr on AF_UNIX socket")
         | some peer =>
           let failSrc (mBase : Memory) (errRet : BitVec 64) : Prop :=
             if bw then
               (∃ outBytes : List (BitVec 8), outBytes.length ≤ min args.a2.toNat MAX_RW_COUNT ∧
                 post (SyscallResult.retVal (mBase.writeBytes args.a1 outBytes) os errRet)) ∨
               (∃ e : BitVec 64,
                 (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
                 post (SyscallResult.retVal mem os (-e)))
             else
               post (SyscallResult.retVal mBase os EFAULT_RET) ∨ post (SyscallResult.retVal mBase os errRet) ∨
               (∃ e : BitVec 64,
                 (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
                 post (SyscallResult.retVal mem os (-e)))
           if !decide (args.a5.toNat + 4 ≤ abi.userVaLimit.toNat) || !mem.allPerm (·.r) args.a5 4 then failSrc mem EFAULT_RET
           else if !mem.canRead args.a5 4 then post (SyscallResult.trap mem os "recvfrom addrlen in lazy-free memory")
           else
             let userLen := mem.read32 args.a5
             if userLen.slt 0#32 then failSrc mem (-EINVAL)
             else
               let klen : Nat := if st == .dgram then 16 else 0
               let copyLen := min userLen.toNat klen
               if !mem.canWrite args.a5 4 then
                 if !mem.canWrite args.a5 1 then failSrc mem EFAULT_RET
                 else post (SyscallResult.trap mem os "unmodeled recvfrom partial-fault addrlen")
               else
                 let mLen := mem.writeBytes args.a5 (leBytes32 (BitVec.ofNat 32 klen))
                 if copyLen > 0 && (!decide (args.a4.toNat + copyLen ≤ abi.userVaLimit.toNat) || !mem.canWrite args.a4 copyLen) then
                   if !decide (args.a4.toNat + copyLen ≤ abi.userVaLimit.toNat) || !mem.canWrite args.a4 1 then
                     failSrc mLen EFAULT_RET
                   else post (SyscallResult.trap mem os "unmodeled recvfrom partial-fault srcAddr")
                 else
                   let sinBytes := encodeSockaddrIn peer
                   let applySrc (m : Memory) : Memory :=
                     let m1 := m.writeBytes args.a5 (leBytes32 (BitVec.ofNat 32 klen))
                     if copyLen > 0 then m1.writeBytes args.a4 (sinBytes.take copyLen) else m1
                   if bw then
                     (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
                       (if ((args.a3.truncate 32 &&& MSG_TRUNC) != 0#32) && (st == .dgram || st == .seqpacket) then
                         origLen ≤ INT_MAX ∧ outBytes.length = min (min args.a2.toNat MAX_RW_COUNT) origLen
                        else origLen ≤ min args.a2.toNat MAX_RW_COUNT ∧ outBytes.length = origLen) ∧
                       post (SyscallResult.retVal (applySrc (mem.writeBytes args.a1 outBytes)) os (BitVec.ofNat 64 origLen))) ∨
                     (∃ e : BitVec 64,
                       (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
                       post (SyscallResult.retVal mem os (-e)))
                   else
                     post (SyscallResult.retVal mem os EFAULT_RET) ∨
                     (∃ e : BitVec 64,
                       (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
                       post (SyscallResult.retVal mem os (-e))) ∨
                     post (SyscallResult.retVal (applySrc mem) os 0#64)) →
      ∃ r, post r ∧ r.os.sigPending = os.sigPending := by
    intro st peer? bw hc
    refine ite_elim hc (fun hc => ?_) (fun hc => ?_)
    · refine ite_elim hc (fun hc => ?_) (fun hc => ?_)
      · rcases hc with ⟨_, _, _, hp⟩ | he
        · exact ⟨_, hp, rfl⟩
        · exact hErr he
      · rcases hc with hp | he | hp
        · exact ⟨_, hp, rfl⟩
        · exact hErr he
        · exact ⟨_, hp, rfl⟩
    · cases peer? with
      | none => exact ⟨_, hc, rfl⟩
      | some peer =>
        refine ite_elim hc (fun hf => hFail bw _ _ hf) fun hc => ?_
        refine ite_elim hc (fun h => ⟨_, h, rfl⟩) fun hc => ?_
        refine ite_elim hc (fun hf => hFail bw _ _ hf) fun hc => ?_
        refine ite_elim hc (fun hc => ite_elim hc (fun hf => hFail bw _ _ hf) (fun h => ⟨_, h, rfl⟩)) fun hc => ?_
        refine ite_elim hc (fun hc => ite_elim hc (fun hf => hFail bw _ _ hf) (fun h => ⟨_, h, rfl⟩)) fun hc => ?_
        refine ite_elim hc (fun hc => ?_) fun hc => ?_
        · rcases hc with ⟨_, _, _, hp⟩ | he
          · exact ⟨_, hp, rfl⟩
          · exact hErr he
        · rcases hc with hp | he | hp
          · exact ⟨_, hp, rfl⟩
          · exact hErr he
          · exact ⟨_, hp, rfl⟩
  have hDoRecv : ∀ (st : SocketType) (peer? : Option SockaddrIn),
      (if min args.a2.toNat MAX_RW_COUNT > 0 && !mem.canWrite args.a1 (min args.a2.toNat MAX_RW_COUNT) then
         if !mem.canWrite args.a1 1 then
           (if args.a4 == 0#64 then
              post (SyscallResult.retVal mem os EFAULT_RET) ∨
              (∃ e : BitVec 64,
                (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
                post (SyscallResult.retVal mem os (-e))) ∨
              post (SyscallResult.retVal mem os 0#64)
            else
              match peer? with
              | none => post (SyscallResult.trap mem os "unmodeled recvfrom srcAddr on AF_UNIX socket")
              | some peer =>
                let failSrc (mBase : Memory) (errRet : BitVec 64) : Prop :=
                  post (SyscallResult.retVal mBase os EFAULT_RET) ∨ post (SyscallResult.retVal mBase os errRet) ∨
                  (∃ e : BitVec 64,
                    (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
                    post (SyscallResult.retVal mem os (-e)))
                if !decide (args.a5.toNat + 4 ≤ abi.userVaLimit.toNat) || !mem.allPerm (·.r) args.a5 4 then failSrc mem EFAULT_RET
                else if !mem.canRead args.a5 4 then post (SyscallResult.trap mem os "recvfrom addrlen in lazy-free memory")
                else
                  let userLen := mem.read32 args.a5
                  if userLen.slt 0#32 then failSrc mem (-EINVAL)
                  else
                    let klen : Nat := if st == .dgram then 16 else 0
                    let copyLen := min userLen.toNat klen
                    if !mem.canWrite args.a5 4 then
                      if !mem.canWrite args.a5 1 then failSrc mem EFAULT_RET
                      else post (SyscallResult.trap mem os "unmodeled recvfrom partial-fault addrlen")
                    else
                      let mLen := mem.writeBytes args.a5 (leBytes32 (BitVec.ofNat 32 klen))
                      if copyLen > 0 && (!decide (args.a4.toNat + copyLen ≤ abi.userVaLimit.toNat) || !mem.canWrite args.a4 copyLen) then
                        if !decide (args.a4.toNat + copyLen ≤ abi.userVaLimit.toNat) || !mem.canWrite args.a4 1 then
                          failSrc mLen EFAULT_RET
                        else post (SyscallResult.trap mem os "unmodeled recvfrom partial-fault srcAddr")
                      else
                        let sinBytes := encodeSockaddrIn peer
                        let applySrc (m : Memory) : Memory :=
                          let m1 := m.writeBytes args.a5 (leBytes32 (BitVec.ofNat 32 klen))
                          if copyLen > 0 then m1.writeBytes args.a4 (sinBytes.take copyLen) else m1
                        post (SyscallResult.retVal mem os EFAULT_RET) ∨
                        (∃ e : BitVec 64,
                          (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
                          post (SyscallResult.retVal mem os (-e))) ∨
                        post (SyscallResult.retVal (applySrc mem) os 0#64))
         else post (SyscallResult.trap mem os "unmodeled recvfrom partial-fault buf")
       else
         (if args.a4 == 0#64 then
            (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
              (if ((args.a3.truncate 32 &&& MSG_TRUNC) != 0#32) && (st == .dgram || st == .seqpacket) then
                origLen ≤ INT_MAX ∧ outBytes.length = min (min args.a2.toNat MAX_RW_COUNT) origLen
               else origLen ≤ min args.a2.toNat MAX_RW_COUNT ∧ outBytes.length = origLen) ∧
              post (SyscallResult.retVal (mem.writeBytes args.a1 outBytes) os (BitVec.ofNat 64 origLen))) ∨
            (∃ e : BitVec 64,
              (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
              post (SyscallResult.retVal mem os (-e)))
          else
            match peer? with
            | none => post (SyscallResult.trap mem os "unmodeled recvfrom srcAddr on AF_UNIX socket")
            | some peer =>
              let failSrc (mBase : Memory) (errRet : BitVec 64) : Prop :=
                (∃ outBytes : List (BitVec 8), outBytes.length ≤ min args.a2.toNat MAX_RW_COUNT ∧
                  post (SyscallResult.retVal (mBase.writeBytes args.a1 outBytes) os errRet)) ∨
                (∃ e : BitVec 64,
                  (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
                  post (SyscallResult.retVal mem os (-e)))
              if !decide (args.a5.toNat + 4 ≤ abi.userVaLimit.toNat) || !mem.allPerm (·.r) args.a5 4 then failSrc mem EFAULT_RET
              else if !mem.canRead args.a5 4 then post (SyscallResult.trap mem os "recvfrom addrlen in lazy-free memory")
              else
                let userLen := mem.read32 args.a5
                if userLen.slt 0#32 then failSrc mem (-EINVAL)
                else
                  let klen : Nat := if st == .dgram then 16 else 0
                  let copyLen := min userLen.toNat klen
                  if !mem.canWrite args.a5 4 then
                    if !mem.canWrite args.a5 1 then failSrc mem EFAULT_RET
                    else post (SyscallResult.trap mem os "unmodeled recvfrom partial-fault addrlen")
                  else
                    let mLen := mem.writeBytes args.a5 (leBytes32 (BitVec.ofNat 32 klen))
                    if copyLen > 0 && (!decide (args.a4.toNat + copyLen ≤ abi.userVaLimit.toNat) || !mem.canWrite args.a4 copyLen) then
                      if !decide (args.a4.toNat + copyLen ≤ abi.userVaLimit.toNat) || !mem.canWrite args.a4 1 then
                        failSrc mLen EFAULT_RET
                      else post (SyscallResult.trap mem os "unmodeled recvfrom partial-fault srcAddr")
                    else
                      let sinBytes := encodeSockaddrIn peer
                      let applySrc (m : Memory) : Memory :=
                        let m1 := m.writeBytes args.a5 (leBytes32 (BitVec.ofNat 32 klen))
                        if copyLen > 0 then m1.writeBytes args.a4 (sinBytes.take copyLen) else m1
                      (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
                        (if ((args.a3.truncate 32 &&& MSG_TRUNC) != 0#32) && (st == .dgram || st == .seqpacket) then
                          origLen ≤ INT_MAX ∧ outBytes.length = min (min args.a2.toNat MAX_RW_COUNT) origLen
                         else origLen ≤ min args.a2.toNat MAX_RW_COUNT ∧ outBytes.length = origLen) ∧
                        post (SyscallResult.retVal (applySrc (mem.writeBytes args.a1 outBytes)) os (BitVec.ofNat 64 origLen))) ∨
                      (∃ e : BitVec 64,
                        (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
                        post (SyscallResult.retVal mem os (-e))))) →
      ∃ r, post r ∧ r.os.sigPending = os.sigPending := by
    intro st peer? hd
    refine ite_elim hd (fun hd => ?_) (fun hd => hCheck st peer? true hd)
    exact ite_elim hd (fun hd => hCheck st peer? false hd) (fun h => ⟨_, h, rfl⟩)
  refine ite_elim h (fun h => ⟨_, h, rfl⟩) fun h => ?_
  cases hlu : os.fs.lookupFd (args.a0.truncate 32) with
  | errno e => rw [hlu] at h; exact ⟨_, h, rfl⟩
  | trap msg => rw [hlu] at h; exact ⟨_, h, rfl⟩
  | ok p =>
    rcases p with ⟨_, desc⟩
    rw [hlu] at h
    dsimp only at h
    cases hk : desc.kind with
    | custom _ => simp only [hk] at h; exact ⟨_, h, rfl⟩
    | socket sock =>
      rw [hk] at h
      dsimp only at h
      refine ite_elim h (fun h => ⟨_, h, rfl⟩) fun h => ?_
      cases sock with
      | unix st =>
        exact ite_elim h (fun h => ⟨_, h, rfl⟩) (fun h => hDoRecv st none h)
      | inet st ss =>
        cases st with
        | stream =>
          cases ss with
          | unconnected => exact ite_elim h (fun h => ⟨_, h, rfl⟩) (fun h => ite_elim h (fun h => ⟨_, h, rfl⟩) (fun h => ⟨_, h, rfl⟩))
          | connecting _ => exact ⟨_, h, rfl⟩
          | connected peer =>
            refine ite_elim h ?_ ?_
            · intro h; exact ⟨_, h, rfl⟩
            · intro h; exact hDoRecv .stream (some peer) h
          | connectFailed _ =>
            refine ite_elim h (fun h => ⟨_, h, rfl⟩) fun h =>
              ite_elim h
                (fun h => h.elim (fun ⟨_, _, h⟩ => ⟨_, h, rfl⟩) (fun h => ⟨_, h, rfl⟩))
                (fun h => ite_elim h (fun h => ⟨_, h, rfl⟩) (fun h => ⟨_, h, rfl⟩))
        | dgram =>
          cases ss with
          | connected peer => exact hDoRecv .dgram (some peer) h
          | _ => exact ⟨_, h, rfl⟩
        | seqpacket => cases ss <;> exact ⟨_, h, rfl⟩
    | _ => simp only [hk] at h; exact ⟨_, h, rfl⟩

private theorem standard_simple_sigPending {s sRaw : State}
    (hnr : isSimpleSvcNr (s.readReg64 .x8) = true)
    (hrel : Syscall.standard s sRaw) :
    sRaw.os.sigPending = s.os.sigPending := by
  have h1 : s.readReg64 .x8 = SYS_EXIT ∨ s.readReg64 .x8 = SYS_GETRANDOM ∨
      s.readReg64 .x8 = SYS_MREMAP ∨ s.readReg64 .x8 = SYS_PPOLL ∨
      s.readReg64 .x8 = SYS_CONNECT ∨ s.readReg64 .x8 = SYS_RECVFROM := by
    simp only [isSimpleSvcNr, Bool.or_eq_true, beq_iff_eq] at hnr
    rcases hnr with ((((h | h) | h) | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  rcases h1 with hnr' | hnr' | hnr' | hnr' | hnr' | hnr'
  · rw [standard_exit s sRaw hnr'] at hrel
    rw [hrel]; simp [execExit_def, CpuState.setStatus]
  · change Syscall.dispatch _ _ _ at hrel; dsimp only [Syscall.dispatch] at hrel; rw [hnr'] at hrel
    change execGetrandomRel s sRaw at hrel
    obtain ⟨r, hr, hsp⟩ := execGetrandomRel_sigPending hrel; rw [hr, applySyscallResult_os, hsp]
  · change Syscall.dispatch _ _ _ at hrel; dsimp only [Syscall.dispatch] at hrel; rw [hnr'] at hrel
    change execMremapRel s sRaw at hrel
    obtain ⟨r, hr, hsp⟩ := execMremapRel_sigPending hrel; rw [hr, applySyscallResult_os, hsp]
  · change Syscall.dispatch _ _ _ at hrel; dsimp only [Syscall.dispatch] at hrel; rw [hnr'] at hrel
    change execPpollRel s sRaw at hrel
    obtain ⟨r, hr, hsp⟩ := execPpollRel_sigPending hrel; rw [hr, applySyscallResult_os, hsp]
  · change Syscall.dispatch _ _ _ at hrel; dsimp only [Syscall.dispatch] at hrel; rw [hnr'] at hrel
    change execConnectRel s sRaw at hrel
    obtain ⟨r, hr, hsp⟩ := execConnectRel_sigPending hrel; rw [hr, applySyscallResult_os, hsp]
  · change Syscall.dispatch _ _ _ at hrel; dsimp only [Syscall.dispatch] at hrel; rw [hnr'] at hrel
    change execRecvfromRel s sRaw at hrel
    obtain ⟨r, hr, hsp⟩ := execRecvfromRel_sigPending hrel; rw [hr, applySyscallResult_os, hsp]

private theorem step_simple_preserves_sigPending {s s' : State}
    (hsimp : isSimpleSingleState s = true) (hstep : Step Program.pureMem s s')
    (hsig : s.os.sigPending = 0#64) : s'.os.sigPending = 0#64 := by
  cases hstep with
  | exec _hrun hfetch hns hexec =>
    rename_i inst
    unfold isSimpleSingleState at hsimp
    rw [hfetch] at hsimp
    have hsi : isSimpleInstr inst = true := by
      cases inst with
      | system isHvc imm =>
        cases isHvc
        · by_cases himm : imm = 0#16
          · subst himm; exact absurd rfl hns
          · simp [isSimpleInstr] at hsimp
        · simp [isSimpleInstr] at hsimp
      | _ => exact hsimp
    rw [execInst_os_of_isSimpleInstr hsi hexec, hsig]
  | exec_svc _ hfetch _ hsvc =>
    unfold isSimpleSingleState at hsimp
    rw [hfetch] at hsimp
    rcases hsvc with ⟨sRaw, sve', hrel, _, _, rfl⟩
    change (wrapSvcState s sRaw).os.sigPending = 0#64
    simp only [wrapSvcState]
    rw [standard_simple_sigPending hsimp hrel, hsig]
  | exec_svc_movprfx _ _ _ => exact hsig
  | halt_unmapped _ _ => exact hsig

private theorem ofSingle_threads_eq_some {s : State} {tid : Tid} {ts : ThreadState}
    (h : (MtState.ofSingle s).threads tid = some ts) :
    tid = mainTid ∧ ts = ThreadState.ofSingle s := by
  by_cases ht : tid = mainTid
  · subst ht
    simp only [MtState.ofSingle, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  · simp [MtState.ofSingle, ht] at h

private theorem mtStep_ofSingle_of_step {s s' : State} (hsimp : isSimpleSingleState s = true)
    (hstep : Step Program.pureMem s s') :
    MtStep Program.pureMem (MtState.ofSingle s) mainTid (MtState.ofSingle s') := by
  cases hstep with
  | exec hrun hfetch hns hexec =>
    rename_i inst
    rw [← applyThreadExec_ofSingle hrun inst s']
    exact MtStep.exec (ts := ThreadState.ofSingle s)
      (by simp [MtState.ofSingle, SharedState.ofSingle, hrun])
      (by simp [MtState.ofSingle]) hrun rfl
      (by rw [toThreadSingle_ofSingle]; exact hfetch) hns
      (by rw [toThreadSingle_ofSingle]; exact hexec)
  | exec_svc hrun hfetch hno_mp heval =>
    have hnr : isSimpleSvcNr (s.readReg64 .x8) = true := by
      unfold isSimpleSingleState at hsimp
      rw [hfetch] at hsimp
      exact hsimp
    exact MtStep.exec_svc (ts := ThreadState.ofSingle s)
      (by simp [MtState.ofSingle, SharedState.ofSingle, hrun])
      (by simp [MtState.ofSingle]) hrun rfl (by rw [toThreadSingle_ofSingle]; exact hfetch)
      hno_mp ((mtSvcStep_ofSingle_iff hrun hnr).mpr ⟨s', heval, rfl⟩)
  | exec_svc_movprfx hrun hfetch hmp =>
    have h := MtStep.exec_svc_movprfx (prog := Program.pureMem)
      (ms := MtState.ofSingle s) (tid := mainTid) (ts := ThreadState.ofSingle s)
      (by simp [MtState.ofSingle, SharedState.ofSingle, hrun])
      (by simp [MtState.ofSingle]) hrun rfl (by rw [toThreadSingle_ofSingle]; exact hfetch) hmp
    rw [toThreadSingle_ofSingle] at h
    change MtStep Program.pureMem (MtState.ofSingle s) mainTid
      ((MtState.ofSingle s).applyThreadSingle mainTid (ThreadState.ofSingle s)
        (s.setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX"))
        (s.setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX")).exclMon false) at h
    rw [applyThreadSingle_ofSingle hrun _ false] at h
    exact h
  | halt_unmapped hrun hfetch =>
    have h := MtStep.halt_unmapped (prog := Program.pureMem)
      (ms := MtState.ofSingle s) (tid := mainTid) (ts := ThreadState.ofSingle s)
      (by simp [MtState.ofSingle, SharedState.ofSingle, hrun])
      (by simp [MtState.ofSingle]) hrun rfl (fun _ hd => absurd hd (Nat.lt_irrefl 0))
      (by rw [toThreadSingle_ofSingle]; exact hfetch)
    rw [toThreadSingle_ofSingle] at h
    change MtStep Program.pureMem (MtState.ofSingle s) mainTid
      ((MtState.ofSingle s).applyThreadSingle mainTid (ThreadState.ofSingle s)
        { s with status := .Halted } { s with status := .Halted }.exclMon false) at h
    rw [applyThreadSingle_ofSingle hrun _ false] at h
    exact h

private theorem mtStep_ofSingle_mp {s : State} (hsimp : isSimpleSingleState s = true)
    (hsig : s.os.sigPending = 0#64) {tid : Tid} {ms' : MtState}
    (hstep : MtStep Program.pureMem (MtState.ofSingle s) tid ms') :
    tid = mainTid ∧ ∃ s', Step Program.pureMem s s' ∧ ms' = MtState.ofSingle s' := by
  cases hstep with
  | exec _hproc htid hrun _hawake hfetch hns hexec =>
    rcases ofSingle_threads_eq_some htid with ⟨rfl, rfl⟩
    rename_i inst s'
    have hrun' : s.status = .Running := hrun
    have hfetch' : Program.pureMem.fetchState s = some inst := by
      rw [toThreadSingle_ofSingle] at hfetch; exact hfetch
    have hexec' : (execInst inst s).Rel s' := by
      rw [toThreadSingle_ofSingle] at hexec; exact hexec
    exact ⟨rfl, s', Step.exec hrun' hfetch' hns hexec',
      applyThreadExec_ofSingle hrun' inst s'⟩
  | exec_svc _hproc htid hrun _hawake hfetch hno_mp hsvc =>
    rcases ofSingle_threads_eq_some htid with ⟨rfl, rfl⟩
    have hrun' : s.status = .Running := hrun
    have hfetch' : Program.pureMem.fetchState s = some (.system false 0#16) := by
      rw [toThreadSingle_ofSingle] at hfetch; exact hfetch
    have hnr : isSimpleSvcNr (s.readReg64 .x8) = true := by
      unfold isSimpleSingleState at hsimp
      rw [hfetch'] at hsimp
      exact hsimp
    rcases (mtSvcStep_ofSingle_iff hrun' hnr).mp hsvc with ⟨s', heval, rfl⟩
    exact ⟨rfl, s', Step.exec_svc hrun' hfetch' hno_mp heval, rfl⟩
  | exec_svc_movprfx _hproc htid hrun _hawake hfetch hmp =>
    rcases ofSingle_threads_eq_some htid with ⟨rfl, rfl⟩
    have hrun' : s.status = .Running := hrun
    have hfetch' : Program.pureMem.fetchState s = some (.system false 0#16) := by
      rw [toThreadSingle_ofSingle] at hfetch; exact hfetch
    refine ⟨rfl, s.setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX"),
      Step.exec_svc_movprfx hrun' hfetch' hmp, ?_⟩
    rw [toThreadSingle_ofSingle]
    exact applyThreadSingle_ofSingle hrun' _ false
  | halt_unmapped _hproc htid hrun _hawake _hnotSigret hfetch =>
    rcases ofSingle_threads_eq_some htid with ⟨rfl, rfl⟩
    have hrun' : s.status = .Running := hrun
    have hfetch' : Program.pureMem.fetchState s = none := by
      rw [toThreadSingle_ofSingle] at hfetch; exact hfetch
    refine ⟨rfl, { s with status := .Halted }, Step.halt_unmapped hrun' hfetch', ?_⟩
    rw [toThreadSingle_ofSingle]
    exact applyThreadSingle_ofSingle hrun' _ false
  | deliver_sig _ _hproc htid _ _ _ hdeliv _ =>
    rcases ofSingle_threads_eq_some htid with ⟨rfl, rfl⟩
    simp [isDeliverableSig, deliverableStdSigs, MtState.ofSingle, SharedState.ofSingle,
      SharedLinuxState.ofSingle, ThreadState.ofSingle, hsig] at hdeliv
  | exec_rt_sigreturn_trampoline _ _hproc htid _ _ hdepth _ _ =>
    rcases ofSingle_threads_eq_some htid with ⟨rfl, rfl⟩
    simp [ThreadState.ofSingle] at hdepth
  | futex_signal_wake _ _hproc htid _ hwait _ _ =>
    rcases ofSingle_threads_eq_some htid with ⟨rfl, rfl⟩
    simp [ThreadState.ofSingle] at hwait
  | futex_spurious_wake _hproc htid _hrun hwait _hsve _hsve_mp =>
    rcases ofSingle_threads_eq_some htid with ⟨rfl, rfl⟩
    simp [ThreadState.ofSingle] at hwait
  | futex_deadlock_stutter _hproc htid _hrun hwait _hnone _hnosig =>
    rcases ofSingle_threads_eq_some htid with ⟨rfl, rfl⟩
    simp [ThreadState.ofSingle] at hwait

private inductive SimpleStepReaches (done : State → Prop) : State → Prop where
  | here {s : State} (hdone : done s) : SimpleStepReaches done s
  | step {s : State}
      (hrun : s.status = .Running)
      (hsimp : isSimpleSingleState s = true)
      (hprog : ∃ s', Step Program.pureMem s s')
      (hnext : ∀ s', Step Program.pureMem s s' → SimpleStepReaches done s') :
      SimpleStepReaches done s

private theorem SimpleStepReaches.mono {p q : State → Prop} {s : State}
    (hpq : ∀ sf, p sf → q sf) (h : SimpleStepReaches p s) : SimpleStepReaches q s := by
  induction h with
  | here hdone => exact .here (hpq _ hdone)
  | step hrun hsimp hprog _ ih => exact .step hrun hsimp hprog (fun s' hs' => ih s' hs')

private theorem SimpleStepReaches.toStepReaches {done : State → Prop} {s : State}
    (h : SimpleStepReaches done s) : StepReaches Program.pureMem done s := by
  induction h with
  | here hdone => exact .here hdone
  | step hrun _ hprog _ ih => exact .step hrun hprog (fun s' hs' => ih s' hs')

private theorem SimpleStepReaches.toMtStepReachesTrace {done : State → Prop} {s : State}
    (h : SimpleStepReaches done s) (tr : List Effect) (hsig : s.os.sigPending = 0#64 := by rfl) :
    MtStepReachesTrace Program.pureMem
      (fun msf _ => ∃ sf, msf = MtState.ofSingle sf ∧ done sf)
      (MtState.ofSingle s) tr := by
  induction h generalizing tr with
  | here hdone => exact .here ⟨_, rfl, hdone⟩
  | step hrun hsimp hprog _ ih =>
    obtain ⟨s', hs'⟩ := hprog
    refine .step (by rw [procStatus_ofSingle, hrun])
      ⟨mainTid, MtState.ofSingle s', mtStep_ofSingle_of_step hsimp hs'⟩ ?_
    intro tid ms' hmt
    rcases mtStep_ofSingle_mp hsimp hsig hmt with ⟨rfl, s1, hs1, rfl⟩
    exact ih s1 hs1 _ (step_simple_preserves_sigPending hsimp hs1 hsig)

private theorem mtStepReachesTrace_mono {prog : Program} {p q : MtState → List Effect → Prop}
    {ms : MtState} {tr : List Effect}
    (hpq : ∀ msf tr', p msf tr' → q msf tr') (h : MtStepReachesTrace prog p ms tr) :
    MtStepReachesTrace prog q ms tr := by
  induction h with
  | here hdone => exact .here (hpq _ _ hdone)
  | step hrun hprog _ ih => exact .step hrun hprog (fun tid ms' hmt => ih tid ms' hmt)

private theorem mtStepReachesTrace_advance {prog : Program} {p : MtState → List Effect → Prop}
    {ms ms' : MtState} {tid : Tid} {tr : List Effect}
    (hreach : MtStepReachesTrace prog p ms tr)
    (hnot : ¬ p ms tr)
    (hstep : MtStep prog ms tid ms') :
    MtStepReachesTrace prog p ms' (tr ++ mtStepEffects prog ms tid ms') := by
  cases hreach with
  | here hdone => exact absurd hdone hnot
  | step _ _ hnext => exact hnext tid ms' hstep

private theorem not_exit0Done_of_running {s : State} (hrun : s.status = .Running) :
    ¬ ((∃ out, ProcessTerminatedOutcome (MtState.ofSingle s) out ∧ out.exitCode = 0#64 ∧ True) ∨
        ((MtState.ofSingle s).procStatus = .OutOfMemory ∧ False)) := by
  rintro (⟨out, hterm, _, _⟩ | ⟨_, hfalse⟩)
  · rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;>
      (change (MtState.ofSingle s).procStatus = _ at hst; rw [procStatus_ofSingle, hrun] at hst; cases hst)
  · exact hfalse

private theorem not_mtStepReachesTrace_exit0 {s : State} {tr : List Effect}
    (h : MtStepReachesTrace Program.pureMem
      (fun msf _ =>
        (∃ out, ProcessTerminatedOutcome msf out ∧ out.exitCode = 0#64 ∧ True) ∨
        (msf.procStatus = .OutOfMemory ∧ False))
      (MtState.ofSingle s) tr)
    (hnotRun : s.status ≠ .Running) (hnotExit0 : s.status ≠ .Exited 0#64) :
    False := by
  cases h with
  | here hdone =>
    rcases hdone with ⟨out, hterm, hcode, _⟩ | ⟨_, hfalse⟩
    · rcases hterm with ⟨c, hst, rfl⟩ | ⟨sig, _, rfl⟩
      · simp [ProcessOutcome.ofOsState] at hcode
        subst hcode
        change (MtState.ofSingle s).procStatus = .Exited 0#64 at hst
        rw [procStatus_ofSingle] at hst
        exact hnotExit0 hst
      · simp [ProcessOutcome.ofOsSignal] at hcode
        have hval := congrArg BitVec.toNat hcode
        have hsig := sig.isLt
        simp [BitVec.toNat_ofNat] at hval
        omega
    · exact hfalse
  | step hrun _ _ =>
    rw [procStatus_ofSingle] at hrun
    exact hnotRun hrun

private theorem not_mtStepReachesTrace_exit0_of_simple {s : State} {tr : List Effect}
    (h0 : MtStepReachesTrace Program.pureMem
      (fun msf _ =>
        (∃ out, ProcessTerminatedOutcome msf out ∧ out.exitCode = 0#64 ∧ True) ∨
        (msf.procStatus = .OutOfMemory ∧ False))
      (MtState.ofSingle s) tr)
    (h1 : SimpleStepReaches (fun sf => sf.status ≠ .Running ∧ sf.status ≠ .Exited 0#64) s) :
    False := by
  induction h1 generalizing tr with
  | @here sf hbad =>
    exact not_mtStepReachesTrace_exit0 h0 hbad.1 hbad.2
  | @step u hrun hsimp hprog _ ih =>
    obtain ⟨u', hu'⟩ := hprog
    have hmt := mtStep_ofSingle_of_step hsimp hu'
    exact ih u' hu' (mtStepReachesTrace_advance h0 (not_exit0Done_of_running hrun) hmt)

private def loadRxWords (base : BitVec 64) (words : List (BitVec 32)) (m : Memory) : Memory :=
  let bytes : List (BitVec 8) := words.flatMap fun w =>
    [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]
  let arr := bytes.toArray
  ⟨fun a =>
    let i := (a - base).toNat
    if h : i < arr.size then some (some (Perm.rx, {}), arr[i]) else m.cells a⟩

private theorem loadRxWords_perm_inside (base : BitVec 64) (words : List (BitVec 32)) (m : Memory)
    (a : BitVec 64) (ha : (a - base).toNat < (words.flatMap fun w =>
      [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]).toArray.size) :
    ((loadRxWords base words m).perm a).frozen = true := by
  simp only [loadRxWords, Mem.perm, ha, ↓reduceDIte]
  rfl

private theorem loadRxWords_perm_outside (base : BitVec 64) (words : List (BitVec 32)) (m : Memory)
    (a : BitVec 64) (ha : ¬ (a - base).toNat < (words.flatMap fun w =>
      [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]).toArray.size) :
    (loadRxWords base words m).perm a = m.perm a := by
  simp only [loadRxWords, Mem.perm, ha, ↓reduceDIte]

private theorem loadRxWords_isAnon_outside (base : BitVec 64) (words : List (BitVec 32)) (m : Memory)
    (a : BitVec 64) (ha : ¬ (a - base).toNat < (words.flatMap fun w =>
      [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]).toArray.size) :
    (loadRxWords base words m).isAnon a = m.isAnon a := by
  simp only [loadRxWords, Mem.isAnon, ha, ↓reduceDIte]

private theorem execInst_det_of_no_mp {inst : Instr} {s : State}
    (hmp : s.sve.pendingMovprfx = none)
    (hnot_wrffr : ∀ pn, inst ≠ .sve (.wrffr pn) := by intro _ h; cases h)
    (_hnot_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro _ h; cases h) :
    execInst inst s = .det (execInstPure inst s) := by
  unfold execInst execInstCore
  rw [hmp]
  dsimp only
  split
  · rename_i pn; exact absurd rfl (hnot_wrffr pn)
  · rfl

private theorem step_det_non_svc {prog : Program} {s s' : State} {inst : Instr}
    (hstep : Step prog s s') (hfetch : prog.fetchState s = some inst)
    (hnot_svc : inst ≠ .system false 0#16)
    (hdet : execInst inst s = .det (execInstPure inst s)) :
    s' = execInstPure inst s := by
  cases hstep with
  | exec _ hf _ hexec =>
    rw [hfetch] at hf; injection hf with hi; subst hi
    rw [hdet] at hexec; exact hexec
  | exec_svc _ hf _ _ => rw [hfetch] at hf; injection hf with hi; exact absurd hi hnot_svc
  | exec_svc_movprfx _ hf _ => rw [hfetch] at hf; injection hf with hi; exact absurd hi hnot_svc
  | halt_unmapped _ hf => rw [hfetch] at hf; cases hf

private theorem step_svc_only {prog : Program} {s s' : State}
    (hstep : Step prog s s') (hfetch : prog.fetchState s = some (.system false 0#16))
    (hno_mp : s.sve.pendingMovprfx = none) :
    evalSvcRel prog.svc s s' := by
  cases hstep with
  | exec _ hf hns _ => rw [hfetch] at hf; injection hf with hi; exact absurd hi.symm hns
  | exec_svc _ _ _ hsvc => exact hsvc
  | exec_svc_movprfx _ _ hmp => rw [hno_mp] at hmp; cases hmp
  | halt_unmapped _ hf => rw [hfetch] at hf; cases hf

private theorem standard_getrandom (s s' : State) (hnr : s.readReg64 .x8 = SYS_GETRANDOM) :
    Syscall.standard s s' = execGetrandomRel s s' := by
  dsimp only [Syscall.standard, Syscall.dispatch]; rw [hnr]; rfl

private theorem standard_mremap (s s' : State) (hnr : s.readReg64 .x8 = SYS_MREMAP) :
    Syscall.standard s s' = execMremapRel s s' := by
  dsimp only [Syscall.standard, Syscall.dispatch]; rw [hnr]; rfl

private theorem standard_ppoll (s s' : State) (hnr : s.readReg64 .x8 = SYS_PPOLL) :
    Syscall.standard s s' = execPpollRel s s' := by
  dsimp only [Syscall.standard, Syscall.dispatch]; rw [hnr]; rfl

private theorem standard_connect (s s' : State) (hnr : s.readReg64 .x8 = SYS_CONNECT) :
    Syscall.standard s s' = execConnectRel s s' := by
  dsimp only [Syscall.standard, Syscall.dispatch]; rw [hnr]; rfl

private theorem standard_recvfrom (s s' : State) (hnr : s.readReg64 .x8 = SYS_RECVFROM) :
    Syscall.standard s s' = execRecvfromRel s s' := by
  dsimp only [Syscall.standard, Syscall.dispatch]; rw [hnr]; rfl

private theorem icache_synced_wrap (s sRaw : State)
    (hraw : sRaw.icache = fun _ => .synced := by rfl) :
    (wrapSvcState s sRaw).icache = fun _ => .synced := by
  funext a; simp [wrapSvcState, hraw]

private theorem fetchState_eq_fetchMem_of_synced {prog : Program} {s : State}
    (hic : s.icache = fun _ => .synced := by rfl) :
    prog.fetchState s = prog.fetchMem s.mem s.pc := by
  unfold CpuProgram.fetchState
  have hsync : s.allIcacheSynced s.pc 4 = true := by
    simp [CpuState.allIcacheSynced, hic]
  simp [hsync]

private theorem fetchMem_of_code_eq (s : State) (baseMem : Memory) (pc : BitVec 64)
    (word : BitVec 32) (inst : Instr)
    (hpc : s.pc = pc)
    (hcode : ∀ a, (a - pc).toNat < 4 → s.mem.cells a = baseMem.cells a)
    (hexec : baseMem.canExec pc 4 = true)
    (hword : baseMem.read32 pc = word)
    (hdec : decode word = some inst)
    (halign : pc.toNat % 4 = 0 := by decide)
    (hic : s.icache = fun _ => .synced := by rfl) :
    Program.pureMem.fetchState s = some inst := by
  rw [fetchState_eq_fetchMem_of_synced hic, hpc]; unfold CpuProgram.fetchMem
  have hc0 : s.mem.cells pc = baseMem.cells pc := hcode pc (by bv_omega)
  have hc0' : s.mem.cells (pc + 0#64) = baseMem.cells (pc + 0#64) := by simpa using hc0
  have hc1 : s.mem.cells (pc + 1#64) = baseMem.cells (pc + 1#64) := hcode _ (by bv_omega)
  have hc2 : s.mem.cells (pc + 2#64) = baseMem.cells (pc + 2#64) := hcode _ (by bv_omega)
  have hc2' : s.mem.cells (pc + 1#64 + 1#64) = baseMem.cells (pc + 1#64 + 1#64) := by
    have : pc + 1#64 + 1#64 = pc + 2#64 := by bv_omega
    rw [this]; exact hc2
  have hc3 : s.mem.cells (pc + 3#64) = baseMem.cells (pc + 3#64) := hcode _ (by bv_omega)
  have hc3' : s.mem.cells (pc + 1#64 + 1#64 + 1#64) = baseMem.cells (pc + 1#64 + 1#64 + 1#64) := by
    have : pc + 1#64 + 1#64 + 1#64 = pc + 3#64 := by bv_omega
    rw [this]; exact hc3
  have hexec' : s.mem.canExec pc 4 = true := by
    simp only [Mem.canExec, Mem.allPerm, Mem.perm] at hexec ⊢
    rw [hc0, hc1, hc2', hc3']
    exact hexec
  have hread' : s.mem.read32 pc = word := by
    simp only [Mem.read32, Mem.read8] at hword ⊢
    rw [hc0', hc1, hc2, hc3]
    exact hword
  simp [hexec', hread', hdec, halign]

private theorem execAddSubImm_adds_xzr (s : State) (imm : BitVec 12) (v : BitVec 64)
    (hx0 : s.readReg64 (.gpr 0#5) = v) :
    let s' := execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) imm false) s
    s'.status = s.status ∧ s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.icache = s.icache ∧
    s'.pstate = (AddWithCarry64 v (imm.zeroExtend 64) false).2 ∧
    s'.sve = s.sve ∧
    (∀ r, s'.readReg64 r = s.readReg64 r) := by
  dsimp only
  simp only [execInstPure, execAddSubImm, CpuState.readReg, hx0, evalAddSub,
    CpuState.writeReg, CpuState.writeReg64, CpuState.setPState, CpuState.advancePC,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, fun r => by cases r <;> rfl⟩

private theorem execAddSubImm_subs_xzr (s : State) (imm : BitVec 12) (v : BitVec 64)
    (hx0 : s.readReg64 (.gpr 0#5) = v) :
    let s' := execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) imm false) s
    s'.status = s.status ∧ s'.pc = s.pc + 4#64 ∧ s'.mem = s.mem ∧ s'.icache = s.icache ∧
    s'.pstate = (AddWithCarry64 v (~~~(imm.zeroExtend 64)) true).2 ∧
    s'.sve = s.sve ∧
    (∀ r, s'.readReg64 r = s.readReg64 r) := by
  dsimp only
  simp only [execInstPure, execAddSubImm, CpuState.readReg, hx0, evalAddSub,
    CpuState.writeReg, CpuState.writeReg64, CpuState.setPState, CpuState.advancePC,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, fun r => by cases r <;> rfl⟩

private theorem stepReaches_exec {p : State → Prop} {s : State} {inst : Instr}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some inst)
    (hns : inst ≠ .system false 0#16)
    (hdet : execInst inst s = .det (execInstPure inst s))
    (hnext : SimpleStepReaches p (execInstPure inst s))
    (hsimp : isSimpleInstr inst = true := by rfl) :
    SimpleStepReaches p s := by
  have hss : isSimpleSingleState s = true := by
    unfold isSimpleSingleState
    rw [hfetch]
    cases inst with
    | system isHvc imm =>
      simp [isSimpleInstr] at hsimp
    | _ => exact hsimp
  refine SimpleStepReaches.step hrun hss
    ⟨execInstPure inst s, Step.exec hrun hfetch hns (by rw [hdet]; rfl)⟩ ?_
  intro s' hs'
  rw [step_det_non_svc hs' hfetch hns hdet]
  exact hnext

private theorem exit_svc_tail_reaches (s : State) (baseMem : Memory) (pc code : BitVec 64)
    (hrun : s.status = .Running)
    (hpc : s.pc = pc)
    (hx0 : s.readReg64 .x0 = code)
    (hmask : (code &&& 0xff#64) = code)
    (hcode : ∀ a, (a - pc).toNat < 8 → s.mem.cells a = baseMem.cells a)
    (hic : s.icache = fun _ => .synced)
    (he0 : baseMem.canExec pc 4 = true)
    (hw0 : baseMem.read32 pc = 0xd2800ba8#32)
    (he1 : baseMem.canExec (pc + 4#64) 4 = true)
    (hw1 : baseMem.read32 (pc + 4#64) = 0xd4000001#32)
    (hmp : s.sve.pendingMovprfx = none)
    (halign : pc.toNat % 4 = 0 := by decide) :
    SimpleStepReaches (fun sf => sf.status = .Exited code) s := by
  have hfetch1 : Program.pureMem.fetchState s =
      some (.moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0) :=
    fetchMem_of_code_eq s baseMem pc 0xd2800ba8#32 _ hpc
      (fun a ha => hcode a (by omega)) he0 hw0 (by decide) halign hic
  apply stepReaches_exec hrun hfetch1 (by intro h; cases h) (execInst_det_of_no_mp hmp)
  let s1 := execInstPure (.moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0) s
  have hs1_eq : s1 = (s.writeReg64 (.gpr 8#5) 93#64).advancePC := by
    simp [s1, execInstPure, execMoveWide, CpuState.writeReg]
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hrun
  have hs1_pc : s1.pc = pc + 4#64 := by rw [hs1_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hpc]
  have hs1_mp : s1.sve.pendingMovprfx = none := by rw [hs1_eq]; exact hmp
  have hcode1 : ∀ a, (a - (pc + 4#64)).toNat < 4 → s1.mem.cells a = baseMem.cells a := by
    intro a ha; rw [hs1_eq]; exact hcode a (by bv_omega)
  have hs1_ic : s1.icache = fun _ => .synced := by rw [hs1_eq]; exact hic
  have hfetch2 : Program.pureMem.fetchState s1 = some (.system false 0#16) :=
    fetchMem_of_code_eq s1 baseMem (pc + 4#64) 0xd4000001#32 _ hs1_pc hcode1 he1 hw1 (by decide) (by bv_omega) hs1_ic
  have hs1_x8 : s1.readReg64 .x8 = SYS_EXIT := by
    rw [hs1_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write,
      SYS_EXIT]
  have hs1_x0 : s1.readReg64 .x0 = code := by
    rw [hs1_eq]
    simpa [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write] using hx0
  have hstep : Step Program.pureMem s1 (wrapSvcState s1 (execExit s1)) := by
    refine Step.exec_svc hs1_run hfetch2 hs1_mp ⟨execExit s1, s1.sve, ?_, rfl, hs1_mp, rfl⟩
    change Syscall.standard s1 (execExit s1)
    rw [standard_exit _ _ hs1_x8]
  refine SimpleStepReaches.step hs1_run
    (by unfold isSimpleSingleState; rw [hfetch2, hs1_x8]; decide)
    ⟨_, hstep⟩ ?_
  intro s2 hs2
  rcases step_svc_only hs2 hfetch2 hs1_mp with ⟨sRaw, sve2, hrel2, _, _, rfl⟩
  change Syscall.standard s1 sRaw at hrel2
  rw [standard_exit _ _ hs1_x8] at hrel2
  subst hrel2
  exact SimpleStepReaches.here (by simp [wrapSvcState, execExit_def, CpuState.setStatus, hs1_x0, hmask])

private theorem movz_x0_exit_tail_reaches (s : State) (baseMem : Memory) (pc : BitVec 64)
    (imm : BitVec 16) (movzWord : BitVec 32)
    (hrun : s.status = .Running)
    (hpc : s.pc = pc)
    (hdec : decode movzWord = some (.moveWide .W64 .MOVZ (.gpr 0#5) imm 0))
    (hmask : (imm.zeroExtend 64 &&& 0xff#64) = imm.zeroExtend 64)
    (hcode : ∀ a, (a - pc).toNat < 12 → s.mem.cells a = baseMem.cells a)
    (hic : s.icache = fun _ => .synced)
    (he0 : baseMem.canExec pc 4 = true)
    (hw0 : baseMem.read32 pc = movzWord)
    (he1 : baseMem.canExec (pc + 4#64) 4 = true)
    (hw1 : baseMem.read32 (pc + 4#64) = 0xd2800ba8#32)
    (he2 : baseMem.canExec (pc + 8#64) 4 = true)
    (hw2 : baseMem.read32 (pc + 8#64) = 0xd4000001#32)
    (hmp : s.sve.pendingMovprfx = none)
    (halign : pc.toNat % 4 = 0 := by decide) :
    SimpleStepReaches (fun sf => sf.status = .Exited (imm.zeroExtend 64)) s := by
  have hfetch : Program.pureMem.fetchState s =
      some (.moveWide .W64 .MOVZ (.gpr 0#5) imm 0) :=
    fetchMem_of_code_eq s baseMem pc movzWord _ hpc (fun a ha => hcode a (by omega)) he0 hw0 hdec halign hic
  apply stepReaches_exec hrun hfetch (by intro h; cases h) (execInst_det_of_no_mp hmp)
  let s1 := execInstPure (.moveWide .W64 .MOVZ (.gpr 0#5) imm 0) s
  have hs1_eq : s1 = (s.writeReg64 (.gpr 0#5) (imm.zeroExtend 64)).advancePC := by
    simp [s1, execInstPure, execMoveWide, CpuState.writeReg]
  apply exit_svc_tail_reaches s1 baseMem (pc + 4#64) (imm.zeroExtend 64) (halign := by bv_omega)
  · rw [hs1_eq]; exact hrun
  · rw [hs1_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hpc]
  · rw [hs1_eq]; simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
  · exact hmask
  · intro a ha; rw [hs1_eq]; exact hcode a (by bv_omega)
  · rw [hs1_eq]; exact hic
  · exact he1
  · exact hw1
  · simpa [show pc + 4#64 + 4#64 = pc + 8#64 by bv_omega] using he2
  · simpa [show pc + 4#64 + 4#64 = pc + 8#64 by bv_omega] using hw2
  · rw [hs1_eq]; exact hmp

private theorem processRunsTo_of_simpleStepReaches_exit0 {s : State}
    (h : SimpleStepReaches (fun sf => sf.status = .Exited 0#64) s)
    (hsig : s.os.sigPending = 0#64 := by rfl) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s)
      (fun out => out.exitCode = 0#64 ∧ out.signal = none) := by
  unfold ProcessRunsTo
  refine mtStepReachesTrace_mono ?_ (h.toMtStepReachesTrace [] hsig)
  rintro msf _ ⟨sf, rfl, hst⟩
  exact Or.inl ⟨ProcessOutcome.ofOsState 0#64 (MtState.ofSingle sf).toLinuxOsState,
    Or.inl ⟨0#64, by change (MtState.ofSingle sf).procStatus = _; rw [procStatus_ofSingle, hst], rfl⟩,
    ⟨rfl, rfl⟩, trivial⟩

private inductive SimpleBadPath : State → Prop where
  | bad {s : State} (hnotRun : s.status ≠ .Running) (hnotExit0 : s.status ≠ .Exited 0#64) :
      SimpleBadPath s
  | step {s s' : State}
      (hrun : s.status = .Running)
      (hsimp : isSimpleSingleState s = true)
      (hstep : Step Program.pureMem s s')
      (hnext : SimpleBadPath s') :
      SimpleBadPath s

private theorem SimpleBadPath.not_stepReaches {s : State} (h : SimpleBadPath s) :
    ¬ StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) s := by
  induction h with
  | bad hnotRun hnotExit0 =>
    intro hr
    cases hr with
    | here hdone => exact hnotExit0 hdone
    | step hrun _ _ => exact hnotRun hrun
  | step hrun _ hstep _ ih =>
    intro hr
    cases hr with
    | here hdone => rw [hrun] at hdone; cases hdone
    | step _ _ hnext => exact ih (hnext _ hstep)

private theorem SimpleBadPath.not_processRunsTo {s : State} (h : SimpleBadPath s) :
    ¬ ProcessRunsTo Program.pureMem (MtState.ofSingle s) (fun out => out.exitCode = 0#64) := by
  intro hproc
  unfold ProcessRunsTo at hproc
  have hgo : ∀ {u : State} {tr : List Effect}, SimpleBadPath u →
      MtStepReachesTrace Program.pureMem
        (fun msf _ =>
          (∃ out, ProcessTerminatedOutcome msf out ∧ out.exitCode = 0#64 ∧ True) ∨
          (msf.procStatus = .OutOfMemory ∧ False))
        (MtState.ofSingle u) tr → False := by
    intro u tr hb hr
    induction hb generalizing tr with
    | bad hnotRun hnotExit0 => exact not_mtStepReachesTrace_exit0 hr hnotRun hnotExit0
    | step hrun hsimp hstep _ ih =>
      have hmt := mtStep_ofSingle_of_step hsimp hstep
      exact ih (mtStepReachesTrace_advance hr (not_exit0Done_of_running hrun) hmt)
  exact hgo h hproc

/-! ### 3a. Test A: `getrandom` Demonic Branching -/

/-- 4-instruction AArch64 program at `0x10000`:
    - `0x10000`: `SVC #0` (`getrandom(buf=0x20000, count=1, flags=0)`)
    - `0x10004`: `LDRB W0, [X19]` (`X0 := zeroExtend buf[0]`)
    - `0x10008`: `MOVZ X8, #93` (`SYS_EXIT`)
    - `0x1000c`: `SVC #0` (`exit(buf[0])`) -/
private def getrandomExitWords : List (BitVec 32) :=
  [0xd4000001#32, 0x39400260#32, 0xd2800ba8#32, 0xd4000001#32]

private def getrandomExitInit : State :=
  let m := loadRxWords 0x10000#64 getrandomExitWords (Mem.empty.mapZero 0x20000#64 4096)
  let s0 : State := {
    pc := 0x10000#64
    mem := m
    status := .Running
    os := { physMemAvail := 65536 }
  }
  (((((s0.writeReg64 .x8 SYS_GETRANDOM).writeReg64 .x0 0x20000#64).writeReg64 .x1 1#64).writeReg64
    .x2 0#64).writeReg64 .x19 0x20000#64)

private def getrandomPostState (b : BitVec 8) (sve' : SveState := getrandomExitInit.sve) : State :=
  { wrapSvcState getrandomExitInit
      (((getrandomExitInit.setMem (getrandomExitInit.mem.writeBytes 0x20000#64 [b])).writeReg64
        .x0 1#64).advancePC) with
    sve := sve' }

private theorem getrandomExit_step1_iff (s1 : State) :
    Step Program.pureMem getrandomExitInit s1 ↔
      ∃ (b : BitVec 8) (sve' : SveState),
        sve'.vlLen = getrandomExitInit.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
        s1 = getrandomPostState b sve' := by
  have hfetch : Program.pureMem.fetchState getrandomExitInit =
      some (.system false 0#16) := by decide
  constructor
  · intro hstep
    rcases step_svc_only hstep hfetch rfl with ⟨sRaw, sve', hrel, hvl, hmp, rfl⟩
    have hnr : getrandomExitInit.readReg64 .x8 = SYS_GETRANDOM := by decide
    change Syscall.standard getrandomExitInit sRaw at hrel
    rw [standard_getrandom _ _ hnr] at hrel
    rw [execGetrandomRel_def] at hrel
    have hx0 : getrandomExitInit.readReg64 .x0 = 0x20000#64 := by decide
    have hx1 : getrandomExitInit.readReg64 .x1 = 1#64 := by decide
    have hx2 : getrandomExitInit.readReg32 .x2 = 0#32 := by decide
    rw [hx0, hx1, hx2] at hrel
    simp only [
      show ((0#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
        (0#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = false by decide,
      show ¬ ((1#64 : BitVec 64).toNat > MAX_RW_COUNT) by decide,
      show ((1#64 : BitVec 64) == 0#64) = false by decide,
      show (!getrandomExitInit.mem.canWrite 0x20000#64 (1#64 : BitVec 64).toNat) = false by decide,
      Bool.false_eq_true, ↓reduceIte] at hrel
    rcases hrel with ⟨bytes, hlen, rfl⟩
    cases bytes with
    | nil => simp at hlen
    | cons b rest =>
      cases rest with
      | nil => exact ⟨b, sve', hvl, hmp, rfl⟩
      | cons _ _ => simp at hlen
  · rintro ⟨b, sve', hvl, hmp, rfl⟩
    refine Step.exec_svc rfl hfetch rfl ?_
    refine ⟨(((getrandomExitInit.setMem (getrandomExitInit.mem.writeBytes 0x20000#64 [b])).writeReg64
      .x0 1#64).advancePC), sve', ?_, hvl, hmp, rfl⟩
    have hnr : getrandomExitInit.readReg64 .x8 = SYS_GETRANDOM := by decide
    change Syscall.standard getrandomExitInit _
    rw [standard_getrandom _ _ hnr]
    rw [execGetrandomRel_def]
    have hx0 : getrandomExitInit.readReg64 .x0 = 0x20000#64 := by decide
    have hx1 : getrandomExitInit.readReg64 .x1 = 1#64 := by decide
    have hx2 : getrandomExitInit.readReg32 .x2 = 0#32 := by decide
    rw [hx0, hx1, hx2]
    simp only [
      show ((0#32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
        (0#32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE)) = false by decide,
      show ¬ ((1#64 : BitVec 64).toNat > MAX_RW_COUNT) by decide,
      show ((1#64 : BitVec 64) == 0#64) = false by decide,
      show (!getrandomExitInit.mem.canWrite 0x20000#64 (1#64 : BitVec 64).toNat) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨[b], rfl, rfl⟩

private theorem getrandomPostState_reaches_exit (b : BitVec 8)
    (sve' : SveState := getrandomExitInit.sve) (hmp : sve'.pendingMovprfx = none) :
    SimpleStepReaches
      (fun sf => sf.status = .Exited (b.zeroExtend 64))
      (getrandomPostState b sve') := by
  let s1 := getrandomPostState b sve'
  have hs1_run : s1.status = .Running := rfl
  have hs1_pc : s1.pc = 0x10004#64 := rfl
  have hs1_mp : s1.sve.pendingMovprfx = none := hmp
  have hcode : ∀ a, (a - 0x10000#64).toNat < 16 →
      s1.mem.cells a = getrandomExitInit.mem.cells a := by
    intro a ha
    have hf : (getrandomExitInit.mem.perm a).frozen = true :=
      loadRxWords_perm_inside 0x10000#64 getrandomExitWords _ a ha
    simp only [s1, getrandomPostState, wrapSvcState, hf, ↓reduceIte]
  have hs1_ic : s1.icache = fun _ => .synced := icache_synced_wrap _ _
  have hfetch1 : Program.pureMem.fetchState s1 =
      some (.ldr .W32 .B8 false (.gpr 0#5) (.Offset (.gpr 19#5) 0#64)) := by
    rw [fetchState_eq_fetchMem_of_synced hs1_ic, hs1_pc]; unfold CpuProgram.fetchMem
    have hexec : s1.mem.canExec 0x10004#64 4 = true := by
      simp only [Mem.canExec, Mem.allPerm, Mem.perm]
      rw [hcode 0x10004#64 (by decide), hcode (0x10004#64 + 1#64) (by decide),
        hcode (0x10004#64 + 1#64 + 1#64) (by decide), hcode (0x10004#64 + 1#64 + 1#64 + 1#64) (by decide)]
      decide
    have hread : s1.mem.read32 0x10004#64 = 0x39400260#32 := by
      simp only [Mem.read32, Mem.read8]
      rw [hcode (0x10004#64 + 0#64) (by decide), hcode (0x10004#64 + 1#64) (by decide),
        hcode (0x10004#64 + 2#64) (by decide), hcode (0x10004#64 + 3#64) (by decide)]
      decide
    simp [hexec, hread]; decide
  let inst1 : Instr := .ldr .W32 .B8 false (.gpr 0#5) (.Offset (.gpr 19#5) 0#64)
  let s2 := execInstPure inst1 s1
  have hdet1 : execInst inst1 s1 = .det s2 :=
    execInst_det_of_no_mp hs1_mp (by intro _ h; dsimp only [inst1] at h; cases h)
      (by intro _ h; dsimp only [inst1] at h; cases h)
  refine SimpleStepReaches.step hs1_run
    (by unfold isSimpleSingleState; rw [hfetch1]; rfl)
    ⟨s2, Step.exec hs1_run hfetch1 (by decide) (by rw [hdet1]; rfl)⟩ ?_
  intro s2' hs2'
  rw [step_det_non_svc hs2' hfetch1 (by decide) hdet1]
  have hs1_x19 : s1.readReg64 (.gpr 19#5) = 0x20000#64 := by
    simp [s1, getrandomPostState, wrapSvcState, CpuState.advancePC, CpuState.writeReg64,
      CpuState.setMem, CpuState.readReg64, RegFile.read, RegFile.write, getrandomExitInit]
  have hs1_canRead : s1.mem.canRead 0x20000#64 1 = true := by
    have hnf : (getrandomExitInit.mem.perm 0x20000#64).frozen = false := by decide
    have hcell : getrandomExitInit.mem.cells 0x20000#64 = some (some (Perm.rw, {}), 0#8) := by decide
    simp only [s1, getrandomPostState, wrapSvcState, CpuState.advancePC, CpuState.writeReg64,
      CpuState.setMem, Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Mem.perm, Mem.metaReadable,
      Mem.writeBytes, Mem.write8, ↓reduceIte, hcell]
    rfl
  have hs1_read8 : s1.mem.read8 0x20000#64 = b := by
    have hnf : (getrandomExitInit.mem.perm 0x20000#64).frozen = false := by decide
    simp only [s1, getrandomPostState, wrapSvcState, CpuState.advancePC, CpuState.writeReg64,
      CpuState.setMem, Mem.read8, Mem.writeBytes, Mem.write8, hnf, Bool.false_eq_true, ↓reduceIte]
  have hbzext : ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := by bv_omega
  have hs1_untag : s1.untagDataAddr 0x20000#64 = 0x20000#64 := by
    unfold CpuState.untagDataAddr; cases s1.tbi0 <;> decide
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 0#5) (b.zeroExtend 64)).advancePC := by
    simp only [s2, inst1, execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned,
      evalAddrMode, hs1_x19, BitVec.add_zero, hs1_untag, MemWidth.bytes,
      hs1_canRead, ↓reduceIte, Mem.readSized, hs1_read8, Bool.false_eq_true,
      CpuState.writeReg, hbzext]
    rfl
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; rfl
  have hs2_pc : s2.pc = 0x10008#64 := by rw [hs2_eq]; rfl
  have hcode2 : ∀ a, (a - 0x10000#64).toNat < 16 →
      s2.mem.cells a = getrandomExitInit.mem.cells a := by
    intro a ha; rw [hs2_eq]; exact hcode a ha
  have hfetch2 : Program.pureMem.fetchState s2 =
      some (.moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0) := by
    rw [fetchState_eq_fetchMem_of_synced (by rw [hs2_eq]; exact hs1_ic), hs2_pc]; unfold CpuProgram.fetchMem
    have hexec : s2.mem.canExec 0x10008#64 4 = true := by
      simp only [Mem.canExec, Mem.allPerm, Mem.perm]
      rw [hcode2 0x10008#64 (by decide), hcode2 (0x10008#64 + 1#64) (by decide),
        hcode2 (0x10008#64 + 1#64 + 1#64) (by decide), hcode2 (0x10008#64 + 1#64 + 1#64 + 1#64) (by decide)]
      decide
    have hread : s2.mem.read32 0x10008#64 = 0xd2800ba8#32 := by
      simp only [Mem.read32, Mem.read8]
      rw [hcode2 (0x10008#64 + 0#64) (by decide), hcode2 (0x10008#64 + 1#64) (by decide),
        hcode2 (0x10008#64 + 2#64) (by decide), hcode2 (0x10008#64 + 3#64) (by decide)]
      decide
    simp [hexec, hread]; decide
  let inst2 : Instr := .moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0
  let s3 := execInstPure inst2 s2
  have hs2_mp : s2.sve.pendingMovprfx = none := by rw [hs2_eq]; exact hs1_mp
  have hdet2 : execInst inst2 s2 = .det s3 :=
    execInst_det_of_no_mp hs2_mp (by intro _ h; dsimp only [inst2] at h; cases h)
      (by intro _ h; dsimp only [inst2] at h; cases h)
  refine SimpleStepReaches.step hs2_run
    (by unfold isSimpleSingleState; rw [hfetch2]; rfl)
    ⟨s3, Step.exec hs2_run hfetch2 (by decide) (by rw [hdet2]; rfl)⟩ ?_
  intro s3' hs3'
  rw [step_det_non_svc hs3' hfetch2 (by decide) hdet2]
  have hs3_eq : s3 = (s2.writeReg64 (.gpr 8#5) 93#64).advancePC := by
    simp [s3, inst2, execInstPure, execMoveWide, CpuState.writeReg]
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  have hs3_mp : s3.sve.pendingMovprfx = none := by rw [hs3_eq]; exact hs2_mp
  have hs3_pc : s3.pc = 0x1000c#64 := by rw [hs3_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs2_pc]
  have hcode3 : ∀ a, (a - 0x10000#64).toNat < 16 →
      s3.mem.cells a = getrandomExitInit.mem.cells a := by
    intro a ha; rw [hs3_eq]; exact hcode2 a ha
  have hfetch3 : Program.pureMem.fetchState s3 = some (.system false 0#16) := by
    rw [fetchState_eq_fetchMem_of_synced (by rw [hs3_eq, hs2_eq]; exact hs1_ic), hs3_pc]; unfold CpuProgram.fetchMem
    have hexec : s3.mem.canExec 0x1000c#64 4 = true := by
      simp only [Mem.canExec, Mem.allPerm, Mem.perm]
      rw [hcode3 0x1000c#64 (by decide), hcode3 (0x1000c#64 + 1#64) (by decide),
        hcode3 (0x1000c#64 + 1#64 + 1#64) (by decide), hcode3 (0x1000c#64 + 1#64 + 1#64 + 1#64) (by decide)]
      decide
    have hread : s3.mem.read32 0x1000c#64 = 0xd4000001#32 := by
      simp only [Mem.read32, Mem.read8]
      rw [hcode3 (0x1000c#64 + 0#64) (by decide), hcode3 (0x1000c#64 + 1#64) (by decide),
        hcode3 (0x1000c#64 + 2#64) (by decide), hcode3 (0x1000c#64 + 3#64) (by decide)]
      decide
    simp [hexec, hread]; decide
  have hs3_x8 : s3.readReg64 .x8 = SYS_EXIT := by
    rw [hs3_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write,
      SYS_EXIT]
  have hs3_x0 : s3.readReg64 .x0 = b.zeroExtend 64 := by
    rw [hs3_eq, hs2_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
  have hstep4 : Step Program.pureMem s3 (wrapSvcState s3 (execExit s3)) := by
    refine Step.exec_svc hs3_run hfetch3 hs3_mp ⟨execExit s3, s3.sve, ?_, rfl, hs3_mp, rfl⟩
    change Syscall.standard s3 (execExit s3)
    rw [standard_exit _ _ hs3_x8]
  refine SimpleStepReaches.step hs3_run
    (by unfold isSimpleSingleState; rw [hfetch3, hs3_x8]; decide)
    ⟨_, hstep4⟩ ?_
  intro s4 hs4
  rcases step_svc_only hs4 hfetch3 hs3_mp with ⟨sRaw, sve4, hrel4, _, _, rfl⟩
  change Syscall.standard s3 sRaw at hrel4
  rw [standard_exit _ _ hs3_x8] at hrel4
  subst hrel4
  exact SimpleStepReaches.here (by
    have hmask : ∀ x : BitVec 8, x.zeroExtend 64 &&& 0xff#64 = x.zeroExtend 64 := by decide
    simp [wrapSvcState, execExit_def, CpuState.setStatus, hs3_x0, hmask b])

/-- **Positive demonic `StepReaches` & `ProcessRunsTo` for `getrandom`:**
    When the postcondition accepts every possible byte outcome (`exitCode.toNat < 256`), the
    4-instruction `getrandom → load → exit` program satisfies both `StepReaches` and `ProcessRunsTo`. -/
theorem getrandom_demonic_positive :
    StepReaches Program.pureMem
      (fun sf => ∃ code : BitVec 64, sf.status = .Exited code ∧ code.toNat < 256)
      getrandomExitInit ∧
    ProcessRunsTo Program.pureMem (MtState.ofSingle getrandomExitInit)
      (fun out => out.exitCode.toNat < 256 ∧ out.signal = none) := by
  have hreach : SimpleStepReaches
      (fun sf => ∃ code : BitVec 64, sf.status = .Exited code ∧ code.toNat < 256)
      getrandomExitInit := by
    refine SimpleStepReaches.step rfl (by decide) ⟨getrandomPostState 0#8,
      (getrandomExit_step1_iff _).mpr ⟨0#8, getrandomExitInit.sve, rfl, rfl, rfl⟩⟩ ?_
    intro s1 hs1
    rcases (getrandomExit_step1_iff s1).mp hs1 with ⟨b, sve', _, hmp, rfl⟩
    refine SimpleStepReaches.mono ?_ (getrandomPostState_reaches_exit b sve' hmp)
    intro sf hst
    exact ⟨b.zeroExtend 64, hst, by
      have : (b.zeroExtend 64).toNat = b.toNat := by bv_omega
      omega⟩
  refine ⟨hreach.toStepReaches, ?_⟩
  unfold ProcessRunsTo
  refine mtStepReachesTrace_mono ?_ (hreach.toMtStepReachesTrace [])
  rintro msf _ ⟨sf, rfl, code, hst, hlt⟩
  exact Or.inl ⟨ProcessOutcome.ofOsState code (MtState.ofSingle sf).toLinuxOsState,
    Or.inl ⟨code, by change (MtState.ofSingle sf).procStatus = _; rw [procStatus_ofSingle, hst], rfl⟩,
    ⟨hlt, rfl⟩, trivial⟩

/-- **Negative demonic disproof (`¬ StepReaches` & `¬ ProcessRunsTo`) for `getrandom`:**
    Requiring `exitCode = 0#64` fails because the valid `buf[0] = 1#8` branch exits with `1#64`. -/
theorem getrandom_demonic_negative :
    ¬ StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) getrandomExitInit ∧
    ¬ ProcessRunsTo Program.pureMem (MtState.ofSingle getrandomExitInit)
        (fun out => out.exitCode = 0#64) := by
  have hstep1 : Step Program.pureMem getrandomExitInit (getrandomPostState 1#8) :=
    (getrandomExit_step1_iff _).mpr ⟨1#8, getrandomExitInit.sve, rfl, rfl, rfl⟩
  have hneg : ¬ StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) getrandomExitInit := by
    intro hreach
    cases hreach with
    | here hdone => cases hdone
    | step _ _ hnext =>
      have h1 := hnext (getrandomPostState 1#8) hstep1
      have h2 := (getrandomPostState_reaches_exit 1#8 getrandomExitInit.sve rfl).toStepReaches
      have hcontr : ∀ s, StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) s →
          StepReaches Program.pureMem (fun sf => sf.status = .Exited (BitVec.zeroExtend 64 1#8)) s →
          False := by
        intro s hr0 hr1
        induction hr1 with
        | @here sf hst1 =>
          cases hr0 with
          | here hst0 => rw [hst1] at hst0; cases hst0
          | step hrun _ _ => rw [hst1] at hrun; cases hrun
        | @step s hrun hprog _ ih =>
          cases hr0 with
          | here hst0 => rw [hrun] at hst0; cases hst0
          | step _ _ hnext0 =>
            obtain ⟨s', hs'⟩ := hprog
            exact ih s' hs' (hnext0 s' hs')
      exact hcontr _ h1 h2
  refine ⟨hneg, fun hproc => ?_⟩
  unfold ProcessRunsTo at hproc
  have hmt1 : MtStep Program.pureMem (MtState.ofSingle getrandomExitInit) mainTid
      (MtState.ofSingle (getrandomPostState 1#8)) :=
    mtStep_ofSingle_of_step (by decide) hstep1
  have h1 := mtStepReachesTrace_advance hproc (not_exit0Done_of_running rfl) hmt1
  exact not_mtStepReachesTrace_exit0_of_simple h1
    ((getrandomPostState_reaches_exit 1#8 getrandomExitInit.sve rfl).mono fun sf hst =>
      ⟨by rw [hst]; decide, by rw [hst]; decide⟩)

/-! ### 3b. Test B: `mremap` Nondeterministic Refusal (`-ENOMEM` / `-EFAULT`) -/

/-- Unsafe 5-instruction `mremap` program that stores to `X0` without checking for `< 0`:
    - `0x10000`: `SVC #0` (`mremap(0x20000, 4096, 8192, MREMAP_MAYMOVE)`)
    - `0x10004`: `STR XZR, [X0]` (faults when `X0 = -ENOMEM`!)
    - `0x10008`: `MOVZ X0, #0`
    - `0x1000c`: `MOVZ X8, #93` (`SYS_EXIT`)
    - `0x10010`: `SVC #0` (`exit(0)`) -/
private def mremapUnsafeWords : List (BitVec 32) :=
  [0xd4000001#32, 0xf900001f#32, 0xd2800000#32, 0xd2800ba8#32, 0xd4000001#32]

private def mremapUnsafeInit : State :=
  let m := loadRxWords 0x10000#64 mremapUnsafeWords (Mem.empty.mapZero 0x20000#64 4096)
  let s0 : State := {
    pc := 0x10000#64
    mem := m
    status := .Running
    os := { physMemAvail := 65536 }
  }
  (((((s0.writeReg64 .x8 SYS_MREMAP).writeReg64 .x0 0x20000#64).writeReg64 .x1 4096#64).writeReg64
    .x2 8192#64).writeReg64 .x3 MREMAP_MAYMOVE)

/-- **Negative demonic disproof (`¬ StepReaches` & `¬ ProcessRunsTo`) for unchecked `mremap`:**
    Because `execMremapRel` may return `-ENOMEM`, storing directly to `X0` without checking `< 0`
    faults with `.Exception` on the `-ENOMEM` refusal branch. -/
theorem mremap_unchecked_demonic_negative :
    ¬ StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) mremapUnsafeInit ∧
    ¬ ProcessRunsTo Program.pureMem (MtState.ofSingle mremapUnsafeInit)
        (fun out => out.exitCode = 0#64) := by
  let s1Raw := (mremapUnsafeInit.writeReg64 .x0 (-ENOMEM)).advancePC
  let s1 := wrapSvcState mremapUnsafeInit s1Raw
  have hfetch0 : Program.pureMem.fetchState mremapUnsafeInit =
      some (.system false 0#16) := by decide
  have hstep1 : Step Program.pureMem mremapUnsafeInit s1 := by
    refine Step.exec_svc rfl hfetch0 rfl ⟨s1Raw, mremapUnsafeInit.sve, ?_, rfl, rfl, rfl⟩
    have hnr : mremapUnsafeInit.readReg64 .x8 = SYS_MREMAP := by decide
    change Syscall.standard mremapUnsafeInit s1Raw
    rw [standard_mremap _ _ hnr]
    rw [execMremapRel_def]
    have hx0 : mremapUnsafeInit.readReg64 .x0 = 0x20000#64 := by decide
    have hx1 : mremapUnsafeInit.readReg64 .x1 = 4096#64 := by decide
    have hx2 : mremapUnsafeInit.readReg64 .x2 = 8192#64 := by decide
    have hx3 : mremapUnsafeInit.readReg64 .x3 = MREMAP_MAYMOVE := by decide
    rw [hx0, hx1, hx2, hx3]
    simp only [
      show (MREMAP_MAYMOVE != 0#64 && MREMAP_MAYMOVE != MREMAP_MAYMOVE) = false by decide,
      show ((untaggedAddr 0x20000#64).toNat % PAGE_SIZE != 0 || (8192#64 : BitVec 64).toNat == 0 ||
        !decide ((8192#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = false by decide,
      show ((4096#64 : BitVec 64).toNat == 0 || !decide ((4096#64 : BitVec 64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    exact Or.inl rfl
  have hfetch1 : Program.pureMem.fetchState s1 =
      some (.str .X64 .xzr (.Offset (.gpr 0#5) 0#64)) := by decide
  let s2 := execInstPure (.str .X64 .xzr (.Offset (.gpr 0#5) 0#64)) s1
  have hstep2 : Step Program.pureMem s1 s2 :=
    Step.exec rfl hfetch1 (by intro h; cases h) rfl
  have hfault : s2.status ≠ .Running ∧ s2.status ≠ .Exited 0#64 := by decide
  have hneg : ¬ StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) mremapUnsafeInit := by
    intro hreach
    cases hreach with
    | here hdone => cases hdone
    | step _ _ hnext =>
      have hr1 := hnext s1 hstep1
      cases hr1 with
      | here hdone => cases hdone
      | step _ _ hnext2 =>
        have hr2 := hnext2 s2 hstep2
        cases hr2 with
        | here hdone => exact hfault.2 hdone
        | step hrun _ _ => exact hfault.1 hrun
  refine ⟨hneg, fun hproc => ?_⟩
  unfold ProcessRunsTo at hproc
  have hmt1 : MtStep Program.pureMem (MtState.ofSingle mremapUnsafeInit) mainTid (MtState.ofSingle s1) :=
    mtStep_ofSingle_of_step (by decide) hstep1
  have hmt2 : MtStep Program.pureMem (MtState.ofSingle s1) mainTid (MtState.ofSingle s2) :=
    mtStep_ofSingle_of_step (by unfold isSimpleSingleState; rw [hfetch1]; rfl) hstep2
  have h1 := mtStepReachesTrace_advance hproc (not_exit0Done_of_running rfl) hmt1
  have h2 := mtStepReachesTrace_advance h1 (not_exit0Done_of_running rfl) hmt2
  exact not_mtStepReachesTrace_exit0 h2 hfault.1 hfault.2

/-- Safe 6-instruction `mremap` program that checks `X0 < 0` (`TBNZ X0, #63, +8`) before storing:
    - `0x10000`: `SVC #0` (`mremap(0x20000, 4096, 8192, MREMAP_MAYMOVE)`)
    - `0x10004`: `TBNZ X0, #63, +8` (skip store on negative errno `-ENOMEM`/`-EFAULT`)
    - `0x10008`: `STR XZR, [X0]` (safe because `newBase` is valid writable memory of 8192 bytes)
    - `0x1000c`: `MOVZ X0, #0`
    - `0x10010`: `MOVZ X8, #93` (`SYS_EXIT`)
    - `0x10014`: `SVC #0` (`exit(0)`) -/
private def mremapSafeWords : List (BitVec 32) :=
  [0xd4000001#32, 0xb7f80040#32, 0xf900001f#32, 0xd2800000#32, 0xd2800ba8#32, 0xd4000001#32]

private def mremapSafeInit : State :=
  let m := loadRxWords 0x10000#64 mremapSafeWords (Mem.empty.mapZero 0x20000#64 4096)
  let s0 : State := {
    pc := 0x10000#64
    mem := m
    status := .Running
    os := { physMemAvail := 65536 }
  }
  (((((s0.writeReg64 .x8 SYS_MREMAP).writeReg64 .x0 0x20000#64).writeReg64 .x1 4096#64).writeReg64
    .x2 8192#64).writeReg64 .x3 MREMAP_MAYMOVE)

private theorem mremapSafe_code_frozen (a : BitVec 64) (ha : (a - 0x10000#64).toNat < 24) :
    (mremapSafeInit.mem.perm a).frozen = true :=
  loadRxWords_perm_inside 0x10000#64 mremapSafeWords _ a ha

private theorem wrapSvc_preserves_mremapSafe_code (sRaw : State) (a : BitVec 64)
    (ha : (a - 0x10000#64).toNat < 24) :
    (wrapSvcState mremapSafeInit sRaw).mem.cells a = mremapSafeInit.mem.cells a := by
  simp only [wrapSvcState, mremapSafe_code_frozen a ha, ↓reduceIte]

private theorem mremapSafe_tail_reaches_exit (s : State)
    (hrun : s.status = .Running)
    (hpc : s.pc = 0x1000c#64)
    (hcode : ∀ a, (a - 0x1000c#64).toNat < 12 → s.mem.cells a = mremapSafeInit.mem.cells a)
    (hic : s.icache = fun _ => .synced)
    (hmp : s.sve.pendingMovprfx = none) :
    SimpleStepReaches (fun sf => sf.status = .Exited 0#64) s := by
  have hfetch1 : Program.pureMem.fetchState s =
      some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) := by
    rw [fetchState_eq_fetchMem_of_synced hic, hpc]; unfold CpuProgram.fetchMem
    have hexec : s.mem.canExec 0x1000c#64 4 = true := by
      simp only [Mem.canExec, Mem.allPerm, Mem.perm]
      rw [hcode 0x1000c#64 (by decide), hcode (0x1000c#64 + 1#64) (by decide),
        hcode (0x1000c#64 + 1#64 + 1#64) (by decide), hcode (0x1000c#64 + 1#64 + 1#64 + 1#64) (by decide)]
      decide
    have hread : s.mem.read32 0x1000c#64 = 0xd2800000#32 := by
      simp only [Mem.read32, Mem.read8]
      rw [hcode (0x1000c#64 + 0#64) (by decide), hcode (0x1000c#64 + 1#64) (by decide),
        hcode (0x1000c#64 + 2#64) (by decide), hcode (0x1000c#64 + 3#64) (by decide)]
      decide
    simp [hexec, hread]; decide
  let s1 := execInstPure (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) s
  have hdet1 : execInst (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) s = .det s1 :=
    execInst_det_of_no_mp hmp
  refine SimpleStepReaches.step hrun
    (by unfold isSimpleSingleState; rw [hfetch1]; rfl)
    ⟨s1, Step.exec hrun hfetch1 (by intro h; cases h) (by rw [hdet1]; rfl)⟩ ?_
  intro s1' hs1'
  rw [step_det_non_svc hs1' hfetch1 (by intro h; cases h) hdet1]
  have hs1_eq : s1 = (s.writeReg64 (.gpr 0#5) 0#64).advancePC := by
    simp [s1, execInstPure, execMoveWide, CpuState.writeReg]
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hrun
  have hs1_mp : s1.sve.pendingMovprfx = none := by rw [hs1_eq]; exact hmp
  have hs1_pc : s1.pc = 0x10010#64 := by rw [hs1_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hpc]
  have hcode1 : ∀ a, (a - 0x1000c#64).toNat < 12 → s1.mem.cells a = mremapSafeInit.mem.cells a := by
    intro a ha; rw [hs1_eq]; exact hcode a ha
  have hfetch2 : Program.pureMem.fetchState s1 =
      some (.moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0) := by
    rw [fetchState_eq_fetchMem_of_synced (by rw [hs1_eq]; exact hic), hs1_pc]; unfold CpuProgram.fetchMem
    have hexec : s1.mem.canExec 0x10010#64 4 = true := by
      simp only [Mem.canExec, Mem.allPerm, Mem.perm]
      rw [hcode1 0x10010#64 (by decide), hcode1 (0x10010#64 + 1#64) (by decide),
        hcode1 (0x10010#64 + 1#64 + 1#64) (by decide), hcode1 (0x10010#64 + 1#64 + 1#64 + 1#64) (by decide)]
      decide
    have hread : s1.mem.read32 0x10010#64 = 0xd2800ba8#32 := by
      simp only [Mem.read32, Mem.read8]
      rw [hcode1 (0x10010#64 + 0#64) (by decide), hcode1 (0x10010#64 + 1#64) (by decide),
        hcode1 (0x10010#64 + 2#64) (by decide), hcode1 (0x10010#64 + 3#64) (by decide)]
      decide
    simp [hexec, hread]; decide
  let s2 := execInstPure (.moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0) s1
  have hdet2 : execInst (.moveWide .W64 .MOVZ (.gpr 8#5) 93#16 0) s1 = .det s2 :=
    execInst_det_of_no_mp hs1_mp
  refine SimpleStepReaches.step hs1_run
    (by unfold isSimpleSingleState; rw [hfetch2]; rfl)
    ⟨s2, Step.exec hs1_run hfetch2 (by intro h; cases h) (by rw [hdet2]; rfl)⟩ ?_
  intro s2' hs2'
  rw [step_det_non_svc hs2' hfetch2 (by intro h; cases h) hdet2]
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 8#5) 93#64).advancePC := by
    simp [s2, execInstPure, execMoveWide, CpuState.writeReg]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_mp : s2.sve.pendingMovprfx = none := by rw [hs2_eq]; exact hs1_mp
  have hs2_pc : s2.pc = 0x10014#64 := by rw [hs2_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs1_pc]
  have hcode2 : ∀ a, (a - 0x1000c#64).toNat < 12 → s2.mem.cells a = mremapSafeInit.mem.cells a := by
    intro a ha; rw [hs2_eq]; exact hcode1 a ha
  have hfetch3 : Program.pureMem.fetchState s2 = some (.system false 0#16) := by
    rw [fetchState_eq_fetchMem_of_synced (by rw [hs2_eq, hs1_eq]; exact hic), hs2_pc]; unfold CpuProgram.fetchMem
    have hexec : s2.mem.canExec 0x10014#64 4 = true := by
      simp only [Mem.canExec, Mem.allPerm, Mem.perm]
      rw [hcode2 0x10014#64 (by decide), hcode2 (0x10014#64 + 1#64) (by decide),
        hcode2 (0x10014#64 + 1#64 + 1#64) (by decide), hcode2 (0x10014#64 + 1#64 + 1#64 + 1#64) (by decide)]
      decide
    have hread : s2.mem.read32 0x10014#64 = 0xd4000001#32 := by
      simp only [Mem.read32, Mem.read8]
      rw [hcode2 (0x10014#64 + 0#64) (by decide), hcode2 (0x10014#64 + 1#64) (by decide),
        hcode2 (0x10014#64 + 2#64) (by decide), hcode2 (0x10014#64 + 3#64) (by decide)]
      decide
    simp [hexec, hread]; decide
  have hs2_x8 : s2.readReg64 .x8 = SYS_EXIT := by
    rw [hs2_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write,
      SYS_EXIT]
  have hs2_x0 : s2.readReg64 .x0 = 0#64 := by
    rw [hs2_eq, hs1_eq]
    simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
  have hstep3 : Step Program.pureMem s2 (wrapSvcState s2 (execExit s2)) := by
    refine Step.exec_svc hs2_run hfetch3 hs2_mp ⟨execExit s2, s2.sve, ?_, rfl, hs2_mp, rfl⟩
    change Syscall.standard s2 (execExit s2)
    rw [standard_exit _ _ hs2_x8]
  refine SimpleStepReaches.step hs2_run
    (by unfold isSimpleSingleState; rw [hfetch3, hs2_x8]; decide)
    ⟨_, hstep3⟩ ?_
  intro s3 hs3
  rcases step_svc_only hs3 hfetch3 hs2_mp with ⟨sRaw, sve3, hrel3, _, _, rfl⟩
  change Syscall.standard s2 sRaw at hrel3
  rw [standard_exit _ _ hs2_x8] at hrel3
  subst hrel3
  exact SimpleStepReaches.here (by simp [wrapSvcState, execExit_def, CpuState.setStatus, hs2_x0])

/-- **Positive demonic `StepReaches` & `ProcessRunsTo` for error-checked `mremap`:**
    Checking `X0 < 0` (`TBNZ X0, #63, +8`) before dereferencing guarantees clean `exit(0)` across
    every nondeterministic `execMremapRel` outcome (`-ENOMEM`, `-EFAULT`, and any valid `newBase`). -/
theorem mremap_checked_demonic_positive :
    StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) mremapSafeInit ∧
    ProcessRunsTo Program.pureMem (MtState.ofSingle mremapSafeInit)
      (fun out => out.exitCode = 0#64 ∧ out.signal = none) := by
  have hfetch0 : Program.pureMem.fetchState mremapSafeInit =
      some (.system false 0#16) := by decide
  have hnr0 : mremapSafeInit.readReg64 .x8 = SYS_MREMAP := by
    simp [mremapSafeInit, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx0 : mremapSafeInit.readReg64 .x0 = 0x20000#64 := by
    simp [mremapSafeInit, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx1 : mremapSafeInit.readReg64 .x1 = 4096#64 := by
    simp [mremapSafeInit, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx2 : mremapSafeInit.readReg64 .x2 = 8192#64 := by
    simp [mremapSafeInit, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hx3 : mremapSafeInit.readReg64 .x3 = MREMAP_MAYMOVE := by
    simp [mremapSafeInit, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hpage : ∀ a, (a - 0x20000#64).toNat < 4096 →
      mremapSafeInit.mem.perm a = some Perm.rw ∧ mremapSafeInit.mem.isAnon a = true := by
    intro a ha
    have hdisj : ¬ (a - 0x10000#64).toNat < 24 := by bv_omega
    change (loadRxWords 0x10000#64 mremapSafeWords (Mem.empty.mapZero 0x20000#64 4096)).perm a = some Perm.rw ∧
      (loadRxWords 0x10000#64 mremapSafeWords (Mem.empty.mapZero 0x20000#64 4096)).isAnon a = true
    exact ⟨by rw [loadRxWords_perm_outside _ _ _ _ hdisj, perm_mapZero_empty]; simp only [ha, ↓reduceIte],
      by rw [loadRxWords_isAnon_outside _ _ _ _ hdisj, isAnon_mapZero_empty]; simp only [ha, ↓reduceIte]⟩
  have ⟨hg1, hg2, hg3, hg4⟩ := mremap_single_page_guards mremapSafeInit.mem hpage
  have hstep_enomem : Step Program.pureMem mremapSafeInit
      (wrapSvcState mremapSafeInit ((mremapSafeInit.writeReg64 .x0 (-ENOMEM)).advancePC)) := by
    refine Step.exec_svc rfl hfetch0 rfl
      ⟨(mremapSafeInit.writeReg64 .x0 (-ENOMEM)).advancePC, mremapSafeInit.sve, ?_, rfl, rfl, rfl⟩
    change Syscall.standard mremapSafeInit _
    rw [standard_mremap _ _ hnr0]
    rw [execMremapRel_def]
    rw [hx0, hx1, hx2, hx3]
    simp only [
      show (MREMAP_MAYMOVE != 0#64 && MREMAP_MAYMOVE != MREMAP_MAYMOVE) = false by decide,
      show ((untaggedAddr 0x20000#64).toNat % PAGE_SIZE != 0 || (8192#64 : BitVec 64).toNat == 0 ||
        !decide ((8192#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = false by decide,
      show ((4096#64 : BitVec 64).toNat == 0 || !decide ((4096#64 : BitVec 64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    exact Or.inl trivial
  have hreach : SimpleStepReaches (fun sf => sf.status = .Exited 0#64) mremapSafeInit := by
    refine SimpleStepReaches.step rfl
      (by unfold isSimpleSingleState; rw [hfetch0, hnr0]; decide)
      ⟨_, hstep_enomem⟩ ?_
    intro s1 hs1
    rcases step_svc_only hs1 hfetch0 rfl with ⟨sRaw, sve1, hrel, _, hmp1, rfl⟩
    change Syscall.standard mremapSafeInit sRaw at hrel
    rw [standard_mremap _ _ hnr0] at hrel
    rw [execMremapRel_def] at hrel
    have hu : untaggedAddr 0x20000#64 = 0x20000#64 := by decide
    have ha1 : pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
    have ha2 : pageAlignUp (8192#64 : BitVec 64).toNat = 8192 := by decide
    rw [hx0, hx1, hx2, hx3] at hrel
    simp only [
      show (MREMAP_MAYMOVE != 0#64 && MREMAP_MAYMOVE != MREMAP_MAYMOVE) = false by decide,
      hu,
      show ((0x20000#64 : BitVec 64).toNat % PAGE_SIZE != 0 || (8192#64 : BitVec 64).toNat == 0 ||
        !decide ((8192#64 : BitVec 64).toNat ≤ USER_VA_LIMIT)) = false by decide,
      show ((4096#64 : BitVec 64).toNat == 0 || !decide ((4096#64 : BitVec 64).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = false by decide,
      Bool.false_eq_true, ↓reduceIte, ha1, ha2] at hrel
    have hNegBranch : ∀ (err : BitVec 64), err.getLsbD 63 = true →
        sRaw = (mremapSafeInit.writeReg64 .x0 err).advancePC →
        SimpleStepReaches (fun sf => sf.status = .Exited 0#64)
          { wrapSvcState mremapSafeInit sRaw with sve := sve1 } := by
      intro err herr heq
      subst heq
      let s1 := { wrapSvcState mremapSafeInit ((mremapSafeInit.writeReg64 .x0 err).advancePC) with sve := sve1 }
      have hs1_run : s1.status = .Running := rfl
      have hs1_pc : s1.pc = 0x10004#64 := rfl
      have hs1_ic : s1.icache = fun _ => .synced := icache_synced_wrap _ _
      have hfetch1 : Program.pureMem.fetchState s1 =
          some (.tbz .W64 true (.gpr 0#5) 63 8#64) := by
        rw [fetchState_eq_fetchMem_of_synced hs1_ic, hs1_pc]; unfold CpuProgram.fetchMem
        have hexec : s1.mem.canExec 0x10004#64 4 = true := by
          simp only [Mem.canExec, Mem.allPerm, Mem.perm]
          rw [wrapSvc_preserves_mremapSafe_code _ 0x10004#64 (by decide),
            wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 1#64) (by decide),
            wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 1#64 + 1#64) (by decide),
            wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 1#64 + 1#64 + 1#64) (by decide)]
          decide
        have hread : s1.mem.read32 0x10004#64 = 0xb7f80040#32 := by
          simp only [Mem.read32, Mem.read8]
          rw [wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 0#64) (by decide),
            wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 1#64) (by decide),
            wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 2#64) (by decide),
            wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 3#64) (by decide)]
          decide
        simp [hexec, hread]; decide
      let s2 := execInstPure (.tbz .W64 true (.gpr 0#5) 63 8#64) s1
      have hdet1 : execInst (.tbz .W64 true (.gpr 0#5) 63 8#64) s1 = .det s2 :=
        execInst_det_of_no_mp hmp1
      refine SimpleStepReaches.step hs1_run
        (by unfold isSimpleSingleState; rw [hfetch1]; rfl)
        ⟨s2, Step.exec hs1_run hfetch1 (by intro h; cases h) (by rw [hdet1]; rfl)⟩ ?_
      intro s2' hs2'
      rw [step_det_non_svc hs2' hfetch1 (by intro h; cases h) hdet1]
      have hs1_x0 : s1.readReg64 (.gpr 0#5) = err := by
        simp [s1, wrapSvcState, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
          RegFile.read, RegFile.write]
      have hs2_eq : s2 = s1.setPC (s1.pc + 8#64) := by
        simp [s2, execInstPure, hs1_x0, herr]
      apply mremapSafe_tail_reaches_exit s2
      · rw [hs2_eq]; rfl
      · rw [hs2_eq]; rfl
      · intro a ha; rw [hs2_eq]
        exact wrapSvc_preserves_mremapSafe_code _ a (by bv_omega)
      · rw [hs2_eq]; exact hs1_ic
      · rw [hs2_eq]; exact hmp1
    rcases hrel with hen | hrest
    · exact hNegBranch (-ENOMEM) (by decide) hen
    · simp only [
        show (!decide ((0x20000#64 : BitVec 64).toNat + 4096 ≤ USER_VA_LIMIT)) = false by decide,
        hg1, hg2, hg3, hg4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest
      rcases hrest with hef | hok
      · exact hNegBranch EFAULT_RET (by decide) hef
      · simp only [show (MREMAP_MAYMOVE == 0#64) = false by decide,
          show 8192 - 4096 = 4096 by decide,
          show mremapSafeInit.os.rlimitAsExceeded 4096 = false from rfl,
          show mremapSafeInit.os.rlimitDataExceeded 4096 = false from rfl,
          show (!decide (8192 ≤ mremapSafeInit.physMemAvail + 4096)) = false by decide,
          Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hok
        rcases hok with ⟨newBase, hvalid, heq⟩ | ⟨_, henomem⟩
        · subst heq
          let s1 := { wrapSvcState mremapSafeInit
            (({ (mremapSafeInit.setMem (mremapSafeInit.mem.remapRw 0x20000#64 4096 newBase 8192)) with
              os := ((mremapSafeInit.os.setPhysMemAvail (mremapSafeInit.physMemAvail + 4096 - 8192)).setVmAccounting
                (if decide (4096 ≤ 8192) then mremapSafeInit.os.totalVm + 4096
                  else mremapSafeInit.os.totalVm - (4096 - 8192))
                (if decide (4096 ≤ 8192) then
                    mremapSafeInit.os.dataVm + (if mremapSafeInit.os.isStackByte 0x20000#64 then 0 else 4096)
                  else
                    mremapSafeInit.os.dataVm -
                      mremapSafeInit.mem.countDataRw mremapSafeInit.os.isStackByte (0x20000#64 + BitVec.ofNat 64 8192)
                        (4096 - 8192))).remapStackRange 0x20000#64 4096 newBase 8192
                  (mremapSafeInit.os.isStackByte 0x20000#64) }).writeReg64 .x0 newBase).advancePC with
            sve := sve1 }
          have hs1_run : s1.status = .Running := rfl
          have hs1_pc : s1.pc = 0x10004#64 := rfl
          have hs1_ic : s1.icache = fun _ => .synced := icache_synced_wrap _ _
          have hfetch1 : Program.pureMem.fetchState s1 =
              some (.tbz .W64 true (.gpr 0#5) 63 8#64) := by
            rw [fetchState_eq_fetchMem_of_synced hs1_ic, hs1_pc]; unfold CpuProgram.fetchMem
            have hexec : s1.mem.canExec 0x10004#64 4 = true := by
              simp only [Mem.canExec, Mem.allPerm, Mem.perm]
              rw [wrapSvc_preserves_mremapSafe_code _ 0x10004#64 (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 1#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 1#64 + 1#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 1#64 + 1#64 + 1#64) (by decide)]
              decide
            have hread : s1.mem.read32 0x10004#64 = 0xb7f80040#32 := by
              simp only [Mem.read32, Mem.read8]
              rw [wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 0#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 1#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 2#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10004#64 + 3#64) (by decide)]
              decide
            simp [hexec, hread]; decide
          let s2 := execInstPure (.tbz .W64 true (.gpr 0#5) 63 8#64) s1
          have hdet1 : execInst (.tbz .W64 true (.gpr 0#5) 63 8#64) s1 = .det s2 :=
            execInst_det_of_no_mp hmp1
          refine SimpleStepReaches.step hs1_run
            (by unfold isSimpleSingleState; rw [hfetch1]; rfl)
            ⟨s2, Step.exec hs1_run hfetch1 (by intro h; cases h) (by rw [hdet1]; rfl)⟩ ?_
          intro s2' hs2'
          rw [step_det_non_svc hs2' hfetch1 (by intro h; cases h) hdet1]
          have hs1_x0 : s1.readReg64 (.gpr 0#5) = newBase := by
            simp [s1, wrapSvcState, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
              RegFile.read, RegFile.write]
          have hbit63 : newBase.getLsbD 63 = false := by
            have hlt : newBase.toNat < 2 ^ 63 := by
              have hhi := hvalid.2.2.2.2.1; unfold USER_VA_LIMIT at hhi; omega
            rw [BitVec.getLsbD]
            exact Nat.testBit_lt_two_pow hlt
          have hs2_eq : s2 = s1.advancePC := by
            simp only [s2, execInstPure, hs1_x0, hbit63]
            rfl
          have hs2_run : s2.status = .Running := by rw [hs2_eq]; rfl
          have hs2_pc : s2.pc = 0x10008#64 := by rw [hs2_eq]; rfl
          have hfetch2 : Program.pureMem.fetchState s2 =
              some (.str .X64 .xzr (.Offset (.gpr 0#5) 0#64)) := by
            rw [fetchState_eq_fetchMem_of_synced (by rw [hs2_eq]; exact hs1_ic), hs2_pc]; unfold CpuProgram.fetchMem
            have hexec : s2.mem.canExec 0x10008#64 4 = true := by
              rw [hs2_eq]
              simp only [CpuState.advancePC, Mem.canExec, Mem.allPerm, Mem.perm]
              rw [wrapSvc_preserves_mremapSafe_code _ 0x10008#64 (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10008#64 + 1#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10008#64 + 1#64 + 1#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10008#64 + 1#64 + 1#64 + 1#64) (by decide)]
              decide
            have hread : s2.mem.read32 0x10008#64 = 0xf900001f#32 := by
              rw [hs2_eq]
              simp only [CpuState.advancePC, Mem.read32, Mem.read8]
              rw [wrapSvc_preserves_mremapSafe_code _ (0x10008#64 + 0#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10008#64 + 1#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10008#64 + 2#64) (by decide),
                wrapSvc_preserves_mremapSafe_code _ (0x10008#64 + 3#64) (by decide)]
              decide
            simp [hexec, hread]; decide
          let s3 := execInstPure (.str .X64 .xzr (.Offset (.gpr 0#5) 0#64)) s2
          have hs2_mp : s2.sve.pendingMovprfx = none := by rw [hs2_eq]; exact hmp1
          have hdet2 : execInst (.str .X64 .xzr (.Offset (.gpr 0#5) 0#64)) s2 = .det s3 :=
            execInst_det_of_no_mp hs2_mp
          refine SimpleStepReaches.step hs2_run
            (by unfold isSimpleSingleState; rw [hfetch2]; rfl)
            ⟨s3, Step.exec hs2_run hfetch2 (by intro h; cases h) (by rw [hdet2]; rfl)⟩ ?_
          intro s3' hs3'
          rw [step_det_non_svc hs3' hfetch2 (by intro h; cases h) hdet2]
          have hbyteRw : ∀ i : Nat, i < 8 →
              (mremapSafeInit.mem.perm (newBase + BitVec.ofNat 64 i)).frozen = false ∧
              (s1.mem.perm (newBase + BitVec.ofNat 64 i)).w = true ∧
              (s1.mem.perm (newBase + BitVec.ofNat 64 i)).x = false := by
            intro i hi
            have hunmap := validMmapAddr_unmapped_at hvalid (i := i) (by omega)
            have hnotFrozen : (mremapSafeInit.mem.perm (newBase + BitVec.ofNat 64 i)).frozen = false := by
              cases hfr : (mremapSafeInit.mem.perm (newBase + BitVec.ofNat 64 i)).frozen
              · rfl
              · exfalso
                have hmapped : (mremapSafeInit.mem.perm (newBase + BitVec.ofNat 64 i)).mapped = true := by
                  cases hp : mremapSafeInit.mem.perm (newBase + BitVec.ofNat 64 i) <;>
                    simp [hp] at hfr ⊢
                have hsame : (mremapSafeInit.mem.unmapNonFrozen 0x20000#64 4096).perm
                    (newBase + BitVec.ofNat 64 i) =
                    mremapSafeInit.mem.perm (newBase + BitVec.ofNat 64 i) := by
                  unfold Mem.unmapNonFrozen
                  rw [Mem.perm]
                  simp only [hfr, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  rfl
                rw [hsame, hmapped] at hunmap; cases hunmap
            have hoff : ((newBase + BitVec.ofNat 64 i) - newBase).toNat < 8192 := by
              have hsub : (newBase + BitVec.ofNat 64 i) - newBase = BitVec.ofNat 64 i := by bv_omega
              rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              omega
            have hperm : s1.mem.perm (newBase + BitVec.ofNat 64 i) = some Perm.rw := by
              change ((wrapSvcState mremapSafeInit _).mem).perm (newBase + BitVec.ofNat 64 i) = some Perm.rw
              simp only [wrapSvcState, CpuState.advancePC, CpuState.writeReg64, CpuState.setMem]
              rw [Mem.perm]
              simp only [Mem.remapRw, hnotFrozen, Bool.false_eq_true, ↓reduceIte, hoff]
            exact ⟨hnotFrozen, by simp [hperm, Perm.rw], by simp [hperm, Perm.rw]⟩
          have hcanWrite : s2.mem.canWrite newBase 8 = true := by
            rw [hs2_eq, Mem.canWrite, allPerm_iff_forall]
            intro i hi
            have hb := hbyteRw i hi
            simp [CpuState.advancePC, hb.2.1, hb.2.2]
          have hs2_x0 : s2.readReg64 (.gpr 0#5) = newBase := by rw [hs2_eq]; exact hs1_x0
          have hs2_xzr : s2.readReg64 .xzr = 0#64 := rfl
          have hs2_untag : s2.untagDataAddr newBase = newBase := by
            have htbi : s2.tbi0 = false := by rw [hs2_eq]; rfl
            simp [CpuState.untagDataAddr, htbi]
          have hs3_eq : s3 = (s2.storeMem (s2.mem.writeSized .X64 newBase 0#64)).advancePC := by
            simp only [s3, execInstPure, execStr, checkAddrSPAligned, checkRegSPAligned,
              AddrMode.baseReg, evalAddrMode, hs2_x0, hs2_xzr, BitVec.add_zero, hs2_untag,
              MemWidth.bytes, hcanWrite, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
          apply mremapSafe_tail_reaches_exit s3
          · rw [hs3_eq]; exact hs2_run
          · rw [hs3_eq]; simp [CpuState.advancePC, CpuState.storeMem, hs2_pc]
          · intro a ha
            have haFrozen : (mremapSafeInit.mem.perm a).frozen = true :=
              mremapSafe_code_frozen a (by bv_omega)
            have hne : ∀ i : Nat, i < 8 → a ≠ newBase + BitVec.ofNat 64 i := by
              intro i hi heq
              subst heq
              have hnf := (hbyteRw i hi).1
              rw [haFrozen] at hnf; cases hnf
            rw [hs3_eq, hs2_eq]
            simp only [CpuState.advancePC, CpuState.storeMem, Mem.writeSized, Mem.write64, Mem.write8,
              show a ≠ newBase + 7#64 from hne 7 (by omega),
              show a ≠ newBase + 6#64 from hne 6 (by omega),
              show a ≠ newBase + 5#64 from hne 5 (by omega),
              show a ≠ newBase + 4#64 from hne 4 (by omega),
              show a ≠ newBase + 3#64 from hne 3 (by omega),
              show a ≠ newBase + 2#64 from hne 2 (by omega),
              show a ≠ newBase + 1#64 from hne 1 (by omega),
              show a ≠ newBase + 0#64 from hne 0 (by omega),
              ↓reduceIte]
            exact wrapSvc_preserves_mremapSafe_code _ a (by bv_omega)
          · rw [hs3_eq, hs2_eq]; exact hs1_ic
          · rw [hs3_eq]; exact hs2_mp
        · exact hNegBranch (-ENOMEM) (by decide) henomem
  refine ⟨hreach.toStepReaches, ?_⟩
  unfold ProcessRunsTo
  refine mtStepReachesTrace_mono ?_ (hreach.toMtStepReachesTrace [])
  rintro msf _ ⟨sf, rfl, hst⟩
  exact Or.inl ⟨ProcessOutcome.ofOsState 0#64 (MtState.ofSingle sf).toLinuxOsState,
    Or.inl ⟨0#64, by change (MtState.ofSingle sf).procStatus = _; rw [procStatus_ofSingle, hst], rfl⟩,
    ⟨rfl, rfl⟩, trivial⟩

/-! ### 3c. Test C: `connect` Demonic Branching (`0` / `-EINPROGRESS` / Sync Errno) -/

private theorem isSocketErrno_ne_einprogress {e : BitVec 64} (he : IsSocketErrno e) :
    e ≠ EINPROGRESS := by
  unfold IsSocketErrno at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem cmn115_eq_false_of_sync {e : BitVec 64} (he : IsSocketErrno e) :
    ConditionHolds .EQ (AddWithCarry64 (-e) (BitVec.zeroExtend 64 115#12) false).2 = false := by
  unfold IsSocketErrno at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Safe 9-instruction non-blocking `connect` program dispatching all 3 outcomes:
    - `0x10000`: `SVC #0` (`connect(3, 0x20000, 16)` on non-blocking TCP socket)
    - `0x10004`: `CBZ X0, +24` (`0` -> `0x1001c`: `exit(0)`)
    - `0x10008`: `ADDS XZR, X0, #115` (`CMN X0, #115`, compare against `-EINPROGRESS`)
    - `0x1000c`: `B.EQ +12` (`-EINPROGRESS` -> `0x10018`: `exit(1)`)
    - `0x10010`: `MOVZ X0, #2` (sync errno -> `exit(2)`)
    - `0x10014`: `B +8` (`0x1001c`)
    - `0x10018`: `MOVZ X0, #1`
    - `0x1001c`: `MOVZ X8, #93` (`SYS_EXIT`)
    - `0x10020`: `SVC #0` (`exit(X0)`) -/
private def connectSafeWords : List (BitVec 32) :=
  [0xd4000001#32, 0xb40000c0#32, 0xb101cc1f#32, 0x54000060#32, 0xd2800040#32,
   0x14000002#32, 0xd2800020#32, 0xd2800ba8#32, 0xd4000001#32]

private def connectSafeInit : State :=
  let m := loadRxWords 0x10000#64 connectSafeWords connectSockaddrMem
  let s0 : State := {
    pc := 0x10000#64
    mem := m
    status := .Running
    os := { physMemAvail := 65536, fs := unconnTcpFs true }
  }
  ((((s0.writeReg64 .x8 SYS_CONNECT).writeReg64 .x0 3#64).writeReg64 .x1 0x20000#64).writeReg64 .x2 16#64)

private theorem connectSafe_step1_elim {sRaw : State} (hrel : execConnectRel connectSafeInit sRaw) :
    let osConn := connectSafeInit.os.setFs (connectSafeInit.os.fs.setFd 3#64
      (some { accMode := .rdwr, nonblock := true, kind := .socket (.inet .stream (.connected loopbackPeer)) }))
    let osConnecting := connectSafeInit.os.setFs (connectSafeInit.os.fs.setFd 3#64
      (some { accMode := .rdwr, nonblock := true, kind := .socket (.inet .stream (.connecting loopbackPeer)) }))
    let osErr (e : BitVec 64) := connectSafeInit.os.setFs (connectSafeInit.os.fs.setFd 3#64
      (some { accMode := .rdwr, nonblock := true,
              kind := .socket (.inet .stream (if e == EINTR || e == EAGAIN then .connecting loopbackPeer else .connectFailed loopbackPeer)) }))
    sRaw = applySyscallResult connectSafeInit (.retVal connectSafeInit.mem osConn 0#64) ∨
    sRaw = applySyscallResult connectSafeInit (.retVal connectSafeInit.mem osConnecting (-EINPROGRESS)) ∨
    (∃ e : BitVec 64, IsSocketErrno e ∧
      sRaw = applySyscallResult connectSafeInit (.retVal connectSafeInit.mem (osErr e) (-e))) := by
  unfold execConnectRel AsmCore.execConnectRel at hrel
  have ha0 : (arm64Args connectSafeInit).a0 = 3#64 := by decide
  have ha1 : (arm64Args connectSafeInit).a1 = 0x20000#64 := by decide
  have ha2 : (arm64Args connectSafeInit).a2 = 16#64 := by decide
  have hr : (!decide ((0x20000#64 : BitVec 64).toNat + 16 ≤ arm64Abi.userVaLimit.toNat) ||
      !connectSafeInit.mem.allPerm (·.r) 0x20000#64 16) = false := by decide
  have hcr : (!connectSafeInit.mem.canRead 0x20000#64 16) = false := by decide
  have hfam : (word16OfBytesLE (connectSafeInit.mem.readBytes 0x20000#64 2) 0 == 0#16) = false := by decide
  have hdec : decodeSockaddrIn? (connectSafeInit.mem.readBytes 0x20000#64 16) = some loopbackPeer := by decide
  have hfd : connectSafeInit.os.fs.fds 3#64 =
      some { accMode := .rdwr, nonblock := true, kind := .socket (.inet .stream .unconnected) } := rfl
  rw [ha0, ha1, ha2] at hrel; dsimp only at hrel
  simp only [
    
    
    
    show (((16#64 : BitVec 64).truncate 32).toNat) = 16 by decide,
    show (((16#64 : BitVec 64).truncate 32).slt 0#32) = false by decide,
    show decide (16 > 128) = false by decide,
    show decide (16 > 0) = true by decide,
    hr, hcr,
    show ¬ (16 < 2) by decide,
    hfam,
    show ¬ (16 < 16) by decide,
    hdec,
    Bool.false_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with h0 | ⟨_, _, hinp⟩ | herr
  · exact Or.inl h0
  · exact Or.inr (Or.inl hinp)
  · exact Or.inr (Or.inr herr)

/-- **Positive demonic `StepReaches` & `ProcessRunsTo` for `connect`:**
    Handling all 3 non-blocking `connect` outcomes (`0`, `-EINPROGRESS`, and any synchronous
    `IsSocketErrno`) guarantees clean termination in `{0, 1, 2}`. -/
theorem connect_demonic_positive :
    StepReaches Program.pureMem
      (fun sf => sf.status = .Exited 0#64 ∨ sf.status = .Exited 1#64 ∨ sf.status = .Exited 2#64)
      connectSafeInit ∧
    ProcessRunsTo Program.pureMem (MtState.ofSingle connectSafeInit)
      (fun out => (out.exitCode = 0#64 ∨ out.exitCode = 1#64 ∨ out.exitCode = 2#64) ∧ out.signal = none) := by
  have hfetch0 : Program.pureMem.fetchState connectSafeInit =
      some (.system false 0#16) := by decide
  have hnr0 : connectSafeInit.readReg64 .x8 = SYS_CONNECT := by decide
  let osConn := connectSafeInit.os.setFs (connectSafeInit.os.fs.setFd 3#64
    (some { accMode := .rdwr, nonblock := true, kind := .socket (.inet .stream (.connected loopbackPeer)) }))
  let s0Raw := applySyscallResult connectSafeInit (.retVal connectSafeInit.mem osConn 0#64)
  have hstep0 : Step Program.pureMem connectSafeInit (wrapSvcState connectSafeInit s0Raw) := by
    refine Step.exec_svc rfl hfetch0 rfl ⟨s0Raw, connectSafeInit.sve, ?_, rfl, rfl, rfl⟩
    change Syscall.standard connectSafeInit _
    rw [standard_connect _ _ hnr0]
    unfold execConnectRel AsmCore.execConnectRel
    have ha0 : (arm64Args connectSafeInit).a0 = 3#64 := by decide
    have ha1 : (arm64Args connectSafeInit).a1 = 0x20000#64 := by decide
    have ha2 : (arm64Args connectSafeInit).a2 = 16#64 := by decide
    have hr : (!decide ((0x20000#64 : BitVec 64).toNat + 16 ≤ arm64Abi.userVaLimit.toNat) ||
        !connectSafeInit.mem.allPerm (·.r) 0x20000#64 16) = false := by decide
    have hcr : (!connectSafeInit.mem.canRead 0x20000#64 16) = false := by decide
    have hfam : (word16OfBytesLE (connectSafeInit.mem.readBytes 0x20000#64 2) 0 == 0#16) = false := by decide
    have hdec : decodeSockaddrIn? (connectSafeInit.mem.readBytes 0x20000#64 16) = some loopbackPeer := by decide
    have hfd : connectSafeInit.os.fs.fds 3#64 =
        some { accMode := .rdwr, nonblock := true, kind := .socket (.inet .stream .unconnected) } := rfl
    rw [ha0, ha1, ha2]; dsimp only
    simp only [
      
      
      
      show (((16#64 : BitVec 64).truncate 32).toNat) = 16 by decide,
      show (((16#64 : BitVec 64).truncate 32).slt 0#32) = false by decide,
      show decide (16 > 128) = false by decide,
      show decide (16 > 0) = true by decide,
      hr, hcr,
      show ¬ (16 < 2) by decide,
      hfam,
      show ¬ (16 < 16) by decide,
      hdec,
      Bool.false_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    exact Or.inl rfl
  have hcodeWrap : ∀ (sRaw : State) (a : BitVec 64), (a - 0x10000#64).toNat < 36 →
      (wrapSvcState connectSafeInit sRaw).mem.cells a = connectSafeInit.mem.cells a := by
    intro sRaw a ha
    have hf : (connectSafeInit.mem.perm a).frozen = true :=
      loadRxWords_perm_inside 0x10000#64 connectSafeWords _ a ha
    simp only [wrapSvcState, hf, ↓reduceIte]
  have hreach : SimpleStepReaches
      (fun sf => sf.status = .Exited 0#64 ∨ sf.status = .Exited 1#64 ∨ sf.status = .Exited 2#64)
      connectSafeInit := by
    refine SimpleStepReaches.step rfl
      (by unfold isSimpleSingleState; rw [hfetch0, hnr0]; decide)
      ⟨_, hstep0⟩ ?_
    intro s1 hs1
    rcases step_svc_only hs1 hfetch0 rfl with ⟨sRaw, sve1, hrel, _, hmp1, rfl⟩
    change Syscall.standard connectSafeInit sRaw at hrel
    rw [standard_connect _ _ hnr0] at hrel
    have hbranch : ∀ (os' : LinuxOsState) (ret : BitVec 64),
        (ret = 0#64 ∨ ret = -EINPROGRESS ∨ (∃ e, IsSocketErrno e ∧ ret = -e)) →
        SimpleStepReaches
          (fun sf => sf.status = .Exited 0#64 ∨ sf.status = .Exited 1#64 ∨ sf.status = .Exited 2#64)
          { wrapSvcState connectSafeInit (applySyscallResult connectSafeInit (.retVal connectSafeInit.mem os' ret)) with
            sve := sve1 } := by
      intro os' ret hret
      let s1 := { wrapSvcState connectSafeInit
        (applySyscallResult connectSafeInit (.retVal connectSafeInit.mem os' ret)) with sve := sve1 }
      have hs1_run : s1.status = .Running := rfl
      have hs1_pc : s1.pc = 0x10004#64 := rfl
      have hs1_x0 : s1.readReg64 (.gpr 0#5) = ret := by
        simp [s1, wrapSvcState, AsmCore.SyscallResult.retVal,
          CpuState.readReg64, RegFile.read, RegFile.write]
      have hs1_ic : s1.icache = fun _ => .synced := icache_synced_wrap _ _
      have hfetch1 : Program.pureMem.fetchState s1 =
          some (.cbz .W64 false (.gpr 0#5) 24#64) :=
        fetchMem_of_code_eq s1 connectSafeInit.mem 0x10004#64 0xb40000c0#32 _ hs1_pc
          (fun a ha => hcodeWrap _ a (by bv_omega)) (by decide) (by decide) (by decide) (hic := hs1_ic)
      apply stepReaches_exec hs1_run hfetch1 (by intro h; cases h) (execInst_det_of_no_mp hmp1)
      let s2 := execInstPure (.cbz .W64 false (.gpr 0#5) 24#64) s1
      rcases hret with rfl | rfl | ⟨e, he, rfl⟩
      · have hs2_eq : s2 = s1.setPC (s1.pc + 24#64) := by
          simp [s2, execInstPure, CpuState.readReg, hs1_x0]
        refine SimpleStepReaches.mono (fun sf h => Or.inl h) ?_
        apply exit_svc_tail_reaches s2 connectSafeInit.mem 0x1001c#64 0#64
        · rw [hs2_eq]; rfl
        · rw [hs2_eq]; rfl
        · rw [hs2_eq]; exact hs1_x0
        · decide
        · intro a ha; rw [hs2_eq]; exact hcodeWrap _ a (by bv_omega)
        · rw [hs2_eq]; exact hs1_ic
        · decide
        · decide
        · decide
        · decide
        · rw [hs2_eq]; exact hmp1
      · have hs2_eq : s2 = s1.advancePC := by
          simp only [s2, execInstPure, CpuState.readReg, hs1_x0,
            show ((-EINPROGRESS : BitVec 64) == 0#64) = false by decide]
          rfl
        have hs2_run : s2.status = .Running := by rw [hs2_eq]; rfl
        have hs2_pc : s2.pc = 0x10008#64 := by rw [hs2_eq]; rfl
        have hs2_mp : s2.sve.pendingMovprfx = none := by rw [hs2_eq]; exact hmp1
        have hfetch2 : Program.pureMem.fetchState s2 =
            some (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 115#12 false) :=
          fetchMem_of_code_eq s2 connectSafeInit.mem 0x10008#64 0xb101cc1f#32 _ hs2_pc
            (fun a ha => by rw [hs2_eq]; exact hcodeWrap _ a (by bv_omega)) (by decide) (by decide) (by decide)
            (hic := by rw [hs2_eq]; exact hs1_ic)
        apply stepReaches_exec hs2_run hfetch2 (by intro h; cases h) (execInst_det_of_no_mp hs2_mp)
        let s3 := execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 115#12 false) s2
        have hs2_x0 : s2.readReg64 (.gpr 0#5) = -EINPROGRESS := by rw [hs2_eq]; exact hs1_x0
        have ⟨hs3_run', hs3_pc', hs3_mem, hs3_ic, hs3_ps, hs3_sve, _⟩ := execAddSubImm_adds_xzr s2 115#12 (-EINPROGRESS) hs2_x0
        have hs3_run : s3.status = .Running := hs3_run'.trans hs2_run
        have hs3_pc : s3.pc = 0x1000c#64 := by rw [hs3_pc', hs2_pc]; decide
        have hs3_mp : s3.sve.pendingMovprfx = none := by rw [hs3_sve]; exact hs2_mp
        have hfetch3 : Program.pureMem.fetchState s3 = some (.bCond .EQ 12#64) :=
          fetchMem_of_code_eq s3 connectSafeInit.mem 0x1000c#64 0x54000060#32 _ hs3_pc
            (fun a ha => by rw [hs3_mem, hs2_eq]; exact hcodeWrap _ a (by bv_omega))
            (by decide) (by decide) (by decide) (hic := hs3_ic.trans (by rw [hs2_eq]; exact hs1_ic))
        apply stepReaches_exec hs3_run hfetch3 (by intro h; cases h) (execInst_det_of_no_mp hs3_mp)
        let s4 := execInstPure (.bCond .EQ 12#64) s3
        have hcond : ConditionHolds .EQ s3.pstate = true := by rw [hs3_ps]; decide
        have hs4_eq : s4 = s3.setPC (s3.pc + 12#64) := by
          simp only [s4, execInstPure, hcond, ↓reduceIte]
        refine SimpleStepReaches.mono (fun sf h => Or.inr (Or.inl h)) ?_
        apply movz_x0_exit_tail_reaches s4 connectSafeInit.mem 0x10018#64 1#16 0xd2800020#32
        · rw [hs4_eq]; exact hs3_run
        · rw [hs4_eq]; simp [CpuState.setPC, hs3_pc]
        · decide
        · decide
        · intro a ha; rw [hs4_eq, CpuState.setPC, hs3_mem, hs2_eq]; exact hcodeWrap _ a (by bv_omega)
        · rw [hs4_eq]; exact hs3_ic.trans (by rw [hs2_eq]; exact hs1_ic)
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · rw [hs4_eq]; exact hs3_mp
      · have hne0 : ((-e : BitVec 64) == 0#64) = false := by
          have ⟨hlo, hhi⟩ := isSocketErrno_bounds he
          exact beq_eq_false_iff_ne.mpr (neg_errno_ne_ofNat hlo hhi (by unfold INT_MAX; omega))
        have hs2_eq : s2 = s1.advancePC := by
          simp only [s2, execInstPure, CpuState.readReg, hs1_x0, hne0]
          rfl
        have hs2_run : s2.status = .Running := by rw [hs2_eq]; rfl
        have hs2_pc : s2.pc = 0x10008#64 := by rw [hs2_eq]; rfl
        have hs2_mp : s2.sve.pendingMovprfx = none := by rw [hs2_eq]; exact hmp1
        have hfetch2 : Program.pureMem.fetchState s2 =
            some (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 115#12 false) :=
          fetchMem_of_code_eq s2 connectSafeInit.mem 0x10008#64 0xb101cc1f#32 _ hs2_pc
            (fun a ha => by rw [hs2_eq]; exact hcodeWrap _ a (by bv_omega)) (by decide) (by decide) (by decide)
            (hic := by rw [hs2_eq]; exact hs1_ic)
        apply stepReaches_exec hs2_run hfetch2 (by intro h; cases h) (execInst_det_of_no_mp hs2_mp)
        let s3 := execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 115#12 false) s2
        have hs2_x0 : s2.readReg64 (.gpr 0#5) = -e := by rw [hs2_eq]; exact hs1_x0
        have ⟨hs3_run', hs3_pc', hs3_mem, hs3_ic0, hs3_ps, hs3_sve, _⟩ := execAddSubImm_adds_xzr s2 115#12 (-e) hs2_x0
        have hs3_run : s3.status = .Running := hs3_run'.trans hs2_run
        have hs3_pc : s3.pc = 0x1000c#64 := by rw [hs3_pc', hs2_pc]; decide
        have hs3_mp : s3.sve.pendingMovprfx = none := by rw [hs3_sve]; exact hs2_mp
        have hs3_ic : s3.icache = fun _ => .synced :=
          hs3_ic0.trans (by rw [hs2_eq]; exact hs1_ic)
        have hfetch3 : Program.pureMem.fetchState s3 = some (.bCond .EQ 12#64) :=
          fetchMem_of_code_eq s3 connectSafeInit.mem 0x1000c#64 0x54000060#32 _ hs3_pc
            (fun a ha => by rw [hs3_mem, hs2_eq]; exact hcodeWrap _ a (by bv_omega))
            (by decide) (by decide) (by decide) (hic := hs3_ic)
        apply stepReaches_exec hs3_run hfetch3 (by intro h; cases h) (execInst_det_of_no_mp hs3_mp)
        let s4 := execInstPure (.bCond .EQ 12#64) s3
        have hcond : ConditionHolds .EQ s3.pstate = false := by
          rw [hs3_ps]; exact cmn115_eq_false_of_sync he
        have hs4_eq : s4 = s3.advancePC := by
          simp only [s4, execInstPure, hcond, Bool.false_eq_true, ↓reduceIte]
        have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
        have hs4_pc : s4.pc = 0x10010#64 := by rw [hs4_eq]; simp [CpuState.advancePC, hs3_pc]
        have hs4_mp : s4.sve.pendingMovprfx = none := by rw [hs4_eq]; exact hs3_mp
        have hs4_ic : s4.icache = fun _ => .synced := by
          rw [hs4_eq]; simp only [CpuState.advancePC]; exact hs3_ic
        have hfetch4 : Program.pureMem.fetchState s4 =
            some (.moveWide .W64 .MOVZ (.gpr 0#5) 2#16 0) :=
          fetchMem_of_code_eq s4 connectSafeInit.mem 0x10010#64 0xd2800040#32 _ hs4_pc
            (fun a ha => by rw [hs4_eq, CpuState.advancePC, hs3_mem, hs2_eq]; exact hcodeWrap _ a (by bv_omega))
            (by decide) (by decide) (by decide) (hic := hs4_ic)
        apply stepReaches_exec hs4_run hfetch4 (by intro h; cases h) (execInst_det_of_no_mp hs4_mp)
        let s5 := execInstPure (.moveWide .W64 .MOVZ (.gpr 0#5) 2#16 0) s4
        have hs5_eq : s5 = (s4.writeReg64 (.gpr 0#5) 2#64).advancePC := by
          simp [s5, execInstPure, execMoveWide, CpuState.writeReg]
        have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
        have hs5_pc : s5.pc = 0x10014#64 := by rw [hs5_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs4_pc]
        have hs5_mp : s5.sve.pendingMovprfx = none := by rw [hs5_eq]; exact hs4_mp
        have hs5_ic : s5.icache = fun _ => .synced := by
          rw [hs5_eq]; simp only [CpuState.advancePC, CpuState.writeReg64]; exact hs4_ic
        have hfetch5 : Program.pureMem.fetchState s5 = some (.b 8#64) :=
          fetchMem_of_code_eq s5 connectSafeInit.mem 0x10014#64 0x14000002#32 _ hs5_pc
            (fun a ha => by rw [hs5_eq, CpuState.advancePC, CpuState.writeReg64, hs4_eq, CpuState.advancePC,
              hs3_mem, hs2_eq]; exact hcodeWrap _ a (by bv_omega))
            (by decide) (by decide) (by decide) (hic := hs5_ic)
        apply stepReaches_exec hs5_run hfetch5 (by intro h; cases h) (execInst_det_of_no_mp hs5_mp)
        let s6 := execInstPure (.b 8#64) s5
        have hs6_eq : s6 = s5.setPC (s5.pc + 8#64) := rfl
        refine SimpleStepReaches.mono (fun sf h => Or.inr (Or.inr h)) ?_
        apply exit_svc_tail_reaches s6 connectSafeInit.mem 0x1001c#64 2#64
        · rw [hs6_eq]; exact hs5_run
        · rw [hs6_eq]; simp [CpuState.setPC, hs5_pc]
        · rw [hs6_eq, hs5_eq]; simp [CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
            CpuState.readReg64, RegFile.read, RegFile.write]
        · decide
        · intro a ha; rw [hs6_eq, CpuState.setPC, hs5_eq, CpuState.advancePC, CpuState.writeReg64,
            hs4_eq, CpuState.advancePC, hs3_mem, hs2_eq]; exact hcodeWrap _ a (by bv_omega)
        · rw [hs6_eq]; simp only [CpuState.setPC]; exact hs5_ic
        · decide
        · decide
        · decide
        · decide
        · rw [hs6_eq]; exact hs5_mp
    rcases connectSafe_step1_elim hrel with rfl | rfl | ⟨e, he, rfl⟩
    · exact hbranch _ 0#64 (Or.inl rfl)
    · exact hbranch _ (-EINPROGRESS) (Or.inr (Or.inl rfl))
    · exact hbranch _ (-e) (Or.inr (Or.inr ⟨e, he, rfl⟩))
  refine ⟨hreach.toStepReaches, ?_⟩
  unfold ProcessRunsTo
  refine mtStepReachesTrace_mono ?_ (hreach.toMtStepReachesTrace [])
  rintro msf _ ⟨sf, rfl, hst | hst | hst⟩
  · exact Or.inl ⟨ProcessOutcome.ofOsState 0#64 (MtState.ofSingle sf).toLinuxOsState,
      Or.inl ⟨0#64, by change (MtState.ofSingle sf).procStatus = _; rw [procStatus_ofSingle, hst], rfl⟩,
      ⟨Or.inl rfl, rfl⟩, trivial⟩
  · exact Or.inl ⟨ProcessOutcome.ofOsState 1#64 (MtState.ofSingle sf).toLinuxOsState,
      Or.inl ⟨1#64, by change (MtState.ofSingle sf).procStatus = _; rw [procStatus_ofSingle, hst], rfl⟩,
      ⟨Or.inr (Or.inl rfl), rfl⟩, trivial⟩
  · exact Or.inl ⟨ProcessOutcome.ofOsState 2#64 (MtState.ofSingle sf).toLinuxOsState,
      Or.inl ⟨2#64, by change (MtState.ofSingle sf).procStatus = _; rw [procStatus_ofSingle, hst], rfl⟩,
      ⟨Or.inr (Or.inr rfl), rfl⟩, trivial⟩

/-- Unsafe 8-instruction non-blocking `connect` program that handles `0` and `-EINPROGRESS` but
    mishandles synchronous errors (`STR XZR, [X0]` faults when `X0 = -ECONNREFUSED`). -/
private def connectUnsafeWords : List (BitVec 32) :=
  [0xd4000001#32, 0xb4000080#32, 0xb101cc1f#32, 0x54000040#32,
   0xf900001f#32, 0xd2800000#32, 0xd2800ba8#32, 0xd4000001#32]

private def connectUnsafeInit : State :=
  let m := loadRxWords 0x10000#64 connectUnsafeWords connectSockaddrMem
  let s0 : State := {
    pc := 0x10000#64
    mem := m
    status := .Running
    os := { physMemAvail := 65536, fs := unconnTcpFs true }
  }
  ((((s0.writeReg64 .x8 SYS_CONNECT).writeReg64 .x0 3#64).writeReg64 .x1 0x20000#64).writeReg64 .x2 16#64)

/-- **Negative demonic disproof (`¬ StepReaches` & `¬ ProcessRunsTo`) for `connect`:**
    Handling only `0` and `-EINPROGRESS` fails because the synchronous `-ECONNREFUSED` branch
    reaches `STR XZR, [X0]` and faults with `.Exception`. -/
theorem connect_demonic_negative :
    ¬ StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) connectUnsafeInit ∧
    ¬ ProcessRunsTo Program.pureMem (MtState.ofSingle connectUnsafeInit) (fun out => out.exitCode = 0#64) := by
  let osFail := connectUnsafeInit.os.setFs (connectUnsafeInit.os.fs.setFd 3#64
    (some { accMode := .rdwr, nonblock := true,
            kind := .socket (.inet .stream (.connectFailed loopbackPeer)) }))
  let s1Raw := applySyscallResult connectUnsafeInit (.retVal connectUnsafeInit.mem osFail (-ECONNREFUSED))
  let s1 := wrapSvcState connectUnsafeInit s1Raw
  have hfetch0 : Program.pureMem.fetchState connectUnsafeInit =
      some (.system false 0#16) := by decide
  have hnr : connectUnsafeInit.readReg64 .x8 = SYS_CONNECT := by decide
  have hstep1 : Step Program.pureMem connectUnsafeInit s1 := by
    refine Step.exec_svc rfl hfetch0 rfl ⟨s1Raw, connectUnsafeInit.sve, ?_, rfl, rfl, rfl⟩
    change Syscall.standard connectUnsafeInit s1Raw
    rw [standard_connect _ _ hnr]
    unfold execConnectRel AsmCore.execConnectRel
    have ha0 : (arm64Args connectUnsafeInit).a0 = 3#64 := by decide
    have ha1 : (arm64Args connectUnsafeInit).a1 = 0x20000#64 := by decide
    have ha2 : (arm64Args connectUnsafeInit).a2 = 16#64 := by decide
    have hr : (!decide ((0x20000#64 : BitVec 64).toNat + 16 ≤ arm64Abi.userVaLimit.toNat) ||
        !connectUnsafeInit.mem.allPerm (·.r) 0x20000#64 16) = false := by decide
    have hcr : (!connectUnsafeInit.mem.canRead 0x20000#64 16) = false := by decide
    have hfam : (word16OfBytesLE (connectUnsafeInit.mem.readBytes 0x20000#64 2) 0 == 0#16) = false := by decide
    have hdec : decodeSockaddrIn? (connectUnsafeInit.mem.readBytes 0x20000#64 16) = some loopbackPeer := by decide
    have hfd : connectUnsafeInit.os.fs.fds 3#64 =
        some { accMode := .rdwr, nonblock := true, kind := .socket (.inet .stream .unconnected) } := rfl
    rw [ha0, ha1, ha2]; dsimp only
    simp only [
      show (((16#64 : BitVec 64).truncate 32).toNat) = 16 by decide,
      show (((16#64 : BitVec 64).truncate 32).slt 0#32) = false by decide,
      show decide (16 > 128) = false by decide,
      show decide (16 > 0) = true by decide,
      hr, hcr,
      show ¬ (16 < 2) by decide,
      hfam,
      show ¬ (16 < 16) by decide,
      hdec,
      Bool.false_or, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    exact Or.inr (Or.inr ⟨ECONNREFUSED, by unfold IsSocketErrno; simp, rfl⟩)
  have hfetch1 : Program.pureMem.fetchState s1 =
      some (.cbz .W64 false (.gpr 0#5) 16#64) := by decide
  let s2 := execInstPure (.cbz .W64 false (.gpr 0#5) 16#64) s1
  have hfetch2 : Program.pureMem.fetchState s2 =
      some (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 115#12 false) := by decide
  let s3 := execInstPure (.addSubImm .W64 .ADDS .xzr (.gpr 0#5) 115#12 false) s2
  have hfetch3 : Program.pureMem.fetchState s3 = some (.bCond .EQ 8#64) := by decide
  let s4 := execInstPure (.bCond .EQ 8#64) s3
  have hfetch4 : Program.pureMem.fetchState s4 =
      some (.str .X64 .xzr (.Offset (.gpr 0#5) 0#64)) := by decide
  let s5 := execInstPure (.str .X64 .xzr (.Offset (.gpr 0#5) 0#64)) s4
  have hfault : s5.status ≠ .Running ∧ s5.status ≠ .Exited 0#64 := by decide
  have hbad : SimpleBadPath connectUnsafeInit :=
    .step rfl (by unfold isSimpleSingleState; rw [hfetch0, hnr]; decide) hstep1
      (.step rfl (by unfold isSimpleSingleState; rw [hfetch1]; rfl)
        (Step.exec rfl hfetch1 (by intro h; cases h) (by rw [execInst_det_of_no_mp (by decide)]; rfl))
        (.step (by decide) (by unfold isSimpleSingleState; rw [hfetch2]; rfl)
          (Step.exec (by decide) hfetch2 (by intro h; cases h) (by rw [execInst_det_of_no_mp (by decide)]; rfl))
          (.step (by decide) (by unfold isSimpleSingleState; rw [hfetch3]; rfl)
            (Step.exec (by decide) hfetch3 (by intro h; cases h) (by rw [execInst_det_of_no_mp (by decide)]; rfl))
            (.step (by decide) (by unfold isSimpleSingleState; rw [hfetch4]; rfl)
              (Step.exec (by decide) hfetch4 (by intro h; cases h) (by rw [execInst_det_of_no_mp (by decide)]; rfl))
              (.bad hfault.1 hfault.2)))))
  exact ⟨hbad.not_stepReaches, hbad.not_processRunsTo⟩

/-! ### 3d. Test D: `recvfrom` Demonic Branching (`EOF` / Short / `MSG_TRUNC` / Error) -/

private theorem perm_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm b = m.perm b := by
  by_cases h : b = a
  · subst h
    simp only [Mem.perm, Mem.write8, ↓reduceIte]
    cases m.cells b with
    | none => rfl
    | some p => cases p with | mk pv val => cases pv with | none => rfl | some pv' => rfl
  · simp only [Mem.perm, Mem.write8, h, ↓reduceIte]

private theorem metaReadable_write8_of_true (m : Memory) (a b : BitVec 64) (v : BitVec 8)
    (h : m.metaReadable b = true) : (m.write8 a v).metaReadable b = true := by
  by_cases h' : b = a
  · subst h'
    simp only [Mem.metaReadable, Mem.write8, ↓reduceIte]
    cases m.cells b with
    | none => rfl
    | some p => cases p with | mk pv val => cases pv with | none => rfl | some pv' => rfl
  · simp only [Mem.metaReadable, Mem.write8, h', ↓reduceIte]
    exact h

private theorem perm_writeBytes (m : Memory) (base a : BitVec 64) (bs : List (BitVec 8)) :
    (m.writeBytes base bs).perm a = m.perm a := by
  induction bs generalizing m base with
  | nil => rfl
  | cons b rest ih =>
    simp only [Mem.writeBytes]
    rw [ih, perm_write8]

private theorem metaReadable_writeBytes_of_true (m : Memory) (base a : BitVec 64) (bs : List (BitVec 8))
    (h : m.metaReadable a = true) : (m.writeBytes base bs).metaReadable a = true := by
  induction bs generalizing m base with
  | nil => exact h
  | cons b rest ih =>
    simp only [Mem.writeBytes]
    exact ih _ _ (metaReadable_write8_of_true m base a b h)

private theorem canRead1_wrapSvc_writeBytes (s0 : State) (base a : BitVec 64) (bs : List (BitVec 8))
    (os' : LinuxOsState) (ret : BitVec 64)
    (hr : (s0.mem.perm a).r = true) (hm : s0.mem.metaReadable a = true) :
    (wrapSvcState s0 (applySyscallResult s0 (.retVal (s0.mem.writeBytes base bs) os' ret))).mem.canRead a 1 = true := by
  have hperm : (wrapSvcState s0 (applySyscallResult s0 (.retVal (s0.mem.writeBytes base bs) os' ret))).mem.perm a =
      s0.mem.perm a := by
    by_cases hf : (s0.mem.perm a).frozen = true
    · unfold Mem.perm; simp only [wrapSvcState, hf, ↓reduceIte]
    · unfold Mem.perm; simp only [wrapSvcState, hf, Bool.false_eq_true, ↓reduceIte]
      exact perm_writeBytes s0.mem base a bs
  have hmeta : (wrapSvcState s0 (applySyscallResult s0 (.retVal (s0.mem.writeBytes base bs) os' ret))).mem.metaReadable a =
      true := by
    by_cases hf : (s0.mem.perm a).frozen = true
    · unfold Mem.metaReadable; simp only [wrapSvcState, hf, ↓reduceIte]; exact hm
    · unfold Mem.metaReadable; simp only [wrapSvcState, hf, Bool.false_eq_true, ↓reduceIte]
      exact metaReadable_writeBytes_of_true s0.mem base a bs hm
  simp only [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Bool.and_true]
  rw [hperm, hr, hmeta]
  rfl

private theorem cmp4_hi_true_of_gt {n : Nat} (hgt : 4 < n) (hle : n ≤ INT_MAX) :
    ConditionHolds .HI (AddWithCarry64 (BitVec.ofNat 64 n) (~~~(BitVec.zeroExtend 64 4#12)) true).2 = true := by
  unfold INT_MAX at hle
  unfold ConditionHolds AddWithCarry64
  simp only [Bool.and_eq_true, Bool.not_eq_true', ↓reduceIte]
  have h4 : ~~~(BitVec.zeroExtend 64 4#12) = 0xfffffffffffffffb#64 := by decide
  rw [h4]
  have husum : (1#65 + ((0xfffffffffffffffb#64 : BitVec 64).zeroExtend 65 + (BitVec.ofNat 64 n).zeroExtend 65)).toNat =
      2 ^ 64 + (n - 4) := by
    have h1 : (1#65 : BitVec 65).toNat = 1 := rfl
    have h2 : ((0xfffffffffffffffb#64 : BitVec 64).zeroExtend 65 : BitVec 65).toNat = 2 ^ 64 - 5 := by decide
    have h3 : ((BitVec.ofNat 64 n).zeroExtend 65 : BitVec 65).toNat = n := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [BitVec.toNat_add, BitVec.toNat_add, h1, h2, h3]
    omega
  constructor
  · rw [BitVec.msb_eq_decide]
    have : 2 ^ 64 ≤ (1#65 + ((0xfffffffffffffffb#64 : BitVec 64).zeroExtend 65 + (BitVec.ofNat 64 n).zeroExtend 65)).toNat := by
      omega
    simpa [decide_eq_true_eq] using this
  · rw [beq_eq_false_iff_ne]
    intro heq
    have hnat := congrArg BitVec.toNat heq
    rw [BitVec.toNat_setWidth, husum] at hnat
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    rw [h0] at hnat
    omega

/-- Safe 10-instruction `recvfrom(..., MSG_TRUNC)` program handling all 4 outcomes (`error`,
    `EOF`, `MSG_TRUNC` `> 4`, and short/normal `1..4`) before indexing `buf[ret - 1]`:
    - `0x10000`: `SVC #0` (`recvfrom(3, 0x20ffc, 4, MSG_TRUNC, 0, 0)`)
    - `0x10004`: `TBNZ X0, #63, +24` (error `< 0` -> `0x1001c`: `exit(0)`)
    - `0x10008`: `CBZ X0, +20` (`EOF = 0` -> `0x1001c`: `exit(0)`)
    - `0x1000c`: `SUBS XZR, X0, #4` (`CMP X0, #4`)
    - `0x10010`: `B.HI +12` (`MSG_TRUNC` `origLen > 4` -> `0x1001c`: skip load, `exit(0)`)
    - `0x10014`: `ADD X1, X19, X0` (`1 ≤ origLen ≤ 4` -> `X1 ∈ [0x20ffc, 0x20fff]`)
    - `0x10018`: `LDRB W1, [X1]` (safely reads last received byte!)
    - `0x1001c`: `MOVZ X0, #0`
    - `0x10020`: `MOVZ X8, #93` (`SYS_EXIT`)
    - `0x10024`: `SVC #0` (`exit(0)`) -/
private def recvfromSafeWords : List (BitVec 32) :=
  [0xd4000001#32, 0xb7f800c0#32, 0xb40000a0#32, 0xf100101f#32, 0x54000068#32,
   0x8b000261#32, 0x39400021#32, 0xd2800000#32, 0xd2800ba8#32, 0xd4000001#32]

private def recvfromSafeInit : State :=
  let m := loadRxWords 0x10000#64 recvfromSafeWords (Mem.empty.mapZero 0x20000#64 4096)
  let s0 : State := {
    pc := 0x10000#64
    mem := m
    status := .Running
    os := { physMemAvail := 65536, fs := unixDgramFs }
  }
  (((((((s0.writeReg64 .x8 SYS_RECVFROM).writeReg64 .x0 3#64).writeReg64 .x1 0x20ffc#64).writeReg64
    .x2 4#64).writeReg64 .x3 (MSG_TRUNC.zeroExtend 64)).writeReg64 .x4 0#64).writeReg64
    .x19 0x20ffb#64)

private theorem recvfromSafe_step1_elim {sRaw : State} (hrel : execRecvfromRel recvfromSafeInit sRaw) :
    (∃ origLen : Nat, ∃ outBytes : List (BitVec 8),
      (origLen ≤ INT_MAX ∧ outBytes.length = min 4 origLen) ∧
      sRaw = applySyscallResult recvfromSafeInit
        (.retVal (recvfromSafeInit.mem.writeBytes 0x20ffc#64 outBytes) recvfromSafeInit.os
          (BitVec.ofNat 64 origLen))) ∨
    (∃ e : BitVec 64, (IsSocketErrno e ∨ e = ENOTCONN) ∧
      sRaw = applySyscallResult recvfromSafeInit (.retVal recvfromSafeInit.mem recvfromSafeInit.os (-e))) := by
  unfold execRecvfromRel AsmCore.execRecvfromRel at hrel
  have ha0 : (arm64Args recvfromSafeInit).a0 = 3#64 := by decide
  have ha1 : (arm64Args recvfromSafeInit).a1 = 0x20ffc#64 := by decide
  have ha2 : (arm64Args recvfromSafeInit).a2 = 4#64 := by decide
  have ha3 : (arm64Args recvfromSafeInit).a3 = MSG_TRUNC.zeroExtend 64 := by decide
  have ha4 : (arm64Args recvfromSafeInit).a4 = 0#64 := by decide
  have hfd : recvfromSafeInit.os.fs.fds 3#64 =
      some { accMode := .rdwr, kind := .socket (.unix .dgram) } := rfl
  have hcw : (!recvfromSafeInit.mem.canWrite 0x20ffc#64 4) = false := by decide
  rw [ha0, ha1, ha2, ha3, ha4] at hrel; dsimp only at hrel
  simp only [
    show min (4#64 : BitVec 64).toNat MAX_RW_COUNT = 4 by decide,
    show (!decide ((0x20ffc#64 : BitVec 64).toNat + 4 ≤ arm64Abi.userVaLimit.toNat)) = false by decide,
    
    
    
    show (((MSG_TRUNC.zeroExtend 64).truncate 32 &&& ~~~(MSG_TRUNC ||| MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32) = false by decide,
    show (((MSG_TRUNC.zeroExtend 64).truncate 32 &&& MSG_TRUNC) != 0#32) = true by decide,
    
    show (SocketType.dgram == SocketType.dgram || SocketType.dgram == SocketType.seqpacket) = true by decide,
    show decide (4 > 0) = true by decide,
    hcw,
    show ((0#64 : BitVec 64) == 0#64) = true by decide,
    Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hrel
  rcases hrel with hok | ⟨e, hs | hnc | ⟨_, hst, _⟩, herr⟩
  · exact Or.inl hok
  · exact Or.inr ⟨e, Or.inl hs, herr⟩
  · exact Or.inr ⟨e, Or.inr hnc, herr⟩
  · cases hst

/-- **Positive demonic `StepReaches` & `ProcessRunsTo` for `recvfrom` (`MSG_TRUNC`):**
    Checking `< 0` (error), `== 0` (EOF), and `> 4` (`MSG_TRUNC`) before indexing `buf[ret - 1]`
    guarantees clean `exit(0)` across all 4 nondeterministic outcomes. -/
theorem recvfrom_demonic_positive :
    StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) recvfromSafeInit ∧
    ProcessRunsTo Program.pureMem (MtState.ofSingle recvfromSafeInit)
      (fun out => out.exitCode = 0#64 ∧ out.signal = none) := by
  have hfetch0 : Program.pureMem.fetchState recvfromSafeInit =
      some (.system false 0#16) := by decide
  have hnr0 : recvfromSafeInit.readReg64 .x8 = SYS_RECVFROM := by decide
  let s0Raw := applySyscallResult recvfromSafeInit
    (.retVal (recvfromSafeInit.mem.writeBytes 0x20ffc#64 []) recvfromSafeInit.os 0#64)
  have hstep0 : Step Program.pureMem recvfromSafeInit (wrapSvcState recvfromSafeInit s0Raw) := by
    refine Step.exec_svc rfl hfetch0 rfl ⟨s0Raw, recvfromSafeInit.sve, ?_, rfl, rfl, rfl⟩
    change Syscall.standard recvfromSafeInit _
    rw [standard_recvfrom _ _ hnr0]
    unfold execRecvfromRel AsmCore.execRecvfromRel
    have ha0 : (arm64Args recvfromSafeInit).a0 = 3#64 := by decide
    have ha1 : (arm64Args recvfromSafeInit).a1 = 0x20ffc#64 := by decide
    have ha2 : (arm64Args recvfromSafeInit).a2 = 4#64 := by decide
    have ha3 : (arm64Args recvfromSafeInit).a3 = MSG_TRUNC.zeroExtend 64 := by decide
    have ha4 : (arm64Args recvfromSafeInit).a4 = 0#64 := by decide
    have hfd : recvfromSafeInit.os.fs.fds 3#64 =
        some { accMode := .rdwr, kind := .socket (.unix .dgram) } := rfl
    have hcw : (!recvfromSafeInit.mem.canWrite 0x20ffc#64 4) = false := by decide
    rw [ha0, ha1, ha2, ha3, ha4]; dsimp only
    simp only [
      show min (4#64 : BitVec 64).toNat MAX_RW_COUNT = 4 by decide,
      show (!decide ((0x20ffc#64 : BitVec 64).toNat + 4 ≤ arm64Abi.userVaLimit.toNat)) = false by decide,
      
      
      
      show (((MSG_TRUNC.zeroExtend 64).truncate 32 &&& ~~~(MSG_TRUNC ||| MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32) = false by decide,
      show (((MSG_TRUNC.zeroExtend 64).truncate 32 &&& MSG_TRUNC) != 0#32) = true by decide,
      
      show (SocketType.dgram == SocketType.dgram || SocketType.dgram == SocketType.seqpacket) = true by decide,
      show decide (4 > 0) = true by decide,
      hcw,
      show ((0#64 : BitVec 64) == 0#64) = true by decide,
      Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact Or.inl ⟨0, [], ⟨by decide, rfl⟩, rfl⟩
  have hcodeWrap : ∀ (sRaw : State) (a : BitVec 64), (a - 0x10000#64).toNat < 40 →
      (wrapSvcState recvfromSafeInit sRaw).mem.cells a = recvfromSafeInit.mem.cells a := by
    intro sRaw a ha
    have hf : (recvfromSafeInit.mem.perm a).frozen = true :=
      loadRxWords_perm_inside 0x10000#64 recvfromSafeWords _ a ha
    simp only [wrapSvcState, hf, ↓reduceIte]
  have htail : ∀ (s : State), s.status = .Running → s.pc = 0x1001c#64 →
      (∀ a, (a - 0x1001c#64).toNat < 12 → s.mem.cells a = recvfromSafeInit.mem.cells a) →
      s.icache = (fun _ => .synced) →
      s.sve.pendingMovprfx = none →
      SimpleStepReaches (fun sf => sf.status = .Exited 0#64) s := by
    intro s hrun hpc hc hic hmp
    exact movz_x0_exit_tail_reaches s recvfromSafeInit.mem 0x1001c#64 0#16 0xd2800000#32
      hrun hpc (by decide) (by decide) hc hic
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hmp
  have hreach : SimpleStepReaches (fun sf => sf.status = .Exited 0#64) recvfromSafeInit := by
    refine SimpleStepReaches.step rfl
      (by unfold isSimpleSingleState; rw [hfetch0, hnr0]; decide)
      ⟨_, hstep0⟩ ?_
    intro s1 hs1
    rcases step_svc_only hs1 hfetch0 rfl with ⟨sRaw, sve1, hrel, _, hmp1, rfl⟩
    change Syscall.standard recvfromSafeInit sRaw at hrel
    rw [standard_recvfrom _ _ hnr0] at hrel
    rcases recvfromSafe_step1_elim hrel with ⟨origLen, outBytes, ⟨hleMax, _⟩, rfl⟩ | ⟨e, he, rfl⟩
    · let s1 := { wrapSvcState recvfromSafeInit
        (applySyscallResult recvfromSafeInit
          (.retVal (recvfromSafeInit.mem.writeBytes 0x20ffc#64 outBytes) recvfromSafeInit.os
            (BitVec.ofNat 64 origLen))) with sve := sve1 }
      have hs1_run : s1.status = .Running := rfl
      have hs1_pc : s1.pc = 0x10004#64 := rfl
      have hs1_x0 : s1.readReg64 (.gpr 0#5) = BitVec.ofNat 64 origLen := by
        simp [s1, wrapSvcState, AsmCore.SyscallResult.retVal,
          CpuState.readReg64, RegFile.read, RegFile.write]
      have hs1_x19 : s1.readReg64 (.gpr 19#5) = 0x20ffb#64 := by
        simp [s1, wrapSvcState, AsmCore.SyscallResult.retVal,
          CpuState.readReg64, RegFile.read, RegFile.write, recvfromSafeInit, CpuState.writeReg64]
      have hs1_ic : s1.icache = fun _ => .synced := icache_synced_wrap _ _
      have hfetch1 : Program.pureMem.fetchState s1 =
          some (.tbz .W64 true (.gpr 0#5) 63 24#64) :=
        fetchMem_of_code_eq s1 recvfromSafeInit.mem 0x10004#64 0xb7f800c0#32 _ hs1_pc
          (fun a ha => hcodeWrap _ a (by bv_omega)) (by decide) (by decide) (by decide) (hic := hs1_ic)
      apply stepReaches_exec hs1_run hfetch1 (by intro h; cases h) (execInst_det_of_no_mp hmp1)
      let s2 := execInstPure (.tbz .W64 true (.gpr 0#5) 63 24#64) s1
      have hbit63 : (BitVec.ofNat 64 origLen).getLsbD 63 = false := by
        have hlt : (BitVec.ofNat 64 origLen).toNat < 2 ^ 63 := by
          unfold INT_MAX at hleMax
          rw [BitVec.toNat_ofNat]; omega
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow hlt
      have hs2_eq : s2 = s1.advancePC := by
        simp only [s2, execInstPure, hs1_x0, hbit63]
        rfl
      have hs2_run : s2.status = .Running := by rw [hs2_eq]; rfl
      have hs2_pc : s2.pc = 0x10008#64 := by rw [hs2_eq]; rfl
      have hs2_mp : s2.sve.pendingMovprfx = none := by rw [hs2_eq]; exact hmp1
      have hs2_x0 : s2.readReg64 (.gpr 0#5) = BitVec.ofNat 64 origLen := by rw [hs2_eq]; exact hs1_x0
      have hfetch2 : Program.pureMem.fetchState s2 =
          some (.cbz .W64 false (.gpr 0#5) 20#64) :=
        fetchMem_of_code_eq s2 recvfromSafeInit.mem 0x10008#64 0xb40000a0#32 _ hs2_pc
          (fun a ha => by rw [hs2_eq]; exact hcodeWrap _ a (by bv_omega)) (by decide) (by decide) (by decide)
          (hic := by rw [hs2_eq]; exact hs1_ic)
      apply stepReaches_exec hs2_run hfetch2 (by intro h; cases h) (execInst_det_of_no_mp hs2_mp)
      let s3 := execInstPure (.cbz .W64 false (.gpr 0#5) 20#64) s2
      by_cases h0 : origLen = 0
      · subst h0
        have hs3_eq : s3 = s2.setPC (s2.pc + 20#64) := by
          simp [s3, execInstPure, CpuState.readReg, hs2_x0]
        apply htail s3
        · rw [hs3_eq]; exact hs2_run
        · rw [hs3_eq]; simp [CpuState.setPC, hs2_pc]
        · intro a ha; rw [hs3_eq, CpuState.setPC, hs2_eq]; exact hcodeWrap _ a (by bv_omega)
        · rw [hs3_eq, hs2_eq]; exact hs1_ic
        · rw [hs3_eq]; exact hs2_mp
      · have hne0 : (BitVec.ofNat 64 origLen == 0#64) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          have hn := congrArg BitVec.toNat heq
          unfold INT_MAX at hleMax
          simp [BitVec.toNat_ofNat] at hn
          omega
        have hs3_eq : s3 = s2.advancePC := by
          simp only [s3, execInstPure, CpuState.readReg, hs2_x0, hne0]
          rfl
        have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
        have hs3_pc : s3.pc = 0x1000c#64 := by rw [hs3_eq]; simp [CpuState.advancePC, hs2_pc]
        have hs3_mp : s3.sve.pendingMovprfx = none := by rw [hs3_eq]; exact hs2_mp
        have hs3_x0 : s3.readReg64 (.gpr 0#5) = BitVec.ofNat 64 origLen := by rw [hs3_eq]; exact hs2_x0
        have hfetch3 : Program.pureMem.fetchState s3 =
            some (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 4#12 false) :=
          fetchMem_of_code_eq s3 recvfromSafeInit.mem 0x1000c#64 0xf100101f#32 _ hs3_pc
            (fun a ha => by rw [hs3_eq, hs2_eq]; exact hcodeWrap _ a (by bv_omega))
            (by decide) (by decide) (by decide) (hic := by rw [hs3_eq, hs2_eq]; exact hs1_ic)
        apply stepReaches_exec hs3_run hfetch3 (by intro h; cases h) (execInst_det_of_no_mp hs3_mp)
        let s4 := execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 4#12 false) s3
        have ⟨hs4_run', hs4_pc', hs4_mem', hs4_ic', hs4_ps, hs4_sve, hs4_regs⟩ :=
          execAddSubImm_subs_xzr s3 4#12 (BitVec.ofNat 64 origLen) hs3_x0
        have hs4_run : s4.status = .Running := hs4_run'.trans hs3_run
        have hs4_pc : s4.pc = 0x10010#64 := by rw [hs4_pc', hs3_pc]; decide
        have hs4_mem : s4.mem = s1.mem := by rw [hs4_mem', hs3_eq, hs2_eq]; rfl
        have hs4_ic : s4.icache = fun _ => .synced := hs4_ic'.trans (by rw [hs3_eq, hs2_eq]; exact hs1_ic)
        have hs4_mp : s4.sve.pendingMovprfx = none := by rw [hs4_sve]; exact hs3_mp
        have hfetch4 : Program.pureMem.fetchState s4 = some (.bCond .HI 12#64) :=
          fetchMem_of_code_eq s4 recvfromSafeInit.mem 0x10010#64 0x54000068#32 _ hs4_pc
            (fun a ha => by rw [hs4_mem]; exact hcodeWrap _ a (by bv_omega))
            (by decide) (by decide) (by decide) (hic := hs4_ic)
        apply stepReaches_exec hs4_run hfetch4 (by intro h; cases h) (execInst_det_of_no_mp hs4_mp)
        let s5 := execInstPure (.bCond .HI 12#64) s4
        by_cases hgt4 : 4 < origLen
        · have hcond : ConditionHolds .HI s4.pstate = true := by
            rw [hs4_ps]; exact cmp4_hi_true_of_gt hgt4 hleMax
          have hs5_eq : s5 = s4.setPC (s4.pc + 12#64) := by
            simp only [s5, execInstPure, hcond, ↓reduceIte]
          apply htail s5
          · rw [hs5_eq]; exact hs4_run
          · rw [hs5_eq]; simp [CpuState.setPC, hs4_pc]
          · intro a ha; rw [hs5_eq, CpuState.setPC, hs4_mem]; exact hcodeWrap _ a (by bv_omega)
          · rw [hs5_eq]; exact hs4_ic
          · rw [hs5_eq]; exact hs4_mp
        · have hsmall : origLen = 1 ∨ origLen = 2 ∨ origLen = 3 ∨ origLen = 4 := by omega
          have hcond : ConditionHolds .HI s4.pstate = false := by
            rw [hs4_ps]; rcases hsmall with rfl | rfl | rfl | rfl <;> decide
          have hs5_eq : s5 = s4.advancePC := by
            simp only [s5, execInstPure, hcond, Bool.false_eq_true, ↓reduceIte]
          have hs5_run : s5.status = .Running := by
            rw [hs5_eq]; simp only [CpuState.advancePC]; exact hs4_run
          have hs5_pc : s5.pc = 0x10014#64 := by rw [hs5_eq]; simp [CpuState.advancePC, hs4_pc]
          have hs5_mem : s5.mem = s1.mem := by
            rw [hs5_eq]; simp only [CpuState.advancePC]; exact hs4_mem
          have hs5_mp : s5.sve.pendingMovprfx = none := by
            rw [hs5_eq]; simp only [CpuState.advancePC]; exact hs4_mp
          have hs5_ic : s5.icache = fun _ => .synced := by
            rw [hs5_eq]; simp only [CpuState.advancePC]; exact hs4_ic
          have hfetch5 : Program.pureMem.fetchState s5 =
              some (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 19#5) (.gpr 0#5) .LSL 0) :=
            fetchMem_of_code_eq s5 recvfromSafeInit.mem 0x10014#64 0x8b000261#32 _ hs5_pc
              (fun a ha => by rw [hs5_mem]; exact hcodeWrap _ a (by bv_omega))
              (by decide) (by decide) (by decide) (hic := hs5_ic)
          apply stepReaches_exec hs5_run hfetch5 (by intro h; cases h) (execInst_det_of_no_mp hs5_mp)
          let s6 := execInstPure (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 19#5) (.gpr 0#5) .LSL 0) s5
          have hs5_x0 : s5.readReg64 (.gpr 0#5) = BitVec.ofNat 64 origLen := by
            rw [hs5_eq]; simp only [CpuState.advancePC, CpuState.readReg64]
            exact (hs4_regs (.gpr 0#5)).trans hs3_x0
          have hs5_x19 : s5.readReg64 (.gpr 19#5) = 0x20ffb#64 := by
            rw [hs5_eq]; simp only [CpuState.advancePC, CpuState.readReg64]
            exact (hs4_regs (.gpr 19#5)).trans (by rw [hs3_eq, hs2_eq]; exact hs1_x19)
          have hsum_val : (evalAddSub .W64 .ADD 0x20ffb#64 (shiftVal .W64 (BitVec.ofNat 64 origLen) .LSL 0)).1 =
              0x20ffb#64 + BitVec.ofNat 64 origLen := by
            rcases hsmall with rfl | rfl | rfl | rfl <;> decide
          have hs6_eq : s6 = (s5.writeReg64 (.gpr 1#5) (0x20ffb#64 + BitVec.ofNat 64 origLen)).advancePC := by
            simp only [s6, execInstPure, execAddSubShift, CpuState.readReg, hs5_x19, hs5_x0, hsum_val,
              CpuState.writeReg]
            rfl
          have hs6_run : s6.status = .Running := by
            rw [hs6_eq]; simp only [CpuState.advancePC, CpuState.writeReg64]; exact hs5_run
          have hs6_pc : s6.pc = 0x10018#64 := by rw [hs6_eq]; simp [CpuState.advancePC, CpuState.writeReg64, hs5_pc]
          have hs6_mem : s6.mem = s1.mem := by
            rw [hs6_eq]; simp only [CpuState.advancePC, CpuState.writeReg64]; exact hs5_mem
          have hs6_mp : s6.sve.pendingMovprfx = none := by
            rw [hs6_eq]; simp only [CpuState.advancePC, CpuState.writeReg64]; exact hs5_mp
          have hs6_ic : s6.icache = fun _ => .synced := by
            rw [hs6_eq]; simp only [CpuState.advancePC, CpuState.writeReg64]; exact hs5_ic
          have hs6_x1 : s6.readReg64 (.gpr 1#5) = 0x20ffb#64 + BitVec.ofNat 64 origLen := by
            rw [hs6_eq]; simp [CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
          have hfetch6 : Program.pureMem.fetchState s6 =
              some (.ldr .W32 .B8 false (.gpr 1#5) (.Offset (.gpr 1#5) 0#64)) :=
            fetchMem_of_code_eq s6 recvfromSafeInit.mem 0x10018#64 0x39400021#32 _ hs6_pc
              (fun a ha => by rw [hs6_mem]; exact hcodeWrap _ a (by bv_omega))
              (by decide) (by decide) (by decide) (hic := hs6_ic)
          apply stepReaches_exec hs6_run hfetch6 (by intro h; cases h) (execInst_det_of_no_mp hs6_mp)
          let s7 := execInstPure (.ldr .W32 .B8 false (.gpr 1#5) (.Offset (.gpr 1#5) 0#64)) s6
          have hcanRead : s6.mem.canRead (0x20ffb#64 + BitVec.ofNat 64 origLen) 1 = true := by
            rw [hs6_mem]
            apply canRead1_wrapSvc_writeBytes recvfromSafeInit 0x20ffc#64 _ outBytes _ _
            · rcases hsmall with rfl | rfl | rfl | rfl <;> decide
            · rcases hsmall with rfl | rfl | rfl | rfl <;> decide
          have hs6_untag : s6.untagDataAddr (0x20ffb#64 + BitVec.ofNat 64 origLen) =
              0x20ffb#64 + BitVec.ofNat 64 origLen := by
            have hmask : ∀ n : Nat, n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 →
                ∀ b : Bool, (if (b && !(0x20ffb#64 + BitVec.ofNat 64 n).getLsbD 55) then
                  (0x20ffb#64 + BitVec.ofNat 64 n) &&& 0x00ffffffffffffff#64
                else 0x20ffb#64 + BitVec.ofNat 64 n) = 0x20ffb#64 + BitVec.ofNat 64 n := by
              rintro n (rfl | rfl | rfl | rfl) (_ | _) <;> decide
            exact hmask origLen hsmall s6.tbi0
          have hs7_eq : s7 = (s6.writeReg .W32 (.gpr 1#5)
              (s6.mem.readSized .B8 false (0x20ffb#64 + BitVec.ofNat 64 origLen))).advancePC := by
            simp only [s7, execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned,
              evalAddrMode, hs6_x1, BitVec.add_zero, hs6_untag, MemWidth.bytes, hcanRead]
            rfl
          apply htail s7
          · rw [hs7_eq]; simp only [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64]; exact hs6_run
          · rw [hs7_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hs6_pc]
          · intro a ha
            rw [hs7_eq]; simp only [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64]
            rw [hs6_mem]; exact hcodeWrap _ a (by bv_omega)
          · rw [hs7_eq]; simp only [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64]
            exact hs6_ic
          · rw [hs7_eq]; simp only [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64]
            exact hs6_mp
    · let s1 := { wrapSvcState recvfromSafeInit
        (applySyscallResult recvfromSafeInit (.retVal recvfromSafeInit.mem recvfromSafeInit.os (-e))) with
        sve := sve1 }
      have hs1_run : s1.status = .Running := rfl
      have hs1_pc : s1.pc = 0x10004#64 := rfl
      have hs1_x0 : s1.readReg64 (.gpr 0#5) = -e := by
        simp [s1, wrapSvcState, AsmCore.SyscallResult.retVal,
          CpuState.readReg64, RegFile.read, RegFile.write]
      have hs1_ic : s1.icache = fun _ => .synced := icache_synced_wrap _ _
      have hfetch1 : Program.pureMem.fetchState s1 =
          some (.tbz .W64 true (.gpr 0#5) 63 24#64) :=
        fetchMem_of_code_eq s1 recvfromSafeInit.mem 0x10004#64 0xb7f800c0#32 _ hs1_pc
          (fun a ha => hcodeWrap _ a (by bv_omega)) (by decide) (by decide) (by decide) (hic := hs1_ic)
      apply stepReaches_exec hs1_run hfetch1 (by intro h; cases h) (execInst_det_of_no_mp hmp1)
      let s2 := execInstPure (.tbz .W64 true (.gpr 0#5) 63 24#64) s1
      have hbounds : 1 ≤ e.toNat ∧ e.toNat ≤ MAX_ERRNO.toNat := by
        rcases he with hs | rfl
        · exact isSocketErrno_bounds hs
        · decide
      have hbit63 : (-e).getLsbD 63 = true := neg_errno_msb hbounds.1 hbounds.2
      have hs2_eq : s2 = s1.setPC (s1.pc + 24#64) := by
        simp [s2, execInstPure, hs1_x0, hbit63]
      apply htail s2
      · rw [hs2_eq]; rfl
      · rw [hs2_eq]; rfl
      · intro a ha; rw [hs2_eq]; exact hcodeWrap _ a (by bv_omega)
      · rw [hs2_eq]; exact hs1_ic
      · rw [hs2_eq]; exact hmp1
  exact ⟨hreach.toStepReaches, processRunsTo_of_simpleStepReaches_exit0 hreach⟩

/-- Unsafe 8-instruction `recvfrom(..., MSG_TRUNC)` program that checks error (`< 0`) and EOF
    (`== 0`) but omits the `MSG_TRUNC` (`> len`) check, faulting on unmapped `0x21000` when
    `origLen = 5`. -/
private def recvfromUnsafeWords : List (BitVec 32) :=
  [0xd4000001#32, 0xb7f80080#32, 0xb4000060#32, 0x8b000261#32,
   0x39400021#32, 0xd2800000#32, 0xd2800ba8#32, 0xd4000001#32]

private def recvfromUnsafeInit : State :=
  let m := loadRxWords 0x10000#64 recvfromUnsafeWords (Mem.empty.mapZero 0x20000#64 4096)
  let s0 : State := {
    pc := 0x10000#64
    mem := m
    status := .Running
    os := { physMemAvail := 65536, fs := unixDgramFs }
  }
  (((((((s0.writeReg64 .x8 SYS_RECVFROM).writeReg64 .x0 3#64).writeReg64 .x1 0x20ffc#64).writeReg64
    .x2 4#64).writeReg64 .x3 (MSG_TRUNC.zeroExtend 64)).writeReg64 .x4 0#64).writeReg64
    .x19 0x20ffb#64)

/-- **Negative demonic disproof (`¬ StepReaches` & `¬ ProcessRunsTo`) for `recvfrom`:**
    Omitting the `MSG_TRUNC` check causes `LDRB W1, [X19 + X0]` to fault at unmapped `0x21000`
    on the valid `origLen = 5` truncated-datagram branch. -/
theorem recvfrom_demonic_negative :
    ¬ StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) recvfromUnsafeInit ∧
    ¬ ProcessRunsTo Program.pureMem (MtState.ofSingle recvfromUnsafeInit) (fun out => out.exitCode = 0#64) := by
  let s1Raw := applySyscallResult recvfromUnsafeInit
    (.retVal (recvfromUnsafeInit.mem.writeBytes 0x20ffc#64 [1#8, 2#8, 3#8, 4#8]) recvfromUnsafeInit.os 5#64)
  let s1 := wrapSvcState recvfromUnsafeInit s1Raw
  have hfetch0 : Program.pureMem.fetchState recvfromUnsafeInit =
      some (.system false 0#16) := by decide
  have hnr : recvfromUnsafeInit.readReg64 .x8 = SYS_RECVFROM := by decide
  have hstep1 : Step Program.pureMem recvfromUnsafeInit s1 := by
    refine Step.exec_svc rfl hfetch0 rfl ⟨s1Raw, recvfromUnsafeInit.sve, ?_, rfl, rfl, rfl⟩
    change Syscall.standard recvfromUnsafeInit s1Raw
    rw [standard_recvfrom _ _ hnr]
    unfold execRecvfromRel AsmCore.execRecvfromRel
    have ha0 : (arm64Args recvfromUnsafeInit).a0 = 3#64 := by decide
    have ha1 : (arm64Args recvfromUnsafeInit).a1 = 0x20ffc#64 := by decide
    have ha2 : (arm64Args recvfromUnsafeInit).a2 = 4#64 := by decide
    have ha3 : (arm64Args recvfromUnsafeInit).a3 = MSG_TRUNC.zeroExtend 64 := by decide
    have ha4 : (arm64Args recvfromUnsafeInit).a4 = 0#64 := by decide
    have hfd : recvfromUnsafeInit.os.fs.fds 3#64 =
        some { accMode := .rdwr, kind := .socket (.unix .dgram) } := rfl
    have hcw : (!recvfromUnsafeInit.mem.canWrite 0x20ffc#64 4) = false := by decide
    rw [ha0, ha1, ha2, ha3, ha4]; dsimp only
    simp only [
      show min (4#64 : BitVec 64).toNat MAX_RW_COUNT = 4 by decide,
      show (!decide ((0x20ffc#64 : BitVec 64).toNat + 4 ≤ arm64Abi.userVaLimit.toNat)) = false by decide,
      show (((MSG_TRUNC.zeroExtend 64).truncate 32 &&& ~~~(MSG_TRUNC ||| MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32) = false by decide,
      show (((MSG_TRUNC.zeroExtend 64).truncate 32 &&& MSG_TRUNC) != 0#32) = true by decide,
      show (SocketType.dgram == SocketType.dgram || SocketType.dgram == SocketType.seqpacket) = true by decide,
      show decide (4 > 0) = true by decide,
      hcw,
      show ((0#64 : BitVec 64) == 0#64) = true by decide,
      Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact Or.inl ⟨5, [1#8, 2#8, 3#8, 4#8], ⟨by decide, rfl⟩, rfl⟩
  have hfetch1 : Program.pureMem.fetchState s1 =
      some (.tbz .W64 true (.gpr 0#5) 63 16#64) := by decide
  let s2 := execInstPure (.tbz .W64 true (.gpr 0#5) 63 16#64) s1
  have hfetch2 : Program.pureMem.fetchState s2 =
      some (.cbz .W64 false (.gpr 0#5) 12#64) := by decide
  let s3 := execInstPure (.cbz .W64 false (.gpr 0#5) 12#64) s2
  have hfetch3 : Program.pureMem.fetchState s3 =
      some (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 19#5) (.gpr 0#5) .LSL 0) := by decide
  let s4 := execInstPure (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 19#5) (.gpr 0#5) .LSL 0) s3
  have hfetch4 : Program.pureMem.fetchState s4 =
      some (.ldr .W32 .B8 false (.gpr 1#5) (.Offset (.gpr 1#5) 0#64)) := by decide
  let s5 := execInstPure (.ldr .W32 .B8 false (.gpr 1#5) (.Offset (.gpr 1#5) 0#64)) s4
  have hfault : s5.status ≠ .Running ∧ s5.status ≠ .Exited 0#64 := by decide
  have hbad : SimpleBadPath recvfromUnsafeInit :=
    .step rfl (by unfold isSimpleSingleState; rw [hfetch0, hnr]; decide) hstep1
      (.step rfl (by unfold isSimpleSingleState; rw [hfetch1]; rfl)
        (Step.exec rfl hfetch1 (by intro h; cases h) (by rw [execInst_det_of_no_mp (by decide)]; rfl))
        (.step (by decide) (by unfold isSimpleSingleState; rw [hfetch2]; rfl)
          (Step.exec (by decide) hfetch2 (by intro h; cases h) (by rw [execInst_det_of_no_mp (by decide)]; rfl))
          (.step (by decide) (by unfold isSimpleSingleState; rw [hfetch3]; rfl)
            (Step.exec (by decide) hfetch3 (by intro h; cases h) (by rw [execInst_det_of_no_mp (by decide)]; rfl))
            (.step (by decide) (by unfold isSimpleSingleState; rw [hfetch4]; rfl)
              (Step.exec (by decide) hfetch4 (by intro h; cases h) (by rw [execInst_det_of_no_mp (by decide)]; rfl))
              (.bad hfault.1 hfault.2)))))
  exact ⟨hbad.not_stepReaches, hbad.not_processRunsTo⟩

/-! ### 3e. Test E: `ppoll` Live Pollable Socket Demonic Branching (`0` / Ready / `-EINTR`) -/

private theorem perm_write16 (m : Memory) (addr a : BitVec 64) (v : BitVec 16) :
    (m.write16 addr v).perm a = m.perm a := by
  unfold Mem.write16
  rw [perm_write8, perm_write8]

private theorem metaReadable_write16_of_true (m : Memory) (addr a : BitVec 64) (v : BitVec 16)
    (h : m.metaReadable a = true) : (m.write16 addr v).metaReadable a = true := by
  unfold Mem.write16
  exact metaReadable_write8_of_true _ _ _ _ (metaReadable_write8_of_true _ _ _ _ h)

private theorem canRead2_wrapSvc_write16 (s0 : State) (waddr a : BitVec 64) (v : BitVec 16)
    (os' : LinuxOsState) (ret : BitVec 64)
    (hr0 : (s0.mem.perm a).r = true) (hr1 : (s0.mem.perm (a + 1#64)).r = true)
    (hm0 : s0.mem.metaReadable a = true) (hm1 : s0.mem.metaReadable (a + 1#64) = true) :
    (wrapSvcState s0 (applySyscallResult s0 (.retVal (s0.mem.write16 waddr v) os' ret))).mem.canRead a 2 = true := by
  have hperm : ∀ b, (wrapSvcState s0 (applySyscallResult s0 (.retVal (s0.mem.write16 waddr v) os' ret))).mem.perm b =
      s0.mem.perm b := by
    intro b
    by_cases hf : (s0.mem.perm b).frozen = true
    · unfold Mem.perm; simp only [wrapSvcState, hf, ↓reduceIte]
    · unfold Mem.perm; simp only [wrapSvcState, hf, Bool.false_eq_true, ↓reduceIte]
      exact perm_write16 s0.mem waddr b v
  have hmeta : ∀ b, s0.mem.metaReadable b = true →
      (wrapSvcState s0 (applySyscallResult s0 (.retVal (s0.mem.write16 waddr v) os' ret))).mem.metaReadable b = true := by
    intro b hb
    by_cases hf : (s0.mem.perm b).frozen = true
    · unfold Mem.metaReadable; simp only [wrapSvcState, hf, ↓reduceIte]; exact hb
    · unfold Mem.metaReadable; simp only [wrapSvcState, hf, Bool.false_eq_true, ↓reduceIte]
      exact metaReadable_write16_of_true s0.mem waddr b v hb
  simp only [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Bool.and_true]
  rw [hperm a, hperm (a + 1#64), hr0, hr1, hmeta a hm0, hmeta (a + 1#64) hm1]
  rfl

private theorem canRead2_wrapSvc_write16_writeBytes (s0 : State) (waddr base a : BitVec 64)
    (v : BitVec 16) (bs : List (BitVec 8)) (os' : LinuxOsState) (ret : BitVec 64)
    (hr0 : (s0.mem.perm a).r = true) (hr1 : (s0.mem.perm (a + 1#64)).r = true)
    (hm0 : s0.mem.metaReadable a = true) (hm1 : s0.mem.metaReadable (a + 1#64) = true) :
    (wrapSvcState s0 (applySyscallResult s0
      (.retVal ((s0.mem.write16 waddr v).writeBytes base bs) os' ret))).mem.canRead a 2 = true := by
  have hperm : ∀ b, (wrapSvcState s0 (applySyscallResult s0
      (.retVal ((s0.mem.write16 waddr v).writeBytes base bs) os' ret))).mem.perm b = s0.mem.perm b := by
    intro b
    by_cases hf : (s0.mem.perm b).frozen = true
    · unfold Mem.perm; simp only [wrapSvcState, hf, ↓reduceIte]
    · unfold Mem.perm; simp only [wrapSvcState, hf, Bool.false_eq_true, ↓reduceIte]
      exact (perm_writeBytes (s0.mem.write16 waddr v) base b bs).trans (perm_write16 s0.mem waddr b v)
  have hmeta : ∀ b, s0.mem.metaReadable b = true →
      (wrapSvcState s0 (applySyscallResult s0
        (.retVal ((s0.mem.write16 waddr v).writeBytes base bs) os' ret))).mem.metaReadable b = true := by
    intro b hb
    by_cases hf : (s0.mem.perm b).frozen = true
    · unfold Mem.metaReadable; simp only [wrapSvcState, hf, ↓reduceIte]; exact hb
    · unfold Mem.metaReadable; simp only [wrapSvcState, hf, Bool.false_eq_true, ↓reduceIte]
      exact metaReadable_writeBytes_of_true _ _ _ _ (metaReadable_write16_of_true s0.mem waddr b v hb)
  simp only [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Bool.and_true]
  rw [hperm a, hperm (a + 1#64), hr0, hr1, hmeta a hm0, hmeta (a + 1#64) hm1]
  rfl

private def ppollLivePosMem : Memory :=
  loadRwBytes 0x20100#64 (leBytes64 1#64 ++ leBytes64 0#64) pollSockMem

private def ValidRemTsp (tvSec tvNsec remSec remNsec : BitVec 64) : Prop :=
  (!remSec.slt 0#64) = true ∧ (!remNsec.slt 0#64) = true ∧
  remNsec.toNat < NSEC_PER_SEC ∧
  (remSec.slt tvSec = true ∨ (remSec = tvSec ∧ (!tvNsec.slt remNsec) = true))

private theorem execPpollRel_pos_sock_iff (s sRaw : State)
    (ha0 : s.readReg64 .x0 = 0x20000#64)
    (ha1 : s.readReg64 .x1 = 1#64)
    (ha2 : s.readReg64 .x2 = 0x20100#64)
    (ha3 : s.readReg64 .x3 = 0#64)
    (ha4 : s.readReg64 .x4 = 8#64)
    (htsp : readTimespec s.mem 0x20100#64 = .ok (1#64, 0#64))
    (htw : (!s.mem.canWrite 0x20100#64 16) = false)
    (hur : (!decide ((0x20000#64 : BitVec 64).toNat + 1 * 8 ≤ 2 ^ 64) ||
      !s.mem.allPerm (·.r) 0x20000#64 (1 * 8)) = false)
    (hucr : (!s.mem.canRead 0x20000#64 (1 * 8)) = false)
    (hrw : (!allPpollReventsWritable s.mem 0x20000#64 1) = false)
    (hfd : s.mem.read32 0x20000#64 = 3#32)
    (hev : s.mem.read16 (0x20000#64 + 4#64) = POLLIN)
    (hfs : s.os.fs.fds 3#64 = some { accMode := .rdwr, kind := .socket (.unix .stream) }) :
    execPpollRel s sRaw ↔
      (∃ remSec remNsec : BitVec 64, ValidRemTsp 1#64 0#64 remSec remNsec ∧
        sRaw = applySyscallResult s (.retVal
          ((s.mem.write16 (0x20000#64 + 6#64) 0#16).writeBytes 0x20100#64
            (leBytes64 remSec ++ leBytes64 remNsec)) s.os (-EINTR))) ∨
      (∃ rev : BitVec 16,
        (rev &&& ~~~((POLLIN &&& (POLLIN ||| POLLOUT)) ||| POLLERR ||| POLLHUP)) = 0#16 ∧
        ∃ remSec remNsec : BitVec 64, ValidRemTsp 1#64 0#64 remSec remNsec ∧
          sRaw = applySyscallResult s (.retVal
            ((s.mem.write16 (0x20000#64 + 6#64) rev).writeBytes 0x20100#64
              (leBytes64 remSec ++ leBytes64 remNsec)) s.os
            (if rev != 0#16 then 1#64 else 0#64))) := by
  unfold execPpollRel AsmCore.execPpollRel
  dsimp only [arm64Args, arm64Abi]
  rw [ha0, ha1, ha2, ha3, ha4]
  simp (config := { zeta := false }) only [
    show ((0x20100#64 : BitVec 64) == 0#64) = false by decide,
    htsp,
    show ((1#64 : BitVec 64).slt 0#64 || (0#64 : BitVec 64).slt 0#64 ||
      !decide ((0#64 : BitVec 64).toNat < NSEC_PER_SEC)) = false by decide,
    show ((1#64 : BitVec 64) == 0#64 && (0#64 : BitVec 64) == 0#64) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  simp only [
    show ((0#64 : BitVec 64) != 0#64) = false by decide,
    show (((1#64 : BitVec 64).truncate 32).toNat) = 1 by decide,
    show ¬ (1 > FsState.maxOpenFds) by decide,
    show ((1 : Nat) == 0) = false by decide,
    htw, hur, hucr, hrw,
    show List.range 1 = [0] from rfl,
    List.all_cons, List.all_nil, List.any_cons, List.any_nil,
    show (0x20000#64 + BitVec.ofNat 64 (0 * 8)) = 0x20000#64 by decide,
    hfd, hev,
    show ((3#32 : BitVec 32).slt 0#32) = false by decide,
    show ((3#32 : BitVec 32).zeroExtend 64) = 3#64 by decide,
    hfs,
    show SocketDesc.isPollable (.unix .stream) = true by decide,
    show ((POLLIN &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16) = true by decide,
    Bool.false_and, Bool.and_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  have hrep : List.replicate 1 (0#16 : BitVec 16) = [0#16] := rfl
  rw [hrep]
  constructor
  · rintro (⟨remSec, remNsec, h1, h2, h3, h4, heintr⟩ | ⟨revs, hlen, hvalid, remSec, remNsec, h1, h2, h3, h4, heq⟩)
    · exact Or.inl ⟨remSec, remNsec, ⟨h1, h2, h3, h4⟩, heintr⟩
    · rcases revs with _ | ⟨rev, _ | _⟩ <;> simp at hlen
      unfold ValidPollRevents at hvalid
      simp only [hfd, hev, show ((3#32 : BitVec 32).slt 0#32) = false by decide,
        show ((3#32 : BitVec 32).zeroExtend 64) = 3#64 by decide, hfs,
        Bool.false_eq_true, ↓reduceIte] at hvalid
      refine Or.inr ⟨rev, hvalid.1.2, remSec, remNsec, ⟨h1, h2, h3, h4⟩, ?_⟩
      by_cases hnz : (rev != 0#16) = true
      · simp only [hnz, List.countP_cons, List.countP_nil, ↓reduceIte] at heq ⊢
        exact heq
      · simp only [hnz, List.countP_cons, List.countP_nil, Bool.false_eq_true, ↓reduceIte] at heq ⊢
        exact heq
  · rintro (⟨remSec, remNsec, ⟨h1, h2, h3, h4⟩, heintr⟩ | ⟨rev, hmask, remSec, remNsec, ⟨h1, h2, h3, h4⟩, heq⟩)
    · exact Or.inl ⟨remSec, remNsec, h1, h2, h3, h4, heintr⟩
    · refine Or.inr ⟨[rev], rfl, ?_, remSec, remNsec, h1, h2, h3, h4, ?_⟩
      · unfold ValidPollRevents
        simp only [hfd, hev, show ((3#32 : BitVec 32).slt 0#32) = false by decide,
          show ((3#32 : BitVec 32).zeroExtend 64) = 3#64 by decide, hfs,
          Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨rfl, hmask⟩, trivial⟩
      · by_cases hnz : (rev != 0#16) = true
        · simp only [hnz, List.countP_cons, List.countP_nil, ↓reduceIte] at heq ⊢
          exact heq
        · simp only [hnz, List.countP_cons, List.countP_nil, Bool.false_eq_true, ↓reduceIte] at heq ⊢
          exact heq

/-- Safe 7-instruction `ppoll` program over a live pollable socket with positive timeout
    explicitly handling all 3 outcomes (`-EINTR`, timeout `0`, and ready `1` reading `revents`):
    - `0x10000`: `SVC #0` (`ppoll(0x20000, 1, 0x20100, 0, 8)`)
    - `0x10004`: `TBNZ X0, #63, +12` (`-EINTR` -> `0x10010`: `exit(0)`)
    - `0x10008`: `CBZ X0, +8` (timeout `0` -> `0x10010`: `exit(0)`)
    - `0x1000c`: `LDRH W1, [X19, #6]` (ready `1`: reads `ufds[0].revents`)
    - `0x10010`: `MOVZ X0, #0`
    - `0x10014`: `MOVZ X8, #93` (`SYS_EXIT`)
    - `0x10018`: `SVC #0` (`exit(0)`) -/
private def ppollSafeWords : List (BitVec 32) :=
  [0xd4000001#32, 0xb7f80060#32, 0xb4000040#32, 0x79400e61#32,
   0xd2800000#32, 0xd2800ba8#32, 0xd4000001#32]

private def ppollSafeInit : State :=
  let m := loadRxWords 0x10000#64 ppollSafeWords ppollLivePosMem
  let s0 : State := {
    pc := 0x10000#64
    mem := m
    status := .Running
    os := { physMemAvail := 65536, fs := pollSockFs }
  }
  (((((((s0.writeReg64 .x8 SYS_PPOLL).writeReg64 .x0 0x20000#64).writeReg64 .x1 1#64).writeReg64
    .x2 0x20100#64).writeReg64 .x3 0#64).writeReg64 .x4 8#64).writeReg64 .x19 0x20000#64)

/-- **Positive demonic `StepReaches` & `ProcessRunsTo` for live-socket `ppoll`:**
    Checking `< 0` (`-EINTR`) and `== 0` (timeout) before reading `ufds[0].revents` guarantees
    clean `exit(0)` across all 3 outcomes (`0`, ready `1`, and `-EINTR`). -/
theorem ppoll_demonic_positive :
    StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) ppollSafeInit ∧
    ProcessRunsTo Program.pureMem (MtState.ofSingle ppollSafeInit)
      (fun out => out.exitCode = 0#64 ∧ out.signal = none) := by
  have hfetch0 : Program.pureMem.fetchState ppollSafeInit =
      some (.system false 0#16) := by decide
  have hnr0 : ppollSafeInit.readReg64 .x8 = SYS_PPOLL := by decide
  have hiff : ∀ sRaw, execPpollRel ppollSafeInit sRaw ↔
      (∃ remSec remNsec : BitVec 64, ValidRemTsp 1#64 0#64 remSec remNsec ∧
        sRaw = applySyscallResult ppollSafeInit
          (.retVal ((ppollSafeInit.mem.write16 (0x20000#64 + 6#64) 0#16).writeBytes 0x20100#64
            (leBytes64 remSec ++ leBytes64 remNsec)) ppollSafeInit.os (-EINTR))) ∨
      (∃ rev : BitVec 16,
        (rev &&& ~~~((POLLIN &&& (POLLIN ||| POLLOUT)) ||| POLLERR ||| POLLHUP)) = 0#16 ∧
        ∃ remSec remNsec : BitVec 64, ValidRemTsp 1#64 0#64 remSec remNsec ∧
          sRaw = applySyscallResult ppollSafeInit
            (.retVal ((ppollSafeInit.mem.write16 (0x20000#64 + 6#64) rev).writeBytes 0x20100#64
              (leBytes64 remSec ++ leBytes64 remNsec)) ppollSafeInit.os
              (if rev != 0#16 then 1#64 else 0#64))) := fun sRaw =>
    execPpollRel_pos_sock_iff ppollSafeInit sRaw
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
  let s0Raw := applySyscallResult ppollSafeInit
    (.retVal ((ppollSafeInit.mem.write16 (0x20000#64 + 6#64) 0#16).writeBytes 0x20100#64
      (leBytes64 0#64 ++ leBytes64 0#64)) ppollSafeInit.os (-EINTR))
  have hstep0 : Step Program.pureMem ppollSafeInit (wrapSvcState ppollSafeInit s0Raw) := by
    refine Step.exec_svc rfl hfetch0 rfl ⟨s0Raw, ppollSafeInit.sve, ?_, rfl, rfl, rfl⟩
    change Syscall.standard ppollSafeInit _
    rw [standard_ppoll _ _ hnr0, hiff]
    exact Or.inl ⟨0#64, 0#64, ⟨by decide, by decide, by decide, Or.inl (by decide)⟩, rfl⟩
  have hcodeWrap : ∀ (sRaw : State) (a : BitVec 64), (a - 0x10000#64).toNat < 28 →
      (wrapSvcState ppollSafeInit sRaw).mem.cells a = ppollSafeInit.mem.cells a := by
    intro sRaw a ha
    have hf : (ppollSafeInit.mem.perm a).frozen = true :=
      loadRxWords_perm_inside 0x10000#64 ppollSafeWords _ a ha
    simp only [wrapSvcState, hf, ↓reduceIte]
  have htail : ∀ (s : State), s.status = .Running → s.pc = 0x10010#64 →
      (∀ a, (a - 0x10010#64).toNat < 12 → s.mem.cells a = ppollSafeInit.mem.cells a) →
      s.icache = (fun _ => .synced) →
      s.sve.pendingMovprfx = none →
      SimpleStepReaches (fun sf => sf.status = .Exited 0#64) s := by
    intro s hrun hpc hc hic hmp
    exact movz_x0_exit_tail_reaches s ppollSafeInit.mem 0x10010#64 0#16 0xd2800000#32
      hrun hpc (by decide) (by decide) hc hic
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hmp
  have hreach : SimpleStepReaches (fun sf => sf.status = .Exited 0#64) ppollSafeInit := by
    refine SimpleStepReaches.step rfl
      (by unfold isSimpleSingleState; rw [hfetch0, hnr0]; decide)
      ⟨_, hstep0⟩ ?_
    intro s1 hs1
    rcases step_svc_only hs1 hfetch0 rfl with ⟨sRaw, sve1, hrel, _, hmp1, rfl⟩
    change Syscall.standard ppollSafeInit sRaw at hrel
    rw [standard_ppoll _ _ hnr0, hiff] at hrel
    rcases hrel with ⟨remSec, remNsec, _, rfl⟩ | ⟨rev, _, remSec, remNsec, _, rfl⟩
    · let s1 := { wrapSvcState ppollSafeInit
        (applySyscallResult ppollSafeInit
          (.retVal ((ppollSafeInit.mem.write16 (0x20000#64 + 6#64) 0#16).writeBytes 0x20100#64
            (leBytes64 remSec ++ leBytes64 remNsec)) ppollSafeInit.os (-EINTR))) with
        sve := sve1 }
      have hs1_run : s1.status = .Running := rfl
      have hs1_pc : s1.pc = 0x10004#64 := rfl
      have hs1_x0 : s1.readReg64 (.gpr 0#5) = -EINTR := by
        simp [s1, wrapSvcState, AsmCore.SyscallResult.retVal,
          CpuState.readReg64, RegFile.read, RegFile.write]
      have hs1_ic : s1.icache = fun _ => .synced := icache_synced_wrap _ _
      have hfetch1 : Program.pureMem.fetchState s1 =
          some (.tbz .W64 true (.gpr 0#5) 63 12#64) :=
        fetchMem_of_code_eq s1 ppollSafeInit.mem 0x10004#64 0xb7f80060#32 _ hs1_pc
          (fun a ha => hcodeWrap _ a (by bv_omega)) (by decide) (by decide) (by decide) (hic := hs1_ic)
      apply stepReaches_exec hs1_run hfetch1 (by intro h; cases h) (execInst_det_of_no_mp hmp1)
      let s2 := execInstPure (.tbz .W64 true (.gpr 0#5) 63 12#64) s1
      have hs2_eq : s2 = s1.setPC (s1.pc + 12#64) := by
        simp only [s2, execInstPure, hs1_x0, show (-EINTR : BitVec 64).getLsbD 63 = true by decide]
        rfl
      apply htail s2
      · rw [hs2_eq]; rfl
      · rw [hs2_eq]; rfl
      · intro a ha; rw [hs2_eq]; exact hcodeWrap _ a (by bv_omega)
      · rw [hs2_eq]; exact hs1_ic
      · rw [hs2_eq]; exact hmp1
    · by_cases hnz : (rev != 0#16) = true
      · let s1 := { wrapSvcState ppollSafeInit
          (applySyscallResult ppollSafeInit
            (.retVal ((ppollSafeInit.mem.write16 (0x20000#64 + 6#64) rev).writeBytes 0x20100#64
              (leBytes64 remSec ++ leBytes64 remNsec)) ppollSafeInit.os
              (if (rev != 0#16) = true then 1#64 else 0#64))) with sve := sve1 }
        have hs1_run : s1.status = .Running := rfl
        have hs1_pc : s1.pc = 0x10004#64 := rfl
        have hs1_x0 : s1.readReg64 (.gpr 0#5) = 1#64 := by
          simp [s1, hnz, wrapSvcState, AsmCore.SyscallResult.retVal,
            CpuState.readReg64, RegFile.read, RegFile.write]
        have hs1_x19 : s1.readReg64 (.gpr 19#5) = 0x20000#64 := by
          simp [s1, wrapSvcState, AsmCore.SyscallResult.retVal,
            CpuState.readReg64, RegFile.read, RegFile.write, ppollSafeInit, CpuState.writeReg64]
        have hs1_ic : s1.icache = fun _ => .synced := icache_synced_wrap _ _
        have hfetch1 : Program.pureMem.fetchState s1 =
            some (.tbz .W64 true (.gpr 0#5) 63 12#64) :=
          fetchMem_of_code_eq s1 ppollSafeInit.mem 0x10004#64 0xb7f80060#32 _ hs1_pc
            (fun a ha => hcodeWrap _ a (by bv_omega)) (by decide) (by decide) (by decide) (hic := hs1_ic)
        apply stepReaches_exec hs1_run hfetch1 (by intro h; cases h) (execInst_det_of_no_mp hmp1)
        let s2 := execInstPure (.tbz .W64 true (.gpr 0#5) 63 12#64) s1
        have hs2_eq : s2 = s1.advancePC := by
          simp only [s2, execInstPure, hs1_x0, show (1#64 : BitVec 64).getLsbD 63 = false by decide]
          rfl
        have hs2_run : s2.status = .Running := by rw [hs2_eq]; rfl
        have hs2_pc : s2.pc = 0x10008#64 := by rw [hs2_eq]; rfl
        have hs2_mp : s2.sve.pendingMovprfx = none := by rw [hs2_eq]; exact hmp1
        have hs2_x0 : s2.readReg64 (.gpr 0#5) = 1#64 := by rw [hs2_eq]; exact hs1_x0
        have hfetch2 : Program.pureMem.fetchState s2 =
            some (.cbz .W64 false (.gpr 0#5) 8#64) :=
          fetchMem_of_code_eq s2 ppollSafeInit.mem 0x10008#64 0xb4000040#32 _ hs2_pc
            (fun a ha => by rw [hs2_eq]; exact hcodeWrap _ a (by bv_omega)) (by decide) (by decide) (by decide)
            (hic := by rw [hs2_eq]; exact hs1_ic)
        apply stepReaches_exec hs2_run hfetch2 (by intro h; cases h) (execInst_det_of_no_mp hs2_mp)
        let s3 := execInstPure (.cbz .W64 false (.gpr 0#5) 8#64) s2
        have hs3_eq : s3 = s2.advancePC := by
          simp only [s3, execInstPure, CpuState.readReg, hs2_x0,
            show ((1#64 : BitVec 64) == 0#64) = false by decide]
          rfl
        have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
        have hs3_pc : s3.pc = 0x1000c#64 := by rw [hs3_eq]; simp [CpuState.advancePC, hs2_pc]
        have hs3_mp : s3.sve.pendingMovprfx = none := by rw [hs3_eq]; exact hs2_mp
        have hs3_x19 : s3.readReg64 (.gpr 19#5) = 0x20000#64 := by rw [hs3_eq, hs2_eq]; exact hs1_x19
        have hfetch3 : Program.pureMem.fetchState s3 =
            some (.ldr .W32 .H16 false (.gpr 1#5) (.Offset (.gpr 19#5) 6#64)) :=
          fetchMem_of_code_eq s3 ppollSafeInit.mem 0x1000c#64 0x79400e61#32 _ hs3_pc
            (fun a ha => by rw [hs3_eq, hs2_eq]; exact hcodeWrap _ a (by bv_omega))
            (by decide) (by decide) (by decide) (hic := by rw [hs3_eq, hs2_eq]; exact hs1_ic)
        apply stepReaches_exec hs3_run hfetch3 (by intro h; cases h) (execInst_det_of_no_mp hs3_mp)
        let s4 := execInstPure (.ldr .W32 .H16 false (.gpr 1#5) (.Offset (.gpr 19#5) 6#64)) s3
        have hcanRead : s3.mem.canRead (0x20000#64 + 6#64) 2 = true := by
          rw [hs3_eq, hs2_eq]
          exact canRead2_wrapSvc_write16_writeBytes ppollSafeInit (0x20000#64 + 6#64) 0x20100#64
            (0x20000#64 + 6#64) rev (leBytes64 remSec ++ leBytes64 remNsec) _ _
            (by decide) (by decide) (by decide) (by decide)
        have hs3_untag : s3.untagDataAddr (0x20000#64 + 6#64) = 0x20000#64 + 6#64 := by
          unfold CpuState.untagDataAddr; cases s3.tbi0 <;> decide
        have hs4_eq : s4 = (s3.writeReg .W32 (.gpr 1#5)
            (s3.mem.readSized .H16 false (0x20000#64 + 6#64))).advancePC := by
          simp only [s4, execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned,
            evalAddrMode, hs3_x19, hs3_untag, MemWidth.bytes, hcanRead]
          rfl
        apply htail s4
        · rw [hs4_eq]; exact hs3_run
        · rw [hs4_eq]; simp [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hs3_pc]
        · intro a ha; rw [hs4_eq, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64, hs3_eq, hs2_eq]
          exact hcodeWrap _ a (by bv_omega)
        · rw [hs4_eq]; simp only [CpuState.advancePC, CpuState.writeReg, CpuState.writeReg64]
          rw [hs3_eq, hs2_eq]; exact hs1_ic
        · rw [hs4_eq]; exact hs3_mp
      · let s1 := { wrapSvcState ppollSafeInit
          (applySyscallResult ppollSafeInit
            (.retVal ((ppollSafeInit.mem.write16 (0x20000#64 + 6#64) rev).writeBytes 0x20100#64
              (leBytes64 remSec ++ leBytes64 remNsec)) ppollSafeInit.os
              (if (rev != 0#16) = true then 1#64 else 0#64))) with sve := sve1 }
        have hs1_run : s1.status = .Running := rfl
        have hs1_pc : s1.pc = 0x10004#64 := rfl
        have hs1_x0 : s1.readReg64 (.gpr 0#5) = 0#64 := by
          simp [s1, hnz, wrapSvcState, AsmCore.SyscallResult.retVal,
            CpuState.readReg64, RegFile.read, RegFile.write]
        have hs1_ic : s1.icache = fun _ => .synced := icache_synced_wrap _ _
        have hfetch1 : Program.pureMem.fetchState s1 =
            some (.tbz .W64 true (.gpr 0#5) 63 12#64) :=
          fetchMem_of_code_eq s1 ppollSafeInit.mem 0x10004#64 0xb7f80060#32 _ hs1_pc
            (fun a ha => hcodeWrap _ a (by bv_omega)) (by decide) (by decide) (by decide) (hic := hs1_ic)
        apply stepReaches_exec hs1_run hfetch1 (by intro h; cases h) (execInst_det_of_no_mp hmp1)
        let s2 := execInstPure (.tbz .W64 true (.gpr 0#5) 63 12#64) s1
        have hs2_eq : s2 = s1.advancePC := by
          simp only [s2, execInstPure, hs1_x0, show (0#64 : BitVec 64).getLsbD 63 = false by decide]
          rfl
        have hs2_run : s2.status = .Running := by rw [hs2_eq]; rfl
        have hs2_pc : s2.pc = 0x10008#64 := by rw [hs2_eq]; rfl
        have hs2_mp : s2.sve.pendingMovprfx = none := by rw [hs2_eq]; exact hmp1
        have hs2_x0 : s2.readReg64 (.gpr 0#5) = 0#64 := by rw [hs2_eq]; exact hs1_x0
        have hfetch2 : Program.pureMem.fetchState s2 =
            some (.cbz .W64 false (.gpr 0#5) 8#64) :=
          fetchMem_of_code_eq s2 ppollSafeInit.mem 0x10008#64 0xb4000040#32 _ hs2_pc
            (fun a ha => by rw [hs2_eq]; exact hcodeWrap _ a (by bv_omega)) (by decide) (by decide) (by decide)
            (hic := by rw [hs2_eq]; exact hs1_ic)
        apply stepReaches_exec hs2_run hfetch2 (by intro h; cases h) (execInst_det_of_no_mp hs2_mp)
        let s3 := execInstPure (.cbz .W64 false (.gpr 0#5) 8#64) s2
        have hs3_eq : s3 = s2.setPC (s2.pc + 8#64) := by
          simp [s3, execInstPure, CpuState.readReg, hs2_x0]
        apply htail s3
        · rw [hs3_eq]; exact hs2_run
        · rw [hs3_eq]; simp [CpuState.setPC, hs2_pc]
        · intro a ha; rw [hs3_eq, CpuState.setPC, hs2_eq]; exact hcodeWrap _ a (by bv_omega)
        · rw [hs3_eq, hs2_eq]; exact hs1_ic
        · rw [hs3_eq]; exact hs2_mp
  exact ⟨hreach.toStepReaches, processRunsTo_of_simpleStepReaches_exit0 hreach⟩

/-- Unsafe 8-instruction `ppoll` program over a live pollable socket that handles timeout `0` and
    ready `1`, but mishandles `-EINTR` (`STR XZR, [X0]` faults when `X0 = -4`). -/
private def ppollUnsafeWords : List (BitVec 32) :=
  [0xd4000001#32, 0xb4000080#32, 0xf100041f#32, 0x54000040#32,
   0xf900001f#32, 0xd2800000#32, 0xd2800ba8#32, 0xd4000001#32]

private def ppollUnsafeInit : State :=
  let m := loadRxWords 0x10000#64 ppollUnsafeWords ppollLivePosMem
  let s0 : State := {
    pc := 0x10000#64
    mem := m
    status := .Running
    os := { physMemAvail := 65536, fs := pollSockFs }
  }
  ((((((s0.writeReg64 .x8 SYS_PPOLL).writeReg64 .x0 0x20000#64).writeReg64 .x1 1#64).writeReg64
    .x2 0x20100#64).writeReg64 .x3 0#64).writeReg64 .x4 8#64)

/-- **Negative demonic disproof (`¬ StepReaches` & `¬ ProcessRunsTo`) for live-socket `ppoll`:**
    Handling only `0` (timeout) and `1` (ready) fails because the valid `-EINTR` branch reaches
    `STR XZR, [X0]` and faults with `.Exception`. -/
theorem ppoll_demonic_negative :
    ¬ StepReaches Program.pureMem (fun sf => sf.status = .Exited 0#64) ppollUnsafeInit ∧
    ¬ ProcessRunsTo Program.pureMem (MtState.ofSingle ppollUnsafeInit) (fun out => out.exitCode = 0#64) := by
  let s1Raw := applySyscallResult ppollUnsafeInit
    (.retVal ((ppollUnsafeInit.mem.write16 (0x20000#64 + 6#64) 0#16).writeBytes 0x20100#64
      (leBytes64 0#64 ++ leBytes64 0#64)) ppollUnsafeInit.os (-EINTR))
  let s1 := wrapSvcState ppollUnsafeInit s1Raw
  have hfetch0 : Program.pureMem.fetchState ppollUnsafeInit =
      some (.system false 0#16) := by decide
  have hnr : ppollUnsafeInit.readReg64 .x8 = SYS_PPOLL := by decide
  have hstep1 : Step Program.pureMem ppollUnsafeInit s1 := by
    refine Step.exec_svc rfl hfetch0 rfl ⟨s1Raw, ppollUnsafeInit.sve, ?_, rfl, rfl, rfl⟩
    change Syscall.standard ppollUnsafeInit s1Raw
    rw [standard_ppoll _ _ hnr]
    rw [execPpollRel_pos_sock_iff ppollUnsafeInit s1Raw
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl]
    exact Or.inl ⟨0#64, 0#64, ⟨by decide, by decide, by decide, Or.inl (by decide)⟩, rfl⟩
  have hfetch1 : Program.pureMem.fetchState s1 =
      some (.cbz .W64 false (.gpr 0#5) 16#64) := by decide
  let s2 := execInstPure (.cbz .W64 false (.gpr 0#5) 16#64) s1
  have hfetch2 : Program.pureMem.fetchState s2 =
      some (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 1#12 false) := by decide
  let s3 := execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 1#12 false) s2
  have hfetch3 : Program.pureMem.fetchState s3 = some (.bCond .EQ 8#64) := by decide
  let s4 := execInstPure (.bCond .EQ 8#64) s3
  have hfetch4 : Program.pureMem.fetchState s4 =
      some (.str .X64 .xzr (.Offset (.gpr 0#5) 0#64)) := by decide
  let s5 := execInstPure (.str .X64 .xzr (.Offset (.gpr 0#5) 0#64)) s4
  have hfault : s5.status ≠ .Running ∧ s5.status ≠ .Exited 0#64 := by decide
  have hbad : SimpleBadPath ppollUnsafeInit :=
    .step rfl (by unfold isSimpleSingleState; rw [hfetch0, hnr]; decide) hstep1
      (.step rfl (by unfold isSimpleSingleState; rw [hfetch1]; rfl)
        (Step.exec rfl hfetch1 (by intro h; cases h) (by rw [execInst_det_of_no_mp (by decide)]; rfl))
        (.step (by decide) (by unfold isSimpleSingleState; rw [hfetch2]; rfl)
          (Step.exec (by decide) hfetch2 (by intro h; cases h) (by rw [execInst_det_of_no_mp (by decide)]; rfl))
          (.step (by decide) (by unfold isSimpleSingleState; rw [hfetch3]; rfl)
            (Step.exec (by decide) hfetch3 (by intro h; cases h) (by rw [execInst_det_of_no_mp (by decide)]; rfl))
            (.step (by decide) (by unfold isSimpleSingleState; rw [hfetch4]; rfl)
              (Step.exec (by decide) hfetch4 (by intro h; cases h) (by rw [execInst_det_of_no_mp (by decide)]; rfl))
              (.bad hfault.1 hfault.2)))))
  exact ⟨hbad.not_stepReaches, hbad.not_processRunsTo⟩

/-! ## 4. `ppoll(nfds = 0, timeout > 0)` & Relational `getdents64` Tests -/

private def ppollNfds0PosMem : Memory :=
  loadRwBytes 0x20100#64 (leBytes64 1#64 ++ leBytes64 0#64) (Mem.empty.mapZero 0x20000#64 4096)

private def ppollNfds0NegSecMem : Memory :=
  loadRwBytes 0x20100#64 (leBytes64 (-1#64) ++ leBytes64 0#64) (Mem.empty.mapZero 0x20000#64 4096)

private def ppollNfds0PosState : State :=
  mkSyscallStateFs ppollNfds0PosMem {} 65536
    SYS_PPOLL 0#64 0#64 0x20100#64 0#64 8#64 0#64

private theorem ppoll_nfds0_pos_iff {s' : State} :
    execPpollRel ppollNfds0PosState s' ↔
      (∃ remSec remNsec : BitVec 64, ValidRemTsp 1#64 0#64 remSec remNsec ∧
        s' = applySyscallResult ppollNfds0PosState
          (.retVal (ppollNfds0PosState.mem.writeBytes 0x20100#64 (leBytes64 remSec ++ leBytes64 remNsec))
            ppollNfds0PosState.os 0#64)) ∨
      (∃ remSec remNsec : BitVec 64, ValidRemTsp 1#64 0#64 remSec remNsec ∧
        s' = applySyscallResult ppollNfds0PosState
          (.retVal (ppollNfds0PosState.mem.writeBytes 0x20100#64 (leBytes64 remSec ++ leBytes64 remNsec))
            ppollNfds0PosState.os (-EINTR))) := by
  unfold execPpollRel AsmCore.execPpollRel
  have ha0 : (arm64Args ppollNfds0PosState).a0 = 0#64 := by decide
  have ha1 : (arm64Args ppollNfds0PosState).a1 = 0#64 := by decide
  have ha2 : (arm64Args ppollNfds0PosState).a2 = 0x20100#64 := by decide
  have ha3 : (arm64Args ppollNfds0PosState).a3 = 0#64 := by decide
  have ha4 : (arm64Args ppollNfds0PosState).a4 = 8#64 := by decide
  have htsp : readTimespec ppollNfds0PosState.mem 0x20100#64 = .ok (1#64, 0#64) := by decide
  have htw : (!ppollNfds0PosState.mem.canWrite 0x20100#64 16) = false := by decide
  rw [ha0, ha1, ha2, ha3, ha4]
  dsimp only [arm64Abi]
  simp only [
    show ((0x20100#64 : BitVec 64) == 0#64) = false by decide,
    htsp, htw,
    show ((1#64 : BitVec 64).slt 0#64 || (0#64 : BitVec 64).slt 0#64 ||
      !decide ((0#64 : BitVec 64).toNat < NSEC_PER_SEC)) = false by decide,
    show ((1#64 : BitVec 64) == 0#64 && (0#64 : BitVec 64) == 0#64) = false by decide,
    show ((0#64 : BitVec 64) != 0#64) = false by decide,
    show (((0#64 : BitVec 64).truncate 32).toNat) = 0 by decide,
    show ¬ (0 > FsState.maxOpenFds) by decide,
    show ((0 : Nat) == 0) = true by decide,
    show (!decide ((0#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = false by decide,
    Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro (⟨remSec, remNsec, h1, h2, h3, h4, heq⟩ | ⟨remSec, remNsec, h1, h2, h3, h4, heq⟩)
    · exact Or.inl ⟨remSec, remNsec, ⟨h1, h2, h3, h4⟩, heq⟩
    · exact Or.inr ⟨remSec, remNsec, ⟨h1, h2, h3, h4⟩, heq⟩
  · rintro (⟨remSec, remNsec, ⟨h1, h2, h3, h4⟩, heq⟩ | ⟨remSec, remNsec, ⟨h1, h2, h3, h4⟩, heq⟩)
    · exact Or.inl ⟨remSec, remNsec, h1, h2, h3, h4, heq⟩
    · exact Or.inr ⟨remSec, remNsec, h1, h2, h3, h4, heq⟩

/-- `ppoll(NULL, 0, {1, 0}, NULL, 8)` accepts BOTH timeout expiry (`0`) and signal interruption
    (`-EINTR`) with valid remaining-timeout writeback, rejects invalid return `1`, and
    deterministically returns `-EINVAL` for negative `tv_sec` (`-1`) or out-of-range `tv_nsec`
    (`10^9`). -/
theorem ppoll_nfds0_positive_timeout_and_einval :
    let s := ppollNfds0PosState
    let sRet0 := applySyscallResult s
      (.retVal (s.mem.writeBytes 0x20100#64 (leBytes64 0#64 ++ leBytes64 0#64)) s.os 0#64)
    let sRetEintr := applySyscallResult s
      (.retVal (s.mem.writeBytes 0x20100#64 (leBytes64 1#64 ++ leBytes64 0#64)) s.os (-EINTR))
    let sBadRet := (s.writeReg64 .x0 1#64).advancePC
    let sNegSec := mkSyscallStateFs ppollNfds0NegSecMem {} 65536
      SYS_PPOLL 0#64 0#64 0x20100#64 0#64 8#64 0#64
    let sBadNsec := mkSyscallStateFs badTspMem {} 65536
      SYS_PPOLL 0#64 0#64 0x20100#64 0#64 8#64 0#64
    execPpollRel s sRet0 ∧
    execPpollRel s sRetEintr ∧
    ¬ execPpollRel s sBadRet ∧
    (∀ s', execPpollRel sNegSec s' → s' = (sNegSec.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (∀ s', execPpollRel sBadNsec s' → s' = (sBadNsec.writeReg64 .x0 (-EINVAL)).advancePC) := by
  intro s sRet0 sRetEintr sBadRet sNegSec sBadNsec
  refine ⟨ppoll_nfds0_pos_iff.mpr (Or.inl ⟨0#64, 0#64, ⟨by decide, by decide, by decide, Or.inl (by decide)⟩, rfl⟩),
          ppoll_nfds0_pos_iff.mpr (Or.inr ⟨1#64, 0#64, ⟨by decide, by decide, by decide, Or.inr ⟨rfl, by decide⟩⟩, rfl⟩),
          ?_, ?_, ?_⟩
  · intro hrel
    rcases ppoll_nfds0_pos_iff.mp hrel with ⟨_, _, _, h0⟩ | ⟨_, _, _, he⟩
    · have hx0 : sBadRet.readReg64 .x0 = 1#64 := readReg64_writeReg64_advancePC_x0 _ _
      rw [h0, readReg64_applySyscallResult_retVal] at hx0
      exact absurd hx0 (by decide)
    · have hx0 : sBadRet.readReg64 .x0 = 1#64 := readReg64_writeReg64_advancePC_x0 _ _
      rw [he, readReg64_applySyscallResult_retVal] at hx0
      exact absurd hx0 (by decide)
  · intro s' h
    have hx2 : sNegSec.readReg64 .x2 = 0x20100#64 := by decide
    refine execPpollRel_bad_tsp_unique (tvSec := -1#64) (tvNsec := 0#64) ?_ ?_ (by decide) h
    · rw [hx2]; decide
    · rw [hx2]; decide
  · intro s' h
    have hx2 : sBadNsec.readReg64 .x2 = 0x20100#64 := by decide
    refine execPpollRel_bad_tsp_unique (tvSec := 0#64) (tvNsec := 1000000000#64) ?_ ?_ (by decide) h
    · rw [hx2]; decide
    · rw [hx2]; decide

private def getdentsTwoChildrenFs : FsState :=
  let fs1 := (({} : FsState).setFile "a" (some (.file [1#8]))).setFile "b" (some (.file [2#8]))
  fs1.setFd 3#64 (some { ino := rootInodeId, accMode := .rdonly, kind := .localDir })

private def getdentsTwoChildrenState (count : BitVec 64) : State :=
  mkSyscallStateFs (Mem.empty.mapZero 0x20000#64 4096) getdentsTwoChildrenFs 65536
    SYS_GETDENTS64 3#64 0x20000#64 count 0#64 0#64 0#64

private def direntDot : LinuxDirent64 := { ino := 1#64, off := 1#64, dType := DT_DIR, name := "." }
private def direntDotDot : LinuxDirent64 := { ino := 1#64, off := 2#64, dType := DT_DIR, name := ".." }
private def direntA : LinuxDirent64 := { ino := 2#64, off := 3#64, dType := DT_REG, name := "a" }
private def direntB : LinuxDirent64 := { ino := 3#64, off := 4#64, dType := DT_REG, name := "b" }

private def direntsOrderAB : List LinuxDirent64 :=
  [direntDot, direntDotDot, direntA, direntB]

private def direntsOrderBA : List LinuxDirent64 :=
  [{ direntDot with off := 10#64 }, { direntDotDot with off := 20#64 },
   { direntB with off := 30#64 }, { direntA with off := 40#64 }]

private theorem reclen_ge_24 (de : LinuxDirent64) : 24 ≤ de.reclen := by
  unfold LinuxDirent64.reclen AsmCore.Process.alignUp8
  omega

/-- Relational `execGetdents64Rel` accepts two distinct permutations (`"a"` before `"b"` AND `"b"`
    before `"a"`, with different `d_off` cookies) and rejects a truncated non-permutation return
    count (`72 ≠ 96`) when the full 4-entry directory fits in `count = 256`. -/
theorem getdents64_rel_permutations_and_rejection :
    let s := getdentsTwoChildrenState 256#64
    let bsAB := (packLinuxDirents64 256 direntsOrderAB).1
    let bsBA := (packLinuxDirents64 256 direntsOrderBA).1
    let fsAB := getdentsTwoChildrenFs.setFd 3#64
      (some { ino := rootInodeId, accMode := .rdonly, offset := 4, kind := .localDir,
              dirSnapshot := some (.active direntsOrderAB 4) })
    let fsBA := getdentsTwoChildrenFs.setFd 3#64
      (some { ino := rootInodeId, accMode := .rdonly, offset := 4, kind := .localDir,
              dirSnapshot := some (.active direntsOrderBA 4) })
    let sPermAB := applySyscallResult s (.retVal (s.mem.writeBytes 0x20000#64 bsAB) (s.os.setFs fsAB) 96#64)
    let sPermBA := applySyscallResult s (.retVal (s.mem.writeBytes 0x20000#64 bsBA) (s.os.setFs fsBA) 96#64)
    let sBadTrunc := applySyscallResult s (.retVal (s.mem.writeBytes 0x20000#64 (bsAB.take 72)) s.os 72#64)
    execGetdents64Rel s sPermAB ∧
    execGetdents64Rel s sPermBA ∧
    ¬ execGetdents64Rel s sBadTrunc := by
  intro s bsAB bsBA fsAB fsBA sPermAB sPermBA sBadTrunc
  have ha0 : (arm64Args s).a0 = 3#64 := by decide
  have ha1 : (arm64Args s).a1 = 0x20000#64 := by decide
  have ha2 : (arm64Args s).a2 = 256#64 := by decide
  have hfd : s.os.fs.lookupFd ((3#64 : BitVec 64).truncate 32) =
      .ok (3#64, { ino := rootInodeId, accMode := .rdonly, kind := .localDir }) := by decide
  have hpath : s.os.fs.tree.pathOf rootInodeId = some [] := by decide
  have hspec : dirEntriesSpec s.os.fs rootInodeId [] =
      [(1#64, DT_DIR, "."), (1#64, DT_DIR, ".."), (3#64, DT_REG, "b"), (2#64, DT_REG, "a")] := by
    decide
  have hcw96 : s.mem.canWrite 0x20000#64 96 = true := by decide
  have hlenAB : bsAB.length = 96 := by decide
  have hlenBA : bsBA.length = 96 := by decide
  refine ⟨?_, ?_, ?_⟩
  · unfold execGetdents64Rel AsmCore.execGetdents64Rel
    rw [ha0, ha1, ha2]; dsimp only [arm64Abi]
    simp only [hfd, hpath, hspec, show ((0 : Nat) != 0) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨direntsOrderAB, ?_, ?_⟩
    · have hmap : (direntsOrderAB.map fun de => (de.ino, de.dType, de.name)) =
          [(1#64, DT_DIR, "."), (1#64, DT_DIR, ".."), (2#64, DT_REG, "a"), (3#64, DT_REG, "b")] := rfl
      rw [hmap]
      exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ []))
    · have hpack : packLinuxDirents64 256 direntsOrderAB = (bsAB, 4) := by decide
      simp only [List.drop_zero,
        show direntsOrderAB.isEmpty = false by decide,
        show (((256#64 : BitVec 64).truncate 32).slt 0#32) = false by decide,
        show ((256#64 : BitVec 64).truncate 32).toNat = 256 by decide,
        hpack, show ((4 : Nat) == 0) = false by decide, hlenAB,
        show (!decide ((0x20000#64 : BitVec 64).toNat + 96 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = false by decide,
        hcw96, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      rfl
  · unfold execGetdents64Rel AsmCore.execGetdents64Rel
    rw [ha0, ha1, ha2]; dsimp only [arm64Abi]
    simp only [hfd, hpath, hspec, show ((0 : Nat) != 0) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨direntsOrderBA, ?_, ?_⟩
    · have hmap : (direntsOrderBA.map fun de => (de.ino, de.dType, de.name)) =
          [(1#64, DT_DIR, "."), (1#64, DT_DIR, ".."), (3#64, DT_REG, "b"), (2#64, DT_REG, "a")] := rfl
      rw [hmap]
    · have hpack : packLinuxDirents64 256 direntsOrderBA = (bsBA, 4) := by decide
      simp only [List.drop_zero,
        show direntsOrderBA.isEmpty = false by decide,
        show (((256#64 : BitVec 64).truncate 32).slt 0#32) = false by decide,
        show ((256#64 : BitVec 64).truncate 32).toNat = 256 by decide,
        hpack, show ((4 : Nat) == 0) = false by decide, hlenBA,
        show (!decide ((0x20000#64 : BitVec 64).toNat + 96 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = false by decide,
        hcw96, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      rfl
  · intro hrel
    unfold execGetdents64Rel AsmCore.execGetdents64Rel at hrel
    rw [ha0, ha1, ha2] at hrel; dsimp only [arm64Abi] at hrel
    simp only [hfd, hpath, hspec, show ((0 : Nat) != 0) = false by decide,
      Bool.false_eq_true, ↓reduceIte] at hrel
    rcases hrel with ⟨entries, hperm, hserve⟩
    have hlen4 : entries.length = 4 := by
      have h := hperm.length_eq
      simp at h
      exact h
    have hreclen24 : ∀ de ∈ entries, de.reclen = 24 := by
      intro de hmem
      have hmem' : (de.ino, de.dType, de.name) ∈
          [(1#64, DT_DIR, "."), (1#64, DT_DIR, ".."), (3#64, DT_REG, "b"), (2#64, DT_REG, "a")] :=
        hperm.subset (List.mem_map_of_mem hmem)
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem'
      rcases hmem' with ⟨_, _, hn⟩ | ⟨_, _, hn⟩ | ⟨_, _, hn⟩ | ⟨_, _, hn⟩ <;>
        simp [LinuxDirent64.reclen, hn, Process.bytesOfString, AsmCore.Process.alignUp8]
    have htoBytesLen : ∀ de : LinuxDirent64, de.reclen = 24 → de.toBytes.length = 24 := by
      intro de hr
      have hpad : (Process.bytesOfString de.name).length ≤ 4 := by
        unfold LinuxDirent64.reclen AsmCore.Process.alignUp8 at hr
        omega
      simp only [LinuxDirent64.toBytes, List.length_append, List.length_cons, List.length_nil,
        List.length_replicate, leBytes64, leBytes16]
      unfold LinuxDirent64.reclen at hr
      rw [hr]
      omega
    rcases entries with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | _⟩⟩⟩⟩ <;> simp at hlen4
    have hr0 : e0.reclen = 24 := hreclen24 e0 (by simp)
    have hr1 : e1.reclen = 24 := hreclen24 e1 (by simp)
    have hr2 : e2.reclen = 24 := hreclen24 e2 (by simp)
    have hr3 : e3.reclen = 24 := hreclen24 e3 (by simp)
    have hpack : packLinuxDirents64 256 [e0, e1, e2, e3] =
        (e0.toBytes ++ (e1.toBytes ++ (e2.toBytes ++ (e3.toBytes ++ []))), 4) := by
      simp [packLinuxDirents64, hr0, hr1, hr2, hr3]
    have hbsLen : (e0.toBytes ++ (e1.toBytes ++ (e2.toBytes ++ (e3.toBytes ++ [])))).length = 96 := by
      simp [htoBytesLen e0 hr0, htoBytesLen e1 hr1, htoBytesLen e2 hr2, htoBytesLen e3 hr3]
    simp only [List.drop_zero, List.isEmpty_cons,
      show (((256#64 : BitVec 64).truncate 32).slt 0#32) = false by decide,
      show ((256#64 : BitVec 64).truncate 32).toNat = 256 by decide,
      hpack, hbsLen, show ((4 : Nat) == 0) = false by decide,
      show (!decide ((0x20000#64 : BitVec 64).toNat + 96 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = false by decide,
      hcw96, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hserve
    have hret : sBadTrunc.readReg64 .x0 = 72#64 := readReg64_applySyscallResult_retVal _ _ _ _
    rw [hserve, readReg64_applySyscallResult_retVal] at hret
    exact absurd hret (by decide)

/-- `getdents64` deterministic error and trap paths: `.invalidated` snapshot traps
    `"getdents64 on mutated directory"`, unlinked directory returns `-ENOENT`, and short buffer
    (`count = 8`) returns `-EINVAL`. -/
theorem getdents64_error_and_trap_uniqueness :
    let m0 := Mem.empty.mapZero 0x20000#64 4096
    let fsInv := getdentsTwoChildrenFs.setFd 3#64
      (some { ino := rootInodeId, accMode := .rdonly, offset := 1, kind := .localDir,
              dirSnapshot := some .invalidated })
    let fsUnlinked := ({} : FsState).setFd 3#64
      (some { ino := 99, accMode := .rdonly, kind := .localDir })
    let sInv := mkSyscallStateFs m0 fsInv 65536 SYS_GETDENTS64 3#64 0x20000#64 256#64 0#64 0#64 0#64
    let sUnlinked := mkSyscallStateFs m0 fsUnlinked 65536 SYS_GETDENTS64 3#64 0x20000#64 256#64 0#64 0#64 0#64
    let sShort := getdentsTwoChildrenState 8#64
    (∀ s', execGetdents64Rel sInv s' →
      s' = sInv.setStatus (.Exception "getdents64 on mutated directory")) ∧
    (∀ s', execGetdents64Rel sUnlinked s' →
      s' = (sUnlinked.writeReg64 .x0 (-ENOENT)).advancePC) ∧
    (∀ s', execGetdents64Rel sShort s' →
      s' = (sShort.writeReg64 .x0 (-EINVAL)).advancePC) := by
  intro m0 fsInv fsUnlinked sInv sUnlinked sShort
  refine ⟨?_, ?_, ?_⟩
  · intro s' h
    unfold execGetdents64Rel AsmCore.execGetdents64Rel at h
    have ha0 : (arm64Args sInv).a0 = 3#64 := by decide
    have hfd : sInv.os.fs.lookupFd ((3#64 : BitVec 64).truncate 32) =
        .ok (3#64, { ino := rootInodeId, accMode := .rdonly, offset := 1, kind := .localDir,
                     dirSnapshot := some .invalidated }) := by decide
    have hpath : sInv.os.fs.tree.pathOf rootInodeId = some [] := by decide
    rw [ha0] at h; dsimp only at h
    simp only [hfd, hpath] at h
    exact h
  · intro s' h
    unfold execGetdents64Rel AsmCore.execGetdents64Rel at h
    have ha0 : (arm64Args sUnlinked).a0 = 3#64 := by decide
    have hfd : sUnlinked.os.fs.lookupFd ((3#64 : BitVec 64).truncate 32) =
        .ok (3#64, { ino := 99, accMode := .rdonly, kind := .localDir }) := by decide
    have hpath : sUnlinked.os.fs.tree.pathOf 99 = none := by decide
    rw [ha0] at h; dsimp only at h
    simp only [hfd, hpath] at h
    exact h
  · intro s' h
    unfold execGetdents64Rel AsmCore.execGetdents64Rel at h
    have ha0 : (arm64Args sShort).a0 = 3#64 := by decide
    have ha1 : (arm64Args sShort).a1 = 0x20000#64 := by decide
    have ha2 : (arm64Args sShort).a2 = 8#64 := by decide
    have hfd : sShort.os.fs.lookupFd ((3#64 : BitVec 64).truncate 32) =
        .ok (3#64, { ino := rootInodeId, accMode := .rdonly, kind := .localDir }) := by decide
    have hpath : sShort.os.fs.tree.pathOf rootInodeId = some [] := by decide
    have hspec : dirEntriesSpec sShort.os.fs rootInodeId [] =
        [(1#64, DT_DIR, "."), (1#64, DT_DIR, ".."), (3#64, DT_REG, "b"), (2#64, DT_REG, "a")] := by
      decide
    rw [ha0, ha1, ha2] at h; dsimp only at h
    simp only [hfd, hpath, hspec, show ((0 : Nat) != 0) = false by decide,
      Bool.false_eq_true, ↓reduceIte] at h
    rcases h with ⟨entries, hperm, hserve⟩
    cases entries with
    | nil =>
      have hlen := hperm.length_eq
      simp at hlen
    | cons de rest =>
      have hgt : ¬ de.reclen ≤ 8 := by have := reclen_ge_24 de; omega
      simp only [List.drop_zero, List.isEmpty_cons,
        show (((8#64 : BitVec 64).truncate 32).slt 0#32) = false by decide,
        show ((8#64 : BitVec 64).truncate 32).toNat = 8 by decide,
        packLinuxDirents64, hgt, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hserve
      exact hserve

/-! ## S3: `USER_VA_LIMIT` (`2^48`) Bounds for Signal Syscalls & `utimensat` -/

/-- Decidable check verifying S3 (`abi.userVaLimit` enforcement):
    `rt_sigprocmask`, `sigaltstack`, `rt_sigaction`, and `utimensat` succeed (`0`) on a valid
    low user address (`0x20000#64`) and return `-EFAULT` (staying `.Running`, never succeeding or
    trapping on partial-fault) for non-wrapping addresses `≥ USER_VA_LIMIT`
    (`0x0001_0000_0000_0000#64`) and addresses straddling `USER_VA_LIMIT`, both when memory is
    unmapped and when RW memory is artificially mapped across the boundary. -/
private def checkSignalAndUtimesUserVaLimit : Bool :=
  let vaValid : BitVec 64 := 0x20000#64
  let vaAbove : BitVec 64 := 0x0001000000000000#64
  let vaStraddle8 : BitVec 64 := 0x0000fffffffffffc#64
  let vaStraddle24 : BitVec 64 := 0x0000fffffffffff0#64
  let vaStraddle32 : BitVec 64 := 0x0000fffffffffff0#64
  let vaStraddleTs0 : BitVec 64 := 0x0000fffffffffff8#64
  let vaStraddleTs1 : BitVec 64 := 0x0000ffffffffffe8#64
  let fsFile : FsState :=
    ({} : FsState).setFd 3#64 (some { ino := 2, accMode := .rdwr, kind := .localFile })
  let validMem : Memory :=
    loadRwBytes vaValid (List.replicate 64 0#8) Mem.empty
  let hiMapped : Memory :=
    loadRwBytes 0x0000ffffffffffe0#64 (List.replicate 64 0#8) Mem.empty
  let hiPartial : Memory :=
    loadRwBytes 0x0000ffffffffffe0#64 (List.replicate 32 0#8) Mem.empty
  let isOk (st : State) : Bool :=
    st.status == .Running && st.readReg64 .x0 == 0#64
  let isEfault (st : State) : Bool :=
    st.status == .Running && st.readReg64 .x0 == -EFAULT
  let checkPositive : Bool :=
    isOk (execRtSigprocmask (mkSyscallState validMem 0 SYS_RT_SIGPROCMASK 0#64 vaValid vaValid 8#64 0#64 0#64)) &&
    isOk (execSigaltstack (mkSyscallState validMem 0 SYS_SIGALTSTACK 0#64 vaValid 0#64 0#64 0#64 0#64)) &&
    isOk (execRtSigaction (mkSyscallState validMem 0 SYS_RT_SIGACTION 10#64 vaValid vaValid 8#64 0#64 0#64)) &&
    isOk (execUtimensat (mkSyscallStateFs validMem fsFile 0 SYS_UTIMENSAT 3#64 0#64 vaValid 0#64 0#64 0#64))
  let checkMem (m : Memory) : Bool :=
    -- rt_sigprocmask(how=0, set, oldset, sigsetsize=8)
    isEfault (execRtSigprocmask (mkSyscallState m 0 SYS_RT_SIGPROCMASK 0#64 vaAbove 0#64 8#64 0#64 0#64)) &&
    isEfault (execRtSigprocmask (mkSyscallState m 0 SYS_RT_SIGPROCMASK 0#64 vaStraddle8 0#64 8#64 0#64 0#64)) &&
    isEfault (execRtSigprocmask (mkSyscallState m 0 SYS_RT_SIGPROCMASK 0#64 0#64 vaAbove 8#64 0#64 0#64)) &&
    isEfault (execRtSigprocmask (mkSyscallState m 0 SYS_RT_SIGPROCMASK 0#64 0#64 vaStraddle8 8#64 0#64 0#64)) &&
    -- sigaltstack(uss, uoss)
    isEfault (execSigaltstack (mkSyscallState m 0 SYS_SIGALTSTACK vaAbove 0#64 0#64 0#64 0#64 0#64)) &&
    isEfault (execSigaltstack (mkSyscallState m 0 SYS_SIGALTSTACK vaStraddle24 0#64 0#64 0#64 0#64 0#64)) &&
    isEfault (execSigaltstack (mkSyscallState m 0 SYS_SIGALTSTACK 0#64 vaAbove 0#64 0#64 0#64 0#64)) &&
    isEfault (execSigaltstack (mkSyscallState m 0 SYS_SIGALTSTACK 0#64 vaStraddle24 0#64 0#64 0#64 0#64)) &&
    -- rt_sigaction(signum=10, act, oldact, sigsetsize=8)
    isEfault (execRtSigaction (mkSyscallState m 0 SYS_RT_SIGACTION 10#64 vaAbove 0#64 8#64 0#64 0#64)) &&
    isEfault (execRtSigaction (mkSyscallState m 0 SYS_RT_SIGACTION 10#64 vaStraddle32 0#64 8#64 0#64 0#64)) &&
    isEfault (execRtSigaction (mkSyscallState m 0 SYS_RT_SIGACTION 10#64 0#64 vaAbove 8#64 0#64 0#64)) &&
    isEfault (execRtSigaction (mkSyscallState m 0 SYS_RT_SIGACTION 10#64 0#64 vaStraddle32 8#64 0#64 0#64)) &&
    -- utimensat(dfd=3 (open .localFile), pathname=0, times, flags=0)
    isEfault (execUtimensat (mkSyscallStateFs m fsFile 0 SYS_UTIMENSAT 3#64 0#64 vaAbove 0#64 0#64 0#64)) &&
    isEfault (execUtimensat (mkSyscallStateFs m fsFile 0 SYS_UTIMENSAT 3#64 0#64 vaStraddleTs0 0#64 0#64 0#64)) &&
    isEfault (execUtimensat (mkSyscallStateFs m fsFile 0 SYS_UTIMENSAT 3#64 0#64 vaStraddleTs1 0#64 0#64 0#64))
  checkPositive && checkMem Mem.empty && checkMem hiMapped && checkMem hiPartial

/-- S3 regression: `rt_sigprocmask`, `sigaltstack`, `rt_sigaction`, and `utimensat` enforce
    `USER_VA_LIMIT` (`2^48`) on all pointer arguments, returning `-EFAULT` for non-wrapping
    addresses `≥ USER_VA_LIMIT` and straddling addresses regardless of memory permissions. -/
theorem signal_and_utimes_user_va_limit_ok : checkSignalAndUtimesUserVaLimit = true := by
  decide +kernel

end Arm64.Testing.Regression.RelationalSyscalls
