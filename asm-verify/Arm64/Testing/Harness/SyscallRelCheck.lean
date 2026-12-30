/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Lean.Data.Json
public import Arm64.Trusted

/-!
# Kernel-Sound Decidable Relational Syscall Checker (`Arm64.Testing.Harness.SyscallRelCheck`)

- **Layer / Role**: Untrusted testing harness (`Lib::Arm64Testing`, `Role::Test`, outside the TCB).
- **Purpose & Key Exports**: Provides a decidable boolean checker (`checkNondetSyscallRel`) and
  post-state builder (`buildNondetSyscallPost`) for observed host Linux kernel outcomes of all 15
  relational syscalls (`read`, `clock_gettime`, `getrandom`, `sched_getaffinity`, non-fixed `mmap`,
  `mremap`, `pread64`, `getdents64`, `readlinkat`, `ppoll`, `connect`, `sendto`, `recvfrom`,
  `getsockopt`, and `shutdown`), together with kernel-checked soundness theorems certifying that
  every accepted outcome is a valid transition of `Arm64.Syscall.standard`
  (`checkNondetSyscallRel_sound`).
  Also provides the JSON batch CLI runner `runCheckNondetSyscalls` exposed via
  `diff_eval --check-nondet-syscalls`.
-/

set_option autoImplicit false

@[expose] public section

namespace Arm64.Testing.Harness

open Lean
open Arm64

/-! ## Byte Decoding Helpers -/

/-- Decode up to 8 little-endian bytes into a 64-bit word. -/
def decodeLE64 (bs : List (BitVec 8)) : BitVec 64 :=
  let b := fun i => (bs.getD i 0#8).zeroExtend 64
  b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
  (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)

/-- Decode a byte list into 64-bit little-endian words (8 bytes per word). -/
def decodeLE64ListAux (bs : List (BitVec 8)) : Nat → List (BitVec 64)
  | 0 => []
  | n + 1 => decodeLE64 (bs.take 8) :: decodeLE64ListAux (bs.drop 8) n

/-- Decode `bs` into `bs.length / 8` little-endian 64-bit words. -/
def decodeLE64List (bs : List (BitVec 8)) : List (BitVec 64) :=
  decodeLE64ListAux bs (bs.length / 8)

/-- Decode a byte list into `n` 16-bit little-endian halfwords (2 bytes per halfword). -/
def decodeLE16ListAux (bs : List (BitVec 8)) : Nat → List (BitVec 16)
  | 0 => []
  | n + 1 => word16OfBytesLE bs 0 :: decodeLE16ListAux (bs.drop 2) n

/-- Decode `bs` into `bs.length / 2` little-endian 16-bit halfwords. -/
def decodeLE16List (bs : List (BitVec 8)) : List (BitVec 16) :=
  decodeLE16ListAux bs (bs.length / 2)

private theorem decodeLE16ListAux_length (bs : List (BitVec 8)) :
    ∀ n, (decodeLE16ListAux bs n).length = n
  | 0 => rfl
  | n + 1 => by simp [decodeLE16ListAux, decodeLE16ListAux_length]

/-- Decidable boolean predicate corresponding to `IsSocketErrno e`. -/
def isSocketErrnoBool (e : BitVec 64) : Bool :=
  e == EACCES || e == EPERM || e == EADDRINUSE || e == EADDRNOTAVAIL || e == EAFNOSUPPORT ||
  e == EAGAIN || e == EALREADY || e == EBADF || e == ECONNABORTED || e == ECONNREFUSED ||
  e == ECONNRESET || e == EFAULT || e == EHOSTDOWN || e == EHOSTUNREACH || e == EINTR ||
  e == EISCONN || e == EMSGSIZE || e == ENETDOWN || e == ENETUNREACH || e == ENOBUFS || e == ENOMEM ||
  e == ENONET || e == ENOPROTOOPT || e == ENOTSOCK || e == EOPNOTSUPP || e == EPIPE ||
  e == EPROTO || e == EPROTOTYPE || e == ETIMEDOUT

private theorem isSocketErrnoBool_sound {e : BitVec 64} (h : isSocketErrnoBool e = true) :
    IsSocketErrno e := by
  unfold isSocketErrnoBool at h
  unfold IsSocketErrno
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  repeat (rcases h with h | rfl <;> try (simp; done))

private theorem isSocketErrnoBool_neg_slt {e : BitVec 64} (h : isSocketErrnoBool e = true) :
    (-e).slt 0#64 = true := by
  unfold isSocketErrnoBool at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  repeat (rcases h with h | rfl <;> try decide)

private theorem bv64_slt_zero_false_of_toNat_le_intMax {x : BitVec 64} (h : x.toNat ≤ INT_MAX) :
    x.slt 0#64 = false := by
  rw [BitVec.slt_eq_decide]
  simp only [decide_eq_false_iff_not, BitVec.toInt_zero, Int.not_lt]
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt : 2 * x.toNat < 2 ^ 64 := by unfold INT_MAX at h; omega
  simp [hlt]

private theorem ofNat_ne_neg_eintr {n : Nat} (h : n ≤ FsState.maxOpenFds) :
    (BitVec.ofNat 64 n == -EINTR) = false := by
  rw [beq_eq_false_iff_ne]
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at hnat
  have hlim : FsState.maxOpenFds = 1024 := rfl
  have heintr : (-EINTR).toNat = 2 ^ 64 - 4 := rfl
  omega

/-! ## 1. `clock_gettime` Relational Checker -/

/-- Check whether `(ret, outBytes)` is a valid `execClockGettimeRel` outcome from `s`. -/
def checkClockGettimeOutcome (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  let clk := s.readReg32 Reg.x0
  let tp  := s.readReg64 Reg.x1
  if clk.toNat > 7 then
    false
  else if !decide (tp.toNat + TIMESPEC_SIZE ≤ USER_VA_LIMIT) then
    ret == EFAULT_RET
  else if !s.mem.canWrite tp TIMESPEC_SIZE then
    if s.mem.canWrite tp 1 then false else ret == EFAULT_RET
  else if ret != 0#64 || outBytes.length != 16 then
    false
  else
    let sec  := decodeLE64 (outBytes.take 8)
    let nsec := decodeLE64 (outBytes.drop 8)
    if h : nsec.toNat < 1000000000 then
      outBytes == encodeTimespec { sec := sec, nsec := ⟨nsec.toNat, h⟩ }
    else
      false

/-- Construct the candidate `execClockGettimeRel` post-state for `(ret, outBytes)`. -/
def buildClockGettimePost (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : State :=
  let tp := s.readReg64 Reg.x1
  if !decide (tp.toNat + TIMESPEC_SIZE ≤ USER_VA_LIMIT) || !s.mem.canWrite tp TIMESPEC_SIZE then
    (s.writeReg64 Reg.x0 ret).advancePC
  else
    ((s.setMem (s.mem.writeBytes tp outBytes)).writeReg64 Reg.x0 ret).advancePC

theorem checkClockGettimeOutcome_sound (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (h : checkClockGettimeOutcome s ret outBytes = true) :
    execClockGettimeRel s (buildClockGettimePost s ret outBytes) := by
  unfold checkClockGettimeOutcome at h
  unfold execClockGettimeRel AsmCore.execClockGettimeRel buildClockGettimePost
  dsimp only [arm64Abi, arm64Args, CpuState.readReg32] at h ⊢
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  by_cases hclk : ((s.readReg64 Reg.x0).truncate 32).toNat > 7
  · simp only [hclk, ↓reduceIte] at h; cases h
  · simp only [hclk, ↓reduceIte] at h ⊢
    cases hva : !decide ((s.readReg64 Reg.x1).toNat + TIMESPEC_SIZE ≤ USER_VA_LIMIT)
    · simp only [hva, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at h ⊢
      cases hcw : !s.mem.canWrite (s.readReg64 Reg.x1) TIMESPEC_SIZE
      · simp only [hcw, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hret : (ret != 0#64 || outBytes.length != 16)
        · simp only [hret, Bool.false_eq_true, ↓reduceIte] at h
          have hret0 : ret = 0#64 := by
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hret
            exact hret.1
          split at h
          · rename_i hn
            have hout : outBytes = encodeTimespec
                { sec := decodeLE64 (outBytes.take 8), nsec := ⟨(decodeLE64 (outBytes.drop 8)).toNat, hn⟩ } := by
              simpa [beq_iff_eq] using h
            exact ⟨{ sec := decodeLE64 (outBytes.take 8), nsec := ⟨(decodeLE64 (outBytes.drop 8)).toNat, hn⟩ },
              by rw [hret0]; exact congrArg (fun bs => ((s.setMem (s.mem.writeBytes (s.readReg64 Reg.x1) bs)).writeReg64 Reg.x0 0#64).advancePC) hout⟩
          · cases h
        · simp only [hret, ↓reduceIte] at h; cases h
      · simp only [hcw, ↓reduceIte] at h ⊢
        cases hcw1 : s.mem.canWrite (s.readReg64 Reg.x1) 1
        · simp only [hcw1, Bool.false_eq_true, ↓reduceIte] at h ⊢
          have hret : ret = EFAULT_RET := by simpa [beq_iff_eq] using h
          rw [hret]; rfl
        · simp only [hcw1, ↓reduceIte] at h; cases h
    · simp only [hva, Bool.true_or, ↓reduceIte] at h ⊢
      have hret : ret = EFAULT_RET := by simpa [beq_iff_eq] using h
      rw [hret]; rfl

/-! ## 2. `getrandom` Relational Checker -/

/-- Check whether `(ret, outBytes)` is a valid `execGetrandomRel` outcome from `s`. -/
def checkGetrandomOutcome (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  let buf   := s.readReg64 Reg.x0
  let count := s.readReg64 Reg.x1
  let flags := s.readReg32 Reg.x2
  if (flags &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (flags &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE) then
    ret == -EINVAL
  else if count.toNat > MAX_RW_COUNT then
    false
  else if count == 0#64 then
    if !decide (buf.toNat ≤ USER_VA_LIMIT) then ret == EFAULT_RET
    else ret == 0#64
  else if !s.mem.canWrite buf count.toNat then
    if !s.mem.canWrite buf 1 then ret == EFAULT_RET
    else false
  else
    ret == count && outBytes.length == count.toNat

/-- Construct the candidate `execGetrandomRel` post-state for `(ret, outBytes)`. -/
def buildGetrandomPost (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : State :=
  let buf   := s.readReg64 Reg.x0
  let count := s.readReg64 Reg.x1
  let flags := s.readReg32 Reg.x2
  if (flags &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (flags &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE) then
    (s.writeReg64 Reg.x0 ret).advancePC
  else if count.toNat > MAX_RW_COUNT || count == 0#64 || !s.mem.canWrite buf count.toNat then
    (s.writeReg64 Reg.x0 ret).advancePC
  else
    ((s.setMem (s.mem.writeBytes buf outBytes)).writeReg64 Reg.x0 ret).advancePC

theorem checkGetrandomOutcome_sound (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (h : checkGetrandomOutcome s ret outBytes = true) :
    execGetrandomRel s (buildGetrandomPost s ret outBytes) := by
  unfold checkGetrandomOutcome at h
  unfold execGetrandomRel AsmCore.execGetrandomRel buildGetrandomPost
  dsimp only [arm64Abi, arm64Args, CpuState.readReg32] at h ⊢
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  cases hf : (((s.readReg64 Reg.x2).truncate 32 &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      ((s.readReg64 Reg.x2).truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE))
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hmax : (s.readReg64 Reg.x1).toNat > MAX_RW_COUNT
    · simp only [hmax, ↓reduceIte] at h; cases h
    · simp only [hmax, ↓reduceIte, decide_false, Bool.false_or] at h ⊢
      cases hz : (s.readReg64 Reg.x1 == 0#64)
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
        cases hcw : !s.mem.canWrite (s.readReg64 Reg.x0) (s.readReg64 Reg.x1).toNat
        · simp only [hcw, Bool.false_eq_true, ↓reduceIte] at h ⊢
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact ⟨outBytes, h.2, by rw [h.1]; rfl⟩
        · simp only [hcw, ↓reduceIte] at h ⊢
          cases hcw1 : !s.mem.canWrite (s.readReg64 Reg.x0) 1
          · simp only [hcw1, Bool.false_eq_true, ↓reduceIte] at h
          · simp only [hcw1, ↓reduceIte] at h ⊢
            have hret : ret = EFAULT_RET := by simpa [beq_iff_eq] using h
            rw [hret]; rfl
      · simp only [hz, ↓reduceIte, Bool.true_or] at h ⊢
        cases hlim : !decide ((s.readReg64 Reg.x0).toNat ≤ USER_VA_LIMIT)
        · simp only [hlim, Bool.false_eq_true, ↓reduceIte] at h ⊢
          have hret : ret = 0#64 := by simpa [beq_iff_eq] using h
          rw [hret]; rfl
        · simp only [hlim, ↓reduceIte] at h ⊢
          have hret : ret = EFAULT_RET := by simpa [beq_iff_eq] using h
          rw [hret]; rfl
  · simp only [hf, ↓reduceIte] at h ⊢
    have hret : ret = -EINVAL := by simpa [beq_iff_eq] using h
    rw [hret]; rfl

/-! ## 3. `sched_getaffinity` Relational Checker -/

/-- Check whether `(ret, outBytes)` is a valid `execSchedGetaffinityRel` outcome from `s`. -/
def checkSchedGetaffinityOutcome (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  let pid   := s.readReg32 Reg.x0
  let len32 := s.readReg32 Reg.x1
  let mask  := s.readReg64 Reg.x2
  if (len32 * 8#32) == 0#32 || (len32 &&& 7#32) != 0#32 then
    ret == -EINVAL
  else if ret == -EINVAL then
    decide ((len32 * 8#32).toNat < 8192)
  else if ret == -ENOMEM then
    true
  else if pid.slt 0#32 then
    ret == -ESRCH
  else if pid != 0#32 && pid != 1#32 then
    false
  else if ret == -EPERM then
    true
  else if ret == EFAULT_RET then
    let retlen1 := min len32.toNat 8
    (!decide (mask.toNat + retlen1 ≤ USER_VA_LIMIT) || !s.mem.canWrite mask retlen1) &&
    (!decide (mask.toNat + retlen1 ≤ USER_VA_LIMIT) || !s.mem.canWrite mask 1)
  else
    let nr := ret.toNat * 8
    decide (1 ≤ nr) && decide (nr ≤ 8192) &&
    ret.toNat % 8 == 0 &&
    decide (ret.toNat ≤ len32.toNat) &&
    !decide ((len32 * 8#32).toNat < nr) &&
    decide (mask.toNat + ret.toNat ≤ USER_VA_LIMIT) &&
    s.mem.canWrite mask ret.toNat &&
    outBytes.length == ret.toNat &&
    encodeSchedAffinityMask nr (decodeLE64List outBytes) (ret.toNat / 8) == outBytes

/-- Construct the candidate `execSchedGetaffinityRel` post-state for `(ret, outBytes)`. -/
def buildSchedGetaffinityPost (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : State :=
  let pid   := s.readReg32 Reg.x0
  let len32 := s.readReg32 Reg.x1
  let mask  := s.readReg64 Reg.x2
  if (len32 * 8#32) == 0#32 || (len32 &&& 7#32) != 0#32 ||
      ret == -EINVAL || ret == -ENOMEM || pid.slt 0#32 ||
      (pid != 0#32 && pid != 1#32) || ret == -EPERM || ret == EFAULT_RET then
    (s.writeReg64 Reg.x0 ret).advancePC
  else
    ((s.setMem (s.mem.writeBytes mask outBytes)).writeReg64 Reg.x0 ret).advancePC

theorem checkSchedGetaffinityOutcome_sound (s : State) (ret : BitVec 64)
    (outBytes : List (BitVec 8))
    (h : checkSchedGetaffinityOutcome s ret outBytes = true) :
    execSchedGetaffinityRel s (buildSchedGetaffinityPost s ret outBytes) := by
  unfold checkSchedGetaffinityOutcome at h
  unfold execSchedGetaffinityRel AsmCore.execSchedGetaffinityRel buildSchedGetaffinityPost
  dsimp only [liftRel, arm64Abi, arm64Args, CpuState.readReg32] at h ⊢
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  cases hlen : (((s.readReg64 Reg.x1).truncate 32 * 8#32) == 0#32 || ((s.readReg64 Reg.x1).truncate 32 &&& 7#32) != 0#32)
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
    have hmulGe1 : ¬ ((s.readReg64 Reg.x1).truncate 32 * 8#32).toNat < 1 := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hlen
      have hne : ((s.readReg64 Reg.x1).truncate 32 * 8#32).toNat ≠ 0 := fun h0 =>
        hlen.1 (BitVec.eq_of_toNat_eq (by simpa using h0))
      omega
    cases heinv : (ret == -EINVAL)
    · simp only [heinv, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
      cases henom : (ret == -ENOMEM)
      · simp only [henom, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
        cases hpidNeg : ((s.readReg64 Reg.x0).truncate 32).slt 0#32
        · simp only [hpidNeg, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
          cases hpidBad : ((s.readReg64 Reg.x0).truncate 32 != 0#32 && (s.readReg64 Reg.x0).truncate 32 != 1#32)
          · simp only [hpidBad, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
            cases heperm : (ret == -EPERM)
            · simp only [heperm, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
              cases hefault : (ret == EFAULT_RET)
              · simp only [hefault, Bool.false_eq_true, ↓reduceIte] at h ⊢
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
                  decide_eq_false_iff_not] at h
                rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hnrLo, hnrHi⟩, hmod8⟩, hleLen⟩, hnotLt⟩, hlim⟩, hcw⟩, _hlenOut⟩, henc⟩
                refine ⟨ret.toNat * 8, hnrLo, hnrHi, ?_⟩
                simp only [hnotLt, ↓reduceIte]
                refine Or.inr ?_
                refine Or.inr ?_
                have hcpusz : ((ret.toNat * 8 + 63) / 64) * 8 = ret.toNat := by omega
                have hretlen : min ((s.readReg64 Reg.x1).truncate 32).toNat (((ret.toNat * 8 + 63) / 64) * 8) = ret.toNat := by
                  omega
                have hguard : (!decide ((s.readReg64 Reg.x2).toNat + ret.toNat ≤ USER_VA_LIMIT) ||
                    !s.mem.canWrite (s.readReg64 Reg.x2) ret.toNat) = false := by
                  simp [hlim, hcw]
                simp only [hretlen, hguard, Bool.false_eq_true, ↓reduceIte]
                refine ⟨decodeLE64List outBytes, ?_⟩
                rw [henc, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
              · simp only [hefault, ↓reduceIte] at h ⊢
                have hretEq : ret = EFAULT_RET := by simpa [beq_iff_eq] using hefault
                simp only [Bool.and_eq_true] at h
                refine ⟨1, by omega, by omega, ?_⟩
                simp only [hmulGe1, ↓reduceIte]
                refine Or.inr ?_
                refine Or.inr ?_
                have hcpusz : ((1 + 63) / 64) * 8 = 8 := rfl
                simp only [hcpusz, h.1, h.2, ↓reduceIte, hretEq]; rfl
            · simp only [heperm, Bool.true_or, ↓reduceIte] at h ⊢
              have hretEq : ret = -EPERM := by simpa [beq_iff_eq] using heperm
              refine ⟨1, by omega, by omega, ?_⟩
              simp only [hmulGe1, ↓reduceIte]
              refine Or.inr ?_
              simp only [hretEq]
              exact Or.inl rfl
          · simp only [hpidBad, ↓reduceIte] at h; cases h
        · simp only [hpidNeg, Bool.true_or, ↓reduceIte] at h ⊢
          have hretEq : ret = -ESRCH := by simpa [beq_iff_eq] using h
          refine ⟨1, by omega, by omega, ?_⟩
          simp only [hmulGe1, ↓reduceIte]
          refine Or.inr ?_
          simp only [hretEq]; rfl
      · simp only [henom, Bool.true_or, ↓reduceIte] at h ⊢
        have hretEq : ret = -ENOMEM := by simpa [beq_iff_eq] using henom
        refine ⟨1, by omega, by omega, ?_⟩
        simp only [hmulGe1, ↓reduceIte, hretEq]
        exact Or.inl rfl
    · simp only [heinv, Bool.true_or, ↓reduceIte] at h ⊢
      have hretEq : ret = -EINVAL := by simpa [beq_iff_eq] using heinv
      have hlt8192 : ((s.readReg64 Reg.x1).truncate 32 * 8#32).toNat < 8192 := by simpa [decide_eq_true_eq] using h
      refine ⟨8192, by omega, by omega, ?_⟩
      simp only [hlt8192, ↓reduceIte, hretEq]; rfl
  · simp only [hlen, ↓reduceIte, Bool.true_or] at h ⊢
    have hretEq : ret = -EINVAL := by simpa [beq_iff_eq] using h
    rw [hretEq]; rfl

/-! ## 4. Non-Fixed `mmap` Relational Checker -/

/-- Check whether `ret` is a valid non-fixed `execMmapRel` outcome from `s`. -/
def checkMmapOutcome (s : State) (ret : BitVec 64) : Bool :=
  let len   := (s.readReg64 Reg.x1).toNat
  let prot  := s.readReg64 Reg.x2
  let flags := s.readReg64 Reg.x3
  if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE && prot != MMAP_PROT_READ) ||
      !mmapFlagsSupported flags ||
      (flags &&& MAP_FIXED_NOREPLACE) != 0#64 ||
      (flags &&& MAP_FIXED) != 0#64 ||
      s.readReg64 Reg.x5 != 0#64 then
    false
  else if len == 0 then
    ret == -EINVAL
  else if !decide (len ≤ 2 ^ 64 - PAGE_SIZE) then
    ret == -ENOMEM
  else
    let size := pageAlignUp len
    decide (0 < size) && size % PAGE_SIZE == 0 &&
    decide (MMAP_MIN_ADDR ≤ ret.toNat) && ret.toNat % PAGE_SIZE == 0 &&
    decide (ret.toNat + size ≤ USER_VA_LIMIT) && s.mem.canMap ret size &&
    (prot == MMAP_PROT_NONE || prot == MMAP_PROT_READ || decide (size ≤ s.physMemAvail))

/-- Construct the candidate non-fixed `execMmapRel` post-state for `ret`. -/
def buildMmapPost (s : State) (ret : BitVec 64) : State :=
  let len  := (s.readReg64 Reg.x1).toNat
  let prot := s.readReg64 Reg.x2
  if len == 0 then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if !decide (len ≤ 2 ^ 64 - PAGE_SIZE) then
    (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
  else
    execMmapAt s ret (pageAlignUp len) prot

theorem checkMmapOutcome_sound (s : State) (ret : BitVec 64)
    (h : checkMmapOutcome s ret = true) :
    execMmapRel s (buildMmapPost s ret) := by
  unfold checkMmapOutcome at h
  unfold execMmapRel AsmCore.execMmapRel buildMmapPost
  dsimp only [arm64Abi, arm64Args] at h ⊢
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  cases hbad : ((s.readReg64 Reg.x2 != MMAP_PROT_RW && s.readReg64 Reg.x2 != MMAP_PROT_NONE &&
        s.readReg64 Reg.x2 != MMAP_PROT_READ) ||
      !mmapFlagsSupported (s.readReg64 Reg.x3) ||
      (s.readReg64 Reg.x3 &&& MAP_FIXED_NOREPLACE) != 0#64 ||
      (s.readReg64 Reg.x3 &&& MAP_FIXED) != 0#64 ||
      s.readReg64 Reg.x5 != 0#64)
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_false_iff] at hbad
    have hbadRel : ((s.readReg64 Reg.x2 != MMAP_PROT_RW && s.readReg64 Reg.x2 != MMAP_PROT_NONE &&
          s.readReg64 Reg.x2 != MMAP_PROT_READ) ||
        !mmapFlagsSupported (s.readReg64 Reg.x3) ||
        s.readReg64 Reg.x5 != 0#64) = false := by
      simp only [Bool.or_eq_false_iff]
      exact ⟨⟨hbad.1.1.1.1, hbad.1.1.1.2⟩, hbad.2⟩
    have hnotFixedNr : ((s.readReg64 Reg.x3 &&& MAP_FIXED_NOREPLACE) != 0#64) = false :=
      hbad.1.1.2
    have hnotFixed : ((s.readReg64 Reg.x3 &&& MAP_FIXED) != 0#64) = false :=
      hbad.1.2
    simp only [hbadRel, Bool.false_eq_true, ↓reduceIte]
    cases hlen : ((s.readReg64 Reg.x1).toNat == 0)
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hovf : !decide ((s.readReg64 Reg.x1).toNat ≤ 2 ^ 64 - PAGE_SIZE)
      · simp only [hovf, hnotFixedNr, hnotFixed, Bool.false_eq_true, ↓reduceIte] at h ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        exact Or.inl ⟨ret, ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩, rfl⟩
      · simp only [↓reduceIte]; rfl
    · simp only [↓reduceIte]; rfl
  · simp only [hbad, ↓reduceIte] at h; cases h

/-! ## 5. `mremap` Relational Checker -/

/-- Check whether `ret` is a valid `execMremapRel` outcome from `s`. -/
def checkMremapOutcome (s : State) (ret : BitVec 64) : Bool :=
  let oldAddr := untaggedAddr (s.readReg64 Reg.x0)
  let oldLen  := (s.readReg64 Reg.x1).toNat
  let newLen  := (s.readReg64 Reg.x2).toNat
  let flags   := s.readReg64 Reg.x3
  if flags != 0#64 && flags != MREMAP_MAYMOVE then
    false
  else if oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 || !decide (newLen ≤ USER_VA_LIMIT) then
    ret == -EINVAL
  else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - PAGE_SIZE) then
    false
  else if ret == -ENOMEM then
    true
  else
    let oldAligned := pageAlignUp oldLen
    let newAligned := pageAlignUp newLen
    if !decide (oldAddr.toNat + oldAligned ≤ USER_VA_LIMIT) then
      if !decide (oldAddr.toNat < USER_VA_LIMIT) || s.mem.canMap oldAddr PAGE_SIZE then
        ret == EFAULT_RET
      else if newAligned == oldAligned then
        ret == oldAddr
      else if decide (newAligned < oldAligned) then
        ret == -EINVAL
      else
        ret == EFAULT_RET
    else if !s.mem.allPerm (fun p => !p.frozen) oldAddr oldAligned then
      false
    else if s.mem.canMap oldAddr oldAligned then
      ret == EFAULT_RET
    else if !s.mem.allPerm (· == some Perm.rw) oldAddr oldAligned then
      false
    else if !s.mem.allAnon oldAddr oldAligned then
      false
    else if ret == EFAULT_RET then
      true
    else if flags == 0#64 then
      let isStackVma := s.os.isStackByte oldAddr
      if decide (newAligned ≤ oldAligned) then
        ret == oldAddr
      else if !decide (oldAddr.toNat + newAligned ≤ USER_VA_LIMIT) ||
          !s.mem.canMap (oldAddr + BitVec.ofNat 64 oldAligned) (newAligned - oldAligned) then
        false
      else if s.os.rlimitAsExceeded (newAligned - oldAligned) ||
          (!isStackVma && s.os.rlimitDataExceeded (newAligned - oldAligned)) then
        false
      else
        decide (newAligned ≤ s.physMemAvail + oldAligned) && ret == oldAddr
    else
      let isStackVma := s.os.isStackByte oldAddr
      if decide (oldAligned < newAligned) &&
          (s.os.rlimitAsExceeded (newAligned - oldAligned) ||
            (!isStackVma && s.os.rlimitDataExceeded (newAligned - oldAligned))) then
        false
      else
        let mUnmapped := s.mem.unmapNonFrozen oldAddr oldAligned
        decide (0 < newAligned) && newAligned % PAGE_SIZE == 0 &&
        decide (MMAP_MIN_ADDR ≤ ret.toNat) && ret.toNat % PAGE_SIZE == 0 &&
        decide (ret.toNat + newAligned ≤ USER_VA_LIMIT) && mUnmapped.canMap ret newAligned &&
        decide (newAligned ≤ s.physMemAvail + oldAligned)

/-- Construct the candidate `execMremapRel` post-state for `ret`. -/
def buildMremapPost (s : State) (ret : BitVec 64) : State :=
  let oldAddr := untaggedAddr (s.readReg64 Reg.x0)
  let oldLen  := (s.readReg64 Reg.x1).toNat
  let newLen  := (s.readReg64 Reg.x2).toNat
  let flags   := s.readReg64 Reg.x3
  if oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 || !decide (newLen ≤ USER_VA_LIMIT) ||
      ret == -ENOMEM then
    (s.writeReg64 Reg.x0 ret).advancePC
  else
    let oldAligned := pageAlignUp oldLen
    let newAligned := pageAlignUp newLen
    let isStackVma := s.os.isStackByte oldAddr
    if !decide (oldAddr.toNat + oldAligned ≤ USER_VA_LIMIT) ||
        s.mem.canMap oldAddr oldAligned || ret == EFAULT_RET then
      (s.writeReg64 Reg.x0 ret).advancePC
    else if flags == 0#64 then
      if decide (newAligned ≤ oldAligned) then
        let shrink := oldAligned - newAligned
        let shrinkData := s.mem.countDataRw s.os.isStackByte (oldAddr + BitVec.ofNat 64 newAligned) shrink
        let mem' := s.mem.remapRw oldAddr oldAligned oldAddr newAligned
        let os' := ((s.os.setPhysMemAvail (s.os.physMemAvail + oldAligned - newAligned)).setVmAccounting
          (s.os.totalVm - shrink) (s.os.dataVm - shrinkData)).clearStackRange (oldAddr + BitVec.ofNat 64 newAligned) shrink
        applySyscallResult s (AsmCore.SyscallResult.retVal mem' os' oldAddr)
      else
        let delta := newAligned - oldAligned
        let dataDelta := if isStackVma then 0 else delta
        let mem' := s.mem.remapRw oldAddr oldAligned oldAddr newAligned
        let os' := ((s.os.setPhysMemAvail (s.os.physMemAvail + oldAligned - newAligned)).setVmAccounting
          (s.os.totalVm + delta) (s.os.dataVm + dataDelta)).remapStackRange oldAddr oldAligned oldAddr newAligned isStackVma
        applySyscallResult s (AsmCore.SyscallResult.retVal mem' os' oldAddr)
    else
      let newTotal :=
        if decide (oldAligned ≤ newAligned) then s.os.totalVm + (newAligned - oldAligned)
        else s.os.totalVm - (oldAligned - newAligned)
      let newData :=
        if decide (oldAligned ≤ newAligned) then
          s.os.dataVm + (if isStackVma then 0 else newAligned - oldAligned)
        else
          s.os.dataVm - s.mem.countDataRw s.os.isStackByte (oldAddr + BitVec.ofNat 64 newAligned) (oldAligned - newAligned)
      let mem' := s.mem.remapRw oldAddr oldAligned ret newAligned
      let os' := ((s.os.setPhysMemAvail (s.os.physMemAvail + oldAligned - newAligned)).setVmAccounting
        newTotal newData).remapStackRange oldAddr oldAligned ret newAligned isStackVma
      applySyscallResult s (AsmCore.SyscallResult.retVal mem' os' ret)

theorem checkMremapOutcome_sound (s : State) (ret : BitVec 64)
    (h : checkMremapOutcome s ret = true) :
    execMremapRel s (buildMremapPost s ret) := by
  unfold checkMremapOutcome at h
  unfold execMremapRel AsmCore.execMremapRel buildMremapPost
  dsimp only [arm64Abi, arm64Args] at h ⊢
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl,
      show s.os.physMemAvail = s.physMemAvail from rfl]
  cases hfl : (s.readReg64 Reg.x3 != 0#64 && s.readReg64 Reg.x3 != MREMAP_MAYMOVE)
  · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hbad : ((untaggedAddr (s.readReg64 Reg.x0)).toNat % PAGE_SIZE != 0 ||
        (s.readReg64 Reg.x2).toNat == 0 || !decide ((s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT))
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
      cases hold0 : ((s.readReg64 Reg.x1).toNat == 0 ||
          !decide ((s.readReg64 Reg.x1).toNat ≤ 2 ^ 64 - PAGE_SIZE))
      · simp only [hold0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases henom : (ret == -ENOMEM)
        · simp only [henom, Bool.false_eq_true, ↓reduceIte] at h ⊢
          refine Or.inr ?_
          cases hlim : !decide ((untaggedAddr (s.readReg64 Reg.x0)).toNat +
              pageAlignUp (s.readReg64 Reg.x1).toNat ≤ USER_VA_LIMIT)
          · simp only [hlim, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
            cases hfroz : !s.mem.allPerm (fun p => !p.frozen)
                (untaggedAddr (s.readReg64 Reg.x0)) (pageAlignUp (s.readReg64 Reg.x1).toNat)
            · simp only [hfroz, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hcm : s.mem.canMap (untaggedAddr (s.readReg64 Reg.x0))
                  (pageAlignUp (s.readReg64 Reg.x1).toNat)
              · simp only [hcm, Bool.false_eq_true, ↓reduceIte, Bool.false_or] at h ⊢
                cases hrw : !s.mem.allPerm (· == some Perm.rw)
                    (untaggedAddr (s.readReg64 Reg.x0)) (pageAlignUp (s.readReg64 Reg.x1).toNat)
                · simp only [hrw, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases hanon : !s.mem.allAnon (untaggedAddr (s.readReg64 Reg.x0))
                      (pageAlignUp (s.readReg64 Reg.x1).toNat)
                  · simp only [hanon, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    cases hef : (ret == EFAULT_RET)
                    · simp only [hef, Bool.false_eq_true, ↓reduceIte] at h ⊢
                      refine Or.inr ?_
                      cases hfl0 : (s.readReg64 Reg.x3 == 0#64)
                      · simp only [hfl0, Bool.false_eq_true, ↓reduceIte] at h ⊢
                        cases hrlim : (decide (pageAlignUp (s.readReg64 Reg.x1).toNat < pageAlignUp (s.readReg64 Reg.x2).toNat) &&
                            (s.os.rlimitAsExceeded (pageAlignUp (s.readReg64 Reg.x2).toNat - pageAlignUp (s.readReg64 Reg.x1).toNat) ||
                              (!s.os.isStackByte (untaggedAddr (s.readReg64 Reg.x0)) &&
                                s.os.rlimitDataExceeded (pageAlignUp (s.readReg64 Reg.x2).toNat - pageAlignUp (s.readReg64 Reg.x1).toNat))))
                        · simp only [hrlim, Bool.false_eq_true, ↓reduceIte] at h ⊢
                          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
                          rcases h with ⟨⟨⟨⟨⟨⟨hpos, hmod⟩, hlo⟩, hrmod⟩, hrlim⟩, hcanMap⟩, hphys⟩
                          refine Or.inl ⟨ret, ⟨hpos, hmod, hlo, hrmod, hrlim, hcanMap⟩, ?_⟩
                          simp only [hphys, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        · simp only [hrlim, ↓reduceIte] at h; cases h
                      · simp only [hfl0, ↓reduceIte] at h ⊢
                        cases hle : decide (pageAlignUp (s.readReg64 Reg.x2).toNat ≤
                            pageAlignUp (s.readReg64 Reg.x1).toNat)
                        · simp only [hle, Bool.false_eq_true, ↓reduceIte] at h ⊢
                          cases hgrow : (!decide ((untaggedAddr (s.readReg64 Reg.x0)).toNat +
                                pageAlignUp (s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT) ||
                              !s.mem.canMap (untaggedAddr (s.readReg64 Reg.x0) +
                                BitVec.ofNat 64 (pageAlignUp (s.readReg64 Reg.x1).toNat))
                                (pageAlignUp (s.readReg64 Reg.x2).toNat -
                                  pageAlignUp (s.readReg64 Reg.x1).toNat))
                          · simp only [hgrow, Bool.false_eq_true, ↓reduceIte] at h ⊢
                            cases hrlim : (s.os.rlimitAsExceeded (pageAlignUp (s.readReg64 Reg.x2).toNat - pageAlignUp (s.readReg64 Reg.x1).toNat) ||
                                (!s.os.isStackByte (untaggedAddr (s.readReg64 Reg.x0)) &&
                                  s.os.rlimitDataExceeded (pageAlignUp (s.readReg64 Reg.x2).toNat - pageAlignUp (s.readReg64 Reg.x1).toNat)))
                            · simp only [hrlim, Bool.false_eq_true, ↓reduceIte] at h ⊢
                              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
                              simp only [h.1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            · simp only [hrlim, ↓reduceIte] at h; cases h
                          · simp only [hgrow, ↓reduceIte] at h; cases h
                        · simp only [↓reduceIte]
                    · simp only [hef, ↓reduceIte] at h ⊢
                      have hretEq : ret = EFAULT_RET := by simpa [beq_iff_eq] using hef
                      exact Or.inl (by rw [hretEq]; rfl)
                  · simp only [hanon, ↓reduceIte] at h; cases h
                · simp only [hrw, ↓reduceIte] at h; cases h
              · simp only [hcm, ↓reduceIte, Bool.true_or] at h ⊢
                have hretEq : ret = EFAULT_RET := by simpa [beq_iff_eq] using h
                rw [hretEq]; rfl
            · simp only [hfroz, ↓reduceIte] at h; cases h
          · simp only [hlim, ↓reduceIte, Bool.true_or] at h ⊢
            cases hstart : (!decide ((untaggedAddr (s.readReg64 Reg.x0)).toNat < USER_VA_LIMIT) ||
                s.mem.canMap (untaggedAddr (s.readReg64 Reg.x0)) PAGE_SIZE)
            · simp only [hstart, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases heqSz : (pageAlignUp (s.readReg64 Reg.x2).toNat == pageAlignUp (s.readReg64 Reg.x1).toNat)
              · simp only [heqSz, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases hltSz : decide (pageAlignUp (s.readReg64 Reg.x2).toNat < pageAlignUp (s.readReg64 Reg.x1).toNat)
                · simp only [hltSz, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  have hretEq : ret = EFAULT_RET := by simpa [beq_iff_eq] using h
                  rw [hretEq]; rfl
                · simp only [hltSz, ↓reduceIte] at h ⊢
                  have hretEq : ret = -EINVAL := by simpa [beq_iff_eq] using h
                  rw [hretEq]; rfl
              · simp only [heqSz, ↓reduceIte] at h ⊢
                have hretEq : ret = untaggedAddr (s.readReg64 Reg.x0) := by simpa [beq_iff_eq] using h
                rw [hretEq]; rfl
            · simp only [hstart, ↓reduceIte] at h ⊢
              have hretEq : ret = EFAULT_RET := by simpa [beq_iff_eq] using h
              rw [hretEq]; rfl
        · simp only [henom, ↓reduceIte] at h ⊢
          have hretEq : ret = -ENOMEM := by simpa [beq_iff_eq] using henom
          exact Or.inl (by rw [hretEq]; rfl)
      · simp only [hold0, ↓reduceIte] at h; cases h
    · simp only [hbad, ↓reduceIte, Bool.true_or] at h ⊢
      have hretEq : ret = -EINVAL := by simpa [beq_iff_eq] using h
      rw [hretEq]; rfl
  · simp only [hfl, ↓reduceIte] at h; cases h

/-- Check whether `(ret, outBytes)` is a valid `AsmCore.execDevUrandomReadRel` outcome for
    `(buf, count, pos, acc)`. -/
def checkDevUrandomReadOutcome (s : State) (buf count : BitVec 64) (pos : Nat)
    (acc : FdAccessMode) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  if !acc.canRead then
    ret == -EBADF && outBytes.isEmpty
  else if decide (buf.toNat + count.toNat > USER_VA_LIMIT) then
    ret == EFAULT_RET && outBytes.isEmpty
  else if decide (pos + count.toNat > MAX_LFS_FILESIZE) then
    ret == -EINVAL && outBytes.isEmpty
  else
    let count' := min count.toNat MAX_RW_COUNT
    if count' == 0 then
      ret == 0#64 && outBytes.isEmpty
    else if !s.mem.canWrite buf count' then
      if !s.mem.canWrite buf 1 then
        ret == EFAULT_RET && outBytes.isEmpty
      else
        false
    else
      ret == BitVec.ofNat 64 count' && outBytes.length == count'

private theorem checkDevUrandomReadOutcome_sound (s : State) (buf count : BitVec 64) (pos : Nat)
    (acc : FdAccessMode) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (h : checkDevUrandomReadOutcome s buf count pos acc ret outBytes = true) :
    AsmCore.execDevUrandomReadRel arm64Abi buf count pos acc s.mem s.os
      (fun r => applySyscallResult s (AsmCore.SyscallResult.retVal
        (s.mem.writeBytes buf outBytes) s.os ret) = applySyscallResult s r) := by
  unfold checkDevUrandomReadOutcome at h
  unfold AsmCore.execDevUrandomReadRel
  dsimp only [arm64Abi]
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  cases hrd : !acc.canRead
  · simp only [hrd, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hva : decide (buf.toNat + count.toNat > USER_VA_LIMIT)
    · simp only [hva, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hlfs : decide (pos + count.toNat > MAX_LFS_FILESIZE)
      · simp only [hlfs, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hc0 : (min count.toNat MAX_RW_COUNT == 0)
        · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hcw : !s.mem.canWrite buf (min count.toNat MAX_RW_COUNT)
          · simp only [hcw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
            exact ⟨outBytes, h.2, by rw [h.1]⟩
          · simp only [hcw, ↓reduceIte] at h ⊢
            cases hcw1 : !s.mem.canWrite buf 1
            · simp only [hcw1, Bool.false_eq_true, ↓reduceIte] at h
            · simp only [hcw1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                List.isEmpty_iff] at h ⊢
              rw [h.1, h.2]; rfl
        · simp only [hc0, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
          rw [h.1, h.2]; rfl
      · simp only [hlfs, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
        rw [h.1, h.2]; rfl
    · simp only [hva, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
      rw [h.1, h.2]; rfl
  · simp only [hrd, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
    rw [h.1, h.2]; rfl

/-! ## 5b. `read` Relational Checker -/

/-- Check whether `(ret, outBytes)` is a valid `execReadRel` outcome from `s`. -/
def checkReadOutcome (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  let checkDet : Bool :=
    match AsmCore.execRead arm64Abi (arm64Args s) s.mem s.os with
    | .retVal mem' _ ret' =>
      ret == ret' &&
      if ret'.slt 0#64 then outBytes.isEmpty
      else outBytes == mem'.readBytes (s.readReg64 Reg.x1) ret'.toNat
    | _ => false
  match s.os.fs.lookupFd (s.readReg32 Reg.x0) with
  | .ok (_, desc) =>
    if desc.kind == .devUrandom then
      checkDevUrandomReadOutcome s (s.readReg64 Reg.x1) (s.readReg64 Reg.x2) 0 desc.accMode ret outBytes
    else
      checkDet
  | _ => checkDet

/-- Construct the candidate `execReadRel` post-state for `(ret, outBytes)`. -/
def buildReadPost (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : State :=
  match s.os.fs.lookupFd (s.readReg32 Reg.x0) with
  | .ok (_, desc) =>
    if desc.kind == .devUrandom then
      applySyscallResult s (AsmCore.SyscallResult.retVal
        (s.mem.writeBytes (s.readReg64 Reg.x1) outBytes) s.os ret)
    else
      execRead s
  | _ => execRead s

theorem checkReadOutcome_sound (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (h : checkReadOutcome s ret outBytes = true) :
    execReadRel s (buildReadPost s ret outBytes) := by
  unfold checkReadOutcome at h
  unfold execReadRel AsmCore.execReadRel buildReadPost
  dsimp only [arm64Args, CpuState.readReg32] at h ⊢
  cases hfd : s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno _ | trap _ =>
    rfl
  | ok pair =>
    rcases pair with ⟨_, desc⟩
    simp only [hfd] at h ⊢
    cases hk : (desc.kind == .devUrandom)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [hk, ↓reduceIte] at h ⊢
      exact checkDevUrandomReadOutcome_sound s (s.readReg64 Reg.x1) (s.readReg64 Reg.x2) 0
        desc.accMode ret outBytes h

/-! ## 6. `pread64` Relational Checker -/

/-- Check whether `(ret, outBytes)` is a valid `execPread64Rel` outcome from `s`. -/
def checkPread64Outcome (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  let rawFd := s.readReg32 Reg.x0
  let buf   := s.readReg64 Reg.x1
  let count := s.readReg64 Reg.x2
  let posR  := s.readReg64 Reg.x3
  if posR.slt 0#64 then
    ret == -EINVAL && outBytes.isEmpty
  else
    match s.os.fs.lookupFd rawFd with
    | .errno err => ret == -err && outBytes.isEmpty
    | .trap _ => false
    | .ok (fd, desc) =>
      if desc.kind == .oPath then
        ret == -EBADF && outBytes.isEmpty
      else if match desc.kind with | .socket _ | .pipeEnd _ _ => true | _ => false then
        ret == -ESPIPE && outBytes.isEmpty
      else if desc.kind == .stdio then
        match s.os.fs.stdioKindOf fd desc with
        | .pipe | .tty => ret == -ESPIPE && outBytes.isEmpty
        | .regFile =>
          if !desc.accMode.canRead then ret == -EBADF && outBytes.isEmpty
          else false
      else if desc.kind == .localDir then
        if !desc.accMode.canRead then ret == -EBADF && outBytes.isEmpty
        else if decide (buf.toNat + count.toNat > USER_VA_LIMIT) then
          ret == EFAULT_RET && outBytes.isEmpty
        else if decide (posR.toNat + count.toNat > MAX_LFS_FILESIZE) then
          ret == -EINVAL && outBytes.isEmpty
        else
          ret == -EISDIR && outBytes.isEmpty
      else if desc.kind == .devUrandom then
        checkDevUrandomReadOutcome s buf count posR.toNat desc.accMode ret outBytes
      else if !(desc.kind == .localFile || desc.kind == .memfd) then
        false
      else if !desc.accMode.canRead then
        ret == -EBADF && outBytes.isEmpty
      else if decide (buf.toNat + count.toNat > USER_VA_LIMIT) then
        ret == EFAULT_RET && outBytes.isEmpty
      else
        let pos := posR.toNat
        if decide (pos + count.toNat > MAX_LFS_FILESIZE) then
          ret == -EINVAL && outBytes.isEmpty
        else
          let count' := min count.toNat MAX_RW_COUNT
          match s.os.fs.tree.inodes desc.ino with
          | some { content := .opaqueFile sz, .. } =>
            let n := min count' (sz - pos)
            if s.mem.canWrite buf n then
              ret == BitVec.ofNat 64 n && outBytes.length == n
            else if !s.mem.canWrite buf 1 then
              ret == EFAULT_RET && outBytes.isEmpty
            else
              false
          | _ =>
            let fileBytes := s.os.fs.fdBytes desc
            let chunk := (fileBytes.drop pos).take count'
            if s.mem.canWrite buf chunk.length then
              ret == BitVec.ofNat 64 chunk.length && outBytes == chunk
            else if !s.mem.canWrite buf 1 then
              ret == EFAULT_RET && outBytes.isEmpty
            else
              false

/-- Construct the candidate `execPread64Rel` post-state for `(ret, outBytes)`. -/
def buildPread64Post (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : State :=
  let buf := s.readReg64 Reg.x1
  applySyscallResult s (AsmCore.SyscallResult.retVal
    (s.mem.writeBytes buf outBytes) s.os ret)

theorem checkPread64Outcome_sound (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (h : checkPread64Outcome s ret outBytes = true) :
    execPread64Rel s (buildPread64Post s ret outBytes) := by
  unfold checkPread64Outcome at h
  unfold execPread64Rel AsmCore.execPread64Rel buildPread64Post
  dsimp only [arm64Abi, arm64Args, CpuState.readReg32] at h ⊢
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  cases hpos : (s.readReg64 Reg.x3).slt 0#64
  · simp only [hpos, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hfd : s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
    | errno err =>
      simp only [hfd, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
      rw [h.1, h.2]; rfl
    | trap msg =>
      simp only [hfd] at h; cases h
    | ok pair =>
      rcases pair with ⟨fd, desc⟩
      simp only [hfd] at h ⊢
      cases hk : desc.kind with
      | oPath =>
        rw [hk] at h
        simp only [show (FdKind.oPath == FdKind.oPath) = true from rfl,
          ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
        rw [h.1, h.2]; rfl
      | socket sock =>
        rw [hk] at h
        simp only [show (FdKind.socket sock == FdKind.oPath) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
        rw [h.1, h.2]; rfl
      | pipeEnd p e =>
        rw [hk] at h
        simp only [show (FdKind.pipeEnd p e == FdKind.oPath) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
        rw [h.1, h.2]; rfl
      | stdio =>
        rw [hk] at h
        simp only [show (FdKind.stdio == FdKind.oPath) = false from rfl,
          show (FdKind.stdio == FdKind.stdio) = true from rfl,
          Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hsk : s.os.fs.stdioKindOf fd desc with
        | pipe | tty =>
          simp only [hsk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
          rw [h.1, h.2]; rfl
        | regFile =>
          simp only [hsk] at h ⊢
          cases hrd : !desc.accMode.canRead
          · simp only [hrd, Bool.false_eq_true, ↓reduceIte] at h
          · simp only [hrd, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
              List.isEmpty_iff] at h ⊢
            rw [h.1, h.2]; rfl
      | localDir =>
        rw [hk] at h
        simp only [show (FdKind.localDir == FdKind.oPath) = false from rfl,
          show (FdKind.localDir == FdKind.stdio) = false from rfl,
          show (FdKind.localDir == FdKind.localDir) = true from rfl,
          Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hrd : !desc.accMode.canRead
        · simp only [hrd, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hva : decide ((s.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat > USER_VA_LIMIT)
          · simp only [hva, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hlfs : decide ((s.readReg64 Reg.x3).toNat + (s.readReg64 Reg.x2).toNat > MAX_LFS_FILESIZE)
            · simp only [hlfs, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                List.isEmpty_iff] at h ⊢
              rw [h.1, h.2]; rfl
            · simp only [hlfs, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                List.isEmpty_iff] at h ⊢
              rw [h.1, h.2]; rfl
          · simp only [hva, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
              List.isEmpty_iff] at h ⊢
            rw [h.1, h.2]; rfl
        · simp only [hrd, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
            List.isEmpty_iff] at h ⊢
          rw [h.1, h.2]; rfl
      | devUrandom =>
        rw [hk] at h
        simp only [show (AsmCore.FdKind.devUrandom == FdKind.oPath) = false from rfl,
          show (AsmCore.FdKind.devUrandom == FdKind.stdio) = false from rfl,
          show (AsmCore.FdKind.devUrandom == FdKind.localDir) = false from rfl,
          show (AsmCore.FdKind.devUrandom == AsmCore.FdKind.devUrandom) = true from rfl,
          Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact checkDevUrandomReadOutcome_sound s (s.readReg64 Reg.x1) (s.readReg64 Reg.x2)
          (s.readReg64 Reg.x3).toNat desc.accMode ret outBytes h
      | eventfd _ =>
        rw [hk] at h
        simp only [show (FdKind.eventfd _ == FdKind.oPath) = false from rfl,
          show (FdKind.eventfd _ == FdKind.stdio) = false from rfl,
          show (FdKind.eventfd _ == FdKind.localDir) = false from rfl,
          show (FdKind.eventfd _ == AsmCore.FdKind.devUrandom) = false from rfl,
          show (!(FdKind.eventfd _ == FdKind.localFile || FdKind.eventfd _ == FdKind.memfd)) = true from rfl,
          Bool.false_eq_true, ↓reduceIte] at h
      | epoll _ =>
        rw [hk] at h
        simp only [show (FdKind.epoll _ == FdKind.oPath) = false from rfl,
          show (FdKind.epoll _ == FdKind.stdio) = false from rfl,
          show (FdKind.epoll _ == FdKind.localDir) = false from rfl,
          show (FdKind.epoll _ == AsmCore.FdKind.devUrandom) = false from rfl,
          show (!(FdKind.epoll _ == FdKind.localFile || FdKind.epoll _ == FdKind.memfd)) = true from rfl,
          Bool.false_eq_true, ↓reduceIte] at h
      | custom tag =>
        rw [hk] at h
        simp only [show (FdKind.custom tag == FdKind.oPath) = false from rfl,
          show (FdKind.custom tag == FdKind.stdio) = false from rfl,
          show (FdKind.custom tag == FdKind.localDir) = false from rfl,
          show (FdKind.custom tag == AsmCore.FdKind.devUrandom) = false from rfl,
          show (!(FdKind.custom tag == FdKind.localFile || FdKind.custom tag == FdKind.memfd)) = true from rfl,
          Bool.false_eq_true, ↓reduceIte] at h
      | localFile =>
        rw [hk] at h
        simp only [show (FdKind.localFile == FdKind.oPath) = false from rfl,
          show (FdKind.localFile == FdKind.stdio) = false from rfl,
          show (FdKind.localFile == FdKind.localDir) = false from rfl,
          show (FdKind.localFile == AsmCore.FdKind.devUrandom) = false from rfl,
          show (FdKind.localFile == FdKind.localFile) = true from rfl,
          Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hrd : !desc.accMode.canRead
        · simp only [hrd, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hva : decide ((s.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat > USER_VA_LIMIT)
          · simp only [hva, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hlfs : decide ((s.readReg64 Reg.x3).toNat + (s.readReg64 Reg.x2).toNat > MAX_LFS_FILESIZE)
            · simp only [hlfs, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hino : s.os.fs.tree.inodes desc.ino with
              | none =>
                simp only [hino] at h ⊢
                cases hcw : s.mem.canWrite (s.readReg64 Reg.x1)
                    (((s.os.fs.fdBytes desc).drop (s.readReg64 Reg.x3).toNat).take
                      (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT)).length
                · simp only [hcw, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases hcw1 : !s.mem.canWrite (s.readReg64 Reg.x1) 1
                  · simp only [hcw1, Bool.false_eq_true, ↓reduceIte] at h
                  · simp only [hcw1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                      List.isEmpty_iff] at h ⊢
                    rw [h.1, h.2]; rfl
                · simp only [hcw, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
                  rw [h.1, h.2]
              | some inode =>
                simp only [hino] at h ⊢
                cases inode with
                | mk _ content =>
                  cases content with
                  | opaqueFile sz =>
                    cases hcw : s.mem.canWrite (s.readReg64 Reg.x1)
                        (min (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT) (sz - (s.readReg64 Reg.x3).toNat))
                    · simp only [hcw, Bool.false_eq_true, ↓reduceIte] at h ⊢
                      cases hcw1 : !s.mem.canWrite (s.readReg64 Reg.x1) 1
                      · simp only [hcw1, Bool.false_eq_true, ↓reduceIte] at h
                      · simp only [hcw1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                          List.isEmpty_iff] at h ⊢
                        rw [h.1, h.2]; rfl
                    · simp only [hcw, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
                      exact ⟨outBytes, h.2, by rw [h.1, h.2]⟩
                  | file _ | dir | symlink _ | opaqueSymlink _ =>
                    cases hcw : s.mem.canWrite (s.readReg64 Reg.x1)
                        (((s.os.fs.fdBytes desc).drop (s.readReg64 Reg.x3).toNat).take
                          (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT)).length
                    · simp only [hcw, Bool.false_eq_true, ↓reduceIte] at h ⊢
                      cases hcw1 : !s.mem.canWrite (s.readReg64 Reg.x1) 1
                      · simp only [hcw1, Bool.false_eq_true, ↓reduceIte] at h
                      · simp only [hcw1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                          List.isEmpty_iff] at h ⊢
                        rw [h.1, h.2]; rfl
                    · simp only [hcw, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
                      rw [h.1, h.2]
            · simp only [hlfs, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                List.isEmpty_iff] at h ⊢
              rw [h.1, h.2]; rfl
          · simp only [hva, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
              List.isEmpty_iff] at h ⊢
            rw [h.1, h.2]; rfl
        · simp only [hrd, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
            List.isEmpty_iff] at h ⊢
          rw [h.1, h.2]; rfl
      | memfd =>
        rw [hk] at h
        simp only [show (FdKind.memfd == FdKind.oPath) = false from rfl,
          show (FdKind.memfd == FdKind.stdio) = false from rfl,
          show (FdKind.memfd == FdKind.localDir) = false from rfl,
          show (FdKind.memfd == AsmCore.FdKind.devUrandom) = false from rfl,
          show (FdKind.memfd == FdKind.localFile) = false from rfl,
          show (FdKind.memfd == FdKind.memfd) = true from rfl,
          Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hrd : !desc.accMode.canRead
        · simp only [hrd, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hva : decide ((s.readReg64 Reg.x1).toNat + (s.readReg64 Reg.x2).toNat > USER_VA_LIMIT)
          · simp only [hva, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hlfs : decide ((s.readReg64 Reg.x3).toNat + (s.readReg64 Reg.x2).toNat > MAX_LFS_FILESIZE)
            · simp only [hlfs, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hino : s.os.fs.tree.inodes desc.ino with
              | none =>
                simp only [hino] at h ⊢
                cases hcw : s.mem.canWrite (s.readReg64 Reg.x1)
                    (((s.os.fs.fdBytes desc).drop (s.readReg64 Reg.x3).toNat).take
                      (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT)).length
                · simp only [hcw, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases hcw1 : !s.mem.canWrite (s.readReg64 Reg.x1) 1
                  · simp only [hcw1, Bool.false_eq_true, ↓reduceIte] at h
                  · simp only [hcw1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                      List.isEmpty_iff] at h ⊢
                    rw [h.1, h.2]; rfl
                · simp only [hcw, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
                  rw [h.1, h.2]
              | some inode =>
                simp only [hino] at h ⊢
                cases inode with
                | mk _ content =>
                  cases content with
                  | opaqueFile sz =>
                    cases hcw : s.mem.canWrite (s.readReg64 Reg.x1)
                        (min (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT) (sz - (s.readReg64 Reg.x3).toNat))
                    · simp only [hcw, Bool.false_eq_true, ↓reduceIte] at h ⊢
                      cases hcw1 : !s.mem.canWrite (s.readReg64 Reg.x1) 1
                      · simp only [hcw1, Bool.false_eq_true, ↓reduceIte] at h
                      · simp only [hcw1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                          List.isEmpty_iff] at h ⊢
                        rw [h.1, h.2]; rfl
                    · simp only [hcw, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
                      exact ⟨outBytes, h.2, by rw [h.1, h.2]⟩
                  | file _ | dir | symlink _ | opaqueSymlink _ =>
                    cases hcw : s.mem.canWrite (s.readReg64 Reg.x1)
                        (((s.os.fs.fdBytes desc).drop (s.readReg64 Reg.x3).toNat).take
                          (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT)).length
                    · simp only [hcw, Bool.false_eq_true, ↓reduceIte] at h ⊢
                      cases hcw1 : !s.mem.canWrite (s.readReg64 Reg.x1) 1
                      · simp only [hcw1, Bool.false_eq_true, ↓reduceIte] at h
                      · simp only [hcw1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                          List.isEmpty_iff] at h ⊢
                        rw [h.1, h.2]; rfl
                    · simp only [hcw, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
                      rw [h.1, h.2]
            · simp only [hlfs, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                List.isEmpty_iff] at h ⊢
              rw [h.1, h.2]; rfl
          · simp only [hva, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
              List.isEmpty_iff] at h ⊢
            rw [h.1, h.2]; rfl
        · simp only [hrd, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
            List.isEmpty_iff] at h ⊢
          rw [h.1, h.2]; rfl
  · simp only [hpos, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
    rw [h.1, h.2]; rfl

/-! ## 7. `getdents64` Relational Checker -/

/-- Decode a serialized stream of `struct linux_dirent64` records back into canonical
    `LinuxDirent64` entries, verifying canonical `d_reclen` and zero-padding. -/
def decodeLinuxDirents64Aux : Nat → List (BitVec 8) → Option (List LinuxDirent64)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, bs =>
    if bs.length < 20 then none
    else
      let ino    := decodeLE64 (bs.take 8)
      let off    := decodeLE64 ((bs.drop 8).take 8)
      let reclen := (word16OfBytesLE (bs.drop 16) 0).toNat
      let dType  := bs.getD 18 0#8
      if reclen < 20 || reclen > bs.length then none
      else
        let nameBytes := ((bs.drop 19).take (reclen - 19)).takeWhile (· != 0#8)
        let name := decodeCBytes nameBytes
        let de : LinuxDirent64 := { ino := ino, off := off, dType := dType, name := name }
        if de.reclen == reclen && de.toBytes == bs.take reclen then
          (decodeLinuxDirents64Aux fuel (bs.drop reclen)).map (de :: ·)
        else
          none

/-- Decode `bs` into canonical `LinuxDirent64` records. -/
def decodeLinuxDirents64 (bs : List (BitVec 8)) : Option (List LinuxDirent64) :=
  decodeLinuxDirents64Aux bs.length bs

/-- Remove the first occurrence of `x` from `ys`, returning `none` if absent. -/
def removeFirstSpec (x : BitVec 64 × BitVec 8 × String) :
    List (BitVec 64 × BitVec 8 × String) → Option (List (BitVec 64 × BitVec 8 × String))
  | [] => none
  | y :: ys =>
    if x == y then some ys
    else (removeFirstSpec x ys).map (y :: ·)

/-- Remove every element of `xs` (with multiplicity) from `rem`, returning the leftover elements. -/
def removeAllSpecs :
    List (BitVec 64 × BitVec 8 × String) → List (BitVec 64 × BitVec 8 × String) →
    Option (List (BitVec 64 × BitVec 8 × String))
  | [], rem => some rem
  | x :: xs, rem =>
    match removeFirstSpec x rem with
    | none => none
    | some rem' => removeAllSpecs xs rem'

/-- Move the longest (`preferLongest = true`) or shortest (`preferLongest = false`) `LinuxDirent64`
    to the front of `xs`, preserving element multiplicity (`List.Perm`). -/
def moveExtremeDirentFirst (preferLongest : Bool) : List LinuxDirent64 → List LinuxDirent64
  | [] => []
  | x :: xs =>
    match moveExtremeDirentFirst preferLongest xs with
    | [] => [x]
    | y :: ys =>
      if (if preferLongest then y.reclen > x.reclen else y.reclen < x.reclen) then
        y :: x :: ys
      else
        x :: y :: ys

/-- Reconstruct a full permutation of `dirEntriesSpec fs dirIno dirPath` starting with the decoded
    `outBytes` records (ordering remaining records with the longest or shortest entry first). -/
def inferGetdents64Entries (fs : FsState) (dirIno : InodeId) (dirPath : FsPath)
    (outBytes : List (BitVec 8)) (preferLongest : Bool := true) : Option (List LinuxDirent64) :=
  let spec := dirEntriesSpec fs dirIno dirPath
  match decodeLinuxDirents64 outBytes with
  | none => none
  | some decoded =>
    match removeAllSpecs (decoded.map fun de => (de.ino, de.dType, de.name)) spec with
    | none => none
    | some remSpecs =>
      let tailDirents := moveExtremeDirentFirst preferLongest
        (remSpecs.map fun (ino, dt, name) =>
          { ino := ino, off := 0#64, dType := dt, name := name })
      some (decoded ++ tailDirents)

private theorem removeFirstSpec_perm {x : BitVec 64 × BitVec 8 × String} :
    ∀ {ys zs}, removeFirstSpec x ys = some zs → (x :: zs).Perm ys
  | [], _, h => by simp [removeFirstSpec] at h
  | y :: ys, zs, h => by
    unfold removeFirstSpec at h
    cases hxy : (x == y)
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h
      cases hr : removeFirstSpec x ys with
      | none => rw [hr] at h; cases h
      | some zs' =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        exact (List.Perm.swap y x zs').trans (List.Perm.cons y (removeFirstSpec_perm hr))
    · have heq : x = y := beq_iff_eq.mp hxy
      simp only [hxy, ↓reduceIte, Option.some.injEq] at h
      subst h heq
      exact List.Perm.refl _

private theorem removeAllSpecs_perm :
    ∀ {xs ys rem}, removeAllSpecs xs ys = some rem → (xs ++ rem).Perm ys
  | [], ys, rem, h => by
    simp only [removeAllSpecs, Option.some.injEq] at h
    subst h
    exact List.Perm.refl _
  | x :: xs, ys, rem, h => by
    unfold removeAllSpecs at h
    cases hr : removeFirstSpec x ys with
    | none => rw [hr] at h; cases h
    | some ys' =>
      rw [hr] at h
      exact (List.Perm.cons x (removeAllSpecs_perm h)).trans (removeFirstSpec_perm hr)

private theorem moveExtremeDirentFirst_perm (preferLongest : Bool) :
    ∀ xs : List LinuxDirent64, (moveExtremeDirentFirst preferLongest xs).Perm xs
  | [] => .nil
  | x :: xs => by
    unfold moveExtremeDirentFirst
    have ih := moveExtremeDirentFirst_perm preferLongest xs
    cases hm : moveExtremeDirentFirst preferLongest xs with
    | nil =>
      rw [hm] at ih
      exact List.Perm.cons x ih
    | cons y ys =>
      rw [hm] at ih
      dsimp only
      by_cases hcmp : (if preferLongest then y.reclen > x.reclen else y.reclen < x.reclen)
      · simp only [hcmp, ↓reduceIte]
        exact (List.Perm.swap x y ys).trans (List.Perm.cons x ih)
      · simp only [hcmp, ↓reduceIte]
        exact List.Perm.cons x ih

private theorem inferGetdents64Entries_perm (fs : FsState) (dirIno : InodeId) (dirPath : FsPath)
    (outBytes : List (BitVec 8)) (preferLongest : Bool) (entries : List LinuxDirent64)
    (h : inferGetdents64Entries fs dirIno dirPath outBytes preferLongest = some entries) :
    (entries.map fun de => (de.ino, de.dType, de.name)).Perm
      (dirEntriesSpec fs dirIno dirPath) := by
  unfold inferGetdents64Entries at h
  dsimp only at h
  cases hd : decodeLinuxDirents64 outBytes with
  | none => rw [hd] at h; cases h
  | some decoded =>
    rw [hd] at h
    dsimp only at h
    cases hr : removeAllSpecs (decoded.map fun de => (de.ino, de.dType, de.name))
        (dirEntriesSpec fs dirIno dirPath) with
    | none => rw [hr] at h; cases h
    | some remSpecs =>
      rw [hr] at h
      simp only [Option.some.injEq] at h
      subst h
      rw [List.map_append]
      have htail :
          ((moveExtremeDirentFirst preferLongest
            (remSpecs.map fun (ino, dt, name) =>
              ({ ino := ino, off := 0#64, dType := dt, name := name } : LinuxDirent64))).map
            fun de => (de.ino, de.dType, de.name)).Perm remSpecs := by
        have hp := (moveExtremeDirentFirst_perm preferLongest
          (remSpecs.map fun (ino, dt, name) =>
            ({ ino := ino, off := 0#64, dType := dt, name := name } : LinuxDirent64))).map
          (fun de : LinuxDirent64 => (de.ino, de.dType, de.name))
        have hid :
            ((remSpecs.map fun (ino, dt, name) =>
              ({ ino := ino, off := 0#64, dType := dt, name := name } : LinuxDirent64)).map
              fun de => (de.ino, de.dType, de.name)) = remSpecs := by
          clear hr hp
          induction remSpecs with
          | nil => rfl
          | cons hd tl ih =>
            rcases hd with ⟨ino, dt, name⟩
            exact congrArg ((ino, dt, name) :: ·) ih
        rwa [hid] at hp
      exact (htail.append_left _).trans (removeAllSpecs_perm hr)

/-- Check one `getdents64` `serve entries pos` step against observed `(ret, outBytes)`. -/
def checkGetdents64Serve (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (entries : List LinuxDirent64) (pos : Nat) : Bool :=
  let dirp  := s.readReg64 Reg.x1
  let count := s.readReg32 Reg.x2
  let rem := entries.drop pos
  if rem.isEmpty then
    ret == 0#64 && outBytes.isEmpty
  else
    let budget := if count.slt 0#32 then 0 else count.toNat
    let (bytes, consumed) := packLinuxDirents64 budget rem
    if consumed == 0 then
      ret == -EINVAL && outBytes.isEmpty
    else if !decide (dirp.toNat + bytes.length ≤ USER_VA_LIMIT) || !s.mem.canWrite dirp bytes.length then
      if !decide (dirp.toNat + bytes.length ≤ USER_VA_LIMIT) || !s.mem.canWrite dirp 1 then
        ret == EFAULT_RET && outBytes.isEmpty
      else
        false
    else
      ret == BitVec.ofNat 64 bytes.length && outBytes == bytes

/-- Build the post-state for one `getdents64` `serve entries pos` step. -/
def buildGetdents64ServePost (s : State) (fd : BitVec 64) (desc : FdEntry)
    (ret : BitVec 64) (outBytes : List (BitVec 8))
    (entries : List LinuxDirent64) (pos : Nat) : State :=
  let dirp  := s.readReg64 Reg.x1
  let count := s.readReg32 Reg.x2
  let rem := entries.drop pos
  if rem.isEmpty then
    let fs' := s.os.fs.setFd fd (some { desc with dirSnapshot := some (.active entries pos) })
    applySyscallResult s (AsmCore.SyscallResult.retVal s.mem (s.os.setFs fs') ret)
  else
    let budget := if count.slt 0#32 then 0 else count.toNat
    let (bytes, consumed) := packLinuxDirents64 budget rem
    if consumed == 0 then
      applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os ret)
    else if !decide (dirp.toNat + bytes.length ≤ USER_VA_LIMIT) || !s.mem.canWrite dirp bytes.length then
      applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os ret)
    else
      let nextPos := pos + consumed
      let fs' := s.os.fs.setFd fd
        (some { desc with offset := nextPos, dirSnapshot := some (.active entries nextPos) })
      applySyscallResult s (AsmCore.SyscallResult.retVal (s.mem.writeBytes dirp outBytes) (s.os.setFs fs') ret)

private theorem checkGetdents64Serve_sound (s : State) (fd : BitVec 64) (desc : FdEntry)
    (ret : BitVec 64) (outBytes : List (BitVec 8))
    (entries : List LinuxDirent64) (pos : Nat)
    (h : checkGetdents64Serve s ret outBytes entries pos = true) :
    let dirp  := s.readReg64 Reg.x1
    let count := (s.readReg64 Reg.x2).truncate 32
    let rem   := entries.drop pos
    let post  := fun r => buildGetdents64ServePost s fd desc ret outBytes entries pos = applySyscallResult s r
    if rem.isEmpty then
      let fs' := s.os.fs.setFd fd (some { desc with dirSnapshot := some (.active entries pos) })
      post (AsmCore.SyscallResult.retVal s.mem (s.os.setFs fs') 0#64)
    else
      let budget := if count.slt 0#32 then 0 else count.toNat
      let (bytes, consumed) := packLinuxDirents64 budget rem
      if consumed == 0 then
        post (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL))
      else
        if !decide (dirp.toNat + bytes.length ≤ USER_VA_LIMIT) || !s.mem.canWrite dirp bytes.length then
          if !decide (dirp.toNat + bytes.length ≤ USER_VA_LIMIT) || !s.mem.canWrite dirp 1 then
            post (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET)
          else
            post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled getdents64 partial-fault copy_to_user")
        else
          let nextPos := pos + consumed
          let fs' := s.os.fs.setFd fd
            (some { desc with offset := nextPos, dirSnapshot := some (.active entries nextPos) })
          post (AsmCore.SyscallResult.retVal (s.mem.writeBytes dirp bytes) (s.os.setFs fs')
            (BitVec.ofNat 64 bytes.length)) := by
  unfold checkGetdents64Serve at h
  unfold buildGetdents64ServePost
  dsimp only [CpuState.readReg32] at h ⊢
  cases hrem : (entries.drop pos).isEmpty
  · simp only [hrem, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hcons : ((packLinuxDirents64 (if ((s.readReg64 Reg.x2).truncate 32).slt 0#32 then 0
        else ((s.readReg64 Reg.x2).truncate 32).toNat) (entries.drop pos)).2 == 0)
    · simp only [hcons, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hcw : (!decide ((s.readReg64 Reg.x1).toNat +
            (packLinuxDirents64 (if ((s.readReg64 Reg.x2).truncate 32).slt 0#32 then 0
              else ((s.readReg64 Reg.x2).truncate 32).toNat) (entries.drop pos)).1.length ≤ USER_VA_LIMIT) ||
          !s.mem.canWrite (s.readReg64 Reg.x1)
            (packLinuxDirents64 (if ((s.readReg64 Reg.x2).truncate 32).slt 0#32 then 0
              else ((s.readReg64 Reg.x2).truncate 32).toNat) (entries.drop pos)).1.length)
      · simp only [hcw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
        rw [h.1, h.2]
      · simp only [hcw, ↓reduceIte] at h ⊢
        cases hcw1 : (!decide ((s.readReg64 Reg.x1).toNat +
              (packLinuxDirents64 (if ((s.readReg64 Reg.x2).truncate 32).slt 0#32 then 0
                else ((s.readReg64 Reg.x2).truncate 32).toNat) (entries.drop pos)).1.length ≤ USER_VA_LIMIT) ||
            !s.mem.canWrite (s.readReg64 Reg.x1) 1)
        · simp only [hcw1, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [hcw1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
          rw [h.1]
    · simp only [hcons, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
      rw [h.1]
  · simp only [hrem, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rw [h.1]

/-- Check whether `(ret, outBytes)` is a valid `execGetdents64Rel` outcome from `s`.
    Checks permutation membership against `dirEntriesSpec` + `packLinuxDirents64` on fresh reads,
    deterministic snapshot continuation on active snapshots, `-ENOENT` on unlinked directories,
    and rejects `.invalidated` snapshots. -/
def checkGetdents64Outcome (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  match s.os.fs.lookupFd (s.readReg32 Reg.x0) with
  | .errno err => ret == -err && outBytes.isEmpty
  | .trap _    => false
  | .ok (_, desc) =>
    match desc.kind with
    | .oPath => ret == -EBADF && outBytes.isEmpty
    | .custom _ => false
    | .localFile | .memfd | .stdio | .socket _ | .devUrandom | .eventfd _ | .epoll _ | .pipeEnd _ _ =>
      ret == -ENOTDIR && outBytes.isEmpty
    | .localDir =>
      match s.os.fs.tree.pathOf desc.ino with
      | none => ret == -ENOENT && outBytes.isEmpty
      | some dirPath =>
        match desc.dirSnapshot with
        | some .invalidated => false
        | some (.active entries pos) =>
          if desc.offset != pos then false
          else checkGetdents64Serve s ret outBytes entries pos
        | none =>
          if desc.offset != 0 then false
          else
            match inferGetdents64Entries s.os.fs desc.ino dirPath outBytes true with
            | some entries =>
              if checkGetdents64Serve s ret outBytes entries 0 then true
              else
                match inferGetdents64Entries s.os.fs desc.ino dirPath outBytes false with
                | some entriesShort => checkGetdents64Serve s ret outBytes entriesShort 0
                | none => false
            | none => false

/-- Construct the candidate `execGetdents64Rel` post-state for `(ret, outBytes)`. -/
def buildGetdents64Post (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : State :=
  match s.os.fs.lookupFd (s.readReg32 Reg.x0) with
  | .errno _ | .trap _ =>
    applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os ret)
  | .ok (fd, desc) =>
    match desc.kind with
    | .localDir =>
      match s.os.fs.tree.pathOf desc.ino with
      | none => applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os ret)
      | some dirPath =>
        match desc.dirSnapshot with
        | some .invalidated => applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os ret)
        | some (.active entries pos) =>
          if desc.offset != pos then applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os ret)
          else buildGetdents64ServePost s fd desc ret outBytes entries pos
        | none =>
          if desc.offset != 0 then applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os ret)
          else
            match inferGetdents64Entries s.os.fs desc.ino dirPath outBytes true with
            | some entries =>
              if checkGetdents64Serve s ret outBytes entries 0 then
                buildGetdents64ServePost s fd desc ret outBytes entries 0
              else
                match inferGetdents64Entries s.os.fs desc.ino dirPath outBytes false with
                | some entriesShort => buildGetdents64ServePost s fd desc ret outBytes entriesShort 0
                | none => applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os ret)
            | none => applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os ret)
    | _ => applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os ret)

theorem checkGetdents64Outcome_sound (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (h : checkGetdents64Outcome s ret outBytes = true) :
    execGetdents64Rel s (buildGetdents64Post s ret outBytes) := by
  unfold checkGetdents64Outcome at h
  unfold execGetdents64Rel AsmCore.execGetdents64Rel buildGetdents64Post
  dsimp only [arm64Abi, arm64Args, CpuState.readReg32] at h ⊢
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  cases hfd : s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno err =>
    simp only [hfd, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rw [h.1]
  | trap msg => simp only [hfd] at h; cases h
  | ok pair =>
    rcases pair with ⟨fd, desc⟩
    simp only [hfd] at h ⊢
    cases hk : desc.kind with
    | oPath | localFile | memfd | stdio | socket _ | devUrandom | eventfd _ | epoll _ | pipeEnd _ _ =>
      simp only [hk, Bool.and_eq_true, beq_iff_eq] at h ⊢
      rw [h.1]
    | custom _ => simp only [hk] at h; cases h
    | localDir =>
      simp only [hk] at h ⊢
      cases hp : s.os.fs.tree.pathOf desc.ino with
      | none =>
        simp only [hp, Bool.and_eq_true, beq_iff_eq] at h ⊢
        rw [h.1]
      | some dirPath =>
        simp only [hp] at h ⊢
        cases hsnap : desc.dirSnapshot with
        | some snap =>
          simp only [hsnap] at h ⊢
          cases snap with
          | invalidated => cases h
          | active entries pos =>
            cases hoff : (desc.offset != pos)
            · simp only [hoff, Bool.false_eq_true, ↓reduceIte] at h ⊢
              simpa [hk] using checkGetdents64Serve_sound s fd desc ret outBytes entries pos h
            · simp only [hoff, ↓reduceIte] at h; cases h
        | none =>
          simp only [hsnap] at h ⊢
          cases hoff : (desc.offset != 0)
          · simp only [hoff, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hinf : inferGetdents64Entries s.os.fs desc.ino dirPath outBytes true with
            | none => rw [hinf] at h; cases h
            | some entries =>
              simp only [hinf] at h ⊢
              cases hchk : checkGetdents64Serve s ret outBytes entries 0
              · simp only [hchk, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases hinf2 : inferGetdents64Entries s.os.fs desc.ino dirPath outBytes false with
                | none => rw [hinf2] at h; cases h
                | some entriesShort =>
                  simp only [hinf2] at h ⊢
                  exact ⟨entriesShort,
                    inferGetdents64Entries_perm s.os.fs desc.ino dirPath outBytes false entriesShort hinf2,
                    by simpa [hk] using checkGetdents64Serve_sound s fd desc ret outBytes entriesShort 0 h⟩
              · simp only [hchk, ↓reduceIte] at h ⊢
                exact ⟨entries,
                  inferGetdents64Entries_perm s.os.fs desc.ino dirPath outBytes true entries hinf,
                  by simpa [hk] using checkGetdents64Serve_sound s fd desc ret outBytes entries 0 hchk⟩
          · simp only [hoff, ↓reduceIte] at h; cases h

/-! ## 8. `readlinkat` Relational Checker -/

/-- Check whether `(ret, outBytes)` is a valid `execReadlinkatRel` outcome from `s`. -/
def checkReadlinkatOutcome (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  let dfd      := s.readReg32 Reg.x0
  let pathname := s.readReg64 Reg.x1
  let buf      := s.readReg64 Reg.x2
  let bufsiz   := s.readReg32 Reg.x3
  if bufsiz.sle 0#32 then
    ret == -EINVAL && outBytes.isEmpty
  else
    match readCString s.mem pathname with
    | .errno e  => ret == -e && outBytes.isEmpty
    | .trap _   => false
    | .ok rawPath =>
      match resolveAtPath s.os.fs dfd rawPath (followLast := false) (allowEmpty := true) with
      | .errno e  => ret == -e && outBytes.isEmpty
      | .trap _   => false
      | .ok (_, _, none) => ret == -ENOENT && outBytes.isEmpty
      | .ok (_, _, some targetIno) =>
        match s.os.fs.tree.inodes targetIno with
        | none => ret == -ENOENT && outBytes.isEmpty
        | some inode =>
          match inode.content with
          | .symlink bs =>
            let n := min bufsiz.toNat bs.length
            if !decide (buf.toNat + n ≤ USER_VA_LIMIT) || !s.mem.canWrite buf n then
              if !decide (buf.toNat + n ≤ USER_VA_LIMIT) || !s.mem.canWrite buf 1 then
                ret == EFAULT_RET && outBytes.isEmpty
              else
                false
            else
              ret == BitVec.ofNat 64 n && outBytes == bs.take n
          | .opaqueSymlink len =>
            let n := min bufsiz.toNat len
            if !decide (buf.toNat + n ≤ USER_VA_LIMIT) || !s.mem.canWrite buf n then
              if !decide (buf.toNat + n ≤ USER_VA_LIMIT) || !s.mem.canWrite buf 1 then
                ret == EFAULT_RET && outBytes.isEmpty
              else
                false
            else
              ret == BitVec.ofNat 64 n && outBytes.length == n && !outBytes.contains 0#8
          | _ =>
            ret == (if rawPath.isEmpty then -ENOENT else -EINVAL) && outBytes.isEmpty

/-- Construct the candidate `execReadlinkatRel` post-state for `(ret, outBytes)`. -/
def buildReadlinkatPost (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : State :=
  applySyscallResult s (AsmCore.SyscallResult.retVal
    (s.mem.writeBytes (s.readReg64 Reg.x2) outBytes) s.os ret)

theorem checkReadlinkatOutcome_sound (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (h : checkReadlinkatOutcome s ret outBytes = true) :
    execReadlinkatRel s (buildReadlinkatPost s ret outBytes) := by
  unfold checkReadlinkatOutcome at h
  unfold execReadlinkatRel AsmCore.execReadlinkatRel buildReadlinkatPost
  dsimp only [arm64Abi, arm64Args, CpuState.readReg32] at h ⊢
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  cases hsz : ((s.readReg64 Reg.x3).truncate 32).sle 0#32
  · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hrc : readCString s.mem (s.readReg64 Reg.x1) with
    | errno e =>
      simp only [hrc, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
      rw [h.1, h.2]; rfl
    | trap msg => simp only [hrc] at h; cases h
    | ok rawPath =>
      simp only [hrc] at h ⊢
      cases hres : resolveAtPath s.os.fs ((s.readReg64 Reg.x0).truncate 32) rawPath
          (followLast := false) (allowEmpty := true) with
      | errno e =>
        simp only [hres, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
        rw [h.1, h.2]; rfl
      | trap msg => simp only [hres] at h; cases h
      | ok res =>
        rcases res with ⟨pPath?, tPath?, target?⟩
        cases target? with
        | none =>
          simp only [hres, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
          rw [h.1, h.2]; rfl
        | some targetIno =>
          simp only [hres] at h ⊢
          cases hino : s.os.fs.tree.inodes targetIno with
          | none =>
            simp only [hino, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
            rw [h.1, h.2]; rfl
          | some inode =>
            simp only [hino] at h ⊢
            cases hcont : inode.content with
            | symlink bs =>
              simp only [hcont] at h ⊢
              cases hcw : (!decide ((s.readReg64 Reg.x2).toNat +
                    min ((s.readReg64 Reg.x3).truncate 32).toNat bs.length ≤ USER_VA_LIMIT) ||
                  !s.mem.canWrite (s.readReg64 Reg.x2)
                    (min ((s.readReg64 Reg.x3).truncate 32).toNat bs.length))
              · simp only [hcw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
                rw [h.1, h.2]
              · simp only [hcw, ↓reduceIte] at h ⊢
                cases hcw1 : (!decide ((s.readReg64 Reg.x2).toNat +
                      min ((s.readReg64 Reg.x3).truncate 32).toNat bs.length ≤ USER_VA_LIMIT) ||
                    !s.mem.canWrite (s.readReg64 Reg.x2) 1)
                · simp only [hcw1, Bool.false_eq_true, ↓reduceIte] at h
                · simp only [hcw1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
                  rw [h.1, h.2]; rfl
            | opaqueSymlink len =>
              simp only [hcont] at h ⊢
              cases hcw : (!decide ((s.readReg64 Reg.x2).toNat +
                    min ((s.readReg64 Reg.x3).truncate 32).toNat len ≤ USER_VA_LIMIT) ||
                  !s.mem.canWrite (s.readReg64 Reg.x2)
                    (min ((s.readReg64 Reg.x3).truncate 32).toNat len))
              · simp only [hcw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                  Bool.not_eq_true'] at h ⊢
                have hnoNul : (0#8 : BitVec 8) ∉ outBytes := by
                  intro hmem
                  have hc : outBytes.contains 0#8 = true := List.contains_iff_mem.mpr hmem
                  rw [h.2] at hc; cases hc
                exact ⟨outBytes, h.1.2, hnoNul, by rw [h.1.1]⟩
              · simp only [hcw, ↓reduceIte] at h ⊢
                cases hcw1 : (!decide ((s.readReg64 Reg.x2).toNat +
                      min ((s.readReg64 Reg.x3).truncate 32).toNat len ≤ USER_VA_LIMIT) ||
                    !s.mem.canWrite (s.readReg64 Reg.x2) 1)
                · simp only [hcw1, Bool.false_eq_true, ↓reduceIte] at h
                · simp only [hcw1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
                  rw [h.1, h.2]; rfl
            | file _ | dir | opaqueFile _ =>
              simp only [hcont, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
              rw [h.1, h.2]; rfl
  · simp only [hsz, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
    rw [h.1, h.2]; rfl

/-! ## 9. `ppoll` Relational Checker -/

/-- Decidable boolean checker for `ValidPollRevents fs ufds mem revs`. -/
def validPollReventsBool (fs : FsState) (ufds : BitVec 64) (mem : Memory) :
    List (BitVec 16) → Bool
  | [] => true
  | rev :: rest =>
    let fd := mem.read32 ufds
    let events := mem.read16 (ufds + 4#64)
    let ok :=
      if fd.slt 0#32 then
        rev == 0#16
      else
        match fs.fds (fd.zeroExtend 64) with
        | none => (!decide (fd.toNat < 3) || fs.isStdioClosed fd.toNat) && rev == POLLNVAL
        | some desc =>
          match desc.kind with
          | .oPath => rev == POLLNVAL
          | .socket sock =>
            sock.isPollable &&
              (rev &&& ~~~((events &&& (POLLIN ||| POLLOUT)) ||| POLLERR ||| POLLHUP)) == 0#16
          | _ => false
    ok && validPollReventsBool fs (ufds + 8#64) mem rest

private theorem validPollReventsBool_sound (fs : FsState) (ufds : BitVec 64) (mem : Memory) :
    ∀ revs, validPollReventsBool fs ufds mem revs = true → ValidPollRevents fs ufds mem revs
  | [], _ => trivial
  | rev :: rest, h => by
    unfold validPollReventsBool at h
    unfold ValidPollRevents
    simp only [Bool.and_eq_true] at h
    refine ⟨?_, validPollReventsBool_sound fs (ufds + 8#64) mem rest h.2⟩
    have h1 := h.1
    cases hlt : (mem.read32 ufds).slt 0#32
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      cases hfd : fs.fds ((mem.read32 ufds).zeroExtend 64) with
      | none =>
        simp only [hfd, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1 ⊢
        refine ⟨fun hlt => ?_, h1.2⟩
        rcases h1.1 with hge | hcl
        · exact absurd hlt (by simpa using hge)
        · exact hcl
      | some desc =>
        simp only [hfd] at h1 ⊢
        cases hk : desc.kind with
        | oPath => simpa [hk, beq_iff_eq] using h1
        | socket sock =>
          simp only [hk, Bool.and_eq_true, beq_iff_eq] at h1
          exact h1
        | localFile | localDir | stdio | memfd | devUrandom | eventfd _ | epoll _ | pipeEnd _ _ | custom _ =>
          simp only [hk] at h1; cases h1
    · simp only [hlt, ↓reduceIte] at h1 ⊢
      simpa [beq_iff_eq] using h1

/-- Mirror of `evalPpollEntries` that also records the exact `revents` halfwords written. -/
def evalPpollEntriesWithRevs (fs : FsState) (m : Memory) (ufds : BitVec 64) :
    Nat → Nat → Nat → Option (Memory × Nat × List (BitVec 16))
  | 0, _, count => some (m, count, [])
  | rem + 1, idx, count =>
    let entry := ufds + BitVec.ofNat 64 (idx * 8)
    let fd := m.read32 entry
    let events := m.read16 (entry + 4#64)
    if fd.slt 0#32 then
      match evalPpollEntriesWithRevs fs (m.write16 (entry + 6#64) 0#16) ufds rem (idx + 1) count with
      | some (m', c', rs) => some (m', c', 0#16 :: rs)
      | none => none
    else if (fd != 0#32 && fd != 1#32 && fd != 2#32) || events != 0#16 then
      none
    else
      match fs.fds (fd.zeroExtend 64) with
      | none =>
        if fs.isStdioClosed fd.toNat then
          match evalPpollEntriesWithRevs fs (m.write16 (entry + 6#64) POLLNVAL) ufds rem (idx + 1) (count + 1) with
          | some (m', c', rs) => some (m', c', POLLNVAL :: rs)
          | none => none
        else
          none
      | some desc =>
        if desc.kind == .stdio || desc.kind == .localFile then
          match evalPpollEntriesWithRevs fs (m.write16 (entry + 6#64) 0#16) ufds rem (idx + 1) count with
          | some (m', c', rs) => some (m', c', 0#16 :: rs)
          | none => none
        else
          none

private theorem evalPpollEntriesWithRevs_spec (fs : FsState) (ufds : BitVec 64) :
    ∀ rem m idx count,
      match evalPpollEntriesWithRevs fs m ufds rem idx count with
      | none => evalPpollEntries fs m ufds rem idx count = none
      | some (m', count', revs) =>
        evalPpollEntries fs m ufds rem idx count = some (m', count') ∧
        m' = writePollRevents m (ufds + BitVec.ofNat 64 (idx * 8)) revs ∧
        count' ≤ count + rem
  | 0, m, idx, count => by
    simp [evalPpollEntriesWithRevs, evalPpollEntries, writePollRevents]
  | rem + 1, m, idx, count => by
    unfold evalPpollEntriesWithRevs evalPpollEntries
    have hadr : ufds + BitVec.ofNat 64 (idx * 8) + 8#64 = ufds + BitVec.ofNat 64 ((idx + 1) * 8) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    cases hslt : (m.read32 (ufds + BitVec.ofNat 64 (idx * 8))).slt 0#32
    · simp only [hslt, Bool.false_eq_true, ↓reduceIte]
      cases hbad : ((m.read32 (ufds + BitVec.ofNat 64 (idx * 8)) != 0#32 &&
          m.read32 (ufds + BitVec.ofNat 64 (idx * 8)) != 1#32 &&
          m.read32 (ufds + BitVec.ofNat 64 (idx * 8)) != 2#32) ||
          m.read16 (ufds + BitVec.ofNat 64 (idx * 8) + 4#64) != 0#16)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hfd : fs.fds ((m.read32 (ufds + BitVec.ofNat 64 (idx * 8))).zeroExtend 64) with
        | none =>
          cases hcl : fs.isStdioClosed (m.read32 (ufds + BitVec.ofNat 64 (idx * 8))).toNat
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [↓reduceIte]
            have ih := evalPpollEntriesWithRevs_spec fs ufds rem
              (m.write16 (ufds + BitVec.ofNat 64 (idx * 8) + 6#64) POLLNVAL) (idx + 1) (count + 1)
            cases hrec : evalPpollEntriesWithRevs fs
                (m.write16 (ufds + BitVec.ofNat 64 (idx * 8) + 6#64) POLLNVAL) ufds rem (idx + 1) (count + 1) with
            | none =>
              rw [hrec] at ih
              simpa [hfd] using ih
            | some r =>
              rcases r with ⟨m', c', rs⟩
              rw [hrec] at ih
              rcases ih with ⟨hev, hm, hc⟩
              refine ⟨hev, ?_, by omega⟩
              simpa [writePollRevents, hadr] using hm
        | some desc =>
          cases hok : (desc.kind == .stdio || desc.kind == .localFile)
          · simp only [hok, Bool.false_eq_true, ↓reduceIte]
          · simp only [hok, ↓reduceIte]
            have ih := evalPpollEntriesWithRevs_spec fs ufds rem
              (m.write16 (ufds + BitVec.ofNat 64 (idx * 8) + 6#64) 0#16) (idx + 1) count
            cases hrec : evalPpollEntriesWithRevs fs
                (m.write16 (ufds + BitVec.ofNat 64 (idx * 8) + 6#64) 0#16) ufds rem (idx + 1) count with
            | none =>
              rw [hrec] at ih
              simpa using ih
            | some r =>
              rcases r with ⟨m', c', rs⟩
              rw [hrec] at ih
              rcases ih with ⟨hev, hm, hc⟩
              refine ⟨hev, ?_, by omega⟩
              simpa [writePollRevents, hadr] using hm
      · simp only [↓reduceIte]
    · simp only [hslt, ↓reduceIte]
      have ih := evalPpollEntriesWithRevs_spec fs ufds rem
        (m.write16 (ufds + BitVec.ofNat 64 (idx * 8) + 6#64) 0#16) (idx + 1) count
      cases hrec : evalPpollEntriesWithRevs fs
          (m.write16 (ufds + BitVec.ofNat 64 (idx * 8) + 6#64) 0#16) ufds rem (idx + 1) count with
      | none =>
        rw [hrec] at ih
        simpa using ih
      | some r =>
        rcases r with ⟨m', c', rs⟩
        rw [hrec] at ih
        rcases ih with ⟨hev, hm, hc⟩
        refine ⟨hev, ?_, by omega⟩
        simpa [writePollRevents, hadr] using hm

/-- Post-timespec checker shared by both null and non-null `tsp` branches of `execPpollRel`. -/
def checkPpollPostTsp (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (isZeroTimeout : Bool) : Bool :=
  let ufds       := s.readReg64 Reg.x0
  let nfds       := (s.readReg32 Reg.x1).toNat
  let tsp        := s.readReg64 Reg.x2
  let sigmask    := s.readReg64 Reg.x3
  let sigsetsize := s.readReg64 Reg.x4
  let tspWriteOk : Bool :=
    tsp == 0#64 || isZeroTimeout || s.mem.canWrite tsp 16 || !s.mem.canWrite tsp 1
  if sigmask != 0#64 && sigsetsize != 8#64 then
    ret == -EINVAL && outBytes.isEmpty
  else if sigmask != 0#64 then
    if !decide (sigmask.toNat + 8 ≤ 2 ^ 64) || !s.mem.allPerm (·.r) sigmask 8 then
      ret == EFAULT_RET && outBytes.isEmpty
    else
      false
  else if !tspWriteOk then
    false
  else if nfds > FsState.maxOpenFds then
    ret == -EINVAL && outBytes.isEmpty
  else if nfds == 0 then
    if !decide (ufds.toNat ≤ USER_VA_LIMIT) then
      ret == EFAULT_RET && outBytes.isEmpty
    else if isZeroTimeout then
      ret == 0#64 && outBytes.isEmpty
    else if tsp == 0#64 then
      false
    else
      (ret == 0#64 || ret == -EINTR) && outBytes.isEmpty
  else if !decide (ufds.toNat + nfds * 8 ≤ 2 ^ 64) || !s.mem.allPerm (·.r) ufds (nfds * 8) then
    ret == EFAULT_RET && outBytes.isEmpty
  else if !s.mem.canRead ufds (nfds * 8) then
    false
  else
    let checkRunRel : Bool :=
      let allRelOk := (List.range nfds).all fun i =>
        let entry := ufds + BitVec.ofNat 64 (i * 8)
        let fd := s.mem.read32 entry
        let events := s.mem.read16 (entry + 4#64)
        if fd.slt 0#32 then true
        else
          match s.os.fs.fds (fd.zeroExtend 64) with
          | none => !decide (fd.toNat < 3) || s.os.fs.isStdioClosed fd.toNat
          | some desc =>
            match desc.kind with
            | .oPath => true
            | .socket sock =>
              sock.isPollable &&
                (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
            | _ => false
      let hasPollableSock := (List.range nfds).any fun i =>
        let fd := s.mem.read32 (ufds + BitVec.ofNat 64 (i * 8))
        if fd.slt 0#32 then false
        else
          match s.os.fs.fds (fd.zeroExtend 64) with
          | some desc =>
            match desc.kind with
            | .socket sock => sock.isPollable
            | _ => false
          | none => false
      if allRelOk && hasPollableSock then
        if !allPpollReventsWritable s.mem ufds nfds then
          if !anyPpollReventsWritable s.mem ufds nfds then
            ret == EFAULT_RET && outBytes.isEmpty
          else
            false
        else
          let revs := decodeLE16List outBytes
          let okRevs := outBytes.length == 2 * nfds &&
            validPollReventsBool s.os.fs ufds s.mem revs &&
            ret == BitVec.ofNat 64 (revs.countP (· != 0#16))
          let okEintr := ret == -EINTR &&
            (outBytes.isEmpty || outBytes == List.replicate (2 * nfds) 0#8)
          if isZeroTimeout then
            okRevs
          else if tsp == 0#64 then
            okEintr || (okRevs && decide (revs.countP (· != 0#16) > 0))
          else
            okEintr || okRevs
      else
        false
    if isZeroTimeout then
      match evalPpollEntriesWithRevs s.os.fs s.mem ufds nfds 0 0 with
      | some (_, count, expRevs) =>
        if !allPpollReventsWritable s.mem ufds nfds then
          if !anyPpollReventsWritable s.mem ufds nfds then
            ret == EFAULT_RET && outBytes.isEmpty
          else
            false
        else
          ret == BitVec.ofNat 64 count && outBytes.length == 2 * nfds &&
            decodeLE16List outBytes == expRevs
      | none => checkRunRel
    else
      checkRunRel

/-- Check whether `(ret, outBytes)` is a valid `execPpollRel` outcome from `s`.
    `outBytes` holds the `2 * nfds` little-endian `revents` bytes (or empty on error). -/
def checkPpollOutcome (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  let tsp := s.readReg64 Reg.x2
  if tsp == 0#64 then
    checkPpollPostTsp s ret outBytes false
  else
    match readTimespec s.mem tsp with
    | .errno e => ret == -e && outBytes.isEmpty
    | .trap _ => false
    | .ok (tvSec, tvNsec) =>
      if tvSec.slt 0#64 || tvNsec.slt 0#64 || !decide (tvNsec.toNat < NSEC_PER_SEC) then
        ret == -EINVAL && outBytes.isEmpty
      else
        checkPpollPostTsp s ret outBytes (tvSec == 0#64 && tvNsec == 0#64)

/-- Determine whether `buildPpollPost` should write remaining timeout `(tvSec, tvNsec)` back to
    `tsp` (when `tsp != 0`, `sigmask == 0`, the input timespec is valid and positive, and `tsp` is
    16-byte writable). -/
def ppollTspWriteback (s : State) : Option (BitVec 64 × BitVec 64) :=
  let tsp     := s.readReg64 Reg.x2
  let sigmask := s.readReg64 Reg.x3
  if tsp == 0#64 || sigmask != 0#64 then
    none
  else
    match readTimespec s.mem tsp with
    | .ok (tvSec, tvNsec) =>
      if tvSec.slt 0#64 || tvNsec.slt 0#64 || !decide (tvNsec.toNat < NSEC_PER_SEC) ||
          (tvSec == 0#64 && tvNsec == 0#64) then
        none
      else if s.mem.canWrite tsp 16 then
        some (tvSec, tvNsec)
      else
        none
    | _ => none

/-- Construct the candidate `execPpollRel` post-state for `(ret, outBytes)`. -/
def buildPpollPost (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : State :=
  let ufds := s.readReg64 Reg.x0
  let nfds := (s.readReg32 Reg.x1).toNat
  let mem1 :=
    if ret == -EINTR then
      writePollRevents s.mem ufds (List.replicate nfds 0#16)
    else
      writePollRevents s.mem ufds (decodeLE16List outBytes)
  let mem2 :=
    match ppollTspWriteback s with
    | some (tvSec, tvNsec) =>
      mem1.writeBytes (s.readReg64 Reg.x2) (leBytes64 tvSec ++ leBytes64 tvNsec)
    | none => mem1
  applySyscallResult s (AsmCore.SyscallResult.retVal mem2 s.os ret)

private theorem ppollFinishTsp_of_mem1 (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool) (m1 : Memory) (ret' : BitVec 64)
    (htspSpec :
      (s.readReg64 Reg.x2 == 0#64) = true ∨
      (readTimespec s.mem (s.readReg64 Reg.x2) = .ok (tvSec, tvNsec) ∧
       tvSec.slt 0#64 = false ∧ tvNsec.slt 0#64 = false ∧ tvNsec.toNat < NSEC_PER_SEC ∧
       isZeroTimeout = (tvSec == 0#64 && tvNsec == 0#64)))
    (hsm0 : (s.readReg64 Reg.x3 != 0#64) = false)
    (htspOk : (s.readReg64 Reg.x2 == 0#64 || isZeroTimeout ||
      s.mem.canWrite (s.readReg64 Reg.x2) 16 || !s.mem.canWrite (s.readReg64 Reg.x2) 1) = true)
    (hret : ret = ret')
    (hm1 : (if ret == -EINTR then
        writePollRevents s.mem (s.readReg64 Reg.x0) (List.replicate ((s.readReg64 Reg.x1).truncate 32).toNat 0#16)
      else
        writePollRevents s.mem (s.readReg64 Reg.x0) (decodeLE16List outBytes)) = m1) :
    let tsp := s.readReg64 Reg.x2
    let post := fun r => buildPpollPost s ret outBytes = applySyscallResult s r
    if tsp == 0#64 || isZeroTimeout then
      post (AsmCore.SyscallResult.retVal m1 s.os ret')
    else if !s.mem.canWrite tsp 16 then
      if !s.mem.canWrite tsp 1 then
        post (AsmCore.SyscallResult.retVal m1 s.os ret')
      else
        post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll partial tsp writeback fault")
    else
      ∃ remSec remNsec : BitVec 64,
        !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
        (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
        post (AsmCore.SyscallResult.retVal
          (m1.writeBytes tsp (leBytes64 remSec ++ leBytes64 remNsec)) s.os ret') := by
  dsimp only
  cases h0 : (s.readReg64 Reg.x2 == 0#64 || isZeroTimeout)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_false_iff] at h0
    rcases htspSpec with htsp0 | ⟨hts, hsec, hnsec, hbound, hiz⟩
    · rw [h0.1] at htsp0; cases htsp0
    · have hwb : ppollTspWriteback s =
          if s.mem.canWrite (s.readReg64 Reg.x2) 16 then some (tvSec, tvNsec) else none := by
        unfold ppollTspWriteback
        simp only [h0.1, hsm0, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hts, hsec, hnsec,
          hbound, decide_true, Bool.not_true, ← hiz, h0.2]
      cases hcw : s.mem.canWrite (s.readReg64 Reg.x2) 16
      · simp only [Bool.not_false, ↓reduceIte]
        have hcw1 : (!s.mem.canWrite (s.readReg64 Reg.x2) 1) = true := by
          simp only [h0.1, h0.2, hcw, Bool.false_or] at htspOk
          exact htspOk
        simp only [hcw1, ↓reduceIte]
        unfold buildPpollPost; dsimp only [CpuState.readReg32]
        rw [hwb, hcw, hm1, hret]; rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ⟨tvSec, tvNsec, ?_, ?_, hbound, Or.inr ⟨rfl, ?_⟩, ?_⟩
        · simp [hsec]
        · simp [hnsec]
        · simp [BitVec.slt]
        · unfold buildPpollPost; dsimp only [CpuState.readReg32]
          rw [hwb, hcw, hm1, hret]; rfl
  · simp only [↓reduceIte]
    have hwb : ppollTspWriteback s = none := by
      unfold ppollTspWriteback
      simp only [Bool.or_eq_true] at h0
      rcases h0 with htsp0 | hiz
      · simp only [htsp0, Bool.true_or, ↓reduceIte]
      · cases ht0 : (s.readReg64 Reg.x2 == 0#64)
        · rcases htspSpec with htsp0' | ⟨hts, hsec, hnsec, hbound, hizEq⟩
          · rw [ht0] at htsp0'; cases htsp0'
          · simp only [ht0, hsm0, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hts, ← hizEq, hiz,
              Bool.or_true, ↓reduceIte]
        · simp only [ht0, Bool.true_or, ↓reduceIte]
    unfold buildPpollPost; dsimp only [CpuState.readReg32]
    rw [hwb, hm1, hret]

private theorem checkPpollOutcome_sound_postTsp (s : State) (ret : BitVec 64)
    (outBytes : List (BitVec 8)) (tvSec tvNsec : BitVec 64) (isZeroTimeout : Bool)
    (htspSpec :
      (s.readReg64 Reg.x2 == 0#64) = true ∨
      (readTimespec s.mem (s.readReg64 Reg.x2) = .ok (tvSec, tvNsec) ∧
       tvSec.slt 0#64 = false ∧ tvNsec.slt 0#64 = false ∧ tvNsec.toNat < NSEC_PER_SEC ∧
       isZeroTimeout = (tvSec == 0#64 && tvNsec == 0#64)))
    (h : checkPpollPostTsp s ret outBytes isZeroTimeout = true) :
    let ufds       := s.readReg64 Reg.x0
    let nfds       := ((s.readReg64 Reg.x1).truncate 32).toNat
    let tsp        := s.readReg64 Reg.x2
    let sigmask    := s.readReg64 Reg.x3
    let sigsetsize := s.readReg64 Reg.x4
    let post       := fun r => buildPpollPost s ret outBytes = applySyscallResult s r
    let finishTsp (iz : Bool) (m1 : Memory) (ret' : BitVec 64) : Prop :=
      if tsp == 0#64 || iz then
        post (AsmCore.SyscallResult.retVal m1 s.os ret')
      else if !s.mem.canWrite tsp 16 then
        if !s.mem.canWrite tsp 1 then
          post (AsmCore.SyscallResult.retVal m1 s.os ret')
        else
          post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll partial tsp writeback fault")
      else
        ∃ remSec remNsec : BitVec 64,
          !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
          (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
          post (AsmCore.SyscallResult.retVal
            (m1.writeBytes tsp (leBytes64 remSec ++ leBytes64 remNsec)) s.os ret')
    if sigmask != 0#64 && sigsetsize != 8#64 then
      post (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL))
    else if sigmask != 0#64 then
      if !decide (sigmask.toNat + 8 ≤ 2 ^ 64) || !s.mem.allPerm (·.r) sigmask 8 then
        post (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET)
      else
        post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (non-null sigmask)")
    else if nfds > FsState.maxOpenFds then
      finishTsp isZeroTimeout s.mem (-EINVAL)
    else if nfds == 0 then
      if !decide (ufds.toNat ≤ USER_VA_LIMIT) then
        finishTsp isZeroTimeout s.mem EFAULT_RET
      else if isZeroTimeout then
        post (AsmCore.SyscallResult.retVal s.mem s.os 0#64)
      else if tsp == 0#64 then
        post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (null timeout)")
      else
        finishTsp false s.mem 0#64 ∨
        finishTsp false s.mem (-EINTR)
    else if !decide (ufds.toNat + nfds * 8 ≤ 2 ^ 64) || !s.mem.allPerm (·.r) ufds (nfds * 8) then
      finishTsp isZeroTimeout s.mem EFAULT_RET
    else if !s.mem.canRead ufds (nfds * 8) then
      post (AsmCore.SyscallResult.trap s.mem s.os "ppoll ufds in lazy-free memory")
    else
      let runRel : Prop :=
        let allRelOk := (List.range nfds).all fun i =>
          let entry := ufds + BitVec.ofNat 64 (i * 8)
          let fd := s.mem.read32 entry
          let events := s.mem.read16 (entry + 4#64)
          if fd.slt 0#32 then true
          else
            match s.os.fs.fds (fd.zeroExtend 64) with
            | none => !decide (fd.toNat < 3) || s.os.fs.isStdioClosed fd.toNat
            | some desc =>
              match desc.kind with
              | .oPath => true
              | .socket sock =>
                sock.isPollable &&
                  (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
              | _ => false
        let hasPollableSock := (List.range nfds).any fun i =>
          let fd := s.mem.read32 (ufds + BitVec.ofNat 64 (i * 8))
          if fd.slt 0#32 then false
          else
            match s.os.fs.fds (fd.zeroExtend 64) with
            | some desc =>
              match desc.kind with
              | .socket sock => sock.isPollable
              | _ => false
            | none => false
        if allRelOk && hasPollableSock then
          if !allPpollReventsWritable s.mem ufds nfds then
            if !anyPpollReventsWritable s.mem ufds nfds then
              finishTsp isZeroTimeout s.mem EFAULT_RET
            else
              post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll partial revents fault")
          else if isZeroTimeout then
            ∃ revs : List (BitVec 16),
              revs.length = nfds ∧
              ValidPollRevents s.os.fs ufds s.mem revs ∧
              post (AsmCore.SyscallResult.retVal (writePollRevents s.mem ufds revs) s.os
                (BitVec.ofNat 64 (revs.countP (· != 0#16))))
          else if tsp == 0#64 then
            post (AsmCore.SyscallResult.retVal
              (writePollRevents s.mem ufds (List.replicate nfds 0#16)) s.os (-EINTR)) ∨
            ∃ revs : List (BitVec 16),
              revs.length = nfds ∧
              ValidPollRevents s.os.fs ufds s.mem revs ∧
              revs.countP (· != 0#16) > 0 ∧
              post (AsmCore.SyscallResult.retVal (writePollRevents s.mem ufds revs) s.os
                (BitVec.ofNat 64 (revs.countP (· != 0#16))))
          else
            finishTsp false (writePollRevents s.mem ufds (List.replicate nfds 0#16)) (-EINTR) ∨
            ∃ revs : List (BitVec 16),
              revs.length = nfds ∧
              ValidPollRevents s.os.fs ufds s.mem revs ∧
              finishTsp false (writePollRevents s.mem ufds revs)
                (BitVec.ofNat 64 (revs.countP (· != 0#16)))
        else if tsp == 0#64 then
          post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (null timeout)")
        else if !isZeroTimeout then
          post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (non-zero timeout)")
        else
          post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll")
      if isZeroTimeout then
        match evalPpollEntries s.os.fs s.mem ufds nfds 0 0 with
        | some (m', count) =>
          if !allPpollReventsWritable s.mem ufds nfds then
            if !anyPpollReventsWritable s.mem ufds nfds then
              post (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET)
            else
              post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll partial revents fault")
          else
            post (AsmCore.SyscallResult.retVal m' s.os (BitVec.ofNat 64 count))
        | none => runRel
      else
        runRel := by
  unfold checkPpollPostTsp at h
  dsimp only [CpuState.readReg32] at h ⊢
  cases hsm1 : (s.readReg64 Reg.x3 != 0#64 && s.readReg64 Reg.x4 != 8#64)
  · simp only [hsm1, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hsm2 : (s.readReg64 Reg.x3 != 0#64)
    · simp only [hsm2, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases htspOk : (s.readReg64 Reg.x2 == 0#64 || isZeroTimeout ||
          s.mem.canWrite (s.readReg64 Reg.x2) 16 || !s.mem.canWrite (s.readReg64 Reg.x2) 1)
      · simp only [htspOk, Bool.not_false, ↓reduceIte] at h; cases h
      · simp only [htspOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hwbZero : isZeroTimeout = true → ppollTspWriteback s = none := by
          intro hiz
          unfold ppollTspWriteback
          cases ht0 : (s.readReg64 Reg.x2 == 0#64)
          · rcases htspSpec with htsp0' | ⟨hts, _, _, _, hizEq⟩
            · rw [ht0] at htsp0'; cases htsp0'
            · simp only [ht0, hsm2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hts, ← hizEq,
                hiz, Bool.or_true, ↓reduceIte]
          · simp only [ht0, Bool.true_or, ↓reduceIte]
        have hwbTsp0 : (s.readReg64 Reg.x2 == 0#64) = true → ppollTspWriteback s = none := by
          intro ht0; unfold ppollTspWriteback; simp only [ht0, Bool.true_or, ↓reduceIte]
        by_cases hmax : ((s.readReg64 Reg.x1).truncate 32).toNat > FsState.maxOpenFds
        · simp only [hmax, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
          exact ppollFinishTsp_of_mem1 s ret outBytes tvSec tvNsec isZeroTimeout s.mem (-EINVAL)
            htspSpec hsm2 htspOk h.1 (by rw [h.1, h.2]; rfl)
        · simp only [hmax, ↓reduceIte] at h ⊢
          have hnfdsLe : ((s.readReg64 Reg.x1).truncate 32).toNat ≤ FsState.maxOpenFds := Nat.le_of_not_lt hmax
          cases hzero : (((s.readReg64 Reg.x1).truncate 32).toNat == 0)
          · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hufd : (!decide ((s.readReg64 Reg.x0).toNat +
                  ((s.readReg64 Reg.x1).truncate 32).toNat * 8 ≤ 2 ^ 64) ||
                !s.mem.allPerm (·.r) (s.readReg64 Reg.x0) (((s.readReg64 Reg.x1).truncate 32).toNat * 8))
            · simp only [hufd, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hcr : !s.mem.canRead (s.readReg64 Reg.x0) (((s.readReg64 Reg.x1).truncate 32).toNat * 8)
              · simp only [hcr, Bool.false_eq_true, ↓reduceIte] at h ⊢
                have handleRunRel :
                    (let allRelOk := (List.range ((s.readReg64 Reg.x1).truncate 32).toNat).all fun i =>
                      let entry := s.readReg64 Reg.x0 + BitVec.ofNat 64 (i * 8)
                      let fd := s.mem.read32 entry
                      let events := s.mem.read16 (entry + 4#64)
                      if fd.slt 0#32 then true
                      else
                        match s.os.fs.fds (fd.zeroExtend 64) with
                        | none => !decide (fd.toNat < 3) || s.os.fs.isStdioClosed fd.toNat
                        | some desc =>
                          match desc.kind with
                          | .oPath => true
                          | .socket sock =>
                            sock.isPollable &&
                              (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
                          | _ => false
                     let hasPollableSock := (List.range ((s.readReg64 Reg.x1).truncate 32).toNat).any fun i =>
                      let fd := s.mem.read32 (s.readReg64 Reg.x0 + BitVec.ofNat 64 (i * 8))
                      if fd.slt 0#32 then false
                      else
                        match s.os.fs.fds (fd.zeroExtend 64) with
                        | some desc =>
                          match desc.kind with
                          | .socket sock => sock.isPollable
                          | _ => false
                        | none => false
                     if allRelOk && hasPollableSock then
                       if !allPpollReventsWritable s.mem (s.readReg64 Reg.x0) ((s.readReg64 Reg.x1).truncate 32).toNat then
                         if !anyPpollReventsWritable s.mem (s.readReg64 Reg.x0) ((s.readReg64 Reg.x1).truncate 32).toNat then
                           ret == EFAULT_RET && outBytes.isEmpty
                         else false
                       else
                         let revs := decodeLE16List outBytes
                         let okRevs := outBytes.length == 2 * ((s.readReg64 Reg.x1).truncate 32).toNat &&
                           validPollReventsBool s.os.fs (s.readReg64 Reg.x0) s.mem revs &&
                           ret == BitVec.ofNat 64 (revs.countP (· != 0#16))
                         let okEintr := ret == -EINTR &&
                           (outBytes.isEmpty || outBytes == List.replicate (2 * ((s.readReg64 Reg.x1).truncate 32).toNat) 0#8)
                         if isZeroTimeout then okRevs
                         else if s.readReg64 Reg.x2 == 0#64 then
                           okEintr || (okRevs && decide (revs.countP (· != 0#16) > 0))
                         else okEintr || okRevs
                     else false) = true →
                    (let tsp := s.readReg64 Reg.x2
                     let post := fun r => buildPpollPost s ret outBytes = applySyscallResult s r
                     let finishTsp (iz : Bool) (m1 : Memory) (ret' : BitVec 64) : Prop :=
                       if tsp == 0#64 || iz then
                         post (AsmCore.SyscallResult.retVal m1 s.os ret')
                       else if !s.mem.canWrite tsp 16 then
                         if !s.mem.canWrite tsp 1 then
                           post (AsmCore.SyscallResult.retVal m1 s.os ret')
                         else
                           post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll partial tsp writeback fault")
                       else
                         ∃ remSec remNsec : BitVec 64,
                           !remSec.slt 0#64 ∧ !remNsec.slt 0#64 ∧ remNsec.toNat < NSEC_PER_SEC ∧
                           (remSec.slt tvSec ∨ (remSec = tvSec ∧ !tvNsec.slt remNsec)) ∧
                           post (AsmCore.SyscallResult.retVal
                             (m1.writeBytes tsp (leBytes64 remSec ++ leBytes64 remNsec)) s.os ret')
                     let allRelOk := (List.range ((s.readReg64 Reg.x1).truncate 32).toNat).all fun i =>
                      let entry := s.readReg64 Reg.x0 + BitVec.ofNat 64 (i * 8)
                      let fd := s.mem.read32 entry
                      let events := s.mem.read16 (entry + 4#64)
                      if fd.slt 0#32 then true
                      else
                        match s.os.fs.fds (fd.zeroExtend 64) with
                        | none => !decide (fd.toNat < 3) || s.os.fs.isStdioClosed fd.toNat
                        | some desc =>
                          match desc.kind with
                          | .oPath => true
                          | .socket sock =>
                            sock.isPollable &&
                              (events &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
                          | _ => false
                     let hasPollableSock := (List.range ((s.readReg64 Reg.x1).truncate 32).toNat).any fun i =>
                      let fd := s.mem.read32 (s.readReg64 Reg.x0 + BitVec.ofNat 64 (i * 8))
                      if fd.slt 0#32 then false
                      else
                        match s.os.fs.fds (fd.zeroExtend 64) with
                        | some desc =>
                          match desc.kind with
                          | .socket sock => sock.isPollable
                          | _ => false
                        | none => false
                     if allRelOk && hasPollableSock then
                       if !allPpollReventsWritable s.mem (s.readReg64 Reg.x0) ((s.readReg64 Reg.x1).truncate 32).toNat then
                         if !anyPpollReventsWritable s.mem (s.readReg64 Reg.x0) ((s.readReg64 Reg.x1).truncate 32).toNat then
                           finishTsp isZeroTimeout s.mem EFAULT_RET
                         else
                           post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll partial revents fault")
                       else if isZeroTimeout then
                         ∃ revs : List (BitVec 16),
                           revs.length = ((s.readReg64 Reg.x1).truncate 32).toNat ∧
                           ValidPollRevents s.os.fs (s.readReg64 Reg.x0) s.mem revs ∧
                           post (AsmCore.SyscallResult.retVal (writePollRevents s.mem (s.readReg64 Reg.x0) revs) s.os
                             (BitVec.ofNat 64 (revs.countP (· != 0#16))))
                       else if tsp == 0#64 then
                         post (AsmCore.SyscallResult.retVal
                           (writePollRevents s.mem (s.readReg64 Reg.x0) (List.replicate ((s.readReg64 Reg.x1).truncate 32).toNat 0#16)) s.os (-EINTR)) ∨
                         ∃ revs : List (BitVec 16),
                           revs.length = ((s.readReg64 Reg.x1).truncate 32).toNat ∧
                           ValidPollRevents s.os.fs (s.readReg64 Reg.x0) s.mem revs ∧
                           revs.countP (· != 0#16) > 0 ∧
                           post (AsmCore.SyscallResult.retVal (writePollRevents s.mem (s.readReg64 Reg.x0) revs) s.os
                             (BitVec.ofNat 64 (revs.countP (· != 0#16))))
                       else
                         finishTsp false (writePollRevents s.mem (s.readReg64 Reg.x0) (List.replicate ((s.readReg64 Reg.x1).truncate 32).toNat 0#16)) (-EINTR) ∨
                         ∃ revs : List (BitVec 16),
                           revs.length = ((s.readReg64 Reg.x1).truncate 32).toNat ∧
                           ValidPollRevents s.os.fs (s.readReg64 Reg.x0) s.mem revs ∧
                           finishTsp false (writePollRevents s.mem (s.readReg64 Reg.x0) revs)
                             (BitVec.ofNat 64 (revs.countP (· != 0#16)))
                     else if tsp == 0#64 then
                       post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (null timeout)")
                     else if !isZeroTimeout then
                       post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll (non-zero timeout)")
                     else
                       post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled ppoll")) := by
                  intro hr
                  dsimp only at hr ⊢
                  split at hr
                  · rename_i hrel
                    simp only [hrel, ↓reduceIte]
                    cases hallw : !allPpollReventsWritable s.mem (s.readReg64 Reg.x0) ((s.readReg64 Reg.x1).truncate 32).toNat
                    · simp only [hallw, Bool.false_eq_true, ↓reduceIte] at hr ⊢
                      have hokRevsCore :
                          (outBytes.length == 2 * ((s.readReg64 Reg.x1).truncate 32).toNat &&
                            validPollReventsBool s.os.fs (s.readReg64 Reg.x0) s.mem (decodeLE16List outBytes) &&
                            ret == BitVec.ofNat 64 ((decodeLE16List outBytes).countP (· != 0#16))) = true →
                          (decodeLE16List outBytes).length = ((s.readReg64 Reg.x1).truncate 32).toNat ∧
                          ValidPollRevents s.os.fs (s.readReg64 Reg.x0) s.mem (decodeLE16List outBytes) ∧
                          ret = BitVec.ofNat 64 ((decodeLE16List outBytes).countP (· != 0#16)) ∧
                          (ret == -EINTR) = false := by
                        intro hok
                        simp only [Bool.and_eq_true, beq_iff_eq] at hok
                        rcases hok with ⟨⟨hlen, hval⟩, hret⟩
                        have hrlen : (decodeLE16List outBytes).length = ((s.readReg64 Reg.x1).truncate 32).toNat := by
                          unfold decodeLE16List
                          rw [decodeLE16ListAux_length, hlen]
                          omega
                        have hcntLe : (decodeLE16List outBytes).countP (· != 0#16) ≤ FsState.maxOpenFds := by
                          have h1 := List.countP_le_length (p := (· != 0#16)) (l := decodeLE16List outBytes)
                          omega
                        have hne : (ret == -EINTR) = false := by
                          rw [hret]; exact ofNat_ne_neg_eintr hcntLe
                        exact ⟨hrlen, validPollReventsBool_sound _ _ _ _ hval, hret, hne⟩
                      cases hiz : isZeroTimeout
                      · simp only [hiz, Bool.false_eq_true, ↓reduceIte] at hr ⊢
                        cases htsp0 : (s.readReg64 Reg.x2 == 0#64)
                        · simp only [htsp0, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hr ⊢
                          rcases hr with heintr | hok
                          · simp only [Bool.and_eq_true, beq_iff_eq] at heintr
                            left
                            simpa [htsp0] using ppollFinishTsp_of_mem1 s ret outBytes tvSec tvNsec false
                              (writePollRevents s.mem (s.readReg64 Reg.x0) (List.replicate ((s.readReg64 Reg.x1).truncate 32).toNat 0#16))
                              (-EINTR) (by simpa [hiz] using htspSpec) hsm2 (by simpa [hiz] using htspOk)
                              heintr.1 (by rw [heintr.1]; rfl)
                          · right
                            rcases hokRevsCore hok with ⟨hl, hv, hret, hne⟩
                            refine ⟨decodeLE16List outBytes, hl, hv, ?_⟩
                            simpa [htsp0] using ppollFinishTsp_of_mem1 s ret outBytes tvSec tvNsec false
                              (writePollRevents s.mem (s.readReg64 Reg.x0) (decodeLE16List outBytes))
                              (BitVec.ofNat 64 ((decodeLE16List outBytes).countP (· != 0#16)))
                              (by simpa [hiz] using htspSpec) hsm2 (by simpa [hiz] using htspOk)
                              hret (by rw [hne]; rfl)
                        · simp only [htsp0, ↓reduceIte, Bool.or_eq_true] at hr ⊢
                          rcases hr with heintr | hok
                          · simp only [Bool.and_eq_true, beq_iff_eq] at heintr
                            left; unfold buildPpollPost; dsimp only [CpuState.readReg32]
                            rw [hwbTsp0 htsp0, heintr.1]; rfl
                          · right
                            rw [Bool.and_eq_true, decide_eq_true_eq] at hok
                            rcases hokRevsCore hok.1 with ⟨hl, hv, hret, hne⟩
                            refine ⟨decodeLE16List outBytes, hl, hv, hok.2, ?_⟩
                            unfold buildPpollPost; dsimp only [CpuState.readReg32]
                            rw [hwbTsp0 htsp0, hne, hret]; rfl
                      · simp only [hiz, ↓reduceIte] at hr ⊢
                        rcases hokRevsCore hr with ⟨hl, hv, hret, hne⟩
                        refine ⟨decodeLE16List outBytes, hl, hv, ?_⟩
                        unfold buildPpollPost; dsimp only [CpuState.readReg32]
                        rw [hwbZero hiz, hne, hret]; rfl
                    · simp only [hallw, ↓reduceIte] at hr ⊢
                      cases hanyw : !anyPpollReventsWritable s.mem (s.readReg64 Reg.x0) ((s.readReg64 Reg.x1).truncate 32).toNat
                      · simp only [hanyw, Bool.false_eq_true, ↓reduceIte] at hr
                      · simp only [hanyw, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hr ⊢
                        exact ppollFinishTsp_of_mem1 s ret outBytes tvSec tvNsec isZeroTimeout s.mem EFAULT_RET
                          htspSpec hsm2 htspOk hr.1 (by rw [hr.1, hr.2]; rfl)
                  · cases hr
                cases hiz : isZeroTimeout
                · simp only [hiz, Bool.false_eq_true, ↓reduceIte] at h handleRunRel ⊢
                  exact handleRunRel h
                · simp only [hiz, ↓reduceIte] at h handleRunRel ⊢
                  have hspec := evalPpollEntriesWithRevs_spec s.os.fs (s.readReg64 Reg.x0)
                    ((s.readReg64 Reg.x1).truncate 32).toNat s.mem 0 0
                  cases hev : evalPpollEntriesWithRevs s.os.fs s.mem (s.readReg64 Reg.x0)
                      ((s.readReg64 Reg.x1).truncate 32).toNat 0 0 with
                  | some res =>
                    rcases res with ⟨m', count, expRevs⟩
                    rw [hev] at hspec h
                    rcases hspec with ⟨hevEq, hmEq, hcLe⟩
                    rw [hevEq]
                    simp only [] at h ⊢
                    cases hallw : !allPpollReventsWritable s.mem (s.readReg64 Reg.x0) ((s.readReg64 Reg.x1).truncate 32).toNat
                    · simp only [hallw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
                      rcases h with ⟨⟨hret, _⟩, hrevs⟩
                      have hne : (ret == -EINTR) = false := by
                        rw [hret]; exact ofNat_ne_neg_eintr (by omega)
                      unfold buildPpollPost; dsimp only [CpuState.readReg32]
                      rw [hwbZero hiz, hne, hret, hrevs]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      have hmEq' : m' = writePollRevents s.mem (s.readReg64 Reg.x0) expRevs := by
                        simpa using hmEq
                      rw [hmEq']
                    · simp only [hallw, ↓reduceIte] at h ⊢
                      cases hanyw : !anyPpollReventsWritable s.mem (s.readReg64 Reg.x0) ((s.readReg64 Reg.x1).truncate 32).toNat
                      · simp only [hanyw, Bool.false_eq_true, ↓reduceIte] at h
                      · simp only [hanyw, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
                        unfold buildPpollPost; dsimp only [CpuState.readReg32]
                        rw [hwbZero hiz, h.1, h.2]; rfl
                  | none =>
                    rw [hev] at hspec h
                    rw [hspec]
                    exact handleRunRel h
              · simp only [hcr, ↓reduceIte] at h; cases h
            · simp only [hufd, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
              exact ppollFinishTsp_of_mem1 s ret outBytes tvSec tvNsec isZeroTimeout s.mem EFAULT_RET
                htspSpec hsm2 htspOk h.1 (by rw [h.1, h.2]; rfl)
          · simp only [hzero, ↓reduceIte] at h ⊢
            have hnfds0 : ((s.readReg64 Reg.x1).truncate 32).toNat = 0 := by simpa [beq_iff_eq] using hzero
            cases hlim : !decide ((s.readReg64 Reg.x0).toNat ≤ USER_VA_LIMIT)
            · simp only [hlim, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hiz : isZeroTimeout
              · simp only [hiz, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases htsp0 : (s.readReg64 Reg.x2 == 0#64)
                · simp only [htsp0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
                    beq_iff_eq, List.isEmpty_iff] at h ⊢
                  rcases h with ⟨h0 | heintr, hout⟩
                  · left
                    simpa [htsp0] using ppollFinishTsp_of_mem1 s ret outBytes tvSec tvNsec false s.mem 0#64
                      (by simpa [hiz] using htspSpec) hsm2 (by simpa [hiz] using htspOk)
                      h0 (by rw [h0, hout]; rfl)
                  · right
                    simpa [htsp0] using ppollFinishTsp_of_mem1 s ret outBytes tvSec tvNsec false s.mem (-EINTR)
                      (by simpa [hiz] using htspSpec) hsm2 (by simpa [hiz] using htspOk)
                      heintr (by rw [heintr, hnfds0]; rfl)
                · simp only [htsp0, ↓reduceIte] at h; cases h
              · simp only [hiz, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
                unfold buildPpollPost; dsimp only [CpuState.readReg32]
                rw [hwbZero hiz, h.1, h.2]; rfl
            · simp only [hlim, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
              exact ppollFinishTsp_of_mem1 s ret outBytes tvSec tvNsec isZeroTimeout s.mem EFAULT_RET
                htspSpec hsm2 htspOk h.1 (by rw [h.1, h.2]; rfl)
    · simp only [hsm2, ↓reduceIte] at h ⊢
      have hwb : ppollTspWriteback s = none := by
        unfold ppollTspWriteback; simp only [hsm2, Bool.or_true, ↓reduceIte]
      cases hsmr : (!decide ((s.readReg64 Reg.x3).toNat + 8 ≤ 2 ^ 64) || !s.mem.allPerm (·.r) (s.readReg64 Reg.x3) 8)
      · simp only [hsmr, Bool.false_eq_true, ↓reduceIte] at h
      · simp only [hsmr, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
        unfold buildPpollPost; dsimp only [CpuState.readReg32]
        rw [hwb, h.1, h.2]; rfl
  · simp only [hsm1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
    have hsmNe : (s.readReg64 Reg.x3 != 0#64) = true := (Bool.and_eq_true _ _).mp hsm1 |>.1
    have hwb : ppollTspWriteback s = none := by
      unfold ppollTspWriteback; simp only [hsmNe, Bool.or_true, ↓reduceIte]
    unfold buildPpollPost; dsimp only [CpuState.readReg32]
    rw [hwb, h.1, h.2]; rfl

theorem checkPpollOutcome_sound (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (h : checkPpollOutcome s ret outBytes = true) :
    execPpollRel s (buildPpollPost s ret outBytes) := by
  unfold checkPpollOutcome at h
  unfold execPpollRel AsmCore.execPpollRel
  dsimp only [arm64Abi, arm64Args] at h ⊢
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  cases htsp0 : (s.readReg64 Reg.x2 == 0#64)
  · simp only [htsp0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hts : readTimespec s.mem (s.readReg64 Reg.x2) with
    | errno e =>
      simp only [hts, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
      have hwb : ppollTspWriteback s = none := by
        unfold ppollTspWriteback
        cases hsm : (s.readReg64 Reg.x3 != 0#64)
        · simp only [htsp0, hsm, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hts]
        · simp only [hsm, Bool.or_true, ↓reduceIte]
      unfold buildPpollPost; dsimp only [CpuState.readReg32]
      rw [hwb, h.1, h.2]
      have hne : (-e == -EINTR) = false := by
        dsimp only [readTimespec] at hts
        split at hts
        · cases hts; decide
        · split at hts <;> cases hts
      simp only [hne, Bool.false_eq_true, ↓reduceIte]; rfl
    | trap msg => simp only [hts] at h; cases h
    | ok pair =>
      rcases pair with ⟨tvSec, tvNsec⟩
      simp only [hts] at h ⊢
      cases htsBad : (tvSec.slt 0#64 || tvNsec.slt 0#64 || !decide (tvNsec.toNat < NSEC_PER_SEC))
      · simp only [htsBad, Bool.false_eq_true, ↓reduceIte] at h ⊢
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at htsBad
        have hsub := checkPpollOutcome_sound_postTsp s ret outBytes tvSec tvNsec
          (tvSec == 0#64 && tvNsec == 0#64)
          (Or.inr ⟨hts, htsBad.1.1, htsBad.1.2, htsBad.2, rfl⟩) h
        simp only [htsp0, Bool.false_eq_true, ↓reduceIte] at hsub
        exact hsub
      · simp only [htsBad, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
        have hwb : ppollTspWriteback s = none := by
          unfold ppollTspWriteback
          cases hsm : (s.readReg64 Reg.x3 != 0#64)
          · simp only [htsp0, hsm, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hts, htsBad,
              Bool.true_or, ↓reduceIte]
          · simp only [hsm, Bool.or_true, ↓reduceIte]
        unfold buildPpollPost; dsimp only [CpuState.readReg32]
        rw [hwb, h.1, h.2]; rfl
  · simp only [htsp0, ↓reduceIte] at h ⊢
    have hsub := checkPpollOutcome_sound_postTsp s ret outBytes 0#64 0#64 false (Or.inl htsp0) h
    simp only [htsp0, ↓reduceIte] at hsub
    exact hsub

/-! ## 10. `connect` Relational Checker -/

/-- Check whether `(ret, outBytes)` is a valid `execConnectRel` outcome from `s`.
    `connect` never writes user memory, so `outBytes` must be empty. -/
def checkConnectOutcome (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  if !outBytes.isEmpty then
    false
  else
    let rawFd     := s.readReg32 Reg.x0
    let uservaddr := s.readReg64 Reg.x1
    let addrlen   := s.readReg32 Reg.x2
    match s.os.fs.lookupFd rawFd with
    | .errno e => ret == -e
    | .trap _ => false
    | .ok (_, desc) =>
        if addrlen.slt 0#32 || decide (addrlen.toNat > 128) then
          ret == -EINVAL
        else
          let alen := addrlen.toNat
          if alen > 0 && (!decide (uservaddr.toNat + alen ≤ USER_VA_LIMIT) || !s.mem.allPerm (·.r) uservaddr alen) then
            ret == EFAULT_RET
          else if alen > 0 && !s.mem.canRead uservaddr alen then
            false
          else
            match desc.kind with
            | .custom _ => false
            | .socket sock =>
              match sock with
              | .unix _ => false
              | .inet st sockState =>
                if alen < 2 then
                  ret == -EINVAL
                else if word16OfBytesLE (s.mem.readBytes uservaddr 2) 0 == 0#16 then
                  false
                else
                  match st, sockState with
                  | .stream, .connected _ =>
                    ret == -EISCONN
                  | _, .connecting _ =>
                    false
                  | _, .connectFailed _ =>
                    false
                  | .seqpacket, _ =>
                    false
                  | .stream, .unconnected
                  | .dgram, .unconnected
                  | .dgram, .connected _ =>
                    if alen < 16 then
                      ret == -EINVAL
                    else
                      match decodeSockaddrIn? (s.mem.readBytes uservaddr 16) with
                      | none => ret == -EAFNOSUPPORT
                      | some _ =>
                        ret == 0#64 ||
                        (desc.nonblock && st == .stream && ret == -EINPROGRESS) ||
                        isSocketErrnoBool (-ret)
            | _ => ret == -ENOTSOCK

/-- Construct the candidate `execConnectRel` post-state for `(ret, outBytes)`.
    Updates `fd` in `s.os.fs.fds` to `.connected peer` on `0`, `.connecting peer` on `-EINPROGRESS`
    (or `-EINTR`/`-EAGAIN` on an unconnected socket), or `.connectFailed peer` on a definite
    synchronous socket error for an unconnected socket. -/
def buildConnectPost (s : State) (ret : BitVec 64) (_outBytes : List (BitVec 8)) : State :=
  let rawFd     := s.readReg32 Reg.x0
  let uservaddr := s.readReg64 Reg.x1
  let addrlen   := s.readReg32 Reg.x2
  let os' :=
    match s.os.fs.lookupFd rawFd with
    | .errno _ | .trap _ => s.os
    | .ok (fd, desc) =>
      if addrlen.slt 0#32 || decide (addrlen.toNat > 128) then
        s.os
      else
        let alen := addrlen.toNat
        if decide (alen < 16) || !decide (uservaddr.toNat + alen ≤ USER_VA_LIMIT) ||
            !s.mem.allPerm (·.r) uservaddr alen || !s.mem.canRead uservaddr alen then
          s.os
        else
          match desc.kind with
          | .socket (.inet st sockState) =>
            match st, sockState with
            | .stream, .unconnected
            | .dgram, .unconnected
            | .dgram, .connected _ =>
              match decodeSockaddrIn? (s.mem.readBytes uservaddr 16) with
              | some peer =>
                if ret == 0#64 then
                  s.os.setFs (s.os.fs.setFd fd
                    (some { desc with kind := .socket (.inet st (.connected peer)) }))
                else if desc.nonblock && st == .stream && ret == -EINPROGRESS then
                  s.os.setFs (s.os.fs.setFd fd
                    (some { desc with kind := .socket (.inet st (.connecting peer)) }))
                else
                  match sockState with
                  | .connected _ => s.os
                  | _ =>
                    let nextState :=
                      if -ret == EINTR || -ret == EAGAIN then .connecting peer
                      else .connectFailed peer
                    s.os.setFs (s.os.fs.setFd fd
                      (some { desc with kind := .socket (.inet st nextState) }))
              | none => s.os
            | _, _ => s.os
          | _ => s.os
  applySyscallResult s (AsmCore.SyscallResult.retVal s.mem os' ret)

theorem checkConnectOutcome_sound (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (h : checkConnectOutcome s ret outBytes = true) :
    execConnectRel s (buildConnectPost s ret outBytes) := by
  unfold checkConnectOutcome at h
  unfold execConnectRel AsmCore.execConnectRel buildConnectPost
  dsimp only [arm64Abi, arm64Args, CpuState.readReg32] at h ⊢
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  cases hemp : !outBytes.isEmpty
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
    cases hfd : s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
    | errno e =>
      simp only [hfd, beq_iff_eq] at h ⊢
      rw [h]
    | trap msg => simp only [hfd] at h; cases h
    | ok pair =>
      rcases pair with ⟨fd, desc⟩
      simp only [hfd] at h ⊢
      cases halenBad : (((s.readReg64 Reg.x2).truncate 32).slt 0#32 ||
          decide (((s.readReg64 Reg.x2).truncate 32).toNat > 128))
      · simp only [halenBad, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haddrR : (decide (((s.readReg64 Reg.x2).truncate 32).toNat > 0) &&
            (!decide ((s.readReg64 Reg.x1).toNat + ((s.readReg64 Reg.x2).truncate 32).toNat ≤ USER_VA_LIMIT) ||
              !s.mem.allPerm (·.r) (s.readReg64 Reg.x1) ((s.readReg64 Reg.x2).truncate 32).toNat))
        · simp only [haddrR, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases haddrC : (decide (((s.readReg64 Reg.x2).truncate 32).toNat > 0) &&
              !s.mem.canRead (s.readReg64 Reg.x1) ((s.readReg64 Reg.x2).truncate 32).toNat)
          · simp only [haddrC, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hk : desc.kind with
            | custom _ => simp only [hk] at h; cases h
            | localFile | localDir | stdio | memfd | oPath | devUrandom | eventfd _ | epoll _ | pipeEnd _ _ =>
              simp only [hk, beq_iff_eq] at h ⊢
              rw [h]
              split <;> rfl
            | socket sock =>
              simp only [hk] at h ⊢
              cases hsock : sock with
              | unix _ => simp only [hsock] at h; cases h
              | inet st sockState =>
                simp only [hsock] at h ⊢
                by_cases hlt2 : ((s.readReg64 Reg.x2).truncate 32).toNat < 2
                · simp only [hlt2, ↓reduceIte, beq_iff_eq] at h ⊢
                  have hlt16 : decide (((s.readReg64 Reg.x2).truncate 32).toNat < 16) = true :=
                    decide_eq_true (by omega)
                  simp only [hlt16, Bool.true_or, ↓reduceIte, h]
                · simp only [hlt2, ↓reduceIte] at h ⊢
                  cases hunspec : (word16OfBytesLE (s.mem.readBytes (s.readReg64 Reg.x1) 2) 0 == 0#16)
                  · simp only [hunspec, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    have handleConnect : ∀ (st' : SocketType) (ss' : InetSocketState),
                        (match st', ss' with
                         | .stream, .unconnected | .dgram, .unconnected | .dgram, .connected _ => True
                         | _, _ => False) →
                        (if ((s.readReg64 Reg.x2).truncate 32).toNat < 16 then
                          ret == -EINVAL
                         else
                           match decodeSockaddrIn? (s.mem.readBytes (s.readReg64 Reg.x1) 16) with
                           | none => ret == -EAFNOSUPPORT
                           | some _ =>
                             ret == 0#64 ||
                             (desc.nonblock && st' == .stream && ret == -EINPROGRESS) ||
                             isSocketErrnoBool (-ret)) = true →
                        st = st' → sockState = ss' →
                        let osAct :=
                          if decide (((s.readReg64 Reg.x2).truncate 32).toNat < 16) ||
                              !decide ((s.readReg64 Reg.x1).toNat + ((s.readReg64 Reg.x2).truncate 32).toNat ≤ USER_VA_LIMIT) ||
                              !s.mem.allPerm (·.r) (s.readReg64 Reg.x1) ((s.readReg64 Reg.x2).truncate 32).toNat ||
                              !s.mem.canRead (s.readReg64 Reg.x1) ((s.readReg64 Reg.x2).truncate 32).toNat then s.os
                          else match st', ss' with
                          | .stream, .unconnected | .dgram, .unconnected | .dgram, .connected _ =>
                            match decodeSockaddrIn? (s.mem.readBytes (s.readReg64 Reg.x1) 16) with
                            | some peer' =>
                              if ret == 0#64 then
                                s.os.setFs (s.os.fs.setFd fd
                                  (some { desc with kind := .socket (.inet st' (.connected peer')) }))
                              else if desc.nonblock && st' == .stream && ret == -EINPROGRESS then
                                s.os.setFs (s.os.fs.setFd fd
                                  (some { desc with kind := .socket (.inet st' (.connecting peer')) }))
                              else match ss' with
                                | .connected _ => s.os
                                | _ =>
                                  let nextState :=
                                    if -ret == EINTR || -ret == EAGAIN then .connecting peer'
                                    else .connectFailed peer'
                                  s.os.setFs (s.os.fs.setFd fd
                                    (some { desc with kind := .socket (.inet st' nextState) }))
                            | none => s.os
                          | _, _ => s.os
                        (if ((s.readReg64 Reg.x2).truncate 32).toNat < 16 then
                          applySyscallResult s (AsmCore.SyscallResult.retVal s.mem osAct ret) =
                          applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL))
                         else
                           match decodeSockaddrIn? (s.mem.readBytes (s.readReg64 Reg.x1) 16) with
                           | none =>
                             applySyscallResult s (AsmCore.SyscallResult.retVal s.mem osAct ret) =
                             applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-EAFNOSUPPORT))
                           | some peer =>
                             let osConn := s.os.setFs (s.os.fs.setFd fd
                               (some { desc with kind := .socket (.inet st' (.connected peer)) }))
                             let osConnecting := s.os.setFs (s.os.fs.setFd fd
                               (some { desc with kind := .socket (.inet st' (.connecting peer)) }))
                             let osErr (e : BitVec 64) : LinuxOsState :=
                               match ss' with
                               | .connected _ => s.os
                               | _ =>
                                 let nextState :=
                                   if e == EINTR || e == EAGAIN then .connecting peer
                                   else .connectFailed peer
                                 s.os.setFs (s.os.fs.setFd fd
                                   (some { desc with kind := .socket (.inet st' nextState) }))
                             applySyscallResult s (AsmCore.SyscallResult.retVal s.mem osAct ret) =
                               applySyscallResult s (AsmCore.SyscallResult.retVal s.mem osConn 0#64) ∨
                             (desc.nonblock = true ∧ st' = .stream ∧
                               applySyscallResult s (AsmCore.SyscallResult.retVal s.mem osAct ret) =
                               applySyscallResult s (AsmCore.SyscallResult.retVal s.mem osConnecting (-EINPROGRESS))) ∨
                             (∃ e : BitVec 64, IsSocketErrno e ∧
                               applySyscallResult s (AsmCore.SyscallResult.retVal s.mem osAct ret) =
                               applySyscallResult s (AsmCore.SyscallResult.retVal s.mem (osErr e) (-e)))) := by
                      intro st' ss' hvalid hc _ _
                      by_cases hlt16 : ((s.readReg64 Reg.x2).truncate 32).toNat < 16
                      · simp only [hlt16, ↓reduceIte, decide_true, Bool.true_or, beq_iff_eq] at hc ⊢
                        rw [hc]
                      · have hgt0 : decide (((s.readReg64 Reg.x2).truncate 32).toNat > 0) = true :=
                          decide_eq_true (by omega)
                        simp only [hgt0, Bool.true_and, Bool.or_eq_false_iff] at haddrR haddrC
                        simp only [hlt16, ↓reduceIte] at hc ⊢
                        cases hdec : decodeSockaddrIn? (s.mem.readBytes (s.readReg64 Reg.x1) 16) with
                        | none =>
                          simp only [hdec, beq_iff_eq] at hc ⊢
                          simp only [decide_false, haddrR.1, haddrR.2, haddrC, Bool.or_self,
                            Bool.false_eq_true, ↓reduceIte, hc]
                          cases st' <;> cases ss' <;> simp at hvalid ⊢
                        | some peer =>
                          dsimp only
                          simp only [hdec] at hc ⊢
                          simp only [decide_false, haddrR.1, haddrR.2, haddrC, Bool.or_self,
                            Bool.false_eq_true, ↓reduceIte]
                          cases h0 : (ret == 0#64)
                          · simp only [h0, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hc ⊢
                            cases hinp : (desc.nonblock && st' == .stream && ret == -EINPROGRESS)
                            · simp only [hinp, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hc ⊢
                              refine Or.inr (Or.inr ⟨-ret, isSocketErrnoBool_sound hc, ?_⟩)
                              rw [BitVec.neg_neg]
                              cases st' <;> cases ss' <;> simp at hvalid ⊢
                            · simp only [hinp, ↓reduceIte] at hc ⊢
                              simp only [Bool.and_eq_true, beq_iff_eq] at hinp
                              have hstEq : st' = .stream := by
                                cases st' with
                                | stream => rfl
                                | dgram => cases hinp.1.2
                                | seqpacket => cases hinp.1.2
                              refine Or.inr (Or.inl ⟨hinp.1.1, hstEq, ?_⟩)
                              rw [hinp.2]
                              cases st' <;> cases ss' <;> simp at hvalid ⊢
                          · simp only [h0, Bool.true_or, ↓reduceIte] at hc ⊢
                            have hret0 : ret = 0#64 := by simpa [beq_iff_eq] using h0
                            refine Or.inl ?_
                            rw [hret0]
                            cases st' <;> cases ss' <;> simp at hvalid ⊢
                    cases st with
                    | stream =>
                      cases sockState with
                      | connected _ =>
                        simp only [beq_iff_eq] at h ⊢
                        rw [h]
                        split <;> rfl
                      | connecting _ | connectFailed _ => cases h
                      | unconnected => exact handleConnect .stream .unconnected trivial h rfl rfl
                    | dgram =>
                      cases sockState with
                      | connecting _ | connectFailed _ => cases h
                      | unconnected => exact handleConnect .dgram .unconnected trivial h rfl rfl
                      | connected peer0 => exact handleConnect .dgram (.connected peer0) trivial h rfl rfl
                    | seqpacket => cases sockState <;> cases h
                  · simp only [hunspec, ↓reduceIte] at h; cases h
          · simp only [haddrC, ↓reduceIte] at h; cases h
        · simp only [haddrR, ↓reduceIte, beq_iff_eq] at h ⊢
          rw [h]
          have hcond : (decide (((s.readReg64 Reg.x2).truncate 32).toNat < 16) ||
              !decide ((s.readReg64 Reg.x1).toNat + ((s.readReg64 Reg.x2).truncate 32).toNat ≤ USER_VA_LIMIT) ||
              !s.mem.allPerm (·.r) (s.readReg64 Reg.x1) ((s.readReg64 Reg.x2).truncate 32).toNat ||
              !s.mem.canRead (s.readReg64 Reg.x1) ((s.readReg64 Reg.x2).truncate 32).toNat) = true := by
            simp only [Bool.and_eq_true, Bool.or_eq_true] at haddrR ⊢
            rcases haddrR.2 with h1 | h2
            · left; left; right; exact h1
            · left; right; exact h2
          simp only [hcond, ↓reduceIte]
      · simp only [halenBad, ↓reduceIte, beq_iff_eq] at h ⊢
        rw [h]
  · simp only [hemp, ↓reduceIte] at h; cases h

/-! ## 11. `sendto` Relational Checker -/

/-- True when `sendto` on a stream socket can return `-EPIPE` (either `MSG_NOSIGNAL` is set or
    `SIGPIPE` is unblocked and set to `SIG_IGN`). -/
def canReturnEpipe (os : LinuxOsState) (flags : BitVec 32) : Bool :=
  (flags &&& MSG_NOSIGNAL) != 0#32 ||
  ((os.sigMask &&& (1#64 <<< 12)) == 0#64 && (os.getSigAction 13#32).handler == 1#64)

/-- Shared `doSend` checker for `checkSendtoOutcome`. -/
def checkSendtoDoSend (s : State) (ret : BitVec 64) (st : SocketType) : Bool :=
  let buf   := s.readReg64 Reg.x1
  let len'  := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
  let flags := s.readReg32 Reg.x3
  let e     := -ret
  let okErr :=
    (isSocketErrnoBool e || e == ENOTCONN || e == EMSGSIZE) &&
    (!(st == .stream && e == EPIPE) || canReturnEpipe s.os flags)
  if len' > 0 && !s.mem.allPerm (·.r) buf len' then
    if !s.mem.allPerm (·.r) buf 1 || st != .stream then
      ret == EFAULT_RET || okErr
    else
      false
  else if len' > 0 && !s.mem.canRead buf len' then
    false
  else
    let okSuccess :=
      if st == .stream then
        if len' == 0 then ret == 0#64
        else decide (1 ≤ ret.toNat && ret.toNat ≤ len')
      else
        ret == BitVec.ofNat 64 len'
    okSuccess || okErr

/-- Check whether `(ret, outBytes)` is a valid `execSendtoRel` outcome from `s`.
    `sendto` never writes user memory, so `outBytes` must be empty. -/
def checkSendtoOutcome (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  if !outBytes.isEmpty then
    false
  else
    let rawFd    := s.readReg32 Reg.x0
    let buf      := s.readReg64 Reg.x1
    let len'     := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
    let flags    := s.readReg32 Reg.x3
    let destAddr := s.readReg64 Reg.x4
    let addrlen  := s.readReg32 Reg.x5
    if !decide (buf.toNat + len' ≤ USER_VA_LIMIT) then
      ret == EFAULT_RET
    else
      match s.os.fs.lookupFd rawFd with
      | .errno e => ret == -e
      | .trap _ => false
      | .ok (_, desc) =>
        match desc.kind with
        | .custom _ => false
        | .socket sock =>
          let alen := addrlen.toNat
          if destAddr != 0#64 && (addrlen.slt 0#32 || decide (alen > 128)) then
            ret == -EINVAL
          else if destAddr != 0#64 && alen > 0 &&
              (!decide (destAddr.toNat + alen ≤ USER_VA_LIMIT) || !s.mem.allPerm (·.r) destAddr alen) then
            ret == EFAULT_RET
          else if destAddr != 0#64 && alen > 0 && !s.mem.canRead destAddr alen then
            false
          else if (flags &&& ~~~(MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32 then
            false
          else
            match sock with
            | .unix st =>
              if destAddr != 0#64 && alen > 0 then
                false
              else
                checkSendtoDoSend s ret st
            | .inet _ (.connecting _) =>
              false
            | .inet .stream .unconnected
            | .inet .stream (.connectFailed _) =>
              canReturnEpipe s.os flags && ret == -EPIPE
            | .inet .stream (.connected _) =>
              checkSendtoDoSend s ret .stream
            | .inet .dgram sockState =>
              if len' > 65535 then
                ret == -EMSGSIZE
              else if destAddr != 0#64 then
                if alen < 16 then
                  ret == -EINVAL
                else
                  match decodeSockaddrInOrUnspec? (s.mem.readBytes destAddr 16) with
                  | none =>
                    ret == -EAFNOSUPPORT
                  | some peer =>
                    if peer.port == 0#16 then
                      ret == -EINVAL
                    else if len' > 65507 then
                      isSocketErrnoBool (-ret) || -ret == ENOTCONN
                    else
                      checkSendtoDoSend s ret .dgram
              else
                match sockState with
                | .connecting _ =>
                  false
                | .unconnected | .connectFailed _ =>
                  ret == -EDESTADDRREQ
                | .connected _ =>
                  if len' > 65507 then
                    isSocketErrnoBool (-ret) || -ret == ENOTCONN
                  else
                    checkSendtoDoSend s ret .dgram
            | .inet .seqpacket _ =>
              false
        | _ => ret == -ENOTSOCK

/-- Construct the candidate `execSendtoRel` post-state for `(ret, outBytes)`. -/
def buildSendtoPost (s : State) (ret : BitVec 64) (_outBytes : List (BitVec 8)) : State :=
  applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os ret)

private theorem canReturnEpipe_sound (mem : Memory) (os : LinuxOsState) (flags : BitVec 32)
    (h : canReturnEpipe os flags = true) :
    (if (flags &&& MSG_NOSIGNAL) != 0#32 then
      AsmCore.SyscallResult.retVal mem os (-EPIPE)
    else
      let blocked := (os.sigMask &&& (1#64 <<< 12)) != 0#64
      let act := os.getSigAction 13#32
      if !blocked && act.handler == 1#64 then
        AsmCore.SyscallResult.retVal mem os (-EPIPE)
      else if !blocked && act.handler == 0#64 then
        AsmCore.SyscallResult.halt mem os (.Signaled 13#7)
      else
        AsmCore.SyscallResult.trap mem os "unmodeled blocked or caught SIGPIPE") =
    AsmCore.SyscallResult.retVal mem os (-EPIPE) := by
  unfold canReturnEpipe at h
  cases hns : ((flags &&& MSG_NOSIGNAL) != 0#32)
  · simp only [hns, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at h ⊢
    simp only [Bool.and_eq_true] at h
    have hnb : (!((os.sigMask &&& (1#64 <<< 12)) != 0#64)) = true := by
      simp only [bne, h.1, Bool.not_true, Bool.not_false]
    simp only [hnb, h.2, Bool.and_self, ↓reduceIte]
  · simp only [↓reduceIte]

private theorem checkSendtoDoSend_sound (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (st : SocketType) (h : checkSendtoDoSend s ret st = true) :
    let buf   := s.readReg64 Reg.x1
    let len'  := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
    let flags := (s.readReg64 Reg.x3).truncate 32
    let epipeRes : AsmCore.SyscallResult :=
      if (flags &&& MSG_NOSIGNAL) != 0#32 then
        AsmCore.SyscallResult.retVal s.mem s.os (-EPIPE)
      else
        let blocked := (s.os.sigMask &&& (1#64 <<< 12)) != 0#64
        let act := s.os.getSigAction 13#32
        if !blocked && act.handler == 1#64 then
          AsmCore.SyscallResult.retVal s.mem s.os (-EPIPE)
        else if !blocked && act.handler == 0#64 then
          AsmCore.SyscallResult.halt s.mem s.os (.Signaled 13#7)
        else
          AsmCore.SyscallResult.trap s.mem s.os "unmodeled blocked or caught SIGPIPE"
    let post := fun r => buildSendtoPost s ret outBytes = applySyscallResult s r
    let sendErr : Prop :=
      ∃ e : BitVec 64, (IsSocketErrno e ∨ e = ENOTCONN ∨ e = EMSGSIZE) ∧
        post (if st == .stream && e == EPIPE then epipeRes else AsmCore.SyscallResult.retVal s.mem s.os (-e))
    if len' > 0 && !s.mem.allPerm (·.r) buf len' then
      if !s.mem.allPerm (·.r) buf 1 || st != .stream then
        post (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∨ sendErr
      else
        post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled sendto partial-fault short send")
    else if len' > 0 && !s.mem.canRead buf len' then
      post (AsmCore.SyscallResult.trap s.mem s.os "sendto buf in lazy-free memory")
    else
      ((if st == .stream then
          ∃ n : Nat, (if len' == 0 then n = 0 else 1 ≤ n ∧ n ≤ len') ∧
            post (AsmCore.SyscallResult.retVal s.mem s.os (BitVec.ofNat 64 n))
        else
          post (AsmCore.SyscallResult.retVal s.mem s.os (BitVec.ofNat 64 len'))) ∨
       sendErr) := by
  unfold checkSendtoDoSend at h
  unfold buildSendtoPost
  dsimp only [CpuState.readReg32] at h ⊢
  have hokErr :
      ((isSocketErrnoBool (-ret) || -ret == ENOTCONN || -ret == EMSGSIZE) &&
        (!(st == .stream && -ret == EPIPE) || canReturnEpipe s.os ((s.readReg64 Reg.x3).truncate 32))) = true →
      ∃ e : BitVec 64, (IsSocketErrno e ∨ e = ENOTCONN ∨ e = EMSGSIZE) ∧
        applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os ret) =
          applySyscallResult s
            (if st == .stream && e == EPIPE then
              if (((s.readReg64 Reg.x3).truncate 32 &&& MSG_NOSIGNAL) != 0#32) then
                AsmCore.SyscallResult.retVal s.mem s.os (-EPIPE)
              else
                let blocked := (s.os.sigMask &&& (1#64 <<< 12)) != 0#64
                let act := s.os.getSigAction 13#32
                if !blocked && act.handler == 1#64 then
                  AsmCore.SyscallResult.retVal s.mem s.os (-EPIPE)
                else if !blocked && act.handler == 0#64 then
                  AsmCore.SyscallResult.halt s.mem s.os (.Signaled 13#7)
                else
                  AsmCore.SyscallResult.trap s.mem s.os "unmodeled blocked or caught SIGPIPE"
             else AsmCore.SyscallResult.retVal s.mem s.os (-e)) := by
    intro herr
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at herr
    rcases herr with ⟨hkind, hpipe⟩
    have he : IsSocketErrno (-ret) ∨ -ret = ENOTCONN ∨ -ret = EMSGSIZE := by
      rcases hkind with (hs | hn) | hm
      · exact Or.inl (isSocketErrnoBool_sound hs)
      · exact Or.inr (Or.inl hn)
      · exact Or.inr (Or.inr hm)
    refine ⟨-ret, he, ?_⟩
    cases hsp : (st == .stream && -ret == EPIPE)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.neg_neg]
    · simp only [↓reduceIte]
      rcases hpipe with hfalse | hcan
      · rw [hsp] at hfalse; cases hfalse
      · rw [canReturnEpipe_sound s.mem s.os ((s.readReg64 Reg.x3).truncate 32) hcan]
        simp only [Bool.and_eq_true, beq_iff_eq] at hsp
        have hretEq : ret = -EPIPE := by
          rw [← BitVec.neg_neg (x := ret), hsp.2]
        rw [hretEq]
  cases hbr : (decide (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT > 0) &&
      !s.mem.allPerm (·.r) (s.readReg64 Reg.x1) (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT))
  · simp only [hbr, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hbc : (decide (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT > 0) &&
        !s.mem.canRead (s.readReg64 Reg.x1) (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT))
    · simp only [hbc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h ⊢
      rcases h with hok | herr
      · left
        cases hst : (st == .stream)
        · simp only [hst, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hok ⊢
          rw [hok]
        · simp only [hst, ↓reduceIte] at hok ⊢
          cases hl0 : (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT == 0)
          · simp only [hl0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Bool.and_eq_true] at hok ⊢
            exact ⟨ret.toNat, hok, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
          · simp only [hl0, ↓reduceIte, beq_iff_eq] at hok ⊢
            exact ⟨0, rfl, by rw [hok]⟩
      · right
        exact hokErr herr
    · simp only [hbc, ↓reduceIte] at h; cases h
  · simp only [hbr, ↓reduceIte] at h ⊢
    cases hbr1 : (!s.mem.allPerm (·.r) (s.readReg64 Reg.x1) 1 || st != .stream)
    · simp only [hbr1, Bool.false_eq_true, ↓reduceIte] at h
    · simp only [hbr1, ↓reduceIte, Bool.or_eq_true] at h ⊢
      rcases h with hef | herr
      · left; simp only [beq_iff_eq] at hef; rw [hef]
      · right; exact hokErr herr

theorem checkSendtoOutcome_sound (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (h : checkSendtoOutcome s ret outBytes = true) :
    execSendtoRel s (buildSendtoPost s ret outBytes) := by
  unfold checkSendtoOutcome at h
  unfold execSendtoRel AsmCore.execSendtoRel
  dsimp only [arm64Abi, arm64Args, CpuState.readReg32] at h ⊢
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  cases hemp : !outBytes.isEmpty
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
    cases hva : !decide ((s.readReg64 Reg.x1).toNat + min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT ≤ USER_VA_LIMIT)
    · simp only [hva, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hfd : s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
      | errno e =>
        simp only [hfd, beq_iff_eq] at h ⊢
        unfold buildSendtoPost; rw [h]
      | trap msg => simp only [hfd] at h; cases h
      | ok pair =>
        rcases pair with ⟨_, desc⟩
        simp only [hfd] at h ⊢
        cases hk : desc.kind with
        | custom _ => simp only [hk] at h; cases h
        | localFile | localDir | stdio | memfd | oPath | devUrandom | eventfd _ | epoll _ | pipeEnd _ _ =>
          simp only [hk, beq_iff_eq] at h ⊢
          unfold buildSendtoPost; rw [h]
        | socket sock =>
          simp only [hk] at h ⊢
          cases hdl1 : (s.readReg64 Reg.x4 != 0#64 &&
              (((s.readReg64 Reg.x5).truncate 32).slt 0#32 ||
                decide (((s.readReg64 Reg.x5).truncate 32).toNat > 128)))
          · simp only [hdl1, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hdl2 : (s.readReg64 Reg.x4 != 0#64 &&
                decide (((s.readReg64 Reg.x5).truncate 32).toNat > 0) &&
                (!decide ((s.readReg64 Reg.x4).toNat + ((s.readReg64 Reg.x5).truncate 32).toNat ≤ USER_VA_LIMIT) ||
                  !s.mem.allPerm (·.r) (s.readReg64 Reg.x4) ((s.readReg64 Reg.x5).truncate 32).toNat))
            · simp only [hdl2, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hdl3 : (s.readReg64 Reg.x4 != 0#64 &&
                  decide (((s.readReg64 Reg.x5).truncate 32).toNat > 0) &&
                  !s.mem.canRead (s.readReg64 Reg.x4) ((s.readReg64 Reg.x5).truncate 32).toNat)
              · simp only [hdl3, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases hfl : (((s.readReg64 Reg.x3).truncate 32 &&& ~~~(MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32)
                · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases hsock : sock with
                  | unix st =>
                    simp only [hsock] at h ⊢
                    cases hda : (s.readReg64 Reg.x4 != 0#64 && decide (((s.readReg64 Reg.x5).truncate 32).toNat > 0))
                    · simp only [hda, Bool.false_eq_true, ↓reduceIte] at h ⊢
                      exact checkSendtoDoSend_sound s ret outBytes st h
                    · simp only [hda, ↓reduceIte] at h; cases h
                  | inet st sockState =>
                    simp only [hsock] at h ⊢
                    cases sockState with
                    | connecting _ => cases h
                    | unconnected | connectFailed _ =>
                      cases st with
                      | stream =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at h
                        rw [canReturnEpipe_sound s.mem s.os ((s.readReg64 Reg.x3).truncate 32) h.1]
                        unfold buildSendtoPost; rw [h.2]
                      | dgram =>
                        by_cases hbig : min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT > 65535
                        · simp only [hbig, ↓reduceIte, beq_iff_eq] at h ⊢
                          unfold buildSendtoPost; rw [h]
                        · simp only [hbig, ↓reduceIte] at h ⊢
                          cases hda : (s.readReg64 Reg.x4 != 0#64)
                          · simp only [hda, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h ⊢
                            unfold buildSendtoPost; rw [h]
                          · simp only [hda, ↓reduceIte] at h ⊢
                            by_cases hlt16 : ((s.readReg64 Reg.x5).truncate 32).toNat < 16
                            · simp only [hlt16, ↓reduceIte, beq_iff_eq] at h ⊢
                              unfold buildSendtoPost; rw [h]
                            · simp only [hlt16, ↓reduceIte] at h ⊢
                              cases hdec : decodeSockaddrInOrUnspec? (s.mem.readBytes (s.readReg64 Reg.x4) 16) with
                              | none =>
                                simp only [hdec, beq_iff_eq] at h ⊢
                                unfold buildSendtoPost; rw [h]
                              | some peer =>
                                simp only [hdec] at h ⊢
                                cases hport : (peer.port == 0#16)
                                · simp only [hport, Bool.false_eq_true, ↓reduceIte] at h ⊢
                                  by_cases hmtu : min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT > 65507
                                  · simp only [hmtu, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h ⊢
                                    refine ⟨-ret, ?_, by unfold buildSendtoPost; rw [BitVec.neg_neg]⟩
                                    rcases h with hs | hnc
                                    · exact Or.inl (isSocketErrnoBool_sound hs)
                                    · exact Or.inr hnc
                                  · simp only [hmtu, ↓reduceIte] at h ⊢
                                    exact checkSendtoDoSend_sound s ret outBytes .dgram h
                                · simp only [hport, ↓reduceIte, beq_iff_eq] at h ⊢
                                  unfold buildSendtoPost; rw [h]
                      | seqpacket => cases h
                    | connected _ =>
                      cases st with
                      | stream =>
                        exact checkSendtoDoSend_sound s ret outBytes .stream h
                      | dgram =>
                        by_cases hbig : min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT > 65535
                        · simp only [hbig, ↓reduceIte, beq_iff_eq] at h ⊢
                          unfold buildSendtoPost; rw [h]
                        · simp only [hbig, ↓reduceIte] at h ⊢
                          cases hda : (s.readReg64 Reg.x4 != 0#64)
                          · simp only [hda, Bool.false_eq_true, ↓reduceIte] at h ⊢
                            by_cases hmtu : min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT > 65507
                            · simp only [hmtu, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h ⊢
                              refine ⟨-ret, ?_, by unfold buildSendtoPost; rw [BitVec.neg_neg]⟩
                              rcases h with hs | hnc
                              · exact Or.inl (isSocketErrnoBool_sound hs)
                              · exact Or.inr hnc
                            · simp only [hmtu, ↓reduceIte] at h ⊢
                              exact checkSendtoDoSend_sound s ret outBytes .dgram h
                          · simp only [hda, ↓reduceIte] at h ⊢
                            by_cases hlt16 : ((s.readReg64 Reg.x5).truncate 32).toNat < 16
                            · simp only [hlt16, ↓reduceIte, beq_iff_eq] at h ⊢
                              unfold buildSendtoPost; rw [h]
                            · simp only [hlt16, ↓reduceIte] at h ⊢
                              cases hdec : decodeSockaddrInOrUnspec? (s.mem.readBytes (s.readReg64 Reg.x4) 16) with
                              | none =>
                                simp only [hdec, beq_iff_eq] at h ⊢
                                unfold buildSendtoPost; rw [h]
                              | some peer =>
                                simp only [hdec] at h ⊢
                                cases hport : (peer.port == 0#16)
                                · simp only [hport, Bool.false_eq_true, ↓reduceIte] at h ⊢
                                  by_cases hmtu : min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT > 65507
                                  · simp only [hmtu, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h ⊢
                                    refine ⟨-ret, ?_, by unfold buildSendtoPost; rw [BitVec.neg_neg]⟩
                                    rcases h with hs | hnc
                                    · exact Or.inl (isSocketErrnoBool_sound hs)
                                    · exact Or.inr hnc
                                  · simp only [hmtu, ↓reduceIte] at h ⊢
                                    exact checkSendtoDoSend_sound s ret outBytes .dgram h
                                · simp only [hport, ↓reduceIte, beq_iff_eq] at h ⊢
                                  unfold buildSendtoPost; rw [h]
                      | seqpacket => cases h
                · simp only [hfl, ↓reduceIte] at h; cases h
              · simp only [hdl3, ↓reduceIte] at h; cases h
            · simp only [hdl2, ↓reduceIte, beq_iff_eq] at h ⊢
              unfold buildSendtoPost; rw [h]
          · simp only [hdl1, ↓reduceIte, beq_iff_eq] at h ⊢
            unfold buildSendtoPost; rw [h]
    · simp only [hva, ↓reduceIte, beq_iff_eq] at h ⊢
      unfold buildSendtoPost; rw [h]
  · simp only [hemp, ↓reduceIte] at h; cases h

/-! ## 12. `recvfrom` Relational Checker -/

/-- Shared receive-error checker for `checkRecvfromOutcome`. -/
def checkRecvfromErr (ret : BitVec 64) (outBytes : List (BitVec 8))
    (st : SocketType) (peer? : Option SockaddrIn) : Bool :=
  let e := -ret
  outBytes.isEmpty &&
    (isSocketErrnoBool e || e == ENOTCONN || (peer?.isNone && st == .stream && e == EINVAL))

/-- Shared receive-completion checker for `checkRecvfromOutcome`. -/
def checkRecvfromFinish (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (st : SocketType) (peer? : Option SockaddrIn) : Bool :=
  let len'     := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
  let flags    := s.readReg32 Reg.x3
  let hasTrunc := (flags &&& MSG_TRUNC) != 0#32
  let okSuccess :=
    if hasTrunc && (st == .dgram || st == .seqpacket) then
      decide (ret.toNat ≤ INT_MAX) && outBytes.length == min len' ret.toNat
    else
      decide (ret.toNat ≤ len') && outBytes.length == ret.toNat
  okSuccess || checkRecvfromErr ret outBytes st peer?

/-- Shared `doRecv` checker for `checkRecvfromOutcome`. -/
def checkRecvfromDoRecv (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (st : SocketType) (peer? : Option SockaddrIn) : Bool :=
  let buf        := s.readReg64 Reg.x1
  let len'       := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
  let srcAddr    := s.readReg64 Reg.x4
  let addrlenPtr := s.readReg64 Reg.x5
  let checkSrcAddr (bufWritable : Bool) : Bool :=
    if srcAddr == 0#64 then
      if bufWritable then
        checkRecvfromFinish s ret outBytes st peer?
      else
        ((ret == EFAULT_RET || ret == 0#64) && outBytes.isEmpty) ||
        checkRecvfromErr ret outBytes st peer?
    else
      match peer? with
      | none => false
      | some _ =>
        let checkFailSrc (errRet : BitVec 64) : Bool :=
          if bufWritable then
            (ret == errRet && decide (outBytes.length ≤ len')) ||
            checkRecvfromErr ret outBytes st peer?
          else
            ((ret == EFAULT_RET || ret == errRet) && outBytes.isEmpty) ||
            checkRecvfromErr ret outBytes st peer?
        if !decide (addrlenPtr.toNat + 4 ≤ USER_VA_LIMIT) || !s.mem.allPerm (·.r) addrlenPtr 4 then
          checkFailSrc EFAULT_RET
        else if !s.mem.canRead addrlenPtr 4 then
          false
        else
          let userLen := s.mem.read32 addrlenPtr
          if userLen.slt 0#32 then
            checkFailSrc (-EINVAL)
          else
            let klen : Nat := if st == .dgram then 16 else 0
            let copyLen := min userLen.toNat klen
            if !s.mem.canWrite addrlenPtr 4 then
              if !s.mem.canWrite addrlenPtr 1 then
                checkFailSrc EFAULT_RET
              else
                false
            else if copyLen > 0 && (!decide (srcAddr.toNat + copyLen ≤ USER_VA_LIMIT) ||
                !s.mem.canWrite srcAddr copyLen) then
              if !decide (srcAddr.toNat + copyLen ≤ USER_VA_LIMIT) || !s.mem.canWrite srcAddr 1 then
                checkFailSrc EFAULT_RET
              else
                false
            else if bufWritable then
              checkRecvfromFinish s ret outBytes st peer?
            else
              ((ret == EFAULT_RET || ret == 0#64) && outBytes.isEmpty) ||
              checkRecvfromErr ret outBytes st peer?
  if len' > 0 && !s.mem.canWrite buf len' then
    if !s.mem.canWrite buf 1 then
      checkSrcAddr false
    else
      false
  else
    checkSrcAddr true

/-- Check whether `(ret, outBytes)` is a valid `execRecvfromRel` outcome from `s`.
    `outBytes` holds the payload bytes written to `buf` (with `outBytes.length = min len' ret`
    when `MSG_TRUNC` is set on a datagram/seqpacket socket, and empty on error). -/
def checkRecvfromOutcome (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  let rawFd    := s.readReg32 Reg.x0
  let buf      := s.readReg64 Reg.x1
  let len'     := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
  let flags    := s.readReg32 Reg.x3
  let hasTrunc := (flags &&& MSG_TRUNC) != 0#32
  if !decide (buf.toNat + len' ≤ USER_VA_LIMIT) then
    ret == EFAULT_RET && outBytes.isEmpty
  else
    match s.os.fs.lookupFd rawFd with
    | .errno e => ret == -e && outBytes.isEmpty
    | .trap _ => false
    | .ok (_, desc) =>
      match desc.kind with
      | .custom _ => false
      | .socket sock =>
        if (flags &&& ~~~(MSG_TRUNC ||| MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32 then
          false
        else
          match sock with
          | .unix st =>
            if hasTrunc && st == .stream then
              false
            else
              checkRecvfromDoRecv s ret outBytes st none
          | .inet _ (.connecting _) =>
            false
          | .inet .stream .unconnected =>
            if hasTrunc then
              false
            else if desc.sockRcvShutdown then
              ret == 0#64 && outBytes.isEmpty
            else
              ret == -ENOTCONN && outBytes.isEmpty
          | .inet .stream (.connectFailed _) =>
            if hasTrunc then
              false
            else if !desc.sockErrCleared then
              outBytes.isEmpty &&
              (isSocketErrnoBool (-ret) ||
                ret == (if desc.sockRcvShutdown then 0#64 else -ENOTCONN))
            else if desc.sockRcvShutdown then
              ret == 0#64 && outBytes.isEmpty
            else
              ret == -ENOTCONN && outBytes.isEmpty
          | .inet .stream (.connected peer) =>
            if hasTrunc then
              false
            else
              checkRecvfromDoRecv s ret outBytes .stream (some peer)
          | .inet .dgram (.connected peer) =>
            checkRecvfromDoRecv s ret outBytes .dgram (some peer)
          | .inet .dgram .unconnected
          | .inet .dgram (.connectFailed _) =>
            false
          | .inet .seqpacket _ =>
            false
      | _ => ret == -ENOTSOCK && outBytes.isEmpty

/-- Base memory for negative-return `buildRecvfromPost`: matches Linux `move_addr_to_user`,
    which writes `klen` to `*addrlenPtr` before faulting on `srcAddr`. -/
def recvfromFaultBaseMem (s : State) (ret : BitVec 64) : Memory :=
  let rawFd      := s.readReg32 Reg.x0
  let buf        := s.readReg64 Reg.x1
  let len'       := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
  let flags      := s.readReg32 Reg.x3
  let hasTrunc   := (flags &&& MSG_TRUNC) != 0#32
  let srcAddr    := s.readReg64 Reg.x4
  let addrlenPtr := s.readReg64 Reg.x5
  if ret == EFAULT_RET && decide (buf.toNat + len' ≤ USER_VA_LIMIT) &&
      (flags &&& ~~~(MSG_TRUNC ||| MSG_DONTWAIT ||| MSG_NOSIGNAL)) == 0#32 &&
      srcAddr != 0#64 then
    match s.os.fs.lookupFd rawFd with
    | .ok (_, desc) =>
      match desc.kind with
      | .socket (.inet st (.connected _)) =>
        if !(hasTrunc && st == .stream) &&
            decide (addrlenPtr.toNat + 4 ≤ USER_VA_LIMIT) &&
            s.mem.allPerm (·.r) addrlenPtr 4 &&
            s.mem.canRead addrlenPtr 4 &&
            !(s.mem.read32 addrlenPtr).slt 0#32 &&
            s.mem.canWrite addrlenPtr 4 then
          let klen : Nat := if st == .dgram then 16 else 0
          let copyLen := min (s.mem.read32 addrlenPtr).toNat klen
          if copyLen > 0 && (!decide (srcAddr.toNat + copyLen ≤ USER_VA_LIMIT) ||
              !s.mem.canWrite srcAddr copyLen) then
            s.mem.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
          else s.mem
        else s.mem
      | _ => s.mem
    | _ => s.mem
  else s.mem

/-- Post-OS state for `buildRecvfromPost`: sets `sockErrCleared := true` when consuming a pending
    error on a `.inet .stream (.connectFailed _)` socket with a valid buffer VA range. -/
def recvfromPostOs (s : State) : LinuxOsState :=
  let rawFd := s.readReg32 Reg.x0
  let buf   := s.readReg64 Reg.x1
  let len'  := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
  if decide (buf.toNat + len' ≤ USER_VA_LIMIT) then
    match s.os.fs.lookupFd rawFd with
    | .ok (fd, desc) =>
      match desc.kind with
      | .socket (.inet .stream (.connectFailed _)) =>
        if !desc.sockErrCleared then
          s.os.setFs (s.os.fs.setFd fd (some { desc with sockErrCleared := true }))
        else
          s.os
      | _ => s.os
    | _ => s.os
  else
    s.os

/-- Construct the candidate `execRecvfromRel` post-state for `(ret, outBytes)`. -/
def buildRecvfromPost (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : State :=
  let rawFd      := s.readReg32 Reg.x0
  let buf        := s.readReg64 Reg.x1
  let srcAddr    := s.readReg64 Reg.x4
  let addrlenPtr := s.readReg64 Reg.x5
  let mem' :=
    if ret.slt 0#64 then
      (recvfromFaultBaseMem s ret).writeBytes buf outBytes
    else
      let m0 := s.mem.writeBytes buf outBytes
      if srcAddr == 0#64 then
        m0
      else
        match s.os.fs.lookupFd rawFd with
        | .ok (_, desc) =>
          match desc.kind with
          | .socket (.inet st (.connected peer)) =>
            let klen : Nat := if st == .dgram then 16 else 0
            let copyLen := min (s.mem.read32 addrlenPtr).toNat klen
            let sinBytes := encodeSockaddrIn peer
            let m1 := m0.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
            if copyLen > 0 then m1.writeBytes srcAddr (sinBytes.take copyLen) else m1
          | _ => m0
        | _ => m0
  applySyscallResult s (AsmCore.SyscallResult.retVal mem' (recvfromPostOs s) ret)

private theorem checkRecvfromErr_sound (s : State) (ret : BitVec 64)
    (outBytes : List (BitVec 8)) (st : SocketType) (peer? : Option SockaddrIn)
    (h : checkRecvfromErr ret outBytes st peer? = true)
    (hmBase : recvfromFaultBaseMem s ret = s.mem)
    (hos : recvfromPostOs s = s.os) :
    ∃ e : BitVec 64,
      (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
      buildRecvfromPost s ret outBytes = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-e)) := by
  unfold checkRecvfromErr at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨hout, hkind⟩
  have hslt : ret.slt 0#64 = true := by
    rcases hkind with (hs | hn) | ⟨⟨_, _⟩, hinv⟩
    · have h1 := isSocketErrnoBool_neg_slt hs
      rwa [BitVec.neg_neg] at h1
    · have hretEq : ret = -ENOTCONN := by rw [← BitVec.neg_neg (x := ret), hn]
      rw [hretEq]; decide
    · have hretEq : ret = -EINVAL := by rw [← BitVec.neg_neg (x := ret), hinv]
      rw [hretEq]; decide
  have he : IsSocketErrno (-ret) ∨ -ret = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ -ret = EINVAL) := by
    rcases hkind with (hs | hn) | ⟨⟨hnone, hst⟩, hinv⟩
    · exact Or.inl (isSocketErrnoBool_sound hs)
    · exact Or.inr (Or.inl hn)
    · have hst' : st = .stream := by cases st; rfl; cases hst; cases hst
      exact Or.inr (Or.inr ⟨hnone, hst', hinv⟩)
  refine ⟨-ret, he, ?_⟩
  unfold buildRecvfromPost
  rw [hslt, hmBase, hos, hout, BitVec.neg_neg]; rfl

private theorem checkRecvfromFinish_sound (s : State) (ret : BitVec 64)
    (outBytes : List (BitVec 8)) (st : SocketType) (peer? : Option SockaddrIn)
    (applySrc : Memory → Memory)
    (h : checkRecvfromFinish s ret outBytes st peer? = true)
    (hmBase : recvfromFaultBaseMem s ret = s.mem)
    (hos : recvfromPostOs s = s.os)
    (hsrc : ret.slt 0#64 = false →
      buildRecvfromPost s ret outBytes =
        applySyscallResult s (AsmCore.SyscallResult.retVal
          (applySrc (s.mem.writeBytes (s.readReg64 Reg.x1) outBytes)) s.os ret)) :
    let len'     := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
    let hasTrunc := ((s.readReg64 Reg.x3).truncate 32 &&& MSG_TRUNC) != 0#32
    let post     := fun r => buildRecvfromPost s ret outBytes = applySyscallResult s r
    (∃ origLen : Nat, ∃ bs : List (BitVec 8),
      (if hasTrunc && (st == .dgram || st == .seqpacket) then
        origLen ≤ INT_MAX ∧ bs.length = min len' origLen
       else
        origLen ≤ len' ∧ bs.length = origLen) ∧
      post (AsmCore.SyscallResult.retVal
        (applySrc (s.mem.writeBytes (s.readReg64 Reg.x1) bs)) s.os (BitVec.ofNat 64 origLen))) ∨
    (∃ e : BitVec 64,
      (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
      post (AsmCore.SyscallResult.retVal s.mem s.os (-e))) := by
  unfold checkRecvfromFinish at h
  dsimp only [CpuState.readReg32] at h ⊢
  simp only [Bool.or_eq_true] at h
  rcases h with hok | herr
  · left
    cases htr : (((s.readReg64 Reg.x3).truncate 32 &&& MSG_TRUNC) != 0#32 &&
        (st == .dgram || st == .seqpacket))
    · simp only [htr, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hok ⊢
      have hleInt : ret.toNat ≤ INT_MAX := by
        have h0 := hok.1
        have h1 : min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT ≤ MAX_RW_COUNT := Nat.min_le_right _ _
        unfold MAX_RW_COUNT at h0 h1
        unfold INT_MAX
        omega
      refine ⟨ret.toNat, outBytes, hok, ?_⟩
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact hsrc (bv64_slt_zero_false_of_toNat_le_intMax hleInt)
    · simp only [htr, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok ⊢
      refine ⟨ret.toNat, outBytes, hok, ?_⟩
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact hsrc (bv64_slt_zero_false_of_toNat_le_intMax hok.1)
  · right
    exact checkRecvfromErr_sound s ret outBytes st peer? herr hmBase hos

private theorem checkRecvfromCheckSrcAddr_sound (s : State) (ret : BitVec 64)
    (outBytes : List (BitVec 8)) (st : SocketType) (peer? : Option SockaddrIn)
    (bufWritable : Bool) :
    (let len'       := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
     let srcAddr    := s.readReg64 Reg.x4
     let addrlenPtr := s.readReg64 Reg.x5
     if srcAddr == 0#64 then
       if bufWritable then
         checkRecvfromFinish s ret outBytes st peer?
       else
         ((ret == EFAULT_RET || ret == 0#64) && outBytes.isEmpty) ||
         checkRecvfromErr ret outBytes st peer?
     else
       match peer? with
       | none => false
       | some _ =>
         let checkFailSrc (errRet : BitVec 64) : Bool :=
           if bufWritable then
             (ret == errRet && decide (outBytes.length ≤ len')) ||
             checkRecvfromErr ret outBytes st peer?
           else
             ((ret == EFAULT_RET || ret == errRet) && outBytes.isEmpty) ||
             checkRecvfromErr ret outBytes st peer?
         if !decide (addrlenPtr.toNat + 4 ≤ USER_VA_LIMIT) || !s.mem.allPerm (·.r) addrlenPtr 4 then
           checkFailSrc EFAULT_RET
         else if !s.mem.canRead addrlenPtr 4 then
           false
         else
           let userLen := s.mem.read32 addrlenPtr
           if userLen.slt 0#32 then
             checkFailSrc (-EINVAL)
           else
             let klen : Nat := if st == .dgram then 16 else 0
             let copyLen := min userLen.toNat klen
             if !s.mem.canWrite addrlenPtr 4 then
               if !s.mem.canWrite addrlenPtr 1 then
                 checkFailSrc EFAULT_RET
               else
                 false
             else if copyLen > 0 && (!decide (srcAddr.toNat + copyLen ≤ USER_VA_LIMIT) ||
                 !s.mem.canWrite srcAddr copyLen) then
               if !decide (srcAddr.toNat + copyLen ≤ USER_VA_LIMIT) || !s.mem.canWrite srcAddr 1 then
                 checkFailSrc EFAULT_RET
               else
                 false
             else if bufWritable then
               checkRecvfromFinish s ret outBytes st peer?
             else
               ((ret == EFAULT_RET || ret == 0#64) && outBytes.isEmpty) ||
               checkRecvfromErr ret outBytes st peer?) = true →
    (hvaOk : decide ((s.readReg64 Reg.x1).toNat + min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT ≤ USER_VA_LIMIT) = true) →
    (hflOk : ((s.readReg64 Reg.x3).truncate 32 &&& ~~~(MSG_TRUNC ||| MSG_DONTWAIT ||| MSG_NOSIGNAL)) == 0#32) →
    (htrOk : !(((s.readReg64 Reg.x3).truncate 32 &&& MSG_TRUNC) != 0#32 && st == .stream) = true) →
    (∀ peer, peer? = some peer →
      ∃ fd desc, s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) = .ok (fd, desc) ∧
        desc.kind = .socket (.inet st (.connected peer))) →
    (hos : recvfromPostOs s = s.os) →
    let buf        := s.readReg64 Reg.x1
    let len'       := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
    let hasTrunc   := ((s.readReg64 Reg.x3).truncate 32 &&& MSG_TRUNC) != 0#32
    let srcAddr    := s.readReg64 Reg.x4
    let addrlenPtr := s.readReg64 Reg.x5
    let post       := fun r => buildRecvfromPost s ret outBytes = applySyscallResult s r
    let recvErr : Prop :=
      ∃ e : BitVec 64,
        (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
        post (AsmCore.SyscallResult.retVal s.mem s.os (-e))
    if srcAddr == 0#64 then
      if bufWritable then
        (∃ origLen : Nat, ∃ bs : List (BitVec 8),
          (if hasTrunc && (st == .dgram || st == .seqpacket) then
            origLen ≤ INT_MAX ∧ bs.length = min len' origLen
           else
            origLen ≤ len' ∧ bs.length = origLen) ∧
          post (AsmCore.SyscallResult.retVal (s.mem.writeBytes buf bs) s.os (BitVec.ofNat 64 origLen))) ∨
        recvErr
      else
        post (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∨
        recvErr ∨
        post (AsmCore.SyscallResult.retVal s.mem s.os 0#64)
    else
      match peer? with
      | none =>
        post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom srcAddr on AF_UNIX socket")
      | some peer =>
        let failSrc (mBase : Memory) (errRet : BitVec 64) : Prop :=
          if bufWritable then
            (∃ bs : List (BitVec 8), bs.length ≤ len' ∧
              post (AsmCore.SyscallResult.retVal (mBase.writeBytes buf bs) s.os errRet)) ∨
            recvErr
          else
            post (AsmCore.SyscallResult.retVal mBase s.os EFAULT_RET) ∨
            post (AsmCore.SyscallResult.retVal mBase s.os errRet) ∨
            recvErr
        if !decide (addrlenPtr.toNat + 4 ≤ USER_VA_LIMIT) || !s.mem.allPerm (·.r) addrlenPtr 4 then
          failSrc s.mem EFAULT_RET
        else if !s.mem.canRead addrlenPtr 4 then
          post (AsmCore.SyscallResult.trap s.mem s.os "recvfrom addrlen in lazy-free memory")
        else
          let userLen := s.mem.read32 addrlenPtr
          if userLen.slt 0#32 then
            failSrc s.mem (-EINVAL)
          else
            let klen : Nat := if st == .dgram then 16 else 0
            let copyLen := min userLen.toNat klen
            if !s.mem.canWrite addrlenPtr 4 then
              if !s.mem.canWrite addrlenPtr 1 then
                failSrc s.mem EFAULT_RET
              else
                post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom partial-fault addrlen")
            else
              let mLen := s.mem.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
              if copyLen > 0 && (!decide (srcAddr.toNat + copyLen ≤ USER_VA_LIMIT) ||
                  !s.mem.canWrite srcAddr copyLen) then
                if !decide (srcAddr.toNat + copyLen ≤ USER_VA_LIMIT) || !s.mem.canWrite srcAddr 1 then
                  failSrc mLen EFAULT_RET
                else
                  post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom partial-fault srcAddr")
              else
                let sinBytes := encodeSockaddrIn peer
                let applySrc (m : Memory) : Memory :=
                  let m1 := m.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                  if copyLen > 0 then m1.writeBytes srcAddr (sinBytes.take copyLen) else m1
                if bufWritable then
                  (∃ origLen : Nat, ∃ bs : List (BitVec 8),
                    (if hasTrunc && (st == .dgram || st == .seqpacket) then
                      origLen ≤ INT_MAX ∧ bs.length = min len' origLen
                     else
                      origLen ≤ len' ∧ bs.length = origLen) ∧
                    post (AsmCore.SyscallResult.retVal
                      (applySrc (s.mem.writeBytes buf bs)) s.os (BitVec.ofNat 64 origLen))) ∨
                  recvErr
                else
                  post (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∨
                  recvErr ∨
                  post (AsmCore.SyscallResult.retVal (applySrc s.mem) s.os 0#64) := by
  intro h hvaOk hflOk htrOk hpeer hos
  dsimp only at h ⊢
  have hfailSrcMem : ∀ (errRet : BitVec 64), errRet.slt 0#64 = true →
      recvfromFaultBaseMem s ret = s.mem →
      (if bufWritable then
          (ret == errRet && decide (outBytes.length ≤ min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT)) ||
          checkRecvfromErr ret outBytes st peer?
        else
          ((ret == EFAULT_RET || ret == errRet) && outBytes.isEmpty) ||
          checkRecvfromErr ret outBytes st peer?) = true →
      (if bufWritable then
          (∃ bs : List (BitVec 8), bs.length ≤ min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT ∧
            buildRecvfromPost s ret outBytes =
              applySyscallResult s (AsmCore.SyscallResult.retVal (s.mem.writeBytes (s.readReg64 Reg.x1) bs) s.os errRet)) ∨
          (∃ e : BitVec 64,
            (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
            buildRecvfromPost s ret outBytes = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-e)))
        else
          buildRecvfromPost s ret outBytes = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∨
          buildRecvfromPost s ret outBytes = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os errRet) ∨
          (∃ e : BitVec 64,
            (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
            buildRecvfromPost s ret outBytes = applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os (-e)))) := by
    intro errRet hslt hmBase hchk
    cases bufWritable
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hchk ⊢
      rcases hchk with hret | herr
      · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at hret
        rcases hret with ⟨hef | herr', hout⟩
        · left; unfold buildRecvfromPost; rw [hmBase, hos, hef, hout]; rfl
        · right; left; unfold buildRecvfromPost; rw [hmBase, hos, herr', hslt, hout]; rfl
      · right; right; exact checkRecvfromErr_sound s ret outBytes st peer? herr hmBase hos
    · simp only [↓reduceIte, Bool.or_eq_true] at hchk ⊢
      rcases hchk with hret | herr
      · left
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hret
        refine ⟨outBytes, hret.2, ?_⟩
        unfold buildRecvfromPost; rw [hmBase, hos, hret.1, hslt]; rfl
      · right; exact checkRecvfromErr_sound s ret outBytes st peer? herr hmBase hos
  by_cases hsrc0 : (s.readReg64 Reg.x4 == 0#64) = true
  · have hmBase0 : recvfromFaultBaseMem s ret = s.mem := by
      unfold recvfromFaultBaseMem
      simp [beq_iff_eq.mp hsrc0]
    simp only [hsrc0, ↓reduceIte] at h ⊢
    cases bufWritable
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h ⊢
      rcases h with hret | herr
      · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at hret
        rcases hret with ⟨hef | h0, hout⟩
        · left; unfold buildRecvfromPost; rw [hmBase0, hos, hef, hout]; rfl
        · right; right; unfold buildRecvfromPost; simp only [h0, hsrc0, hos, ↓reduceIte, hout]; rfl
      · right; left; exact checkRecvfromErr_sound s ret outBytes st peer? herr hmBase0 hos
    · simp only [↓reduceIte] at h ⊢
      refine checkRecvfromFinish_sound s ret outBytes st peer? id h hmBase0 hos ?_
      intro hslt
      unfold buildRecvfromPost
      simp only [hslt, hsrc0, hos, Bool.false_eq_true, ↓reduceIte, id_eq]
  · have hsrc0 : (s.readReg64 Reg.x4 == 0#64) = false := Bool.eq_false_iff.mpr hsrc0
    have hsrcNe : (s.readReg64 Reg.x4 != 0#64) = true := by
      simp [bne, hsrc0]
    simp only [hsrc0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases peer? with
    | none => cases h
    | some peer =>
      rcases hpeer peer rfl with ⟨fd, desc, hfd, hk⟩
      dsimp only at h ⊢
      cases halR : (!decide ((s.readReg64 Reg.x5).toNat + 4 ≤ USER_VA_LIMIT) ||
          !s.mem.allPerm (·.r) (s.readReg64 Reg.x5) 4)
      · have halR1 : decide ((s.readReg64 Reg.x5).toNat + 4 ≤ USER_VA_LIMIT) = true := by
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at halR; exact halR.1
        have halR2 : s.mem.allPerm (·.r) (s.readReg64 Reg.x5) 4 = true := by
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at halR; exact halR.2
        simp only [halR, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases halC : !s.mem.canRead (s.readReg64 Reg.x5) 4
        · have halC1 : s.mem.canRead (s.readReg64 Reg.x5) 4 = true := by
            simpa [Bool.not_eq_false'] using halC
          simp only [halC, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hul : (s.mem.read32 (s.readReg64 Reg.x5)).slt 0#32
          · simp only [hul, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases halW : !s.mem.canWrite (s.readReg64 Reg.x5) 4
            · have halW1 : s.mem.canWrite (s.readReg64 Reg.x5) 4 = true := by
                simpa [Bool.not_eq_false'] using halW
              simp only [halW, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hsrcW : (decide (min (s.mem.read32 (s.readReg64 Reg.x5)).toNat (if st == .dgram then 16 else 0) > 0) &&
                  (!decide ((s.readReg64 Reg.x4).toNat + min (s.mem.read32 (s.readReg64 Reg.x5)).toNat (if st == .dgram then 16 else 0) ≤ USER_VA_LIMIT) ||
                    !s.mem.canWrite (s.readReg64 Reg.x4) (min (s.mem.read32 (s.readReg64 Reg.x5)).toNat (if st == .dgram then 16 else 0))))
              · have hmBaseOk : recvfromFaultBaseMem s ret = s.mem := by
                  unfold recvfromFaultBaseMem
                  dsimp only [CpuState.readReg32]
                  simp only [hvaOk, hflOk, hsrcNe, hfd, hk, halR1, halR2, halC1, hul, halW1,
                    hsrcW, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, ite_self]
                simp only [hsrcW, Bool.false_eq_true, ↓reduceIte] at h ⊢
                let klen : Nat := if st == .dgram then 16 else 0
                let copyLen := min (s.mem.read32 (s.readReg64 Reg.x5)).toNat klen
                let sinBytes := encodeSockaddrIn peer
                let applySrc : Memory → Memory := fun m =>
                  let m1 := m.writeBytes (s.readReg64 Reg.x5) (leBytes32 (BitVec.ofNat 32 klen))
                  if copyLen > 0 then m1.writeBytes (s.readReg64 Reg.x4) (sinBytes.take copyLen) else m1
                cases bufWritable
                · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h ⊢
                  rcases h with hret | herr
                  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at hret
                    rcases hret with ⟨hef | h0, hout⟩
                    · left; unfold buildRecvfromPost; rw [hmBaseOk, hos, hef, hout]; rfl
                    · right; right
                      unfold buildRecvfromPost
                      dsimp only [CpuState.readReg32]
                      simp only [h0, hsrc0, hos, Bool.false_eq_true, ↓reduceIte, hfd, hk, hout]
                      rfl
                  · right; left; exact checkRecvfromErr_sound s ret outBytes st (some peer) herr hmBaseOk hos
                · simp only [↓reduceIte] at h ⊢
                  refine checkRecvfromFinish_sound s ret outBytes st (some peer) applySrc h hmBaseOk hos ?_
                  intro hslt
                  unfold buildRecvfromPost
                  dsimp only [CpuState.readReg32, applySrc, klen, copyLen, sinBytes]
                  simp only [hslt, hsrc0, hos, Bool.false_eq_true, ↓reduceIte, hfd, hk]
              · simp only [hsrcW, ↓reduceIte] at h ⊢
                cases hsrcW1 : (!decide ((s.readReg64 Reg.x4).toNat + min (s.mem.read32 (s.readReg64 Reg.x5)).toNat (if st == .dgram then 16 else 0) ≤ USER_VA_LIMIT) ||
                    !s.mem.canWrite (s.readReg64 Reg.x4) 1)
                · simp only [hsrcW1, Bool.false_eq_true, ↓reduceIte] at h
                · simp only [hsrcW1, ↓reduceIte] at h ⊢
                  by_cases hef : ret = EFAULT_RET
                  · have hmBaseLen : recvfromFaultBaseMem s ret =
                        s.mem.writeBytes (s.readReg64 Reg.x5)
                          (leBytes32 (BitVec.ofNat 32 (if st == .dgram then 16 else 0))) := by
                      unfold recvfromFaultBaseMem
                      dsimp only [CpuState.readReg32]
                      have htr' : (!(((s.readReg64 Reg.x3).truncate 32 &&& MSG_TRUNC) != 0#32 && st == .stream)) = true := htrOk
                      simp only [hef, beq_self_eq_true, hvaOk, hflOk, hsrcNe, hfd, hk,
                        halR1, halR2, halC1, hul, halW1, hsrcW, Bool.not_false, Bool.and_true, ↓reduceIte]
                      have hcond : (!((BitVec.truncate 32 (s.readReg64 Reg.x3) &&& MSG_TRUNC) != 0#32 && st == .stream)) = true := htr'
                      rw [hcond]; simp only [↓reduceIte]
                    cases bufWritable
                    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h ⊢
                      have hout : outBytes = [] := by
                        rcases h with hret | herr
                        · simp only [Bool.and_eq_true, List.isEmpty_iff] at hret; exact hret.2
                        · unfold checkRecvfromErr at herr
                          simp only [Bool.and_eq_true, List.isEmpty_iff] at herr; exact herr.1
                      left
                      unfold buildRecvfromPost
                      rw [hmBaseLen, hos, hef, hout]; rfl
                    · simp only [↓reduceIte, Bool.or_eq_true] at h ⊢
                      have hle : outBytes.length ≤ min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT := by
                        rcases h with hret | herr
                        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hret; exact hret.2
                        · unfold checkRecvfromErr at herr
                          simp only [Bool.and_eq_true, List.isEmpty_iff] at herr
                          rw [herr.1]; exact Nat.zero_le _
                      left
                      refine ⟨outBytes, hle, ?_⟩
                      unfold buildRecvfromPost
                      rw [hmBaseLen, hos, hef]; rfl
                  · have hmBaseNe : recvfromFaultBaseMem s ret = s.mem := by
                      unfold recvfromFaultBaseMem
                      simp [beq_eq_false_iff_ne.mpr hef]
                    cases bufWritable
                    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
                        beq_eq_false_iff_ne.mpr hef, Bool.or_self, Bool.false_and, false_or] at h ⊢
                      right; right
                      exact checkRecvfromErr_sound s ret outBytes st (some peer) h hmBaseNe hos
                    · simp only [↓reduceIte, Bool.or_eq_true,
                        beq_eq_false_iff_ne.mpr hef, Bool.false_and, Bool.false_eq_true, false_or] at h ⊢
                      right
                      exact checkRecvfromErr_sound s ret outBytes st (some peer) h hmBaseNe hos
            · have hmBaseAlW : recvfromFaultBaseMem s ret = s.mem := by
                have halW0 : s.mem.canWrite (s.readReg64 Reg.x5) 4 = false := by
                  simpa [Bool.not_eq_true'] using halW
                unfold recvfromFaultBaseMem
                dsimp only [CpuState.readReg32]
                simp only [hfd, hk, halW0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                split <;> rfl
              simp only [halW, ↓reduceIte] at h ⊢
              cases halW1 : !s.mem.canWrite (s.readReg64 Reg.x5) 1
              · simp only [halW1, Bool.false_eq_true, ↓reduceIte] at h
              · simp only [halW1, ↓reduceIte] at h ⊢
                exact hfailSrcMem EFAULT_RET (by decide) hmBaseAlW h
          · have hmBaseUl : recvfromFaultBaseMem s ret = s.mem := by
              unfold recvfromFaultBaseMem
              dsimp only [CpuState.readReg32]
              simp only [hfd, hk, hul, Bool.not_true, Bool.and_false, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]
              split <;> rfl
            simp only [hul, ↓reduceIte] at h ⊢
            exact hfailSrcMem (-EINVAL) (by decide) hmBaseUl h
        · simp only [halC, ↓reduceIte] at h; cases h
      · have hmBaseAlR : recvfromFaultBaseMem s ret = s.mem := by
          unfold recvfromFaultBaseMem
          dsimp only [CpuState.readReg32]
          simp only [hfd, hk]
          simp only [Bool.or_eq_true, Bool.not_eq_true'] at halR
          rcases halR with h1 | h2
          · simp only [h1, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            split <;> rfl
          · simp only [h2, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            split <;> rfl
        simp only [halR, ↓reduceIte] at h ⊢
        exact hfailSrcMem EFAULT_RET (by decide) hmBaseAlR h

private theorem checkRecvfromDoRecv_sound (s : State) (ret : BitVec 64)
    (outBytes : List (BitVec 8)) (st : SocketType) (peer? : Option SockaddrIn) :
    checkRecvfromDoRecv s ret outBytes st peer? = true →
    (hvaOk : decide ((s.readReg64 Reg.x1).toNat + min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT ≤ USER_VA_LIMIT) = true) →
    (hflOk : ((s.readReg64 Reg.x3).truncate 32 &&& ~~~(MSG_TRUNC ||| MSG_DONTWAIT ||| MSG_NOSIGNAL)) == 0#32) →
    (htrOk : !(((s.readReg64 Reg.x3).truncate 32 &&& MSG_TRUNC) != 0#32 && st == .stream) = true) →
    (∀ peer, peer? = some peer →
      ∃ fd desc, s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) = .ok (fd, desc) ∧
        desc.kind = .socket (.inet st (.connected peer))) →
    (hos : recvfromPostOs s = s.os) →
    let buf        := s.readReg64 Reg.x1
    let len'       := min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT
    let hasTrunc   := ((s.readReg64 Reg.x3).truncate 32 &&& MSG_TRUNC) != 0#32
    let srcAddr    := s.readReg64 Reg.x4
    let addrlenPtr := s.readReg64 Reg.x5
    let post       := fun r => buildRecvfromPost s ret outBytes = applySyscallResult s r
    let recvErr : Prop :=
      ∃ e : BitVec 64,
        (IsSocketErrno e ∨ e = ENOTCONN ∨ (peer?.isNone ∧ st = .stream ∧ e = EINVAL)) ∧
        post (AsmCore.SyscallResult.retVal s.mem s.os (-e))
    let checkSrcAddr (bufWritable : Bool) : Prop :=
      if srcAddr == 0#64 then
        if bufWritable then
          (∃ origLen : Nat, ∃ bs : List (BitVec 8),
            (if hasTrunc && (st == .dgram || st == .seqpacket) then
              origLen ≤ INT_MAX ∧ bs.length = min len' origLen
             else
              origLen ≤ len' ∧ bs.length = origLen) ∧
            post (AsmCore.SyscallResult.retVal (s.mem.writeBytes buf bs) s.os (BitVec.ofNat 64 origLen))) ∨
          recvErr
        else
          post (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∨
          recvErr ∨
          post (AsmCore.SyscallResult.retVal s.mem s.os 0#64)
      else
        match peer? with
        | none =>
          post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom srcAddr on AF_UNIX socket")
        | some peer =>
          let failSrc (mBase : Memory) (errRet : BitVec 64) : Prop :=
            if bufWritable then
              (∃ bs : List (BitVec 8), bs.length ≤ len' ∧
                post (AsmCore.SyscallResult.retVal (mBase.writeBytes buf bs) s.os errRet)) ∨
              recvErr
            else
              post (AsmCore.SyscallResult.retVal mBase s.os EFAULT_RET) ∨
              post (AsmCore.SyscallResult.retVal mBase s.os errRet) ∨
              recvErr
          if !decide (addrlenPtr.toNat + 4 ≤ USER_VA_LIMIT) || !s.mem.allPerm (·.r) addrlenPtr 4 then
            failSrc s.mem EFAULT_RET
          else if !s.mem.canRead addrlenPtr 4 then
            post (AsmCore.SyscallResult.trap s.mem s.os "recvfrom addrlen in lazy-free memory")
          else
            let userLen := s.mem.read32 addrlenPtr
            if userLen.slt 0#32 then
              failSrc s.mem (-EINVAL)
            else
              let klen : Nat := if st == .dgram then 16 else 0
              let copyLen := min userLen.toNat klen
              if !s.mem.canWrite addrlenPtr 4 then
                if !s.mem.canWrite addrlenPtr 1 then
                  failSrc s.mem EFAULT_RET
                else
                  post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom partial-fault addrlen")
              else
                let mLen := s.mem.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                if copyLen > 0 && (!decide (srcAddr.toNat + copyLen ≤ USER_VA_LIMIT) ||
                    !s.mem.canWrite srcAddr copyLen) then
                  if !decide (srcAddr.toNat + copyLen ≤ USER_VA_LIMIT) || !s.mem.canWrite srcAddr 1 then
                    failSrc mLen EFAULT_RET
                  else
                    post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom partial-fault srcAddr")
                else
                  let sinBytes := encodeSockaddrIn peer
                  let applySrc (m : Memory) : Memory :=
                    let m1 := m.writeBytes addrlenPtr (leBytes32 (BitVec.ofNat 32 klen))
                    if copyLen > 0 then m1.writeBytes srcAddr (sinBytes.take copyLen) else m1
                  if bufWritable then
                    (∃ origLen : Nat, ∃ bs : List (BitVec 8),
                      (if hasTrunc && (st == .dgram || st == .seqpacket) then
                        origLen ≤ INT_MAX ∧ bs.length = min len' origLen
                       else
                        origLen ≤ len' ∧ bs.length = origLen) ∧
                      post (AsmCore.SyscallResult.retVal
                        (applySrc (s.mem.writeBytes buf bs)) s.os (BitVec.ofNat 64 origLen))) ∨
                    recvErr
                  else
                    post (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET) ∨
                    recvErr ∨
                    post (AsmCore.SyscallResult.retVal (applySrc s.mem) s.os 0#64)
    if len' > 0 && !s.mem.canWrite buf len' then
      if !s.mem.canWrite buf 1 then
        checkSrcAddr false
      else
        post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled recvfrom partial-fault buf")
    else
      checkSrcAddr true := by
  intro h hvaOk hflOk htrOk hpeer hos
  unfold checkRecvfromDoRecv at h
  dsimp only [CpuState.readReg32] at h ⊢
  cases hbw : (decide (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT > 0) &&
      !s.mem.canWrite (s.readReg64 Reg.x1) (min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT))
  · simp only [hbw, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hsub := checkRecvfromCheckSrcAddr_sound s ret outBytes st peer? true
      (by simpa only [↓reduceIte] using h) hvaOk hflOk htrOk hpeer hos
    simpa only [↓reduceIte] using hsub
  · simp only [hbw, ↓reduceIte] at h ⊢
    cases hbw1 : !s.mem.canWrite (s.readReg64 Reg.x1) 1
    · simp only [hbw1, Bool.false_eq_true, ↓reduceIte] at h
    · simp only [hbw1, ↓reduceIte] at h ⊢
      have hsub := checkRecvfromCheckSrcAddr_sound s ret outBytes st peer? false
        (by simpa only [Bool.false_eq_true, ↓reduceIte] using h) hvaOk hflOk htrOk hpeer hos
      simpa only [Bool.false_eq_true, ↓reduceIte] using hsub

theorem checkRecvfromOutcome_sound (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (h : checkRecvfromOutcome s ret outBytes = true) :
    execRecvfromRel s (buildRecvfromPost s ret outBytes) := by
  unfold checkRecvfromOutcome at h
  unfold execRecvfromRel AsmCore.execRecvfromRel
  dsimp only [arm64Abi, arm64Args, CpuState.readReg32] at h ⊢
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  cases hva : !decide ((s.readReg64 Reg.x1).toNat + min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT ≤ USER_VA_LIMIT)
  · have hvaOk : decide ((s.readReg64 Reg.x1).toNat + min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT ≤ USER_VA_LIMIT) = true := by
      simpa [Bool.not_eq_false'] using hva
    simp only [hva, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hfd : s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
    | errno e =>
      simp only [hfd, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
      have hmBase : recvfromFaultBaseMem s ret = s.mem := by
        unfold recvfromFaultBaseMem; dsimp only [CpuState.readReg32]
        simp only [hfd]; split <;> rfl
      have hos : recvfromPostOs s = s.os := by
        unfold recvfromPostOs; dsimp only [CpuState.readReg32]
        simp only [hfd, ite_self]
      unfold buildRecvfromPost
      rw [hmBase, hos, h.1, h.2]
      have hslt : (-e).slt 0#64 = true := by
        dsimp only [FsState.lookupFd] at hfd
        cases hslot : s.os.fs.lookupFdSlot ((s.readReg64 Reg.x0).truncate 32) with
        | errno e' =>
          rw [hslot] at hfd; cases hfd
          dsimp only [FsState.lookupFdSlot] at hslot
          split at hslot
          · cases hslot; decide
          · split at hslot
            · split at hslot
              · cases hslot
              · cases hslot; decide
            · split at hslot <;> cases hslot
        | trap _ => rw [hslot] at hfd; cases hfd
        | ok _ => rw [hslot] at hfd; cases hfd
      simp only [hslt, ↓reduceIte]; rfl
    | trap msg => simp only [hfd] at h; cases h
    | ok pair =>
      rcases pair with ⟨fd, desc⟩
      simp only [hfd] at h ⊢
      cases hk : desc.kind with
      | custom _ => simp only [hk] at h; cases h
      | localFile | localDir | stdio | memfd | oPath | devUrandom | eventfd _ | epoll _ | pipeEnd _ _ =>
        simp only [hk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
        have hmBase : recvfromFaultBaseMem s ret = s.mem := by
          unfold recvfromFaultBaseMem; dsimp only [CpuState.readReg32]
          simp only [hfd, hk]; split <;> rfl
        have hos : recvfromPostOs s = s.os := by
          unfold recvfromPostOs; dsimp only [CpuState.readReg32]
          simp only [hfd, hk, ite_self]
        unfold buildRecvfromPost; rw [hmBase, hos, h.1, h.2]; rfl
      | socket sock =>
        simp only [hk] at h ⊢
        cases hfl : (((s.readReg64 Reg.x3).truncate 32 &&& ~~~(MSG_TRUNC ||| MSG_DONTWAIT ||| MSG_NOSIGNAL)) != 0#32)
        · have hflOk : ((s.readReg64 Reg.x3).truncate 32 &&& ~~~(MSG_TRUNC ||| MSG_DONTWAIT ||| MSG_NOSIGNAL)) == 0#32 := by
            simpa [bne] using hfl
          simp only [hfl, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hsock : sock with
          | unix st =>
            simp only [hsock] at h ⊢
            cases hts : ((((s.readReg64 Reg.x3).truncate 32 &&& MSG_TRUNC) != 0#32) && st == .stream)
            · simp only [hts, Bool.false_eq_true, ↓reduceIte] at h ⊢
              exact checkRecvfromDoRecv_sound s ret outBytes st none h hvaOk hflOk
                (by simp [hts]) (fun _ hc => by cases hc)
                (by unfold recvfromPostOs; dsimp only [CpuState.readReg32]; simp only [hfd, hk, hsock, ite_self])
            · simp only [hts, ↓reduceIte] at h; cases h
          | inet st sockState =>
            simp only [hsock] at h ⊢
            cases sockState with
            | connecting _ => cases h
            | unconnected =>
              cases st with
              | stream =>
                cases htr : (((s.readReg64 Reg.x3).truncate 32 &&& MSG_TRUNC) != 0#32)
                · simp only [htr, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  have hos : recvfromPostOs s = s.os := by
                    unfold recvfromPostOs; dsimp only [CpuState.readReg32]
                    simp only [hfd, hk, hsock, ite_self]
                  cases hshut : desc.sockRcvShutdown
                  · simp only [hshut, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
                    have hmBase : recvfromFaultBaseMem s ret = s.mem := by
                      unfold recvfromFaultBaseMem; dsimp only [CpuState.readReg32]
                      simp only [hfd, hk, hsock]; split <;> rfl
                    unfold buildRecvfromPost; rw [hmBase, hos, h.1, h.2]; rfl
                  · simp only [hshut, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
                    unfold buildRecvfromPost; dsimp only [CpuState.readReg32]
                    simp only [h.1, h.2, hos, show (0#64 : BitVec 64).slt 0#64 = false by decide,
                      Bool.false_eq_true, ↓reduceIte, hfd, hk, hsock, ite_self]; rfl
                · simp only [htr, ↓reduceIte] at h; cases h
              | dgram | seqpacket => cases h
            | connectFailed _ =>
              cases st with
              | stream =>
                cases htr : (((s.readReg64 Reg.x3).truncate 32 &&& MSG_TRUNC) != 0#32)
                · simp only [htr, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases hclr : !desc.sockErrCleared
                  · simp only [hclr, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    have hos : recvfromPostOs s = s.os := by
                      unfold recvfromPostOs; dsimp only [CpuState.readReg32]
                      simp only [hfd, hk, hsock, hclr, Bool.false_eq_true, ↓reduceIte, ite_self]
                    cases hshut : desc.sockRcvShutdown
                    · simp only [hshut, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
                      have hmBase : recvfromFaultBaseMem s ret = s.mem := by
                        unfold recvfromFaultBaseMem; dsimp only [CpuState.readReg32]
                        simp only [hfd, hk, hsock]; split <;> rfl
                      unfold buildRecvfromPost; rw [hmBase, hos, h.1, h.2]; rfl
                    · simp only [hshut, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
                      unfold buildRecvfromPost; dsimp only [CpuState.readReg32]
                      simp only [h.1, h.2, hos, show (0#64 : BitVec 64).slt 0#64 = false by decide,
                        Bool.false_eq_true, ↓reduceIte, hfd, hk, hsock, ite_self]; rfl
                  · simp only [hclr, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
                      beq_iff_eq, List.isEmpty_iff] at h ⊢
                    have hos : recvfromPostOs s =
                        s.os.setFs (s.os.fs.setFd fd (some { desc with sockErrCleared := true })) := by
                      unfold recvfromPostOs; dsimp only [CpuState.readReg32]
                      simp only [hvaOk, ↓reduceIte, hfd, hk, hsock, hclr]
                    rcases h with ⟨hout, herr | hret⟩
                    · left
                      refine ⟨-ret, isSocketErrnoBool_sound herr, ?_⟩
                      have hslt : ret.slt 0#64 = true := by
                        have h1 := isSocketErrnoBool_neg_slt herr
                        rwa [BitVec.neg_neg] at h1
                      have hmBase : recvfromFaultBaseMem s ret = s.mem := by
                        unfold recvfromFaultBaseMem; dsimp only [CpuState.readReg32]
                        simp only [hfd, hk, hsock]; split <;> rfl
                      unfold buildRecvfromPost
                      rw [hslt, hmBase, hos, hout, BitVec.neg_neg, hk, hsock]; rfl
                    · right
                      cases hshut : desc.sockRcvShutdown
                      · simp only [hshut, Bool.false_eq_true, ↓reduceIte] at hret ⊢
                        have hmBase : recvfromFaultBaseMem s ret = s.mem := by
                          unfold recvfromFaultBaseMem; dsimp only [CpuState.readReg32]
                          simp only [hfd, hk, hsock]; split <;> rfl
                        unfold buildRecvfromPost
                        rw [hmBase, hos, hret, hout, hk, hsock, hshut]; rfl
                      · simp only [hshut, ↓reduceIte] at hret ⊢
                        unfold buildRecvfromPost; dsimp only [CpuState.readReg32]
                        simp only [hret, hout, hos, show (0#64 : BitVec 64).slt 0#64 = false by decide,
                          Bool.false_eq_true, ↓reduceIte, hfd, hk, hsock, hshut, ite_self]; rfl
                · simp only [htr, ↓reduceIte] at h; cases h
              | dgram | seqpacket => cases h
            | connected peer =>
              cases st with
              | stream =>
                cases htr : (((s.readReg64 Reg.x3).truncate 32 &&& MSG_TRUNC) != 0#32)
                · simp only [htr, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  simpa [htr] using checkRecvfromDoRecv_sound s ret outBytes .stream (some peer) h
                    hvaOk hflOk (by simp [htr])
                    (fun p hp => by
                      cases hp
                      exact ⟨fd, desc, hfd, by rw [hk, hsock]⟩)
                    (by unfold recvfromPostOs; dsimp only [CpuState.readReg32]; simp only [hfd, hk, hsock, ite_self])
                · simp only [htr, ↓reduceIte] at h; cases h
              | dgram =>
                exact checkRecvfromDoRecv_sound s ret outBytes .dgram (some peer) h
                  hvaOk hflOk (by simp [show (SocketType.dgram == SocketType.stream) = false from rfl])
                  (fun p hp => by
                    cases hp
                    exact ⟨fd, desc, hfd, by rw [hk, hsock]⟩)
                  (by unfold recvfromPostOs; dsimp only [CpuState.readReg32]; simp only [hfd, hk, hsock, ite_self])
              | seqpacket => cases h
        · simp only [hfl, ↓reduceIte] at h; cases h
  · simp only [hva, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h ⊢
    have hva0 : decide ((s.readReg64 Reg.x1).toNat + min (s.readReg64 Reg.x2).toNat MAX_RW_COUNT ≤ USER_VA_LIMIT) = false := by
      simpa [Bool.not_eq_true'] using hva
    have hmBase : recvfromFaultBaseMem s ret = s.mem := by
      unfold recvfromFaultBaseMem
      simp only [hva0, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hos : recvfromPostOs s = s.os := by
      unfold recvfromPostOs
      simp only [hva0, Bool.false_eq_true, ↓reduceIte]
    unfold buildRecvfromPost; rw [hmBase, hos, h.1, h.2]; rfl

/-! ## 13. `getsockopt` Relational Checker -/

/-- Check whether `(ret, outBytes)` is a valid `execGetsockoptRel` outcome from `s`.
    `outBytes` holds the `n := min optlen 4` little-endian `SO_ERROR` bytes written to `optval`
    (or empty on error). -/
def checkGetsockoptOutcome (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  let rawFd     := s.readReg32 Reg.x0
  let level     := s.readReg32 Reg.x1
  let optname   := s.readReg32 Reg.x2
  let optval    := s.readReg64 Reg.x3
  let optlenPtr := s.readReg64 Reg.x4
  match s.os.fs.lookupFd rawFd with
  | .errno e => ret == -e && outBytes.isEmpty
  | .trap _ => false
  | .ok (_, desc) =>
      match desc.kind with
      | .custom _ => false
      | .socket (.inet _ (.connecting _)) => false
      | .socket _ =>
        if level != SOL_SOCKET || optname != SO_ERROR then
          false
        else if !decide (optlenPtr.toNat + 4 ≤ USER_VA_LIMIT) || !s.mem.allPerm (·.r) optlenPtr 4 then
          ret == EFAULT_RET && outBytes.isEmpty
        else if !s.mem.canRead optlenPtr 4 then
          false
        else
          let rawLen := s.mem.read32 optlenPtr
          if rawLen.slt 0#32 then
            ret == -EINVAL && outBytes.isEmpty
          else
            let n := min rawLen.toNat 4
            if !decide (optval.toNat + n ≤ USER_VA_LIMIT) || !s.mem.canWrite optval n ||
                !s.mem.canWrite optlenPtr 4 then
              if !decide (optval.toNat + n ≤ USER_VA_LIMIT) ||
                  (n > 0 && !s.mem.canWrite optval 1) ||
                  (n == 0 && !s.mem.canWrite optlenPtr 1) then
                ret == EFAULT_RET && outBytes.isEmpty
              else
                false
            else
              let soErr := word32OfBytesLE outBytes 0
              ret == 0#64 &&
              outBytes.length == n &&
              (soErr == 0#32 || isSocketErrnoBool (soErr.zeroExtend 64)) &&
              (leBytes32 soErr).take n == outBytes
      | _ => ret == -ENOTSOCK && outBytes.isEmpty

/-- Construct the candidate `execGetsockoptRel` post-state for `(ret, outBytes)`.
    On success (`ret == 0`), writes `outBytes` to `optval` and `leBytes32 (BitVec.ofNat 32 n)`
    to `optlenPtr`. -/
def buildGetsockoptPost (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : State :=
  let optval    := s.readReg64 Reg.x3
  let optlenPtr := s.readReg64 Reg.x4
  if ret == 0#64 then
    let n := min (s.mem.read32 optlenPtr).toNat 4
    let mem1 := s.mem.writeBytes optval outBytes
    let mem2 := mem1.writeBytes optlenPtr (leBytes32 (BitVec.ofNat 32 n))
    applySyscallResult s (AsmCore.SyscallResult.retVal mem2 s.os 0#64)
  else
    applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os ret)

theorem checkGetsockoptOutcome_sound (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (h : checkGetsockoptOutcome s ret outBytes = true) :
    execGetsockoptRel s (buildGetsockoptPost s ret outBytes) := by
  unfold checkGetsockoptOutcome at h
  unfold execGetsockoptRel AsmCore.execGetsockoptRel buildGetsockoptPost
  dsimp only [arm64Abi, arm64Args, CpuState.readReg32] at h ⊢
  rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]
  cases hfd : s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
  | errno e =>
    simp only [hfd, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rw [h.1]
    have hne : -e ≠ 0#64 := by
      dsimp only [FsState.lookupFd] at hfd
      cases hslot : s.os.fs.lookupFdSlot ((s.readReg64 Reg.x0).truncate 32) with
      | errno e' =>
        rw [hslot] at hfd; cases hfd
        dsimp only [FsState.lookupFdSlot] at hslot
        split at hslot
        · cases hslot; decide
        · split at hslot
          · split at hslot
            · cases hslot
            · cases hslot; decide
          · split at hslot <;> cases hslot
      | trap _ => rw [hslot] at hfd; cases hfd
      | ok _ => rw [hslot] at hfd; cases hfd
    simp only [hne, ↓reduceIte]
  | trap msg => simp only [hfd] at h; cases h
  | ok pair =>
    rcases pair with ⟨_, desc⟩
    simp only [hfd] at h ⊢
    cases hk : desc.kind with
    | custom _ => simp only [hk] at h; cases h
    | localFile | localDir | stdio | memfd | oPath | devUrandom | eventfd _ | epoll _ | pipeEnd _ _ =>
      simp only [hk, Bool.and_eq_true, beq_iff_eq] at h ⊢
      rw [h.1]; rfl
    | socket sock =>
      simp only [hk] at h ⊢
      have hbody :
          (if (s.readReg64 Reg.x1).truncate 32 != SOL_SOCKET || (s.readReg64 Reg.x2).truncate 32 != SO_ERROR then
              false
            else if !decide ((s.readReg64 Reg.x4).toNat + 4 ≤ USER_VA_LIMIT) || !s.mem.allPerm (·.r) (s.readReg64 Reg.x4) 4 then
              ret == EFAULT_RET && outBytes.isEmpty
            else if !s.mem.canRead (s.readReg64 Reg.x4) 4 then
              false
            else if (s.mem.read32 (s.readReg64 Reg.x4)).slt 0#32 then
              ret == -EINVAL && outBytes.isEmpty
            else
              let n := min (s.mem.read32 (s.readReg64 Reg.x4)).toNat 4
              if !decide ((s.readReg64 Reg.x3).toNat + n ≤ USER_VA_LIMIT) || !s.mem.canWrite (s.readReg64 Reg.x3) n ||
                  !s.mem.canWrite (s.readReg64 Reg.x4) 4 then
                if !decide ((s.readReg64 Reg.x3).toNat + n ≤ USER_VA_LIMIT) ||
                    (n > 0 && !s.mem.canWrite (s.readReg64 Reg.x3) 1) ||
                    (n == 0 && !s.mem.canWrite (s.readReg64 Reg.x4) 1) then
                  ret == EFAULT_RET && outBytes.isEmpty
                else
                  false
              else
                let soErr := word32OfBytesLE outBytes 0
                ret == 0#64 &&
                outBytes.length == n &&
                (soErr == 0#32 || isSocketErrnoBool (soErr.zeroExtend 64)) &&
                (leBytes32 soErr).take n == outBytes) = true →
          let post := fun r =>
            (if ret == 0#64 then
                applySyscallResult s (AsmCore.SyscallResult.retVal
                  ((s.mem.writeBytes (s.readReg64 Reg.x3) outBytes).writeBytes (s.readReg64 Reg.x4)
                    (leBytes32 (BitVec.ofNat 32 (min (s.mem.read32 (s.readReg64 Reg.x4)).toNat 4))))
                  s.os 0#64)
              else
                applySyscallResult s (AsmCore.SyscallResult.retVal s.mem s.os ret)) =
            applySyscallResult s r
          if (s.readReg64 Reg.x1).truncate 32 != SOL_SOCKET || (s.readReg64 Reg.x2).truncate 32 != SO_ERROR then
            post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled getsockopt level/optname")
          else if !decide ((s.readReg64 Reg.x4).toNat + 4 ≤ USER_VA_LIMIT) || !s.mem.allPerm (·.r) (s.readReg64 Reg.x4) 4 then
            post (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET)
          else if !s.mem.canRead (s.readReg64 Reg.x4) 4 then
            post (AsmCore.SyscallResult.trap s.mem s.os "getsockopt optlen in lazy-free memory")
          else if (s.mem.read32 (s.readReg64 Reg.x4)).slt 0#32 then
            post (AsmCore.SyscallResult.retVal s.mem s.os (-EINVAL))
          else
            let n := min (s.mem.read32 (s.readReg64 Reg.x4)).toNat 4
            if !decide ((s.readReg64 Reg.x3).toNat + n ≤ USER_VA_LIMIT) || !s.mem.canWrite (s.readReg64 Reg.x3) n ||
                !s.mem.canWrite (s.readReg64 Reg.x4) 4 then
              if !decide ((s.readReg64 Reg.x3).toNat + n ≤ USER_VA_LIMIT) ||
                  (n > 0 && !s.mem.canWrite (s.readReg64 Reg.x3) 1) ||
                  (n == 0 && !s.mem.canWrite (s.readReg64 Reg.x4) 1) then
                post (AsmCore.SyscallResult.retVal s.mem s.os EFAULT_RET)
              else
                post (AsmCore.SyscallResult.trap s.mem s.os "unmodeled getsockopt partial-fault write")
            else
              ∃ soErr : BitVec 32,
                (soErr = 0#32 ∨ IsSocketErrno (soErr.zeroExtend 64)) ∧
                post (AsmCore.SyscallResult.retVal
                  ((s.mem.writeBytes (s.readReg64 Reg.x3) ((leBytes32 soErr).take n)).writeBytes
                    (s.readReg64 Reg.x4) (leBytes32 (BitVec.ofNat 32 n))) s.os 0#64) := by
        intro h
        cases hopt : ((s.readReg64 Reg.x1).truncate 32 != SOL_SOCKET ||
            (s.readReg64 Reg.x2).truncate 32 != SO_ERROR)
        · simp only [hopt, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases holR : (!decide ((s.readReg64 Reg.x4).toNat + 4 ≤ USER_VA_LIMIT) ||
              !s.mem.allPerm (·.r) (s.readReg64 Reg.x4) 4)
          · simp only [holR, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases holC : !s.mem.canRead (s.readReg64 Reg.x4) 4
            · simp only [holC, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hrl : (s.mem.read32 (s.readReg64 Reg.x4)).slt 0#32
              · simp only [hrl, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases how : (!decide ((s.readReg64 Reg.x3).toNat + min (s.mem.read32 (s.readReg64 Reg.x4)).toNat 4 ≤ USER_VA_LIMIT) ||
                    !s.mem.canWrite (s.readReg64 Reg.x3) (min (s.mem.read32 (s.readReg64 Reg.x4)).toNat 4) ||
                    !s.mem.canWrite (s.readReg64 Reg.x4) 4)
                · simp only [how, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
                    beq_iff_eq] at h ⊢
                  rcases h with ⟨⟨⟨hret0, _⟩, herr⟩, hbytes⟩
                  refine ⟨word32OfBytesLE outBytes 0, ?_, ?_⟩
                  · rcases herr with h0 | hs
                    · exact Or.inl h0
                    · exact Or.inr (isSocketErrnoBool_sound hs)
                  · rw [hret0, hbytes]; rfl
                · simp only [how, ↓reduceIte] at h ⊢
                  cases how1 : (!decide ((s.readReg64 Reg.x3).toNat + min (s.mem.read32 (s.readReg64 Reg.x4)).toNat 4 ≤ USER_VA_LIMIT) ||
                      (decide (min (s.mem.read32 (s.readReg64 Reg.x4)).toNat 4 > 0) && !s.mem.canWrite (s.readReg64 Reg.x3) 1) ||
                      ((min (s.mem.read32 (s.readReg64 Reg.x4)).toNat 4 == 0) && !s.mem.canWrite (s.readReg64 Reg.x4) 1))
                  · simp only [how1, Bool.false_eq_true, ↓reduceIte] at h
                  · simp only [how1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
                    rw [h.1]; rfl
              · simp only [hrl, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
                rw [h.1]; rfl
            · simp only [holC, ↓reduceIte] at h; cases h
          · simp only [holR, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
            rw [h.1]; rfl
        · simp only [hopt, ↓reduceIte] at h; cases h
      cases sock with
      | unix _ => exact hbody h
      | inet _ sockState =>
        cases sockState with
        | connecting _ => cases h
        | unconnected | connected _ | connectFailed _ => exact hbody h

/-! ## 14. `shutdown` Relational Checker -/

/-- Check whether `(ret, outBytes)` is a valid `execShutdownRel` outcome from `s`.
    `shutdown` never writes user memory, so `outBytes` must be empty. -/
def checkShutdownOutcome (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  if !outBytes.isEmpty then
    false
  else
    let rawFd := s.readReg32 Reg.x0
    let how   := s.readReg32 Reg.x1
    match s.os.fs.lookupFd rawFd with
    | .errno e => ret == -e
    | .trap _ => false
    | .ok (_, desc) =>
        match desc.kind with
        | .custom _ => false
        | .socket sock =>
          if how != SHUT_RD && how != SHUT_WR && how != SHUT_RDWR then
            ret == -EINVAL
          else
            match sock with
            | .unix _ =>
              ret == 0#64
            | .inet _ (.connecting _) =>
              false
            | .inet _ .unconnected
            | .inet _ (.connectFailed _) =>
              ret == -ENOTCONN
            | .inet _ (.connected _) =>
              ret == 0#64 || ret == -ENOTCONN
        | _ => ret == -ENOTSOCK

/-- Construct the candidate `execShutdownRel` post-state for `(ret, outBytes)`. -/
def buildShutdownPost (s : State) (ret : BitVec 64) (_outBytes : List (BitVec 8)) : State :=
  let rawFd := s.readReg32 Reg.x0
  let how   := s.readReg32 Reg.x1
  let os' :=
    match s.os.fs.lookupFd rawFd with
    | .ok (fd, desc) =>
      match desc.kind with
      | .socket sock =>
        if how != SHUT_RD && how != SHUT_WR && how != SHUT_RDWR then s.os
        else
          let setsRcv := how == SHUT_RD || how == SHUT_RDWR
          let osShut :=
            if setsRcv && !desc.sockRcvShutdown then
              s.os.setFs (s.os.fs.setFd fd (some { desc with sockRcvShutdown := true }))
            else s.os
          match sock with
          | .inet .stream .unconnected
          | .inet .stream (.connectFailed _)
          | .inet _ (.connected _) => osShut
          | _ => s.os
      | _ => s.os
    | _ => s.os
  applySyscallResult s (AsmCore.SyscallResult.retVal s.mem os' ret)

theorem checkShutdownOutcome_sound (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (h : checkShutdownOutcome s ret outBytes = true) :
    execShutdownRel s (buildShutdownPost s ret outBytes) := by
  unfold checkShutdownOutcome at h
  unfold execShutdownRel AsmCore.execShutdownRel buildShutdownPost
  dsimp only [arm64Abi, arm64Args, CpuState.readReg32] at h ⊢
  cases hemp : !outBytes.isEmpty
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
    cases hfd : s.os.fs.lookupFd ((s.readReg64 Reg.x0).truncate 32) with
    | errno e =>
      simp only [hfd, beq_iff_eq] at h ⊢
      rw [h]
    | trap msg => simp only [hfd] at h; cases h
    | ok pair =>
      rcases pair with ⟨fd, desc⟩
      simp only [hfd] at h ⊢
      cases hk : desc.kind with
      | custom _ => simp only [hk] at h; cases h
      | localFile | localDir | stdio | memfd | oPath | devUrandom | eventfd _ | epoll _ | pipeEnd _ _ =>
        simp only [hk, beq_iff_eq] at h ⊢
        rw [h]
      | socket sock =>
        simp only [hk] at h ⊢
        cases hhow : ((s.readReg64 Reg.x1).truncate 32 != SHUT_RD &&
            (s.readReg64 Reg.x1).truncate 32 != SHUT_WR &&
            (s.readReg64 Reg.x1).truncate 32 != SHUT_RDWR)
        · simp only [hhow, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hsock : sock with
          | unix _ =>
            simp only [hsock, beq_iff_eq] at h ⊢
            rw [h]
          | inet st sockState =>
            simp only [hsock] at h ⊢
            cases sockState with
            | connecting _ => cases h
            | unconnected | connectFailed _ =>
              cases st <;> (simp only [beq_iff_eq] at h ⊢; rw [h])
            | connected _ =>
              simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢
              rcases h with h0 | hnc
              · exact Or.inl (by rw [h0])
              · exact Or.inr (by rw [hnc])
        · simp only [hhow, ↓reduceIte, beq_iff_eq] at h ⊢
          rw [h]
  · simp only [hemp, ↓reduceIte] at h; cases h

/-! ## 15. Unified Relational Checker & Master Soundness Theorem -/

/-- Decidable checker across all 15 relational Linux AArch64 syscalls, dispatched by `X8`. -/
def checkNondetSyscallRel (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : Bool :=
  let nr := s.readReg64 Reg.x8
  if nr == SYS_READ then checkReadOutcome s ret outBytes
  else if nr == SYS_CLOCK_GETTIME then checkClockGettimeOutcome s ret outBytes
  else if nr == SYS_GETRANDOM then checkGetrandomOutcome s ret outBytes
  else if nr == SYS_SCHED_GETAFFINITY then checkSchedGetaffinityOutcome s ret outBytes
  else if nr == SYS_MMAP then checkMmapOutcome s ret
  else if nr == SYS_MREMAP then checkMremapOutcome s ret
  else if nr == SYS_PREAD64 then checkPread64Outcome s ret outBytes
  else if nr == SYS_GETDENTS64 then checkGetdents64Outcome s ret outBytes
  else if nr == SYS_READLINKAT then checkReadlinkatOutcome s ret outBytes
  else if nr == SYS_PPOLL then checkPpollOutcome s ret outBytes
  else if nr == SYS_CONNECT then checkConnectOutcome s ret outBytes
  else if nr == SYS_SENDTO then checkSendtoOutcome s ret outBytes
  else if nr == SYS_RECVFROM then checkRecvfromOutcome s ret outBytes
  else if nr == SYS_GETSOCKOPT then checkGetsockoptOutcome s ret outBytes
  else if nr == SYS_SHUTDOWN then checkShutdownOutcome s ret outBytes
  else false

/-- Construct the candidate post-state across all 15 relational syscalls, dispatched by `X8`. -/
def buildNondetSyscallPost (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8)) : State :=
  let nr := s.readReg64 Reg.x8
  if nr == SYS_READ then buildReadPost s ret outBytes
  else if nr == SYS_CLOCK_GETTIME then buildClockGettimePost s ret outBytes
  else if nr == SYS_GETRANDOM then buildGetrandomPost s ret outBytes
  else if nr == SYS_SCHED_GETAFFINITY then buildSchedGetaffinityPost s ret outBytes
  else if nr == SYS_MMAP then buildMmapPost s ret
  else if nr == SYS_MREMAP then buildMremapPost s ret
  else if nr == SYS_PREAD64 then buildPread64Post s ret outBytes
  else if nr == SYS_GETDENTS64 then buildGetdents64Post s ret outBytes
  else if nr == SYS_READLINKAT then buildReadlinkatPost s ret outBytes
  else if nr == SYS_PPOLL then buildPpollPost s ret outBytes
  else if nr == SYS_CONNECT then buildConnectPost s ret outBytes
  else if nr == SYS_SENDTO then buildSendtoPost s ret outBytes
  else if nr == SYS_RECVFROM then buildRecvfromPost s ret outBytes
  else if nr == SYS_GETSOCKOPT then buildGetsockoptPost s ret outBytes
  else if nr == SYS_SHUTDOWN then buildShutdownPost s ret outBytes
  else s

private theorem standard_eq_at (s s' : State) (nr : BitVec 64) (h : s.readReg64 Reg.x8 = nr) :
    (nr = SYS_READ → Syscall.standard s s' = execReadRel s s') ∧
    (nr = SYS_CLOCK_GETTIME → Syscall.standard s s' = execClockGettimeRel s s') ∧
    (nr = SYS_GETRANDOM → Syscall.standard s s' = execGetrandomRel s s') ∧
    (nr = SYS_SCHED_GETAFFINITY → Syscall.standard s s' = execSchedGetaffinityRel s s') ∧
    (nr = SYS_MMAP → Syscall.standard s s' = execMmapRel s s') ∧
    (nr = SYS_MREMAP → Syscall.standard s s' = execMremapRel s s') ∧
    (nr = SYS_PREAD64 → Syscall.standard s s' = execPread64Rel s s') ∧
    (nr = SYS_GETDENTS64 → Syscall.standard s s' = execGetdents64Rel s s') ∧
    (nr = SYS_READLINKAT → Syscall.standard s s' = execReadlinkatRel s s') ∧
    (nr = SYS_PPOLL → Syscall.standard s s' = execPpollRel s s') ∧
    (nr = SYS_CONNECT → Syscall.standard s s' = execConnectRel s s') ∧
    (nr = SYS_SENDTO → Syscall.standard s s' = execSendtoRel s s') ∧
    (nr = SYS_RECVFROM → Syscall.standard s s' = execRecvfromRel s s') ∧
    (nr = SYS_GETSOCKOPT → Syscall.standard s s' = execGetsockoptRel s s') ∧
    (nr = SYS_SHUTDOWN → Syscall.standard s s' = execShutdownRel s s') := by
  have hdisp :
      Syscall.standard s s' =
        match Syscall.standardTable.find? (·.1 == nr) with
        | some (_, hfn) => hfn s s'
        | none => s' = s.setStatus (.Exception "unmodeled syscall (svc)") := by
    dsimp only [Syscall.standard, Syscall.dispatch]
    rw [h]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro hnr; subst hnr
    rw [hdisp]
    rfl

/-- **Master soundness theorem:** any observed host outcome `(ret, outBytes)` accepted by
    `checkNondetSyscallRel s ret outBytes = true` witnesses a genuine `Syscall.standard`
    transition from `s` to `buildNondetSyscallPost s ret outBytes`. -/
theorem checkNondetSyscallRel_sound (s : State) (ret : BitVec 64) (outBytes : List (BitVec 8))
    (h : checkNondetSyscallRel s ret outBytes = true) :
    Syscall.standard s (buildNondetSyscallPost s ret outBytes) := by
  unfold checkNondetSyscallRel at h
  unfold buildNondetSyscallPost
  dsimp only at h ⊢
  cases hrd : (s.readReg64 Reg.x8 == SYS_READ)
  · simp only [hrd, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hclk : (s.readReg64 Reg.x8 == SYS_CLOCK_GETTIME)
    · simp only [hclk, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hgr : (s.readReg64 Reg.x8 == SYS_GETRANDOM)
      · simp only [hgr, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hsch : (s.readReg64 Reg.x8 == SYS_SCHED_GETAFFINITY)
        · simp only [hsch, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hmm : (s.readReg64 Reg.x8 == SYS_MMAP)
          · simp only [hmm, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hmr : (s.readReg64 Reg.x8 == SYS_MREMAP)
            · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases hpr : (s.readReg64 Reg.x8 == SYS_PREAD64)
              · simp only [hpr, Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases hgd : (s.readReg64 Reg.x8 == SYS_GETDENTS64)
                · simp only [hgd, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases hrl : (s.readReg64 Reg.x8 == SYS_READLINKAT)
                  · simp only [hrl, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    cases hpp : (s.readReg64 Reg.x8 == SYS_PPOLL)
                    · simp only [hpp, Bool.false_eq_true, ↓reduceIte] at h ⊢
                      cases hcn : (s.readReg64 Reg.x8 == SYS_CONNECT)
                      · simp only [hcn, Bool.false_eq_true, ↓reduceIte] at h ⊢
                        cases hsn : (s.readReg64 Reg.x8 == SYS_SENDTO)
                        · simp only [hsn, Bool.false_eq_true, ↓reduceIte] at h ⊢
                          cases hrv : (s.readReg64 Reg.x8 == SYS_RECVFROM)
                          · simp only [hrv, Bool.false_eq_true, ↓reduceIte] at h ⊢
                            cases hgs : (s.readReg64 Reg.x8 == SYS_GETSOCKOPT)
                            · simp only [hgs, Bool.false_eq_true, ↓reduceIte] at h ⊢
                              cases hsd : (s.readReg64 Reg.x8 == SYS_SHUTDOWN)
                              · simp only [hsd, Bool.false_eq_true, ↓reduceIte] at h
                              · simp only [hsd, ↓reduceIte] at h ⊢
                                have hnr : s.readReg64 Reg.x8 = SYS_SHUTDOWN := by simpa [beq_iff_eq] using hsd
                                rw [(standard_eq_at s _ SYS_SHUTDOWN hnr).2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl]
                                exact checkShutdownOutcome_sound s ret outBytes h
                            · simp only [hgs, ↓reduceIte] at h ⊢
                              have hnr : s.readReg64 Reg.x8 = SYS_GETSOCKOPT := by simpa [beq_iff_eq] using hgs
                              rw [(standard_eq_at s _ SYS_GETSOCKOPT hnr).2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl]
                              exact checkGetsockoptOutcome_sound s ret outBytes h
                          · simp only [hrv, ↓reduceIte] at h ⊢
                            have hnr : s.readReg64 Reg.x8 = SYS_RECVFROM := by simpa [beq_iff_eq] using hrv
                            rw [(standard_eq_at s _ SYS_RECVFROM hnr).2.2.2.2.2.2.2.2.2.2.2.2.1 rfl]
                            exact checkRecvfromOutcome_sound s ret outBytes h
                        · simp only [hsn, ↓reduceIte] at h ⊢
                          have hnr : s.readReg64 Reg.x8 = SYS_SENDTO := by simpa [beq_iff_eq] using hsn
                          rw [(standard_eq_at s _ SYS_SENDTO hnr).2.2.2.2.2.2.2.2.2.2.2.1 rfl]
                          exact checkSendtoOutcome_sound s ret outBytes h
                      · simp only [hcn, ↓reduceIte] at h ⊢
                        have hnr : s.readReg64 Reg.x8 = SYS_CONNECT := by simpa [beq_iff_eq] using hcn
                        rw [(standard_eq_at s _ SYS_CONNECT hnr).2.2.2.2.2.2.2.2.2.2.1 rfl]
                        exact checkConnectOutcome_sound s ret outBytes h
                    · simp only [hpp, ↓reduceIte] at h ⊢
                      have hnr : s.readReg64 Reg.x8 = SYS_PPOLL := by simpa [beq_iff_eq] using hpp
                      rw [(standard_eq_at s _ SYS_PPOLL hnr).2.2.2.2.2.2.2.2.2.1 rfl]
                      exact checkPpollOutcome_sound s ret outBytes h
                  · simp only [hrl, ↓reduceIte] at h ⊢
                    have hnr : s.readReg64 Reg.x8 = SYS_READLINKAT := by simpa [beq_iff_eq] using hrl
                    rw [(standard_eq_at s _ SYS_READLINKAT hnr).2.2.2.2.2.2.2.2.1 rfl]
                    exact checkReadlinkatOutcome_sound s ret outBytes h
                · simp only [hgd, ↓reduceIte] at h ⊢
                  have hnr : s.readReg64 Reg.x8 = SYS_GETDENTS64 := by simpa [beq_iff_eq] using hgd
                  rw [(standard_eq_at s _ SYS_GETDENTS64 hnr).2.2.2.2.2.2.2.1 rfl]
                  exact checkGetdents64Outcome_sound s ret outBytes h
              · simp only [hpr, ↓reduceIte] at h ⊢
                have hnr : s.readReg64 Reg.x8 = SYS_PREAD64 := by simpa [beq_iff_eq] using hpr
                rw [(standard_eq_at s _ SYS_PREAD64 hnr).2.2.2.2.2.2.1 rfl]
                exact checkPread64Outcome_sound s ret outBytes h
            · simp only [hmr, ↓reduceIte] at h ⊢
              have hnr : s.readReg64 Reg.x8 = SYS_MREMAP := by simpa [beq_iff_eq] using hmr
              rw [(standard_eq_at s _ SYS_MREMAP hnr).2.2.2.2.2.1 rfl]
              exact checkMremapOutcome_sound s ret h
          · simp only [hmm, ↓reduceIte] at h ⊢
            have hnr : s.readReg64 Reg.x8 = SYS_MMAP := by simpa [beq_iff_eq] using hmm
            rw [(standard_eq_at s _ SYS_MMAP hnr).2.2.2.2.1 rfl]
            exact checkMmapOutcome_sound s ret h
        · simp only [hsch, ↓reduceIte] at h ⊢
          have hnr : s.readReg64 Reg.x8 = SYS_SCHED_GETAFFINITY := by simpa [beq_iff_eq] using hsch
          rw [(standard_eq_at s _ SYS_SCHED_GETAFFINITY hnr).2.2.2.1 rfl]
          exact checkSchedGetaffinityOutcome_sound s ret outBytes h
      · simp only [hgr, ↓reduceIte] at h ⊢
        have hnr : s.readReg64 Reg.x8 = SYS_GETRANDOM := by simpa [beq_iff_eq] using hgr
        rw [(standard_eq_at s _ SYS_GETRANDOM hnr).2.2.1 rfl]
        exact checkGetrandomOutcome_sound s ret outBytes h
    · simp only [hclk, ↓reduceIte] at h ⊢
      have hnr : s.readReg64 Reg.x8 = SYS_CLOCK_GETTIME := by simpa [beq_iff_eq] using hclk
      rw [(standard_eq_at s _ SYS_CLOCK_GETTIME hnr).2.1 rfl]
      exact checkClockGettimeOutcome_sound s ret outBytes h
  · simp only [hrd, ↓reduceIte] at h ⊢
    have hnr : s.readReg64 Reg.x8 = SYS_READ := by simpa [beq_iff_eq] using hrd
    rw [(standard_eq_at s _ SYS_READ hnr).1 rfl]
    exact checkReadOutcome_sound s ret outBytes h

/-! ## 16. JSON CLI Driver (`diff_eval --check-nondet-syscalls`) -/

def hexDigitVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHexNat (s : String) : Nat :=
  s.toList.foldl (fun acc c =>
    match hexDigitVal? c with
    | some d => acc * 16 + d
    | none => acc) 0

def parseU64Field (j : Json) (key : String) (default : BitVec 64 := 0#64) : BitVec 64 :=
  match j.getObjVal? key with
  | .error _ => default
  | .ok (.num n) =>
    if n.exponent == 0 then
      if n.mantissa >= 0 then BitVec.ofNat 64 n.mantissa.toNat
      else BitVec.ofInt 64 n.mantissa
    else default
  | .ok (.str s) =>
    let s := s.trimAscii.toString
    if s.startsWith "0x" || s.startsWith "0X" then
      BitVec.ofNat 64 (parseHexNat (s.drop 2).toString)
    else if s.startsWith "-" then
      match (s.drop 1).toString.toNat? with
      | some n => -(BitVec.ofNat 64 n)
      | none => default
    else
      match s.toNat? with
      | some n => BitVec.ofNat 64 n
      | none => default
  | .ok _ => default

def parseHexBytes (s : String) : Option (List (BitVec 8)) := Id.run do
  let cs := s.trimAscii.toString.toList
  if cs.length % 2 != 0 then return none
  let mut out : Array (BitVec 8) := Array.mkEmpty (cs.length / 2)
  let mut cur := cs
  while cur.length ≥ 2 do
    match cur with
    | c1 :: c2 :: rest =>
      match hexDigitVal? c1, hexDigitVal? c2 with
      | some hi, some lo =>
        out := out.push (BitVec.ofNat 8 (hi * 16 + lo))
        cur := rest
      | _, _ => return none
    | _ => break
  return some out.toList

def parseSyscallNr (j : Json) : Option (BitVec 64) :=
  match j.getObjValAs? String "syscall" with
  | .ok "read" => some SYS_READ
  | .ok "clock_gettime" => some SYS_CLOCK_GETTIME
  | .ok "getrandom" => some SYS_GETRANDOM
  | .ok "sched_getaffinity" => some SYS_SCHED_GETAFFINITY
  | .ok "mmap" => some SYS_MMAP
  | .ok "mremap" => some SYS_MREMAP
  | .ok "pread64" => some SYS_PREAD64
  | .ok "getdents64" => some SYS_GETDENTS64
  | .ok "readlinkat" => some SYS_READLINKAT
  | .ok "ppoll" => some SYS_PPOLL
  | .ok "connect" => some SYS_CONNECT
  | .ok "sendto" => some SYS_SENDTO
  | .ok "recvfrom" => some SYS_RECVFROM
  | .ok "getsockopt" => some SYS_GETSOCKOPT
  | .ok "shutdown" => some SYS_SHUTDOWN
  | _ => none

def applyMappedRanges (m : Memory) (j : Json) (key : String) (isRx : Bool) : Memory :=
  match j.getObjVal? key with
  | .ok (.arr arr) =>
    arr.foldl (fun acc entry =>
      match entry.getArr? with
      | .ok #[addrJ, sizeJ] =>
        let addr := parseU64Field (Json.mkObj [("v", addrJ)]) "v"
        let size := (parseU64Field (Json.mkObj [("v", sizeJ)]) "v").toNat
        if isRx then acc.mapFresh addr size Perm.rx else acc.mapZero addr size
      | _ => acc) m
  | _ => m

/-- Apply optional `"mem_writes": [[addr, hexString], ...]` to initial `Memory`. -/
def applyMemWrites (m : Memory) (j : Json) : Except String Memory :=
  match j.getObjVal? "mem_writes" with
  | .error _ => .ok m
  | .ok (.arr arr) =>
    arr.foldlM (fun acc entry =>
      match entry.getArr? with
      | .ok #[addrJ, .str hexStr] =>
        let addr := parseU64Field (Json.mkObj [("v", addrJ)]) "v"
        match parseHexBytes hexStr with
        | some bs => .ok (acc.writeBytes addr bs)
        | none => .error s!"invalid hex in mem_writes at {addr.toNat}"
      | _ => .error "expected [addr, hexString] entry in mem_writes") m
  | .ok _ => .error "expected JSON array for mem_writes"

/-- Ensure every strict ancestor directory of `segs` exists in `t`, allocating fresh inodes
    from `t.nextIno` without overwriting existing entries. -/
def ensureParentDirs (t : FsTree) (segs : FsPath) : FsTree :=
  (FsPath.nonEmptyPrefixes segs.dropLast).foldl (fun acc p =>
    match acc.lookupName p with
    | some _ => acc
    | none =>
      let (acc', dirIno) := acc.allocInode (FsInode.ofFsEntry .dir)
      acc'.setName p (some dirIno)) t

/-- Insert an inode `ino` with payload `entry` into `t`, binding `normalizePath path` when
    `path` normalizes to a non-empty relative path and creating missing ancestor directories. -/
def insertFsEntryAt (t : FsTree) (path : String) (ino : InodeId) (entry : FsEntry) : FsTree :=
  let segs := normalizePath path
  let t1 := if segs.isEmpty then t else ensureParentDirs t segs
  let t2 := t1.setInode ino (some (FsInode.ofFsEntry entry))
  let t3 := if segs.isEmpty then t2 else t2.setName segs (some ino)
  { t3 with nextIno := max t3.nextIno (ino + 1) }

/-- Compute the maximum explicit inode number referenced across optional JSON filesystem fields
    so auto-allocated parent directories never collide with explicit inodes. -/
def maxExplicitJsonIno (j : Json) : Nat :=
  let scanArr (key : String) (inoIdx : Nat) : Nat :=
    match j.getObjVal? key with
    | .ok (.arr arr) =>
      arr.foldl (fun acc entry =>
        match entry.getArr? with
        | .ok xs =>
          if h : inoIdx < xs.size then
            max acc (parseU64Field (Json.mkObj [("v", xs[inoIdx])]) "v").toNat
          else acc
        | _ => acc) 0
    | _ => 0
  let maxFds :=
    match j.getObjVal? "fds" with
    | .ok (.arr arr) =>
      arr.foldl (fun acc entry => max acc (parseU64Field entry "ino" 0#64).toNat) 0
    | _ => 0
  max (max (max (scanArr "dirs" 1) (scanArr "opaque_files" 1))
           (max (scanArr "opaque_symlinks" 1) (scanArr "concrete_files" 1)))
      (max (scanArr "concrete_symlinks" 1) maxFds)

def parseAccMode (j : Json) : Except String FdAccessMode :=
  match j.getObjVal? "accMode" with
  | .error _ => .ok .rdwr
  | .ok (.str "rdonly") => .ok .rdonly
  | .ok (.str "wronly") => .ok .wronly
  | .ok (.str "rdwr") => .ok .rdwr
  | .ok other => .error s!"unknown accMode: {other}"

def parseFdKind (j : Json) : Except String FdKind :=
  let peer : SockaddrIn :=
    { addr := (parseU64Field j "peerAddr" 0#64).truncate 32
      port := (parseU64Field j "peerPort" 0#64).truncate 16 }
  match j.getObjValAs? String "kind" with
  | .ok "localFile" => .ok .localFile
  | .ok "localDir" => .ok .localDir
  | .ok "oPath" => .ok .oPath
  | .ok "memfd" => .ok .memfd
  | .ok "stdio" => .ok .stdio
  | .ok "devUrandom" => .ok .devUrandom
  | .ok "unixStream" => .ok (.socket (.unix .stream))
  | .ok "unixDgram" => .ok (.socket (.unix .dgram))
  | .ok "unixSeqpacket" => .ok (.socket (.unix .seqpacket))
  | .ok "inetStreamUnconn" => .ok (.socket (.inet .stream .unconnected))
  | .ok "inetDgramUnconn" => .ok (.socket (.inet .dgram .unconnected))
  | .ok "inetStreamConnecting" => .ok (.socket (.inet .stream (.connecting peer)))
  | .ok "inetDgramConnecting" => .ok (.socket (.inet .dgram (.connecting peer)))
  | .ok "inetStreamConn" => .ok (.socket (.inet .stream (.connected peer)))
  | .ok "inetDgramConn" => .ok (.socket (.inet .dgram (.connected peer)))
  | .ok "inetStreamFailed" => .ok (.socket (.inet .stream (.connectFailed peer)))
  | .ok "inetDgramFailed" => .ok (.socket (.inet .dgram (.connectFailed peer)))
  | .ok k => .error s!"unknown fd kind: {k}"
  | .error _ => .error "missing kind field in fds entry"

/-- Build the initial `FsState` from optional JSON fields (`dirs`, `opaque_files`,
    `opaque_symlinks`, `concrete_files`, `concrete_symlinks`, `fds`, `stdio_closed`).
    Defaults to empty `{}` when none are supplied. -/
def buildFsFromJson (j : Json) : Except String FsState := do
  let baseFs : FsState := {}
  let maxIno := maxExplicitJsonIno j
  let mut tree : FsTree := { baseFs.tree with nextIno := max baseFs.tree.nextIno (maxIno + 1) }
  match j.getObjVal? "dirs" with
  | .error _ => pure ()
  | .ok (.arr arr) =>
    for entry in arr do
      match entry with
      | .str pathStr =>
        let segs := normalizePath pathStr
        if !segs.isEmpty then
          let t1 := ensureParentDirs tree segs
          match t1.lookupName segs with
          | some _ => tree := t1
          | none =>
            let (t2, dirIno) := t1.allocInode (FsInode.ofFsEntry .dir)
            tree := t2.setName segs (some dirIno)
      | .arr #[.str pathStr, inoJ] =>
        let ino := (parseU64Field (Json.mkObj [("v", inoJ)]) "v").toNat
        tree := insertFsEntryAt tree pathStr ino .dir
      | _ => throw "expected path string or [path, ino] in dirs"
  | .ok _ => throw "expected JSON array for dirs"
  match j.getObjVal? "opaque_files" with
  | .error _ => pure ()
  | .ok (.arr arr) =>
    for entry in arr do
      match entry.getArr? with
      | .ok #[.str pathStr, inoJ, szJ] =>
        let ino := (parseU64Field (Json.mkObj [("v", inoJ)]) "v").toNat
        let sz  := (parseU64Field (Json.mkObj [("v", szJ)]) "v").toNat
        tree := insertFsEntryAt tree pathStr ino (.opaqueFile sz)
      | _ => throw "expected [path, ino, size] in opaque_files"
  | .ok _ => throw "expected JSON array for opaque_files"
  match j.getObjVal? "opaque_symlinks" with
  | .error _ => pure ()
  | .ok (.arr arr) =>
    for entry in arr do
      match entry.getArr? with
      | .ok #[.str pathStr, inoJ, lenJ] =>
        let ino := (parseU64Field (Json.mkObj [("v", inoJ)]) "v").toNat
        let len := (parseU64Field (Json.mkObj [("v", lenJ)]) "v").toNat
        tree := insertFsEntryAt tree pathStr ino (.opaqueSymlink len)
      | _ => throw "expected [path, ino, targetLen] in opaque_symlinks"
  | .ok _ => throw "expected JSON array for opaque_symlinks"
  match j.getObjVal? "concrete_files" with
  | .error _ => pure ()
  | .ok (.arr arr) =>
    for entry in arr do
      match entry.getArr? with
      | .ok #[.str pathStr, inoJ, .str hexStr] =>
        let ino := (parseU64Field (Json.mkObj [("v", inoJ)]) "v").toNat
        match parseHexBytes hexStr with
        | some bs => tree := insertFsEntryAt tree pathStr ino (.file bs)
        | none => throw s!"invalid hex in concrete_files for '{pathStr}'"
      | _ => throw "expected [path, ino, hexString] in concrete_files"
  | .ok _ => throw "expected JSON array for concrete_files"
  match j.getObjVal? "concrete_symlinks" with
  | .error _ => pure ()
  | .ok (.arr arr) =>
    for entry in arr do
      match entry.getArr? with
      | .ok #[.str pathStr, inoJ, .str targetStr] =>
        let ino := (parseU64Field (Json.mkObj [("v", inoJ)]) "v").toNat
        tree := insertFsEntryAt tree pathStr ino (.symlink (Process.bytesOfString targetStr))
      | _ => throw "expected [path, ino, targetString] in concrete_symlinks"
  | .ok _ => throw "expected JSON array for concrete_symlinks"
  let mut fs : FsState := baseFs.setTree tree
  match j.getObjVal? "stdio_closed" with
  | .error _ => pure ()
  | .ok v =>
    fs := fs.setStdioClosed ((parseU64Field (Json.mkObj [("v", v)]) "v").truncate 3)
  match j.getObjVal? "fds" with
  | .error _ => pure ()
  | .ok (.arr arr) =>
    for entry in arr do
      let fd := parseU64Field entry "fd"
      let kind ← parseFdKind entry
      let accMode ← parseAccMode entry
      let ino := (parseU64Field entry "ino" 0#64).toNat
      let nonblock := match entry.getObjValAs? Bool "nonblock" with | .ok b => b | .error _ => false
      let cloexec  := match entry.getObjValAs? Bool "cloexec" with | .ok b => b | .error _ => false
      let offset   := (parseU64Field entry "offset" 0#64).toNat
      let desc : FdEntry :=
        { ino := ino, accMode := accMode, cloexec := cloexec, nonblock := nonblock,
          offset := offset, kind := kind }
      fs := fs.setFd fd (some desc)
  | .ok _ => throw "expected JSON array for fds"
  return fs

/-- Evaluate a single JSON relational-syscall check item, returning `(passed, diagnostic)`. -/
def evalNondetCheckItem (j : Json) : Bool × String :=
  let name := match j.getObjValAs? String "name" with | .ok s => s | .error _ => "<unnamed>"
  let expectValid := match j.getObjValAs? Bool "expect_valid" with | .ok b => b | .error _ => true
  match parseSyscallNr j with
  | none => (false, s!"[FAIL] {name}: missing or unknown syscall field")
  | some nr =>
    let outHex := match j.getObjValAs? String "out_bytes" with | .ok s => s | .error _ => ""
    match parseHexBytes outHex with
    | none => (false, s!"[FAIL] {name}: invalid hex in out_bytes")
    | some outBytes =>
      let physMem := (parseU64Field j "phys_mem" (BitVec.ofNat 64 (1 <<< 30))).toNat
      let m0 := applyMappedRanges Mem.empty j "mapped_rw" false
      let m1 := applyMappedRanges m0 j "mapped_rx" true
      match applyMemWrites m1 j with
      | .error err => (false, s!"[FAIL] {name}: {err}")
      | .ok m2 =>
        match buildFsFromJson j with
        | .error err => (false, s!"[FAIL] {name}: {err}")
        | .ok fs =>
          let os0 : LinuxOsState := { physMemAvail := physMem, fs := fs }
          let sigpipeIgn := match j.getObjValAs? Bool "sigpipe_ign" with
            | .ok b => b
            | .error _ => false
          let os1 := if sigpipeIgn then os0.setSigAction 13#32 { handler := 1#64 } else os0
          let s0 : State := {
            pc := 0x10000#64
            mem := m2
            status := .Running
            os := os1
          }
          let s := (((((((s0.writeReg64 .x8 nr)
            |>.writeReg64 .x0 (parseU64Field j "x0"))
            |>.writeReg64 .x1 (parseU64Field j "x1"))
            |>.writeReg64 .x2 (parseU64Field j "x2"))
            |>.writeReg64 .x3 (parseU64Field j "x3"))
            |>.writeReg64 .x4 (parseU64Field j "x4"))
            |>.writeReg64 .x5 (parseU64Field j "x5"))
          let ret := parseU64Field j "ret"
          let accepted := checkNondetSyscallRel s ret outBytes
          if accepted == expectValid then
            (true, s!"[OK] {name}: accepted={accepted} (expected={expectValid})")
          else
            (false, s!"[FAIL] {name}: accepted={accepted}, expected={expectValid} (nr={nr.toNat}, ret={ret.toInt}, out_bytes_len={outBytes.length})")

/-- Run `--check-nondet-syscalls` on a JSON object or JSON array of check requests.
    Returns exit code `0` iff every item matches `expect_valid` (default `true`). -/
def runCheckNondetSyscalls (input : String) : IO UInt32 := do
  match Json.parse input with
  | .error err =>
    IO.eprintln s!"Failed to parse JSON input: {err}"
    return 1
  | .ok j =>
    let items : Array Json :=
      match j.getArr? with
      | .ok arr => arr
      | .error _ => #[j]
    let mut failed := 0
    for item in items do
      let (ok, msg) := evalNondetCheckItem item
      if ok then
        IO.println msg
      else
        failed := failed + 1
        IO.eprintln msg
    if failed == 0 then
      IO.println s!"OK ({items.size}/{items.size} relational syscall checks matched)"
      return 0
    else
      IO.eprintln s!"FAILED ({failed}/{items.size} relational syscall checks mismatched)"
      return 1

end Arm64.Testing.Harness
