/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Pure
public import VerifiedLibraries.MuslRust.Proofs.Pure.Mem

/-!
# Pure Bitvector & Stat-Padding Helpers (`VerifiedLibraries.MuslRust.Proofs.Pure.Interactive`)

Machine-free pure arithmetic and byte-list helpers shared across interactive musl syscall and
stdio hook proofs (`pure-import-boundary` clean):
- `sxtw_step_eq`, `sxtw_truncate32_eq`, `zeroExtend_truncate_sxtw`: 32→64 sign-extension identities.
- `ofNat_lt_syscallErrThreshold_nat`: upper bound for `MAX_RW_COUNT` returns below `syscallErrThreshold`.
- `KstatZeroPadded` & `kstat128_decomp`: 128-byte Linux `struct kstat` / `struct stat` decomposition
  and zero-padding predicate for `[40..48)`, `[60..64)`, and `[120..128)`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Interactive

open AsmCore
open AtomSep.Pure
open VerifiedLibraries.MuslRust.Pure

public section

/-- `SXTW` bit-mask identity matching AArch64 `sbfm` / `sxtw` semantics. -/
theorem sxtw_step_eq (src : BitVec 64) :
    src &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if src.getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
    (src.truncate 32).signExtend 64 := by
  have hMask : BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = 0x00000000ffffffff#64 := by decide
  rw [hMask]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases hlt : i < 32
  · have hm : (0x00000000ffffffff#64 : BitVec 64).getLsbD i = true := by
      have : i < 32 := hlt
      revert i; decide
    simp [hlt, hm]
  · have hm : (0x00000000ffffffff#64 : BitVec 64).getLsbD i = false := by
      have : 32 ≤ i ∧ i < 64 := ⟨Nat.le_of_not_lt hlt, hi⟩
      revert i; decide
    cases hmsb : src.getLsbD 31
    · have h31 : src[31] = false := by simpa [BitVec.getLsbD_eq_getElem] using hmsb
      simp [hlt, hm, BitVec.msb_eq_getLsbD_last, h31]
    · have h31 : src[31] = true := by simpa [BitVec.getLsbD_eq_getElem] using hmsb
      have hall : ∀ k, k < 64 → (0xffffffffffffffff#64 : BitVec 64).getLsbD k = true := by decide
      simp [hlt, hm, BitVec.msb_eq_getLsbD_last, h31, hall i hi]

/-- Truncating `signExtend 64 (truncate 32 x)` back to 32 bits recovers `truncate 32 x`. -/
theorem sxtw_truncate32_eq (x : BitVec 64) :
    (BitVec.signExtend 64 (BitVec.truncate 32 x)).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  have h64 : i < 64 := by omega
  simp [h64]

/-- Zero-extending the low 32 bits of `signExtend 64 (truncate 32 x)` equals zero-extending
    `truncate 32 x`. -/
theorem zeroExtend_truncate_sxtw (x : BitVec 64) :
    ((BitVec.signExtend 64 (BitVec.truncate 32 x)).truncate 32).zeroExtend 64 =
      (x.truncate 32).zeroExtend 64 := by
  rw [sxtw_truncate32_eq]

/-- Any non-negative count `n ≤ 0x7ffff000` (`MAX_RW_COUNT`) is strictly below `syscallErrThreshold`. -/
theorem ofNat_lt_syscallErrThreshold_nat {n : Nat} (h : n ≤ 0x7ffff000) :
    BitVec.ofNat 64 n < syscallErrThreshold := by
  change (BitVec.ofNat 64 n).toNat < syscallErrThreshold.toNat
  have hT : syscallErrThreshold.toNat = 0xfffffffffffff001 := by decide
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hT]
  omega

/-- Zero-padding predicate for Linux AArch64 128-byte `struct kstat` buffers whose three padding
    regions (`[40..48)`, `[60..64)`, `[120..128)`) are already zero, so musl's `__fstatat` copy
    reproduces `bs` verbatim. -/
@[expose] def KstatZeroPadded (bs : List (BitVec 8)) : Prop :=
  bs.length = 128 ∧
  (bs.drop 40).take 8 = List.replicate 8 0#8 ∧
  (bs.drop 60).take 4 = List.replicate 4 0#8 ∧
  (bs.drop 120).take 8 = List.replicate 8 0#8

/-- Adjacent slice concatenation helper for byte-list decompositions. -/
theorem list_drop_take_append (bs : List (BitVec 8)) (off len1 len2 : Nat) :
    (bs.drop off).take len1 ++ (bs.drop (off + len1)).take len2 =
      (bs.drop off).take (len1 + len2) := by
  rw [← List.drop_drop, ← List.take_add]

/-- Decompose a 128-byte `struct kstat` buffer into the exact field words and padding slices
    copied by musl's `__fstatat`. -/
theorem kstat128_decomp {bs : List (BitVec 8)} (hlen : bs.length = 128) :
    bs =
      leBytes64 (word64OfBytesLE bs 0) ++
      leBytes64 (word64OfBytesLE bs 8) ++
      leBytes64 (word64OfBytesLE bs 16) ++
      leBytes64 (word64OfBytesLE bs 24) ++
      leBytes64 (word64OfBytesLE bs 32) ++
      ((bs.drop 40).take 8) ++
      leBytes64 (word64OfBytesLE bs 48) ++
      leBytes32 (word32OfBytesLE bs 56) ++
      ((bs.drop 60).take 4) ++
      leBytes64 (word64OfBytesLE bs 64) ++
      leBytes64 (word64OfBytesLE bs 72) ++
      leBytes64 (word64OfBytesLE bs 80) ++
      leBytes64 (word64OfBytesLE bs 88) ++
      leBytes64 (word64OfBytesLE bs 96) ++
      leBytes64 (word64OfBytesLE bs 104) ++
      leBytes64 (word64OfBytesLE bs 112) ++
      ((bs.drop 120).take 8) := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
  simp only [List.append_assoc]
  rw [list_drop_take_append bs 112 8 8,
      list_drop_take_append bs 104 8 16,
      list_drop_take_append bs 96 8 24,
      list_drop_take_append bs 88 8 32,
      list_drop_take_append bs 80 8 40,
      list_drop_take_append bs 72 8 48,
      list_drop_take_append bs 64 8 56,
      list_drop_take_append bs 60 4 64,
      list_drop_take_append bs 56 4 68,
      list_drop_take_append bs 48 8 72,
      list_drop_take_append bs 40 8 80,
      list_drop_take_append bs 32 8 88,
      list_drop_take_append bs 24 8 96,
      list_drop_take_append bs 16 8 104,
      list_drop_take_append bs 8 8 112,
      list_drop_take_append bs 0 8 120]
  simp [← hlen]

end

end VerifiedLibraries.MuslRust.Interactive
