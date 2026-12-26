/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Pure.SsoString
public import VerifiedLibraries.LibcxxX86.Generated.LibcxxX86Atoms
public import VerifiedLibraries.LibcxxX86.Proofs.Containers.StringAt
public import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringFrame

import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers
import VerifiedLibraries.LibcxxX86.Proofs.StepHelpers
import VerifiedLibraries.LibcxxX86.Proofs.SeqHelpers
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.KSteps
import VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringSteps

/-!
# LLVM `libc++` `std::string` Constructors & C-String Assign Proofs (`VerifiedLibraries.LibcxxX86.Proofs.Runtime.StringCtor`)

Machine-code `FnSpecAt` proofs for 6 LLVM `22.1.8` `libc++` `string.cpp` constructor and
C-string assignment atoms in `VerifiedLibraries.LibcxxX86.Generated.LibcxxX86Atoms`:
1. `__init_copy_ctor_external(const char*, size_t)` (`std_1_basic_string_init_copy_ctor_externalAtom`)
2. `basic_string(const basic_string&)` (`string_std_1_basic_string_basic_string_s46Atom`, C2 & C1)
3. `basic_string(const basic_string&, const allocator&)` (`string_std_1_basic_string_basic_string_s48Atom`, C2 & C1)
4. `__init(const char*, size_t)` (`string_std_1_basic_string_init_s3Atom`)
5. `assign(const char*)` (`string_std_1_basic_string_assign_s49Atom`)
6. `__assign_external(const char*)` (`std_1_basic_string_assign_externalAtom`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.LibcxxX86

open AtomSep (Dfrac)
open AsmCore.Process X86 X86.Obj X86.ObjLink X86.Process
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.CxxAbiX86.Helpers
open VerifiedLibraries.LibcxxX86.Helpers
open scoped X86.SepNotation

/-! ## 1. 24-Byte Copy-Readable View & Contracts -/

public section

/-- Maximum valid byte length accepted without `__throw_length_error` (`< 2^64 - 9`, i.e., `≤ 2^64 - 10`). -/
@[expose] def STRING_MAX_LEN : Nat := 2 ^ 64 - 10

/-- Full 24-byte fractional / read-only view of a `const std::string&` at `strPtr`, covering the
    SSO slack bytes read by Clang's inline 24-byte `movq` + `movups` copy constructor. -/
@[expose] def LibcxxStringCopyRoAt (strPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : X86.SepProp :=
  (∃ₛ slack : List (BitVec 8),
    ⌜slack.length = 22 - bs.length⌝ ∗
    LibcxxStringSsoRoAt strPtr dq bs ∗
    X86.ptsTo (strPtr + BitVec.ofNat 64 (bs.length + 2)) dq slack) ∨ₛ
  (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
    LibcxxStringLongRoAt strPtr dq bs cap dataPtr)

/-- Contract for `basic_string::__init_copy_ctor_external(const char*, size_t)`. -/
@[expose] def libcxxStringInitCopyCtorExternalSpec (heapPre heapPost : X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp) (strPtr srcPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 3 = [.int .w64 strPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
         bs.length ≤ STRING_MAX_LEN⌝ ∗
        heapPre ∗ X86.ptsToUninit strPtr 24 ∗ X86.ptsTo srcPtr dq (bs ++ [0#8])
      post := fun _ _ =>
        heapPost ∗ LibcxxStringAt block strPtr bs ∗ X86.ptsTo srcPtr dq (bs ++ [0#8]) }

/-- Read-only copy constructor contract (`basic_string(const basic_string&)` / with allocator). -/
@[expose] def libcxxStringCopyCtorRoSpec (heapPre heapPost : X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp) (dstPtr srcPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 2 = [.int .w64 dstPtr, .int .w64 srcPtr] ∧ bs.length ≤ STRING_MAX_LEN⌝ ∗
        heapPre ∗ X86.ptsToUninit dstPtr 24 ∗ LibcxxStringCopyRoAt srcPtr dq bs
      post := fun _ _ =>
        heapPost ∗ LibcxxStringAt block dstPtr bs ∗ LibcxxStringCopyRoAt srcPtr dq bs }

/-- Contract for `basic_string::__init(const char*, size_t)`. -/
@[expose] def libcxxStringInitPtrLenSpec (heapPre heapPost : X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp) (strPtr srcPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 3 = [.int .w64 strPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
         bs.length ≤ STRING_MAX_LEN⌝ ∗
        heapPre ∗ X86.ptsToUninit strPtr 24 ∗ X86.ptsTo srcPtr dq bs
      post := fun _ _ =>
        heapPost ∗ LibcxxStringAt block strPtr bs ∗ X86.ptsTo srcPtr dq bs }

/-- Contract for `basic_string::assign(const char*)` and `__assign_external(const char*)`. -/
@[expose] def libcxxStringAssignCstrSpec (heapPre heapPost : X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp) (strPtr srcPtr : BitVec 64) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 2 = [.int .w64 strPtr, .int .w64 srcPtr] ∧
         (∀ b ∈ newBs, b ≠ 0#8) ∧ newBs.length ≤ STRING_MAX_LEN⌝ ∗
        heapPre ∗ LibcxxStringAt block strPtr oldBs ∗ X86.ptsTo srcPtr dq (newBs ++ [0#8])
      post := fun _ rets =>
        ⌜rets = [.int .w64 strPtr]⌝ ∗
        heapPost ∗ LibcxxStringAt block strPtr newBs ∗ X86.ptsTo srcPtr dq (newBs ++ [0#8]) }

/-- External `(const char*, size_t)` assignment contract delegated to by `__assign_external(const char*)`. -/
@[expose] def libcxxStringAssignExternalPtrLenSpec (heapPre heapPost : X86.SepProp)
    (block : BitVec 64 → Nat → X86.SepProp) (strPtr srcPtr : BitVec 64) (dq : Dfrac)
    (oldBs newBs : List (BitVec 8)) (stackNeed : Nat) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        ⌜args.take 3 = [.int .w64 strPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 newBs.length)] ∧
         newBs.length ≤ STRING_MAX_LEN⌝ ∗
        heapPre ∗ LibcxxStringAt block strPtr oldBs ∗ X86.ptsTo srcPtr dq newBs
      post := fun _ rets =>
        ⌜rets = [.int .w64 strPtr]⌝ ∗
        heapPost ∗ LibcxxStringAt block strPtr newBs ∗ X86.ptsTo srcPtr dq newBs }

end

/-! ## 2. Private Byte & Arithmetic Helpers -/

private theorem args_take3_regs {rb : X86Regs} {a b c : BitVec 64}
    (h : (readCallConvArgs sysv6Cc rb).take 3 = [.int .w64 a, .int .w64 b, .int .w64 c]) :
    rb.readReg64 .rdi = a ∧ rb.readReg64 .rsi = b ∧ rb.readReg64 .rdx = c := by
  simp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map, List.take,
    List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at h
  exact h

private theorem args_take2_regs {rb : X86Regs} {a b : BitVec 64}
    (h : (readCallConvArgs sysv6Cc rb).take 2 = [.int .w64 a, .int .w64 b]) :
    rb.readReg64 .rdi = a ∧ rb.readReg64 .rsi = b := by
  simp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map, List.take,
    List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at h
  exact h

private theorem ptsToUninit_split_24_1_k (a : BitVec 64) {k : Nat} (hk : k ≤ 23) :
    X86.ptsToUninit a 24 =
      X86.ptsToUninit a 1 ∗ X86.ptsToUninit (a + 1#64) k ∗
      X86.ptsToUninit (a + BitVec.ofNat 64 (k + 1)) (23 - k) := by
  have h1 : X86.ptsToUninit a 24 = X86.ptsToUninit a 1 ∗ X86.ptsToUninit (a + 1#64) 23 := by
    rw [show (24 : Nat) = 1 + 23 from rfl, X86.ptsToUninit_add (by omega)]
  have h2 : X86.ptsToUninit (a + 1#64) 23 =
      X86.ptsToUninit (a + 1#64) k ∗ X86.ptsToUninit (a + 1#64 + BitVec.ofNat 64 k) (23 - k) := by
    simpa [show k + (23 - k) = 23 by omega] using
      (X86.ptsToUninit_add (addr := a + 1#64) (n := k) (m := 23 - k) (by omega))
  have ha : a + 1#64 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) := by
    rw [bv64_add_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  rw [h1, h2, ha]

private theorem ptsToUninit_split_24_u64x3 (a : BitVec 64) :
    X86.ptsToUninit a 24 =
      X86.ptsToUninit a 8 ∗ X86.ptsToUninit (a + 8#64) 8 ∗ X86.ptsToUninit (a + 16#64) 8 := by
  have h1 : X86.ptsToUninit a 24 = X86.ptsToUninit a 8 ∗ X86.ptsToUninit (a + 8#64) 16 := by
    rw [show (24 : Nat) = 8 + 16 from rfl, X86.ptsToUninit_add (by omega)]
  have h2 : X86.ptsToUninit (a + 8#64) 16 =
      X86.ptsToUninit (a + 8#64) 8 ∗ X86.ptsToUninit (a + 8#64 + 8#64) 8 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, X86.ptsToUninit_add (by omega)]
  have h16 : a + 8#64 + 8#64 = a + 16#64 := bv64_add_ofNat a 8 8
  rw [h1, h2, h16]

private theorem ptsToUninit_split_24_16_8 (a : BitVec 64) :
    X86.ptsToUninit a 24 = X86.ptsToUninit a 16 ∗ X86.ptsToUninit (a + 16#64) 8 := by
  rw [show (24 : Nat) = 16 + 8 from rfl, X86.ptsToUninit_add (by omega)]

private theorem sso24_assemble (a : BitVec 64) (dq : Dfrac) (bs slack : List (BitVec 8))
    (hlen : bs.length ≤ 22) (hsl : slack.length = 22 - bs.length) :
    (X86.ptsToU8 a dq (BitVec.ofNat 8 (bs.length * 2)) ∗
      X86.ptsTo (a + 1#64) dq bs ∗
      X86.ptsToU8 (a + BitVec.ofNat 64 (bs.length + 1)) dq 0#8 ∗
      X86.ptsTo (a + BitVec.ofNat 64 (bs.length + 2)) dq slack) =
    X86.ptsTo a dq (BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slack)) := by
  have h1 : a + 1#64 + BitVec.ofNat 64 bs.length = a + BitVec.ofNat 64 (bs.length + 1) := by
    rw [bv64_add_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  have h2 : a + 1#64 + BitVec.ofNat 64 (bs ++ [0#8]).length = a + BitVec.ofNat 64 (bs.length + 2) := by
    rw [bv64_add_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  unfold X86.ptsToU8
  rw [show BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slack) =
      [BitVec.ofNat 8 (bs.length * 2)] ++ (bs ++ [0#8] ++ slack) from rfl,
    X86.ptsTo_append (by simp; omega), X86.ptsTo_append (by simp; omega),
    X86.ptsTo_append (by simp; omega)]
  simp only [List.length_singleton, h1, h2, X86.sepConj_assoc]

private def bytesToU64 : List (BitVec 8) → BitVec 64
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
      b0.zeroExtend 64 ||| (b1.zeroExtend 64 <<< 8) ||| (b2.zeroExtend 64 <<< 16) |||
      (b3.zeroExtend 64 <<< 24) ||| (b4.zeroExtend 64 <<< 32) ||| (b5.zeroExtend 64 <<< 40) |||
      (b6.zeroExtend 64 <<< 48) ||| (b7.zeroExtend 64 <<< 56)
  | _ => 0#64

private def bytesToU128 : List (BitVec 8) → BitVec 128
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] =>
      (bytesToU64 [b0, b1, b2, b3, b4, b5, b6, b7]).zeroExtend 128 |||
      ((bytesToU64 [b8, b9, b10, b11, b12, b13, b14, b15]).zeroExtend 128 <<< 64)
  | _ => 0#128

private theorem getLsbD_byte_shift_ne (b : BitVec 8) (k j : Nat) (hne : k ≠ j) (i : Nat) (hi : i < 8) :
    ((b.zeroExtend 64) <<< (8 * j)).getLsbD (8 * k + i) = false := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  by_cases hlt : 8 * k + i < 8 * j
  · simp [hlt]
  · have hge : 8 ≤ 8 * k + i - 8 * j := by omega
    have htb : b.getLsbD (8 * k + i - 8 * j) = false := by
      rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) hge))]; rfl
    simp [hlt, htb]

private theorem getLsbD_byte_shift_eq (b : BitVec 8) (k : Nat) (hk : k < 8) (i : Nat) (hi : i < 8) :
    ((b.zeroExtend 64) <<< (8 * k)).getLsbD (8 * k + i) = b.getLsbD i := by
  have hlt : ¬ (8 * k + i < 8 * k) := by omega
  have hsub : 8 * k + i - 8 * k = i := by omega
  have h64 : 8 * k + i < 64 := by omega
  simp [BitVec.zeroExtend, hlt, hsub, h64]

private theorem leBytes64_bytesToU64 (xs : List (BitVec 8)) (h : xs.length = 8) :
    AsmCore.leBytes64 (bytesToU64 xs) = xs := by
  match xs with
  | [b0, b1, b2, b3, b4, b5, b6, b7] =>
    simp only [AsmCore.leBytes64, bytesToU64, List.cons.injEq, and_true]
    have hbyte : ∀ (k : Nat) (hk : k < 8),
        (BitVec.extractLsb' (8 * k) 8
          (b0.zeroExtend 64 ||| (b1.zeroExtend 64 <<< 8) ||| (b2.zeroExtend 64 <<< 16) |||
           (b3.zeroExtend 64 <<< 24) ||| (b4.zeroExtend 64 <<< 32) ||| (b5.zeroExtend 64 <<< 40) |||
           (b6.zeroExtend 64 <<< 48) ||| (b7.zeroExtend 64 <<< 56))) =
        ([b0, b1, b2, b3, b4, b5, b6, b7][k]'hk) := fun k hk => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, hi, decide_true, Bool.true_and]
      have h0 : (b0.zeroExtend 64).getLsbD (8 * k + i) = ((b0.zeroExtend 64) <<< (8 * 0)).getLsbD (8 * k + i) := by simp
      rw [h0]
      change (((b0.zeroExtend 64 <<< (8 * 0)).getLsbD (8 * k + i) || (b1.zeroExtend 64 <<< (8 * 1)).getLsbD (8 * k + i)) ||
        (b2.zeroExtend 64 <<< (8 * 2)).getLsbD (8 * k + i) || (b3.zeroExtend 64 <<< (8 * 3)).getLsbD (8 * k + i) ||
        (b4.zeroExtend 64 <<< (8 * 4)).getLsbD (8 * k + i) || (b5.zeroExtend 64 <<< (8 * 5)).getLsbD (8 * k + i) ||
        (b6.zeroExtend 64 <<< (8 * 6)).getLsbD (8 * k + i) || (b7.zeroExtend 64 <<< (8 * 7)).getLsbD (8 * k + i)) = _
      match k with
      | 0 => rw [getLsbD_byte_shift_eq b0 0 (by omega) i hi,
        getLsbD_byte_shift_ne b1 0 1 (by omega) i hi, getLsbD_byte_shift_ne b2 0 2 (by omega) i hi,
        getLsbD_byte_shift_ne b3 0 3 (by omega) i hi, getLsbD_byte_shift_ne b4 0 4 (by omega) i hi,
        getLsbD_byte_shift_ne b5 0 5 (by omega) i hi, getLsbD_byte_shift_ne b6 0 6 (by omega) i hi,
        getLsbD_byte_shift_ne b7 0 7 (by omega) i hi]; simp
      | 1 => rw [getLsbD_byte_shift_eq b1 1 (by omega) i hi,
        getLsbD_byte_shift_ne b0 1 0 (by omega) i hi, getLsbD_byte_shift_ne b2 1 2 (by omega) i hi,
        getLsbD_byte_shift_ne b3 1 3 (by omega) i hi, getLsbD_byte_shift_ne b4 1 4 (by omega) i hi,
        getLsbD_byte_shift_ne b5 1 5 (by omega) i hi, getLsbD_byte_shift_ne b6 1 6 (by omega) i hi,
        getLsbD_byte_shift_ne b7 1 7 (by omega) i hi]; simp
      | 2 => rw [getLsbD_byte_shift_eq b2 2 (by omega) i hi,
        getLsbD_byte_shift_ne b0 2 0 (by omega) i hi, getLsbD_byte_shift_ne b1 2 1 (by omega) i hi,
        getLsbD_byte_shift_ne b3 2 3 (by omega) i hi, getLsbD_byte_shift_ne b4 2 4 (by omega) i hi,
        getLsbD_byte_shift_ne b5 2 5 (by omega) i hi, getLsbD_byte_shift_ne b6 2 6 (by omega) i hi,
        getLsbD_byte_shift_ne b7 2 7 (by omega) i hi]; simp
      | 3 => rw [getLsbD_byte_shift_eq b3 3 (by omega) i hi,
        getLsbD_byte_shift_ne b0 3 0 (by omega) i hi, getLsbD_byte_shift_ne b1 3 1 (by omega) i hi,
        getLsbD_byte_shift_ne b2 3 2 (by omega) i hi, getLsbD_byte_shift_ne b4 3 4 (by omega) i hi,
        getLsbD_byte_shift_ne b5 3 5 (by omega) i hi, getLsbD_byte_shift_ne b6 3 6 (by omega) i hi,
        getLsbD_byte_shift_ne b7 3 7 (by omega) i hi]; simp
      | 4 => rw [getLsbD_byte_shift_eq b4 4 (by omega) i hi,
        getLsbD_byte_shift_ne b0 4 0 (by omega) i hi, getLsbD_byte_shift_ne b1 4 1 (by omega) i hi,
        getLsbD_byte_shift_ne b2 4 2 (by omega) i hi, getLsbD_byte_shift_ne b3 4 3 (by omega) i hi,
        getLsbD_byte_shift_ne b5 4 5 (by omega) i hi, getLsbD_byte_shift_ne b6 4 6 (by omega) i hi,
        getLsbD_byte_shift_ne b7 4 7 (by omega) i hi]; simp
      | 5 => rw [getLsbD_byte_shift_eq b5 5 (by omega) i hi,
        getLsbD_byte_shift_ne b0 5 0 (by omega) i hi, getLsbD_byte_shift_ne b1 5 1 (by omega) i hi,
        getLsbD_byte_shift_ne b2 5 2 (by omega) i hi, getLsbD_byte_shift_ne b3 5 3 (by omega) i hi,
        getLsbD_byte_shift_ne b4 5 4 (by omega) i hi, getLsbD_byte_shift_ne b6 5 6 (by omega) i hi,
        getLsbD_byte_shift_ne b7 5 7 (by omega) i hi]; simp
      | 6 => rw [getLsbD_byte_shift_eq b6 6 (by omega) i hi,
        getLsbD_byte_shift_ne b0 6 0 (by omega) i hi, getLsbD_byte_shift_ne b1 6 1 (by omega) i hi,
        getLsbD_byte_shift_ne b2 6 2 (by omega) i hi, getLsbD_byte_shift_ne b3 6 3 (by omega) i hi,
        getLsbD_byte_shift_ne b4 6 4 (by omega) i hi, getLsbD_byte_shift_ne b5 6 5 (by omega) i hi,
        getLsbD_byte_shift_ne b7 6 7 (by omega) i hi]; simp
      | 7 => rw [getLsbD_byte_shift_eq b7 7 (by omega) i hi,
        getLsbD_byte_shift_ne b0 7 0 (by omega) i hi, getLsbD_byte_shift_ne b1 7 1 (by omega) i hi,
        getLsbD_byte_shift_ne b2 7 2 (by omega) i hi, getLsbD_byte_shift_ne b3 7 3 (by omega) i hi,
        getLsbD_byte_shift_ne b4 7 4 (by omega) i hi, getLsbD_byte_shift_ne b5 7 5 (by omega) i hi,
        getLsbD_byte_shift_ne b6 7 6 (by omega) i hi]; simp
    exact ⟨hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at h

private theorem leBytes128_bytesToU128 (xs : List (BitVec 8)) (h : xs.length = 16) :
    AsmCore.leBytes128 (bytesToU128 xs) = xs := by
  match xs with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] =>
    let lo := bytesToU64 [b0, b1, b2, b3, b4, b5, b6, b7]
    let hi := bytesToU64 [b8, b9, b10, b11, b12, b13, b14, b15]
    have hlo : (lo.zeroExtend 128 ||| (hi.zeroExtend 128 <<< 64)).truncate 64 = lo := by
      apply BitVec.eq_of_getLsbD_eq; intro i hlt
      simp [BitVec.truncate, hlt]
    have hhi : ((lo.zeroExtend 128 ||| (hi.zeroExtend 128 <<< 64)) >>> 64).truncate 64 = hi := by
      apply BitVec.eq_of_getLsbD_eq; intro i hlt
      have hge : ¬ (64 + i < 64) := by omega
      have hsub : 64 + i - 64 = i := by omega
      simp [BitVec.truncate, BitVec.getLsbD_ushiftRight, hlt, hge, hsub, show 64 + i < 128 by omega]
    unfold AsmCore.leBytes128 bytesToU128
    change AsmCore.leBytes64 ((lo.zeroExtend 128 ||| (hi.zeroExtend 128 <<< 64)).truncate 64) ++
      AsmCore.leBytes64 (((lo.zeroExtend 128 ||| (hi.zeroExtend 128 <<< 64)) >>> 64).truncate 64) = _
    rw [hlo, hhi, leBytes64_bytesToU64 _ rfl, leBytes64_bytesToU64 _ rfl]; rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at h

private theorem ptsTo24_split_16_8 (a : BitVec 64) (dq : Dfrac) (xs : List (BitVec 8))
    (h24 : xs.length = 24) :
    X86.ptsTo a dq xs =
      X86.ptsToU128 a dq (bytesToU128 (xs.take 16)) ∗
      X86.ptsToU64 (a + 16#64) dq (bytesToU64 (xs.drop 16)) := by
  have hlen16 : (xs.take 16).length = 16 := by simp [h24]
  have hlen8 : (xs.drop 16).length = 8 := by simp [h24]
  have hsplit := X86.ptsTo_append (addr := a) (q := dq) (bs1 := xs.take 16) (bs2 := xs.drop 16) (by omega)
  rw [List.take_append_drop, hlen16] at hsplit
  rw [hsplit]
  unfold X86.ptsToU128 X86.ptsToU64
  rw [leBytes128_bytesToU128 _ hlen16, leBytes64_bytesToU64 _ hlen8]

private theorem sso24_len_eq (bs slack : List (BitVec 8))
    (hlen : bs.length ≤ 22) (hsl : slack.length = 22 - bs.length) :
    (BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slack)).length = 24 := by
  simp; omega

private theorem leal_double_byte (n : Nat) (_hn : n ≤ 22) :
    ((((BitVec.ofNat 64 n + BitVec.ofNat 64 n + 0#64).truncate 32).zeroExtend 64).truncate 8) =
      BitVec.ofNat 8 (n * 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.add_zero, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_and_mask_q64 (x : BitVec 64) : x &&& opSizeMask .Q64 = x := by
  rw [show opSizeMask .Q64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]

private theorem evalCond_ae_sub64_neg9 (n : Nat) (hn : n ≤ STRING_MAX_LEN) (df : Bool) :
    evalCond .ae (computeSub .Q64 (BitVec.ofNat 64 n) 0xfffffffffffffff7#64 false df).2 = false := by
  unfold STRING_MAX_LEN at hn
  have hcf : (computeSub .Q64 (BitVec.ofNat 64 n) 0xfffffffffffffff7#64 false df).2.cf = true := by
    unfold computeSub; simp only [bv64_and_mask_q64, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_ofNat, decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp [evalCond, hcf]

private theorem evalCond_a_sub64_22_le (n : Nat) (hn : n ≤ 22) (df : Bool) :
    evalCond .a (computeSub .Q64 (BitVec.ofNat 64 n) 22#64 false df).2 = false := by
  rw [evalCond_a_sub64]
  simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt]
  omega

private theorem evalCond_a_sub64_22_gt (n : Nat) (hgt : 22 < n) (hn : n ≤ STRING_MAX_LEN) (df : Bool) :
    evalCond .a (computeSub .Q64 (BitVec.ofNat 64 n) 22#64 false df).2 = true := by
  unfold STRING_MAX_LEN at hn
  rw [evalCond_a_sub64]
  simp only [BitVec.toNat_ofNat, decide_eq_true_eq]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem evalCond_ne_sub64 (a b : BitVec 64) (df : Bool) :
    evalCond .ne (computeSub .Q64 a b false df).2 = !(a == b) := by
  have hsub : (a - b == 0#64) = (a == b) := by
    cases h : (a == b)
    · simp only [beq_eq_false_iff_ne] at h ⊢; intro heq; exact h (by bv_omega)
    · simp only [beq_iff_eq] at h ⊢; subst h; simp
  unfold evalCond computeSub
  simp only [bv64_and_mask_q64, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, hsub]

private theorem alignAllocSize_props {n : Nat} (hgt : 22 < n) (hn : n ≤ STRING_MAX_LEN) :
    alignAllocSize n % 2 = 0 ∧ 24 ≤ alignAllocSize n ∧ n < alignAllocSize n ∧
    alignAllocSize n ≤ 2 ^ 64 - 8 := by
  unfold alignAllocSize Libcxx.Pure.alignUp8 STRING_MAX_LEN at *; split <;> omega

private theorem memmove_sso_to_string (strPtr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 22) :
    (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
      X86.ptsTo (strPtr + 1#64) .full (bs ++ [0#8]) ∗
      X86.ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ⊢
    LibcxxStringSsoAt strPtr bs := by
  unfold LibcxxStringSsoAt
  have h1 : strPtr + 1#64 + BitVec.ofNat 64 bs.length = strPtr + BitVec.ofNat 64 (bs.length + 1) := by
    rw [bv64_add_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  rw [X86.ptsTo_append (by simp; omega), h1]
  refine X86.Entails.trans (by sep_perm) (X86.pure_sepConj_intro_left hlen ?_)
  unfold X86.ptsToU8; sep_perm

private theorem long_to_string {block : BitVec 64 → Nat → X86.SepProp}
    {strPtr dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (heven : cap % 2 = 0) (h24 : 24 ≤ cap) (hlt : bs.length < cap)
    (hnn : dataPtr ≠ 0#64) (hva : dataPtr.toNat + cap ≤ X86.X86_USER_VA_LIMIT.toNat) :
    (X86.ptsToU64 strPtr .full (BitVec.ofNat 64 cap ||| 1#64) ∗
      X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      X86.ptsToU64 (strPtr + 16#64) .full dataPtr ∗
      X86.ptsTo dataPtr .full (bs ++ [0#8]) ∗
      X86.ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
      block dataPtr cap) ⊢
    LibcxxStringAt block strPtr bs := by
  refine X86.Entails.trans ?_ (X86.sepOr_intro_right _ _)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ cap)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ dataPtr)
  unfold LibcxxStringLongAt
  exact X86.pure_sepConj_intro_left ⟨heven, h24, hlt, hnn, hva⟩ (by sep_perm)

private theorem sso_to_string {block : BitVec 64 → Nat → X86.SepProp}
    {strPtr : BitVec 64} {bs : List (BitVec 8)} :
    LibcxxStringSsoAt strPtr bs ⊢ LibcxxStringAt block strPtr bs :=
  X86.sepOr_intro_left _ _

/-! ## 3. `__init_copy_ctor_external(const char*, size_t)` -/

public theorem libcxx_string_init_copy_ctor_external_fnSpecAt {cfg : RunCfg}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (heapPre heapPost : X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (newStack memmoveStack : Nat)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_init_copy_ctor_externalAtom pl)
    (hdefNew : pl.isUndefWeakTarget (.sym "_Znwm" false) = false)
    (hdefMem : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hHeapSso : bs.length ≤ 22 → heapPre ⊢ heapPost)
    (hnew : 22 < bs.length →
      FnSpecAt cfg (pl.symAddr "_Znwm") ctx
        (cxxNewBlockSpec heapPre heapPost block (alignAllocSize bs.length) newStack))
    (hmem : ∀ dstAddr : BitVec 64,
      FnSpecAt cfg (pl.symAddr "memmove") ctx
        (memmoveUninitSpec dstAddr srcPtr dq (bs ++ [0#8]) memmoveStack)) :
    FnSpecAt cfg (pl.atomAddr std_1_basic_string_init_copy_ctor_externalAtom.id) ctx
      (libcxxStringInitCopyCtorExternalSpec heapPre heapPost block strPtr srcPtr dq bs
        (48 + max newStack memmoveStack)) := by
  let atom := std_1_basic_string_init_copy_ctor_externalAtom
  let base := pl.atomAddr atom.id
  intro rb retAddr cap hsp hdf hcap
  dsimp only [libcxxStringInitCopyCtorExternalSpec] at hcap ⊢
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have hdup : ctx ⊢ (CodeAtomLoaded atom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  refine X86.Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜(readCallConvArgs sysv6Cc rb).take 3 =
        [.int .w64 strPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
        bs.length ≤ STRING_MAX_LEN⌝ ∗ _)
    (X86.reaches_pure_elim fun ⟨hargs, hmaxLen⟩ => ?_)
  obtain ⟨hrdi, hrsi, hrdx⟩ := args_take3_regs hargs
  -- 0x00..0x07: Frame5 prologue
  refine X86.Reaches.mono_pre (by sep_perm)
    (prologue5_step (atom := atom) (cap := cap) hext hreal (by decide) (by decide +kernel) (by decide +kernel) hsp (by omega)
      fun hAl hGe8 h264 => ?_)
  let rsp := rb.readReg64 .rsp
  let rb0 := rb.writeReg64 .rsp (rsp - 40#64)
  -- Shared join at 0x63: addq $1, %rdx; epilogue5_unwind; jmp memmove
  have hJoin : ∀ (rbJ : X86Regs) (dstAddr : BitVec 64) (Extra : X86.SepProp),
      rbJ.readReg64 .rsp = rsp - 40#64 →
      rbJ.readReg64 .rdi = dstAddr →
      rbJ.readReg64 .rsi = srcPtr →
      rbJ.readReg64 .rdx = BitVec.ofNat 64 bs.length →
      rbJ.readReg64 .rbp = rb.readReg64 .rbp →
      rbJ.readReg64 .r13 = rb.readReg64 .r13 →
      rbJ.rflags.df = rb.rflags.df →
      (Extra ∗ X86.ptsTo dstAddr .full (bs ++ [0#8]) ⊢ LibcxxStringAt block strPtr bs) →
      X86.Reaches cfg (base + 0x63#64)
        (X86.codeAt base slice ∗ X86.regsOwn rbJ ∗ X86.stackBytes (rsp - 40#64) (cap - 40) ∗
          Frame5Saved rb rsp ∗ ctx ∗ X86.retSlot rsp retAddr ∗ heapPost ∗
          X86.ptsToUninit dstAddr (bs.length + 1) ∗ Extra ∗ X86.ptsTo srcPtr dq (bs ++ [0#8]))
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb', ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (heapPost ∗ LibcxxStringAt block strPtr bs ∗ X86.ptsTo srcPtr dq (bs ++ [0#8]))) := by
    intro rbJ dstAddr Extra hJsp hJrdi hJrsi hJrdx hJrbp hJr13 hJdf hPack
    have h63 := step_add_reg64_imm (cfg := cfg) (pc := base + 0x63#64) (imm := 1#64)
      (bs := [0x48#8, 0x83#8, 0xc2#8, 0x01#8]) (r := .rdx) (rb := rbJ) (hext _) (by decide) (by decide) (by decide)
    dsimp only at h63; rw [hJrdx, add64_compute_val] at h63
    refine k_step_reg (atom := atom) (off := 0x63) hreal (by decide) (by decide +kernel) (by decide +kernel) h63 ?_
    rw [show 0x63 + ([0x48#8, 0x83#8, 0xc2#8, 0x01#8] : List (BitVec 8)).length = 0x67 from rfl]
    let rb67 : X86Regs := {
      regs := (rbJ.writeReg64 .rdx (BitVec.ofNat 64 bs.length + 1#64)).regs
      xmms := (rbJ.writeReg64 .rdx (BitVec.ofNat 64 bs.length + 1#64)).xmms
      rflags := (computeAdd .Q64 (BitVec.ofNat 64 bs.length) 1#64 false rbJ.rflags.df).2
      mxcsr := (rbJ.writeReg64 .rdx (BitVec.ofNat 64 bs.length + 1#64)).mxcsr
    }
    refine X86.Reaches.mono_pre ?_
      (epilogue5_unwind (atom := atom) (off := 0x67) (rb := rb67) (rbOrig := rb) (cap := cap)
        (R := ctx ∗ X86.retSlot rsp retAddr ∗ heapPost ∗
          X86.ptsToUninit dstAddr (bs.length + 1) ∗ Extra ∗ X86.ptsTo srcPtr dq (bs ++ [0#8]))
        hext hreal
        (by decide) (by decide +kernel) (by decide +kernel) (by omega) h264
        (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide)]; exact hJsp)
        (by rw [computeAdd_df, hJdf])
        (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide)]; exact hJrbp)
        (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide)]; exact hJr13)
        fun rbU hUsp hUdf _ hUrdi' hUrsi' hUrdx' _ _ _ hUrb hUbp hUr12 hUr13 hUr14 hUr15 => ?_)
    · sep_perm
    have hLen1 : BitVec.ofNat 64 bs.length + 1#64 = BitVec.ofNat 64 (bs ++ [0#8]).length := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hUrdi : rbU.readReg64 .rdi = dstAddr := by
      rw [hUrdi', readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hJrdi]
    have hUrsi : rbU.readReg64 .rsi = srcPtr := by
      rw [hUrsi', readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hJrsi]
    have hUrdx : rbU.readReg64 .rdx = BitVec.ofNat 64 (bs ++ [0#8]).length := by
      rw [hUrdx', readReg64_mk_flags, readReg64_writeReg64_eq, hLen1]
    rw [show 0x67 + 11 = 0x72 from rfl]
    refine X86.Reaches.mono_pre ?_
      (tail_jmp_rel32_any (atom := atom) (off := 0x72) (sym := "memmove") (weak := false)
        (calleeSpec := memmoveUninitSpec dstAddr srcPtr dq (bs ++ [0#8]) memmoveStack)
        (rb := rbU) (rbOrig := rb) (retAddr := retAddr) (cap := cap) (F := heapPost ∗ Extra)
        hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
        hdefMem rfl rfl rfl (by rw [hUsp]; exact hsp) (by rw [hUdf, hdf]) (by dsimp [memmoveUninitSpec]; omega) (hmem dstAddr)
        hUsp (fun rb' hp => ⟨by rw [hp.1, hUsp], by rw [hp.2.1, hUdf], fun loc hloc => by
          have hv := hp.2.2 loc hloc
          simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hloc
          rcases hloc with rfl | rfl | rfl | rfl | rfl | rfl
          · simp only [x86LocEnv] at hv ⊢; rw [hUrb] at hv; exact hv
          · simp only [x86LocEnv] at hv ⊢; rw [hUbp] at hv; exact hv
          · simp only [x86LocEnv] at hv ⊢; rw [hUr12] at hv; exact hv
          · simp only [x86LocEnv] at hv ⊢; rw [hUr13] at hv; exact hv
          · simp only [x86LocEnv] at hv ⊢; rw [hUr14] at hv; exact hv
          · simp only [x86LocEnv] at hv ⊢; rw [hUr15] at hv; exact hv⟩)
        fun pc' rb' => by
          unfold memmoveUninitSpec; dsimp only
          refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜readCallConvRets sysv6Cc rb' = [.int .w64 dstAddr]⌝ ∗ _)
            (X86.pure_sepConj_elim_left fun _ => ?_)
          refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜pc' = retAddr⌝ ∗ _)
            (X86.sepConj_mono_right _ (X86.Entails.trans ?_ (X86.sepExists_intro _ rb')))
          exact X86.Entails.trans (X86.Entails.trans (by sep_perm :
              _ ⊢ (Extra ∗ X86.ptsTo dstAddr .full (bs ++ [0#8])) ∗ _)
            (X86.sepConj_mono_left _ hPack)) (by sep_perm))
    unfold memmoveUninitSpec; dsimp only
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rbU ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (X86.ptsTo srcPtr dq (bs ++ [0#8]) ∗ X86.ptsToUninit dstAddr (bs.length + 1)) ∗ (heapPost ∗ Extra))
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_))))))
    refine X86.pure_sepConj_intro_left ?_ (by simp only [List.length_append, List.length_singleton]; sep_perm)
    simp [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, hUrdi, hUrsi, hUrdx]
  -- 0x08: cmpq $-9, %rdx; 0x0c: jae 0x77 (not taken)
  have h08 := step_cmp_reg64_imm (cfg := cfg) (pc := base + 0x08#64) (imm := 0xfffffffffffffff7#64)
    (bs := [0x48#8, 0x83#8, 0xfa#8, 0xf7#8]) (r := .rdx) (rb := rb0) (hext _) (by decide) (by decide) (by decide)
  dsimp only at h08; rw [show rb0.readReg64 .rdx = BitVec.ofNat 64 bs.length from by
    dsimp only [rb0]; rw [readReg64_writeReg64_ne _ (by decide), hrdx],
    show rb0.rflags.df = rb.rflags.df from rfl] at h08
  refine k_step_reg (atom := atom) (off := 0x08) hreal (by decide) (by decide +kernel) (by decide +kernel) h08 ?_
  rw [show 0x08 + ([0x48#8, 0x83#8, 0xfa#8, 0xf7#8] : List (BitVec 8)).length = 0x0c from rfl]
  refine k_jcc_f (atom := atom) (off := 0x0c) (bs := [0x73#8, 0x69#8]) (cc := .ae) (disp := 0x69#64)
    hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (evalCond_ae_sub64_neg9 bs.length hmaxLen rb.rflags.df) ?_
  dsimp only [List.length]; rw [show 0x0c + 2 = 0x0e from rfl]
  -- 0x0e: cmpq $0x16, %rdx
  refine k_cmp_ri64 (atom := atom) (off := 0x0e) (bs := [0x48#8, 0x83#8, 0xfa#8, 0x16#8])
    (r := .rdx) (imm := 22#64) (vr := BitVec.ofNat 64 bs.length)
    hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [readReg64_mk_flags]; dsimp only [rb0]; rw [readReg64_writeReg64_ne _ (by decide), hrdx]) ?_
  dsimp only [List.length]; rw [show 0x0e + 4 = 0x12 from rfl]
  by_cases hsso : bs.length ≤ 22
  · -- SSO path
    refine k_jcc_f (atom := atom) (off := 0x12) (bs := [0x77#8, 0x0b#8]) (cc := .a) (disp := 0x0b#64)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [computeSub_df]; exact evalCond_a_sub64_22_le bs.length hsso rb.rflags.df) ?_
    dsimp only [List.length]; rw [show 0x12 + 2 = 0x14 from rfl]
    refine k_lea_r32_sib1 (atom := atom) (off := 0x14) (bs := [0x8d#8, 0x04#8, 0x12#8])
      (dst := .rax) (baseR := .rdx) (idxR := .rdx) (disp := 0#64)
      (vb := BitVec.ofNat 64 bs.length) (vi := BitVec.ofNat 64 bs.length)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [readReg64_mk_flags, readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdx])
      (by rw [readReg64_mk_flags, readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdx]) ?_
    dsimp only [List.length]; rw [show 0x14 + 3 = 0x17 from rfl]
    have hSplitSso : X86.ptsToUninit strPtr 24 =
        X86.ptsToUninit (strPtr + 0#64) 1 ∗ X86.ptsToUninit (strPtr + 1#64) (bs.length + 1) ∗
        X86.ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) := by
      rw [BitVec.add_zero, ptsToUninit_split_24_1_k strPtr (k := bs.length + 1) (by omega),
        show 23 - (bs.length + 1) = 22 - bs.length by omega, show bs.length + 1 + 1 = bs.length + 2 by omega]
    rw [hSplitSso]
    let rb17 : X86Regs :=
      ({ rb0 with rflags := (computeSub .Q64 (BitVec.ofNat 64 bs.length) 22#64 false
        (computeSub .Q64 (BitVec.ofNat 64 bs.length) 0xfffffffffffffff7#64 false rb.rflags.df).2.df).2 }).writeReg64
        .rax (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 bs.length + BitVec.ofNat 64 bs.length + 0#64)))
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb17 ∗ X86.ptsToUninit (strPtr + 0#64) 1 ∗ _) ?_
    refine k_store_u8_uninit_r8 (atom := atom) (off := 0x17) (bs := [0x88#8, 0x07#8])
      (baseR := .rdi) (src := .al) (disp := 0#64) (vb := strPtr) (vs := BitVec.ofNat 8 (bs.length * 2))
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by dsimp only [rb17]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdi])
      (by dsimp only [rb17]; rw [show Reg64.rax = Reg8.al.toReg64 from rfl, readReg8_writeReg64_eq _ rfl]; exact leal_double_byte bs.length hsso) ?_
    dsimp only [List.length]; rw [show 0x17 + 2 = 0x19 from rfl, BitVec.add_zero]
    refine k_add_ri64 (atom := atom) (off := 0x19) (bs := [0x48#8, 0x83#8, 0xc7#8, 0x01#8])
      (r := .rdi) (imm := 1#64) (vr := strPtr)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by dsimp only [rb17]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdi]) ?_
    dsimp only [List.length]; rw [show 0x19 + 4 = 0x1d from rfl]
    refine k_jmp (atom := atom) (off := 0x1d) (target := 0x63) (bs := [0xeb#8, 0x44#8]) (disp := 0x44#64)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) ?_
    let rb1dS : X86Regs := { rb17.writeReg64 .rdi (strPtr + 1#64) with
      rflags := (computeAdd .Q64 strPtr 1#64 false rb17.rflags.df).2 }
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm)
        (X86.Entails.trans (X86.sepConj_mono_left _ (hHeapSso hsso)) (by sep_perm)))
      (hJoin rb1dS (strPtr + 1#64)
        (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          X86.ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length))
        (by dsimp only [rb1dS, rb17]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags]; exact readReg64_writeReg64_eq _ _ _)
        (by dsimp only [rb1dS]; rw [readReg64_mk_flags, readReg64_writeReg64_eq])
        (by dsimp only [rb1dS, rb17]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrsi])
        (by dsimp only [rb1dS, rb17]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdx])
        (by dsimp only [rb1dS, rb17]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide)])
        (by dsimp only [rb1dS, rb17]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide)])
        (by dsimp only [rb1dS, rb17]; simp [computeAdd_df, rflags_writeReg64, computeSub_df])
        (X86.Entails.trans (by sep_perm) (X86.Entails.trans (memmove_sso_to_string strPtr bs hsso) sso_to_string)))
  · -- Long path
    have hgt : 22 < bs.length := Nat.lt_of_not_ge hsso
    obtain ⟨hEven, h24, hLtCap, _⟩ := alignAllocSize_props hgt hmaxLen
    let allocSz := alignAllocSize bs.length
    refine k_jcc_t (atom := atom) (off := 0x12) (target := 0x1f) (bs := [0x77#8, 0x0b#8]) (cc := .a) (disp := 0x0b#64)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [computeSub_df]; exact evalCond_a_sub64_22_gt bs.length hgt hmaxLen rb.rflags.df) (by decide) ?_
    refine k_mov_rr (atom := atom) (off := 0x1f) (bs := [0x48#8, 0x89#8, 0xd0#8]) (dst := .rax) (src := .rdx)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) rfl ?_
    dsimp only [List.length]; rw [show 0x1f + 3 = 0x22 from rfl]
    refine k_align_alloc (atom := atom) (off := 0x22) (dst := .rbx)
      (bsMov := [0xbb#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8])
      (bsCmov := [0x48#8, 0x0f#8, 0x45#8, 0xd8#8]) (len := bs.length)
      (by decide) (by unfold STRING_MAX_LEN at hmaxLen; omega) hext hreal
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rw [readReg64_writeReg64_eq, readReg64_mk_flags, readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdx])
      fun rbA hArbx hApres hAdf => ?_
    dsimp only [List.length]; rw [show 0x22 + 12 + 5 + 4 = 0x37 from rfl]
    have hAreg : ∀ r, r ≠ .rax → r ≠ .rbx → rbA.readReg64 r = rb0.readReg64 r := by
      intro r hrA hrB; rw [hApres r hrA hrB, readReg64_writeReg64_ne _ hrA.symm, readReg64_mk_flags, readReg64_mk_flags]
    have hAdf' : rbA.rflags.df = rb.rflags.df := by
      rw [hAdf, rflags_writeReg64, computeSub_df, computeSub_df]
    refine k_mov_rr (atom := atom) (off := 0x37) (bs := [0x49#8, 0x89#8, 0xfc#8]) (dst := .r12) (src := .rdi) (vs := strPtr)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [hAreg .rdi (by decide) (by decide)]; dsimp only [rb0]; rw [readReg64_writeReg64_ne _ (by decide), hrdi]) ?_
    dsimp only [List.length]; rw [show 0x37 + 3 = 0x3a from rfl]
    refine k_mov_rr (atom := atom) (off := 0x3a) (bs := [0x48#8, 0x89#8, 0xdf#8]) (dst := .rdi) (src := .rbx) (vs := BitVec.ofNat 64 allocSz)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [readReg64_writeReg64_ne _ (by decide), hArbx]) ?_
    dsimp only [List.length]; rw [show 0x3a + 3 = 0x3d from rfl]
    refine k_mov_rr (atom := atom) (off := 0x3d) (bs := [0x49#8, 0x89#8, 0xd6#8]) (dst := .r14) (src := .rdx) (vs := BitVec.ofNat 64 bs.length)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hAreg .rdx (by decide) (by decide)]; dsimp only [rb0]; rw [readReg64_writeReg64_ne _ (by decide), hrdx]) ?_
    dsimp only [List.length]; rw [show 0x3d + 3 = 0x40 from rfl]
    refine k_mov_rr (atom := atom) (off := 0x40) (bs := [0x49#8, 0x89#8, 0xf7#8]) (dst := .r15) (src := .rsi) (vs := srcPtr)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hAreg .rsi (by decide) (by decide)]; dsimp only [rb0]; rw [readReg64_writeReg64_ne _ (by decide), hrsi]) ?_
    dsimp only [List.length]; rw [show 0x40 + 3 = 0x43 from rfl]
    let rb43 := (((rbA.writeReg64 .r12 strPtr).writeReg64 .rdi (BitVec.ofNat 64 allocSz)).writeReg64 .r14
      (BitVec.ofNat 64 bs.length)).writeReg64 .r15 srcPtr
    have h43sp : rb43.readReg64 .rsp = rsp - 40#64 := by
      dsimp only [rb43]; repeat rw [readReg64_writeReg64_ne _ (by decide)]
      rw [hAreg .rsp (by decide) (by decide)]; exact readReg64_writeReg64_eq _ _ _
    have h43rdi : rb43.readReg64 .rdi = BitVec.ofNat 64 allocSz := by
      dsimp only [rb43]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    -- 0x43: callq _Znwm
    refine X86.Reaches.mono_pre ?_
      (call_rel32_any (atom := atom) (off := 0x43) (sym := "_Znwm") (weak := false)
        (calleeSpec := cxxNewBlockSpec heapPre heapPost block allocSz newStack) (rb := rb43) (cap := cap - 40)
        (F := Frame5Saved rb rsp ∗ X86.retSlot rsp retAddr ∗
          X86.ptsToUninit strPtr 24 ∗ X86.ptsTo srcPtr dq (bs ++ [0#8]))
        hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
        hdefNew rfl rfl rfl (by rw [h43sp]; exact hAl) (by rw [h43sp]; exact hGe8)
        (by dsimp only [rb43]; simp [rflags_writeReg64, hAdf', hdf])
        (by dsimp [cxxNewBlockSpec]; omega) (hnew hgt)
        fun rbC hCsp' hCdf' hCrbx' hCrbp' hCr12' hCr13' hCr14' hCr15' => ?_)
    · unfold cxxNewBlockSpec; dsimp only; rw [h43sp]
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rb43 ∗ X86.stackBytes (rsp - 40#64) (cap - 40) ∗
            heapPre ∗ (Frame5Saved rb rsp ∗ X86.retSlot rsp retAddr ∗
              X86.ptsToUninit strPtr 24 ∗ X86.ptsTo srcPtr dq (bs ++ [0#8])))
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_)))))
      refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl
      simp [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, h43rdi]
    unfold cxxNewBlockSpec; dsimp only; rw [h43sp]
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (∃ₛ ptr, ⌜readCallConvRets sysv6Cc rbC = [.int .w64 ptr] ∧
          ptr ≠ 0#64 ∧ ptr.toNat + allocSz ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.ptsToUninit ptr allocSz ∗ block ptr allocSz ∗ heapPost) ∗ _) ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.reaches_exists_elim fun dataPtr => ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜readCallConvRets sysv6Cc rbC = [.int .w64 dataPtr] ∧
        dataPtr ≠ 0#64 ∧ dataPtr.toNat + allocSz ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗ _)
      (X86.reaches_pure_elim fun ⟨hRet, hnn, hva⟩ => ?_)
    have hCrax : rbC.readReg64 .rax = dataPtr := by
      simp only [readCallConvRets, sysv6Cc, mkX86Cc] at hRet
      injection hRet with h1; injection h1
    have hCsp : rbC.readReg64 .rsp = rsp - 40#64 := by rw [hCsp', h43sp]
    have hCdf : rbC.rflags.df = rb.rflags.df := by rw [hCdf', hdf]
    have hCrbx : rbC.readReg64 .rbx = BitVec.ofNat 64 allocSz := by
      rw [hCrbx']; dsimp only [rb43]; repeat rw [readReg64_writeReg64_ne _ (by decide)]
      exact hArbx
    have hCr12 : rbC.readReg64 .r12 = strPtr := by
      rw [hCr12']; dsimp only [rb43]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    have hCr14 : rbC.readReg64 .r14 = BitVec.ofNat 64 bs.length := by
      rw [hCr14']; dsimp only [rb43]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    have hCr15 : rbC.readReg64 .r15 = srcPtr := by
      rw [hCr15']; dsimp only [rb43]; exact readReg64_writeReg64_eq _ _ _
    have hCrbp : rbC.readReg64 .rbp = rb.readReg64 .rbp := by
      rw [hCrbp']; dsimp only [rb43]; repeat rw [readReg64_writeReg64_ne _ (by decide)]
      rw [hAreg .rbp (by decide) (by decide)]; dsimp only [rb0]; rw [readReg64_writeReg64_ne _ (by decide)]
    have hCr13 : rbC.readReg64 .r13 = rb.readReg64 .r13 := by
      rw [hCr13']; dsimp only [rb43]; repeat rw [readReg64_writeReg64_ne _ (by decide)]
      rw [hAreg .r13 (by decide) (by decide)]; dsimp only [rb0]; rw [readReg64_writeReg64_ne _ (by decide)]
    rw [show 0x43 + 5 = 0x48 from rfl]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rbC ∗ _) ?_
    refine k_mov_rr (atom := atom) (off := 0x48) (bs := [0x4c#8, 0x89#8, 0xfe#8]) (dst := .rsi) (src := .r15)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) rfl ?_
    dsimp only [List.length]; rw [show 0x48 + 3 = 0x4b from rfl]
    refine k_mov_rr (atom := atom) (off := 0x4b) (bs := [0x4c#8, 0x89#8, 0xf2#8]) (dst := .rdx) (src := .r14)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) rfl ?_
    dsimp only [List.length]; rw [show 0x4b + 3 = 0x4e from rfl]
    refine k_or_ri64 (atom := atom) (off := 0x4e) (bs := [0x48#8, 0x83#8, 0xcb#8, 0x01#8])
      (dst := .rbx) (imm := 1#64) (vd := BitVec.ofNat 64 allocSz)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hCrbx])
      fun rbO hOregs hOdf => ?_
    dsimp only [List.length]; rw [show 0x4e + 4 = 0x52 from rfl]
    have hOr12 : rbO.readReg64 .r12 = strPtr := by
      rw [X86Regs.readReg64, hOregs]; repeat rw [readReg64_writeReg64_ne _ (by decide)]
      exact hCr12
    have hOrbx : rbO.readReg64 .rbx = BitVec.ofNat 64 allocSz ||| 1#64 := by
      rw [X86Regs.readReg64, hOregs]; exact readReg64_writeReg64_eq _ _ _
    have hOr14 : rbO.readReg64 .r14 = BitVec.ofNat 64 bs.length := by
      rw [X86Regs.readReg64, hOregs]; repeat rw [readReg64_writeReg64_ne _ (by decide)]
      exact hCr14
    have hOrax : rbO.readReg64 .rax = dataPtr := by
      rw [X86Regs.readReg64, hOregs]; repeat rw [readReg64_writeReg64_ne _ (by decide)]
      exact hCrax
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToUninit strPtr 24 ∗ X86.ptsToUninit dataPtr allocSz) ∗ _)
        (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (by
          rw [ptsToUninit_split_24_u64x3 strPtr,
            show allocSz = (bs.length + 1) + (allocSz - (bs.length + 1)) by omega,
            X86.ptsToUninit_add (by omega)]))) (by sep_perm :
          _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rbO ∗ X86.ptsToUninit (strPtr + 0#64) 8 ∗ _))) ?_
    refine k_store_u64_uninit (atom := atom) (off := 0x52) (bs := [0x49#8, 0x89#8, 0x1c#8, 0x24#8])
      (baseR := .r12) (src := .rbx) (disp := 0#64) (vb := strPtr) (vs := BitVec.ofNat 64 allocSz ||| 1#64)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      hOr12 hOrbx ?_
    dsimp only [List.length]; rw [show 0x52 + 4 = 0x56 from rfl, BitVec.add_zero]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rbO ∗ X86.ptsToUninit (strPtr + 8#64) 8 ∗ _) ?_
    refine k_store_u64_uninit (atom := atom) (off := 0x56) (bs := [0x4d#8, 0x89#8, 0x74#8, 0x24#8, 0x08#8])
      (baseR := .r12) (src := .r14) (disp := 8#64) (vb := strPtr) (vs := BitVec.ofNat 64 bs.length)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      hOr12 hOr14 ?_
    dsimp only [List.length]; rw [show 0x56 + 5 = 0x5b from rfl]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rbO ∗ X86.ptsToUninit (strPtr + 16#64) 8 ∗ _) ?_
    refine k_store_u64_uninit (atom := atom) (off := 0x5b) (bs := [0x49#8, 0x89#8, 0x44#8, 0x24#8, 0x10#8])
      (baseR := .r12) (src := .rax) (disp := 16#64) (vb := strPtr) (vs := dataPtr)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      hOr12 hOrax ?_
    dsimp only [List.length]; rw [show 0x5b + 5 = 0x60 from rfl]
    refine k_mov_rr (atom := atom) (off := 0x60) (bs := [0x48#8, 0x89#8, 0xc7#8]) (dst := .rdi) (src := .rax) (vs := dataPtr)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hOrax ?_
    dsimp only [List.length]; rw [show 0x60 + 3 = 0x63 from rfl]
    refine X86.Reaches.mono_pre (by sep_perm)
      (hJoin (rbO.writeReg64 .rdi dataPtr) dataPtr
        (X86.ptsToU64 strPtr .full (BitVec.ofNat 64 allocSz ||| 1#64) ∗
          X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          X86.ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          X86.ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (allocSz - (bs.length + 1)) ∗
          block dataPtr allocSz)
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hOregs,
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hCsp)
        (readReg64_writeReg64_eq _ _ _)
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hOregs,
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq, hCr15])
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hOregs,
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq, readReg64_writeReg64_ne _ (by decide), hCr14])
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hOregs,
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hCrbp)
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hOregs,
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hCr13)
        (by rw [rflags_writeReg64, hOdf, rflags_writeReg64, rflags_writeReg64, hCdf])
        (X86.Entails.trans (by sep_perm) (long_to_string hEven h24 hLtCap hnn hva)))

/-! ## 4. Copy Constructors (`basic_string(const basic_string&)` & with allocator) -/

private theorem copy_ctor_common_fnSpecAt {cfg : RunCfg} {atom : CodeAtom}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (heapPre heapPost : X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (dstPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (initStack : Nat)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hNo0 : sliceHasNoReloc atom.relocs 0 28 = true)
    (hNoTail : sliceHasNoReloc atom.relocs 28 1 = true)
    (hBs : (atom.bytes.drop 0).take 29 =
      [0xf6#8, 0x06#8, 0x01#8, 0x75#8, 0x0f#8, 0x48#8, 0x8b#8, 0x46#8, 0x10#8,
       0x48#8, 0x89#8, 0x47#8, 0x10#8, 0x0f#8, 0x10#8, 0x06#8, 0x0f#8, 0x11#8, 0x07#8, 0xc3#8,
       0x48#8, 0x8b#8, 0x56#8, 0x08#8, 0x48#8, 0x8b#8, 0x76#8, 0x10#8, 0xe9#8])
    (hLen : 33 ≤ atom.bytes.length)
    (hRel : { offset := 29, kind := .plt32, target := .sym "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" true, addend := -4 } ∈ atom.relocs)
    (hNotTls : notTlsPaired atom.relocs { offset := 29, kind := .plt32, target := .sym "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" true, addend := -4 })
    (hdef : pl.isUndefWeakTarget (.sym "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" true) = false)
    (hHeapSso : bs.length ≤ 22 → heapPre ⊢ heapPost)
    (hinit : ∀ dataPtr : BitVec 64,
      FnSpecAt cfg (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm") ctx
        (libcxxStringInitCopyCtorExternalSpec heapPre heapPost block dstPtr dataPtr dq bs initStack)) :
    FnSpecAt cfg (pl.atomAddr atom.id) ctx
      (libcxxStringCopyCtorRoSpec heapPre heapPost block dstPtr srcPtr dq bs initStack) := by
  let base := pl.atomAddr atom.id
  intro rb retAddr cap hsp hdf hcap
  dsimp only [libcxxStringCopyCtorRoSpec] at hcap ⊢
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have hdup : ctx ⊢ (CodeAtomLoaded atom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  refine X86.Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜(readCallConvArgs sysv6Cc rb).take 2 =
        [.int .w64 dstPtr, .int .w64 srcPtr] ∧ bs.length ≤ STRING_MAX_LEN⌝ ∗ _)
    (X86.reaches_pure_elim fun ⟨hargs, hmaxLen⟩ => ?_)
  obtain ⟨hrdi, hrsi⟩ := args_take2_regs hargs
  have hSubBs : ∀ (off len : Nat) (sub : List (BitVec 8)),
      off + len ≤ 29 → ((atom.bytes.drop 0).take 29 |>.drop off).take len = sub →
      (atom.bytes.drop off).take len = sub := fun off len sub hle h => by
    have h1 : ((atom.bytes.drop 0).take 29 |>.drop off).take len = (atom.bytes.drop off).take len := by
      rw [List.drop_take, List.drop_drop, Nat.zero_add, List.take_take, Nat.min_eq_left (by omega)]
    rw [← h1]; exact h
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ LibcxxStringCopyRoAt srcPtr dq bs ∗ _) ?_
  unfold LibcxxStringCopyRoAt; rw [X86.sepOr_sepConj_left]; refine X86.Reaches.or_left ?_ ?_
  · -- SSO case
    rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun slack => ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜slack.length = 22 - bs.length⌝ ∗ _)
      (X86.reaches_pure_elim fun hslack => ?_)
    unfold LibcxxStringSsoRoAt
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜bs.length ≤ 22⌝ ∗ _)
      (X86.reaches_pure_elim fun hlen => ?_)
    let rawBs := BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slack)
    have hraw24 : rawBs.length = 24 := sso24_len_eq bs slack hlen hslack
    have h00 := step_test_mem8_imm (cfg := cfg) (pc := base) (disp := 0#64) (imm := 1#64)
      (bs := [0xf6#8, 0x06#8, 0x01#8]) (base := .rsi) (q := dq) (b := BitVec.ofNat 8 (bs.length * 2)) (rb := rb)
      (hext _) (by decide) (by decide) (by decide)
    dsimp only at h00; rw [hrsi, BitVec.add_zero] at h00
    have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0xf6#8, 0x06#8, 0x01#8] := by
      simpa [BitVec.add_zero] using codeAt_atom_noReloc_eq hreal (sliceHasNoReloc_sub hNo0 (by omega) (by omega))
        (by omega) (hSubBs 0 3 _ (by omega) (by rw [hBs]; rfl))
    refine step_bind hc00 h00 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xf6#8, 0x06#8, 0x01#8] : List (BitVec 8)).length = 3#64 from rfl]
    refine reaches_step_agree_mem_elim fun rb1 hag1 => ?_
    have ⟨hregs1, _, _, hdf1, hzf1, _, _, _⟩ := agreeExcept_af_all hag1
    have hjne : evalCond .ne rb1.rflags = false := by
      rw [evalCond, hzf1]
      have h := evalCond_ne_logic8_imm1 (BitVec.ofNat 8 (bs.length * 2)) rb.rflags.df
      simp only [evalCond] at h; rw [show (1#64 &&& 255#64) = 1#64 from rfl, h, sso_tag_byte_lsb]; decide
    refine k_jcc_f (atom := atom) (off := 3) (bs := [0x75#8, 0x0f#8]) (cc := .ne) (disp := 0x0f#64)
      hext hreal (sliceHasNoReloc_sub hNo0 (by omega) (by dsimp [List.length]; omega))
      (by dsimp [List.length]; omega) (hSubBs 3 2 _ (by omega) (by rw [hBs]; rfl)) (by decide) (by decide) (by decide) hjne ?_
    dsimp only [List.length]; rw [show 3 + 2 = 5 from rfl]
    have hSrcPack : (X86.ptsToU8 srcPtr dq (BitVec.ofNat 8 (bs.length * 2)) ∗
        X86.ptsTo (srcPtr + 1#64) dq bs ∗
        X86.ptsToU8 (srcPtr + BitVec.ofNat 64 (bs.length + 1)) dq 0#8 ∗
        X86.ptsTo (srcPtr + BitVec.ofNat 64 (bs.length + 2)) dq slack) =
        X86.ptsToU128 srcPtr dq (bytesToU128 (rawBs.take 16)) ∗
        X86.ptsToU64 (srcPtr + 16#64) dq (bytesToU64 (rawBs.drop 16)) := by
      rw [sso24_assemble srcPtr dq bs slack hlen hslack, ptsTo24_split_16_8 srcPtr dq rawBs hraw24]
    refine X86.Reaches.mono_pre
      (X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsToU8 srcPtr dq (BitVec.ofNat 8 (bs.length * 2)) ∗
            X86.ptsTo (srcPtr + 1#64) dq bs ∗
            X86.ptsToU8 (srcPtr + BitVec.ofNat 64 (bs.length + 1)) dq 0#8 ∗
            X86.ptsTo (srcPtr + BitVec.ofNat 64 (bs.length + 2)) dq slack) ∗
            X86.ptsToUninit dstPtr 24) ∗
            (X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
              X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
              heapPre))
        (X86.sepConj_mono_left _ (X86.Entails.of_eq (by rw [hSrcPack, ptsToUninit_split_24_16_8 dstPtr])))) ?_
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
          X86.ptsToU64 (srcPtr + 16#64) dq (bytesToU64 (rawBs.drop 16)) ∗
          (X86.ptsToU128 srcPtr dq (bytesToU128 (rawBs.take 16)) ∗
            X86.ptsToUninit dstPtr 16 ∗ X86.ptsToUninit (dstPtr + 16#64) 8 ∗
            X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗ heapPre)) ?_
    refine k_mov_rm64 (atom := atom) (off := 5) (bs := [0x48#8, 0x8b#8, 0x46#8, 0x10#8])
      (dst := .rax) (baseR := .rsi) (vb := srcPtr) (disp := 16#64) (q := dq) (v := bytesToU64 (rawBs.drop 16))
      hext hreal (sliceHasNoReloc_sub hNo0 (by omega) (by dsimp [List.length]; omega))
      (by dsimp [List.length]; omega) (hSubBs 5 4 _ (by omega) (by rw [hBs]; rfl)) (by decide) (by decide) (by decide)
      (by rw [X86Regs.readReg64, hregs1]; exact hrsi) ?_
    dsimp only [List.length]; rw [show 5 + 4 = 9 from rfl]
    let rb09 := rb1.writeReg64 .rax (bytesToU64 (rawBs.drop 16))
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb09 ∗ X86.ptsToUninit (dstPtr + 16#64) 8 ∗ _) ?_
    refine k_store_u64_uninit (atom := atom) (off := 9) (bs := [0x48#8, 0x89#8, 0x47#8, 0x10#8])
      (baseR := .rdi) (src := .rax) (disp := 16#64) (vb := dstPtr) (vs := bytesToU64 (rawBs.drop 16))
      hext hreal (sliceHasNoReloc_sub hNo0 (by omega) (by dsimp [List.length]; omega))
      (by dsimp [List.length]; omega) (hSubBs 9 4 _ (by omega) (by rw [hBs]; rfl)) (by decide) (by decide) (by decide)
      (by dsimp only [rb09]; rw [readReg64_writeReg64_ne _ (by decide), X86Regs.readReg64, hregs1]; exact hrdi)
      (readReg64_writeReg64_eq _ _ _) ?_
    dsimp only [List.length]; rw [show 9 + 4 = 13 from rfl]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb09 ∗ X86.ptsToU128 (srcPtr + 0#64) dq (bytesToU128 (rawBs.take 16)) ∗ _) ?_
    refine k_movups_load (atom := atom) (off := 13) (bs := [0x0f#8, 0x10#8, 0x06#8])
      (dst := .xmm0) (baseR := .rsi) (disp := 0#64) (vb := srcPtr) (q := dq) (v := bytesToU128 (rawBs.take 16))
      hext hreal (sliceHasNoReloc_sub hNo0 (by omega) (by dsimp [List.length]; omega))
      (by dsimp [List.length]; omega) (hSubBs 13 3 _ (by omega) (by rw [hBs]; rfl)) (by decide) (by decide) (by decide)
      (by dsimp only [rb09]; rw [readReg64_writeReg64_ne _ (by decide), X86Regs.readReg64, hregs1]; exact hrsi) ?_
    dsimp only [List.length]; rw [show 13 + 3 = 16 from rfl, BitVec.add_zero]
    let rb10 := rb09.writeXmm .xmm0 (bytesToU128 (rawBs.take 16))
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb10 ∗ X86.ptsToUninit (dstPtr + 0#64) 16 ∗ _) ?_
    refine k_movups_store_uninit (atom := atom) (off := 16) (bs := [0x0f#8, 0x11#8, 0x07#8])
      (baseR := .rdi) (src := .xmm0) (disp := 0#64) (vb := dstPtr) (v := bytesToU128 (rawBs.take 16))
      hext hreal (sliceHasNoReloc_sub hNo0 (by omega) (by dsimp [List.length]; omega))
      (by dsimp [List.length]; omega) (hSubBs 16 3 _ (by omega) (by rw [hBs]; rfl)) (by decide) (by decide) (by decide)
      (by change rb09.readReg64 .rdi = dstPtr
          dsimp only [rb09]; rw [readReg64_writeReg64_ne _ (by decide), X86Regs.readReg64, hregs1]; exact hrdi)
      (by rfl) ?_
    dsimp only [List.length]; rw [show 16 + 3 = 19 from rfl, BitVec.add_zero]
    have hDstPack : (X86.ptsToU128 dstPtr .full (bytesToU128 (rawBs.take 16)) ∗
        X86.ptsToU64 (dstPtr + 16#64) .full (bytesToU64 (rawBs.drop 16))) ⊢
        |==> LibcxxStringAt block dstPtr bs := by
      rw [← ptsTo24_split_16_8 dstPtr .full rawBs hraw24, ← sso24_assemble dstPtr .full bs slack hlen hslack]
      refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo (dstPtr + BitVec.ofNat 64 (bs.length + 2)) .full slack ∗ _)
        (X86.Entails.trans (X86.sepConj_mono_left _ (X86.ptsTo_to_uninit (dstPtr + BitVec.ofNat 64 (bs.length + 2)) slack))
          (X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)))
      rw [hslack]
      refine X86.Entails.trans ?_ sso_to_string
      unfold LibcxxStringSsoAt
      exact X86.Entails.trans (by sep_perm) (X86.pure_sepConj_intro_left hlen (by sep_perm))
    refine X86.reaches_bupd (X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToU128 dstPtr .full (bytesToU128 (rawBs.take 16)) ∗
          X86.ptsToU64 (dstPtr + 16#64) .full (bytesToU64 (rawBs.drop 16))) ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ hDstPack) (X86.bupd_frame_r _ _))) ?_
    have hc13 := codeAt_atom_noReloc_eq hreal (sliceHasNoReloc_sub hNo0 (by omega) (by omega))
      (by omega) (hSubBs 19 1 [0xc3#8] (by omega) (by rw [hBs]; rfl))
    have hrb10reg : ∀ r, r ≠ .rax → rb10.readReg64 r = rb.readReg64 r := by
      intro r hr; change rb09.readReg64 r = rb.readReg64 r
      dsimp only [rb09]; rw [readReg64_writeReg64_ne _ hr.symm, X86Regs.readReg64, hregs1]; rfl
    refine finish_ret_step (C := X86.codeAt base slice)
      (PostRes := heapPost ∗ LibcxxStringAt block dstPtr bs ∗ LibcxxStringCopyRoAt srcPtr dq bs)
      (hext _) hc13 (hrb10reg .rsp (by decide))
      (sysvPreserved_ret (by change rb1.rflags.df = rb.rflags.df; simpa [computeLogicFlags] using hdf1)
        (hrb10reg .rbx (by decide)) (hrb10reg .rbp (by decide)) (hrb10reg .r12 (by decide))
        (hrb10reg .r13 (by decide)) (hrb10reg .r14 (by decide)) (hrb10reg .r15 (by decide)))
      ?_ X86.Entails.rfl
    have hSrcRo : (X86.ptsToU128 srcPtr dq (bytesToU128 (rawBs.take 16)) ∗
        X86.ptsToU64 (srcPtr + 16#64) dq (bytesToU64 (rawBs.drop 16))) ⊢
        LibcxxStringCopyRoAt srcPtr dq bs := by
      rw [← hSrcPack]
      refine X86.Entails.trans ?_ (X86.sepOr_intro_left _ _)
      refine X86.Entails.trans ?_ (X86.sepExists_intro _ slack)
      refine X86.pure_sepConj_intro_left hslack ?_
      unfold LibcxxStringSsoRoAt
      exact X86.Entails.trans (by sep_perm)
        (X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left hlen X86.Entails.rfl))
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.codeAt base slice ∗ (X86.codeAt base slice ∗ X86.codeAt base slice ∗ X86.codeAt base slice)) ∗
          (X86.ptsToU128 srcPtr dq (bytesToU128 (rawBs.take 16)) ∗
            X86.ptsToU64 (srcPtr + 16#64) dq (bytesToU64 (rawBs.drop 16))) ∗
          (heapPre ∗
            (X86.regsOwn rb10 ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
              X86.stackBytes (rb.readReg64 .rsp) cap ∗ LibcxxStringAt block dstPtr bs)))
      (X86.Entails.trans (X86.sepConj_mono
          (X86.sepConj_elim_left (X86.codeAt base slice)
            (X86.codeAt base slice ∗ X86.codeAt base slice ∗ X86.codeAt base slice))
          (X86.sepConj_mono hSrcRo (X86.sepConj_mono_left _ (hHeapSso hlen))))
        (by sep_perm))
  · -- Long case
    rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun capL => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.reaches_exists_elim fun dataPtr => ?_
    unfold LibcxxStringLongRoAt
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜capL % 2 = 0 ∧ 24 ≤ capL ∧ bs.length < capL ∧
        dataPtr ≠ 0#64 ∧ dataPtr.toNat + capL ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗ _)
      (X86.reaches_pure_elim fun ⟨hEven, h24, hLt, hnn, hva⟩ => ?_)
    have h00 := step_test_mem8_imm (cfg := cfg) (pc := base) (disp := 0#64) (imm := 1#64)
      (bs := [0xf6#8, 0x06#8, 0x01#8]) (base := .rsi) (q := dq)
      (b := (BitVec.ofNat 64 capL ||| 1#64).truncate 8) (rb := rb) (hext _) (by decide) (by decide) (by decide)
    dsimp only at h00; rw [hrsi, BitVec.add_zero] at h00
    have hc00 : X86.codeAt base slice ⊢ X86.codeAt base [0xf6#8, 0x06#8, 0x01#8] := by
      simpa [BitVec.add_zero] using codeAt_atom_noReloc_eq hreal (sliceHasNoReloc_sub hNo0 (by omega) (by omega))
        (by omega) (hSubBs 0 3 _ (by omega) (by rw [hBs]; rfl))
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
        _ ⊢ X86.ptsToU64 srcPtr dq (BitVec.ofNat 64 capL ||| 1#64) ∗ _)
        (X86.sepConj_mono_left _ (X86.Entails.of_eq (ptsToU64_split_byte0 srcPtr dq _)))) ?_
    refine step_bind hc00 h00 (by sep_perm) ?_
    rw [show BitVec.ofNat 64 ([0xf6#8, 0x06#8, 0x01#8] : List (BitVec 8)).length = 3#64 from rfl]
    refine reaches_step_agree_mem_elim fun rb1 hag1 => ?_
    have ⟨hregs1, _, _, hdf1, hzf1, _, _, _⟩ := agreeExcept_af_all hag1
    have hjne : evalCond .ne rb1.rflags = true := by
      rw [evalCond, hzf1]
      have h := evalCond_ne_logic8_imm1 ((BitVec.ofNat 64 capL ||| 1#64).truncate 8) rb.rflags.df
      simp only [evalCond] at h
      have hlsb : ((BitVec.ofNat 64 capL ||| 1#64).truncate 8 &&& 1#8) = 1#8 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        cases i with
        | zero => simp [BitVec.truncate]
        | succ k => simp [BitVec.getLsbD_and]
      rw [show (1#64 &&& 255#64) = 1#64 from rfl, h, hlsb]; decide
    refine k_jcc_t (atom := atom) (off := 3) (target := 0x14) (bs := [0x75#8, 0x0f#8]) (cc := .ne) (disp := 0x0f#64)
      hext hreal (sliceHasNoReloc_sub hNo0 (by omega) (by dsimp [List.length]; omega))
      (by dsimp [List.length]; omega) (hSubBs 3 2 _ (by omega) (by rw [hBs]; rfl)) (by decide) (by decide) (by decide) hjne (by decide) ?_
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToU8 srcPtr dq ((BitVec.ofNat 64 capL ||| 1#64).truncate 8) ∗
          X86.ptsTo (srcPtr + 1#64) dq (AsmCore.leBytes64 (BitVec.ofNat 64 capL ||| 1#64)).tail) ∗
          (X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
            X86.ptsToU64 (srcPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
            X86.ptsToU64 (srcPtr + 16#64) dq dataPtr ∗
            X86.ptsTo dataPtr dq (bs ++ [0#8]) ∗
            ctx ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            heapPre ∗ X86.ptsToUninit dstPtr 24))
        (X86.sepConj_mono_left _ (X86.Entails.of_eq (ptsToU64_split_byte0 srcPtr dq _).symm))) ?_
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb1 ∗
          X86.ptsToU64 (srcPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
          (X86.ptsToU64 srcPtr dq (BitVec.ofNat 64 capL ||| 1#64) ∗
            X86.ptsToU64 (srcPtr + 16#64) dq dataPtr ∗ X86.ptsTo dataPtr dq (bs ++ [0#8]) ∗
            ctx ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            heapPre ∗ X86.ptsToUninit dstPtr 24)) ?_
    refine k_mov_rm64 (atom := atom) (off := 0x14) (bs := [0x48#8, 0x8b#8, 0x56#8, 0x08#8])
      (dst := .rdx) (baseR := .rsi) (vb := srcPtr) (disp := 8#64) (q := dq) (v := BitVec.ofNat 64 bs.length)
      hext hreal (sliceHasNoReloc_sub hNo0 (by omega) (by dsimp [List.length]; omega))
      (by dsimp [List.length]; omega) (hSubBs 0x14 4 _ (by omega) (by rw [hBs]; rfl)) (by decide) (by decide) (by decide)
      (by rw [X86Regs.readReg64, hregs1]; exact hrsi) ?_
    dsimp only [List.length]; rw [show 0x14 + 4 = 0x18 from rfl]
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ X86.codeAt base slice ∗ X86.regsOwn (rb1.writeReg64 .rdx (BitVec.ofNat 64 bs.length)) ∗
          X86.ptsToU64 (srcPtr + 16#64) dq dataPtr ∗
          (X86.ptsToU64 srcPtr dq (BitVec.ofNat 64 capL ||| 1#64) ∗
            X86.ptsToU64 (srcPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗ X86.ptsTo dataPtr dq (bs ++ [0#8]) ∗
            ctx ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
            heapPre ∗ X86.ptsToUninit dstPtr 24)) ?_
    refine k_mov_rm64 (atom := atom) (off := 0x18) (bs := [0x48#8, 0x8b#8, 0x76#8, 0x10#8])
      (dst := .rsi) (baseR := .rsi) (vb := srcPtr) (disp := 16#64) (q := dq) (v := dataPtr)
      hext hreal (sliceHasNoReloc_sub hNo0 (by omega) (by dsimp [List.length]; omega))
      (by dsimp [List.length]; omega) (hSubBs 0x18 4 _ (by omega) (by rw [hBs]; rfl)) (by decide) (by decide) (by decide)
      (by rw [readReg64_writeReg64_ne _ (by decide), X86Regs.readReg64, hregs1]; exact hrsi) ?_
    dsimp only [List.length]; rw [show 0x18 + 4 = 0x1c from rfl]
    let rb1c := (rb1.writeReg64 .rdx (BitVec.ofNat 64 bs.length)).writeReg64 .rsi dataPtr
    have h1csp : rb1c.readReg64 .rsp = rb.readReg64 .rsp := by
      dsimp only [rb1c]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), X86Regs.readReg64, hregs1]; rfl
    refine X86.Reaches.mono_pre ?_
      (tail_jmp_rel32_any (atom := atom) (off := 0x1c)
        (sym := "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm")
        (weak := true)
        (calleeSpec := libcxxStringInitCopyCtorExternalSpec heapPre heapPost block dstPtr dataPtr dq bs initStack)
        (rb := rb1c) (rbOrig := rb) (retAddr := retAddr) (cap := cap)
        (F := X86.ptsToU64 srcPtr dq (BitVec.ofNat 64 capL ||| 1#64) ∗
          X86.ptsToU64 (srcPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
          X86.ptsToU64 (srcPtr + 16#64) dq dataPtr)
        hext hreal hNoTail (hSubBs 0x1c 1 [0xe9#8] (by omega) (by rw [hBs]; rfl)) hLen
        hRel hNotTls hdef rfl rfl rfl
        (by rw [h1csp]; exact hsp)
        (by dsimp only [rb1c]; rw [rflags_writeReg64, rflags_writeReg64, hdf1]; simpa [computeLogicFlags] using hdf)
        (by dsimp [libcxxStringInitCopyCtorExternalSpec]; exact hcap) (hinit dataPtr) h1csp
        (fun rb' hp => ⟨by rw [hp.1, h1csp], by simpa [rb1c, rflags_writeReg64, hdf1, computeLogicFlags] using hp.2.1,
          fun loc hloc => by
            have hv := hp.2.2 loc hloc
            simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hloc
            rcases hloc with rfl | rfl | rfl | rfl | rfl | rfl <;>
              (dsimp only [x86LocEnv, rb1c] at hv ⊢
               rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)] at hv
               simp only [X86Regs.readReg64] at hv ⊢; rw [hregs1] at hv; exact hv)⟩)
        fun pc' rb' => by
          unfold libcxxStringInitCopyCtorExternalSpec; dsimp only
          have hLongRo : (X86.ptsToU64 srcPtr dq (BitVec.ofNat 64 capL ||| 1#64) ∗
              X86.ptsToU64 (srcPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
              X86.ptsToU64 (srcPtr + 16#64) dq dataPtr ∗ X86.ptsTo dataPtr dq (bs ++ [0#8])) ⊢
              LibcxxStringCopyRoAt srcPtr dq bs := by
            refine X86.Entails.trans ?_ (X86.sepOr_intro_right _ _)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ capL)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ dataPtr)
            unfold LibcxxStringLongRoAt
            exact X86.pure_sepConj_intro_left ⟨hEven, h24, hLt, hnn, hva⟩ (by sep_perm)
          unfold LibcxxStringCopyRoAt LibcxxStringLongRoAt at hLongRo
          refine X86.Entails.trans (by sep_perm :
              _ ⊢ ⌜pc' = retAddr⌝ ∗
                ((X86.ptsToU64 srcPtr dq (BitVec.ofNat 64 capL ||| 1#64) ∗
                  X86.ptsToU64 (srcPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
                  X86.ptsToU64 (srcPtr + 16#64) dq dataPtr ∗ X86.ptsTo dataPtr dq (bs ++ [0#8])) ∗
                (⌜SysvPreserved sysv6Cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
                  X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
                  heapPost ∗ LibcxxStringAt block dstPtr bs)))
            (X86.sepConj_mono_right _ (X86.Entails.trans
              (X86.Entails.trans (X86.sepConj_mono_left _ hLongRo) (by sep_perm))
              (X86.sepExists_intro _ rb'))))
    unfold libcxxStringInitCopyCtorExternalSpec; dsimp only
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rb1c ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (heapPre ∗ X86.ptsToUninit dstPtr 24 ∗ X86.ptsTo dataPtr dq (bs ++ [0#8])) ∗
          (X86.ptsToU64 srcPtr dq (BitVec.ofNat 64 capL ||| 1#64) ∗
            X86.ptsToU64 (srcPtr + 8#64) dq (BitVec.ofNat 64 bs.length) ∗
            X86.ptsToU64 (srcPtr + 16#64) dq dataPtr))
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_))))))
    refine X86.pure_sepConj_intro_left ⟨?_, hmaxLen⟩ (by sep_perm)
    have h1crdi : rb1c.readReg64 .rdi = dstPtr := by
      dsimp only [rb1c]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), X86Regs.readReg64, hregs1]; exact hrdi
    have h1crsi : rb1c.readReg64 .rsi = dataPtr := by dsimp only [rb1c]; exact readReg64_writeReg64_eq _ _ _
    have h1crdx : rb1c.readReg64 .rdx = BitVec.ofNat 64 bs.length := by
      dsimp only [rb1c]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    simp [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, h1crdi, h1crsi, h1crdx]

public theorem libcxx_string_copy_ctor_ro_fnSpecAt {cfg : RunCfg}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (heapPre heapPost : X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (dstPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (initStack : Nat)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s46Atom pl)
    (hdef : pl.isUndefWeakTarget (.sym "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" true) = false)
    (hHeapSso : bs.length ≤ 22 → heapPre ⊢ heapPost)
    (hinit : ∀ dataPtr : BitVec 64,
      FnSpecAt cfg (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm") ctx
        (libcxxStringInitCopyCtorExternalSpec heapPre heapPost block dstPtr dataPtr dq bs initStack)) :
    FnSpecAt cfg (pl.atomAddr string_std_1_basic_string_basic_string_s46Atom.id) ctx
      (libcxxStringCopyCtorRoSpec heapPre heapPost block dstPtr srcPtr dq bs initStack) :=
  copy_ctor_common_fnSpecAt heapPre heapPost block dstPtr srcPtr dq bs initStack hprog hcode
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hdef hHeapSso hinit

public theorem libcxx_string_copy_ctor_alloc_ro_fnSpecAt {cfg : RunCfg}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (heapPre heapPost : X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (dstPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (initStack : Nat)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_string_s48Atom pl)
    (hdef : pl.isUndefWeakTarget (.sym "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm" true) = false)
    (hHeapSso : bs.length ≤ 22 → heapPre ⊢ heapPost)
    (hinit : ∀ dataPtr : BitVec 64,
      FnSpecAt cfg (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm") ctx
        (libcxxStringInitCopyCtorExternalSpec heapPre heapPost block dstPtr dataPtr dq bs initStack)) :
    FnSpecAt cfg (pl.atomAddr string_std_1_basic_string_basic_string_s48Atom.id) ctx
      (libcxxStringCopyCtorRoSpec heapPre heapPost block dstPtr srcPtr dq bs initStack) :=
  copy_ctor_common_fnSpecAt heapPre heapPost block dstPtr srcPtr dq bs initStack hprog hcode
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hdef hHeapSso hinit

/-! ## 5. `__init(const char*, size_t)` -/

public theorem libcxx_string_init_ptr_len_fnSpecAt {cfg : RunCfg}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (heapPre heapPost : X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (newStack memmoveStack : Nat)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_init_s3Atom pl)
    (hdefNew : pl.isUndefWeakTarget (.sym "_Znwm" false) = false)
    (hdefMem : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hHeapSso : bs.length ≤ 22 → heapPre ⊢ heapPost)
    (hnew : 22 < bs.length →
      FnSpecAt cfg (pl.symAddr "_Znwm") ctx
        (cxxNewBlockSpec heapPre heapPost block (alignAllocSize bs.length) newStack))
    (hmem : ∀ dstAddr : BitVec 64,
      FnSpecAt cfg (pl.symAddr "memmove") ctx
        (memmoveUninitSpec dstAddr srcPtr dq bs memmoveStack)) :
    FnSpecAt cfg (pl.atomAddr string_std_1_basic_string_init_s3Atom.id) ctx
      (libcxxStringInitPtrLenSpec heapPre heapPost block strPtr srcPtr dq bs
        (48 + max newStack memmoveStack)) := by
  let atom := string_std_1_basic_string_init_s3Atom
  let base := pl.atomAddr atom.id
  intro rb retAddr cap hsp hdf hcap
  dsimp only [libcxxStringInitPtrLenSpec] at hcap ⊢
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have hdup : ctx ⊢ (CodeAtomLoaded atom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  refine X86.Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜(readCallConvArgs sysv6Cc rb).take 3 =
        [.int .w64 strPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
        bs.length ≤ STRING_MAX_LEN⌝ ∗ _)
    (X86.reaches_pure_elim fun ⟨hargs, hmaxLen⟩ => ?_)
  obtain ⟨hrdi, hrsi, hrdx⟩ := args_take3_regs hargs
  refine X86.Reaches.mono_pre (by sep_perm)
    (prologue5_step (atom := atom) (cap := cap) hext hreal (by decide) (by decide +kernel) (by decide +kernel) hsp (by omega)
      fun hAl hGe8 h264 => ?_)
  let rsp := rb.readReg64 .rsp
  let rb0 := rb.writeReg64 .rsp (rsp - 40#64)
  have hJoin : ∀ (rbJ : X86Regs) (dstAddr : BitVec 64) (Extra : X86.SepProp),
      rbJ.readReg64 .rsp = rsp - 40#64 →
      rbJ.readReg64 .r14 = dstAddr →
      rbJ.readReg64 .rsi = srcPtr →
      rbJ.readReg64 .rbx = BitVec.ofNat 64 bs.length →
      rbJ.readReg64 .rbp = rb.readReg64 .rbp →
      rbJ.readReg64 .r13 = rb.readReg64 .r13 →
      rbJ.rflags.df = rb.rflags.df →
      (Extra ∗ X86.ptsTo dstAddr .full bs ∗ X86.ptsToU8 (dstAddr + BitVec.ofNat 64 bs.length) .full 0#8 ⊢
        LibcxxStringAt block strPtr bs) →
      X86.Reaches cfg (base + 0x5f#64)
        (X86.codeAt base slice ∗ X86.regsOwn rbJ ∗ X86.stackBytes (rsp - 40#64) (cap - 40) ∗
          Frame5Saved rb rsp ∗ ctx ∗ X86.retSlot rsp retAddr ∗ heapPost ∗
          X86.ptsToUninit dstAddr bs.length ∗ X86.ptsToUninit (dstAddr + BitVec.ofNat 64 bs.length) 1 ∗
          Extra ∗ X86.ptsTo srcPtr dq bs)
        (fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb', ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (heapPost ∗ LibcxxStringAt block strPtr bs ∗ X86.ptsTo srcPtr dq bs)) := by
    intro rbJ dstAddr Extra hJsp hJr14 hJrsi hJrbx hJrbp hJr13 hJdf hPack
    refine k_mov_rr (atom := atom) (off := 0x5f) (bs := [0x4c#8, 0x89#8, 0xf7#8]) (dst := .rdi) (src := .r14)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) rfl ?_
    dsimp only [List.length]; rw [show 0x5f + 3 = 0x62 from rfl]
    refine k_mov_rr (atom := atom) (off := 0x62) (bs := [0x48#8, 0x89#8, 0xda#8]) (dst := .rdx) (src := .rbx)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) rfl ?_
    dsimp only [List.length]; rw [show 0x62 + 3 = 0x65 from rfl]
    let rb65 := (rbJ.writeReg64 .rdi (rbJ.readReg64 .r14)).writeReg64 .rdx
      ((rbJ.writeReg64 .rdi (rbJ.readReg64 .r14)).readReg64 .rbx)
    have h65sp : rb65.readReg64 .rsp = rsp - 40#64 := by
      dsimp only [rb65]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hJsp]
    refine X86.Reaches.mono_pre ?_
      (call_rel32_any (atom := atom) (off := 0x65) (sym := "memmove") (weak := false)
        (calleeSpec := memmoveUninitSpec dstAddr srcPtr dq bs memmoveStack) (rb := rb65) (cap := cap - 40)
        (F := Frame5Saved rb rsp ∗ X86.retSlot rsp retAddr ∗ heapPost ∗
          X86.ptsToUninit (dstAddr + BitVec.ofNat 64 bs.length) 1 ∗ Extra)
        hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
        hdefMem rfl rfl rfl
        (by rw [h65sp]; exact hAl) (by rw [h65sp]; exact hGe8)
        (by dsimp only [rb65]; simp [X86Regs.writeReg64, hJdf, hdf])
        (by dsimp [memmoveUninitSpec]; omega) (hmem dstAddr)
        fun rbM hMsp' hMdf' hMrbx' hMrbp' _ hMr13' hMr14' _ => ?_)
    · unfold memmoveUninitSpec; dsimp only
      rw [h65sp]
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rb65 ∗ X86.stackBytes (rsp - 40#64) (cap - 40) ∗
            (X86.ptsTo srcPtr dq bs ∗ X86.ptsToUninit dstAddr bs.length) ∗
            (Frame5Saved rb rsp ∗ X86.retSlot rsp retAddr ∗ heapPost ∗
              X86.ptsToUninit (dstAddr + BitVec.ofNat 64 bs.length) 1 ∗ Extra))
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_)))))
      refine X86.pure_sepConj_intro_left ?_ (by sep_perm)
      have h65rdi : rb65.readReg64 .rdi = dstAddr := by
        dsimp only [rb65]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq, hJr14]
      have h65rsi : rb65.readReg64 .rsi = srcPtr := by
        dsimp only [rb65]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hJrsi]
      have h65rdx : rb65.readReg64 .rdx = BitVec.ofNat 64 bs.length := by
        dsimp only [rb65]; rw [readReg64_writeReg64_eq, readReg64_writeReg64_ne _ (by decide), hJrbx]
      simp [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, h65rdi, h65rsi, h65rdx]
    unfold memmoveUninitSpec; dsimp only
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜readCallConvRets sysv6Cc rbM = [.int .w64 dstAddr]⌝ ∗ _)
      (X86.reaches_pure_elim fun _ => ?_)
    have hMsp : rbM.readReg64 .rsp = rsp - 40#64 := by rw [hMsp', h65sp]
    have hMdf : rbM.rflags.df = rb.rflags.df := by rw [hMdf', hdf]
    have hMr14 : rbM.readReg64 .r14 = dstAddr := by
      rw [hMr14']; dsimp only [rb65]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hJr14]
    have hMrbx : rbM.readReg64 .rbx = BitVec.ofNat 64 bs.length := by
      rw [hMrbx']; dsimp only [rb65]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hJrbx]
    have hMrbp : rbM.readReg64 .rbp = rb.readReg64 .rbp := by
      rw [hMrbp']; dsimp only [rb65]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hJrbp]
    have hMr13 : rbM.readReg64 .r13 = rb.readReg64 .r13 := by
      rw [hMr13']; dsimp only [rb65]
      rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hJr13]
    rw [show 0x65 + 5 = 0x6a from rfl]
    have h6a := step_mov_mem8_sib1_uninit_imm (cfg := cfg) (pc := base + 0x6a#64) (disp := 0#64) (imm := 0#64)
      (bs := [0x41#8, 0xc6#8, 0x04#8, 0x1e#8, 0x00#8]) (baseR := .r14) (idxR := .rbx) (rb := rbM)
      (hext _) (by decide) (by decide) (by decide)
    dsimp only at h6a; rw [hMr14, hMrbx, BitVec.add_zero] at h6a
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rbM ∗ X86.ptsToUninit (dstAddr + BitVec.ofNat 64 bs.length) 1 ∗ _) ?_
    refine k_step_mem (atom := atom) (off := 0x6a) hreal (by decide) (by decide +kernel) (by decide +kernel) h6a ?_
    rw [show 0x6a + ([0x41#8, 0xc6#8, 0x04#8, 0x1e#8, 0x00#8] : List (BitVec 8)).length = 0x6f from rfl,
      h65sp, show BitVec.truncate 8 0#64 = 0#8 from rfl]
    refine X86.Reaches.mono_pre ?_
      (epilogue5_unwind (atom := atom) (off := 0x6f) (rb := rbM) (rbOrig := rb) (cap := cap)
        (R := ctx ∗ X86.retSlot rsp retAddr ∗ heapPost ∗
          X86.ptsTo dstAddr .full bs ∗ X86.ptsToU8 (dstAddr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
          Extra ∗ X86.ptsTo srcPtr dq bs)
        hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by omega) h264 hMsp hMdf hMrbp hMr13
        fun rbU hUsp hUdf _ _ _ _ _ _ _ hUrb hUbp hUr12 hUr13 hUr14 hUr15 => ?_)
    · refine X86.Entails.trans (by sep_perm :
          _ ⊢ (X86.codeAt base slice ∗ X86.codeAt base slice) ∗
            (⌜readCallConvRets sysv6Cc rbM = [.int .w64 dstAddr]⌝ ∗ _))
        (X86.Entails.trans (X86.sepConj_mono (X86.sepConj_elim_left _ _) (X86.sepConj_elim_right _ _)) (by sep_perm))
    rw [show 0x6f + 11 = 0x7a from rfl]
    have hc7a : X86.codeAt base slice ⊢ X86.codeAt (base + 0x7a#64) [0xc3#8] :=
      codeAt_atom_noReloc_eq (off := 0x7a) (len := 1) (sub := [0xc3#8]) hreal (by decide) (by decide +kernel) (by decide +kernel)
    refine finish_ret_step (C := X86.codeAt base slice) (retAddr := retAddr) (cap := cap)
      (PostRes := heapPost ∗ LibcxxStringAt block strPtr bs ∗ X86.ptsTo srcPtr dq bs)
      (hext _) hc7a hUsp
      (sysvPreserved_ret hUdf hUrb hUbp hUr12 hUr13 hUr14 hUr15) ?_ X86.Entails.rfl
    exact X86.Entails.trans (by sep_perm :
        _ ⊢ ctx ∗ (Extra ∗ X86.ptsTo dstAddr .full bs ∗ X86.ptsToU8 (dstAddr + BitVec.ofNat 64 bs.length) .full 0#8) ∗
          (X86.codeAt base slice ∗ X86.regsOwn rbU ∗ X86.retSlot rsp retAddr ∗
            X86.stackBytes (rb.readReg64 .rsp) cap ∗ heapPost ∗ X86.ptsTo srcPtr dq bs))
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_mono_left _ hPack) (by sep_perm)))
  -- 0x08..0x18: check length & branch SSO vs Long
  refine k_cmp_ri64 (atom := atom) (off := 0x08) (bs := [0x48#8, 0x83#8, 0xfa#8, 0xf7#8])
    (r := .rdx) (imm := 0xfffffffffffffff7#64) (vr := BitVec.ofNat 64 bs.length)
    hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [readReg64_writeReg64_ne _ (by decide), hrdx]) ?_
  dsimp only [List.length]; rw [show 0x08 + 4 = 0x0c from rfl]
  refine k_jcc_f (atom := atom) (off := 0x0c) (bs := [0x73#8, 0x6d#8]) (cc := .ae) (disp := 0x6d#64)
    hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (evalCond_ae_sub64_neg9 bs.length hmaxLen rb.rflags.df) ?_
  dsimp only [List.length]; rw [show 0x0c + 2 = 0x0e from rfl]
  refine k_mov_rr (atom := atom) (off := 0x0e) (bs := [0x48#8, 0x89#8, 0xd3#8]) (dst := .rbx) (src := .rdx) (vs := BitVec.ofNat 64 bs.length)
    hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdx]) ?_
  dsimp only [List.length]; rw [show 0x0e + 3 = 0x11 from rfl]
  refine k_mov_rr (atom := atom) (off := 0x11) (bs := [0x49#8, 0x89#8, 0xfe#8]) (dst := .r14) (src := .rdi) (vs := strPtr)
    hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdi]) ?_
  dsimp only [List.length]; rw [show 0x11 + 3 = 0x14 from rfl]
  refine k_cmp_ri64 (atom := atom) (off := 0x14) (bs := [0x48#8, 0x83#8, 0xfa#8, 0x16#8])
    (r := .rdx) (imm := 22#64) (vr := BitVec.ofNat 64 bs.length)
    hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrdx]) ?_
  dsimp only [List.length]; rw [show 0x14 + 4 = 0x18 from rfl]
  by_cases hsso : bs.length ≤ 22
  · refine k_jcc_f (atom := atom) (off := 0x18) (bs := [0x77#8, 0x0c#8]) (cc := .a) (disp := 0x0c#64)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by simp only [rflags_writeReg64, computeSub_df]; exact evalCond_a_sub64_22_le bs.length hsso rb.rflags.df) ?_
    dsimp only [List.length]; rw [show 0x18 + 2 = 0x1a from rfl]
    refine k_lea_r32_sib1 (atom := atom) (off := 0x1a) (bs := [0x8d#8, 0x04#8, 0x1b#8])
      (dst := .rax) (baseR := .rbx) (idxR := .rbx) (disp := 0#64)
      (vb := BitVec.ofNat 64 bs.length) (vi := BitVec.ofNat 64 bs.length)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
      (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]) ?_
    dsimp only [List.length]; rw [show 0x1a + 3 = 0x1d from rfl]
    have hSplitSso : X86.ptsToUninit strPtr 24 =
        X86.ptsToUninit (strPtr + 0#64) 1 ∗ X86.ptsToUninit (strPtr + 1#64) bs.length ∗
        X86.ptsToUninit (strPtr + 1#64 + BitVec.ofNat 64 bs.length) 1 ∗
        X86.ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) := by
      have ha1 : strPtr + 1#64 + BitVec.ofNat 64 bs.length = strPtr + BitVec.ofNat 64 (bs.length + 1) := by
        rw [bv64_add_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
      have ha2 : strPtr + BitVec.ofNat 64 (bs.length + 1) + 1#64 = strPtr + BitVec.ofNat 64 (bs.length + 2) :=
        bv64_add_ofNat strPtr (bs.length + 1) 1
      rw [BitVec.add_zero, ptsToUninit_split_24_1_k strPtr (k := bs.length) (by omega),
        show 23 - bs.length = 1 + (22 - bs.length) by omega, X86.ptsToUninit_add (by omega), ha1, ha2]
    rw [hSplitSso]
    let rb1d : X86Regs :=
      ({ ((({ rb0 with rflags := (computeSub .Q64 (BitVec.ofNat 64 bs.length) 0xfffffffffffffff7#64 false rb0.rflags.df).2 }.writeReg64
        .rbx (BitVec.ofNat 64 bs.length)).writeReg64 .r14 strPtr)) with
        rflags := (computeSub .Q64 (BitVec.ofNat 64 bs.length) 22#64 false
          ((({ rb0 with rflags := (computeSub .Q64 (BitVec.ofNat 64 bs.length) 0xfffffffffffffff7#64 false rb0.rflags.df).2 }.writeReg64
            .rbx (BitVec.ofNat 64 bs.length)).writeReg64 .r14 strPtr)).rflags.df).2 }).writeReg64
        .rax (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 bs.length + BitVec.ofNat 64 bs.length + 0#64)))
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rb1d ∗ X86.ptsToUninit (strPtr + 0#64) 1 ∗ _) ?_
    refine k_store_u8_uninit_r8 (atom := atom) (off := 0x1d) (bs := [0x41#8, 0x88#8, 0x06#8])
      (baseR := .r14) (src := .al) (disp := 0#64) (vb := strPtr) (vs := BitVec.ofNat 8 (bs.length * 2))
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by dsimp only [rb1d]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_eq])
      (by dsimp only [rb1d]; rw [show Reg64.rax = Reg8.al.toReg64 from rfl, readReg8_writeReg64_eq _ rfl]; exact leal_double_byte bs.length hsso) ?_
    dsimp only [List.length]; rw [show 0x1d + 3 = 0x20 from rfl, BitVec.add_zero]
    refine k_add_ri64 (atom := atom) (off := 0x20) (bs := [0x49#8, 0x83#8, 0xc6#8, 0x01#8])
      (r := .r14) (imm := 1#64) (vr := strPtr)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by dsimp only [rb1d]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_eq]) ?_
    dsimp only [List.length]; rw [show 0x20 + 4 = 0x24 from rfl]
    refine k_jmp (atom := atom) (off := 0x24) (target := 0x5f) (bs := [0xeb#8, 0x39#8]) (disp := 0x39#64)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) ?_
    let rb24S : X86Regs := { rb1d.writeReg64 .r14 (strPtr + 1#64) with
      rflags := (computeAdd .Q64 strPtr 1#64 false rb1d.rflags.df).2 }
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm)
        (X86.Entails.trans (X86.sepConj_mono_left _ (hHeapSso hsso)) (by sep_perm)))
      (hJoin rb24S (strPtr + 1#64)
        (X86.ptsToU8 strPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          X86.ptsToUninit (strPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length))
        (by dsimp only [rb24S, rb1d]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags]; exact readReg64_writeReg64_eq _ _ _)
        (by dsimp only [rb24S]; rw [readReg64_mk_flags, readReg64_writeReg64_eq])
        (by dsimp only [rb24S, rb1d]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), hrsi])
        (by dsimp only [rb24S, rb1d]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq])
        (by dsimp only [rb24S, rb1d]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide)])
        (by dsimp only [rb24S, rb1d]; rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide)])
        (by dsimp only [rb24S, rb1d, rb0]; simp [computeAdd_df, rflags_writeReg64, computeSub_df])
        (by
          have ha1 : strPtr + 1#64 + BitVec.ofNat 64 bs.length = strPtr + BitVec.ofNat 64 (bs.length + 1) := by
            rw [bv64_add_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
          rw [ha1]; refine X86.Entails.trans ?_ sso_to_string; unfold LibcxxStringSsoAt
          exact X86.Entails.trans (by sep_perm) (X86.pure_sepConj_intro_left hsso (by sep_perm))))
  · have hgt : 22 < bs.length := Nat.lt_of_not_ge hsso
    obtain ⟨hEven, h24, hLtCap, _⟩ := alignAllocSize_props hgt hmaxLen
    let allocSz := alignAllocSize bs.length
    refine k_jcc_t (atom := atom) (off := 0x18) (target := 0x26) (bs := [0x77#8, 0x0c#8]) (cc := .a) (disp := 0x0c#64)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by simp only [rflags_writeReg64, computeSub_df]; exact evalCond_a_sub64_22_gt bs.length hgt hmaxLen rb.rflags.df) (by decide) ?_
    refine k_mov_rr (atom := atom) (off := 0x26) (bs := [0x48#8, 0x89#8, 0xd8#8]) (dst := .rax) (src := .rbx) (vs := BitVec.ofNat 64 bs.length)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [readReg64_mk_flags, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]) ?_
    dsimp only [List.length]; rw [show 0x26 + 3 = 0x29 from rfl]
    refine k_align_alloc (atom := atom) (off := 0x29) (dst := .r15)
      (bsMov := [0x41#8, 0xbf#8, 0x1a#8, 0x00#8, 0x00#8, 0x00#8])
      (bsCmov := [0x4c#8, 0x0f#8, 0x45#8, 0xf8#8]) (len := bs.length)
      (by decide) (by unfold STRING_MAX_LEN at hmaxLen; omega) hext hreal
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (readReg64_writeReg64_eq _ _ _)
      fun rbA hAr15 hApres hAdf => ?_
    dsimp only [List.length]; rw [show 0x29 + 12 + 6 + 4 = 0x3f from rfl]
    have hAdf' : rbA.rflags.df = rb.rflags.df := by
      rw [hAdf]; simp [rflags_writeReg64, computeSub_df]
    have hAsp : rbA.readReg64 .rsp = rsp - 40#64 := by
      rw [hApres .rsp (by decide) (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags]
      exact readReg64_writeReg64_eq _ _ _
    have hAr14 : rbA.readReg64 .r14 = strPtr := by
      rw [hApres .r14 (by decide) (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags, readReg64_writeReg64_eq]
    have hArbx : rbA.readReg64 .rbx = BitVec.ofNat 64 bs.length := by
      rw [hApres .rbx (by decide) (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    have hArsi : rbA.readReg64 .rsi = srcPtr := by
      rw [hApres .rsi (by decide) (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
        readReg64_writeReg64_ne _ (by decide), hrsi]
    have hArbp : rbA.readReg64 .rbp = rb.readReg64 .rbp := by
      rw [hApres .rbp (by decide) (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
        readReg64_writeReg64_ne _ (by decide)]
    have hAr13 : rbA.readReg64 .r13 = rb.readReg64 .r13 := by
      rw [hApres .r13 (by decide) (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_mk_flags,
        readReg64_writeReg64_ne _ (by decide)]
    refine k_mov_rr (atom := atom) (off := 0x3f) (bs := [0x4c#8, 0x89#8, 0xff#8]) (dst := .rdi) (src := .r15) (vs := BitVec.ofNat 64 allocSz)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hAr15 ?_
    dsimp only [List.length]; rw [show 0x3f + 3 = 0x42 from rfl]
    refine k_mov_rr (atom := atom) (off := 0x42) (bs := [0x49#8, 0x89#8, 0xf4#8]) (dst := .r12) (src := .rsi) (vs := srcPtr)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [readReg64_writeReg64_ne _ (by decide), hArsi]) ?_
    dsimp only [List.length]; rw [show 0x42 + 3 = 0x45 from rfl]
    let rb45 := (rbA.writeReg64 .rdi (BitVec.ofNat 64 allocSz)).writeReg64 .r12 srcPtr
    have h45sp : rb45.readReg64 .rsp = rsp - 40#64 := by
      dsimp only [rb45]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hAsp]
    have h45rdi : rb45.readReg64 .rdi = BitVec.ofNat 64 allocSz := by
      dsimp only [rb45]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
    refine X86.Reaches.mono_pre ?_
      (call_rel32_any (atom := atom) (off := 0x45) (sym := "_Znwm") (weak := false)
        (calleeSpec := cxxNewBlockSpec heapPre heapPost block allocSz newStack) (rb := rb45) (cap := cap - 40)
        (F := Frame5Saved rb rsp ∗ X86.retSlot rsp retAddr ∗
          X86.ptsToUninit strPtr 24 ∗ X86.ptsTo srcPtr dq bs)
        hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
        hdefNew rfl rfl rfl (by rw [h45sp]; exact hAl) (by rw [h45sp]; exact hGe8)
        (by dsimp only [rb45]; simp [rflags_writeReg64, hAdf', hdf])
        (by dsimp [cxxNewBlockSpec]; omega) (hnew hgt)
        fun rbC hCsp' hCdf' hCrbx' hCrbp' hCr12' hCr13' hCr14' hCr15' => ?_)
    · unfold cxxNewBlockSpec; dsimp only; rw [h45sp]
      refine X86.Entails.trans (by sep_perm :
          _ ⊢ X86.codeAt base slice ∗ ctx ∗ X86.regsOwn rb45 ∗ X86.stackBytes (rsp - 40#64) (cap - 40) ∗
            heapPre ∗ (Frame5Saved rb rsp ∗ X86.retSlot rsp retAddr ∗
              X86.ptsToUninit strPtr 24 ∗ X86.ptsTo srcPtr dq bs))
        (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
          (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_)))))
      refine X86.pure_sepConj_intro_left ?_ X86.Entails.rfl
      simp [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, h45rdi]
    unfold cxxNewBlockSpec; dsimp only; rw [h45sp]
    refine X86.Reaches.mono_pre (by sep_perm :
        _ ⊢ (∃ₛ ptr, ⌜readCallConvRets sysv6Cc rbC = [.int .w64 ptr] ∧
          ptr ≠ 0#64 ∧ ptr.toNat + allocSz ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗
          X86.ptsToUninit ptr allocSz ∗ block ptr allocSz ∗ heapPost) ∗ _) ?_
    rw [X86.sepExists_sepConj_left]
    refine X86.reaches_exists_elim fun dataPtr => ?_
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜readCallConvRets sysv6Cc rbC = [.int .w64 dataPtr] ∧
        dataPtr ≠ 0#64 ∧ dataPtr.toNat + allocSz ≤ X86.X86_USER_VA_LIMIT.toNat⌝ ∗ _)
      (X86.reaches_pure_elim fun ⟨hRet, hnn, hva⟩ => ?_)
    have hCrax : rbC.readReg64 .rax = dataPtr := by
      simp only [readCallConvRets, sysv6Cc, mkX86Cc] at hRet
      injection hRet with h1; injection h1
    have hCsp : rbC.readReg64 .rsp = rsp - 40#64 := by rw [hCsp', h45sp]
    have hCdf : rbC.rflags.df = rb.rflags.df := by rw [hCdf', hdf]
    have hCr15 : rbC.readReg64 .r15 = BitVec.ofNat 64 allocSz := by
      rw [hCr15']; dsimp only [rb45]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hAr15]
    have hCr14 : rbC.readReg64 .r14 = strPtr := by
      rw [hCr14']; dsimp only [rb45]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hAr14]
    have hCrbx : rbC.readReg64 .rbx = BitVec.ofNat 64 bs.length := by
      rw [hCrbx']; dsimp only [rb45]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hArbx]
    have hCr12 : rbC.readReg64 .r12 = srcPtr := by
      rw [hCr12']; dsimp only [rb45]; exact readReg64_writeReg64_eq _ _ _
    have hCrbp : rbC.readReg64 .rbp = rb.readReg64 .rbp := by
      rw [hCrbp']; dsimp only [rb45]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hArbp]
    have hCr13 : rbC.readReg64 .r13 = rb.readReg64 .r13 := by
      rw [hCr13']; dsimp only [rb45]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hAr13]
    rw [show 0x45 + 5 = 0x4a from rfl]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rbC ∗ _) ?_
    refine k_mov_rr (atom := atom) (off := 0x4a) (bs := [0x4c#8, 0x89#8, 0xe6#8]) (dst := .rsi) (src := .r12)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) rfl ?_
    dsimp only [List.length]; rw [show 0x4a + 3 = 0x4d from rfl]
    refine k_or_ri64 (atom := atom) (off := 0x4d) (bs := [0x49#8, 0x83#8, 0xcf#8, 0x01#8])
      (dst := .r15) (imm := 1#64) (vd := BitVec.ofNat 64 allocSz)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by rw [readReg64_writeReg64_ne _ (by decide), hCr15])
      fun rbO hOregs hOdf => ?_
    dsimp only [List.length]; rw [show 0x4d + 4 = 0x51 from rfl]
    have hOr14 : rbO.readReg64 .r14 = strPtr := by
      rw [X86Regs.readReg64, hOregs]; repeat rw [readReg64_writeReg64_ne _ (by decide)]
      exact hCr14
    have hOr15 : rbO.readReg64 .r15 = BitVec.ofNat 64 allocSz ||| 1#64 := by
      rw [X86Regs.readReg64, hOregs]; exact readReg64_writeReg64_eq _ _ _
    have hOrbx : rbO.readReg64 .rbx = BitVec.ofNat 64 bs.length := by
      rw [X86Regs.readReg64, hOregs]; repeat rw [readReg64_writeReg64_ne _ (by decide)]
      exact hCrbx
    have hOrax : rbO.readReg64 .rax = dataPtr := by
      rw [X86Regs.readReg64, hOregs]; repeat rw [readReg64_writeReg64_ne _ (by decide)]
      exact hCrax
    have hSplitData : X86.ptsToUninit dataPtr allocSz =
        X86.ptsToUninit dataPtr bs.length ∗ X86.ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) 1 ∗
        X86.ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (allocSz - (bs.length + 1)) := by
      have ha1 : dataPtr + BitVec.ofNat 64 bs.length + 1#64 = dataPtr + BitVec.ofNat 64 (bs.length + 1) :=
        bv64_add_ofNat dataPtr bs.length 1
      conv => lhs; rw [show allocSz = bs.length + (1 + (allocSz - (bs.length + 1))) by omega]
      rw [X86.ptsToUninit_add (by omega), X86.ptsToUninit_add (by omega), ha1]
    refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsToUninit strPtr 24 ∗ X86.ptsToUninit dataPtr allocSz) ∗ _)
        (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (by rw [ptsToUninit_split_24_u64x3 strPtr, hSplitData])))
          (by sep_perm : _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rbO ∗ X86.ptsToUninit (strPtr + 0#64) 8 ∗ _))) ?_
    refine k_store_u64_uninit (atom := atom) (off := 0x51) (bs := [0x4d#8, 0x89#8, 0x3e#8])
      (baseR := .r14) (src := .r15) (disp := 0#64) (vb := strPtr) (vs := BitVec.ofNat 64 allocSz ||| 1#64)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      hOr14 hOr15 ?_
    dsimp only [List.length]; rw [show 0x51 + 3 = 0x54 from rfl, BitVec.add_zero]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rbO ∗ X86.ptsToUninit (strPtr + 8#64) 8 ∗ _) ?_
    refine k_store_u64_uninit (atom := atom) (off := 0x54) (bs := [0x49#8, 0x89#8, 0x5e#8, 0x08#8])
      (baseR := .r14) (src := .rbx) (disp := 8#64) (vb := strPtr) (vs := BitVec.ofNat 64 bs.length)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      hOr14 hOrbx ?_
    dsimp only [List.length]; rw [show 0x54 + 4 = 0x58 from rfl]
    refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt base slice ∗ X86.regsOwn rbO ∗ X86.ptsToUninit (strPtr + 16#64) 8 ∗ _) ?_
    refine k_store_u64_uninit (atom := atom) (off := 0x58) (bs := [0x49#8, 0x89#8, 0x46#8, 0x10#8])
      (baseR := .r14) (src := .rax) (disp := 16#64) (vb := strPtr) (vs := dataPtr)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      hOr14 hOrax ?_
    dsimp only [List.length]; rw [show 0x58 + 4 = 0x5c from rfl]
    refine k_mov_rr (atom := atom) (off := 0x5c) (bs := [0x49#8, 0x89#8, 0xc6#8]) (dst := .r14) (src := .rax) (vs := dataPtr)
      hext hreal (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hOrax ?_
    dsimp only [List.length]; rw [show 0x5c + 3 = 0x5f from rfl]
    refine X86.Reaches.mono_pre (by sep_perm)
      (hJoin (rbO.writeReg64 .r14 dataPtr) dataPtr
        (X86.ptsToU64 strPtr .full (BitVec.ofNat 64 allocSz ||| 1#64) ∗
          X86.ptsToU64 (strPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          X86.ptsToU64 (strPtr + 16#64) .full dataPtr ∗
          X86.ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + 1)) (allocSz - (bs.length + 1)) ∗
          block dataPtr allocSz)
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hOregs,
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hCsp)
        (readReg64_writeReg64_eq _ _ _)
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hOregs,
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq, hCr12])
        (by rw [readReg64_writeReg64_ne _ (by decide), hOrbx])
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hOregs,
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hCrbp)
        (by rw [readReg64_writeReg64_ne _ (by decide), readReg64_of_regs_eq hOregs,
          readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]; exact hCr13)
        (by rw [rflags_writeReg64, hOdf, rflags_writeReg64, hCdf])
        (by
          refine X86.Entails.trans ?_ (long_to_string hEven h24 hLtCap hnn hva)
          rw [X86.ptsTo_append (by simp only [List.length_singleton]; unfold STRING_MAX_LEN at hmaxLen; omega)]
          unfold X86.ptsToU8; sep_perm))

/-! ## 6. `assign(const char*)` & `__assign_external(const char*)` -/

public theorem libcxx_string_assign_cstr_fnSpecAt {cfg : RunCfg}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (heapPre heapPost : X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr srcPtr : BitVec 64) (dq : Dfrac) (oldBs newBs : List (BitVec 8)) (stackNeed : Nat)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s49Atom pl)
    (hdef : pl.isUndefWeakTarget (.sym "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc" true) = false)
    (hextFn : FnSpecAt cfg
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc") ctx
      (libcxxStringAssignCstrSpec heapPre heapPost block strPtr srcPtr dq oldBs newBs stackNeed)) :
    FnSpecAt cfg (pl.atomAddr string_std_1_basic_string_assign_s49Atom.id) ctx
      (libcxxStringAssignCstrSpec heapPre heapPost block strPtr srcPtr dq oldBs newBs stackNeed) := by
  let atom := string_std_1_basic_string_assign_s49Atom
  intro rb retAddr cap hsp hdf hcap
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have hdup : ctx ⊢ (CodeAtomLoaded atom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  rw [← BitVec.add_zero (pl.atomAddr atom.id)]
  refine X86.Reaches.mono_pre (by sep_perm)
    (tail_jmp_rel32_any (atom := atom) (off := 0)
      (sym := "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKc")
      (weak := true) (calleeSpec := libcxxStringAssignCstrSpec heapPre heapPost block strPtr srcPtr dq oldBs newBs stackNeed)
      (rb := rb) (rbOrig := rb) (retAddr := retAddr) (cap := cap) (F := X86.emp)
      hext hreal (by decide) (by decide) (by decide) (by decide) (by decide)
      hdef rfl rfl rfl hsp hdf hcap hextFn rfl (fun _ hp => hp)
      fun pc' rb' => by
        dsimp only [libcxxStringAssignCstrSpec]
        exact X86.Entails.trans (by sep_perm)
          (X86.sepConj_mono_right _ (X86.Entails.trans (by sep_perm) (X86.sepExists_intro _ rb'))))

public theorem libcxx_string_assign_external_cstr_fnSpecAt {cfg : RunCfg}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (heapPre heapPost : X86.SepProp) (block : BitVec 64 → Nat → X86.SepProp)
    (strPtr srcPtr : BitVec 64) (dq : Dfrac) (oldBs newBs : List (BitVec 8))
    (strlenStack assignStack : Nat)
    (hprog : cfg.prog = X86.Program.pureMem)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_assign_externalAtom pl)
    (hdefStrlen : pl.isUndefWeakTarget (.sym "strlen" false) = false)
    (hdefAssign : pl.isUndefWeakTarget (.sym "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" true) = false)
    (hstrlen : FnSpecAt cfg (pl.symAddr "strlen") ctx (strlenCstrSpec srcPtr dq newBs strlenStack))
    (hassign : FnSpecAt cfg
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm") ctx
      (libcxxStringAssignExternalPtrLenSpec heapPre heapPost block strPtr srcPtr dq oldBs newBs assignStack)) :
    FnSpecAt cfg (pl.atomAddr std_1_basic_string_assign_externalAtom.id) ctx
      (libcxxStringAssignCstrSpec heapPre heapPost block strPtr srcPtr dq oldBs newBs
        (max (32 + strlenStack) assignStack)) := by
  let atom := std_1_basic_string_assign_externalAtom
  intro rb retAddr cap hsp hdf hcap
  dsimp only [libcxxStringAssignCstrSpec] at hcap ⊢
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => by rw [hprog]; rfl
  have hdup : ctx ⊢ (CodeAtomLoaded atom pl ∗ ctx) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ hcode)
  refine X86.Reaches.mono_pre (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  refine X86.Reaches.mono_pre
    (by sep_perm : _ ⊢ ⌜(readCallConvArgs sysv6Cc rb).take 2 =
        [.int .w64 strPtr, .int .w64 srcPtr] ∧
        (∀ b ∈ newBs, b ≠ 0#8) ∧ newBs.length ≤ STRING_MAX_LEN⌝ ∗ _)
    (X86.reaches_pure_elim fun ⟨hargs, hnoNul, hmaxLen⟩ => ?_)
  obtain ⟨hrdi, hrsi⟩ := args_take2_regs hargs
  refine X86.Reaches.mono_pre (by sep_perm)
    (prologue3_step (atom := atom) (cap := cap) hext hreal (by decide) (by decide) (by decide) hsp (by omega)
      fun hAl hGe8 h264 => ?_)
  let rsp := rb.readReg64 .rsp
  let rb0 := rb.writeReg64 .rsp (rsp - 24#64)
  refine k_mov_rr (atom := atom) (off := 4) (bs := [0x48#8, 0x89#8, 0xf3#8]) (dst := .rbx) (src := .rsi)
    hext hreal (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl ?_
  dsimp only [List.length]; rw [show 4 + 3 = 7 from rfl]
  refine k_mov_rr (atom := atom) (off := 7) (bs := [0x49#8, 0x89#8, 0xfe#8]) (dst := .r14) (src := .rdi)
    hext hreal (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl ?_
  dsimp only [List.length]; rw [show 7 + 3 = 0x0a from rfl]
  refine k_mov_rr (atom := atom) (off := 0x0a) (bs := [0x48#8, 0x89#8, 0xf7#8]) (dst := .rdi) (src := .rsi)
    hext hreal (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl ?_
  dsimp only [List.length]; rw [show 0x0a + 3 = 0x0d from rfl]
  let rb0d := ((rb0.writeReg64 .rbx (rb0.readReg64 .rsi)).writeReg64 .r14
    ((rb0.writeReg64 .rbx (rb0.readReg64 .rsi)).readReg64 .rdi)).writeReg64 .rdi
    (((rb0.writeReg64 .rbx (rb0.readReg64 .rsi)).writeReg64 .r14
      ((rb0.writeReg64 .rbx (rb0.readReg64 .rsi)).readReg64 .rdi)).readReg64 .rsi)
  have h0dsp : rb0d.readReg64 .rsp = rsp - 24#64 := by
    dsimp only [rb0d, rb0]
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq]
  refine X86.Reaches.mono_pre ?_
    (call_rel32_any (atom := atom) (off := 0x0d) (sym := "strlen") (weak := false)
      (calleeSpec := strlenCstrSpec srcPtr dq newBs strlenStack) (rb := rb0d) (cap := cap - 24)
      (F := Frame3Saved rb rsp ∗ X86.retSlot rsp retAddr ∗ heapPre ∗ LibcxxStringAt block strPtr oldBs)
      hext hreal (by decide) (by decide) (by decide) (by decide) (by decide)
      hdefStrlen rfl rfl rfl
      (by rw [h0dsp]; exact hAl) (by rw [h0dsp]; exact hGe8)
      (by dsimp only [rb0d, rb0]; simp [X86Regs.writeReg64, hdf])
      (by dsimp [strlenCstrSpec]; omega) hstrlen
      fun rbS hSsp' hSdf' hSrbx' hSrbp' hSr12' hSr13' hSr14' hSr15' => ?_)
  · unfold strlenCstrSpec; dsimp only
    rw [h0dsp]
    refine X86.Entails.trans (by sep_perm :
        _ ⊢ X86.codeAt (pl.atomAddr atom.id) slice ∗ ctx ∗ X86.regsOwn rb0d ∗ X86.stackBytes (rsp - 24#64) (cap - 24) ∗
          X86.ptsTo srcPtr dq (newBs ++ [0#8]) ∗
          (Frame3Saved rb rsp ∗ X86.retSlot rsp retAddr ∗ heapPre ∗ LibcxxStringAt block strPtr oldBs))
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.sepConj_mono_right _ (X86.sepConj_mono_left _ ?_)))))
    refine X86.pure_sepConj_intro_left ⟨?_, hnoNul⟩ X86.Entails.rfl
    have h0drdi : rb0d.readReg64 .rdi = srcPtr := by
      dsimp only [rb0d, rb0]
      rw [readReg64_writeReg64_eq, readReg64_writeReg64_ne _ (by decide),
        readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrsi]
    simp [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, h0drdi]
  unfold strlenCstrSpec; dsimp only
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ⌜readCallConvRets sysv6Cc rbS = [.int .w64 (BitVec.ofNat 64 newBs.length)]⌝ ∗ _)
    (X86.reaches_pure_elim fun hRet => ?_)
  have hSrax : rbS.readReg64 .rax = BitVec.ofNat 64 newBs.length := by
    simp only [readCallConvRets, sysv6Cc, mkX86Cc] at hRet
    injection hRet with h1; injection h1
  have hSsp : rbS.readReg64 .rsp = rsp - 24#64 := by rw [hSsp', h0dsp]
  have hSdf : rbS.rflags.df = rb.rflags.df := by rw [hSdf', hdf]
  have hSrbx : rbS.readReg64 .rbx = srcPtr := by
    rw [hSrbx']; dsimp only [rb0d, rb0]
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_eq, readReg64_writeReg64_ne _ (by decide), hrsi]
  have hSr14 : rbS.readReg64 .r14 = strPtr := by
    rw [hSr14']; dsimp only [rb0d, rb0]
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq,
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hrdi]
  have hSrbp : rbS.readReg64 .rbp = rb.readReg64 .rbp := by
    rw [hSrbp']; dsimp only [rb0d, rb0]
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]
  have hSr12 : rbS.readReg64 .r12 = rb.readReg64 .r12 := by
    rw [hSr12']; dsimp only [rb0d, rb0]
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]
  have hSr13 : rbS.readReg64 .r13 = rb.readReg64 .r13 := by
    rw [hSr13']; dsimp only [rb0d, rb0]
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]
  have hSr15 : rbS.readReg64 .r15 = rb.readReg64 .r15 := by
    rw [hSr15']; dsimp only [rb0d, rb0]
    rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide),
      readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide)]
  rw [show 0x0d + 5 = 0x12 from rfl]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ X86.codeAt (pl.atomAddr atom.id) slice ∗ X86.regsOwn rbS ∗ _) ?_
  refine k_mov_rr (atom := atom) (off := 0x12) (bs := [0x4c#8, 0x89#8, 0xf7#8]) (dst := .rdi) (src := .r14)
    hext hreal (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl ?_
  dsimp only [List.length]; rw [show 0x12 + 3 = 0x15 from rfl]
  refine k_mov_rr (atom := atom) (off := 0x15) (bs := [0x48#8, 0x89#8, 0xde#8]) (dst := .rsi) (src := .rbx)
    hext hreal (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl ?_
  dsimp only [List.length]; rw [show 0x15 + 3 = 0x18 from rfl]
  refine k_mov_rr (atom := atom) (off := 0x18) (bs := [0x48#8, 0x89#8, 0xc2#8]) (dst := .rdx) (src := .rax)
    hext hreal (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl ?_
  dsimp only [List.length]; rw [show 0x18 + 3 = 0x1b from rfl]
  let rb1b := ((rbS.writeReg64 .rdi (rbS.readReg64 .r14)).writeReg64 .rsi
    ((rbS.writeReg64 .rdi (rbS.readReg64 .r14)).readReg64 .rbx)).writeReg64 .rdx
    (((rbS.writeReg64 .rdi (rbS.readReg64 .r14)).writeReg64 .rsi
      ((rbS.writeReg64 .rdi (rbS.readReg64 .r14)).readReg64 .rbx)).readReg64 .rax)
  have h1b_post := epilogue3_tail (atom := atom) (off := 0x1b)
    (sym := "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
    (weak := true)
    (calleeSpec := libcxxStringAssignExternalPtrLenSpec heapPre heapPost block strPtr srcPtr dq oldBs newBs assignStack)
    (rb := rb1b) (rbOrig := rb) (retAddr := retAddr) (cap := cap)
    (F := heapPre ∗ LibcxxStringAt block strPtr oldBs ∗ X86.ptsTo srcPtr dq newBs)
    (post := fun pc' => ⌜pc' = retAddr⌝ ∗ ∃ₛ rb', ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
      X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      ⌜readCallConvRets sysv6Cc rb' = [.int .w64 strPtr]⌝ ∗
      heapPost ∗ LibcxxStringAt block strPtr newBs ∗ X86.ptsTo srcPtr dq newBs)
    hext hreal (by decide) (by decide) (by decide) (by decide) (by decide) hdefAssign rfl rfl rfl
    hsp (by omega) h264 (by dsimp [libcxxStringAssignExternalPtrLenSpec]; omega)
    (by dsimp only [rb1b]; repeat rw [readReg64_writeReg64_ne _ (by decide)]; exact hSsp)
    (by dsimp only [rb1b]; simp [rflags_writeReg64, hSdf, hdf]) hdf
    (by dsimp only [rb1b]; repeat rw [readReg64_writeReg64_ne _ (by decide)]; exact hSrbp)
    (by dsimp only [rb1b]; repeat rw [readReg64_writeReg64_ne _ (by decide)]; exact hSr12)
    (by dsimp only [rb1b]; repeat rw [readReg64_writeReg64_ne _ (by decide)]; exact hSr13)
    (by dsimp only [rb1b]; repeat rw [readReg64_writeReg64_ne _ (by decide)]; exact hSr15)
    hassign
    (by
      unfold libcxxStringAssignExternalPtrLenSpec; dsimp only
      refine X86.pure_sepConj_intro_left ⟨?_, hmaxLen⟩ X86.Entails.rfl
      have h1brdi : rb1b.readReg64 .rdi = strPtr := by
        dsimp only [rb1b]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq, hSr14]
      have h1brsi : rb1b.readReg64 .rsi = srcPtr := by
        dsimp only [rb1b]; rw [readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_eq, readReg64_writeReg64_ne _ (by decide), hSrbx]
      have h1brdx : rb1b.readReg64 .rdx = BitVec.ofNat 64 newBs.length := by
        dsimp only [rb1b]; rw [readReg64_writeReg64_eq, readReg64_writeReg64_ne _ (by decide), readReg64_writeReg64_ne _ (by decide), hSrax]
      simp [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, h1brdi, h1brsi, h1brdx])
    fun pc' rb' => by
      unfold libcxxStringAssignExternalPtrLenSpec; dsimp only
      refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜pc' = retAddr⌝ ∗ _)
        (X86.sepConj_mono_right _ (X86.Entails.trans (by sep_perm) (X86.sepExists_intro _ rb')))
  have hSplitSrc : X86.ptsTo srcPtr dq (newBs ++ [0#8]) =
      X86.ptsTo srcPtr dq newBs ∗ X86.ptsToU8 (srcPtr + BitVec.ofNat 64 newBs.length) dq 0#8 := by
    rw [X86.ptsTo_append (by simp only [List.length_singleton]; unfold STRING_MAX_LEN at hmaxLen; omega)]; rfl
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm :
        _ ⊢ X86.ptsTo srcPtr dq (newBs ++ [0#8]) ∗ _)
      (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq hSplitSrc)) (by rw [h0dsp]; sep_perm)))
    (X86.Reaches.mono_post (fun pc' => ?_)
      (X86.Reaches.frame (X86.ptsToU8 (srcPtr + BitVec.ofNat 64 newBs.length) dq 0#8) h1b_post))
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ⌜pc' = retAddr⌝ ∗
        (∃ₛ rb', ⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
          ⌜readCallConvRets sysv6Cc rb' = [.int .w64 strPtr]⌝ ∗
          heapPost ∗ LibcxxStringAt block strPtr newBs ∗ X86.ptsTo srcPtr dq newBs) ∗
        X86.ptsToU8 (srcPtr + BitVec.ofNat 64 newBs.length) dq 0#8)
    (X86.sepConj_mono_right _ ?_)
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_elim fun rb' => X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  exact X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsTo srcPtr dq newBs ∗ X86.ptsToU8 (srcPtr + BitVec.ofNat 64 newBs.length) dq 0#8) ∗ _)
    (X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq hSplitSrc.symm)) (by sep_perm))

end VerifiedLibraries.LibcxxX86
