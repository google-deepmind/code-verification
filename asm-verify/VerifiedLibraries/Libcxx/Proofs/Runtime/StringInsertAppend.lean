/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Runtime.StringGrow
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memmove

import ProofLib.Arm64.ABI.DeriveFnSpecs
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Libcxx.Generated.StringAppendCstrDecomp
import VerifiedLibraries.Libcxx.Generated.StringInsertPtrLenDecomp
import VerifiedLibraries.Libcxx.Generated.StringInsertCstrDecomp

/-!
# LLVM `libc++` `basic_string<char>::append(const char*)` & `insert` Proofs

Placement-generic ProofLib V5 Tier 0 (`MidProg`) machine-code proofs (`FnSpecAt`, `AbiCallOk`,
and `@[fn_spec]` symbol theorems) for the three `string.cpp` append/insert atoms in
`VerifiedLibraries.Libcxx.Generated.LibcxxAtoms`:

1. `std::__1::basic_string<char>::append(const char*)`
   (`string_std_1_basic_string_appendAtom`, 55 insns):
   - Capacity-exact & grow-spec-parametric contracts (`string_append_cstr_raw_fnSpecAt`,
     `string_append_cstr_raw_abi_ok`) preserving exact SSO/Long mode and capacity on the
     in-place fast path and delegating to a caller-supplied `__grow_by_and_replace` contract
     only when `bs.length + srcBs.length > usableCap`.
   - Standard existential `LibcxxStringAt` contracts (`stringAppendCstrSpec`,
     `stringAppendCstrCallSpec`, `string_append_cstr_fnSpecAt`, `string_append_cstr_abi_ok`,
     `string_append_cstr_sym_ok`).
2. `std::__1::basic_string<char>::insert(size_t, const char*, size_t)`
   (`string_std_1_basic_string_insertAtom`, 69 insns, live-veneer lowering skipping dead
   `__throw_out_of_range` at `+0x110`):
   - `strInsert`, `stringInsertPtrLenSpec`, `stringInsertPtrLenCallSpec`,
     `string_insert_ptr_len_fnSpecAt`, `string_insert_ptr_len_abi_ok`,
     `string_insert_ptr_len_sym_ok`.
3. `std::__1::basic_string<char>::insert(size_t, const char*)`
   (`std_1_basic_string_insertAtom`, 17 insns, calling `strlen` and tail-calling
   `insert(size_t, const char*, size_t)`):
   - `stringInsertCstrSpec`, `stringInsertCstrCallSpec`,
     `string_insert_cstr_fnSpecAt`, `string_insert_cstr_abi_ok`,
     `string_insert_cstr_sym_ok`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust
open VerifiedLibraries.Libcxx.Generated.StringAppendCstrDecomp
open VerifiedLibraries.Libcxx.Generated.StringInsertPtrLenDecomp
open VerifiedLibraries.Libcxx.Generated.StringInsertCstrDecomp

/-! ## 1. Public Definitions & Specifications -/

public section

/-- Pure byte-list insertion at position `pos`: `s.take pos ++ ins ++ s.drop pos`. -/
@[expose] def strInsert (s : List (BitVec 8)) (pos : Nat) (ins : List (BitVec 8)) :
    List (BitVec 8) :=
  s.take pos ++ ins ++ s.drop pos

/-- Usable byte capacity (excluding the trailing NUL) of a `basic_string<char>` in a fixed mode:
    `22` in SSO mode (`isLong = false`), `allocCap - 1` in Long mode (`isLong = true`). -/
@[expose] def stringModeUsableCap (isLong : Bool) (allocCap : Nat) : Nat :=
  if isLong then allocCap - 1 else 22

/-- Fixed-mode owning `basic_string<char>` predicate at `sPtr`:
    `LibcxxStringLongAt block sPtr bs allocCap bufPtr` when `isLong = true`,
    `LibcxxStringSsoAt sPtr bs` when `isLong = false`. -/
@[expose] def LibcxxStringModeAt (block : BitVec 64 → Nat → SepProp)
    (sPtr : BitVec 64) (bs : List (BitVec 8))
    (isLong : Bool) (allocCap : Nat) (bufPtr : BitVec 64) : SepProp :=
  if isLong then LibcxxStringLongAt block sPtr bs allocCap bufPtr
  else LibcxxStringSsoAt sPtr bs

/-- Exact `__grow_by_and_replace` contract invoked by `basic_string<char>::append(const char*)`
    when `stringModeUsableCap isLong allocCap < bs.length + srcBs.length`. -/
@[expose] def stringAppendCstrGrowSpec
    (block : BitVec 64 → Nat → SepProp)
    (sPtr srcPtr : BitVec 64) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (isLong : Bool) (allocCap : Nat) (bufPtr : BitVec 64)
    (growPre growPost : SepProp) (growStack : Nat := 0) : AbiSpec where
  stackNeed := growStack
  pre := fun rb =>
    let usableCap := stringModeUsableCap isLong allocCap
    ⌜rb.x0 = sPtr ∧
      rb.x1 = BitVec.ofNat 64 usableCap ∧
      rb.x2 = BitVec.ofNat 64 (bs.length + srcBs.length - usableCap) ∧
      rb.x3 = BitVec.ofNat 64 bs.length ∧
      rb.x4 = BitVec.ofNat 64 bs.length ∧
      rb.x5 = 0#64 ∧
      rb.x6 = BitVec.ofNat 64 srcBs.length ∧
      rb.x7 = srcPtr ∧
      usableCap < bs.length + srcBs.length⌝ ∗
    LibcxxStringModeAt block sPtr bs isLong allocCap bufPtr ∗
    ptsTo srcPtr dq srcBs ∗
    growPre
  post := fun _ _ =>
    growPost ∗ ptsTo srcPtr dq srcBs

#derive_abi_frames stringAppendCstrGrowSpec

/-- Capacity-exact, grow-spec-parametric AAPCS64 contract for
    `std::__1::basic_string<char>::append(const char*)`
    (`string_std_1_basic_string_appendAtom`, 55 insns, `stackNeed := 64 + growStack`).
    - When `bs.length + srcBs.length ≤ stringModeUsableCap isLong allocCap`, appends `srcBs`
      in place preserving SSO/Long mode, `allocCap`, `bufPtr`, and `growPre`.
    - When `stringModeUsableCap isLong allocCap < bs.length + srcBs.length`, invokes
      `__grow_by_and_replace` and returns `growPost`. -/
@[expose] def stringAppendCstrRawSpec
    (block : BitVec 64 → Nat → SepProp)
    (sPtr srcPtr : BitVec 64) (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (isLong : Bool) (allocCap : Nat) (bufPtr : BitVec 64)
    (growPre growPost : SepProp) (growStack : Nat := 0) : AbiSpec where
  stackNeed := 64 + growStack
  pre := fun rb =>
    ⌜rb.x0 = sPtr ∧ rb.x1 = srcPtr ∧ strlenAlignedTailOk srcPtr srcBs pad⌝ ∗
    LibcxxStringModeAt block sPtr bs isLong allocCap bufPtr ∗
    ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗
    growPre
  post := fun _ rb' =>
    ⌜rb'.x0 = sPtr⌝ ∗
    (if bs.length + srcBs.length ≤ stringModeUsableCap isLong allocCap then
      LibcxxStringModeAt block sPtr (bs ++ srcBs) isLong allocCap bufPtr ∗ growPre
    else
      growPost) ∗
    ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad)

#derive_abi_frames stringAppendCstrRawSpec

/-- V2 `CallSpec` view of `stringAppendCstrRawSpec`. -/
@[expose] def stringAppendCstrRawCallSpec
    (block : BitVec 64 → Nat → SepProp)
    (sPtr srcPtr : BitVec 64) (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (isLong : Bool) (allocCap : Nat) (bufPtr : BitVec 64)
    (growPre growPost : SepProp) (growStack : Nat := 0) : CallSpec :=
  CallSpec.ofAbiSpec (.c 2 1 (64 + growStack))
    (stringAppendCstrRawSpec block sPtr srcPtr dq bs srcBs pad isLong allocCap bufPtr
      growPre growPost growStack)

/-- Unified existential AAPCS64 contract for
    `std::__1::basic_string<char>::append(const char*)`
    (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKc`,
    55 insns, `stackNeed := 64 + growStack`). -/
@[expose] def stringAppendCstrSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (growStack : Nat := 0) : AbiSpec where
  stackNeed := 64 + growStack
  pre := fun rb =>
    ⌜strlenAlignedTailOk rb.x1 srcBs pad ∧
      (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
    LibcxxStringAt block rb.x0 bs ∗
    ptsTo rb.x1 dq (srcBs ++ [0#8] ++ pad) ∗
    heapPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    LibcxxStringAt block rb.x0 (bs ++ srcBs) ∗
    ptsTo rb.x1 dq (srcBs ++ [0#8] ++ pad) ∗
    heapPost

#derive_abi_frames stringAppendCstrSpec

/-- V2 `CallSpec` view of `stringAppendCstrSpec`. -/
@[expose] def stringAppendCstrCallSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (growStack : Nat := 0) : CallSpec :=
  CallSpec.ofAbiSpec (.c 2 1 (64 + growStack))
    (stringAppendCstrSpec heapPre heapPost block dq bs srcBs pad growGuard growStack)

/-- Unified AAPCS64 contract for
    `std::__1::basic_string<char>::insert(size_t pos, const char* s, size_t n)`
    (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKcm`,
    69 insns, `stackNeed := 64 + growStack`). -/
@[expose] def stringInsertPtrLenSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (growStack : Nat := 0) : AbiSpec where
  stackNeed := 64 + growStack
  pre := fun rb =>
    ⌜rb.x1.toNat ≤ bs.length ∧
      rb.x3.toNat = srcBs.length ∧
      (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
    LibcxxStringAt block rb.x0 bs ∗
    ptsTo rb.x2 dq srcBs ∗
    heapPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    LibcxxStringAt block rb.x0 (strInsert bs rb.x1.toNat srcBs) ∗
    ptsTo rb.x2 dq srcBs ∗
    heapPost

#derive_abi_frames stringInsertPtrLenSpec

/-- V2 `CallSpec` view of `stringInsertPtrLenSpec`. -/
@[expose] def stringInsertPtrLenCallSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (growStack : Nat := 0) : CallSpec :=
  CallSpec.ofAbiSpec (.c 4 1 (64 + growStack))
    (stringInsertPtrLenSpec heapPre heapPost block dq bs srcBs growGuard growStack)

/-- Unified AAPCS64 contract for
    `std::__1::basic_string<char>::insert(size_t pos, const char* s)`
    (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKc`,
    17 insns, `stackNeed := 48 + insertStack`). -/
@[expose] def stringInsertCstrSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (insertStack : Nat := 64) : AbiSpec where
  stackNeed := 48 + insertStack
  pre := fun rb =>
    ⌜rb.x1.toNat ≤ bs.length ∧
      strlenAlignedTailOk rb.x2 srcBs pad ∧
      (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
    LibcxxStringAt block rb.x0 bs ∗
    ptsTo rb.x2 dq (srcBs ++ [0#8] ++ pad) ∗
    heapPre
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗
    LibcxxStringAt block rb.x0 (strInsert bs rb.x1.toNat srcBs) ∗
    ptsTo rb.x2 dq (srcBs ++ [0#8] ++ pad) ∗
    heapPost

#derive_abi_frames stringInsertCstrSpec

/-- V2 `CallSpec` view of `stringInsertCstrSpec`. -/
@[expose] def stringInsertCstrCallSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (insertStack : Nat := 64) : CallSpec :=
  CallSpec.ofAbiSpec (.c 3 1 (48 + insertStack))
    (stringInsertCstrSpec heapPre heapPost block dq bs srcBs pad growGuard insertStack)

end -- public section

/-! ## 2. Shared Pure, Bitvector, & Memory Helpers -/

private abbrev growByAndReplaceSym : String :=
  "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc"

private abbrev insertPtrLenSym : String :=
  "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKcm"

private theorem word64OfBytesLE_cons_low_byte (b0 : BitVec 8) (rest : List (BitVec 8))
    (hlen : 7 ≤ rest.length) :
    (Arm64.word64OfBytesLE (b0 :: rest) 0).truncate 8 = b0 := by
  have hle := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := b0 :: rest) (off := 0) (by simp; omega)
  have hbyte0 : (Arm64.leBytes64 (Arm64.word64OfBytesLE (b0 :: rest) 0))[0]'(by simp) = b0 := by
    simp [hle]
  have hb : (Arm64.leBytes64 (Arm64.word64OfBytesLE (b0 :: rest) 0))[0]'(by simp) =
      (Arm64.word64OfBytesLE (b0 :: rest) 0).truncate 8 := by
    apply BitVec.eq_of_toNat_eq
    simp [Arm64.leBytes64, BitVec.truncate, BitVec.extractLsb', BitVec.toNat_setWidth]
  rw [← hb]; exact hbyte0

private theorem word64OfBytesLE_sso_tag_bit0 (len : Nat) (hlen : len ≤ 22) (rest : List (BitVec 8))
    (hrest : 7 ≤ rest.length) :
    (Arm64.word64OfBytesLE (BitVec.ofNat 8 (len * 2) :: rest) 0 &&& 1#64) = 0#64 := by
  have h0 := word64OfBytesLE_cons_low_byte (BitVec.ofNat 8 (len * 2)) rest hrest
  have hmod : (Arm64.word64OfBytesLE (BitVec.ofNat 8 (len * 2) :: rest) 0).toNat % 256 = len * 2 := by
    have := congrArg BitVec.toNat h0
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  change (Arm64.word64OfBytesLE (BitVec.ofNat 8 (len * 2) :: rest) 0).toNat &&& 1 = 0
  rw [Nat.and_one_is_mod]; omega

private theorem word64OfBytesLE_sso_ubfx_len (len : Nat) (hlen : len ≤ 22) (rest : List (BitVec 8))
    (hrest : 7 ≤ rest.length) :
    ((Arm64.word64OfBytesLE (BitVec.ofNat 8 (len * 2) :: rest) 0 >>> (1 : Nat)) &&& 0x7f#64) =
      BitVec.ofNat 64 len := by
  have h0 := word64OfBytesLE_cons_low_byte (BitVec.ofNat 8 (len * 2)) rest hrest
  have hmod : (Arm64.word64OfBytesLE (BitVec.ofNat 8 (len * 2) :: rest) 0).toNat % 256 = len * 2 := by
    have := congrArg BitVec.toNat h0
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  change ((Arm64.word64OfBytesLE (BitVec.ofNat 8 (len * 2) :: rest) 0).toNat >>> 1) &&& (2 ^ 7 - 1) =
    len % 2 ^ 64
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem sso_tag_zext32_and1 (len : Nat) (hlen : len ≤ 22) :
    (((BitVec.ofNat 8 (len * 2)).zeroExtend 32) &&& 1#32) = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hmod : (len * 2) % 2 ^ 8 % 2 ^ 32 = len * 2 := by omega
  rw [hmod]
  change (len * 2) &&& 1 = 0
  rw [Nat.and_one_is_mod]; omega

private theorem sso_tag_zext64_and1 (len : Nat) (hlen : len ≤ 22) :
    (((BitVec.ofNat 8 (len * 2)).zeroExtend 64) &&& 1#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hmod : (len * 2) % 2 ^ 8 % 2 ^ 64 = len * 2 := by omega
  rw [hmod]
  change (len * 2) &&& 1 = 0
  rw [Nat.and_one_is_mod]; omega

private theorem sso_tag_lsl1_trunc8 (n : Nat) (_hn : n ≤ 22) :
    (((BitVec.ofNat 64 n).truncate 32 <<< (1 : Nat)).truncate 8) = BitVec.ofNat 8 (n * 2) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

private theorem long_cap_and_not1_sub1 (cap : Nat) (heven : cap % 2 = 0) (hcap : 24 ≤ cap)
    (hlt : cap < 2 ^ 64) :
    ((BitVec.ofNat 64 cap ||| 1#64) &&& 0xfffffffffffffffe#64) - 1#64 =
      BitVec.ofNat 64 (cap - 1) := by
  have h1 : (BitVec.ofNat 64 cap ||| 1#64) &&& 0xfffffffffffffffe#64 = BitVec.ofNat 64 cap := by
    have hnot1 : (0xfffffffffffffffe#64 : BitVec 64) = ~~~1#64 := by decide
    rw [hnot1]
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
    by_cases h0 : i = 0
    · subst h0
      have h10 : (1#64 : BitVec 64)[0] = true := by
        simp [BitVec.getElem_eq_testBit_toNat]
      have hc0 : (BitVec.ofNat 64 cap)[0] = false := by
        simp [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          Nat.testBit_zero, heven]
      simp [h10, hc0]
    · have h1f : (1#64 : BitVec 64)[i] = false := by
        simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.testBit_eq_decide_div_mod_eq]
        have h2 : 2 ≤ 2 ^ i := by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ i); simpa using this
        have hdiv : 1 % 2 ^ 64 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv]
      simp [h1f]
  rw [h1]; bv_omega

private theorem long_cap_bit0 (cap : Nat) :
    ((BitVec.ofNat 64 cap ||| 1#64) &&& 1#64) = 1#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_ofNat]
  change (cap % 2 ^ 64 ||| 1) &&& 1 = 1
  rw [Nat.and_one_is_mod]
  exact Nat.or_mod_two_eq_one.mpr (Or.inr rfl)

private theorem long_cap_byte0_zext32_and1 (cap : Nat) :
    ((((BitVec.ofNat 64 cap ||| 1#64).truncate 8).zeroExtend 32) &&& 1#32) = 1#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_setWidth,
    BitVec.toNat_or, BitVec.toNat_ofNat]
  change (cap % 2 ^ 64 ||| 1) % 2 ^ 8 % 2 ^ 32 &&& 1 = 1
  rw [Nat.and_one_is_mod]
  have h1 : (cap % 2 ^ 64 ||| 1) % 2 = 1 := Nat.or_mod_two_eq_one.mpr (Or.inr rfl)
  omega

private theorem long_cap_byte0_trunc32_zext64_and1 (cap : Nat) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.ofNat 64 cap ||| 1#64))) &&&
      1#32) = 1#32 := by
  have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.ofNat 64 cap ||| 1#64))) =
      BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.ofNat 64 cap ||| 1#64)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
  rw [h1]; exact long_cap_byte0_zext32_and1 cap

private theorem long_cap_byte0_zext64_and1 (cap : Nat) :
    ((((BitVec.ofNat 64 cap ||| 1#64).truncate 8).zeroExtend 64) &&& 1#64) = 1#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_setWidth,
    BitVec.toNat_or, BitVec.toNat_ofNat]
  change (cap % 2 ^ 64 ||| 1) % 2 ^ 8 % 2 ^ 64 &&& 1 = 1
  rw [Nat.and_one_is_mod]
  have h1 : (cap % 2 ^ 64 ||| 1) % 2 = 1 := Nat.or_mod_two_eq_one.mpr (Or.inr rfl)
  omega

private theorem bv64_add_sub_comm_exact (a b c : Nat) (_hab : a ≤ c) (hc : c < a + b)
    (hsum : a + b < 2 ^ 64) :
    (BitVec.ofNat 64 b - BitVec.ofNat 64 c) + BitVec.ofNat 64 a =
      BitVec.ofNat 64 (a + b - c) := by
  bv_omega

private theorem matchGprList_elim1_sep {vals : List Val} {P : BitVec 64 → SepProp} {F : SepProp}
    {Q : List Val → SepProp}
    (h : ∀ r0, (P r0 ∗ F) ⊢ Q [.int .w64 r0]) :
    (matchGprList 1 vals (fun | [r0] => P r0 | _ => ⌜False⌝) ∗ F) ⊢ Q vals := by
  cases vals with
  | nil =>
    dsimp only [matchGprList]
    exact Entails.trans (pure_sepConj_elim_left False.elim) (Entails.refl _)
  | cons v rest =>
    cases v with
    | int w x =>
      cases w with
      | w64 =>
        cases rest with
        | nil => exact h x
        | cons _ _ =>
          dsimp only [matchGprList]
          exact Entails.trans (pure_sepConj_elim_left False.elim) (Entails.refl _)
      | w8 | w16 | w32 =>
        dsimp only [matchGprList]
        exact Entails.trans (pure_sepConj_elim_left False.elim) (Entails.refl _)
    | v128 _ | bool _ =>
      dsimp only [matchGprList]
      exact Entails.trans (pure_sepConj_elim_left False.elim) (Entails.refl _)

private theorem matchGprList_elim0_sep {vals : List Val} {P F : SepProp}
    {Q : List Val → SepProp}
    (h : (P ∗ F) ⊢ Q []) :
    (matchGprList 0 vals (fun | [] => P | _ => ⌜False⌝) ∗ F) ⊢ Q vals := by
  cases vals with
  | nil => exact h
  | cons _ _ =>
    dsimp only [matchGprList]
    exact Entails.trans (pure_sepConj_elim_left False.elim) (Entails.refl _)

private theorem ptsTo_sso_assemble_24 (sPtr : BitVec 64) (bs slackBs : List (BitVec 8))
    (hlen : bs.length ≤ 22) (hslack : slackBs.length = 22 - bs.length) :
    (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (sPtr + 1#64) .full bs ∗
     ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slackBs) =
    ptsTo sPtr .full ([BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slackBs) := by
  have h1 : ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) =
      ptsTo sPtr .full [BitVec.ofNat 8 (bs.length * 2)] := rfl
  have h2 : ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 =
      ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full [0#8] := rfl
  rw [h1, h2]
  have hA := ptsTo_append (addr := sPtr) (dq := .full)
    (bs1 := [BitVec.ofNat 8 (bs.length * 2)]) (bs2 := bs) (by simp; omega)
  have hB := ptsTo_append (addr := sPtr) (dq := .full)
    (bs1 := [BitVec.ofNat 8 (bs.length * 2)] ++ bs) (bs2 := [0#8]) (by simp; omega)
  have hC := ptsTo_append (addr := sPtr) (dq := .full)
    (bs1 := [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8]) (bs2 := slackBs) (by simp; omega)
  simp only [List.length_cons, List.length_nil, List.length_append] at hA hB hC
  have ha1 : BitVec.ofNat 64 1 = 1#64 := rfl
  have ha2 : 1 + bs.length = bs.length + 1 := by omega
  have ha3 : 1 + bs.length + 1 = bs.length + 2 := by omega
  rw [ha1] at hA
  rw [ha2] at hB
  rw [ha3] at hC
  rw [hC, hB, hA]
  ac_rfl

private theorem ptsTo_24_to_u64x3 (sPtr : BitVec 64) (raw : List (BitVec 8)) (h24 : raw.length = 24) :
    ptsTo sPtr .full raw =
      (ptsToU64 sPtr .full (Arm64.word64OfBytesLE raw 0) ∗
       ptsToU64 (sPtr + 8#64) .full (Arm64.word64OfBytesLE raw 8) ∗
       ptsToU64 (sPtr + 16#64) .full (Arm64.word64OfBytesLE raw 16)) := by
  have hsplit1 : raw = raw.take 8 ++ ((raw.drop 8).take 8 ++ raw.drop 16) := by
    have h1 := (List.take_append_drop 8 raw).symm
    have h2 := (List.take_append_drop 8 (raw.drop 8)).symm
    rw [List.drop_drop] at h2
    rw [h2] at h1
    exact h1
  have hle0 : Arm64.leBytes64 (Arm64.word64OfBytesLE raw 0) = raw.take 8 := by
    simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := raw) (off := 0) (by omega)
  have hle1 : Arm64.leBytes64 (Arm64.word64OfBytesLE raw 8) = (raw.drop 8).take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (xs := raw) (off := 8) (by omega)
  have hle2 : Arm64.leBytes64 (Arm64.word64OfBytesLE raw 16) = raw.drop 16 := by
    have h := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := raw) (off := 16) (by omega)
    rw [List.take_of_length_le (by simp [h24])] at h
    exact h
  have hlen0 : (raw.take 8).length = 8 := by simp [h24]
  have hlen1 : ((raw.drop 8).take 8).length = 8 := by simp [h24]
  have hlen2 : (raw.drop 16).length = 8 := by simp [h24]
  have hEq : ptsTo sPtr .full raw =
      (ptsTo sPtr .full (raw.take 8) ∗
       ptsTo (sPtr + 8#64) .full ((raw.drop 8).take 8) ∗
       ptsTo (sPtr + 16#64) .full (raw.drop 16)) := by
    conv => lhs; rw [hsplit1]
    rw [ptsTo_append (by simp [hlen0, hlen1, hlen2]),
        ptsTo_append (by simp [hlen1, hlen2])]
    simp only [hlen0, hlen1]
    have h16 : sPtr + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = sPtr + 16#64 := by bv_omega
    have h8 : BitVec.ofNat 64 8 = 8#64 := rfl
    rw [h16, h8]
  rw [hEq]
  simp only [ptsToU64, hle0, hle1, hle2]

private theorem ptsTo_cstr_split (srcPtr : BitVec 64) (dq : Dfrac) (srcBs pad : List (BitVec 8))
    (h64 : srcBs.length + 1 + pad.length ≤ 2 ^ 64) :
    ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) =
      (ptsTo srcPtr dq srcBs ∗ ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad)) := by
  have h := ptsTo_append (addr := srcPtr) (dq := dq) (bs1 := srcBs) (bs2 := [0#8] ++ pad)
    (by simp; omega)
  simpa [List.append_assoc] using h

private theorem ptsTo_sso_split_for_append (sPtr : BitVec 64) (bs slackBs : List (BitVec 8))
    (srcLen : Nat) (hsrcPos : 0 < srcLen) (hfit : bs.length + srcLen ≤ 22)
    (hslack : slackBs.length = 22 - bs.length) :
    ptsTo sPtr .full ([BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slackBs) =
      (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (sPtr + 1#64) .full bs ∗
       ptsTo (sPtr + 1#64 + BitVec.ofNat 64 bs.length) .full ([0#8] ++ slackBs.take (srcLen - 1)) ∗
       ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcLen)) .full
         (slackBs[srcLen - 1]'(by omega)) ∗
       ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcLen + 2)) .full (slackBs.drop srcLen)) := by
  have hlen : bs.length ≤ 22 := by omega
  rw [← ptsTo_sso_assemble_24 sPtr bs slackBs hlen hslack]
  have hSlackSplit : slackBs =
      slackBs.take (srcLen - 1) ++
      ([slackBs[srcLen - 1]'(by omega)] ++ slackBs.drop srcLen) := by
    have h1 := (List.take_append_drop (srcLen - 1) slackBs).symm
    have h2 : slackBs.drop (srcLen - 1) =
        slackBs[srcLen - 1]'(by omega) :: slackBs.drop srcLen := by
      rw [List.drop_eq_getElem_cons (by omega)]
      congr 1; congr 1; omega
    calc slackBs
      _ = slackBs.take (srcLen - 1) ++ slackBs.drop (srcLen - 1) := h1
      _ = slackBs.take (srcLen - 1) ++
            (slackBs[srcLen - 1]'(by omega) :: slackBs.drop srcLen) := by rw [h2]
      _ = _ := by rfl
  have hSlackPts : ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slackBs =
      (ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full (slackBs.take (srcLen - 1)) ∗
       ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcLen)) .full
         (slackBs[srcLen - 1]'(by omega)) ∗
       ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcLen + 2)) .full (slackBs.drop srcLen)) := by
    conv => lhs; rw [hSlackSplit]
    rw [ptsTo_append (by simp [hslack]; omega),
        ptsTo_append (by simp [hslack]; omega)]
    have hTakeLen : (slackBs.take (srcLen - 1)).length = srcLen - 1 := by
      simp [hslack]; omega
    have hA1 : sPtr + BitVec.ofNat 64 (bs.length + 2) + BitVec.ofNat 64 (slackBs.take (srcLen - 1)).length =
        sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcLen) := by
      rw [hTakeLen]; bv_omega
    have hA2 : sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcLen) +
        BitVec.ofNat 64 ([slackBs[srcLen - 1]'(by omega)]).length =
        sPtr + BitVec.ofNat 64 (bs.length + srcLen + 2) := by
      simp only [List.length_cons, List.length_nil]; bv_omega
    rw [hA1, hA2]; rfl
  have hOvPts : ptsTo (sPtr + 1#64 + BitVec.ofNat 64 bs.length) .full ([0#8] ++ slackBs.take (srcLen - 1)) =
      (ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full (slackBs.take (srcLen - 1))) := by
    rw [ptsTo_append (by simp [hslack]; omega)]
    have ha2 : sPtr + 1#64 + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 [0#8].length =
        sPtr + BitVec.ofNat 64 (bs.length + 2) := by simp; bv_omega
    have ha1 : sPtr + 1#64 + BitVec.ofNat 64 bs.length =
        sPtr + BitVec.ofNat 64 (bs.length + 1) := by bv_omega
    rw [ha2, ha1]; rfl
  rw [hSlackPts, hOvPts]
  simp only [sepConj_assoc]

private theorem ptsTo_sso_fast_append_repack (sPtr : BitVec 64) (bs srcBs rest : List (BitVec 8))
    (hfit : bs.length + srcBs.length ≤ 22) (hrest : rest.length = 22 - (bs.length + srcBs.length)) :
    (ptsToU8 sPtr .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
     ptsTo (sPtr + 1#64) .full bs ∗
     ptsTo (sPtr + 1#64 + BitVec.ofNat 64 bs.length) .full srcBs ∗
     ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗
     ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full rest) ⊢
    |==> LibcxxStringSsoAt sPtr (bs ++ srcBs) := by
  have hjoin : ptsTo (sPtr + 1#64) .full bs ∗ ptsTo (sPtr + 1#64 + BitVec.ofNat 64 bs.length) .full srcBs =
      ptsTo (sPtr + 1#64) .full (bs ++ srcBs) :=
    (ptsTo_append (addr := sPtr + 1#64) (dq := .full) (bs1 := bs) (bs2 := srcBs) (by omega)).symm
  have ha1 : sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length) =
      sPtr + BitVec.ofNat 64 ((bs ++ srcBs).length + 1) := by
    simp only [List.length_append]; bv_omega
  have ha2 : sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2) =
      sPtr + BitVec.ofNat 64 ((bs ++ srcBs).length + 2) := by
    simp only [List.length_append]
  have hlen : (bs ++ srcBs).length = bs.length + srcBs.length := List.length_append
  refine Entails.trans (by
    have hPerm :
        (ptsToU8 sPtr .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
         ptsTo (sPtr + 1#64) .full bs ∗
         ptsTo (sPtr + 1#64 + BitVec.ofNat 64 bs.length) .full srcBs ∗
         ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗
         ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full rest) =
        (ptsTo (sPtr + BitVec.ofNat 64 ((bs ++ srcBs).length + 2)) .full rest ∗
         ptsToU8 sPtr .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
         (ptsTo (sPtr + 1#64) .full bs ∗
          ptsTo (sPtr + 1#64 + BitVec.ofNat 64 bs.length) .full srcBs) ∗
         ptsToU8 (sPtr + BitVec.ofNat 64 ((bs ++ srcBs).length + 1)) .full 0#8) := by
      rw [ha1, ha2]; ac_rfl
    rw [hPerm, hjoin]
    exact sepConj_mono (ptsTo_uninit_of_full _ rest) (Entails.refl _) :
      _ ⊢ |==> ptsToUninit (sPtr + BitVec.ofNat 64 ((bs ++ srcBs).length + 2)) rest.length ∗
          (ptsToU8 sPtr .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
           ptsTo (sPtr + 1#64) .full (bs ++ srcBs) ∗
           ptsToU8 (sPtr + BitVec.ofNat 64 ((bs ++ srcBs).length + 1)) .full 0#8)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  unfold LibcxxStringSsoAt
  rw [hlen, hrest]
  exact pure_sepConj_intro_left hfit (by sep_perm)

private theorem ptsTo_long_fast_append_repack {block : BitVec 64 → Nat → SepProp}
    {sPtr bufPtr : BitVec 64} {bs srcBs : List (BitVec 8)} {allocCap : Nat}
    (heven : allocCap % 2 = 0) (hcap : 24 ≤ allocCap) (hfit : bs.length + srcBs.length ≤ allocCap - 1)
    (hne : bufPtr ≠ 0#64) (hva : bufPtr.toNat + allocCap ≤ USER_VA_LIMIT) :
    (ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
     ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + srcBs.length)) ∗
     ptsToU64 (sPtr + 16#64) .full bufPtr ∗
     ptsTo bufPtr .full bs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full srcBs ∗
     ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
       (allocCap - (bs.length + srcBs.length + 1)) ∗
     block bufPtr allocCap) ⊢
    LibcxxStringLongAt block sPtr (bs ++ srcBs) allocCap bufPtr := by
  have hlt : bs.length + srcBs.length < allocCap := by omega
  have hbound : bs.length + srcBs.length + 1 ≤ 2 ^ 64 := by
    unfold USER_VA_LIMIT at hva; omega
  have h1 : ptsTo bufPtr .full bs ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full srcBs =
      ptsTo bufPtr .full (bs ++ srcBs) := by
    rw [ptsTo_append (by omega)]
  have h2 : ptsTo bufPtr .full (bs ++ srcBs) ∗
      ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 =
      ptsTo bufPtr .full ((bs ++ srcBs) ++ [0#8]) := by
    have hp := ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := bs ++ srcBs) (bs2 := [0#8])
      (by simp; omega)
    simpa [ptsToU8, List.length_append] using hp.symm
  unfold LibcxxStringLongAt
  refine pure_sepConj_intro_left ⟨heven, hcap, by simp; omega, hne, hva⟩ ?_
  simp only [List.length_append]
  rw [← h2, ← h1]
  sep_perm

/-! ## 3. V5 Tier-0 (`MidProg`) Proof of `basic_string<char>::append(const char*)` -/

private def appendCstrProg : MidProg :=
  MidProg.add MidProg.empty 3 { fn := stringAppendCstr_l2, cc := 0 }

private def appendCstrSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "strlen"
  | 1 => pl.symAddr growByAndReplaceSym
  | 2 => pl.symAddr "memmove"
  | _ => pl.atomAddr string_std_1_basic_string_appendAtom.id

private def strlenAlignedV4Spec (ccId : CallConvId) (dq : Dfrac) (srcBs pad : List (BitVec 8)) :
    V4CallSpec SepProp :=
  mkV4GprSpec ccId 1 1
    (fun
      | [x0] => ⌜strlenAlignedTailOk x0 srcBs pad⌝ ∗ ptsTo x0 dq (srcBs ++ [0#8] ++ pad)
      | _ => ⌜False⌝)
    (fun
      | [x0] => fun
        | [r0] => ⌜r0 = BitVec.ofNat 64 srcBs.length⌝ ∗ ptsTo x0 dq (srcBs ++ [0#8] ++ pad)
        | _ => ⌜False⌝
      | _ => fun _ => ⌜False⌝)

private def memmoveUninitV4Spec (ccId : CallConvId) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    V4CallSpec SepProp :=
  mkV4GprSpec ccId 3 1
    (fun
      | [x0, x1, x2] =>
        ⌜srcBs.length = x2.toNat ∧
          x0.toNat + x2.toNat ≤ 2 ^ 64 ∧
          x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit x0 x2.toNat ∗
        ptsTo x1 dq srcBs
      | _ => ⌜False⌝)
    (fun
      | [x0, x1, _] => fun
        | [r0] => ptsTo x0 .full srcBs ∗ ptsTo x1 dq srcBs ∗ ⌜r0 = x0⌝
        | _ => ⌜False⌝
      | _ => fun _ => ⌜False⌝)

private def appendCstrGrowV4Spec (block : BitVec 64 → Nat → SepProp)
    (sPtr srcPtr : BitVec 64) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (isLong : Bool) (allocCap : Nat) (bufPtr : BitVec 64)
    (growPre growPost : SepProp) : V4CallSpec SepProp :=
  mkV4GprSpec 2 8 0
    (fun
      | [x0, x1, x2, x3, x4, x5, x6, x7] =>
        let usableCap := stringModeUsableCap isLong allocCap
        ⌜x0 = sPtr ∧
          x1 = BitVec.ofNat 64 usableCap ∧
          x2 = BitVec.ofNat 64 (bs.length + srcBs.length - usableCap) ∧
          x3 = BitVec.ofNat 64 bs.length ∧
          x4 = BitVec.ofNat 64 bs.length ∧
          x5 = 0#64 ∧
          x6 = BitVec.ofNat 64 srcBs.length ∧
          x7 = srcPtr ∧
          usableCap < bs.length + srcBs.length⌝ ∗
        LibcxxStringModeAt block sPtr bs isLong allocCap bufPtr ∗
        ptsTo srcPtr dq srcBs ∗
        growPre
      | _ => ⌜False⌝)
    (fun _ => fun
      | [] => growPost ∗ ptsTo srcPtr dq srcBs
      | _ => ⌜False⌝)

private def appendCstrRawEnv (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (sPtr srcPtr : BitVec 64) (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (isLong : Bool) (allocCap : Nat) (bufPtr : BitVec 64)
    (growPre growPost : SepProp) : Arm64EnvCtx :=
  { symAddr := appendCstrSymAddr pl
    calls := fun s ccId sp =>
      (s = 0 ∧ ccId = 1 ∧ sp = strlenAlignedV4Spec 1 dq srcBs pad) ∨
      (s = 1 ∧ ccId = 2 ∧ stringModeUsableCap isLong allocCap < bs.length + srcBs.length ∧
        sp = appendCstrGrowV4Spec block sPtr srcPtr dq bs srcBs isLong allocCap bufPtr
          growPre growPost) ∨
      (s = 2 ∧ ccId = 3 ∧ sp = memmoveUninitV4Spec 3 dq srcBs)
    callsInd := fun _ _ _ => False
    callConvs := stringAppendCstr_ccTable }

private def appendCstrRawV4Spec (block : BitVec 64 → Nat → SepProp)
    (sPtr srcPtr : BitVec 64) (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (isLong : Bool) (allocCap : Nat) (bufPtr : BitVec 64)
    (growPre growPost : SepProp) : V4CallSpec SepProp :=
  mkV4GprSpec 0 2 1
    (fun
      | [x0, x1] =>
        ⌜x0 = sPtr ∧ x1 = srcPtr ∧ strlenAlignedTailOk srcPtr srcBs pad⌝ ∗
        LibcxxStringModeAt block sPtr bs isLong allocCap bufPtr ∗
        ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗
        growPre
      | _ => ⌜False⌝)
    (fun _ => fun
      | [r0] =>
        ⌜r0 = sPtr⌝ ∗
        (if bs.length + srcBs.length ≤ stringModeUsableCap isLong allocCap then
          LibcxxStringModeAt block sPtr (bs ++ srcBs) isLong allocCap bufPtr ∗ growPre
        else
          growPost) ∗
        ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad)
      | _ => ⌜False⌝)

private theorem append_cstr_wp_sso {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp)
    (sPtr srcPtr : BitVec 64) (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (allocCap : Nat) (bufPtr : BitVec 64) (growPre growPost : SepProp)
    (hstr : strlenAlignedTailOk srcPtr srcBs pad) :
    (LibcxxStringSsoAt sPtr bs ∗ ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ growPre) ⊢
      wpProgCall arm64V4Arch .erased appendCstrProg
        (appendCstrRawEnv pl block sPtr srcPtr dq bs srcBs pad false allocCap bufPtr growPre growPost)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0
        [Val.int W.w64 sPtr, Val.int W.w64 srcPtr]
        (fun rets => matchGprList 1 rets fun
          | [r0] =>
            ⌜r0 = sPtr⌝ ∗
            (if bs.length + srcBs.length ≤ 22 then
              LibcxxStringSsoAt sPtr (bs ++ srcBs) ∗ growPre
            else
              growPost) ∗
            ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad)
          | _ => ⌜False⌝) := by
  let ext := appendCstrRawEnv pl block sPtr srcPtr dq bs srcBs pad false allocCap bufPtr growPre growPost
  have hSrcNe : srcBs ++ [0#8] ++ pad ≠ [] := by simp
  refine Entails.trans (sepConj_mono (Entails.refl _)
    (sepConj_mono (AtomSep.assert_pure_left (ptsTo_va_bound hSrcNe)) (Entails.refl _))) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜srcPtr.toNat + (srcBs ++ [0#8] ++ pad).length ≤ USER_VA_LIMIT⌝ ∗
          LibcxxStringSsoAt sPtr bs ∗ ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ growPre) ?_
  refine pure_sepConj_elim_left fun hSrcVa => ?_
  have hSrcLenVa : srcPtr.toNat + srcBs.length + 1 + pad.length ≤ USER_VA_LIMIT := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hSrcVa; omega
  have hSrcLen64 : srcBs.length + 1 + pad.length ≤ 2 ^ 64 := by
    unfold USER_VA_LIMIT at hSrcLenVa; omega
  -- Unpack SSO & materialize slack bytes into `slackBs` before entering the function
  unfold LibcxxStringSsoAt
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜bs.length ≤ 22⌝ ∗
          ptsToUninit (sPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
          (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
           ptsTo (sPtr + 1#64) .full bs ∗
           ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
           ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ growPre)) ?_
  refine pure_sepConj_elim_left fun hlen => ?_
  refine wpProgCall_materialize_uninit arm64V4Arch .erased appendCstrProg ext { tlsBase := 0#64 }
    (fun o _ => onExit o) 3 0 _ _ (sPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) _
    fun slackBs hslack => ?_
  let raw24 : List (BitVec 8) := [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slackBs
  have hrawLen : raw24.length = 24 := by
    simp [raw24, hslack]; omega
  have hraw24Eq :
      (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (sPtr + 1#64) .full bs ∗
       ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slackBs) =
      ptsTo sPtr .full raw24 :=
    ptsTo_sso_assemble_24 sPtr bs slackBs hlen hslack
  have h3words := ptsTo_24_to_u64x3 sPtr raw24 hrawLen
  refine wpProgCall_enter (A := arm64V4Arch) (P := appendCstrProg) (sym := 3) (mf := { fn := stringAppendCstr_l2, cc := 0 }) rfl rfl fun ab _ => ?_
  dsimp only [midAllocaRes, allocaRes, stringAppendCstr_l2]
  change (ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slackBs ∗
    (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (sPtr + 1#64) .full bs ∗
     ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
     ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ growPre)) ∗ emp ⊢ _
  rw [sepConj_emp]
  prog_steps_block
  -- Step 1: call `strlen(srcPtr)`
  have hCallStrlen : arm64V4Arch.hasCall ext 0 1 (strlenAlignedV4Spec 1 dq srcBs pad) :=
    Or.inl ⟨rfl, rfl, rfl⟩
  refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (P := appendCstrProg) (ext := ext)
    (spec := strlenAlignedV4Spec 1 dq srcBs pad)
    (F := ptsTo sPtr .full raw24 ∗ growPre) rfl hCallStrlen ?_ ?_
  · refine Entails.trans ?_ (bupd_intro _)
    dsimp only [strlenAlignedV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList]
    refine Entails.trans (by
      have hPerm :
          (ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slackBs ∗
           (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
            ptsTo (sPtr + 1#64) .full bs ∗
            ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
            ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ growPre)) =
          (ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗
           ((ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
             ptsTo (sPtr + 1#64) .full bs ∗
             ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
             ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slackBs) ∗ growPre)) := by ac_rfl
      rw [hPerm, hraw24Eq]
      exact Entails.refl _) ?_
    exact sepConj_mono (pure_sepConj_intro_left hstr (Entails.refl _)) (Entails.refl _)
  · intro rets
    dsimp only [strlenAlignedV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList]
    refine matchGprList_elim1_sep
      (P := fun r0 => ⌜r0 = BitVec.ofNat 64 srcBs.length⌝ ∗
        ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad))
      (F := ptsTo sPtr .full raw24 ∗ growPre)
      (Q := fun rets' => wpOps _ _ _ _ _ _ _ (rets'.reverse ++ _) _)
      fun r0 => ?_
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜r0 = BitVec.ofNat 64 srcBs.length⌝ ∗
            ptsTo sPtr .full raw24 ∗ ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ growPre) ?_
    refine pure_sepConj_elim_left fun hr0 => ?_
    subst hr0
    refine Entails.trans (by rw [h3words]; exact Entails.refl _) ?_
    -- Extract SSO tag properties from `word64OfBytesLE raw24 0`
    have hrawCons : raw24 = BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slackBs) := by
      simp [raw24]
    have hrawTailLen : 7 ≤ (bs ++ [0#8] ++ slackBs).length := by
      simp [hslack]; omega
    have hw0Bit0 : (Arm64.word64OfBytesLE raw24 0 &&& 1#64) = 0#64 := by
      rw [hrawCons]
      exact word64OfBytesLE_sso_tag_bit0 bs.length hlen _ hrawTailLen
    have hw0Len : ((Arm64.word64OfBytesLE raw24 0 >>> (1 : Nat)) &&& 0x7f#64) =
        BitVec.ofNat 64 bs.length := by
      rw [hrawCons]
      exact word64OfBytesLE_sso_ubfx_len bs.length hlen _ hrawTailLen
    have hb0Trunc : (Arm64.word64OfBytesLE raw24 0).truncate 8 = BitVec.ofNat 8 (bs.length * 2) := by
      rw [hrawCons]
      exact word64OfBytesLE_cons_low_byte (BitVec.ofNat 8 (bs.length * 2)) _ hrawTailLen
    have hb0And1 : (((Arm64.word64OfBytesLE raw24 0).truncate 8).zeroExtend 32 &&& 1#32) = 0#32 := by
      rw [hb0Trunc]
      exact sso_tag_zext32_and1 bs.length hlen
    prog_steps_block
    simp only [hw0Bit0, hw0Len, hb0And1, beq_self_eq_true, ↓reduceIte]
    have hSub22 : 22#64 - BitVec.ofNat 64 bs.length = BitVec.ofNat 64 (22 - bs.length) := by
      bv_omega
    by_cases hfit : bs.length + srcBs.length ≤ 22
    · -- Fast in-place SSO path (`bs.length + srcBs.length ≤ 22`)
      have hUle : ((BitVec.ofNat 64 srcBs.length).ule (22#64 - BitVec.ofNat 64 bs.length)) = true := by
        rw [hSub22, BitVec.ule_eq_decide, decide_eq_true_eq]
        unfold USER_VA_LIMIT at hSrcLenVa; bv_omega
      simp only [hUle, ↓reduceIte]
      prog_steps_block
      by_cases hEmpty : srcBs.length = 0
      · -- `srcBs = []`: `cbz` returns immediately
        have hSrcNil : srcBs = [] := List.eq_nil_of_length_eq_zero hEmpty
        have hEq0 : (BitVec.ofNat 64 srcBs.length == 0#64) = true := by
          rw [hEmpty]; decide
        simp only [hEq0, ↓reduceIte]
        prog_steps_block
        dsimp only [matchGprList, midAllocaRes]
        change _ ⊢ |==> (emp ∗ (⌜sPtr = sPtr⌝ ∗
          (if bs.length + srcBs.length ≤ 22 then LibcxxStringSsoAt sPtr (bs ++ srcBs) ∗ growPre
           else growPost) ∗ ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad)))
        rw [emp_sepConj, ite_eq_left_iff.mpr (fun h => absurd hfit h), hSrcNil, List.append_nil]
        refine Entails.trans (by
          rw [← h3words, ← hraw24Eq]
          sep_perm :
            _ ⊢ ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slackBs ∗
                (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                 ptsTo (sPtr + 1#64) .full bs ∗
                 ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
                 ptsTo srcPtr dq ([] ++ [0#8] ++ pad) ∗ growPre)) ?_
        refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ slackBs) (Entails.refl _)) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        refine pure_sepConj_intro_left rfl ?_
        unfold LibcxxStringSsoAt
        rw [hslack]
        refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                 ptsTo (sPtr + 1#64) .full bs ∗
                 ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
                 ptsToUninit (sPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗
                (growPre ∗ ptsTo srcPtr dq ([] ++ [0#8] ++ pad))) ?_
        refine Entails.trans (sepConj_mono (pure_sepConj_intro_left hlen (Entails.refl _)) (Entails.refl _)) ?_
        sep_perm
      · -- `0 < srcBs.length`: copy via `memmove`, update SSO tag & NUL
        have hSrcPos : 0 < srcBs.length := Nat.pos_of_ne_zero hEmpty
        have hNe0 : (BitVec.ofNat 64 srcBs.length == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h; apply hEmpty
          have : (BitVec.ofNat 64 srcBs.length).toNat = 0 := by rw [h]; rfl
          unfold USER_VA_LIMIT at hSrcLenVa; rw [BitVec.toNat_ofNat] at this; omega
        simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hCsincFalse : (0#64 != 0#64) = false := rfl
        simp only [hw0Bit0, hCsincFalse, Bool.false_eq_true, ↓reduceIte]
        -- Extract VA bound for `sPtr` from `ptsTo sPtr .full raw24`
        refine Entails.trans (by rw [← h3words]; exact Entails.refl _) ?_
        have hRawNe : raw24 ≠ [] := by simp [raw24]
        refine Entails.trans (sepConj_mono (AtomSep.assert_pure_left (ptsTo_va_bound hRawNe)) (Entails.refl _)) ?_
        refine Entails.trans (by sep_perm :
            _ ⊢ ⌜sPtr.toNat + raw24.length ≤ USER_VA_LIMIT⌝ ∗
                ptsTo sPtr .full raw24 ∗ ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ growPre) ?_
        refine pure_sepConj_elim_left fun hsVa => ?_
        rw [hrawLen] at hsVa
        have hRawParts := ptsTo_sso_split_for_append sPtr bs slackBs srcBs.length hSrcPos hfit hslack
        have hovLen : ([0#8] ++ slackBs.take (srcBs.length - 1)).length = srcBs.length := by
          simp [hslack]; omega
        have hremLen : (slackBs.drop srcBs.length).length = 22 - (bs.length + srcBs.length) := by
          simp [hslack]; omega
        have hSrcSplit := ptsTo_cstr_split srcPtr dq srcBs pad hSrcLen64
        -- Call `memmove(sPtr + 1 + bs.length, srcPtr, srcBs.length)`
        have hCallMemmove : arm64V4Arch.hasCall ext 2 3 (memmoveUninitV4Spec 3 dq srcBs) :=
          Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
        refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (P := appendCstrProg) (ext := ext)
          (spec := memmoveUninitV4Spec 3 dq srcBs)
          (F := ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                ptsTo (sPtr + 1#64) .full bs ∗
                ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full
                  (slackBs[srcBs.length - 1]'(by omega)) ∗
                ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full
                  (slackBs.drop srcBs.length) ∗
                ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad) ∗
                growPre) rfl hCallMemmove ?_ ?_
        · dsimp only [memmoveUninitV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList]
          have hDstVa : (sPtr + 1#64 + BitVec.ofNat 64 bs.length).toNat +
              (BitVec.ofNat 64 srcBs.length).toNat ≤ 2 ^ 64 := by
            unfold USER_VA_LIMIT at hsVa; bv_omega
          have hSrcVa2 : srcPtr.toNat + (BitVec.ofNat 64 srcBs.length).toNat ≤ 2 ^ 64 := by
            unfold USER_VA_LIMIT at hSrcLenVa; bv_omega
          have hLenEq : srcBs.length = (BitVec.ofNat 64 srcBs.length).toNat := by
            unfold USER_VA_LIMIT at hSrcLenVa; bv_omega
          refine Entails.trans (by
            change (ptsTo sPtr .full ([BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slackBs) ∗
              ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ growPre) ⊢ _
            rw [hRawParts, hSrcSplit]
            sep_perm :
              _ ⊢ ptsTo (sPtr + 1#64 + BitVec.ofNat 64 bs.length) .full
                    ([0#8] ++ slackBs.take (srcBs.length - 1)) ∗
                  (ptsTo srcPtr dq srcBs ∗
                   (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                    ptsTo (sPtr + 1#64) .full bs ∗
                    ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full
                      (slackBs[srcBs.length - 1]'(by omega)) ∗
                    ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full
                      (slackBs.drop srcBs.length) ∗
                    ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad) ∗
                    growPre))) ?_
          refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _) (Entails.refl _)) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
          have hUninitEq : ptsToUninit (sPtr + 1#64 + BitVec.ofNat 64 bs.length)
              ([0#8] ++ slackBs.take (srcBs.length - 1)).length =
              ptsToUninit (sPtr + 1#64 + BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 srcBs.length).toNat := by
            rw [hovLen, ← hLenEq]
          rw [hUninitEq]
          refine Entails.trans (by sep_perm :
              _ ⊢ (ptsToUninit (sPtr + 1#64 + BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 srcBs.length).toNat ∗
                   ptsTo srcPtr dq srcBs) ∗
                  (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                   ptsTo (sPtr + 1#64) .full bs ∗
                   ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full
                     (slackBs[srcBs.length - 1]'(by omega)) ∗
                   ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full
                     (slackBs.drop srcBs.length) ∗
                   ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad) ∗
                   growPre)) ?_
          exact sepConj_mono (pure_sepConj_intro_left ⟨hLenEq, hDstVa, hSrcVa2⟩ (Entails.refl _))
            (Entails.refl _)
        · intro rets
          dsimp only [memmoveUninitV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList]
          refine matchGprList_elim1_sep
            (P := fun r0 => ptsTo (sPtr + 1#64 + BitVec.ofNat 64 bs.length) .full srcBs ∗
              ptsTo srcPtr dq srcBs ∗ ⌜r0 = sPtr + 1#64 + BitVec.ofNat 64 bs.length⌝)
            (F := ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                  ptsTo (sPtr + 1#64) .full bs ∗
                  ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full
                    (slackBs[srcBs.length - 1]'(by omega)) ∗
                  ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full
                    (slackBs.drop srcBs.length) ∗
                  ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad) ∗
                  growPre)
            (Q := fun rets' => wpOps _ _ _ _ _ _ _ (rets'.reverse ++ _) _)
            fun r0 => ?_
          prog_steps_block
          have hTagZero := sso_tag_zext64_and1 bs.length hlen
          have hTagNe : ((BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64 &&& 1#64 != 0#64) = false := by
            rw [hTagZero]; rfl
          simp only [hTagNe, Bool.false_eq_true, ↓reduceIte]
          have hNewLenBv : BitVec.ofNat 64 bs.length + BitVec.ofNat 64 srcBs.length =
              BitVec.ofNat 64 (bs.length + srcBs.length) := by bv_omega
          rw [show Val.int W.w64 (BitVec.ofNat 64 bs.length + BitVec.ofNat 64 srcBs.length) =
              Val.int W.w64 (BitVec.ofNat 64 (bs.length + srcBs.length)) from congrArg _ hNewLenBv]
          prog_steps
          dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64, midAllocaRes]
          change _ ⊢ |==> (emp ∗ (⌜sPtr = sPtr⌝ ∗
            (if bs.length + srcBs.length ≤ 22 then LibcxxStringSsoAt sPtr (bs ++ srcBs) ∗ growPre
             else growPost) ∗ ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad)))
          rw [emp_sepConj, ite_eq_left_iff.mpr (fun h => absurd hfit h)]
          have hTagNew := sso_tag_lsl1_trunc8 (bs.length + srcBs.length) hfit
          rw [hTagNew]
          have hRepack := ptsTo_sso_fast_append_repack sPtr bs srcBs (slackBs.drop srcBs.length) hfit hremLen
          refine Entails.trans (by sep_perm :
              _ ⊢ (ptsToU8 sPtr .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
                   ptsTo (sPtr + 1#64) .full bs ∗
                   ptsTo (sPtr + 1#64 + BitVec.ofNat 64 bs.length) .full srcBs ∗
                   ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗
                   ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full
                     (slackBs.drop srcBs.length)) ∗
                  (growPre ∗ ptsTo srcPtr dq srcBs ∗
                   ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad))) ?_
          refine Entails.trans (sepConj_mono hRepack (Entails.refl _)) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
          rw [hSrcSplit]
          exact pure_sepConj_intro_left rfl (by sep_perm)
    · -- Slow SSO path (`22 < bs.length + srcBs.length`): delegate to `__grow_by_and_replace`
      have hGrowGt : 22 < bs.length + srcBs.length := by omega
      have hNotUle : ((BitVec.ofNat 64 srcBs.length).ule (22#64 - BitVec.ofNat 64 bs.length)) = false := by
        rw [hSub22, BitVec.ule_eq_decide, decide_eq_false_iff_not]
        unfold USER_VA_LIMIT at hSrcLenVa; bv_omega
      simp only [hNotUle, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hCallGrow : arm64V4Arch.hasCall ext 1 2
          (appendCstrGrowV4Spec block sPtr srcPtr dq bs srcBs false allocCap bufPtr growPre growPost) :=
        Or.inr (Or.inl ⟨rfl, rfl, hGrowGt, rfl⟩)
      have hSrcSplit := ptsTo_cstr_split srcPtr dq srcBs pad hSrcLen64
      refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (P := appendCstrProg) (ext := ext)
        (spec := appendCstrGrowV4Spec block sPtr srcPtr dq bs srcBs false allocCap bufPtr growPre growPost)
        (F := ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad)) rfl hCallGrow ?_ ?_
      · dsimp only [appendCstrGrowV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList,
          stringModeUsableCap, LibcxxStringModeAt]
        have hDelta : (BitVec.ofNat 64 srcBs.length - 22#64) + BitVec.ofNat 64 bs.length =
            BitVec.ofNat 64 (bs.length + srcBs.length - 22) :=
          bv64_add_sub_comm_exact bs.length srcBs.length 22 hlen hGrowGt
            (by unfold USER_VA_LIMIT at hSrcLenVa; omega)
        refine Entails.trans (by
          rw [← h3words, ← hraw24Eq, hSrcSplit]
          exact Entails.refl _) ?_
        refine Entails.trans (by sep_perm :
            _ ⊢ ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slackBs ∗
                (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                 ptsTo (sPtr + 1#64) .full bs ∗
                 ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
                 ptsTo srcPtr dq srcBs ∗ growPre ∗
                 ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad))) ?_
        refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ slackBs) (Entails.refl _)) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        rw [hslack]
        refine Entails.trans (by sep_perm :
            _ ⊢ ((ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                  ptsTo (sPtr + 1#64) .full bs ∗
                  ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
                  ptsToUninit (sPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗
                 ptsTo srcPtr dq srcBs ∗ growPre) ∗
                ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad)) ?_
        refine sepConj_mono (pure_sepConj_intro_left
          ⟨rfl, rfl, hDelta, rfl, rfl, rfl, rfl, rfl, hGrowGt⟩ ?_) (Entails.refl _)
        unfold LibcxxStringSsoAt
        exact sepConj_mono (pure_sepConj_intro_left hlen (Entails.refl _)) (Entails.refl _)
      · intro rets
        dsimp only [appendCstrGrowV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList]
        refine matchGprList_elim0_sep
          (P := growPost ∗ ptsTo srcPtr dq srcBs)
          (F := ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad))
          (Q := fun rets' => wpOps _ _ _ _ _ _ _ (rets'.reverse ++ _) _) ?_
        prog_steps_block
        dsimp only [matchGprList, midAllocaRes]
        change _ ⊢ |==> (emp ∗ (⌜sPtr = sPtr⌝ ∗
          (if bs.length + srcBs.length ≤ 22 then LibcxxStringSsoAt sPtr (bs ++ srcBs) ∗ growPre
           else growPost) ∗ ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad)))
        rw [emp_sepConj, ite_eq_right_iff.mpr (fun h => absurd h hfit), hSrcSplit]
        exact Entails.trans (pure_sepConj_intro_left rfl (by sep_perm)) (bupd_intro _)

private theorem append_cstr_wp_long {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (block : BitVec 64 → Nat → SepProp)
    (sPtr srcPtr : BitVec 64) (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (allocCap : Nat) (bufPtr : BitVec 64) (growPre growPost : SepProp)
    (hstr : strlenAlignedTailOk srcPtr srcBs pad) :
    (LibcxxStringLongAt block sPtr bs allocCap bufPtr ∗
     ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ growPre) ⊢
      wpProgCall arm64V4Arch .erased appendCstrProg
        (appendCstrRawEnv pl block sPtr srcPtr dq bs srcBs pad true allocCap bufPtr growPre growPost)
        { tlsBase := 0#64 } (fun o _ => onExit o) 3 0
        [Val.int W.w64 sPtr, Val.int W.w64 srcPtr]
        (fun rets => matchGprList 1 rets fun
          | [r0] =>
            ⌜r0 = sPtr⌝ ∗
            (if bs.length + srcBs.length ≤ allocCap - 1 then
              LibcxxStringLongAt block sPtr (bs ++ srcBs) allocCap bufPtr ∗ growPre
            else
              growPost) ∗
            ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad)
          | _ => ⌜False⌝) := by
  let ext := appendCstrRawEnv pl block sPtr srcPtr dq bs srcBs pad true allocCap bufPtr growPre growPost
  have hSrcNe : srcBs ++ [0#8] ++ pad ≠ [] := by simp
  refine Entails.trans (sepConj_mono (Entails.refl _)
    (sepConj_mono (AtomSep.assert_pure_left (ptsTo_va_bound hSrcNe)) (Entails.refl _))) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜srcPtr.toNat + (srcBs ++ [0#8] ++ pad).length ≤ USER_VA_LIMIT⌝ ∗
          LibcxxStringLongAt block sPtr bs allocCap bufPtr ∗
          ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ growPre) ?_
  refine pure_sepConj_elim_left fun hSrcVa => ?_
  have hSrcLenVa : srcPtr.toNat + srcBs.length + 1 + pad.length ≤ USER_VA_LIMIT := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hSrcVa; omega
  have hSrcLen64 : srcBs.length + 1 + pad.length ≤ 2 ^ 64 := by
    unfold USER_VA_LIMIT at hSrcLenVa; omega
  refine wpProgCall_enter (A := arm64V4Arch) (P := appendCstrProg) (sym := 3) (mf := { fn := stringAppendCstr_l2, cc := 0 }) rfl rfl fun ab _ => ?_
  dsimp only [midAllocaRes, allocaRes, stringAppendCstr_l2]
  change (LibcxxStringLongAt block sPtr bs allocCap bufPtr ∗
    ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ growPre) ∗ emp ⊢ _
  rw [sepConj_emp]
  prog_steps_block
  -- Step 1: call `strlen(srcPtr)`
  have hCallStrlen : arm64V4Arch.hasCall ext 0 1 (strlenAlignedV4Spec 1 dq srcBs pad) :=
    Or.inl ⟨rfl, rfl, rfl⟩
  refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (P := appendCstrProg) (ext := ext)
    (spec := strlenAlignedV4Spec 1 dq srcBs pad)
    (F := LibcxxStringLongAt block sPtr bs allocCap bufPtr ∗ growPre) rfl hCallStrlen ?_ ?_
  · refine Entails.trans ?_ (bupd_intro _)
    dsimp only [strlenAlignedV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList]
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗
            (LibcxxStringLongAt block sPtr bs allocCap bufPtr ∗ growPre)) ?_
    exact sepConj_mono (pure_sepConj_intro_left hstr (Entails.refl _)) (Entails.refl _)
  · intro rets
    dsimp only [strlenAlignedV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList]
    refine matchGprList_elim1_sep
      (P := fun r0 => ⌜r0 = BitVec.ofNat 64 srcBs.length⌝ ∗
        ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad))
      (F := LibcxxStringLongAt block sPtr bs allocCap bufPtr ∗ growPre)
      (Q := fun rets' => wpOps _ _ _ _ _ _ _ (rets'.reverse ++ _) _)
      fun r0 => ?_
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜r0 = BitVec.ofNat 64 srcBs.length⌝ ∗
            LibcxxStringLongAt block sPtr bs allocCap bufPtr ∗
            ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ growPre) ?_
    refine pure_sepConj_elim_left fun hr0 => ?_
    subst hr0
    unfold LibcxxStringLongAt
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜allocCap % 2 = 0 ∧ 24 ≤ allocCap ∧ bs.length < allocCap ∧ bufPtr ≠ 0#64 ∧
              bufPtr.toNat + allocCap ≤ USER_VA_LIMIT⌝ ∗
            ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
            ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (sPtr + 16#64) .full bufPtr ∗
            ptsTo bufPtr .full (bs ++ [0#8]) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (allocCap - (bs.length + 1)) ∗
            block bufPtr allocCap ∗
            ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ growPre) ?_
    refine pure_sepConj_elim_left fun ⟨heven, hcap, hlen, hne, hva⟩ => ?_
    have hCapLt64 : allocCap < 2 ^ 64 := by unfold USER_VA_LIMIT at hva; omega
    prog_steps_block
    have hBit0 := long_cap_bit0 allocCap
    have hByte0 := long_cap_byte0_zext32_and1 allocCap
    have hCapSub1 := long_cap_and_not1_sub1 allocCap heven hcap hCapLt64
    have hByte0Ne : (((BitVec.ofNat 64 allocCap ||| 1#64).truncate 8).zeroExtend 32 &&& 1#32 == 0#32) = false := by
      rw [hByte0]; decide
    have hBit0Ne : ((BitVec.ofNat 64 allocCap ||| 1#64) &&& 1#64 == 0#64) = false := by
      rw [hBit0]; decide
    simp only [hByte0Ne, hBit0Ne, hCapSub1, Bool.false_eq_true, ↓reduceIte]
    have hSubCap : BitVec.ofNat 64 (allocCap - 1) - BitVec.ofNat 64 bs.length =
        BitVec.ofNat 64 (allocCap - 1 - bs.length) := by bv_omega
    by_cases hfit : bs.length + srcBs.length ≤ allocCap - 1
    · -- Fast in-place Long path
      have hUle : ((BitVec.ofNat 64 srcBs.length).ule
          (BitVec.ofNat 64 (allocCap - 1) - BitVec.ofNat 64 bs.length)) = true := by
        rw [hSubCap, BitVec.ule_eq_decide, decide_eq_true_eq]
        unfold USER_VA_LIMIT at hva hSrcLenVa; bv_omega
      simp only [hUle, ↓reduceIte]
      prog_steps_block
      by_cases hEmpty : srcBs.length = 0
      · have hSrcNil : srcBs = [] := List.eq_nil_of_length_eq_zero hEmpty
        have hEq0 : (BitVec.ofNat 64 srcBs.length == 0#64) = true := by
          rw [hEmpty]; decide
        simp only [hEq0, ↓reduceIte]
        prog_steps_block
        dsimp only [matchGprList, midAllocaRes]
        change _ ⊢ |==> (emp ∗ (⌜sPtr = sPtr⌝ ∗
          (if bs.length + srcBs.length ≤ allocCap - 1 then
            LibcxxStringLongAt block sPtr (bs ++ srcBs) allocCap bufPtr ∗ growPre
           else growPost) ∗ ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad)))
        rw [emp_sepConj, ite_eq_left_iff.mpr (fun h => absurd hfit h), hSrcNil, List.append_nil]
        refine Entails.trans (pure_sepConj_intro_left rfl ?_) (bupd_intro _)
        unfold LibcxxStringLongAt
        refine Entails.trans (by sep_perm :
            _ ⊢ ((ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
                  ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                  ptsToU64 (sPtr + 16#64) .full bufPtr ∗
                  ptsTo bufPtr .full (bs ++ [0#8]) ∗
                  ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (allocCap - (bs.length + 1)) ∗
                  block bufPtr allocCap) ∗
                 growPre) ∗ ptsTo srcPtr dq ([] ++ [0#8] ++ pad)) ?_
        exact sepConj_mono
          (sepConj_mono (pure_sepConj_intro_left ⟨heven, hcap, hlen, hne, hva⟩ (Entails.refl _))
            (Entails.refl _))
          (Entails.refl _)
      · have hSrcPos : 0 < srcBs.length := Nat.pos_of_ne_zero hEmpty
        have hNe0 : (BitVec.ofNat 64 srcBs.length == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h; apply hEmpty
          have : (BitVec.ofNat 64 srcBs.length).toNat = 0 := by rw [h]; rfl
          unfold USER_VA_LIMIT at hSrcLenVa; rw [BitVec.toNat_ofNat] at this; omega
        simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
        prog_steps_block
        have hCsincTrue : ((BitVec.ofNat 64 allocCap ||| 1#64) &&& 1#64 != 0#64) = true := by
          rw [hBit0]; rfl
        simp only [hCsincTrue, ↓reduceIte]
        -- Split `bufPtr` tail for `memmove` + new NUL + remaining uninit
        have hBufSplit : ptsTo bufPtr .full (bs ++ [0#8]) =
            (ptsTo bufPtr .full bs ∗ ptsToU8 (bufPtr + BitVec.ofNat 64 bs.length) .full 0#8) := by
          have hp := ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := bs) (bs2 := [0#8])
            (by simp only [List.length_cons, List.length_nil]; unfold USER_VA_LIMIT at hva; omega)
          simpa [ptsToU8] using hp
        have hUninitEq : allocCap - (bs.length + 1) =
            (srcBs.length - 1) + (1 + (allocCap - (bs.length + srcBs.length + 1))) := by omega
        have hUninitSplit :
            ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (allocCap - (bs.length + 1)) =
            (ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (srcBs.length - 1) ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) 1 ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
               (allocCap - (bs.length + srcBs.length + 1))) := by
          rw [hUninitEq, ptsToUninit_add (by unfold USER_VA_LIMIT at hva; omega),
              ptsToUninit_add (by unfold USER_VA_LIMIT at hva; omega)]
          have ha1 : bufPtr + BitVec.ofNat 64 (bs.length + 1) + BitVec.ofNat 64 (srcBs.length - 1) =
              bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length) := by bv_omega
          have ha2 : bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length) + BitVec.ofNat 64 1 =
              bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1) := by bv_omega
          rw [ha1, ha2]
        have hSrcSplit := ptsTo_cstr_split srcPtr dq srcBs pad hSrcLen64
        -- Materialize the 1 NUL byte right before the `memmove` call
        refine Entails.trans (by
          rw [hUninitSplit]
          sep_perm :
            _ ⊢ ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) 1 ∗
                (ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
                 ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                 ptsToU64 (sPtr + 16#64) .full bufPtr ∗
                 ptsTo bufPtr .full (bs ++ [0#8]) ∗
                 ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (srcBs.length - 1) ∗
                 ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
                   (allocCap - (bs.length + srcBs.length + 1)) ∗
                 block bufPtr allocCap ∗
                 ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ growPre)) ?_
        refine wpProgOps_call_materialize_uninit (A := arm64V4Arch)
          (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) 1 fun nulSlot hnulSlot => ?_
        rcases nulSlot with _ | ⟨nb, _ | _⟩ <;> simp at hnulSlot
        change (ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb ∗ _) ⊢ _
        have hCallMemmove : arm64V4Arch.hasCall ext 2 3 (memmoveUninitV4Spec 3 dq srcBs) :=
          Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
        let F_mm : SepProp :=
          ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
          ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (sPtr + 16#64) .full bufPtr ∗
          ptsTo bufPtr .full bs ∗
          ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
            (allocCap - (bs.length + srcBs.length + 1)) ∗
          block bufPtr allocCap ∗
          ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad) ∗
          growPre
        refine wpProgCall_bupd (A := arm64V4Arch)
          (Q := (memmoveUninitV4Spec 3 dq srcBs).pre
            [Val.int W.w64 (bufPtr + BitVec.ofNat 64 bs.length),
             Val.int W.w64 srcPtr,
             Val.int W.w64 (BitVec.ofNat 64 srcBs.length)] ∗ F_mm) ?_
          (wpProgCall_ext (A := arm64V4Arch) (P := appendCstrProg) (ext := ext)
            (spec := memmoveUninitV4Spec 3 dq srcBs)
            (F := F_mm) rfl hCallMemmove (Entails.refl _) ?_)
        · dsimp only [memmoveUninitV4Spec, mkV4GprSpec, matchGprList]
          have hDstVa : (bufPtr + BitVec.ofNat 64 bs.length).toNat +
              (BitVec.ofNat 64 srcBs.length).toNat ≤ 2 ^ 64 := by
            unfold USER_VA_LIMIT at hva; bv_omega
          have hSrcVa2 : srcPtr.toNat + (BitVec.ofNat 64 srcBs.length).toNat ≤ 2 ^ 64 := by
            unfold USER_VA_LIMIT at hSrcLenVa; bv_omega
          have hLenEq : srcBs.length = (BitVec.ofNat 64 srcBs.length).toNat := by
            unfold USER_VA_LIMIT at hSrcLenVa; bv_omega
          refine Entails.trans (by
            rw [hBufSplit, hSrcSplit]
            dsimp only [F_mm]
            sep_perm :
              _ ⊢ ptsToU8 (bufPtr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
                  (ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (srcBs.length - 1) ∗
                   ptsTo srcPtr dq srcBs ∗ F_mm)) ?_
          refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ [0#8]) (Entails.refl _)) ?_
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
          have hMergeUninit :
              ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (srcBs.length - 1) =
              ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 srcBs.length).toNat := by
            have h := ptsToUninit_add (addr := bufPtr + BitVec.ofNat 64 bs.length) (m := 1)
              (n := srcBs.length - 1) (by unfold USER_VA_LIMIT at hva; omega)
            have ha : bufPtr + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 1 =
                bufPtr + BitVec.ofNat 64 (bs.length + 1) := by bv_omega
            have hm : 1 + (srcBs.length - 1) = (BitVec.ofNat 64 srcBs.length).toNat := by omega
            rw [ha, hm] at h
            exact h.symm
          have h1len : ([0#8] : List (BitVec 8)).length = 1 := rfl
          rw [h1len]
          refine Entails.trans (by
            have hAssoc :
                (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
                 (ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (srcBs.length - 1) ∗
                  ptsTo srcPtr dq srcBs ∗ F_mm)) =
                (((ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
                   ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (srcBs.length - 1)) ∗
                  ptsTo srcPtr dq srcBs) ∗ F_mm) := by
              simp only [sepConj_assoc]
            rw [hAssoc, hMergeUninit]
            exact Entails.refl _) ?_
          exact sepConj_mono (pure_sepConj_intro_left ⟨hLenEq, hDstVa, hSrcVa2⟩ (Entails.refl _))
            (Entails.refl _)
        · intro rets
          dsimp only [memmoveUninitV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList, F_mm]
          refine matchGprList_elim1_sep
            (P := fun r0 => ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full srcBs ∗
              ptsTo srcPtr dq srcBs ∗ ⌜r0 = bufPtr + BitVec.ofNat 64 bs.length⌝)
            (F := ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
                  ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                  ptsToU64 (sPtr + 16#64) .full bufPtr ∗
                  ptsTo bufPtr .full bs ∗
                  ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb ∗
                  ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
                    (allocCap - (bs.length + srcBs.length + 1)) ∗
                  block bufPtr allocCap ∗
                  ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad) ∗
                  growPre)
            (Q := fun rets' => wpOps _ _ _ _ _ _ _ (rets'.reverse ++ _) _)
            fun r0 => ?_
          prog_steps_block
          have hByte64 := long_cap_byte0_zext64_and1 allocCap
          have hByte64Ne : ((((BitVec.ofNat 64 allocCap ||| 1#64).truncate 8).zeroExtend 64) &&& 1#64 != 0#64) = true := by
            rw [hByte64]; rfl
          simp only [hByte64Ne, ↓reduceIte]
          have hNewLenBv : BitVec.ofNat 64 bs.length + BitVec.ofNat 64 srcBs.length =
              BitVec.ofNat 64 (bs.length + srcBs.length) := by bv_omega
          rw [show Val.int W.w64 (BitVec.ofNat 64 bs.length + BitVec.ofNat 64 srcBs.length) =
              Val.int W.w64 (BitVec.ofNat 64 (bs.length + srcBs.length)) from congrArg _ hNewLenBv]
          prog_steps
          dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64, midAllocaRes]
          change _ ⊢ |==> (emp ∗ (⌜sPtr = sPtr⌝ ∗
            (if bs.length + srcBs.length ≤ allocCap - 1 then
              LibcxxStringLongAt block sPtr (bs ++ srcBs) allocCap bufPtr ∗ growPre
             else growPost) ∗ ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad)))
          rw [emp_sepConj, ite_eq_left_iff.mpr (fun h => absurd hfit h), hSrcSplit]
          refine Entails.trans (pure_sepConj_intro_left rfl ?_) (bupd_intro _)
          refine Entails.trans (by sep_perm :
              _ ⊢ (ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
                   ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + srcBs.length)) ∗
                   ptsToU64 (sPtr + 16#64) .full bufPtr ∗
                   ptsTo bufPtr .full bs ∗
                   ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full srcBs ∗
                   ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗
                   ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
                     (allocCap - (bs.length + srcBs.length + 1)) ∗
                   block bufPtr allocCap) ∗
                  (growPre ∗ ptsTo srcPtr dq srcBs ∗
                   ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad))) ?_
          refine Entails.trans (sepConj_mono
            (ptsTo_long_fast_append_repack heven hcap hfit hne hva) (Entails.refl _)) ?_
          sep_perm
    · -- Slow Long path (`allocCap - 1 < bs.length + srcBs.length`): delegate to `__grow_by_and_replace`
      have hGrowGt : allocCap - 1 < bs.length + srcBs.length := by omega
      have hNotUle : ((BitVec.ofNat 64 srcBs.length).ule
          (BitVec.ofNat 64 (allocCap - 1) - BitVec.ofNat 64 bs.length)) = false := by
        rw [hSubCap, BitVec.ule_eq_decide, decide_eq_false_iff_not]
        unfold USER_VA_LIMIT at hva hSrcLenVa; bv_omega
      simp only [hNotUle, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hCallGrow : arm64V4Arch.hasCall ext 1 2
          (appendCstrGrowV4Spec block sPtr srcPtr dq bs srcBs true allocCap bufPtr growPre growPost) :=
        Or.inr (Or.inl ⟨rfl, rfl, hGrowGt, rfl⟩)
      have hSrcSplit := ptsTo_cstr_split srcPtr dq srcBs pad hSrcLen64
      refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (P := appendCstrProg) (ext := ext)
        (spec := appendCstrGrowV4Spec block sPtr srcPtr dq bs srcBs true allocCap bufPtr growPre growPost)
        (F := ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad)) rfl hCallGrow ?_ ?_
      · refine Entails.trans ?_ (bupd_intro _)
        dsimp only [appendCstrGrowV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList,
          stringModeUsableCap, LibcxxStringModeAt]
        have hDelta : (BitVec.ofNat 64 srcBs.length - BitVec.ofNat 64 (allocCap - 1)) +
            BitVec.ofNat 64 bs.length = BitVec.ofNat 64 (bs.length + srcBs.length - (allocCap - 1)) :=
          bv64_add_sub_comm_exact bs.length srcBs.length (allocCap - 1) (by omega) hGrowGt
            (by unfold USER_VA_LIMIT at hva hSrcLenVa; omega)
        rw [hSrcSplit]
        refine Entails.trans (by sep_perm :
            _ ⊢ ((ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
                  ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                  ptsToU64 (sPtr + 16#64) .full bufPtr ∗
                  ptsTo bufPtr .full (bs ++ [0#8]) ∗
                  ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (allocCap - (bs.length + 1)) ∗
                  block bufPtr allocCap) ∗
                 ptsTo srcPtr dq srcBs ∗ growPre) ∗
                ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad)) ?_
        refine sepConj_mono (pure_sepConj_intro_left
          ⟨rfl, rfl, hDelta, rfl, rfl, rfl, rfl, rfl, hGrowGt⟩ ?_) (Entails.refl _)
        unfold LibcxxStringLongAt
        exact sepConj_mono (pure_sepConj_intro_left ⟨heven, hcap, hlen, hne, hva⟩ (Entails.refl _))
          (Entails.refl _)
      · intro rets
        dsimp only [appendCstrGrowV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList]
        refine matchGprList_elim0_sep
          (P := growPost ∗ ptsTo srcPtr dq srcBs)
          (F := ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad))
          (Q := fun rets' => wpOps _ _ _ _ _ _ _ (rets'.reverse ++ _) _) ?_
        prog_steps_block
        dsimp only [matchGprList, midAllocaRes]
        change _ ⊢ |==> (emp ∗ (⌜sPtr = sPtr⌝ ∗
          (if bs.length + srcBs.length ≤ allocCap - 1 then
            LibcxxStringLongAt block sPtr (bs ++ srcBs) allocCap bufPtr ∗ growPre
           else growPost) ∗ ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad)))
        rw [emp_sepConj, ite_eq_right_iff.mpr (fun h => absurd h hfit), hSrcSplit]
        exact Entails.trans (pure_sepConj_intro_left rfl (by sep_perm)) (bupd_intro _)

public section

/-- Capacity-exact, grow-spec-parametric `AbiCallOk` contract for
    `std::__1::basic_string<char>::append(const char*)`
    (`string_std_1_basic_string_appendAtom`, 55 insns), proved on ProofLib V5 Tier 0 (`MidProg`). -/
theorem string_append_cstr_raw_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sPtr srcPtr : BitVec 64) (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (isLong : Bool) (allocCap : Nat) (bufPtr : BitVec 64)
    (growPre growPost : SepProp) (growStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_appendAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded string_std_1_basic_string_appendAtom pl)
    (hdef_grow : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      (strlenAlignedCallSpec dq srcBs pad).toAbiSpec)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq srcBs))
    (hgrow : stringModeUsableCap isLong allocCap < bs.length + srcBs.length →
      AbiCallOk onExit
        (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc") ctx
        (stringAppendCstrGrowSpec block sPtr srcPtr dq bs srcBs isLong allocCap bufPtr
          growPre growPost growStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_appendAtom.id) ctx
      (stringAppendCstrRawSpec block sPtr srcPtr dq bs srcBs pad isLong allocCap bufPtr
        growPre growPost growStack) := by
  let ext := appendCstrRawEnv pl block sPtr srcPtr dq bs srcBs pad isLong allocCap bufPtr
    growPre growPost
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then 0 else if s == 1 then growStack else if s == 2 then 0 else 64 + growStack
  have hLookup0 : stringAppendCstr_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by decide
  have hLookup1 : stringAppendCstr_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide
  have hLookup2 : stringAppendCstr_ccTable.lookup 2 = some (aapcs64CallConv 8 0 0 0 false) := by decide
  have hLookup3 : stringAppendCstr_ccTable.lookup 3 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  have hSig0 : callConvToCallSig? (aapcs64CallConv 2 1 0 0 false) (stackOf 3) .sysv =
      some (.c 2 1 (64 + growStack) .sysv) := rfl
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId c sig' sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hGt, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · change stringAppendCstr_ccTable.lookup 1 = some c at hLk
      rw [hLookup1] at hLk; cases hLk
      have hSig1 : callConvToCallSig? (aapcs64CallConv 1 1 0 0 false) 0 .sysv =
          some (.c 1 1 0 .sysv) := rfl
      change callConvToCallSig? (aapcs64CallConv 1 1 0 0 false) 0 .sysv = some sig' at hSig
      rw [hSig1] at hSig; cases hSig
      exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 1) (nRets := 1) (stackNeed := 0)
        (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hstrlen
    · change stringAppendCstr_ccTable.lookup 2 = some c at hLk
      rw [hLookup2] at hLk; cases hLk
      have hSig2 : callConvToCallSig? (aapcs64CallConv 8 0 0 0 false) growStack .sysv =
          some (.c 8 0 growStack .sysv) := rfl
      change callConvToCallSig? (aapcs64CallConv 8 0 0 0 false) growStack .sysv = some sig' at hSig
      rw [hSig2] at hSig; cases hSig
      exact fnSpecAt_of_abiCallOk_gpr (ccId := 2) (nArgs := 8) (nRets := 0) (stackNeed := growStack)
        (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hgrow hGt)
    · change stringAppendCstr_ccTable.lookup 3 = some c at hLk
      rw [hLookup3] at hLk; cases hLk
      have hSig3 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) 0 .sysv =
          some (.c 3 1 0 .sysv) := rfl
      change callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) 0 .sysv = some sig' at hSig
      rw [hSig3] at hSig; cases hSig
      exact fnSpecAt_of_abiCallOk_gpr (ccId := 3) (nArgs := 3) (nRets := 1) (stackNeed := 0)
        (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hmemmove
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 3) ctx envCtx
        (aapcs64CallConv 2 1 0 0 false) (stackOf 3) .sysv stringAppendCstr_l2 := by
    intro envCtx _ _ _ hEnvCalls
    have hLo := stringAppendCstr_lowerSoundWith onExit pl ctx envCtx growStack
      (fun d => stackOf d.sym) hcode hven
      (by
        intro d hd
        simp only [stringAppendCstr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> simp [stackOf])
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [stringAppendCstr_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩
          simpa [LinkPlacement.resolveTarget, ext, appendCstrRawEnv, appendCstrSymAddr] using
            hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        · refine ⟨by simpa [LinkPlacement.isUndefWeakTarget, growByAndReplaceSym] using hdef_grow, ?_⟩
          simpa [LinkPlacement.resolveTarget, ext, appendCstrRawEnv, appendCstrSymAddr,
            growByAndReplaceSym] using hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩
          simpa [LinkPlacement.resolveTarget, ext, appendCstrRawEnv, appendCstrSymAddr] using
            hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall)
    have hCcEq : stringAppendCstr_cc = aapcs64CallConv 2 1 0 0 false := by decide
    have hSnEq : stringAppendCstr_hints.frameSize + growStack = stackOf 3 := by
      simp [stringAppendCstr_hints, stackOf]
    simpa [ext, appendCstrRawEnv, appendCstrSymAddr, hCcEq, hSnEq] using hLo.forget
  exact abiCallOk_of_singleMidFn_noTpidr
    (sym := 3) (ccId := 0) (fn := stringAppendCstr_l2)
    (spec := appendCstrRawV4Spec block sPtr srcPtr dq bs srcBs pad isLong allocCap bufPtr
      growPre growPost)
    hExt hLookup0 hSig0 hLower (by
      intro args
      dsimp only [appendCstrRawV4Spec, mkV4GprSpec]
      refine matchGprList_elim2 (Q := fun a =>
          wpProgCall arm64V4Arch .erased appendCstrProg ext { tlsBase := 0#64 }
            (fun o _ => onExit o) 3 0 a
            (fun rets => matchGprList 2 a fun _ => matchGprList 1 rets fun
              | [r0] =>
                ⌜r0 = sPtr⌝ ∗
                (if bs.length + srcBs.length ≤ stringModeUsableCap isLong allocCap then
                  LibcxxStringModeAt block sPtr (bs ++ srcBs) isLong allocCap bufPtr ∗ growPre
                else
                  growPost) ∗
                ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad)
              | _ => ⌜False⌝))
        fun a0 a1 => ?_
      dsimp only [matchGprList]
      refine pure_sepConj_elim_left fun ⟨ha0, ha1, hstr⟩ => ?_
      subst a0 a1
      cases isLong with
      | false =>
        exact append_cstr_wp_sso block sPtr srcPtr dq bs srcBs pad allocCap bufPtr growPre growPost hstr
      | true =>
        exact append_cstr_wp_long block sPtr srcPtr dq bs srcBs pad allocCap bufPtr growPre growPost hstr)

/-- Capacity-exact, grow-spec-parametric `FnSpecAt` contract for
    `std::__1::basic_string<char>::append(const char*)`. -/
theorem string_append_cstr_raw_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (sPtr srcPtr : BitVec 64) (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (isLong : Bool) (allocCap : Nat) (bufPtr : BitVec 64)
    (growPre growPost : SepProp) (growStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_appendAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded string_std_1_basic_string_appendAtom pl)
    (hdef_grow : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      (strlenAlignedCallSpec dq srcBs pad).toAbiSpec)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq srcBs))
    (hgrow : stringModeUsableCap isLong allocCap < bs.length + srcBs.length →
      AbiCallOk onExit
        (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc") ctx
        (stringAppendCstrGrowSpec block sPtr srcPtr dq bs srcBs isLong allocCap bufPtr
          growPre growPost growStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr string_std_1_basic_string_appendAtom.id)
      (stringAppendCstrRawCallSpec block sPtr srcPtr dq bs srcBs pad isLong allocCap bufPtr
        growPre growPost growStack) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (string_append_cstr_raw_abi_ok block sPtr srcPtr dq bs srcBs pad isLong allocCap bufPtr
      growPre growPost growStack hcode hven hdef_grow hstrlen hmemmove hgrow)

/-- Unified existential `AbiCallOk` contract for
    `std::__1::basic_string<char>::append(const char*)`
    (`string_std_1_basic_string_appendAtom`, 55 insns), derived from
    `string_append_cstr_raw_abi_ok`. -/
theorem string_append_cstr_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (growStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_appendAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded string_std_1_basic_string_appendAtom pl)
    (hdef_grow : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      (strlenAlignedCallSpec dq srcBs pad).toAbiSpec)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq srcBs))
    (hgrow : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc") ctx
      (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_appendAtom.id) ctx
      (stringAppendCstrSpec heapPre heapPost block dq bs srcBs pad growGuard growStack) := by
  intro rb cap hsp hcap
  dsimp only [stringAppendCstrSpec]
  refine Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜strlenAlignedTailOk rb.x1 srcBs pad ∧
            (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
          (ptsTo rb.x1 dq (srcBs ++ [0#8] ++ pad) ∗
           (LibcxxStringAt block rb.x0 bs ∗ heapPre ∗
            ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap))) ?_
  refine Reaches.pure_left fun ⟨hstr, hguard⟩ => ?_
  have hSrcNe : srcBs ++ [0#8] ++ pad ≠ [] := by simp
  refine Reaches_ptsTo_va_bound hSrcNe fun hSrcVa => ?_
  have hSrcLenVa : rb.x1.toNat + srcBs.length + 1 + pad.length ≤ USER_VA_LIMIT := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hSrcVa; omega
  have hRun : ∀ (isLong : Bool) (allocCap : Nat) (bufPtr : BitVec 64),
      (isLong = false → bs.length ≤ 22) →
      (isLong = true → 24 ≤ allocCap ∧ bs.length < allocCap ∧ allocCap ≤ USER_VA_LIMIT) →
      Reaches onExit (pl.atomAddr string_std_1_basic_string_appendAtom.id)
        (LibcxxStringModeAt block rb.x0 bs isLong allocCap bufPtr ∗
         ptsTo rb.x1 dq (srcBs ++ [0#8] ++ pad) ∗ heapPre ∗
         ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            (⌜rb'.x0 = rb.x0⌝ ∗ LibcxxStringAt block rb.x0 (bs ++ srcBs) ∗
             ptsTo rb.x1 dq (srcBs ++ [0#8] ++ pad) ∗ heapPost)) := by
    intro isLong allocCap bufPtr hSsoInfo hLongInfo
    have hRaw := string_append_cstr_raw_abi_ok block rb.x0 rb.x1 dq bs srcBs pad
      isLong allocCap bufPtr heapPre (LibcxxStringAt block rb.x0 (bs ++ srcBs) ∗ heapPost) growStack
      hcode hven hdef_grow hstrlen hmemmove (fun hGt => by
        intro rb' cap' hsp' hcap'
        dsimp only [stringAppendCstrGrowSpec]
        refine Reaches.mono_pre (by sep_perm :
            _ ⊢ ⌜rb'.x0 = rb.x0 ∧
                  rb'.x1 = BitVec.ofNat 64 (stringModeUsableCap isLong allocCap) ∧
                  rb'.x2 = BitVec.ofNat 64 (bs.length + srcBs.length - stringModeUsableCap isLong allocCap) ∧
                  rb'.x3 = BitVec.ofNat 64 bs.length ∧
                  rb'.x4 = BitVec.ofNat 64 bs.length ∧
                  rb'.x5 = 0#64 ∧
                  rb'.x6 = BitVec.ofNat 64 srcBs.length ∧
                  rb'.x7 = rb.x1 ∧
                  stringModeUsableCap isLong allocCap < bs.length + srcBs.length⌝ ∗
                (LibcxxStringModeAt block rb.x0 bs isLong allocCap bufPtr ∗
                 ptsTo rb.x1 dq srcBs ∗ heapPre ∗ ctx ∗ regsOwn rb' ∗ StackBelow rb'.sp cap')) ?_
        refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hgt⟩ => ?_
        have hUsableGe22 : 22 ≤ stringModeUsableCap isLong allocCap := by
          cases isLong with
          | false => simp [stringModeUsableCap]
          | true => have := hLongInfo rfl; simp [stringModeUsableCap]; omega
        have hUsableLt64 : stringModeUsableCap isLong allocCap < 2 ^ 64 := by
          cases isLong with
          | false => simp [stringModeUsableCap]
          | true => have := hLongInfo rfl; unfold USER_VA_LIMIT at this; simp [stringModeUsableCap]; omega
        have hBsLt64 : bs.length < 2 ^ 64 := by
          cases isLong with
          | false => have := hSsoInfo rfl; omega
          | true => have := hLongInfo rfl; unfold USER_VA_LIMIT at this; omega
        have hSrcLt64 : srcBs.length < 2 ^ 64 := by unfold USER_VA_LIMIT at hSrcLenVa; omega
        have hSumLt64 : bs.length + srcBs.length < 2 ^ 64 := by
          cases isLong with
          | false => have := hSsoInfo rfl; unfold USER_VA_LIMIT at hSrcLenVa; omega
          | true => have := hLongInfo rfl; unfold USER_VA_LIMIT at hSrcLenVa this; omega
        have hReqEq : rb'.x1.toNat + rb'.x2.toNat = bs.length + srcBs.length := by
          rw [hx1, hx2, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hUsableLt64, Nat.mod_eq_of_lt (by omega)]; omega
        have hX3 : rb'.x3.toNat = bs.length := by
          rw [hx3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBsLt64]
        have hX4 : rb'.x4.toNat = bs.length := by
          rw [hx4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBsLt64]
        have hX5 : rb'.x5.toNat = 0 := by rw [hx5]; rfl
        have hX6 : rb'.x6.toNat = srcBs.length := by
          rw [hx6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSrcLt64]
        have hStepG := hgrow rb' cap' hsp' hcap'
        refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hStepG)
        · dsimp only [libcxxStringGrowByAndReplaceCappedSpec]
          refine Entails.trans (by sep_perm :
              _ ⊢ ctx ∗ regsOwn rb' ∗ StackBelow rb'.sp cap' ∗
                  (LibcxxStringModeAt block rb.x0 bs isLong allocCap bufPtr ∗
                   ptsTo rb.x1 dq srcBs ∗ heapPre)) ?_
          refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
            (sepConj_mono (Entails.refl _) ?_))
          refine pure_sepConj_intro_left
            ⟨hX3, by omega, hX6, by omega, by omega, by omega, by rw [hReqEq]; exact hguard (by omega)⟩ ?_
          rw [hx0, hx7, hReqEq]
          refine sepConj_mono ?_ (Entails.refl _)
          cases isLong with
          | false =>
            exact libcxxStringCapLeAt_of_sso block rb.x0 bs (bs.length + srcBs.length)
          | true =>
            exact libcxxStringCapLeAt_of_long block rb.x0 bs bufPtr
              (by simp [stringModeUsableCap] at hgt; omega)
        · intro retPc
          refine sepConj_mono (Entails.refl _) ?_
          refine sepExists_elim fun rb'' => ?_
          refine Entails.trans ?_ (sepExists_intro _ rb'')
          dsimp only [libcxxStringGrowByAndReplaceCappedSpec]
          refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
            (sepConj_mono (Entails.refl _) ?_))
          rw [hx0, hx7, hX4, hX5, Nat.add_zero, List.take_length, List.drop_length, List.append_nil]
          sep_perm)
    have hStep := hRaw rb cap hsp hcap
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hStep)
    · dsimp only [stringAppendCstrRawSpec]
      refine Entails.trans (by sep_perm :
          _ ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
              (LibcxxStringModeAt block rb.x0 bs isLong allocCap bufPtr ∗
               ptsTo rb.x1 dq (srcBs ++ [0#8] ++ pad) ∗ heapPre)) ?_
      refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (sepConj_mono (Entails.refl _) ?_))
      exact pure_sepConj_intro_left ⟨rfl, rfl, hstr⟩ (Entails.refl _)
    · intro retPc
      refine sepConj_mono (Entails.refl _) ?_
      refine sepExists_elim fun rb' => ?_
      refine Entails.trans ?_ (sepExists_intro _ rb')
      dsimp only [stringAppendCstrRawSpec]
      refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (sepConj_mono (Entails.refl _) ?_))
      by_cases hfit : bs.length + srcBs.length ≤ stringModeUsableCap isLong allocCap
      · simp only [hfit, ↓reduceIte]
        cases isLong with
        | false =>
          simp only [LibcxxStringModeAt, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans (by sep_perm :
              _ ⊢ ⌜rb'.x0 = rb.x0⌝ ∗ LibcxxStringSsoAt rb.x0 (bs ++ srcBs) ∗
                  ptsTo rb.x1 dq (srcBs ++ [0#8] ++ pad) ∗ heapPre) ?_
          exact sepConj_mono (Entails.refl _)
            (sepConj_mono (libcxxStringAt_of_sso block rb.x0 _)
              (sepConj_mono (Entails.refl _) hheap))
        | true =>
          simp only [LibcxxStringModeAt, ↓reduceIte]
          refine Entails.trans (by sep_perm :
              _ ⊢ ⌜rb'.x0 = rb.x0⌝ ∗ LibcxxStringLongAt block rb.x0 (bs ++ srcBs) allocCap bufPtr ∗
                  ptsTo rb.x1 dq (srcBs ++ [0#8] ++ pad) ∗ heapPre) ?_
          exact sepConj_mono (Entails.refl _)
            (sepConj_mono (libcxxStringAt_of_long block rb.x0 _ allocCap bufPtr)
              (sepConj_mono (Entails.refl _) hheap))
      · simp only [hfit, ↓reduceIte]
        sep_perm
  refine Reaches.mono_pre (by sep_perm :
      _ ⊢ LibcxxStringAt block rb.x0 bs ∗
          (ptsTo rb.x1 dq (srcBs ++ [0#8] ++ pad) ∗ heapPre ∗
           ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) ?_
  unfold LibcxxStringAt
  rw [sepOr_sepConj_left]
  refine Reaches.or_left ?_ ?_
  · refine Reaches.mono_pre (by
      unfold LibcxxStringSsoAt
      sep_perm :
        _ ⊢ ⌜bs.length ≤ 22⌝ ∗
            (ptsToU8 rb.x0 .full (BitVec.ofNat 8 (bs.length * 2)) ∗
             ptsTo (rb.x0 + 1#64) .full bs ∗
             ptsToU8 (rb.x0 + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
             ptsToUninit (rb.x0 + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗
            (ptsTo rb.x1 dq (srcBs ++ [0#8] ++ pad) ∗ heapPre ∗
             ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) ?_
    refine Reaches.pure_left fun hSsoLen => ?_
    refine Reaches.mono_pre ?_ (hRun false 0 0#64 (fun _ => hSsoLen) (fun h => nomatch h))
    dsimp only [LibcxxStringModeAt]
    unfold LibcxxStringSsoAt
    exact sepConj_mono (pure_sepConj_intro_left hSsoLen (Entails.refl _)) (by sep_perm)
  · rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun allocCap => ?_
    rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun bufPtr => ?_
    refine Reaches.mono_pre (by
      unfold LibcxxStringLongAt
      sep_perm :
        _ ⊢ ⌜allocCap % 2 = 0 ∧ 24 ≤ allocCap ∧ bs.length < allocCap ∧ bufPtr ≠ 0#64 ∧
              bufPtr.toNat + allocCap ≤ USER_VA_LIMIT⌝ ∗
            (ptsToU64 rb.x0 .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
             ptsToU64 (rb.x0 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
             ptsToU64 (rb.x0 + 16#64) .full bufPtr ∗
             ptsTo bufPtr .full (bs ++ [0#8]) ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (allocCap - (bs.length + 1)) ∗
             block bufPtr allocCap) ∗
            (ptsTo rb.x1 dq (srcBs ++ [0#8] ++ pad) ∗ heapPre ∗
             ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) ?_
    refine Reaches.pure_left fun ⟨heven, hcapL, hlenL, hneL, hvaL⟩ => ?_
    refine Reaches.mono_pre ?_ (hRun true allocCap bufPtr (fun h => nomatch h) (fun _ => ⟨hcapL, hlenL, by omega⟩))
    dsimp only [LibcxxStringModeAt]
    unfold LibcxxStringLongAt
    exact sepConj_mono (pure_sepConj_intro_left ⟨heven, hcapL, hlenL, hneL, hvaL⟩ (Entails.refl _))
      (by sep_perm)

/-- Unified existential `FnSpecAt` contract for
    `std::__1::basic_string<char>::append(const char*)`. -/
theorem string_append_cstr_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (growStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_appendAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded string_std_1_basic_string_appendAtom pl)
    (hdef_grow : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      (strlenAlignedCallSpec dq srcBs pad).toAbiSpec)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq srcBs))
    (hgrow : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc") ctx
      (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr string_std_1_basic_string_appendAtom.id)
      (stringAppendCstrCallSpec heapPre heapPost block dq bs srcBs pad growGuard growStack) :=
  fnSpecAt_of_abiCallOk_c 2 1
    (string_append_cstr_abi_ok heapPre heapPost block dq bs srcBs pad growGuard growStack
      hcode hven hdef_grow hstrlen hmemmove hgrow hheap)

/-- Symbol-addressed `@[fn_spec]` theorem for
    `std::__1::basic_string<char>::append(const char*)`. -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKc"]
theorem string_append_cstr_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (growStack : Nat := 0)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKc" =
      pl.atomAddr string_std_1_basic_string_appendAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_appendAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded string_std_1_basic_string_appendAtom pl)
    (hdef_grow : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      (strlenAlignedCallSpec dq srcBs pad).toAbiSpec)
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq srcBs))
    (hgrow : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc") ctx
      (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEPKc")
      ctx (stringAppendCstrSpec heapPre heapPost block dq bs srcBs pad growGuard growStack) :=
  hsym ▸ string_append_cstr_abi_ok heapPre heapPost block dq bs srcBs pad growGuard growStack
    hcode hven hdef_grow hstrlen hmemmove hgrow hheap

end -- public section

/-! ## 4. V5 Tier-0 (`MidProg`) Proof of `basic_string<char>::insert(size_t, const char*, size_t)` -/

private theorem ptsTo_disjoint_src_not_in_tail
    {dataPtr srcPtr : BitVec 64} {dq : Dfrac} {bs srcBs : List (BitVec 8)} {pos : Nat}
    (hpos : pos < bs.length) (hsrc : 0 < srcBs.length) :
    (ptsTo dataPtr .full bs ∗ ptsTo srcPtr dq srcBs) ⊢
      (⌜¬ (srcPtr.ult (dataPtr + BitVec.ofNat 64 bs.length) = true ∧
           (dataPtr + BitVec.ofNat 64 pos).ule srcPtr = true)⌝ ∗
       ptsTo dataPtr .full bs ∗ ptsTo srcPtr dq srcBs) := by
  have hBsNe : bs ≠ [] := by intro h; simp [h] at hpos
  refine Entails.trans (sepConj_mono (AtomSep.assert_pure_left (ptsTo_va_bound hBsNe)) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜dataPtr.toNat + bs.length ≤ USER_VA_LIMIT⌝ ∗
          (ptsTo dataPtr .full bs ∗ ptsTo srcPtr dq srcBs)) ?_
  refine pure_sepConj_elim_left fun hDataVa => ?_
  by_cases hIn : srcPtr.ult (dataPtr + BitVec.ofNat 64 bs.length) = true ∧
      (dataPtr + BitVec.ofNat 64 pos).ule srcPtr = true
  · have hLt : srcPtr.toNat < dataPtr.toNat + bs.length := by
      have h1 := hIn.1
      rw [BitVec.ult_eq_decide, decide_eq_true_eq] at h1
      unfold USER_VA_LIMIT at hDataVa; bv_omega
    have hGe : dataPtr.toNat + pos ≤ srcPtr.toNat := by
      have h2 := hIn.2
      rw [BitVec.ule_eq_decide, decide_eq_true_eq] at h2
      unfold USER_VA_LIMIT at hDataVa; bv_omega
    let k : Nat := srcPtr.toNat - dataPtr.toNat
    have hk : k < bs.length := by omega
    have hAddr : dataPtr + BitVec.ofNat 64 k = srcPtr := by
      unfold USER_VA_LIMIT at hDataVa; bv_omega
    have hSplit : bs = bs.take k ++ ([bs[k]'hk] ++ bs.drop (k + 1)) := by
      have h1 := (List.take_append_drop k bs).symm
      rw [List.drop_eq_getElem_cons hk] at h1
      exact h1
    have hPts : ptsTo dataPtr .full bs =
        (ptsTo dataPtr .full (bs.take k) ∗
         ptsTo srcPtr .full [bs[k]'hk] ∗
         ptsTo (dataPtr + BitVec.ofNat 64 (k + 1)) .full (bs.drop (k + 1))) := by
      have hlenK : (bs.take k).length = k := by simp; omega
      have h64 : bs.length ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hDataVa; omega
      conv => lhs; rw [hSplit]
      rw [ptsTo_append (by simp [hlenK]; omega),
          ptsTo_append (by simp; omega)]
      rw [hlenK, hAddr]
      have hA2 : srcPtr + BitVec.ofNat 64 ([bs[k]'hk]).length = dataPtr + BitVec.ofNat 64 (k + 1) := by
        simp only [List.length_cons, List.length_nil]; unfold USER_VA_LIMIT at hDataVa; bv_omega
      rw [hA2]
    refine Entails.trans (by
      rw [hPts]
      sep_perm :
        _ ⊢ (ptsTo srcPtr .full [bs[k]'hk] ∗ ptsTo srcPtr dq srcBs) ∗
            (ptsTo dataPtr .full (bs.take k) ∗
             ptsTo (dataPtr + BitVec.ofNat 64 (k + 1)) .full (bs.drop (k + 1)))) ?_
    refine Entails.trans (sepConj_mono
      (ptsTo_disjoint_full (addr := srcPtr) (dq := dq) (bs1 := [bs[k]'hk]) (bs2 := srcBs)
        (by simp) hsrc) (Entails.refl _)) ?_
    exact pure_sepConj_elim_left False.elim
  · exact pure_sepConj_intro_left hIn (Entails.refl _)

private theorem writeSlice_insert_parts (bs pad : List (BitVec 8)) (pos srcLen : Nat)
    (hpos : pos < bs.length) (hsrc : 0 < srcLen) (hpad : pad.length = srcLen) :
    let moved := AtomSep.Pure.writeSlice (bs ++ pad) (pos + srcLen)
      (AtomSep.Pure.readSlice (bs ++ pad) pos (bs.length - pos))
    moved.length = bs.length + srcLen ∧
    moved.take pos = bs.take pos ∧
    ((moved.drop pos).take srcLen).length = srcLen ∧
    moved.drop (pos + srcLen) = bs.drop pos := by
  intro moved
  have hread : AtomSep.Pure.readSlice (bs ++ pad) pos (bs.length - pos) = bs.drop pos := by
    unfold AtomSep.Pure.readSlice
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp)]
    exact List.take_of_length_le (by simp)
  have hlen : moved.length = bs.length + srcLen := by
    simp [moved, AtomSep.Pure.writeSlice, hread, hpad]; omega
  refine ⟨hlen, ?_, ?_, ?_⟩
  · simp only [moved, AtomSep.Pure.writeSlice, hread]
    rw [List.take_append_of_le_length (by simp [hpad]; omega)]
    rw [List.take_append_of_le_length (by simp [hpad]; omega)]
    rw [List.take_take, Nat.min_eq_left (by omega)]
    exact List.take_append_of_le_length (by omega)
  · simp [hlen]; omega
  · simp only [moved, AtomSep.Pure.writeSlice, hread]
    have hpreLen : ((bs ++ pad).take (pos + srcLen)).length = pos + srcLen := by
      simp [hpad]; omega
    have hdropNil : (bs ++ pad).drop (pos + srcLen + (bs.drop pos).length) = [] := by
      apply List.drop_eq_nil_of_le
      simp [hpad]; omega
    rw [hdropNil, List.append_nil, List.drop_append_of_le_length (by omega)]
    rw [List.drop_eq_nil_of_le (by omega), List.nil_append]

private theorem ptsTo_split_three (base : BitVec 64) (xs : List (BitVec 8)) (a b : Nat)
    (hab : a ≤ b) (hb : b ≤ xs.length) (h64 : xs.length ≤ 2 ^ 64) :
    ptsTo base .full xs =
      (ptsTo base .full (xs.take a) ∗
       ptsTo (base + BitVec.ofNat 64 a) .full ((xs.drop a).take (b - a)) ∗
       ptsTo (base + BitVec.ofNat 64 b) .full (xs.drop b)) := by
  have h1 : xs = xs.take a ++ ((xs.drop a).take (b - a) ++ xs.drop b) := by
    have ha := (List.take_append_drop a xs).symm
    have hda := (List.take_append_drop (b - a) (xs.drop a)).symm
    rw [List.drop_drop, show a + (b - a) = b by omega] at hda
    rw [hda] at ha
    exact ha
  have hlenA : (xs.take a).length = a := by simp; omega
  have hlenM : ((xs.drop a).take (b - a)).length = b - a := by simp; omega
  conv => lhs; rw [h1]
  rw [ptsTo_append (by simp [hlenA, hlenM]; omega),
      ptsTo_append (by simp [hlenM]; omega)]
  rw [hlenA, hlenM]
  have haddr : base + BitVec.ofNat 64 a + BitVec.ofNat 64 (b - a) = base + BitVec.ofNat 64 b := by
    bv_omega
  rw [haddr]

private theorem ptsTo_join_strInsert (base : BitVec 64) (bs srcBs : List (BitVec 8)) (pos : Nat)
    (hpos : pos ≤ bs.length) (h64 : bs.length + srcBs.length ≤ 2 ^ 64) :
    (ptsTo base .full (bs.take pos) ∗
     ptsTo (base + BitVec.ofNat 64 pos) .full srcBs ∗
     ptsTo (base + BitVec.ofNat 64 (pos + srcBs.length)) .full (bs.drop pos)) =
    ptsTo base .full (strInsert bs pos srcBs) := by
  unfold strInsert
  have hlen1 : (bs.take pos).length = pos := by simp; omega
  have hlen2 : (bs.take pos ++ srcBs).length = pos + srcBs.length := by simp [hlen1]
  have h1 := ptsTo_append (addr := base) (dq := .full) (bs1 := bs.take pos) (bs2 := srcBs)
    (by simp [hlen1]; omega)
  have h2 := ptsTo_append (addr := base) (dq := .full) (bs1 := bs.take pos ++ srcBs)
    (bs2 := bs.drop pos) (by simp [hlen2]; omega)
  rw [hlen1] at h1
  rw [hlen2] at h2
  rw [h2, h1]
  simp only [sepConj_assoc]

private theorem ptsTo_sso_fast_insert_repack (sPtr : BitVec 64) (bs srcBs rest : List (BitVec 8))
    (pos : Nat) (hpos : pos ≤ bs.length) (hfit : bs.length + srcBs.length ≤ 22)
    (hrest : rest.length = 22 - (bs.length + srcBs.length)) :
    (ptsToU8 sPtr .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
     ptsTo (sPtr + 1#64) .full (bs.take pos) ∗
     ptsTo (sPtr + 1#64 + BitVec.ofNat 64 pos) .full srcBs ∗
     ptsTo (sPtr + 1#64 + BitVec.ofNat 64 (pos + srcBs.length)) .full (bs.drop pos) ∗
     ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗
     ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full rest) ⊢
    |==> LibcxxStringSsoAt sPtr (strInsert bs pos srcBs) := by
  have hInsLen : (strInsert bs pos srcBs).length = bs.length + srcBs.length := by
    unfold strInsert; simp; omega
  have hjoin := ptsTo_join_strInsert (sPtr + 1#64) bs srcBs pos hpos (by omega)
  have ha1 : sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length) =
      sPtr + BitVec.ofNat 64 ((strInsert bs pos srcBs).length + 1) := by
    rw [hInsLen]; bv_omega
  have ha2 : sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2) =
      sPtr + BitVec.ofNat 64 ((strInsert bs pos srcBs).length + 2) := by
    rw [hInsLen]
  refine Entails.trans (by
    have hPerm :
        (ptsToU8 sPtr .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
         ptsTo (sPtr + 1#64) .full (bs.take pos) ∗
         ptsTo (sPtr + 1#64 + BitVec.ofNat 64 pos) .full srcBs ∗
         ptsTo (sPtr + 1#64 + BitVec.ofNat 64 (pos + srcBs.length)) .full (bs.drop pos) ∗
         ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗
         ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full rest) =
        (ptsTo (sPtr + BitVec.ofNat 64 ((strInsert bs pos srcBs).length + 2)) .full rest ∗
         ptsToU8 sPtr .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
         (ptsTo (sPtr + 1#64) .full (bs.take pos) ∗
          ptsTo (sPtr + 1#64 + BitVec.ofNat 64 pos) .full srcBs ∗
          ptsTo (sPtr + 1#64 + BitVec.ofNat 64 (pos + srcBs.length)) .full (bs.drop pos)) ∗
         ptsToU8 (sPtr + BitVec.ofNat 64 ((strInsert bs pos srcBs).length + 1)) .full 0#8) := by
      rw [ha1, ha2]; simp only [sepConj_assoc]; exact by
        apply Eq.symm; ac_rfl
    rw [hPerm, hjoin]
    exact sepConj_mono (ptsTo_uninit_of_full _ rest) (Entails.refl _) :
      _ ⊢ |==> ptsToUninit (sPtr + BitVec.ofNat 64 ((strInsert bs pos srcBs).length + 2)) rest.length ∗
          (ptsToU8 sPtr .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
           ptsTo (sPtr + 1#64) .full (strInsert bs pos srcBs) ∗
           ptsToU8 (sPtr + BitVec.ofNat 64 ((strInsert bs pos srcBs).length + 1)) .full 0#8)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  unfold LibcxxStringSsoAt
  rw [hInsLen, hrest]
  exact pure_sepConj_intro_left hfit (by sep_perm)

private theorem ptsTo_long_fast_insert_repack {block : BitVec 64 → Nat → SepProp}
    {sPtr bufPtr : BitVec 64} {bs srcBs : List (BitVec 8)} {pos allocCap : Nat}
    (hpos : pos ≤ bs.length) (heven : allocCap % 2 = 0) (hcap : 24 ≤ allocCap)
    (hfit : bs.length + srcBs.length ≤ allocCap - 1) (hne : bufPtr ≠ 0#64)
    (hva : bufPtr.toNat + allocCap ≤ USER_VA_LIMIT) :
    (ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
     ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + srcBs.length)) ∗
     ptsToU64 (sPtr + 16#64) .full bufPtr ∗
     ptsTo bufPtr .full (bs.take pos) ∗
     ptsTo (bufPtr + BitVec.ofNat 64 pos) .full srcBs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 (pos + srcBs.length)) .full (bs.drop pos) ∗
     ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
       (allocCap - (bs.length + srcBs.length + 1)) ∗
     block bufPtr allocCap) ⊢
    LibcxxStringLongAt block sPtr (strInsert bs pos srcBs) allocCap bufPtr := by
  have hInsLen : (strInsert bs pos srcBs).length = bs.length + srcBs.length := by
    unfold strInsert; simp; omega
  have hbound : bs.length + srcBs.length + 1 ≤ 2 ^ 64 := by
    unfold USER_VA_LIMIT at hva; omega
  have hjoin := ptsTo_join_strInsert bufPtr bs srcBs pos hpos (by omega)
  have h2 : ptsTo bufPtr .full (strInsert bs pos srcBs) ∗
      ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 =
      ptsTo bufPtr .full (strInsert bs pos srcBs ++ [0#8]) := by
    have hp := ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := strInsert bs pos srcBs)
      (bs2 := [0#8]) (by simp [hInsLen]; omega)
    simpa [ptsToU8, hInsLen] using hp.symm
  unfold LibcxxStringLongAt
  refine pure_sepConj_intro_left ⟨heven, hcap, by rw [hInsLen]; omega, hne, hva⟩ ?_
  rw [hInsLen, ← h2, ← hjoin]
  sep_perm

private theorem insert_ptr_len_liveVeneers {ctx : SepProp} {pl : LinkPlacement}
    (hven_grow : pl.veneerAt string_std_1_basic_string_insertAtom.id 0x84 = none)
    (hven_mm1 : pl.veneerAt string_std_1_basic_string_insertAtom.id 0xc4 = none)
    (hven_mm2 : pl.veneerAt string_std_1_basic_string_insertAtom.id 0xd4 = none) :
    ctx ⊢ AtomLiveVeneersLoaded string_std_1_basic_string_insertAtom stringInsertPtrLen_hints pl := by
  have hEmp : emp ⊢ AtomLiveVeneersLoaded string_std_1_basic_string_insertAtom
      stringInsertPtrLen_hints pl :=
    atomLiveVeneersLoaded_of_relocs fun r hr _ hLive => by
      have hOffs : r.offset = 0x84 ∨ r.offset = 0xc4 ∨ r.offset = 0xd4 ∨ r.offset = 0x110 := by
        have hall : string_std_1_basic_string_insertAtom.relocs.all
            (fun r => r.offset == 0x84 || r.offset == 0xc4 ||
              r.offset == 0xd4 || r.offset == 0x110) = true := by decide
        have := List.all_eq_true.mp hall r hr
        simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using this
      rcases hOffs with h84 | hc4 | hd4 | h110
      · rw [h84]; exact hven_grow
      · rw [hc4]; exact hven_mm1
      · rw [hd4]; exact hven_mm2
      · rw [h110] at hLive
        have hDead : ¬ isLiveAtomOffset stringInsertPtrLen_hints 0x110 := by
          unfold isLiveAtomOffset; decide
        exact (hDead hLive).elim
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

private theorem insert_ptr_len_lower_l2_liveVeneers {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (growStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_insertAtom pl)
    (hven_grow : pl.veneerAt string_std_1_basic_string_insertAtom.id 0x84 = none)
    (hven_mm1 : pl.veneerAt string_std_1_basic_string_insertAtom.id 0xc4 = none)
    (hven_mm2 : pl.veneerAt string_std_1_basic_string_insertAtom.id 0xd4 = none)
    (hdef_grow : pl.undefWeak growByAndReplaceSym = false)
    (hGrowCall : ∀ (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      stringInsertPtrLen_ccTable.lookup 1 = some calleeCc →
      callConvToCallSig? calleeCc growStack .sysv = some sig →
      envCtx.calls 0 1 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr growByAndReplaceSym) (V4CallSpec.toCallSpec sig spec))
    (hMmCall : ∀ (calleeCc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      stringInsertPtrLen_ccTable.lookup 2 = some calleeCc →
      callConvToCallSig? calleeCc 0 .sysv = some sig →
      envCtx.calls 1 2 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "memmove") (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr string_std_1_basic_string_insertAtom.id) ctx envCtx
      stringInsertPtrLen_cc (64 + growStack) .sysv stringInsertPtrLen_l2 := by
  have hVen := insert_ptr_len_liveVeneers (ctx := ctx) hven_grow hven_mm1 hven_mm2
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d => if d.sym == 0 then growStack else 0
  have hLo1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    string_std_1_basic_string_insertAtom pl ctx stringInsertPtrLen_ccTable stringInsertPtrLen_cc
    stringInsertPtrLen_hints stringInsertPtrLen_l1 envCtx growStack calleeStack
    (by decide) (fun _ h => h) (by decide) hcode hVen stringInsertPtrLen_atom_ok
    (by
      intro d hd
      simp only [stringInsertPtrLen_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp [calleeStack])
    (by
      intro desc calleeCc sig spec hMem hLk hSig hCall
      simp only [stringInsertPtrLen_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · refine ⟨by simpa [LinkPlacement.isUndefWeakTarget, growByAndReplaceSym] using hdef_grow, ?_⟩
        simpa [LinkPlacement.resolveTarget, growByAndReplaceSym] using
          hGrowCall calleeCc sig spec hLk hSig hCall
      · refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget] using hMmCall calleeCc sig spec hLk hSig hCall)
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp
      (ProofLib.V4.pers_emp_persistent arm64V4Arch.logic) stringInsertPtrLen_l2 stringInsertPtrLen_l1 :=
    ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased emp
      (ProofLib.V4.pers_emp_persistent arm64V4Arch.logic)
      stringInsertPtrLen_l1 (ProofLib.V4.L2.L2Hints.canonical .erased [] [])
      (by simp [ProofLib.V4.L2.RodataCtxOk, ProofLib.V4.L2.L2Hints.canonical])
      (by simp [ProofLib.V4.L2.RawTableConsistent, ProofLib.V4.L2.rawTableLookup,
        ProofLib.V4.L2.L2Hints.canonical])
  have hLo2 := Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := stringInsertPtrLen_l2)
    (fnLo := stringInsertPtrLen_l1) rfl (affine_elim ctx) hRef hLo1
  have hSn : stringInsertPtrLen_hints.frameSize + growStack = 64 + growStack := by
    simp [stringInsertPtrLen_hints]
  simpa [hSn] using hLo2.forget

private def insertPtrLenProg : MidProg :=
  MidProg.add MidProg.empty 2 { fn := stringInsertPtrLen_l2, cc := 0 }

private def insertPtrLenSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr growByAndReplaceSym
  | 1 => pl.symAddr "memmove"
  | _ => pl.atomAddr string_std_1_basic_string_insertAtom.id

private def memmoveInBufV4Spec (ccId : CallConvId) (base : BitVec 64) (bufBs : List (BitVec 8))
    (dstOff srcOff : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 3 1
    (fun
      | [x0, x1, x2] =>
        ⌜x0 = base + BitVec.ofNat 64 dstOff ∧
          x1 = base + BitVec.ofNat 64 srcOff ∧
          dstOff + x2.toNat ≤ bufBs.length ∧
          srcOff + x2.toNat ≤ bufBs.length ∧
          x2.toNat < 2 ^ 63 ∧
          base.toNat + bufBs.length ≤ 2 ^ 64⌝ ∗
        ptsTo base .full bufBs
      | _ => ⌜False⌝)
    (fun
      | [x0, _, x2] => fun
        | [r0] =>
          ptsTo base .full
            (AtomSep.Pure.writeSlice bufBs dstOff
              (AtomSep.Pure.readSlice bufBs srcOff x2.toNat)) ∗
          ⌜r0 = x0⌝
        | _ => ⌜False⌝
      | _ => fun _ => ⌜False⌝)

private def growByAndReplaceCappedV4Spec (ccId : CallConvId) (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 8 0
    (fun
      | [x0, x1, x2, x3, x4, x5, x6, x7] =>
        ⌜x3.toNat = bs.length ∧
          x4.toNat + x5.toNat ≤ bs.length ∧
          x6.toNat = srcBs.length ∧
          bs.length - x5.toNat + srcBs.length ≤ x1.toNat + x2.toNat ∧
          22 < x1.toNat + x2.toNat ∧
          x1.toNat + x2.toNat < 2 ^ 64 ∧
          growGuard (x1.toNat + x2.toNat)⌝ ∗
        LibcxxStringCapLeAt block x0 bs (x1.toNat + x2.toNat) ∗
        ptsTo x7 dq srcBs ∗
        heapPre
      | _ => ⌜False⌝)
    (fun
      | [x0, _, _, _, x4, x5, _, x7] => fun
        | [] =>
          LibcxxStringAt block x0 (bs.take x4.toNat ++ srcBs ++ bs.drop (x4.toNat + x5.toNat)) ∗
          ptsTo x7 dq srcBs ∗
          heapPost
        | _ => ⌜False⌝
      | _ => fun _ => ⌜False⌝)

private def insertPtrLenEnv (pl : LinkPlacement) (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop) : Arm64EnvCtx :=
  { symAddr := insertPtrLenSymAddr pl
    calls := fun s ccId sp =>
      (s = 0 ∧ ccId = 1 ∧
        sp = growByAndReplaceCappedV4Spec 1 heapPre heapPost block dq bs srcBs growGuard) ∨
      (s = 1 ∧ ccId = 2 ∧
        (sp = memmoveUninitV4Spec 2 dq srcBs ∨
          ∃ base bufBs dstOff srcOff, sp = memmoveInBufV4Spec 2 base bufBs dstOff srcOff))
    callsInd := fun _ _ _ => False
    callConvs := stringInsertPtrLen_ccTable }

private def insertPtrLenV4Spec (ccId : CallConvId) (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop) : V4CallSpec SepProp :=
  mkV4GprSpec ccId 4 1
    (fun
      | [x0, x1, x2, x3] =>
        ⌜x1.toNat ≤ bs.length ∧
          x3.toNat = srcBs.length ∧
          (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
        LibcxxStringAt block x0 bs ∗
        ptsTo x2 dq srcBs ∗
        heapPre
      | _ => ⌜False⌝)
    (fun
      | [x0, x1, x2, _] => fun
        | [r0] =>
          ⌜r0 = x0⌝ ∗
          LibcxxStringAt block x0 (strInsert bs x1.toNat srcBs) ∗
          ptsTo x2 dq srcBs ∗
          heapPost
        | _ => ⌜False⌝
      | _ => fun _ => ⌜False⌝)

private theorem insert_ptr_len_wp_sso_blk6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs gapBs remSlack : List (BitVec 8)) (growGuard : Nat → Prop)
    (hheap : heapPre ⊢ heapPost)
    (sPtr pos srcPtr : BitVec 64) (nulByte : BitVec 8)
    (ab : AllocaId → BitVec 64)
    (hpos : pos.toNat ≤ bs.length) (hfit : bs.length + srcBs.length ≤ 22)
    (hgap : gapBs.length = srcBs.length)
    (hrem : remSlack.length = 22 - (bs.length + srcBs.length))
    (hsVa : sPtr.toNat + 24 ≤ USER_VA_LIMIT)
    (hSrcVa : srcPtr.toNat + srcBs.length ≤ USER_VA_LIMIT) :
    (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
     ptsTo (sPtr + 1#64) .full (bs.take pos.toNat) ∗
     ptsTo (sPtr + 1#64 + BitVec.ofNat 64 pos.toNat) .full gapBs ∗
     ptsTo (sPtr + 1#64 + BitVec.ofNat 64 (pos.toNat + srcBs.length)) .full (bs.drop pos.toNat) ∗
     ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nulByte ∗
     ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full remSlack ∗
     ptsTo srcPtr dq srcBs ∗
     heapPre) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased insertPtrLenProg
          (insertPtrLenEnv pl heapPre heapPost block dq bs srcBs growGuard)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (insertPtrLenEnv pl heapPre heapPost block dq bs srcBs growGuard)
        { tlsBase := 0#64 } stringInsertPtrLen_l2 ab
        (fun rets => |==> (emp ∗ matchGprList 1 rets fun
          | [r0] => ⌜r0 = sPtr⌝ ∗ LibcxxStringAt block sPtr (strInsert bs pos.toNat srcBs) ∗
              ptsTo srcPtr dq srcBs ∗ heapPost
          | _ => ⌜False⌝))
        (fun rets => |==> (emp ∗ matchGprList 1 rets fun
          | [r0] => ⌜r0 = sPtr⌝ ∗ LibcxxStringAt block sPtr (strInsert bs pos.toNat srcBs) ∗
              ptsTo srcPtr dq srcBs ∗ heapPost
          | _ => ⌜False⌝))
        (fun o _ => onExit o) 6
        [Val.int W.w64 (BitVec.ofNat 64 bs.length), Val.int W.w64 sPtr,
         Val.int W.w64 (BitVec.ofNat 64 srcBs.length), Val.int W.w64 pos,
         Val.int W.w64 srcPtr, Val.int W.w64 (sPtr + 1#64)] := by
  let ext := insertPtrLenEnv pl heapPre heapPost block dq bs srcBs growGuard
  have hlen : bs.length ≤ 22 := by omega
  have hPosBv : pos = BitVec.ofNat 64 pos.toNat := by bv_omega
  rw [show Val.int W.w64 pos = Val.int W.w64 (BitVec.ofNat 64 pos.toNat) from congrArg _ hPosBv]
  prog_steps_block
  have hCallMm2 : arm64V4Arch.hasCall ext 1 2 (memmoveUninitV4Spec 2 dq srcBs) :=
    Or.inr ⟨rfl, rfl, Or.inl rfl⟩
  refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (P := insertPtrLenProg) (ext := ext)
    (spec := memmoveUninitV4Spec 2 dq srcBs)
    (F := ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsTo (sPtr + 1#64) .full (bs.take pos.toNat) ∗
          ptsTo (sPtr + 1#64 + BitVec.ofNat 64 (pos.toNat + srcBs.length)) .full (bs.drop pos.toNat) ∗
          ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nulByte ∗
          ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full remSlack ∗
          heapPre) rfl hCallMm2 ?_ ?_
  · dsimp only [memmoveUninitV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList]
    have hLenEq : srcBs.length = (BitVec.ofNat 64 srcBs.length).toNat := by bv_omega
    have hDstVa : (sPtr + 1#64 + BitVec.ofNat 64 pos.toNat).toNat +
        (BitVec.ofNat 64 srcBs.length).toNat ≤ 2 ^ 64 := by
      unfold USER_VA_LIMIT at hsVa; bv_omega
    have hSrcVa2 : srcPtr.toNat + (BitVec.ofNat 64 srcBs.length).toNat ≤ 2 ^ 64 := by
      unfold USER_VA_LIMIT at hSrcVa; bv_omega
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo (sPtr + 1#64 + BitVec.ofNat 64 pos.toNat) .full gapBs ∗
            (ptsTo srcPtr dq srcBs ∗
             (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
              ptsTo (sPtr + 1#64) .full (bs.take pos.toNat) ∗
              ptsTo (sPtr + 1#64 + BitVec.ofNat 64 (pos.toNat + srcBs.length)) .full (bs.drop pos.toNat) ∗
              ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nulByte ∗
              ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full remSlack ∗
              heapPre))) ?_
    refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ gapBs) (Entails.refl _)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    have hUninitEq : ptsToUninit (sPtr + 1#64 + BitVec.ofNat 64 pos.toNat) gapBs.length =
        ptsToUninit (sPtr + 1#64 + BitVec.ofNat 64 pos.toNat) (BitVec.ofNat 64 srcBs.length).toNat := by
      rw [hgap, ← hLenEq]
    rw [hUninitEq]
    refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (sPtr + 1#64 + BitVec.ofNat 64 pos.toNat) (BitVec.ofNat 64 srcBs.length).toNat ∗
             ptsTo srcPtr dq srcBs) ∗
            (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
             ptsTo (sPtr + 1#64) .full (bs.take pos.toNat) ∗
             ptsTo (sPtr + 1#64 + BitVec.ofNat 64 (pos.toNat + srcBs.length)) .full (bs.drop pos.toNat) ∗
             ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nulByte ∗
             ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full remSlack ∗
             heapPre)) ?_
    exact sepConj_mono (pure_sepConj_intro_left ⟨hLenEq, hDstVa, hSrcVa2⟩ (Entails.refl _))
      (Entails.refl _)
  · intro rets
    dsimp only [memmoveUninitV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList]
    refine matchGprList_elim1_sep
      (P := fun r0 => ptsTo (sPtr + 1#64 + BitVec.ofNat 64 pos.toNat) .full srcBs ∗
        ptsTo srcPtr dq srcBs ∗ ⌜r0 = sPtr + 1#64 + BitVec.ofNat 64 pos.toNat⌝)
      (F := ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
            ptsTo (sPtr + 1#64) .full (bs.take pos.toNat) ∗
            ptsTo (sPtr + 1#64 + BitVec.ofNat 64 (pos.toNat + srcBs.length)) .full (bs.drop pos.toNat) ∗
            ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nulByte ∗
            ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full remSlack ∗
            heapPre)
      (Q := fun rets' => wpOps _ _ _ _ _ _ _ (rets'.reverse ++ _) _)
      fun r0 => ?_
    prog_steps_block
    have hTagZero := sso_tag_zext64_and1 bs.length hlen
    have hTagNe : ((BitVec.ofNat 8 (bs.length * 2)).zeroExtend 64 &&& 1#64 != 0#64) = false := by
      rw [hTagZero]; rfl
    simp only [hTagNe, Bool.false_eq_true, ↓reduceIte]
    have hNewLenBv : BitVec.ofNat 64 bs.length + BitVec.ofNat 64 srcBs.length =
        BitVec.ofNat 64 (bs.length + srcBs.length) := by bv_omega
    rw [show Val.int W.w64 (BitVec.ofNat 64 bs.length + BitVec.ofNat 64 srcBs.length) =
        Val.int W.w64 (BitVec.ofNat 64 (bs.length + srcBs.length)) from congrArg _ hNewLenBv]
    prog_steps
    dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64]
    rw [emp_sepConj]
    have hTagNew := sso_tag_lsl1_trunc8 (bs.length + srcBs.length) hfit
    rw [hTagNew]
    have hRepack := ptsTo_sso_fast_insert_repack sPtr bs srcBs remSlack pos.toNat hpos hfit hrem
    refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU8 sPtr .full (BitVec.ofNat 8 ((bs.length + srcBs.length) * 2)) ∗
             ptsTo (sPtr + 1#64) .full (bs.take pos.toNat) ∗
             ptsTo (sPtr + 1#64 + BitVec.ofNat 64 pos.toNat) .full srcBs ∗
             ptsTo (sPtr + 1#64 + BitVec.ofNat 64 (pos.toNat + srcBs.length)) .full (bs.drop pos.toNat) ∗
             ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗
             ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full remSlack) ∗
            (ptsTo srcPtr dq srcBs ∗ heapPre)) ?_
    refine Entails.trans (sepConj_mono hRepack (sepConj_mono (Entails.refl _) hheap)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine pure_sepConj_intro_left rfl ?_
    exact sepConj_mono (libcxxStringAt_of_sso block sPtr _) (Entails.refl _)

private theorem insert_ptr_len_wp_long_blk6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs gapBs : List (BitVec 8)) (growGuard : Nat → Prop)
    (hheap : heapPre ⊢ heapPost)
    (sPtr pos srcPtr bufPtr : BitVec 64) (allocCap : Nat) (nb : BitVec 8)
    (ab : AllocaId → BitVec 64)
    (heven : allocCap % 2 = 0) (hcap : 24 ≤ allocCap)
    (hpos : pos.toNat ≤ bs.length) (hfit : bs.length + srcBs.length ≤ allocCap - 1)
    (hgap : gapBs.length = srcBs.length)
    (hne : bufPtr ≠ 0#64) (hva : bufPtr.toNat + allocCap ≤ USER_VA_LIMIT)
    (hSrcVa : srcPtr.toNat + srcBs.length ≤ USER_VA_LIMIT) :
    (ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
     ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsToU64 (sPtr + 16#64) .full bufPtr ∗
     ptsTo bufPtr .full (bs.take pos.toNat) ∗
     ptsTo (bufPtr + BitVec.ofNat 64 pos.toNat) .full gapBs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 (pos.toNat + srcBs.length)) .full (bs.drop pos.toNat) ∗
     ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
       (allocCap - (bs.length + srcBs.length + 1)) ∗
     block bufPtr allocCap ∗
     ptsTo srcPtr dq srcBs ∗
     heapPre) ⊢
      wpBlockTerm
        (progArch arm64V4Arch .erased insertPtrLenProg
          (insertPtrLenEnv pl heapPre heapPost block dq bs srcBs growGuard)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (insertPtrLenEnv pl heapPre heapPost block dq bs srcBs growGuard)
        { tlsBase := 0#64 } stringInsertPtrLen_l2 ab
        (fun rets => |==> (emp ∗ matchGprList 1 rets fun
          | [r0] => ⌜r0 = sPtr⌝ ∗ LibcxxStringAt block sPtr (strInsert bs pos.toNat srcBs) ∗
              ptsTo srcPtr dq srcBs ∗ heapPost
          | _ => ⌜False⌝))
        (fun rets => |==> (emp ∗ matchGprList 1 rets fun
          | [r0] => ⌜r0 = sPtr⌝ ∗ LibcxxStringAt block sPtr (strInsert bs pos.toNat srcBs) ∗
              ptsTo srcPtr dq srcBs ∗ heapPost
          | _ => ⌜False⌝))
        (fun o _ => onExit o) 6
        [Val.int W.w64 (BitVec.ofNat 64 bs.length), Val.int W.w64 sPtr,
         Val.int W.w64 (BitVec.ofNat 64 srcBs.length), Val.int W.w64 pos,
         Val.int W.w64 srcPtr, Val.int W.w64 bufPtr] := by
  let ext := insertPtrLenEnv pl heapPre heapPost block dq bs srcBs growGuard
  have hPosBv : pos = BitVec.ofNat 64 pos.toNat := by bv_omega
  rw [show Val.int W.w64 pos = Val.int W.w64 (BitVec.ofNat 64 pos.toNat) from congrArg _ hPosBv]
  prog_steps_block
  have hCallMm2 : arm64V4Arch.hasCall ext 1 2 (memmoveUninitV4Spec 2 dq srcBs) :=
    Or.inr ⟨rfl, rfl, Or.inl rfl⟩
  refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (P := insertPtrLenProg) (ext := ext)
    (spec := memmoveUninitV4Spec 2 dq srcBs)
    (F := ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
          ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (sPtr + 16#64) .full bufPtr ∗
          ptsTo bufPtr .full (bs.take pos.toNat) ∗
          ptsTo (bufPtr + BitVec.ofNat 64 (pos.toNat + srcBs.length)) .full (bs.drop pos.toNat) ∗
          ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
            (allocCap - (bs.length + srcBs.length + 1)) ∗
          block bufPtr allocCap ∗
          heapPre) rfl hCallMm2 ?_ ?_
  · dsimp only [memmoveUninitV4Spec, mkV4GprSpec, envGetList, envGet, List.map,
      List.getD_cons_zero, List.getD_cons_succ, matchGprList]
    have hLenEq : srcBs.length = (BitVec.ofNat 64 srcBs.length).toNat := by
      unfold USER_VA_LIMIT at hSrcVa; bv_omega
    have hDstVa : (bufPtr + BitVec.ofNat 64 pos.toNat).toNat +
        (BitVec.ofNat 64 srcBs.length).toNat ≤ 2 ^ 64 := by
      unfold USER_VA_LIMIT at hva; bv_omega
    have hSrcVa2 : srcPtr.toNat + (BitVec.ofNat 64 srcBs.length).toNat ≤ 2 ^ 64 := by
      unfold USER_VA_LIMIT at hSrcVa; bv_omega
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo (bufPtr + BitVec.ofNat 64 pos.toNat) .full gapBs ∗
            (ptsTo srcPtr dq srcBs ∗
             ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
             ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
             ptsToU64 (sPtr + 16#64) .full bufPtr ∗
             ptsTo bufPtr .full (bs.take pos.toNat) ∗
             ptsTo (bufPtr + BitVec.ofNat 64 (pos.toNat + srcBs.length)) .full (bs.drop pos.toNat) ∗
             ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
               (allocCap - (bs.length + srcBs.length + 1)) ∗
             block bufPtr allocCap ∗
             heapPre)) ?_
    refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ gapBs) (Entails.refl _)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    have hUninitEq : ptsToUninit (bufPtr + BitVec.ofNat 64 pos.toNat) gapBs.length =
        ptsToUninit (bufPtr + BitVec.ofNat 64 pos.toNat) (BitVec.ofNat 64 srcBs.length).toNat := by
      rw [hgap, ← hLenEq]
    rw [hUninitEq]
    refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (bufPtr + BitVec.ofNat 64 pos.toNat) (BitVec.ofNat 64 srcBs.length).toNat ∗
             ptsTo srcPtr dq srcBs) ∗
            (ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
             ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
             ptsToU64 (sPtr + 16#64) .full bufPtr ∗
             ptsTo bufPtr .full (bs.take pos.toNat) ∗
             ptsTo (bufPtr + BitVec.ofNat 64 (pos.toNat + srcBs.length)) .full (bs.drop pos.toNat) ∗
             ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
               (allocCap - (bs.length + srcBs.length + 1)) ∗
             block bufPtr allocCap ∗
             heapPre)) ?_
    exact sepConj_mono (pure_sepConj_intro_left ⟨hLenEq, hDstVa, hSrcVa2⟩ (Entails.refl _))
      (Entails.refl _)
  · intro rets
    dsimp only [memmoveUninitV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList]
    refine matchGprList_elim1_sep
      (P := fun r0 => ptsTo (bufPtr + BitVec.ofNat 64 pos.toNat) .full srcBs ∗
        ptsTo srcPtr dq srcBs ∗ ⌜r0 = bufPtr + BitVec.ofNat 64 pos.toNat⌝)
      (F := ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
            ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (sPtr + 16#64) .full bufPtr ∗
            ptsTo bufPtr .full (bs.take pos.toNat) ∗
            ptsTo (bufPtr + BitVec.ofNat 64 (pos.toNat + srcBs.length)) .full (bs.drop pos.toNat) ∗
            ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
              (allocCap - (bs.length + srcBs.length + 1)) ∗
            block bufPtr allocCap ∗
            heapPre)
      (Q := fun rets' => wpOps _ _ _ _ _ _ _ (rets'.reverse ++ _) _)
      fun r0 => ?_
    prog_steps_block
    have hByte64 := long_cap_byte0_zext64_and1 allocCap
    have hByte64Ne : ((((BitVec.ofNat 64 allocCap ||| 1#64).truncate 8).zeroExtend 64) &&& 1#64 != 0#64) = true := by
      rw [hByte64]; rfl
    simp only [hByte64Ne, ↓reduceIte]
    have hNewLenBv : BitVec.ofNat 64 bs.length + BitVec.ofNat 64 srcBs.length =
        BitVec.ofNat 64 (bs.length + srcBs.length) := by bv_omega
    rw [show Val.int W.w64 (BitVec.ofNat 64 bs.length + BitVec.ofNat 64 srcBs.length) =
        Val.int W.w64 (BitVec.ofNat 64 (bs.length + srcBs.length)) from congrArg _ hNewLenBv]
    prog_steps
    dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64]
    rw [emp_sepConj]
    refine Entails.trans (pure_sepConj_intro_left rfl ?_) (bupd_intro _)
    refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
             ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 (bs.length + srcBs.length)) ∗
             ptsToU64 (sPtr + 16#64) .full bufPtr ∗
             ptsTo bufPtr .full (bs.take pos.toNat) ∗
             ptsTo (bufPtr + BitVec.ofNat 64 pos.toNat) .full srcBs ∗
             ptsTo (bufPtr + BitVec.ofNat 64 (pos.toNat + srcBs.length)) .full (bs.drop pos.toNat) ∗
             ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full 0#8 ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
               (allocCap - (bs.length + srcBs.length + 1)) ∗
             block bufPtr allocCap) ∗
            (ptsTo srcPtr dq srcBs ∗ heapPre)) ?_
    exact sepConj_mono
      (Entails.trans (ptsTo_long_fast_insert_repack hpos heven hcap hfit hne hva)
        (libcxxStringAt_of_long block sPtr _ allocCap bufPtr))
      (sepConj_mono (Entails.refl _) hheap)

private theorem insert_ptr_len_wp_sso {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8)) (growGuard : Nat → Prop)
    (hheap : heapPre ⊢ heapPost)
    (sPtr pos srcPtr n : BitVec 64)
    (hpos : pos.toNat ≤ bs.length) (hn : n.toNat = srcBs.length)
    (hguard : 22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length)) :
    (LibcxxStringSsoAt sPtr bs ∗ ptsTo srcPtr dq srcBs ∗ heapPre) ⊢
      wpProgCall arm64V4Arch .erased insertPtrLenProg
        (insertPtrLenEnv pl heapPre heapPost block dq bs srcBs growGuard)
        { tlsBase := 0#64 } (fun o _ => onExit o) 2 0
        [Val.int W.w64 sPtr, Val.int W.w64 pos, Val.int W.w64 srcPtr, Val.int W.w64 n]
        (fun rets => matchGprList 1 rets fun
          | [r0] =>
            ⌜r0 = sPtr⌝ ∗
            LibcxxStringAt block sPtr (strInsert bs pos.toNat srcBs) ∗
            ptsTo srcPtr dq srcBs ∗
            heapPost
          | _ => ⌜False⌝) := by
  let ext := insertPtrLenEnv pl heapPre heapPost block dq bs srcBs growGuard
  have hnBv : n = BitVec.ofNat 64 srcBs.length := by rw [← hn]; bv_omega
  subst hnBv
  -- Unpack SSO & materialize slack bytes
  unfold LibcxxStringSsoAt
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜bs.length ≤ 22⌝ ∗
          ptsToUninit (sPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
          (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
           ptsTo (sPtr + 1#64) .full bs ∗
           ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
           ptsTo srcPtr dq srcBs ∗ heapPre)) ?_
  refine pure_sepConj_elim_left fun hlen => ?_
  refine wpProgCall_materialize_uninit arm64V4Arch .erased insertPtrLenProg ext { tlsBase := 0#64 }
    (fun o _ => onExit o) 2 0 _ _ (sPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) _
    fun slackBs hslack => ?_
  let raw24 : List (BitVec 8) := [BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slackBs
  have hrawLen : raw24.length = 24 := by simp [raw24, hslack]; omega
  have hraw24Eq :
      (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
       ptsTo (sPtr + 1#64) .full bs ∗
       ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
       ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slackBs) =
      ptsTo sPtr .full raw24 :=
    ptsTo_sso_assemble_24 sPtr bs slackBs hlen hslack
  have h3words := ptsTo_24_to_u64x3 sPtr raw24 hrawLen
  -- Extract VA bound on `sPtr`
  have hRawNe : raw24 ≠ [] := by simp [raw24]
  refine Entails.trans (by
    have hPerm :
        (ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slackBs ∗
         (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
          ptsTo (sPtr + 1#64) .full bs ∗
          ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
          ptsTo srcPtr dq srcBs ∗ heapPre)) =
        (ptsTo sPtr .full raw24 ∗ ptsTo srcPtr dq srcBs ∗ heapPre) := by
      rw [← hraw24Eq]; simp only [sepConj_assoc]; exact by apply Eq.symm; ac_rfl
    change (ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slackBs ∗
            (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
             ptsTo (sPtr + 1#64) .full bs ∗
             ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
             ptsTo srcPtr dq srcBs ∗ heapPre)) ⊢ _
    rw [hPerm]
    exact sepConj_mono (AtomSep.assert_pure_left (ptsTo_va_bound hRawNe)) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜sPtr.toNat + raw24.length ≤ USER_VA_LIMIT⌝ ∗
          ptsTo sPtr .full raw24 ∗ ptsTo srcPtr dq srcBs ∗ heapPre) ?_
  refine pure_sepConj_elim_left fun hsVa => ?_
  rw [hrawLen] at hsVa
  refine wpProgCall_enter (A := arm64V4Arch) (P := insertPtrLenProg) (sym := 2)
    (mf := { fn := stringInsertPtrLen_l2, cc := 0 }) rfl rfl fun ab _ => ?_
  dsimp only [midAllocaRes, allocaRes, stringInsertPtrLen_l2]
  change (ptsTo sPtr .full raw24 ∗ ptsTo srcPtr dq srcBs ∗ heapPre) ∗ emp ⊢ _
  rw [sepConj_emp]
  refine Entails.trans (by rw [h3words]; exact Entails.refl _) ?_
  have hrawCons : raw24 = BitVec.ofNat 8 (bs.length * 2) :: (bs ++ [0#8] ++ slackBs) := by
    simp [raw24]
  have hrawTailLen : 7 ≤ (bs ++ [0#8] ++ slackBs).length := by simp [hslack]; omega
  have hw0Bit0 : (Arm64.word64OfBytesLE raw24 0 &&& 1#64) = 0#64 := by
    rw [hrawCons]; exact word64OfBytesLE_sso_tag_bit0 bs.length hlen _ hrawTailLen
  have hb0Trunc : (Arm64.word64OfBytesLE raw24 0).truncate 8 = BitVec.ofNat 8 (bs.length * 2) := by
    rw [hrawCons]; exact word64OfBytesLE_cons_low_byte (BitVec.ofNat 8 (bs.length * 2)) _ hrawTailLen
  have hb0And1 : (((Arm64.word64OfBytesLE raw24 0).truncate 8).zeroExtend 32 &&& 1#32) = 0#32 := by
    rw [hb0Trunc]; exact sso_tag_zext32_and1 bs.length hlen
  have hb0Lsr1 : (((Arm64.word64OfBytesLE raw24 0).truncate 8).zeroExtend 64 >>> (1 : Nat)) =
      BitVec.ofNat 64 bs.length := by
    rw [hb0Trunc]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.shiftRight_eq_div_pow]; omega
  -- Block 0: bounds check `pos ≤ bs.length`
  prog_steps_block
  simp only [hb0And1, hb0Lsr1, beq_self_eq_true, ↓reduceIte]
  have hNotOob : ((BitVec.ofNat 64 bs.length).ult pos) = false := by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]; bv_omega
  simp only [hNotOob, Bool.false_eq_true, ↓reduceIte]
  -- Block 1: capacity check `srcBs.length ≤ 22 - bs.length`
  prog_steps_block
  have hb0And1_64 :
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 (Arm64.word64OfBytesLE raw24 0))) &&&
        1#32) = 0#32 := by
    have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 (Arm64.word64OfBytesLE raw24 0))) =
        BitVec.zeroExtend 32 (BitVec.truncate 8 (Arm64.word64OfBytesLE raw24 0)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
    rw [h1]; exact hb0And1
  simp only [hb0And1_64, beq_self_eq_true, ↓reduceIte]
  have hSub22 : 22#64 - BitVec.ofNat 64 bs.length = BitVec.ofNat 64 (22 - bs.length) := by bv_omega
  by_cases hEmpty : srcBs.length = 0
  · -- `srcBs = []`: fits in SSO (`22`), `cbz` returns immediately
    have hSrcNil : srcBs = [] := List.eq_nil_of_length_eq_zero hEmpty
    have hUle : ((BitVec.ofNat 64 srcBs.length).ule (22#64 - BitVec.ofNat 64 bs.length)) = true := by
      rw [hSub22, hEmpty, BitVec.ule_eq_decide, decide_eq_true_eq]; bv_omega
    simp only [hUle, ↓reduceIte]
    prog_steps_block
    have hEq0 : (BitVec.ofNat 64 srcBs.length == 0#64) = true := by rw [hEmpty]; decide
    simp only [hEq0, ↓reduceIte]
    prog_steps
    dsimp only [matchGprList, midAllocaRes]
    change _ ⊢ |==> (emp ∗ (⌜sPtr = sPtr⌝ ∗ LibcxxStringAt block sPtr (strInsert bs pos.toNat srcBs) ∗
      ptsTo srcPtr dq srcBs ∗ heapPost))
    rw [emp_sepConj, hSrcNil]
    have hInsNil : strInsert bs pos.toNat [] = bs := by
      simp [strInsert]
    rw [hInsNil]
    refine Entails.trans (by
      rw [← h3words, ← hraw24Eq]
      sep_perm :
        _ ⊢ ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slackBs ∗
            (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
             ptsTo (sPtr + 1#64) .full bs ∗
             ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
             ptsTo srcPtr dq [] ∗ heapPre)) ?_
    refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ slackBs) (Entails.refl _)) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine pure_sepConj_intro_left rfl ?_
    rw [hslack]
    refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
             ptsTo (sPtr + 1#64) .full bs ∗
             ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
             ptsToUninit (sPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗
            (ptsTo srcPtr dq [] ∗ heapPre)) ?_
    exact sepConj_mono
      (Entails.trans (pure_sepConj_intro_left hlen (Entails.refl _)) (libcxxStringAt_of_sso block sPtr bs))
      (sepConj_mono (Entails.refl _) hheap)
  · -- `0 < srcBs.length`: extract `srcPtr` VA bound from `ptsTo srcPtr dq srcBs`
    have hSrcPos : 0 < srcBs.length := Nat.pos_of_ne_zero hEmpty
    have hSrcNe : srcBs ≠ [] := by intro h; simp [h] at hSrcPos
    refine Entails.trans (sepConj_mono (Entails.refl _)
      (sepConj_mono (AtomSep.assert_pure_left (ptsTo_va_bound hSrcNe)) (Entails.refl _))) ?_
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜srcPtr.toNat + srcBs.length ≤ USER_VA_LIMIT⌝ ∗
            (ptsToU64 sPtr .full (Arm64.word64OfBytesLE raw24 0) ∗
             ptsToU64 (sPtr + 8#64) .full (Arm64.word64OfBytesLE raw24 8) ∗
             ptsToU64 (sPtr + 16#64) .full (Arm64.word64OfBytesLE raw24 16)) ∗
            ptsTo srcPtr dq srcBs ∗ heapPre) ?_
    refine pure_sepConj_elim_left fun hSrcVa => ?_
    by_cases hfit : bs.length + srcBs.length ≤ 22
    · -- Fast SSO path (`bs.length + srcBs.length ≤ 22`, `0 < srcBs.length`)
      have hUle : ((BitVec.ofNat 64 srcBs.length).ule (22#64 - BitVec.ofNat 64 bs.length)) = true := by
        rw [hSub22, BitVec.ule_eq_decide, decide_eq_true_eq]
        unfold USER_VA_LIMIT at hSrcVa; bv_omega
      simp only [hUle, ↓reduceIte]
      prog_steps_block
      have hNe0 : (BitVec.ofNat 64 srcBs.length == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; apply hEmpty
        have : (BitVec.ofNat 64 srcBs.length).toNat = 0 := by rw [h]; rfl
        unfold USER_VA_LIMIT at hSrcVa; rw [BitVec.toNat_ofNat] at this; omega
      simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
      -- Block 4: compute `dataPtr = sPtr + 1`, compare `bs.length == pos`
      prog_steps_block
      have hCsincFalse : (0#64 != 0#64) = false := rfl
      simp only [hw0Bit0, hCsincFalse, Bool.false_eq_true, ↓reduceIte]
      by_cases hPosEq : pos.toNat = bs.length
      · -- `pos = bs.length`: jumps directly to Block 6!
        have hEqPos : (BitVec.ofNat 64 bs.length == pos) = true := by
          rw [beq_iff_eq]; bv_omega
        simp only [hEqPos, ↓reduceIte]
        have hRawParts := ptsTo_sso_split_for_append sPtr bs slackBs srcBs.length hSrcPos hfit hslack
        have hovLen : ([0#8] ++ slackBs.take (srcBs.length - 1)).length = srcBs.length := by
          simp [hslack]; omega
        have hremLen : (slackBs.drop srcBs.length).length = 22 - (bs.length + srcBs.length) := by
          simp [hslack]; omega
        refine Entails.trans (by
          rw [← h3words]
          change (ptsTo sPtr .full ([BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slackBs) ∗
            ptsTo srcPtr dq srcBs ∗ heapPre) ⊢ _
          rw [hRawParts]
          sep_perm :
            _ ⊢ ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                ptsTo (sPtr + 1#64) .full bs ∗
                ptsTo (sPtr + 1#64 + BitVec.ofNat 64 bs.length) .full
                  ([0#8] ++ slackBs.take (srcBs.length - 1)) ∗
                emp ∗
                ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full
                  (slackBs[srcBs.length - 1]'(by omega)) ∗
                ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full
                  (slackBs.drop srcBs.length) ∗
                ptsTo srcPtr dq srcBs ∗ heapPre) ?_
        have hTake2 : bs.take pos.toNat = bs := List.take_of_length_le (by omega)
        have hDrop2 : bs.drop pos.toNat = [] := List.drop_eq_nil_of_le (by omega)
        have hGoal := insert_ptr_len_wp_sso_blk6 (onExit := onExit) (pl := pl)
          heapPre heapPost block dq bs srcBs ([0#8] ++ slackBs.take (srcBs.length - 1))
          (slackBs.drop srcBs.length) growGuard hheap sPtr pos srcPtr
          (slackBs[srcBs.length - 1]'(by omega)) ab hpos hfit hovLen hremLen hsVa hSrcVa
        rw [hTake2, hDrop2, ptsTo_nil, hPosEq] at hGoal
        rw [hPosEq]
        exact hGoal
      · -- `pos < bs.length`: Block 5 alias check + Call 1 `memmove` -> Block 6!
        have hPosLt : pos.toNat < bs.length := by omega
        have hNePos : (BitVec.ofNat 64 bs.length == pos) = false := by
          rw [beq_eq_false_iff_ne]; intro h; apply hPosEq
          have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat] at this; omega
        simp only [hNePos, Bool.false_eq_true, ↓reduceIte]
        -- Extract disjointness `srcPtr ∉ [sPtr + 1 + pos, sPtr + 1 + bs.length)` BEFORE Block 5!
        have hRawParts := ptsTo_sso_split_for_append sPtr bs slackBs srcBs.length hSrcPos hfit hslack
        refine Entails.trans (by
          rw [← h3words]
          change (ptsTo sPtr .full ([BitVec.ofNat 8 (bs.length * 2)] ++ bs ++ [0#8] ++ slackBs) ∗
            ptsTo srcPtr dq srcBs ∗ heapPre) ⊢ _
          rw [hRawParts]
          sep_perm :
            _ ⊢ (ptsTo (sPtr + 1#64) .full bs ∗ ptsTo srcPtr dq srcBs) ∗
                (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                 ptsTo (sPtr + 1#64 + BitVec.ofNat 64 bs.length) .full
                   ([0#8] ++ slackBs.take (srcBs.length - 1)) ∗
                 ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full
                   (slackBs[srcBs.length - 1]'(by omega)) ∗
                 ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full
                   (slackBs.drop srcBs.length) ∗ heapPre)) ?_
        refine Entails.trans (sepConj_mono
          (ptsTo_disjoint_src_not_in_tail (dataPtr := sPtr + 1#64) hPosLt hSrcPos) (Entails.refl _)) ?_
        refine Entails.trans (by sep_perm :
            _ ⊢ ⌜¬ (srcPtr.ult (sPtr + 1#64 + BitVec.ofNat 64 bs.length) = true ∧
                    (sPtr + 1#64 + BitVec.ofNat 64 pos.toNat).ule srcPtr = true)⌝ ∗
                ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                ptsTo (sPtr + 1#64) .full bs ∗
                ptsTo (sPtr + 1#64 + BitVec.ofNat 64 bs.length) .full
                  ([0#8] ++ slackBs.take (srcBs.length - 1)) ∗
                ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full
                  (slackBs[srcBs.length - 1]'(by omega)) ∗
                ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full
                  (slackBs.drop srcBs.length) ∗
                ptsTo srcPtr dq srcBs ∗ heapPre) ?_
        refine pure_sepConj_elim_left fun hNotInTail => ?_
        -- Block 5: step pure alias check up to Call 1 `memmove`
        have hPosBv : pos = BitVec.ofNat 64 pos.toNat := by bv_omega
        rw [show Val.int W.w64 pos = Val.int W.w64 (BitVec.ofNat 64 pos.toNat) from congrArg _ hPosBv]
        prog_steps_block
        have hAliasFalse :
            (if srcPtr.ult (sPtr + 1#64 + BitVec.ofNat 64 bs.length) = true then
              (sPtr + 1#64 + BitVec.ofNat 64 pos.toNat).ule srcPtr
            else false) = false := by
          cases h1 : srcPtr.ult (sPtr + 1#64 + BitVec.ofNat 64 bs.length) with
          | false => rfl
          | true =>
            cases h2 : (sPtr + 1#64 + BitVec.ofNat 64 pos.toNat).ule srcPtr with
            | false => rfl
            | true => exact absurd ⟨h1, h2⟩ hNotInTail
        simp only [hAliasFalse, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
        -- Join `bs` and `ovBs` into `bufBs = bs ++ ovBs` for Call 1 `memmoveInBufSpec`
        let ovBs : List (BitVec 8) := [0#8] ++ slackBs.take (srcBs.length - 1)
        have hovLen : ovBs.length = srcBs.length := by simp [ovBs, hslack]; omega
        let bufBs : List (BitVec 8) := bs ++ ovBs
        have hbufLen : bufBs.length = bs.length + srcBs.length := by simp [bufBs, hovLen]
        have hJoinBuf : ptsTo (sPtr + 1#64) .full bs ∗
            ptsTo (sPtr + 1#64 + BitVec.ofNat 64 bs.length) .full ovBs =
            ptsTo (sPtr + 1#64) .full bufBs :=
          (ptsTo_append (addr := sPtr + 1#64) (dq := .full) (bs1 := bs) (bs2 := ovBs)
            (by omega)).symm
        have hCallMm1 : arm64V4Arch.hasCall ext 1 2
            (memmoveInBufV4Spec 2 (sPtr + 1#64) bufBs (pos.toNat + srcBs.length) pos.toNat) :=
          Or.inr ⟨rfl, rfl, Or.inr ⟨sPtr + 1#64, bufBs, pos.toNat + srcBs.length, pos.toNat, rfl⟩⟩
        refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (P := insertPtrLenProg) (ext := ext)
          (spec := memmoveInBufV4Spec 2 (sPtr + 1#64) bufBs (pos.toNat + srcBs.length) pos.toNat)
          (F := ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full
                  (slackBs[srcBs.length - 1]'(by omega)) ∗
                ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full
                  (slackBs.drop srcBs.length) ∗
                ptsTo srcPtr dq srcBs ∗ heapPre) rfl hCallMm1 ?_ ?_
        · refine Entails.trans ?_ (bupd_intro _)
          dsimp only [memmoveInBufV4Spec, mkV4GprSpec, envGetList, envGet, List.map,
            List.getD_cons_zero, List.getD_cons_succ, matchGprList]
          have hSubLen : (BitVec.ofNat 64 bs.length - pos).toNat =
              bs.length - pos.toNat := by bv_omega
          have hDstEq : sPtr + 1#64 + BitVec.ofNat 64 pos.toNat + BitVec.ofNat 64 srcBs.length =
              sPtr + 1#64 + BitVec.ofNat 64 (pos.toNat + srcBs.length) := by bv_omega
          have hBufVa : (sPtr + 1#64).toNat + bufBs.length ≤ 2 ^ 64 := by
            unfold USER_VA_LIMIT at hsVa; rw [hbufLen]; bv_omega
          refine Entails.trans (by
            have hPerm :
                (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                 ptsTo (sPtr + 1#64) .full bs ∗
                 ptsTo (sPtr + 1#64 + BitVec.ofNat 64 bs.length) .full ovBs ∗
                 ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full
                   (slackBs[srcBs.length - 1]'(by omega)) ∗
                 ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full
                   (slackBs.drop srcBs.length) ∗
                 ptsTo srcPtr dq srcBs ∗ heapPre) =
                ((ptsTo (sPtr + 1#64) .full bs ∗
                  ptsTo (sPtr + 1#64 + BitVec.ofNat 64 bs.length) .full ovBs) ∗
                 (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                  ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full
                    (slackBs[srcBs.length - 1]'(by omega)) ∗
                  ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full
                    (slackBs.drop srcBs.length) ∗
                  ptsTo srcPtr dq srcBs ∗ heapPre)) := by
              simp only [sepConj_assoc]; exact by apply Eq.symm; ac_rfl
            rw [hPerm, hJoinBuf]
            exact Entails.refl _) ?_
          exact sepConj_mono (pure_sepConj_intro_left
            ⟨hDstEq, rfl, by omega, by omega, by omega, hBufVa⟩ (Entails.refl _)) (Entails.refl _)
        · intro rets
          dsimp only [memmoveInBufV4Spec, mkV4GprSpec, envGetList, envGet, List.map,
            List.getD_cons_zero, List.getD_cons_succ, matchGprList]
          have hSubLen : (BitVec.ofNat 64 bs.length - pos).toNat =
              bs.length - pos.toNat := by bv_omega
          let moved := AtomSep.Pure.writeSlice bufBs (pos.toNat + srcBs.length)
            (AtomSep.Pure.readSlice bufBs pos.toNat (bs.length - pos.toNat))
          refine matchGprList_elim1_sep
            (P := fun r0 => ptsTo (sPtr + 1#64) .full
                (AtomSep.Pure.writeSlice bufBs (pos.toNat + srcBs.length)
                  (AtomSep.Pure.readSlice bufBs pos.toNat
                    (BitVec.ofNat 64 bs.length - pos).toNat)) ∗
              ⌜r0 = sPtr + 1#64 + BitVec.ofNat 64 pos.toNat + BitVec.ofNat 64 srcBs.length⌝)
            (F := ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                  ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full
                    (slackBs[srcBs.length - 1]'(by omega)) ∗
                  ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full
                    (slackBs.drop srcBs.length) ∗
                  ptsTo srcPtr dq srcBs ∗ heapPre)
            (Q := fun rets' => wpOps _ _ _ _ _ _ _ (rets'.reverse ++ _) _)
            fun r0 => ?_
          rw [hSubLen]
          have ⟨hMlen, hMtake, hMgap, hMdrop⟩ :=
            writeSlice_insert_parts bs ovBs pos.toNat srcBs.length hPosLt hSrcPos hovLen
          have hSplitMoved := ptsTo_split_three (sPtr + 1#64) moved pos.toNat (pos.toNat + srcBs.length)
            (by omega) (by rw [show moved.length = bs.length + srcBs.length from hMlen]; omega)
            (by rw [show moved.length = bs.length + srcBs.length from hMlen]; unfold USER_VA_LIMIT at hsVa; bv_omega)
          have hSubDiff : pos.toNat + srcBs.length - pos.toNat = srcBs.length := by omega
          rw [hSubDiff, hMtake, hMdrop] at hSplitMoved
          prog_term
          dsimp only [wpTerm, envGetList, envGet, List.map, List.getD, Option.getD]
          have hremLen : (slackBs.drop srcBs.length).length = 22 - (bs.length + srcBs.length) := by
            simp [hslack]; omega
          refine Entails.trans (by
            change ((ptsTo (sPtr + 1#64) .full moved ∗ _) ∗ _) ⊢ _
            rw [hSplitMoved]
            sep_perm :
              _ ⊢ ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                  ptsTo (sPtr + 1#64) .full (bs.take pos.toNat) ∗
                  ptsTo (sPtr + 1#64 + BitVec.ofNat 64 pos.toNat) .full
                    ((moved.drop pos.toNat).take srcBs.length) ∗
                  ptsTo (sPtr + 1#64 + BitVec.ofNat 64 (pos.toNat + srcBs.length)) .full
                    (bs.drop pos.toNat) ∗
                  ptsToU8 (sPtr + 1#64 + BitVec.ofNat 64 (bs.length + srcBs.length)) .full
                    (slackBs[srcBs.length - 1]'(by omega)) ∗
                  ptsTo (sPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 2)) .full
                    (slackBs.drop srcBs.length) ∗
                  ptsTo srcPtr dq srcBs ∗ heapPre) ?_
          rw [show Val.int W.w64 (BitVec.ofNat 64 pos.toNat) = Val.int W.w64 pos from congrArg _ hPosBv.symm]
          exact insert_ptr_len_wp_sso_blk6 (onExit := onExit) (pl := pl)
            heapPre heapPost block dq bs srcBs ((moved.drop pos.toNat).take srcBs.length)
            (slackBs.drop srcBs.length) growGuard hheap sPtr pos srcPtr
            (slackBs[srcBs.length - 1]'(by omega)) ab hpos hfit hMgap hremLen hsVa hSrcVa
    · -- Slow SSO path (`22 < bs.length + srcBs.length`): Block 2 `__grow_by_and_replace` -> Block 10
      have hGrowGt : 22 < bs.length + srcBs.length := by omega
      have hNotUle : ((BitVec.ofNat 64 srcBs.length).ule (22#64 - BitVec.ofNat 64 bs.length)) = false := by
        rw [hSub22, BitVec.ule_eq_decide, decide_eq_false_iff_not]
        unfold USER_VA_LIMIT at hSrcVa; bv_omega
      simp only [hNotUle, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hCallGrow : arm64V4Arch.hasCall ext 0 1
          (growByAndReplaceCappedV4Spec 1 heapPre heapPost block dq bs srcBs growGuard) :=
        Or.inl ⟨rfl, rfl, rfl⟩
      refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (P := insertPtrLenProg) (ext := ext)
        (spec := growByAndReplaceCappedV4Spec 1 heapPre heapPost block dq bs srcBs growGuard)
        (F := emp) rfl hCallGrow ?_ ?_
      · dsimp only [growByAndReplaceCappedV4Spec, mkV4GprSpec, envGetList, envGet, List.map,
          List.getD_cons_zero, List.getD_cons_succ, matchGprList]
        change _ ⊢ |==> (_ ∗ emp)
        rw [sepConj_emp]
        have hSumLt64 : bs.length + srcBs.length < 2 ^ 64 := by unfold USER_VA_LIMIT at hSrcVa; omega
        have hDelta : (BitVec.ofNat 64 bs.length + BitVec.ofNat 64 srcBs.length) - 22#64 =
            BitVec.ofNat 64 (bs.length + srcBs.length - 22) := by bv_omega
        have hReqEq : (22#64 : BitVec 64).toNat +
            ((BitVec.ofNat 64 bs.length + BitVec.ofNat 64 srcBs.length) - 22#64).toNat =
            bs.length + srcBs.length := by
          rw [hDelta]; bv_omega
        have hX3 : (BitVec.ofNat 64 bs.length).toNat = bs.length := by bv_omega
        have hX6 : (BitVec.ofNat 64 srcBs.length).toNat = srcBs.length := by
          unfold USER_VA_LIMIT at hSrcVa; bv_omega
        have hX5 : (0#64 : BitVec 64).toNat = 0 := rfl
        refine Entails.trans (by
          rw [← h3words, ← hraw24Eq]
          sep_perm :
            _ ⊢ ptsTo (sPtr + BitVec.ofNat 64 (bs.length + 2)) .full slackBs ∗
                (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                 ptsTo (sPtr + 1#64) .full bs ∗
                 ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
                 ptsTo srcPtr dq srcBs ∗ heapPre)) ?_
        refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ slackBs) (Entails.refl _)) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        rw [hslack]
        refine pure_sepConj_intro_left
          ⟨hX3, by omega, hX6, by omega, by omega, by omega, by rw [hReqEq]; exact hguard hGrowGt⟩ ?_
        rw [hReqEq]
        refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToU8 sPtr .full (BitVec.ofNat 8 (bs.length * 2)) ∗
                 ptsTo (sPtr + 1#64) .full bs ∗
                 ptsToU8 (sPtr + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
                 ptsToUninit (sPtr + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length)) ∗
                ptsTo srcPtr dq srcBs ∗ heapPre) ?_
        exact sepConj_mono
          (Entails.trans (pure_sepConj_intro_left hlen (Entails.refl _))
            (libcxxStringCapLeAt_of_sso block sPtr bs (bs.length + srcBs.length)))
          (Entails.refl _)
      · intro rets
        dsimp only [growByAndReplaceCappedV4Spec, mkV4GprSpec, envGetList, envGet, List.map,
          List.getD_cons_zero, List.getD_cons_succ, matchGprList]
        refine matchGprList_elim0_sep
          (P := LibcxxStringAt block sPtr
              (bs.take pos.toNat ++ srcBs ++ bs.drop (pos.toNat + (0#64 : BitVec 64).toNat)) ∗
            ptsTo srcPtr dq srcBs ∗ heapPost)
          (F := emp)
          (Q := fun rets' => wpOps _ _ _ _ _ _ _ (rets'.reverse ++ _) _) ?_
        rw [sepConj_emp]
        prog_steps
        dsimp only [matchGprList, midAllocaRes]
        change _ ⊢ |==> (emp ∗ (⌜sPtr = sPtr⌝ ∗ LibcxxStringAt block sPtr (strInsert bs pos.toNat srcBs) ∗
          ptsTo srcPtr dq srcBs ∗ heapPost))
        rw [emp_sepConj]
        have hInsEq : bs.take pos.toNat ++ srcBs ++ bs.drop (pos.toNat + (0#64 : BitVec 64).toNat) =
            strInsert bs pos.toNat srcBs := rfl
        rw [hInsEq]
        exact Entails.trans (pure_sepConj_intro_left rfl (Entails.refl _)) (bupd_intro _)

private theorem insert_ptr_len_wp_long {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8)) (growGuard : Nat → Prop)
    (hheap : heapPre ⊢ heapPost)
    (sPtr pos srcPtr n bufPtr : BitVec 64) (allocCap : Nat)
    (hpos : pos.toNat ≤ bs.length) (hn : n.toNat = srcBs.length)
    (hguard : 22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length)) :
    (LibcxxStringLongAt block sPtr bs allocCap bufPtr ∗ ptsTo srcPtr dq srcBs ∗ heapPre) ⊢
      wpProgCall arm64V4Arch .erased insertPtrLenProg
        (insertPtrLenEnv pl heapPre heapPost block dq bs srcBs growGuard)
        { tlsBase := 0#64 } (fun o _ => onExit o) 2 0
        [Val.int W.w64 sPtr, Val.int W.w64 pos, Val.int W.w64 srcPtr, Val.int W.w64 n]
        (fun rets => matchGprList 1 rets fun
          | [r0] =>
            ⌜r0 = sPtr⌝ ∗
            LibcxxStringAt block sPtr (strInsert bs pos.toNat srcBs) ∗
            ptsTo srcPtr dq srcBs ∗
            heapPost
          | _ => ⌜False⌝) := by
  let ext := insertPtrLenEnv pl heapPre heapPost block dq bs srcBs growGuard
  have hnBv : n = BitVec.ofNat 64 srcBs.length := by rw [← hn]; bv_omega
  subst hnBv
  unfold LibcxxStringLongAt
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜allocCap % 2 = 0 ∧ 24 ≤ allocCap ∧ bs.length < allocCap ∧ bufPtr ≠ 0#64 ∧
            bufPtr.toNat + allocCap ≤ USER_VA_LIMIT⌝ ∗
          ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
          ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (sPtr + 16#64) .full bufPtr ∗
          ptsTo bufPtr .full (bs ++ [0#8]) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (allocCap - (bs.length + 1)) ∗
          block bufPtr allocCap ∗
          ptsTo srcPtr dq srcBs ∗ heapPre) ?_
  refine pure_sepConj_elim_left fun ⟨heven, hcap, hlen, hne, hva⟩ => ?_
  have hCapLt64 : allocCap < 2 ^ 64 := by unfold USER_VA_LIMIT at hva; omega
  -- If `0 < srcBs.length ∧ bs.length + srcBs.length ≤ allocCap - 1`, materialize `srcBs.length` uninit bytes upfront!
  by_cases hFastNonEmpty : 0 < srcBs.length ∧ bs.length + srcBs.length ≤ allocCap - 1
  · rcases hFastNonEmpty with ⟨hSrcPos, hfit⟩
    have hSrcNe : srcBs ≠ [] := by intro h; simp [h] at hSrcPos
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo srcPtr dq srcBs ∗
            (ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
             ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
             ptsToU64 (sPtr + 16#64) .full bufPtr ∗
             ptsTo bufPtr .full (bs ++ [0#8]) ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (allocCap - (bs.length + 1)) ∗
             block bufPtr allocCap ∗ heapPre)) ?_
    refine Entails.trans (sepConj_mono (AtomSep.assert_pure_left (ptsTo_va_bound hSrcNe)) (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜srcPtr.toNat + srcBs.length ≤ USER_VA_LIMIT⌝ ∗
            ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
            ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (sPtr + 16#64) .full bufPtr ∗
            ptsTo bufPtr .full (bs ++ [0#8]) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (allocCap - (bs.length + 1)) ∗
            block bufPtr allocCap ∗ ptsTo srcPtr dq srcBs ∗ heapPre) ?_
    refine pure_sepConj_elim_left fun hSrcVa => ?_
    have hUninitEq : allocCap - (bs.length + 1) =
        srcBs.length + (allocCap - (bs.length + srcBs.length + 1)) := by omega
    have hUninitSplit :
        ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (allocCap - (bs.length + 1)) =
        (ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) srcBs.length ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
           (allocCap - (bs.length + srcBs.length + 1))) := by
      rw [hUninitEq, ptsToUninit_add (by unfold USER_VA_LIMIT at hva; omega)]
      have ha : bufPtr + BitVec.ofNat 64 (bs.length + 1) + BitVec.ofNat 64 srcBs.length =
          bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1) := by bv_omega
      rw [ha]
    refine Entails.trans (by
      rw [hUninitSplit]
      sep_perm :
        _ ⊢ ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) srcBs.length ∗
            (ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
             ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
             ptsToU64 (sPtr + 16#64) .full bufPtr ∗
             ptsTo bufPtr .full (bs ++ [0#8]) ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
               (allocCap - (bs.length + srcBs.length + 1)) ∗
             block bufPtr allocCap ∗ ptsTo srcPtr dq srcBs ∗ heapPre)) ?_
    refine wpProgCall_materialize_uninit arm64V4Arch .erased insertPtrLenProg ext { tlsBase := 0#64 }
      (fun o _ => onExit o) 2 0 _ _ (bufPtr + BitVec.ofNat 64 (bs.length + 1)) srcBs.length _
      fun matBs hmat => ?_
    have hMatSplit : matBs = matBs.take (srcBs.length - 1) ++ [matBs[srcBs.length - 1]'(by omega)] := by
      have h1 := (List.take_append_drop (srcBs.length - 1) matBs).symm
      have h2 : matBs.drop (srcBs.length - 1) = [matBs[srcBs.length - 1]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega)]
        rw [List.drop_eq_nil_of_le (by omega)]
      rw [h2] at h1; exact h1
    let matPre : List (BitVec 8) := matBs.take (srcBs.length - 1)
    let nb : BitVec 8 := matBs[srcBs.length - 1]'(by omega)
    have hMatPreLen : matPre.length = srcBs.length - 1 := by simp [matPre, hmat]
    have hMatPts : ptsTo (bufPtr + BitVec.ofNat 64 (bs.length + 1)) .full matBs =
        (ptsTo (bufPtr + BitVec.ofNat 64 (bs.length + 1)) .full matPre ∗
         ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb) := by
      conv => lhs; rw [hMatSplit]
      rw [ptsTo_append (by simp [hmat]; unfold USER_VA_LIMIT at hva; omega)]
      have hA : bufPtr + BitVec.ofNat 64 (bs.length + 1) + BitVec.ofNat 64 matPre.length =
          bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length) := by rw [hMatPreLen]; bv_omega
      rw [hA]; rfl
    refine wpProgCall_enter (A := arm64V4Arch) (P := insertPtrLenProg) (sym := 2)
      (mf := { fn := stringInsertPtrLen_l2, cc := 0 }) rfl rfl fun ab _ => ?_
    dsimp only [midAllocaRes, allocaRes, stringInsertPtrLen_l2]
    change (ptsTo (bufPtr + BitVec.ofNat 64 (bs.length + 1)) .full matBs ∗ _) ∗ emp ⊢ _
    rw [sepConj_emp, hMatPts]
    -- Block 0: bounds check `pos ≤ bs.length`
    prog_steps_block
    have hByte0 := long_cap_byte0_zext32_and1 allocCap
    have hByte0Ne : (((BitVec.ofNat 64 allocCap ||| 1#64).truncate 8).zeroExtend 32 &&& 1#32 == 0#32) = false := by
      rw [hByte0]; decide
    have hNotOob : ((BitVec.ofNat 64 bs.length).ult pos) = false := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]
      unfold USER_VA_LIMIT at hva; bv_omega
    simp only [hByte0Ne, hNotOob, Bool.false_eq_true, ↓reduceIte]
    -- Block 1: capacity check `srcBs.length ≤ allocCap - 1 - bs.length`
    prog_steps_block
    have hCapSub1 := long_cap_and_not1_sub1 allocCap heven hcap hCapLt64
    have hSubCap : BitVec.ofNat 64 (allocCap - 1) - BitVec.ofNat 64 bs.length =
        BitVec.ofNat 64 (allocCap - 1 - bs.length) := by bv_omega
    have hUle : ((BitVec.ofNat 64 srcBs.length).ule
        (BitVec.ofNat 64 (allocCap - 1) - BitVec.ofNat 64 bs.length)) = true := by
      rw [hSubCap, BitVec.ule_eq_decide, decide_eq_true_eq]
      unfold USER_VA_LIMIT at hva hSrcVa; bv_omega
    have hByte0Ne64 :
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.ofNat 64 allocCap ||| 1#64))) &&&
          1#32 == 0#32) = false := by
      rw [long_cap_byte0_trunc32_zext64_and1 allocCap]; decide
    simp only [hByte0Ne64, hCapSub1, hUle, Bool.false_eq_true, ↓reduceIte]
    -- Block 3: `cbz n` (false since `0 < srcBs.length`)
    prog_steps_block
    have hNe0 : (BitVec.ofNat 64 srcBs.length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have : (BitVec.ofNat 64 srcBs.length).toNat = 0 := by rw [h]; rfl
      unfold USER_VA_LIMIT at hSrcVa; rw [BitVec.toNat_ofNat] at this; omega
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
    -- Block 4: compute `dataPtr = bufPtr`, compare `bs.length == pos`
    prog_steps_block
    have hBit0 := long_cap_bit0 allocCap
    have hCsincTrue : ((BitVec.ofNat 64 allocCap ||| 1#64) &&& 1#64 != 0#64) = true := by
      rw [hBit0]; rfl
    simp only [hCsincTrue, ↓reduceIte]
    have hBufSplit : ptsTo bufPtr .full (bs ++ [0#8]) =
        (ptsTo bufPtr .full bs ∗ ptsToU8 (bufPtr + BitVec.ofNat 64 bs.length) .full 0#8) := by
      have hp := ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := bs) (bs2 := [0#8])
        (by simp only [List.length_cons, List.length_nil]; unfold USER_VA_LIMIT at hva; omega)
      simpa [ptsToU8] using hp
    by_cases hPosEq : pos.toNat = bs.length
    · -- `pos = bs.length`: jumps directly to Block 6!
      have hEqPos : (BitVec.ofNat 64 bs.length == pos) = true := by
        rw [beq_iff_eq]; unfold USER_VA_LIMIT at hva; bv_omega
      simp only [hEqPos, ↓reduceIte]
      have hOvEq : ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full ([0#8] ++ matPre) =
          (ptsToU8 (bufPtr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
           ptsTo (bufPtr + BitVec.ofNat 64 (bs.length + 1)) .full matPre) := by
        rw [ptsTo_append (by simp [hMatPreLen]; unfold USER_VA_LIMIT at hva; omega)]
        have ha : bufPtr + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 [0#8].length =
            bufPtr + BitVec.ofNat 64 (bs.length + 1) := by simp
        rw [ha]; rfl
      have hOvLen : ([0#8] ++ matPre).length = srcBs.length := by simp [hMatPreLen]; omega
      have hTake : bs.take pos.toNat = bs := List.take_of_length_le (by omega)
      have hDrop : bs.drop pos.toNat = [] := List.drop_eq_nil_of_le (by omega)
      have hGoal := insert_ptr_len_wp_long_blk6 (onExit := onExit) (pl := pl)
        heapPre heapPost block dq bs srcBs ([0#8] ++ matPre) growGuard hheap sPtr pos srcPtr
        bufPtr allocCap nb ab heven hcap hpos hfit hOvLen hne hva hSrcVa
      refine Entails.trans (by
        rw [hBufSplit]
        have hPerm :
            ((ptsTo (bufPtr + BitVec.ofNat 64 (bs.length + 1)) .full matPre ∗
              ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb) ∗
             ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
             ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
             ptsToU64 (sPtr + 16#64) .full bufPtr ∗
             (ptsTo bufPtr .full bs ∗ ptsToU8 (bufPtr + BitVec.ofNat 64 bs.length) .full 0#8) ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
               (allocCap - (bs.length + srcBs.length + 1)) ∗
             block bufPtr allocCap ∗ ptsTo srcPtr dq srcBs ∗ heapPre) =
            (ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
             ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
             ptsToU64 (sPtr + 16#64) .full bufPtr ∗
             ptsTo bufPtr .full bs ∗
             (ptsToU8 (bufPtr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
              ptsTo (bufPtr + BitVec.ofNat 64 (bs.length + 1)) .full matPre) ∗
             ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
               (allocCap - (bs.length + srcBs.length + 1)) ∗
             block bufPtr allocCap ∗ ptsTo srcPtr dq srcBs ∗ heapPre) := by
          simp only [sepConj_assoc]; exact by apply Eq.symm; ac_rfl
        rw [hPerm, ← hOvEq]
        sep_perm :
          _ ⊢ ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
              ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
              ptsToU64 (sPtr + 16#64) .full bufPtr ∗
              ptsTo bufPtr .full bs ∗
              ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full ([0#8] ++ matPre) ∗
              emp ∗
              ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
                (allocCap - (bs.length + srcBs.length + 1)) ∗
              block bufPtr allocCap ∗ ptsTo srcPtr dq srcBs ∗ heapPre) ?_
      rw [hTake, hDrop, ptsTo_nil, hPosEq] at hGoal
      rw [hPosEq]
      exact hGoal
    · -- `pos < bs.length`: Block 5 alias check + Call 1 `memmoveInBufSpec` -> Block 6!
      have hPosLt : pos.toNat < bs.length := by omega
      have hNePos : (BitVec.ofNat 64 bs.length == pos) = false := by
        rw [beq_eq_false_iff_ne]; intro h; apply hPosEq
        have := congrArg BitVec.toNat h
        unfold USER_VA_LIMIT at hva; rw [BitVec.toNat_ofNat] at this; omega
      simp only [hNePos, Bool.false_eq_true, ↓reduceIte]
      -- Extract disjointness `srcPtr ∉ [bufPtr + pos, bufPtr + bs.length)`
      refine Entails.trans (by
        rw [hBufSplit]
        sep_perm :
          _ ⊢ (ptsTo bufPtr .full bs ∗ ptsTo srcPtr dq srcBs) ∗
              (ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
               ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
               ptsToU64 (sPtr + 16#64) .full bufPtr ∗
               ptsToU8 (bufPtr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
               ptsTo (bufPtr + BitVec.ofNat 64 (bs.length + 1)) .full matPre ∗
               ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb ∗
               ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
                 (allocCap - (bs.length + srcBs.length + 1)) ∗
               block bufPtr allocCap ∗ heapPre)) ?_
      refine Entails.trans (sepConj_mono
        (ptsTo_disjoint_src_not_in_tail (dataPtr := bufPtr) hPosLt hSrcPos) (Entails.refl _)) ?_
      refine Entails.trans (by sep_perm :
          _ ⊢ ⌜¬ (srcPtr.ult (bufPtr + BitVec.ofNat 64 bs.length) = true ∧
                  (bufPtr + BitVec.ofNat 64 pos.toNat).ule srcPtr = true)⌝ ∗
              ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
              ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
              ptsToU64 (sPtr + 16#64) .full bufPtr ∗
              ptsTo bufPtr .full bs ∗
              ptsToU8 (bufPtr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
              ptsTo (bufPtr + BitVec.ofNat 64 (bs.length + 1)) .full matPre ∗
              ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
                (allocCap - (bs.length + srcBs.length + 1)) ∗
              block bufPtr allocCap ∗ ptsTo srcPtr dq srcBs ∗ heapPre) ?_
      refine pure_sepConj_elim_left fun hNotInTail => ?_
      have hPosBv : pos = BitVec.ofNat 64 pos.toNat := by bv_omega
      rw [show Val.int W.w64 pos = Val.int W.w64 (BitVec.ofNat 64 pos.toNat) from congrArg _ hPosBv]
      prog_steps_block
      have hAliasFalse :
          (if srcPtr.ult (bufPtr + BitVec.ofNat 64 bs.length) = true then
            (bufPtr + BitVec.ofNat 64 pos.toNat).ule srcPtr
          else false) = false := by
        cases h1 : srcPtr.ult (bufPtr + BitVec.ofNat 64 bs.length) with
        | false => rfl
        | true =>
          cases h2 : (bufPtr + BitVec.ofNat 64 pos.toNat).ule srcPtr with
          | false => rfl
          | true => exact absurd ⟨h1, h2⟩ hNotInTail
      simp only [hAliasFalse, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
      -- Join `bs ++ [0#8] ++ matPre` into `bufBs` for Call 1 `memmoveInBufSpec`
      let ovBs : List (BitVec 8) := [0#8] ++ matPre
      have hovLen : ovBs.length = srcBs.length := by simp [ovBs, hMatPreLen]; omega
      let bufBs : List (BitVec 8) := bs ++ ovBs
      have hbufLen : bufBs.length = bs.length + srcBs.length := by simp [bufBs, hovLen]
      have hJoinBuf :
          ptsTo bufPtr .full bs ∗
          ptsToU8 (bufPtr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
          ptsTo (bufPtr + BitVec.ofNat 64 (bs.length + 1)) .full matPre =
          ptsTo bufPtr .full bufBs := by
        have hOvEq : ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full ovBs =
            (ptsToU8 (bufPtr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
             ptsTo (bufPtr + BitVec.ofNat 64 (bs.length + 1)) .full matPre) := by
          simp only [ovBs]
          rw [ptsTo_append (by simp [hMatPreLen]; unfold USER_VA_LIMIT at hva; omega)]
          have ha : bufPtr + BitVec.ofNat 64 bs.length + BitVec.ofNat 64 [0#8].length =
              bufPtr + BitVec.ofNat 64 (bs.length + 1) := by simp
          rw [ha]; rfl
        rw [← hOvEq]
        exact (ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := bs) (bs2 := ovBs)
          (by unfold USER_VA_LIMIT at hva; omega)).symm
      have hCallMm1 : arm64V4Arch.hasCall ext 1 2
          (memmoveInBufV4Spec 2 bufPtr bufBs (pos.toNat + srcBs.length) pos.toNat) :=
        Or.inr ⟨rfl, rfl, Or.inr ⟨bufPtr, bufBs, pos.toNat + srcBs.length, pos.toNat, rfl⟩⟩
      refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (P := insertPtrLenProg) (ext := ext)
        (spec := memmoveInBufV4Spec 2 bufPtr bufBs (pos.toNat + srcBs.length) pos.toNat)
        (F := ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
              ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
              ptsToU64 (sPtr + 16#64) .full bufPtr ∗
              ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
                (allocCap - (bs.length + srcBs.length + 1)) ∗
              block bufPtr allocCap ∗ ptsTo srcPtr dq srcBs ∗ heapPre) rfl hCallMm1 ?_ ?_
      · refine Entails.trans ?_ (bupd_intro _)
        dsimp only [memmoveInBufV4Spec, mkV4GprSpec, envGetList, envGet, List.map,
          List.getD_cons_zero, List.getD_cons_succ, matchGprList]
        have hSubLen : (BitVec.ofNat 64 bs.length - pos).toNat =
            bs.length - pos.toNat := by unfold USER_VA_LIMIT at hva; bv_omega
        have hDstEq : bufPtr + BitVec.ofNat 64 pos.toNat + BitVec.ofNat 64 srcBs.length =
            bufPtr + BitVec.ofNat 64 (pos.toNat + srcBs.length) := by bv_omega
        have hBufVa : bufPtr.toNat + bufBs.length ≤ 2 ^ 64 := by
          unfold USER_VA_LIMIT at hva; rw [hbufLen]; omega
        refine Entails.trans (by
          have hPerm :
              (ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
               ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
               ptsToU64 (sPtr + 16#64) .full bufPtr ∗
               ptsTo bufPtr .full bs ∗
               ptsToU8 (bufPtr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
               ptsTo (bufPtr + BitVec.ofNat 64 (bs.length + 1)) .full matPre ∗
               ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb ∗
               ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
                 (allocCap - (bs.length + srcBs.length + 1)) ∗
               block bufPtr allocCap ∗ ptsTo srcPtr dq srcBs ∗ heapPre) =
              ((ptsTo bufPtr .full bs ∗
                ptsToU8 (bufPtr + BitVec.ofNat 64 bs.length) .full 0#8 ∗
                ptsTo (bufPtr + BitVec.ofNat 64 (bs.length + 1)) .full matPre) ∗
               (ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
                ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                ptsToU64 (sPtr + 16#64) .full bufPtr ∗
                ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
                  (allocCap - (bs.length + srcBs.length + 1)) ∗
                block bufPtr allocCap ∗ ptsTo srcPtr dq srcBs ∗ heapPre)) := by
            simp only [sepConj_assoc]; exact by apply Eq.symm; ac_rfl
          rw [hPerm, hJoinBuf]
          exact Entails.refl _) ?_
        exact sepConj_mono (pure_sepConj_intro_left
          ⟨hDstEq, rfl, by omega, by omega, by unfold USER_VA_LIMIT at hva; omega, hBufVa⟩
          (Entails.refl _)) (Entails.refl _)
      · intro rets
        dsimp only [memmoveInBufV4Spec, mkV4GprSpec, envGetList, envGet, List.map,
          List.getD_cons_zero, List.getD_cons_succ, matchGprList]
        have hSubLen : (BitVec.ofNat 64 bs.length - pos).toNat =
            bs.length - pos.toNat := by unfold USER_VA_LIMIT at hva; bv_omega
        let moved := AtomSep.Pure.writeSlice bufBs (pos.toNat + srcBs.length)
          (AtomSep.Pure.readSlice bufBs pos.toNat (bs.length - pos.toNat))
        refine matchGprList_elim1_sep
          (P := fun r0 => ptsTo bufPtr .full
              (AtomSep.Pure.writeSlice bufBs (pos.toNat + srcBs.length)
                (AtomSep.Pure.readSlice bufBs pos.toNat
                  (BitVec.ofNat 64 bs.length - pos).toNat)) ∗
            ⌜r0 = bufPtr + BitVec.ofNat 64 pos.toNat + BitVec.ofNat 64 srcBs.length⌝)
          (F := ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
                ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                ptsToU64 (sPtr + 16#64) .full bufPtr ∗
                ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
                  (allocCap - (bs.length + srcBs.length + 1)) ∗
                block bufPtr allocCap ∗ ptsTo srcPtr dq srcBs ∗ heapPre)
          (Q := fun rets' => wpOps _ _ _ _ _ _ _ (rets'.reverse ++ _) _)
          fun r0 => ?_
        rw [hSubLen]
        have ⟨hMlen, hMtake, hMgap, hMdrop⟩ :=
          writeSlice_insert_parts bs ovBs pos.toNat srcBs.length hPosLt hSrcPos hovLen
        have hSplitMoved := ptsTo_split_three bufPtr moved pos.toNat (pos.toNat + srcBs.length)
          (by omega) (by rw [show moved.length = bs.length + srcBs.length from hMlen]; omega)
          (by rw [show moved.length = bs.length + srcBs.length from hMlen]; unfold USER_VA_LIMIT at hva; omega)
        have hSubDiff : pos.toNat + srcBs.length - pos.toNat = srcBs.length := by omega
        rw [hSubDiff, hMtake, hMdrop] at hSplitMoved
        prog_term
        dsimp only [wpTerm, envGetList, envGet, List.map, List.getD, Option.getD]
        refine Entails.trans (by
          change ((ptsTo bufPtr .full moved ∗ _) ∗ _) ⊢ _
          rw [hSplitMoved]
          sep_perm :
            _ ⊢ ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
                ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                ptsToU64 (sPtr + 16#64) .full bufPtr ∗
                ptsTo bufPtr .full (bs.take pos.toNat) ∗
                ptsTo (bufPtr + BitVec.ofNat 64 pos.toNat) .full
                  ((moved.drop pos.toNat).take srcBs.length) ∗
                ptsTo (bufPtr + BitVec.ofNat 64 (pos.toNat + srcBs.length)) .full (bs.drop pos.toNat) ∗
                ptsToU8 (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length)) .full nb ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + srcBs.length + 1))
                  (allocCap - (bs.length + srcBs.length + 1)) ∗
                block bufPtr allocCap ∗ ptsTo srcPtr dq srcBs ∗ heapPre) ?_
        rw [show Val.int W.w64 (BitVec.ofNat 64 pos.toNat) = Val.int W.w64 pos from congrArg _ hPosBv.symm]
        exact insert_ptr_len_wp_long_blk6 (onExit := onExit) (pl := pl)
          heapPre heapPost block dq bs srcBs ((moved.drop pos.toNat).take srcBs.length)
          growGuard hheap sPtr pos srcPtr bufPtr allocCap nb ab
          heven hcap hpos hfit hMgap hne hva hSrcVa
  · -- Either `srcBs = []` (fast return) or `allocCap - 1 < bs.length + srcBs.length` (slow grow)
    refine wpProgCall_enter (A := arm64V4Arch) (P := insertPtrLenProg) (sym := 2)
      (mf := { fn := stringInsertPtrLen_l2, cc := 0 }) rfl rfl fun ab _ => ?_
    dsimp only [midAllocaRes, allocaRes, stringInsertPtrLen_l2]
    change (ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗ _) ∗ emp ⊢ _
    rw [sepConj_emp]
    -- Block 0: bounds check
    prog_steps_block
    have hByte0 := long_cap_byte0_zext32_and1 allocCap
    have hByte0Ne : (((BitVec.ofNat 64 allocCap ||| 1#64).truncate 8).zeroExtend 32 &&& 1#32 == 0#32) = false := by
      rw [hByte0]; decide
    have hNotOob : ((BitVec.ofNat 64 bs.length).ult pos) = false := by
      rw [BitVec.ult_eq_decide, decide_eq_false_iff_not]
      unfold USER_VA_LIMIT at hva; bv_omega
    simp only [hByte0Ne, hNotOob, Bool.false_eq_true, ↓reduceIte]
    -- Block 1: capacity check
    prog_steps_block
    have hCapSub1 := long_cap_and_not1_sub1 allocCap heven hcap hCapLt64
    have hSubCap : BitVec.ofNat 64 (allocCap - 1) - BitVec.ofNat 64 bs.length =
        BitVec.ofNat 64 (allocCap - 1 - bs.length) := by bv_omega
    have hByte0Ne64 :
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.ofNat 64 allocCap ||| 1#64))) &&&
          1#32 == 0#32) = false := by
      rw [long_cap_byte0_trunc32_zext64_and1 allocCap]; decide
    simp only [hByte0Ne64, hCapSub1, Bool.false_eq_true, ↓reduceIte]
    by_cases hEmpty : srcBs.length = 0
    · have hSrcNil : srcBs = [] := List.eq_nil_of_length_eq_zero hEmpty
      have hUle : ((BitVec.ofNat 64 srcBs.length).ule
          (BitVec.ofNat 64 (allocCap - 1) - BitVec.ofNat 64 bs.length)) = true := by
        rw [hSubCap, hEmpty, BitVec.ule_eq_decide, decide_eq_true_eq]; bv_omega
      simp only [hUle, ↓reduceIte]
      prog_steps_block
      have hEq0 : (BitVec.ofNat 64 srcBs.length == 0#64) = true := by rw [hEmpty]; decide
      simp only [hEq0, ↓reduceIte]
      prog_steps
      dsimp only [matchGprList, midAllocaRes]
      change _ ⊢ |==> (emp ∗ (⌜sPtr = sPtr⌝ ∗ LibcxxStringAt block sPtr (strInsert bs pos.toNat srcBs) ∗
        ptsTo srcPtr dq srcBs ∗ heapPost))
      rw [emp_sepConj, hSrcNil]
      have hInsNil : strInsert bs pos.toNat [] = bs := by simp [strInsert]
      rw [hInsNil]
      refine Entails.trans (pure_sepConj_intro_left rfl ?_) (bupd_intro _)
      refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
               ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
               ptsToU64 (sPtr + 16#64) .full bufPtr ∗
               ptsTo bufPtr .full (bs ++ [0#8]) ∗
               ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (allocCap - (bs.length + 1)) ∗
               block bufPtr allocCap) ∗
              (ptsTo srcPtr dq [] ∗ heapPre)) ?_
      exact sepConj_mono
        (Entails.trans (pure_sepConj_intro_left ⟨heven, hcap, hlen, hne, hva⟩ (Entails.refl _))
          (libcxxStringAt_of_long block sPtr bs allocCap bufPtr))
        (sepConj_mono (Entails.refl _) hheap)
    · -- Slow Long path (`allocCap - 1 < bs.length + srcBs.length`)
      have hSrcPos : 0 < srcBs.length := Nat.pos_of_ne_zero hEmpty
      have hGrowGt : allocCap - 1 < bs.length + srcBs.length := by omega
      have hSrcNe : srcBs ≠ [] := by intro h; simp [h] at hSrcPos
      refine Entails.trans (by sep_perm :
          _ ⊢ ptsTo srcPtr dq srcBs ∗
              (ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
               ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
               ptsToU64 (sPtr + 16#64) .full bufPtr ∗
               ptsTo bufPtr .full (bs ++ [0#8]) ∗
               ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (allocCap - (bs.length + 1)) ∗
               block bufPtr allocCap ∗ heapPre)) ?_
      refine Entails.trans (sepConj_mono (AtomSep.assert_pure_left (ptsTo_va_bound hSrcNe)) (Entails.refl _)) ?_
      refine Entails.trans (by sep_perm :
          _ ⊢ ⌜srcPtr.toNat + srcBs.length ≤ USER_VA_LIMIT⌝ ∗
              ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
              ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
              ptsToU64 (sPtr + 16#64) .full bufPtr ∗
              ptsTo bufPtr .full (bs ++ [0#8]) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (allocCap - (bs.length + 1)) ∗
              block bufPtr allocCap ∗ ptsTo srcPtr dq srcBs ∗ heapPre) ?_
      refine pure_sepConj_elim_left fun hSrcVa => ?_
      have hNotUle : ((BitVec.ofNat 64 srcBs.length).ule
          (BitVec.ofNat 64 (allocCap - 1) - BitVec.ofNat 64 bs.length)) = false := by
        rw [hSubCap, BitVec.ule_eq_decide, decide_eq_false_iff_not]
        unfold USER_VA_LIMIT at hva hSrcVa; bv_omega
      simp only [hNotUle, Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      have hCallGrow : arm64V4Arch.hasCall ext 0 1
          (growByAndReplaceCappedV4Spec 1 heapPre heapPost block dq bs srcBs growGuard) :=
        Or.inl ⟨rfl, rfl, rfl⟩
      refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (P := insertPtrLenProg) (ext := ext)
        (spec := growByAndReplaceCappedV4Spec 1 heapPre heapPost block dq bs srcBs growGuard)
        (F := emp) rfl hCallGrow ?_ ?_
      · refine Entails.trans ?_ (bupd_intro _)
        dsimp only [growByAndReplaceCappedV4Spec, mkV4GprSpec, envGetList, envGet, List.map,
          List.getD_cons_zero, List.getD_cons_succ, matchGprList]
        change _ ⊢ _ ∗ emp
        rw [sepConj_emp]
        have hSumLt64 : bs.length + srcBs.length < 2 ^ 64 := by
          unfold USER_VA_LIMIT at hva hSrcVa; omega
        have hDelta : (BitVec.ofNat 64 bs.length + BitVec.ofNat 64 srcBs.length) -
            BitVec.ofNat 64 (allocCap - 1) =
            BitVec.ofNat 64 (bs.length + srcBs.length - (allocCap - 1)) := by
          unfold USER_VA_LIMIT at hva hSrcVa; bv_omega
        have hReqEq : (BitVec.ofNat 64 (allocCap - 1)).toNat +
            ((BitVec.ofNat 64 bs.length + BitVec.ofNat 64 srcBs.length) -
              BitVec.ofNat 64 (allocCap - 1)).toNat =
            bs.length + srcBs.length := by
          rw [hDelta]; unfold USER_VA_LIMIT at hva hSrcVa; bv_omega
        have hX3 : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
          unfold USER_VA_LIMIT at hva; bv_omega
        have hX6 : (BitVec.ofNat 64 srcBs.length).toNat = srcBs.length := by
          unfold USER_VA_LIMIT at hSrcVa; bv_omega
        have hX5 : (0#64 : BitVec 64).toNat = 0 := rfl
        refine pure_sepConj_intro_left
          ⟨hX3, by omega, hX6, by omega, by omega, by omega,
            by rw [hReqEq]; exact hguard (by omega)⟩ ?_
        rw [hReqEq]
        refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToU64 sPtr .full (BitVec.ofNat 64 allocCap ||| 1#64) ∗
                 ptsToU64 (sPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                 ptsToU64 (sPtr + 16#64) .full bufPtr ∗
                 ptsTo bufPtr .full (bs ++ [0#8]) ∗
                 ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (allocCap - (bs.length + 1)) ∗
                 block bufPtr allocCap) ∗
                ptsTo srcPtr dq srcBs ∗ heapPre) ?_
        exact sepConj_mono
          (Entails.trans (pure_sepConj_intro_left ⟨heven, hcap, hlen, hne, hva⟩ (Entails.refl _))
            (libcxxStringCapLeAt_of_long block sPtr bs bufPtr (by omega)))
          (Entails.refl _)
      · intro rets
        dsimp only [growByAndReplaceCappedV4Spec, mkV4GprSpec, envGetList, envGet, List.map,
          List.getD_cons_zero, List.getD_cons_succ, matchGprList]
        refine matchGprList_elim0_sep
          (P := LibcxxStringAt block sPtr
              (bs.take pos.toNat ++ srcBs ++ bs.drop (pos.toNat + (0#64 : BitVec 64).toNat)) ∗
            ptsTo srcPtr dq srcBs ∗ heapPost)
          (F := emp)
          (Q := fun rets' => wpOps _ _ _ _ _ _ _ (rets'.reverse ++ _) _) ?_
        rw [sepConj_emp]
        prog_steps
        dsimp only [matchGprList, midAllocaRes]
        change _ ⊢ |==> (emp ∗ (⌜sPtr = sPtr⌝ ∗ LibcxxStringAt block sPtr (strInsert bs pos.toNat srcBs) ∗
          ptsTo srcPtr dq srcBs ∗ heapPost))
        rw [emp_sepConj]
        have hInsEq : bs.take pos.toNat ++ srcBs ++ bs.drop (pos.toNat + (0#64 : BitVec 64).toNat) =
            strInsert bs pos.toNat srcBs := rfl
        rw [hInsEq]
        exact Entails.trans (pure_sepConj_intro_left rfl (Entails.refl _)) (bupd_intro _)

public section

/-- Placement-generic `AbiCallOk` contract for
    `std::__1::basic_string<char>::insert(size_t, const char*, size_t)`
    (`string_std_1_basic_string_insertAtom`, 69 insns, live-veneer lowering skipping dead
    `__throw_out_of_range` at `+0x110`), proved on ProofLib V5 Tier 0 (`MidProg`). -/
theorem string_insert_ptr_len_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (growStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_insertAtom pl)
    (hven_grow : pl.veneerAt string_std_1_basic_string_insertAtom.id 0x84 = none)
    (hven_mm1 : pl.veneerAt string_std_1_basic_string_insertAtom.id 0xc4 = none)
    (hven_mm2 : pl.veneerAt string_std_1_basic_string_insertAtom.id 0xd4 = none)
    (hdef_grow : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" = false)
    (hgrow : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc") ctx
      (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack))
    (hmemmoveUninit : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq srcBs))
    (hmemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (memmoveInBufSpec base bufBs dstOff srcOff))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_insertAtom.id) ctx
      (stringInsertPtrLenSpec heapPre heapPost block dq bs srcBs growGuard growStack) := by
  let ext := insertPtrLenEnv pl heapPre heapPost block dq bs srcBs growGuard
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then growStack else if s == 1 then 0 else 64 + growStack
  have hLookup0 : stringInsertPtrLen_ccTable.lookup 0 = some (aapcs64CallConv 4 1 0 0 false) := by decide
  have hLookup1 : stringInsertPtrLen_ccTable.lookup 1 = some (aapcs64CallConv 8 0 0 0 false) := by decide
  have hLookup2 : stringInsertPtrLen_ccTable.lookup 2 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  have hSig0 : callConvToCallSig? (aapcs64CallConv 4 1 0 0 false) (stackOf 2) .sysv =
      some (.c 4 1 (64 + growStack) .sysv) := rfl
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId c sig' sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hMm⟩
    · change stringInsertPtrLen_ccTable.lookup 1 = some c at hLk
      rw [hLookup1] at hLk; cases hLk
      have hSig1 : callConvToCallSig? (aapcs64CallConv 8 0 0 0 false) growStack .sysv =
          some (.c 8 0 growStack .sysv) := rfl
      change callConvToCallSig? (aapcs64CallConv 8 0 0 0 false) growStack .sysv = some sig' at hSig
      rw [hSig1] at hSig; cases hSig
      exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 8) (nRets := 0) (stackNeed := growStack)
        (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hgrow
    · change stringInsertPtrLen_ccTable.lookup 2 = some c at hLk
      rw [hLookup2] at hLk; cases hLk
      have hSig2 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) 0 .sysv =
          some (.c 3 1 0 .sysv) := rfl
      change callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) 0 .sysv = some sig' at hSig
      rw [hSig2] at hSig; cases hSig
      rcases hMm with rfl | ⟨base, bufBs, dstOff, srcOff, rfl⟩
      · exact fnSpecAt_of_abiCallOk_gpr (ccId := 2) (nArgs := 3) (nRets := 1) (stackNeed := 0)
          (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hmemmoveUninit
      · exact fnSpecAt_of_abiCallOk_gpr (ccId := 2) (nArgs := 3) (nRets := 1) (stackNeed := 0)
          (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
          (hmemmoveInBuf base bufBs dstOff srcOff)
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 2) ctx envCtx
        (aapcs64CallConv 4 1 0 0 false) (stackOf 2) .sysv stringInsertPtrLen_l2 := by
    intro envCtx _ _ _ hEnvCalls
    have hLo := insert_ptr_len_lower_l2_liveVeneers (onExit := onExit) (pl := pl) (ctx := ctx)
      envCtx growStack hcode hven_grow hven_mm1 hven_mm2 hdef_grow
      (fun calleeCc sig spec hLk hSig hCall => by
        simpa [ext, insertPtrLenEnv, insertPtrLenSymAddr] using
          hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall)
      (fun calleeCc sig spec hLk hSig hCall => by
        simpa [ext, insertPtrLenEnv, insertPtrLenSymAddr] using
          hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall)
    have hCcEq : stringInsertPtrLen_cc = aapcs64CallConv 4 1 0 0 false := by decide
    have hSnEq : 64 + growStack = stackOf 2 := rfl
    simpa [ext, insertPtrLenEnv, insertPtrLenSymAddr, hCcEq, hSnEq] using hLo
  exact abiCallOk_of_singleMidFn_noTpidr
    (sym := 2) (ccId := 0) (fn := stringInsertPtrLen_l2)
    (spec := insertPtrLenV4Spec 0 heapPre heapPost block dq bs srcBs growGuard)
    hExt hLookup0 hSig0 hLower (by
      intro args
      dsimp only [insertPtrLenV4Spec, mkV4GprSpec]
      refine matchGprList_elim 4 args _
        (fun a => wpProgCall arm64V4Arch .erased insertPtrLenProg ext { tlsBase := 0#64 }
          (fun o _ => onExit o) 2 0 a
          (fun rets => matchGprList 4 a fun xs => matchGprList 1 rets
            (match xs with
             | [x0, x1, x2, _] => fun
               | [r0] =>
                 ⌜r0 = x0⌝ ∗
                 LibcxxStringAt block x0 (strInsert bs x1.toNat srcBs) ∗
                 ptsTo x2 dq srcBs ∗
                 heapPost
               | _ => ⌜False⌝
             | _ => fun _ => ⌜False⌝)))
        fun xs hxs => ?_
      rcases xs with _ | ⟨sPtr, _ | ⟨pos, _ | ⟨srcPtr, _ | ⟨n, _ | _⟩⟩⟩⟩ <;> try simp at hxs
      dsimp only [matchGprList, List.map]
      refine pure_sepConj_elim_left fun ⟨hpos, hn, hguard⟩ => ?_
      exact libcxxStringAt_cases_sep
        (insert_ptr_len_wp_sso heapPre heapPost block dq bs srcBs growGuard hheap sPtr pos srcPtr n
          hpos hn hguard)
        (fun allocCap bufPtr =>
          insert_ptr_len_wp_long heapPre heapPost block dq bs srcBs growGuard hheap
            sPtr pos srcPtr n bufPtr allocCap hpos hn hguard))

/-- Placement-generic `FnSpecAt` contract for
    `std::__1::basic_string<char>::insert(size_t, const char*, size_t)`. -/
theorem string_insert_ptr_len_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (growStack : Nat := 0)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_insertAtom pl)
    (hven_grow : pl.veneerAt string_std_1_basic_string_insertAtom.id 0x84 = none)
    (hven_mm1 : pl.veneerAt string_std_1_basic_string_insertAtom.id 0xc4 = none)
    (hven_mm2 : pl.veneerAt string_std_1_basic_string_insertAtom.id 0xd4 = none)
    (hdef_grow : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" = false)
    (hgrow : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc") ctx
      (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack))
    (hmemmoveUninit : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq srcBs))
    (hmemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (memmoveInBufSpec base bufBs dstOff srcOff))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr string_std_1_basic_string_insertAtom.id)
      (stringInsertPtrLenCallSpec heapPre heapPost block dq bs srcBs growGuard growStack) :=
  fnSpecAt_of_abiCallOk_c 4 1
    (string_insert_ptr_len_abi_ok heapPre heapPost block dq bs srcBs growGuard growStack
      hcode hven_grow hven_mm1 hven_mm2 hdef_grow hgrow hmemmoveUninit hmemmoveInBuf hheap)

/-- Symbol-addressed `@[fn_spec]` theorem for
    `std::__1::basic_string<char>::insert(size_t, const char*, size_t)`. -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKcm"]
theorem string_insert_ptr_len_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (growStack : Nat := 0)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKcm" =
      pl.atomAddr string_std_1_basic_string_insertAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_insertAtom pl)
    (hven_grow : pl.veneerAt string_std_1_basic_string_insertAtom.id 0x84 = none)
    (hven_mm1 : pl.veneerAt string_std_1_basic_string_insertAtom.id 0xc4 = none)
    (hven_mm2 : pl.veneerAt string_std_1_basic_string_insertAtom.id 0xd4 = none)
    (hdef_grow : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" = false)
    (hgrow : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc") ctx
      (libcxxStringGrowByAndReplaceCappedSpec heapPre heapPost block dq bs srcBs growGuard growStack))
    (hmemmoveUninit : AbiCallOk onExit (pl.symAddr "memmove") ctx
      (memmoveUninitSpec dq srcBs))
    (hmemmoveInBuf : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx
        (memmoveInBufSpec base bufBs dstOff srcOff))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKcm")
      ctx (stringInsertPtrLenSpec heapPre heapPost block dq bs srcBs growGuard growStack) :=
  hsym ▸ string_insert_ptr_len_abi_ok heapPre heapPost block dq bs srcBs growGuard growStack
    hcode hven_grow hven_mm1 hven_mm2 hdef_grow hgrow hmemmoveUninit hmemmoveInBuf hheap

end -- public section

/-! ## 5. V5 Tier-0 (`MidProg`) Proof of `basic_string<char>::insert(size_t, const char*)` -/

private def insertCstrProg : MidProg :=
  MidProg.add MidProg.empty 2 { fn := stringInsertCstr_l2, cc := 0 }

private def insertCstrSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "strlen"
  | 1 => pl.symAddr insertPtrLenSym
  | _ => pl.atomAddr std_1_basic_string_insertAtom.id

private def insertCstrEnv (pl : LinkPlacement) (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (growGuard : Nat → Prop) : Arm64EnvCtx :=
  { symAddr := insertCstrSymAddr pl
    calls := fun s ccId sp =>
      (s = 0 ∧ ccId = 1 ∧ sp = strlenAlignedV4Spec 1 dq srcBs pad) ∨
      (s = 1 ∧ ccId = 2 ∧ sp = insertPtrLenV4Spec 2 heapPre heapPost block dq bs srcBs growGuard)
    callsInd := fun _ _ _ => False
    callConvs := stringInsertCstr_ccTable }

private def insertCstrV4Spec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (growGuard : Nat → Prop) : V4CallSpec SepProp :=
  mkV4GprSpec 0 3 1
    (fun
      | [x0, x1, x2] =>
        ⌜x1.toNat ≤ bs.length ∧
          strlenAlignedTailOk x2 srcBs pad ∧
          (22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length))⌝ ∗
        LibcxxStringAt block x0 bs ∗
        ptsTo x2 dq (srcBs ++ [0#8] ++ pad) ∗
        heapPre
      | _ => ⌜False⌝)
    (fun
      | [x0, x1, x2] => fun
        | [r0] =>
          ⌜r0 = x0⌝ ∗
          LibcxxStringAt block x0 (strInsert bs x1.toNat srcBs) ∗
          ptsTo x2 dq (srcBs ++ [0#8] ++ pad) ∗
          heapPost
        | _ => ⌜False⌝
      | _ => fun _ => ⌜False⌝)

private theorem insert_cstr_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs pad : List (BitVec 8)) (growGuard : Nat → Prop)
    (sPtr pos srcPtr : BitVec 64)
    (hpos : pos.toNat ≤ bs.length) (hstr : strlenAlignedTailOk srcPtr srcBs pad)
    (hguard : 22 < bs.length + srcBs.length → growGuard (bs.length + srcBs.length)) :
    (LibcxxStringAt block sPtr bs ∗ ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ heapPre) ⊢
      wpProgCall arm64V4Arch .erased insertCstrProg
        (insertCstrEnv pl heapPre heapPost block dq bs srcBs pad growGuard)
        { tlsBase := 0#64 } (fun o _ => onExit o) 2 0
        [Val.int W.w64 sPtr, Val.int W.w64 pos, Val.int W.w64 srcPtr]
        (fun rets => matchGprList 1 rets fun
          | [r0] =>
            ⌜r0 = sPtr⌝ ∗
            LibcxxStringAt block sPtr (strInsert bs pos.toNat srcBs) ∗
            ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗
            heapPost
          | _ => ⌜False⌝) := by
  let ext := insertCstrEnv pl heapPre heapPost block dq bs srcBs pad growGuard
  have hSrcNe : srcBs ++ [0#8] ++ pad ≠ [] := by simp
  refine Entails.trans (sepConj_mono (Entails.refl _)
    (sepConj_mono (AtomSep.assert_pure_left (ptsTo_va_bound hSrcNe)) (Entails.refl _))) ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ⌜srcPtr.toNat + (srcBs ++ [0#8] ++ pad).length ≤ USER_VA_LIMIT⌝ ∗
          LibcxxStringAt block sPtr bs ∗ ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ heapPre) ?_
  refine pure_sepConj_elim_left fun hSrcVa => ?_
  have hSrcLenVa : srcPtr.toNat + srcBs.length + 1 + pad.length ≤ USER_VA_LIMIT := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hSrcVa; omega
  have hSrcLen64 : srcBs.length + 1 + pad.length ≤ 2 ^ 64 := by
    unfold USER_VA_LIMIT at hSrcLenVa; omega
  have hSrcSplit := ptsTo_cstr_split srcPtr dq srcBs pad hSrcLen64
  refine wpProgCall_enter (A := arm64V4Arch) (P := insertCstrProg) (sym := 2)
    (mf := { fn := stringInsertCstr_l2, cc := 0 }) rfl rfl fun ab _ => ?_
  dsimp only [midAllocaRes, allocaRes, stringInsertCstr_l2]
  change (LibcxxStringAt block sPtr bs ∗ ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ heapPre) ∗ emp ⊢ _
  rw [sepConj_emp]
  prog_steps_block
  -- Step 1: call `strlen(srcPtr)`
  have hCallStrlen : arm64V4Arch.hasCall ext 0 1 (strlenAlignedV4Spec 1 dq srcBs pad) :=
    Or.inl ⟨rfl, rfl, rfl⟩
  refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (P := insertCstrProg) (ext := ext)
    (spec := strlenAlignedV4Spec 1 dq srcBs pad)
    (F := LibcxxStringAt block sPtr bs ∗ heapPre) rfl hCallStrlen ?_ ?_
  · refine Entails.trans ?_ (bupd_intro _)
    dsimp only [strlenAlignedV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList]
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ (LibcxxStringAt block sPtr bs ∗ heapPre)) ?_
    exact sepConj_mono (pure_sepConj_intro_left hstr (Entails.refl _)) (Entails.refl _)
  · intro rets
    dsimp only [strlenAlignedV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList]
    refine matchGprList_elim1_sep
      (P := fun r0 => ⌜r0 = BitVec.ofNat 64 srcBs.length⌝ ∗
        ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad))
      (F := LibcxxStringAt block sPtr bs ∗ heapPre)
      (Q := fun rets' => wpOps _ _ _ _ _ _ _ (rets'.reverse ++ _) _)
      fun r0 => ?_
    refine Entails.trans (by sep_perm :
        _ ⊢ ⌜r0 = BitVec.ofNat 64 srcBs.length⌝ ∗
            LibcxxStringAt block sPtr bs ∗ ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ heapPre) ?_
    refine pure_sepConj_elim_left fun hr0 => ?_
    subst hr0
    prog_steps_block
    -- Step 2: tail-call `insert(sPtr, pos, srcPtr, srcBs.length)`
    have hCallIns : arm64V4Arch.hasCall ext 1 2
        (insertPtrLenV4Spec 2 heapPre heapPost block dq bs srcBs growGuard) :=
      Or.inr ⟨rfl, rfl, rfl⟩
    refine wpProgTerm_tailCall_ext_bupd (A := arm64V4Arch) (P := insertCstrProg) (ext := ext)
      (spec := insertPtrLenV4Spec 2 heapPre heapPost block dq bs srcBs growGuard)
      (F := ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad)) rfl hCallIns ?_ ?_
    · refine Entails.trans ?_ (bupd_intro _)
      dsimp only [insertPtrLenV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList]
      rw [hSrcSplit]
      have hLenToNat : (BitVec.ofNat 64 srcBs.length).toNat = srcBs.length := by
        unfold USER_VA_LIMIT at hSrcLenVa; rw [BitVec.toNat_ofNat]; omega
      refine Entails.trans (by sep_perm :
          _ ⊢ (LibcxxStringAt block sPtr bs ∗ ptsTo srcPtr dq srcBs ∗ heapPre) ∗
              ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad)) ?_
      exact sepConj_mono (pure_sepConj_intro_left ⟨hpos, hLenToNat, hguard⟩ (Entails.refl _))
        (Entails.refl _)
    · intro rets2
      dsimp only [insertPtrLenV4Spec, mkV4GprSpec, envGetList, envGet, List.map, matchGprList,
        midAllocaRes]
      refine matchGprList_elim1_sep
        (P := fun r0 => ⌜r0 = sPtr⌝ ∗
          LibcxxStringAt block sPtr (strInsert bs pos.toNat srcBs) ∗
          ptsTo srcPtr dq srcBs ∗ heapPost)
        (F := ptsTo (srcPtr + BitVec.ofNat 64 srcBs.length) dq ([0#8] ++ pad))
        (Q := fun rets' => |==> (emp ∗ matchGprList 1 rets' fun
          | [r0] => ⌜r0 = sPtr⌝ ∗ LibcxxStringAt block sPtr (strInsert bs pos.toNat srcBs) ∗
              ptsTo srcPtr dq (srcBs ++ [0#8] ++ pad) ∗ heapPost
          | _ => ⌜False⌝))
        fun r0 => ?_
      dsimp only [matchGprList]
      rw [emp_sepConj, hSrcSplit]
      exact Entails.trans (by sep_perm) (bupd_intro _)

public section

/-- Placement-generic `AbiCallOk` contract for
    `std::__1::basic_string<char>::insert(size_t, const char*)`
    (`std_1_basic_string_insertAtom`, 17 insns), proved on ProofLib V5 Tier 0 (`MidProg`). -/
theorem string_insert_cstr_abi_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (insertStack : Nat := 64)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_insertAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded std_1_basic_string_insertAtom pl)
    (hdef_ins : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKcm" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      (strlenAlignedCallSpec dq srcBs pad).toAbiSpec)
    (hins : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKcm") ctx
      (stringInsertPtrLenSpec heapPre heapPost block dq bs srcBs growGuard (insertStack - 64)))
    (hins_stack : 64 ≤ insertStack := by omega) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_insertAtom.id) ctx
      (stringInsertCstrSpec heapPre heapPost block dq bs srcBs pad growGuard insertStack) := by
  let ext := insertCstrEnv pl heapPre heapPost block dq bs srcBs pad growGuard
  let stackOf : SymId → Nat := fun s =>
    if s == 0 then 0 else if s == 1 then insertStack else 48 + insertStack
  have hLookup0 : stringInsertCstr_ccTable.lookup 0 = some (aapcs64CallConv 3 1 0 0 false) := by decide
  have hLookup1 : stringInsertCstr_ccTable.lookup 1 = some (aapcs64CallConv 1 1 0 0 false) := by decide
  have hLookup2 : stringInsertCstr_ccTable.lookup 2 = some (aapcs64CallConv 4 1 0 0 false) := by decide
  have hSig0 : callConvToCallSig? (aapcs64CallConv 3 1 0 0 false) (stackOf 2) .sysv =
      some (.c 3 1 (48 + insertStack) .sysv) := rfl
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId c sig' sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · change stringInsertCstr_ccTable.lookup 1 = some c at hLk
      rw [hLookup1] at hLk; cases hLk
      have hSig1 : callConvToCallSig? (aapcs64CallConv 1 1 0 0 false) 0 .sysv =
          some (.c 1 1 0 .sysv) := rfl
      change callConvToCallSig? (aapcs64CallConv 1 1 0 0 false) 0 .sysv = some sig' at hSig
      rw [hSig1] at hSig; cases hSig
      exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 1) (nRets := 1) (stackNeed := 0)
        (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hstrlen
    · change stringInsertCstr_ccTable.lookup 2 = some c at hLk
      rw [hLookup2] at hLk; cases hLk
      have hSig2 : callConvToCallSig? (aapcs64CallConv 4 1 0 0 false) insertStack .sysv =
          some (.c 4 1 insertStack .sysv) := rfl
      change callConvToCallSig? (aapcs64CallConv 4 1 0 0 false) insertStack .sysv = some sig' at hSig
      rw [hSig2] at hSig; cases hSig
      exact fnSpecAt_of_abiCallOk_gpr (ccId := 2) (nArgs := 4) (nRets := 1)
        (stackNeed := insertStack) (by dsimp [stringInsertPtrLenSpec]; omega)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hins
  have hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd →
      envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig)
          (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c →
        callConvToCallSig? c (stackOf s) .sysv = some sig' →
        envCtx.calls s cId sp →
        ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr 2) ctx envCtx
        (aapcs64CallConv 3 1 0 0 false) (stackOf 2) .sysv stringInsertCstr_l2 := by
    intro envCtx _ _ _ hEnvCalls
    have hLo := stringInsertCstr_lowerSoundWith onExit pl ctx envCtx insertStack
      (fun d => stackOf d.sym) hcode hven
      (by
        intro d hd
        simp only [stringInsertCstr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> simp [stackOf])
      (by
        intro desc calleeCc sig spec hMem hLk hSig hCall
        simp only [stringInsertCstr_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl
        · refine ⟨rfl, ?_⟩
          simpa [LinkPlacement.resolveTarget, ext, insertCstrEnv, insertCstrSymAddr] using
            hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
        · refine ⟨by simpa [LinkPlacement.isUndefWeakTarget, insertPtrLenSym] using hdef_ins, ?_⟩
          simpa [LinkPlacement.resolveTarget, ext, insertCstrEnv, insertCstrSymAddr,
            insertPtrLenSym] using hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall)
    have hCcEq : stringInsertCstr_cc = aapcs64CallConv 3 1 0 0 false := by decide
    have hSnEq : stringInsertCstr_hints.frameSize + insertStack = stackOf 2 := by
      simp [stringInsertCstr_hints, stackOf]
    simpa [ext, insertCstrEnv, insertCstrSymAddr, hCcEq, hSnEq] using hLo.forget
  exact abiCallOk_of_singleMidFn_noTpidr
    (sym := 2) (ccId := 0) (fn := stringInsertCstr_l2)
    (spec := insertCstrV4Spec heapPre heapPost block dq bs srcBs pad growGuard)
    hExt hLookup0 hSig0 hLower (by
      intro args
      dsimp only [insertCstrV4Spec, mkV4GprSpec]
      refine matchGprList_elim3 (Q := fun a =>
          wpProgCall arm64V4Arch .erased insertCstrProg ext { tlsBase := 0#64 }
            (fun o _ => onExit o) 2 0 a
            (fun rets => matchGprList 3 a fun xs => matchGprList 1 rets
              (match xs with
               | [x0, x1, x2] => fun
                 | [r0] =>
                   ⌜r0 = x0⌝ ∗
                   LibcxxStringAt block x0 (strInsert bs x1.toNat srcBs) ∗
                   ptsTo x2 dq (srcBs ++ [0#8] ++ pad) ∗
                   heapPost
                 | _ => ⌜False⌝
               | _ => fun _ => ⌜False⌝)))
        fun sPtr pos srcPtr => ?_
      dsimp only [matchGprList]
      refine pure_sepConj_elim_left fun ⟨hpos, hstr, hguard⟩ => ?_
      exact insert_cstr_wp heapPre heapPost block dq bs srcBs pad growGuard sPtr pos srcPtr
        hpos hstr hguard)

/-- Placement-generic `FnSpecAt` contract for
    `std::__1::basic_string<char>::insert(size_t, const char*)`. -/
theorem string_insert_cstr_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (insertStack : Nat := 64)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_insertAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded std_1_basic_string_insertAtom pl)
    (hdef_ins : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKcm" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      (strlenAlignedCallSpec dq srcBs pad).toAbiSpec)
    (hins : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKcm") ctx
      (stringInsertPtrLenSpec heapPre heapPost block dq bs srcBs growGuard (insertStack - 64)))
    (hins_stack : 64 ≤ insertStack := by omega) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_1_basic_string_insertAtom.id)
      (stringInsertCstrCallSpec heapPre heapPost block dq bs srcBs pad growGuard insertStack) :=
  fnSpecAt_of_abiCallOk_c 3 1
    (string_insert_cstr_abi_ok heapPre heapPost block dq bs srcBs pad growGuard insertStack
      hcode hven hdef_ins hstrlen hins hins_stack)

/-- Symbol-addressed `@[fn_spec]` theorem for
    `std::__1::basic_string<char>::insert(size_t, const char*)`. -/
@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKc"]
theorem string_insert_cstr_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dq : Dfrac) (bs srcBs pad : List (BitVec 8))
    (growGuard : Nat → Prop := fun _ => True) (insertStack : Nat := 64)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKc" =
      pl.atomAddr std_1_basic_string_insertAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_insertAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded std_1_basic_string_insertAtom pl)
    (hdef_ins : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKcm" = false)
    (hstrlen : AbiCallOk onExit (pl.symAddr "strlen") ctx
      (strlenAlignedCallSpec dq srcBs pad).toAbiSpec)
    (hins : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKcm") ctx
      (stringInsertPtrLenSpec heapPre heapPost block dq bs srcBs growGuard (insertStack - 64)))
    (hins_stack : 64 ≤ insertStack := by omega) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6insertEmPKc")
      ctx (stringInsertCstrSpec heapPre heapPost block dq bs srcBs pad growGuard insertStack) :=
  hsym ▸ string_insert_cstr_abi_ok heapPre heapPost block dq bs srcBs pad growGuard insertStack
    hcode hven hdef_ins hstrlen hins hins_stack

end -- public section

end VerifiedLibraries.Libcxx
