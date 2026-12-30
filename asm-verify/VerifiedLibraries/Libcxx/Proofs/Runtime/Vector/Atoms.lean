/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.Object.PlacementTransport

/-!
# Canonical Byte-Matched `CodeAtom` Templates for LLVM 22 `libc++` `<vector>`

Defines the canonical AArch64 `CodeAtom` templates, `by decide` byte/relocation matchers, and
`pullPlacement0` transport lemmas for LLVM 22 `libc++` `std::vector` instantiations:
1. `vecU8EmplaceBackCanonAtom`: `-fno-exceptions` `std::__1::vector<uint8_t>::emplace_back`
   slow-path growth lambda (`204` B, `51` insns, `4` `.call26` relocs: `_Znwm`, `memcpy`,
   `_ZdlPvm`, `__throw_length_error`).
2. `vecU8EmplaceBackEhCanonAtom`: `-fexceptions` `std::__1::vector<uint8_t>::emplace_back`
   slow-path growth lambda (`204` B, `51` insns, `4` `.call26` relocs, with `-fexceptions`
   frame-pointer prologue/epilogue scheduling).
3. `vecU8InsertWithSizeCanonAtom`: `-fno-exceptions`
   `std::__1::vector<uint8_t>::__insert_with_size` (`512` B, `128` insns, `9` `.call26` relocs:
   `_Znwm`, `memmove`, `memcpy`, `_ZdlPvm`, `__throw_length_error`).
4. `vecU8InsertWithSizeEhCanonAtom`: `-fexceptions`
   `std::__1::vector<uint8_t>::__insert_with_size` (`512` B, `128` insns, `9` `.call26` relocs,
   with `-fexceptions` frame-pointer prologue scheduling).
5. `vecPod16EmplaceBackCanonAtom`: `-fno-exceptions` 16-byte trivially-copyable POD
   `std::__1::vector<T>::emplace_back` slow-path growth lambda (`220` B, `55` insns, `5` `.call26`
   relocs: `_Znwm`, `memcpy`, `_ZdlPvm`, `__throw_length_error`, `__throw_bad_array_new_length`).
6. `vecPod16PushBackCanonAtom`: `-fno-exceptions` 16-byte trivially-copyable POD
   `std::__1::vector<T>::push_back(const T&)` (`96` B, `24` insns, `1` `.call26` reloc to the
   slow-path growth lambda).
7. `vecPod32EmplaceBackCanonAtom`: `-fno-exceptions` 32-byte trivially-copyable POD
   `std::__1::vector<T>::emplace_back` 1-arg slow-path growth lambda (`220` B, `55` insns, `5`
   `.call26` relocs: `_Znwm`, `memcpy`, `_ZdlPvm`, `__throw_length_error`,
   `__throw_bad_array_new_length`).
8. `vecPod32PairEmplaceBackSlowCanonAtom`: `-fno-exceptions` 32-byte pair-of-16B-POD
   `std::__1::vector<std::pair<A, B>>::emplace_back(a, b)` 2-arg slow-path growth lambda (`236` B,
   `59` insns, `5` `.call26` relocs: `_Znwm`, `memcpy`, `_ZdlPvm`, `__throw_length_error`,
   `__throw_bad_array_new_length`).
9. `vecPod32PairEmplaceBackCanonAtom`: `-fno-exceptions` 32-byte pair-of-16B-POD
   `std::__1::vector<std::pair<A, B>>::emplace_back(a, b)` (`108` B, `27` insns, `1` `.call26`
   reloc to the 2-arg slow-path growth lambda).
10. `vecPod40EmplaceBackCanonAtom`: `-fno-exceptions` 40-byte trivially-copyable POD
    `std::__1::vector<T>::emplace_back` 1-arg slow-path growth lambda (`256` B, `64` insns, `5`
    `.call26` relocs: `_Znwm`, `memcpy`, `_ZdlPvm`, `__throw_length_error`,
    `__throw_bad_array_new_length`).
11. `vecPod40EmplaceBackEhCanonAtom`: `-fexceptions` 40-byte trivially-copyable POD
    `std::__1::vector<T>::emplace_back` 1-arg slow-path growth lambda (`256` B, `64` insns, `5`
    `.call26` relocs, with `-fexceptions` frame-pointer prologue/epilogue scheduling).

All relocations across all eleven templates are non-GOT `.sym` relocations (zero `.atom`
relocations). The `by decide` matchers parameterize over downstream ABI-tagged or
element-type-mangled symbol names (supporting arbitrary LLVM inline-namespace ABI tags such as
`B9nqn220108`, `B9nin220108`, and `B9nqe220108`, and arbitrary 16-, 32-, and 40-byte POD element
types `T`) via `pullPlacement0`, plus a section-local `.atom` throw-stub matcher for
internal-linkage 40-byte POD types under `-fexceptions`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace VerifiedLibraries.Libcxx.Vector

open Arm64 AtomSep AtomSep.ObjLink AtomSep.ABI.V2

/-! ## 1. Canonical Atom IDs & Default Mangled Symbol Names -/

/-- Canonical `AtomId` for `-fno-exceptions` `std::__1::vector<uint8_t>::emplace_back` slow path. -/
@[expose] def canonVecU8EmplaceBackId : AtomId := AtomId.mk "libcxx_vector_canon" 0

/-- Canonical `AtomId` for `-fexceptions` `std::__1::vector<uint8_t>::emplace_back` slow path. -/
@[expose] def canonVecU8EmplaceBackEhId : AtomId := AtomId.mk "libcxx_vector_canon" 1

/-- Canonical `AtomId` for `-fno-exceptions` `std::__1::vector<uint8_t>::__insert_with_size`. -/
@[expose] def canonVecU8InsertId : AtomId := AtomId.mk "libcxx_vector_canon" 2

/-- Canonical `AtomId` for `-fexceptions` `std::__1::vector<uint8_t>::__insert_with_size`. -/
@[expose] def canonVecU8InsertEhId : AtomId := AtomId.mk "libcxx_vector_canon" 3

/-- Canonical `AtomId` for 16-byte POD `std::__1::vector<T>::emplace_back` slow path. -/
@[expose] def canonVecPod16EmplaceBackId : AtomId := AtomId.mk "libcxx_vector_canon" 4

/-- Canonical `AtomId` for 16-byte POD `std::__1::vector<T>::push_back(const T&)`. -/
@[expose] def canonVecPod16PushBackId : AtomId := AtomId.mk "libcxx_vector_canon" 5

/-- Canonical `AtomId` for 32-byte POD `std::__1::vector<T>::emplace_back` slow path. -/
@[expose] def canonVecPod32EmplaceBackId : AtomId := AtomId.mk "libcxx_vector_canon" 6

/-- Canonical `AtomId` for 32-byte pair-of-16B-POD `std::__1::vector<pair<A, B>>::emplace_back`
    2-arg slow path. -/
@[expose] def canonVecPod32PairEmplaceBackSlowId : AtomId := AtomId.mk "libcxx_vector_canon" 7

/-- Canonical `AtomId` for 32-byte pair-of-16B-POD `std::__1::vector<pair<A, B>>::emplace_back`. -/
@[expose] def canonVecPod32PairEmplaceBackId : AtomId := AtomId.mk "libcxx_vector_canon" 8

/-- Canonical `AtomId` for `-fno-exceptions` 40-byte POD `std::__1::vector<T>::emplace_back`
    slow path. -/
@[expose] def canonVecPod40EmplaceBackId : AtomId := AtomId.mk "libcxx_vector_canon" 9

/-- Canonical `AtomId` for `-fexceptions` 40-byte POD `std::__1::vector<T>::emplace_back`
    slow path. -/
@[expose] def canonVecPod40EmplaceBackEhId : AtomId := AtomId.mk "libcxx_vector_canon" 10

/-- Canonical `AtomId` for 8-byte POD `std::__1::vector<T>::emplace_back` slow path. -/
@[expose] def canonVecPod8EmplaceBackId : AtomId := AtomId.mk "libcxx_vector_canon" 11

/-- Canonical `AtomId` for 8-byte POD `std::__1::vector<T>::__assign_with_size`. -/
@[expose] def canonVecPod8AssignWithSizeId : AtomId := AtomId.mk "libcxx_vector_canon" 12

/-- Canonical `AtomId` for 8-byte POD `std::__1::vector<T>::reserve(size_t)`. -/
@[expose] def canonVecPod8ReserveId : AtomId := AtomId.mk "libcxx_vector_canon" 13

/-- Canonical `AtomId` for 16-byte POD `std::__1::vector<T>::__insert_with_size`. -/
@[expose] def canonVecPod16InsertWithSizeId : AtomId := AtomId.mk "libcxx_vector_canon" 14

/-- Canonical `AtomId` for 4-byte POD `std::__1::vector<T>::emplace_back` 1-arg slow path. -/
@[expose] def canonVecPod4EmplaceBackId : AtomId := AtomId.mk "libcxx_vector_canon" 15

/-- Canonical `AtomId` for 4-byte POD `std::__1::vector<T>::emplace_back` 0-arg zero-init slow path. -/
@[expose] def canonVecPod4ZeroEmplaceBackId : AtomId := AtomId.mk "libcxx_vector_canon" 16

/-- Canonical mangled symbol name for 4-byte POD `std::__1::vector<Pod4>::__throw_length_error()`. -/
@[expose] def vecPod4ThrowLengthErrorSym : String :=
  "_ZNSt3__16vectorI4Pod4NS_9allocatorIS0_EEE20__throw_length_errorB9nqn220108Ev"

/-- Canonical mangled symbol name for 8-byte POD `std::__1::vector<Pod8>::__throw_length_error()`. -/
@[expose] def vecPod8ThrowLengthErrorSym : String :=
  "_ZNSt3__16vectorI4Pod8NS_9allocatorIS0_EEE20__throw_length_errorB9nqn220108Ev"

/-- Canonical mangled symbol name for `std::__1::vector<uint8_t>::__throw_length_error()`. -/
@[expose] def vecU8ThrowLengthErrorSym : String :=
  "_ZNSt3__16vectorIhNS_9allocatorIhEEE20__throw_length_errorB9nqn220108Ev"

/-- Canonical mangled symbol name for 16-byte POD `std::__1::vector<Pod16>::__throw_length_error()`. -/
@[expose] def vecPod16ThrowLengthErrorSym : String :=
  "_ZNSt3__16vectorI5Pod16NS_9allocatorIS0_EEE20__throw_length_errorB9nqn220108Ev"

/-- Canonical mangled symbol name for 32-byte POD `std::__1::vector<Pod32>::__throw_length_error()`. -/
@[expose] def vecPod32ThrowLengthErrorSym : String :=
  "_ZNSt3__16vectorI5Pod32NS_9allocatorIS0_EEE20__throw_length_errorB9nqn220108Ev"

/-- Canonical mangled symbol name for 32-byte pair-of-16B-POD
    `std::__1::vector<std::pair<Pod16, Pod16>>::__throw_length_error()`. -/
@[expose] def vecPod32PairThrowLengthErrorSym : String :=
  "_ZNSt3__16vectorINS_4pairI5Pod16S2_EENS_9allocatorIS3_EEE20__throw_length_errorB9nqn220108Ev"

/-- Canonical mangled symbol name for 40-byte POD `std::__1::vector<Pod40>::__throw_length_error()`. -/
@[expose] def vecPod40ThrowLengthErrorSym : String :=
  "_ZNSt3__16vectorI5Pod40NS_9allocatorIS0_EEE20__throw_length_errorB9nqn220108Ev"

/-- Canonical mangled symbol name for `std::__throw_bad_array_new_length()`. -/
@[expose] def stdThrowBadArrayNewLengthSym : String :=
  "_ZSt28__throw_bad_array_new_lengthB9nqn220108v"

/-- Canonical mangled symbol name for 16-byte POD `std::__1::vector<Pod16>::emplace_back`
    slow-path growth lambda. -/
@[expose] def vecPod16EmplaceBackSlowSym : String :=
  "_ZZNSt3__16vectorI5Pod16NS_9allocatorIS0_EEE12emplace_backIJRKS0_EEERS0_DpOT_ENKUlvE0_clEv"

/-- Canonical mangled symbol name for 32-byte pair-of-16B-POD
    `std::__1::vector<std::pair<Pod16, Pod16>>::emplace_back` 2-arg slow-path growth lambda. -/
@[expose] def vecPod32PairEmplaceBackSlowSym : String :=
  "_ZZNSt3__16vectorINS_4pairI5Pod16S2_EENS_9allocatorIS3_EEE12emplace_backIJRS2_S6_EEERS3_DpOT_ENKUlvE0_clEv"

/-! ## 2. Canonical `CodeAtom` Templates -/

/-- Canonical `CodeAtom` (`204` B, `51` insns, `4` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `-fno-exceptions` `std::__1::vector<uint8_t>::emplace_back` slow-path growth lambda. -/
@[expose] def vecU8EmplaceBackCanonAtom : CodeAtom := {
  id := canonVecU8EmplaceBackId,
  debugName := ".text._ZZNSt3__16vectorIhNS_9allocatorIhEEE12emplace_backIJhEEERhDpOT_ENKUlvE0_clEv",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfa#8, 0x67#8, 0x01#8, 0xa9#8, 0x19#8, 0x08#8, 0x40#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0x34#8, 0x23#8, 0x40#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8,
    0x16#8, 0x01#8, 0x14#8, 0xcb#8, 0xc8#8, 0x06#8, 0x00#8, 0xb1#8, 0x04#8, 0x05#8, 0x00#8, 0x54#8, 0x29#8, 0x0b#8, 0x40#8, 0xf9#8,
    0x0a#8, 0x00#8, 0xf8#8, 0x92#8, 0x1a#8, 0x04#8, 0x40#8, 0xf9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x35#8, 0x01#8, 0x14#8, 0xcb#8,
    0xa9#8, 0xfa#8, 0x7f#8, 0xd3#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0x28#8, 0x81#8, 0x88#8, 0x9a#8, 0xbf#8, 0x02#8, 0x0a#8, 0xeb#8,
    0x09#8, 0x00#8, 0xf0#8, 0x92#8, 0x17#8, 0x31#8, 0x89#8, 0x9a#8, 0xb7#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8, 0xf8#8, 0x03#8, 0x1f#8, 0xaa#8,
    0x48#8, 0x03#8, 0x40#8, 0x39#8, 0x1a#8, 0x03#8, 0x16#8, 0x8b#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x17#8, 0x03#8, 0x17#8, 0x8b#8, 0x48#8, 0x17#8, 0x00#8, 0x38#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x38#8, 0x6b#8, 0x00#8, 0xa9#8, 0x37#8, 0x0b#8, 0x00#8, 0xf9#8, 0x94#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x02#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8,
    0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0x1a#8, 0x01#8, 0x00#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfa#8, 0x67#8, 0x41#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x60, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x8c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0xa4, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0xc8, kind := .call26, target := .sym vecU8ThrowLengthErrorSym true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`204` B, `51` insns, `4` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `-fexceptions` `std::__1::vector<uint8_t>::emplace_back` slow-path growth lambda. -/
@[expose] def vecU8EmplaceBackEhCanonAtom : CodeAtom := {
  id := canonVecU8EmplaceBackEhId,
  debugName := ".text._ZZNSt3__16vectorIhNS_9allocatorIhEEE12emplace_backIJhEEERhDpOT_ENKUlvE0_clEv.eh",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfa#8, 0x67#8, 0x01#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x19#8, 0x08#8, 0x40#8, 0xf9#8, 0x34#8, 0x23#8, 0x40#8, 0xa9#8,
    0x16#8, 0x01#8, 0x14#8, 0xcb#8, 0xc8#8, 0x06#8, 0x00#8, 0xb1#8, 0x04#8, 0x05#8, 0x00#8, 0x54#8, 0x29#8, 0x0b#8, 0x40#8, 0xf9#8,
    0x0a#8, 0x00#8, 0xf8#8, 0x92#8, 0x1a#8, 0x04#8, 0x40#8, 0xf9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x35#8, 0x01#8, 0x14#8, 0xcb#8,
    0xa9#8, 0xfa#8, 0x7f#8, 0xd3#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0x28#8, 0x81#8, 0x88#8, 0x9a#8, 0xbf#8, 0x02#8, 0x0a#8, 0xeb#8,
    0x09#8, 0x00#8, 0xf0#8, 0x92#8, 0x17#8, 0x31#8, 0x89#8, 0x9a#8, 0xb7#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8, 0xf8#8, 0x03#8, 0x1f#8, 0xaa#8,
    0x48#8, 0x03#8, 0x40#8, 0x39#8, 0x1a#8, 0x03#8, 0x16#8, 0x8b#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x17#8, 0x03#8, 0x17#8, 0x8b#8, 0x48#8, 0x17#8, 0x00#8, 0x38#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x38#8, 0x6b#8, 0x00#8, 0xa9#8, 0x37#8, 0x0b#8, 0x00#8, 0xf9#8, 0x94#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x02#8, 0x40#8, 0xf9#8, 0x1a#8, 0x01#8, 0x00#8, 0xf9#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfa#8, 0x67#8, 0x41#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x60, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x8c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0xa4, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0xc8, kind := .call26, target := .sym vecU8ThrowLengthErrorSym true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`512` B, `128` insns, `9` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `-fno-exceptions` `std::__1::vector<uint8_t>::__insert_with_size`. -/
@[expose] def vecU8InsertWithSizeCanonAtom : CodeAtom := {
  id := canonVecU8InsertId,
  debugName := ".text._ZNSt3__16vectorIhNS_9allocatorIhEEE18__insert_with_sizeB9nqn220108INS_17_ClassicAlgPolicyEPKhS7_EENS_11__wrap_iterIPhEENS8_IS7_EET0_T1_l",
  align := 4,
  bytes := [
    0xff#8, 0xc3#8, 0x01#8, 0xd1#8, 0xf4#8, 0x4f#8, 0x06#8, 0xa9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0x9f#8, 0x04#8, 0x00#8, 0xf1#8,
    0xfd#8, 0x7b#8, 0x01#8, 0xa9#8, 0xfd#8, 0x43#8, 0x00#8, 0x91#8, 0xfc#8, 0x6f#8, 0x02#8, 0xa9#8, 0xfa#8, 0x67#8, 0x03#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x04#8, 0xa9#8, 0xf6#8, 0x57#8, 0x05#8, 0xa9#8, 0x8b#8, 0x0d#8, 0x00#8, 0x54#8, 0x1c#8, 0xa0#8, 0x40#8, 0xa9#8,
    0xf5#8, 0x03#8, 0x04#8, 0xaa#8, 0xf4#8, 0x03#8, 0x02#8, 0xaa#8, 0x09#8, 0x01#8, 0x1c#8, 0xcb#8, 0x9f#8, 0x00#8, 0x09#8, 0xeb#8,
    0x8d#8, 0x02#8, 0x00#8, 0x54#8, 0x16#8, 0x00#8, 0x40#8, 0xf9#8, 0x89#8, 0x03#8, 0x16#8, 0xcb#8, 0x29#8, 0x01#8, 0x15#8, 0xab#8,
    0x64#8, 0x0d#8, 0x00#8, 0x54#8, 0x17#8, 0x01#8, 0x16#8, 0xcb#8, 0x0a#8, 0x00#8, 0xf8#8, 0x92#8, 0x78#8, 0x02#8, 0x16#8, 0xcb#8,
    0xe8#8, 0xfa#8, 0x7f#8, 0xd3#8, 0xe0#8, 0x07#8, 0x00#8, 0xf9#8, 0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0x08#8, 0x81#8, 0x89#8, 0x9a#8,
    0xff#8, 0x02#8, 0x0a#8, 0xeb#8, 0x09#8, 0x00#8, 0xf0#8, 0x92#8, 0x1b#8, 0x31#8, 0x89#8, 0x9a#8, 0xbb#8, 0x04#8, 0x00#8, 0xb4#8,
    0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfa#8, 0x03#8, 0x00#8, 0xaa#8, 0x22#8, 0x00#8, 0x00#8, 0x14#8,
    0x96#8, 0x03#8, 0x13#8, 0xcb#8, 0xbf#8, 0x02#8, 0x16#8, 0xeb#8, 0x8d#8, 0x01#8, 0x00#8, 0x54#8, 0x89#8, 0x02#8, 0x16#8, 0x8b#8,
    0x3f#8, 0x01#8, 0x03#8, 0xeb#8, 0xe0#8, 0x06#8, 0x00#8, 0x54#8, 0x68#8, 0x00#8, 0x13#8, 0x8b#8, 0xea#8, 0x03#8, 0x1c#8, 0xaa#8,
    0x08#8, 0x01#8, 0x14#8, 0xcb#8, 0x2b#8, 0x15#8, 0x40#8, 0x38#8, 0x3f#8, 0x01#8, 0x03#8, 0xeb#8, 0x4b#8, 0x15#8, 0x00#8, 0x38#8,
    0xa1#8, 0xff#8, 0xff#8, 0x54#8, 0x30#8, 0x00#8, 0x00#8, 0x14#8, 0x88#8, 0x03#8, 0x15#8, 0xcb#8, 0x69#8, 0x02#8, 0x15#8, 0x8b#8,
    0x1f#8, 0x01#8, 0x1c#8, 0xeb#8, 0x82#8, 0x03#8, 0x09#8, 0xcb#8, 0xe9#8, 0x03#8, 0x1c#8, 0xaa#8, 0xa2#8, 0x00#8, 0x00#8, 0x54#8,
    0x0a#8, 0x15#8, 0x40#8, 0x38#8, 0x1f#8, 0x01#8, 0x1c#8, 0xeb#8, 0x2a#8, 0x15#8, 0x00#8, 0x38#8, 0xa1#8, 0xff#8, 0xff#8, 0x54#8,
    0x09#8, 0x04#8, 0x00#8, 0xf9#8, 0x80#8, 0x03#8, 0x02#8, 0xcb#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0x32#8, 0x00#8, 0x00#8, 0x14#8,
    0xfa#8, 0x03#8, 0x1f#8, 0xaa#8, 0x59#8, 0x03#8, 0x18#8, 0x8b#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe0#8, 0x03#8, 0x19#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x34#8, 0x03#8, 0x15#8, 0x8b#8, 0x95#8, 0x03#8, 0x13#8, 0xcb#8,
    0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0x5b#8, 0x03#8, 0x1b#8, 0x8b#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x94#8, 0x02#8, 0x15#8, 0x8b#8, 0xf5#8, 0x07#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x1a#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0xe2#8, 0x03#8, 0x18#8, 0xaa#8, 0xb3#8, 0x06#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xba#8, 0x52#8, 0x00#8, 0xa9#8, 0xbb#8, 0x0a#8, 0x00#8, 0xf9#8, 0x96#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf3#8, 0x03#8, 0x19#8, 0xaa#8, 0x17#8, 0x00#8, 0x00#8, 0x14#8,
    0xe8#8, 0x03#8, 0x1c#8, 0xaa#8, 0xdf#8, 0x06#8, 0x00#8, 0xf1#8, 0x08#8, 0x04#8, 0x00#8, 0xf9#8, 0x6b#8, 0x02#8, 0x00#8, 0x54#8,
    0x09#8, 0x01#8, 0x15#8, 0xcb#8, 0x6a#8, 0x02#8, 0x15#8, 0x8b#8, 0x3f#8, 0x01#8, 0x1c#8, 0xeb#8, 0x02#8, 0x01#8, 0x0a#8, 0xcb#8,
    0xea#8, 0x03#8, 0x08#8, 0xaa#8, 0xa2#8, 0x00#8, 0x00#8, 0x54#8, 0x2b#8, 0x15#8, 0x40#8, 0x38#8, 0x3f#8, 0x01#8, 0x1c#8, 0xeb#8,
    0x4b#8, 0x15#8, 0x00#8, 0x38#8, 0xa1#8, 0xff#8, 0xff#8, 0x54#8, 0x0a#8, 0x04#8, 0x00#8, 0xf9#8, 0x00#8, 0x01#8, 0x02#8, 0xcb#8,
    0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xf4#8, 0x4f#8, 0x46#8, 0xa9#8,
    0xf6#8, 0x57#8, 0x45#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x44#8, 0xa9#8, 0xfa#8, 0x67#8, 0x43#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x42#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0x41#8, 0xa9#8, 0xff#8, 0xc3#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x84, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0xfc, kind := .call26, target := .sym "memmove" false, addend := 0 },
    { offset := 0x124, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x140, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x15c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x174, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x1c4, kind := .call26, target := .sym "memmove" false, addend := 0 },
    { offset := 0x1d4, kind := .call26, target := .sym "memmove" false, addend := 0 },
    { offset := 0x1fc, kind := .call26, target := .sym vecU8ThrowLengthErrorSym true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`512` B, `128` insns, `9` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `-fexceptions` `std::__1::vector<uint8_t>::__insert_with_size`. -/
@[expose] def vecU8InsertWithSizeEhCanonAtom : CodeAtom := {
  id := canonVecU8InsertEhId,
  debugName := ".text._ZNSt3__16vectorIhNS_9allocatorIhEEE18__insert_with_sizeB9nqn220108INS_17_ClassicAlgPolicyEPKhS7_EENS_11__wrap_iterIPhEENS8_IS7_EET0_T1_l.eh",
  align := 4,
  bytes := [
    0xff#8, 0xc3#8, 0x01#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x01#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x02#8, 0xa9#8, 0xfa#8, 0x67#8, 0x03#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x04#8, 0xa9#8, 0xf6#8, 0x57#8, 0x05#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x06#8, 0xa9#8, 0xfd#8, 0x43#8, 0x00#8, 0x91#8,
    0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0x9f#8, 0x04#8, 0x00#8, 0xf1#8, 0x8b#8, 0x0d#8, 0x00#8, 0x54#8, 0x1c#8, 0xa0#8, 0x40#8, 0xa9#8,
    0xf5#8, 0x03#8, 0x04#8, 0xaa#8, 0xf4#8, 0x03#8, 0x02#8, 0xaa#8, 0x09#8, 0x01#8, 0x1c#8, 0xcb#8, 0x9f#8, 0x00#8, 0x09#8, 0xeb#8,
    0x8d#8, 0x02#8, 0x00#8, 0x54#8, 0x16#8, 0x00#8, 0x40#8, 0xf9#8, 0x89#8, 0x03#8, 0x16#8, 0xcb#8, 0x29#8, 0x01#8, 0x15#8, 0xab#8,
    0x64#8, 0x0d#8, 0x00#8, 0x54#8, 0x17#8, 0x01#8, 0x16#8, 0xcb#8, 0x0a#8, 0x00#8, 0xf8#8, 0x92#8, 0x78#8, 0x02#8, 0x16#8, 0xcb#8,
    0xe8#8, 0xfa#8, 0x7f#8, 0xd3#8, 0xe0#8, 0x07#8, 0x00#8, 0xf9#8, 0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0x08#8, 0x81#8, 0x89#8, 0x9a#8,
    0xff#8, 0x02#8, 0x0a#8, 0xeb#8, 0x09#8, 0x00#8, 0xf0#8, 0x92#8, 0x1b#8, 0x31#8, 0x89#8, 0x9a#8, 0xbb#8, 0x04#8, 0x00#8, 0xb4#8,
    0xe0#8, 0x03#8, 0x1b#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfa#8, 0x03#8, 0x00#8, 0xaa#8, 0x22#8, 0x00#8, 0x00#8, 0x14#8,
    0x96#8, 0x03#8, 0x13#8, 0xcb#8, 0xbf#8, 0x02#8, 0x16#8, 0xeb#8, 0x8d#8, 0x01#8, 0x00#8, 0x54#8, 0x89#8, 0x02#8, 0x16#8, 0x8b#8,
    0x3f#8, 0x01#8, 0x03#8, 0xeb#8, 0xe0#8, 0x06#8, 0x00#8, 0x54#8, 0x68#8, 0x00#8, 0x13#8, 0x8b#8, 0xea#8, 0x03#8, 0x1c#8, 0xaa#8,
    0x08#8, 0x01#8, 0x14#8, 0xcb#8, 0x2b#8, 0x15#8, 0x40#8, 0x38#8, 0x3f#8, 0x01#8, 0x03#8, 0xeb#8, 0x4b#8, 0x15#8, 0x00#8, 0x38#8,
    0xa1#8, 0xff#8, 0xff#8, 0x54#8, 0x30#8, 0x00#8, 0x00#8, 0x14#8, 0x88#8, 0x03#8, 0x15#8, 0xcb#8, 0x69#8, 0x02#8, 0x15#8, 0x8b#8,
    0x1f#8, 0x01#8, 0x1c#8, 0xeb#8, 0x82#8, 0x03#8, 0x09#8, 0xcb#8, 0xe9#8, 0x03#8, 0x1c#8, 0xaa#8, 0xa2#8, 0x00#8, 0x00#8, 0x54#8,
    0x0a#8, 0x15#8, 0x40#8, 0x38#8, 0x1f#8, 0x01#8, 0x1c#8, 0xeb#8, 0x2a#8, 0x15#8, 0x00#8, 0x38#8, 0xa1#8, 0xff#8, 0xff#8, 0x54#8,
    0x09#8, 0x04#8, 0x00#8, 0xf9#8, 0x80#8, 0x03#8, 0x02#8, 0xcb#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0x32#8, 0x00#8, 0x00#8, 0x14#8,
    0xfa#8, 0x03#8, 0x1f#8, 0xaa#8, 0x59#8, 0x03#8, 0x18#8, 0x8b#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe0#8, 0x03#8, 0x19#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x34#8, 0x03#8, 0x15#8, 0x8b#8, 0x95#8, 0x03#8, 0x13#8, 0xcb#8,
    0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0x5b#8, 0x03#8, 0x1b#8, 0x8b#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x94#8, 0x02#8, 0x15#8, 0x8b#8, 0xf5#8, 0x07#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x1a#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0xe2#8, 0x03#8, 0x18#8, 0xaa#8, 0xb3#8, 0x06#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xba#8, 0x52#8, 0x00#8, 0xa9#8, 0xbb#8, 0x0a#8, 0x00#8, 0xf9#8, 0x96#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf3#8, 0x03#8, 0x19#8, 0xaa#8, 0x17#8, 0x00#8, 0x00#8, 0x14#8,
    0xe8#8, 0x03#8, 0x1c#8, 0xaa#8, 0xdf#8, 0x06#8, 0x00#8, 0xf1#8, 0x08#8, 0x04#8, 0x00#8, 0xf9#8, 0x6b#8, 0x02#8, 0x00#8, 0x54#8,
    0x09#8, 0x01#8, 0x15#8, 0xcb#8, 0x6a#8, 0x02#8, 0x15#8, 0x8b#8, 0x3f#8, 0x01#8, 0x1c#8, 0xeb#8, 0x02#8, 0x01#8, 0x0a#8, 0xcb#8,
    0xea#8, 0x03#8, 0x08#8, 0xaa#8, 0xa2#8, 0x00#8, 0x00#8, 0x54#8, 0x2b#8, 0x15#8, 0x40#8, 0x38#8, 0x3f#8, 0x01#8, 0x1c#8, 0xeb#8,
    0x4b#8, 0x15#8, 0x00#8, 0x38#8, 0xa1#8, 0xff#8, 0xff#8, 0x54#8, 0x0a#8, 0x04#8, 0x00#8, 0xf9#8, 0x00#8, 0x01#8, 0x02#8, 0xcb#8,
    0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xf4#8, 0x4f#8, 0x46#8, 0xa9#8,
    0xf6#8, 0x57#8, 0x45#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x44#8, 0xa9#8, 0xfa#8, 0x67#8, 0x43#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x42#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0x41#8, 0xa9#8, 0xff#8, 0xc3#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x84, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0xfc, kind := .call26, target := .sym "memmove" false, addend := 0 },
    { offset := 0x124, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x140, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x15c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x174, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x1c4, kind := .call26, target := .sym "memmove" false, addend := 0 },
    { offset := 0x1d4, kind := .call26, target := .sym "memmove" false, addend := 0 },
    { offset := 0x1fc, kind := .call26, target := .sym vecU8ThrowLengthErrorSym true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`220` B, `55` insns, `5` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `-fno-exceptions` 16-byte trivially-copyable POD `std::__1::vector<T>::emplace_back`
    slow-path growth lambda. -/
@[expose] def vecPod16EmplaceBackCanonAtom : CodeAtom := {
  id := canonVecPod16EmplaceBackId,
  debugName := ".text._ZZNSt3__16vectorI5Pod16NS_9allocatorIS0_EEE12emplace_backIJRKS0_EEERS0_DpOT_ENKUlvE0_clEv",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfa#8, 0x67#8, 0x01#8, 0xa9#8, 0x19#8, 0x08#8, 0x40#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0x34#8, 0x23#8, 0x40#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8,
    0x16#8, 0x01#8, 0x14#8, 0xcb#8, 0xd8#8, 0xfe#8, 0x44#8, 0x93#8, 0x08#8, 0x07#8, 0x00#8, 0x91#8, 0x09#8, 0xfd#8, 0x7c#8, 0xd3#8,
    0x29#8, 0x05#8, 0x00#8, 0xb5#8, 0x29#8, 0x0b#8, 0x40#8, 0xf9#8, 0xea#8, 0xeb#8, 0x7c#8, 0xb2#8, 0x35#8, 0x01#8, 0x14#8, 0xcb#8,
    0xa9#8, 0xfe#8, 0x43#8, 0x93#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0x28#8, 0x81#8, 0x88#8, 0x9a#8, 0xbf#8, 0x02#8, 0x0a#8, 0xeb#8,
    0x09#8, 0x00#8, 0xfe#8, 0x92#8, 0x08#8, 0x31#8, 0x89#8, 0x9a#8, 0x09#8, 0xfd#8, 0x7c#8, 0xd3#8, 0xe9#8, 0x03#8, 0x00#8, 0xb5#8,
    0x17#8, 0xed#8, 0x7c#8, 0xd3#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x1a#8, 0x04#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x00#8, 0x16#8, 0x8b#8, 0x40#8, 0x03#8, 0xc0#8, 0x3d#8, 0x1a#8, 0x00#8, 0x17#8, 0x8b#8,
    0x18#8, 0x11#8, 0x18#8, 0xcb#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x01#8, 0x80#8, 0x3d#8,
    0x17#8, 0x41#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x38#8, 0x5f#8, 0x00#8, 0xa9#8,
    0x3a#8, 0x0b#8, 0x00#8, 0xf9#8, 0x94#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x02#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8,
    0x17#8, 0x01#8, 0x00#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfa#8, 0x67#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x70, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x98, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0xb0, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0xd4, kind := .call26, target := .sym vecPod16ThrowLengthErrorSym true, addend := 0 },
    { offset := 0xd8, kind := .call26, target := .sym stdThrowBadArrayNewLengthSym true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`96` B, `24` insns, `1` non-GOT `.sym` reloc) for LLVM 22 `libc++`
    `-fno-exceptions` 16-byte trivially-copyable POD `std::__1::vector<T>::push_back(const T&)`. -/
@[expose] def vecPod16PushBackCanonAtom : CodeAtom := {
  id := canonVecPod16PushBackId,
  debugName := ".text._ZNSt3__16vectorI5Pod16NS_9allocatorIS0_EEE9push_backB9nqn220108ERKS0_",
  align := 4,
  bytes := [
    0xff#8, 0x03#8, 0x01#8, 0xd1#8, 0x08#8, 0xa8#8, 0x40#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x02#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8,
    0xf3#8, 0x1b#8, 0x00#8, 0xf9#8, 0xa9#8, 0x63#8, 0x00#8, 0x91#8, 0xe0#8, 0x0f#8, 0x00#8, 0xf9#8, 0x1f#8, 0x01#8, 0x0a#8, 0xeb#8,
    0xa8#8, 0x0f#8, 0x00#8, 0xf9#8, 0xe9#8, 0x87#8, 0x00#8, 0xa9#8, 0x02#8, 0x01#8, 0x00#8, 0x54#8, 0x20#8, 0x00#8, 0xc0#8, 0x3d#8,
    0x00#8, 0x05#8, 0x81#8, 0x3c#8, 0xfd#8, 0x7b#8, 0x42#8, 0xa9#8, 0xf3#8, 0x1b#8, 0x40#8, 0xf9#8, 0x08#8, 0x04#8, 0x00#8, 0xf9#8,
    0xff#8, 0x03#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x23#8, 0x00#8, 0x91#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa8#8, 0x0f#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xf6#8, 0xff#8, 0xff#8, 0x17#8
  ],
  relocs := [
    { offset := 0x50, kind := .call26, target := .sym vecPod16EmplaceBackSlowSym true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`220` B, `55` insns, `5` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `-fno-exceptions` 32-byte trivially-copyable POD `std::__1::vector<T>::emplace_back`
    1-arg slow-path growth lambda. -/
@[expose] def vecPod32EmplaceBackCanonAtom : CodeAtom := {
  id := canonVecPod32EmplaceBackId,
  debugName := ".text._ZZNSt3__16vectorI5Pod32NS_9allocatorIS0_EEE12emplace_backIJRKS0_EEERS0_DpOT_ENKUlvE0_clEv",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfa#8, 0x67#8, 0x01#8, 0xa9#8, 0x19#8, 0x08#8, 0x40#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0x34#8, 0x23#8, 0x40#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8,
    0x16#8, 0x01#8, 0x14#8, 0xcb#8, 0xd8#8, 0xfe#8, 0x45#8, 0x93#8, 0x08#8, 0x07#8, 0x00#8, 0x91#8, 0x09#8, 0xfd#8, 0x7b#8, 0xd3#8,
    0x29#8, 0x05#8, 0x00#8, 0xb5#8, 0x29#8, 0x0b#8, 0x40#8, 0xf9#8, 0xea#8, 0xe7#8, 0x7b#8, 0xb2#8, 0x35#8, 0x01#8, 0x14#8, 0xcb#8,
    0xa9#8, 0xfe#8, 0x44#8, 0x93#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0x28#8, 0x81#8, 0x88#8, 0x9a#8, 0xbf#8, 0x02#8, 0x0a#8, 0xeb#8,
    0x09#8, 0x00#8, 0xff#8, 0x92#8, 0x08#8, 0x31#8, 0x89#8, 0x9a#8, 0x09#8, 0xfd#8, 0x7b#8, 0xd3#8, 0xe9#8, 0x03#8, 0x00#8, 0xb5#8,
    0x17#8, 0xe9#8, 0x7b#8, 0xd3#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x1a#8, 0x04#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x00#8, 0x16#8, 0x8b#8, 0x40#8, 0x07#8, 0x40#8, 0xad#8, 0x18#8, 0x15#8, 0x18#8, 0xcb#8,
    0x1a#8, 0x00#8, 0x17#8, 0x8b#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x17#8, 0x81#8, 0x00#8, 0x91#8,
    0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0x00#8, 0x05#8, 0x00#8, 0xad#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x38#8, 0x5f#8, 0x00#8, 0xa9#8,
    0x3a#8, 0x0b#8, 0x00#8, 0xf9#8, 0x94#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x02#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8,
    0x17#8, 0x01#8, 0x00#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfa#8, 0x67#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x70, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x98, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0xb0, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0xd4, kind := .call26, target := .sym vecPod32ThrowLengthErrorSym true, addend := 0 },
    { offset := 0xd8, kind := .call26, target := .sym stdThrowBadArrayNewLengthSym true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`236` B, `59` insns, `5` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `-fno-exceptions` 32-byte pair-of-16B-POD `std::__1::vector<std::pair<A, B>>::emplace_back`
    2-arg slow-path growth lambda. -/
@[expose] def vecPod32PairEmplaceBackSlowCanonAtom : CodeAtom := {
  id := canonVecPod32PairEmplaceBackSlowId,
  debugName := ".text._ZZNSt3__16vectorINS_4pairI5Pod16S2_EENS_9allocatorIS3_EEE12emplace_backIJRS2_S6_EEERS3_DpOT_ENKUlvE0_clEv",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xba#8, 0xa9#8, 0xfa#8, 0x67#8, 0x02#8, 0xa9#8, 0x19#8, 0x0c#8, 0x40#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x05#8, 0xa9#8, 0x34#8, 0x23#8, 0x40#8, 0xa9#8, 0xf6#8, 0x57#8, 0x04#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x03#8, 0xa9#8,
    0xfb#8, 0x0b#8, 0x00#8, 0xf9#8, 0x16#8, 0x01#8, 0x14#8, 0xcb#8, 0xd8#8, 0xfe#8, 0x45#8, 0x93#8, 0x08#8, 0x07#8, 0x00#8, 0x91#8,
    0x09#8, 0xfd#8, 0x7b#8, 0xd3#8, 0x89#8, 0x05#8, 0x00#8, 0xb5#8, 0x29#8, 0x0b#8, 0x40#8, 0xf9#8, 0xea#8, 0xe7#8, 0x7b#8, 0xb2#8,
    0x35#8, 0x01#8, 0x14#8, 0xcb#8, 0xa9#8, 0xfe#8, 0x44#8, 0x93#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0x28#8, 0x81#8, 0x88#8, 0x9a#8,
    0xbf#8, 0x02#8, 0x0a#8, 0xeb#8, 0x09#8, 0x00#8, 0xff#8, 0x92#8, 0x08#8, 0x31#8, 0x89#8, 0x9a#8, 0x09#8, 0xfd#8, 0x7b#8, 0xd3#8,
    0x49#8, 0x04#8, 0x00#8, 0xb5#8, 0x17#8, 0xe9#8, 0x7b#8, 0xd3#8, 0x1a#8, 0xec#8, 0x40#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8,
    0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x40#8, 0x03#8, 0xc0#8, 0x3d#8, 0x08#8, 0x00#8, 0x16#8, 0x8b#8,
    0x1a#8, 0x00#8, 0x17#8, 0x8b#8, 0x18#8, 0x15#8, 0x18#8, 0xcb#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x16#8, 0xaa#8,
    0x00#8, 0x01#8, 0x80#8, 0x3d#8, 0x17#8, 0x81#8, 0x00#8, 0x91#8, 0x60#8, 0x03#8, 0xc0#8, 0x3d#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8,
    0x00#8, 0x05#8, 0x80#8, 0x3d#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x38#8, 0x5f#8, 0x00#8, 0xa9#8, 0x3a#8, 0x0b#8, 0x00#8, 0xf9#8,
    0x94#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x68#8, 0x02#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x45#8, 0xa9#8, 0xf6#8, 0x57#8, 0x44#8, 0xa9#8, 0xfb#8, 0x0b#8, 0x40#8, 0xf9#8,
    0x17#8, 0x01#8, 0x00#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc6#8, 0xa8#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x74, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0xa4, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0xbc, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0xe4, kind := .call26, target := .sym vecPod32PairThrowLengthErrorSym true, addend := 0 },
    { offset := 0xe8, kind := .call26, target := .sym stdThrowBadArrayNewLengthSym true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`108` B, `27` insns, `1` non-GOT `.sym` reloc) for LLVM 22 `libc++`
    `-fno-exceptions` 32-byte pair-of-16B-POD `std::__1::vector<std::pair<A, B>>::emplace_back`. -/
@[expose] def vecPod32PairEmplaceBackCanonAtom : CodeAtom := {
  id := canonVecPod32PairEmplaceBackId,
  debugName := ".text._ZNSt3__16vectorINS_4pairI5Pod16S2_EENS_9allocatorIS3_EEE12emplace_backIJRS2_S6_EEERS3_DpOT_",
  align := 4,
  bytes := [
    0xff#8, 0x03#8, 0x01#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x02#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8, 0xa8#8, 0x63#8, 0x00#8, 0x91#8,
    0xf3#8, 0x1b#8, 0x00#8, 0xf9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xe8#8, 0x07#8, 0x00#8, 0xa9#8, 0x08#8, 0xa4#8, 0x40#8, 0xa9#8,
    0xe2#8, 0x03#8, 0x01#8, 0xa9#8, 0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0xa8#8, 0x0f#8, 0x00#8, 0xf9#8, 0x82#8, 0x01#8, 0x00#8, 0x54#8,
    0x20#8, 0x00#8, 0xc0#8, 0x3d#8, 0x00#8, 0x01#8, 0x80#8, 0x3d#8, 0x40#8, 0x00#8, 0xc0#8, 0x3d#8, 0x00#8, 0x05#8, 0x80#8, 0x3d#8,
    0x08#8, 0x81#8, 0x00#8, 0x91#8, 0xfd#8, 0x7b#8, 0x42#8, 0xa9#8, 0x00#8, 0x81#8, 0x00#8, 0xd1#8, 0x68#8, 0x06#8, 0x00#8, 0xf9#8,
    0xf3#8, 0x1b#8, 0x40#8, 0xf9#8, 0xff#8, 0x03#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa8#8, 0x0f#8, 0x40#8, 0xf9#8, 0xf7#8, 0xff#8, 0xff#8, 0x17#8
  ],
  relocs := [
    { offset := 0x60, kind := .call26, target := .sym "_ZZNSt3__16vectorINS_4pairI5Pod16S2_EENS_9allocatorIS3_EEE12emplace_backIJRS2_S6_EEERS3_DpOT_ENKUlvE0_clEv" true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`256` B, `64` insns, `5` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `-fno-exceptions` 40-byte trivially-copyable POD `std::__1::vector<T>::emplace_back`
    1-arg slow-path growth lambda. -/
@[expose] def vecPod40EmplaceBackCanonAtom : CodeAtom := {
  id := canonVecPod40EmplaceBackId,
  debugName := ".text._ZZNSt3__16vectorI5Pod40NS_9allocatorIS0_EEE12emplace_backIJRKS0_EEERS0_DpOT_ENKUlvE0_clEv",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfa#8, 0x67#8, 0x01#8, 0xa9#8, 0x19#8, 0x08#8, 0x40#8, 0xf9#8, 0xea#8, 0xe7#8, 0x02#8, 0xb2#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xaa#8, 0x99#8, 0x99#8, 0xf2#8, 0x29#8, 0x00#8, 0x80#8, 0xd2#8, 0x34#8, 0x23#8, 0x40#8, 0xa9#8,
    0xf6#8, 0x57#8, 0x03#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x15#8, 0x01#8, 0x14#8, 0xcb#8,
    0xa8#8, 0xfe#8, 0x43#8, 0x93#8, 0x09#8, 0x25#8, 0x0a#8, 0x9b#8, 0xe8#8, 0xe7#8, 0x03#8, 0xb2#8, 0xc8#8, 0xcc#8, 0xe0#8, 0xf2#8,
    0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0xa8#8, 0x05#8, 0x00#8, 0x54#8, 0x2b#8, 0x0b#8, 0x40#8, 0xf9#8, 0xec#8, 0xe7#8, 0x00#8, 0xb2#8,
    0x6c#8, 0x66#8, 0xe0#8, 0xf2#8, 0x76#8, 0x01#8, 0x14#8, 0xcb#8, 0xcb#8, 0xfe#8, 0x43#8, 0x93#8, 0x6a#8, 0x7d#8, 0x0a#8, 0x9b#8,
    0x4b#8, 0xf9#8, 0x7f#8, 0xd3#8, 0x7f#8, 0x01#8, 0x09#8, 0xeb#8, 0x69#8, 0x81#8, 0x89#8, 0x9a#8, 0x5f#8, 0x01#8, 0x0c#8, 0xeb#8,
    0x29#8, 0x31#8, 0x88#8, 0x9a#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0x28#8, 0x04#8, 0x00#8, 0x54#8, 0x28#8, 0x09#8, 0x09#8, 0x8b#8,
    0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x1a#8, 0x04#8, 0x40#8, 0xf9#8, 0x17#8, 0xf1#8, 0x7d#8, 0xd3#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x40#8, 0x07#8, 0x40#8, 0xad#8, 0x08#8, 0x00#8, 0x15#8, 0x8b#8, 0x49#8, 0x13#8, 0x40#8, 0xf9#8,
    0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0x1a#8, 0x00#8, 0x17#8, 0x8b#8,
    0x17#8, 0xa1#8, 0x00#8, 0x91#8, 0x00#8, 0x05#8, 0x00#8, 0xad#8, 0x09#8, 0x11#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x38#8, 0x5f#8, 0x00#8, 0xa9#8, 0x3a#8, 0x0b#8, 0x00#8, 0xf9#8, 0x94#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x02#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8,
    0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0x17#8, 0x01#8, 0x00#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfa#8, 0x67#8, 0x41#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x90, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0xbc, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0xd4, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0xf8, kind := .call26, target := .sym vecPod40ThrowLengthErrorSym true, addend := 0 },
    { offset := 0xfc, kind := .call26, target := .sym stdThrowBadArrayNewLengthSym true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`256` B, `64` insns, `5` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `-fexceptions` 40-byte trivially-copyable POD `std::__1::vector<T>::emplace_back`
    1-arg slow-path growth lambda. -/
@[expose] def vecPod40EmplaceBackEhCanonAtom : CodeAtom := {
  id := canonVecPod40EmplaceBackEhId,
  debugName := ".text._ZZNSt3__16vectorI5Pod40NS_9allocatorIS0_EEE12emplace_backIJRKS0_EEERS0_DpOT_ENKUlvE0_clEv.eh",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfa#8, 0x67#8, 0x01#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x19#8, 0x08#8, 0x40#8, 0xf9#8, 0xea#8, 0xe7#8, 0x02#8, 0xb2#8,
    0x29#8, 0x00#8, 0x80#8, 0xd2#8, 0xaa#8, 0x99#8, 0x99#8, 0xf2#8, 0x34#8, 0x23#8, 0x40#8, 0xa9#8, 0x15#8, 0x01#8, 0x14#8, 0xcb#8,
    0xa8#8, 0xfe#8, 0x43#8, 0x93#8, 0x09#8, 0x25#8, 0x0a#8, 0x9b#8, 0xe8#8, 0xe7#8, 0x03#8, 0xb2#8, 0xc8#8, 0xcc#8, 0xe0#8, 0xf2#8,
    0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0xa8#8, 0x05#8, 0x00#8, 0x54#8, 0x2b#8, 0x0b#8, 0x40#8, 0xf9#8, 0xec#8, 0xe7#8, 0x00#8, 0xb2#8,
    0x6c#8, 0x66#8, 0xe0#8, 0xf2#8, 0x76#8, 0x01#8, 0x14#8, 0xcb#8, 0xcb#8, 0xfe#8, 0x43#8, 0x93#8, 0x6a#8, 0x7d#8, 0x0a#8, 0x9b#8,
    0x4b#8, 0xf9#8, 0x7f#8, 0xd3#8, 0x7f#8, 0x01#8, 0x09#8, 0xeb#8, 0x69#8, 0x81#8, 0x89#8, 0x9a#8, 0x5f#8, 0x01#8, 0x0c#8, 0xeb#8,
    0x29#8, 0x31#8, 0x88#8, 0x9a#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0x28#8, 0x04#8, 0x00#8, 0x54#8, 0x28#8, 0x09#8, 0x09#8, 0x8b#8,
    0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x1a#8, 0x04#8, 0x40#8, 0xf9#8, 0x17#8, 0xf1#8, 0x7d#8, 0xd3#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x40#8, 0x07#8, 0x40#8, 0xad#8, 0x08#8, 0x00#8, 0x15#8, 0x8b#8, 0x49#8, 0x13#8, 0x40#8, 0xf9#8,
    0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0x1a#8, 0x00#8, 0x17#8, 0x8b#8,
    0x17#8, 0xa1#8, 0x00#8, 0x91#8, 0x00#8, 0x05#8, 0x00#8, 0xad#8, 0x09#8, 0x11#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x38#8, 0x5f#8, 0x00#8, 0xa9#8, 0x3a#8, 0x0b#8, 0x00#8, 0xf9#8, 0x94#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x02#8, 0x40#8, 0xf9#8, 0x17#8, 0x01#8, 0x00#8, 0xf9#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfa#8, 0x67#8, 0x41#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x90, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0xbc, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0xd4, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0xf8, kind := .call26, target := .sym vecPod40ThrowLengthErrorSym true, addend := 0 },
    { offset := 0xfc, kind := .call26, target := .sym stdThrowBadArrayNewLengthSym true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`216` B, `54` insns) for LLVM 22 `libc++` -fno-exceptions 8-byte trivially-copyable POD `std::__1::vector<T>::emplace_back` slow-path growth lambda. -/
@[expose] def vecPod8EmplaceBackCanonAtom : CodeAtom := {
  id := canonVecPod8EmplaceBackId,
  align := 4,
  debugName := ".text._ZZNSt3__16vectorI4Pod8NS_9allocatorIS0_EEE12emplace_backIJRKS0_EEERS0_DpOT_ENKUlvE0_clEv",
  bytes := [
      0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfa#8, 0x67#8, 0x01#8, 0xa9#8, 0x19#8, 0x08#8, 0x40#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
      0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0x34#8, 0x23#8, 0x40#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8,
      0x16#8, 0x01#8, 0x14#8, 0xcb#8, 0xd8#8, 0xfe#8, 0x43#8, 0x93#8, 0x08#8, 0x07#8, 0x00#8, 0x91#8, 0x09#8, 0xfd#8, 0x7d#8, 0xd3#8,
      0x09#8, 0x05#8, 0x00#8, 0xb5#8, 0x29#8, 0x0b#8, 0x40#8, 0xf9#8, 0xea#8, 0xef#8, 0x7d#8, 0xb2#8, 0x35#8, 0x01#8, 0x14#8, 0xcb#8,
      0xa9#8, 0xfe#8, 0x42#8, 0x93#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0x28#8, 0x81#8, 0x88#8, 0x9a#8, 0xbf#8, 0x02#8, 0x0a#8, 0xeb#8,
      0x09#8, 0x00#8, 0xfc#8, 0x92#8, 0x08#8, 0x31#8, 0x89#8, 0x9a#8, 0x09#8, 0xfd#8, 0x7d#8, 0xd3#8, 0xc9#8, 0x03#8, 0x00#8, 0xb5#8,
      0x17#8, 0xf1#8, 0x7d#8, 0xd3#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x1a#8, 0x04#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x03#8, 0x40#8, 0xf9#8, 0x1a#8, 0x00#8, 0x16#8, 0x8b#8, 0x17#8, 0x00#8, 0x17#8, 0x8b#8,
      0x58#8, 0x0f#8, 0x18#8, 0xcb#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x48#8, 0x87#8, 0x00#8, 0xf8#8,
      0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x38#8, 0x6b#8, 0x00#8, 0xa9#8, 0x37#8, 0x0b#8, 0x00#8, 0xf9#8,
      0x94#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x68#8, 0x02#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0x1a#8, 0x01#8, 0x00#8, 0xf9#8,
      0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfa#8, 0x67#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
      { offset := 0x70, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
      { offset := 0x94, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0xac, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
      { offset := 0xd0, kind := .call26, target := .sym vecPod8ThrowLengthErrorSym true, addend := 0 },
      { offset := 0xd4, kind := .call26, target := .sym stdThrowBadArrayNewLengthSym true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`324` B, `81` insns) for LLVM 22 `libc++` -fno-exceptions 8-byte trivially-copyable POD `std::__1::vector<T>::__assign_with_size`. -/
@[expose] def vecPod8AssignWithSizeCanonAtom : CodeAtom := {
  id := canonVecPod8AssignWithSizeId,
  align := 4,
  debugName := ".text._ZNSt3__16vectorI4Pod8NS_9allocatorIS0_EEE18__assign_with_sizeB9nqn220108INS_17_ClassicAlgPolicyEPKS0_S8_EEvT0_T1_l",
  bytes := [
      0xfd#8, 0x7b#8, 0xbc#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x09#8, 0x08#8, 0x40#8, 0xf9#8,
      0x00#8, 0x00#8, 0x40#8, 0xf9#8, 0xf4#8, 0x03#8, 0x02#8, 0xaa#8, 0xf7#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf6#8, 0x57#8, 0x02#8, 0xa9#8,
      0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x28#8, 0x01#8, 0x00#8, 0xcb#8, 0x7f#8, 0x0c#8, 0x88#8, 0xeb#8, 0x49#8, 0x05#8, 0x00#8, 0x54#8,
      0xf7#8, 0x03#8, 0x01#8, 0xaa#8, 0x20#8, 0x01#8, 0x00#8, 0xb4#8, 0xe1#8, 0x03#8, 0x08#8, 0xaa#8, 0x60#8, 0x06#8, 0x00#8, 0xf9#8,
      0xf5#8, 0x03#8, 0x03#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe3#8, 0x03#8, 0x15#8, 0xaa#8, 0xe9#8, 0x03#8, 0x1f#8, 0xaa#8,
      0x7f#8, 0x7e#8, 0x00#8, 0xa9#8, 0x7f#8, 0x0a#8, 0x00#8, 0xf9#8, 0x68#8, 0xfc#8, 0x7d#8, 0xd3#8, 0x28#8, 0x07#8, 0x00#8, 0xb5#8,
      0x28#8, 0xfd#8, 0x42#8, 0x93#8, 0xea#8, 0xef#8, 0x7d#8, 0xb2#8, 0x1f#8, 0x01#8, 0x03#8, 0xeb#8, 0x08#8, 0x81#8, 0x83#8, 0x9a#8,
      0x3f#8, 0x01#8, 0x0a#8, 0xeb#8, 0x09#8, 0x00#8, 0xfc#8, 0x92#8, 0x08#8, 0x31#8, 0x89#8, 0x9a#8, 0x09#8, 0xfd#8, 0x7d#8, 0xd3#8,
      0x09#8, 0x06#8, 0x00#8, 0xb5#8, 0x16#8, 0xf1#8, 0x7d#8, 0xd3#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0xff#8, 0x02#8, 0x14#8, 0xeb#8, 0x08#8, 0x00#8, 0x16#8, 0x8b#8, 0x60#8, 0x02#8, 0x00#8, 0xa9#8,
      0x68#8, 0x0a#8, 0x00#8, 0xf9#8, 0x40#8, 0x01#8, 0x00#8, 0x54#8, 0x88#8, 0x02#8, 0x17#8, 0xcb#8, 0xe1#8, 0x03#8, 0x17#8, 0xaa#8,
      0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0x08#8, 0x21#8, 0x00#8, 0xd1#8, 0x08#8, 0xf1#8, 0x7d#8, 0x92#8, 0x14#8, 0x21#8, 0x00#8, 0x91#8,
      0xe2#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb5#8, 0x02#8, 0x14#8, 0x8b#8, 0x75#8, 0x06#8, 0x00#8, 0xf9#8,
      0x17#8, 0x00#8, 0x00#8, 0x14#8, 0x68#8, 0x06#8, 0x40#8, 0xf9#8, 0x02#8, 0x01#8, 0x00#8, 0xcb#8, 0x7f#8, 0x0c#8, 0x82#8, 0xeb#8,
      0xa9#8, 0x01#8, 0x00#8, 0x54#8, 0x35#8, 0x00#8, 0x02#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x06#8, 0x40#8, 0xf9#8,
      0xbf#8, 0x02#8, 0x14#8, 0xeb#8, 0xa0#8, 0x01#8, 0x00#8, 0x54#8, 0xe9#8, 0x03#8, 0x08#8, 0xaa#8, 0xaa#8, 0x86#8, 0x40#8, 0xf8#8,
      0xbf#8, 0x02#8, 0x14#8, 0xeb#8, 0x08#8, 0x21#8, 0x00#8, 0x91#8, 0x2a#8, 0x85#8, 0x00#8, 0xf8#8, 0x81#8, 0xff#8, 0xff#8, 0x54#8,
      0x06#8, 0x00#8, 0x00#8, 0x14#8, 0x94#8, 0x02#8, 0x01#8, 0xcb#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0xe2#8, 0x03#8, 0x14#8, 0xaa#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa8#8, 0x02#8, 0x14#8, 0x8b#8, 0x68#8, 0x06#8, 0x00#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x43#8, 0xa9#8,
      0xf7#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc4#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
      { offset := 0x44, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
      { offset := 0x8c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
      { offset := 0xc4, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0xe8, kind := .call26, target := .sym "memmove" false, addend := 0 },
      { offset := 0x120, kind := .call26, target := .sym "memmove" false, addend := 0 },
      { offset := 0x140, kind := .call26, target := .sym vecPod8ThrowLengthErrorSym true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`172` B, `43` insns) for LLVM 22 `libc++` -fno-exceptions 8-byte trivially-copyable POD `std::__1::vector<T>::reserve(size_t)`. -/
@[expose] def vecPod8ReserveCanonAtom : CodeAtom := {
  id := canonVecPod8ReserveId,
  align := 4,
  debugName := ".text._ZNSt3__16vectorI4Pod8NS_9allocatorIS0_EEE7reserveEm",
  bytes := [
      0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0x08#8, 0x08#8, 0x40#8, 0xf9#8, 0x13#8, 0x00#8, 0x40#8, 0xf9#8,
      0xf9#8, 0x0b#8, 0x00#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x14#8, 0x01#8, 0x13#8, 0xcb#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8,
      0x3f#8, 0x0c#8, 0x94#8, 0xeb#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8, 0x49#8, 0x03#8, 0x00#8, 0x54#8, 0x28#8, 0xfc#8, 0x7d#8, 0xd3#8,
      0xc8#8, 0x03#8, 0x00#8, 0xb5#8, 0x35#8, 0xf0#8, 0x7d#8, 0xd3#8, 0x08#8, 0x04#8, 0x40#8, 0xf9#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8,
      0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0x16#8, 0x01#8, 0x13#8, 0xcb#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8,
      0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0xf7#8, 0x03#8, 0x00#8, 0xaa#8, 0x19#8, 0x00#8, 0x16#8, 0x8b#8, 0x15#8, 0x00#8, 0x15#8, 0x8b#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x17#8, 0x67#8, 0x00#8, 0xa9#8, 0x15#8, 0x0b#8, 0x00#8, 0xf9#8, 0x33#8, 0x01#8, 0x00#8, 0xb4#8,
      0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xf9#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8,
      0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8,
      0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf9#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8,
      0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
      { offset := 0x48, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
      { offset := 0x60, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x8c, kind := .jump26, target := .sym "_ZdlPvm" false, addend := 0 },
      { offset := 0xa8, kind := .call26, target := .sym vecPod8ThrowLengthErrorSym true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`540` B, `135` insns) for LLVM 22 `libc++` -fno-exceptions 16-byte trivially-copyable POD `std::__1::vector<T>::__insert_with_size`. -/
@[expose] def vecPod16InsertWithSizeCanonAtom : CodeAtom := {
  id := canonVecPod16InsertWithSizeId,
  align := 4,
  debugName := ".text._ZNSt3__16vectorI5Pod16NS_9allocatorIS0_EEE18__insert_with_sizeB9nqn220108INS_17_ClassicAlgPolicyENS_11__wrap_iterIPS0_EES9_EES9_NS7_IPKS0_EET0_T1_l",
  bytes := [
      0xfd#8, 0x7b#8, 0xba#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x05#8, 0xa9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0x9f#8, 0x04#8, 0x00#8, 0xf1#8,
      0xfb#8, 0x0b#8, 0x00#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xfa#8, 0x67#8, 0x02#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x03#8, 0xa9#8,
      0xf6#8, 0x57#8, 0x04#8, 0xa9#8, 0x8b#8, 0x0e#8, 0x00#8, 0x54#8, 0x16#8, 0xe0#8, 0x40#8, 0xa9#8, 0xf4#8, 0x03#8, 0x02#8, 0xaa#8,
      0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x08#8, 0x03#8, 0x16#8, 0xcb#8, 0x9f#8, 0x10#8, 0x88#8, 0xeb#8, 0xcd#8, 0x02#8, 0x00#8, 0x54#8,
      0xb7#8, 0x02#8, 0x40#8, 0xf9#8, 0xc8#8, 0x02#8, 0x17#8, 0xcb#8, 0x88#8, 0x10#8, 0x88#8, 0x8b#8, 0x09#8, 0xfd#8, 0x7c#8, 0xd3#8,
      0x29#8, 0x0e#8, 0x00#8, 0xb5#8, 0x09#8, 0x03#8, 0x17#8, 0xcb#8, 0xeb#8, 0xeb#8, 0x7c#8, 0xb2#8, 0x2a#8, 0xfd#8, 0x43#8, 0x93#8,
      0x5f#8, 0x01#8, 0x08#8, 0xeb#8, 0x48#8, 0x81#8, 0x88#8, 0x9a#8, 0x3f#8, 0x01#8, 0x0b#8, 0xeb#8, 0x09#8, 0x00#8, 0xfe#8, 0x92#8,
      0x1a#8, 0x31#8, 0x89#8, 0x9a#8, 0x3a#8, 0x08#8, 0x00#8, 0xb4#8, 0x48#8, 0xff#8, 0x7c#8, 0xd3#8, 0xe8#8, 0x0c#8, 0x00#8, 0xb5#8,
      0x40#8, 0xef#8, 0x7c#8, 0xd3#8, 0xf9#8, 0x03#8, 0x04#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe4#8, 0x03#8, 0x19#8, 0xaa#8,
      0x3b#8, 0x00#8, 0x00#8, 0x14#8, 0xd7#8, 0x02#8, 0x13#8, 0xcb#8, 0xfb#8, 0xfe#8, 0x44#8, 0x93#8, 0x9f#8, 0x00#8, 0x1b#8, 0xeb#8,
      0x4d#8, 0x04#8, 0x00#8, 0x54#8, 0x88#8, 0x02#8, 0x17#8, 0x8b#8, 0x81#8, 0x02#8, 0x17#8, 0x8b#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8,
      0x78#8, 0x00#8, 0x08#8, 0xcb#8, 0xfa#8, 0x03#8, 0x04#8, 0xaa#8, 0xf9#8, 0x03#8, 0x03#8, 0xaa#8, 0xe2#8, 0x03#8, 0x18#8, 0xaa#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc8#8, 0x02#8, 0x18#8, 0x8b#8, 0x7f#8, 0x07#8, 0x00#8, 0xf1#8, 0xa8#8, 0x06#8, 0x00#8, 0xf9#8,
      0x2b#8, 0x09#8, 0x00#8, 0x54#8, 0x49#8, 0xef#8, 0x7c#8, 0xd3#8, 0x0a#8, 0x01#8, 0x09#8, 0xcb#8, 0x69#8, 0x02#8, 0x09#8, 0x8b#8,
      0x5f#8, 0x01#8, 0x16#8, 0xeb#8, 0x02#8, 0x01#8, 0x09#8, 0xcb#8, 0xe9#8, 0x03#8, 0x08#8, 0xaa#8, 0x82#8, 0x01#8, 0x00#8, 0x54#8,
      0x29#8, 0x03#8, 0x13#8, 0x8b#8, 0xeb#8, 0x03#8, 0x14#8, 0xcb#8, 0x2a#8, 0x11#8, 0x1a#8, 0xcb#8, 0x40#8, 0x69#8, 0xeb#8, 0x3c#8,
      0x4a#8, 0x41#8, 0x00#8, 0x91#8, 0x4c#8, 0x01#8, 0x0b#8, 0x8b#8, 0x20#8, 0x69#8, 0xab#8, 0x3c#8, 0x29#8, 0x41#8, 0x00#8, 0x91#8,
      0x9f#8, 0x01#8, 0x16#8, 0xeb#8, 0x43#8, 0xff#8, 0xff#8, 0x54#8, 0x29#8, 0x01#8, 0x14#8, 0xcb#8, 0x00#8, 0x01#8, 0x02#8, 0xcb#8,
      0xa9#8, 0x06#8, 0x00#8, 0xf9#8, 0x0e#8, 0x00#8, 0x00#8, 0x14#8, 0x97#8, 0xec#8, 0x7c#8, 0xd3#8, 0xc8#8, 0x02#8, 0x17#8, 0xcb#8,
      0x69#8, 0x02#8, 0x17#8, 0x8b#8, 0x1f#8, 0x01#8, 0x16#8, 0xeb#8, 0xc2#8, 0x02#8, 0x09#8, 0xcb#8, 0xe9#8, 0x03#8, 0x16#8, 0xaa#8,
      0xa2#8, 0x00#8, 0x00#8, 0x54#8, 0x00#8, 0x05#8, 0xc1#8, 0x3c#8, 0x1f#8, 0x01#8, 0x16#8, 0xeb#8, 0x20#8, 0x05#8, 0x81#8, 0x3c#8,
      0xa3#8, 0xff#8, 0xff#8, 0x54#8, 0xa9#8, 0x06#8, 0x00#8, 0xf9#8, 0xc0#8, 0x02#8, 0x02#8, 0xcb#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x17#8, 0xaa#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x20#8, 0x00#8, 0x00#8, 0x14#8, 0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0x69#8, 0x02#8, 0x17#8, 0xcb#8,
      0x88#8, 0xec#8, 0x7c#8, 0xd3#8, 0x19#8, 0x00#8, 0x09#8, 0x8b#8, 0x37#8, 0x03#8, 0x08#8, 0x8b#8, 0xe9#8, 0x03#8, 0x19#8, 0xaa#8,
      0x80#8, 0x06#8, 0xc1#8, 0x3c#8, 0x08#8, 0x41#8, 0x00#8, 0xf1#8, 0x20#8, 0x05#8, 0x81#8, 0x3c#8, 0xa1#8, 0xff#8, 0xff#8, 0x54#8,
      0xd6#8, 0x02#8, 0x13#8, 0xcb#8, 0x1a#8, 0x10#8, 0x1a#8, 0x8b#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8,
      0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb4#8, 0x02#8, 0x40#8, 0xf9#8, 0xf6#8, 0x02#8, 0x16#8, 0x8b#8,
      0xb3#8, 0x06#8, 0x00#8, 0xf9#8, 0x62#8, 0x02#8, 0x14#8, 0xcb#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x20#8, 0x03#8, 0x02#8, 0xcb#8,
      0x33#8, 0x03#8, 0x02#8, 0xcb#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb3#8, 0x5a#8, 0x00#8, 0xa9#8, 0xba#8, 0x0a#8, 0x00#8, 0xf9#8,
      0x94#8, 0x00#8, 0x00#8, 0xb4#8, 0x01#8, 0x03#8, 0x14#8, 0xcb#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xf3#8, 0x03#8, 0x19#8, 0xaa#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xf4#8, 0x4f#8, 0x45#8, 0xa9#8, 0xf6#8, 0x57#8, 0x44#8, 0xa9#8,
      0xfb#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc6#8, 0xa8#8,
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
      { offset := 0x88, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
      { offset := 0xc0, kind := .call26, target := .sym "memmove" false, addend := 0 },
      { offset := 0x160, kind := .call26, target := .sym "memmove" false, addend := 0 },
      { offset := 0x170, kind := .call26, target := .sym "memmove" false, addend := 0 },
      { offset := 0x1b4, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x1d4, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0x1ec, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
      { offset := 0x214, kind := .call26, target := .sym vecPod16ThrowLengthErrorSym true, addend := 0 },
      { offset := 0x218, kind := .call26, target := .sym stdThrowBadArrayNewLengthSym true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`216` B, `54` insns) for LLVM 22 `libc++` `-fno-exceptions` 4-byte
    trivially-copyable POD `std::__1::vector<T>::emplace_back` 1-arg slow-path growth lambda
    (identical machine code for both value and const-ref 4-byte POD arguments). -/
@[expose] def vecPod4EmplaceBackCanonAtom : CodeAtom := {
  id := canonVecPod4EmplaceBackId,
  align := 4,
  debugName := ".text._ZZNSt3__16vectorI4Pod4NS_9allocatorIS0_EEE12emplace_backIJRKS0_EEERS0_DpOT_ENKUlvE0_clEv",
  bytes := [
      0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfa#8, 0x67#8, 0x01#8, 0xa9#8, 0x19#8, 0x08#8, 0x40#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
      0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0x34#8, 0x23#8, 0x40#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8,
      0x16#8, 0x01#8, 0x14#8, 0xcb#8, 0xd8#8, 0xfe#8, 0x42#8, 0x93#8, 0x08#8, 0x07#8, 0x00#8, 0x91#8, 0x09#8, 0xfd#8, 0x7e#8, 0xd3#8,
      0x09#8, 0x05#8, 0x00#8, 0xb5#8, 0x29#8, 0x0b#8, 0x40#8, 0xf9#8, 0xea#8, 0xf3#8, 0x7e#8, 0xb2#8, 0x35#8, 0x01#8, 0x14#8, 0xcb#8,
      0xa9#8, 0xfe#8, 0x41#8, 0x93#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0x28#8, 0x81#8, 0x88#8, 0x9a#8, 0xbf#8, 0x02#8, 0x0a#8, 0xeb#8,
      0x09#8, 0x00#8, 0xf8#8, 0x92#8, 0x08#8, 0x31#8, 0x89#8, 0x9a#8, 0x09#8, 0xfd#8, 0x7e#8, 0xd3#8, 0xc9#8, 0x03#8, 0x00#8, 0xb5#8,
      0x17#8, 0xf5#8, 0x7e#8, 0xd3#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x1a#8, 0x04#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0x03#8, 0x40#8, 0xb9#8, 0x1a#8, 0x00#8, 0x16#8, 0x8b#8, 0x17#8, 0x00#8, 0x17#8, 0x8b#8,
      0x58#8, 0x0b#8, 0x18#8, 0xcb#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x48#8, 0x47#8, 0x00#8, 0xb8#8,
      0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x38#8, 0x6b#8, 0x00#8, 0xa9#8, 0x37#8, 0x0b#8, 0x00#8, 0xf9#8,
      0x94#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x68#8, 0x02#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0x1a#8, 0x01#8, 0x00#8, 0xf9#8,
      0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfa#8, 0x67#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
      { offset := 0x70, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
      { offset := 0x94, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0xac, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
      { offset := 0xd0, kind := .call26, target := .sym vecPod4ThrowLengthErrorSym true, addend := 0 },
      { offset := 0xd4, kind := .call26, target := .sym stdThrowBadArrayNewLengthSym true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`208` B, `52` insns) for LLVM 22 `libc++` `-fno-exceptions` 4-byte
    trivially-copyable POD `std::__1::vector<T>::emplace_back()` 0-arg zero-initializing
    slow-path growth lambda. -/
@[expose] def vecPod4ZeroEmplaceBackCanonAtom : CodeAtom := {
  id := canonVecPod4ZeroEmplaceBackId,
  align := 4,
  debugName := ".text._ZZNSt3__16vectorI4Pod4NS_9allocatorIS0_EEE12emplace_backIJEEERS0_DpOT_ENKUlvE0_clEv",
  bytes := [
      0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfa#8, 0x67#8, 0x01#8, 0xa9#8, 0x19#8, 0x04#8, 0x40#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
      0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0x34#8, 0x23#8, 0x40#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8,
      0x16#8, 0x01#8, 0x14#8, 0xcb#8, 0xd8#8, 0xfe#8, 0x42#8, 0x93#8, 0x08#8, 0x07#8, 0x00#8, 0x91#8, 0x09#8, 0xfd#8, 0x7e#8, 0xd3#8,
      0xc9#8, 0x04#8, 0x00#8, 0xb5#8, 0x29#8, 0x0b#8, 0x40#8, 0xf9#8, 0xea#8, 0xf3#8, 0x7e#8, 0xb2#8, 0x35#8, 0x01#8, 0x14#8, 0xcb#8,
      0xa9#8, 0xfe#8, 0x41#8, 0x93#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0x28#8, 0x81#8, 0x88#8, 0x9a#8, 0xbf#8, 0x02#8, 0x0a#8, 0xeb#8,
      0x09#8, 0x00#8, 0xf8#8, 0x92#8, 0x08#8, 0x31#8, 0x89#8, 0x9a#8, 0x09#8, 0xfd#8, 0x7e#8, 0xd3#8, 0x89#8, 0x03#8, 0x00#8, 0xb5#8,
      0x17#8, 0xf5#8, 0x7e#8, 0xd3#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x1a#8, 0x00#8, 0x16#8, 0x8b#8, 0x17#8, 0x00#8, 0x17#8, 0x8b#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x58#8, 0x0b#8, 0x18#8, 0xcb#8,
      0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x5f#8, 0x47#8, 0x00#8, 0xb8#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x38#8, 0x6b#8, 0x00#8, 0xa9#8, 0x37#8, 0x0b#8, 0x00#8, 0xf9#8, 0x94#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
      0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x02#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8,
      0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0x1a#8, 0x01#8, 0x00#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfa#8, 0x67#8, 0x41#8, 0xa9#8,
      0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
      { offset := 0x6c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
      { offset := 0x8c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
      { offset := 0xa4, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
      { offset := 0xc8, kind := .call26, target := .sym vecPod4ThrowLengthErrorSym true, addend := 0 },
      { offset := 0xcc, kind := .call26, target := .sym stdThrowBadArrayNewLengthSym true, addend := 0 }
  ]
}

/-! ## 3. Canonical Byte-Length & Non-GOT Relocation Sanity Theorems -/

theorem vecU8EmplaceBackCanonAtom_bytes_length :
    vecU8EmplaceBackCanonAtom.bytes.length = 204 := by decide

theorem vecU8EmplaceBackEhCanonAtom_bytes_length :
    vecU8EmplaceBackEhCanonAtom.bytes.length = 204 := by decide

theorem vecU8InsertWithSizeCanonAtom_bytes_length :
    vecU8InsertWithSizeCanonAtom.bytes.length = 512 := by decide

theorem vecU8InsertWithSizeEhCanonAtom_bytes_length :
    vecU8InsertWithSizeEhCanonAtom.bytes.length = 512 := by decide

theorem vecPod16EmplaceBackCanonAtom_bytes_length :
    vecPod16EmplaceBackCanonAtom.bytes.length = 220 := by decide

theorem vecPod16PushBackCanonAtom_bytes_length :
    vecPod16PushBackCanonAtom.bytes.length = 96 := by decide

theorem vecPod32EmplaceBackCanonAtom_bytes_length :
    vecPod32EmplaceBackCanonAtom.bytes.length = 220 := by decide

theorem vecPod32PairEmplaceBackSlowCanonAtom_bytes_length :
    vecPod32PairEmplaceBackSlowCanonAtom.bytes.length = 236 := by decide

theorem vecPod32PairEmplaceBackCanonAtom_bytes_length :
    vecPod32PairEmplaceBackCanonAtom.bytes.length = 108 := by decide

theorem vecPod40EmplaceBackCanonAtom_bytes_length :
    vecPod40EmplaceBackCanonAtom.bytes.length = 256 := by decide

theorem vecPod40EmplaceBackEhCanonAtom_bytes_length :
    vecPod40EmplaceBackEhCanonAtom.bytes.length = 256 := by decide

/-- All relocations of `vecU8EmplaceBackCanonAtom` are non-GOT. -/
theorem vecU8EmplaceBackCanonAtom_nonGot :
    nonGotRelocs vecU8EmplaceBackCanonAtom.relocs = true := by decide

/-- All relocations of `vecU8EmplaceBackEhCanonAtom` are non-GOT. -/
theorem vecU8EmplaceBackEhCanonAtom_nonGot :
    nonGotRelocs vecU8EmplaceBackEhCanonAtom.relocs = true := by decide

/-- All relocations of `vecU8InsertWithSizeCanonAtom` are non-GOT. -/
theorem vecU8InsertWithSizeCanonAtom_nonGot :
    nonGotRelocs vecU8InsertWithSizeCanonAtom.relocs = true := by decide

/-- All relocations of `vecU8InsertWithSizeEhCanonAtom` are non-GOT. -/
theorem vecU8InsertWithSizeEhCanonAtom_nonGot :
    nonGotRelocs vecU8InsertWithSizeEhCanonAtom.relocs = true := by decide

/-- All relocations of `vecPod16EmplaceBackCanonAtom` are non-GOT. -/
theorem vecPod16EmplaceBackCanonAtom_nonGot :
    nonGotRelocs vecPod16EmplaceBackCanonAtom.relocs = true := by decide

/-- All relocations of `vecPod16PushBackCanonAtom` are non-GOT. -/
theorem vecPod16PushBackCanonAtom_nonGot :
    nonGotRelocs vecPod16PushBackCanonAtom.relocs = true := by decide

/-- All relocations of `vecPod32EmplaceBackCanonAtom` are non-GOT. -/
theorem vecPod32EmplaceBackCanonAtom_nonGot :
    nonGotRelocs vecPod32EmplaceBackCanonAtom.relocs = true := by decide

/-- All relocations of `vecPod32PairEmplaceBackSlowCanonAtom` are non-GOT. -/
theorem vecPod32PairEmplaceBackSlowCanonAtom_nonGot :
    nonGotRelocs vecPod32PairEmplaceBackSlowCanonAtom.relocs = true := by decide

/-- All relocations of `vecPod32PairEmplaceBackCanonAtom` are non-GOT. -/
theorem vecPod32PairEmplaceBackCanonAtom_nonGot :
    nonGotRelocs vecPod32PairEmplaceBackCanonAtom.relocs = true := by decide

/-- All relocations of `vecPod40EmplaceBackCanonAtom` are non-GOT. -/
theorem vecPod40EmplaceBackCanonAtom_nonGot :
    nonGotRelocs vecPod40EmplaceBackCanonAtom.relocs = true := by decide

/-- All relocations of `vecPod40EmplaceBackEhCanonAtom` are non-GOT. -/
theorem vecPod40EmplaceBackEhCanonAtom_nonGot :
    nonGotRelocs vecPod40EmplaceBackEhCanonAtom.relocs = true := by decide

theorem vecPod8EmplaceBackCanonAtom_bytes_length :
    vecPod8EmplaceBackCanonAtom.bytes.length = 216 := by decide

theorem vecPod8AssignWithSizeCanonAtom_bytes_length :
    vecPod8AssignWithSizeCanonAtom.bytes.length = 324 := by decide

theorem vecPod8ReserveCanonAtom_bytes_length :
    vecPod8ReserveCanonAtom.bytes.length = 172 := by decide

theorem vecPod16InsertWithSizeCanonAtom_bytes_length :
    vecPod16InsertWithSizeCanonAtom.bytes.length = 540 := by decide

theorem vecPod8EmplaceBackCanonAtom_nonGot :
    nonGotRelocs vecPod8EmplaceBackCanonAtom.relocs = true := by decide

theorem vecPod8AssignWithSizeCanonAtom_nonGot :
    nonGotRelocs vecPod8AssignWithSizeCanonAtom.relocs = true := by decide

theorem vecPod8ReserveCanonAtom_nonGot :
    nonGotRelocs vecPod8ReserveCanonAtom.relocs = true := by decide

theorem vecPod16InsertWithSizeCanonAtom_nonGot :
    nonGotRelocs vecPod16InsertWithSizeCanonAtom.relocs = true := by decide

theorem vecPod4EmplaceBackCanonAtom_bytes_length :
    vecPod4EmplaceBackCanonAtom.bytes.length = 216 := by decide

theorem vecPod4ZeroEmplaceBackCanonAtom_bytes_length :
    vecPod4ZeroEmplaceBackCanonAtom.bytes.length = 208 := by decide

theorem vecPod4EmplaceBackCanonAtom_nonGot :
    nonGotRelocs vecPod4EmplaceBackCanonAtom.relocs = true := by decide

theorem vecPod4ZeroEmplaceBackCanonAtom_nonGot :
    nonGotRelocs vecPod4ZeroEmplaceBackCanonAtom.relocs = true := by decide

/-! ## 4. Placement Maps & Decidable (`by decide`) Atom Matchers -/

/-- Rebind a single canonical `AtomId` (`canonId ↦ realId`), fixing all others. -/
@[expose] def vectorIdMap1 (canonId realId : AtomId) (id : AtomId) : AtomId :=
  if id == canonId then realId else id

/-- Remap the canonical `std::vector<uint8_t>::__throw_length_error` symbol name to a downstream
    binary's symbol name (supporting arbitrary LLVM inline-namespace ABI tags such as `B9nqn220108`,
    `B9nin220108`, or `B9nqe220108`). -/
@[expose] def vecU8SymMap (throwLenSym : String) (s : String) : String :=
  if s == vecU8ThrowLengthErrorSym then throwLenSym else s

/-- Remap the canonical `__throw_length_error` and `__throw_bad_array_new_length` symbol names
    for any 16-byte POD `std::vector<T>::emplace_back` slow-path instantiation and ABI tag. -/
@[expose] def vecPod16EmplaceBackSymMap
    (throwLenSym throwBadArraySym : String) (s : String) : String :=
  if s == vecPod16ThrowLengthErrorSym then throwLenSym
  else if s == stdThrowBadArrayNewLengthSym then throwBadArraySym
  else s

/-- Remap the canonical slow-path callee symbol name for any 16-byte POD
    `std::vector<T>::push_back(const T&)` instantiation. -/
@[expose] def vecPod16PushBackSymMap (slowSym : String) (s : String) : String :=
  if s == vecPod16EmplaceBackSlowSym then slowSym else s

/-- Remap the canonical `__throw_length_error` and `__throw_bad_array_new_length` symbol names
    for any 32-byte POD `std::vector<T>::emplace_back` slow-path instantiation and ABI tag. -/
@[expose] def vecPod32EmplaceBackSymMap
    (throwLenSym throwBadArraySym : String) (s : String) : String :=
  if s == vecPod32ThrowLengthErrorSym then throwLenSym
  else if s == stdThrowBadArrayNewLengthSym then throwBadArraySym
  else s

/-- Remap the canonical `__throw_length_error` and `__throw_bad_array_new_length` symbol names
    for any 32-byte pair-of-16B-POD `std::vector<std::pair<A, B>>::emplace_back` 2-arg slow-path
    instantiation and ABI tag. -/
@[expose] def vecPod32PairEmplaceBackSlowSymMap
    (throwLenSym throwBadArraySym : String) (s : String) : String :=
  if s == vecPod32PairThrowLengthErrorSym then throwLenSym
  else if s == stdThrowBadArrayNewLengthSym then throwBadArraySym
  else s

/-- Remap the canonical 2-arg slow-path callee symbol name for any 32-byte pair-of-16B-POD
    `std::vector<std::pair<A, B>>::emplace_back` instantiation. -/
@[expose] def vecPod32PairEmplaceBackSymMap (slowSym : String) (s : String) : String :=
  if s == vecPod32PairEmplaceBackSlowSym then slowSym else s

/-- Remap the canonical `__throw_length_error` and `__throw_bad_array_new_length` symbol names
    for any 40-byte POD `std::vector<T>::emplace_back` slow-path instantiation and ABI tag. -/
@[expose] def vecPod40EmplaceBackSymMap
    (throwLenSym throwBadArraySym : String) (s : String) : String :=
  if s == vecPod40ThrowLengthErrorSym then throwLenSym
  else if s == stdThrowBadArrayNewLengthSym then throwBadArraySym
  else s

/-- Remap a canonical 40-byte POD relocation for an internal-linkage (e.g., anonymous-namespace)
    element type whose `__throw_length_error` stub is referenced via a section-local
    `.atom throwLenId 0` relocation instead of a weak `.sym`. -/
@[expose] def vecPod40LocalThrowReloc (throwLenId : AtomId) (throwBadArraySym : String)
    (r : RelocSite) : RelocSite :=
  if r.target == .sym vecPod40ThrowLengthErrorSym true then
    { r with target := .atom throwLenId 0 }
  else
    remapReloc0 id (vecPod40EmplaceBackSymMap vecPod40ThrowLengthErrorSym throwBadArraySym) r

/-- Pullback placement mapping `canonId ↦ realId`, `vecPod40ThrowLengthErrorSym ↦ .atom throwLenId 0`
    (non-undef-weak), and `stdThrowBadArrayNewLengthSym ↦ throwBadArraySym`, leaving `_Znwm`,
    `memcpy`, and `_ZdlPvm` unchanged. -/
@[expose] def vecPod40LocalThrowPlacement (pl : LinkPlacement)
    (canonId realId throwLenId : AtomId) (throwBadArraySym : String) : LinkPlacement :=
  let base := pullPlacement0 pl
    (vectorIdMap1 canonId realId)
    (vecPod40EmplaceBackSymMap vecPod40ThrowLengthErrorSym throwBadArraySym)
  { base with
    symAddr := fun s =>
      if s == vecPod40ThrowLengthErrorSym then pl.atomAddr throwLenId
      else base.symAddr s
    undefWeak := fun s =>
      if s == vecPod40ThrowLengthErrorSym then false
      else base.undefWeak s }

@[simp] theorem vecPod40LocalThrowPlacement_atomAddr (pl : LinkPlacement)
    (canonId realId throwLenId : AtomId) (throwBadArraySym : String) :
    (vecPod40LocalThrowPlacement pl canonId realId throwLenId throwBadArraySym).atomAddr canonId =
      pl.atomAddr realId := by
  simp [vecPod40LocalThrowPlacement, vectorIdMap1]

@[simp] theorem vecPod40LocalThrowPlacement_veneerAt (pl : LinkPlacement)
    (canonId realId throwLenId : AtomId) (throwBadArraySym : String) (off : Nat) :
    (vecPod40LocalThrowPlacement pl canonId realId throwLenId throwBadArraySym).veneerAt
      canonId off = pl.veneerAt realId off := by
  simp [vecPod40LocalThrowPlacement, vectorIdMap1]

@[simp] theorem vecPod40LocalThrowPlacement_symAddr_new (pl : LinkPlacement)
    (canonId realId throwLenId : AtomId) (throwBadArraySym : String) :
    (vecPod40LocalThrowPlacement pl canonId realId throwLenId throwBadArraySym).symAddr "_Znwm" =
      pl.symAddr "_Znwm" := by
  simp [vecPod40LocalThrowPlacement, vecPod40EmplaceBackSymMap,
    vecPod40ThrowLengthErrorSym, stdThrowBadArrayNewLengthSym]

@[simp] theorem vecPod40LocalThrowPlacement_symAddr_memcpy (pl : LinkPlacement)
    (canonId realId throwLenId : AtomId) (throwBadArraySym : String) :
    (vecPod40LocalThrowPlacement pl canonId realId throwLenId throwBadArraySym).symAddr "memcpy" =
      pl.symAddr "memcpy" := by
  simp [vecPod40LocalThrowPlacement, vecPod40EmplaceBackSymMap,
    vecPod40ThrowLengthErrorSym, stdThrowBadArrayNewLengthSym]

@[simp] theorem vecPod40LocalThrowPlacement_symAddr_delete (pl : LinkPlacement)
    (canonId realId throwLenId : AtomId) (throwBadArraySym : String) :
    (vecPod40LocalThrowPlacement pl canonId realId throwLenId throwBadArraySym).symAddr "_ZdlPvm" =
      pl.symAddr "_ZdlPvm" := by
  simp [vecPod40LocalThrowPlacement, vecPod40EmplaceBackSymMap,
    vecPod40ThrowLengthErrorSym, stdThrowBadArrayNewLengthSym]

/-- Decidable (`by decide`) matcher for `-fno-exceptions`
    `std::__1::vector<uint8_t>::emplace_back` slow-path growth lambda calling `throwLenSym`. -/
@[expose] def isVecU8EmplaceBackAtom (atom : CodeAtom)
    (throwLenSym : String := vecU8ThrowLengthErrorSym) : Bool :=
  let idMap := vectorIdMap1 canonVecU8EmplaceBackId atom.id
  let symMap := vecU8SymMap throwLenSym
  atom.bytes == vecU8EmplaceBackCanonAtom.bytes &&
  atom.relocs == vecU8EmplaceBackCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `-fexceptions`
    `std::__1::vector<uint8_t>::emplace_back` slow-path growth lambda calling `throwLenSym`. -/
@[expose] def isVecU8EmplaceBackEhAtom (atom : CodeAtom)
    (throwLenSym : String := vecU8ThrowLengthErrorSym) : Bool :=
  let idMap := vectorIdMap1 canonVecU8EmplaceBackEhId atom.id
  let symMap := vecU8SymMap throwLenSym
  atom.bytes == vecU8EmplaceBackEhCanonAtom.bytes &&
  atom.relocs == vecU8EmplaceBackEhCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `-fno-exceptions`
    `std::__1::vector<uint8_t>::__insert_with_size` calling `throwLenSym`. -/
@[expose] def isVecU8InsertWithSizeAtom (atom : CodeAtom)
    (throwLenSym : String := vecU8ThrowLengthErrorSym) : Bool :=
  let idMap := vectorIdMap1 canonVecU8InsertId atom.id
  let symMap := vecU8SymMap throwLenSym
  atom.bytes == vecU8InsertWithSizeCanonAtom.bytes &&
  atom.relocs == vecU8InsertWithSizeCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `-fexceptions`
    `std::__1::vector<uint8_t>::__insert_with_size` calling `throwLenSym`. -/
@[expose] def isVecU8InsertWithSizeEhAtom (atom : CodeAtom)
    (throwLenSym : String := vecU8ThrowLengthErrorSym) : Bool :=
  let idMap := vectorIdMap1 canonVecU8InsertEhId atom.id
  let symMap := vecU8SymMap throwLenSym
  atom.bytes == vecU8InsertWithSizeEhCanonAtom.bytes &&
  atom.relocs == vecU8InsertWithSizeEhCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `-fno-exceptions` 16-byte POD
    `std::__1::vector<T>::emplace_back` slow-path growth lambda calling
    `(throwLenSym, throwBadArraySym)`. -/
@[expose] def isVecPod16EmplaceBackAtom (atom : CodeAtom)
    (throwLenSym : String := vecPod16ThrowLengthErrorSym)
    (throwBadArraySym : String := stdThrowBadArrayNewLengthSym) : Bool :=
  let idMap := vectorIdMap1 canonVecPod16EmplaceBackId atom.id
  let symMap := vecPod16EmplaceBackSymMap throwLenSym throwBadArraySym
  atom.bytes == vecPod16EmplaceBackCanonAtom.bytes &&
  atom.relocs == vecPod16EmplaceBackCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `-fno-exceptions` 16-byte POD
    `std::__1::vector<T>::push_back(const T&)` calling `slowSym`. -/
@[expose] def isVecPod16PushBackAtom (atom : CodeAtom)
    (slowSym : String := vecPod16EmplaceBackSlowSym) : Bool :=
  let idMap := vectorIdMap1 canonVecPod16PushBackId atom.id
  let symMap := vecPod16PushBackSymMap slowSym
  atom.bytes == vecPod16PushBackCanonAtom.bytes &&
  atom.relocs == vecPod16PushBackCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `-fno-exceptions` 32-byte POD
    `std::__1::vector<T>::emplace_back` 1-arg slow-path growth lambda calling
    `(throwLenSym, throwBadArraySym)`. -/
@[expose] def isVecPod32EmplaceBackAtom (atom : CodeAtom)
    (throwLenSym : String := vecPod32ThrowLengthErrorSym)
    (throwBadArraySym : String := stdThrowBadArrayNewLengthSym) : Bool :=
  let idMap := vectorIdMap1 canonVecPod32EmplaceBackId atom.id
  let symMap := vecPod32EmplaceBackSymMap throwLenSym throwBadArraySym
  atom.bytes == vecPod32EmplaceBackCanonAtom.bytes &&
  atom.relocs == vecPod32EmplaceBackCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `-fno-exceptions` 32-byte pair-of-16B-POD
    `std::__1::vector<std::pair<A, B>>::emplace_back` 2-arg slow-path growth lambda calling
    `(throwLenSym, throwBadArraySym)`. -/
@[expose] def isVecPod32PairEmplaceBackSlowAtom (atom : CodeAtom)
    (throwLenSym : String := vecPod32PairThrowLengthErrorSym)
    (throwBadArraySym : String := stdThrowBadArrayNewLengthSym) : Bool :=
  let idMap := vectorIdMap1 canonVecPod32PairEmplaceBackSlowId atom.id
  let symMap := vecPod32PairEmplaceBackSlowSymMap throwLenSym throwBadArraySym
  atom.bytes == vecPod32PairEmplaceBackSlowCanonAtom.bytes &&
  atom.relocs == vecPod32PairEmplaceBackSlowCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `-fno-exceptions` 32-byte pair-of-16B-POD
    `std::__1::vector<std::pair<A, B>>::emplace_back` calling `slowSym`. -/
@[expose] def isVecPod32PairEmplaceBackAtom (atom : CodeAtom)
    (slowSym : String := vecPod32PairEmplaceBackSlowSym) : Bool :=
  let idMap := vectorIdMap1 canonVecPod32PairEmplaceBackId atom.id
  let symMap := vecPod32PairEmplaceBackSymMap slowSym
  atom.bytes == vecPod32PairEmplaceBackCanonAtom.bytes &&
  atom.relocs == vecPod32PairEmplaceBackCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `-fno-exceptions` 40-byte POD
    `std::__1::vector<T>::emplace_back` 1-arg slow-path growth lambda calling
    `(throwLenSym, throwBadArraySym)`. -/
@[expose] def isVecPod40EmplaceBackAtom (atom : CodeAtom)
    (throwLenSym : String := vecPod40ThrowLengthErrorSym)
    (throwBadArraySym : String := stdThrowBadArrayNewLengthSym) : Bool :=
  let idMap := vectorIdMap1 canonVecPod40EmplaceBackId atom.id
  let symMap := vecPod40EmplaceBackSymMap throwLenSym throwBadArraySym
  atom.bytes == vecPod40EmplaceBackCanonAtom.bytes &&
  atom.relocs == vecPod40EmplaceBackCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `-fexceptions` 40-byte POD
    `std::__1::vector<T>::emplace_back` 1-arg slow-path growth lambda calling
    `(throwLenSym, throwBadArraySym)`. -/
@[expose] def isVecPod40EmplaceBackEhAtom (atom : CodeAtom)
    (throwLenSym : String := vecPod40ThrowLengthErrorSym)
    (throwBadArraySym : String := stdThrowBadArrayNewLengthSym) : Bool :=
  let idMap := vectorIdMap1 canonVecPod40EmplaceBackEhId atom.id
  let symMap := vecPod40EmplaceBackSymMap throwLenSym throwBadArraySym
  atom.bytes == vecPod40EmplaceBackEhCanonAtom.bytes &&
  atom.relocs == vecPod40EmplaceBackEhCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `-fexceptions` 40-byte internal-linkage (e.g.,
    anonymous-namespace) POD `std::__1::vector<T>::emplace_back` 1-arg slow-path growth lambda
    whose `__throw_length_error` stub is a section-local `.atom throwLenId 0` relocation. -/
@[expose] def isVecPod40EmplaceBackEhLocalThrowAtom (atom : CodeAtom)
    (throwLenId : AtomId)
    (throwBadArraySym : String := stdThrowBadArrayNewLengthSym) : Bool :=
  atom.bytes == vecPod40EmplaceBackEhCanonAtom.bytes &&
  atom.relocs == vecPod40EmplaceBackEhCanonAtom.relocs.map
    (vecPod40LocalThrowReloc throwLenId throwBadArraySym) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Symbol remapper for 8-byte POD `std::__1::vector<T>::emplace_back` slow path. -/
@[expose] def vecPod8EmplaceBackSymMap
    (throwLenSym : String := vecPod8ThrowLengthErrorSym)
    (throwBadArraySym : String := stdThrowBadArrayNewLengthSym) : String → String :=
  fun s =>
    if s == vecPod8ThrowLengthErrorSym then throwLenSym
    else if s == stdThrowBadArrayNewLengthSym then throwBadArraySym
    else s

/-- Symbol remapper for 8-byte POD `std::__1::vector<T>::__assign_with_size` / `reserve`. -/
@[expose] def vecPod8ThrowLenSymMap
    (throwLenSym : String := vecPod8ThrowLengthErrorSym) : String → String :=
  fun s => if s == vecPod8ThrowLengthErrorSym then throwLenSym else s

/-- Decidable (`by decide`) matcher for `-fno-exceptions` 8-byte POD
    `std::__1::vector<T>::emplace_back` slow-path growth lambda. -/
@[expose] def isVecPod8EmplaceBackAtom (atom : CodeAtom)
    (throwLenSym : String := vecPod8ThrowLengthErrorSym)
    (throwBadArraySym : String := stdThrowBadArrayNewLengthSym) : Bool :=
  let idMap := vectorIdMap1 canonVecPod8EmplaceBackId atom.id
  let symMap := vecPod8EmplaceBackSymMap throwLenSym throwBadArraySym
  atom.bytes == vecPod8EmplaceBackCanonAtom.bytes &&
  atom.relocs == vecPod8EmplaceBackCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `-fno-exceptions` 8-byte POD
    `std::__1::vector<T>::__assign_with_size`. -/
@[expose] def isVecPod8AssignWithSizeAtom (atom : CodeAtom)
    (throwLenSym : String := vecPod8ThrowLengthErrorSym) : Bool :=
  let idMap := vectorIdMap1 canonVecPod8AssignWithSizeId atom.id
  let symMap := vecPod8ThrowLenSymMap throwLenSym
  atom.bytes == vecPod8AssignWithSizeCanonAtom.bytes &&
  atom.relocs == vecPod8AssignWithSizeCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `-fno-exceptions` 8-byte POD
    `std::__1::vector<T>::reserve(size_t)`. -/
@[expose] def isVecPod8ReserveAtom (atom : CodeAtom)
    (throwLenSym : String := vecPod8ThrowLengthErrorSym) : Bool :=
  let idMap := vectorIdMap1 canonVecPod8ReserveId atom.id
  let symMap := vecPod8ThrowLenSymMap throwLenSym
  atom.bytes == vecPod8ReserveCanonAtom.bytes &&
  atom.relocs == vecPod8ReserveCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `-fno-exceptions` 16-byte POD
    `std::__1::vector<T>::__insert_with_size`. -/
@[expose] def isVecPod16InsertWithSizeAtom (atom : CodeAtom)
    (throwLenSym : String := vecPod16ThrowLengthErrorSym)
    (throwBadArraySym : String := stdThrowBadArrayNewLengthSym) : Bool :=
  let idMap := vectorIdMap1 canonVecPod16InsertWithSizeId atom.id
  let symMap := vecPod16EmplaceBackSymMap throwLenSym throwBadArraySym
  atom.bytes == vecPod16InsertWithSizeCanonAtom.bytes &&
  atom.relocs == vecPod16InsertWithSizeCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Symbol remapper for 4-byte POD `std::__1::vector<T>::emplace_back` slow paths
    (both 1-arg and 0-arg zero-init). -/
@[expose] def vecPod4EmplaceBackSymMap
    (throwLenSym : String := vecPod4ThrowLengthErrorSym)
    (throwBadArraySym : String := stdThrowBadArrayNewLengthSym) : String → String :=
  fun s =>
    if s == vecPod4ThrowLengthErrorSym then throwLenSym
    else if s == stdThrowBadArrayNewLengthSym then throwBadArraySym
    else s

/-- Decidable (`by decide`) matcher for `-fno-exceptions` 4-byte POD
    `std::__1::vector<T>::emplace_back` 1-arg slow-path growth lambda. -/
@[expose] def isVecPod4EmplaceBackAtom (atom : CodeAtom)
    (throwLenSym : String := vecPod4ThrowLengthErrorSym)
    (throwBadArraySym : String := stdThrowBadArrayNewLengthSym) : Bool :=
  let idMap := vectorIdMap1 canonVecPod4EmplaceBackId atom.id
  let symMap := vecPod4EmplaceBackSymMap throwLenSym throwBadArraySym
  atom.bytes == vecPod4EmplaceBackCanonAtom.bytes &&
  atom.relocs == vecPod4EmplaceBackCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `-fno-exceptions` 4-byte POD
    `std::__1::vector<T>::emplace_back()` 0-arg zero-init slow-path growth lambda. -/
@[expose] def isVecPod4ZeroEmplaceBackAtom (atom : CodeAtom)
    (throwLenSym : String := vecPod4ThrowLengthErrorSym)
    (throwBadArraySym : String := stdThrowBadArrayNewLengthSym) : Bool :=
  let idMap := vectorIdMap1 canonVecPod4ZeroEmplaceBackId atom.id
  let symMap := vecPod4EmplaceBackSymMap throwLenSym throwBadArraySym
  atom.bytes == vecPod4ZeroEmplaceBackCanonAtom.bytes &&
  atom.relocs == vecPod4ZeroEmplaceBackCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Pullback placement mapping `canonId ↦ realId` and resolving the two dead throw symbols
    (`vecPod4ThrowLengthErrorSym`, `stdThrowBadArrayNewLengthSym`) to arbitrary dead `.call26`
    relocation sites `(r3, r4)` (supporting `.sym` weak/non-weak and section-local `.atom` stubs)
    while leaving `_Znwm`, `memcpy`, and `_ZdlPvm` unchanged. -/
@[expose] def vecPod4DeadRelocPlacement (pl : LinkPlacement)
    (canonId realId : AtomId) (r3 r4 : RelocSite) : LinkPlacement :=
  let base := pullPlacement0 pl (vectorIdMap1 canonId realId) id
  { base with
    symAddr := fun s =>
      if s == vecPod4ThrowLengthErrorSym then pl.resolveTarget r3.target r3.addend
      else if s == stdThrowBadArrayNewLengthSym then pl.resolveTarget r4.target r4.addend
      else base.symAddr s
    undefWeak := fun s =>
      if s == vecPod4ThrowLengthErrorSym then pl.isUndefWeakTarget r3.target
      else if s == stdThrowBadArrayNewLengthSym then pl.isUndefWeakTarget r4.target
      else base.undefWeak s }

@[simp] theorem vecPod4DeadRelocPlacement_atomAddr (pl : LinkPlacement)
    (canonId realId : AtomId) (r3 r4 : RelocSite) :
    (vecPod4DeadRelocPlacement pl canonId realId r3 r4).atomAddr canonId =
      pl.atomAddr realId := by
  simp [vecPod4DeadRelocPlacement, vectorIdMap1]

@[simp] theorem vecPod4DeadRelocPlacement_veneerAt (pl : LinkPlacement)
    (canonId realId : AtomId) (r3 r4 : RelocSite) (off : Nat) :
    (vecPod4DeadRelocPlacement pl canonId realId r3 r4).veneerAt canonId off =
      pl.veneerAt realId off := by
  simp [vecPod4DeadRelocPlacement, vectorIdMap1]

@[simp] theorem vecPod4DeadRelocPlacement_symAddr_new (pl : LinkPlacement)
    (canonId realId : AtomId) (r3 r4 : RelocSite) :
    (vecPod4DeadRelocPlacement pl canonId realId r3 r4).symAddr "_Znwm" =
      pl.symAddr "_Znwm" := by
  simp [vecPod4DeadRelocPlacement, vecPod4ThrowLengthErrorSym, stdThrowBadArrayNewLengthSym]

@[simp] theorem vecPod4DeadRelocPlacement_symAddr_memcpy (pl : LinkPlacement)
    (canonId realId : AtomId) (r3 r4 : RelocSite) :
    (vecPod4DeadRelocPlacement pl canonId realId r3 r4).symAddr "memcpy" =
      pl.symAddr "memcpy" := by
  simp [vecPod4DeadRelocPlacement, vecPod4ThrowLengthErrorSym, stdThrowBadArrayNewLengthSym]

@[simp] theorem vecPod4DeadRelocPlacement_symAddr_delete (pl : LinkPlacement)
    (canonId realId : AtomId) (r3 r4 : RelocSite) :
    (vecPod4DeadRelocPlacement pl canonId realId r3 r4).symAddr "_ZdlPvm" =
      pl.symAddr "_ZdlPvm" := by
  simp [vecPod4DeadRelocPlacement, vecPod4ThrowLengthErrorSym, stdThrowBadArrayNewLengthSym]

/-- Dummy default `RelocSite` used by dead-reloc-agnostic matchers. -/
@[expose] def vecPod4DummyReloc : RelocSite :=
  { offset := 0, kind := .call26, target := .sym "" false, addend := 0 }

/-- Dead-reloc-agnostic decidable (`by decide`) matcher for `-fno-exceptions` 4-byte POD
    `std::__1::vector<T>::emplace_back` 1-arg slow-path growth lambda: matches exact bytes,
    alignment, and live relocs (`0x70` `_Znwm`, `0x94` `memcpy`, `0xac` `_ZdlPvm`), while allowing
    any `.call26` relocation target (`.sym` weak/non-weak or section-local `.atom`) at dead throw
    offsets `0xd0` and `0xd4`. -/
@[expose] def isVecPod4EmplaceBackDeadAgnosticAtom (atom : CodeAtom) : Bool :=
  let d := vecPod4DummyReloc
  atom.bytes == vecPod4EmplaceBackCanonAtom.bytes &&
  atom.relocs.length == 5 &&
  atom.relocs.getD 0 d == { offset := 0x70, kind := .call26, target := .sym "_Znwm" false, addend := 0 } &&
  atom.relocs.getD 1 d == { offset := 0x94, kind := .call26, target := .sym "memcpy" false, addend := 0 } &&
  atom.relocs.getD 2 d == { offset := 0xac, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 } &&
  (atom.relocs.getD 3 d).offset == 0xd0 &&
  (atom.relocs.getD 3 d).kind == .call26 &&
  (atom.relocs.getD 4 d).offset == 0xd4 &&
  (atom.relocs.getD 4 d).kind == .call26 &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Dead-reloc-agnostic decidable (`by decide`) matcher for `-fno-exceptions` 4-byte POD
    `std::__1::vector<T>::emplace_back()` 0-arg zero-init slow-path growth lambda: matches exact
    bytes, alignment, and live relocs (`0x6c` `_Znwm`, `0x8c` `memcpy`, `0xa4` `_ZdlPvm`), while
    allowing any `.call26` relocation target (`.sym` weak/non-weak or section-local `.atom`) at
    dead throw offsets `0xc8` and `0xcc`. -/
@[expose] def isVecPod4ZeroEmplaceBackDeadAgnosticAtom (atom : CodeAtom) : Bool :=
  let d := vecPod4DummyReloc
  atom.bytes == vecPod4ZeroEmplaceBackCanonAtom.bytes &&
  atom.relocs.length == 5 &&
  atom.relocs.getD 0 d == { offset := 0x6c, kind := .call26, target := .sym "_Znwm" false, addend := 0 } &&
  atom.relocs.getD 1 d == { offset := 0x8c, kind := .call26, target := .sym "memcpy" false, addend := 0 } &&
  atom.relocs.getD 2 d == { offset := 0xa4, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 } &&
  (atom.relocs.getD 3 d).offset == 0xc8 &&
  (atom.relocs.getD 3 d).kind == .call26 &&
  (atom.relocs.getD 4 d).offset == 0xcc &&
  (atom.relocs.getD 4 d).kind == .call26 &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Exact symbol-remapped `isVecPod4EmplaceBackAtom` implies dead-reloc-agnostic match. -/
theorem isVecPod4EmplaceBackDeadAgnosticAtom_of_exact {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod4EmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    isVecPod4EmplaceBackDeadAgnosticAtom real = true := by
  unfold isVecPod4EmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  unfold isVecPod4EmplaceBackDeadAgnosticAtom
  rw [hBytes, hRels]
  simp [vecPod4EmplaceBackCanonAtom, vecPod4EmplaceBackSymMap, vecPod4ThrowLengthErrorSym,
    stdThrowBadArrayNewLengthSym, remapReloc0, remapReloc0For, remapTarget, hAlign]

/-- Exact symbol-remapped `isVecPod4ZeroEmplaceBackAtom` implies dead-reloc-agnostic match. -/
theorem isVecPod4ZeroEmplaceBackDeadAgnosticAtom_of_exact {real : CodeAtom}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod4ZeroEmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    isVecPod4ZeroEmplaceBackDeadAgnosticAtom real = true := by
  unfold isVecPod4ZeroEmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  unfold isVecPod4ZeroEmplaceBackDeadAgnosticAtom
  rw [hBytes, hRels]
  simp [vecPod4ZeroEmplaceBackCanonAtom, vecPod4EmplaceBackSymMap, vecPod4ThrowLengthErrorSym,
    stdThrowBadArrayNewLengthSym, remapReloc0, remapReloc0For, remapTarget, hAlign]

/-! ## 5. Placement Transport Lemmas (`pullPlacement0`) -/

/-- Transport `CodeAtomLoaded real pl` to `CodeAtomLoaded canon (pullPlacement0 pl idMap symMap)`
    whenever `real` matches `canon`'s bytes, remapped non-GOT relocations, and 4-byte alignment. -/
theorem codeAtomLoaded_of_retag0_match {real canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : real.id = idMap canon.id)
    (halignCanon : canon.align = 4)
    (halign : Nat.max real.align 4 % 4 = 0)
    (hbytes : real.bytes = canon.bytes)
    (hrels : real.relocs = canon.relocs.map (remapReloc0 idMap symMap))
    (hng : nonGotRelocs canon.relocs = true) :
    CodeAtomLoaded real pl ⊢ CodeAtomLoaded canon (pullPlacement0 pl idMap symMap) := by
  have halign' : Nat.max real.align 4 % Nat.max canon.align 4 = 0 := by
    simpa [halignCanon] using halign
  have hpairs : relocPairTargetsAgree real.relocs canon.relocs = true := by
    rw [hrels]
    have hmap : canon.relocs.map (remapReloc0 idMap symMap) =
        canon.relocs.map (remapReloc idMap symMap (fun _ => 0#64) 0) :=
      List.map_congr_left fun r _ => (remapReloc_zero_eq idMap symMap r).symm
    rw [hmap]
    exact relocPairTargetsAgree_of_retaggable idMap symMap (fun _ => 0#64) 0
      (retaggableRelocs_of_nonGot hng) (fun r _ => by omega)
  exact CodeAtomLoaded.retag0 hid halign' hbytes hrels hpairs

/-- Transport `AtomVeneersLoaded real pl` onto `AtomVeneersLoaded canon (pullPlacement0 pl idMap symMap)`
    whenever `real.relocs = canon.relocs.map (remapReloc0 idMap symMap)`. -/
theorem atomVeneersLoaded_of_retag0 {real canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : real.id = idMap canon.id)
    (hrels : real.relocs = canon.relocs.map (remapReloc0 idMap symMap)) :
    AtomVeneersLoaded real pl ⊢ AtomVeneersLoaded canon (pullPlacement0 pl idMap symMap) := by
  unfold AtomVeneersLoaded
  apply pers_mono
  apply sepForall_intro; intro r
  apply sepForall_intro; intro v
  apply sepImp_intro
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun ⟨hmem, hkind, hven⟩ => ?_
  have hmem' : remapReloc0 idMap symMap r ∈ real.relocs := by
    rw [hrels]; exact List.mem_map_of_mem hmem
  have hkind' : (remapReloc0 idMap symMap r).kind = .call26 ∨
      (remapReloc0 idMap symMap r).kind = .jump26 := by
    simpa [remapReloc0, remapReloc0For] using hkind
  have hven' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    simpa [pullPlacement0, hid, remapReloc0, remapReloc0For] using hven
  have hres : (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap symMap r).target (remapReloc0 idMap symMap r).addend := by
    simp [pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  refine Entails.trans (sepForall_elim _ (remapReloc0 idMap symMap r)) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  rw [hres]
  exact Entails.trans
    (pure_sepConj_intro_left ⟨hmem', hkind', hven'⟩ Entails.rfl)
    (sepImp_mp_symm _ _)

/-- Transport `CodeAtomLoaded real pl` onto `vecU8EmplaceBackCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_vecU8EmplaceBack_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isVecU8EmplaceBackAtom real throwLenSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecU8EmplaceBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecU8EmplaceBackId real.id)
          (vecU8SymMap throwLenSym)) := by
  unfold isVecU8EmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [vectorIdMap1, vecU8EmplaceBackCanonAtom, canonVecU8EmplaceBackId])
    rfl hAlign hBytes hRels vecU8EmplaceBackCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `vecU8EmplaceBackCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_vecU8EmplaceBack_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isVecU8EmplaceBackAtom real throwLenSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecU8EmplaceBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecU8EmplaceBackId real.id)
          (vecU8SymMap throwLenSym)) := by
  unfold isVecU8EmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [vectorIdMap1, vecU8EmplaceBackCanonAtom, canonVecU8EmplaceBackId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `vecU8EmplaceBackEhCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_vecU8EmplaceBackEh_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isVecU8EmplaceBackEhAtom real throwLenSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecU8EmplaceBackEhCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecU8EmplaceBackEhId real.id)
          (vecU8SymMap throwLenSym)) := by
  unfold isVecU8EmplaceBackEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [vectorIdMap1, vecU8EmplaceBackEhCanonAtom, canonVecU8EmplaceBackEhId])
    rfl hAlign hBytes hRels vecU8EmplaceBackEhCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `vecU8EmplaceBackEhCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_vecU8EmplaceBackEh_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isVecU8EmplaceBackEhAtom real throwLenSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecU8EmplaceBackEhCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecU8EmplaceBackEhId real.id)
          (vecU8SymMap throwLenSym)) := by
  unfold isVecU8EmplaceBackEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [vectorIdMap1, vecU8EmplaceBackEhCanonAtom, canonVecU8EmplaceBackEhId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `vecU8InsertWithSizeCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_vecU8InsertWithSize_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeAtom real throwLenSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecU8InsertWithSizeCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecU8InsertId real.id)
          (vecU8SymMap throwLenSym)) := by
  unfold isVecU8InsertWithSizeAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [vectorIdMap1, vecU8InsertWithSizeCanonAtom, canonVecU8InsertId])
    rfl hAlign hBytes hRels vecU8InsertWithSizeCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `vecU8InsertWithSizeCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_vecU8InsertWithSize_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeAtom real throwLenSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecU8InsertWithSizeCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecU8InsertId real.id)
          (vecU8SymMap throwLenSym)) := by
  unfold isVecU8InsertWithSizeAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [vectorIdMap1, vecU8InsertWithSizeCanonAtom, canonVecU8InsertId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `vecU8InsertWithSizeEhCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_vecU8InsertWithSizeEh_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeEhAtom real throwLenSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecU8InsertWithSizeEhCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecU8InsertEhId real.id)
          (vecU8SymMap throwLenSym)) := by
  unfold isVecU8InsertWithSizeEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [vectorIdMap1, vecU8InsertWithSizeEhCanonAtom, canonVecU8InsertEhId])
    rfl hAlign hBytes hRels vecU8InsertWithSizeEhCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `vecU8InsertWithSizeEhCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_vecU8InsertWithSizeEh_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isVecU8InsertWithSizeEhAtom real throwLenSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecU8InsertWithSizeEhCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecU8InsertEhId real.id)
          (vecU8SymMap throwLenSym)) := by
  unfold isVecU8InsertWithSizeEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [vectorIdMap1, vecU8InsertWithSizeEhCanonAtom, canonVecU8InsertEhId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `vecPod16EmplaceBackCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_vecPod16EmplaceBack_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod16EmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecPod16EmplaceBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod16EmplaceBackId real.id)
          (vecPod16EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod16EmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [vectorIdMap1, vecPod16EmplaceBackCanonAtom, canonVecPod16EmplaceBackId])
    rfl hAlign hBytes hRels vecPod16EmplaceBackCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `vecPod16EmplaceBackCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_vecPod16EmplaceBack_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod16EmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecPod16EmplaceBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod16EmplaceBackId real.id)
          (vecPod16EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod16EmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [vectorIdMap1, vecPod16EmplaceBackCanonAtom, canonVecPod16EmplaceBackId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `vecPod16PushBackCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_vecPod16PushBack_match {real : CodeAtom} {pl : LinkPlacement}
    {slowSym : String}
    (hMatch : isVecPod16PushBackAtom real slowSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecPod16PushBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod16PushBackId real.id)
          (vecPod16PushBackSymMap slowSym)) := by
  unfold isVecPod16PushBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [vectorIdMap1, vecPod16PushBackCanonAtom, canonVecPod16PushBackId])
    rfl hAlign hBytes hRels vecPod16PushBackCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `vecPod16PushBackCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_vecPod16PushBack_match {real : CodeAtom} {pl : LinkPlacement}
    {slowSym : String}
    (hMatch : isVecPod16PushBackAtom real slowSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecPod16PushBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod16PushBackId real.id)
          (vecPod16PushBackSymMap slowSym)) := by
  unfold isVecPod16PushBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [vectorIdMap1, vecPod16PushBackCanonAtom, canonVecPod16PushBackId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `vecPod32EmplaceBackCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_vecPod32EmplaceBack_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod32EmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecPod32EmplaceBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod32EmplaceBackId real.id)
          (vecPod32EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod32EmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [vectorIdMap1, vecPod32EmplaceBackCanonAtom, canonVecPod32EmplaceBackId])
    rfl hAlign hBytes hRels vecPod32EmplaceBackCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `vecPod32EmplaceBackCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_vecPod32EmplaceBack_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod32EmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecPod32EmplaceBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod32EmplaceBackId real.id)
          (vecPod32EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod32EmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [vectorIdMap1, vecPod32EmplaceBackCanonAtom, canonVecPod32EmplaceBackId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `vecPod32PairEmplaceBackSlowCanonAtom` under
    `pullPlacement0`. -/
theorem codeAtomLoaded_of_vecPod32PairEmplaceBackSlow_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod32PairEmplaceBackSlowAtom real throwLenSym throwBadArraySym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecPod32PairEmplaceBackSlowCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod32PairEmplaceBackSlowId real.id)
          (vecPod32PairEmplaceBackSlowSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod32PairEmplaceBackSlowAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [vectorIdMap1, vecPod32PairEmplaceBackSlowCanonAtom, canonVecPod32PairEmplaceBackSlowId])
    rfl hAlign hBytes hRels vecPod32PairEmplaceBackSlowCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `vecPod32PairEmplaceBackSlowCanonAtom` under
    `pullPlacement0`. -/
theorem atomVeneersLoaded_of_vecPod32PairEmplaceBackSlow_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod32PairEmplaceBackSlowAtom real throwLenSym throwBadArraySym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecPod32PairEmplaceBackSlowCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod32PairEmplaceBackSlowId real.id)
          (vecPod32PairEmplaceBackSlowSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod32PairEmplaceBackSlowAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [vectorIdMap1, vecPod32PairEmplaceBackSlowCanonAtom, canonVecPod32PairEmplaceBackSlowId])
    hRels

/-- Transport `CodeAtomLoaded real pl` onto `vecPod32PairEmplaceBackCanonAtom` under
    `pullPlacement0`. -/
theorem codeAtomLoaded_of_vecPod32PairEmplaceBack_match {real : CodeAtom} {pl : LinkPlacement}
    {slowSym : String}
    (hMatch : isVecPod32PairEmplaceBackAtom real slowSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecPod32PairEmplaceBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod32PairEmplaceBackId real.id)
          (vecPod32PairEmplaceBackSymMap slowSym)) := by
  unfold isVecPod32PairEmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [vectorIdMap1, vecPod32PairEmplaceBackCanonAtom, canonVecPod32PairEmplaceBackId])
    rfl hAlign hBytes hRels vecPod32PairEmplaceBackCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `vecPod32PairEmplaceBackCanonAtom` under
    `pullPlacement0`. -/
theorem atomVeneersLoaded_of_vecPod32PairEmplaceBack_match {real : CodeAtom} {pl : LinkPlacement}
    {slowSym : String}
    (hMatch : isVecPod32PairEmplaceBackAtom real slowSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecPod32PairEmplaceBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod32PairEmplaceBackId real.id)
          (vecPod32PairEmplaceBackSymMap slowSym)) := by
  unfold isVecPod32PairEmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [vectorIdMap1, vecPod32PairEmplaceBackCanonAtom, canonVecPod32PairEmplaceBackId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `vecPod40EmplaceBackCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_vecPod40EmplaceBack_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod40EmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecPod40EmplaceBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod40EmplaceBackId real.id)
          (vecPod40EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod40EmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [vectorIdMap1, vecPod40EmplaceBackCanonAtom, canonVecPod40EmplaceBackId])
    rfl hAlign hBytes hRels vecPod40EmplaceBackCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `vecPod40EmplaceBackCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_vecPod40EmplaceBack_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod40EmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecPod40EmplaceBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod40EmplaceBackId real.id)
          (vecPod40EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod40EmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [vectorIdMap1, vecPod40EmplaceBackCanonAtom, canonVecPod40EmplaceBackId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `vecPod40EmplaceBackEhCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_vecPod40EmplaceBackEh_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod40EmplaceBackEhAtom real throwLenSym throwBadArraySym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecPod40EmplaceBackEhCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod40EmplaceBackEhId real.id)
          (vecPod40EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod40EmplaceBackEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [vectorIdMap1, vecPod40EmplaceBackEhCanonAtom, canonVecPod40EmplaceBackEhId])
    rfl hAlign hBytes hRels vecPod40EmplaceBackEhCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `vecPod40EmplaceBackEhCanonAtom` under
    `pullPlacement0`. -/
theorem atomVeneersLoaded_of_vecPod40EmplaceBackEh_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod40EmplaceBackEhAtom real throwLenSym throwBadArraySym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecPod40EmplaceBackEhCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod40EmplaceBackEhId real.id)
          (vecPod40EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod40EmplaceBackEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [vectorIdMap1, vecPod40EmplaceBackEhCanonAtom, canonVecPod40EmplaceBackEhId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `vecPod40EmplaceBackEhCanonAtom` when `real`'s
    `__throw_length_error` stub is a section-local `.atom throwLenId 0` relocation. -/
theorem codeAtomLoaded_of_vecPod40EmplaceBackEhLocalThrow_match {real : CodeAtom}
    {pl : LinkPlacement} {throwLenId : AtomId} {throwBadArraySym : String}
    (hMatch : isVecPod40EmplaceBackEhLocalThrowAtom real throwLenId throwBadArraySym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecPod40EmplaceBackEhCanonAtom
        (vecPod40LocalThrowPlacement pl canonVecPod40EmplaceBackEhId real.id
          throwLenId throwBadArraySym) := by
  unfold isVecPod40EmplaceBackEhLocalThrowAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  have hCompat : ListForall₂
      (RelocCompat pl
        (vecPod40LocalThrowPlacement pl canonVecPod40EmplaceBackEhId real.id
          throwLenId throwBadArraySym)
        real.id vecPod40EmplaceBackEhCanonAtom.id)
      real.relocs vecPod40EmplaceBackEhCanonAtom.relocs := by
    rw [hRels]
    simp only [vecPod40EmplaceBackEhCanonAtom, List.map_cons, List.map_nil]
    refine ListForall₂.cons ?_ (ListForall₂.cons ?_ (ListForall₂.cons ?_
      (ListForall₂.cons ?_ (ListForall₂.cons ?_ ListForall₂.nil))))
    all_goals
      simp [RelocCompat, vecPod40LocalThrowReloc, vecPod40LocalThrowPlacement,
        vecPod40EmplaceBackSymMap, vecPod40ThrowLengthErrorSym, stdThrowBadArrayNewLengthSym,
        vectorIdMap1, canonVecPod40EmplaceBackEhId, LinkPlacement.resolveTarget,
        LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget, Arm64.Obj.RelocKind.isGotOrTlsIe]
  have hPairs : relocPairTargetsAgree real.relocs vecPod40EmplaceBackEhCanonAtom.relocs = true := by
    rw [hRels]
    simp [relocPairTargetsAgree, vecPod40EmplaceBackEhCanonAtom, vecPod40LocalThrowReloc,
      vecPod40ThrowLengthErrorSym, stdThrowBadArrayNewLengthSym,
      isRelaxPairHead, Arm64.Obj.RelocKind.isGotOrTlsIe]
  exact CodeAtomLoaded.transport (by simpa [vecPod40EmplaceBackEhCanonAtom] using hAlign)
    hBytes (by simp [vecPod40EmplaceBackEhCanonAtom]) hCompat hPairs

/-- Transport `AtomVeneersLoaded real pl` onto `vecPod40EmplaceBackEhCanonAtom` when `real`'s
    `__throw_length_error` stub is a section-local `.atom throwLenId 0` relocation. -/
theorem atomVeneersLoaded_of_vecPod40EmplaceBackEhLocalThrow_match {real : CodeAtom}
    {pl : LinkPlacement} {throwLenId : AtomId} {throwBadArraySym : String}
    (hMatch : isVecPod40EmplaceBackEhLocalThrowAtom real throwLenId throwBadArraySym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecPod40EmplaceBackEhCanonAtom
        (vecPod40LocalThrowPlacement pl canonVecPod40EmplaceBackEhId real.id
          throwLenId throwBadArraySym) := by
  unfold isVecPod40EmplaceBackEhLocalThrowAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  unfold AtomVeneersLoaded
  apply pers_mono
  apply sepForall_intro; intro r
  apply sepForall_intro; intro v
  apply sepImp_intro
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun ⟨hmem, hkind, hven⟩ => ?_
  have hmem' : vecPod40LocalThrowReloc throwLenId throwBadArraySym r ∈ real.relocs := by
    rw [hRels]; exact List.mem_map_of_mem hmem
  have hkind' : (vecPod40LocalThrowReloc throwLenId throwBadArraySym r).kind = .call26 ∨
      (vecPod40LocalThrowReloc throwLenId throwBadArraySym r).kind = .jump26 := by
    unfold vecPod40LocalThrowReloc; split <;> simpa [remapReloc0, remapReloc0For] using hkind
  have hven' : pl.veneerAt real.id
      (vecPod40LocalThrowReloc throwLenId throwBadArraySym r).offset = some v := by
    have hv' : pl.veneerAt real.id r.offset = some v := by
      simpa [vecPod40EmplaceBackEhCanonAtom] using hven
    unfold vecPod40LocalThrowReloc; split <;> simpa [remapReloc0, remapReloc0For] using hv'
  have hres : (vecPod40LocalThrowPlacement pl canonVecPod40EmplaceBackEhId real.id
      throwLenId throwBadArraySym).resolveTarget r.target r.addend =
      pl.resolveTarget (vecPod40LocalThrowReloc throwLenId throwBadArraySym r).target
        (vecPod40LocalThrowReloc throwLenId throwBadArraySym r).addend := by
    simp only [vecPod40EmplaceBackEhCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
      simp [vecPod40LocalThrowReloc, vecPod40LocalThrowPlacement, vecPod40EmplaceBackSymMap,
        vecPod40ThrowLengthErrorSym, stdThrowBadArrayNewLengthSym, LinkPlacement.resolveTarget,
        LinkPlacement.targetBase]
  refine Entails.trans (sepForall_elim _ (vecPod40LocalThrowReloc throwLenId throwBadArraySym r)) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  rw [hres]
  exact Entails.trans
    (pure_sepConj_intro_left ⟨hmem', hkind', hven'⟩ Entails.rfl)
    (sepImp_mp_symm _ _)

/-- Transport `CodeAtomLoaded real pl` onto `vecPod8EmplaceBackCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_vecPod8EmplaceBack_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod8EmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecPod8EmplaceBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod8EmplaceBackId real.id)
          (vecPod8EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod8EmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [vectorIdMap1, vecPod8EmplaceBackCanonAtom, canonVecPod8EmplaceBackId])
    rfl hAlign hBytes hRels vecPod8EmplaceBackCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `vecPod8EmplaceBackCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_vecPod8EmplaceBack_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod8EmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecPod8EmplaceBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod8EmplaceBackId real.id)
          (vecPod8EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod8EmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [vectorIdMap1, vecPod8EmplaceBackCanonAtom, canonVecPod8EmplaceBackId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `vecPod8AssignWithSizeCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_vecPod8AssignWithSize_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isVecPod8AssignWithSizeAtom real throwLenSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecPod8AssignWithSizeCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod8AssignWithSizeId real.id)
          (vecPod8ThrowLenSymMap throwLenSym)) := by
  unfold isVecPod8AssignWithSizeAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [vectorIdMap1, vecPod8AssignWithSizeCanonAtom, canonVecPod8AssignWithSizeId])
    rfl hAlign hBytes hRels vecPod8AssignWithSizeCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `vecPod8AssignWithSizeCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_vecPod8AssignWithSize_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isVecPod8AssignWithSizeAtom real throwLenSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecPod8AssignWithSizeCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod8AssignWithSizeId real.id)
          (vecPod8ThrowLenSymMap throwLenSym)) := by
  unfold isVecPod8AssignWithSizeAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [vectorIdMap1, vecPod8AssignWithSizeCanonAtom, canonVecPod8AssignWithSizeId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `vecPod8ReserveCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_vecPod8Reserve_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isVecPod8ReserveAtom real throwLenSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecPod8ReserveCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod8ReserveId real.id)
          (vecPod8ThrowLenSymMap throwLenSym)) := by
  unfold isVecPod8ReserveAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [vectorIdMap1, vecPod8ReserveCanonAtom, canonVecPod8ReserveId])
    rfl hAlign hBytes hRels vecPod8ReserveCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `vecPod8ReserveCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_vecPod8Reserve_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isVecPod8ReserveAtom real throwLenSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecPod8ReserveCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod8ReserveId real.id)
          (vecPod8ThrowLenSymMap throwLenSym)) := by
  unfold isVecPod8ReserveAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [vectorIdMap1, vecPod8ReserveCanonAtom, canonVecPod8ReserveId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `vecPod16InsertWithSizeCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_vecPod16InsertWithSize_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecPod16InsertWithSizeCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod16InsertWithSizeId real.id)
          (vecPod16EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod16InsertWithSizeAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [vectorIdMap1, vecPod16InsertWithSizeCanonAtom, canonVecPod16InsertWithSizeId])
    rfl hAlign hBytes hRels vecPod16InsertWithSizeCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `vecPod16InsertWithSizeCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_vecPod16InsertWithSize_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod16InsertWithSizeAtom real throwLenSym throwBadArraySym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecPod16InsertWithSizeCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod16InsertWithSizeId real.id)
          (vecPod16EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod16InsertWithSizeAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [vectorIdMap1, vecPod16InsertWithSizeCanonAtom, canonVecPod16InsertWithSizeId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `vecPod4EmplaceBackCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_vecPod4EmplaceBack_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod4EmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecPod4EmplaceBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod4EmplaceBackId real.id)
          (vecPod4EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod4EmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [vectorIdMap1, vecPod4EmplaceBackCanonAtom, canonVecPod4EmplaceBackId])
    rfl hAlign hBytes hRels vecPod4EmplaceBackCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `vecPod4EmplaceBackCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_vecPod4EmplaceBack_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod4EmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecPod4EmplaceBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod4EmplaceBackId real.id)
          (vecPod4EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod4EmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [vectorIdMap1, vecPod4EmplaceBackCanonAtom, canonVecPod4EmplaceBackId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `vecPod4ZeroEmplaceBackCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_vecPod4ZeroEmplaceBack_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod4ZeroEmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecPod4ZeroEmplaceBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod4ZeroEmplaceBackId real.id)
          (vecPod4EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod4ZeroEmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [vectorIdMap1, vecPod4ZeroEmplaceBackCanonAtom, canonVecPod4ZeroEmplaceBackId])
    rfl hAlign hBytes hRels vecPod4ZeroEmplaceBackCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `vecPod4ZeroEmplaceBackCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_vecPod4ZeroEmplaceBack_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym throwBadArraySym : String}
    (hMatch : isVecPod4ZeroEmplaceBackAtom real throwLenSym throwBadArraySym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecPod4ZeroEmplaceBackCanonAtom
        (pullPlacement0 pl
          (vectorIdMap1 canonVecPod4ZeroEmplaceBackId real.id)
          (vecPod4EmplaceBackSymMap throwLenSym throwBadArraySym)) := by
  unfold isVecPod4ZeroEmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [vectorIdMap1, vecPod4ZeroEmplaceBackCanonAtom, canonVecPod4ZeroEmplaceBackId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `vecPod4EmplaceBackCanonAtom` under
    `vecPod4DeadRelocPlacement`, allowing arbitrary `.call26` dead relocations at `0xd0`/`0xd4`. -/
theorem codeAtomLoaded_of_vecPod4EmplaceBackDeadAgnostic_match {real : CodeAtom}
    {pl : LinkPlacement}
    (hMatch : isVecPod4EmplaceBackDeadAgnosticAtom real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecPod4EmplaceBackCanonAtom
        (vecPod4DeadRelocPlacement pl canonVecPod4EmplaceBackId real.id
          (real.relocs.getD 3 vecPod4DummyReloc)
          (real.relocs.getD 4 vecPod4DummyReloc)) := by
  unfold isVecPod4EmplaceBackDeadAgnosticAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hBytes, hLen⟩, hR0⟩, hR1⟩, hR2⟩, hO3⟩, hK3⟩, hO4⟩, hK4⟩, hAlign⟩ := hMatch
  rcases hEq : real.relocs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | _⟩⟩⟩⟩⟩
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp only [hEq, List.getD_cons_zero, List.getD_cons_succ] at hR0 hR1 hR2 hO3 hK3 hO4 hK4 ⊢
    subst hR0; subst hR1; subst hR2
    have hCompat : ListForall₂
        (RelocCompat pl
          (vecPod4DeadRelocPlacement pl canonVecPod4EmplaceBackId real.id r3 r4)
          real.id vecPod4EmplaceBackCanonAtom.id)
        real.relocs vecPod4EmplaceBackCanonAtom.relocs := by
      rw [hEq]
      simp only [vecPod4EmplaceBackCanonAtom]
      refine ListForall₂.cons ?_ (ListForall₂.cons ?_ (ListForall₂.cons ?_
        (ListForall₂.cons ?_ (ListForall₂.cons ?_ ListForall₂.nil))))
      all_goals
        simp [RelocCompat, vecPod4DeadRelocPlacement, vecPod4ThrowLengthErrorSym,
          stdThrowBadArrayNewLengthSym, vectorIdMap1, canonVecPod4EmplaceBackId,
          LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget,
          Arm64.Obj.RelocKind.isGotOrTlsIe, hO3, hK3, hO4, hK4]
    have hPairs : relocPairTargetsAgree real.relocs vecPod4EmplaceBackCanonAtom.relocs = true := by
      rw [hEq]
      simp [relocPairTargetsAgree, vecPod4EmplaceBackCanonAtom, isRelaxPairHead,
        Arm64.Obj.RelocKind.isGotOrTlsIe, hK3, hK4]
    exact CodeAtomLoaded.transport (by simpa [vecPod4EmplaceBackCanonAtom] using hAlign)
      hBytes (by simp [vecPod4EmplaceBackCanonAtom]) hCompat hPairs
  · simp [hEq] at hLen

/-- Transport `AtomVeneersLoaded real pl` onto `vecPod4EmplaceBackCanonAtom` under
    `vecPod4DeadRelocPlacement`. -/
theorem atomVeneersLoaded_of_vecPod4EmplaceBackDeadAgnostic_match {real : CodeAtom}
    {pl : LinkPlacement}
    (hMatch : isVecPod4EmplaceBackDeadAgnosticAtom real = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecPod4EmplaceBackCanonAtom
        (vecPod4DeadRelocPlacement pl canonVecPod4EmplaceBackId real.id
          (real.relocs.getD 3 vecPod4DummyReloc)
          (real.relocs.getD 4 vecPod4DummyReloc)) := by
  unfold isVecPod4EmplaceBackDeadAgnosticAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hLen⟩, hR0⟩, hR1⟩, hR2⟩, hO3⟩, hK3⟩, hO4⟩, hK4⟩, _⟩ := hMatch
  rcases hEq : real.relocs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | _⟩⟩⟩⟩⟩
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp only [hEq, List.getD_cons_zero, List.getD_cons_succ] at hR0 hR1 hR2 hO3 hK3 hO4 hK4 ⊢
    subst hR0; subst hR1; subst hR2
    unfold AtomVeneersLoaded
    refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
    refine pure_sepConj_elim_right fun ⟨hmem, _, hven⟩ => ?_
    have hElim : ∀ (r' : RelocSite), r' ∈ real.relocs →
        (r'.kind = .call26 ∨ r'.kind = .jump26) →
        pl.veneerAt real.id r'.offset = some v →
        (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
          ⌜r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
           pl.veneerAt real.id r0.offset = some v0⌝ -∗
          (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
        (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r'.target r'.addend)) := by
      intro r' hM hK hV
      exact Entails.trans (Entails.trans (sepForall_elim _ r') (sepForall_elim _ v))
        (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hM, hK, hV⟩)) (sepImp_mp _ _)))
    have hIdEq : vecPod4EmplaceBackCanonAtom.id = canonVecPod4EmplaceBackId := rfl
    rw [hIdEq, vecPod4DeadRelocPlacement_veneerAt] at hven
    simp only [vecPod4EmplaceBackCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> dsimp only [] at hven ⊢
    · have hres : (vecPod4DeadRelocPlacement pl canonVecPod4EmplaceBackId real.id r3 r4).resolveTarget (.sym "_Znwm" false) 0 =
          pl.resolveTarget (.sym "_Znwm" false) 0 := by
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hres]
      exact hElim { offset := 0x70, kind := .call26, target := .sym "_Znwm" false, addend := 0 }
        (by simp [hEq]) (Or.inl rfl) hven
    · have hres : (vecPod4DeadRelocPlacement pl canonVecPod4EmplaceBackId real.id r3 r4).resolveTarget (.sym "memcpy" false) 0 =
          pl.resolveTarget (.sym "memcpy" false) 0 := by
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hres]
      exact hElim { offset := 0x94, kind := .call26, target := .sym "memcpy" false, addend := 0 }
        (by simp [hEq]) (Or.inl rfl) hven
    · have hres : (vecPod4DeadRelocPlacement pl canonVecPod4EmplaceBackId real.id r3 r4).resolveTarget (.sym "_ZdlPvm" false) 0 =
          pl.resolveTarget (.sym "_ZdlPvm" false) 0 := by
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hres]
      exact hElim { offset := 0xac, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 }
        (by simp [hEq]) (Or.inl rfl) hven
    · have hres : (vecPod4DeadRelocPlacement pl canonVecPod4EmplaceBackId real.id r3 r4).resolveTarget
          (.sym vecPod4ThrowLengthErrorSym true) 0 = pl.resolveTarget r3.target r3.addend := by
        simp [vecPod4DeadRelocPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hres]; exact hElim r3 (by simp [hEq]) (Or.inl hK3) (by simpa [hO3] using hven)
    · have hres : (vecPod4DeadRelocPlacement pl canonVecPod4EmplaceBackId real.id r3 r4).resolveTarget
          (.sym stdThrowBadArrayNewLengthSym true) 0 = pl.resolveTarget r4.target r4.addend := by
        simp [vecPod4DeadRelocPlacement, vecPod4ThrowLengthErrorSym, stdThrowBadArrayNewLengthSym,
          LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hres]; exact hElim r4 (by simp [hEq]) (Or.inl hK4) (by simpa [hO4] using hven)
  · simp [hEq] at hLen

/-- Transport `CodeAtomLoaded real pl` onto `vecPod4ZeroEmplaceBackCanonAtom` under
    `vecPod4DeadRelocPlacement`, allowing arbitrary `.call26` dead relocations at `0xc8`/`0xcc`. -/
theorem codeAtomLoaded_of_vecPod4ZeroEmplaceBackDeadAgnostic_match {real : CodeAtom}
    {pl : LinkPlacement}
    (hMatch : isVecPod4ZeroEmplaceBackDeadAgnosticAtom real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecPod4ZeroEmplaceBackCanonAtom
        (vecPod4DeadRelocPlacement pl canonVecPod4ZeroEmplaceBackId real.id
          (real.relocs.getD 3 vecPod4DummyReloc)
          (real.relocs.getD 4 vecPod4DummyReloc)) := by
  unfold isVecPod4ZeroEmplaceBackDeadAgnosticAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hBytes, hLen⟩, hR0⟩, hR1⟩, hR2⟩, hO3⟩, hK3⟩, hO4⟩, hK4⟩, hAlign⟩ := hMatch
  rcases hEq : real.relocs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | _⟩⟩⟩⟩⟩
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp only [hEq, List.getD_cons_zero, List.getD_cons_succ] at hR0 hR1 hR2 hO3 hK3 hO4 hK4 ⊢
    subst hR0; subst hR1; subst hR2
    have hCompat : ListForall₂
        (RelocCompat pl
          (vecPod4DeadRelocPlacement pl canonVecPod4ZeroEmplaceBackId real.id r3 r4)
          real.id vecPod4ZeroEmplaceBackCanonAtom.id)
        real.relocs vecPod4ZeroEmplaceBackCanonAtom.relocs := by
      rw [hEq]
      simp only [vecPod4ZeroEmplaceBackCanonAtom]
      refine ListForall₂.cons ?_ (ListForall₂.cons ?_ (ListForall₂.cons ?_
        (ListForall₂.cons ?_ (ListForall₂.cons ?_ ListForall₂.nil))))
      all_goals
        simp [RelocCompat, vecPod4DeadRelocPlacement, vecPod4ThrowLengthErrorSym,
          stdThrowBadArrayNewLengthSym, vectorIdMap1, canonVecPod4ZeroEmplaceBackId,
          LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget,
          Arm64.Obj.RelocKind.isGotOrTlsIe, hO3, hK3, hO4, hK4]
    have hPairs : relocPairTargetsAgree real.relocs vecPod4ZeroEmplaceBackCanonAtom.relocs = true := by
      rw [hEq]
      simp [relocPairTargetsAgree, vecPod4ZeroEmplaceBackCanonAtom, isRelaxPairHead,
        Arm64.Obj.RelocKind.isGotOrTlsIe, hK3, hK4]
    exact CodeAtomLoaded.transport (by simpa [vecPod4ZeroEmplaceBackCanonAtom] using hAlign)
      hBytes (by simp [vecPod4ZeroEmplaceBackCanonAtom]) hCompat hPairs
  · simp [hEq] at hLen

/-- Transport `AtomVeneersLoaded real pl` onto `vecPod4ZeroEmplaceBackCanonAtom` under
    `vecPod4DeadRelocPlacement`. -/
theorem atomVeneersLoaded_of_vecPod4ZeroEmplaceBackDeadAgnostic_match {real : CodeAtom}
    {pl : LinkPlacement}
    (hMatch : isVecPod4ZeroEmplaceBackDeadAgnosticAtom real = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded vecPod4ZeroEmplaceBackCanonAtom
        (vecPod4DeadRelocPlacement pl canonVecPod4ZeroEmplaceBackId real.id
          (real.relocs.getD 3 vecPod4DummyReloc)
          (real.relocs.getD 4 vecPod4DummyReloc)) := by
  unfold isVecPod4ZeroEmplaceBackDeadAgnosticAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hLen⟩, hR0⟩, hR1⟩, hR2⟩, hO3⟩, hK3⟩, hO4⟩, hK4⟩, _⟩ := hMatch
  rcases hEq : real.relocs with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | _⟩⟩⟩⟩⟩
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp [hEq] at hLen
  · simp only [hEq, List.getD_cons_zero, List.getD_cons_succ] at hR0 hR1 hR2 hO3 hK3 hO4 hK4 ⊢
    subst hR0; subst hR1; subst hR2
    unfold AtomVeneersLoaded
    refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
    refine pure_sepConj_elim_right fun ⟨hmem, _, hven⟩ => ?_
    have hElim : ∀ (r' : RelocSite), r' ∈ real.relocs →
        (r'.kind = .call26 ∨ r'.kind = .jump26) →
        pl.veneerAt real.id r'.offset = some v →
        (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
          ⌜r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
           pl.veneerAt real.id r0.offset = some v0⌝ -∗
          (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
        (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r'.target r'.addend)) := by
      intro r' hM hK hV
      exact Entails.trans (Entails.trans (sepForall_elim _ r') (sepForall_elim _ v))
        (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hM, hK, hV⟩)) (sepImp_mp _ _)))
    have hIdEq : vecPod4ZeroEmplaceBackCanonAtom.id = canonVecPod4ZeroEmplaceBackId := rfl
    rw [hIdEq, vecPod4DeadRelocPlacement_veneerAt] at hven
    simp only [vecPod4ZeroEmplaceBackCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> dsimp only [] at hven ⊢
    · have hres : (vecPod4DeadRelocPlacement pl canonVecPod4ZeroEmplaceBackId real.id r3 r4).resolveTarget (.sym "_Znwm" false) 0 =
          pl.resolveTarget (.sym "_Znwm" false) 0 := by
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hres]
      exact hElim { offset := 0x6c, kind := .call26, target := .sym "_Znwm" false, addend := 0 }
        (by simp [hEq]) (Or.inl rfl) hven
    · have hres : (vecPod4DeadRelocPlacement pl canonVecPod4ZeroEmplaceBackId real.id r3 r4).resolveTarget (.sym "memcpy" false) 0 =
          pl.resolveTarget (.sym "memcpy" false) 0 := by
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hres]
      exact hElim { offset := 0x8c, kind := .call26, target := .sym "memcpy" false, addend := 0 }
        (by simp [hEq]) (Or.inl rfl) hven
    · have hres : (vecPod4DeadRelocPlacement pl canonVecPod4ZeroEmplaceBackId real.id r3 r4).resolveTarget (.sym "_ZdlPvm" false) 0 =
          pl.resolveTarget (.sym "_ZdlPvm" false) 0 := by
        simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hres]
      exact hElim { offset := 0xa4, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 }
        (by simp [hEq]) (Or.inl rfl) hven
    · have hres : (vecPod4DeadRelocPlacement pl canonVecPod4ZeroEmplaceBackId real.id r3 r4).resolveTarget
          (.sym vecPod4ThrowLengthErrorSym true) 0 = pl.resolveTarget r3.target r3.addend := by
        simp [vecPod4DeadRelocPlacement, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hres]; exact hElim r3 (by simp [hEq]) (Or.inl hK3) (by simpa [hO3] using hven)
    · have hres : (vecPod4DeadRelocPlacement pl canonVecPod4ZeroEmplaceBackId real.id r3 r4).resolveTarget
          (.sym stdThrowBadArrayNewLengthSym true) 0 = pl.resolveTarget r4.target r4.addend := by
        simp [vecPod4DeadRelocPlacement, vecPod4ThrowLengthErrorSym, stdThrowBadArrayNewLengthSym,
          LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hres]; exact hElim r4 (by simp [hEq]) (Or.inl hK4) (by simpa [hO4] using hven)
  · simp [hEq] at hLen

end VerifiedLibraries.Libcxx.Vector

end

namespace VerifiedLibraries.Libcxx.Vector

/-! ## 6. Self-Match Sanity Checks -/

private example : isVecU8EmplaceBackAtom vecU8EmplaceBackCanonAtom = true := by decide

private example :
    isVecU8EmplaceBackAtom
      { vecU8EmplaceBackCanonAtom with
        id := ⟨"other_obj", 11⟩
        relocs := vecU8EmplaceBackCanonAtom.relocs.map
          (AtomSep.ObjLink.remapReloc0 id
            (vecU8SymMap "_ZNSt3__16vectorIhNS_9allocatorIhEEE20__throw_length_errorB9nin220108Ev")) }
      "_ZNSt3__16vectorIhNS_9allocatorIhEEE20__throw_length_errorB9nin220108Ev" = true := by
  decide

private example : isVecU8EmplaceBackEhAtom vecU8EmplaceBackEhCanonAtom = true := by decide

private example :
    isVecU8EmplaceBackEhAtom
      { vecU8EmplaceBackEhCanonAtom with
        id := ⟨"other_obj", 12⟩
        relocs := vecU8EmplaceBackEhCanonAtom.relocs.map
          (AtomSep.ObjLink.remapReloc0 id
            (vecU8SymMap "_ZNSt3__16vectorIhNS_9allocatorIhEEE20__throw_length_errorB9nqe220108Ev")) }
      "_ZNSt3__16vectorIhNS_9allocatorIhEEE20__throw_length_errorB9nqe220108Ev" = true := by
  decide

private example : isVecU8InsertWithSizeAtom vecU8InsertWithSizeCanonAtom = true := by decide

private example : isVecU8InsertWithSizeEhAtom vecU8InsertWithSizeEhCanonAtom = true := by decide

private example : isVecPod16EmplaceBackAtom vecPod16EmplaceBackCanonAtom = true := by decide

private example :
    isVecPod16EmplaceBackAtom
      { vecPod16EmplaceBackCanonAtom with
        id := ⟨"other_obj", 13⟩
        relocs := vecPod16EmplaceBackCanonAtom.relocs.map
          (AtomSep.ObjLink.remapReloc0 id
            (vecPod16EmplaceBackSymMap
              "_ZNSt3__16vectorI6WidgetNS_9allocatorIS0_EEE20__throw_length_errorB9nin220108Ev"
              "_ZSt28__throw_bad_array_new_lengthB9nin220108v")) }
      "_ZNSt3__16vectorI6WidgetNS_9allocatorIS0_EEE20__throw_length_errorB9nin220108Ev"
      "_ZSt28__throw_bad_array_new_lengthB9nin220108v" = true := by
  decide

private example : isVecPod16PushBackAtom vecPod16PushBackCanonAtom = true := by decide

private example :
    isVecPod16PushBackAtom
      { vecPod16PushBackCanonAtom with
        id := ⟨"other_obj", 14⟩
        relocs := vecPod16PushBackCanonAtom.relocs.map
          (AtomSep.ObjLink.remapReloc0 id
            (vecPod16PushBackSymMap
              "_ZZNSt3__16vectorI6WidgetNS_9allocatorIS0_EEE12emplace_backIJRKS0_EEERS0_DpOT_ENKUlvE0_clEv")) }
      "_ZZNSt3__16vectorI6WidgetNS_9allocatorIS0_EEE12emplace_backIJRKS0_EEERS0_DpOT_ENKUlvE0_clEv" = true := by
  decide

private example : isVecPod32EmplaceBackAtom vecPod32EmplaceBackCanonAtom = true := by decide

private example :
    isVecPod32EmplaceBackAtom
      { vecPod32EmplaceBackCanonAtom with
        id := ⟨"other_obj", 15⟩
        relocs := vecPod32EmplaceBackCanonAtom.relocs.map
          (AtomSep.ObjLink.remapReloc0 id
            (vecPod32EmplaceBackSymMap
              "_ZNSt3__16vectorI7Widget32NS_9allocatorIS0_EEE20__throw_length_errorB9nin220108Ev"
              "_ZSt28__throw_bad_array_new_lengthB9nin220108v")) }
      "_ZNSt3__16vectorI7Widget32NS_9allocatorIS0_EEE20__throw_length_errorB9nin220108Ev"
      "_ZSt28__throw_bad_array_new_lengthB9nin220108v" = true := by
  decide

private example :
    isVecPod32PairEmplaceBackSlowAtom vecPod32PairEmplaceBackSlowCanonAtom = true := by decide

private example :
    isVecPod32PairEmplaceBackSlowAtom
      { vecPod32PairEmplaceBackSlowCanonAtom with
        id := ⟨"other_obj", 16⟩
        relocs := vecPod32PairEmplaceBackSlowCanonAtom.relocs.map
          (AtomSep.ObjLink.remapReloc0 id
            (vecPod32PairEmplaceBackSlowSymMap
              "_ZNSt3__16vectorINS_4pairI6WidgetS2_EENS_9allocatorIS3_EEE20__throw_length_errorB9nin220108Ev"
              "_ZSt28__throw_bad_array_new_lengthB9nin220108v")) }
      "_ZNSt3__16vectorINS_4pairI6WidgetS2_EENS_9allocatorIS3_EEE20__throw_length_errorB9nin220108Ev"
      "_ZSt28__throw_bad_array_new_lengthB9nin220108v" = true := by
  decide

private example :
    isVecPod32PairEmplaceBackAtom vecPod32PairEmplaceBackCanonAtom = true := by decide

private example :
    isVecPod32PairEmplaceBackAtom
      { vecPod32PairEmplaceBackCanonAtom with
        id := ⟨"other_obj", 17⟩
        relocs := vecPod32PairEmplaceBackCanonAtom.relocs.map
          (AtomSep.ObjLink.remapReloc0 id
            (vecPod32PairEmplaceBackSymMap
              "_ZZNSt3__16vectorINS_4pairI6WidgetS2_EENS_9allocatorIS3_EEE12emplace_backIJRS2_S6_EEERS3_DpOT_ENKUlvE0_clEv")) }
      "_ZZNSt3__16vectorINS_4pairI6WidgetS2_EENS_9allocatorIS3_EEE12emplace_backIJRS2_S6_EEERS3_DpOT_ENKUlvE0_clEv" = true := by
  decide

private example : isVecPod40EmplaceBackAtom vecPod40EmplaceBackCanonAtom = true := by decide

private example :
    isVecPod40EmplaceBackAtom
      { vecPod40EmplaceBackCanonAtom with
        id := ⟨"other_obj", 18⟩
        relocs := vecPod40EmplaceBackCanonAtom.relocs.map
          (AtomSep.ObjLink.remapReloc0 id
            (vecPod40EmplaceBackSymMap
              "_ZNSt3__16vectorI7Widget40NS_9allocatorIS0_EEE20__throw_length_errorB9nin220108Ev"
              "_ZSt28__throw_bad_array_new_lengthB9nin220108v")) }
      "_ZNSt3__16vectorI7Widget40NS_9allocatorIS0_EEE20__throw_length_errorB9nin220108Ev"
      "_ZSt28__throw_bad_array_new_lengthB9nin220108v" = true := by
  decide

private example : isVecPod40EmplaceBackEhAtom vecPod40EmplaceBackEhCanonAtom = true := by decide

private example :
    isVecPod40EmplaceBackEhAtom
      { vecPod40EmplaceBackEhCanonAtom with
        id := ⟨"other_obj", 19⟩
        relocs := vecPod40EmplaceBackEhCanonAtom.relocs.map
          (AtomSep.ObjLink.remapReloc0 id
            (vecPod40EmplaceBackSymMap
              "_ZNSt3__16vectorI7Widget40NS_9allocatorIS0_EEE20__throw_length_errorB9nqe220108Ev"
              "_ZSt28__throw_bad_array_new_lengthB9nqe220108v")) }
      "_ZNSt3__16vectorI7Widget40NS_9allocatorIS0_EEE20__throw_length_errorB9nqe220108Ev"
      "_ZSt28__throw_bad_array_new_lengthB9nqe220108v" = true := by
  decide

private example :
    isVecPod40EmplaceBackEhLocalThrowAtom
      { vecPod40EmplaceBackEhCanonAtom with
        id := ⟨"other_obj", 20⟩
        relocs := vecPod40EmplaceBackEhCanonAtom.relocs.map
          (vecPod40LocalThrowReloc ⟨"other_obj", 21⟩
            "_ZSt28__throw_bad_array_new_lengthB9nqe220108v") }
      ⟨"other_obj", 21⟩
      "_ZSt28__throw_bad_array_new_lengthB9nqe220108v" = true := by
  decide

private example : isVecPod8EmplaceBackAtom vecPod8EmplaceBackCanonAtom = true := by decide

private example : isVecPod8AssignWithSizeAtom vecPod8AssignWithSizeCanonAtom = true := by decide

private example : isVecPod8ReserveAtom vecPod8ReserveCanonAtom = true := by decide

private example : isVecPod16InsertWithSizeAtom vecPod16InsertWithSizeCanonAtom = true := by decide

private example : isVecPod4EmplaceBackAtom vecPod4EmplaceBackCanonAtom = true := by decide

private example : isVecPod4ZeroEmplaceBackAtom vecPod4ZeroEmplaceBackCanonAtom = true := by decide

private example : isVecPod4EmplaceBackDeadAgnosticAtom vecPod4EmplaceBackCanonAtom = true := by decide

private example : isVecPod4ZeroEmplaceBackDeadAgnosticAtom vecPod4ZeroEmplaceBackCanonAtom = true := by decide

private example :
    isVecPod4EmplaceBackDeadAgnosticAtom
      { vecPod4EmplaceBackCanonAtom with
        id := ⟨"other_obj", 22⟩
        relocs := [
          { offset := 0x70, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
          { offset := 0x94, kind := .call26, target := .sym "memcpy" false, addend := 0 },
          { offset := 0xac, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
          { offset := 0xd0, kind := .call26, target := .atom ⟨"other_obj", 23⟩ 0, addend := 0 },
          { offset := 0xd4, kind := .call26, target := .sym "_ZSt28__throw_bad_array_new_lengthB9nin220108v" true, addend := 0 }
        ] } = true := by
  decide

private example :
    isVecPod4ZeroEmplaceBackDeadAgnosticAtom
      { vecPod4ZeroEmplaceBackCanonAtom with
        id := ⟨"other_obj", 24⟩
        relocs := [
          { offset := 0x6c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
          { offset := 0x8c, kind := .call26, target := .sym "memcpy" false, addend := 0 },
          { offset := 0xa4, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
          { offset := 0xc8, kind := .call26, target := .atom ⟨"other_obj", 25⟩ 0, addend := 0 },
          { offset := 0xcc, kind := .call26, target := .sym "_ZSt28__throw_bad_array_new_lengthB9nin220108v" true, addend := 0 }
        ] } = true := by
  decide

end VerifiedLibraries.Libcxx.Vector
