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
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Hash.HashAtoms

/-!
# Canonical Byte-Matched `CodeAtom` Templates for LLVM 22 `libc++` `<__hash_table>` Insertion & Destruction

Defines the canonical AArch64 `CodeAtom` templates, `by decide` byte/relocation matchers,
`pullPlacement0` placement-transport lemmas, and persistent `LiveVeneersLoaded` bundles for seven
LLVM 22 `libc++` `std::__1::__hash_table` templates:

## Concrete V5-Decompiled Insertion Templates
1. `hashTableEmplaceUniqueSetSvCanonAtom` (`704` B, `176` insns, `6` `.call26` relocs):
   `std::unordered_set<std::string_view>` `__emplace_unique` insertion lambda
   (`+0x30` `__hash_memory`, `+0x84` `_Znwm`, `+0x110` `bcmp`, `+0x16c` `__next_prime`,
   `+0x188` `__do_rehash<true>` [weak], `+0x1dc` `__next_prime` [dead shrink path]).
2. `hashTableNodeInsertMultiCanonAtom` (`296` B, `74` insns, `2` `.call26` relocs):
   `std::__1::__hash_table::__node_insert_multi` (`+0x24` `__hash_memory`,
   `+0x38` `__node_insert_multi_prepare` [weak]).
3. `hashTableNodeInsertMultiPrepareCanonAtom` (`520` B, `130` insns, `4` `.call26` relocs):
   `std::__1::__hash_table::__node_insert_multi_prepare` (`+0x98` `__next_prime`,
   `+0xb4` `__do_rehash<false>` [weak], `+0x108` `__next_prime` [dead shrink path],
   `+0x1d0` `bcmp`).

## Immediate-Parametric Destructor & `__deallocate_node_list` Templates
4. `hashTableDtorPodCanonAtom (nodeSize : Nat)` (`88` B, `22` insns, `2` relocs):
   POD `std::__1::__hash_table::~__hash_table()` (`+0x1c` `mov w1, #nodeSize`,
   `+0x20` `.call26 _ZdlPvm`, `+0x48` `.jump26 _ZdlPvm`).
5. `hashTableDtorElemCanonAtom (dtorOff nodeSize : Nat) (dtorWeak : Bool := false)`
   (`112` B, `28` insns, `3` relocs): non-trivial element `std::__1::__hash_table::~__hash_table()`
   (`+0x20` `ldr x21, [x0], #dtorOff`, `+0x24` `.call26 <elemDtor>`, `+0x2c` `mov w1, #nodeSize`,
   `+0x30` `.call26 _ZdlPvm`, `+0x5c` `.jump26 _ZdlPvm`).
6. `hashTableDeallocNodeListPodCanonAtom (nodeSize : Nat)` (`52` B, `13` insns, `1` reloc):
   POD `std::__1::__hash_table::__deallocate_node_list` (`+0x18` `mov w1, #nodeSize`,
   `+0x1c` `.call26 _ZdlPvm`).
7. `hashTableDeallocNodeListElemCanonAtom (dtorOff nodeSize : Nat) (dtorWeak : Bool := false)`
   (`64` B, `16` insns, `2` relocs): non-trivial element
   `std::__1::__hash_table::__deallocate_node_list` (`+0x18` `ldr x20, [x0], #dtorOff`,
   `+0x1c` `.call26 <elemDtor>`, `+0x24` `mov w1, #nodeSize`, `+0x28` `.call26 _ZdlPvm`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace VerifiedLibraries.Libcxx.Hash

open Arm64 AtomSep AtomSep.ObjLink AtomSep.ABI.V2

/-! ## 1. Canonical Atom IDs & Default Mangled Symbol Names -/

/-- Canonical `AtomId` for `std::unordered_set<std::string_view>` `__emplace_unique` lambda. -/
@[expose] def canonHashTableEmplaceUniqueSetSvId : AtomId := AtomId.mk "libcxx_hash_canon" 11

/-- Canonical `AtomId` for `std::__1::__hash_table::__node_insert_multi`. -/
@[expose] def canonHashTableNodeInsertMultiId : AtomId := AtomId.mk "libcxx_hash_canon" 12

/-- Canonical `AtomId` for `std::__1::__hash_table::__node_insert_multi_prepare`. -/
@[expose] def canonHashTableNodeInsertMultiPrepareId : AtomId := AtomId.mk "libcxx_hash_canon" 13

/-- Canonical `AtomId` for immediate-parametric POD `std::__1::__hash_table::~__hash_table()`. -/
@[expose] def canonHashTableDtorPodId : AtomId := AtomId.mk "libcxx_hash_canon" 14

/-- Canonical `AtomId` for immediate-parametric non-trivial `std::__1::__hash_table::~__hash_table()`. -/
@[expose] def canonHashTableDtorElemId : AtomId := AtomId.mk "libcxx_hash_canon" 15

/-- Canonical `AtomId` for immediate-parametric POD `std::__1::__hash_table::__deallocate_node_list`. -/
@[expose] def canonHashTableDeallocNodeListPodId : AtomId := AtomId.mk "libcxx_hash_canon" 16

/-- Canonical `AtomId` for immediate-parametric non-trivial `std::__1::__hash_table::__deallocate_node_list`. -/
@[expose] def canonHashTableDeallocNodeListElemId : AtomId := AtomId.mk "libcxx_hash_canon" 17

/-- Canonical mangled symbol name for `std::__1::__hash_table::__do_rehash<true>(size_t)`. -/
@[expose] def stdHashTableDoRehashUniqueSym : String :=
  "_ZNSt3__112__hash_tableINS_17basic_string_viewIcNS_11char_traitsIcEEEENS_4hashIS4_EENS_8equal_toIS4_EENS_9allocatorIS4_EEE11__do_rehashILb1EEEvm"

/-- Canonical mangled symbol name for `std::__1::__hash_table::__do_rehash<false>(size_t)`. -/
@[expose] def stdHashTableDoRehashMultiSym : String :=
  "_ZNSt3__112__hash_tableINS_17basic_string_viewIcNS_11char_traitsIcEEEENS_4hashIS4_EENS_8equal_toIS4_EENS_9allocatorIS4_EEE11__do_rehashILb0EEEvm"

/-- Canonical mangled symbol name for `std::__1::__hash_table::__node_insert_multi_prepare`. -/
@[expose] def stdHashTableNodeInsertMultiPrepareSym : String :=
  "_ZNSt3__112__hash_tableINS_17basic_string_viewIcNS_11char_traitsIcEEEENS_4hashIS4_EENS_8equal_toIS4_EENS_9allocatorIS4_EEE27__node_insert_multi_prepareEmRS4_"

/-- Canonical placeholder symbol name for the element destructor called from non-trivial
    `__hash_table::~__hash_table()` and `__hash_table::__deallocate_node_list`. -/
@[expose] def stdHashTableElemDtorSym : String :=
  "__libcxx_hash_table_elem_dtor"

/-! ## 2. Concrete V5-Decompiled Insertion `CodeAtom` Templates -/

/-- Canonical `CodeAtom` (`704` B, `176` insns, `6` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `std::unordered_set<std::string_view>` `__emplace_unique` insertion lambda. -/
@[expose] def hashTableEmplaceUniqueSetSvCanonAtom : CodeAtom := {
  id := canonHashTableEmplaceUniqueSetSvId,
  debugName := ".text._ZZNSt3__112__hash_tableI11string_viewE16__emplace_uniqueEv",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xba#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x03#8, 0xa9#8, 0x37#8, 0x60#8, 0x40#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x05#8, 0xa9#8,
    0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x13#8, 0x00#8, 0x40#8, 0xf9#8, 0xfb#8, 0x0b#8, 0x00#8, 0xf9#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0xfa#8, 0x67#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x04#8, 0xa9#8, 0xf6#8, 0x03#8, 0x02#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x79#8, 0x06#8, 0x40#8, 0xf9#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x59#8, 0x01#8, 0x00#8, 0xb4#8,
    0x3b#8, 0x07#8, 0x00#8, 0xd1#8, 0x3f#8, 0x03#8, 0x1b#8, 0xea#8, 0x00#8, 0x01#8, 0x00#8, 0x54#8, 0xbf#8, 0x02#8, 0x19#8, 0xeb#8,
    0xfa#8, 0x03#8, 0x15#8, 0xaa#8, 0xc3#8, 0x00#8, 0x00#8, 0x54#8, 0xa8#8, 0x0a#8, 0xd9#8, 0x9a#8, 0x1a#8, 0xd5#8, 0x19#8, 0x9b#8,
    0x03#8, 0x00#8, 0x00#8, 0x14#8, 0x07#8, 0x00#8, 0x00#8, 0x14#8, 0x7a#8, 0x03#8, 0x15#8, 0x8a#8, 0x68#8, 0x02#8, 0x40#8, 0xf9#8,
    0x08#8, 0x79#8, 0x7a#8, 0xf8#8, 0x68#8, 0x00#8, 0x00#8, 0xb4#8, 0x14#8, 0x01#8, 0x40#8, 0xf9#8, 0x94#8, 0x03#8, 0x00#8, 0xb5#8,
    0x00#8, 0x04#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc0#8, 0x02#8, 0xc0#8, 0x3d#8, 0x15#8, 0x04#8, 0x00#8, 0xf9#8,
    0x22#8, 0x03#8, 0x23#8, 0x9e#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x1f#8, 0x00#8, 0x00#8, 0xf9#8, 0x00#8, 0x04#8, 0x80#8, 0x3d#8,
    0x68#8, 0x0e#8, 0x40#8, 0xf9#8, 0x60#8, 0x22#8, 0x40#8, 0xbd#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x02#8, 0x08#8, 0x22#8, 0x1e#8,
    0x01#8, 0x01#8, 0x23#8, 0x9e#8, 0x40#8, 0x20#8, 0x21#8, 0x1e#8, 0x45#8, 0x0b#8, 0x00#8, 0x54#8, 0x28#8, 0xfb#8, 0x7f#8, 0xd3#8,
    0x3f#8, 0x0f#8, 0x00#8, 0xf1#8, 0xa3#8, 0x03#8, 0x00#8, 0x54#8, 0x29#8, 0x07#8, 0x00#8, 0xd1#8, 0x3f#8, 0x03#8, 0x09#8, 0xea#8,
    0xe9#8, 0x07#8, 0x9f#8, 0x1a#8, 0x1a#8, 0x00#8, 0x00#8, 0x14#8, 0x08#8, 0x01#8, 0x1b#8, 0x8a#8, 0x1f#8, 0x01#8, 0x1a#8, 0xeb#8,
    0x01#8, 0xfd#8, 0xff#8, 0x54#8, 0x94#8, 0x02#8, 0x40#8, 0xf9#8, 0xd4#8, 0xfc#8, 0xff#8, 0xb4#8, 0x88#8, 0x06#8, 0x40#8, 0xf9#8,
    0x1f#8, 0x01#8, 0x15#8, 0xeb#8, 0x41#8, 0x01#8, 0x00#8, 0x54#8, 0x88#8, 0x0e#8, 0x40#8, 0xf9#8, 0x1f#8, 0x01#8, 0x18#8, 0xeb#8,
    0x21#8, 0xff#8, 0xff#8, 0x54#8, 0x80#8, 0x0a#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0xe2#8, 0x03#8, 0x18#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x80#8, 0xfe#8, 0xff#8, 0x35#8, 0x68#8, 0x00#8, 0x00#8, 0x14#8, 0x3f#8, 0x03#8, 0x1b#8, 0xea#8,
    0xc0#8, 0xfd#8, 0xff#8, 0x54#8, 0x1f#8, 0x01#8, 0x19#8, 0xeb#8, 0xa3#8, 0xfd#8, 0xff#8, 0x54#8, 0x09#8, 0x09#8, 0xd9#8, 0x9a#8,
    0x28#8, 0xa1#8, 0x19#8, 0x9b#8, 0xea#8, 0xff#8, 0xff#8, 0x17#8, 0x29#8, 0x00#8, 0x80#8, 0x52#8, 0x20#8, 0x18#8, 0x20#8, 0x1e#8,
    0x28#8, 0x01#8, 0x08#8, 0xaa#8, 0x0a#8, 0x00#8, 0x29#8, 0x9e#8, 0x1f#8, 0x01#8, 0x0a#8, 0xeb#8, 0x16#8, 0x81#8, 0x8a#8, 0x9a#8,
    0xc8#8, 0x06#8, 0x00#8, 0xf1#8, 0x61#8, 0x00#8, 0x00#8, 0x54#8, 0x56#8, 0x00#8, 0x80#8, 0x52#8, 0x07#8, 0x00#8, 0x00#8, 0x14#8,
    0xdf#8, 0x02#8, 0x08#8, 0xea#8, 0xa0#8, 0x00#8, 0x00#8, 0x54#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x79#8, 0x06#8, 0x40#8, 0xf9#8, 0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0xdf#8, 0x02#8, 0x19#8, 0xeb#8, 0xa9#8, 0x00#8, 0x00#8, 0x54#8,
    0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x19#8, 0x00#8, 0x00#8, 0x14#8,
    0x02#8, 0x03#8, 0x00#8, 0x54#8, 0x68#8, 0x0e#8, 0x40#8, 0xf9#8, 0x61#8, 0x22#8, 0x40#8, 0xbd#8, 0x3f#8, 0x0f#8, 0x00#8, 0xf1#8,
    0x00#8, 0x01#8, 0x23#8, 0x9e#8, 0x00#8, 0x18#8, 0x21#8, 0x1e#8, 0x00#8, 0x00#8, 0x29#8, 0x9e#8, 0x83#8, 0x01#8, 0x00#8, 0x54#8,
    0x28#8, 0x07#8, 0x00#8, 0xd1#8, 0x28#8, 0x03#8, 0x08#8, 0x8a#8, 0x28#8, 0x01#8, 0x00#8, 0xb5#8, 0x08#8, 0x04#8, 0x00#8, 0xd1#8,
    0x29#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x08#8, 0x00#8, 0xf1#8, 0x08#8, 0x11#8, 0xc0#8, 0xda#8, 0xe8#8, 0x03#8, 0x08#8, 0xcb#8,
    0x28#8, 0x21#8, 0xc8#8, 0x9a#8, 0x00#8, 0x30#8, 0x88#8, 0x9a#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xdf#8, 0x02#8, 0x00#8, 0xeb#8, 0xd6#8, 0x82#8, 0x80#8, 0x9a#8, 0xdf#8, 0x02#8, 0x19#8, 0xeb#8, 0xa3#8, 0xfc#8, 0xff#8, 0x54#8,
    0x79#8, 0x06#8, 0x40#8, 0xf9#8, 0x28#8, 0x07#8, 0x00#8, 0xd1#8, 0x3f#8, 0x03#8, 0x08#8, 0xea#8, 0xa0#8, 0x00#8, 0x00#8, 0x54#8,
    0xbf#8, 0x02#8, 0x19#8, 0xeb#8, 0xa2#8, 0x00#8, 0x00#8, 0x54#8, 0xfa#8, 0x03#8, 0x15#8, 0xaa#8, 0x05#8, 0x00#8, 0x00#8, 0x14#8,
    0x1a#8, 0x01#8, 0x15#8, 0x8a#8, 0x03#8, 0x00#8, 0x00#8, 0x14#8, 0xa8#8, 0x0a#8, 0xd9#8, 0x9a#8, 0x1a#8, 0xd5#8, 0x19#8, 0x9b#8,
    0x68#8, 0x02#8, 0x40#8, 0xf9#8, 0x09#8, 0x79#8, 0x7a#8, 0xf8#8, 0x09#8, 0x02#8, 0x00#8, 0xb4#8, 0x28#8, 0x01#8, 0x40#8, 0xf9#8,
    0x88#8, 0x02#8, 0x00#8, 0xf9#8, 0x34#8, 0x01#8, 0x00#8, 0xf9#8, 0x68#8, 0x0e#8, 0x40#8, 0xf9#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8,
    0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x68#8, 0x0e#8, 0x00#8, 0xf9#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xf4#8, 0x4f#8, 0x45#8, 0xa9#8,
    0xf6#8, 0x57#8, 0x44#8, 0xa9#8, 0xfb#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x42#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc6#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xe9#8, 0x03#8, 0x13#8, 0xaa#8, 0x2a#8, 0x0d#8, 0x41#8, 0xf8#8,
    0x8a#8, 0x02#8, 0x00#8, 0xf9#8, 0x34#8, 0x01#8, 0x00#8, 0xf9#8, 0x09#8, 0x79#8, 0x3a#8, 0xf8#8, 0x89#8, 0x02#8, 0x40#8, 0xf9#8,
    0xc9#8, 0xfd#8, 0xff#8, 0xb4#8, 0x2a#8, 0x07#8, 0x00#8, 0xd1#8, 0x29#8, 0x05#8, 0x40#8, 0xf9#8, 0x3f#8, 0x03#8, 0x0a#8, 0xea#8,
    0xe0#8, 0x00#8, 0x00#8, 0x54#8, 0x3f#8, 0x01#8, 0x19#8, 0xeb#8, 0x63#8, 0x00#8, 0x00#8, 0x54#8, 0x2a#8, 0x09#8, 0xd9#8, 0x9a#8,
    0x49#8, 0xa5#8, 0x19#8, 0x9b#8, 0x14#8, 0x79#8, 0x29#8, 0xf8#8, 0xe4#8, 0xff#8, 0xff#8, 0x17#8, 0x29#8, 0x01#8, 0x0a#8, 0x8a#8,
    0x14#8, 0x79#8, 0x29#8, 0xf8#8, 0xe1#8, 0xff#8, 0xff#8, 0x17#8, 0xe1#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe3#8, 0xff#8, 0xff#8, 0x17#8
  ],
  relocs := [
    { offset := 0x30, kind := .call26, target := .sym "_ZNSt3__113__hash_memoryEPKvm" false, addend := 0 },
    { offset := 0x84, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x110, kind := .call26, target := .sym "bcmp" false, addend := 0 },
    { offset := 0x16c, kind := .call26, target := .sym "_ZNSt3__112__next_primeEm" false, addend := 0 },
    { offset := 0x188, kind := .call26, target := .sym "_ZNSt3__112__hash_tableINS_17basic_string_viewIcNS_11char_traitsIcEEEENS_4hashIS4_EENS_8equal_toIS4_EENS_9allocatorIS4_EEE11__do_rehashILb1EEEvm" true, addend := 0 },
    { offset := 0x1dc, kind := .call26, target := .sym "_ZNSt3__112__next_primeEm" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`296` B, `74` insns, `2` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `std::__1::__hash_table::__node_insert_multi`. -/
@[expose] def hashTableNodeInsertMultiCanonAtom : CodeAtom := {
  id := canonHashTableNodeInsertMultiId,
  debugName := ".text._ZNSt3__112__hash_tableI11string_viewE19__node_insert_multiEPv",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbd#8, 0xa9#8, 0xf5#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf5#8, 0x03#8, 0x01#8, 0xaa#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0xa8#8, 0x06#8, 0xc1#8, 0xa9#8,
    0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0xa0#8, 0x82#8, 0x1f#8, 0xf8#8,
    0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0x06#8, 0x40#8, 0xf9#8,
    0xa9#8, 0x82#8, 0x5f#8, 0xf8#8, 0x0a#8, 0x05#8, 0x00#8, 0xd1#8, 0x1f#8, 0x01#8, 0x0a#8, 0xea#8, 0xa0#8, 0x02#8, 0x00#8, 0x54#8,
    0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0x63#8, 0x00#8, 0x00#8, 0x54#8, 0x2b#8, 0x09#8, 0xc8#8, 0x9a#8, 0x69#8, 0xa5#8, 0x08#8, 0x9b#8,
    0x40#8, 0x02#8, 0x00#8, 0xb4#8, 0x0b#8, 0x00#8, 0x40#8, 0xf9#8, 0x6b#8, 0x02#8, 0x00#8, 0xf9#8, 0x13#8, 0x00#8, 0x00#8, 0xf9#8,
    0x6b#8, 0x02#8, 0x40#8, 0xf9#8, 0xab#8, 0x04#8, 0x00#8, 0xb4#8, 0x6b#8, 0x05#8, 0x40#8, 0xf9#8, 0x1f#8, 0x01#8, 0x0a#8, 0xea#8,
    0x40#8, 0x03#8, 0x00#8, 0x54#8, 0x7f#8, 0x01#8, 0x08#8, 0xeb#8, 0x63#8, 0x00#8, 0x00#8, 0x54#8, 0x6a#8, 0x09#8, 0xc8#8, 0x9a#8,
    0x4b#8, 0xad#8, 0x08#8, 0x9b#8, 0x7f#8, 0x01#8, 0x09#8, 0xeb#8, 0xe1#8, 0x02#8, 0x00#8, 0x54#8, 0x1b#8, 0x00#8, 0x00#8, 0x14#8,
    0x49#8, 0x01#8, 0x09#8, 0x8a#8, 0x00#8, 0xfe#8, 0xff#8, 0xb5#8, 0xec#8, 0x03#8, 0x14#8, 0xaa#8, 0x8b#8, 0x02#8, 0x40#8, 0xf9#8,
    0x8d#8, 0x0d#8, 0x41#8, 0xf8#8, 0x6d#8, 0x02#8, 0x00#8, 0xf9#8, 0x93#8, 0x01#8, 0x00#8, 0xf9#8, 0x6c#8, 0x79#8, 0x29#8, 0xf8#8,
    0x69#8, 0x02#8, 0x40#8, 0xf9#8, 0x29#8, 0x02#8, 0x00#8, 0xb4#8, 0x29#8, 0x05#8, 0x40#8, 0xf9#8, 0x1f#8, 0x01#8, 0x0a#8, 0xea#8,
    0x80#8, 0x01#8, 0x00#8, 0x54#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0x63#8, 0x01#8, 0x00#8, 0x54#8, 0x2a#8, 0x09#8, 0xc8#8, 0x9a#8,
    0x49#8, 0xa5#8, 0x08#8, 0x9b#8, 0x08#8, 0x00#8, 0x00#8, 0x14#8, 0x6b#8, 0x01#8, 0x0a#8, 0x8a#8, 0x7f#8, 0x01#8, 0x09#8, 0xeb#8,
    0xc0#8, 0x00#8, 0x00#8, 0x54#8, 0x88#8, 0x02#8, 0x40#8, 0xf9#8, 0x13#8, 0x79#8, 0x2b#8, 0xf8#8, 0x03#8, 0x00#8, 0x00#8, 0x14#8,
    0x29#8, 0x01#8, 0x0a#8, 0x8a#8, 0x73#8, 0x79#8, 0x29#8, 0xf8#8, 0x88#8, 0x0e#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8,
    0xf5#8, 0x0b#8, 0x40#8, 0xf9#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x88#8, 0x0e#8, 0x00#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x42#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc3#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
    { offset := 0x24, kind := .call26, target := .sym "_ZNSt3__113__hash_memoryEPKvm" false, addend := 0 },
    { offset := 0x38, kind := .call26, target := .sym "_ZNSt3__112__hash_tableINS_17basic_string_viewIcNS_11char_traitsIcEEEENS_4hashIS4_EENS_8equal_toIS4_EENS_9allocatorIS4_EEE27__node_insert_multi_prepareEmRS4_" true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`520` B, `130` insns, `4` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `std::__1::__hash_table::__node_insert_multi_prepare`. -/
@[expose] def hashTableNodeInsertMultiPrepareCanonAtom : CodeAtom := {
  id := canonHashTableNodeInsertMultiPrepareId,
  debugName := ".text._ZNSt3__112__hash_tableI11string_viewE27__node_insert_multi_prepareEmRS0_",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xba#8, 0xa9#8, 0x08#8, 0x0c#8, 0x40#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x03#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
    0x17#8, 0x04#8, 0x40#8, 0xf9#8, 0x01#8, 0x20#8, 0x40#8, 0xbd#8, 0xf6#8, 0x57#8, 0x04#8, 0xa9#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x05#8, 0xa9#8, 0xf4#8, 0x03#8, 0x02#8, 0xaa#8, 0x00#8, 0x01#8, 0x23#8, 0x9e#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8,
    0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xfb#8, 0x0b#8, 0x00#8, 0xf9#8, 0xfa#8, 0x67#8, 0x02#8, 0xa9#8, 0xb7#8, 0x00#8, 0x00#8, 0xb4#8,
    0xe2#8, 0x02#8, 0x23#8, 0x9e#8, 0x22#8, 0x08#8, 0x22#8, 0x1e#8, 0x40#8, 0x20#8, 0x20#8, 0x1e#8, 0xa5#8, 0x06#8, 0x00#8, 0x54#8,
    0x00#8, 0x18#8, 0x21#8, 0x1e#8, 0xe8#8, 0x06#8, 0x00#8, 0xd1#8, 0xe9#8, 0xfa#8, 0x7f#8, 0xd3#8, 0xff#8, 0x02#8, 0x08#8, 0xea#8,
    0xea#8, 0x07#8, 0x9f#8, 0x1a#8, 0xff#8, 0x0e#8, 0x00#8, 0xf1#8, 0x4a#8, 0x25#8, 0x9f#8, 0x9a#8, 0x49#8, 0x01#8, 0x09#8, 0xaa#8,
    0x08#8, 0x00#8, 0x29#8, 0x9e#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0x36#8, 0x81#8, 0x88#8, 0x9a#8, 0xc8#8, 0x06#8, 0x00#8, 0xf1#8,
    0x61#8, 0x00#8, 0x00#8, 0x54#8, 0x56#8, 0x00#8, 0x80#8, 0x52#8, 0x07#8, 0x00#8, 0x00#8, 0x14#8, 0xdf#8, 0x02#8, 0x08#8, 0xea#8,
    0xa0#8, 0x00#8, 0x00#8, 0x54#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb7#8, 0x06#8, 0x40#8, 0xf9#8,
    0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0xdf#8, 0x02#8, 0x17#8, 0xeb#8, 0xa9#8, 0x00#8, 0x00#8, 0x54#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x19#8, 0x00#8, 0x00#8, 0x14#8, 0x02#8, 0x03#8, 0x00#8, 0x54#8,
    0xa8#8, 0x0e#8, 0x40#8, 0xf9#8, 0xa1#8, 0x22#8, 0x40#8, 0xbd#8, 0xff#8, 0x0e#8, 0x00#8, 0xf1#8, 0x00#8, 0x01#8, 0x23#8, 0x9e#8,
    0x00#8, 0x18#8, 0x21#8, 0x1e#8, 0x00#8, 0x00#8, 0x29#8, 0x9e#8, 0x83#8, 0x01#8, 0x00#8, 0x54#8, 0xe8#8, 0x06#8, 0x00#8, 0xd1#8,
    0xe8#8, 0x02#8, 0x08#8, 0x8a#8, 0x28#8, 0x01#8, 0x00#8, 0xb5#8, 0x08#8, 0x04#8, 0x00#8, 0xd1#8, 0x29#8, 0x00#8, 0x80#8, 0x52#8,
    0x1f#8, 0x08#8, 0x00#8, 0xf1#8, 0x08#8, 0x11#8, 0xc0#8, 0xda#8, 0xe8#8, 0x03#8, 0x08#8, 0xcb#8, 0x28#8, 0x21#8, 0xc8#8, 0x9a#8,
    0x00#8, 0x30#8, 0x88#8, 0x9a#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xdf#8, 0x02#8, 0x00#8, 0xeb#8,
    0xd6#8, 0x82#8, 0x80#8, 0x9a#8, 0xdf#8, 0x02#8, 0x17#8, 0xeb#8, 0xa3#8, 0xfc#8, 0xff#8, 0x54#8, 0xb7#8, 0x06#8, 0x40#8, 0xf9#8,
    0xf8#8, 0x06#8, 0x00#8, 0xd1#8, 0xff#8, 0x02#8, 0x18#8, 0xea#8, 0xe0#8, 0x00#8, 0x00#8, 0x54#8, 0x7f#8, 0x02#8, 0x17#8, 0xeb#8,
    0xf9#8, 0x03#8, 0x13#8, 0xaa#8, 0xa3#8, 0x00#8, 0x00#8, 0x54#8, 0x68#8, 0x0a#8, 0xd7#8, 0x9a#8, 0x19#8, 0xcd#8, 0x17#8, 0x9b#8,
    0x02#8, 0x00#8, 0x00#8, 0x14#8, 0x19#8, 0x03#8, 0x13#8, 0x8a#8, 0xa8#8, 0x02#8, 0x40#8, 0xf9#8, 0x1a#8, 0x79#8, 0x79#8, 0xf8#8,
    0xba#8, 0x04#8, 0x00#8, 0xb4#8, 0x96#8, 0x56#8, 0x40#8, 0xa9#8, 0xfb#8, 0x03#8, 0x1f#8, 0x2a#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8,
    0x69#8, 0x03#8, 0x08#8, 0x0a#8, 0x1b#8, 0x01#8, 0x1b#8, 0x2a#8, 0x09#8, 0x04#8, 0x00#8, 0x37#8, 0xf4#8, 0x03#8, 0x1a#8, 0xaa#8,
    0x5a#8, 0x03#8, 0x40#8, 0xf9#8, 0xba#8, 0x03#8, 0x00#8, 0xb4#8, 0x48#8, 0x07#8, 0x40#8, 0xf9#8, 0xff#8, 0x02#8, 0x18#8, 0xea#8,
    0xe0#8, 0x00#8, 0x00#8, 0x54#8, 0x1f#8, 0x01#8, 0x17#8, 0xeb#8, 0xe9#8, 0x03#8, 0x08#8, 0xaa#8, 0xa3#8, 0x00#8, 0x00#8, 0x54#8,
    0x09#8, 0x09#8, 0xd7#8, 0x9a#8, 0x29#8, 0xa1#8, 0x17#8, 0x9b#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8, 0x09#8, 0x01#8, 0x18#8, 0x8a#8,
    0x3f#8, 0x01#8, 0x19#8, 0xeb#8, 0x21#8, 0x02#8, 0x00#8, 0x54#8, 0x1f#8, 0x01#8, 0x13#8, 0xeb#8, 0xe8#8, 0x03#8, 0x1b#8, 0x2a#8,
    0x81#8, 0xfd#8, 0xff#8, 0x54#8, 0x48#8, 0x0f#8, 0x40#8, 0xf9#8, 0x1f#8, 0x01#8, 0x15#8, 0xeb#8, 0xe8#8, 0x03#8, 0x1b#8, 0x2a#8,
    0x01#8, 0xfd#8, 0xff#8, 0x54#8, 0x40#8, 0x0b#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x1f#8, 0x00#8, 0x00#8, 0x71#8, 0xe8#8, 0x17#8, 0x9f#8, 0x1a#8, 0x68#8, 0x03#8, 0x08#8, 0x4a#8,
    0xe0#8, 0xff#8, 0xff#8, 0x17#8, 0xf4#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xf4#8, 0x4f#8, 0x45#8, 0xa9#8,
    0xf6#8, 0x57#8, 0x44#8, 0xa9#8, 0xfb#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x42#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc6#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
    { offset := 0x98, kind := .call26, target := .sym "_ZNSt3__112__next_primeEm" false, addend := 0 },
    { offset := 0xb4, kind := .call26, target := .sym "_ZNSt3__112__hash_tableINS_17basic_string_viewIcNS_11char_traitsIcEEEENS_4hashIS4_EENS_8equal_toIS4_EENS_9allocatorIS4_EEE11__do_rehashILb0EEEvm" true, addend := 0 },
    { offset := 0x108, kind := .call26, target := .sym "_ZNSt3__112__next_primeEm" false, addend := 0 },
    { offset := 0x1d0, kind := .call26, target := .sym "bcmp" false, addend := 0 }
  ]
}

/-! ## 3. Immediate-Parametric Destructor & `__deallocate_node_list` Templates -/

/-- AArch64 `MOVZ W1, #imm16` (`mov w1, #nodeSize`) instruction word for `imm16 = nodeSize &&& 0xFFFF`. -/
@[expose] def hashTableMovW1Word (nodeSize : Nat) : BitVec 32 :=
  0x52800001#32 ||| (BitVec.ofNat 32 (nodeSize &&& 0xFFFF) <<< 5)

/-- AArch64 post-index `LDR X21, [X0], #imm9` (`ldr x21, [x0], #dtorOff`) instruction word
    for `imm9 = dtorOff &&& 0x1FF`. -/
@[expose] def hashTableLdrX21PostWord (dtorOff : Nat) : BitVec 32 :=
  0xf8400415#32 ||| (BitVec.ofNat 32 (dtorOff &&& 0x1FF) <<< 12)

/-- AArch64 post-index `LDR X20, [X0], #imm9` (`ldr x20, [x0], #dtorOff`) instruction word
    for `imm9 = dtorOff &&& 0x1FF`. -/
@[expose] def hashTableLdrX20PostWord (dtorOff : Nat) : BitVec 32 :=
  0xf8400414#32 ||| (BitVec.ofNat 32 (dtorOff &&& 0x1FF) <<< 12)

/-- Fixed 28-byte (`0x00..0x1b`) prefix of LLVM 22 `libc++` POD `__hash_table::~__hash_table()`. -/
@[expose] def hashTableDtorPodPrefixBytes : List (BitVec 8) := [
  0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x01#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x08#8, 0x40#8, 0xf9#8,
  0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xc0#8, 0x00#8, 0x00#8, 0xb4#8, 0x14#8, 0x00#8, 0x40#8, 0xf9#8
]

/-- Fixed 56-byte (`0x20..0x57`) suffix of LLVM 22 `libc++` POD `__hash_table::~__hash_table()`. -/
@[expose] def hashTableDtorPodSuffixBytes : List (BitVec 8) := [
  0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x94#8, 0xff#8, 0xff#8, 0xb5#8, 0x60#8, 0x02#8, 0x40#8, 0xf9#8,
  0x7f#8, 0x02#8, 0x00#8, 0xf9#8, 0xc0#8, 0x00#8, 0x00#8, 0xb4#8, 0x68#8, 0x06#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x41#8, 0xa9#8,
  0x01#8, 0xf1#8, 0x7d#8, 0xd3#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8, 0xf4#8, 0x4f#8, 0x41#8, 0xa9#8,
  0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
]

/-- Canonical immediate-parametric `CodeAtom` (`88` B, `22` insns, `2` non-GOT `.sym` relocs)
    for LLVM 22 `libc++` POD `std::__1::__hash_table::~__hash_table()` freeing nodes of size
    `nodeSize` (`+0x1c`: `mov w1, #nodeSize`, `+0x20`: `.call26 _ZdlPvm`, `+0x48`: `.jump26 _ZdlPvm`). -/
@[expose] def hashTableDtorPodCanonAtom (nodeSize : Nat) : CodeAtom := {
  id := canonHashTableDtorPodId,
  debugName := ".text._ZNSt3__112__hash_tableIPodED2Ev",
  align := 4,
  bytes :=
    hashTableDtorPodPrefixBytes ++
    Arm64.leBytes32 (hashTableMovW1Word nodeSize) ++
    hashTableDtorPodSuffixBytes,
  relocs := [
    { offset := 0x20, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x48, kind := .jump26, target := .sym "_ZdlPvm" false, addend := 0 }
  ]
}

/-- Fixed 32-byte (`0x00..0x1f`) prefix of non-trivial `__hash_table::~__hash_table()`. -/
@[expose] def hashTableDtorElemPrefixBytes : List (BitVec 8) := [
  0xfd#8, 0x7b#8, 0xbd#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0x14#8, 0x08#8, 0x40#8, 0xf9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8,
  0xf5#8, 0x0b#8, 0x00#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x34#8, 0x01#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8
]

/-- Fixed 8-byte (`0x24..0x2b`) middle of non-trivial `__hash_table::~__hash_table()`. -/
@[expose] def hashTableDtorElemMidBytes : List (BitVec 8) := [
  0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8
]

/-- Fixed 64-byte (`0x30..0x6f`) suffix of non-trivial `__hash_table::~__hash_table()`. -/
@[expose] def hashTableDtorElemSuffixBytes : List (BitVec 8) := [
  0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf4#8, 0x03#8, 0x15#8, 0xaa#8, 0x35#8, 0xff#8, 0xff#8, 0xb5#8, 0x60#8, 0x02#8, 0x40#8, 0xf9#8,
  0x7f#8, 0x02#8, 0x00#8, 0xf9#8, 0xe0#8, 0x00#8, 0x00#8, 0xb4#8, 0x68#8, 0x06#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x42#8, 0xa9#8,
  0xf5#8, 0x0b#8, 0x40#8, 0xf9#8, 0x01#8, 0xf1#8, 0x7d#8, 0xd3#8, 0xfd#8, 0x7b#8, 0xc3#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8,
  0xf4#8, 0x4f#8, 0x42#8, 0xa9#8, 0xf5#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc3#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
]

/-- Canonical immediate-parametric `CodeAtom` (`112` B, `28` insns, `3` non-GOT `.sym` relocs)
    for LLVM 22 `libc++` non-trivial `std::__1::__hash_table::~__hash_table()` calling the element
    destructor at node offset `dtorOff` and freeing nodes of size `nodeSize`
    (`+0x20`: `ldr x21, [x0], #dtorOff`, `+0x24`: `.call26 stdHashTableElemDtorSym`,
    `+0x2c`: `mov w1, #nodeSize`, `+0x30`: `.call26 _ZdlPvm`, `+0x5c`: `.jump26 _ZdlPvm`). -/
@[expose] def hashTableDtorElemCanonAtom (dtorOff nodeSize : Nat)
    (dtorWeak : Bool := false) : CodeAtom := {
  id := canonHashTableDtorElemId,
  debugName := ".text._ZNSt3__112__hash_tableIElemED2Ev",
  align := 4,
  bytes :=
    hashTableDtorElemPrefixBytes ++
    Arm64.leBytes32 (hashTableLdrX21PostWord dtorOff) ++
    hashTableDtorElemMidBytes ++
    Arm64.leBytes32 (hashTableMovW1Word nodeSize) ++
    hashTableDtorElemSuffixBytes,
  relocs := [
    { offset := 0x24, kind := .call26, target := .sym stdHashTableElemDtorSym dtorWeak, addend := 0 },
    { offset := 0x30, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x5c, kind := .jump26, target := .sym "_ZdlPvm" false, addend := 0 }
  ]
}

/-- Fixed 24-byte (`0x00..0x17`) prefix of POD `__hash_table::__deallocate_node_list`. -/
@[expose] def hashTableDeallocNodeListPodPrefixBytes : List (BitVec 8) := [
  0x81#8, 0x01#8, 0x00#8, 0xb4#8, 0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xf3#8, 0x0b#8, 0x00#8, 0xf9#8,
  0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x13#8, 0x00#8, 0x40#8, 0xf9#8
]

/-- Fixed 24-byte (`0x1c..0x33`) suffix of POD `__hash_table::__deallocate_node_list`. -/
@[expose] def hashTableDeallocNodeListPodSuffixBytes : List (BitVec 8) := [
  0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x93#8, 0xff#8, 0xff#8, 0xb5#8, 0xf3#8, 0x0b#8, 0x40#8, 0xf9#8,
  0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
]

/-- Canonical immediate-parametric `CodeAtom` (`52` B, `13` insns, `1` non-GOT `.sym` reloc)
    for LLVM 22 `libc++` POD `std::__1::__hash_table::__deallocate_node_list` freeing nodes of
    size `nodeSize` (`+0x18`: `mov w1, #nodeSize`, `+0x1c`: `.call26 _ZdlPvm`). -/
@[expose] def hashTableDeallocNodeListPodCanonAtom (nodeSize : Nat) : CodeAtom := {
  id := canonHashTableDeallocNodeListPodId,
  debugName := ".text._ZNSt3__112__hash_tableIPodE22__deallocate_node_listEPv",
  align := 4,
  bytes :=
    hashTableDeallocNodeListPodPrefixBytes ++
    Arm64.leBytes32 (hashTableMovW1Word nodeSize) ++
    hashTableDeallocNodeListPodSuffixBytes,
  relocs := [
    { offset := 0x1c, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 }
  ]
}

/-- Fixed 24-byte (`0x00..0x17`) prefix of non-trivial `__hash_table::__deallocate_node_list`. -/
@[expose] def hashTableDeallocNodeListElemPrefixBytes : List (BitVec 8) := [
  0xe1#8, 0x01#8, 0x00#8, 0xb4#8, 0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x01#8, 0xa9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8,
  0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8
]

/-- Fixed 8-byte (`0x1c..0x23`) middle of non-trivial `__hash_table::__deallocate_node_list`. -/
@[expose] def hashTableDeallocNodeListElemMidBytes : List (BitVec 8) := [
  0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8
]

/-- Fixed 24-byte (`0x28..0x3f`) suffix of non-trivial `__hash_table::__deallocate_node_list`. -/
@[expose] def hashTableDeallocNodeListElemSuffixBytes : List (BitVec 8) := [
  0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf3#8, 0x03#8, 0x14#8, 0xaa#8, 0x34#8, 0xff#8, 0xff#8, 0xb5#8, 0xf4#8, 0x4f#8, 0x41#8, 0xa9#8,
  0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
]

/-- Canonical immediate-parametric `CodeAtom` (`64` B, `16` insns, `2` non-GOT `.sym` relocs)
    for LLVM 22 `libc++` non-trivial `std::__1::__hash_table::__deallocate_node_list` calling the
    element destructor at node offset `dtorOff` and freeing nodes of size `nodeSize`
    (`+0x18`: `ldr x20, [x0], #dtorOff`, `+0x1c`: `.call26 stdHashTableElemDtorSym`,
    `+0x24`: `mov w1, #nodeSize`, `+0x28`: `.call26 _ZdlPvm`). -/
@[expose] def hashTableDeallocNodeListElemCanonAtom (dtorOff nodeSize : Nat)
    (dtorWeak : Bool := false) : CodeAtom := {
  id := canonHashTableDeallocNodeListElemId,
  debugName := ".text._ZNSt3__112__hash_tableIElemE22__deallocate_node_listEPv",
  align := 4,
  bytes :=
    hashTableDeallocNodeListElemPrefixBytes ++
    Arm64.leBytes32 (hashTableLdrX20PostWord dtorOff) ++
    hashTableDeallocNodeListElemMidBytes ++
    Arm64.leBytes32 (hashTableMovW1Word nodeSize) ++
    hashTableDeallocNodeListElemSuffixBytes,
  relocs := [
    { offset := 0x1c, kind := .call26, target := .sym stdHashTableElemDtorSym dtorWeak, addend := 0 },
    { offset := 0x28, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 }
  ]
}

/-! ## 4. Canonical Byte-Length & Non-GOT Relocation Sanity Theorems -/

theorem hashTableEmplaceUniqueSetSvCanonAtom_bytes_length :
    hashTableEmplaceUniqueSetSvCanonAtom.bytes.length = 704 := by decide

theorem hashTableNodeInsertMultiCanonAtom_bytes_length :
    hashTableNodeInsertMultiCanonAtom.bytes.length = 296 := by decide

theorem hashTableNodeInsertMultiPrepareCanonAtom_bytes_length :
    hashTableNodeInsertMultiPrepareCanonAtom.bytes.length = 520 := by decide

theorem hashTableDtorPodCanonAtom_bytes_length (nodeSize : Nat) :
    (hashTableDtorPodCanonAtom nodeSize).bytes.length = 88 := by
  simp [hashTableDtorPodCanonAtom, hashTableDtorPodPrefixBytes, hashTableDtorPodSuffixBytes,
    Arm64.leBytes32]

theorem hashTableDtorElemCanonAtom_bytes_length (dtorOff nodeSize : Nat)
    (dtorWeak : Bool := false) :
    (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak).bytes.length = 112 := by
  simp [hashTableDtorElemCanonAtom, hashTableDtorElemPrefixBytes, hashTableDtorElemMidBytes,
    hashTableDtorElemSuffixBytes, Arm64.leBytes32]

theorem hashTableDeallocNodeListPodCanonAtom_bytes_length (nodeSize : Nat) :
    (hashTableDeallocNodeListPodCanonAtom nodeSize).bytes.length = 52 := by
  simp [hashTableDeallocNodeListPodCanonAtom, hashTableDeallocNodeListPodPrefixBytes,
    hashTableDeallocNodeListPodSuffixBytes, Arm64.leBytes32]

theorem hashTableDeallocNodeListElemCanonAtom_bytes_length (dtorOff nodeSize : Nat)
    (dtorWeak : Bool := false) :
    (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak).bytes.length = 64 := by
  simp [hashTableDeallocNodeListElemCanonAtom, hashTableDeallocNodeListElemPrefixBytes,
    hashTableDeallocNodeListElemMidBytes, hashTableDeallocNodeListElemSuffixBytes, Arm64.leBytes32]

theorem hashTableEmplaceUniqueSetSvCanonAtom_nonGot :
    nonGotRelocs hashTableEmplaceUniqueSetSvCanonAtom.relocs = true := by decide

theorem hashTableNodeInsertMultiCanonAtom_nonGot :
    nonGotRelocs hashTableNodeInsertMultiCanonAtom.relocs = true := by decide

theorem hashTableNodeInsertMultiPrepareCanonAtom_nonGot :
    nonGotRelocs hashTableNodeInsertMultiPrepareCanonAtom.relocs = true := by decide

theorem hashTableDtorPodCanonAtom_nonGot (nodeSize : Nat) :
    nonGotRelocs (hashTableDtorPodCanonAtom nodeSize).relocs = true := by
  dsimp only [hashTableDtorPodCanonAtom]; decide

theorem hashTableDtorElemCanonAtom_nonGot (dtorOff nodeSize : Nat)
    (dtorWeak : Bool := false) :
    nonGotRelocs (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak).relocs = true := by
  cases dtorWeak <;> dsimp only [hashTableDtorElemCanonAtom] <;> decide

theorem hashTableDeallocNodeListPodCanonAtom_nonGot (nodeSize : Nat) :
    nonGotRelocs (hashTableDeallocNodeListPodCanonAtom nodeSize).relocs = true := by
  dsimp only [hashTableDeallocNodeListPodCanonAtom]; decide

theorem hashTableDeallocNodeListElemCanonAtom_nonGot (dtorOff nodeSize : Nat)
    (dtorWeak : Bool := false) :
    nonGotRelocs (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak).relocs = true := by
  cases dtorWeak <;> dsimp only [hashTableDeallocNodeListElemCanonAtom] <;> decide

/-! ## 5. Symbol Maps & Decidable (`by decide`) Atom Matchers -/

/-- Symbol map remapping canonical `stdHashTableDoRehashUniqueSym` to a downstream
    `__do_rehash<true>` symbol name. -/
@[expose] def hashEmplaceUniqueSymMap (rehashSym : String) (s : String) : String :=
  if s == stdHashTableDoRehashUniqueSym then rehashSym else s

/-- Symbol map remapping canonical `stdHashTableNodeInsertMultiPrepareSym` to a downstream
    `__node_insert_multi_prepare` symbol name. -/
@[expose] def hashNodeInsertMultiSymMap (prepSym : String) (s : String) : String :=
  if s == stdHashTableNodeInsertMultiPrepareSym then prepSym else s

/-- Symbol map remapping canonical `stdHashTableDoRehashMultiSym` to a downstream
    `__do_rehash<false>` symbol name. -/
@[expose] def hashNodeInsertMultiPrepareSymMap (rehashSym : String) (s : String) : String :=
  if s == stdHashTableDoRehashMultiSym then rehashSym else s

/-- Symbol map remapping canonical `stdHashTableElemDtorSym` to a downstream element
    destructor symbol name. -/
@[expose] def hashElemDtorSymMap (dtorSym : String) (s : String) : String :=
  if s == stdHashTableElemDtorSym then dtorSym else s

/-- Decidable (`by decide`) matcher for `std::unordered_set<std::string_view>` `__emplace_unique`
    lambda calling `rehashSym`. -/
@[expose] def isHashTableEmplaceUniqueSetSvAtom (atom : CodeAtom)
    (rehashSym : String := stdHashTableDoRehashUniqueSym) : Bool :=
  let idMap := hashAtomIdMap1 canonHashTableEmplaceUniqueSetSvId atom.id
  let symMap := hashEmplaceUniqueSymMap rehashSym
  atom.bytes == hashTableEmplaceUniqueSetSvCanonAtom.bytes &&
  atom.relocs == hashTableEmplaceUniqueSetSvCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `std::__1::__hash_table::__node_insert_multi`
    calling `prepSym`. -/
@[expose] def isHashTableNodeInsertMultiAtom (atom : CodeAtom)
    (prepSym : String := stdHashTableNodeInsertMultiPrepareSym) : Bool :=
  let idMap := hashAtomIdMap1 canonHashTableNodeInsertMultiId atom.id
  let symMap := hashNodeInsertMultiSymMap prepSym
  atom.bytes == hashTableNodeInsertMultiCanonAtom.bytes &&
  atom.relocs == hashTableNodeInsertMultiCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `std::__1::__hash_table::__node_insert_multi_prepare`
    calling `rehashSym`. -/
@[expose] def isHashTableNodeInsertMultiPrepareAtom (atom : CodeAtom)
    (rehashSym : String := stdHashTableDoRehashMultiSym) : Bool :=
  let idMap := hashAtomIdMap1 canonHashTableNodeInsertMultiPrepareId atom.id
  let symMap := hashNodeInsertMultiPrepareSymMap rehashSym
  atom.bytes == hashTableNodeInsertMultiPrepareCanonAtom.bytes &&
  atom.relocs == hashTableNodeInsertMultiPrepareCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for immediate-parametric POD
    `std::__1::__hash_table::~__hash_table()` freeing nodes of size `nodeSize`. -/
@[expose] def isHashTableDtorPodAtom (nodeSize : Nat) (atom : CodeAtom) : Bool :=
  let canon := hashTableDtorPodCanonAtom nodeSize
  let idMap := hashAtomIdMap1 canonHashTableDtorPodId atom.id
  atom.bytes == canon.bytes &&
  atom.relocs == canon.relocs.map (remapReloc0 idMap id) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for immediate-parametric non-trivial
    `std::__1::__hash_table::~__hash_table()` invoking `dtorSym` at node offset `dtorOff`
    and freeing nodes of size `nodeSize`. -/
@[expose] def isHashTableDtorElemAtom (dtorOff nodeSize : Nat) (atom : CodeAtom)
    (dtorSym : String := stdHashTableElemDtorSym) (dtorWeak : Bool := false) : Bool :=
  let canon := hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak
  let idMap := hashAtomIdMap1 canonHashTableDtorElemId atom.id
  let symMap := hashElemDtorSymMap dtorSym
  atom.bytes == canon.bytes &&
  atom.relocs == canon.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for immediate-parametric POD
    `std::__1::__hash_table::__deallocate_node_list` freeing nodes of size `nodeSize`. -/
@[expose] def isHashTableDeallocNodeListPodAtom (nodeSize : Nat) (atom : CodeAtom) : Bool :=
  let canon := hashTableDeallocNodeListPodCanonAtom nodeSize
  let idMap := hashAtomIdMap1 canonHashTableDeallocNodeListPodId atom.id
  atom.bytes == canon.bytes &&
  atom.relocs == canon.relocs.map (remapReloc0 idMap id) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for immediate-parametric non-trivial
    `std::__1::__hash_table::__deallocate_node_list` invoking `dtorSym` at node offset `dtorOff`
    and freeing nodes of size `nodeSize`. -/
@[expose] def isHashTableDeallocNodeListElemAtom (dtorOff nodeSize : Nat) (atom : CodeAtom)
    (dtorSym : String := stdHashTableElemDtorSym) (dtorWeak : Bool := false) : Bool :=
  let canon := hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak
  let idMap := hashAtomIdMap1 canonHashTableDeallocNodeListElemId atom.id
  let symMap := hashElemDtorSymMap dtorSym
  atom.bytes == canon.bytes &&
  atom.relocs == canon.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-! ## 6. Placement Transport Lemmas (`pullPlacement0`) -/

theorem codeAtomLoaded_of_hashTableEmplaceUniqueSetSv_match {real : CodeAtom} {pl : LinkPlacement}
    {rehashSym : String}
    (hMatch : isHashTableEmplaceUniqueSetSvAtom real rehashSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded hashTableEmplaceUniqueSetSvCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableEmplaceUniqueSetSvId real.id)
          (hashEmplaceUniqueSymMap rehashSym)) := by
  simp only [isHashTableEmplaceUniqueSetSvAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨hBytes, hRels⟩, hAlign⟩
  exact hashCodeAtomLoaded_of_retag0_match
    (by simp [hashAtomIdMap1, hashTableEmplaceUniqueSetSvCanonAtom, canonHashTableEmplaceUniqueSetSvId])
    rfl hAlign hBytes hRels hashTableEmplaceUniqueSetSvCanonAtom_nonGot

theorem atomVeneersLoaded_of_hashTableEmplaceUniqueSetSv_match {real : CodeAtom} {pl : LinkPlacement}
    {rehashSym : String}
    (hMatch : isHashTableEmplaceUniqueSetSvAtom real rehashSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded hashTableEmplaceUniqueSetSvCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableEmplaceUniqueSetSvId real.id)
          (hashEmplaceUniqueSymMap rehashSym)) := by
  simp only [isHashTableEmplaceUniqueSetSvAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨_, hRels⟩, _⟩
  exact hashAtomVeneersLoaded_of_retag0
    (by simp [hashAtomIdMap1, hashTableEmplaceUniqueSetSvCanonAtom, canonHashTableEmplaceUniqueSetSvId])
    hRels

theorem codeAtomLoaded_of_hashTableNodeInsertMulti_match {real : CodeAtom} {pl : LinkPlacement}
    {prepSym : String}
    (hMatch : isHashTableNodeInsertMultiAtom real prepSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded hashTableNodeInsertMultiCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableNodeInsertMultiId real.id)
          (hashNodeInsertMultiSymMap prepSym)) := by
  simp only [isHashTableNodeInsertMultiAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨hBytes, hRels⟩, hAlign⟩
  exact hashCodeAtomLoaded_of_retag0_match
    (by simp [hashAtomIdMap1, hashTableNodeInsertMultiCanonAtom, canonHashTableNodeInsertMultiId])
    rfl hAlign hBytes hRels hashTableNodeInsertMultiCanonAtom_nonGot

theorem atomVeneersLoaded_of_hashTableNodeInsertMulti_match {real : CodeAtom} {pl : LinkPlacement}
    {prepSym : String}
    (hMatch : isHashTableNodeInsertMultiAtom real prepSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded hashTableNodeInsertMultiCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableNodeInsertMultiId real.id)
          (hashNodeInsertMultiSymMap prepSym)) := by
  simp only [isHashTableNodeInsertMultiAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨_, hRels⟩, _⟩
  exact hashAtomVeneersLoaded_of_retag0
    (by simp [hashAtomIdMap1, hashTableNodeInsertMultiCanonAtom, canonHashTableNodeInsertMultiId])
    hRels

theorem codeAtomLoaded_of_hashTableNodeInsertMultiPrepare_match {real : CodeAtom}
    {pl : LinkPlacement} {rehashSym : String}
    (hMatch : isHashTableNodeInsertMultiPrepareAtom real rehashSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded hashTableNodeInsertMultiPrepareCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableNodeInsertMultiPrepareId real.id)
          (hashNodeInsertMultiPrepareSymMap rehashSym)) := by
  simp only [isHashTableNodeInsertMultiPrepareAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨hBytes, hRels⟩, hAlign⟩
  exact hashCodeAtomLoaded_of_retag0_match
    (by simp [hashAtomIdMap1, hashTableNodeInsertMultiPrepareCanonAtom,
      canonHashTableNodeInsertMultiPrepareId])
    rfl hAlign hBytes hRels hashTableNodeInsertMultiPrepareCanonAtom_nonGot

theorem atomVeneersLoaded_of_hashTableNodeInsertMultiPrepare_match {real : CodeAtom}
    {pl : LinkPlacement} {rehashSym : String}
    (hMatch : isHashTableNodeInsertMultiPrepareAtom real rehashSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded hashTableNodeInsertMultiPrepareCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableNodeInsertMultiPrepareId real.id)
          (hashNodeInsertMultiPrepareSymMap rehashSym)) := by
  simp only [isHashTableNodeInsertMultiPrepareAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨_, hRels⟩, _⟩
  exact hashAtomVeneersLoaded_of_retag0
    (by simp [hashAtomIdMap1, hashTableNodeInsertMultiPrepareCanonAtom,
      canonHashTableNodeInsertMultiPrepareId])
    hRels

theorem codeAtomLoaded_of_hashTableDtorPod_match {nodeSize : Nat} {real : CodeAtom}
    {pl : LinkPlacement}
    (hMatch : isHashTableDtorPodAtom nodeSize real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded (hashTableDtorPodCanonAtom nodeSize)
        (pullPlacement0 pl (hashAtomIdMap1 canonHashTableDtorPodId real.id) id) := by
  simp only [isHashTableDtorPodAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨hBytes, hRels⟩, hAlign⟩
  exact hashCodeAtomLoaded_of_retag0_match
    (by simp [hashAtomIdMap1, hashTableDtorPodCanonAtom, canonHashTableDtorPodId])
    rfl hAlign hBytes hRels (hashTableDtorPodCanonAtom_nonGot nodeSize)

theorem atomVeneersLoaded_of_hashTableDtorPod_match {nodeSize : Nat} {real : CodeAtom}
    {pl : LinkPlacement}
    (hMatch : isHashTableDtorPodAtom nodeSize real = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded (hashTableDtorPodCanonAtom nodeSize)
        (pullPlacement0 pl (hashAtomIdMap1 canonHashTableDtorPodId real.id) id) := by
  simp only [isHashTableDtorPodAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨_, hRels⟩, _⟩
  exact hashAtomVeneersLoaded_of_retag0
    (by simp [hashAtomIdMap1, hashTableDtorPodCanonAtom, canonHashTableDtorPodId])
    hRels

theorem codeAtomLoaded_of_hashTableDtorElem_match {dtorOff nodeSize : Nat} {real : CodeAtom}
    {pl : LinkPlacement} {dtorSym : String} {dtorWeak : Bool}
    (hMatch : isHashTableDtorElemAtom dtorOff nodeSize real dtorSym dtorWeak = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak)
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableDtorElemId real.id)
          (hashElemDtorSymMap dtorSym)) := by
  simp only [isHashTableDtorElemAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨hBytes, hRels⟩, hAlign⟩
  exact hashCodeAtomLoaded_of_retag0_match
    (by simp [hashAtomIdMap1, hashTableDtorElemCanonAtom, canonHashTableDtorElemId])
    rfl hAlign hBytes hRels (hashTableDtorElemCanonAtom_nonGot dtorOff nodeSize dtorWeak)

theorem atomVeneersLoaded_of_hashTableDtorElem_match {dtorOff nodeSize : Nat} {real : CodeAtom}
    {pl : LinkPlacement} {dtorSym : String} {dtorWeak : Bool}
    (hMatch : isHashTableDtorElemAtom dtorOff nodeSize real dtorSym dtorWeak = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak)
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableDtorElemId real.id)
          (hashElemDtorSymMap dtorSym)) := by
  simp only [isHashTableDtorElemAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨_, hRels⟩, _⟩
  exact hashAtomVeneersLoaded_of_retag0
    (by simp [hashAtomIdMap1, hashTableDtorElemCanonAtom, canonHashTableDtorElemId])
    hRels

theorem codeAtomLoaded_of_hashTableDeallocNodeListPod_match {nodeSize : Nat} {real : CodeAtom}
    {pl : LinkPlacement}
    (hMatch : isHashTableDeallocNodeListPodAtom nodeSize real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded (hashTableDeallocNodeListPodCanonAtom nodeSize)
        (pullPlacement0 pl (hashAtomIdMap1 canonHashTableDeallocNodeListPodId real.id) id) := by
  simp only [isHashTableDeallocNodeListPodAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨hBytes, hRels⟩, hAlign⟩
  exact hashCodeAtomLoaded_of_retag0_match
    (by simp [hashAtomIdMap1, hashTableDeallocNodeListPodCanonAtom,
      canonHashTableDeallocNodeListPodId])
    rfl hAlign hBytes hRels (hashTableDeallocNodeListPodCanonAtom_nonGot nodeSize)

theorem atomVeneersLoaded_of_hashTableDeallocNodeListPod_match {nodeSize : Nat} {real : CodeAtom}
    {pl : LinkPlacement}
    (hMatch : isHashTableDeallocNodeListPodAtom nodeSize real = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded (hashTableDeallocNodeListPodCanonAtom nodeSize)
        (pullPlacement0 pl (hashAtomIdMap1 canonHashTableDeallocNodeListPodId real.id) id) := by
  simp only [isHashTableDeallocNodeListPodAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨_, hRels⟩, _⟩
  exact hashAtomVeneersLoaded_of_retag0
    (by simp [hashAtomIdMap1, hashTableDeallocNodeListPodCanonAtom,
      canonHashTableDeallocNodeListPodId])
    hRels

theorem codeAtomLoaded_of_hashTableDeallocNodeListElem_match {dtorOff nodeSize : Nat}
    {real : CodeAtom} {pl : LinkPlacement} {dtorSym : String} {dtorWeak : Bool}
    (hMatch : isHashTableDeallocNodeListElemAtom dtorOff nodeSize real dtorSym dtorWeak = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak)
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableDeallocNodeListElemId real.id)
          (hashElemDtorSymMap dtorSym)) := by
  simp only [isHashTableDeallocNodeListElemAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨hBytes, hRels⟩, hAlign⟩
  exact hashCodeAtomLoaded_of_retag0_match
    (by simp [hashAtomIdMap1, hashTableDeallocNodeListElemCanonAtom,
      canonHashTableDeallocNodeListElemId])
    rfl hAlign hBytes hRels (hashTableDeallocNodeListElemCanonAtom_nonGot dtorOff nodeSize dtorWeak)

theorem atomVeneersLoaded_of_hashTableDeallocNodeListElem_match {dtorOff nodeSize : Nat}
    {real : CodeAtom} {pl : LinkPlacement} {dtorSym : String} {dtorWeak : Bool}
    (hMatch : isHashTableDeallocNodeListElemAtom dtorOff nodeSize real dtorSym dtorWeak = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak)
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableDeallocNodeListElemId real.id)
          (hashElemDtorSymMap dtorSym)) := by
  simp only [isHashTableDeallocNodeListElemAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨_, hRels⟩, _⟩
  exact hashAtomVeneersLoaded_of_retag0
    (by simp [hashAtomIdMap1, hashTableDeallocNodeListElemCanonAtom,
      canonHashTableDeallocNodeListElemId])
    hRels

/-! ## 7. Persistent `LiveVeneersLoaded` Bundles -/

private theorem liveVeneers_get_aux (P : Nat → Prop) {real : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ real.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : P r.offset) (hven : pl.veneerAt real.id r.offset = some v) :
    (□ (∀ₛ (r : RelocSite) (v : BitVec 64),
      ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
        P r.offset ∧ pl.veneerAt real.id r.offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))) ⊢
      ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) := by
  refine Entails.trans (pers_elim _) ?_
  refine Entails.trans (sepForall_elim _ r) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  exact Entails.trans
    (pure_sepConj_intro_left (And.intro hmem (And.intro hkind (And.intro hoff hven))) (Entails.refl _))
    (sepImp_mp_symm _ _)

private theorem liveVeneers_of_atomVeneersLoaded_aux (P : Nat → Prop)
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢
      □ (∀ₛ (r : RelocSite) (v : BitVec 64),
        ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
          P r.offset ∧ pl.veneerAt real.id r.offset = some v⌝ -∗
        (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend))) := by
  rw [← pers_eq_self (AtomVeneersLoaded real pl)]
  apply pers_mono
  apply sepForall_intro; intro r
  apply sepForall_intro; intro v
  apply sepImp_intro
  rw [sepConj_comm]
  exact pure_sepConj_elim_left (fun ⟨hmem, hkind, _, hven⟩ =>
    @AtomVeneersLoaded.get real pl r v hmem hkind hven)

private theorem liveVeneers_of_none_aux (P : Nat → Prop)
    {real : CodeAtom} {pl : LinkPlacement}
    (hnone : ∀ off, P off → pl.veneerAt real.id off = none) :
    emp ⊢
      □ (∀ₛ (r : RelocSite) (v : BitVec 64),
        ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
          P r.offset ∧ pl.veneerAt real.id r.offset = some v⌝ -∗
        (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend))) := by
  rw [← pers_eq_self emp]
  apply pers_mono
  apply sepForall_intro; intro r
  apply sepForall_intro; intro v
  apply sepImp_intro
  rw [sepConj_comm]
  refine pure_sepConj_elim_left (fun ⟨_, _, hoff, hven⟩ => ?_)
  have := hnone r.offset hoff
  simp_all

private theorem liveVeneers_of_retag0_aux (P : Nat → Prop)
    {real canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : real.id = idMap canon.id)
    (hrels : real.relocs = canon.relocs.map (remapReloc0 idMap symMap)) :
    (□ (∀ₛ (r : RelocSite) (v : BitVec 64),
      ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
        P r.offset ∧ pl.veneerAt real.id r.offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))) ⊢
    (□ (∀ₛ (r : RelocSite) (v : BitVec 64),
      ⌜r ∈ canon.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
        P r.offset ∧ (pullPlacement0 pl idMap symMap).veneerAt canon.id r.offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗
        VeneerLoaded v ((pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend)))) := by
  apply pers_mono
  apply sepForall_intro; intro r
  apply sepForall_intro; intro v
  apply sepImp_intro
  rw [sepConj_comm]
  refine pure_sepConj_elim_left (fun ⟨hmem, hkind, hoff, hven⟩ => ?_)
  have hmem' : remapReloc0 idMap symMap r ∈ real.relocs := by
    rw [hrels]; exact List.mem_map_of_mem hmem
  have hkind' : (remapReloc0 idMap symMap r).kind = .call26 ∨
      (remapReloc0 idMap symMap r).kind = .jump26 := by
    simpa [remapReloc0] using hkind
  have hoff' : P (remapReloc0 idMap symMap r).offset := by
    simpa [remapReloc0] using hoff
  have hven' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    simpa [remapReloc0, pullPlacement0, hid] using hven
  have hres : pl.resolveTarget (remapReloc0 idMap symMap r).target
      (remapReloc0 idMap symMap r).addend =
      (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend := by
    cases rt : r.target with
    | atom a off =>
        simp [remapReloc0, pullPlacement0, LinkPlacement.resolveTarget, LinkPlacement.targetBase, rt]
    | sym s w =>
        simp [remapReloc0, pullPlacement0, LinkPlacement.resolveTarget, LinkPlacement.targetBase, rt]
  refine Entails.trans (sepForall_elim _ (remapReloc0 idMap symMap r)) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  rw [← hres]
  exact Entails.trans
    (pure_sepConj_intro_left (And.intro hmem' (And.intro hkind' (And.intro hoff' hven'))) (Entails.refl _))
    (sepImp_mp_symm _ _)

/-- Persistent bundle asserting that any linker veneers at the 5 live call sites
    (`0x30` `__hash_memory`, `0x84` `_Znwm`, `0x110` `bcmp`, `0x16c` `__next_prime`,
    `0x188` `__do_rehash<true>`) of a `hashTableEmplaceUniqueSetSv` atom `real` are 4-byte aligned
    and loaded in executable memory. The dead shrink-path site (`0x1dc`) is unconstrained. -/
@[expose] def HashTableEmplaceUniqueSetSvLiveVeneersLoaded (real : CodeAtom)
    (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      (r.offset = 0x30 ∨ r.offset = 0x84 ∨ r.offset = 0x110 ∨ r.offset = 0x16c ∨ r.offset = 0x188) ∧
      pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentHashTableEmplaceUniqueSetSvLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (HashTableEmplaceUniqueSetSvLiveVeneersLoaded real pl) := by
  unfold HashTableEmplaceUniqueSetSvLiveVeneersLoaded; infer_instance

theorem HashTableEmplaceUniqueSetSvLiveVeneersLoaded.get {real : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ real.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : r.offset = 0x30 ∨ r.offset = 0x84 ∨ r.offset = 0x110 ∨ r.offset = 0x16c ∨
      r.offset = 0x188)
    (hven : pl.veneerAt real.id r.offset = some v) :
    HashTableEmplaceUniqueSetSvLiveVeneersLoaded real pl ⊢
      ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) := by
  unfold HashTableEmplaceUniqueSetSvLiveVeneersLoaded
  exact liveVeneers_get_aux (fun o => o = 0x30 ∨ o = 0x84 ∨ o = 0x110 ∨ o = 0x16c ∨ o = 0x188)
    hmem hkind hoff hven

theorem hashTableEmplaceUniqueSetSv_liveVeneers_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ HashTableEmplaceUniqueSetSvLiveVeneersLoaded real pl := by
  unfold HashTableEmplaceUniqueSetSvLiveVeneersLoaded
  exact liveVeneers_of_atomVeneersLoaded_aux
    (fun o => o = 0x30 ∨ o = 0x84 ∨ o = 0x110 ∨ o = 0x16c ∨ o = 0x188)

theorem hashTableEmplaceUniqueSetSv_liveVeneers_of_none
    {real : CodeAtom} {pl : LinkPlacement}
    (h30 : pl.veneerAt real.id 0x30 = none)
    (h84 : pl.veneerAt real.id 0x84 = none)
    (h110 : pl.veneerAt real.id 0x110 = none)
    (h16c : pl.veneerAt real.id 0x16c = none)
    (h188 : pl.veneerAt real.id 0x188 = none) :
    emp ⊢ HashTableEmplaceUniqueSetSvLiveVeneersLoaded real pl := by
  unfold HashTableEmplaceUniqueSetSvLiveVeneersLoaded
  exact liveVeneers_of_none_aux
    (fun o => o = 0x30 ∨ o = 0x84 ∨ o = 0x110 ∨ o = 0x16c ∨ o = 0x188)
    fun _ h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem hashTableEmplaceUniqueSetSvLiveVeneersLoaded_of_match
    {real : CodeAtom} {pl : LinkPlacement} {rehashSym : String}
    (hMatch : isHashTableEmplaceUniqueSetSvAtom real rehashSym = true) :
    HashTableEmplaceUniqueSetSvLiveVeneersLoaded real pl ⊢
      HashTableEmplaceUniqueSetSvLiveVeneersLoaded hashTableEmplaceUniqueSetSvCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableEmplaceUniqueSetSvId real.id)
          (hashEmplaceUniqueSymMap rehashSym)) := by
  unfold HashTableEmplaceUniqueSetSvLiveVeneersLoaded
  simp only [isHashTableEmplaceUniqueSetSvAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨_, hRels⟩, _⟩
  exact liveVeneers_of_retag0_aux
    (fun o => o = 0x30 ∨ o = 0x84 ∨ o = 0x110 ∨ o = 0x16c ∨ o = 0x188)
    (by simp [hashAtomIdMap1, hashTableEmplaceUniqueSetSvCanonAtom, canonHashTableEmplaceUniqueSetSvId])
    hRels

/-- Persistent bundle asserting that any linker veneers at the 2 live call sites
    (`0x24` `__hash_memory`, `0x38` `__node_insert_multi_prepare`) of a `hashTableNodeInsertMulti`
    atom `real` are 4-byte aligned and loaded in executable memory. -/
@[expose] def HashTableNodeInsertMultiLiveVeneersLoaded (real : CodeAtom)
    (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      (r.offset = 0x24 ∨ r.offset = 0x38) ∧
      pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentHashTableNodeInsertMultiLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (HashTableNodeInsertMultiLiveVeneersLoaded real pl) := by
  unfold HashTableNodeInsertMultiLiveVeneersLoaded; infer_instance

theorem HashTableNodeInsertMultiLiveVeneersLoaded.get {real : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ real.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : r.offset = 0x24 ∨ r.offset = 0x38)
    (hven : pl.veneerAt real.id r.offset = some v) :
    HashTableNodeInsertMultiLiveVeneersLoaded real pl ⊢
      ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) := by
  unfold HashTableNodeInsertMultiLiveVeneersLoaded
  exact liveVeneers_get_aux (fun o => o = 0x24 ∨ o = 0x38) hmem hkind hoff hven

theorem hashTableNodeInsertMulti_liveVeneers_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ HashTableNodeInsertMultiLiveVeneersLoaded real pl := by
  unfold HashTableNodeInsertMultiLiveVeneersLoaded
  exact liveVeneers_of_atomVeneersLoaded_aux (fun o => o = 0x24 ∨ o = 0x38)

theorem hashTableNodeInsertMulti_liveVeneers_of_none
    {real : CodeAtom} {pl : LinkPlacement}
    (h24 : pl.veneerAt real.id 0x24 = none)
    (h38 : pl.veneerAt real.id 0x38 = none) :
    emp ⊢ HashTableNodeInsertMultiLiveVeneersLoaded real pl := by
  unfold HashTableNodeInsertMultiLiveVeneersLoaded
  exact liveVeneers_of_none_aux (fun o => o = 0x24 ∨ o = 0x38)
    fun _ h => by rcases h with rfl | rfl <;> assumption

theorem hashTableNodeInsertMultiLiveVeneersLoaded_of_match
    {real : CodeAtom} {pl : LinkPlacement} {prepSym : String}
    (hMatch : isHashTableNodeInsertMultiAtom real prepSym = true) :
    HashTableNodeInsertMultiLiveVeneersLoaded real pl ⊢
      HashTableNodeInsertMultiLiveVeneersLoaded hashTableNodeInsertMultiCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableNodeInsertMultiId real.id)
          (hashNodeInsertMultiSymMap prepSym)) := by
  unfold HashTableNodeInsertMultiLiveVeneersLoaded
  simp only [isHashTableNodeInsertMultiAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨_, hRels⟩, _⟩
  exact liveVeneers_of_retag0_aux (fun o => o = 0x24 ∨ o = 0x38)
    (by simp [hashAtomIdMap1, hashTableNodeInsertMultiCanonAtom, canonHashTableNodeInsertMultiId])
    hRels

/-- Persistent bundle asserting that any linker veneers at the 3 live call sites
    (`0x98` `__next_prime`, `0xb4` `__do_rehash<false>`, `0x1d0` `bcmp`) of a
    `hashTableNodeInsertMultiPrepare` atom `real` are 4-byte aligned and loaded in executable
    memory. The dead shrink-path site (`0x108`) is unconstrained. -/
@[expose] def HashTableNodeInsertMultiPrepareLiveVeneersLoaded (real : CodeAtom)
    (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      (r.offset = 0x98 ∨ r.offset = 0xb4 ∨ r.offset = 0x1d0) ∧
      pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentHashTableNodeInsertMultiPrepareLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (HashTableNodeInsertMultiPrepareLiveVeneersLoaded real pl) := by
  unfold HashTableNodeInsertMultiPrepareLiveVeneersLoaded; infer_instance

theorem HashTableNodeInsertMultiPrepareLiveVeneersLoaded.get {real : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ real.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : r.offset = 0x98 ∨ r.offset = 0xb4 ∨ r.offset = 0x1d0)
    (hven : pl.veneerAt real.id r.offset = some v) :
    HashTableNodeInsertMultiPrepareLiveVeneersLoaded real pl ⊢
      ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) := by
  unfold HashTableNodeInsertMultiPrepareLiveVeneersLoaded
  exact liveVeneers_get_aux (fun o => o = 0x98 ∨ o = 0xb4 ∨ o = 0x1d0) hmem hkind hoff hven

theorem hashTableNodeInsertMultiPrepare_liveVeneers_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ HashTableNodeInsertMultiPrepareLiveVeneersLoaded real pl := by
  unfold HashTableNodeInsertMultiPrepareLiveVeneersLoaded
  exact liveVeneers_of_atomVeneersLoaded_aux (fun o => o = 0x98 ∨ o = 0xb4 ∨ o = 0x1d0)

theorem hashTableNodeInsertMultiPrepare_liveVeneers_of_none
    {real : CodeAtom} {pl : LinkPlacement}
    (h98 : pl.veneerAt real.id 0x98 = none)
    (hb4 : pl.veneerAt real.id 0xb4 = none)
    (h1d0 : pl.veneerAt real.id 0x1d0 = none) :
    emp ⊢ HashTableNodeInsertMultiPrepareLiveVeneersLoaded real pl := by
  unfold HashTableNodeInsertMultiPrepareLiveVeneersLoaded
  exact liveVeneers_of_none_aux (fun o => o = 0x98 ∨ o = 0xb4 ∨ o = 0x1d0)
    fun _ h => by rcases h with rfl | rfl | rfl <;> assumption

theorem hashTableNodeInsertMultiPrepareLiveVeneersLoaded_of_match
    {real : CodeAtom} {pl : LinkPlacement} {rehashSym : String}
    (hMatch : isHashTableNodeInsertMultiPrepareAtom real rehashSym = true) :
    HashTableNodeInsertMultiPrepareLiveVeneersLoaded real pl ⊢
      HashTableNodeInsertMultiPrepareLiveVeneersLoaded hashTableNodeInsertMultiPrepareCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableNodeInsertMultiPrepareId real.id)
          (hashNodeInsertMultiPrepareSymMap rehashSym)) := by
  unfold HashTableNodeInsertMultiPrepareLiveVeneersLoaded
  simp only [isHashTableNodeInsertMultiPrepareAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨_, hRels⟩, _⟩
  exact liveVeneers_of_retag0_aux (fun o => o = 0x98 ∨ o = 0xb4 ∨ o = 0x1d0)
    (by simp [hashAtomIdMap1, hashTableNodeInsertMultiPrepareCanonAtom,
      canonHashTableNodeInsertMultiPrepareId])
    hRels

/-- Persistent bundle asserting that any linker veneers at the 2 live call/tail sites
    (`0x20` `_ZdlPvm`, `0x48` `_ZdlPvm`) of a `hashTableDtorPod` atom `real` are 4-byte aligned
    and loaded in executable memory. -/
@[expose] def HashTableDtorPodLiveVeneersLoaded (real : CodeAtom)
    (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      (r.offset = 0x20 ∨ r.offset = 0x48) ∧
      pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentHashTableDtorPodLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (HashTableDtorPodLiveVeneersLoaded real pl) := by
  unfold HashTableDtorPodLiveVeneersLoaded; infer_instance

theorem HashTableDtorPodLiveVeneersLoaded.get {real : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ real.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : r.offset = 0x20 ∨ r.offset = 0x48)
    (hven : pl.veneerAt real.id r.offset = some v) :
    HashTableDtorPodLiveVeneersLoaded real pl ⊢
      ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) := by
  unfold HashTableDtorPodLiveVeneersLoaded
  exact liveVeneers_get_aux (fun o => o = 0x20 ∨ o = 0x48) hmem hkind hoff hven

theorem hashTableDtorPod_liveVeneers_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ HashTableDtorPodLiveVeneersLoaded real pl := by
  unfold HashTableDtorPodLiveVeneersLoaded
  exact liveVeneers_of_atomVeneersLoaded_aux (fun o => o = 0x20 ∨ o = 0x48)

theorem hashTableDtorPod_liveVeneers_of_none
    {real : CodeAtom} {pl : LinkPlacement}
    (h20 : pl.veneerAt real.id 0x20 = none)
    (h48 : pl.veneerAt real.id 0x48 = none) :
    emp ⊢ HashTableDtorPodLiveVeneersLoaded real pl := by
  unfold HashTableDtorPodLiveVeneersLoaded
  exact liveVeneers_of_none_aux (fun o => o = 0x20 ∨ o = 0x48)
    fun _ h => by rcases h with rfl | rfl <;> assumption

theorem hashTableDtorPodLiveVeneersLoaded_of_match
    {nodeSize : Nat} {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isHashTableDtorPodAtom nodeSize real = true) :
    HashTableDtorPodLiveVeneersLoaded real pl ⊢
      HashTableDtorPodLiveVeneersLoaded (hashTableDtorPodCanonAtom nodeSize)
        (pullPlacement0 pl (hashAtomIdMap1 canonHashTableDtorPodId real.id) id) := by
  unfold HashTableDtorPodLiveVeneersLoaded
  simp only [isHashTableDtorPodAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨_, hRels⟩, _⟩
  exact liveVeneers_of_retag0_aux (fun o => o = 0x20 ∨ o = 0x48)
    (by simp [hashAtomIdMap1, hashTableDtorPodCanonAtom, canonHashTableDtorPodId])
    hRels

/-- Persistent bundle asserting that any linker veneers at the 3 live call/tail sites
    (`0x24` element dtor, `0x30` `_ZdlPvm`, `0x5c` `_ZdlPvm`) of a `hashTableDtorElem` atom `real`
    are 4-byte aligned and loaded in executable memory. -/
@[expose] def HashTableDtorElemLiveVeneersLoaded (real : CodeAtom)
    (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      (r.offset = 0x24 ∨ r.offset = 0x30 ∨ r.offset = 0x5c) ∧
      pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentHashTableDtorElemLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (HashTableDtorElemLiveVeneersLoaded real pl) := by
  unfold HashTableDtorElemLiveVeneersLoaded; infer_instance

theorem HashTableDtorElemLiveVeneersLoaded.get {real : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ real.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : r.offset = 0x24 ∨ r.offset = 0x30 ∨ r.offset = 0x5c)
    (hven : pl.veneerAt real.id r.offset = some v) :
    HashTableDtorElemLiveVeneersLoaded real pl ⊢
      ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) := by
  unfold HashTableDtorElemLiveVeneersLoaded
  exact liveVeneers_get_aux (fun o => o = 0x24 ∨ o = 0x30 ∨ o = 0x5c) hmem hkind hoff hven

theorem hashTableDtorElem_liveVeneers_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ HashTableDtorElemLiveVeneersLoaded real pl := by
  unfold HashTableDtorElemLiveVeneersLoaded
  exact liveVeneers_of_atomVeneersLoaded_aux (fun o => o = 0x24 ∨ o = 0x30 ∨ o = 0x5c)

theorem hashTableDtorElem_liveVeneers_of_none
    {real : CodeAtom} {pl : LinkPlacement}
    (h24 : pl.veneerAt real.id 0x24 = none)
    (h30 : pl.veneerAt real.id 0x30 = none)
    (h5c : pl.veneerAt real.id 0x5c = none) :
    emp ⊢ HashTableDtorElemLiveVeneersLoaded real pl := by
  unfold HashTableDtorElemLiveVeneersLoaded
  exact liveVeneers_of_none_aux (fun o => o = 0x24 ∨ o = 0x30 ∨ o = 0x5c)
    fun _ h => by rcases h with rfl | rfl | rfl <;> assumption

theorem hashTableDtorElemLiveVeneersLoaded_of_match
    {dtorOff nodeSize : Nat} {real : CodeAtom} {pl : LinkPlacement}
    {dtorSym : String} {dtorWeak : Bool}
    (hMatch : isHashTableDtorElemAtom dtorOff nodeSize real dtorSym dtorWeak = true) :
    HashTableDtorElemLiveVeneersLoaded real pl ⊢
      HashTableDtorElemLiveVeneersLoaded (hashTableDtorElemCanonAtom dtorOff nodeSize dtorWeak)
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableDtorElemId real.id)
          (hashElemDtorSymMap dtorSym)) := by
  unfold HashTableDtorElemLiveVeneersLoaded
  simp only [isHashTableDtorElemAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨_, hRels⟩, _⟩
  exact liveVeneers_of_retag0_aux (fun o => o = 0x24 ∨ o = 0x30 ∨ o = 0x5c)
    (by simp [hashAtomIdMap1, hashTableDtorElemCanonAtom, canonHashTableDtorElemId])
    hRels

/-- Persistent bundle asserting that any linker veneer at the live call site (`0x1c` `_ZdlPvm`)
    of a `hashTableDeallocNodeListPod` atom `real` is 4-byte aligned and loaded in executable
    memory. -/
@[expose] def HashTableDeallocNodeListPodLiveVeneersLoaded (real : CodeAtom)
    (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      r.offset = 0x1c ∧ pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentHashTableDeallocNodeListPodLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (HashTableDeallocNodeListPodLiveVeneersLoaded real pl) := by
  unfold HashTableDeallocNodeListPodLiveVeneersLoaded; infer_instance

theorem HashTableDeallocNodeListPodLiveVeneersLoaded.get {real : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ real.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : r.offset = 0x1c)
    (hven : pl.veneerAt real.id r.offset = some v) :
    HashTableDeallocNodeListPodLiveVeneersLoaded real pl ⊢
      ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) := by
  unfold HashTableDeallocNodeListPodLiveVeneersLoaded
  exact liveVeneers_get_aux (fun o => o = 0x1c) hmem hkind hoff hven

theorem hashTableDeallocNodeListPod_liveVeneers_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ HashTableDeallocNodeListPodLiveVeneersLoaded real pl := by
  unfold HashTableDeallocNodeListPodLiveVeneersLoaded
  exact liveVeneers_of_atomVeneersLoaded_aux (fun o => o = 0x1c)

theorem hashTableDeallocNodeListPod_liveVeneers_of_none
    {real : CodeAtom} {pl : LinkPlacement}
    (h1c : pl.veneerAt real.id 0x1c = none) :
    emp ⊢ HashTableDeallocNodeListPodLiveVeneersLoaded real pl := by
  unfold HashTableDeallocNodeListPodLiveVeneersLoaded
  exact liveVeneers_of_none_aux (fun o => o = 0x1c) fun _ h => by subst h; exact h1c

theorem hashTableDeallocNodeListPodLiveVeneersLoaded_of_match
    {nodeSize : Nat} {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isHashTableDeallocNodeListPodAtom nodeSize real = true) :
    HashTableDeallocNodeListPodLiveVeneersLoaded real pl ⊢
      HashTableDeallocNodeListPodLiveVeneersLoaded (hashTableDeallocNodeListPodCanonAtom nodeSize)
        (pullPlacement0 pl (hashAtomIdMap1 canonHashTableDeallocNodeListPodId real.id) id) := by
  unfold HashTableDeallocNodeListPodLiveVeneersLoaded
  simp only [isHashTableDeallocNodeListPodAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨_, hRels⟩, _⟩
  exact liveVeneers_of_retag0_aux (fun o => o = 0x1c)
    (by simp [hashAtomIdMap1, hashTableDeallocNodeListPodCanonAtom,
      canonHashTableDeallocNodeListPodId])
    hRels

/-- Persistent bundle asserting that any linker veneers at the 2 live call sites
    (`0x1c` element dtor, `0x28` `_ZdlPvm`) of a `hashTableDeallocNodeListElem` atom `real` are
    4-byte aligned and loaded in executable memory. -/
@[expose] def HashTableDeallocNodeListElemLiveVeneersLoaded (real : CodeAtom)
    (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      (r.offset = 0x1c ∨ r.offset = 0x28) ∧
      pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentHashTableDeallocNodeListElemLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (HashTableDeallocNodeListElemLiveVeneersLoaded real pl) := by
  unfold HashTableDeallocNodeListElemLiveVeneersLoaded; infer_instance

theorem HashTableDeallocNodeListElemLiveVeneersLoaded.get {real : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ real.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : r.offset = 0x1c ∨ r.offset = 0x28)
    (hven : pl.veneerAt real.id r.offset = some v) :
    HashTableDeallocNodeListElemLiveVeneersLoaded real pl ⊢
      ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) := by
  unfold HashTableDeallocNodeListElemLiveVeneersLoaded
  exact liveVeneers_get_aux (fun o => o = 0x1c ∨ o = 0x28) hmem hkind hoff hven

theorem hashTableDeallocNodeListElem_liveVeneers_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ HashTableDeallocNodeListElemLiveVeneersLoaded real pl := by
  unfold HashTableDeallocNodeListElemLiveVeneersLoaded
  exact liveVeneers_of_atomVeneersLoaded_aux (fun o => o = 0x1c ∨ o = 0x28)

theorem hashTableDeallocNodeListElem_liveVeneers_of_none
    {real : CodeAtom} {pl : LinkPlacement}
    (h1c : pl.veneerAt real.id 0x1c = none)
    (h28 : pl.veneerAt real.id 0x28 = none) :
    emp ⊢ HashTableDeallocNodeListElemLiveVeneersLoaded real pl := by
  unfold HashTableDeallocNodeListElemLiveVeneersLoaded
  exact liveVeneers_of_none_aux (fun o => o = 0x1c ∨ o = 0x28)
    fun _ h => by rcases h with rfl | rfl <;> assumption

theorem hashTableDeallocNodeListElemLiveVeneersLoaded_of_match
    {dtorOff nodeSize : Nat} {real : CodeAtom} {pl : LinkPlacement}
    {dtorSym : String} {dtorWeak : Bool}
    (hMatch : isHashTableDeallocNodeListElemAtom dtorOff nodeSize real dtorSym dtorWeak = true) :
    HashTableDeallocNodeListElemLiveVeneersLoaded real pl ⊢
      HashTableDeallocNodeListElemLiveVeneersLoaded
        (hashTableDeallocNodeListElemCanonAtom dtorOff nodeSize dtorWeak)
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableDeallocNodeListElemId real.id)
          (hashElemDtorSymMap dtorSym)) := by
  unfold HashTableDeallocNodeListElemLiveVeneersLoaded
  simp only [isHashTableDeallocNodeListElemAtom, Bool.and_eq_true, beq_iff_eq] at hMatch
  rcases hMatch with ⟨⟨_, hRels⟩, _⟩
  exact liveVeneers_of_retag0_aux (fun o => o = 0x1c ∨ o = 0x28)
    (by simp [hashAtomIdMap1, hashTableDeallocNodeListElemCanonAtom,
      canonHashTableDeallocNodeListElemId])
    hRels

end VerifiedLibraries.Libcxx.Hash
