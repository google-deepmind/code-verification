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
# Canonical Byte-Matched `CodeAtom` Templates for LLVM 22 `libc++` Hashing & `__hash_table`

Defines the canonical AArch64 `CodeAtom` templates, `by decide` byte/relocation matchers,
`pullPlacement0` transport lemmas, and live-veneer predicates for LLVM 22 `libc++` hashing and
`std::__1::__hash_table` (`string_view`-keyed) instantiations:
1. `murmurCityHash64CanonAtom`: `std::__1::__murmur2_or_cityhash<size_t, 64>::operator()`
   (`1076` B, `269` insns, `0` relocs).
2. `hashMemoryNoExcCanonAtom`: `-fno-exceptions` `std::__1::__hash_memory(const void*, size_t)`
   (`40` B, `10` insns, `1` `.call26` reloc at `+0x18` to `__murmur2_or_cityhash`).
3. `hashMemoryExcCanonAtom`: `-fexceptions` `std::__1::__hash_memory(const void*, size_t)`
   (`44` B, `11` insns, `2` `.call26` relocs: `+0x18` to `__murmur2_or_cityhash` and dead
   landing-pad call `+0x28` to `__clang_call_terminate`).
4. `hashTableFindCanonAtom`: non-const `std::__1::__hash_table::find(const string_view&)`
   (`260` B, `65` insns, `2` `.call26` relocs: `+0x3c` `__hash_memory`, `+0xbc` `bcmp`).
5. `hashTableFindConstCanonAtom`: const `std::__1::__hash_table::find(const string_view&) const`
   (`260` B, `65` insns, `2` `.call26` relocs: `+0x3c` `__hash_memory`, `+0xbc` `bcmp`).
6. `hashTableDoRehashUniqueCanonAtom`: `std::__1::__hash_table::__do_rehash<true>(size_t)`
   (`320` B, `80` insns, `4` `.call26` relocs: `+0x2c` `_Znwm`, `+0x50` `_ZdlPvm`, `+0x6c`
   `memset`, and dead `+0x13c` `__throw_bad_array_new_length`).
7. `hashTableDoRehashMultiCanonAtom`: `std::__1::__hash_table::__do_rehash<false>(size_t)`
   (`376` B, `94` insns, `5` `.call26` relocs: `+0x38` `_Znwm`, `+0x5c` `_ZdlPvm`, `+0x78`
   `memset`, `+0x124` `bcmp`, and dead `+0x174` `__throw_bad_array_new_length`).

All relocations across all seven templates are non-GOT `.sym` relocations (zero `.atom`
relocations). The `by decide` matchers parameterize over downstream inline-namespace ABI-tagged
symbol names (such as `B9nqn220108`, `B9nin220108`, or `B9nqe220108`) via `pullPlacement0`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace VerifiedLibraries.Libcxx.Hash

open Arm64 AtomSep AtomSep.ObjLink AtomSep.ABI.V2

/-! ## 1. Canonical Atom IDs & Default Mangled Symbol Names -/

/-- Canonical `AtomId` for `std::__1::__murmur2_or_cityhash<size_t, 64>::operator()`. -/
@[expose] def canonMurmurCityHash64Id : AtomId := AtomId.mk "libcxx_hash_canon" 4

/-- Canonical `AtomId` for `-fno-exceptions` `std::__1::__hash_memory(const void*, size_t)`. -/
@[expose] def canonHashMemoryNoExcId : AtomId := AtomId.mk "libcxx_hash_canon" 5

/-- Canonical `AtomId` for `-fexceptions` `std::__1::__hash_memory(const void*, size_t)`. -/
@[expose] def canonHashMemoryExcId : AtomId := AtomId.mk "libcxx_hash_canon" 6

/-- Canonical `AtomId` for non-const `std::__1::__hash_table::find(const string_view&)`. -/
@[expose] def canonHashTableFindId : AtomId := AtomId.mk "libcxx_hash_canon" 7

/-- Canonical `AtomId` for const `std::__1::__hash_table::find(const string_view&) const`. -/
@[expose] def canonHashTableFindConstId : AtomId := AtomId.mk "libcxx_hash_canon" 8

/-- Canonical `AtomId` for `std::__1::__hash_table::__do_rehash<true>(size_t)`. -/
@[expose] def canonHashTableDoRehashUniqueId : AtomId := AtomId.mk "libcxx_hash_canon" 9

/-- Canonical `AtomId` for `std::__1::__hash_table::__do_rehash<false>(size_t)`. -/
@[expose] def canonHashTableDoRehashMultiId : AtomId := AtomId.mk "libcxx_hash_canon" 10

/-- Canonical `-fno-exceptions` mangled symbol name for
    `std::__1::__murmur2_or_cityhash<size_t, 64>::operator()(const void*, size_t) const`. -/
@[expose] def stdMurmurCityHash64NoExcSym : String :=
  "_ZNKSt3__121__murmur2_or_cityhashImLm64EEclB9nqn220108EPKvm"

/-- Canonical `-fexceptions` mangled symbol name for
    `std::__1::__murmur2_or_cityhash<size_t, 64>::operator()(const void*, size_t) const`. -/
@[expose] def stdMurmurCityHash64ExcSym : String :=
  "_ZNKSt3__121__murmur2_or_cityhashImLm64EEclB9nqe220108EPKvm"

/-- Canonical mangled symbol name for `std::__1::__hash_memory(const void*, size_t)`. -/
@[expose] def stdHashMemorySym : String :=
  "_ZNSt3__113__hash_memoryEPKvm"

/-- Canonical mangled symbol name for `std::__throw_bad_array_new_length()`. -/
@[expose] def stdHashThrowBadArrayNewLengthSym : String :=
  "_ZSt28__throw_bad_array_new_lengthB9nqn220108v"

/-! ## 2. Canonical `CodeAtom` Templates -/

/-- Canonical `CodeAtom` (`1076` B, `269` insns, `0` relocs) for LLVM 22 `libc++`
    `std::__1::__murmur2_or_cityhash<size_t, 64>::operator()(const void*, size_t) const`. -/
@[expose] def murmurCityHash64CanonAtom : CodeAtom := {
  id := canonMurmurCityHash64Id,
  debugName := ".text._ZNKSt3__121__murmur2_or_cityhashImLm64EEclB9nqn220108EPKvm",
  align := 4,
  bytes := [
    0x5f#8, 0x80#8, 0x00#8, 0xf1#8, 0xe8#8, 0x02#8, 0x00#8, 0x54#8, 0x5f#8, 0x40#8, 0x00#8, 0xf1#8, 0xa8#8, 0x08#8, 0x00#8, 0x54#8,
    0x5f#8, 0x24#8, 0x00#8, 0xf1#8, 0x43#8, 0x1c#8, 0x00#8, 0x54#8, 0x28#8, 0x00#8, 0x02#8, 0x8b#8, 0x2b#8, 0xad#8, 0x85#8, 0xd2#8,
    0x2a#8, 0x00#8, 0x40#8, 0xf9#8, 0x08#8, 0x81#8, 0x5f#8, 0xf8#8, 0x0b#8, 0x67#8, 0xbd#8, 0xf2#8, 0x0b#8, 0x41#8, 0xdd#8, 0xf2#8,
    0x09#8, 0x01#8, 0x02#8, 0x8b#8, 0xeb#8, 0xbb#8, 0xf3#8, 0xf2#8, 0x29#8, 0x2d#8, 0xc2#8, 0x9a#8, 0x2a#8, 0x01#8, 0x0a#8, 0xca#8,
    0x4a#8, 0x7d#8, 0x0b#8, 0x9b#8, 0x29#8, 0xbd#8, 0x4a#8, 0xca#8, 0x29#8, 0x01#8, 0x0a#8, 0xca#8, 0x29#8, 0x7d#8, 0x0b#8, 0x9b#8,
    0x29#8, 0xbd#8, 0x49#8, 0xca#8, 0x29#8, 0x7d#8, 0x0b#8, 0x9b#8, 0x20#8, 0x01#8, 0x08#8, 0xca#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x29#8, 0x00#8, 0x02#8, 0x8b#8, 0x5f#8, 0x00#8, 0x01#8, 0xf1#8, 0x28#8, 0x0b#8, 0x00#8, 0x54#8, 0x2a#8, 0x2d#8, 0x7f#8, 0xa9#8,
    0xe8#8, 0x24#8, 0x86#8, 0xd2#8, 0x68#8, 0xf9#8, 0xb2#8, 0xf2#8, 0x2d#8, 0x38#8, 0x40#8, 0xa9#8, 0x88#8, 0x0b#8, 0xd9#8, 0xf2#8,
    0x32#8, 0x25#8, 0x7e#8, 0xa9#8, 0xa8#8, 0x74#8, 0xf8#8, 0xf2#8, 0x4c#8, 0x01#8, 0x02#8, 0x8b#8, 0x8c#8, 0x35#8, 0x08#8, 0x9b#8,
    0x2f#8, 0x34#8, 0x41#8, 0xa9#8, 0x52#8, 0x02#8, 0x0f#8, 0x8b#8, 0x6b#8, 0x01#8, 0x0d#8, 0x8b#8, 0x29#8, 0x01#8, 0x12#8, 0x8b#8,
    0x8e#8, 0x01#8, 0x0e#8, 0x8b#8, 0x90#8, 0x01#8, 0x0d#8, 0x8b#8, 0x8c#8, 0x95#8, 0xcc#8, 0x93#8, 0xd1#8, 0x1d#8, 0xce#8, 0x93#8,
    0x10#8, 0xd2#8, 0xd0#8, 0x93#8, 0xce#8, 0x01#8, 0x0f#8, 0x8b#8, 0xcf#8, 0x7d#8, 0xce#8, 0x93#8, 0x2a#8, 0x01#8, 0x0a#8, 0x8b#8,
    0x29#8, 0x1d#8, 0xc9#8, 0x93#8, 0x2c#8, 0x02#8, 0x0c#8, 0x8b#8, 0x51#8, 0x96#8, 0xd2#8, 0x93#8, 0x8c#8, 0x01#8, 0x10#8, 0x8b#8,
    0x70#8, 0x01#8, 0x12#8, 0x8b#8, 0x4b#8, 0x01#8, 0x0b#8, 0x8b#8, 0x8c#8, 0x01#8, 0x0f#8, 0x8b#8, 0x0f#8, 0xd2#8, 0xd0#8, 0x93#8,
    0xad#8, 0x01#8, 0x11#8, 0x8b#8, 0x4a#8, 0x7d#8, 0xca#8, 0x93#8, 0xa9#8, 0x01#8, 0x09#8, 0x8b#8, 0x6b#8, 0x01#8, 0x0c#8, 0x8b#8,
    0x29#8, 0x01#8, 0x0f#8, 0x8b#8, 0x6b#8, 0x7d#8, 0x08#8, 0x9b#8, 0x29#8, 0x01#8, 0x0a#8, 0x8b#8, 0xea#8, 0x09#8, 0x88#8, 0xd2#8,
    0x0a#8, 0xf2#8, 0xa5#8, 0xf2#8, 0xc9#8, 0x01#8, 0x09#8, 0x8b#8, 0x6a#8, 0x47#8, 0xcd#8, 0xf2#8, 0x2a#8, 0x5c#8, 0xf3#8, 0xf2#8,
    0x29#8, 0x2d#8, 0x0a#8, 0x9b#8, 0x29#8, 0xbd#8, 0x49#8, 0xca#8, 0x28#8, 0x31#8, 0x08#8, 0x9b#8, 0x29#8, 0x00#8, 0x00#8, 0x14#8,
    0x69#8, 0x4e#8, 0x9e#8, 0xd2#8, 0x28#8, 0x2c#8, 0x40#8, 0xa9#8, 0x09#8, 0xd3#8, 0xb7#8, 0xf2#8, 0x2a#8, 0x00#8, 0x02#8, 0x8b#8,
    0xee#8, 0xaa#8, 0x8c#8, 0xd2#8, 0xe9#8, 0xcd#8, 0xd6#8, 0xf2#8, 0x4a#8, 0x31#8, 0x7f#8, 0xa9#8, 0x49#8, 0x92#8, 0xf6#8, 0xf2#8,
    0xce#8, 0x13#8, 0xaa#8, 0xf2#8, 0x08#8, 0x7d#8, 0x09#8, 0x9b#8, 0xe9#8, 0x09#8, 0x88#8, 0xd2#8, 0xee#8, 0xf8#8, 0xda#8, 0xf2#8,
    0x09#8, 0xf2#8, 0xa5#8, 0xf2#8, 0x2e#8, 0x29#8, 0xf9#8, 0xf2#8, 0x69#8, 0x47#8, 0xcd#8, 0xf2#8, 0x29#8, 0x5c#8, 0xf3#8, 0xf2#8,
    0x89#8, 0x7d#8, 0x09#8, 0x9b#8, 0x0c#8, 0x01#8, 0x0b#8, 0xcb#8, 0x6b#8, 0x01#8, 0x0e#8, 0xca#8, 0xee#8, 0x24#8, 0x86#8, 0xd2#8,
    0x6e#8, 0xf9#8, 0xb2#8, 0xf2#8, 0x8c#8, 0xad#8, 0xcc#8, 0x93#8, 0x6b#8, 0x51#8, 0xcb#8, 0x93#8, 0x8e#8, 0x0b#8, 0xd9#8, 0xf2#8,
    0xae#8, 0x74#8, 0xf8#8, 0xf2#8, 0x4b#8, 0x00#8, 0x0b#8, 0x8b#8, 0x2d#8, 0x79#8, 0xc9#8, 0x93#8, 0x08#8, 0x01#8, 0x0b#8, 0x8b#8,
    0x08#8, 0x01#8, 0x09#8, 0xcb#8, 0xac#8, 0x01#8, 0x0c#8, 0x8b#8, 0x4a#8, 0x31#8, 0x0e#8, 0x9b#8, 0x49#8, 0x01#8, 0x08#8, 0xca#8,
    0x2a#8, 0xad#8, 0x85#8, 0xd2#8, 0x0a#8, 0x67#8, 0xbd#8, 0xf2#8, 0x0a#8, 0x41#8, 0xdd#8, 0xf2#8, 0xea#8, 0xbb#8, 0xf3#8, 0xf2#8,
    0x29#8, 0x7d#8, 0x0a#8, 0x9b#8, 0x08#8, 0xbd#8, 0x49#8, 0xca#8, 0x08#8, 0x01#8, 0x09#8, 0xca#8, 0x08#8, 0x7d#8, 0x0a#8, 0x9b#8,
    0x08#8, 0xbd#8, 0x48#8, 0xca#8, 0x00#8, 0x7d#8, 0x0a#8, 0x9b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x31#8, 0xad#8, 0x7c#8, 0xa9#8,
    0x28#8, 0xad#8, 0x85#8, 0xd2#8, 0x2d#8, 0x31#8, 0x7e#8, 0xa9#8, 0x08#8, 0x67#8, 0xbd#8, 0xf2#8, 0x08#8, 0x41#8, 0xdd#8, 0xf2#8,
    0x2f#8, 0x0d#8, 0x7f#8, 0xa9#8, 0x6a#8, 0x01#8, 0x02#8, 0x8b#8, 0xe8#8, 0xbb#8, 0xf3#8, 0xf2#8, 0x32#8, 0x01#8, 0x5c#8, 0xf8#8,
    0x8a#8, 0x01#8, 0x0a#8, 0xca#8, 0x20#8, 0x81#8, 0x5d#8, 0xf8#8, 0x69#8, 0x4e#8, 0x9e#8, 0xd2#8, 0x4a#8, 0x7d#8, 0x08#8, 0x9b#8,
    0x09#8, 0xd3#8, 0xb7#8, 0xf2#8, 0x52#8, 0x02#8, 0x02#8, 0x8b#8, 0xe9#8, 0xcd#8, 0xd6#8, 0xf2#8, 0x04#8, 0x00#8, 0x03#8, 0x8b#8,
    0x49#8, 0x92#8, 0xf6#8, 0xf2#8, 0xad#8, 0x01#8, 0x09#8, 0x8b#8, 0x8e#8, 0xbd#8, 0x4a#8, 0xca#8, 0x8c#8, 0x01#8, 0x0f#8, 0x8b#8,
    0xca#8, 0x01#8, 0x0a#8, 0xca#8, 0x2e#8, 0x04#8, 0x42#8, 0xf8#8, 0x4a#8, 0x7d#8, 0x08#8, 0x9b#8, 0x4a#8, 0xbd#8, 0x4a#8, 0xca#8,
    0x50#8, 0x7d#8, 0x08#8, 0x9b#8, 0x2a#8, 0x02#8, 0x0f#8, 0x8b#8, 0x31#8, 0x02#8, 0x0b#8, 0x8b#8, 0x4d#8, 0x01#8, 0x0d#8, 0x8b#8,
    0x0f#8, 0x00#8, 0x12#8, 0x8b#8, 0x0b#8, 0x38#8, 0x09#8, 0x9b#8, 0x4e#8, 0x02#8, 0x11#8, 0x8b#8, 0xac#8, 0x01#8, 0x0c#8, 0x8b#8,
    0xd1#8, 0xb1#8, 0xce#8, 0x93#8, 0xce#8, 0x01#8, 0x00#8, 0x8b#8, 0xa0#8, 0x01#8, 0x04#8, 0x8b#8, 0x84#8, 0xb1#8, 0xcc#8, 0x93#8,
    0x00#8, 0x54#8, 0xc0#8, 0x93#8, 0xef#8, 0x01#8, 0x10#8, 0x8b#8, 0x31#8, 0x02#8, 0x12#8, 0x8b#8, 0x52#8, 0x04#8, 0x00#8, 0xd1#8,
    0xef#8, 0x55#8, 0xcf#8, 0x93#8, 0x8d#8, 0x00#8, 0x0d#8, 0x8b#8, 0x52#8, 0xe6#8, 0x7a#8, 0x92#8, 0xad#8, 0x01#8, 0x00#8, 0x8b#8,
    0x31#8, 0x02#8, 0x0f#8, 0x8b#8, 0x8f#8, 0x01#8, 0x03#8, 0x8b#8, 0xec#8, 0x03#8, 0x12#8, 0xcb#8, 0x20#8, 0x48#8, 0x7e#8, 0xa9#8,
    0x6b#8, 0x01#8, 0x0e#8, 0x8b#8, 0x10#8, 0x02#8, 0x0f#8, 0x8b#8, 0x6b#8, 0x01#8, 0x0a#8, 0x8b#8, 0x20#8, 0x02#8, 0x09#8, 0x9b#8,
    0x10#8, 0x86#8, 0xd0#8, 0x93#8, 0x22#8, 0x0c#8, 0x41#8, 0xa9#8, 0x6b#8, 0x01#8, 0x12#8, 0x8b#8, 0x4a#8, 0x01#8, 0x11#8, 0x8b#8,
    0x8c#8, 0x01#8, 0x01#8, 0xb1#8, 0x71#8, 0x95#8, 0xcb#8, 0x93#8, 0x0b#8, 0x7e#8, 0x09#8, 0x9b#8, 0x25#8, 0x40#8, 0x40#8, 0xa9#8,
    0x4a#8, 0x01#8, 0x02#8, 0x8b#8, 0x4a#8, 0xa9#8, 0xca#8, 0x93#8, 0x31#8, 0x7e#8, 0x09#8, 0x9b#8, 0x0f#8, 0x00#8, 0x0f#8, 0x8b#8,
    0x0e#8, 0x02#8, 0x0e#8, 0x8b#8, 0x4a#8, 0x39#8, 0x09#8, 0x9b#8, 0xa5#8, 0x01#8, 0x05#8, 0x8b#8, 0x24#8, 0x38#8, 0x7f#8, 0xa9#8,
    0x65#8, 0x01#8, 0x05#8, 0x8b#8, 0x02#8, 0x02#8, 0x02#8, 0x8b#8, 0x21#8, 0x00#8, 0x01#8, 0x91#8, 0x30#8, 0x02#8, 0x0d#8, 0xca#8,
    0xa2#8, 0x00#8, 0x02#8, 0x8b#8, 0x52#8, 0x02#8, 0x04#8, 0x8b#8, 0xef#8, 0x01#8, 0x0e#8, 0x8b#8, 0x91#8, 0x00#8, 0x05#8, 0x8b#8,
    0x0d#8, 0x00#8, 0x12#8, 0x8b#8, 0xef#8, 0x01#8, 0x10#8, 0x8b#8, 0x51#8, 0x01#8, 0x11#8, 0x8b#8, 0xb2#8, 0xb1#8, 0xcd#8, 0x93#8,
    0xef#8, 0x55#8, 0xcf#8, 0x93#8, 0x31#8, 0x02#8, 0x03#8, 0x8b#8, 0x44#8, 0xb0#8, 0xc2#8, 0x93#8, 0xae#8, 0x01#8, 0x0e#8, 0x8b#8,
    0x4d#8, 0x02#8, 0x00#8, 0x8b#8, 0x32#8, 0x56#8, 0xd1#8, 0x93#8, 0xb1#8, 0x01#8, 0x0f#8, 0x8b#8, 0x8d#8, 0x00#8, 0x05#8, 0x8b#8,
    0x4f#8, 0x00#8, 0x03#8, 0x8b#8, 0xad#8, 0x01#8, 0x12#8, 0x8b#8, 0xa1#8, 0xfa#8, 0xff#8, 0x54#8, 0xec#8, 0x01#8, 0x0e#8, 0xca#8,
    0xae#8, 0x01#8, 0x11#8, 0xca#8, 0x4a#8, 0xbd#8, 0x4a#8, 0xca#8, 0x8c#8, 0x7d#8, 0x08#8, 0x9b#8, 0xce#8, 0x7d#8, 0x08#8, 0x9b#8,
    0x49#8, 0x41#8, 0x09#8, 0x9b#8, 0xef#8, 0xbd#8, 0x4c#8, 0xca#8, 0xad#8, 0xbd#8, 0x4e#8, 0xca#8, 0xec#8, 0x01#8, 0x0c#8, 0xca#8,
    0x8c#8, 0x7d#8, 0x08#8, 0x9b#8, 0xad#8, 0x01#8, 0x0e#8, 0xca#8, 0xad#8, 0x7d#8, 0x08#8, 0x9b#8, 0x8a#8, 0xbd#8, 0x4c#8, 0xca#8,
    0xac#8, 0xbd#8, 0x4d#8, 0xca#8, 0x49#8, 0x25#8, 0x08#8, 0x9b#8, 0x8a#8, 0x2d#8, 0x08#8, 0x9b#8, 0x49#8, 0x01#8, 0x09#8, 0xca#8,
    0x29#8, 0x7d#8, 0x08#8, 0x9b#8, 0x4a#8, 0xbd#8, 0x49#8, 0xca#8, 0x49#8, 0x01#8, 0x09#8, 0xca#8, 0x29#8, 0x7d#8, 0x08#8, 0x9b#8,
    0x29#8, 0xbd#8, 0x49#8, 0xca#8, 0x20#8, 0x7d#8, 0x08#8, 0x9b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x5f#8, 0x10#8, 0x00#8, 0xf1#8,
    0xe3#8, 0x01#8, 0x00#8, 0x54#8, 0x28#8, 0x00#8, 0x40#8, 0xb9#8, 0x29#8, 0x00#8, 0x02#8, 0x8b#8, 0x2a#8, 0xad#8, 0x85#8, 0xd2#8,
    0x29#8, 0xc1#8, 0x5f#8, 0xb8#8, 0x0a#8, 0x67#8, 0xbd#8, 0xf2#8, 0x08#8, 0x71#8, 0x1d#8, 0x53#8, 0x0a#8, 0x41#8, 0xdd#8, 0xf2#8,
    0xea#8, 0xbb#8, 0xf3#8, 0xf2#8, 0x48#8, 0x00#8, 0x08#8, 0x8b#8, 0x08#8, 0x01#8, 0x09#8, 0xca#8, 0x08#8, 0x7d#8, 0x0a#8, 0x9b#8,
    0x29#8, 0xbd#8, 0x48#8, 0xca#8, 0x28#8, 0x01#8, 0x08#8, 0xca#8, 0x79#8, 0xff#8, 0xff#8, 0x17#8, 0xe0#8, 0x09#8, 0x88#8, 0xd2#8,
    0x00#8, 0xf2#8, 0xa5#8, 0xf2#8, 0x60#8, 0x47#8, 0xcd#8, 0xf2#8, 0x20#8, 0x5c#8, 0xf3#8, 0xf2#8, 0x62#8, 0xfd#8, 0xff#8, 0xb4#8,
    0x48#8, 0xfc#8, 0x41#8, 0xd3#8, 0x2a#8, 0x00#8, 0x02#8, 0x8b#8, 0x29#8, 0x00#8, 0x40#8, 0x39#8, 0x4a#8, 0xf1#8, 0x5f#8, 0x38#8,
    0x28#8, 0x68#8, 0x68#8, 0x38#8, 0x28#8, 0x21#8, 0x08#8, 0xaa#8, 0x49#8, 0x08#8, 0x0a#8, 0xaa#8, 0xea#8, 0xaa#8, 0x8c#8, 0xd2#8,
    0xca#8, 0x13#8, 0xaa#8, 0xf2#8, 0xea#8, 0xf8#8, 0xda#8, 0xf2#8, 0x08#8, 0x7d#8, 0x00#8, 0x9b#8, 0x2a#8, 0x29#8, 0xf9#8, 0xf2#8,
    0x29#8, 0x7d#8, 0x0a#8, 0x9b#8, 0x28#8, 0x01#8, 0x08#8, 0xca#8, 0x08#8, 0xbd#8, 0x48#8, 0xca#8, 0x00#8, 0x7d#8, 0x00#8, 0x9b#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := []
}

/-- Canonical `CodeAtom` (`40` B, `10` insns, `1` non-GOT `.sym` reloc) for LLVM 22 `libc++`
    `-fno-exceptions` `std::__1::__hash_memory(const void*, size_t)`. -/
@[expose] def hashMemoryNoExcCanonAtom : CodeAtom := {
  id := canonHashMemoryNoExcId,
  debugName := ".text._ZNSt3__113__hash_memoryEPKvm",
  align := 4,
  bytes := [
    0xff#8, 0x83#8, 0x00#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x01#8, 0xa9#8, 0xfd#8, 0x43#8, 0x00#8, 0x91#8, 0xe2#8, 0x03#8, 0x01#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0xa0#8, 0x07#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfd#8, 0x7b#8, 0x41#8, 0xa9#8,
    0xff#8, 0x83#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
    { offset := 0x18, kind := .call26, target := .sym "_ZNKSt3__121__murmur2_or_cityhashImLm64EEclB9nqn220108EPKvm" true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`44` B, `11` insns, `2` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `-fexceptions` `std::__1::__hash_memory(const void*, size_t)`. -/
@[expose] def hashMemoryExcCanonAtom : CodeAtom := {
  id := canonHashMemoryExcId,
  debugName := ".text._ZNSt3__113__hash_memoryEPKvm.eh",
  align := 4,
  bytes := [
    0xff#8, 0x83#8, 0x00#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x01#8, 0xa9#8, 0xfd#8, 0x43#8, 0x00#8, 0x91#8, 0xe2#8, 0x03#8, 0x01#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0xa0#8, 0x07#8, 0x00#8, 0xd1#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfd#8, 0x7b#8, 0x41#8, 0xa9#8,
    0xff#8, 0x83#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x18, kind := .call26, target := .sym "_ZNKSt3__121__murmur2_or_cityhashImLm64EEclB9nqe220108EPKvm" true, addend := 0 },
    { offset := 0x28, kind := .call26, target := .sym "__clang_call_terminate" true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`260` B, `65` insns, `2` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    non-const `std::__1::__hash_table::find(const string_view&)`. -/
@[expose] def hashTableFindCanonAtom : CodeAtom := {
  id := canonHashTableFindId,
  debugName := ".text._ZNSt3__112__hash_tableI11string_viewE4findERKS1_",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0x18#8, 0x04#8, 0x40#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
    0xf6#8, 0x57#8, 0x03#8, 0xa9#8, 0xf6#8, 0x03#8, 0x1f#8, 0xaa#8, 0xfa#8, 0x67#8, 0x01#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x04#8, 0xa9#8,
    0x58#8, 0x06#8, 0x00#8, 0xb4#8, 0x08#8, 0x0c#8, 0x40#8, 0xf9#8, 0xf7#8, 0x03#8, 0x00#8, 0xaa#8, 0xe8#8, 0x05#8, 0x00#8, 0xb4#8,
    0x33#8, 0x50#8, 0x40#8, 0xa9#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x19#8, 0x07#8, 0x00#8, 0xd1#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x1f#8, 0x03#8, 0x19#8, 0xea#8, 0xe0#8, 0x00#8, 0x00#8, 0x54#8,
    0xbf#8, 0x02#8, 0x18#8, 0xeb#8, 0xfa#8, 0x03#8, 0x15#8, 0xaa#8, 0xa3#8, 0x00#8, 0x00#8, 0x54#8, 0xa8#8, 0x0a#8, 0xd8#8, 0x9a#8,
    0x1a#8, 0xd5#8, 0x18#8, 0x9b#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8, 0xba#8, 0x02#8, 0x19#8, 0x8a#8, 0xe8#8, 0x02#8, 0x40#8, 0xf9#8,
    0x08#8, 0x79#8, 0x7a#8, 0xf8#8, 0x88#8, 0x03#8, 0x00#8, 0xb4#8, 0x16#8, 0x01#8, 0x40#8, 0xf9#8, 0xf6#8, 0x00#8, 0x00#8, 0xb5#8,
    0x1a#8, 0x00#8, 0x00#8, 0x14#8, 0x08#8, 0x01#8, 0x19#8, 0x8a#8, 0x1f#8, 0x01#8, 0x1a#8, 0xeb#8, 0xc1#8, 0x02#8, 0x00#8, 0x54#8,
    0xd6#8, 0x02#8, 0x40#8, 0xf9#8, 0xb6#8, 0x02#8, 0x00#8, 0xb4#8, 0xc8#8, 0x06#8, 0x40#8, 0xf9#8, 0x1f#8, 0x01#8, 0x15#8, 0xeb#8,
    0x41#8, 0x01#8, 0x00#8, 0x54#8, 0xc8#8, 0x0e#8, 0x40#8, 0xf9#8, 0x1f#8, 0x01#8, 0x14#8, 0xeb#8, 0x21#8, 0xff#8, 0xff#8, 0x54#8,
    0xc0#8, 0x0a#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0xe2#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x80#8, 0xfe#8, 0xff#8, 0x35#8, 0x09#8, 0x00#8, 0x00#8, 0x14#8, 0x1f#8, 0x03#8, 0x19#8, 0xea#8, 0xc0#8, 0xfd#8, 0xff#8, 0x54#8,
    0x1f#8, 0x01#8, 0x18#8, 0xeb#8, 0xa3#8, 0xfd#8, 0xff#8, 0x54#8, 0x09#8, 0x09#8, 0xd8#8, 0x9a#8, 0x28#8, 0xa1#8, 0x18#8, 0x9b#8,
    0xea#8, 0xff#8, 0xff#8, 0x17#8, 0xf6#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8,
    0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfa#8, 0x67#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
    { offset := 0x3c, kind := .call26, target := .sym "_ZNSt3__113__hash_memoryEPKvm" false, addend := 0 },
    { offset := 0xbc, kind := .call26, target := .sym "bcmp" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`260` B, `65` insns, `2` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    const `std::__1::__hash_table::find(const string_view&) const`. -/
@[expose] def hashTableFindConstCanonAtom : CodeAtom := {
  id := canonHashTableFindConstId,
  debugName := ".text._ZNKSt3__112__hash_tableI11string_viewE4findERKS1_",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0x18#8, 0x04#8, 0x40#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
    0xf6#8, 0x57#8, 0x03#8, 0xa9#8, 0xf6#8, 0x03#8, 0x1f#8, 0xaa#8, 0xfa#8, 0x67#8, 0x01#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x04#8, 0xa9#8,
    0x58#8, 0x06#8, 0x00#8, 0xb4#8, 0x08#8, 0x0c#8, 0x40#8, 0xf9#8, 0xf7#8, 0x03#8, 0x00#8, 0xaa#8, 0xe8#8, 0x05#8, 0x00#8, 0xb4#8,
    0x33#8, 0x50#8, 0x40#8, 0xa9#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x19#8, 0x07#8, 0x00#8, 0xd1#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x1f#8, 0x03#8, 0x19#8, 0xea#8, 0xe0#8, 0x00#8, 0x00#8, 0x54#8,
    0xbf#8, 0x02#8, 0x18#8, 0xeb#8, 0xfa#8, 0x03#8, 0x15#8, 0xaa#8, 0xa3#8, 0x00#8, 0x00#8, 0x54#8, 0xa8#8, 0x0a#8, 0xd8#8, 0x9a#8,
    0x1a#8, 0xd5#8, 0x18#8, 0x9b#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8, 0xba#8, 0x02#8, 0x19#8, 0x8a#8, 0xe8#8, 0x02#8, 0x40#8, 0xf9#8,
    0x08#8, 0x79#8, 0x7a#8, 0xf8#8, 0x88#8, 0x03#8, 0x00#8, 0xb4#8, 0x16#8, 0x01#8, 0x40#8, 0xf9#8, 0xf6#8, 0x00#8, 0x00#8, 0xb5#8,
    0x1a#8, 0x00#8, 0x00#8, 0x14#8, 0x08#8, 0x01#8, 0x19#8, 0x8a#8, 0x1f#8, 0x01#8, 0x1a#8, 0xeb#8, 0xc1#8, 0x02#8, 0x00#8, 0x54#8,
    0xd6#8, 0x02#8, 0x40#8, 0xf9#8, 0xb6#8, 0x02#8, 0x00#8, 0xb4#8, 0xc8#8, 0x06#8, 0x40#8, 0xf9#8, 0xbf#8, 0x02#8, 0x08#8, 0xeb#8,
    0x41#8, 0x01#8, 0x00#8, 0x54#8, 0xc8#8, 0x0e#8, 0x40#8, 0xf9#8, 0x1f#8, 0x01#8, 0x14#8, 0xeb#8, 0x21#8, 0xff#8, 0xff#8, 0x54#8,
    0xc0#8, 0x0a#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0xe2#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x80#8, 0xfe#8, 0xff#8, 0x35#8, 0x09#8, 0x00#8, 0x00#8, 0x14#8, 0x1f#8, 0x03#8, 0x19#8, 0xea#8, 0xc0#8, 0xfd#8, 0xff#8, 0x54#8,
    0x1f#8, 0x01#8, 0x18#8, 0xeb#8, 0xa3#8, 0xfd#8, 0xff#8, 0x54#8, 0x09#8, 0x09#8, 0xd8#8, 0x9a#8, 0x28#8, 0xa1#8, 0x18#8, 0x9b#8,
    0xea#8, 0xff#8, 0xff#8, 0x17#8, 0xf6#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8,
    0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfa#8, 0x67#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
    { offset := 0x3c, kind := .call26, target := .sym "_ZNSt3__113__hash_memoryEPKvm" false, addend := 0 },
    { offset := 0xbc, kind := .call26, target := .sym "bcmp" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`320` B, `80` insns, `4` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `std::__1::__hash_table::__do_rehash<true>(size_t)`. -/
@[expose] def hashTableDoRehashUniqueCanonAtom : CodeAtom := {
  id := canonHashTableDoRehashUniqueId,
  debugName := ".text._ZNSt3__112__hash_tableI11string_viewE11__do_rehashILb1EEEvEm",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbd#8, 0xa9#8, 0xf6#8, 0x57#8, 0x01#8, 0xa9#8, 0x36#8, 0xf0#8, 0x7d#8, 0xd3#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8,
    0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xe1#8, 0x00#8, 0x00#8, 0xb4#8,
    0x68#8, 0xfe#8, 0x7d#8, 0xd3#8, 0xc8#8, 0x08#8, 0x00#8, 0xb5#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe8#8, 0x03#8, 0x00#8, 0xaa#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xa0#8, 0x02#8, 0x40#8, 0xf9#8,
    0xa8#8, 0x02#8, 0x00#8, 0xf9#8, 0x80#8, 0x00#8, 0x00#8, 0xb4#8, 0xa8#8, 0x06#8, 0x40#8, 0xf9#8, 0x01#8, 0xf1#8, 0x7d#8, 0xd3#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb3#8, 0x06#8, 0x00#8, 0xf9#8, 0xb3#8, 0x02#8, 0x00#8, 0xb4#8, 0xb4#8, 0x02#8, 0x40#8, 0xf9#8,
    0xe1#8, 0x03#8, 0x1f#8, 0x2a#8, 0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xa9#8, 0x0e#8, 0x41#8, 0xf8#8, 0xc9#8, 0x01#8, 0x00#8, 0xb4#8, 0x68#8, 0x06#8, 0x00#8, 0xd1#8, 0x2a#8, 0x05#8, 0x40#8, 0xf9#8,
    0x7f#8, 0x02#8, 0x08#8, 0xea#8, 0xc0#8, 0x00#8, 0x00#8, 0x54#8, 0x5f#8, 0x01#8, 0x13#8, 0xeb#8, 0xa3#8, 0x00#8, 0x00#8, 0x54#8,
    0x4b#8, 0x09#8, 0xd3#8, 0x9a#8, 0x6a#8, 0xa9#8, 0x13#8, 0x9b#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8, 0x4a#8, 0x01#8, 0x08#8, 0x8a#8,
    0x95#8, 0x7a#8, 0x2a#8, 0xf8#8, 0x2b#8, 0x01#8, 0x40#8, 0xf9#8, 0x4b#8, 0x01#8, 0x00#8, 0xb5#8, 0xf4#8, 0x4f#8, 0x42#8, 0xa9#8,
    0xf6#8, 0x57#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc3#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xec#8, 0x03#8, 0x0a#8, 0xaa#8,
    0xe9#8, 0x03#8, 0x0b#8, 0xaa#8, 0x6b#8, 0x01#8, 0x40#8, 0xf9#8, 0xea#8, 0x03#8, 0x0c#8, 0xaa#8, 0x0b#8, 0xff#8, 0xff#8, 0xb4#8,
    0x6c#8, 0x05#8, 0x40#8, 0xf9#8, 0x7f#8, 0x02#8, 0x08#8, 0xea#8, 0x00#8, 0x01#8, 0x00#8, 0x54#8, 0x9f#8, 0x01#8, 0x13#8, 0xeb#8,
    0x63#8, 0x00#8, 0x00#8, 0x54#8, 0x8d#8, 0x09#8, 0xd3#8, 0x9a#8, 0xac#8, 0xb1#8, 0x13#8, 0x9b#8, 0x9f#8, 0x01#8, 0x0a#8, 0xeb#8,
    0x60#8, 0xfe#8, 0xff#8, 0x54#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8, 0x8c#8, 0x01#8, 0x08#8, 0x8a#8, 0x9f#8, 0x01#8, 0x0a#8, 0xeb#8,
    0xe0#8, 0xfd#8, 0xff#8, 0x54#8, 0x8d#8, 0x7a#8, 0x6c#8, 0xf8#8, 0x6d#8, 0x01#8, 0x00#8, 0xb4#8, 0x6d#8, 0x01#8, 0x40#8, 0xf9#8,
    0x2d#8, 0x01#8, 0x00#8, 0xf9#8, 0x8d#8, 0x7a#8, 0x6c#8, 0xf8#8, 0xad#8, 0x01#8, 0x40#8, 0xf9#8, 0x6d#8, 0x01#8, 0x00#8, 0xf9#8,
    0x8d#8, 0x7a#8, 0x6c#8, 0xf8#8, 0xec#8, 0x03#8, 0x0a#8, 0xaa#8, 0xab#8, 0x01#8, 0x00#8, 0xf9#8, 0xeb#8, 0x03#8, 0x09#8, 0xaa#8,
    0xe4#8, 0xff#8, 0xff#8, 0x17#8, 0x89#8, 0x7a#8, 0x2c#8, 0xf8#8, 0xe2#8, 0xff#8, 0xff#8, 0x17#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x2c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x50, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x6c, kind := .call26, target := .sym "memset" false, addend := 0 },
    { offset := 0x13c, kind := .call26, target := .sym "_ZSt28__throw_bad_array_new_lengthB9nqn220108v" true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`376` B, `94` insns, `5` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `std::__1::__hash_table::__do_rehash<false>(size_t)`. -/
@[expose] def hashTableDoRehashMultiCanonAtom : CodeAtom := {
  id := canonHashTableDoRehashMultiId,
  debugName := ".text._ZNSt3__112__hash_tableI11string_viewE11__do_rehashILb0EEEvEm",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xba#8, 0xa9#8, 0xf6#8, 0x57#8, 0x04#8, 0xa9#8, 0x36#8, 0xf0#8, 0x7d#8, 0xd3#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8,
    0xf4#8, 0x4f#8, 0x05#8, 0xa9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xfb#8, 0x0b#8, 0x00#8, 0xf9#8,
    0xfa#8, 0x67#8, 0x02#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x03#8, 0xa9#8, 0xe1#8, 0x00#8, 0x00#8, 0xb4#8, 0x68#8, 0xfe#8, 0x7d#8, 0xd3#8,
    0x28#8, 0x0a#8, 0x00#8, 0xb5#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x03#8, 0x00#8, 0xaa#8,
    0x02#8, 0x00#8, 0x00#8, 0x14#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xa0#8, 0x02#8, 0x40#8, 0xf9#8, 0xa8#8, 0x02#8, 0x00#8, 0xf9#8,
    0x80#8, 0x00#8, 0x00#8, 0xb4#8, 0xa8#8, 0x06#8, 0x40#8, 0xf9#8, 0x01#8, 0xf1#8, 0x7d#8, 0xd3#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xb3#8, 0x06#8, 0x00#8, 0xf9#8, 0xb3#8, 0x07#8, 0x00#8, 0xb4#8, 0xb4#8, 0x02#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x1f#8, 0x2a#8,
    0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb6#8, 0x0e#8, 0x41#8, 0xf8#8,
    0xd6#8, 0x06#8, 0x00#8, 0xb4#8, 0x77#8, 0x06#8, 0x00#8, 0xd1#8, 0xd8#8, 0x06#8, 0x40#8, 0xf9#8, 0x7f#8, 0x02#8, 0x17#8, 0xea#8,
    0xc0#8, 0x00#8, 0x00#8, 0x54#8, 0x1f#8, 0x03#8, 0x13#8, 0xeb#8, 0xa3#8, 0x00#8, 0x00#8, 0x54#8, 0x08#8, 0x0b#8, 0xd3#8, 0x9a#8,
    0x18#8, 0xe1#8, 0x13#8, 0x9b#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8, 0x18#8, 0x03#8, 0x17#8, 0x8a#8, 0x95#8, 0x7a#8, 0x38#8, 0xf8#8,
    0x02#8, 0x00#8, 0x00#8, 0x14#8, 0xf6#8, 0x03#8, 0x15#8, 0xaa#8, 0xd5#8, 0x02#8, 0x40#8, 0xf9#8, 0xf5#8, 0x04#8, 0x00#8, 0xb4#8,
    0xb9#8, 0x06#8, 0x40#8, 0xf9#8, 0x7f#8, 0x02#8, 0x17#8, 0xea#8, 0x00#8, 0x01#8, 0x00#8, 0x54#8, 0x3f#8, 0x03#8, 0x13#8, 0xeb#8,
    0x63#8, 0x00#8, 0x00#8, 0x54#8, 0x28#8, 0x0b#8, 0xd3#8, 0x9a#8, 0x19#8, 0xe5#8, 0x13#8, 0x9b#8, 0x3f#8, 0x03#8, 0x18#8, 0xeb#8,
    0xa0#8, 0xfe#8, 0xff#8, 0x54#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8, 0x39#8, 0x03#8, 0x17#8, 0x8a#8, 0x3f#8, 0x03#8, 0x18#8, 0xeb#8,
    0x20#8, 0xfe#8, 0xff#8, 0x54#8, 0x88#8, 0x7a#8, 0x79#8, 0xf8#8, 0xfb#8, 0x03#8, 0x15#8, 0xaa#8, 0x68#8, 0x02#8, 0x00#8, 0xb4#8,
    0xfa#8, 0x03#8, 0x1b#8, 0xaa#8, 0x7b#8, 0x03#8, 0x40#8, 0xf9#8, 0x3b#8, 0x01#8, 0x00#8, 0xb4#8, 0xa2#8, 0x0e#8, 0x40#8, 0xf9#8,
    0x68#8, 0x0f#8, 0x40#8, 0xf9#8, 0x5f#8, 0x00#8, 0x08#8, 0xeb#8, 0xa1#8, 0x00#8, 0x00#8, 0x54#8, 0x61#8, 0x0b#8, 0x40#8, 0xf9#8,
    0xa0#8, 0x0a#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc0#8, 0xfe#8, 0xff#8, 0x34#8, 0xdb#8, 0x02#8, 0x00#8, 0xf9#8,
    0x88#8, 0x7a#8, 0x79#8, 0xf8#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x48#8, 0x03#8, 0x00#8, 0xf9#8, 0x88#8, 0x7a#8, 0x79#8, 0xf8#8,
    0x15#8, 0x01#8, 0x00#8, 0xf9#8, 0xdd#8, 0xff#8, 0xff#8, 0x17#8, 0x96#8, 0x7a#8, 0x39#8, 0xf8#8, 0xf6#8, 0x03#8, 0x15#8, 0xaa#8,
    0xf8#8, 0x03#8, 0x19#8, 0xaa#8, 0xd9#8, 0xff#8, 0xff#8, 0x17#8, 0xf4#8, 0x4f#8, 0x45#8, 0xa9#8, 0xfb#8, 0x0b#8, 0x40#8, 0xf9#8,
    0xf6#8, 0x57#8, 0x44#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc6#8, 0xa8#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x38, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x5c, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x78, kind := .call26, target := .sym "memset" false, addend := 0 },
    { offset := 0x124, kind := .call26, target := .sym "bcmp" false, addend := 0 },
    { offset := 0x174, kind := .call26, target := .sym "_ZSt28__throw_bad_array_new_lengthB9nqn220108v" true, addend := 0 }
  ]
}

/-! ## 3. Canonical Byte-Length & Non-GOT Relocation Sanity Theorems -/

theorem murmurCityHash64CanonAtom_bytes_length :
    murmurCityHash64CanonAtom.bytes.length = 1076 := by decide

theorem hashMemoryNoExcCanonAtom_bytes_length :
    hashMemoryNoExcCanonAtom.bytes.length = 40 := by decide

theorem hashMemoryExcCanonAtom_bytes_length :
    hashMemoryExcCanonAtom.bytes.length = 44 := by decide

theorem hashTableFindCanonAtom_bytes_length :
    hashTableFindCanonAtom.bytes.length = 260 := by decide

theorem hashTableFindConstCanonAtom_bytes_length :
    hashTableFindConstCanonAtom.bytes.length = 260 := by decide

theorem hashTableDoRehashUniqueCanonAtom_bytes_length :
    hashTableDoRehashUniqueCanonAtom.bytes.length = 320 := by decide

theorem hashTableDoRehashMultiCanonAtom_bytes_length :
    hashTableDoRehashMultiCanonAtom.bytes.length = 376 := by decide

/-- All relocations of `murmurCityHash64CanonAtom` are non-GOT. -/
theorem murmurCityHash64CanonAtom_nonGot :
    nonGotRelocs murmurCityHash64CanonAtom.relocs = true := by decide

/-- All relocations of `hashMemoryNoExcCanonAtom` are non-GOT. -/
theorem hashMemoryNoExcCanonAtom_nonGot :
    nonGotRelocs hashMemoryNoExcCanonAtom.relocs = true := by decide

/-- All relocations of `hashMemoryExcCanonAtom` are non-GOT. -/
theorem hashMemoryExcCanonAtom_nonGot :
    nonGotRelocs hashMemoryExcCanonAtom.relocs = true := by decide

/-- All relocations of `hashTableFindCanonAtom` are non-GOT. -/
theorem hashTableFindCanonAtom_nonGot :
    nonGotRelocs hashTableFindCanonAtom.relocs = true := by decide

/-- All relocations of `hashTableFindConstCanonAtom` are non-GOT. -/
theorem hashTableFindConstCanonAtom_nonGot :
    nonGotRelocs hashTableFindConstCanonAtom.relocs = true := by decide

/-- All relocations of `hashTableDoRehashUniqueCanonAtom` are non-GOT. -/
theorem hashTableDoRehashUniqueCanonAtom_nonGot :
    nonGotRelocs hashTableDoRehashUniqueCanonAtom.relocs = true := by decide

/-- All relocations of `hashTableDoRehashMultiCanonAtom` are non-GOT. -/
theorem hashTableDoRehashMultiCanonAtom_nonGot :
    nonGotRelocs hashTableDoRehashMultiCanonAtom.relocs = true := by decide

/-! ## 4. Placement Maps & Decidable (`by decide`) Atom Matchers -/

/-- Rebind a single canonical `AtomId` (`canonId ↦ realId`), fixing all others. -/
@[expose] def hashAtomIdMap1 (canonId realId : AtomId) (id : AtomId) : AtomId :=
  if id == canonId then realId else id

/-- Remap the canonical `-fno-exceptions` `__murmur2_or_cityhash` symbol name to a downstream
    binary's symbol name (supporting arbitrary LLVM inline-namespace ABI tags). -/
@[expose] def hashMemoryNoExcSymMap (murmurSym : String) (s : String) : String :=
  if s == stdMurmurCityHash64NoExcSym then murmurSym else s

/-- Remap the canonical `-fexceptions` `__murmur2_or_cityhash` symbol name to a downstream
    binary's symbol name (supporting arbitrary LLVM inline-namespace ABI tags). -/
@[expose] def hashMemoryExcSymMap (murmurSym : String) (s : String) : String :=
  if s == stdMurmurCityHash64ExcSym then murmurSym else s

/-- Remap the canonical `__throw_bad_array_new_length` symbol name to a downstream binary's
    symbol name (supporting arbitrary LLVM inline-namespace ABI tags). -/
@[expose] def hashRehashSymMap (throwBadArraySym : String) (s : String) : String :=
  if s == stdHashThrowBadArrayNewLengthSym then throwBadArraySym else s

/-- Decidable (`by decide`) matcher for `std::__1::__murmur2_or_cityhash<size_t, 64>::operator()`. -/
@[expose] def isMurmurCityHash64Atom (atom : CodeAtom) : Bool :=
  atom.bytes == murmurCityHash64CanonAtom.bytes &&
  atom.relocs.isEmpty &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `-fno-exceptions` `std::__1::__hash_memory` calling
    `murmurSym`. -/
@[expose] def isHashMemoryNoExcAtom (atom : CodeAtom)
    (murmurSym : String := stdMurmurCityHash64NoExcSym) : Bool :=
  let idMap := hashAtomIdMap1 canonHashMemoryNoExcId atom.id
  let symMap := hashMemoryNoExcSymMap murmurSym
  atom.bytes == hashMemoryNoExcCanonAtom.bytes &&
  atom.relocs == hashMemoryNoExcCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `-fexceptions` `std::__1::__hash_memory` calling
    `murmurSym` (with dead `__clang_call_terminate` landing-pad call at `+0x28`). -/
@[expose] def isHashMemoryExcAtom (atom : CodeAtom)
    (murmurSym : String := stdMurmurCityHash64ExcSym) : Bool :=
  let idMap := hashAtomIdMap1 canonHashMemoryExcId atom.id
  let symMap := hashMemoryExcSymMap murmurSym
  atom.bytes == hashMemoryExcCanonAtom.bytes &&
  atom.relocs == hashMemoryExcCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for non-const `std::__1::__hash_table::find(const string_view&)`. -/
@[expose] def isHashTableFindAtom (atom : CodeAtom) : Bool :=
  let idMap := hashAtomIdMap1 canonHashTableFindId atom.id
  atom.bytes == hashTableFindCanonAtom.bytes &&
  atom.relocs == hashTableFindCanonAtom.relocs.map (remapReloc0 idMap id) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for const `std::__1::__hash_table::find(const string_view&) const`. -/
@[expose] def isHashTableFindConstAtom (atom : CodeAtom) : Bool :=
  let idMap := hashAtomIdMap1 canonHashTableFindConstId atom.id
  atom.bytes == hashTableFindConstCanonAtom.bytes &&
  atom.relocs == hashTableFindConstCanonAtom.relocs.map (remapReloc0 idMap id) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `std::__1::__hash_table::__do_rehash<true>(size_t)`
    calling `throwBadArraySym` on the dead overflow path. -/
@[expose] def isHashTableDoRehashUniqueAtom (atom : CodeAtom)
    (throwBadArraySym : String := stdHashThrowBadArrayNewLengthSym) : Bool :=
  let idMap := hashAtomIdMap1 canonHashTableDoRehashUniqueId atom.id
  let symMap := hashRehashSymMap throwBadArraySym
  atom.bytes == hashTableDoRehashUniqueCanonAtom.bytes &&
  atom.relocs == hashTableDoRehashUniqueCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `std::__1::__hash_table::__do_rehash<false>(size_t)`
    calling `throwBadArraySym` on the dead overflow path. -/
@[expose] def isHashTableDoRehashMultiAtom (atom : CodeAtom)
    (throwBadArraySym : String := stdHashThrowBadArrayNewLengthSym) : Bool :=
  let idMap := hashAtomIdMap1 canonHashTableDoRehashMultiId atom.id
  let symMap := hashRehashSymMap throwBadArraySym
  atom.bytes == hashTableDoRehashMultiCanonAtom.bytes &&
  atom.relocs == hashTableDoRehashMultiCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-! ## 5. Placement Transport Lemmas (`pullPlacement0`) -/

/-- Transport `CodeAtomLoaded real pl` to `CodeAtomLoaded canon (pullPlacement0 pl idMap symMap)`
    whenever `real` matches `canon`'s bytes, remapped non-GOT relocations, and 4-byte alignment. -/
theorem hashCodeAtomLoaded_of_retag0_match {real canon : CodeAtom} {pl : LinkPlacement}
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
theorem hashAtomVeneersLoaded_of_retag0 {real canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : real.id = idMap canon.id)
    (hrels : real.relocs = canon.relocs.map (remapReloc0 idMap symMap)) :
    AtomVeneersLoaded real pl ⊢ AtomVeneersLoaded canon (pullPlacement0 pl idMap symMap) := by
  unfold AtomVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hmem, hkind, hven⟩ => ?_
  let r' := remapReloc0 idMap symMap r
  have hmem' : r' ∈ real.relocs := by
    rw [hrels]; exact List.mem_map_of_mem hmem
  have hkind' : r'.kind = .call26 ∨ r'.kind = .jump26 := by
    simpa [r', remapReloc0, remapReloc0For] using hkind
  have hven' : pl.veneerAt real.id r'.offset = some v := by
    simpa [r', pullPlacement0, hid, remapReloc0, remapReloc0For] using hven
  have hres : (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend =
      pl.resolveTarget r'.target r'.addend := by
    simp [r', pullPlacement0_resolveTarget, remapReloc0For]
  rw [hres]
  refine Entails.trans (sepForall_elim _ r') ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans
    (sepConj_mono_right _
      (pure_intro (φ := r' ∈ real.relocs ∧ (r'.kind = .call26 ∨ r'.kind = .jump26) ∧
        pl.veneerAt real.id r'.offset = some v) ⟨hmem', hkind', hven'⟩)) ?_
  exact sepImp_elim Entails.rfl

/-- Transport `CodeAtomLoaded real pl` onto `murmurCityHash64CanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_murmurCityHash64_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isMurmurCityHash64Atom real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded murmurCityHash64CanonAtom
        (pullPlacement0 pl (hashAtomIdMap1 canonMurmurCityHash64Id real.id) id) := by
  unfold isMurmurCityHash64Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
  obtain ⟨⟨hBytes, hRel⟩, hAlign⟩ := hMatch
  exact hashCodeAtomLoaded_of_retag0_match
    (by simp [hashAtomIdMap1, murmurCityHash64CanonAtom, canonMurmurCityHash64Id])
    rfl hAlign hBytes (by simp [murmurCityHash64CanonAtom, hRel]) murmurCityHash64CanonAtom_nonGot

/-- `murmurCityHash64CanonAtom` has zero relocations, so `AtomVeneersLoaded` holds from `emp`. -/
theorem atomVeneersLoaded_murmurCityHash64_emp (pl : LinkPlacement) :
    emp ⊢ AtomVeneersLoaded murmurCityHash64CanonAtom pl := by
  unfold AtomVeneersLoaded
  rw [← pers_emp]
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hmem, _, _⟩ => ?_
  simp [murmurCityHash64CanonAtom] at hmem

/-- Transport `AtomVeneersLoaded real pl` onto `murmurCityHash64CanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_murmurCityHash64_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isMurmurCityHash64Atom real = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded murmurCityHash64CanonAtom
        (pullPlacement0 pl (hashAtomIdMap1 canonMurmurCityHash64Id real.id) id) := by
  unfold isMurmurCityHash64Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
  obtain ⟨⟨_, hRel⟩, _⟩ := hMatch
  exact hashAtomVeneersLoaded_of_retag0
    (by simp [hashAtomIdMap1, murmurCityHash64CanonAtom, canonMurmurCityHash64Id])
    (by simp [murmurCityHash64CanonAtom, hRel])

/-- Transport `CodeAtomLoaded real pl` onto `hashMemoryNoExcCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_hashMemoryNoExc_match {real : CodeAtom} {pl : LinkPlacement}
    {murmurSym : String}
    (hMatch : isHashMemoryNoExcAtom real murmurSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded hashMemoryNoExcCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashMemoryNoExcId real.id)
          (hashMemoryNoExcSymMap murmurSym)) := by
  unfold isHashMemoryNoExcAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact hashCodeAtomLoaded_of_retag0_match
    (by simp [hashAtomIdMap1, hashMemoryNoExcCanonAtom, canonHashMemoryNoExcId])
    rfl hAlign hBytes hRels hashMemoryNoExcCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `hashMemoryNoExcCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_hashMemoryNoExc_match {real : CodeAtom} {pl : LinkPlacement}
    {murmurSym : String}
    (hMatch : isHashMemoryNoExcAtom real murmurSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded hashMemoryNoExcCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashMemoryNoExcId real.id)
          (hashMemoryNoExcSymMap murmurSym)) := by
  unfold isHashMemoryNoExcAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact hashAtomVeneersLoaded_of_retag0
    (by simp [hashAtomIdMap1, hashMemoryNoExcCanonAtom, canonHashMemoryNoExcId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `hashMemoryExcCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_hashMemoryExc_match {real : CodeAtom} {pl : LinkPlacement}
    {murmurSym : String}
    (hMatch : isHashMemoryExcAtom real murmurSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded hashMemoryExcCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashMemoryExcId real.id)
          (hashMemoryExcSymMap murmurSym)) := by
  unfold isHashMemoryExcAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact hashCodeAtomLoaded_of_retag0_match
    (by simp [hashAtomIdMap1, hashMemoryExcCanonAtom, canonHashMemoryExcId])
    rfl hAlign hBytes hRels hashMemoryExcCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `hashMemoryExcCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_hashMemoryExc_match {real : CodeAtom} {pl : LinkPlacement}
    {murmurSym : String}
    (hMatch : isHashMemoryExcAtom real murmurSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded hashMemoryExcCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashMemoryExcId real.id)
          (hashMemoryExcSymMap murmurSym)) := by
  unfold isHashMemoryExcAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact hashAtomVeneersLoaded_of_retag0
    (by simp [hashAtomIdMap1, hashMemoryExcCanonAtom, canonHashMemoryExcId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `hashTableFindCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_hashTableFind_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isHashTableFindAtom real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded hashTableFindCanonAtom
        (pullPlacement0 pl (hashAtomIdMap1 canonHashTableFindId real.id) id) := by
  unfold isHashTableFindAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact hashCodeAtomLoaded_of_retag0_match
    (by simp [hashAtomIdMap1, hashTableFindCanonAtom, canonHashTableFindId])
    rfl hAlign hBytes hRels hashTableFindCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `hashTableFindCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_hashTableFind_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isHashTableFindAtom real = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded hashTableFindCanonAtom
        (pullPlacement0 pl (hashAtomIdMap1 canonHashTableFindId real.id) id) := by
  unfold isHashTableFindAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact hashAtomVeneersLoaded_of_retag0
    (by simp [hashAtomIdMap1, hashTableFindCanonAtom, canonHashTableFindId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `hashTableFindConstCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_hashTableFindConst_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isHashTableFindConstAtom real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded hashTableFindConstCanonAtom
        (pullPlacement0 pl (hashAtomIdMap1 canonHashTableFindConstId real.id) id) := by
  unfold isHashTableFindConstAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact hashCodeAtomLoaded_of_retag0_match
    (by simp [hashAtomIdMap1, hashTableFindConstCanonAtom, canonHashTableFindConstId])
    rfl hAlign hBytes hRels hashTableFindConstCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `hashTableFindConstCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_hashTableFindConst_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isHashTableFindConstAtom real = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded hashTableFindConstCanonAtom
        (pullPlacement0 pl (hashAtomIdMap1 canonHashTableFindConstId real.id) id) := by
  unfold isHashTableFindConstAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact hashAtomVeneersLoaded_of_retag0
    (by simp [hashAtomIdMap1, hashTableFindConstCanonAtom, canonHashTableFindConstId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `hashTableDoRehashUniqueCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_hashTableDoRehashUnique_match {real : CodeAtom} {pl : LinkPlacement}
    {throwBadArraySym : String}
    (hMatch : isHashTableDoRehashUniqueAtom real throwBadArraySym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded hashTableDoRehashUniqueCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableDoRehashUniqueId real.id)
          (hashRehashSymMap throwBadArraySym)) := by
  unfold isHashTableDoRehashUniqueAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact hashCodeAtomLoaded_of_retag0_match
    (by simp [hashAtomIdMap1, hashTableDoRehashUniqueCanonAtom, canonHashTableDoRehashUniqueId])
    rfl hAlign hBytes hRels hashTableDoRehashUniqueCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `hashTableDoRehashUniqueCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_hashTableDoRehashUnique_match {real : CodeAtom} {pl : LinkPlacement}
    {throwBadArraySym : String}
    (hMatch : isHashTableDoRehashUniqueAtom real throwBadArraySym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded hashTableDoRehashUniqueCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableDoRehashUniqueId real.id)
          (hashRehashSymMap throwBadArraySym)) := by
  unfold isHashTableDoRehashUniqueAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact hashAtomVeneersLoaded_of_retag0
    (by simp [hashAtomIdMap1, hashTableDoRehashUniqueCanonAtom, canonHashTableDoRehashUniqueId])
    hRels

/-- Transport `CodeAtomLoaded real pl` onto `hashTableDoRehashMultiCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_hashTableDoRehashMulti_match {real : CodeAtom} {pl : LinkPlacement}
    {throwBadArraySym : String}
    (hMatch : isHashTableDoRehashMultiAtom real throwBadArraySym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded hashTableDoRehashMultiCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableDoRehashMultiId real.id)
          (hashRehashSymMap throwBadArraySym)) := by
  unfold isHashTableDoRehashMultiAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact hashCodeAtomLoaded_of_retag0_match
    (by simp [hashAtomIdMap1, hashTableDoRehashMultiCanonAtom, canonHashTableDoRehashMultiId])
    rfl hAlign hBytes hRels hashTableDoRehashMultiCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `hashTableDoRehashMultiCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_hashTableDoRehashMulti_match {real : CodeAtom} {pl : LinkPlacement}
    {throwBadArraySym : String}
    (hMatch : isHashTableDoRehashMultiAtom real throwBadArraySym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded hashTableDoRehashMultiCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableDoRehashMultiId real.id)
          (hashRehashSymMap throwBadArraySym)) := by
  unfold isHashTableDoRehashMultiAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact hashAtomVeneersLoaded_of_retag0
    (by simp [hashAtomIdMap1, hashTableDoRehashMultiCanonAtom, canonHashTableDoRehashMultiId])
    hRels

/-! ## 6. Live-Veneer Predicates for Atoms with Dead Throw / Terminate Sites -/

private theorem liveVeneers_transport_gen {real canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {P : Nat → Prop}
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
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hmem, hkind, hOff, hven⟩ => ?_
  let r' := remapReloc0 idMap symMap r
  have hmem' : r' ∈ real.relocs := by rw [hrels]; exact List.mem_map_of_mem hmem
  have hkind' : r'.kind = .call26 ∨ r'.kind = .jump26 := by
    simpa [r', remapReloc0, remapReloc0For] using hkind
  have hOff' : P r'.offset := by
    simpa [r', remapReloc0, remapReloc0For] using hOff
  have hven' : pl.veneerAt real.id r'.offset = some v := by
    simpa [r', pullPlacement0, hid, remapReloc0, remapReloc0For] using hven
  have hres : (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend =
      pl.resolveTarget r'.target r'.addend := by
    simp [r', pullPlacement0_resolveTarget, remapReloc0For]
  rw [hres]
  refine Entails.trans (sepForall_elim _ r') ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans
    (sepConj_mono_right _
      (pure_intro (φ := r' ∈ real.relocs ∧ (r'.kind = .call26 ∨ r'.kind = .jump26) ∧
        P r'.offset ∧ pl.veneerAt real.id r'.offset = some v)
        ⟨hmem', hkind', hOff', hven'⟩)) ?_
  exact sepImp_elim Entails.rfl

private theorem liveVeneers_of_atomVeneersLoaded_gen {real : CodeAtom} {pl : LinkPlacement}
    {P : Nat → Prop} :
    AtomVeneersLoaded real pl ⊢
      □ (∀ₛ (r : RelocSite) (v : BitVec 64),
        ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
          P r.offset ∧ pl.veneerAt real.id r.offset = some v⌝ -∗
        (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend))) := by
  unfold AtomVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hmem, hkind, _, hven⟩ => ?_
  refine Entails.trans (sepForall_elim _ r) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans
    (sepConj_mono_right _
      (pure_intro (φ := r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
        pl.veneerAt real.id r.offset = some v) ⟨hmem, hkind, hven⟩)) ?_
  exact sepImp_elim Entails.rfl

private theorem liveVeneers_of_none_gen {real : CodeAtom} {pl : LinkPlacement}
    {P : Nat → Prop} (hnone : ∀ off, P off → pl.veneerAt real.id off = none) :
    emp ⊢
      □ (∀ₛ (r : RelocSite) (v : BitVec 64),
        ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
          P r.offset ∧ pl.veneerAt real.id r.offset = some v⌝ -∗
        (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend))) := by
  rw [← pers_emp]
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨_, _, hOff, hVen⟩ => ?_
  rw [hnone r.offset hOff] at hVen
  cases hVen

/-- Persistent bundle asserting that any linker range-extension veneer at the live call site
    (`0x18` `__murmur2_or_cityhash`) of a `-fexceptions` `__hash_memory` atom `real` is 4-byte
    aligned and loaded in executable memory. The dead landing-pad call (`0x28`
    `__clang_call_terminate`) is unconstrained. -/
@[expose] def HashMemoryExcLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      r.offset = 0x18 ∧ pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentHashMemoryExcLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (HashMemoryExcLiveVeneersLoaded real pl) := by
  unfold HashMemoryExcLiveVeneersLoaded
  infer_instance

/-- Weaken full `AtomVeneersLoaded real pl` to `HashMemoryExcLiveVeneersLoaded real pl`. -/
theorem hashMemoryExc_liveVeneers_of_atomVeneersLoaded {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ HashMemoryExcLiveVeneersLoaded real pl :=
  liveVeneers_of_atomVeneersLoaded_gen (P := fun off => off = 0x18)

/-- Discharge `HashMemoryExcLiveVeneersLoaded` from `veneerAt = none` at the live site `0x18`,
    leaving the dead `__clang_call_terminate` offset `0x28` unconstrained. -/
theorem hashMemoryExc_liveVeneers_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h18 : pl.veneerAt real.id 0x18 = none) :
    emp ⊢ HashMemoryExcLiveVeneersLoaded real pl :=
  liveVeneers_of_none_gen (P := fun off => off = 0x18) fun _ h => h ▸ h18

/-- Transport `HashMemoryExcLiveVeneersLoaded real pl` onto `hashMemoryExcCanonAtom` under
    `pullPlacement0`. -/
theorem hashMemoryExcLiveVeneersLoaded_of_match {real : CodeAtom} {pl : LinkPlacement}
    {murmurSym : String}
    (hMatch : isHashMemoryExcAtom real murmurSym = true) :
    HashMemoryExcLiveVeneersLoaded real pl ⊢
      HashMemoryExcLiveVeneersLoaded hashMemoryExcCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashMemoryExcId real.id)
          (hashMemoryExcSymMap murmurSym)) := by
  unfold isHashMemoryExcAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact liveVeneers_transport_gen (P := fun off => off = 0x18)
    (by simp [hashAtomIdMap1, hashMemoryExcCanonAtom, canonHashMemoryExcId]) hRels

/-- Persistent bundle asserting that any linker range-extension veneers at the 3 live call sites
    (`0x2c` `_Znwm`, `0x50` `_ZdlPvm`, `0x6c` `memset`) of a `hashTableDoRehashUnique` atom `real`
    are 4-byte aligned and loaded in executable memory. The dead throw site (`0x13c`
    `__throw_bad_array_new_length`) is unconstrained. -/
@[expose] def HashTableDoRehashUniqueLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) :
    SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      (r.offset = 0x2c ∨ r.offset = 0x50 ∨ r.offset = 0x6c) ∧
      pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentHashTableDoRehashUniqueLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (HashTableDoRehashUniqueLiveVeneersLoaded real pl) := by
  unfold HashTableDoRehashUniqueLiveVeneersLoaded
  infer_instance

/-- Weaken full `AtomVeneersLoaded real pl` to `HashTableDoRehashUniqueLiveVeneersLoaded real pl`. -/
theorem hashTableDoRehashUnique_liveVeneers_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ HashTableDoRehashUniqueLiveVeneersLoaded real pl :=
  liveVeneers_of_atomVeneersLoaded_gen (P := fun off => off = 0x2c ∨ off = 0x50 ∨ off = 0x6c)

/-- Discharge `HashTableDoRehashUniqueLiveVeneersLoaded` from `veneerAt = none` at the 3 live sites
    (`0x2c`, `0x50`, `0x6c`), leaving the dead throw offset `0x13c` unconstrained. -/
theorem hashTableDoRehashUnique_liveVeneers_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h2c : pl.veneerAt real.id 0x2c = none)
    (h50 : pl.veneerAt real.id 0x50 = none)
    (h6c : pl.veneerAt real.id 0x6c = none) :
    emp ⊢ HashTableDoRehashUniqueLiveVeneersLoaded real pl :=
  liveVeneers_of_none_gen (P := fun off => off = 0x2c ∨ off = 0x50 ∨ off = 0x6c) fun _ hOff => by
    rcases hOff with rfl | rfl | rfl
    · exact h2c
    · exact h50
    · exact h6c

/-- Transport `HashTableDoRehashUniqueLiveVeneersLoaded real pl` onto
    `hashTableDoRehashUniqueCanonAtom` under `pullPlacement0`. -/
theorem hashTableDoRehashUniqueLiveVeneersLoaded_of_match {real : CodeAtom} {pl : LinkPlacement}
    {throwBadArraySym : String}
    (hMatch : isHashTableDoRehashUniqueAtom real throwBadArraySym = true) :
    HashTableDoRehashUniqueLiveVeneersLoaded real pl ⊢
      HashTableDoRehashUniqueLiveVeneersLoaded hashTableDoRehashUniqueCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableDoRehashUniqueId real.id)
          (hashRehashSymMap throwBadArraySym)) := by
  unfold isHashTableDoRehashUniqueAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact liveVeneers_transport_gen (P := fun off => off = 0x2c ∨ off = 0x50 ∨ off = 0x6c)
    (by simp [hashAtomIdMap1, hashTableDoRehashUniqueCanonAtom, canonHashTableDoRehashUniqueId])
    hRels

/-- Persistent bundle asserting that any linker range-extension veneers at the 4 live call sites
    (`0x38` `_Znwm`, `0x5c` `_ZdlPvm`, `0x78` `memset`, `0x124` `bcmp`) of a
    `hashTableDoRehashMulti` atom `real` are 4-byte aligned and loaded in executable memory.
    The dead throw site (`0x174` `__throw_bad_array_new_length`) is unconstrained. -/
@[expose] def HashTableDoRehashMultiLiveVeneersLoaded (real : CodeAtom) (pl : LinkPlacement) :
    SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      (r.offset = 0x38 ∨ r.offset = 0x5c ∨ r.offset = 0x78 ∨ r.offset = 0x124) ∧
      pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentHashTableDoRehashMultiLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (HashTableDoRehashMultiLiveVeneersLoaded real pl) := by
  unfold HashTableDoRehashMultiLiveVeneersLoaded
  infer_instance

/-- Weaken full `AtomVeneersLoaded real pl` to `HashTableDoRehashMultiLiveVeneersLoaded real pl`. -/
theorem hashTableDoRehashMulti_liveVeneers_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ HashTableDoRehashMultiLiveVeneersLoaded real pl :=
  liveVeneers_of_atomVeneersLoaded_gen
    (P := fun off => off = 0x38 ∨ off = 0x5c ∨ off = 0x78 ∨ off = 0x124)

/-- Discharge `HashTableDoRehashMultiLiveVeneersLoaded` from `veneerAt = none` at the 4 live sites
    (`0x38`, `0x5c`, `0x78`, `0x124`), leaving the dead throw offset `0x174` unconstrained. -/
theorem hashTableDoRehashMulti_liveVeneers_of_none {real : CodeAtom} {pl : LinkPlacement}
    (h38 : pl.veneerAt real.id 0x38 = none)
    (h5c : pl.veneerAt real.id 0x5c = none)
    (h78 : pl.veneerAt real.id 0x78 = none)
    (h124 : pl.veneerAt real.id 0x124 = none) :
    emp ⊢ HashTableDoRehashMultiLiveVeneersLoaded real pl :=
  liveVeneers_of_none_gen
    (P := fun off => off = 0x38 ∨ off = 0x5c ∨ off = 0x78 ∨ off = 0x124) fun _ hOff => by
    rcases hOff with rfl | rfl | rfl | rfl
    · exact h38
    · exact h5c
    · exact h78
    · exact h124

/-- Transport `HashTableDoRehashMultiLiveVeneersLoaded real pl` onto
    `hashTableDoRehashMultiCanonAtom` under `pullPlacement0`. -/
theorem hashTableDoRehashMultiLiveVeneersLoaded_of_match {real : CodeAtom} {pl : LinkPlacement}
    {throwBadArraySym : String}
    (hMatch : isHashTableDoRehashMultiAtom real throwBadArraySym = true) :
    HashTableDoRehashMultiLiveVeneersLoaded real pl ⊢
      HashTableDoRehashMultiLiveVeneersLoaded hashTableDoRehashMultiCanonAtom
        (pullPlacement0 pl
          (hashAtomIdMap1 canonHashTableDoRehashMultiId real.id)
          (hashRehashSymMap throwBadArraySym)) := by
  unfold isHashTableDoRehashMultiAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact liveVeneers_transport_gen
    (P := fun off => off = 0x38 ∨ off = 0x5c ∨ off = 0x78 ∨ off = 0x124)
    (by simp [hashAtomIdMap1, hashTableDoRehashMultiCanonAtom, canonHashTableDoRehashMultiId])
    hRels

end VerifiedLibraries.Libcxx.Hash

end

namespace VerifiedLibraries.Libcxx.Hash

/-! ## 7. Self-Match Sanity Checks -/

private example : isMurmurCityHash64Atom murmurCityHash64CanonAtom = true := by decide

private example : isHashMemoryNoExcAtom hashMemoryNoExcCanonAtom = true := by decide

private example :
    isHashMemoryNoExcAtom
      { hashMemoryNoExcCanonAtom with
        id := ⟨"other_obj", 20⟩
        relocs := hashMemoryNoExcCanonAtom.relocs.map
          (AtomSep.ObjLink.remapReloc0 id
            (hashMemoryNoExcSymMap
              "_ZNKSt3__121__murmur2_or_cityhashImLm64EEclB9nin220108EPKvm")) }
      "_ZNKSt3__121__murmur2_or_cityhashImLm64EEclB9nin220108EPKvm" = true := by
  decide

private example : isHashMemoryExcAtom hashMemoryExcCanonAtom = true := by decide

private example :
    isHashMemoryExcAtom
      { hashMemoryExcCanonAtom with
        id := ⟨"other_obj", 21⟩
        relocs := hashMemoryExcCanonAtom.relocs.map
          (AtomSep.ObjLink.remapReloc0 id
            (hashMemoryExcSymMap
              "_ZNKSt3__121__murmur2_or_cityhashImLm64EEclB9nie220108EPKvm")) }
      "_ZNKSt3__121__murmur2_or_cityhashImLm64EEclB9nie220108EPKvm" = true := by
  decide

private example : isHashTableFindAtom hashTableFindCanonAtom = true := by decide

private example : isHashTableFindConstAtom hashTableFindConstCanonAtom = true := by decide

private example : isHashTableDoRehashUniqueAtom hashTableDoRehashUniqueCanonAtom = true := by
  decide

private example :
    isHashTableDoRehashUniqueAtom
      { hashTableDoRehashUniqueCanonAtom with
        id := ⟨"other_obj", 22⟩
        relocs := hashTableDoRehashUniqueCanonAtom.relocs.map
          (AtomSep.ObjLink.remapReloc0 id
            (hashRehashSymMap "_ZSt28__throw_bad_array_new_lengthB9nin220108v")) }
      "_ZSt28__throw_bad_array_new_lengthB9nin220108v" = true := by
  decide

private example : isHashTableDoRehashMultiAtom hashTableDoRehashMultiCanonAtom = true := by
  decide

private example :
    isHashTableDoRehashMultiAtom
      { hashTableDoRehashMultiCanonAtom with
        id := ⟨"other_obj", 23⟩
        relocs := hashTableDoRehashMultiCanonAtom.relocs.map
          (AtomSep.ObjLink.remapReloc0 id
            (hashRehashSymMap "_ZSt28__throw_bad_array_new_lengthB9nin220108v")) }
      "_ZSt28__throw_bad_array_new_lengthB9nin220108v" = true := by
  decide

end VerifiedLibraries.Libcxx.Hash
