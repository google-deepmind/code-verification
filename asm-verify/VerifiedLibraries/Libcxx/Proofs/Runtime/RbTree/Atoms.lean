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
# Canonical Byte-Matched `CodeAtom` Templates for LLVM 22 `libc++` `<__tree>`

Defines the canonical AArch64 `CodeAtom` templates, `by decide` byte/relocation matchers, and
`pullPlacement0` transport lemmas for LLVM 22 `libc++` `std::__tree` instantiations:
1. `rbTreeDeleterCanonAtom (nodeSize : Nat)`: immediate-parametric POD
   `std::__1::__tree::__tree_deleter::operator()` (`80` B, `20` insns, `2` `.call26` relocs:
   `+0x24` recursive self-call, `+0x34` `_ZdlPvm`, with `mov w1, #nodeSize` at `+0x30`).
2. `rbTryKeyExtract48CanonAtom`: byte-slice-keyed 48-byte `std::set<ByteSlice>`
   `std::__1::__try_key_extraction_impl` (`380` B, `95` insns, `2` `.call26` relocs:
   `+0x11c` `_Znwm`, `+0x150` `__tree_balance_after_insert`).
3. `rbTryKeyExtract72ZeroCanonAtom`: byte-slice-keyed 72-byte `std::map<ByteSlice, Zero24>`
   piecewise `std::__1::__try_key_extraction_impl` (`388` B, `97` insns, `2` `.call26` relocs:
   `+0x11c` `_Znwm`, `+0x158` `__tree_balance_after_insert`).
4. `rbTryKeyExtract88Pod40CanonAtom`: byte-slice-keyed 88-byte `std::map<ByteSlice, Pod40>`
   `std::__1::__try_key_extraction_impl` (`396` B, `99` insns, `2` `.call26` relocs:
   `+0x11c` `_Znwm`, `+0x160` `__tree_balance_after_insert`).
5. `rbInsertRange48CanonAtom`: byte-slice-keyed 48-byte `std::set<ByteSlice>`
   `std::__1::__tree::__insert_range_unique` hint-insertion lambda (`548` B, `137` insns,
   `5` `.call26` relocs: `+0x4c` `malloc`, `+0x84` `__tree_balance_after_insert`,
   `+0xf8` `malloc`, `+0x12c` `__tree_balance_after_insert`, `+0x220` `abort`).

All relocations across all five templates are non-GOT `.sym` relocations (zero `.atom` relocations).
The `by decide` matchers parameterize over downstream ABI-tagged or type-mangled symbol names
via `pullPlacement0`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace VerifiedLibraries.Libcxx.RbTree

open Arm64 AtomSep AtomSep.ObjLink AtomSep.ABI.V2

/-! ## 1. Canonical Atom IDs & Default Mangled Symbol Names -/

/-- Canonical `AtomId` for immediate-parametric `std::__1::__tree::__tree_deleter::operator()`. -/
@[expose] def canonRbTreeDeleterId : AtomId := AtomId.mk "libcxx_rbtree_slice_canon" 0

/-- Canonical `AtomId` for 48-byte `std::set<ByteSlice>` `__try_key_extraction_impl`. -/
@[expose] def canonRbTryKeyExtract48Id : AtomId := AtomId.mk "libcxx_rbtree_slice_canon" 1

/-- Canonical `AtomId` for 72-byte `std::map<ByteSlice, Zero24>` `__try_key_extraction_impl`. -/
@[expose] def canonRbTryKeyExtract72ZeroId : AtomId := AtomId.mk "libcxx_rbtree_slice_canon" 2

/-- Canonical `AtomId` for 88-byte `std::map<ByteSlice, Pod40>` `__try_key_extraction_impl`. -/
@[expose] def canonRbTryKeyExtract88Pod40Id : AtomId := AtomId.mk "libcxx_rbtree_slice_canon" 3

/-- Canonical `AtomId` for 48-byte `std::set<ByteSlice>` `__insert_range_unique` hint lambda. -/
@[expose] def canonRbInsertRange48Id : AtomId := AtomId.mk "libcxx_rbtree_slice_canon" 4

/-- Canonical mangled symbol name for the recursive self-call inside `__tree_deleter::operator()`. -/
@[expose] def rbTreeDeleterSelfSym : String :=
  "__libcxx_rbtree_deleter_self"

/-- Canonical mangled symbol name for `std::__1::__tree_balance_after_insert<__tree_node_base<void*>*>`. -/
@[expose] def rbTreeBalanceAfterInsertSym : String :=
  "_ZNSt3__127__tree_balance_after_insertB9nqn220108IPNS_16__tree_node_baseIPvEEEEvT_S5_"

/-! ## 2. Immediate-Parametric POD `__tree_deleter::operator()` Template -/

/-- AArch64 `MOVZ W1, #imm16` (`mov w1, #nodeSize`) instruction word for `imm16 = nodeSize &&& 0xFFFF`. -/
@[expose] def rbTreeDeleterMovW1Word (nodeSize : Nat) : BitVec 32 :=
  0x52800001#32 ||| (BitVec.ofNat 32 (nodeSize &&& 0xFFFF) <<< 5)

/-- Fixed 48-byte (`0x00..0x2f`) prefix of LLVM 22 `libc++` POD `__tree_deleter::operator()`. -/
@[expose] def rbTreeDeleterPrefixBytes : List (BitVec 8) := [
  0x61#8, 0x02#8, 0x00#8, 0xb4#8, 0xfd#8, 0x7b#8, 0xbd#8, 0xa9#8,
  0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0xf4#8, 0x03#8, 0x01#8, 0xaa#8,
  0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xf5#8, 0x0b#8, 0x00#8, 0xf9#8,
  0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x81#8, 0x02#8, 0x40#8, 0xf9#8,
  0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
  0x95#8, 0x06#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8
]

/-- Fixed 28-byte (`0x34..0x4f`) suffix of LLVM 22 `libc++` POD `__tree_deleter::operator()`. -/
@[expose] def rbTreeDeleterSuffixBytes : List (BitVec 8) := [
  0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf4#8, 0x03#8, 0x15#8, 0xaa#8,
  0x15#8, 0xff#8, 0xff#8, 0xb5#8, 0xf4#8, 0x4f#8, 0x42#8, 0xa9#8,
  0xf5#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc3#8, 0xa8#8,
  0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
]

/-- Canonical immediate-parametric `CodeAtom` (`80` B, `20` insns, `2` non-GOT `.sym` relocs)
    for LLVM 22 `libc++` POD `std::__1::__tree::__tree_deleter::operator()` freeing nodes of
    size `nodeSize` (`+0x30`: `mov w1, #nodeSize`, `+0x24`: self-call, `+0x34`: `_ZdlPvm`). -/
@[expose] def rbTreeDeleterCanonAtom (nodeSize : Nat) : CodeAtom := {
  id := canonRbTreeDeleterId,
  debugName := ".text.__libcxx_rbtree_deleter_self",
  align := 4,
  bytes :=
    rbTreeDeleterPrefixBytes ++
    Arm64.leBytes32 (rbTreeDeleterMovW1Word nodeSize) ++
    rbTreeDeleterSuffixBytes,
  relocs := [
    { offset := 0x24, kind := .call26, target := .sym rbTreeDeleterSelfSym true, addend := 0 },
    { offset := 0x34, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 }
  ]
}

/-! ## 3. Canonical Byte-Slice Insertion `CodeAtom` Templates -/

/-- Canonical `CodeAtom` (`380` B, `95` insns, `2` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    48-byte `std::set<ByteSlice>` `std::__1::__try_key_extraction_impl`. -/
@[expose] def rbTryKeyExtract48CanonAtom : CodeAtom := {
  id := canonRbTryKeyExtract48Id,
  debugName := ".text.__libcxx_rbtree_try_key_extract_48",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbc#8, 0xa9#8, 0xf6#8, 0x57#8, 0x02#8, 0xa9#8, 0xf6#8, 0x03#8, 0x01#8, 0xaa#8, 0xf5#8, 0x03#8, 0x03#8, 0xaa#8,
    0xcc#8, 0x8e#8, 0x40#8, 0xf8#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xf7#8, 0x0b#8, 0x00#8, 0xf9#8,
    0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x6c#8, 0x07#8, 0x00#8, 0xb4#8, 0xa9#8, 0x22#8, 0x40#8, 0xa9#8, 0x0a#8, 0x05#8, 0x00#8, 0xf1#8,
    0xeb#8, 0x37#8, 0x9f#8, 0x1a#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8, 0x8c#8, 0x02#8, 0x40#8, 0xf9#8, 0xf6#8, 0x03#8, 0x14#8, 0xaa#8,
    0xac#8, 0x06#8, 0x00#8, 0xb4#8, 0xf4#8, 0x03#8, 0x0c#8, 0xaa#8, 0x8c#8, 0x35#8, 0x42#8, 0xa9#8, 0xbf#8, 0x01#8, 0x00#8, 0xf1#8,
    0xf2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x68#8, 0x02#8, 0x00#8, 0xb4#8, 0x4d#8, 0x02#8, 0x00#8, 0xb4#8, 0xae#8, 0x05#8, 0x00#8, 0xd1#8,
    0xef#8, 0x03#8, 0x0a#8, 0xaa#8, 0xf0#8, 0x03#8, 0x09#8, 0xaa#8, 0xf1#8, 0x03#8, 0x0c#8, 0xaa#8, 0x12#8, 0x16#8, 0x40#8, 0x38#8,
    0x20#8, 0x16#8, 0x40#8, 0x38#8, 0x5f#8, 0x02#8, 0x00#8, 0x6b#8, 0x03#8, 0xfe#8, 0xff#8, 0x54#8, 0x1f#8, 0x00#8, 0x12#8, 0x6b#8,
    0x23#8, 0x01#8, 0x00#8, 0x54#8, 0xdf#8, 0x01#8, 0x00#8, 0xf1#8, 0xf2#8, 0x07#8, 0x9f#8, 0x1a#8, 0xaf#8, 0x00#8, 0x00#8, 0xb4#8,
    0xe0#8, 0x03#8, 0x0e#8, 0xaa#8, 0xce#8, 0x05#8, 0x00#8, 0xd1#8, 0xef#8, 0x05#8, 0x00#8, 0xd1#8, 0x80#8, 0xfe#8, 0xff#8, 0xb5#8,
    0xd2#8, 0xfc#8, 0xff#8, 0x35#8, 0xf0#8, 0x03#8, 0x0b#8, 0x2a#8, 0x68#8, 0x02#8, 0x00#8, 0xb4#8, 0xf0#8, 0x03#8, 0x0b#8, 0x2a#8,
    0x2d#8, 0x02#8, 0x00#8, 0xb4#8, 0xad#8, 0x05#8, 0x00#8, 0xd1#8, 0xee#8, 0x03#8, 0x0a#8, 0xaa#8, 0xef#8, 0x03#8, 0x09#8, 0xaa#8,
    0x90#8, 0x15#8, 0x40#8, 0x38#8, 0xf1#8, 0x15#8, 0x40#8, 0x38#8, 0x1f#8, 0x02#8, 0x11#8, 0x6b#8, 0x63#8, 0x01#8, 0x00#8, 0x54#8,
    0x3f#8, 0x02#8, 0x10#8, 0x6b#8, 0xa3#8, 0x01#8, 0x00#8, 0x54#8, 0xdf#8, 0x01#8, 0x00#8, 0xf1#8, 0xf0#8, 0x07#8, 0x9f#8, 0x1a#8,
    0xad#8, 0x00#8, 0x00#8, 0xb4#8, 0xf1#8, 0x03#8, 0x0e#8, 0xaa#8, 0xce#8, 0x05#8, 0x00#8, 0xd1#8, 0xad#8, 0x05#8, 0x00#8, 0xd1#8,
    0x91#8, 0xfe#8, 0xff#8, 0xb5#8, 0xb0#8, 0x00#8, 0x00#8, 0x34#8, 0x8c#8, 0x06#8, 0x40#8, 0xf9#8, 0x4c#8, 0xfa#8, 0xff#8, 0xb5#8,
    0x96#8, 0x22#8, 0x00#8, 0x91#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8, 0xe1#8, 0x03#8, 0x1f#8, 0xaa#8, 0x16#8, 0x00#8, 0x00#8, 0x14#8,
    0xf4#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x06#8, 0x80#8, 0x52#8, 0xf7#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xa0#8, 0x02#8, 0xc0#8, 0x3d#8, 0x68#8, 0x02#8, 0x40#8, 0xf9#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x1f#8, 0x7c#8, 0x00#8, 0xa9#8,
    0x00#8, 0x08#8, 0x80#8, 0x3d#8, 0xc0#8, 0x02#8, 0x00#8, 0xf9#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x17#8, 0x08#8, 0x00#8, 0xf9#8,
    0x48#8, 0x00#8, 0x00#8, 0xb4#8, 0x68#8, 0x02#8, 0x00#8, 0xf9#8, 0x60#8, 0x06#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x0a#8, 0x40#8, 0xf9#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8,
    0x68#8, 0x0a#8, 0x00#8, 0xf9#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xf4#8, 0x4f#8, 0x43#8, 0xa9#8, 0xf6#8, 0x57#8, 0x42#8, 0xa9#8,
    0xf7#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc4#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
    { offset := 0x11c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x150, kind := .call26, target := .sym "_ZNSt3__127__tree_balance_after_insertB9nqn220108IPNS_16__tree_node_baseIPvEEEEvT_S5_" true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`388` B, `97` insns, `2` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    72-byte `std::map<ByteSlice, Zero24>` piecewise `std::__1::__try_key_extraction_impl`
    (zero-initializing 24 value bytes at `[node + 0x30..+0x47]`). -/
@[expose] def rbTryKeyExtract72ZeroCanonAtom : CodeAtom := {
  id := canonRbTryKeyExtract72ZeroId,
  debugName := ".text.__libcxx_rbtree_try_key_extract_72_zero",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbc#8, 0xa9#8, 0xf6#8, 0x57#8, 0x02#8, 0xa9#8, 0xf6#8, 0x03#8, 0x01#8, 0xaa#8, 0x95#8, 0x00#8, 0x40#8, 0xf9#8,
    0xcc#8, 0x8e#8, 0x40#8, 0xf8#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xf7#8, 0x0b#8, 0x00#8, 0xf9#8,
    0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x6c#8, 0x07#8, 0x00#8, 0xb4#8, 0xa9#8, 0x22#8, 0x40#8, 0xa9#8, 0x0a#8, 0x05#8, 0x00#8, 0xf1#8,
    0xeb#8, 0x37#8, 0x9f#8, 0x1a#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8, 0x8c#8, 0x02#8, 0x40#8, 0xf9#8, 0xf6#8, 0x03#8, 0x14#8, 0xaa#8,
    0xac#8, 0x06#8, 0x00#8, 0xb4#8, 0xf4#8, 0x03#8, 0x0c#8, 0xaa#8, 0x8c#8, 0x35#8, 0x42#8, 0xa9#8, 0xbf#8, 0x01#8, 0x00#8, 0xf1#8,
    0xf2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x68#8, 0x02#8, 0x00#8, 0xb4#8, 0x4d#8, 0x02#8, 0x00#8, 0xb4#8, 0xae#8, 0x05#8, 0x00#8, 0xd1#8,
    0xef#8, 0x03#8, 0x0a#8, 0xaa#8, 0xf0#8, 0x03#8, 0x09#8, 0xaa#8, 0xf1#8, 0x03#8, 0x0c#8, 0xaa#8, 0x12#8, 0x16#8, 0x40#8, 0x38#8,
    0x20#8, 0x16#8, 0x40#8, 0x38#8, 0x5f#8, 0x02#8, 0x00#8, 0x6b#8, 0x03#8, 0xfe#8, 0xff#8, 0x54#8, 0x1f#8, 0x00#8, 0x12#8, 0x6b#8,
    0x23#8, 0x01#8, 0x00#8, 0x54#8, 0xdf#8, 0x01#8, 0x00#8, 0xf1#8, 0xf2#8, 0x07#8, 0x9f#8, 0x1a#8, 0xaf#8, 0x00#8, 0x00#8, 0xb4#8,
    0xe0#8, 0x03#8, 0x0e#8, 0xaa#8, 0xce#8, 0x05#8, 0x00#8, 0xd1#8, 0xef#8, 0x05#8, 0x00#8, 0xd1#8, 0x80#8, 0xfe#8, 0xff#8, 0xb5#8,
    0xd2#8, 0xfc#8, 0xff#8, 0x35#8, 0xf0#8, 0x03#8, 0x0b#8, 0x2a#8, 0x68#8, 0x02#8, 0x00#8, 0xb4#8, 0xf0#8, 0x03#8, 0x0b#8, 0x2a#8,
    0x2d#8, 0x02#8, 0x00#8, 0xb4#8, 0xad#8, 0x05#8, 0x00#8, 0xd1#8, 0xee#8, 0x03#8, 0x0a#8, 0xaa#8, 0xef#8, 0x03#8, 0x09#8, 0xaa#8,
    0x90#8, 0x15#8, 0x40#8, 0x38#8, 0xf1#8, 0x15#8, 0x40#8, 0x38#8, 0x1f#8, 0x02#8, 0x11#8, 0x6b#8, 0x63#8, 0x01#8, 0x00#8, 0x54#8,
    0x3f#8, 0x02#8, 0x10#8, 0x6b#8, 0xa3#8, 0x01#8, 0x00#8, 0x54#8, 0xdf#8, 0x01#8, 0x00#8, 0xf1#8, 0xf0#8, 0x07#8, 0x9f#8, 0x1a#8,
    0xad#8, 0x00#8, 0x00#8, 0xb4#8, 0xf1#8, 0x03#8, 0x0e#8, 0xaa#8, 0xce#8, 0x05#8, 0x00#8, 0xd1#8, 0xad#8, 0x05#8, 0x00#8, 0xd1#8,
    0x91#8, 0xfe#8, 0xff#8, 0xb5#8, 0xb0#8, 0x00#8, 0x00#8, 0x34#8, 0x8c#8, 0x06#8, 0x40#8, 0xf9#8, 0x4c#8, 0xfa#8, 0xff#8, 0xb5#8,
    0x96#8, 0x22#8, 0x00#8, 0x91#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8, 0xe1#8, 0x03#8, 0x1f#8, 0xaa#8, 0x18#8, 0x00#8, 0x00#8, 0x14#8,
    0xf4#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x09#8, 0x80#8, 0x52#8, 0xf7#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xa0#8, 0x02#8, 0xc0#8, 0x3d#8, 0x68#8, 0x02#8, 0x40#8, 0xf9#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x1f#8, 0xfc#8, 0x03#8, 0xa9#8,
    0x00#8, 0x08#8, 0x80#8, 0x3d#8, 0x1f#8, 0x18#8, 0x00#8, 0xf9#8, 0x1f#8, 0x7c#8, 0x00#8, 0xa9#8, 0xc0#8, 0x02#8, 0x00#8, 0xf9#8,
    0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x17#8, 0x08#8, 0x00#8, 0xf9#8, 0x48#8, 0x00#8, 0x00#8, 0xb4#8, 0x68#8, 0x02#8, 0x00#8, 0xf9#8,
    0x60#8, 0x06#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x0a#8, 0x40#8, 0xf9#8,
    0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x68#8, 0x0a#8, 0x00#8, 0xf9#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
    0xf4#8, 0x4f#8, 0x43#8, 0xa9#8, 0xf6#8, 0x57#8, 0x42#8, 0xa9#8, 0xf7#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc4#8, 0xa8#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
    { offset := 0x11c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x158, kind := .call26, target := .sym "_ZNSt3__127__tree_balance_after_insertB9nqn220108IPNS_16__tree_node_baseIPvEEEEvT_S5_" true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`396` B, `99` insns, `2` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    88-byte `std::map<ByteSlice, Pod40>` `std::__1::__try_key_extraction_impl`
    (copying 56 payload bytes from `[x3]` to `[node + 0x20..+0x57]`). -/
@[expose] def rbTryKeyExtract88Pod40CanonAtom : CodeAtom := {
  id := canonRbTryKeyExtract88Pod40Id,
  debugName := ".text.__libcxx_rbtree_try_key_extract_88_pod40",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbc#8, 0xa9#8, 0xf6#8, 0x57#8, 0x02#8, 0xa9#8, 0xf6#8, 0x03#8, 0x01#8, 0xaa#8, 0xf5#8, 0x03#8, 0x03#8, 0xaa#8,
    0xcc#8, 0x8e#8, 0x40#8, 0xf8#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xf7#8, 0x0b#8, 0x00#8, 0xf9#8,
    0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x6c#8, 0x07#8, 0x00#8, 0xb4#8, 0xa9#8, 0x22#8, 0x40#8, 0xa9#8, 0x0a#8, 0x05#8, 0x00#8, 0xf1#8,
    0xeb#8, 0x37#8, 0x9f#8, 0x1a#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8, 0x8c#8, 0x02#8, 0x40#8, 0xf9#8, 0xf6#8, 0x03#8, 0x14#8, 0xaa#8,
    0xac#8, 0x06#8, 0x00#8, 0xb4#8, 0xf4#8, 0x03#8, 0x0c#8, 0xaa#8, 0x8c#8, 0x35#8, 0x42#8, 0xa9#8, 0xbf#8, 0x01#8, 0x00#8, 0xf1#8,
    0xf2#8, 0x07#8, 0x9f#8, 0x1a#8, 0x68#8, 0x02#8, 0x00#8, 0xb4#8, 0x4d#8, 0x02#8, 0x00#8, 0xb4#8, 0xae#8, 0x05#8, 0x00#8, 0xd1#8,
    0xef#8, 0x03#8, 0x0a#8, 0xaa#8, 0xf0#8, 0x03#8, 0x09#8, 0xaa#8, 0xf1#8, 0x03#8, 0x0c#8, 0xaa#8, 0x12#8, 0x16#8, 0x40#8, 0x38#8,
    0x20#8, 0x16#8, 0x40#8, 0x38#8, 0x5f#8, 0x02#8, 0x00#8, 0x6b#8, 0x03#8, 0xfe#8, 0xff#8, 0x54#8, 0x1f#8, 0x00#8, 0x12#8, 0x6b#8,
    0x23#8, 0x01#8, 0x00#8, 0x54#8, 0xdf#8, 0x01#8, 0x00#8, 0xf1#8, 0xf2#8, 0x07#8, 0x9f#8, 0x1a#8, 0xaf#8, 0x00#8, 0x00#8, 0xb4#8,
    0xe0#8, 0x03#8, 0x0e#8, 0xaa#8, 0xce#8, 0x05#8, 0x00#8, 0xd1#8, 0xef#8, 0x05#8, 0x00#8, 0xd1#8, 0x80#8, 0xfe#8, 0xff#8, 0xb5#8,
    0xd2#8, 0xfc#8, 0xff#8, 0x35#8, 0xf0#8, 0x03#8, 0x0b#8, 0x2a#8, 0x68#8, 0x02#8, 0x00#8, 0xb4#8, 0xf0#8, 0x03#8, 0x0b#8, 0x2a#8,
    0x2d#8, 0x02#8, 0x00#8, 0xb4#8, 0xad#8, 0x05#8, 0x00#8, 0xd1#8, 0xee#8, 0x03#8, 0x0a#8, 0xaa#8, 0xef#8, 0x03#8, 0x09#8, 0xaa#8,
    0x90#8, 0x15#8, 0x40#8, 0x38#8, 0xf1#8, 0x15#8, 0x40#8, 0x38#8, 0x1f#8, 0x02#8, 0x11#8, 0x6b#8, 0x63#8, 0x01#8, 0x00#8, 0x54#8,
    0x3f#8, 0x02#8, 0x10#8, 0x6b#8, 0xa3#8, 0x01#8, 0x00#8, 0x54#8, 0xdf#8, 0x01#8, 0x00#8, 0xf1#8, 0xf0#8, 0x07#8, 0x9f#8, 0x1a#8,
    0xad#8, 0x00#8, 0x00#8, 0xb4#8, 0xf1#8, 0x03#8, 0x0e#8, 0xaa#8, 0xce#8, 0x05#8, 0x00#8, 0xd1#8, 0xad#8, 0x05#8, 0x00#8, 0xd1#8,
    0x91#8, 0xfe#8, 0xff#8, 0xb5#8, 0xb0#8, 0x00#8, 0x00#8, 0x34#8, 0x8c#8, 0x06#8, 0x40#8, 0xf9#8, 0x4c#8, 0xfa#8, 0xff#8, 0xb5#8,
    0x96#8, 0x22#8, 0x00#8, 0x91#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8, 0xe1#8, 0x03#8, 0x1f#8, 0xaa#8, 0x1a#8, 0x00#8, 0x00#8, 0x14#8,
    0xf4#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x0b#8, 0x80#8, 0x52#8, 0xf7#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xa0#8, 0x06#8, 0x40#8, 0xad#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0xa8#8, 0x1a#8, 0x40#8, 0xf9#8, 0xa2#8, 0x0a#8, 0xc0#8, 0x3d#8,
    0x1f#8, 0x7c#8, 0x00#8, 0xa9#8, 0x17#8, 0x08#8, 0x00#8, 0xf9#8, 0x08#8, 0x28#8, 0x00#8, 0xf9#8, 0x68#8, 0x02#8, 0x40#8, 0xf9#8,
    0x00#8, 0x04#8, 0x01#8, 0xad#8, 0x02#8, 0x10#8, 0x80#8, 0x3d#8, 0xc0#8, 0x02#8, 0x00#8, 0xf9#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8,
    0x48#8, 0x00#8, 0x00#8, 0xb4#8, 0x68#8, 0x02#8, 0x00#8, 0xf9#8, 0x60#8, 0x06#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x0a#8, 0x40#8, 0xf9#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8,
    0x68#8, 0x0a#8, 0x00#8, 0xf9#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xf4#8, 0x4f#8, 0x43#8, 0xa9#8, 0xf6#8, 0x57#8, 0x42#8, 0xa9#8,
    0xf7#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc4#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
    { offset := 0x11c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x160, kind := .call26, target := .sym "_ZNSt3__127__tree_balance_after_insertB9nqn220108IPNS_16__tree_node_baseIPvEEEEvT_S5_" true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`548` B, `137` insns, `5` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    48-byte `std::set<ByteSlice>` `std::__1::__tree::__insert_range_unique` hint-insertion lambda. -/
@[expose] def rbInsertRange48CanonAtom : CodeAtom := {
  id := canonRbInsertRange48Id,
  debugName := ".text.__libcxx_rbtree_insert_range_48",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbc#8, 0xa9#8, 0xf6#8, 0x57#8, 0x02#8, 0xa9#8, 0x16#8, 0x20#8, 0x40#8, 0xa9#8, 0xf7#8, 0x0b#8, 0x00#8, 0xf9#8,
    0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8,
    0x17#8, 0x01#8, 0x40#8, 0xf9#8, 0x2a#8, 0x20#8, 0x40#8, 0xa9#8, 0xec#8, 0x16#8, 0x40#8, 0xf9#8, 0x1f#8, 0x01#8, 0x00#8, 0xf1#8,
    0xe9#8, 0x07#8, 0x9f#8, 0x1a#8, 0x9f#8, 0x01#8, 0x00#8, 0xf1#8, 0x04#8, 0x19#8, 0x40#8, 0xfa#8, 0xef#8, 0x03#8, 0x09#8, 0x2a#8,
    0xe1#8, 0x02#8, 0x00#8, 0x54#8, 0x0f#8, 0x05#8, 0x00#8, 0x34#8, 0x00#8, 0x06#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x80#8, 0x0e#8, 0x00#8, 0xb4#8, 0x60#8, 0x02#8, 0xc0#8, 0x3d#8, 0x1f#8, 0x7c#8, 0x00#8, 0xa9#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8,
    0x17#8, 0x08#8, 0x00#8, 0xf9#8, 0x00#8, 0x08#8, 0x80#8, 0x3d#8, 0xc8#8, 0x02#8, 0x40#8, 0xf9#8, 0xe0#8, 0x06#8, 0x00#8, 0xf9#8,
    0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x48#8, 0x00#8, 0x00#8, 0xb4#8, 0xc8#8, 0x02#8, 0x00#8, 0xf9#8, 0xc0#8, 0x06#8, 0x40#8, 0xf9#8,
    0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc8#8, 0x0a#8, 0x40#8, 0xf9#8, 0x89#8, 0x06#8, 0x40#8, 0xf9#8,
    0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x35#8, 0x01#8, 0x00#8, 0xf9#8, 0x28#8, 0x00#8, 0x00#8, 0x14#8, 0xeb#8, 0x12#8, 0x40#8, 0xf9#8,
    0x8c#8, 0x05#8, 0x00#8, 0xd1#8, 0x0d#8, 0x05#8, 0x00#8, 0xd1#8, 0xee#8, 0x03#8, 0x0a#8, 0xaa#8, 0x6f#8, 0x15#8, 0x40#8, 0x38#8,
    0xd0#8, 0x15#8, 0x40#8, 0x38#8, 0xff#8, 0x01#8, 0x10#8, 0x6b#8, 0x83#8, 0xfc#8, 0xff#8, 0x54#8, 0x1f#8, 0x02#8, 0x0f#8, 0x6b#8,
    0x23#8, 0x01#8, 0x00#8, 0x54#8, 0xbf#8, 0x01#8, 0x00#8, 0xf1#8, 0xef#8, 0x07#8, 0x9f#8, 0x1a#8, 0xcc#8, 0xfb#8, 0xff#8, 0xb4#8,
    0xf0#8, 0x03#8, 0x0d#8, 0xaa#8, 0xad#8, 0x05#8, 0x00#8, 0xd1#8, 0x8c#8, 0x05#8, 0x00#8, 0xd1#8, 0x90#8, 0xfe#8, 0xff#8, 0xb5#8,
    0xd9#8, 0xff#8, 0xff#8, 0x17#8, 0xf5#8, 0x03#8, 0x16#8, 0xaa#8, 0xab#8, 0x8e#8, 0x40#8, 0xf8#8, 0x8b#8, 0x03#8, 0x00#8, 0xb5#8,
    0xf4#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x06#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x20#8, 0x09#8, 0x00#8, 0xb4#8,
    0x60#8, 0x02#8, 0xc0#8, 0x3d#8, 0x1f#8, 0x7c#8, 0x00#8, 0xa9#8, 0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0x14#8, 0x08#8, 0x00#8, 0xf9#8,
    0x00#8, 0x08#8, 0x80#8, 0x3d#8, 0xc8#8, 0x02#8, 0x40#8, 0xf9#8, 0xa0#8, 0x02#8, 0x00#8, 0xf9#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8,
    0x48#8, 0x00#8, 0x00#8, 0xb4#8, 0xc8#8, 0x02#8, 0x00#8, 0xf9#8, 0xc0#8, 0x06#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xc8#8, 0x0a#8, 0x40#8, 0xf9#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0xc8#8, 0x0a#8, 0x00#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x43#8, 0xa9#8,
    0xf7#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc4#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x8b#8, 0x02#8, 0x40#8, 0xf9#8, 0xf5#8, 0x03#8, 0x14#8, 0xaa#8, 0xeb#8, 0xfc#8, 0xff#8, 0xb4#8, 0xf4#8, 0x03#8, 0x0b#8, 0xaa#8,
    0x6b#8, 0x31#8, 0x42#8, 0xa9#8, 0x9f#8, 0x01#8, 0x00#8, 0xf1#8, 0xf1#8, 0x07#8, 0x9f#8, 0x1a#8, 0x68#8, 0x02#8, 0x00#8, 0xb4#8,
    0x4c#8, 0x02#8, 0x00#8, 0xb4#8, 0x8d#8, 0x05#8, 0x00#8, 0xd1#8, 0x0e#8, 0x05#8, 0x00#8, 0xd1#8, 0xef#8, 0x03#8, 0x0a#8, 0xaa#8,
    0xf0#8, 0x03#8, 0x0b#8, 0xaa#8, 0xf1#8, 0x15#8, 0x40#8, 0x38#8, 0x12#8, 0x16#8, 0x40#8, 0x38#8, 0x3f#8, 0x02#8, 0x12#8, 0x6b#8,
    0x03#8, 0xfe#8, 0xff#8, 0x54#8, 0x5f#8, 0x02#8, 0x11#8, 0x6b#8, 0x23#8, 0x01#8, 0x00#8, 0x54#8, 0xbf#8, 0x01#8, 0x00#8, 0xf1#8,
    0xf1#8, 0x07#8, 0x9f#8, 0x1a#8, 0xae#8, 0x00#8, 0x00#8, 0xb4#8, 0xf2#8, 0x03#8, 0x0d#8, 0xaa#8, 0xad#8, 0x05#8, 0x00#8, 0xd1#8,
    0xce#8, 0x05#8, 0x00#8, 0xd1#8, 0x92#8, 0xfe#8, 0xff#8, 0xb5#8, 0xd1#8, 0xfc#8, 0xff#8, 0x35#8, 0xef#8, 0x03#8, 0x09#8, 0x2a#8,
    0x68#8, 0x02#8, 0x00#8, 0xb4#8, 0xef#8, 0x03#8, 0x09#8, 0x2a#8, 0x2c#8, 0x02#8, 0x00#8, 0xb4#8, 0x8c#8, 0x05#8, 0x00#8, 0xd1#8,
    0x0d#8, 0x05#8, 0x00#8, 0xd1#8, 0xee#8, 0x03#8, 0x0a#8, 0xaa#8, 0x6f#8, 0x15#8, 0x40#8, 0x38#8, 0xd0#8, 0x15#8, 0x40#8, 0x38#8,
    0xff#8, 0x01#8, 0x10#8, 0x6b#8, 0x63#8, 0x01#8, 0x00#8, 0x54#8, 0x1f#8, 0x02#8, 0x0f#8, 0x6b#8, 0x83#8, 0xfa#8, 0xff#8, 0x54#8,
    0xbf#8, 0x01#8, 0x00#8, 0xf1#8, 0xef#8, 0x07#8, 0x9f#8, 0x1a#8, 0xac#8, 0x00#8, 0x00#8, 0xb4#8, 0xf0#8, 0x03#8, 0x0d#8, 0xaa#8,
    0xad#8, 0x05#8, 0x00#8, 0xd1#8, 0x8c#8, 0x05#8, 0x00#8, 0xd1#8, 0x90#8, 0xfe#8, 0xff#8, 0xb5#8, 0x8f#8, 0xf9#8, 0xff#8, 0x34#8,
    0x8b#8, 0x06#8, 0x40#8, 0xf9#8, 0x4b#8, 0xfa#8, 0xff#8, 0xb5#8, 0x95#8, 0x22#8, 0x00#8, 0x91#8, 0xb6#8, 0xff#8, 0xff#8, 0x17#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x4c, kind := .call26, target := .sym "malloc" false, addend := 0 },
    { offset := 0x84, kind := .call26, target := .sym "_ZNSt3__127__tree_balance_after_insertB9nqn220108IPNS_16__tree_node_baseIPvEEEEvT_S5_" true, addend := 0 },
    { offset := 0xf8, kind := .call26, target := .sym "malloc" false, addend := 0 },
    { offset := 0x12c, kind := .call26, target := .sym "_ZNSt3__127__tree_balance_after_insertB9nqn220108IPNS_16__tree_node_baseIPvEEEEvT_S5_" true, addend := 0 },
    { offset := 0x220, kind := .call26, target := .sym "abort" false, addend := 0 }
  ]
}

/-! ## 4. Non-GOT Relocation Checks -/

theorem rbTreeDeleterCanonAtom_nonGot (nodeSize : Nat) :
    nonGotRelocs (rbTreeDeleterCanonAtom nodeSize).relocs = true := by
  dsimp only [rbTreeDeleterCanonAtom]
  decide

theorem rbTryKeyExtract48CanonAtom_nonGot :
    nonGotRelocs rbTryKeyExtract48CanonAtom.relocs = true := by
  decide

theorem rbTryKeyExtract72ZeroCanonAtom_nonGot :
    nonGotRelocs rbTryKeyExtract72ZeroCanonAtom.relocs = true := by
  decide

theorem rbTryKeyExtract88Pod40CanonAtom_nonGot :
    nonGotRelocs rbTryKeyExtract88Pod40CanonAtom.relocs = true := by
  decide

theorem rbInsertRange48CanonAtom_nonGot :
    nonGotRelocs rbInsertRange48CanonAtom.relocs = true := by
  decide

/-! ## 5. Placement Retagging Maps & `by decide` Matchers -/

/-- Single-atom `AtomId` retagging map (`canonId ↦ realId`). -/
@[expose] def rbTreeIdMap1 (canonId realId : AtomId) (a : AtomId) : AtomId :=
  if a == canonId then realId else a

/-- Symbol retagging map for `__tree_deleter::operator()` (`rbTreeDeleterSelfSym ↦ selfSym`,
    leaving `_ZdlPvm` unchanged). -/
@[expose] def rbTreeDeleterSymMap (selfSym : String) (s : String) : String :=
  if s == rbTreeDeleterSelfSym then selfSym else s

/-- Symbol retagging map for `<__tree>` insertion routines calling `__tree_balance_after_insert`
    (`rbTreeBalanceAfterInsertSym ↦ balSym`, leaving `_Znwm`, `malloc`, `abort` unchanged). -/
@[expose] def rbTreeBalanceSymMap (balSym : String) (s : String) : String :=
  if s == rbTreeBalanceAfterInsertSym then balSym else s

/-- Decidable (`by decide`) matcher for LLVM 22 `libc++` immediate-parametric POD
    `std::__1::__tree::__tree_deleter::operator()` with node size `nodeSize` and recursive
    self-call symbol `selfSym`. -/
@[expose] def isRbTreeDeleterAtom (nodeSize : Nat) (atom : CodeAtom)
    (selfSym : String := rbTreeDeleterSelfSym) : Bool :=
  let idMap := rbTreeIdMap1 canonRbTreeDeleterId atom.id
  let symMap := rbTreeDeleterSymMap selfSym
  atom.bytes == (rbTreeDeleterCanonAtom nodeSize).bytes &&
  atom.relocs == (rbTreeDeleterCanonAtom nodeSize).relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for 48-byte `std::set<ByteSlice>`
    `std::__1::__try_key_extraction_impl` calling `balSym`. -/
@[expose] def isRbTryKeyExtract48Atom (atom : CodeAtom)
    (balSym : String := rbTreeBalanceAfterInsertSym) : Bool :=
  let idMap := rbTreeIdMap1 canonRbTryKeyExtract48Id atom.id
  let symMap := rbTreeBalanceSymMap balSym
  atom.bytes == rbTryKeyExtract48CanonAtom.bytes &&
  atom.relocs == rbTryKeyExtract48CanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for 72-byte `std::map<ByteSlice, Zero24>`
    piecewise `std::__1::__try_key_extraction_impl` calling `balSym`. -/
@[expose] def isRbTryKeyExtract72ZeroAtom (atom : CodeAtom)
    (balSym : String := rbTreeBalanceAfterInsertSym) : Bool :=
  let idMap := rbTreeIdMap1 canonRbTryKeyExtract72ZeroId atom.id
  let symMap := rbTreeBalanceSymMap balSym
  atom.bytes == rbTryKeyExtract72ZeroCanonAtom.bytes &&
  atom.relocs == rbTryKeyExtract72ZeroCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for 88-byte `std::map<ByteSlice, Pod40>`
    `std::__1::__try_key_extraction_impl` calling `balSym`. -/
@[expose] def isRbTryKeyExtract88Pod40Atom (atom : CodeAtom)
    (balSym : String := rbTreeBalanceAfterInsertSym) : Bool :=
  let idMap := rbTreeIdMap1 canonRbTryKeyExtract88Pod40Id atom.id
  let symMap := rbTreeBalanceSymMap balSym
  atom.bytes == rbTryKeyExtract88Pod40CanonAtom.bytes &&
  atom.relocs == rbTryKeyExtract88Pod40CanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for 48-byte `std::set<ByteSlice>`
    `std::__1::__tree::__insert_range_unique` hint-insertion lambda calling `balSym`. -/
@[expose] def isRbInsertRange48Atom (atom : CodeAtom)
    (balSym : String := rbTreeBalanceAfterInsertSym) : Bool :=
  let idMap := rbTreeIdMap1 canonRbInsertRange48Id atom.id
  let symMap := rbTreeBalanceSymMap balSym
  atom.bytes == rbInsertRange48CanonAtom.bytes &&
  atom.relocs == rbInsertRange48CanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-! ## 6. Placement Transport Lemmas (`pullPlacement0`) -/

/-- Transport `CodeAtomLoaded real pl` onto `canon` under `pullPlacement0` whenever `real`
    matches `canon`'s bytes, remapped non-GOT relocations, and 4-byte alignment. -/
theorem codeAtomLoaded_of_rbRetag0_match {real canon : CodeAtom} {pl : LinkPlacement}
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

/-- Transport `AtomVeneersLoaded real pl` onto `canon` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_rbRetag0 {real canon : CodeAtom} {pl : LinkPlacement}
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

/-- Transport `CodeAtomLoaded real pl` onto `rbTreeDeleterCanonAtom nodeSize` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_rbTreeDeleter_match {nodeSize : Nat} {real : CodeAtom}
    {pl : LinkPlacement} {selfSym : String}
    (hMatch : isRbTreeDeleterAtom nodeSize real selfSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded (rbTreeDeleterCanonAtom nodeSize)
        (pullPlacement0 pl
          (rbTreeIdMap1 canonRbTreeDeleterId real.id)
          (rbTreeDeleterSymMap selfSym)) := by
  unfold isRbTreeDeleterAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_rbRetag0_match
    (by simp [rbTreeIdMap1, rbTreeDeleterCanonAtom, canonRbTreeDeleterId])
    rfl hAlign hBytes hRels (rbTreeDeleterCanonAtom_nonGot nodeSize)

/-- Transport `AtomVeneersLoaded real pl` onto `rbTreeDeleterCanonAtom nodeSize` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_rbTreeDeleter_match {nodeSize : Nat} {real : CodeAtom}
    {pl : LinkPlacement} {selfSym : String}
    (hMatch : isRbTreeDeleterAtom nodeSize real selfSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded (rbTreeDeleterCanonAtom nodeSize)
        (pullPlacement0 pl
          (rbTreeIdMap1 canonRbTreeDeleterId real.id)
          (rbTreeDeleterSymMap selfSym)) := by
  unfold isRbTreeDeleterAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_rbRetag0
    (by simp [rbTreeIdMap1, rbTreeDeleterCanonAtom, canonRbTreeDeleterId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `rbTryKeyExtract48CanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_rbTryKeyExtract48_match {real : CodeAtom} {pl : LinkPlacement}
    {balSym : String}
    (hMatch : isRbTryKeyExtract48Atom real balSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded rbTryKeyExtract48CanonAtom
        (pullPlacement0 pl
          (rbTreeIdMap1 canonRbTryKeyExtract48Id real.id)
          (rbTreeBalanceSymMap balSym)) := by
  unfold isRbTryKeyExtract48Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_rbRetag0_match
    (by simp [rbTreeIdMap1, rbTryKeyExtract48CanonAtom, canonRbTryKeyExtract48Id])
    rfl hAlign hBytes hRels rbTryKeyExtract48CanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `rbTryKeyExtract48CanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_rbTryKeyExtract48_match {real : CodeAtom} {pl : LinkPlacement}
    {balSym : String}
    (hMatch : isRbTryKeyExtract48Atom real balSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded rbTryKeyExtract48CanonAtom
        (pullPlacement0 pl
          (rbTreeIdMap1 canonRbTryKeyExtract48Id real.id)
          (rbTreeBalanceSymMap balSym)) := by
  unfold isRbTryKeyExtract48Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_rbRetag0
    (by simp [rbTreeIdMap1, rbTryKeyExtract48CanonAtom, canonRbTryKeyExtract48Id]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `rbTryKeyExtract72ZeroCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_rbTryKeyExtract72Zero_match {real : CodeAtom} {pl : LinkPlacement}
    {balSym : String}
    (hMatch : isRbTryKeyExtract72ZeroAtom real balSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded rbTryKeyExtract72ZeroCanonAtom
        (pullPlacement0 pl
          (rbTreeIdMap1 canonRbTryKeyExtract72ZeroId real.id)
          (rbTreeBalanceSymMap balSym)) := by
  unfold isRbTryKeyExtract72ZeroAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_rbRetag0_match
    (by simp [rbTreeIdMap1, rbTryKeyExtract72ZeroCanonAtom, canonRbTryKeyExtract72ZeroId])
    rfl hAlign hBytes hRels rbTryKeyExtract72ZeroCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `rbTryKeyExtract72ZeroCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_rbTryKeyExtract72Zero_match {real : CodeAtom} {pl : LinkPlacement}
    {balSym : String}
    (hMatch : isRbTryKeyExtract72ZeroAtom real balSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded rbTryKeyExtract72ZeroCanonAtom
        (pullPlacement0 pl
          (rbTreeIdMap1 canonRbTryKeyExtract72ZeroId real.id)
          (rbTreeBalanceSymMap balSym)) := by
  unfold isRbTryKeyExtract72ZeroAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_rbRetag0
    (by simp [rbTreeIdMap1, rbTryKeyExtract72ZeroCanonAtom, canonRbTryKeyExtract72ZeroId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `rbTryKeyExtract88Pod40CanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_rbTryKeyExtract88Pod40_match {real : CodeAtom} {pl : LinkPlacement}
    {balSym : String}
    (hMatch : isRbTryKeyExtract88Pod40Atom real balSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded rbTryKeyExtract88Pod40CanonAtom
        (pullPlacement0 pl
          (rbTreeIdMap1 canonRbTryKeyExtract88Pod40Id real.id)
          (rbTreeBalanceSymMap balSym)) := by
  unfold isRbTryKeyExtract88Pod40Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_rbRetag0_match
    (by simp [rbTreeIdMap1, rbTryKeyExtract88Pod40CanonAtom, canonRbTryKeyExtract88Pod40Id])
    rfl hAlign hBytes hRels rbTryKeyExtract88Pod40CanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `rbTryKeyExtract88Pod40CanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_rbTryKeyExtract88Pod40_match {real : CodeAtom} {pl : LinkPlacement}
    {balSym : String}
    (hMatch : isRbTryKeyExtract88Pod40Atom real balSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded rbTryKeyExtract88Pod40CanonAtom
        (pullPlacement0 pl
          (rbTreeIdMap1 canonRbTryKeyExtract88Pod40Id real.id)
          (rbTreeBalanceSymMap balSym)) := by
  unfold isRbTryKeyExtract88Pod40Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_rbRetag0
    (by simp [rbTreeIdMap1, rbTryKeyExtract88Pod40CanonAtom, canonRbTryKeyExtract88Pod40Id]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `rbInsertRange48CanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_rbInsertRange48_match {real : CodeAtom} {pl : LinkPlacement}
    {balSym : String}
    (hMatch : isRbInsertRange48Atom real balSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded rbInsertRange48CanonAtom
        (pullPlacement0 pl
          (rbTreeIdMap1 canonRbInsertRange48Id real.id)
          (rbTreeBalanceSymMap balSym)) := by
  unfold isRbInsertRange48Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_rbRetag0_match
    (by simp [rbTreeIdMap1, rbInsertRange48CanonAtom, canonRbInsertRange48Id])
    rfl hAlign hBytes hRels rbInsertRange48CanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `rbInsertRange48CanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_rbInsertRange48_match {real : CodeAtom} {pl : LinkPlacement}
    {balSym : String}
    (hMatch : isRbInsertRange48Atom real balSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded rbInsertRange48CanonAtom
        (pullPlacement0 pl
          (rbTreeIdMap1 canonRbInsertRange48Id real.id)
          (rbTreeBalanceSymMap balSym)) := by
  unfold isRbInsertRange48Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_rbRetag0
    (by simp [rbTreeIdMap1, rbInsertRange48CanonAtom, canonRbInsertRange48Id]) hRels

end VerifiedLibraries.Libcxx.RbTree

end

namespace VerifiedLibraries.Libcxx.RbTree

/-! ## 7. Self-Match Sanity Checks -/

private example : isRbTreeDeleterAtom 48 (rbTreeDeleterCanonAtom 48) = true := by decide
private example : isRbTreeDeleterAtom 80 (rbTreeDeleterCanonAtom 80) = true := by decide
private example : isRbTreeDeleterAtom 88 (rbTreeDeleterCanonAtom 88) = true := by decide

private example :
    isRbTreeDeleterAtom 88
      { rbTreeDeleterCanonAtom 88 with
        id := ⟨"other_obj", 7⟩
        relocs := (rbTreeDeleterCanonAtom 88).relocs.map
          (AtomSep.ObjLink.remapReloc0 id
            (rbTreeDeleterSymMap "__custom_tree_deleter_88")) }
      "__custom_tree_deleter_88" = true := by
  decide

private example : isRbTryKeyExtract48Atom rbTryKeyExtract48CanonAtom = true := by decide
private example : isRbTryKeyExtract72ZeroAtom rbTryKeyExtract72ZeroCanonAtom = true := by decide
private example : isRbTryKeyExtract88Pod40Atom rbTryKeyExtract88Pod40CanonAtom = true := by decide
private example : isRbInsertRange48Atom rbInsertRange48CanonAtom = true := by decide

private example :
    isRbTryKeyExtract88Pod40Atom
      { rbTryKeyExtract88Pod40CanonAtom with
        id := ⟨"other_obj", 9⟩
        relocs := rbTryKeyExtract88Pod40CanonAtom.relocs.map
          (AtomSep.ObjLink.remapReloc0 id
            (rbTreeBalanceSymMap
              "_ZNSt3__127__tree_balance_after_insertB9nin220108IPNS_16__tree_node_baseIPvEEEEvT_S5_")) }
      "_ZNSt3__127__tree_balance_after_insertB9nin220108IPNS_16__tree_node_baseIPvEEEEvT_S5_" = true := by
  decide

end VerifiedLibraries.Libcxx.RbTree
