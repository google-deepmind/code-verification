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
# Canonical Byte-Matched `CodeAtom` Templates for LLVM 22 `libc++` `<deque>`

Defines the canonical AArch64 `CodeAtom` templates, `by decide` byte/relocation matchers
(supporting both `.sym` and `.atom` relocation targets), placement-pullback transport lemmas, and
persistent `LiveVeneersLoaded` bundles for LLVM 22 `libc++` `std::__1::__split_buffer<T*>` and
`std::__1::deque<T>`:
1. `splitBufPtrEmplaceBackCanonAtom` (`276` B, `69` insns, `4` `.call26` relocs):
   `std::__1::__split_buffer<T*>::emplace_back` (both `T*&` and `T*&&` overloads are
   byte-identical; live sites `0x58` `memmove`, `0x98` `_Znwm`, `0xe4` `_ZdlPvm`; dead throw site
   `0x110`).
2. `splitBufPtrEmplaceFrontCanonAtom` (`276` B, `69` insns, `4` `.call26` relocs):
   `std::__1::__split_buffer<T*>::emplace_front` (both `T*&` and `T*&&` overloads are
   byte-identical; live sites `0x64` `memmove`, `0x94` `_Znwm`, `0xe4` `_ZdlPvm`; dead throw site
   `0x110`).
3. `dequeAddBackCapCanonAtom (blockCap blockBytes : Nat)` (`480` B, `120` insns, `12` `.call26`
   relocs): immediate-parametric `std::__1::deque<T>::__add_back_capacity()` varying only in
   `+0x018` (`subs x8, x8, #blockCap`) and `+0x068`/`+0x0bc` (`mov w0, #blockBytes`), plus seven
   concrete canonical instantiations (`512x4096`, `256x4096`, `170x4080`, `128x4096`, `102x4080`,
   `85x4080`, `64x4096`) with literal bytes/relocs for `decompile.toml` certificate generation.
   Live call sites are `0x48`, `0x74`, `0x84`, `0xa8`, `0xc4`, `0x114`, `0x15c`, `0x17c`, `0x18c`;
   unreachable/dead sites `0x1ac`, `0x1c8`, and `0x1dc` are left unconstrained in
   `DequeAddBackCapLiveVeneersLoaded`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace VerifiedLibraries.Libcxx.Deque

open Arm64 AtomSep AtomSep.ObjLink AtomSep.ABI.V2

/-! ## 1. Canonical Atom IDs, Symbol Names, & Immediate Encoders -/

/-- Canonical `AtomId` for `std::__1::__split_buffer<T*>::emplace_back`. -/
@[expose] def canonSplitBufPtrEmplaceBackId : AtomId := AtomId.mk "libcxx_deque_canon" 0

/-- Canonical `AtomId` for `std::__1::__split_buffer<T*>::emplace_front`. -/
@[expose] def canonSplitBufPtrEmplaceFrontId : AtomId := AtomId.mk "libcxx_deque_canon" 1

/-- Canonical `AtomId` for `std::__1::deque<T>::__add_back_capacity()`. -/
@[expose] def canonDequeAddBackCapId : AtomId := AtomId.mk "libcxx_deque_canon" 2

/-- Canonical mangled symbol name for `std::__throw_bad_array_new_length()`. -/
@[expose] def dequeThrowBadArrayNewLengthSym : String :=
  "_ZSt28__throw_bad_array_new_lengthB9nqn220108v"

/-- Canonical placeholder symbol name for `std::__1::__split_buffer<T*>::emplace_back(T*&)`. -/
@[expose] def dequeSplitBufEmplaceBackLvalSym : String :=
  "__libcxx_deque_split_buf_emplace_back_lval"

/-- Canonical placeholder symbol name for `std::__1::__split_buffer<T*>::emplace_back(T*&&)`. -/
@[expose] def dequeSplitBufEmplaceBackRvalSym : String :=
  "__libcxx_deque_split_buf_emplace_back_rval"

/-- Canonical placeholder symbol name for `std::__1::__split_buffer<T*>::emplace_front(T*&)`. -/
@[expose] def dequeSplitBufEmplaceFrontLvalSym : String :=
  "__libcxx_deque_split_buf_emplace_front_lval"

/-- Canonical placeholder symbol name for `std::__1::__split_buffer<T*>::emplace_front(T*&&)`. -/
@[expose] def dequeSplitBufEmplaceFrontRvalSym : String :=
  "__libcxx_deque_split_buf_emplace_front_rval"

/-- Encode little-endian 4-byte AArch64 instruction word `w`. -/
@[expose] def encodeLe32Bytes (w : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 w, BitVec.ofNat 8 (w >>> 8), BitVec.ofNat 8 (w >>> 16), BitVec.ofNat 8 (w >>> 24)]

/-- AArch64 encoding of `subs x8, x8, #blockCap` (`+0x018` in `__add_back_capacity`), using
    `sh = 1, imm12 = 1` (`0xf1400508`) when `blockCap = 4096` and unshifted `imm12` for
    `blockCap < 4096`. -/
@[expose] def dequeAddBackCapSubsWord (blockCap : Nat) : Nat :=
  if blockCap == 4096 then 0xf1400508
  else 0xf1000108 ||| ((blockCap &&& 0xfff) <<< 10)

/-- AArch64 encoding of `mov w0, #blockBytes` (`+0x068` and `+0x0bc` in `__add_back_capacity`). -/
@[expose] def dequeAddBackCapMovWord (blockBytes : Nat) : Nat :=
  0x52800000 ||| ((blockBytes &&& 0xffff) <<< 5)

/-! ## 2. Canonical `CodeAtom` Templates -/

/-- Canonical `CodeAtom` (`276` B, `69` insns, `4` `.call26` relocs) for LLVM 22 `libc++`
    `std::__1::__split_buffer<T*>::emplace_back` (`T*&` and `T*&&` overloads). -/
@[expose] def splitBufPtrEmplaceBackCanonAtom : CodeAtom := {
  id := canonSplitBufPtrEmplaceBackId,
  debugName := ".text._ZNSt3__114__split_bufferIPvNS_9allocatorIS1_EENS_29__split_buffer_pointer_layoutEE12emplace_backIJRS1_EEEvDpOT_",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0x18#8, 0x20#8, 0x41#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x04#8, 0xa9#8,
    0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xfa#8, 0x67#8, 0x01#8, 0xa9#8, 0x1f#8, 0x01#8, 0x18#8, 0xeb#8,
    0xf6#8, 0x57#8, 0x03#8, 0xa9#8, 0x41#8, 0x06#8, 0x00#8, 0x54#8, 0x75#8, 0x52#8, 0x40#8, 0xa9#8, 0x89#8, 0x02#8, 0x15#8, 0xeb#8,
    0x20#8, 0x02#8, 0x00#8, 0x54#8, 0x28#8, 0xfd#8, 0x43#8, 0x93#8, 0x02#8, 0x03#8, 0x14#8, 0xcb#8, 0xf5#8, 0x03#8, 0x01#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x08#8, 0xfd#8, 0x48#8, 0x8b#8, 0x08#8, 0xfd#8, 0x41#8, 0xd3#8,
    0x16#8, 0xf1#8, 0x7d#8, 0xd3#8, 0x80#8, 0x02#8, 0x16#8, 0xcb#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x06#8, 0x40#8, 0xf9#8,
    0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x18#8, 0x03#8, 0x16#8, 0xcb#8, 0x08#8, 0x01#8, 0x16#8, 0xcb#8, 0x68#8, 0x06#8, 0x00#8, 0xf9#8,
    0x1f#8, 0x00#8, 0x00#8, 0x14#8, 0x16#8, 0x01#8, 0x15#8, 0xcb#8, 0x1f#8, 0x03#8, 0x14#8, 0xeb#8, 0xc8#8, 0xfe#8, 0x42#8, 0x93#8,
    0x1a#8, 0x15#8, 0x9f#8, 0x9a#8, 0x48#8, 0xff#8, 0x7d#8, 0xd3#8, 0x48#8, 0x04#8, 0x00#8, 0xb5#8, 0x57#8, 0xf3#8, 0x7d#8, 0xd3#8,
    0xf9#8, 0x03#8, 0x01#8, 0xaa#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x48#8, 0xff#8, 0x42#8, 0xd3#8,
    0x0b#8, 0x03#8, 0x14#8, 0xeb#8, 0x09#8, 0x00#8, 0x17#8, 0x8b#8, 0x08#8, 0x0c#8, 0x08#8, 0x8b#8, 0xea#8, 0x03#8, 0x08#8, 0xaa#8,
    0x00#8, 0x01#8, 0x00#8, 0x54#8, 0x0a#8, 0x01#8, 0x0b#8, 0x8b#8, 0xec#8, 0x03#8, 0x08#8, 0xaa#8, 0xed#8, 0x03#8, 0x14#8, 0xaa#8,
    0xae#8, 0x85#8, 0x40#8, 0xf8#8, 0x6b#8, 0x21#8, 0x00#8, 0xf1#8, 0x8e#8, 0x85#8, 0x00#8, 0xf8#8, 0xa1#8, 0xff#8, 0xff#8, 0x54#8,
    0x60#8, 0x22#8, 0x00#8, 0xa9#8, 0x6a#8, 0x26#8, 0x01#8, 0xa9#8, 0x94#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8, 0x28#8, 0x00#8, 0x40#8, 0xf9#8,
    0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xfa#8, 0x67#8, 0x41#8, 0xa9#8, 0x08#8, 0x87#8, 0x00#8, 0xf8#8, 0x78#8, 0x0a#8, 0x00#8, 0xf9#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x58, kind := .call26, target := .sym "memmove" false, addend := 0 },
    { offset := 0x98, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0xe4, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x110, kind := .call26, target := .sym "_ZSt28__throw_bad_array_new_lengthB9nqn220108v" true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`276` B, `69` insns, `4` `.call26` relocs) for LLVM 22 `libc++`
    `std::__1::__split_buffer<T*>::emplace_front` (`T*&` and `T*&&` overloads). -/
@[expose] def splitBufPtrEmplaceFrontCanonAtom : CodeAtom := {
  id := canonSplitBufPtrEmplaceFrontId,
  debugName := ".text._ZNSt3__114__split_bufferIPvNS_9allocatorIS1_EENS_29__split_buffer_pointer_layoutEE13emplace_frontIJRS1_EEEvDpOT_",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8, 0x16#8, 0x54#8, 0x40#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x04#8, 0xa9#8,
    0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xf4#8, 0x03#8, 0x01#8, 0xaa#8, 0xfa#8, 0x67#8, 0x01#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
    0xbf#8, 0x02#8, 0x16#8, 0xeb#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0x60#8, 0x00#8, 0x00#8, 0x54#8, 0xf9#8, 0x03#8, 0x15#8, 0xaa#8,
    0x2f#8, 0x00#8, 0x00#8, 0x14#8, 0x7a#8, 0x22#8, 0x41#8, 0xa9#8, 0x09#8, 0x01#8, 0x1a#8, 0xeb#8, 0xa0#8, 0x01#8, 0x00#8, 0x54#8,
    0x28#8, 0xfd#8, 0x43#8, 0x93#8, 0x42#8, 0x03#8, 0x15#8, 0xcb#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8,
    0x08#8, 0xfd#8, 0x48#8, 0x8b#8, 0x08#8, 0xfd#8, 0x41#8, 0xd3#8, 0x56#8, 0x0f#8, 0x08#8, 0x8b#8, 0xc0#8, 0x02#8, 0x02#8, 0xcb#8,
    0xd9#8, 0x02#8, 0x02#8, 0xcb#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x76#8, 0x0a#8, 0x00#8, 0xf9#8, 0x20#8, 0x00#8, 0x00#8, 0x14#8,
    0x17#8, 0x01#8, 0x16#8, 0xcb#8, 0x5f#8, 0x03#8, 0x15#8, 0xeb#8, 0xe8#8, 0xfe#8, 0x42#8, 0x93#8, 0x08#8, 0x15#8, 0x9f#8, 0x9a#8,
    0x09#8, 0xfd#8, 0x7d#8, 0xd3#8, 0x69#8, 0x04#8, 0x00#8, 0xb5#8, 0x18#8, 0xf1#8, 0x7d#8, 0xd3#8, 0x19#8, 0xf9#8, 0x7f#8, 0xd3#8,
    0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x28#8, 0x1b#8, 0x00#8, 0x91#8, 0x4a#8, 0x03#8, 0x15#8, 0xeb#8,
    0x08#8, 0xf1#8, 0x7d#8, 0x92#8, 0x19#8, 0x00#8, 0x08#8, 0x8b#8, 0x08#8, 0x00#8, 0x18#8, 0x8b#8, 0xe9#8, 0x03#8, 0x19#8, 0xaa#8,
    0x00#8, 0x01#8, 0x00#8, 0x54#8, 0x29#8, 0x03#8, 0x0a#8, 0x8b#8, 0xeb#8, 0x03#8, 0x19#8, 0xaa#8, 0xec#8, 0x03#8, 0x15#8, 0xaa#8,
    0x8d#8, 0x85#8, 0x40#8, 0xf8#8, 0x4a#8, 0x21#8, 0x00#8, 0xf1#8, 0x6d#8, 0x85#8, 0x00#8, 0xf8#8, 0xa1#8, 0xff#8, 0xff#8, 0x54#8,
    0x60#8, 0x66#8, 0x00#8, 0xa9#8, 0x69#8, 0x22#8, 0x01#8, 0xa9#8, 0xb5#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x79#8, 0x06#8, 0x40#8, 0xf9#8, 0x88#8, 0x02#8, 0x40#8, 0xf9#8,
    0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0x28#8, 0x8f#8, 0x1f#8, 0xf8#8, 0x79#8, 0x06#8, 0x00#8, 0xf9#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfa#8, 0x67#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x64, kind := .call26, target := .sym "memmove" false, addend := 0 },
    { offset := 0x94, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0xe4, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x110, kind := .call26, target := .sym "_ZSt28__throw_bad_array_new_lengthB9nqn220108v" true, addend := 0 }
  ]
}

/-- Constant byte prefix `[0x000..0x018)` of `std::__1::deque<T>::__add_back_capacity()`. -/
@[expose] def dequeAddBackCapBytesSeg0 : List (BitVec 8) := [
  0xff#8, 0xc3#8, 0x01#8, 0xd1#8, 0x08#8, 0x10#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x06#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8,
  0xfd#8, 0x7b#8, 0x02#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8
]

/-- Constant byte segment `[0x01c..0x068)` of `std::__1::deque<T>::__add_back_capacity()`. -/
@[expose] def dequeAddBackCapBytesSeg1 : List (BitVec 8) := [
  0xfa#8, 0x67#8, 0x03#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x04#8, 0xa9#8, 0xf6#8, 0x57#8, 0x05#8, 0xa9#8, 0x43#8, 0x01#8, 0x00#8, 0x54#8,
  0x69#8, 0x06#8, 0x40#8, 0xf9#8, 0x68#8, 0x12#8, 0x00#8, 0xf9#8, 0x28#8, 0x85#8, 0x40#8, 0xf8#8, 0x69#8, 0x06#8, 0x00#8, 0xf9#8,
  0xe8#8, 0x03#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
  0x45#8, 0x00#8, 0x00#8, 0x14#8, 0x74#8, 0x22#8, 0x41#8, 0xa9#8, 0x69#8, 0x62#8, 0x40#8, 0xa9#8, 0x9a#8, 0x02#8, 0x18#8, 0xcb#8,
  0x0a#8, 0x01#8, 0x09#8, 0xcb#8, 0x5f#8, 0x03#8, 0x0a#8, 0xeb#8, 0x42#8, 0x01#8, 0x00#8, 0x54#8
]

/-- Constant byte segment `[0x06c..0x0bc)` of `std::__1::deque<T>::__add_back_capacity()`. -/
@[expose] def dequeAddBackCapBytesSeg2 : List (BitVec 8) := [
  0x1f#8, 0x01#8, 0x14#8, 0xeb#8, 0x60#8, 0x08#8, 0x00#8, 0x54#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x00#8, 0xf9#8,
  0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x36#8, 0x00#8, 0x00#8, 0x14#8,
  0x4a#8, 0xfd#8, 0x42#8, 0x93#8, 0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0x48#8, 0x15#8, 0x9f#8, 0x9a#8, 0x09#8, 0xfd#8, 0x7d#8, 0xd3#8,
  0x09#8, 0x0a#8, 0x00#8, 0xb5#8, 0x17#8, 0xf1#8, 0x7d#8, 0xd3#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
  0x16#8, 0x00#8, 0x1a#8, 0x8b#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x19#8, 0x00#8, 0x17#8, 0x8b#8, 0xe0#8, 0x5b#8, 0x00#8, 0xa9#8
]

/-- Constant byte suffix `[0x0c0..0x1e0)` of `std::__1::deque<T>::__add_back_capacity()`. -/
@[expose] def dequeAddBackCapBytesSeg3 : List (BitVec 8) := [
  0xf9#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x02#8, 0x1a#8, 0xeb#8, 0x21#8, 0x01#8, 0x00#8, 0x54#8,
  0x9f#8, 0x02#8, 0x18#8, 0xeb#8, 0x80#8, 0x06#8, 0x00#8, 0x54#8, 0x48#8, 0xff#8, 0x43#8, 0x93#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8,
  0x08#8, 0xfd#8, 0x48#8, 0x8b#8, 0x08#8, 0xfd#8, 0x41#8, 0xd3#8, 0xd6#8, 0x0e#8, 0x08#8, 0xcb#8, 0xf6#8, 0x07#8, 0x00#8, 0xf9#8,
  0xe8#8, 0x03#8, 0x15#8, 0xaa#8, 0xf5#8, 0x03#8, 0x16#8, 0xaa#8, 0x9f#8, 0x02#8, 0x18#8, 0xeb#8, 0xa0#8, 0x86#8, 0x00#8, 0xf8#8,
  0xf5#8, 0x0b#8, 0x00#8, 0xf9#8, 0x60#8, 0x01#8, 0x00#8, 0x54#8, 0x94#8, 0x22#8, 0x00#8, 0xd1#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8,
  0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x78#8, 0x06#8, 0x40#8, 0xf9#8, 0x9f#8, 0x02#8, 0x18#8, 0xeb#8,
  0x41#8, 0xff#8, 0xff#8, 0x54#8, 0xe8#8, 0x5b#8, 0x40#8, 0xa9#8, 0x74#8, 0x0a#8, 0x40#8, 0xf9#8, 0xf5#8, 0x67#8, 0x41#8, 0xa9#8,
  0x89#8, 0x02#8, 0x18#8, 0xcb#8, 0x60#8, 0x02#8, 0x40#8, 0xf9#8, 0x68#8, 0x5a#8, 0x00#8, 0xa9#8, 0x68#8, 0x0e#8, 0x40#8, 0xf9#8,
  0x29#8, 0xf1#8, 0x7d#8, 0x92#8, 0x75#8, 0x66#8, 0x01#8, 0xa9#8, 0x89#8, 0x02#8, 0x09#8, 0xcb#8, 0xe0#8, 0x63#8, 0x00#8, 0xa9#8,
  0xe9#8, 0x23#8, 0x01#8, 0xa9#8, 0x60#8, 0x00#8, 0x00#8, 0xb4#8, 0x01#8, 0x01#8, 0x00#8, 0xcb#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
  0xf4#8, 0x4f#8, 0x46#8, 0xa9#8, 0xf6#8, 0x57#8, 0x45#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x44#8, 0xa9#8, 0xfa#8, 0x67#8, 0x43#8, 0xa9#8,
  0xfd#8, 0x7b#8, 0x42#8, 0xa9#8, 0xff#8, 0xc3#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
  0xe0#8, 0x03#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
  0x68#8, 0x06#8, 0x40#8, 0xf9#8, 0x09#8, 0x85#8, 0x40#8, 0xf8#8, 0x68#8, 0x06#8, 0x00#8, 0xf9#8, 0xe9#8, 0x03#8, 0x00#8, 0xf9#8,
  0xa8#8, 0xff#8, 0xff#8, 0x17#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
  0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x00#8, 0xa9#8, 0x19#8, 0x20#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8,
  0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0xf9#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
  0x78#8, 0xd2#8, 0x40#8, 0xa9#8, 0xe8#8, 0x03#8, 0x16#8, 0xaa#8, 0xc8#8, 0xff#8, 0xff#8, 0x17#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
]

/-- Canonical 12-entry `.call26` relocation list for `std::__1::deque<T>::__add_back_capacity()`. -/
@[expose] def dequeAddBackCapCanonRelocs : List RelocSite := [
  { offset := 0x48, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_back_lval" true, addend := 0 },
  { offset := 0x74, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
  { offset := 0x84, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_back_rval" true, addend := 0 },
  { offset := 0xa8, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
  { offset := 0xc4, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
  { offset := 0x114, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_front_lval" true, addend := 0 },
  { offset := 0x15c, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
  { offset := 0x17c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
  { offset := 0x18c, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_front_rval" true, addend := 0 },
  { offset := 0x1ac, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
  { offset := 0x1c8, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
  { offset := 0x1dc, kind := .call26, target := .sym "_ZSt28__throw_bad_array_new_lengthB9nqn220108v" true, addend := 0 }
]

/-- Immediate-parametric canonical `CodeAtom` (`480` B, `120` insns, `12` `.call26` relocs) for
    LLVM 22 `libc++` `std::__1::deque<T>::__add_back_capacity()` with per-block capacity
    `blockCap` (`≤ 4096`) and block byte size `blockBytes` (`< 65536`). -/
@[expose] def dequeAddBackCapCanonAtom (blockCap blockBytes : Nat) : CodeAtom := {
  id := canonDequeAddBackCapId,
  debugName := ".text._ZNSt3__15dequeI4ElemNS_9allocatorIS1_EEE19__add_back_capacityEv",
  align := 4,
  bytes :=
    dequeAddBackCapBytesSeg0 ++
    encodeLe32Bytes (dequeAddBackCapSubsWord blockCap) ++
    dequeAddBackCapBytesSeg1 ++
    encodeLe32Bytes (dequeAddBackCapMovWord blockBytes) ++
    dequeAddBackCapBytesSeg2 ++
    encodeLe32Bytes (dequeAddBackCapMovWord blockBytes) ++
    dequeAddBackCapBytesSeg3,
  relocs := dequeAddBackCapCanonRelocs
}

/-- Concrete canonical `CodeAtom` (`480` B, `120` insns, `12` `.call26` relocs) for
    `std::__1::deque<T>::__add_back_capacity()` with `elemSize = 8` (`blockCap = 512`,
    `blockBytes = 4096`). -/
@[expose] def dequeAddBackCap512x4096CanonAtom : CodeAtom := {
  id := canonDequeAddBackCapId,
  debugName := ".text._ZNSt3__15dequeI4ElemNS_9allocatorIS1_EEE19__add_back_capacityEv",
  align := 4,
  bytes := [
    0xff#8, 0xc3#8, 0x01#8, 0xd1#8, 0x08#8, 0x10#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x06#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8,
    0xfd#8, 0x7b#8, 0x02#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8, 0x08#8, 0x01#8, 0x08#8, 0xf1#8, 0xfa#8, 0x67#8, 0x03#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x04#8, 0xa9#8, 0xf6#8, 0x57#8, 0x05#8, 0xa9#8, 0x43#8, 0x01#8, 0x00#8, 0x54#8, 0x69#8, 0x06#8, 0x40#8, 0xf9#8,
    0x68#8, 0x12#8, 0x00#8, 0xf9#8, 0x28#8, 0x85#8, 0x40#8, 0xf8#8, 0x69#8, 0x06#8, 0x00#8, 0xf9#8, 0xe8#8, 0x03#8, 0x00#8, 0xf9#8,
    0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x45#8, 0x00#8, 0x00#8, 0x14#8,
    0x74#8, 0x22#8, 0x41#8, 0xa9#8, 0x69#8, 0x62#8, 0x40#8, 0xa9#8, 0x9a#8, 0x02#8, 0x18#8, 0xcb#8, 0x0a#8, 0x01#8, 0x09#8, 0xcb#8,
    0x5f#8, 0x03#8, 0x0a#8, 0xeb#8, 0x42#8, 0x01#8, 0x00#8, 0x54#8, 0x00#8, 0x00#8, 0x82#8, 0x52#8, 0x1f#8, 0x01#8, 0x14#8, 0xeb#8,
    0x60#8, 0x08#8, 0x00#8, 0x54#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8,
    0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x36#8, 0x00#8, 0x00#8, 0x14#8, 0x4a#8, 0xfd#8, 0x42#8, 0x93#8,
    0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0x48#8, 0x15#8, 0x9f#8, 0x9a#8, 0x09#8, 0xfd#8, 0x7d#8, 0xd3#8, 0x09#8, 0x0a#8, 0x00#8, 0xb5#8,
    0x17#8, 0xf1#8, 0x7d#8, 0xd3#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x16#8, 0x00#8, 0x1a#8, 0x8b#8,
    0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x19#8, 0x00#8, 0x17#8, 0x8b#8, 0xe0#8, 0x5b#8, 0x00#8, 0xa9#8, 0x00#8, 0x00#8, 0x82#8, 0x52#8,
    0xf9#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x02#8, 0x1a#8, 0xeb#8, 0x21#8, 0x01#8, 0x00#8, 0x54#8,
    0x9f#8, 0x02#8, 0x18#8, 0xeb#8, 0x80#8, 0x06#8, 0x00#8, 0x54#8, 0x48#8, 0xff#8, 0x43#8, 0x93#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8,
    0x08#8, 0xfd#8, 0x48#8, 0x8b#8, 0x08#8, 0xfd#8, 0x41#8, 0xd3#8, 0xd6#8, 0x0e#8, 0x08#8, 0xcb#8, 0xf6#8, 0x07#8, 0x00#8, 0xf9#8,
    0xe8#8, 0x03#8, 0x15#8, 0xaa#8, 0xf5#8, 0x03#8, 0x16#8, 0xaa#8, 0x9f#8, 0x02#8, 0x18#8, 0xeb#8, 0xa0#8, 0x86#8, 0x00#8, 0xf8#8,
    0xf5#8, 0x0b#8, 0x00#8, 0xf9#8, 0x60#8, 0x01#8, 0x00#8, 0x54#8, 0x94#8, 0x22#8, 0x00#8, 0xd1#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8,
    0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x78#8, 0x06#8, 0x40#8, 0xf9#8, 0x9f#8, 0x02#8, 0x18#8, 0xeb#8,
    0x41#8, 0xff#8, 0xff#8, 0x54#8, 0xe8#8, 0x5b#8, 0x40#8, 0xa9#8, 0x74#8, 0x0a#8, 0x40#8, 0xf9#8, 0xf5#8, 0x67#8, 0x41#8, 0xa9#8,
    0x89#8, 0x02#8, 0x18#8, 0xcb#8, 0x60#8, 0x02#8, 0x40#8, 0xf9#8, 0x68#8, 0x5a#8, 0x00#8, 0xa9#8, 0x68#8, 0x0e#8, 0x40#8, 0xf9#8,
    0x29#8, 0xf1#8, 0x7d#8, 0x92#8, 0x75#8, 0x66#8, 0x01#8, 0xa9#8, 0x89#8, 0x02#8, 0x09#8, 0xcb#8, 0xe0#8, 0x63#8, 0x00#8, 0xa9#8,
    0xe9#8, 0x23#8, 0x01#8, 0xa9#8, 0x60#8, 0x00#8, 0x00#8, 0xb4#8, 0x01#8, 0x01#8, 0x00#8, 0xcb#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf4#8, 0x4f#8, 0x46#8, 0xa9#8, 0xf6#8, 0x57#8, 0x45#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x44#8, 0xa9#8, 0xfa#8, 0x67#8, 0x43#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0x42#8, 0xa9#8, 0xff#8, 0xc3#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x68#8, 0x06#8, 0x40#8, 0xf9#8, 0x09#8, 0x85#8, 0x40#8, 0xf8#8, 0x68#8, 0x06#8, 0x00#8, 0xf9#8, 0xe9#8, 0x03#8, 0x00#8, 0xf9#8,
    0xa8#8, 0xff#8, 0xff#8, 0x17#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x00#8, 0xa9#8, 0x19#8, 0x20#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0xf9#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
    0x78#8, 0xd2#8, 0x40#8, 0xa9#8, 0xe8#8, 0x03#8, 0x16#8, 0xaa#8, 0xc8#8, 0xff#8, 0xff#8, 0x17#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x48, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_back_lval" true, addend := 0 },
    { offset := 0x74, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x84, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_back_rval" true, addend := 0 },
    { offset := 0xa8, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0xc4, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x114, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_front_lval" true, addend := 0 },
    { offset := 0x15c, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x17c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x18c, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_front_rval" true, addend := 0 },
    { offset := 0x1ac, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x1c8, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x1dc, kind := .call26, target := .sym "_ZSt28__throw_bad_array_new_lengthB9nqn220108v" true, addend := 0 }
  ]
}

/-- Concrete canonical `CodeAtom` (`480` B, `120` insns, `12` `.call26` relocs) for
    `std::__1::deque<T>::__add_back_capacity()` with `elemSize = 16` (`blockCap = 256`,
    `blockBytes = 4096`). -/
@[expose] def dequeAddBackCap256x4096CanonAtom : CodeAtom := {
  id := canonDequeAddBackCapId,
  debugName := ".text._ZNSt3__15dequeI4ElemNS_9allocatorIS1_EEE19__add_back_capacityEv",
  align := 4,
  bytes := [
    0xff#8, 0xc3#8, 0x01#8, 0xd1#8, 0x08#8, 0x10#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x06#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8,
    0xfd#8, 0x7b#8, 0x02#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8, 0x08#8, 0x01#8, 0x04#8, 0xf1#8, 0xfa#8, 0x67#8, 0x03#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x04#8, 0xa9#8, 0xf6#8, 0x57#8, 0x05#8, 0xa9#8, 0x43#8, 0x01#8, 0x00#8, 0x54#8, 0x69#8, 0x06#8, 0x40#8, 0xf9#8,
    0x68#8, 0x12#8, 0x00#8, 0xf9#8, 0x28#8, 0x85#8, 0x40#8, 0xf8#8, 0x69#8, 0x06#8, 0x00#8, 0xf9#8, 0xe8#8, 0x03#8, 0x00#8, 0xf9#8,
    0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x45#8, 0x00#8, 0x00#8, 0x14#8,
    0x74#8, 0x22#8, 0x41#8, 0xa9#8, 0x69#8, 0x62#8, 0x40#8, 0xa9#8, 0x9a#8, 0x02#8, 0x18#8, 0xcb#8, 0x0a#8, 0x01#8, 0x09#8, 0xcb#8,
    0x5f#8, 0x03#8, 0x0a#8, 0xeb#8, 0x42#8, 0x01#8, 0x00#8, 0x54#8, 0x00#8, 0x00#8, 0x82#8, 0x52#8, 0x1f#8, 0x01#8, 0x14#8, 0xeb#8,
    0x60#8, 0x08#8, 0x00#8, 0x54#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8,
    0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x36#8, 0x00#8, 0x00#8, 0x14#8, 0x4a#8, 0xfd#8, 0x42#8, 0x93#8,
    0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0x48#8, 0x15#8, 0x9f#8, 0x9a#8, 0x09#8, 0xfd#8, 0x7d#8, 0xd3#8, 0x09#8, 0x0a#8, 0x00#8, 0xb5#8,
    0x17#8, 0xf1#8, 0x7d#8, 0xd3#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x16#8, 0x00#8, 0x1a#8, 0x8b#8,
    0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x19#8, 0x00#8, 0x17#8, 0x8b#8, 0xe0#8, 0x5b#8, 0x00#8, 0xa9#8, 0x00#8, 0x00#8, 0x82#8, 0x52#8,
    0xf9#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x02#8, 0x1a#8, 0xeb#8, 0x21#8, 0x01#8, 0x00#8, 0x54#8,
    0x9f#8, 0x02#8, 0x18#8, 0xeb#8, 0x80#8, 0x06#8, 0x00#8, 0x54#8, 0x48#8, 0xff#8, 0x43#8, 0x93#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8,
    0x08#8, 0xfd#8, 0x48#8, 0x8b#8, 0x08#8, 0xfd#8, 0x41#8, 0xd3#8, 0xd6#8, 0x0e#8, 0x08#8, 0xcb#8, 0xf6#8, 0x07#8, 0x00#8, 0xf9#8,
    0xe8#8, 0x03#8, 0x15#8, 0xaa#8, 0xf5#8, 0x03#8, 0x16#8, 0xaa#8, 0x9f#8, 0x02#8, 0x18#8, 0xeb#8, 0xa0#8, 0x86#8, 0x00#8, 0xf8#8,
    0xf5#8, 0x0b#8, 0x00#8, 0xf9#8, 0x60#8, 0x01#8, 0x00#8, 0x54#8, 0x94#8, 0x22#8, 0x00#8, 0xd1#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8,
    0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x78#8, 0x06#8, 0x40#8, 0xf9#8, 0x9f#8, 0x02#8, 0x18#8, 0xeb#8,
    0x41#8, 0xff#8, 0xff#8, 0x54#8, 0xe8#8, 0x5b#8, 0x40#8, 0xa9#8, 0x74#8, 0x0a#8, 0x40#8, 0xf9#8, 0xf5#8, 0x67#8, 0x41#8, 0xa9#8,
    0x89#8, 0x02#8, 0x18#8, 0xcb#8, 0x60#8, 0x02#8, 0x40#8, 0xf9#8, 0x68#8, 0x5a#8, 0x00#8, 0xa9#8, 0x68#8, 0x0e#8, 0x40#8, 0xf9#8,
    0x29#8, 0xf1#8, 0x7d#8, 0x92#8, 0x75#8, 0x66#8, 0x01#8, 0xa9#8, 0x89#8, 0x02#8, 0x09#8, 0xcb#8, 0xe0#8, 0x63#8, 0x00#8, 0xa9#8,
    0xe9#8, 0x23#8, 0x01#8, 0xa9#8, 0x60#8, 0x00#8, 0x00#8, 0xb4#8, 0x01#8, 0x01#8, 0x00#8, 0xcb#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf4#8, 0x4f#8, 0x46#8, 0xa9#8, 0xf6#8, 0x57#8, 0x45#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x44#8, 0xa9#8, 0xfa#8, 0x67#8, 0x43#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0x42#8, 0xa9#8, 0xff#8, 0xc3#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x68#8, 0x06#8, 0x40#8, 0xf9#8, 0x09#8, 0x85#8, 0x40#8, 0xf8#8, 0x68#8, 0x06#8, 0x00#8, 0xf9#8, 0xe9#8, 0x03#8, 0x00#8, 0xf9#8,
    0xa8#8, 0xff#8, 0xff#8, 0x17#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x00#8, 0xa9#8, 0x19#8, 0x20#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0xf9#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
    0x78#8, 0xd2#8, 0x40#8, 0xa9#8, 0xe8#8, 0x03#8, 0x16#8, 0xaa#8, 0xc8#8, 0xff#8, 0xff#8, 0x17#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x48, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_back_lval" true, addend := 0 },
    { offset := 0x74, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x84, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_back_rval" true, addend := 0 },
    { offset := 0xa8, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0xc4, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x114, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_front_lval" true, addend := 0 },
    { offset := 0x15c, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x17c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x18c, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_front_rval" true, addend := 0 },
    { offset := 0x1ac, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x1c8, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x1dc, kind := .call26, target := .sym "_ZSt28__throw_bad_array_new_lengthB9nqn220108v" true, addend := 0 }
  ]
}

/-- Concrete canonical `CodeAtom` (`480` B, `120` insns, `12` `.call26` relocs) for
    `std::__1::deque<T>::__add_back_capacity()` with `elemSize = 24` (`blockCap = 170`,
    `blockBytes = 4080`). -/
@[expose] def dequeAddBackCap170x4080CanonAtom : CodeAtom := {
  id := canonDequeAddBackCapId,
  debugName := ".text._ZNSt3__15dequeI4ElemNS_9allocatorIS1_EEE19__add_back_capacityEv",
  align := 4,
  bytes := [
    0xff#8, 0xc3#8, 0x01#8, 0xd1#8, 0x08#8, 0x10#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x06#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8,
    0xfd#8, 0x7b#8, 0x02#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8, 0x08#8, 0xa9#8, 0x02#8, 0xf1#8, 0xfa#8, 0x67#8, 0x03#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x04#8, 0xa9#8, 0xf6#8, 0x57#8, 0x05#8, 0xa9#8, 0x43#8, 0x01#8, 0x00#8, 0x54#8, 0x69#8, 0x06#8, 0x40#8, 0xf9#8,
    0x68#8, 0x12#8, 0x00#8, 0xf9#8, 0x28#8, 0x85#8, 0x40#8, 0xf8#8, 0x69#8, 0x06#8, 0x00#8, 0xf9#8, 0xe8#8, 0x03#8, 0x00#8, 0xf9#8,
    0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x45#8, 0x00#8, 0x00#8, 0x14#8,
    0x74#8, 0x22#8, 0x41#8, 0xa9#8, 0x69#8, 0x62#8, 0x40#8, 0xa9#8, 0x9a#8, 0x02#8, 0x18#8, 0xcb#8, 0x0a#8, 0x01#8, 0x09#8, 0xcb#8,
    0x5f#8, 0x03#8, 0x0a#8, 0xeb#8, 0x42#8, 0x01#8, 0x00#8, 0x54#8, 0x00#8, 0xfe#8, 0x81#8, 0x52#8, 0x1f#8, 0x01#8, 0x14#8, 0xeb#8,
    0x60#8, 0x08#8, 0x00#8, 0x54#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8,
    0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x36#8, 0x00#8, 0x00#8, 0x14#8, 0x4a#8, 0xfd#8, 0x42#8, 0x93#8,
    0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0x48#8, 0x15#8, 0x9f#8, 0x9a#8, 0x09#8, 0xfd#8, 0x7d#8, 0xd3#8, 0x09#8, 0x0a#8, 0x00#8, 0xb5#8,
    0x17#8, 0xf1#8, 0x7d#8, 0xd3#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x16#8, 0x00#8, 0x1a#8, 0x8b#8,
    0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x19#8, 0x00#8, 0x17#8, 0x8b#8, 0xe0#8, 0x5b#8, 0x00#8, 0xa9#8, 0x00#8, 0xfe#8, 0x81#8, 0x52#8,
    0xf9#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x02#8, 0x1a#8, 0xeb#8, 0x21#8, 0x01#8, 0x00#8, 0x54#8,
    0x9f#8, 0x02#8, 0x18#8, 0xeb#8, 0x80#8, 0x06#8, 0x00#8, 0x54#8, 0x48#8, 0xff#8, 0x43#8, 0x93#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8,
    0x08#8, 0xfd#8, 0x48#8, 0x8b#8, 0x08#8, 0xfd#8, 0x41#8, 0xd3#8, 0xd6#8, 0x0e#8, 0x08#8, 0xcb#8, 0xf6#8, 0x07#8, 0x00#8, 0xf9#8,
    0xe8#8, 0x03#8, 0x15#8, 0xaa#8, 0xf5#8, 0x03#8, 0x16#8, 0xaa#8, 0x9f#8, 0x02#8, 0x18#8, 0xeb#8, 0xa0#8, 0x86#8, 0x00#8, 0xf8#8,
    0xf5#8, 0x0b#8, 0x00#8, 0xf9#8, 0x60#8, 0x01#8, 0x00#8, 0x54#8, 0x94#8, 0x22#8, 0x00#8, 0xd1#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8,
    0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x78#8, 0x06#8, 0x40#8, 0xf9#8, 0x9f#8, 0x02#8, 0x18#8, 0xeb#8,
    0x41#8, 0xff#8, 0xff#8, 0x54#8, 0xe8#8, 0x5b#8, 0x40#8, 0xa9#8, 0x74#8, 0x0a#8, 0x40#8, 0xf9#8, 0xf5#8, 0x67#8, 0x41#8, 0xa9#8,
    0x89#8, 0x02#8, 0x18#8, 0xcb#8, 0x60#8, 0x02#8, 0x40#8, 0xf9#8, 0x68#8, 0x5a#8, 0x00#8, 0xa9#8, 0x68#8, 0x0e#8, 0x40#8, 0xf9#8,
    0x29#8, 0xf1#8, 0x7d#8, 0x92#8, 0x75#8, 0x66#8, 0x01#8, 0xa9#8, 0x89#8, 0x02#8, 0x09#8, 0xcb#8, 0xe0#8, 0x63#8, 0x00#8, 0xa9#8,
    0xe9#8, 0x23#8, 0x01#8, 0xa9#8, 0x60#8, 0x00#8, 0x00#8, 0xb4#8, 0x01#8, 0x01#8, 0x00#8, 0xcb#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf4#8, 0x4f#8, 0x46#8, 0xa9#8, 0xf6#8, 0x57#8, 0x45#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x44#8, 0xa9#8, 0xfa#8, 0x67#8, 0x43#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0x42#8, 0xa9#8, 0xff#8, 0xc3#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x68#8, 0x06#8, 0x40#8, 0xf9#8, 0x09#8, 0x85#8, 0x40#8, 0xf8#8, 0x68#8, 0x06#8, 0x00#8, 0xf9#8, 0xe9#8, 0x03#8, 0x00#8, 0xf9#8,
    0xa8#8, 0xff#8, 0xff#8, 0x17#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x00#8, 0xa9#8, 0x19#8, 0x20#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0xf9#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
    0x78#8, 0xd2#8, 0x40#8, 0xa9#8, 0xe8#8, 0x03#8, 0x16#8, 0xaa#8, 0xc8#8, 0xff#8, 0xff#8, 0x17#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x48, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_back_lval" true, addend := 0 },
    { offset := 0x74, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x84, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_back_rval" true, addend := 0 },
    { offset := 0xa8, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0xc4, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x114, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_front_lval" true, addend := 0 },
    { offset := 0x15c, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x17c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x18c, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_front_rval" true, addend := 0 },
    { offset := 0x1ac, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x1c8, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x1dc, kind := .call26, target := .sym "_ZSt28__throw_bad_array_new_lengthB9nqn220108v" true, addend := 0 }
  ]
}

/-- Concrete canonical `CodeAtom` (`480` B, `120` insns, `12` `.call26` relocs) for
    `std::__1::deque<T>::__add_back_capacity()` with `elemSize = 32` (`blockCap = 128`,
    `blockBytes = 4096`). -/
@[expose] def dequeAddBackCap128x4096CanonAtom : CodeAtom := {
  id := canonDequeAddBackCapId,
  debugName := ".text._ZNSt3__15dequeI4ElemNS_9allocatorIS1_EEE19__add_back_capacityEv",
  align := 4,
  bytes := [
    0xff#8, 0xc3#8, 0x01#8, 0xd1#8, 0x08#8, 0x10#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x06#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8,
    0xfd#8, 0x7b#8, 0x02#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8, 0x08#8, 0x01#8, 0x02#8, 0xf1#8, 0xfa#8, 0x67#8, 0x03#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x04#8, 0xa9#8, 0xf6#8, 0x57#8, 0x05#8, 0xa9#8, 0x43#8, 0x01#8, 0x00#8, 0x54#8, 0x69#8, 0x06#8, 0x40#8, 0xf9#8,
    0x68#8, 0x12#8, 0x00#8, 0xf9#8, 0x28#8, 0x85#8, 0x40#8, 0xf8#8, 0x69#8, 0x06#8, 0x00#8, 0xf9#8, 0xe8#8, 0x03#8, 0x00#8, 0xf9#8,
    0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x45#8, 0x00#8, 0x00#8, 0x14#8,
    0x74#8, 0x22#8, 0x41#8, 0xa9#8, 0x69#8, 0x62#8, 0x40#8, 0xa9#8, 0x9a#8, 0x02#8, 0x18#8, 0xcb#8, 0x0a#8, 0x01#8, 0x09#8, 0xcb#8,
    0x5f#8, 0x03#8, 0x0a#8, 0xeb#8, 0x42#8, 0x01#8, 0x00#8, 0x54#8, 0x00#8, 0x00#8, 0x82#8, 0x52#8, 0x1f#8, 0x01#8, 0x14#8, 0xeb#8,
    0x60#8, 0x08#8, 0x00#8, 0x54#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8,
    0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x36#8, 0x00#8, 0x00#8, 0x14#8, 0x4a#8, 0xfd#8, 0x42#8, 0x93#8,
    0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0x48#8, 0x15#8, 0x9f#8, 0x9a#8, 0x09#8, 0xfd#8, 0x7d#8, 0xd3#8, 0x09#8, 0x0a#8, 0x00#8, 0xb5#8,
    0x17#8, 0xf1#8, 0x7d#8, 0xd3#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x16#8, 0x00#8, 0x1a#8, 0x8b#8,
    0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x19#8, 0x00#8, 0x17#8, 0x8b#8, 0xe0#8, 0x5b#8, 0x00#8, 0xa9#8, 0x00#8, 0x00#8, 0x82#8, 0x52#8,
    0xf9#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x02#8, 0x1a#8, 0xeb#8, 0x21#8, 0x01#8, 0x00#8, 0x54#8,
    0x9f#8, 0x02#8, 0x18#8, 0xeb#8, 0x80#8, 0x06#8, 0x00#8, 0x54#8, 0x48#8, 0xff#8, 0x43#8, 0x93#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8,
    0x08#8, 0xfd#8, 0x48#8, 0x8b#8, 0x08#8, 0xfd#8, 0x41#8, 0xd3#8, 0xd6#8, 0x0e#8, 0x08#8, 0xcb#8, 0xf6#8, 0x07#8, 0x00#8, 0xf9#8,
    0xe8#8, 0x03#8, 0x15#8, 0xaa#8, 0xf5#8, 0x03#8, 0x16#8, 0xaa#8, 0x9f#8, 0x02#8, 0x18#8, 0xeb#8, 0xa0#8, 0x86#8, 0x00#8, 0xf8#8,
    0xf5#8, 0x0b#8, 0x00#8, 0xf9#8, 0x60#8, 0x01#8, 0x00#8, 0x54#8, 0x94#8, 0x22#8, 0x00#8, 0xd1#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8,
    0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x78#8, 0x06#8, 0x40#8, 0xf9#8, 0x9f#8, 0x02#8, 0x18#8, 0xeb#8,
    0x41#8, 0xff#8, 0xff#8, 0x54#8, 0xe8#8, 0x5b#8, 0x40#8, 0xa9#8, 0x74#8, 0x0a#8, 0x40#8, 0xf9#8, 0xf5#8, 0x67#8, 0x41#8, 0xa9#8,
    0x89#8, 0x02#8, 0x18#8, 0xcb#8, 0x60#8, 0x02#8, 0x40#8, 0xf9#8, 0x68#8, 0x5a#8, 0x00#8, 0xa9#8, 0x68#8, 0x0e#8, 0x40#8, 0xf9#8,
    0x29#8, 0xf1#8, 0x7d#8, 0x92#8, 0x75#8, 0x66#8, 0x01#8, 0xa9#8, 0x89#8, 0x02#8, 0x09#8, 0xcb#8, 0xe0#8, 0x63#8, 0x00#8, 0xa9#8,
    0xe9#8, 0x23#8, 0x01#8, 0xa9#8, 0x60#8, 0x00#8, 0x00#8, 0xb4#8, 0x01#8, 0x01#8, 0x00#8, 0xcb#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf4#8, 0x4f#8, 0x46#8, 0xa9#8, 0xf6#8, 0x57#8, 0x45#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x44#8, 0xa9#8, 0xfa#8, 0x67#8, 0x43#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0x42#8, 0xa9#8, 0xff#8, 0xc3#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x68#8, 0x06#8, 0x40#8, 0xf9#8, 0x09#8, 0x85#8, 0x40#8, 0xf8#8, 0x68#8, 0x06#8, 0x00#8, 0xf9#8, 0xe9#8, 0x03#8, 0x00#8, 0xf9#8,
    0xa8#8, 0xff#8, 0xff#8, 0x17#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x00#8, 0xa9#8, 0x19#8, 0x20#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0xf9#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
    0x78#8, 0xd2#8, 0x40#8, 0xa9#8, 0xe8#8, 0x03#8, 0x16#8, 0xaa#8, 0xc8#8, 0xff#8, 0xff#8, 0x17#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x48, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_back_lval" true, addend := 0 },
    { offset := 0x74, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x84, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_back_rval" true, addend := 0 },
    { offset := 0xa8, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0xc4, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x114, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_front_lval" true, addend := 0 },
    { offset := 0x15c, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x17c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x18c, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_front_rval" true, addend := 0 },
    { offset := 0x1ac, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x1c8, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x1dc, kind := .call26, target := .sym "_ZSt28__throw_bad_array_new_lengthB9nqn220108v" true, addend := 0 }
  ]
}

/-- Concrete canonical `CodeAtom` (`480` B, `120` insns, `12` `.call26` relocs) for
    `std::__1::deque<T>::__add_back_capacity()` with `elemSize = 40` (`blockCap = 102`,
    `blockBytes = 4080`). -/
@[expose] def dequeAddBackCap102x4080CanonAtom : CodeAtom := {
  id := canonDequeAddBackCapId,
  debugName := ".text._ZNSt3__15dequeI4ElemNS_9allocatorIS1_EEE19__add_back_capacityEv",
  align := 4,
  bytes := [
    0xff#8, 0xc3#8, 0x01#8, 0xd1#8, 0x08#8, 0x10#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x06#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8,
    0xfd#8, 0x7b#8, 0x02#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8, 0x08#8, 0x99#8, 0x01#8, 0xf1#8, 0xfa#8, 0x67#8, 0x03#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x04#8, 0xa9#8, 0xf6#8, 0x57#8, 0x05#8, 0xa9#8, 0x43#8, 0x01#8, 0x00#8, 0x54#8, 0x69#8, 0x06#8, 0x40#8, 0xf9#8,
    0x68#8, 0x12#8, 0x00#8, 0xf9#8, 0x28#8, 0x85#8, 0x40#8, 0xf8#8, 0x69#8, 0x06#8, 0x00#8, 0xf9#8, 0xe8#8, 0x03#8, 0x00#8, 0xf9#8,
    0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x45#8, 0x00#8, 0x00#8, 0x14#8,
    0x74#8, 0x22#8, 0x41#8, 0xa9#8, 0x69#8, 0x62#8, 0x40#8, 0xa9#8, 0x9a#8, 0x02#8, 0x18#8, 0xcb#8, 0x0a#8, 0x01#8, 0x09#8, 0xcb#8,
    0x5f#8, 0x03#8, 0x0a#8, 0xeb#8, 0x42#8, 0x01#8, 0x00#8, 0x54#8, 0x00#8, 0xfe#8, 0x81#8, 0x52#8, 0x1f#8, 0x01#8, 0x14#8, 0xeb#8,
    0x60#8, 0x08#8, 0x00#8, 0x54#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8,
    0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x36#8, 0x00#8, 0x00#8, 0x14#8, 0x4a#8, 0xfd#8, 0x42#8, 0x93#8,
    0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0x48#8, 0x15#8, 0x9f#8, 0x9a#8, 0x09#8, 0xfd#8, 0x7d#8, 0xd3#8, 0x09#8, 0x0a#8, 0x00#8, 0xb5#8,
    0x17#8, 0xf1#8, 0x7d#8, 0xd3#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x16#8, 0x00#8, 0x1a#8, 0x8b#8,
    0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x19#8, 0x00#8, 0x17#8, 0x8b#8, 0xe0#8, 0x5b#8, 0x00#8, 0xa9#8, 0x00#8, 0xfe#8, 0x81#8, 0x52#8,
    0xf9#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x02#8, 0x1a#8, 0xeb#8, 0x21#8, 0x01#8, 0x00#8, 0x54#8,
    0x9f#8, 0x02#8, 0x18#8, 0xeb#8, 0x80#8, 0x06#8, 0x00#8, 0x54#8, 0x48#8, 0xff#8, 0x43#8, 0x93#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8,
    0x08#8, 0xfd#8, 0x48#8, 0x8b#8, 0x08#8, 0xfd#8, 0x41#8, 0xd3#8, 0xd6#8, 0x0e#8, 0x08#8, 0xcb#8, 0xf6#8, 0x07#8, 0x00#8, 0xf9#8,
    0xe8#8, 0x03#8, 0x15#8, 0xaa#8, 0xf5#8, 0x03#8, 0x16#8, 0xaa#8, 0x9f#8, 0x02#8, 0x18#8, 0xeb#8, 0xa0#8, 0x86#8, 0x00#8, 0xf8#8,
    0xf5#8, 0x0b#8, 0x00#8, 0xf9#8, 0x60#8, 0x01#8, 0x00#8, 0x54#8, 0x94#8, 0x22#8, 0x00#8, 0xd1#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8,
    0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x78#8, 0x06#8, 0x40#8, 0xf9#8, 0x9f#8, 0x02#8, 0x18#8, 0xeb#8,
    0x41#8, 0xff#8, 0xff#8, 0x54#8, 0xe8#8, 0x5b#8, 0x40#8, 0xa9#8, 0x74#8, 0x0a#8, 0x40#8, 0xf9#8, 0xf5#8, 0x67#8, 0x41#8, 0xa9#8,
    0x89#8, 0x02#8, 0x18#8, 0xcb#8, 0x60#8, 0x02#8, 0x40#8, 0xf9#8, 0x68#8, 0x5a#8, 0x00#8, 0xa9#8, 0x68#8, 0x0e#8, 0x40#8, 0xf9#8,
    0x29#8, 0xf1#8, 0x7d#8, 0x92#8, 0x75#8, 0x66#8, 0x01#8, 0xa9#8, 0x89#8, 0x02#8, 0x09#8, 0xcb#8, 0xe0#8, 0x63#8, 0x00#8, 0xa9#8,
    0xe9#8, 0x23#8, 0x01#8, 0xa9#8, 0x60#8, 0x00#8, 0x00#8, 0xb4#8, 0x01#8, 0x01#8, 0x00#8, 0xcb#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf4#8, 0x4f#8, 0x46#8, 0xa9#8, 0xf6#8, 0x57#8, 0x45#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x44#8, 0xa9#8, 0xfa#8, 0x67#8, 0x43#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0x42#8, 0xa9#8, 0xff#8, 0xc3#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x68#8, 0x06#8, 0x40#8, 0xf9#8, 0x09#8, 0x85#8, 0x40#8, 0xf8#8, 0x68#8, 0x06#8, 0x00#8, 0xf9#8, 0xe9#8, 0x03#8, 0x00#8, 0xf9#8,
    0xa8#8, 0xff#8, 0xff#8, 0x17#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x00#8, 0xa9#8, 0x19#8, 0x20#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0xf9#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
    0x78#8, 0xd2#8, 0x40#8, 0xa9#8, 0xe8#8, 0x03#8, 0x16#8, 0xaa#8, 0xc8#8, 0xff#8, 0xff#8, 0x17#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x48, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_back_lval" true, addend := 0 },
    { offset := 0x74, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x84, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_back_rval" true, addend := 0 },
    { offset := 0xa8, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0xc4, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x114, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_front_lval" true, addend := 0 },
    { offset := 0x15c, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x17c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x18c, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_front_rval" true, addend := 0 },
    { offset := 0x1ac, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x1c8, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x1dc, kind := .call26, target := .sym "_ZSt28__throw_bad_array_new_lengthB9nqn220108v" true, addend := 0 }
  ]
}

/-- Concrete canonical `CodeAtom` (`480` B, `120` insns, `12` `.call26` relocs) for
    `std::__1::deque<T>::__add_back_capacity()` with `elemSize = 48` (`blockCap = 85`,
    `blockBytes = 4080`). -/
@[expose] def dequeAddBackCap85x4080CanonAtom : CodeAtom := {
  id := canonDequeAddBackCapId,
  debugName := ".text._ZNSt3__15dequeI4ElemNS_9allocatorIS1_EEE19__add_back_capacityEv",
  align := 4,
  bytes := [
    0xff#8, 0xc3#8, 0x01#8, 0xd1#8, 0x08#8, 0x10#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x06#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8,
    0xfd#8, 0x7b#8, 0x02#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8, 0x08#8, 0x55#8, 0x01#8, 0xf1#8, 0xfa#8, 0x67#8, 0x03#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x04#8, 0xa9#8, 0xf6#8, 0x57#8, 0x05#8, 0xa9#8, 0x43#8, 0x01#8, 0x00#8, 0x54#8, 0x69#8, 0x06#8, 0x40#8, 0xf9#8,
    0x68#8, 0x12#8, 0x00#8, 0xf9#8, 0x28#8, 0x85#8, 0x40#8, 0xf8#8, 0x69#8, 0x06#8, 0x00#8, 0xf9#8, 0xe8#8, 0x03#8, 0x00#8, 0xf9#8,
    0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x45#8, 0x00#8, 0x00#8, 0x14#8,
    0x74#8, 0x22#8, 0x41#8, 0xa9#8, 0x69#8, 0x62#8, 0x40#8, 0xa9#8, 0x9a#8, 0x02#8, 0x18#8, 0xcb#8, 0x0a#8, 0x01#8, 0x09#8, 0xcb#8,
    0x5f#8, 0x03#8, 0x0a#8, 0xeb#8, 0x42#8, 0x01#8, 0x00#8, 0x54#8, 0x00#8, 0xfe#8, 0x81#8, 0x52#8, 0x1f#8, 0x01#8, 0x14#8, 0xeb#8,
    0x60#8, 0x08#8, 0x00#8, 0x54#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8,
    0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x36#8, 0x00#8, 0x00#8, 0x14#8, 0x4a#8, 0xfd#8, 0x42#8, 0x93#8,
    0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0x48#8, 0x15#8, 0x9f#8, 0x9a#8, 0x09#8, 0xfd#8, 0x7d#8, 0xd3#8, 0x09#8, 0x0a#8, 0x00#8, 0xb5#8,
    0x17#8, 0xf1#8, 0x7d#8, 0xd3#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x16#8, 0x00#8, 0x1a#8, 0x8b#8,
    0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x19#8, 0x00#8, 0x17#8, 0x8b#8, 0xe0#8, 0x5b#8, 0x00#8, 0xa9#8, 0x00#8, 0xfe#8, 0x81#8, 0x52#8,
    0xf9#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x02#8, 0x1a#8, 0xeb#8, 0x21#8, 0x01#8, 0x00#8, 0x54#8,
    0x9f#8, 0x02#8, 0x18#8, 0xeb#8, 0x80#8, 0x06#8, 0x00#8, 0x54#8, 0x48#8, 0xff#8, 0x43#8, 0x93#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8,
    0x08#8, 0xfd#8, 0x48#8, 0x8b#8, 0x08#8, 0xfd#8, 0x41#8, 0xd3#8, 0xd6#8, 0x0e#8, 0x08#8, 0xcb#8, 0xf6#8, 0x07#8, 0x00#8, 0xf9#8,
    0xe8#8, 0x03#8, 0x15#8, 0xaa#8, 0xf5#8, 0x03#8, 0x16#8, 0xaa#8, 0x9f#8, 0x02#8, 0x18#8, 0xeb#8, 0xa0#8, 0x86#8, 0x00#8, 0xf8#8,
    0xf5#8, 0x0b#8, 0x00#8, 0xf9#8, 0x60#8, 0x01#8, 0x00#8, 0x54#8, 0x94#8, 0x22#8, 0x00#8, 0xd1#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8,
    0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x78#8, 0x06#8, 0x40#8, 0xf9#8, 0x9f#8, 0x02#8, 0x18#8, 0xeb#8,
    0x41#8, 0xff#8, 0xff#8, 0x54#8, 0xe8#8, 0x5b#8, 0x40#8, 0xa9#8, 0x74#8, 0x0a#8, 0x40#8, 0xf9#8, 0xf5#8, 0x67#8, 0x41#8, 0xa9#8,
    0x89#8, 0x02#8, 0x18#8, 0xcb#8, 0x60#8, 0x02#8, 0x40#8, 0xf9#8, 0x68#8, 0x5a#8, 0x00#8, 0xa9#8, 0x68#8, 0x0e#8, 0x40#8, 0xf9#8,
    0x29#8, 0xf1#8, 0x7d#8, 0x92#8, 0x75#8, 0x66#8, 0x01#8, 0xa9#8, 0x89#8, 0x02#8, 0x09#8, 0xcb#8, 0xe0#8, 0x63#8, 0x00#8, 0xa9#8,
    0xe9#8, 0x23#8, 0x01#8, 0xa9#8, 0x60#8, 0x00#8, 0x00#8, 0xb4#8, 0x01#8, 0x01#8, 0x00#8, 0xcb#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf4#8, 0x4f#8, 0x46#8, 0xa9#8, 0xf6#8, 0x57#8, 0x45#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x44#8, 0xa9#8, 0xfa#8, 0x67#8, 0x43#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0x42#8, 0xa9#8, 0xff#8, 0xc3#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x68#8, 0x06#8, 0x40#8, 0xf9#8, 0x09#8, 0x85#8, 0x40#8, 0xf8#8, 0x68#8, 0x06#8, 0x00#8, 0xf9#8, 0xe9#8, 0x03#8, 0x00#8, 0xf9#8,
    0xa8#8, 0xff#8, 0xff#8, 0x17#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x00#8, 0xa9#8, 0x19#8, 0x20#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0xf9#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
    0x78#8, 0xd2#8, 0x40#8, 0xa9#8, 0xe8#8, 0x03#8, 0x16#8, 0xaa#8, 0xc8#8, 0xff#8, 0xff#8, 0x17#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x48, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_back_lval" true, addend := 0 },
    { offset := 0x74, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x84, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_back_rval" true, addend := 0 },
    { offset := 0xa8, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0xc4, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x114, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_front_lval" true, addend := 0 },
    { offset := 0x15c, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x17c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x18c, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_front_rval" true, addend := 0 },
    { offset := 0x1ac, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x1c8, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x1dc, kind := .call26, target := .sym "_ZSt28__throw_bad_array_new_lengthB9nqn220108v" true, addend := 0 }
  ]
}

/-- Concrete canonical `CodeAtom` (`480` B, `120` insns, `12` `.call26` relocs) for
    `std::__1::deque<T>::__add_back_capacity()` with `elemSize = 64` (`blockCap = 64`,
    `blockBytes = 4096`). -/
@[expose] def dequeAddBackCap64x4096CanonAtom : CodeAtom := {
  id := canonDequeAddBackCapId,
  debugName := ".text._ZNSt3__15dequeI4ElemNS_9allocatorIS1_EEE19__add_back_capacityEv",
  align := 4,
  bytes := [
    0xff#8, 0xc3#8, 0x01#8, 0xd1#8, 0x08#8, 0x10#8, 0x40#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x06#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8,
    0xfd#8, 0x7b#8, 0x02#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8, 0x08#8, 0x01#8, 0x01#8, 0xf1#8, 0xfa#8, 0x67#8, 0x03#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x04#8, 0xa9#8, 0xf6#8, 0x57#8, 0x05#8, 0xa9#8, 0x43#8, 0x01#8, 0x00#8, 0x54#8, 0x69#8, 0x06#8, 0x40#8, 0xf9#8,
    0x68#8, 0x12#8, 0x00#8, 0xf9#8, 0x28#8, 0x85#8, 0x40#8, 0xf8#8, 0x69#8, 0x06#8, 0x00#8, 0xf9#8, 0xe8#8, 0x03#8, 0x00#8, 0xf9#8,
    0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x45#8, 0x00#8, 0x00#8, 0x14#8,
    0x74#8, 0x22#8, 0x41#8, 0xa9#8, 0x69#8, 0x62#8, 0x40#8, 0xa9#8, 0x9a#8, 0x02#8, 0x18#8, 0xcb#8, 0x0a#8, 0x01#8, 0x09#8, 0xcb#8,
    0x5f#8, 0x03#8, 0x0a#8, 0xeb#8, 0x42#8, 0x01#8, 0x00#8, 0x54#8, 0x00#8, 0x00#8, 0x82#8, 0x52#8, 0x1f#8, 0x01#8, 0x14#8, 0xeb#8,
    0x60#8, 0x08#8, 0x00#8, 0x54#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8,
    0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x36#8, 0x00#8, 0x00#8, 0x14#8, 0x4a#8, 0xfd#8, 0x42#8, 0x93#8,
    0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0x48#8, 0x15#8, 0x9f#8, 0x9a#8, 0x09#8, 0xfd#8, 0x7d#8, 0xd3#8, 0x09#8, 0x0a#8, 0x00#8, 0xb5#8,
    0x17#8, 0xf1#8, 0x7d#8, 0xd3#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x16#8, 0x00#8, 0x1a#8, 0x8b#8,
    0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x19#8, 0x00#8, 0x17#8, 0x8b#8, 0xe0#8, 0x5b#8, 0x00#8, 0xa9#8, 0x00#8, 0x00#8, 0x82#8, 0x52#8,
    0xf9#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x02#8, 0x1a#8, 0xeb#8, 0x21#8, 0x01#8, 0x00#8, 0x54#8,
    0x9f#8, 0x02#8, 0x18#8, 0xeb#8, 0x80#8, 0x06#8, 0x00#8, 0x54#8, 0x48#8, 0xff#8, 0x43#8, 0x93#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8,
    0x08#8, 0xfd#8, 0x48#8, 0x8b#8, 0x08#8, 0xfd#8, 0x41#8, 0xd3#8, 0xd6#8, 0x0e#8, 0x08#8, 0xcb#8, 0xf6#8, 0x07#8, 0x00#8, 0xf9#8,
    0xe8#8, 0x03#8, 0x15#8, 0xaa#8, 0xf5#8, 0x03#8, 0x16#8, 0xaa#8, 0x9f#8, 0x02#8, 0x18#8, 0xeb#8, 0xa0#8, 0x86#8, 0x00#8, 0xf8#8,
    0xf5#8, 0x0b#8, 0x00#8, 0xf9#8, 0x60#8, 0x01#8, 0x00#8, 0x54#8, 0x94#8, 0x22#8, 0x00#8, 0xd1#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8,
    0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x78#8, 0x06#8, 0x40#8, 0xf9#8, 0x9f#8, 0x02#8, 0x18#8, 0xeb#8,
    0x41#8, 0xff#8, 0xff#8, 0x54#8, 0xe8#8, 0x5b#8, 0x40#8, 0xa9#8, 0x74#8, 0x0a#8, 0x40#8, 0xf9#8, 0xf5#8, 0x67#8, 0x41#8, 0xa9#8,
    0x89#8, 0x02#8, 0x18#8, 0xcb#8, 0x60#8, 0x02#8, 0x40#8, 0xf9#8, 0x68#8, 0x5a#8, 0x00#8, 0xa9#8, 0x68#8, 0x0e#8, 0x40#8, 0xf9#8,
    0x29#8, 0xf1#8, 0x7d#8, 0x92#8, 0x75#8, 0x66#8, 0x01#8, 0xa9#8, 0x89#8, 0x02#8, 0x09#8, 0xcb#8, 0xe0#8, 0x63#8, 0x00#8, 0xa9#8,
    0xe9#8, 0x23#8, 0x01#8, 0xa9#8, 0x60#8, 0x00#8, 0x00#8, 0xb4#8, 0x01#8, 0x01#8, 0x00#8, 0xcb#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf4#8, 0x4f#8, 0x46#8, 0xa9#8, 0xf6#8, 0x57#8, 0x45#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x44#8, 0xa9#8, 0xfa#8, 0x67#8, 0x43#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0x42#8, 0xa9#8, 0xff#8, 0xc3#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x68#8, 0x06#8, 0x40#8, 0xf9#8, 0x09#8, 0x85#8, 0x40#8, 0xf8#8, 0x68#8, 0x06#8, 0x00#8, 0xf9#8, 0xe9#8, 0x03#8, 0x00#8, 0xf9#8,
    0xa8#8, 0xff#8, 0xff#8, 0x17#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x00#8, 0xa9#8, 0x19#8, 0x20#8, 0x00#8, 0x91#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0xf9#8, 0x0f#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
    0x78#8, 0xd2#8, 0x40#8, 0xa9#8, 0xe8#8, 0x03#8, 0x16#8, 0xaa#8, 0xc8#8, 0xff#8, 0xff#8, 0x17#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x48, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_back_lval" true, addend := 0 },
    { offset := 0x74, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x84, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_back_rval" true, addend := 0 },
    { offset := 0xa8, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0xc4, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x114, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_front_lval" true, addend := 0 },
    { offset := 0x15c, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x17c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x18c, kind := .call26, target := .sym "__libcxx_deque_split_buf_emplace_front_rval" true, addend := 0 },
    { offset := 0x1ac, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x1c8, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x1dc, kind := .call26, target := .sym "_ZSt28__throw_bad_array_new_lengthB9nqn220108v" true, addend := 0 }
  ]
}

theorem dequeAddBackCap512x4096CanonAtom_eq :
    dequeAddBackCap512x4096CanonAtom = dequeAddBackCapCanonAtom 512 4096 := by
  decide

theorem dequeAddBackCap256x4096CanonAtom_eq :
    dequeAddBackCap256x4096CanonAtom = dequeAddBackCapCanonAtom 256 4096 := by
  decide

theorem dequeAddBackCap170x4080CanonAtom_eq :
    dequeAddBackCap170x4080CanonAtom = dequeAddBackCapCanonAtom 170 4080 := by
  decide

theorem dequeAddBackCap128x4096CanonAtom_eq :
    dequeAddBackCap128x4096CanonAtom = dequeAddBackCapCanonAtom 128 4096 := by
  decide

theorem dequeAddBackCap102x4080CanonAtom_eq :
    dequeAddBackCap102x4080CanonAtom = dequeAddBackCapCanonAtom 102 4080 := by
  decide

theorem dequeAddBackCap85x4080CanonAtom_eq :
    dequeAddBackCap85x4080CanonAtom = dequeAddBackCapCanonAtom 85 4080 := by
  decide

theorem dequeAddBackCap64x4096CanonAtom_eq :
    dequeAddBackCap64x4096CanonAtom = dequeAddBackCapCanonAtom 64 4096 := by
  decide

/-! ## 3. Relocation Remappers, Placement Pullbacks, & `by decide` Matchers -/

/-- Map canonical atom ID `canonId` to `realId` while leaving other atom IDs unchanged. -/
@[expose] def dequeIdMap1 (canonId realId : AtomId) (a : AtomId) : AtomId :=
  if a == canonId then realId else a

/-- Remap a canonical `split_buffer::emplace_{back,front}` relocation site by replacing the dead
    `__throw_bad_array_new_length` target with `throwTarget` (either `.sym` or `.atom`). -/
@[expose] def splitBufPtrReloc (throwTarget : TargetRef) (r : RelocSite) : RelocSite :=
  if r.target == .sym dequeThrowBadArrayNewLengthSym true then
    { r with target := throwTarget }
  else r

/-- Pullback placement mapping `canonId ↦ realId` and `dequeThrowBadArrayNewLengthSym ↦ throwTarget`
    (handling both `.sym` and `.atom` targets), leaving `memmove`, `_Znwm`, and `_ZdlPvm`
    unchanged. -/
@[expose] def splitBufPtrPlacement (pl : LinkPlacement) (canonId realId : AtomId)
    (throwTarget : TargetRef) : LinkPlacement :=
  let base := pullPlacement0 pl (dequeIdMap1 canonId realId) id
  { base with
    symAddr := fun s =>
      if s == dequeThrowBadArrayNewLengthSym then pl.targetBase throwTarget
      else base.symAddr s
    undefWeak := fun s =>
      if s == dequeThrowBadArrayNewLengthSym then pl.isUndefWeakTarget throwTarget
      else base.undefWeak s }

@[simp] theorem splitBufPtrPlacement_atomAddr (pl : LinkPlacement) (canonId realId : AtomId)
    (throwTarget : TargetRef) :
    (splitBufPtrPlacement pl canonId realId throwTarget).atomAddr canonId = pl.atomAddr realId := by
  simp [splitBufPtrPlacement, dequeIdMap1]

@[simp] theorem splitBufPtrPlacement_veneerAt (pl : LinkPlacement) (canonId realId : AtomId)
    (throwTarget : TargetRef) (off : Nat) :
    (splitBufPtrPlacement pl canonId realId throwTarget).veneerAt canonId off =
      pl.veneerAt realId off := by
  simp [splitBufPtrPlacement, dequeIdMap1]

@[simp] theorem splitBufPtrPlacement_symAddr_memmove (pl : LinkPlacement) (canonId realId : AtomId)
    (throwTarget : TargetRef) :
    (splitBufPtrPlacement pl canonId realId throwTarget).symAddr "memmove" =
      pl.symAddr "memmove" := by
  simp [splitBufPtrPlacement, dequeThrowBadArrayNewLengthSym]

@[simp] theorem splitBufPtrPlacement_symAddr_new (pl : LinkPlacement) (canonId realId : AtomId)
    (throwTarget : TargetRef) :
    (splitBufPtrPlacement pl canonId realId throwTarget).symAddr "_Znwm" =
      pl.symAddr "_Znwm" := by
  simp [splitBufPtrPlacement, dequeThrowBadArrayNewLengthSym]

@[simp] theorem splitBufPtrPlacement_symAddr_delete (pl : LinkPlacement) (canonId realId : AtomId)
    (throwTarget : TargetRef) :
    (splitBufPtrPlacement pl canonId realId throwTarget).symAddr "_ZdlPvm" =
      pl.symAddr "_ZdlPvm" := by
  simp [splitBufPtrPlacement, dequeThrowBadArrayNewLengthSym]

@[simp] theorem splitBufPtrPlacement_undefWeak_memmove (pl : LinkPlacement)
    (canonId realId : AtomId) (throwTarget : TargetRef) :
    (splitBufPtrPlacement pl canonId realId throwTarget).undefWeak "memmove" =
      pl.undefWeak "memmove" := by
  simp [splitBufPtrPlacement, dequeThrowBadArrayNewLengthSym]

@[simp] theorem splitBufPtrPlacement_undefWeak_new (pl : LinkPlacement)
    (canonId realId : AtomId) (throwTarget : TargetRef) :
    (splitBufPtrPlacement pl canonId realId throwTarget).undefWeak "_Znwm" =
      pl.undefWeak "_Znwm" := by
  simp [splitBufPtrPlacement, dequeThrowBadArrayNewLengthSym]

@[simp] theorem splitBufPtrPlacement_undefWeak_delete (pl : LinkPlacement)
    (canonId realId : AtomId) (throwTarget : TargetRef) :
    (splitBufPtrPlacement pl canonId realId throwTarget).undefWeak "_ZdlPvm" =
      pl.undefWeak "_ZdlPvm" := by
  simp [splitBufPtrPlacement, dequeThrowBadArrayNewLengthSym]

/-- Decidable (`by decide`) matcher for `std::__1::__split_buffer<T*>::emplace_back` (`T*&` or
    `T*&&`), supporting both `.sym` and `.atom` targets for `__throw_bad_array_new_length`. -/
@[expose] def isSplitBufPtrEmplaceBackAtom (atom : CodeAtom)
    (throwTarget : TargetRef := .sym dequeThrowBadArrayNewLengthSym true) : Bool :=
  atom.bytes == splitBufPtrEmplaceBackCanonAtom.bytes &&
  atom.relocs == splitBufPtrEmplaceBackCanonAtom.relocs.map (splitBufPtrReloc throwTarget) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for `std::__1::__split_buffer<T*>::emplace_front` (`T*&` or
    `T*&&`), supporting both `.sym` and `.atom` targets for `__throw_bad_array_new_length`. -/
@[expose] def isSplitBufPtrEmplaceFrontAtom (atom : CodeAtom)
    (throwTarget : TargetRef := .sym dequeThrowBadArrayNewLengthSym true) : Bool :=
  atom.bytes == splitBufPtrEmplaceFrontCanonAtom.bytes &&
  atom.relocs == splitBufPtrEmplaceFrontCanonAtom.relocs.map (splitBufPtrReloc throwTarget) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Remap a canonical `deque::__add_back_capacity` relocation site by replacing the four
    `__split_buffer<T*>::emplace_{back,front}` targets and the dead `__throw_bad_array_new_length`
    target with arbitrary `TargetRef`s (each independently `.sym` or `.atom`). -/
@[expose] def dequeAddBackCapReloc
    (ebLval ebRval efLval efRval throwTarget : TargetRef) (r : RelocSite) : RelocSite :=
  if r.target == .sym dequeSplitBufEmplaceBackLvalSym true then { r with target := ebLval }
  else if r.target == .sym dequeSplitBufEmplaceBackRvalSym true then { r with target := ebRval }
  else if r.target == .sym dequeSplitBufEmplaceFrontLvalSym true then { r with target := efLval }
  else if r.target == .sym dequeSplitBufEmplaceFrontRvalSym true then { r with target := efRval }
  else if r.target == .sym dequeThrowBadArrayNewLengthSym true then { r with target := throwTarget }
  else r

/-- Pullback placement mapping `canonDequeAddBackCapId ↦ realId` and each of the five customizable
    canonical callee symbols (`ebLval`, `ebRval`, `efLval`, `efRval`, `throwTarget`) to its
    resolved target under `pl` (supporting both `.sym` and `.atom` targets), leaving `_Znwm` and
    `_ZdlPvm` unchanged. -/
@[expose] def dequeAddBackCapPlacement (pl : LinkPlacement) (realId : AtomId)
    (ebLval ebRval efLval efRval throwTarget : TargetRef) : LinkPlacement :=
  let base := pullPlacement0 pl (dequeIdMap1 canonDequeAddBackCapId realId) id
  { base with
    symAddr := fun s =>
      if s == dequeSplitBufEmplaceBackLvalSym then pl.targetBase ebLval
      else if s == dequeSplitBufEmplaceBackRvalSym then pl.targetBase ebRval
      else if s == dequeSplitBufEmplaceFrontLvalSym then pl.targetBase efLval
      else if s == dequeSplitBufEmplaceFrontRvalSym then pl.targetBase efRval
      else if s == dequeThrowBadArrayNewLengthSym then pl.targetBase throwTarget
      else base.symAddr s
    undefWeak := fun s =>
      if s == dequeSplitBufEmplaceBackLvalSym then pl.isUndefWeakTarget ebLval
      else if s == dequeSplitBufEmplaceBackRvalSym then pl.isUndefWeakTarget ebRval
      else if s == dequeSplitBufEmplaceFrontLvalSym then pl.isUndefWeakTarget efLval
      else if s == dequeSplitBufEmplaceFrontRvalSym then pl.isUndefWeakTarget efRval
      else if s == dequeThrowBadArrayNewLengthSym then pl.isUndefWeakTarget throwTarget
      else base.undefWeak s }

@[simp] theorem dequeAddBackCapPlacement_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (ebLval ebRval efLval efRval throwTarget : TargetRef) :
    (dequeAddBackCapPlacement pl realId ebLval ebRval efLval efRval throwTarget).atomAddr
      canonDequeAddBackCapId = pl.atomAddr realId := by
  simp [dequeAddBackCapPlacement, dequeIdMap1]

@[simp] theorem dequeAddBackCapPlacement_veneerAt (pl : LinkPlacement) (realId : AtomId)
    (ebLval ebRval efLval efRval throwTarget : TargetRef) (off : Nat) :
    (dequeAddBackCapPlacement pl realId ebLval ebRval efLval efRval throwTarget).veneerAt
      canonDequeAddBackCapId off = pl.veneerAt realId off := by
  simp [dequeAddBackCapPlacement, dequeIdMap1]

@[simp] theorem dequeAddBackCapPlacement_symAddr_new (pl : LinkPlacement) (realId : AtomId)
    (ebLval ebRval efLval efRval throwTarget : TargetRef) :
    (dequeAddBackCapPlacement pl realId ebLval ebRval efLval efRval throwTarget).symAddr "_Znwm" =
      pl.symAddr "_Znwm" := by
  simp [dequeAddBackCapPlacement, dequeSplitBufEmplaceBackLvalSym, dequeSplitBufEmplaceBackRvalSym,
    dequeSplitBufEmplaceFrontLvalSym, dequeSplitBufEmplaceFrontRvalSym,
    dequeThrowBadArrayNewLengthSym]

@[simp] theorem dequeAddBackCapPlacement_symAddr_delete (pl : LinkPlacement) (realId : AtomId)
    (ebLval ebRval efLval efRval throwTarget : TargetRef) :
    (dequeAddBackCapPlacement pl realId ebLval ebRval efLval efRval throwTarget).symAddr "_ZdlPvm" =
      pl.symAddr "_ZdlPvm" := by
  simp [dequeAddBackCapPlacement, dequeSplitBufEmplaceBackLvalSym, dequeSplitBufEmplaceBackRvalSym,
    dequeSplitBufEmplaceFrontLvalSym, dequeSplitBufEmplaceFrontRvalSym,
    dequeThrowBadArrayNewLengthSym]

@[simp] theorem dequeAddBackCapPlacement_symAddr_ebLval (pl : LinkPlacement) (realId : AtomId)
    (ebLval ebRval efLval efRval throwTarget : TargetRef) :
    (dequeAddBackCapPlacement pl realId ebLval ebRval efLval efRval throwTarget).symAddr
      dequeSplitBufEmplaceBackLvalSym = pl.targetBase ebLval := by
  simp [dequeAddBackCapPlacement, dequeSplitBufEmplaceBackLvalSym]

@[simp] theorem dequeAddBackCapPlacement_symAddr_ebRval (pl : LinkPlacement) (realId : AtomId)
    (ebLval ebRval efLval efRval throwTarget : TargetRef) :
    (dequeAddBackCapPlacement pl realId ebLval ebRval efLval efRval throwTarget).symAddr
      dequeSplitBufEmplaceBackRvalSym = pl.targetBase ebRval := by
  simp [dequeAddBackCapPlacement, dequeSplitBufEmplaceBackLvalSym, dequeSplitBufEmplaceBackRvalSym]

@[simp] theorem dequeAddBackCapPlacement_symAddr_efLval (pl : LinkPlacement) (realId : AtomId)
    (ebLval ebRval efLval efRval throwTarget : TargetRef) :
    (dequeAddBackCapPlacement pl realId ebLval ebRval efLval efRval throwTarget).symAddr
      dequeSplitBufEmplaceFrontLvalSym = pl.targetBase efLval := by
  simp [dequeAddBackCapPlacement, dequeSplitBufEmplaceBackLvalSym, dequeSplitBufEmplaceBackRvalSym,
    dequeSplitBufEmplaceFrontLvalSym]

@[simp] theorem dequeAddBackCapPlacement_symAddr_efRval (pl : LinkPlacement) (realId : AtomId)
    (ebLval ebRval efLval efRval throwTarget : TargetRef) :
    (dequeAddBackCapPlacement pl realId ebLval ebRval efLval efRval throwTarget).symAddr
      dequeSplitBufEmplaceFrontRvalSym = pl.targetBase efRval := by
  simp [dequeAddBackCapPlacement, dequeSplitBufEmplaceBackLvalSym, dequeSplitBufEmplaceBackRvalSym,
    dequeSplitBufEmplaceFrontLvalSym, dequeSplitBufEmplaceFrontRvalSym]

/-- Decidable (`by decide`) matcher for immediate-parametric
    `std::__1::deque<T>::__add_back_capacity()` with `(blockCap, blockBytes)`, supporting both
    `.sym` and `.atom` relocation targets for all four `__split_buffer` callees and
    `__throw_bad_array_new_length`. -/
@[expose] def isDequeAddBackCapAtom (blockCap blockBytes : Nat) (atom : CodeAtom)
    (ebLval : TargetRef := .sym dequeSplitBufEmplaceBackLvalSym true)
    (ebRval : TargetRef := .sym dequeSplitBufEmplaceBackRvalSym true)
    (efLval : TargetRef := .sym dequeSplitBufEmplaceFrontLvalSym true)
    (efRval : TargetRef := .sym dequeSplitBufEmplaceFrontRvalSym true)
    (throwTarget : TargetRef := .sym dequeThrowBadArrayNewLengthSym true) : Bool :=
  let canon := dequeAddBackCapCanonAtom blockCap blockBytes
  atom.bytes == canon.bytes &&
  atom.relocs == canon.relocs.map (dequeAddBackCapReloc ebLval ebRval efLval efRval throwTarget) &&
  (Nat.max atom.align 4 % 4 == 0)

/-! ## 4. Placement Transport Lemmas (`CodeAtomLoaded` & `AtomVeneersLoaded`) -/

private theorem listForall₂_map_left {α β : Type} {R : α → β → Prop} {f : β → α} :
    ∀ {xs : List β}, (∀ x ∈ xs, R (f x) x) → ListForall₂ R (xs.map f) xs
  | [], _ => ListForall₂.nil
  | x :: _, h =>
    ListForall₂.cons (h x (List.mem_cons_self ..))
      (listForall₂_map_left fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem relocPairTargetsAgree_all_call26 {f : RelocSite → RelocSite} {rs : List RelocSite}
    (h : ∀ r ∈ rs, (f r).kind = .call26) :
    relocPairTargetsAgree (rs.map f) rs = true := by
  unfold relocPairTargetsAgree
  rw [List.all_eq_true]
  intro ⟨r₁, r₂⟩ hmem
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.of_mem_zip hmem).1
  simp [h r hr, isRelaxPairHead, Arm64.Obj.RelocKind.isGotOrTlsIe]

private theorem atomVeneers_of_relocMap_aux
    {real canon : CodeAtom} {pl pl' : LinkPlacement} {f : RelocSite → RelocSite}
    (hrels : real.relocs = canon.relocs.map f)
    (hcompat : ∀ r ∈ canon.relocs,
      (f r).offset = r.offset ∧ (f r).kind = r.kind ∧
      pl'.veneerAt canon.id r.offset = pl.veneerAt real.id r.offset ∧
      pl'.resolveTarget r.target r.addend = pl.resolveTarget (f r).target (f r).addend) :
    AtomVeneersLoaded real pl ⊢ AtomVeneersLoaded canon pl' := by
  unfold AtomVeneersLoaded
  apply pers_mono
  apply sepForall_intro; intro r
  apply sepForall_intro; intro v
  apply sepImp_intro
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun ⟨hmem, hkind, hven⟩ => ?_
  obtain ⟨hoff, hk, hvenEq, hresEq⟩ := hcompat r hmem
  have hmem' : f r ∈ real.relocs := by rw [hrels]; exact List.mem_map_of_mem hmem
  have hkind' : (f r).kind = .call26 ∨ (f r).kind = .jump26 := by rw [hk]; exact hkind
  have hven' : pl.veneerAt real.id (f r).offset = some v := by rw [hoff, ← hvenEq]; exact hven
  refine Entails.trans (sepForall_elim _ (f r)) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  rw [hresEq]
  exact Entails.trans
    (pure_sepConj_intro_left ⟨hmem', hkind', hven'⟩ Entails.rfl)
    (sepImp_mp_symm _ _)

/-- Transport `CodeAtomLoaded real pl` onto `splitBufPtrEmplaceBackCanonAtom`. -/
theorem splitBufPtrEmplaceBack_atomCodeLoaded {real : CodeAtom} {pl : LinkPlacement}
    {throwTarget : TargetRef}
    (hMatch : isSplitBufPtrEmplaceBackAtom real throwTarget = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded splitBufPtrEmplaceBackCanonAtom
        (splitBufPtrPlacement pl canonSplitBufPtrEmplaceBackId real.id throwTarget) := by
  unfold isSplitBufPtrEmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  have hCompat : ListForall₂
      (RelocCompat pl (splitBufPtrPlacement pl canonSplitBufPtrEmplaceBackId real.id throwTarget)
        real.id splitBufPtrEmplaceBackCanonAtom.id)
      real.relocs splitBufPtrEmplaceBackCanonAtom.relocs := by
    rw [hRels]
    refine listForall₂_map_left fun r hr => ?_
    simp only [splitBufPtrEmplaceBackCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp [RelocCompat, splitBufPtrReloc, splitBufPtrPlacement, dequeIdMap1,
        dequeThrowBadArrayNewLengthSym, splitBufPtrEmplaceBackCanonAtom,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget,
        Arm64.Obj.RelocKind.isGotOrTlsIe]
  have hPairs : relocPairTargetsAgree real.relocs splitBufPtrEmplaceBackCanonAtom.relocs = true := by
    rw [hRels]
    refine relocPairTargetsAgree_all_call26 fun r hr => ?_
    simp only [splitBufPtrEmplaceBackCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [splitBufPtrReloc, dequeThrowBadArrayNewLengthSym]
  exact CodeAtomLoaded.transport (by simpa [splitBufPtrEmplaceBackCanonAtom] using hAlign)
    hBytes (by simp [splitBufPtrEmplaceBackCanonAtom]) hCompat hPairs

/-- Transport `AtomVeneersLoaded real pl` onto `splitBufPtrEmplaceBackCanonAtom`. -/
theorem splitBufPtrEmplaceBack_atomVeneersLoaded {real : CodeAtom} {pl : LinkPlacement}
    {throwTarget : TargetRef}
    (hMatch : isSplitBufPtrEmplaceBackAtom real throwTarget = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded splitBufPtrEmplaceBackCanonAtom
        (splitBufPtrPlacement pl canonSplitBufPtrEmplaceBackId real.id throwTarget) := by
  unfold isSplitBufPtrEmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  refine atomVeneers_of_relocMap_aux hRels fun r hr => ?_
  simp only [splitBufPtrEmplaceBackCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp [splitBufPtrReloc, splitBufPtrPlacement, dequeIdMap1, dequeThrowBadArrayNewLengthSym,
      splitBufPtrEmplaceBackCanonAtom, LinkPlacement.resolveTarget, LinkPlacement.targetBase]

/-- Transport `CodeAtomLoaded real pl` onto `splitBufPtrEmplaceFrontCanonAtom`. -/
theorem splitBufPtrEmplaceFront_atomCodeLoaded {real : CodeAtom} {pl : LinkPlacement}
    {throwTarget : TargetRef}
    (hMatch : isSplitBufPtrEmplaceFrontAtom real throwTarget = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded splitBufPtrEmplaceFrontCanonAtom
        (splitBufPtrPlacement pl canonSplitBufPtrEmplaceFrontId real.id throwTarget) := by
  unfold isSplitBufPtrEmplaceFrontAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  have hCompat : ListForall₂
      (RelocCompat pl (splitBufPtrPlacement pl canonSplitBufPtrEmplaceFrontId real.id throwTarget)
        real.id splitBufPtrEmplaceFrontCanonAtom.id)
      real.relocs splitBufPtrEmplaceFrontCanonAtom.relocs := by
    rw [hRels]
    refine listForall₂_map_left fun r hr => ?_
    simp only [splitBufPtrEmplaceFrontCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp [RelocCompat, splitBufPtrReloc, splitBufPtrPlacement, dequeIdMap1,
        dequeThrowBadArrayNewLengthSym, splitBufPtrEmplaceFrontCanonAtom,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget,
        Arm64.Obj.RelocKind.isGotOrTlsIe]
  have hPairs : relocPairTargetsAgree real.relocs splitBufPtrEmplaceFrontCanonAtom.relocs = true := by
    rw [hRels]
    refine relocPairTargetsAgree_all_call26 fun r hr => ?_
    simp only [splitBufPtrEmplaceFrontCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [splitBufPtrReloc, dequeThrowBadArrayNewLengthSym]
  exact CodeAtomLoaded.transport (by simpa [splitBufPtrEmplaceFrontCanonAtom] using hAlign)
    hBytes (by simp [splitBufPtrEmplaceFrontCanonAtom]) hCompat hPairs

/-- Transport `AtomVeneersLoaded real pl` onto `splitBufPtrEmplaceFrontCanonAtom`. -/
theorem splitBufPtrEmplaceFront_atomVeneersLoaded {real : CodeAtom} {pl : LinkPlacement}
    {throwTarget : TargetRef}
    (hMatch : isSplitBufPtrEmplaceFrontAtom real throwTarget = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded splitBufPtrEmplaceFrontCanonAtom
        (splitBufPtrPlacement pl canonSplitBufPtrEmplaceFrontId real.id throwTarget) := by
  unfold isSplitBufPtrEmplaceFrontAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  refine atomVeneers_of_relocMap_aux hRels fun r hr => ?_
  simp only [splitBufPtrEmplaceFrontCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp [splitBufPtrReloc, splitBufPtrPlacement, dequeIdMap1, dequeThrowBadArrayNewLengthSym,
      splitBufPtrEmplaceFrontCanonAtom, LinkPlacement.resolveTarget, LinkPlacement.targetBase]

/-- Transport `CodeAtomLoaded real pl` onto `dequeAddBackCapCanonAtom blockCap blockBytes`. -/
theorem dequeAddBackCap_atomCodeLoaded {blockCap blockBytes : Nat} {real : CodeAtom}
    {pl : LinkPlacement} {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (hMatch : isDequeAddBackCapAtom blockCap blockBytes real ebLval ebRval efLval efRval throwTarget = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded (dequeAddBackCapCanonAtom blockCap blockBytes)
        (dequeAddBackCapPlacement pl real.id ebLval ebRval efLval efRval throwTarget) := by
  unfold isDequeAddBackCapAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  have hCompat : ListForall₂
      (RelocCompat pl
        (dequeAddBackCapPlacement pl real.id ebLval ebRval efLval efRval throwTarget)
        real.id (dequeAddBackCapCanonAtom blockCap blockBytes).id)
      real.relocs (dequeAddBackCapCanonAtom blockCap blockBytes).relocs := by
    rw [hRels]
    refine listForall₂_map_left fun r hr => ?_
    simp only [dequeAddBackCapCanonAtom, dequeAddBackCapCanonRelocs,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [RelocCompat, dequeAddBackCapReloc, dequeAddBackCapPlacement, dequeIdMap1,
        dequeSplitBufEmplaceBackLvalSym, dequeSplitBufEmplaceBackRvalSym,
        dequeSplitBufEmplaceFrontLvalSym, dequeSplitBufEmplaceFrontRvalSym,
        dequeThrowBadArrayNewLengthSym, dequeAddBackCapCanonAtom,
        LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget,
        Arm64.Obj.RelocKind.isGotOrTlsIe]
  have hPairs :
      relocPairTargetsAgree real.relocs (dequeAddBackCapCanonAtom blockCap blockBytes).relocs = true := by
    rw [hRels]
    refine relocPairTargetsAgree_all_call26 fun r hr => ?_
    simp only [dequeAddBackCapCanonAtom, dequeAddBackCapCanonRelocs,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [dequeAddBackCapReloc, dequeSplitBufEmplaceBackLvalSym, dequeSplitBufEmplaceBackRvalSym,
        dequeSplitBufEmplaceFrontLvalSym, dequeSplitBufEmplaceFrontRvalSym,
        dequeThrowBadArrayNewLengthSym]
  exact CodeAtomLoaded.transport (by simpa [dequeAddBackCapCanonAtom] using hAlign)
    hBytes (by simp [dequeAddBackCapCanonAtom]) hCompat hPairs

/-- Transport `AtomVeneersLoaded real pl` onto `dequeAddBackCapCanonAtom blockCap blockBytes`. -/
theorem dequeAddBackCap_atomVeneersLoaded {blockCap blockBytes : Nat} {real : CodeAtom}
    {pl : LinkPlacement} {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (hMatch : isDequeAddBackCapAtom blockCap blockBytes real ebLval ebRval efLval efRval throwTarget = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded (dequeAddBackCapCanonAtom blockCap blockBytes)
        (dequeAddBackCapPlacement pl real.id ebLval ebRval efLval efRval throwTarget) := by
  unfold isDequeAddBackCapAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  refine atomVeneers_of_relocMap_aux hRels fun r hr => ?_
  simp only [dequeAddBackCapCanonAtom, dequeAddBackCapCanonRelocs,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [dequeAddBackCapReloc, dequeAddBackCapPlacement, dequeIdMap1,
      dequeSplitBufEmplaceBackLvalSym, dequeSplitBufEmplaceBackRvalSym,
      dequeSplitBufEmplaceFrontLvalSym, dequeSplitBufEmplaceFrontRvalSym,
      dequeThrowBadArrayNewLengthSym, dequeAddBackCapCanonAtom,
      LinkPlacement.resolveTarget, LinkPlacement.targetBase]

/-! ## 5. Persistent Live-Site Veneer Bundles (`LiveVeneersLoaded`) -/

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
    (pure_sepConj_intro_left ⟨hmem, hkind, hoff, hven⟩ Entails.rfl)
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
  exact pure_sepConj_elim_left fun ⟨hmem, hkind, _, hven⟩ =>
    @AtomVeneersLoaded.get real pl r v hmem hkind hven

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
  refine pure_sepConj_elim_left fun ⟨_, _, hoff, hven⟩ => ?_
  have := hnone r.offset hoff
  simp_all

private theorem liveVeneers_of_relocMap_aux (P : Nat → Prop)
    {real canon : CodeAtom} {pl pl' : LinkPlacement} {f : RelocSite → RelocSite}
    (hrels : real.relocs = canon.relocs.map f)
    (hcompat : ∀ r ∈ canon.relocs,
      (f r).offset = r.offset ∧ (f r).kind = r.kind ∧
      pl'.veneerAt canon.id r.offset = pl.veneerAt real.id r.offset ∧
      pl'.resolveTarget r.target r.addend = pl.resolveTarget (f r).target (f r).addend) :
    (□ (∀ₛ (r : RelocSite) (v : BitVec 64),
      ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
        P r.offset ∧ pl.veneerAt real.id r.offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))) ⊢
    (□ (∀ₛ (r : RelocSite) (v : BitVec 64),
      ⌜r ∈ canon.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
        P r.offset ∧ pl'.veneerAt canon.id r.offset = some v⌝ -∗
      (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl'.resolveTarget r.target r.addend)))) := by
  apply pers_mono
  apply sepForall_intro; intro r
  apply sepForall_intro; intro v
  apply sepImp_intro
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun ⟨hmem, hkind, hoff, hven⟩ => ?_
  obtain ⟨hoffEq, hkEq, hvenEq, hresEq⟩ := hcompat r hmem
  have hmem' : f r ∈ real.relocs := by rw [hrels]; exact List.mem_map_of_mem hmem
  have hkind' : (f r).kind = .call26 ∨ (f r).kind = .jump26 := by rw [hkEq]; exact hkind
  have hoff' : P (f r).offset := by rw [hoffEq]; exact hoff
  have hven' : pl.veneerAt real.id (f r).offset = some v := by rw [hoffEq, ← hvenEq]; exact hven
  refine Entails.trans (sepForall_elim _ (f r)) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  rw [hresEq]
  exact Entails.trans
    (pure_sepConj_intro_left ⟨hmem', hkind', hoff', hven'⟩ Entails.rfl)
    (sepImp_mp_symm _ _)

/-- Persistent bundle asserting that any linker veneers at the 3 live call sites
    (`0x58` `memmove`, `0x98` `_Znwm`, `0xe4` `_ZdlPvm`) of a `splitBufPtrEmplaceBack` atom `real`
    are 4-byte aligned and loaded in executable memory. The dead throw site (`0x110`) is
    unconstrained. -/
@[expose] def SplitBufPtrEmplaceBackLiveVeneersLoaded (real : CodeAtom)
    (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      (r.offset = 0x58 ∨ r.offset = 0x98 ∨ r.offset = 0xe4) ∧
      pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentSplitBufPtrEmplaceBackLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (SplitBufPtrEmplaceBackLiveVeneersLoaded real pl) := by
  unfold SplitBufPtrEmplaceBackLiveVeneersLoaded; infer_instance

theorem SplitBufPtrEmplaceBackLiveVeneersLoaded.get {real : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ real.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : r.offset = 0x58 ∨ r.offset = 0x98 ∨ r.offset = 0xe4)
    (hven : pl.veneerAt real.id r.offset = some v) :
    SplitBufPtrEmplaceBackLiveVeneersLoaded real pl ⊢
      ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) := by
  unfold SplitBufPtrEmplaceBackLiveVeneersLoaded
  exact liveVeneers_get_aux (fun o => o = 0x58 ∨ o = 0x98 ∨ o = 0xe4) hmem hkind hoff hven

theorem splitBufPtrEmplaceBack_liveVeneers_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ SplitBufPtrEmplaceBackLiveVeneersLoaded real pl := by
  unfold SplitBufPtrEmplaceBackLiveVeneersLoaded
  exact liveVeneers_of_atomVeneersLoaded_aux (fun o => o = 0x58 ∨ o = 0x98 ∨ o = 0xe4)

theorem splitBufPtrEmplaceBack_liveVeneers_of_none
    {real : CodeAtom} {pl : LinkPlacement}
    (h58 : pl.veneerAt real.id 0x58 = none)
    (h98 : pl.veneerAt real.id 0x98 = none)
    (he4 : pl.veneerAt real.id 0xe4 = none) :
    emp ⊢ SplitBufPtrEmplaceBackLiveVeneersLoaded real pl := by
  unfold SplitBufPtrEmplaceBackLiveVeneersLoaded
  exact liveVeneers_of_none_aux (fun o => o = 0x58 ∨ o = 0x98 ∨ o = 0xe4)
    fun _ h => by rcases h with rfl | rfl | rfl <;> assumption

theorem splitBufPtrEmplaceBackLiveVeneersLoaded_of_match {real : CodeAtom} {pl : LinkPlacement}
    {throwTarget : TargetRef}
    (hMatch : isSplitBufPtrEmplaceBackAtom real throwTarget = true) :
    SplitBufPtrEmplaceBackLiveVeneersLoaded real pl ⊢
      SplitBufPtrEmplaceBackLiveVeneersLoaded splitBufPtrEmplaceBackCanonAtom
        (splitBufPtrPlacement pl canonSplitBufPtrEmplaceBackId real.id throwTarget) := by
  unfold SplitBufPtrEmplaceBackLiveVeneersLoaded
  unfold isSplitBufPtrEmplaceBackAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  refine liveVeneers_of_relocMap_aux (fun o => o = 0x58 ∨ o = 0x98 ∨ o = 0xe4) hRels fun r hr => ?_
  simp only [splitBufPtrEmplaceBackCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp [splitBufPtrReloc, splitBufPtrPlacement, dequeIdMap1, dequeThrowBadArrayNewLengthSym,
      splitBufPtrEmplaceBackCanonAtom, LinkPlacement.resolveTarget, LinkPlacement.targetBase]

/-- Persistent bundle asserting that any linker veneers at the 3 live call sites
    (`0x64` `memmove`, `0x94` `_Znwm`, `0xe4` `_ZdlPvm`) of a `splitBufPtrEmplaceFront` atom `real`
    are 4-byte aligned and loaded in executable memory. The dead throw site (`0x110`) is
    unconstrained. -/
@[expose] def SplitBufPtrEmplaceFrontLiveVeneersLoaded (real : CodeAtom)
    (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      (r.offset = 0x64 ∨ r.offset = 0x94 ∨ r.offset = 0xe4) ∧
      pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentSplitBufPtrEmplaceFrontLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (SplitBufPtrEmplaceFrontLiveVeneersLoaded real pl) := by
  unfold SplitBufPtrEmplaceFrontLiveVeneersLoaded; infer_instance

theorem SplitBufPtrEmplaceFrontLiveVeneersLoaded.get {real : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ real.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : r.offset = 0x64 ∨ r.offset = 0x94 ∨ r.offset = 0xe4)
    (hven : pl.veneerAt real.id r.offset = some v) :
    SplitBufPtrEmplaceFrontLiveVeneersLoaded real pl ⊢
      ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) := by
  unfold SplitBufPtrEmplaceFrontLiveVeneersLoaded
  exact liveVeneers_get_aux (fun o => o = 0x64 ∨ o = 0x94 ∨ o = 0xe4) hmem hkind hoff hven

theorem splitBufPtrEmplaceFront_liveVeneers_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ SplitBufPtrEmplaceFrontLiveVeneersLoaded real pl := by
  unfold SplitBufPtrEmplaceFrontLiveVeneersLoaded
  exact liveVeneers_of_atomVeneersLoaded_aux (fun o => o = 0x64 ∨ o = 0x94 ∨ o = 0xe4)

theorem splitBufPtrEmplaceFront_liveVeneers_of_none
    {real : CodeAtom} {pl : LinkPlacement}
    (h64 : pl.veneerAt real.id 0x64 = none)
    (h94 : pl.veneerAt real.id 0x94 = none)
    (he4 : pl.veneerAt real.id 0xe4 = none) :
    emp ⊢ SplitBufPtrEmplaceFrontLiveVeneersLoaded real pl := by
  unfold SplitBufPtrEmplaceFrontLiveVeneersLoaded
  exact liveVeneers_of_none_aux (fun o => o = 0x64 ∨ o = 0x94 ∨ o = 0xe4)
    fun _ h => by rcases h with rfl | rfl | rfl <;> assumption

theorem splitBufPtrEmplaceFrontLiveVeneersLoaded_of_match {real : CodeAtom} {pl : LinkPlacement}
    {throwTarget : TargetRef}
    (hMatch : isSplitBufPtrEmplaceFrontAtom real throwTarget = true) :
    SplitBufPtrEmplaceFrontLiveVeneersLoaded real pl ⊢
      SplitBufPtrEmplaceFrontLiveVeneersLoaded splitBufPtrEmplaceFrontCanonAtom
        (splitBufPtrPlacement pl canonSplitBufPtrEmplaceFrontId real.id throwTarget) := by
  unfold SplitBufPtrEmplaceFrontLiveVeneersLoaded
  unfold isSplitBufPtrEmplaceFrontAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  refine liveVeneers_of_relocMap_aux (fun o => o = 0x64 ∨ o = 0x94 ∨ o = 0xe4) hRels fun r hr => ?_
  simp only [splitBufPtrEmplaceFrontCanonAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp [splitBufPtrReloc, splitBufPtrPlacement, dequeIdMap1, dequeThrowBadArrayNewLengthSym,
      splitBufPtrEmplaceFrontCanonAtom, LinkPlacement.resolveTarget, LinkPlacement.targetBase]

/-- Persistent bundle asserting that any linker veneers at the 9 live call sites
    (`0x48` `emplace_back(&)`, `0x74` `_Znwm`, `0x84` `emplace_back(&&)`, `0xa8` `_Znwm`,
    `0xc4` `_Znwm`, `0x114` `emplace_front(&)`, `0x15c` `_ZdlPvm`, `0x17c` `_Znwm`,
    `0x18c` `emplace_front(&&)`) of a `dequeAddBackCap` atom `real` are 4-byte aligned and loaded
    in executable memory. The 3 unreachable/dead sites (`0x1ac` `_Znwm`, `0x1c8` `_ZdlPvm`, and
    `0x1dc` `__throw_bad_array_new_length`) are unconstrained. -/
@[expose] def DequeAddBackCapLiveVeneersLoaded (real : CodeAtom)
    (pl : LinkPlacement) : SepProp :=
  □ (∀ₛ (r : RelocSite) (v : BitVec 64),
    ⌜r ∈ real.relocs ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      (r.offset = 0x48 ∨ r.offset = 0x74 ∨ r.offset = 0x84 ∨ r.offset = 0xa8 ∨ r.offset = 0xc4 ∨
        r.offset = 0x114 ∨ r.offset = 0x15c ∨ r.offset = 0x17c ∨ r.offset = 0x18c) ∧
      pl.veneerAt real.id r.offset = some v⌝ -∗
    (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend)))

instance instSepPersistentDequeAddBackCapLiveVeneersLoaded
    (real : CodeAtom) (pl : LinkPlacement) :
    SepPersistent (DequeAddBackCapLiveVeneersLoaded real pl) := by
  unfold DequeAddBackCapLiveVeneersLoaded; infer_instance

theorem DequeAddBackCapLiveVeneersLoaded.get {real : CodeAtom} {pl : LinkPlacement}
    {r : RelocSite} {v : BitVec 64}
    (hmem : r ∈ real.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (hoff : r.offset = 0x48 ∨ r.offset = 0x74 ∨ r.offset = 0x84 ∨ r.offset = 0xa8 ∨
      r.offset = 0xc4 ∨ r.offset = 0x114 ∨ r.offset = 0x15c ∨ r.offset = 0x17c ∨ r.offset = 0x18c)
    (hven : pl.veneerAt real.id r.offset = some v) :
    DequeAddBackCapLiveVeneersLoaded real pl ⊢
      ⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget r.target r.addend) := by
  unfold DequeAddBackCapLiveVeneersLoaded
  exact liveVeneers_get_aux
    (fun o => o = 0x48 ∨ o = 0x74 ∨ o = 0x84 ∨ o = 0xa8 ∨ o = 0xc4 ∨
      o = 0x114 ∨ o = 0x15c ∨ o = 0x17c ∨ o = 0x18c)
    hmem hkind hoff hven

theorem dequeAddBackCap_liveVeneers_of_atomVeneersLoaded
    {real : CodeAtom} {pl : LinkPlacement} :
    AtomVeneersLoaded real pl ⊢ DequeAddBackCapLiveVeneersLoaded real pl := by
  unfold DequeAddBackCapLiveVeneersLoaded
  exact liveVeneers_of_atomVeneersLoaded_aux
    (fun o => o = 0x48 ∨ o = 0x74 ∨ o = 0x84 ∨ o = 0xa8 ∨ o = 0xc4 ∨
      o = 0x114 ∨ o = 0x15c ∨ o = 0x17c ∨ o = 0x18c)

theorem dequeAddBackCap_liveVeneers_of_none
    {real : CodeAtom} {pl : LinkPlacement}
    (h48 : pl.veneerAt real.id 0x48 = none)
    (h74 : pl.veneerAt real.id 0x74 = none)
    (h84 : pl.veneerAt real.id 0x84 = none)
    (ha8 : pl.veneerAt real.id 0xa8 = none)
    (hc4 : pl.veneerAt real.id 0xc4 = none)
    (h114 : pl.veneerAt real.id 0x114 = none)
    (h15c : pl.veneerAt real.id 0x15c = none)
    (h17c : pl.veneerAt real.id 0x17c = none)
    (h18c : pl.veneerAt real.id 0x18c = none) :
    emp ⊢ DequeAddBackCapLiveVeneersLoaded real pl := by
  unfold DequeAddBackCapLiveVeneersLoaded
  exact liveVeneers_of_none_aux
    (fun o => o = 0x48 ∨ o = 0x74 ∨ o = 0x84 ∨ o = 0xa8 ∨ o = 0xc4 ∨
      o = 0x114 ∨ o = 0x15c ∨ o = 0x17c ∨ o = 0x18c)
    fun _ h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem dequeAddBackCapLiveVeneersLoaded_of_match {blockCap blockBytes : Nat} {real : CodeAtom}
    {pl : LinkPlacement} {ebLval ebRval efLval efRval throwTarget : TargetRef}
    (hMatch : isDequeAddBackCapAtom blockCap blockBytes real ebLval ebRval efLval efRval throwTarget = true) :
    DequeAddBackCapLiveVeneersLoaded real pl ⊢
      DequeAddBackCapLiveVeneersLoaded (dequeAddBackCapCanonAtom blockCap blockBytes)
        (dequeAddBackCapPlacement pl real.id ebLval ebRval efLval efRval throwTarget) := by
  unfold DequeAddBackCapLiveVeneersLoaded
  unfold isDequeAddBackCapAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  refine liveVeneers_of_relocMap_aux
    (fun o => o = 0x48 ∨ o = 0x74 ∨ o = 0x84 ∨ o = 0xa8 ∨ o = 0xc4 ∨
      o = 0x114 ∨ o = 0x15c ∨ o = 0x17c ∨ o = 0x18c)
    hRels fun r hr => ?_
  simp only [dequeAddBackCapCanonAtom, dequeAddBackCapCanonRelocs,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [dequeAddBackCapReloc, dequeAddBackCapPlacement, dequeIdMap1,
      dequeSplitBufEmplaceBackLvalSym, dequeSplitBufEmplaceBackRvalSym,
      dequeSplitBufEmplaceFrontLvalSym, dequeSplitBufEmplaceFrontRvalSym,
      dequeThrowBadArrayNewLengthSym, dequeAddBackCapCanonAtom,
      LinkPlacement.resolveTarget, LinkPlacement.targetBase]

end VerifiedLibraries.Libcxx.Deque

end

namespace VerifiedLibraries.Libcxx.Deque

open AtomSep.ObjLink

/-! ## 6. Self-Match Sanity Checks (`.sym` & `.atom` Targets) -/

private example :
    isSplitBufPtrEmplaceBackAtom splitBufPtrEmplaceBackCanonAtom = true := by decide

private example :
    isSplitBufPtrEmplaceBackAtom
      { splitBufPtrEmplaceBackCanonAtom with
        id := ⟨"other_obj", 1⟩
        relocs := splitBufPtrEmplaceBackCanonAtom.relocs.map
          (splitBufPtrReloc (.atom ⟨"other_obj", 99⟩ 0)) }
      (.atom ⟨"other_obj", 99⟩ 0) = true := by decide

private example :
    isSplitBufPtrEmplaceFrontAtom splitBufPtrEmplaceFrontCanonAtom = true := by decide

private example :
    isSplitBufPtrEmplaceFrontAtom
      { splitBufPtrEmplaceFrontCanonAtom with
        id := ⟨"other_obj", 2⟩
        relocs := splitBufPtrEmplaceFrontCanonAtom.relocs.map
          (splitBufPtrReloc (.sym "_ZSt28__throw_bad_array_new_lengthB9nin220108v" true)) }
      (.sym "_ZSt28__throw_bad_array_new_lengthB9nin220108v" true) = true := by decide

private example :
    isDequeAddBackCapAtom 512 4096 dequeAddBackCap512x4096CanonAtom = true := by decide

private example :
    isDequeAddBackCapAtom 85 4080
      { dequeAddBackCap85x4080CanonAtom with
        id := ⟨"other_obj", 3⟩
        relocs := dequeAddBackCap85x4080CanonAtom.relocs.map
          (dequeAddBackCapReloc
            (.atom ⟨"other_obj", 10⟩ 0) (.atom ⟨"other_obj", 11⟩ 0)
            (.atom ⟨"other_obj", 12⟩ 0) (.atom ⟨"other_obj", 13⟩ 0)
            (.atom ⟨"other_obj", 14⟩ 0)) }
      (.atom ⟨"other_obj", 10⟩ 0) (.atom ⟨"other_obj", 11⟩ 0)
      (.atom ⟨"other_obj", 12⟩ 0) (.atom ⟨"other_obj", 13⟩ 0)
      (.atom ⟨"other_obj", 14⟩ 0) = true := by decide

private example :
    isDequeAddBackCapAtom 64 4096
      { dequeAddBackCap64x4096CanonAtom with
        id := ⟨"other_obj", 4⟩
        relocs := dequeAddBackCap64x4096CanonAtom.relocs.map
          (dequeAddBackCapReloc
            (.sym "eb_lval" true) (.sym "eb_rval" true)
            (.sym "ef_lval" true) (.sym "ef_rval" true)
            (.sym "_ZSt28__throw_bad_array_new_lengthB9nin220108v" false)) }
      (.sym "eb_lval" true) (.sym "eb_rval" true)
      (.sym "ef_lval" true) (.sym "ef_rval" true)
      (.sym "_ZSt28__throw_bad_array_new_lengthB9nin220108v" false) = true := by decide

end VerifiedLibraries.Libcxx.Deque
