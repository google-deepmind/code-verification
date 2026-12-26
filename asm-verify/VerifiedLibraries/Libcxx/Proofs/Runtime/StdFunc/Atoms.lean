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
import VerifiedLibraries.Libcxx.Proofs.Runtime.Vector.Atoms

set_option autoImplicit false
set_option maxRecDepth 200000

/-!
# Canonical Byte-Matched `CodeAtom` Templates for LLVM 22 `libc++` `std::function` (`__value_func`)

Defines canonical AArch64 `CodeAtom` templates, `by decide` byte/relocation matchers, and
`pullPlacement0` transport lemmas for LLVM 22 `libc++` `-fno-exceptions -fno-rtti`
`std::__1::__function` instantiations:
1. `stdFuncFnptrCloneInplaceCanonAtom`: SBO function-pointer `__clone(__base*)` (`20` B, `5` insns).
2. `stdFuncDestroyNoopCanonAtom`: trivial SBO `destroy()` (`4` B, `1` insn).
3. `stdFuncFnptrDtorD0CanonAtom`: 16-byte `__func<FnPtr>::~__func()` `D0` deleting dtor (`8` B, `2` insns).
4. `stdFuncFnptrCall2x8CanonAtom`: 2x8B-by-ref function-pointer `operator()` (`20` B, `5` insns).
5. `stdFuncDestroyDeallocateCanonAtom`: universal `destroy_deallocate()` (`12` B, `3` insns).
6. `stdFuncValueFuncSwapCanonAtom`: universal `__value_func::swap` (`312` B, `78` insns).
7. `stdFuncNestedDtorD2CanonAtom`: nested-`std::function` `__func::~__func()` `D2`/`D1` (`64` B, `16` insns).
8. `stdFuncNestedDtorD0CanonAtom`: 96-byte heap nested-`std::function` `D0` (`92` B, `23` insns).
9. `stdFuncNestedCall2x8CanonAtom`: nested-`std::function` 2x8B-by-ref `operator()` (`68` B, `17` insns).
10. `stdFuncAssignHeap96NestedCanonAtom`: 96-byte heap nested-`std::function` `operator=` (`336` B, `84` insns).

All relocations across all ten templates are non-GOT `.sym` relocations (zero `.atom` or GOT
entries), enabling `pullPlacement0` transport onto any carved `CodeAtom` matching the canonical
instruction bytes and remapped symbol names.
-/

public section

namespace VerifiedLibraries.Libcxx.StdFunc

open Arm64 AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Libcxx.Vector (codeAtomLoaded_of_retag0_match atomVeneersLoaded_of_retag0)

/-! ## 1. Canonical Atom IDs & Default Mangled Symbol Names -/

/-- Canonical `AtomId` for SBO function-pointer `__clone(__base*)`. -/
@[expose] def canonStdFuncFnptrCloneInplaceId : AtomId := AtomId.mk "libcxx_stdfunc_canon" 0

/-- Canonical `AtomId` for trivial no-op `destroy()`. -/
@[expose] def canonStdFuncDestroyNoopId : AtomId := AtomId.mk "libcxx_stdfunc_canon" 1

/-- Canonical `AtomId` for 16-byte `__func<FnPtr>::~__func()` `D0` deleting destructor. -/
@[expose] def canonStdFuncFnptrDtorD0Id : AtomId := AtomId.mk "libcxx_stdfunc_canon" 2

/-- Canonical `AtomId` for 2x8B-by-ref function-pointer `operator()`. -/
@[expose] def canonStdFuncFnptrCall2x8Id : AtomId := AtomId.mk "libcxx_stdfunc_canon" 3

/-- Canonical `AtomId` for universal `destroy_deallocate()`. -/
@[expose] def canonStdFuncDestroyDeallocateId : AtomId := AtomId.mk "libcxx_stdfunc_canon" 4

/-- Canonical `AtomId` for universal `__value_func::swap`. -/
@[expose] def canonStdFuncValueFuncSwapId : AtomId := AtomId.mk "libcxx_stdfunc_canon" 5

/-- Canonical `AtomId` for nested-`std::function` `D2`/`D1` destructor. -/
@[expose] def canonStdFuncNestedDtorD2Id : AtomId := AtomId.mk "libcxx_stdfunc_canon" 6

/-- Canonical `AtomId` for 96-byte heap nested-`std::function` `D0` deleting destructor. -/
@[expose] def canonStdFuncNestedDtorD0Id : AtomId := AtomId.mk "libcxx_stdfunc_canon" 7

/-- Canonical `AtomId` for nested-`std::function` 2x8B-by-ref `operator()`. -/
@[expose] def canonStdFuncNestedCall2x8Id : AtomId := AtomId.mk "libcxx_stdfunc_canon" 8

/-- Canonical `AtomId` for 96-byte heap nested-`std::function` assignment `operator=`. -/
@[expose] def canonStdFuncAssignHeap96NestedId : AtomId := AtomId.mk "libcxx_stdfunc_canon" 9

/-- Default vtable symbol for canonical SBO function-pointer `__func`. -/
@[expose] def stdFuncFnptrVtableSym : String :=
  "_ZTVNSt3__110__function6__funcIPFj5Pod8aS2_ES3_EE"

/-- Default vtable symbol for canonical 96-byte nested-`std::function` `__func`. -/
@[expose] def stdFuncNestedVtableSym : String :=
  "_ZTVNSt3__110__function6__funcINS_6__bindIRNS_8functionIFj5Pod8aS4_EEEJRKNS_12placeholders4__phILi1EEERKNS9_ILi2EEEEEES5_EE"

/-- Default symbol for canonical `__value_func::swap`. -/
@[expose] def stdFuncSwapSym : String :=
  "_ZNSt3__110__function12__value_funcIFj5Pod8aS2_EE4swapB9nqn220108ERS4_"

/-- Default symbol for `std::__1::__throw_bad_function_call()`. -/
@[expose] def stdFuncThrowBadCallSym : String :=
  "_ZNSt3__125__throw_bad_function_callB9nqn220108Ev"

/-! ## 2. Canonical `CodeAtom` Definitions -/

/-- Canonical `CodeAtom` (`20` B, `5` insns) for LLVM 22 `libc++` SBO function-pointer `__clone(__base*)`. -/
@[expose] def stdFuncFnptrCloneInplaceCanonAtom : CodeAtom := {
  id := canonStdFuncFnptrCloneInplaceId,
  align := 4,
  debugName := ".text.__std_function_fnptr_clone_inplace",
  bytes := [
      0x08#8, 0x04#8, 0x40#8, 0xf9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0x29#8, 0x20#8, 0x00#8, 0xa9#8,
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
      { offset := 0x4, kind := .adrpHi21, target := .sym "_ZTVNSt3__110__function6__funcIPFj5Pod8aS2_ES3_EE" true, addend := 16 },
      { offset := 0x8, kind := .addLo12, target := .sym "_ZTVNSt3__110__function6__funcIPFj5Pod8aS2_ES3_EE" true, addend := 16 }
  ]
}

/-- Canonical `CodeAtom` (`4` B, `1` insns) for LLVM 22 `libc++` trivial SBO `destroy()`. -/
@[expose] def stdFuncDestroyNoopCanonAtom : CodeAtom := {
  id := canonStdFuncDestroyNoopId,
  align := 4,
  debugName := ".text.__std_function_destroy_noop",
  bytes := [
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
  
  ]
}

/-- Canonical `CodeAtom` (`8` B, `2` insns) for LLVM 22 `libc++` 16-byte `__func<FnPtr>::~__func()` `D0` deleting destructor. -/
@[expose] def stdFuncFnptrDtorD0CanonAtom : CodeAtom := {
  id := canonStdFuncFnptrDtorD0Id,
  align := 4,
  debugName := ".text.__std_function_fnptr_dtor_d0",
  bytes := [
      0x01#8, 0x02#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8
  ],
  relocs := [
      { offset := 0x4, kind := .jump26, target := .sym "_ZdlPvm" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`20` B, `5` insns) for LLVM 22 `libc++` 2x8B-by-ref function-pointer `operator()`. -/
@[expose] def stdFuncFnptrCall2x8CanonAtom : CodeAtom := {
  id := canonStdFuncFnptrCall2x8Id,
  align := 4,
  debugName := ".text.__std_function_fnptr_call_2x8",
  bytes := [
      0x28#8, 0x00#8, 0x40#8, 0xf9#8, 0x41#8, 0x00#8, 0x40#8, 0xf9#8, 0x02#8, 0x04#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8,
      0x40#8, 0x00#8, 0x1f#8, 0xd6#8
  ],
  relocs := [
  
  ]
}

/-- Canonical `CodeAtom` (`12` B, `3` insns) for LLVM 22 `libc++` universal `destroy_deallocate()`. -/
@[expose] def stdFuncDestroyDeallocateCanonAtom : CodeAtom := {
  id := canonStdFuncDestroyDeallocateId,
  align := 4,
  debugName := ".text.__std_function_destroy_deallocate",
  bytes := [
      0x08#8, 0x00#8, 0x40#8, 0xf9#8, 0x01#8, 0x05#8, 0x40#8, 0xf9#8, 0x20#8, 0x00#8, 0x1f#8, 0xd6#8
  ],
  relocs := [
  
  ]
}

/-- Canonical `CodeAtom` (`312` B, `78` insns) for LLVM 22 `libc++` universal `__value_func::swap`. -/
@[expose] def stdFuncValueFuncSwapCanonAtom : CodeAtom := {
  id := canonStdFuncValueFuncSwapId,
  align := 4,
  debugName := ".text.__std_function_value_func_swap",
  bytes := [
      0x3f#8, 0x00#8, 0x00#8, 0xeb#8, 0x80#8, 0x09#8, 0x00#8, 0x54#8, 0xff#8, 0x03#8, 0x01#8, 0xd1#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8,
      0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x10#8, 0x40#8, 0xf9#8, 0x28#8, 0x10#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0x02#8, 0xa9#8,
      0xfd#8, 0x83#8, 0x00#8, 0x91#8, 0x1f#8, 0x00#8, 0x13#8, 0xeb#8, 0xc0#8, 0x00#8, 0x00#8, 0x54#8, 0x1f#8, 0x01#8, 0x01#8, 0xeb#8,
      0x20#8, 0x02#8, 0x00#8, 0x54#8, 0x68#8, 0x12#8, 0x00#8, 0xf9#8, 0x20#8, 0x10#8, 0x00#8, 0xf9#8, 0x3b#8, 0x00#8, 0x00#8, 0x14#8,
      0x1f#8, 0x01#8, 0x01#8, 0xeb#8, 0x40#8, 0x03#8, 0x00#8, 0x54#8, 0x08#8, 0x00#8, 0x40#8, 0xf9#8, 0xf4#8, 0x03#8, 0x01#8, 0xaa#8,
      0x08#8, 0x0d#8, 0x40#8, 0xf9#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0x60#8, 0x12#8, 0x40#8, 0xf9#8, 0x08#8, 0x00#8, 0x40#8, 0xf9#8,
      0x08#8, 0x11#8, 0x40#8, 0xf9#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0x88#8, 0x12#8, 0x40#8, 0xf9#8, 0x68#8, 0x12#8, 0x00#8, 0xf9#8,
      0x2d#8, 0x00#8, 0x00#8, 0x14#8, 0x09#8, 0x01#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8, 0xf4#8, 0x03#8, 0x01#8, 0xaa#8,
      0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0x29#8, 0x0d#8, 0x40#8, 0xf9#8, 0x20#8, 0x01#8, 0x3f#8, 0xd6#8, 0x80#8, 0x12#8, 0x40#8, 0xf9#8,
      0x08#8, 0x00#8, 0x40#8, 0xf9#8, 0x08#8, 0x11#8, 0x40#8, 0xf9#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0x68#8, 0x12#8, 0x40#8, 0xf9#8,
      0x88#8, 0x12#8, 0x00#8, 0xf9#8, 0x73#8, 0x12#8, 0x00#8, 0xf9#8, 0x20#8, 0x00#8, 0x00#8, 0x14#8, 0x08#8, 0x00#8, 0x40#8, 0xf9#8,
      0xf4#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x00#8, 0x91#8, 0x08#8, 0x0d#8, 0x40#8, 0xf9#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8,
      0x60#8, 0x12#8, 0x40#8, 0xf9#8, 0x08#8, 0x00#8, 0x40#8, 0xf9#8, 0x08#8, 0x11#8, 0x40#8, 0xf9#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8,
      0x7f#8, 0x12#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0x80#8, 0x12#8, 0x40#8, 0xf9#8, 0x08#8, 0x00#8, 0x40#8, 0xf9#8,
      0x08#8, 0x0d#8, 0x40#8, 0xf9#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0x80#8, 0x12#8, 0x40#8, 0xf9#8, 0x08#8, 0x00#8, 0x40#8, 0xf9#8,
      0x08#8, 0x11#8, 0x40#8, 0xf9#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0xe8#8, 0x03#8, 0x40#8, 0xf9#8, 0x9f#8, 0x12#8, 0x00#8, 0xf9#8,
      0xe0#8, 0x03#8, 0x00#8, 0x91#8, 0x73#8, 0x12#8, 0x00#8, 0xf9#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x08#8, 0x0d#8, 0x40#8, 0xf9#8,
      0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0xe8#8, 0x03#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x00#8, 0x91#8, 0x08#8, 0x11#8, 0x40#8, 0xf9#8,
      0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0x94#8, 0x12#8, 0x00#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x43#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x42#8, 0xa9#8,
      0xff#8, 0x03#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
  
  ]
}

/-- Canonical `CodeAtom` (`64` B, `16` insns) for LLVM 22 `libc++` nested-`std::function` `D2`/`D1` destructor. -/
@[expose] def stdFuncNestedDtorD2CanonAtom : CodeAtom := {
  id := canonStdFuncNestedDtorD2Id,
  align := 4,
  debugName := ".text.__std_function_nested_dtor_d2",
  bytes := [
      0xe8#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x20#8, 0x40#8, 0xf9#8, 0x09#8, 0x81#8, 0x00#8, 0x91#8, 0x1f#8, 0x00#8, 0x09#8, 0xeb#8,
      0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0x09#8, 0x01#8, 0x00#8, 0xf9#8, 0x80#8, 0x00#8, 0x00#8, 0x54#8,
      0xe0#8, 0x00#8, 0x00#8, 0xb4#8, 0x08#8, 0x05#8, 0x80#8, 0x52#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8, 0x08#8, 0x04#8, 0x80#8, 0x52#8,
      0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x21#8, 0x69#8, 0x68#8, 0xf8#8, 0x20#8, 0x00#8, 0x1f#8, 0xd6#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
      { offset := 0x10, kind := .adrpHi21, target := .sym "_ZTVNSt3__110__function6__funcINS_6__bindIRNS_8functionIFj5Pod8aS4_EEEJRKNS_12placeholders4__phILi1EEERKNS9_ILi2EEEEEES5_EE" true, addend := 16 },
      { offset := 0x14, kind := .addLo12, target := .sym "_ZTVNSt3__110__function6__funcINS_6__bindIRNS_8functionIFj5Pod8aS4_EEEJRKNS_12placeholders4__phILi1EEERKNS9_ILi2EEEEEES5_EE" true, addend := 16 }
  ]
}

/-- Canonical `CodeAtom` (`92` B, `23` insns) for LLVM 22 `libc++` 96-byte heap nested-`std::function` `D0` deleting destructor. -/
@[expose] def stdFuncNestedDtorD0CanonAtom : CodeAtom := {
  id := canonStdFuncNestedDtorD0Id,
  align := 4,
  debugName := ".text.__std_function_nested_dtor_d0",
  bytes := [
      0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf3#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x20#8, 0x40#8, 0xf9#8,
      0x68#8, 0x82#8, 0x00#8, 0x91#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x1f#8, 0x00#8, 0x08#8, 0xeb#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8,
      0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x68#8, 0x02#8, 0x00#8, 0xf9#8, 0x80#8, 0x00#8, 0x00#8, 0x54#8, 0xe0#8, 0x00#8, 0x00#8, 0xb4#8,
      0x08#8, 0x05#8, 0x80#8, 0x52#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8, 0x08#8, 0x04#8, 0x80#8, 0x52#8, 0x09#8, 0x00#8, 0x40#8, 0xf9#8,
      0x28#8, 0x69#8, 0x68#8, 0xf8#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xf3#8, 0x0b#8, 0x40#8, 0xf9#8,
      0x01#8, 0x0c#8, 0x80#8, 0x52#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8
  ],
  relocs := [
      { offset := 0x1c, kind := .adrpHi21, target := .sym "_ZTVNSt3__110__function6__funcINS_6__bindIRNS_8functionIFj5Pod8aS4_EEEJRKNS_12placeholders4__phILi1EEERKNS9_ILi2EEEEEES5_EE" true, addend := 16 },
      { offset := 0x20, kind := .addLo12, target := .sym "_ZTVNSt3__110__function6__funcINS_6__bindIRNS_8functionIFj5Pod8aS4_EEEJRKNS_12placeholders4__phILi1EEERKNS9_ILi2EEEEEES5_EE" true, addend := 16 },
      { offset := 0x58, kind := .jump26, target := .sym "_ZdlPvm" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`68` B, `17` insns) for LLVM 22 `libc++` nested-`std::function` 2x8B-by-ref `operator()`. -/
@[expose] def stdFuncNestedCall2x8CanonAtom : CodeAtom := {
  id := canonStdFuncNestedCall2x8Id,
  align := 4,
  debugName := ".text.__std_function_nested_call_2x8",
  bytes := [
      0xff#8, 0x83#8, 0x00#8, 0xd1#8, 0x28#8, 0x00#8, 0x40#8, 0xf9#8, 0x49#8, 0x00#8, 0x40#8, 0xf9#8, 0x00#8, 0x20#8, 0x40#8, 0xf9#8,
      0xfd#8, 0x7b#8, 0x01#8, 0xa9#8, 0xfd#8, 0x43#8, 0x00#8, 0x91#8, 0xe9#8, 0x23#8, 0x00#8, 0xa9#8, 0x20#8, 0x01#8, 0x00#8, 0xb4#8,
      0x08#8, 0x00#8, 0x40#8, 0xf9#8, 0xe1#8, 0x23#8, 0x00#8, 0x91#8, 0xe2#8, 0x03#8, 0x00#8, 0x91#8, 0x08#8, 0x19#8, 0x40#8, 0xf9#8,
      0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0xfd#8, 0x7b#8, 0x41#8, 0xa9#8, 0xff#8, 0x83#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
      { offset := 0x40, kind := .call26, target := .sym "_ZNSt3__125__throw_bad_function_callB9nqn220108Ev" true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`336` B, `84` insns) for LLVM 22 `libc++` 96-byte heap nested-`std::function` `operator=`. -/
@[expose] def stdFuncAssignHeap96NestedCanonAtom : CodeAtom := {
  id := canonStdFuncAssignHeap96NestedId,
  align := 4,
  debugName := ".text.__std_function_assign_heap96_nested",
  bytes := [
      0xff#8, 0x03#8, 0x03#8, 0xd1#8, 0xf6#8, 0x57#8, 0x0a#8, 0xa9#8, 0x35#8, 0x18#8, 0x40#8, 0xf9#8, 0xe8#8, 0x03#8, 0x00#8, 0x91#8,
      0xf4#8, 0x4f#8, 0x0b#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x14#8, 0x41#8, 0x00#8, 0x91#8, 0xfd#8, 0x7b#8, 0x08#8, 0xa9#8,
      0xfd#8, 0x03#8, 0x02#8, 0x91#8, 0xf7#8, 0x4b#8, 0x00#8, 0xf9#8, 0xf5#8, 0x00#8, 0x00#8, 0xb4#8, 0x28#8, 0x40#8, 0x00#8, 0x91#8,
      0xbf#8, 0x02#8, 0x08#8, 0xeb#8, 0xc0#8, 0x00#8, 0x00#8, 0x54#8, 0xf5#8, 0x1b#8, 0x00#8, 0xf9#8, 0x3f#8, 0x18#8, 0x00#8, 0xf9#8,
      0x0c#8, 0x00#8, 0x00#8, 0x14#8, 0xff#8, 0x1b#8, 0x00#8, 0xf9#8, 0x0a#8, 0x00#8, 0x00#8, 0x14#8, 0xa8#8, 0x02#8, 0x40#8, 0xf9#8,
      0xf4#8, 0x1b#8, 0x00#8, 0xf9#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0xf5#8, 0x03#8, 0x01#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
      0x08#8, 0x0d#8, 0x40#8, 0xf9#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0xf5#8, 0x1b#8, 0x40#8, 0xf9#8,
      0x37#8, 0x00#8, 0x41#8, 0x39#8, 0x00#8, 0x0c#8, 0x80#8, 0x52#8, 0xf7#8, 0x03#8, 0x01#8, 0x39#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xf6#8, 0x03#8, 0x00#8, 0xaa#8,
      0x28#8, 0x04#8, 0x02#8, 0xf8#8, 0xd5#8, 0x00#8, 0x00#8, 0xb4#8, 0xbf#8, 0x02#8, 0x14#8, 0xeb#8, 0xc0#8, 0x00#8, 0x00#8, 0x54#8,
      0xd5#8, 0x22#8, 0x00#8, 0xf9#8, 0xff#8, 0x1b#8, 0x00#8, 0xf9#8, 0x09#8, 0x00#8, 0x00#8, 0x14#8, 0xdf#8, 0x22#8, 0x00#8, 0xf9#8,
      0x07#8, 0x00#8, 0x00#8, 0x14#8, 0xa8#8, 0x02#8, 0x40#8, 0xf9#8, 0xc1#8, 0x22#8, 0x00#8, 0xf9#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8,
      0x08#8, 0x0d#8, 0x40#8, 0xf9#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0xf7#8, 0x03#8, 0x41#8, 0x39#8, 0xa0#8, 0xc3#8, 0x00#8, 0xd1#8,
      0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0xd7#8, 0x42#8, 0x01#8, 0x39#8, 0xb6#8, 0x03#8, 0x1f#8, 0xf8#8, 0xb5#8, 0xc3#8, 0x00#8, 0xd1#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0x03#8, 0x5f#8, 0xf8#8, 0x1f#8, 0x00#8, 0x15#8, 0xeb#8, 0x80#8, 0x00#8, 0x00#8, 0x54#8,
      0xe0#8, 0x00#8, 0x00#8, 0xb4#8, 0x08#8, 0x05#8, 0x80#8, 0x52#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8, 0x08#8, 0x04#8, 0x80#8, 0x52#8,
      0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x28#8, 0x69#8, 0x68#8, 0xf8#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0xe0#8, 0x1b#8, 0x40#8, 0xf9#8,
      0x1f#8, 0x00#8, 0x14#8, 0xeb#8, 0x80#8, 0x00#8, 0x00#8, 0x54#8, 0xe0#8, 0x00#8, 0x00#8, 0xb4#8, 0x08#8, 0x05#8, 0x80#8, 0x52#8,
      0x02#8, 0x00#8, 0x00#8, 0x14#8, 0x08#8, 0x04#8, 0x80#8, 0x52#8, 0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x28#8, 0x69#8, 0x68#8, 0xf8#8,
      0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xf4#8, 0x4f#8, 0x4b#8, 0xa9#8, 0xf6#8, 0x57#8, 0x4a#8, 0xa9#8,
      0xf7#8, 0x4b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0x48#8, 0xa9#8, 0xff#8, 0x03#8, 0x03#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
      { offset := 0x7c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
      { offset := 0x84, kind := .adrpHi21, target := .sym "_ZTVNSt3__110__function6__funcINS_6__bindIRNS_8functionIFj5Pod8aS4_EEEJRKNS_12placeholders4__phILi1EEERKNS9_ILi2EEEEEES5_EE" true, addend := 16 },
      { offset := 0x88, kind := .addLo12, target := .sym "_ZTVNSt3__110__function6__funcINS_6__bindIRNS_8functionIFj5Pod8aS4_EEEJRKNS_12placeholders4__phILi1EEERKNS9_ILi2EEEEEES5_EE" true, addend := 16 },
      { offset := 0xe0, kind := .call26, target := .sym "_ZNSt3__110__function12__value_funcIFj5Pod8aS2_EE4swapB9nqn220108ERS4_" true, addend := 0 }
  ]
}

/-! ## 3. Non-GOT Proofs, Remappers & `by decide` Matchers -/

/-- Single-atom `AtomId` remapper mapping `canonId ↦ realId`. -/
@[expose] def stdFuncIdMap1 (canonId realId : AtomId) : AtomId → AtomId :=
  fun aid => if aid == canonId then realId else aid

/-- Symbol remapper for `stdFuncFnptrCloneInplaceCanonAtom`. -/
@[expose] def stdFuncFnptrVtableSymMap (vtableSym : String) : String → String :=
  fun s => if s == stdFuncFnptrVtableSym then vtableSym else s

/-- Symbol remapper for `stdFuncNestedDtor{D2,D0}CanonAtom`. -/
@[expose] def stdFuncNestedVtableSymMap (vtableSym : String) : String → String :=
  fun s => if s == stdFuncNestedVtableSym then vtableSym else s

/-- Symbol remapper for `stdFuncNestedCall2x8CanonAtom`. -/
@[expose] def stdFuncThrowBadCallSymMap (throwSym : String) : String → String :=
  fun s => if s == stdFuncThrowBadCallSym then throwSym else s

/-- Symbol remapper for `stdFuncAssignHeap96NestedCanonAtom`. -/
@[expose] def stdFuncAssignHeap96NestedSymMap (vtableSym swapSym : String) : String → String :=
  fun s =>
    if s == stdFuncNestedVtableSym then vtableSym
    else if s == stdFuncSwapSym then swapSym
    else s

theorem stdFuncFnptrCloneInplaceCanonAtom_nonGot : nonGotRelocs stdFuncFnptrCloneInplaceCanonAtom.relocs = true := by decide

/-- Decidable matcher (`by decide`) checking whether `atom` matches `stdFuncFnptrCloneInplaceCanonAtom`. -/
@[expose] def isStdFuncFnptrCloneInplaceAtom (atom : CodeAtom) (vtableSym : String := stdFuncFnptrVtableSym) : Bool :=
  let idMap := stdFuncIdMap1 canonStdFuncFnptrCloneInplaceId atom.id
  atom.bytes == stdFuncFnptrCloneInplaceCanonAtom.bytes &&
  atom.relocs == stdFuncFnptrCloneInplaceCanonAtom.relocs.map (remapReloc0 idMap (stdFuncFnptrVtableSymMap vtableSym)) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Transport `CodeAtomLoaded real pl` onto `stdFuncFnptrCloneInplaceCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_stdFuncFnptrCloneInplace_match {real : CodeAtom} {pl : LinkPlacement} {vtableSym : String}
    (hMatch : isStdFuncFnptrCloneInplaceAtom real vtableSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded stdFuncFnptrCloneInplaceCanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncFnptrCloneInplaceId real.id) (stdFuncFnptrVtableSymMap vtableSym)) := by
  unfold isStdFuncFnptrCloneInplaceAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [stdFuncIdMap1, stdFuncFnptrCloneInplaceCanonAtom, canonStdFuncFnptrCloneInplaceId])
    rfl hAlign hBytes hRels stdFuncFnptrCloneInplaceCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `stdFuncFnptrCloneInplaceCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_stdFuncFnptrCloneInplace_match {real : CodeAtom} {pl : LinkPlacement} {vtableSym : String}
    (hMatch : isStdFuncFnptrCloneInplaceAtom real vtableSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded stdFuncFnptrCloneInplaceCanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncFnptrCloneInplaceId real.id) (stdFuncFnptrVtableSymMap vtableSym)) := by
  unfold isStdFuncFnptrCloneInplaceAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [stdFuncIdMap1, stdFuncFnptrCloneInplaceCanonAtom, canonStdFuncFnptrCloneInplaceId]) hRels

theorem stdFuncDestroyNoopCanonAtom_nonGot : nonGotRelocs stdFuncDestroyNoopCanonAtom.relocs = true := by decide

/-- Decidable matcher (`by decide`) checking whether `atom` matches `stdFuncDestroyNoopCanonAtom`. -/
@[expose] def isStdFuncDestroyNoopAtom (atom : CodeAtom) : Bool :=
  let idMap := stdFuncIdMap1 canonStdFuncDestroyNoopId atom.id
  atom.bytes == stdFuncDestroyNoopCanonAtom.bytes &&
  atom.relocs == stdFuncDestroyNoopCanonAtom.relocs.map (remapReloc0 idMap id) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Transport `CodeAtomLoaded real pl` onto `stdFuncDestroyNoopCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_stdFuncDestroyNoop_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isStdFuncDestroyNoopAtom real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded stdFuncDestroyNoopCanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncDestroyNoopId real.id) id) := by
  unfold isStdFuncDestroyNoopAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [stdFuncIdMap1, stdFuncDestroyNoopCanonAtom, canonStdFuncDestroyNoopId])
    rfl hAlign hBytes hRels stdFuncDestroyNoopCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `stdFuncDestroyNoopCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_stdFuncDestroyNoop_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isStdFuncDestroyNoopAtom real = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded stdFuncDestroyNoopCanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncDestroyNoopId real.id) id) := by
  unfold isStdFuncDestroyNoopAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [stdFuncIdMap1, stdFuncDestroyNoopCanonAtom, canonStdFuncDestroyNoopId]) hRels

theorem stdFuncFnptrDtorD0CanonAtom_nonGot : nonGotRelocs stdFuncFnptrDtorD0CanonAtom.relocs = true := by decide

/-- Decidable matcher (`by decide`) checking whether `atom` matches `stdFuncFnptrDtorD0CanonAtom`. -/
@[expose] def isStdFuncFnptrDtorD0Atom (atom : CodeAtom) : Bool :=
  let idMap := stdFuncIdMap1 canonStdFuncFnptrDtorD0Id atom.id
  atom.bytes == stdFuncFnptrDtorD0CanonAtom.bytes &&
  atom.relocs == stdFuncFnptrDtorD0CanonAtom.relocs.map (remapReloc0 idMap id) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Transport `CodeAtomLoaded real pl` onto `stdFuncFnptrDtorD0CanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_stdFuncFnptrDtorD0_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isStdFuncFnptrDtorD0Atom real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded stdFuncFnptrDtorD0CanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncFnptrDtorD0Id real.id) id) := by
  unfold isStdFuncFnptrDtorD0Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [stdFuncIdMap1, stdFuncFnptrDtorD0CanonAtom, canonStdFuncFnptrDtorD0Id])
    rfl hAlign hBytes hRels stdFuncFnptrDtorD0CanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `stdFuncFnptrDtorD0CanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_stdFuncFnptrDtorD0_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isStdFuncFnptrDtorD0Atom real = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded stdFuncFnptrDtorD0CanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncFnptrDtorD0Id real.id) id) := by
  unfold isStdFuncFnptrDtorD0Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [stdFuncIdMap1, stdFuncFnptrDtorD0CanonAtom, canonStdFuncFnptrDtorD0Id]) hRels

theorem stdFuncFnptrCall2x8CanonAtom_nonGot : nonGotRelocs stdFuncFnptrCall2x8CanonAtom.relocs = true := by decide

/-- Decidable matcher (`by decide`) checking whether `atom` matches `stdFuncFnptrCall2x8CanonAtom`. -/
@[expose] def isStdFuncFnptrCall2x8Atom (atom : CodeAtom) : Bool :=
  let idMap := stdFuncIdMap1 canonStdFuncFnptrCall2x8Id atom.id
  atom.bytes == stdFuncFnptrCall2x8CanonAtom.bytes &&
  atom.relocs == stdFuncFnptrCall2x8CanonAtom.relocs.map (remapReloc0 idMap id) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Transport `CodeAtomLoaded real pl` onto `stdFuncFnptrCall2x8CanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_stdFuncFnptrCall2x8_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isStdFuncFnptrCall2x8Atom real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded stdFuncFnptrCall2x8CanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncFnptrCall2x8Id real.id) id) := by
  unfold isStdFuncFnptrCall2x8Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [stdFuncIdMap1, stdFuncFnptrCall2x8CanonAtom, canonStdFuncFnptrCall2x8Id])
    rfl hAlign hBytes hRels stdFuncFnptrCall2x8CanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `stdFuncFnptrCall2x8CanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_stdFuncFnptrCall2x8_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isStdFuncFnptrCall2x8Atom real = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded stdFuncFnptrCall2x8CanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncFnptrCall2x8Id real.id) id) := by
  unfold isStdFuncFnptrCall2x8Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [stdFuncIdMap1, stdFuncFnptrCall2x8CanonAtom, canonStdFuncFnptrCall2x8Id]) hRels

theorem stdFuncDestroyDeallocateCanonAtom_nonGot : nonGotRelocs stdFuncDestroyDeallocateCanonAtom.relocs = true := by decide

/-- Decidable matcher (`by decide`) checking whether `atom` matches `stdFuncDestroyDeallocateCanonAtom`. -/
@[expose] def isStdFuncDestroyDeallocateAtom (atom : CodeAtom) : Bool :=
  let idMap := stdFuncIdMap1 canonStdFuncDestroyDeallocateId atom.id
  atom.bytes == stdFuncDestroyDeallocateCanonAtom.bytes &&
  atom.relocs == stdFuncDestroyDeallocateCanonAtom.relocs.map (remapReloc0 idMap id) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Transport `CodeAtomLoaded real pl` onto `stdFuncDestroyDeallocateCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_stdFuncDestroyDeallocate_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isStdFuncDestroyDeallocateAtom real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded stdFuncDestroyDeallocateCanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncDestroyDeallocateId real.id) id) := by
  unfold isStdFuncDestroyDeallocateAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [stdFuncIdMap1, stdFuncDestroyDeallocateCanonAtom, canonStdFuncDestroyDeallocateId])
    rfl hAlign hBytes hRels stdFuncDestroyDeallocateCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `stdFuncDestroyDeallocateCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_stdFuncDestroyDeallocate_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isStdFuncDestroyDeallocateAtom real = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded stdFuncDestroyDeallocateCanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncDestroyDeallocateId real.id) id) := by
  unfold isStdFuncDestroyDeallocateAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [stdFuncIdMap1, stdFuncDestroyDeallocateCanonAtom, canonStdFuncDestroyDeallocateId]) hRels

theorem stdFuncValueFuncSwapCanonAtom_nonGot : nonGotRelocs stdFuncValueFuncSwapCanonAtom.relocs = true := by decide

/-- Decidable matcher (`by decide`) checking whether `atom` matches `stdFuncValueFuncSwapCanonAtom`. -/
@[expose] def isStdFuncValueFuncSwapAtom (atom : CodeAtom) : Bool :=
  let idMap := stdFuncIdMap1 canonStdFuncValueFuncSwapId atom.id
  atom.bytes == stdFuncValueFuncSwapCanonAtom.bytes &&
  atom.relocs == stdFuncValueFuncSwapCanonAtom.relocs.map (remapReloc0 idMap id) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Transport `CodeAtomLoaded real pl` onto `stdFuncValueFuncSwapCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_stdFuncValueFuncSwap_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isStdFuncValueFuncSwapAtom real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded stdFuncValueFuncSwapCanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncValueFuncSwapId real.id) id) := by
  unfold isStdFuncValueFuncSwapAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [stdFuncIdMap1, stdFuncValueFuncSwapCanonAtom, canonStdFuncValueFuncSwapId])
    rfl hAlign hBytes hRels stdFuncValueFuncSwapCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `stdFuncValueFuncSwapCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_stdFuncValueFuncSwap_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isStdFuncValueFuncSwapAtom real = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded stdFuncValueFuncSwapCanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncValueFuncSwapId real.id) id) := by
  unfold isStdFuncValueFuncSwapAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [stdFuncIdMap1, stdFuncValueFuncSwapCanonAtom, canonStdFuncValueFuncSwapId]) hRels

theorem stdFuncNestedDtorD2CanonAtom_nonGot : nonGotRelocs stdFuncNestedDtorD2CanonAtom.relocs = true := by decide

/-- Decidable matcher (`by decide`) checking whether `atom` matches `stdFuncNestedDtorD2CanonAtom`. -/
@[expose] def isStdFuncNestedDtorD2Atom (atom : CodeAtom) (vtableSym : String := stdFuncNestedVtableSym) : Bool :=
  let idMap := stdFuncIdMap1 canonStdFuncNestedDtorD2Id atom.id
  atom.bytes == stdFuncNestedDtorD2CanonAtom.bytes &&
  atom.relocs == stdFuncNestedDtorD2CanonAtom.relocs.map (remapReloc0 idMap (stdFuncNestedVtableSymMap vtableSym)) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Transport `CodeAtomLoaded real pl` onto `stdFuncNestedDtorD2CanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_stdFuncNestedDtorD2_match {real : CodeAtom} {pl : LinkPlacement} {vtableSym : String}
    (hMatch : isStdFuncNestedDtorD2Atom real vtableSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded stdFuncNestedDtorD2CanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncNestedDtorD2Id real.id) (stdFuncNestedVtableSymMap vtableSym)) := by
  unfold isStdFuncNestedDtorD2Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [stdFuncIdMap1, stdFuncNestedDtorD2CanonAtom, canonStdFuncNestedDtorD2Id])
    rfl hAlign hBytes hRels stdFuncNestedDtorD2CanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `stdFuncNestedDtorD2CanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_stdFuncNestedDtorD2_match {real : CodeAtom} {pl : LinkPlacement} {vtableSym : String}
    (hMatch : isStdFuncNestedDtorD2Atom real vtableSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded stdFuncNestedDtorD2CanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncNestedDtorD2Id real.id) (stdFuncNestedVtableSymMap vtableSym)) := by
  unfold isStdFuncNestedDtorD2Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [stdFuncIdMap1, stdFuncNestedDtorD2CanonAtom, canonStdFuncNestedDtorD2Id]) hRels

theorem stdFuncNestedDtorD0CanonAtom_nonGot : nonGotRelocs stdFuncNestedDtorD0CanonAtom.relocs = true := by decide

/-- Decidable matcher (`by decide`) checking whether `atom` matches `stdFuncNestedDtorD0CanonAtom`. -/
@[expose] def isStdFuncNestedDtorD0Atom (atom : CodeAtom) (vtableSym : String := stdFuncNestedVtableSym) : Bool :=
  let idMap := stdFuncIdMap1 canonStdFuncNestedDtorD0Id atom.id
  atom.bytes == stdFuncNestedDtorD0CanonAtom.bytes &&
  atom.relocs == stdFuncNestedDtorD0CanonAtom.relocs.map (remapReloc0 idMap (stdFuncNestedVtableSymMap vtableSym)) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Transport `CodeAtomLoaded real pl` onto `stdFuncNestedDtorD0CanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_stdFuncNestedDtorD0_match {real : CodeAtom} {pl : LinkPlacement} {vtableSym : String}
    (hMatch : isStdFuncNestedDtorD0Atom real vtableSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded stdFuncNestedDtorD0CanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncNestedDtorD0Id real.id) (stdFuncNestedVtableSymMap vtableSym)) := by
  unfold isStdFuncNestedDtorD0Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [stdFuncIdMap1, stdFuncNestedDtorD0CanonAtom, canonStdFuncNestedDtorD0Id])
    rfl hAlign hBytes hRels stdFuncNestedDtorD0CanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `stdFuncNestedDtorD0CanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_stdFuncNestedDtorD0_match {real : CodeAtom} {pl : LinkPlacement} {vtableSym : String}
    (hMatch : isStdFuncNestedDtorD0Atom real vtableSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded stdFuncNestedDtorD0CanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncNestedDtorD0Id real.id) (stdFuncNestedVtableSymMap vtableSym)) := by
  unfold isStdFuncNestedDtorD0Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [stdFuncIdMap1, stdFuncNestedDtorD0CanonAtom, canonStdFuncNestedDtorD0Id]) hRels

theorem stdFuncNestedCall2x8CanonAtom_nonGot : nonGotRelocs stdFuncNestedCall2x8CanonAtom.relocs = true := by decide

/-- Decidable matcher (`by decide`) checking whether `atom` matches `stdFuncNestedCall2x8CanonAtom`. -/
@[expose] def isStdFuncNestedCall2x8Atom (atom : CodeAtom) (throwSym : String := stdFuncThrowBadCallSym) : Bool :=
  let idMap := stdFuncIdMap1 canonStdFuncNestedCall2x8Id atom.id
  atom.bytes == stdFuncNestedCall2x8CanonAtom.bytes &&
  atom.relocs == stdFuncNestedCall2x8CanonAtom.relocs.map (remapReloc0 idMap (stdFuncThrowBadCallSymMap throwSym)) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Transport `CodeAtomLoaded real pl` onto `stdFuncNestedCall2x8CanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_stdFuncNestedCall2x8_match {real : CodeAtom} {pl : LinkPlacement} {throwSym : String}
    (hMatch : isStdFuncNestedCall2x8Atom real throwSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded stdFuncNestedCall2x8CanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncNestedCall2x8Id real.id) (stdFuncThrowBadCallSymMap throwSym)) := by
  unfold isStdFuncNestedCall2x8Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [stdFuncIdMap1, stdFuncNestedCall2x8CanonAtom, canonStdFuncNestedCall2x8Id])
    rfl hAlign hBytes hRels stdFuncNestedCall2x8CanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `stdFuncNestedCall2x8CanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_stdFuncNestedCall2x8_match {real : CodeAtom} {pl : LinkPlacement} {throwSym : String}
    (hMatch : isStdFuncNestedCall2x8Atom real throwSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded stdFuncNestedCall2x8CanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncNestedCall2x8Id real.id) (stdFuncThrowBadCallSymMap throwSym)) := by
  unfold isStdFuncNestedCall2x8Atom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [stdFuncIdMap1, stdFuncNestedCall2x8CanonAtom, canonStdFuncNestedCall2x8Id]) hRels

theorem stdFuncAssignHeap96NestedCanonAtom_nonGot : nonGotRelocs stdFuncAssignHeap96NestedCanonAtom.relocs = true := by decide

/-- Decidable matcher (`by decide`) checking whether `atom` matches `stdFuncAssignHeap96NestedCanonAtom`. -/
@[expose] def isStdFuncAssignHeap96NestedAtom (atom : CodeAtom) (vtableSym : String := stdFuncNestedVtableSym) (swapSym : String := stdFuncSwapSym) : Bool :=
  let idMap := stdFuncIdMap1 canonStdFuncAssignHeap96NestedId atom.id
  atom.bytes == stdFuncAssignHeap96NestedCanonAtom.bytes &&
  atom.relocs == stdFuncAssignHeap96NestedCanonAtom.relocs.map (remapReloc0 idMap (stdFuncAssignHeap96NestedSymMap vtableSym swapSym)) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Transport `CodeAtomLoaded real pl` onto `stdFuncAssignHeap96NestedCanonAtom` under `pullPlacement0`. -/
theorem codeAtomLoaded_of_stdFuncAssignHeap96Nested_match {real : CodeAtom} {pl : LinkPlacement} {vtableSym swapSym : String}
    (hMatch : isStdFuncAssignHeap96NestedAtom real vtableSym swapSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded stdFuncAssignHeap96NestedCanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncAssignHeap96NestedId real.id) (stdFuncAssignHeap96NestedSymMap vtableSym swapSym)) := by
  unfold isStdFuncAssignHeap96NestedAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [stdFuncIdMap1, stdFuncAssignHeap96NestedCanonAtom, canonStdFuncAssignHeap96NestedId])
    rfl hAlign hBytes hRels stdFuncAssignHeap96NestedCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `stdFuncAssignHeap96NestedCanonAtom` under `pullPlacement0`. -/
theorem atomVeneersLoaded_of_stdFuncAssignHeap96Nested_match {real : CodeAtom} {pl : LinkPlacement} {vtableSym swapSym : String}
    (hMatch : isStdFuncAssignHeap96NestedAtom real vtableSym swapSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded stdFuncAssignHeap96NestedCanonAtom
        (pullPlacement0 pl (stdFuncIdMap1 canonStdFuncAssignHeap96NestedId real.id) (stdFuncAssignHeap96NestedSymMap vtableSym swapSym)) := by
  unfold isStdFuncAssignHeap96NestedAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [stdFuncIdMap1, stdFuncAssignHeap96NestedCanonAtom, canonStdFuncAssignHeap96NestedId]) hRels

end VerifiedLibraries.Libcxx.StdFunc

end

namespace VerifiedLibraries.Libcxx.StdFunc

/-! ## 4. Self-Match Sanity Checks -/
private example : isStdFuncFnptrCloneInplaceAtom stdFuncFnptrCloneInplaceCanonAtom = true := by decide
private example : isStdFuncDestroyNoopAtom stdFuncDestroyNoopCanonAtom = true := by decide
private example : isStdFuncFnptrDtorD0Atom stdFuncFnptrDtorD0CanonAtom = true := by decide
private example : isStdFuncFnptrCall2x8Atom stdFuncFnptrCall2x8CanonAtom = true := by decide
private example : isStdFuncDestroyDeallocateAtom stdFuncDestroyDeallocateCanonAtom = true := by decide
private example : isStdFuncValueFuncSwapAtom stdFuncValueFuncSwapCanonAtom = true := by decide
private example : isStdFuncNestedDtorD2Atom stdFuncNestedDtorD2CanonAtom = true := by decide
private example : isStdFuncNestedDtorD0Atom stdFuncNestedDtorD0CanonAtom = true := by decide
private example : isStdFuncNestedCall2x8Atom stdFuncNestedCall2x8CanonAtom = true := by decide
private example : isStdFuncAssignHeap96NestedAtom stdFuncAssignHeap96NestedCanonAtom = true := by decide

end VerifiedLibraries.Libcxx.StdFunc
