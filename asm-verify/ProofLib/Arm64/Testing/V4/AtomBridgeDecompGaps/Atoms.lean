/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Object.Types

/-!
# Synthetic AArch64 `CodeAtom` Fixtures for `v4_atom_bridge` Decompiler Regression Tests

Provides five relocatable AArch64 `CodeAtom`s consumed directly by `arm64-decompile --v4-atom-bridge`:
1. `jtExtAtom`: fused 6-instruction `ADRP+ADD+LDRH(uxtw #1)+ADR+ADD(sxth #2)+BR` jump table (`hints.jumpTablesExt`).
2. `jtStrideAtom`: stride jump table `ADR + ADD(lsl #3) + BR` (`hints.jumpTables`, `isStride := true`).
3. `jtTableAtom`: non-stride `.rodata` `LDRB` jump table (`hints.jumpTables`, `isStride := false`).
4. `stackProbeAtom`: `frameSize = 4256 > 4096` prologue with post-indexed `str xzr, [sp], #-0x90`.
5. `selfRecAtom`: 4-argument recursive function with unrelocated self-recursive `bl -0x0c` (`-> 0x0`).
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.Atoms

open AtomSep.ObjLink

@[expose] def jtTblAtomId : AtomId := ⟨"ab_gaps", 0⟩
@[expose] def jtByteTblAtomId : AtomId := ⟨"ab_gaps", 1⟩
@[expose] def jtExtAtomId : AtomId := ⟨"ab_gaps", 2⟩
@[expose] def jtStrideAtomId : AtomId := ⟨"ab_gaps", 3⟩
@[expose] def jtTableAtomId : AtomId := ⟨"ab_gaps", 4⟩
@[expose] def stackProbeAtomId : AtomId := ⟨"ab_gaps", 5⟩
@[expose] def selfRecAtomId : AtomId := ⟨"ab_gaps", 6⟩
@[expose] def jtSignedTblAtomId : AtomId := ⟨"ab_gaps", 7⟩
@[expose] def jtLlvmAtomId : AtomId := ⟨"ab_gaps", 8⟩
@[expose] def jtLdrshAtomId : AtomId := ⟨"ab_gaps", 9⟩

/-- 16-bit relative offset jump table `[0#16, 2#16, 4#16]` for `jtExtAtom`. -/
@[expose] def jtTblAtom : ObjDataAtom := {
  id := jtTblAtomId
  debugName := ".rodata.jtTbl"
  kind := .rodata
  align := 2
  size := 6
  bytes := [0x00#8, 0x00#8, 0x02#8, 0x00#8, 0x04#8, 0x00#8]
  relocs := []
}

/-- 8-bit non-uniform offset jump table `[0, 3, 5]` for `jtTableAtom`. -/
@[expose] def jtByteTblAtom : ObjDataAtom := {
  id := jtByteTblAtomId
  debugName := ".rodata.jtByteTbl"
  kind := .rodata
  align := 1
  size := 3
  bytes := [0x00#8, 0x03#8, 0x05#8]
  relocs := []
}

/-- Fused 6-instruction `ADRP+ADD+LDRH(uxtw #1)+ADR+ADD(sxth #2)+BR` jump table atom. -/
@[expose] def jtExtAtom : CodeAtom := {
  id := jtExtAtomId,
  align := 4,
  bytes := [
    0x1f#8, 0x08#8, 0x00#8, 0xf1#8,
    0xa8#8, 0x01#8, 0x00#8, 0x54#8,
    0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0x29#8, 0x01#8, 0x00#8, 0x91#8,
    0x2a#8, 0x59#8, 0x60#8, 0x78#8,
    0x6b#8, 0x00#8, 0x00#8, 0x10#8,
    0x6c#8, 0xa9#8, 0x2a#8, 0x8b#8,
    0x80#8, 0x01#8, 0x1f#8, 0xd6#8,
    0x40#8, 0x01#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x80#8, 0x02#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0xc0#8, 0x03#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x00#8, 0x00#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
    { offset := 0x08, kind := .adrpHi21, target := .atom jtTblAtomId 0, addend := 0 },
    { offset := 0x0c, kind := .addLo12, target := .atom jtTblAtomId 0, addend := 0 }
  ]
}

/-- Stride jump table atom (`ADR + ADD(lsl #3) + BR`). -/
@[expose] def jtStrideAtom : CodeAtom := {
  id := jtStrideAtomId,
  align := 4,
  bytes := [
    0x1f#8, 0x08#8, 0x00#8, 0xf1#8,
    0x48#8, 0x01#8, 0x00#8, 0x54#8,
    0x69#8, 0x00#8, 0x00#8, 0x10#8,
    0x29#8, 0x0d#8, 0x00#8, 0x8b#8,
    0x20#8, 0x01#8, 0x1f#8, 0xd6#8,
    0x40#8, 0x01#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x80#8, 0x02#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0xc0#8, 0x03#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x00#8, 0x00#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := []
}

/-- Non-stride `.rodata` `LDRB` jump table atom (`hints.jumpTables`, `isStride := false`). -/
@[expose] def jtTableAtom : CodeAtom := {
  id := jtTableAtomId,
  align := 4,
  bytes := [
    0x1f#8, 0x08#8, 0x00#8, 0xf1#8,
    0xc8#8, 0x01#8, 0x00#8, 0x54#8,
    0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0x29#8, 0x01#8, 0x00#8, 0x91#8,
    0x2a#8, 0x69#8, 0x60#8, 0x38#8,
    0x6b#8, 0x00#8, 0x00#8, 0x10#8,
    0x6c#8, 0x49#8, 0x2a#8, 0x8b#8,
    0x80#8, 0x01#8, 0x1f#8, 0xd6#8,
    0x40#8, 0x01#8, 0x80#8, 0xd2#8,
    0x1f#8, 0x20#8, 0x03#8, 0xd5#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x80#8, 0x02#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0xc0#8, 0x03#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x00#8, 0x00#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
    { offset := 0x08, kind := .adrpHi21, target := .atom jtByteTblAtomId 0, addend := 0 },
    { offset := 0x0c, kind := .addLo12, target := .atom jtByteTblAtomId 0, addend := 0 }
  ]
}

/-- Large-frame (`4256`B > `4096`B) atom with post-indexed inline stack probe `str xzr, [sp], #-0x90`. -/
@[expose] def stackProbeAtom : CodeAtom := {
  id := stackProbeAtomId,
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8,
    0xff#8, 0x07#8, 0x40#8, 0xd1#8,
    0xff#8, 0x07#8, 0x17#8, 0xf8#8,
    0xe0#8, 0x03#8, 0x00#8, 0xf9#8,
    0xe0#8, 0x03#8, 0x40#8, 0xf9#8,
    0xff#8, 0x07#8, 0x40#8, 0x91#8,
    0xff#8, 0x43#8, 0x02#8, 0x91#8,
    0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := []
}

/-- 4-argument recursive atom with unrelocated self-recursive `bl -0x0c` (`-> 0x0`). -/
@[expose] def selfRecAtom : CodeAtom := {
  id := selfRecAtomId,
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8,
    0xa0#8, 0x00#8, 0x00#8, 0xb4#8,
    0x00#8, 0x04#8, 0x00#8, 0xd1#8,
    0xfd#8, 0xff#8, 0xff#8, 0x97#8,
    0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x20#8, 0x00#8, 0x02#8, 0x8b#8,
    0x00#8, 0x00#8, 0x03#8, 0x8b#8,
    0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := []
}

/-- 16-bit signed relative offset jump table `[0xfffe#16 (-2), 0#16, 2#16]` for `jtLdrshAtom`. -/
@[expose] def jtSignedTblAtom : ObjDataAtom := {
  id := jtSignedTblAtomId
  debugName := ".rodata.jtSignedTbl"
  kind := .rodata
  align := 2
  size := 6
  bytes := [0xfe#8, 0xff#8, 0x00#8, 0x00#8, 0x02#8, 0x00#8]
  relocs := []
}

/-- LLVM-style unsigned 6-instruction `ADRP+ADD+ADR+LDRH(lsl #1)+ADD(lsl #2)+BR` jump table atom. -/
@[expose] def jtLlvmAtom : CodeAtom := {
  id := jtLlvmAtomId,
  align := 4,
  bytes := [
    0x1f#8, 0x08#8, 0x00#8, 0xf1#8,
    0xa8#8, 0x01#8, 0x00#8, 0x54#8,
    0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0x29#8, 0x01#8, 0x00#8, 0x91#8,
    0x8b#8, 0x00#8, 0x00#8, 0x10#8,
    0x2a#8, 0x79#8, 0x60#8, 0x78#8,
    0x6b#8, 0x09#8, 0x0a#8, 0x8b#8,
    0x60#8, 0x01#8, 0x1f#8, 0xd6#8,
    0x40#8, 0x01#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x80#8, 0x02#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0xc0#8, 0x03#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x00#8, 0x00#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
    { offset := 0x08, kind := .adrpHi21, target := .atom jtTblAtomId 0, addend := 0 },
    { offset := 0x0c, kind := .addLo12, target := .atom jtTblAtomId 0, addend := 0 }
  ]
}

/-- Signed 6-instruction `ADRP+ADD+ADR+LDRSH(x10, lsl #1)+ADD(lsl #2)+BR` jump table atom with a
    backward negative arm (`0xfffe = -2 -> -8` bytes from anchor `+0x28`). -/
@[expose] def jtLdrshAtom : CodeAtom := {
  id := jtLdrshAtomId,
  align := 4,
  bytes := [
    0x1f#8, 0x08#8, 0x00#8, 0xf1#8,
    0xa8#8, 0x01#8, 0x00#8, 0x54#8,
    0x09#8, 0x00#8, 0x00#8, 0x90#8,
    0x29#8, 0x01#8, 0x00#8, 0x91#8,
    0xcb#8, 0x00#8, 0x00#8, 0x10#8,
    0x2a#8, 0x79#8, 0xa0#8, 0x78#8,
    0x6b#8, 0x09#8, 0x0a#8, 0x8b#8,
    0x60#8, 0x01#8, 0x1f#8, 0xd6#8,
    0x40#8, 0x01#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x80#8, 0x02#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0xc0#8, 0x03#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x00#8, 0x00#8, 0x80#8, 0xd2#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
    { offset := 0x08, kind := .adrpHi21, target := .atom jtSignedTblAtomId 0, addend := 0 },
    { offset := 0x0c, kind := .addLo12, target := .atom jtSignedTblAtomId 0, addend := 0 }
  ]
}

end ProofLib.Arm64.Testing.V4.AtomBridgeDecompGaps.Atoms
