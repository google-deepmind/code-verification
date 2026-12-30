/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Object.Types

/-!
# Canonical Zig 0.17.1 Musl 1.2.5 `atexit` & `__stdio_exit` Atoms
(`VerifiedLibraries.Musl.Proofs.StdioExit.ZigAtoms`)

Canonical AArch64 `CodeAtom` templates for Zig 0.17.1-compiled musl 1.2.5 exit-path objects
(`-target aarch64-linux-musl -mcpu=generic`), usable with `matchesCodeAtomTemplate` /
`matchesNoRelocAtom` regardless of caller `AtomId` numbering or stronger alignment:
- `zigOflLockCanon` (`9` insns, `ofl.o`)
- `zigCloseFileCanon` (`30` insns, `__stdio_exit.o`)
- `zigStdioExitCanon` (`24` insns, `__stdio_exit.o`)
- `zigCallCanon` (`1` insn, `atexit.o`)
- `zigAtexitCanon` (`4` insns, `atexit.o`)
- `zigCxaAtexitCanon` (`43` insns, `atexit.o`)
- `zigFuncsOnExitCanon` (`44` insns, `atexit.o`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.StdioExit

open AtomSep.ObjLink

public section

/-! ## 1. Canonical `AtomId`s -/

@[expose] def zigOflLockAtomId : AtomId := ⟨"ofl", 1⟩
@[expose] def zigOflLockVarAtomId : AtomId := ⟨"ofl", 3⟩
@[expose] def zigOflHeadAtomId : AtomId := ⟨"ofl", 5⟩

@[expose] def zigStdioExitAtomId : AtomId := ⟨"__stdio_exit", 1⟩
@[expose] def zigCloseFileAtomId : AtomId := ⟨"__stdio_exit", 2⟩

@[expose] def zigFuncsOnExitAtomId : AtomId := ⟨"atexit", 1⟩
@[expose] def zigCxaAtexitAtomId : AtomId := ⟨"atexit", 3⟩
@[expose] def zigAtexitAtomId : AtomId := ⟨"atexit", 4⟩
@[expose] def zigCallAtomId : AtomId := ⟨"atexit", 5⟩
@[expose] def zigAtexitLockAtomId : AtomId := ⟨"atexit", 6⟩
@[expose] def zigAtexitHeadAtomId : AtomId := ⟨"atexit", 8⟩
@[expose] def zigAtexitSlotAtomId : AtomId := ⟨"atexit", 9⟩
@[expose] def zigAtexitBuiltinAtomId : AtomId := ⟨"atexit", 10⟩

/-! ## 2. Canonical `CodeAtom` Templates (`*CanonAtom` + `*Canon` aliases) -/

/-- Canonical Zig 0.17.1 musl 1.2.5 `__ofl_lock` (`36` B, `9` insns). -/
@[expose] def zigOflLockCanonAtom : CodeAtom :=
  { id := zigOflLockAtomId
    debugName := ".text.__ofl_lock"
    align := 4
    bytes := [
      0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8,
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
    ]
    relocs := [
      { offset := 0x8, kind := .adrpHi21, target := .atom zigOflLockVarAtomId 0, addend := 0 },
      { offset := 0xc, kind := .addLo12, target := .atom zigOflLockVarAtomId 0, addend := 0 },
      { offset := 0x10, kind := .call26, target := .sym "__lock" false, addend := 0 },
      { offset := 0x14, kind := .adrpHi21, target := .atom zigOflHeadAtomId 0, addend := 0 },
      { offset := 0x18, kind := .addLo12, target := .atom zigOflHeadAtomId 0, addend := 0 }
    ] }

abbrev zigOflLockCanon : CodeAtom := zigOflLockCanonAtom

/-- Canonical Zig 0.17.1 musl 1.2.5 `close_file` (`120` B, `30` insns). -/
@[expose] def zigCloseFileCanonAtom : CodeAtom :=
  { id := zigCloseFileAtomId
    debugName := ".text.close_file"
    align := 4
    bytes := [
      0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf3#8, 0x0b#8, 0x00#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x00#8, 0x03#8, 0x00#8, 0xb4#8,
      0x08#8, 0x8c#8, 0x40#8, 0xb9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x68#8, 0x00#8, 0xf8#8, 0x37#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x68#8, 0x16#8, 0x40#8, 0xf9#8, 0x69#8, 0x1e#8, 0x40#8, 0xf9#8, 0x1f#8, 0x01#8, 0x09#8, 0xeb#8,
      0xc0#8, 0x00#8, 0x00#8, 0x54#8, 0x68#8, 0x26#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe1#8, 0x03#8, 0x1f#8, 0xaa#8,
      0xe2#8, 0x03#8, 0x1f#8, 0xaa#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0x68#8, 0xa6#8, 0x40#8, 0xa9#8, 0x01#8, 0x01#8, 0x09#8, 0xeb#8,
      0xe0#8, 0x00#8, 0x00#8, 0x54#8, 0x63#8, 0x2a#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
      0xf3#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0x60#8, 0x00#8, 0x1f#8, 0xd6#8, 0xf3#8, 0x0b#8, 0x40#8, 0xf9#8,
      0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
    ]
    relocs := [
      { offset := 0x20, kind := .call26, target := .sym "__lockfile" false, addend := 0 }
    ] }

abbrev zigCloseFileCanon : CodeAtom := zigCloseFileCanonAtom

/-- Canonical Zig 0.17.1 musl 1.2.5 `__stdio_exit` / `__stdio_exit_needed` (`96` B, `24` insns). -/
@[expose] def zigStdioExitCanonAtom : CodeAtom :=
  { id := zigStdioExitAtomId
    debugName := ".text.__stdio_exit"
    align := 4
    bytes := [
      0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf3#8, 0x0b#8, 0x00#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x13#8, 0x00#8, 0x40#8, 0xf9#8, 0xb3#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x73#8, 0x3a#8, 0x40#8, 0xf9#8, 0xb3#8, 0xff#8, 0xff#8, 0xb5#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8,
      0x00#8, 0x01#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8,
      0x00#8, 0x01#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8,
      0x00#8, 0x01#8, 0x40#8, 0xf9#8, 0xf3#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8
    ]
    relocs := [
      { offset := 0xc, kind := .call26, target := .sym "__ofl_lock" false, addend := 0 },
      { offset := 0x1c, kind := .call26, target := .atom zigCloseFileAtomId 0, addend := 0 },
      { offset := 0x28, kind := .adrpHi21, target := .sym "__stdin_used" true, addend := 0 },
      { offset := 0x2c, kind := .addLo12, target := .sym "__stdin_used" true, addend := 0 },
      { offset := 0x34, kind := .call26, target := .atom zigCloseFileAtomId 0, addend := 0 },
      { offset := 0x38, kind := .adrpHi21, target := .sym "__stdout_used" true, addend := 0 },
      { offset := 0x3c, kind := .addLo12, target := .sym "__stdout_used" true, addend := 0 },
      { offset := 0x44, kind := .call26, target := .atom zigCloseFileAtomId 0, addend := 0 },
      { offset := 0x48, kind := .adrpHi21, target := .sym "__stderr_used" true, addend := 0 },
      { offset := 0x4c, kind := .addLo12, target := .sym "__stderr_used" true, addend := 0 },
      { offset := 0x5c, kind := .jump26, target := .atom zigCloseFileAtomId 0, addend := 0 }
    ] }

abbrev zigStdioExitCanon : CodeAtom := zigStdioExitCanonAtom

/-- Canonical Zig 0.17.1 musl 1.2.5 `atexit.o` `call` thunk (`4` B, `1` insn: `br x0`). -/
@[expose] def zigCallCanonAtom : CodeAtom :=
  { id := zigCallAtomId
    debugName := ".text.call"
    align := 4
    bytes := [0x00#8, 0x00#8, 0x1f#8, 0xd6#8]
    relocs := [] }

abbrev zigCallCanon : CodeAtom := zigCallCanonAtom

/-- Canonical Zig 0.17.1 musl 1.2.5 `atexit` (`16` B, `4` insns). -/
@[expose] def zigAtexitCanonAtom : CodeAtom :=
  { id := zigAtexitAtomId
    debugName := ".text.atexit"
    align := 4
    bytes := [
      0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8
    ]
    relocs := [
      { offset := 0x4, kind := .adrpHi21, target := .atom zigCallAtomId 0, addend := 0 },
      { offset := 0x8, kind := .addLo12, target := .atom zigCallAtomId 0, addend := 0 },
      { offset := 0xc, kind := .jump26, target := .sym "__cxa_atexit" false, addend := 0 }
    ] }

abbrev zigAtexitCanon : CodeAtom := zigAtexitCanonAtom

/-- Canonical Zig 0.17.1 musl 1.2.5 `__cxa_atexit` (`172` B, `43` insns). -/
@[expose] def zigCxaAtexitCanonAtom : CodeAtom :=
  { id := zigCxaAtexitAtomId
    debugName := ".text.__cxa_atexit"
    align := 4
    bytes := [
      0xfd#8, 0x7b#8, 0xbd#8, 0xa9#8, 0xf6#8, 0x57#8, 0x01#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
      0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x15#8, 0x00#8, 0x00#8, 0x90#8, 0xa0#8, 0x02#8, 0x40#8, 0xf9#8, 0x80#8, 0x00#8, 0x00#8, 0xb5#8,
      0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0xa0#8, 0x02#8, 0x00#8, 0xf9#8, 0x16#8, 0x00#8, 0x00#8, 0x90#8,
      0xc8#8, 0x02#8, 0x40#8, 0xb9#8, 0x1f#8, 0x81#8, 0x00#8, 0x71#8, 0x21#8, 0x01#8, 0x00#8, 0x54#8, 0x00#8, 0x41#8, 0x80#8, 0x52#8,
      0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x60#8, 0x02#8, 0x00#8, 0xb4#8, 0xa9#8, 0x02#8, 0x40#8, 0xf9#8,
      0xe8#8, 0x03#8, 0x1f#8, 0x2a#8, 0x09#8, 0x00#8, 0x00#8, 0xf9#8, 0xa0#8, 0x02#8, 0x00#8, 0xf9#8, 0x09#8, 0xcc#8, 0x28#8, 0x8b#8,
      0xf5#8, 0x03#8, 0x1f#8, 0x2a#8, 0x08#8, 0x05#8, 0x00#8, 0x11#8, 0xc8#8, 0x02#8, 0x00#8, 0xb9#8, 0x34#8, 0x05#8, 0x00#8, 0xf9#8,
      0x33#8, 0x85#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xe0#8, 0x03#8, 0x15#8, 0x2a#8, 0xf4#8, 0x4f#8, 0x42#8, 0xa9#8, 0xf6#8, 0x57#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc3#8, 0xa8#8,
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x15#8, 0x00#8, 0x80#8, 0x12#8, 0xf7#8, 0xff#8, 0xff#8, 0x17#8
    ]
    relocs := [
      { offset := 0x14, kind := .adrpHi21, target := .atom zigAtexitLockAtomId 0, addend := 0 },
      { offset := 0x18, kind := .addLo12, target := .atom zigAtexitLockAtomId 0, addend := 0 },
      { offset := 0x20, kind := .call26, target := .sym "__lock" false, addend := 0 },
      { offset := 0x24, kind := .adrpHi21, target := .atom zigAtexitHeadAtomId 0, addend := 0 },
      { offset := 0x28, kind := .ldst64Lo12, target := .atom zigAtexitHeadAtomId 0, addend := 0 },
      { offset := 0x30, kind := .adrpHi21, target := .atom zigAtexitBuiltinAtomId 0, addend := 0 },
      { offset := 0x34, kind := .addLo12, target := .atom zigAtexitBuiltinAtomId 0, addend := 0 },
      { offset := 0x38, kind := .ldst64Lo12, target := .atom zigAtexitHeadAtomId 0, addend := 0 },
      { offset := 0x3c, kind := .adrpHi21, target := .atom zigAtexitSlotAtomId 0, addend := 0 },
      { offset := 0x40, kind := .ldst32Lo12, target := .atom zigAtexitSlotAtomId 0, addend := 0 },
      { offset := 0x54, kind := .call26, target := .sym "calloc" false, addend := 0 },
      { offset := 0x5c, kind := .ldst64Lo12, target := .atom zigAtexitHeadAtomId 0, addend := 0 },
      { offset := 0x68, kind := .ldst64Lo12, target := .atom zigAtexitHeadAtomId 0, addend := 0 },
      { offset := 0x78, kind := .ldst32Lo12, target := .atom zigAtexitSlotAtomId 0, addend := 0 },
      { offset := 0x84, kind := .adrpHi21, target := .atom zigAtexitLockAtomId 0, addend := 0 },
      { offset := 0x88, kind := .addLo12, target := .atom zigAtexitLockAtomId 0, addend := 0 },
      { offset := 0x8c, kind := .call26, target := .sym "__unlock" false, addend := 0 }
    ] }

abbrev zigCxaAtexitCanon : CodeAtom := zigCxaAtexitCanonAtom

/-- Canonical Zig 0.17.1 musl 1.2.5 `__funcs_on_exit` (`176` B, `44` insns). -/
@[expose] def zigFuncsOnExitCanonAtom : CodeAtom :=
  { id := zigFuncsOnExitAtomId
    debugName := ".text.__funcs_on_exit"
    align := 4
    bytes := [
      0xfd#8, 0x7b#8, 0xbc#8, 0xa9#8, 0xf7#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf6#8, 0x57#8, 0x02#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8,
      0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x15#8, 0x00#8, 0x00#8, 0x90#8, 0xa8#8, 0x02#8, 0x40#8, 0xf9#8, 0xa8#8, 0x03#8, 0x00#8, 0xb4#8, 0x16#8, 0x00#8, 0x00#8, 0x90#8,
      0x13#8, 0x00#8, 0x00#8, 0x90#8, 0x73#8, 0x02#8, 0x00#8, 0x91#8, 0xc9#8, 0x02#8, 0x40#8, 0xb9#8, 0x29#8, 0x05#8, 0x00#8, 0x71#8,
      0xc9#8, 0x02#8, 0x00#8, 0xb9#8, 0x2b#8, 0x02#8, 0x00#8, 0x54#8, 0xa8#8, 0x02#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8,
      0x08#8, 0x4d#8, 0x29#8, 0x8b#8, 0x17#8, 0x05#8, 0x40#8, 0xf9#8, 0x14#8, 0x85#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xe0#8, 0x02#8, 0x3f#8, 0xd6#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xc8#8, 0x02#8, 0x40#8, 0xb9#8, 0x09#8, 0x05#8, 0x00#8, 0x51#8, 0x1f#8, 0x01#8, 0x00#8, 0x71#8, 0xc9#8, 0x02#8, 0x00#8, 0xb9#8,
      0x4c#8, 0xfe#8, 0xff#8, 0x54#8, 0xa8#8, 0x02#8, 0x40#8, 0xf9#8, 0x08#8, 0x01#8, 0x40#8, 0xf9#8, 0x09#8, 0x04#8, 0x80#8, 0x52#8,
      0xc9#8, 0x02#8, 0x00#8, 0xb9#8, 0xa8#8, 0x02#8, 0x00#8, 0xf9#8, 0x28#8, 0xfd#8, 0xff#8, 0xb5#8, 0xf4#8, 0x4f#8, 0x43#8, 0xa9#8,
      0xf7#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc4#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
    ]
    relocs := [
      { offset := 0x14, kind := .adrpHi21, target := .atom zigAtexitLockAtomId 0, addend := 0 },
      { offset := 0x18, kind := .addLo12, target := .atom zigAtexitLockAtomId 0, addend := 0 },
      { offset := 0x1c, kind := .call26, target := .sym "__lock" false, addend := 0 },
      { offset := 0x20, kind := .adrpHi21, target := .atom zigAtexitHeadAtomId 0, addend := 0 },
      { offset := 0x24, kind := .ldst64Lo12, target := .atom zigAtexitHeadAtomId 0, addend := 0 },
      { offset := 0x2c, kind := .adrpHi21, target := .atom zigAtexitSlotAtomId 0, addend := 0 },
      { offset := 0x30, kind := .adrpHi21, target := .atom zigAtexitLockAtomId 0, addend := 0 },
      { offset := 0x34, kind := .addLo12, target := .atom zigAtexitLockAtomId 0, addend := 0 },
      { offset := 0x38, kind := .ldst32Lo12, target := .atom zigAtexitSlotAtomId 0, addend := 0 },
      { offset := 0x40, kind := .ldst32Lo12, target := .atom zigAtexitSlotAtomId 0, addend := 0 },
      { offset := 0x48, kind := .ldst64Lo12, target := .atom zigAtexitHeadAtomId 0, addend := 0 },
      { offset := 0x5c, kind := .call26, target := .sym "__unlock" false, addend := 0 },
      { offset := 0x6c, kind := .call26, target := .sym "__lock" false, addend := 0 },
      { offset := 0x70, kind := .ldst32Lo12, target := .atom zigAtexitSlotAtomId 0, addend := 0 },
      { offset := 0x7c, kind := .ldst32Lo12, target := .atom zigAtexitSlotAtomId 0, addend := 0 },
      { offset := 0x84, kind := .ldst64Lo12, target := .atom zigAtexitHeadAtomId 0, addend := 0 },
      { offset := 0x90, kind := .ldst32Lo12, target := .atom zigAtexitSlotAtomId 0, addend := 0 },
      { offset := 0x94, kind := .ldst64Lo12, target := .atom zigAtexitHeadAtomId 0, addend := 0 }
    ] }

abbrev zigFuncsOnExitCanon : CodeAtom := zigFuncsOnExitCanonAtom

end

end VerifiedLibraries.Musl.StdioExit
