/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Object.Types

/-!
# Canonical GCC Musl 1.2.5 `atexit`, `__stdio_exit`, & `__do_fini` Atoms
(`VerifiedLibraries.Musl.Proofs.StdioExit.GccAtoms`)

Canonical AArch64 `CodeAtom` templates for GCC-compiled musl 1.2.5 exit-path objects and
`crtbegin.o` `__do_fini`, usable with `matchesCodeAtomTemplate` / `matchesNoRelocAtom` regardless
of caller `AtomId` numbering or stronger alignment:
- `gccCallCanon` (`2` insns, `atexit.o`)
- `gccAtexitCanon` (`5` insns, `atexit.o`)
- `gccCxaAtexitCanon` (`50` insns, `atexit.o`)
- `gccFuncsOnExitCanon` (`39` insns, `atexit.o`)
- `gccOflLockCanon` (`9` insns, `ofl.o`)
- `gccCloseFileCanon` (`33` insns, `__stdio_exit.o`)
- `gccStdioExitCanon` (`21` insns, `__stdio_exit.o`)
- `gccDoFiniCanon` (`29` insns, `crtbegin.o`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.StdioExit

open AtomSep.ObjLink

public section

/-! ## 1. Canonical `AtomId`s -/

@[expose] def gccCallAtomId : AtomId := ⟨"atexit", 3⟩
@[expose] def gccFuncsOnExitAtomId : AtomId := ⟨"atexit", 4⟩
@[expose] def gccCxaAtexitAtomId : AtomId := ⟨"atexit", 6⟩
@[expose] def gccAtexitAtomId : AtomId := ⟨"atexit", 7⟩
@[expose] def gccAtexitBuiltinAtomId : AtomId := ⟨"atexit", 8⟩
@[expose] def gccAtexitHeadAtomId : AtomId := ⟨"atexit", 9⟩
@[expose] def gccAtexitLockAtomId : AtomId := ⟨"atexit", 10⟩
@[expose] def gccAtexitSlotAtomId : AtomId := ⟨"atexit", 11⟩

@[expose] def gccOflLockAtomId : AtomId := ⟨"ofl", 3⟩
@[expose] def gccOflHeadAtomId : AtomId := ⟨"ofl", 5⟩
@[expose] def gccOflLockVarAtomId : AtomId := ⟨"ofl", 6⟩

@[expose] def gccCloseFileAtomId : AtomId := ⟨"__stdio_exit", 3⟩
@[expose] def gccStdioExitAtomId : AtomId := ⟨"__stdio_exit", 4⟩

@[expose] def gccDoFiniAtomId : AtomId := ⟨"crtbegin", 3⟩
@[expose] def gccFinalizedAtomId : AtomId := ⟨"crtbegin", 5⟩
@[expose] def gccDsoHandleAtomId : AtomId := ⟨"crtbegin", 8⟩

/-! ## 2. Canonical `CodeAtom` Templates (`*CanonAtom` + `*Canon` aliases) -/

/-- Canonical GCC musl 1.2.5 `atexit.o` `call` thunk (`8` B, `2` insns: `mov x16, x0; br x16`). -/
@[expose] def gccCallCanonAtom : CodeAtom :=
  { id := gccCallAtomId
    debugName := ".text.call"
    align := 4
    bytes := [0xf0#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x02#8, 0x1f#8, 0xd6#8]
    relocs := [] }

abbrev gccCallCanon : CodeAtom := gccCallCanonAtom

/-- Canonical GCC musl 1.2.5 `atexit` (`20` B, `5` insns). -/
@[expose] def gccAtexitCanonAtom : CodeAtom :=
  { id := gccAtexitAtomId
    debugName := ".text.atexit"
    align := 4
    bytes := [
      0x02#8, 0x00#8, 0x00#8, 0x90#8, 0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0x40#8, 0x00#8, 0x00#8, 0x91#8, 0x02#8, 0x00#8, 0x80#8, 0xd2#8,
      0x00#8, 0x00#8, 0x00#8, 0x14#8
    ]
    relocs := [
      { offset := 0x0, kind := .adrpHi21, target := .atom gccCallAtomId 0, addend := 0 },
      { offset := 0x8, kind := .addLo12, target := .atom gccCallAtomId 0, addend := 0 },
      { offset := 0x10, kind := .jump26, target := .sym "__cxa_atexit" false, addend := 0 }
    ] }

abbrev gccAtexitCanon : CodeAtom := gccAtexitCanonAtom

/-- Canonical GCC musl 1.2.5 `__cxa_atexit` (`200` B, `50` insns). -/
@[expose] def gccCxaAtexitCanonAtom : CodeAtom :=
  { id := gccCxaAtexitAtomId
    debugName := ".text.__cxa_atexit"
    align := 4
    bytes := [
      0xfd#8, 0x7b#8, 0xbc#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf3#8, 0x53#8, 0x01#8, 0xa9#8, 0x13#8, 0x00#8, 0x00#8, 0x90#8,
      0x14#8, 0x00#8, 0x00#8, 0x90#8, 0xf5#8, 0x5b#8, 0x02#8, 0xa9#8, 0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0x80#8, 0x02#8, 0x00#8, 0x91#8,
      0xf7#8, 0x1b#8, 0x00#8, 0xf9#8, 0xf7#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x62#8, 0x02#8, 0x40#8, 0xf9#8,
      0x62#8, 0x02#8, 0x00#8, 0xb4#8, 0x15#8, 0x00#8, 0x00#8, 0x90#8, 0xa2#8, 0x02#8, 0x40#8, 0xb9#8, 0x5f#8, 0x80#8, 0x00#8, 0x71#8,
      0x60#8, 0x02#8, 0x00#8, 0x54#8, 0x63#8, 0x02#8, 0x40#8, 0xf9#8, 0x40#8, 0x04#8, 0x00#8, 0x11#8, 0x62#8, 0xcc#8, 0x22#8, 0x8b#8,
      0xa0#8, 0x02#8, 0x00#8, 0xb9#8, 0x80#8, 0x02#8, 0x00#8, 0x91#8, 0x56#8, 0x04#8, 0x00#8, 0xf9#8, 0x57#8, 0x84#8, 0x00#8, 0xf9#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x80#8, 0x52#8, 0xf3#8, 0x53#8, 0x41#8, 0xa9#8, 0xf5#8, 0x5b#8, 0x42#8, 0xa9#8,
      0xf7#8, 0x1b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc4#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8,
      0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x60#8, 0x02#8, 0x00#8, 0xf9#8, 0xeb#8, 0xff#8, 0xff#8, 0x17#8, 0x21#8, 0x00#8, 0x80#8, 0xd2#8,
      0x00#8, 0x41#8, 0x80#8, 0xd2#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe3#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x00#8, 0x00#8, 0xb4#8,
      0x61#8, 0x02#8, 0x40#8, 0xf9#8, 0x20#8, 0x00#8, 0x80#8, 0x52#8, 0x63#8, 0x02#8, 0x00#8, 0xf9#8, 0x02#8, 0x00#8, 0x80#8, 0x52#8,
      0x61#8, 0x00#8, 0x00#8, 0xf9#8, 0xe6#8, 0xff#8, 0xff#8, 0x17#8, 0x80#8, 0x02#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x00#8, 0x00#8, 0x80#8, 0x12#8, 0xe9#8, 0xff#8, 0xff#8, 0x17#8
    ]
    relocs := [
      { offset := 0xc, kind := .adrpHi21, target := .atom gccAtexitHeadAtomId 0, addend := 0 },
      { offset := 0x10, kind := .adrpHi21, target := .atom gccAtexitLockAtomId 0, addend := 0 },
      { offset := 0x1c, kind := .addLo12, target := .atom gccAtexitLockAtomId 0, addend := 0 },
      { offset := 0x28, kind := .call26, target := .sym "__lock" false, addend := 0 },
      { offset := 0x2c, kind := .ldst64Lo12, target := .atom gccAtexitHeadAtomId 0, addend := 0 },
      { offset := 0x34, kind := .adrpHi21, target := .atom gccAtexitSlotAtomId 0, addend := 0 },
      { offset := 0x38, kind := .ldst32Lo12, target := .atom gccAtexitSlotAtomId 0, addend := 0 },
      { offset := 0x44, kind := .ldst64Lo12, target := .atom gccAtexitHeadAtomId 0, addend := 0 },
      { offset := 0x50, kind := .ldst32Lo12, target := .atom gccAtexitSlotAtomId 0, addend := 0 },
      { offset := 0x54, kind := .addLo12, target := .atom gccAtexitLockAtomId 0, addend := 0 },
      { offset := 0x60, kind := .call26, target := .sym "__unlock" false, addend := 0 },
      { offset := 0x7c, kind := .adrpHi21, target := .atom gccAtexitBuiltinAtomId 0, addend := 0 },
      { offset := 0x80, kind := .addLo12, target := .atom gccAtexitBuiltinAtomId 0, addend := 0 },
      { offset := 0x84, kind := .ldst64Lo12, target := .atom gccAtexitHeadAtomId 0, addend := 0 },
      { offset := 0x94, kind := .call26, target := .sym "__libc_calloc" false, addend := 0 },
      { offset := 0xa0, kind := .ldst64Lo12, target := .atom gccAtexitHeadAtomId 0, addend := 0 },
      { offset := 0xa8, kind := .ldst64Lo12, target := .atom gccAtexitHeadAtomId 0, addend := 0 },
      { offset := 0xb8, kind := .addLo12, target := .atom gccAtexitLockAtomId 0, addend := 0 },
      { offset := 0xbc, kind := .call26, target := .sym "__unlock" false, addend := 0 }
    ] }

abbrev gccCxaAtexitCanon : CodeAtom := gccCxaAtexitCanonAtom

/-- Canonical GCC musl 1.2.5 `__funcs_on_exit` (`156` B, `39` insns). -/
@[expose] def gccFuncsOnExitCanonAtom : CodeAtom :=
  { id := gccFuncsOnExitAtomId
    debugName := ".text.__funcs_on_exit"
    align := 4
    bytes := [
      0xfd#8, 0x7b#8, 0xbc#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf3#8, 0x53#8, 0x01#8, 0xa9#8, 0x14#8, 0x00#8, 0x00#8, 0x90#8,
      0x94#8, 0x02#8, 0x00#8, 0x91#8, 0xf5#8, 0x5b#8, 0x02#8, 0xa9#8, 0x16#8, 0x00#8, 0x00#8, 0x90#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
      0xf7#8, 0x63#8, 0x03#8, 0xa9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x13#8, 0x00#8, 0x00#8, 0x90#8, 0xc2#8, 0x02#8, 0x40#8, 0xf9#8,
      0x73#8, 0x02#8, 0x00#8, 0x91#8, 0x17#8, 0x04#8, 0x80#8, 0x52#8, 0x13#8, 0x00#8, 0x00#8, 0x14#8, 0x55#8, 0xd8#8, 0x61#8, 0xf8#8,
      0x78#8, 0x80#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xa0#8, 0x02#8, 0x3f#8, 0xd6#8,
      0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc2#8, 0x02#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
      0x61#8, 0x02#8, 0x40#8, 0xb9#8, 0x23#8, 0x04#8, 0x00#8, 0x51#8, 0x63#8, 0x02#8, 0x00#8, 0xb9#8, 0x3f#8, 0x00#8, 0x00#8, 0x71#8,
      0x43#8, 0xcc#8, 0x21#8, 0x8b#8, 0x4c#8, 0xfe#8, 0xff#8, 0x54#8, 0x42#8, 0x00#8, 0x40#8, 0xf9#8, 0xc2#8, 0x02#8, 0x00#8, 0xf9#8,
      0x77#8, 0x02#8, 0x00#8, 0xb9#8, 0xc2#8, 0xfe#8, 0xff#8, 0xb5#8, 0xf3#8, 0x53#8, 0x41#8, 0xa9#8, 0xf5#8, 0x5b#8, 0x42#8, 0xa9#8,
      0xf7#8, 0x63#8, 0x43#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc4#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
    ]
    relocs := [
      { offset := 0xc, kind := .adrpHi21, target := .atom gccAtexitLockAtomId 0, addend := 0 },
      { offset := 0x10, kind := .addLo12, target := .atom gccAtexitLockAtomId 0, addend := 0 },
      { offset := 0x18, kind := .adrpHi21, target := .atom gccAtexitHeadAtomId 0, addend := 0 },
      { offset := 0x24, kind := .call26, target := .sym "__lock" false, addend := 0 },
      { offset := 0x28, kind := .adrpHi21, target := .atom gccAtexitSlotAtomId 0, addend := 0 },
      { offset := 0x2c, kind := .ldst64Lo12, target := .atom gccAtexitHeadAtomId 0, addend := 0 },
      { offset := 0x30, kind := .addLo12, target := .atom gccAtexitSlotAtomId 0, addend := 0 },
      { offset := 0x44, kind := .call26, target := .sym "__unlock" false, addend := 0 },
      { offset := 0x54, kind := .call26, target := .sym "__lock" false, addend := 0 },
      { offset := 0x58, kind := .ldst64Lo12, target := .atom gccAtexitHeadAtomId 0, addend := 0 },
      { offset := 0x7c, kind := .ldst64Lo12, target := .atom gccAtexitHeadAtomId 0, addend := 0 }
    ] }

abbrev gccFuncsOnExitCanon : CodeAtom := gccFuncsOnExitCanonAtom

/-- Canonical GCC musl 1.2.5 `__ofl_lock` (`36` B, `9` insns). -/
@[expose] def gccOflLockCanonAtom : CodeAtom :=
  { id := gccOflLockAtomId
    debugName := ".text.__ofl_lock"
    align := 4
    bytes := [
      0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8,
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
    ]
    relocs := [
      { offset := 0x4, kind := .adrpHi21, target := .atom gccOflLockVarAtomId 0, addend := 0 },
      { offset := 0x8, kind := .addLo12, target := .atom gccOflLockVarAtomId 0, addend := 0 },
      { offset := 0x10, kind := .call26, target := .sym "__lock" false, addend := 0 },
      { offset := 0x18, kind := .adrpHi21, target := .atom gccOflHeadAtomId 0, addend := 0 },
      { offset := 0x1c, kind := .addLo12, target := .atom gccOflHeadAtomId 0, addend := 0 }
    ] }

abbrev gccOflLockCanon : CodeAtom := gccOflLockCanonAtom

/-- Canonical GCC musl 1.2.5 `close_file` (`132` B, `33` insns). -/
@[expose] def gccCloseFileCanonAtom : CodeAtom :=
  { id := gccCloseFileAtomId
    debugName := ".text.close_file"
    align := 4
    bytes := [
      0x00#8, 0x04#8, 0x00#8, 0xb4#8, 0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf3#8, 0x0b#8, 0x00#8, 0xf9#8,
      0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x01#8, 0x8c#8, 0x40#8, 0xb9#8, 0xa1#8, 0x02#8, 0xf8#8, 0x36#8, 0x61#8, 0x16#8, 0x40#8, 0xf9#8,
      0x60#8, 0x1e#8, 0x40#8, 0xf9#8, 0x3f#8, 0x00#8, 0x00#8, 0xeb#8, 0xc0#8, 0x00#8, 0x00#8, 0x54#8, 0x63#8, 0x26#8, 0x40#8, 0xf9#8,
      0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x02#8, 0x00#8, 0x80#8, 0xd2#8, 0x01#8, 0x00#8, 0x80#8, 0xd2#8, 0x60#8, 0x00#8, 0x3f#8, 0xd6#8,
      0x61#8, 0x82#8, 0x40#8, 0xa9#8, 0x3f#8, 0x00#8, 0x00#8, 0xeb#8, 0x60#8, 0x01#8, 0x00#8, 0x54#8, 0x21#8, 0x00#8, 0x00#8, 0xcb#8,
      0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x63#8, 0x2a#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xf3#8, 0x0b#8, 0x40#8, 0xf9#8,
      0xf0#8, 0x03#8, 0x03#8, 0xaa#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0x00#8, 0x02#8, 0x1f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xeb#8, 0xff#8, 0xff#8, 0x17#8, 0xf3#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
    ]
    relocs := [
      { offset := 0x6c, kind := .call26, target := .sym "__lockfile" false, addend := 0 }
    ] }

abbrev gccCloseFileCanon : CodeAtom := gccCloseFileCanonAtom

/-- Canonical GCC musl 1.2.5 `__stdio_exit` / `__stdio_exit_needed` (`84` B, `21` insns). -/
@[expose] def gccStdioExitCanonAtom : CodeAtom :=
  { id := gccStdioExitAtomId
    debugName := ".text.__stdio_exit"
    align := 4
    bytes := [
      0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf3#8, 0x0b#8, 0x00#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x13#8, 0x00#8, 0x40#8, 0xf9#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x93#8, 0x00#8, 0x00#8, 0xb4#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x73#8, 0x3a#8, 0x40#8, 0xf9#8, 0xfc#8, 0xff#8, 0xff#8, 0x17#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x40#8, 0xf9#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x00#8, 0x00#8, 0x00#8, 0x90#8, 0xf3#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0x00#8, 0x00#8, 0x40#8, 0xf9#8,
      0x00#8, 0x00#8, 0x00#8, 0x14#8
    ]
    relocs := [
      { offset := 0xc, kind := .call26, target := .sym "__ofl_lock" false, addend := 0 },
      { offset := 0x1c, kind := .call26, target := .atom gccCloseFileAtomId 0, addend := 0 },
      { offset := 0x28, kind := .adrpHi21, target := .sym "__stdin_used" true, addend := 0 },
      { offset := 0x2c, kind := .ldst64Lo12, target := .sym "__stdin_used" true, addend := 0 },
      { offset := 0x30, kind := .call26, target := .atom gccCloseFileAtomId 0, addend := 0 },
      { offset := 0x34, kind := .adrpHi21, target := .sym "__stdout_used" true, addend := 0 },
      { offset := 0x38, kind := .ldst64Lo12, target := .sym "__stdout_used" true, addend := 0 },
      { offset := 0x3c, kind := .call26, target := .atom gccCloseFileAtomId 0, addend := 0 },
      { offset := 0x40, kind := .adrpHi21, target := .sym "__stderr_used" true, addend := 0 },
      { offset := 0x4c, kind := .ldst64Lo12, target := .sym "__stderr_used" true, addend := 0 },
      { offset := 0x50, kind := .jump26, target := .atom gccCloseFileAtomId 0, addend := 0 }
    ] }

abbrev gccStdioExitCanon : CodeAtom := gccStdioExitCanonAtom

/-- Canonical GCC `crtbegin.o` `__do_fini` (`116` B, `29` insns; `align := 4` so both 4-byte
    and 8-byte aligned caller atoms match `matchesCodeAtomTemplate`). -/
@[expose] def gccDoFiniCanonAtom : CodeAtom :=
  { id := gccDoFiniAtomId
    debugName := ".text.__do_fini"
    align := 4
    bytes := [
      0x01#8, 0x00#8, 0x00#8, 0x90#8, 0x20#8, 0x00#8, 0x40#8, 0x39#8, 0x40#8, 0x03#8, 0x00#8, 0x35#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8,
      0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x22#8, 0x00#8, 0x00#8, 0x39#8, 0x00#8, 0x00#8, 0x40#8, 0xf9#8, 0xa0#8, 0x01#8, 0x00#8, 0xb4#8,
      0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x40#8, 0xf9#8,
      0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x40#8, 0xf9#8, 0x60#8, 0x01#8, 0x00#8, 0xb4#8,
      0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8,
      0x00#8, 0x00#8, 0x00#8, 0x90#8, 0x00#8, 0x00#8, 0x40#8, 0xf9#8, 0xc0#8, 0x00#8, 0x00#8, 0xb4#8, 0x00#8, 0x00#8, 0x00#8, 0x90#8,
      0x00#8, 0x00#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8, 0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
    ]
    relocs := [
      { offset := 0x0, kind := .adrpHi21, target := .atom gccFinalizedAtomId 0, addend := 0 },
      { offset := 0x4, kind := .ldst8Lo12, target := .atom gccFinalizedAtomId 0, addend := 0 },
      { offset := 0xc, kind := .adrGotPage, target := .sym "__cxa_finalize" true, addend := 0 },
      { offset := 0x14, kind := .ldst8Lo12, target := .atom gccFinalizedAtomId 0, addend := 0 },
      { offset := 0x18, kind := .ld64GotLo12Nc, target := .sym "__cxa_finalize" true, addend := 0 },
      { offset := 0x24, kind := .adrpHi21, target := .atom gccDsoHandleAtomId 0, addend := 0 },
      { offset := 0x2c, kind := .ldst64Lo12, target := .atom gccDsoHandleAtomId 0, addend := 0 },
      { offset := 0x30, kind := .call26, target := .sym "__cxa_finalize" true, addend := 0 },
      { offset := 0x34, kind := .adrGotPage, target := .sym "__deregister_frame_info" true, addend := 0 },
      { offset := 0x38, kind := .ld64GotLo12Nc, target := .sym "__deregister_frame_info" true, addend := 0 },
      { offset := 0x44, kind := .adrpHi21, target := .sym ".eh_frame" false, addend := 0 },
      { offset := 0x48, kind := .addLo12, target := .sym ".eh_frame" false, addend := 0 },
      { offset := 0x4c, kind := .jump26, target := .sym "__deregister_frame_info" true, addend := 0 },
      { offset := 0x50, kind := .adrGotPage, target := .sym "__deregister_frame_info" true, addend := 0 },
      { offset := 0x54, kind := .ld64GotLo12Nc, target := .sym "__deregister_frame_info" true, addend := 0 },
      { offset := 0x5c, kind := .adrpHi21, target := .sym ".eh_frame" false, addend := 0 },
      { offset := 0x60, kind := .addLo12, target := .sym ".eh_frame" false, addend := 0 },
      { offset := 0x64, kind := .jump26, target := .sym "__deregister_frame_info" true, addend := 0 }
    ] }

abbrev gccDoFiniCanon : CodeAtom := gccDoFiniCanonAtom

end

end VerifiedLibraries.Musl.StdioExit
