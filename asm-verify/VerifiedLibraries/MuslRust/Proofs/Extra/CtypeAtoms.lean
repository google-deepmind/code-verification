/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Object.Types

/-!
# Canonical Atoms for `<ctype.h>` (`VerifiedLibraries.MuslRust.Proofs.Extra.CtypeAtoms`)

Stock Rust 1.98.1 `self-contained/libc.a` (`isspace.lo`, `isdigit.lo`, `isalpha.lo`, `isalnum.lo`,
`isxdigit.lo`, `isblank.lo`, `tolower.lo`, `toupper.lo`) AArch64 templates — both the 8 primary
zero-relocation functions and their 8 one-instruction `__*_l` / `*_l` tail-call wrappers.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Extra

open AtomSep.ObjLink

public section

@[expose] def isspaceCanonAtomId : AtomId := ⟨"muslrust_extra_ctype", 0⟩
@[expose] def isspaceLCanonAtomId : AtomId := ⟨"muslrust_extra_ctype", 1⟩
@[expose] def isdigitCanonAtomId : AtomId := ⟨"muslrust_extra_ctype", 2⟩
@[expose] def isdigitLCanonAtomId : AtomId := ⟨"muslrust_extra_ctype", 3⟩
@[expose] def isalphaCanonAtomId : AtomId := ⟨"muslrust_extra_ctype", 4⟩
@[expose] def isalphaLCanonAtomId : AtomId := ⟨"muslrust_extra_ctype", 5⟩
@[expose] def isalnumCanonAtomId : AtomId := ⟨"muslrust_extra_ctype", 6⟩
@[expose] def isalnumLCanonAtomId : AtomId := ⟨"muslrust_extra_ctype", 7⟩
@[expose] def isxdigitCanonAtomId : AtomId := ⟨"muslrust_extra_ctype", 8⟩
@[expose] def isxdigitLCanonAtomId : AtomId := ⟨"muslrust_extra_ctype", 9⟩
@[expose] def isblankCanonAtomId : AtomId := ⟨"muslrust_extra_ctype", 10⟩
@[expose] def isblankLCanonAtomId : AtomId := ⟨"muslrust_extra_ctype", 11⟩
@[expose] def tolowerCanonAtomId : AtomId := ⟨"muslrust_extra_ctype", 12⟩
@[expose] def tolowerLCanonAtomId : AtomId := ⟨"muslrust_extra_ctype", 13⟩
@[expose] def toupperCanonAtomId : AtomId := ⟨"muslrust_extra_ctype", 14⟩
@[expose] def toupperLCanonAtomId : AtomId := ⟨"muslrust_extra_ctype", 15⟩

/-- Canonical template `CodeAtom` for stock Rust 1.98.1 musl `.text.isspace` (20 B, 5 insns, 0 relocs). -/
@[expose] def isspaceCanonAtom : CodeAtom := {
  id := isspaceCanonAtomId
  debugName := ".text.isspace"
  align := 4
  bytes := [
    0x1f#8, 0x80#8, 0x00#8, 0x71#8, 0x00#8, 0x24#8, 0x00#8, 0x51#8, 0x00#8, 0x18#8, 0x44#8, 0x7a#8, 0xe0#8, 0x87#8, 0x9f#8, 0x1a#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

/-- `AtomId`-parametric canonical `CodeAtom` for `isspace`. -/
@[expose] def isspaceAtomOf (id : AtomId) : CodeAtom := { isspaceCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Rust 1.98.1 musl `.text.__isspace_l` (4 B, 1 insns, 1 relocs). -/
@[expose] def isspaceLCanonAtom : CodeAtom := {
  id := isspaceLCanonAtomId
  debugName := ".text.__isspace_l"
  align := 4
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x14#8
  ]
  relocs := [
    { offset := 0x0, kind := .jump26, target := .sym "isspace" false, addend := 0 }
  ]
}

/-- `AtomId`-parametric canonical `CodeAtom` for `isspaceL`. -/
@[expose] def isspaceLAtomOf (id : AtomId) : CodeAtom := { isspaceLCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Rust 1.98.1 musl `.text.isdigit` (16 B, 4 insns, 0 relocs). -/
@[expose] def isdigitCanonAtom : CodeAtom := {
  id := isdigitCanonAtomId
  debugName := ".text.isdigit"
  align := 4
  bytes := [
    0x00#8, 0xc0#8, 0x00#8, 0x51#8, 0x1f#8, 0x24#8, 0x00#8, 0x71#8, 0xe0#8, 0x87#8, 0x9f#8, 0x1a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

/-- `AtomId`-parametric canonical `CodeAtom` for `isdigit`. -/
@[expose] def isdigitAtomOf (id : AtomId) : CodeAtom := { isdigitCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Rust 1.98.1 musl `.text.__isdigit_l` (4 B, 1 insns, 1 relocs). -/
@[expose] def isdigitLCanonAtom : CodeAtom := {
  id := isdigitLCanonAtomId
  debugName := ".text.__isdigit_l"
  align := 4
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x14#8
  ]
  relocs := [
    { offset := 0x0, kind := .jump26, target := .sym "isdigit" false, addend := 0 }
  ]
}

/-- `AtomId`-parametric canonical `CodeAtom` for `isdigitL`. -/
@[expose] def isdigitLAtomOf (id : AtomId) : CodeAtom := { isdigitLCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Rust 1.98.1 musl `.text.isalpha` (20 B, 5 insns, 0 relocs). -/
@[expose] def isalphaCanonAtom : CodeAtom := {
  id := isalphaCanonAtomId
  debugName := ".text.isalpha"
  align := 4
  bytes := [
    0x00#8, 0x00#8, 0x1b#8, 0x32#8, 0x00#8, 0x84#8, 0x01#8, 0x51#8, 0x1f#8, 0x64#8, 0x00#8, 0x71#8, 0xe0#8, 0x87#8, 0x9f#8, 0x1a#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

/-- `AtomId`-parametric canonical `CodeAtom` for `isalpha`. -/
@[expose] def isalphaAtomOf (id : AtomId) : CodeAtom := { isalphaCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Rust 1.98.1 musl `.text.__isalpha_l` (4 B, 1 insns, 1 relocs). -/
@[expose] def isalphaLCanonAtom : CodeAtom := {
  id := isalphaLCanonAtomId
  debugName := ".text.__isalpha_l"
  align := 4
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x14#8
  ]
  relocs := [
    { offset := 0x0, kind := .jump26, target := .sym "isalpha" false, addend := 0 }
  ]
}

/-- `AtomId`-parametric canonical `CodeAtom` for `isalphaL`. -/
@[expose] def isalphaLAtomOf (id : AtomId) : CodeAtom := { isalphaLCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Rust 1.98.1 musl `.text.isalnum` (40 B, 10 insns, 0 relocs). -/
@[expose] def isalnumCanonAtom : CodeAtom := {
  id := isalnumCanonAtomId
  debugName := ".text.isalnum"
  align := 4
  bytes := [
    0x01#8, 0x00#8, 0x1b#8, 0x32#8, 0x21#8, 0x84#8, 0x01#8, 0x51#8, 0x3f#8, 0x64#8, 0x00#8, 0x71#8, 0xa9#8, 0x00#8, 0x00#8, 0x54#8,
    0x00#8, 0xc0#8, 0x00#8, 0x51#8, 0x1f#8, 0x24#8, 0x00#8, 0x71#8, 0xe0#8, 0x87#8, 0x9f#8, 0x1a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xfe#8, 0xff#8, 0xff#8, 0x17#8
  ]
  relocs := []
}

/-- `AtomId`-parametric canonical `CodeAtom` for `isalnum`. -/
@[expose] def isalnumAtomOf (id : AtomId) : CodeAtom := { isalnumCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Rust 1.98.1 musl `.text.__isalnum_l` (4 B, 1 insns, 1 relocs). -/
@[expose] def isalnumLCanonAtom : CodeAtom := {
  id := isalnumLCanonAtomId
  debugName := ".text.__isalnum_l"
  align := 4
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x14#8
  ]
  relocs := [
    { offset := 0x0, kind := .jump26, target := .sym "isalnum" false, addend := 0 }
  ]
}

/-- `AtomId`-parametric canonical `CodeAtom` for `isalnumL`. -/
@[expose] def isalnumLAtomOf (id : AtomId) : CodeAtom := { isalnumLCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Rust 1.98.1 musl `.text.isxdigit` (40 B, 10 insns, 0 relocs). -/
@[expose] def isxdigitCanonAtom : CodeAtom := {
  id := isxdigitCanonAtomId
  debugName := ".text.isxdigit"
  align := 4
  bytes := [
    0x01#8, 0xc0#8, 0x00#8, 0x51#8, 0x3f#8, 0x24#8, 0x00#8, 0x71#8, 0xc9#8, 0x00#8, 0x00#8, 0x54#8, 0x00#8, 0x00#8, 0x1b#8, 0x32#8,
    0x00#8, 0x84#8, 0x01#8, 0x51#8, 0x1f#8, 0x14#8, 0x00#8, 0x71#8, 0xe0#8, 0x87#8, 0x9f#8, 0x1a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xfe#8, 0xff#8, 0xff#8, 0x17#8
  ]
  relocs := []
}

/-- `AtomId`-parametric canonical `CodeAtom` for `isxdigit`. -/
@[expose] def isxdigitAtomOf (id : AtomId) : CodeAtom := { isxdigitCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Rust 1.98.1 musl `.text.__isxdigit_l` (4 B, 1 insns, 1 relocs). -/
@[expose] def isxdigitLCanonAtom : CodeAtom := {
  id := isxdigitLCanonAtomId
  debugName := ".text.__isxdigit_l"
  align := 4
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x14#8
  ]
  relocs := [
    { offset := 0x0, kind := .jump26, target := .sym "isxdigit" false, addend := 0 }
  ]
}

/-- `AtomId`-parametric canonical `CodeAtom` for `isxdigitL`. -/
@[expose] def isxdigitLAtomOf (id : AtomId) : CodeAtom := { isxdigitLCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Rust 1.98.1 musl `.text.isblank` (16 B, 4 insns, 0 relocs). -/
@[expose] def isblankCanonAtom : CodeAtom := {
  id := isblankCanonAtomId
  debugName := ".text.isblank"
  align := 4
  bytes := [
    0x1f#8, 0x80#8, 0x00#8, 0x71#8, 0x04#8, 0x18#8, 0x49#8, 0x7a#8, 0xe0#8, 0x17#8, 0x9f#8, 0x1a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

/-- `AtomId`-parametric canonical `CodeAtom` for `isblank`. -/
@[expose] def isblankAtomOf (id : AtomId) : CodeAtom := { isblankCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Rust 1.98.1 musl `.text.__isblank_l` (4 B, 1 insns, 1 relocs). -/
@[expose] def isblankLCanonAtom : CodeAtom := {
  id := isblankLCanonAtomId
  debugName := ".text.__isblank_l"
  align := 4
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x14#8
  ]
  relocs := [
    { offset := 0x0, kind := .jump26, target := .sym "isblank" false, addend := 0 }
  ]
}

/-- `AtomId`-parametric canonical `CodeAtom` for `isblankL`. -/
@[expose] def isblankLAtomOf (id : AtomId) : CodeAtom := { isblankLCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Rust 1.98.1 musl `.text.tolower` (20 B, 5 insns, 0 relocs). -/
@[expose] def tolowerCanonAtom : CodeAtom := {
  id := tolowerCanonAtomId
  debugName := ".text.tolower"
  align := 4
  bytes := [
    0x02#8, 0x04#8, 0x01#8, 0x51#8, 0x01#8, 0x00#8, 0x1b#8, 0x32#8, 0x5f#8, 0x68#8, 0x00#8, 0x71#8, 0x20#8, 0x30#8, 0x80#8, 0x1a#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

/-- `AtomId`-parametric canonical `CodeAtom` for `tolower`. -/
@[expose] def tolowerAtomOf (id : AtomId) : CodeAtom := { tolowerCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Rust 1.98.1 musl `.text.__tolower_l` (4 B, 1 insns, 1 relocs). -/
@[expose] def tolowerLCanonAtom : CodeAtom := {
  id := tolowerLCanonAtomId
  debugName := ".text.__tolower_l"
  align := 4
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x14#8
  ]
  relocs := [
    { offset := 0x0, kind := .jump26, target := .sym "tolower" false, addend := 0 }
  ]
}

/-- `AtomId`-parametric canonical `CodeAtom` for `tolowerL`. -/
@[expose] def tolowerLAtomOf (id : AtomId) : CodeAtom := { tolowerLCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Rust 1.98.1 musl `.text.toupper` (24 B, 6 insns, 0 relocs). -/
@[expose] def toupperCanonAtom : CodeAtom := {
  id := toupperCanonAtomId
  debugName := ".text.toupper"
  align := 4
  bytes := [
    0x02#8, 0x84#8, 0x01#8, 0x51#8, 0xe1#8, 0x0b#8, 0x80#8, 0x52#8, 0x5f#8, 0x68#8, 0x00#8, 0x71#8, 0x01#8, 0x00#8, 0x01#8, 0x0a#8,
    0x20#8, 0x30#8, 0x80#8, 0x1a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

/-- `AtomId`-parametric canonical `CodeAtom` for `toupper`. -/
@[expose] def toupperAtomOf (id : AtomId) : CodeAtom := { toupperCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Rust 1.98.1 musl `.text.__toupper_l` (4 B, 1 insns, 1 relocs). -/
@[expose] def toupperLCanonAtom : CodeAtom := {
  id := toupperLCanonAtomId
  debugName := ".text.__toupper_l"
  align := 4
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x14#8
  ]
  relocs := [
    { offset := 0x0, kind := .jump26, target := .sym "toupper" false, addend := 0 }
  ]
}

/-- `AtomId`-parametric canonical `CodeAtom` for `toupperL`. -/
@[expose] def toupperLAtomOf (id : AtomId) : CodeAtom := { toupperLCanonAtom with id := id }

end

end VerifiedLibraries.MuslRust.Extra
