/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Object.Types

/-!
# Canonical Zero-Relocation Atoms for `<ctype.h>` (`VerifiedLibraries.Musl.Proofs.CtypeAtoms`)

Stock Zig 0.17.1 / musl AArch64 machine-code templates (`0` relocations each) parameterized by
arbitrary `id : AtomId`:
- `tolowerCanonAtom` / `tolowerAtomOf` (`10` insns, `40` B, `0` relocs)
- `toupperCanonAtom` / `toupperAtomOf` (`10` insns, `40` B, `0` relocs)
- `isalnumCanonAtom` / `isalnumAtomOf` (`12` insns, `48` B, `0` relocs)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open AtomSep.ObjLink

public section

/-- Canonical template `CodeAtom` for stock Zig 0.17.1 / musl `tolower`
    (`40` B, `10` insns, `0` relocs). -/
@[expose] def tolowerCanonAtom : CodeAtom := {
  id := ⟨"musl_tpl_tolower", 0⟩
  debugName := ".text.c.ctype.tolower"
  align := 4
  bytes := [
    0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x09#8, 0x1c#8, 0x00#8, 0x12#8, 0x08#8, 0x04#8, 0x80#8, 0x52#8,
    0x2a#8, 0x05#8, 0x01#8, 0x51#8, 0x5f#8, 0x69#8, 0x00#8, 0x71#8, 0x08#8, 0x31#8, 0x9f#8, 0x1a#8, 0x00#8, 0x01#8, 0x09#8, 0x2a#8,
    0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

/-- Canonical machine-code bytes for stock Zig 0.17.1 / musl `tolower` (`40` B, `10` insns). -/
@[expose] def tolowerBytes : List (BitVec 8) := tolowerCanonAtom.bytes

/-- `AtomId`-parametric canonical `CodeAtom` for `tolower`. -/
@[expose] def tolowerAtomOf (id : AtomId) : CodeAtom := { tolowerCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Zig 0.17.1 / musl `toupper`
    (`40` B, `10` insns, `0` relocs). -/
@[expose] def toupperCanonAtom : CodeAtom := {
  id := ⟨"musl_tpl_toupper", 0⟩
  debugName := ".text.c.ctype.toupper"
  align := 4
  bytes := [
    0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x09#8, 0x1c#8, 0x00#8, 0x12#8, 0x08#8, 0x04#8, 0x80#8, 0x52#8,
    0x2a#8, 0x85#8, 0x01#8, 0x51#8, 0x5f#8, 0x69#8, 0x00#8, 0x71#8, 0x08#8, 0x31#8, 0x9f#8, 0x1a#8, 0x00#8, 0x01#8, 0x09#8, 0x4a#8,
    0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

/-- Canonical machine-code bytes for stock Zig 0.17.1 / musl `toupper` (`40` B, `10` insns). -/
@[expose] def toupperBytes : List (BitVec 8) := toupperCanonAtom.bytes

/-- `AtomId`-parametric canonical `CodeAtom` for `toupper`. -/
@[expose] def toupperAtomOf (id : AtomId) : CodeAtom := { toupperCanonAtom with id := id }

/-- Canonical template `CodeAtom` for stock Zig 0.17.1 / musl `isalnum`
    (`48` B, `12` insns, `0` relocs). -/
@[expose] def isalnumCanonAtom : CodeAtom := {
  id := ⟨"musl_tpl_isalnum", 0⟩
  debugName := ".text.c.ctype.isalnum"
  align := 4
  bytes := [
    0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xe8#8, 0x1b#8, 0x80#8, 0x52#8, 0x09#8, 0x1c#8, 0x00#8, 0x12#8,
    0x29#8, 0xc1#8, 0x00#8, 0x51#8, 0x08#8, 0x00#8, 0x08#8, 0x0a#8, 0x08#8, 0x05#8, 0x01#8, 0x51#8, 0x3f#8, 0x29#8, 0x00#8, 0x71#8,
    0x00#8, 0x29#8, 0x5a#8, 0x7a#8, 0xe0#8, 0x27#8, 0x9f#8, 0x1a#8, 0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ]
  relocs := []
}

/-- Canonical machine-code bytes for stock Zig 0.17.1 / musl `isalnum` (`48` B, `12` insns). -/
@[expose] def isalnumBytes : List (BitVec 8) := isalnumCanonAtom.bytes

/-- `AtomId`-parametric canonical `CodeAtom` for `isalnum`. -/
@[expose] def isalnumAtomOf (id : AtomId) : CodeAtom := { isalnumCanonAtom with id := id }

end

end VerifiedLibraries.Musl
