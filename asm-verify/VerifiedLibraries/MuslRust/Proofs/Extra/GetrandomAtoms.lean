/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Object.Types

/-!
# Canonical Atom for `getrandom` (`VerifiedLibraries.MuslRust.Proofs.Extra.GetrandomAtoms`)

Stock Rust 1.98.1 `self-contained/libc.a` (`getrandom.lo`) AArch64 template:
- `getrandomCanonAtom` / `getrandomAtomOf` (52 B, 13 insns, 2 symbol relocs: `__syscall_cp`, `__syscall_ret`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Extra

open AtomSep.ObjLink

public section

@[expose] def getrandomCanonAtomId : AtomId := ⟨"muslrust_extra_getrandom", 0⟩

/-- Canonical template `CodeAtom` for stock Rust 1.98.1 musl `.text.getrandom` (52 B, 13 insns, 2 relocs). -/
@[expose] def getrandomCanonAtom : CodeAtom := {
  id := getrandomCanonAtomId
  debugName := ".text.getrandom"
  align := 4
  bytes := [
    0xfd#8, 0x7b#8, 0xbf#8, 0xa9#8, 0xe4#8, 0x03#8, 0x01#8, 0xaa#8, 0xe3#8, 0x03#8, 0x02#8, 0x2a#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
    0xe1#8, 0x03#8, 0x00#8, 0xaa#8, 0xe2#8, 0x03#8, 0x04#8, 0xaa#8, 0x06#8, 0x00#8, 0x80#8, 0xd2#8, 0x05#8, 0x00#8, 0x80#8, 0xd2#8,
    0x04#8, 0x00#8, 0x80#8, 0xd2#8, 0xc0#8, 0x22#8, 0x80#8, 0xd2#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xfd#8, 0x7b#8, 0xc1#8, 0xa8#8,
    0x00#8, 0x00#8, 0x00#8, 0x14#8
  ]
  relocs := [
    { offset := 0x28, kind := .call26, target := .sym "__syscall_cp" false, addend := 0 },
    { offset := 0x30, kind := .jump26, target := .sym "__syscall_ret" false, addend := 0 }
  ]
}

/-- `AtomId`-parametric canonical `CodeAtom` for `getrandom`. -/
@[expose] def getrandomAtomOf (id : AtomId) : CodeAtom := { getrandomCanonAtom with id := id }

end

end VerifiedLibraries.MuslRust.Extra
