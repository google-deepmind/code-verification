/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Musl.Proofs.AtomTemplate

/-!
# Canonical `.rodata` Atoms for `__intscan` (`VerifiedLibraries.Musl.Proofs.Intscan.RodataAtoms`)

Stock Zig 0.17.1 / musl 1.2.5 AArch64 read-only constant tables from `intscan.o`:
- `intscanTableCanonAtom` (`257` B, align `1`: `table[-1..255]` digit-value lookup table)
- `intscanShiftCanonAtom` (`9` B, align `1`: power-of-2 bit-shift lookup string `\0\1\2\4\7\3\6\5\0`)

Also provides `IntscanRodataBundle` with `.canon`, `.matches`, and `.loaded` helpers.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Intscan

open AtomSep AtomSep.ObjLink VerifiedLibraries.Musl

public section

/-- Canonical `AtomId` for `__intscan`'s 257-byte digit lookup table (`.rodata.table`). -/
@[expose] def intscanTableCanonId : AtomId := ⟨"musl_tpl_intscan_table", 0⟩

/-- Canonical `AtomId` for `__intscan`'s 9-byte power-of-2 shift table (`.rodata..L.str`). -/
@[expose] def intscanShiftCanonId : AtomId := ⟨"musl_tpl_intscan_shift", 0⟩

/-- Canonical `.rodata` atom for `__intscan`'s 257-byte digit-value lookup table (`table`). -/
@[expose] def intscanTableCanonAtom : ObjDataAtom := {
  id := intscanTableCanonId
  debugName := ".rodata.table"
  kind := .rodata
  align := 1
  size := 257
  bytes := [
    0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
    0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
    0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
    0xff#8, 0x00#8, 0x01#8, 0x02#8, 0x03#8, 0x04#8, 0x05#8, 0x06#8, 0x07#8, 0x08#8, 0x09#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
    0xff#8, 0xff#8, 0x0a#8, 0x0b#8, 0x0c#8, 0x0d#8, 0x0e#8, 0x0f#8, 0x10#8, 0x11#8, 0x12#8, 0x13#8, 0x14#8, 0x15#8, 0x16#8, 0x17#8,
    0x18#8, 0x19#8, 0x1a#8, 0x1b#8, 0x1c#8, 0x1d#8, 0x1e#8, 0x1f#8, 0x20#8, 0x21#8, 0x22#8, 0x23#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
    0xff#8, 0xff#8, 0x0a#8, 0x0b#8, 0x0c#8, 0x0d#8, 0x0e#8, 0x0f#8, 0x10#8, 0x11#8, 0x12#8, 0x13#8, 0x14#8, 0x15#8, 0x16#8, 0x17#8,
    0x18#8, 0x19#8, 0x1a#8, 0x1b#8, 0x1c#8, 0x1d#8, 0x1e#8, 0x1f#8, 0x20#8, 0x21#8, 0x22#8, 0x23#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
    0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
    0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
    0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
    0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
    0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
    0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
    0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
    0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8,
    0xff#8
  ]
  relocs := []
}

/-- Canonical `.rodata` atom for `__intscan`'s 9-byte power-of-2 shift lookup table. -/
@[expose] def intscanShiftCanonAtom : ObjDataAtom := {
  id := intscanShiftCanonId
  debugName := ".rodata..L.str"
  kind := .rodata
  align := 1
  size := 9
  bytes := [
    0x00#8, 0x01#8, 0x02#8, 0x04#8, 0x07#8, 0x03#8, 0x06#8, 0x05#8, 0x00#8
  ]
  relocs := []
}

/-- Bundle of the two `.rodata` atoms referenced by `__intscan`. -/
structure IntscanRodataBundle where
  table : ObjDataAtom
  shift : ObjDataAtom

/-- Canonical `.rodata` bundle for `__intscan`. -/
@[expose] def IntscanRodataBundle.canon : IntscanRodataBundle where
  table := intscanTableCanonAtom
  shift := intscanShiftCanonAtom

/-- Decidable check that both `.rodata` atoms match the canonical `__intscan` constants under `idMap`. -/
@[expose] def IntscanRodataBundle.matches (b : IntscanRodataBundle)
    (idMap : AtomId → AtomId) : Bool :=
  matchesRODataAtomTemplate idMap intscanTableCanonAtom b.table &&
  matchesRODataAtomTemplate idMap intscanShiftCanonAtom b.shift

/-- Loaded `.rodata` separation-logic predicate for `__intscan`'s two `.rodata` tables. -/
@[expose] def IntscanRodataBundle.loaded (b : IntscanRodataBundle) (pl : LinkPlacement) :
    SepProp :=
  RODataAtomLoaded b.table pl ∗
  RODataAtomLoaded b.shift pl

instance instSepPersistentIntscanRodataBundleLoaded (b : IntscanRodataBundle)
    (pl : LinkPlacement) : SepPersistent (b.loaded pl) := by
  unfold IntscanRodataBundle.loaded
  infer_instance

end

end VerifiedLibraries.Musl.Intscan
