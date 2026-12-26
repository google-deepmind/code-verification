/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.Object.StaticTypes
meta import ProofLib.Core.Process.StaticCarveCore

/-!
# `elf2lean` Chunked Reloc & Static-Entries Regression Tests (`ProofLib.Testing.Elf2LeanChunkingTests`)

- **Layer / Role**: Regression test suite (`ProofLib:Testing`).
- **Purpose**: Verifies that the chunked `List.flatten` relocation format and
  `Array.mk (List.flatten [...])` `StaticEntries` format emitted by `elf2lean` with
  `set_option compiler.extract_closed false`:
  1. Elaborate cleanly under `module` + `public section` with `0` warnings.
  2. Preserve exact definitional equality (`rfl`) with flat lists/arrays and `relocSiteAt` lookup
     across chunk boundaries.
  3. Decode cleanly and linearly via `StaticCarveCore.decodeArrayExpr`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option compiler.extract_closed false

namespace ProofLib.Testing.Elf2LeanChunkingTests

@[expose] def synTableAtomId : AtomSep.ObjLink.AtomId := ⟨"alpha.o", 0⟩

@[expose] def _synTable_relocs_chunk_0 : List AtomSep.ObjLink.RelocSite :=
  (List.range 256).map fun i =>
    { offset := i * 8, kind := .abs64, target := .atom ⟨"alpha.o", i⟩ 0, addend := i }

@[expose] def _synTable_relocs_chunk_1 : List AtomSep.ObjLink.RelocSite :=
  (List.range 256).map fun i =>
    { offset := (i + 256) * 8, kind := .abs64, target := .atom ⟨"alpha.o", i + 256⟩ 0,
      addend := (i + 256 : Nat) }

@[expose] def _synTable_relocs_chunk_2 : List AtomSep.ObjLink.RelocSite :=
  (List.range 8).map fun i =>
    { offset := (i + 512) * 8, kind := .abs64, target := .atom ⟨"alpha.o", i + 512⟩ 0,
      addend := (i + 512 : Nat) }

@[expose] def synTableAtom : AtomSep.ObjLink.ObjDataAtom :=
  { id := synTableAtomId
    debugName := "synTable"
    kind := .rodata
    align := 8
    size := 520 * 8
    bytes := []
    relocs := List.flatten [
      _synTable_relocs_chunk_0,
      _synTable_relocs_chunk_1,
      _synTable_relocs_chunk_2
    ]
  }

@[expose] def _syn_static_entries_chunk_0 : List AtomSep.ObjLink.StaticAtomEntry :=
  [ { vaddr := 0x401000#64, size := 8, kind := .rawRoSlice 0x1000 ``synTableAtom ``synTableAtom },
    { vaddr := 0x401010#64, size := 8, kind := .rawRoSlice 0x1010 ``synTableAtom ``synTableAtom } ]

@[expose] def _syn_static_entries_chunk_1 : List AtomSep.ObjLink.StaticAtomEntry :=
  [ { vaddr := 0x401020#64, size := 8, kind := .rawRoSlice 0x1020 ``synTableAtom ``synTableAtom },
    { vaddr := 0x401030#64, size := 8, kind := .rawRoSlice 0x1030 ``synTableAtom ``synTableAtom } ]

@[expose] def synStaticEntries : Array AtomSep.ObjLink.StaticAtomEntry :=
  Array.mk (List.flatten [
    _syn_static_entries_chunk_0,
    _syn_static_entries_chunk_1
  ])

theorem synTableAtom_relocs_length : synTableAtom.relocs.length = 520 := by
  decide

theorem synTableAtom_reloc_across_chunk_boundary :
    AtomSep.ObjLink.relocSiteAt synTableAtom.relocs (515 * 8) =
      some { offset := 515 * 8, kind := .abs64, target := .atom ⟨"alpha.o", 515⟩ 0, addend := 515 } := by
  decide

theorem synStaticEntries_defeq_flat :
    synStaticEntries = #[
      { vaddr := 0x401000#64, size := 8, kind := .rawRoSlice 0x1000 ``synTableAtom ``synTableAtom },
      { vaddr := 0x401010#64, size := 8, kind := .rawRoSlice 0x1010 ``synTableAtom ``synTableAtom },
      { vaddr := 0x401020#64, size := 8, kind := .rawRoSlice 0x1020 ``synTableAtom ``synTableAtom },
      { vaddr := 0x401030#64, size := 8, kind := .rawRoSlice 0x1030 ``synTableAtom ``synTableAtom }
    ] := rfl

run_meta do
  let entries ← StaticCarveCore.decodeArrayExpr StaticCarveCore.decodeStaticEntryExpr
    (Lean.mkConst ``synStaticEntries)
  if entries.size != 4 then
    throwError "expected 4 decoded StaticAtomEntry items, got {entries.size}"
  if entries[0]!.vaddrNat != 0x401000 || entries[3]!.vaddrNat != 0x401030 then
    throwError "unexpected decoded vaddr bounds"

-- Regression tests for `movwSignedWord` (preserving `sf` on 32-bit `Wd` and 64-bit `Xd`,
-- clearing `opc` bits [30:29] before selecting `MOVZ`/`MOVN`).
theorem movwSignedWord_wd_pos_g0 :
    AtomSep.ObjLink.movwSignedWord 0 0x12800002#32 0x10#64 = 0x52800202#32 := by
  decide

theorem movwSignedWord_wd_pos_g1 :
    AtomSep.ObjLink.movwSignedWord 16 0x12a00003#32 0x10#64 = 0x52a00003#32 := by
  decide

theorem movwSignedWord_wd_neg_g0 :
    AtomSep.ObjLink.movwSignedWord 0 0x12800004#32 (BitVec.ofInt 64 (-84)) = 0x12800a64#32 := by
  decide

theorem movwSignedWord_wd_neg_g1 :
    AtomSep.ObjLink.movwSignedWord 16 0x12a00006#32 (BitVec.ofInt 64 (-0x1fff0)) = 0x12a00026#32 := by
  decide

theorem movwSignedWord_xd_pos_and_neg :
    AtomSep.ObjLink.movwSignedWord 0 0x92800001#32 0x10#64 = 0xd2800201#32 ∧
    AtomSep.ObjLink.movwSignedWord 0 0x92800005#32 (BitVec.ofInt 64 (-84)) = 0x92800a65#32 ∧
    AtomSep.ObjLink.movwSignedWord 0 0x72800002#32 0x10#64 = 0x52800202#32 ∧
    AtomSep.ObjLink.movwSignedWord 0 0x72800004#32 (BitVec.ofInt 64 (-84)) = 0x12800a64#32 := by
  decide

end ProofLib.Testing.Elf2LeanChunkingTests
end
