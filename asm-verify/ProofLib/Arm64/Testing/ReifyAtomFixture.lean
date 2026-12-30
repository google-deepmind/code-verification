/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Object.Types
public import AsmCore.Surface.IncludeBytes
meta import AsmCore.Surface.IncludeBytes

/-!
# External `meta import` Fixture for `reify_gen_atom%` (`ProofLib.Testing.ReifyAtomFixture`)

- **Layer / Role**: Untrusted test fixture (`ProofLib:Testing`).
- **Purpose**: Provides an external module imported strictly via `meta import` (never `public
  import`) by `ProofLib.Testing.PlacementTransportTests`, including chained `*AtomId` aliases
  (`chainedCodeAtomId := baseCodeAtomId`), to verify recursive `*AtomId` unfolding and
  cross-module `reify_gen_atom%` elaboration.
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.ReifyAtomFixture

open Arm64 AtomSep.ObjLink

@[expose] def baseCodeAtomId : AtomId := ⟨"ext_fixture.o", 10⟩
@[expose] def chainedCodeAtomId : AtomId := baseCodeAtomId
@[expose] def baseCalleeAtomId : AtomId := ⟨"ext_fixture.o", 11⟩
@[expose] def chainedCalleeAtomId : AtomId := baseCalleeAtomId
@[expose] def baseTableAtomId : AtomId := ⟨"ext_fixture.o", 12⟩
@[expose] def chainedTableAtomId : AtomId := baseTableAtomId

@[expose] def extCodeAtom : CodeAtom :=
  { id := chainedCodeAtomId
    debugName := "ext_fn"
    align := 4
    bytes := Arm64.leBytes32 0x94000000#32 ++ Arm64.leBytes32 0xd65f03c0#32
    relocs := [{ offset := 0, kind := .call26, target := .atom chainedCalleeAtomId 0, addend := 0 }] }

@[expose] def extTableAtom : ObjDataAtom :=
  { id := chainedTableAtomId
    debugName := "ext_table"
    kind := .rodata
    align := 8
    size := 4
    bytes := [0xaa#8, 0xbb#8, 0xcc#8, 0xdd#8]
    relocs := [] }

@[expose] def extLargeAtom_includeBytes : List (BitVec 8) :=
  Arm64.leBytes32 0xd65f03c0#32

@[expose] def extLargeCodeAtom : CodeAtom :=
  { id := chainedCodeAtomId
    debugName := "ext_large_fn"
    align := 4
    bytes := extLargeAtom_includeBytes
    relocs := [] }

syntax (name := fixtureBytesChunked) "fixture_bytes_chunked% " num ppSpace num : term

meta section
open Lean Elab Term

@[term_elab fixtureBytesChunked]
def elabFixtureBytesChunked : TermElab := fun stx _ => do
  match stx with
  | `(fixture_bytes_chunked% $n:num $seed:num) =>
    let len := n.getNat
    let s := seed.getNat
    let mut bs := ByteArray.emptyWithCapacity len
    for i in [0:len] do
      bs := bs.push ((i * 37 + s) % 256).toUInt8
    AsmCore.IncludeBytes.elabBytes bs
  | _ => throwUnsupportedSyntax

end

@[expose] def extLarge5120AtomId : AtomId := ⟨"ext_fixture_5k.o", 20⟩
@[expose] def extLarge5120DataAtomId : AtomId := ⟨"ext_fixture_5k.o", 21⟩
@[expose] def extLarge12288AtomId : AtomId := ⟨"ext_fixture_12k.o", 22⟩

/-- 5,120-byte `CodeAtom` elaborated via `AsmCore.IncludeBytes.elabBytes` (producing
    `*_includeBytes*` chunk definitions, matching `include_bytes%` on large generated atoms). -/
@[expose] def extLarge5120CodeAtom : CodeAtom :=
  { id := extLarge5120AtomId
    debugName := "ext_large_5120_fn"
    align := 4
    bytes := fixture_bytes_chunked% 5120 13
    relocs := [] }

/-- 12,288-byte `CodeAtom` elaborated via `AsmCore.IncludeBytes.elabBytes` (3 × 4 KiB
    `*_includeBytes*` chunks; flattening into one `cons16` chain has depth 768 > default
    `maxRecDepth` 512). -/
@[expose] def extLarge12288CodeAtom : CodeAtom :=
  { id := extLarge12288AtomId
    debugName := "ext_large_12288_fn"
    align := 4
    bytes := fixture_bytes_chunked% 12288 7
    relocs := [] }

set_option maxRecDepth 20000 in
/-- 4,000-byte `ObjDataAtom` elaborated via `AsmCore.IncludeBytes.elabBytes` (raw `List.cons`
    chain below the 4 KiB threshold, matching `include_bytes%` on 512–4096B generated atoms). -/
@[expose] def extRaw4000DataAtom : ObjDataAtom :=
  { id := extLarge5120DataAtomId
    debugName := "ext_raw_4000_data"
    kind := .rodata
    align := 8
    size := 4000
    bytes := fixture_bytes_chunked% 4000 29
    relocs := [] }

@[expose] def _extChunkedRelocsCode_relocs_chunk_0 : List RelocSite :=
  [ { offset := 0, kind := .call26, target := .atom chainedCalleeAtomId 0, addend := 0 } ]

@[expose] def _extChunkedRelocsCode_relocs_chunk_1 : List RelocSite :=
  [ { offset := 4, kind := .call26, target := .sym "ext_sym" false, addend := 0 } ]

/-- `CodeAtom` whose `relocs` use `elf2lean`-style `List.flatten` over `*_relocs_chunk_*`
    definitions referencing chained `*AtomId` aliases. -/
@[expose] def extChunkedRelocsCodeAtom : CodeAtom :=
  { id := chainedCodeAtomId
    debugName := "ext_chunked_relocs_fn"
    align := 4
    bytes := Arm64.leBytes32 0x94000000#32 ++ Arm64.leBytes32 0x94000000#32
    relocs := List.flatten [
      _extChunkedRelocsCode_relocs_chunk_0,
      _extChunkedRelocsCode_relocs_chunk_1
    ] }

syntax (name := fixtureRelocsChunk) "fixture_relocs_chunk% " num ppSpace num : term

meta section
open Lean Elab Term

@[term_elab fixtureRelocsChunk]
def elabFixtureRelocsChunk : TermElab := fun stx _ => do
  match stx with
  | `(fixture_relocs_chunk% $n:num $base:num) =>
    let count := n.getNat
    let start := base.getNat
    let relocTy := Lean.mkConst ``AtomSep.ObjLink.RelocSite
    let nilE := mkApp (Lean.mkConst ``List.nil [Level.zero]) relocTy
    let consE := mkApp (Lean.mkConst ``List.cons [Level.zero]) relocTy
    let mkReloc := Lean.mkConst ``AtomSep.ObjLink.RelocSite.mk
    let kindE := Lean.mkConst ``Arm64.Obj.RelocKind.abs64
    let tgtAtom := Lean.mkConst ``AtomSep.ObjLink.TargetRef.atom
    let calleeIdE := Lean.mkConst ``chainedCalleeAtomId
    let intOfNat := Lean.mkConst ``Int.ofNat
    let mut acc := nilE
    for k in [0:count] do
      let idx := start + (count - 1 - k)
      let tgt := mkApp2 tgtAtom calleeIdE (mkNatLit 0)
      let r := mkApp4 mkReloc (mkNatLit (idx * 8)) kindE tgt (mkApp intOfNat (mkNatLit idx))
      acc := mkApp2 consE r acc
    return acc
  | _ => throwUnsupportedSyntax

end

set_option maxRecDepth 20000 in
@[expose] def _extLargeRelocsData_relocs_chunk_0 : List RelocSite :=
  fixture_relocs_chunk% 256 0

set_option maxRecDepth 20000 in
@[expose] def _extLargeRelocsData_relocs_chunk_1 : List RelocSite :=
  fixture_relocs_chunk% 256 256

@[expose] def _extLargeRelocsData_relocs_chunk_2 : List RelocSite :=
  fixture_relocs_chunk% 8 512

/-- `ObjDataAtom` combining `> 4096B` chunked `bytes` with `520` relocations across nested
    `List.flatten` over `256`-entry `*_relocs_chunk_*` definitions (matching `elf2lean`'s
    `RELOC_CHUNK_SIZE = 256` layout). -/
@[expose] def extLargeRelocsDataAtom : ObjDataAtom :=
  { id := chainedTableAtomId
    debugName := "ext_large_relocs_data"
    kind := .rodata
    align := 8
    size := 5120
    bytes := fixture_bytes_chunked% 5120 41
    relocs := List.flatten [
      List.flatten [
        _extLargeRelocsData_relocs_chunk_0,
        _extLargeRelocsData_relocs_chunk_1
      ],
      _extLargeRelocsData_relocs_chunk_2
    ] }

@[expose] def extLarge38076AtomId : AtomId := ⟨"ext_fixture_38k.o", 23⟩

/-- Standalone 38,076-byte `include_bytes%`-style `cons16` chunk chain (matching large `.rodata`
    tables with non-16-byte-aligned trailing bytes). -/
@[expose] def extCert38076Bytes : List (BitVec 8) :=
  fixture_bytes_chunked% 38076 53

/-- 38,076-byte `ObjDataAtom` with an independent `include_bytes%`-style `cons16` chunk chain
    sharing identical byte contents with `extCert38076Bytes`. -/
@[expose] def extLarge38076DataAtom : ObjDataAtom :=
  { id := extLarge38076AtomId
    debugName := "ext_large_38076_table"
    kind := .rodata
    align := 8
    size := 38076
    bytes := fixture_bytes_chunked% 38076 53
    relocs := [] }

/-- 38,076-byte `ObjDataAtom` differing by 1 byte at the very end, for negative tests. -/
@[expose] def extLarge38076MismatchAtom : ObjDataAtom :=
  { id := extLarge38076AtomId
    debugName := "ext_large_38076_table"
    kind := .rodata
    align := 8
    size := 38076
    bytes := fixture_bytes_chunked% 38076 54
    relocs := [] }

end AtomSep.Testing.ReifyAtomFixture

end
