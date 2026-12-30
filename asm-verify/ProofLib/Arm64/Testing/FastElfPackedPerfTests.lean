/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.Process.StaticCarve
meta import ProofLib.Arm64.Process.StaticCarve
import Arm64.Trusted.Surface.FileBytes
import Arm64.Trusted.Surface.IncludeBytes

/-!
# Regression & Performance Tests for Algebraic `FileBytes` & Sharded Packed `elab_static_carve`

- **Layer / Role**: Untrusted regression and performance test suite (`ProofLib.Testing`).
- **Purpose & Coverage**:
  1. Single-pass `fastMatchExactLen` positive and negative checks (exact length, too-short/too-long
     length mismatches, byte mismatches, empty slices).
  2. `pack4` / `packLt4096` / `checkSliceTreePacked` positive and negative checks (wrong byte,
     wrong length, overflowing gap literal, out-of-order offset).
  3. End-to-end `elab_static_carve` on a `7,496`-byte `file_bytes%` ELF exercising both packed
     4 KiB chunks and `< 4 KiB` tail fallback (`checkSliceTreeFrom`) on boundary-straddling and
     post-boundary slices.
  4. End-to-end sharded `elab_static_carve` on a `372,040`-byte `file_bytes%` ELF (`> 128 KiB`
     of slices across multiple `PT_LOAD` segments, unaligned multi-chunk slices, multi-chunk gaps,
     and algebraic `fastCheckElfDescFor_of_with` over `e_shoff = 370824`).
-/

set_option autoImplicit false

noncomputable section

namespace ProofLib.Testing.FastElfPackedPerfTests

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Process FastElfCore

/-! ## 1. Unit Tests for `fastMatchExactLen` & `pack4` / `checkSliceTreePacked` -/

private def sampleBytes8 : List (BitVec 8) :=
  [0x10#8, 0x20#8, 0x30#8, 0x40#8, 0x50#8, 0x60#8, 0x70#8, 0x80#8]

private theorem matchExactLen_empty :
    fastMatchExactLen 0 [] sampleBytes8 = some sampleBytes8 := rfl

private theorem matchExactLen_prefix :
    fastMatchExactLen 4 [0x10#8, 0x20#8, 0x30#8, 0x40#8] sampleBytes8 =
      some [0x50#8, 0x60#8, 0x70#8, 0x80#8] := rfl

private theorem matchExactLen_wrong_len_short :
    fastMatchExactLen 3 [0x10#8, 0x20#8, 0x30#8, 0x40#8] sampleBytes8 = none := rfl

private theorem matchExactLen_wrong_len_long :
    fastMatchExactLen 5 [0x10#8, 0x20#8, 0x30#8, 0x40#8] sampleBytes8 = none := rfl

private theorem matchExactLen_wrong_byte :
    fastMatchExactLen 4 [0x10#8, 0x20#8, 0x31#8, 0x40#8] sampleBytes8 = none := rfl

private theorem pack4_ok :
    pack4 sampleBytes8 =
      PackRes.ok 0x40302010 [0x50#8, 0x60#8, 0x70#8, 0x80#8] := rfl

private theorem packLt4096_five :
    packLt4096 5 sampleBytes8 =
      PackRes.ok 0x5040302010 [0x60#8, 0x70#8, 0x80#8] := rfl

private theorem packLt4096_short_fail :
    packLt4096 9 sampleBytes8 = PackRes.fail := rfl

-- Negative checks on `checkSliceTreePacked`:
-- Zero-valued 4 KiB chunk `[0]`, 2-byte zero slice `[0#8, 0#8]` at offset 4.
private theorem packed_zero_ok :
    checkSliceTreePacked 0 [0] [0, 0] (.leaf 4 2 [0#8, 0#8]) = true := by
  exact_refl_true

private theorem packed_wrong_byte_false :
    (!checkSliceTreePacked 0 [0] [0, 0] (.leaf 4 2 [0#8, 1#8])) = true := by
  exact_refl_true

private theorem packed_wrong_len_false :
    (!checkSliceTreePacked 0 [0] [0, 0] (.leaf 4 3 [0#8, 0#8])) = true := by
  exact_refl_true

private theorem packed_overflow_gap_false :
    (!checkSliceTreePacked 0 [0] [0x1_00_00_00_00, 0] (.leaf 4 2 [0#8, 0#8])) = true := by
  exact_refl_true

private theorem packed_unsorted_false :
    (!checkSliceTreePacked 0 [0] [0, 0]
      (.node (.leaf 8 2 [0#8, 0#8]) (.leaf 4 2 [0#8, 0#8]))) = true := by
  exact_refl_true

/-! ## 2. Packed + Straddling + Tail-Fallback `elab_static_carve` (`7,496` B ELF) -/

private def nostdElf : List (BitVec 8) :=
  file_bytes% "../../../Arm64/Testing/ProcessE2E/bin/nostd_minimal.elf"
    sha256 "7192cc87a6c86e4d729cef3279750dd364f777c792eecde2178f80fafbc7f674"

private def nostdHdr : List (BitVec 8) :=
  include_bytes% "../../../Arm64/Testing/ProcessE2E/bin/nostd_minimal.elf" 0 512

private def nostdPl : LinkPlacement where
  atomAddr _ := 0#64
  gotSlot _ := 0#64

-- Slice 0: inside chunk 0 (`[0x40, 0x200)`) -> packed 4 KiB path
private def nostdS0 : List (BitVec 8) :=
  include_bytes% "../../../Arm64/Testing/ProcessE2E/bin/nostd_minimal.elf" 64 448
private theorem nostdPh0 :
    phdrMapsFileSlice nostdHdr 8 64 0x200040#64 448 4 2 = true :=
  fastPhdrMapsFileSlice_sound (by exact_refl_true)

-- Slice 1: straddles `maxPackedOff = 4096` (`[0x758, 0x1080)` = `[1880, 4224)`) -> tail fallback
private def nostdS1 : List (BitVec 8) :=
  include_bytes% "../../../Arm64/Testing/ProcessE2E/bin/nostd_minimal.elf" 1880 2344
private theorem nostdPh1 :
    phdrMapsFileSlice nostdHdr 8 1880 0x210758#64 2344 4 2 = true :=
  fastPhdrMapsFileSlice_sound (by exact_refl_true)

-- Slice 2: strictly past `maxPackedOff = 4096` (`[0x1200, 0x1600)` = `[4608, 5632)`) -> tail fallback
private def nostdS2 : List (BitVec 8) :=
  include_bytes% "../../../Arm64/Testing/ProcessE2E/bin/nostd_minimal.elf" 4608 1024
private theorem nostdPh2 :
    phdrMapsFileSlice nostdHdr 8 4608 0x211200#64 1024 4 2 = true :=
  fastPhdrMapsFileSlice_sound (by exact_refl_true)

private def nostdCfg : StaticElfConfig where
  placementConst := ``nostdPl
  hdrBytesConst := ``nostdHdr
  phdrBytesConst? := none
  phdrVaddr := 0x200040#64
  entryVaddr := 0x210758#64
  ePhnum := 8
  elfFileSize := 7496
  elfRelPath := some "../../../Arm64/Testing/ProcessE2E/bin/nostd_minimal.elf"
  entries := #[
    { vaddr := 0x200040#64, size := 448,  kind := .rawRoSlice 64   ``nostdS0 ``nostdPh0 },
    { vaddr := 0x210758#64, size := 2344, kind := .rawRoSlice 1880 ``nostdS1 ``nostdPh1 },
    { vaddr := 0x211200#64, size := 1024, kind := .rawRoSlice 4608 ``nostdS2 ``nostdPh2 }
  ]

elab_static_carve nostdMini from nostdElf using nostdCfg

/-! ## 3. Multi-Shard Packed `elab_static_carve` (`372,040` B ELF, `> 128 KiB` Carved) -/

private def exitCodesElf : List (BitVec 8) :=
  file_bytes% "../../../Arm64/Testing/ProcessE2E/bin/exit_codes.elf"
    sha256 "6f7a8c0c8555a8b8799fd36e0937c868bb0215487cb5d6c3c5a80b78a55dd4ac"

private def exitCodesHdr : List (BitVec 8) :=
  include_bytes% "../../../Arm64/Testing/ProcessE2E/bin/exit_codes.elf" 0 568

private def exitCodesPl : LinkPlacement where
  atomAddr _ := 0#64
  gotSlot _ := 0#64

-- PT_LOAD 0 (`R`, off `[0, 0x12ba4)` -> `0x200000`): small slices sharing chunk 0 + multi-chunk slice
private def ecS0 : List (BitVec 8) :=
  include_bytes% "../../../Arm64/Testing/ProcessE2E/bin/exit_codes.elf" 64 504
private theorem ecPh0 : phdrMapsFileSlice exitCodesHdr 9 64 0x200040#64 504 4 2 = true :=
  fastPhdrMapsFileSlice_sound (by exact_refl_true)

private def ecS1 : List (BitVec 8) :=
  include_bytes% "../../../Arm64/Testing/ProcessE2E/bin/exit_codes.elf" 600 900
private theorem ecPh1 : phdrMapsFileSlice exitCodesHdr 9 600 0x200258#64 900 4 2 = true :=
  fastPhdrMapsFileSlice_sound (by exact_refl_true)

private def ecS2 : List (BitVec 8) :=
  include_bytes% "../../../Arm64/Testing/ProcessE2E/bin/exit_codes.elf" 1600 18000
private theorem ecPh2 : phdrMapsFileSlice exitCodesHdr 9 1600 0x200640#64 18000 4 2 = true :=
  fastPhdrMapsFileSlice_sound (by exact_refl_true)

-- Multi-chunk gap (`[19600, 36864)` skips 4 full 4 KiB chunks via `skipChunks`)
private def ecS3 : List (BitVec 8) :=
  include_bytes% "../../../Arm64/Testing/ProcessE2E/bin/exit_codes.elf" 36864 24000
private theorem ecPh3 : phdrMapsFileSlice exitCodesHdr 9 36864 0x209000#64 24000 4 2 = true :=
  fastPhdrMapsFileSlice_sound (by exact_refl_true)

-- PT_LOAD 1 (`R E`, off `[0x12bb0, 0x584a8)` -> `0x222bb0`): unaligned multi-chunk slices > 64 KiB total
private def ecS4 : List (BitVec 8) :=
  include_bytes% "../../../Arm64/Testing/ProcessE2E/bin/exit_codes.elf" 76720 33000
private theorem ecPh4 : phdrMapsFileSlice exitCodesHdr 9 76720 0x222bb0#64 33000 4 2 = true :=
  fastPhdrMapsFileSlice_sound (by exact_refl_true)

private def ecS5 : List (BitVec 8) :=
  include_bytes% "../../../Arm64/Testing/ProcessE2E/bin/exit_codes.elf" 110000 32768
private theorem ecPh5 : phdrMapsFileSlice exitCodesHdr 9 110000 0x22adb0#64 32768 4 2 = true :=
  fastPhdrMapsFileSlice_sound (by exact_refl_true)

private def ecS6 : List (BitVec 8) :=
  include_bytes% "../../../Arm64/Testing/ProcessE2E/bin/exit_codes.elf" 160000 28000
private theorem ecPh6 : phdrMapsFileSlice exitCodesHdr 9 160000 0x237100#64 28000 4 2 = true :=
  fastPhdrMapsFileSlice_sound (by exact_refl_true)

private def ecS7 : List (BitVec 8) :=
  include_bytes% "../../../Arm64/Testing/ProcessE2E/bin/exit_codes.elf" 220000 20000
private theorem ecPh7 : phdrMapsFileSlice exitCodesHdr 9 220000 0x245b60#64 20000 4 2 = true :=
  fastPhdrMapsFileSlice_sound (by exact_refl_true)

private def exitCodesCfg : StaticElfConfig where
  placementConst := ``exitCodesPl
  hdrBytesConst := ``exitCodesHdr
  phdrBytesConst? := none
  phdrVaddr := 0x200040#64
  entryVaddr := 0x222bb0#64
  ePhnum := 9
  elfFileSize := 372040
  elfRelPath := some "../../../Arm64/Testing/ProcessE2E/bin/exit_codes.elf"
  entries := #[
    { vaddr := 0x200040#64, size := 504,   kind := .rawRoSlice 64     ``ecS0 ``ecPh0 },
    { vaddr := 0x200258#64, size := 900,   kind := .rawRoSlice 600    ``ecS1 ``ecPh1 },
    { vaddr := 0x200640#64, size := 18000, kind := .rawRoSlice 1600   ``ecS2 ``ecPh2 },
    { vaddr := 0x209000#64, size := 24000, kind := .rawRoSlice 36864  ``ecS3 ``ecPh3 },
    { vaddr := 0x222bb0#64, size := 33000, kind := .rawRoSlice 76720  ``ecS4 ``ecPh4 },
    { vaddr := 0x22adb0#64, size := 32768, kind := .rawRoSlice 110000 ``ecS5 ``ecPh5 },
    { vaddr := 0x237100#64, size := 28000, kind := .rawRoSlice 160000 ``ecS6 ``ecPh6 },
    { vaddr := 0x245b60#64, size := 20000, kind := .rawRoSlice 220000 ``ecS7 ``ecPh7 }
  ]

elab_static_carve exitCodes from exitCodesElf using exitCodesCfg

/-- Verify synthesized `parse_ok` and `carve_static` theorems compose cleanly. -/
private theorem nostdMini_and_exitCodes_parse_ok :
    (∃ img, ElfImage.parse nostdElf = .ok img ∧ img.entry = 0x210758#64) ∧
    (∃ img, ElfImage.parse exitCodesElf = .ok img ∧ img.entry = 0x222bb0#64) := by
  rcases nostdMini_parse_ok with ⟨img1, hp1, _, he1, _⟩
  rcases exitCodes_parse_ok with ⟨img2, hp2, _, he2, _⟩
  exact ⟨⟨img1, hp1, he1⟩, ⟨img2, hp2, he2⟩⟩

end ProofLib.Testing.FastElfPackedPerfTests
