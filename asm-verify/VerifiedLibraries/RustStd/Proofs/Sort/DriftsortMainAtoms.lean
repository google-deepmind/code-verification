/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.Object.PlacementTransport
public import ProofLib.Arm64.ABI.V2.FnSpecAt

/-!
# Canonical Byte-Matched `CodeAtom` Templates for Rust 1.98.1 `driftsort_main`

Defines all 13 universal comparator- and type-agnostic AArch64 `CodeAtom`s for Rust 1.98.1
`core::slice::sort::stable::driftsort_main` (built with `-C opt-level=2 -C codegen-units=1
-C relocation-model=static -C target-cpu=generic -C no-vectorize-slp -C no-vectorize-loops
-C panic=abort -C symbol-mangling-version=v0`), plus Sort-local `driftPullPlacementTarget`
placement-transport lemmas and `by decide` matchers.

Layouts covered: `1A1`, `2A1`, `2A2`, `4A4`, `8A4`, `8A8`, `16A8`, `24A8`, `32A8`, `48A8`,
`56A8`, `64A16`, and `80A8`. Each monomorphization has 6 relocations normalized to canonical
`.sym` targets (`__ruststd_drift_sort` ×2, `__ruststd_drift_no_alloc_shim`,
`__ruststd_drift_alloc`, `__ruststd_drift_dealloc`, and dead `__ruststd_drift_handle_error`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace VerifiedLibraries.RustStd.Sort

open Arm64 Arm64.Obj AtomSep AtomSep.ObjLink AtomSep.ABI.V2

/-! ## 1. Canonical Atom IDs & Symbol Names -/

@[expose] def canonDriftsortMain1A1AtomId : AtomId := ⟨"ruststd_driftsort_canon", 0⟩
@[expose] def canonDriftsortMain2A1AtomId : AtomId := ⟨"ruststd_driftsort_canon", 1⟩
@[expose] def canonDriftsortMain2A2AtomId : AtomId := ⟨"ruststd_driftsort_canon", 2⟩
@[expose] def canonDriftsortMain4A4AtomId : AtomId := ⟨"ruststd_driftsort_canon", 3⟩
@[expose] def canonDriftsortMain8A4AtomId : AtomId := ⟨"ruststd_driftsort_canon", 4⟩
@[expose] def canonDriftsortMain8A8AtomId : AtomId := ⟨"ruststd_driftsort_canon", 5⟩
@[expose] def canonDriftsortMain16A8AtomId : AtomId := ⟨"ruststd_driftsort_canon", 6⟩
@[expose] def canonDriftsortMain24A8AtomId : AtomId := ⟨"ruststd_driftsort_canon", 7⟩
@[expose] def canonDriftsortMain32A8AtomId : AtomId := ⟨"ruststd_driftsort_canon", 8⟩
@[expose] def canonDriftsortMain48A8AtomId : AtomId := ⟨"ruststd_driftsort_canon", 9⟩
@[expose] def canonDriftsortMain56A8AtomId : AtomId := ⟨"ruststd_driftsort_canon", 10⟩
@[expose] def canonDriftsortMain64A16AtomId : AtomId := ⟨"ruststd_driftsort_canon", 11⟩
@[expose] def canonDriftsortMain80A8AtomId : AtomId := ⟨"ruststd_driftsort_canon", 12⟩

@[expose] def driftSymSort : String := "__ruststd_drift_sort"
@[expose] def driftSymNoAllocShim : String := "__ruststd_drift_no_alloc_shim"
@[expose] def driftSymAlloc : String := "__ruststd_drift_alloc"
@[expose] def driftSymDealloc : String := "__ruststd_drift_dealloc"
@[expose] def driftSymHandleError : String := "__ruststd_drift_handle_error"

/-! ## 2. Canonical `driftsort_main` `CodeAtom` Templates -/

/-- Canonical `CodeAtom` (`264` B, `66` insns, `6` relocs) for Rust 1.98.1
    `core::slice::sort::stable::driftsort_main` (u8 (1B / align 1)). -/
@[expose] def driftsortMain1A1CanonAtom : CodeAtom := {
  id := ⟨"ruststd_driftsort_canon", 0⟩,
  debugName := ".text.driftsort_main_1a1",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0x08#8, 0x40#8, 0x82#8, 0x52#8,
    0x29#8, 0x04#8, 0x41#8, 0xcb#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8, 0x48#8, 0x0f#8, 0xa0#8, 0x72#8, 0xff#8, 0x03#8, 0x00#8, 0xf9#8,
    0x3f#8, 0x00#8, 0x08#8, 0xeb#8, 0x28#8, 0x30#8, 0x88#8, 0x9a#8, 0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0x08#8, 0x81#8, 0x89#8, 0x9a#8,
    0x09#8, 0x06#8, 0x80#8, 0x52#8, 0x1f#8, 0xc1#8, 0x00#8, 0xf1#8, 0x14#8, 0x81#8, 0x89#8, 0x9a#8, 0x1f#8, 0x05#8, 0x40#8, 0xf1#8,
    0xc8#8, 0x01#8, 0x00#8, 0x54#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8, 0xe2#8, 0x03#8, 0x00#8, 0x91#8, 0x03#8, 0x00#8, 0x82#8, 0x52#8,
    0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xb4#8, 0x00#8, 0xf8#8, 0xb6#8, 0xf7#8, 0x03#8, 0x1f#8, 0xaa#8,
    0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8,
    0xf8#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8,
    0x37#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc0#8, 0xfe#8, 0xff#8, 0xb4#8, 0xf6#8, 0x03#8, 0x00#8, 0xaa#8,
    0x1f#8, 0x07#8, 0x01#8, 0xf1#8, 0xe1#8, 0x03#8, 0x18#8, 0xaa#8, 0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0xe3#8, 0x03#8, 0x14#8, 0xaa#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8
  ],
  relocs := [
    { offset := 0x068, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x098, kind := .call26, target := .sym "__ruststd_drift_handle_error" false, addend := 0 },
    { offset := 0x0a4, kind := .call26, target := .sym "__ruststd_drift_no_alloc_shim" false, addend := 0 },
    { offset := 0x0b4, kind := .call26, target := .sym "__ruststd_drift_alloc" false, addend := 0 },
    { offset := 0x0dc, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x104, kind := .jump26, target := .sym "__ruststd_drift_dealloc" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`288` B, `72` insns, `6` relocs) for Rust 1.98.1
    `core::slice::sort::stable::driftsort_main` (Pod2A1 (2B / align 1)). -/
@[expose] def driftsortMain2A1CanonAtom : CodeAtom := {
  id := ⟨"ruststd_driftsort_canon", 1⟩,
  debugName := ".text.driftsort_main_2a1",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfc#8, 0x67#8, 0x01#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0x08#8, 0x20#8, 0x81#8, 0x52#8,
    0x29#8, 0x04#8, 0x41#8, 0xcb#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8, 0xa8#8, 0x07#8, 0xa0#8, 0x72#8, 0xff#8, 0x03#8, 0x00#8, 0xf9#8,
    0x3f#8, 0x00#8, 0x08#8, 0xeb#8, 0x28#8, 0x30#8, 0x88#8, 0x9a#8, 0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0x08#8, 0x81#8, 0x89#8, 0x9a#8,
    0x09#8, 0x06#8, 0x80#8, 0x52#8, 0x1f#8, 0xc1#8, 0x00#8, 0xf1#8, 0x14#8, 0x81#8, 0x89#8, 0x9a#8, 0x1f#8, 0x05#8, 0x20#8, 0xf1#8,
    0xc2#8, 0x01#8, 0x00#8, 0x54#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8, 0xe2#8, 0x03#8, 0x00#8, 0x91#8, 0x03#8, 0x00#8, 0x81#8, 0x52#8,
    0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfc#8, 0x67#8, 0x41#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x96#8, 0xfa#8, 0x7f#8, 0xd3#8, 0xc8#8, 0x02#8, 0x14#8, 0xaa#8,
    0xa8#8, 0x00#8, 0xf8#8, 0xb6#8, 0xf7#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb6#8, 0x01#8, 0x00#8, 0xb4#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0xf9#8, 0x03#8, 0x01#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x37#8, 0x00#8, 0x80#8, 0x52#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0xfe#8, 0xff#8, 0xb4#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8,
    0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0x03#8, 0x00#8, 0x00#8, 0x14#8, 0xf4#8, 0x03#8, 0x1f#8, 0xaa#8, 0x35#8, 0x00#8, 0x80#8, 0x52#8,
    0x3f#8, 0x04#8, 0x01#8, 0xf1#8, 0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0xe3#8, 0x03#8, 0x14#8, 0xaa#8, 0xe4#8, 0x27#8, 0x9f#8, 0x1a#8,
    0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x81#8, 0xfa#8, 0x7f#8, 0xd3#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfc#8, 0x67#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8
  ],
  relocs := [
    { offset := 0x068, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x0a0, kind := .call26, target := .sym "__ruststd_drift_handle_error" false, addend := 0 },
    { offset := 0x0b0, kind := .call26, target := .sym "__ruststd_drift_no_alloc_shim" false, addend := 0 },
    { offset := 0x0c0, kind := .call26, target := .sym "__ruststd_drift_alloc" false, addend := 0 },
    { offset := 0x0f4, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x11c, kind := .jump26, target := .sym "__ruststd_drift_dealloc" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`280` B, `70` insns, `6` relocs) for Rust 1.98.1
    `core::slice::sort::stable::driftsort_main` (u16 (2B / align 2)). -/
@[expose] def driftsortMain2A2CanonAtom : CodeAtom := {
  id := ⟨"ruststd_driftsort_canon", 2⟩,
  debugName := ".text.driftsort_main_2a2",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0x08#8, 0x20#8, 0x81#8, 0x52#8,
    0x29#8, 0x04#8, 0x41#8, 0xcb#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8, 0xa8#8, 0x07#8, 0xa0#8, 0x72#8, 0xff#8, 0x03#8, 0x00#8, 0xf9#8,
    0x3f#8, 0x00#8, 0x08#8, 0xeb#8, 0x28#8, 0x30#8, 0x88#8, 0x9a#8, 0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0x08#8, 0x81#8, 0x89#8, 0x9a#8,
    0x09#8, 0x06#8, 0x80#8, 0x52#8, 0x1f#8, 0xc1#8, 0x00#8, 0xf1#8, 0x15#8, 0x81#8, 0x89#8, 0x9a#8, 0x1f#8, 0x05#8, 0x20#8, 0xf1#8,
    0xc2#8, 0x01#8, 0x00#8, 0x54#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8, 0xe2#8, 0x03#8, 0x00#8, 0x91#8, 0x03#8, 0x00#8, 0x81#8, 0x52#8,
    0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xb4#8, 0xfa#8, 0x7f#8, 0xd3#8, 0xf6#8, 0x03#8, 0x1f#8, 0xaa#8,
    0xf5#8, 0x03#8, 0xf8#8, 0xb7#8, 0xe8#8, 0xf7#8, 0x7f#8, 0xb2#8, 0x9f#8, 0x02#8, 0x08#8, 0xeb#8, 0x88#8, 0x03#8, 0x00#8, 0x54#8,
    0xf7#8, 0x03#8, 0x01#8, 0xaa#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
    0x41#8, 0x00#8, 0x80#8, 0x52#8, 0x56#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x03#8, 0x17#8, 0xaa#8,
    0xf7#8, 0x03#8, 0x00#8, 0xaa#8, 0x40#8, 0x02#8, 0x00#8, 0xb4#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe3#8, 0x03#8, 0x15#8, 0xaa#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x42#8, 0x00#8, 0x80#8, 0x52#8,
    0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x068, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x0a8, kind := .call26, target := .sym "__ruststd_drift_no_alloc_shim" false, addend := 0 },
    { offset := 0x0b8, kind := .call26, target := .sym "__ruststd_drift_alloc" false, addend := 0 },
    { offset := 0x0e0, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x108, kind := .jump26, target := .sym "__ruststd_drift_dealloc" false, addend := 0 },
    { offset := 0x114, kind := .call26, target := .sym "__ruststd_drift_handle_error" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`284` B, `71` insns, `6` relocs) for Rust 1.98.1
    `core::slice::sort::stable::driftsort_main` (u32 / char (4B / align 4)). -/
@[expose] def driftsortMain4A4CanonAtom : CodeAtom := {
  id := ⟨"ruststd_driftsort_canon", 3⟩,
  debugName := ".text.driftsort_main_4a4",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0x09#8, 0x90#8, 0x90#8, 0x52#8,
    0x28#8, 0x04#8, 0x41#8, 0xcb#8, 0x0a#8, 0x06#8, 0x80#8, 0x52#8, 0xc9#8, 0x03#8, 0xa0#8, 0x72#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8,
    0xff#8, 0x03#8, 0x00#8, 0xf9#8, 0x3f#8, 0x00#8, 0x09#8, 0xeb#8, 0x29#8, 0x30#8, 0x89#8, 0x9a#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8,
    0x29#8, 0x81#8, 0x88#8, 0x9a#8, 0x3f#8, 0xc1#8, 0x00#8, 0xf1#8, 0x35#8, 0x81#8, 0x8a#8, 0x9a#8, 0x3f#8, 0x05#8, 0x10#8, 0xf1#8,
    0xc2#8, 0x01#8, 0x00#8, 0x54#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8, 0xe2#8, 0x03#8, 0x00#8, 0x91#8, 0x03#8, 0x80#8, 0x80#8, 0x52#8,
    0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x08#8, 0xfd#8, 0x7e#8, 0xd3#8, 0xb4#8, 0xf6#8, 0x7e#8, 0xd3#8,
    0xf6#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe8#8, 0x03#8, 0x00#8, 0xb5#8, 0xe8#8, 0xf3#8, 0x7e#8, 0xb2#8, 0x9f#8, 0x02#8, 0x08#8, 0xeb#8,
    0x88#8, 0x03#8, 0x00#8, 0x54#8, 0xf7#8, 0x03#8, 0x01#8, 0xaa#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x81#8, 0x00#8, 0x80#8, 0x52#8, 0x96#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x03#8, 0x00#8, 0xaa#8, 0x40#8, 0x02#8, 0x00#8, 0xb4#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8,
    0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe3#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x82#8, 0x00#8, 0x80#8, 0x52#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8,
    0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8,
    0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x068, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x0ac, kind := .call26, target := .sym "__ruststd_drift_no_alloc_shim" false, addend := 0 },
    { offset := 0x0bc, kind := .call26, target := .sym "__ruststd_drift_alloc" false, addend := 0 },
    { offset := 0x0e4, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x10c, kind := .jump26, target := .sym "__ruststd_drift_dealloc" false, addend := 0 },
    { offset := 0x118, kind := .call26, target := .sym "__ruststd_drift_handle_error" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`284` B, `71` insns, `6` relocs) for Rust 1.98.1
    `core::slice::sort::stable::driftsort_main` (Pod8A4 (8B / align 4)). -/
@[expose] def driftsortMain8A4CanonAtom : CodeAtom := {
  id := ⟨"ruststd_driftsort_canon", 4⟩,
  debugName := ".text.driftsort_main_8a4",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0x09#8, 0x48#8, 0x88#8, 0x52#8,
    0x28#8, 0x04#8, 0x41#8, 0xcb#8, 0x0a#8, 0x06#8, 0x80#8, 0x52#8, 0xe9#8, 0x01#8, 0xa0#8, 0x72#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8,
    0xff#8, 0x03#8, 0x00#8, 0xf9#8, 0x3f#8, 0x00#8, 0x09#8, 0xeb#8, 0x29#8, 0x30#8, 0x89#8, 0x9a#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8,
    0x29#8, 0x81#8, 0x88#8, 0x9a#8, 0x3f#8, 0xc1#8, 0x00#8, 0xf1#8, 0x35#8, 0x81#8, 0x8a#8, 0x9a#8, 0x3f#8, 0x05#8, 0x08#8, 0xf1#8,
    0xc2#8, 0x01#8, 0x00#8, 0x54#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8, 0xe2#8, 0x03#8, 0x00#8, 0x91#8, 0x03#8, 0x40#8, 0x80#8, 0x52#8,
    0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x08#8, 0xfd#8, 0x7d#8, 0xd3#8, 0xb4#8, 0xf2#8, 0x7d#8, 0xd3#8,
    0xf6#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe8#8, 0x03#8, 0x00#8, 0xb5#8, 0xe8#8, 0xf3#8, 0x7e#8, 0xb2#8, 0x9f#8, 0x02#8, 0x08#8, 0xeb#8,
    0x88#8, 0x03#8, 0x00#8, 0x54#8, 0xf7#8, 0x03#8, 0x01#8, 0xaa#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x81#8, 0x00#8, 0x80#8, 0x52#8, 0x96#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x03#8, 0x00#8, 0xaa#8, 0x40#8, 0x02#8, 0x00#8, 0xb4#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8,
    0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe3#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x82#8, 0x00#8, 0x80#8, 0x52#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8,
    0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8,
    0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x068, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x0ac, kind := .call26, target := .sym "__ruststd_drift_no_alloc_shim" false, addend := 0 },
    { offset := 0x0bc, kind := .call26, target := .sym "__ruststd_drift_alloc" false, addend := 0 },
    { offset := 0x0e4, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x10c, kind := .jump26, target := .sym "__ruststd_drift_dealloc" false, addend := 0 },
    { offset := 0x118, kind := .call26, target := .sym "__ruststd_drift_handle_error" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`284` B, `71` insns, `6` relocs) for Rust 1.98.1
    `core::slice::sort::stable::driftsort_main` (u64 / usize (8B / align 8)). -/
@[expose] def driftsortMain8A8CanonAtom : CodeAtom := {
  id := ⟨"ruststd_driftsort_canon", 5⟩,
  debugName := ".text.driftsort_main_8a8",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0x09#8, 0x48#8, 0x88#8, 0x52#8,
    0x28#8, 0x04#8, 0x41#8, 0xcb#8, 0x0a#8, 0x06#8, 0x80#8, 0x52#8, 0xe9#8, 0x01#8, 0xa0#8, 0x72#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8,
    0xff#8, 0x03#8, 0x00#8, 0xf9#8, 0x3f#8, 0x00#8, 0x09#8, 0xeb#8, 0x29#8, 0x30#8, 0x89#8, 0x9a#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8,
    0x29#8, 0x81#8, 0x88#8, 0x9a#8, 0x3f#8, 0xc1#8, 0x00#8, 0xf1#8, 0x35#8, 0x81#8, 0x8a#8, 0x9a#8, 0x3f#8, 0x05#8, 0x08#8, 0xf1#8,
    0xc2#8, 0x01#8, 0x00#8, 0x54#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8, 0xe2#8, 0x03#8, 0x00#8, 0x91#8, 0x03#8, 0x40#8, 0x80#8, 0x52#8,
    0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x08#8, 0xfd#8, 0x7d#8, 0xd3#8, 0xb4#8, 0xf2#8, 0x7d#8, 0xd3#8,
    0xf6#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe8#8, 0x03#8, 0x00#8, 0xb5#8, 0xe8#8, 0xef#8, 0x7d#8, 0xb2#8, 0x9f#8, 0x02#8, 0x08#8, 0xeb#8,
    0x88#8, 0x03#8, 0x00#8, 0x54#8, 0xf7#8, 0x03#8, 0x01#8, 0xaa#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x01#8, 0x01#8, 0x80#8, 0x52#8, 0x16#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x03#8, 0x00#8, 0xaa#8, 0x40#8, 0x02#8, 0x00#8, 0xb4#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8,
    0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe3#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x02#8, 0x01#8, 0x80#8, 0x52#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8,
    0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8,
    0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x068, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x0ac, kind := .call26, target := .sym "__ruststd_drift_no_alloc_shim" false, addend := 0 },
    { offset := 0x0bc, kind := .call26, target := .sym "__ruststd_drift_alloc" false, addend := 0 },
    { offset := 0x0e4, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x10c, kind := .jump26, target := .sym "__ruststd_drift_dealloc" false, addend := 0 },
    { offset := 0x118, kind := .call26, target := .sym "__ruststd_drift_handle_error" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`284` B, `71` insns, `6` relocs) for Rust 1.98.1
    `core::slice::sort::stable::driftsort_main` (Pod16A8 (16B / align 8)). -/
@[expose] def driftsortMain16A8CanonAtom : CodeAtom := {
  id := ⟨"ruststd_driftsort_canon", 6⟩,
  debugName := ".text.driftsort_main_16a8",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0x09#8, 0x24#8, 0x94#8, 0x52#8,
    0x28#8, 0x04#8, 0x41#8, 0xcb#8, 0x0a#8, 0x06#8, 0x80#8, 0x52#8, 0xe9#8, 0x00#8, 0xa0#8, 0x72#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8,
    0xff#8, 0x03#8, 0x00#8, 0xf9#8, 0x3f#8, 0x00#8, 0x09#8, 0xeb#8, 0x29#8, 0x30#8, 0x89#8, 0x9a#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8,
    0x29#8, 0x81#8, 0x88#8, 0x9a#8, 0x3f#8, 0xc1#8, 0x00#8, 0xf1#8, 0x35#8, 0x81#8, 0x8a#8, 0x9a#8, 0x3f#8, 0x05#8, 0x04#8, 0xf1#8,
    0xc2#8, 0x01#8, 0x00#8, 0x54#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8, 0xe2#8, 0x03#8, 0x00#8, 0x91#8, 0x03#8, 0x20#8, 0x80#8, 0x52#8,
    0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x08#8, 0xfd#8, 0x7c#8, 0xd3#8, 0xb4#8, 0xee#8, 0x7c#8, 0xd3#8,
    0xf6#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe8#8, 0x03#8, 0x00#8, 0xb5#8, 0xe8#8, 0xef#8, 0x7d#8, 0xb2#8, 0x9f#8, 0x02#8, 0x08#8, 0xeb#8,
    0x88#8, 0x03#8, 0x00#8, 0x54#8, 0xf7#8, 0x03#8, 0x01#8, 0xaa#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x01#8, 0x01#8, 0x80#8, 0x52#8, 0x16#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x03#8, 0x00#8, 0xaa#8, 0x40#8, 0x02#8, 0x00#8, 0xb4#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8,
    0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe3#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x02#8, 0x01#8, 0x80#8, 0x52#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8,
    0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8,
    0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x068, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x0ac, kind := .call26, target := .sym "__ruststd_drift_no_alloc_shim" false, addend := 0 },
    { offset := 0x0bc, kind := .call26, target := .sym "__ruststd_drift_alloc" false, addend := 0 },
    { offset := 0x0e4, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x10c, kind := .jump26, target := .sym "__ruststd_drift_dealloc" false, addend := 0 },
    { offset := 0x118, kind := .call26, target := .sym "__ruststd_drift_handle_error" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`304` B, `76` insns, `6` relocs) for Rust 1.98.1
    `core::slice::sort::stable::driftsort_main` (Pod24A8 (24B / align 8)). -/
@[expose] def driftsortMain24A8CanonAtom : CodeAtom := {
  id := ⟨"ruststd_driftsort_canon", 7⟩,
  debugName := ".text.driftsort_main_24a8",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfc#8, 0x67#8, 0x01#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0xa9#8, 0xc2#8, 0x82#8, 0x52#8,
    0x28#8, 0x04#8, 0x41#8, 0xcb#8, 0x0a#8, 0x06#8, 0x80#8, 0x52#8, 0xa9#8, 0x00#8, 0xa0#8, 0x72#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8,
    0xff#8, 0x03#8, 0x00#8, 0xf9#8, 0x3f#8, 0x00#8, 0x09#8, 0xeb#8, 0x29#8, 0x30#8, 0x89#8, 0x9a#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8,
    0x29#8, 0x81#8, 0x88#8, 0x9a#8, 0x3f#8, 0xc1#8, 0x00#8, 0xf1#8, 0x34#8, 0x81#8, 0x8a#8, 0x9a#8, 0x3f#8, 0xad#8, 0x02#8, 0xf1#8,
    0xc2#8, 0x01#8, 0x00#8, 0x54#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8, 0xe2#8, 0x03#8, 0x00#8, 0x91#8, 0x43#8, 0x15#8, 0x80#8, 0x52#8,
    0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfc#8, 0x67#8, 0x41#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x89#8, 0x06#8, 0x14#8, 0x8b#8, 0xea#8, 0xf3#8, 0x00#8, 0xb2#8,
    0xaa#8, 0xaa#8, 0xe0#8, 0xf2#8, 0x36#8, 0xf1#8, 0x7d#8, 0xd3#8, 0x1f#8, 0x01#8, 0x0a#8, 0xeb#8, 0xa9#8, 0x00#8, 0x00#8, 0x54#8,
    0xf7#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xb6#8, 0x01#8, 0x00#8, 0xb4#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0xf9#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x01#8, 0x01#8, 0x80#8, 0x52#8, 0x17#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xa0#8, 0xfe#8, 0xff#8, 0xb4#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8,
    0x03#8, 0x00#8, 0x00#8, 0x14#8, 0xf4#8, 0x03#8, 0x1f#8, 0xaa#8, 0x15#8, 0x01#8, 0x80#8, 0x52#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8,
    0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0xe3#8, 0x03#8, 0x14#8, 0xaa#8, 0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0x06#8, 0x14#8, 0x8b#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0x02#8, 0x01#8, 0x80#8, 0x52#8,
    0x01#8, 0xf1#8, 0x7d#8, 0xd3#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfc#8, 0x67#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8
  ],
  relocs := [
    { offset := 0x068, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x0ac, kind := .call26, target := .sym "__ruststd_drift_handle_error" false, addend := 0 },
    { offset := 0x0bc, kind := .call26, target := .sym "__ruststd_drift_no_alloc_shim" false, addend := 0 },
    { offset := 0x0cc, kind := .call26, target := .sym "__ruststd_drift_alloc" false, addend := 0 },
    { offset := 0x100, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x12c, kind := .jump26, target := .sym "__ruststd_drift_dealloc" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`284` B, `71` insns, `6` relocs) for Rust 1.98.1
    `core::slice::sort::stable::driftsort_main` (Pod32A8 (32B / align 8)). -/
@[expose] def driftsortMain32A8CanonAtom : CodeAtom := {
  id := ⟨"ruststd_driftsort_canon", 8⟩,
  debugName := ".text.driftsort_main_32a8",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0x09#8, 0x12#8, 0x9a#8, 0x52#8,
    0x28#8, 0x04#8, 0x41#8, 0xcb#8, 0x0a#8, 0x06#8, 0x80#8, 0x52#8, 0x69#8, 0x00#8, 0xa0#8, 0x72#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8,
    0xff#8, 0x03#8, 0x00#8, 0xf9#8, 0x3f#8, 0x00#8, 0x09#8, 0xeb#8, 0x29#8, 0x30#8, 0x89#8, 0x9a#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8,
    0x29#8, 0x81#8, 0x88#8, 0x9a#8, 0x3f#8, 0xc1#8, 0x00#8, 0xf1#8, 0x35#8, 0x81#8, 0x8a#8, 0x9a#8, 0x3f#8, 0x05#8, 0x02#8, 0xf1#8,
    0xc2#8, 0x01#8, 0x00#8, 0x54#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8, 0xe2#8, 0x03#8, 0x00#8, 0x91#8, 0x03#8, 0x10#8, 0x80#8, 0x52#8,
    0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x08#8, 0xfd#8, 0x7b#8, 0xd3#8, 0xb4#8, 0xea#8, 0x7b#8, 0xd3#8,
    0xf6#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe8#8, 0x03#8, 0x00#8, 0xb5#8, 0xe8#8, 0xef#8, 0x7d#8, 0xb2#8, 0x9f#8, 0x02#8, 0x08#8, 0xeb#8,
    0x88#8, 0x03#8, 0x00#8, 0x54#8, 0xf7#8, 0x03#8, 0x01#8, 0xaa#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x01#8, 0x01#8, 0x80#8, 0x52#8, 0x16#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x03#8, 0x00#8, 0xaa#8, 0x40#8, 0x02#8, 0x00#8, 0xb4#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8,
    0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe3#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x02#8, 0x01#8, 0x80#8, 0x52#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8,
    0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8,
    0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x068, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x0ac, kind := .call26, target := .sym "__ruststd_drift_no_alloc_shim" false, addend := 0 },
    { offset := 0x0bc, kind := .call26, target := .sym "__ruststd_drift_alloc" false, addend := 0 },
    { offset := 0x0e4, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x10c, kind := .jump26, target := .sym "__ruststd_drift_dealloc" false, addend := 0 },
    { offset := 0x118, kind := .call26, target := .sym "__ruststd_drift_handle_error" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`304` B, `76` insns, `6` relocs) for Rust 1.98.1
    `core::slice::sort::stable::driftsort_main` (Pod48A8 (48B / align 8)). -/
@[expose] def driftsortMain48A8CanonAtom : CodeAtom := {
  id := ⟨"ruststd_driftsort_canon", 9⟩,
  debugName := ".text.driftsort_main_48a8",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfc#8, 0x67#8, 0x01#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0x49#8, 0x61#8, 0x91#8, 0x52#8,
    0x28#8, 0x04#8, 0x41#8, 0xcb#8, 0x0a#8, 0x06#8, 0x80#8, 0x52#8, 0x49#8, 0x00#8, 0xa0#8, 0x72#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8,
    0xff#8, 0x03#8, 0x00#8, 0xf9#8, 0x3f#8, 0x00#8, 0x09#8, 0xeb#8, 0x29#8, 0x30#8, 0x89#8, 0x9a#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8,
    0x29#8, 0x81#8, 0x88#8, 0x9a#8, 0x3f#8, 0xc1#8, 0x00#8, 0xf1#8, 0x34#8, 0x81#8, 0x8a#8, 0x9a#8, 0x3f#8, 0x59#8, 0x01#8, 0xf1#8,
    0xc2#8, 0x01#8, 0x00#8, 0x54#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8, 0xe2#8, 0x03#8, 0x00#8, 0x91#8, 0xa3#8, 0x0a#8, 0x80#8, 0x52#8,
    0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfc#8, 0x67#8, 0x41#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x89#8, 0x06#8, 0x14#8, 0x8b#8, 0xea#8, 0xf3#8, 0x01#8, 0xb2#8,
    0x4a#8, 0x55#8, 0xe0#8, 0xf2#8, 0x36#8, 0xed#8, 0x7c#8, 0xd3#8, 0x1f#8, 0x01#8, 0x0a#8, 0xeb#8, 0xa9#8, 0x00#8, 0x00#8, 0x54#8,
    0xf7#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xb6#8, 0x01#8, 0x00#8, 0xb4#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0xf9#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x01#8, 0x01#8, 0x80#8, 0x52#8, 0x17#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xa0#8, 0xfe#8, 0xff#8, 0xb4#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8,
    0x03#8, 0x00#8, 0x00#8, 0x14#8, 0xf4#8, 0x03#8, 0x1f#8, 0xaa#8, 0x15#8, 0x01#8, 0x80#8, 0x52#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8,
    0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0xe3#8, 0x03#8, 0x14#8, 0xaa#8, 0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0x06#8, 0x14#8, 0x8b#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0x02#8, 0x01#8, 0x80#8, 0x52#8,
    0x01#8, 0xed#8, 0x7c#8, 0xd3#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfc#8, 0x67#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8
  ],
  relocs := [
    { offset := 0x068, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x0ac, kind := .call26, target := .sym "__ruststd_drift_handle_error" false, addend := 0 },
    { offset := 0x0bc, kind := .call26, target := .sym "__ruststd_drift_no_alloc_shim" false, addend := 0 },
    { offset := 0x0cc, kind := .call26, target := .sym "__ruststd_drift_alloc" false, addend := 0 },
    { offset := 0x100, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x12c, kind := .jump26, target := .sym "__ruststd_drift_dealloc" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`312` B, `78` insns, `6` relocs) for Rust 1.98.1
    `core::slice::sort::stable::driftsort_main` (Pod56A8 (56B / align 8)). -/
@[expose] def driftsortMain56A8CanonAtom : CodeAtom := {
  id := ⟨"ruststd_driftsort_canon", 10⟩,
  debugName := ".text.driftsort_main_56a8",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfc#8, 0x67#8, 0x01#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0x29#8, 0xc1#8, 0x85#8, 0x52#8,
    0x28#8, 0x04#8, 0x41#8, 0xcb#8, 0x0a#8, 0x06#8, 0x80#8, 0x52#8, 0x49#8, 0x00#8, 0xa0#8, 0x72#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8,
    0xff#8, 0x03#8, 0x00#8, 0xf9#8, 0x3f#8, 0x00#8, 0x09#8, 0xeb#8, 0x29#8, 0x30#8, 0x89#8, 0x9a#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8,
    0x29#8, 0x81#8, 0x88#8, 0x9a#8, 0x3f#8, 0xc1#8, 0x00#8, 0xf1#8, 0x34#8, 0x81#8, 0x8a#8, 0x9a#8, 0x3f#8, 0x29#8, 0x01#8, 0xf1#8,
    0xc2#8, 0x01#8, 0x00#8, 0x54#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8, 0xe2#8, 0x03#8, 0x00#8, 0x91#8, 0x23#8, 0x09#8, 0x80#8, 0x52#8,
    0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfc#8, 0x67#8, 0x41#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x2a#8, 0x49#8, 0x92#8, 0xd2#8, 0x89#8, 0xe6#8, 0x7a#8, 0xd3#8,
    0x8a#8, 0x24#8, 0xa9#8, 0xf2#8, 0x4a#8, 0x92#8, 0xc4#8, 0xf2#8, 0x36#8, 0x0d#8, 0x14#8, 0xcb#8, 0x2a#8, 0x49#8, 0xe0#8, 0xf2#8,
    0x1f#8, 0x01#8, 0x0a#8, 0xeb#8, 0xa9#8, 0x00#8, 0x00#8, 0x54#8, 0xf7#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb6#8, 0x01#8, 0x00#8, 0xb4#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8,
    0xf9#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x01#8, 0x01#8, 0x80#8, 0x52#8,
    0x17#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0xfe#8, 0xff#8, 0xb4#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x19#8, 0xaa#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0x03#8, 0x00#8, 0x00#8, 0x14#8, 0xf4#8, 0x03#8, 0x1f#8, 0xaa#8,
    0x15#8, 0x01#8, 0x80#8, 0x52#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8, 0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0xe3#8, 0x03#8, 0x14#8, 0xaa#8,
    0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0xe6#8, 0x7a#8, 0xd3#8,
    0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0x02#8, 0x01#8, 0x80#8, 0x52#8, 0x01#8, 0x0d#8, 0x14#8, 0xcb#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfc#8, 0x67#8, 0x41#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8
  ],
  relocs := [
    { offset := 0x068, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x0b4, kind := .call26, target := .sym "__ruststd_drift_handle_error" false, addend := 0 },
    { offset := 0x0c4, kind := .call26, target := .sym "__ruststd_drift_no_alloc_shim" false, addend := 0 },
    { offset := 0x0d4, kind := .call26, target := .sym "__ruststd_drift_alloc" false, addend := 0 },
    { offset := 0x108, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x134, kind := .jump26, target := .sym "__ruststd_drift_dealloc" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`284` B, `71` insns, `6` relocs) for Rust 1.98.1
    `core::slice::sort::stable::driftsort_main` (Pod64A16 (64B / align 16)). -/
@[expose] def driftsortMain64A16CanonAtom : CodeAtom := {
  id := ⟨"ruststd_driftsort_canon", 11⟩,
  debugName := ".text.driftsort_main_64a16",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0x09#8, 0x09#8, 0x9d#8, 0x52#8,
    0x28#8, 0x04#8, 0x41#8, 0xcb#8, 0x0a#8, 0x06#8, 0x80#8, 0x52#8, 0x29#8, 0x00#8, 0xa0#8, 0x72#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8,
    0xff#8, 0x03#8, 0x00#8, 0xf9#8, 0x3f#8, 0x00#8, 0x09#8, 0xeb#8, 0x29#8, 0x30#8, 0x89#8, 0x9a#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8,
    0x29#8, 0x81#8, 0x88#8, 0x9a#8, 0x3f#8, 0xc1#8, 0x00#8, 0xf1#8, 0x35#8, 0x81#8, 0x8a#8, 0x9a#8, 0x3f#8, 0x05#8, 0x01#8, 0xf1#8,
    0xc2#8, 0x01#8, 0x00#8, 0x54#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8, 0xe2#8, 0x03#8, 0x00#8, 0x91#8, 0x03#8, 0x08#8, 0x80#8, 0x52#8,
    0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x08#8, 0xfd#8, 0x7a#8, 0xd3#8, 0xb4#8, 0xe6#8, 0x7a#8, 0xd3#8,
    0xf6#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe8#8, 0x03#8, 0x00#8, 0xb5#8, 0xe8#8, 0xeb#8, 0x7c#8, 0xb2#8, 0x9f#8, 0x02#8, 0x08#8, 0xeb#8,
    0x88#8, 0x03#8, 0x00#8, 0x54#8, 0xf7#8, 0x03#8, 0x01#8, 0xaa#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x01#8, 0x02#8, 0x80#8, 0x52#8, 0x16#8, 0x02#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe1#8, 0x03#8, 0x17#8, 0xaa#8, 0xf7#8, 0x03#8, 0x00#8, 0xaa#8, 0x40#8, 0x02#8, 0x00#8, 0xb4#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8,
    0xe0#8, 0x03#8, 0x18#8, 0xaa#8, 0xe2#8, 0x03#8, 0x17#8, 0xaa#8, 0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe3#8, 0x03#8, 0x15#8, 0xaa#8,
    0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x02#8, 0x02#8, 0x80#8, 0x52#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xfc#8, 0x0b#8, 0x40#8, 0xf9#8,
    0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8,
    0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x068, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x0ac, kind := .call26, target := .sym "__ruststd_drift_no_alloc_shim" false, addend := 0 },
    { offset := 0x0bc, kind := .call26, target := .sym "__ruststd_drift_alloc" false, addend := 0 },
    { offset := 0x0e4, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x10c, kind := .jump26, target := .sym "__ruststd_drift_dealloc" false, addend := 0 },
    { offset := 0x118, kind := .call26, target := .sym "__ruststd_drift_handle_error" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`304` B, `76` insns, `6` relocs) for Rust 1.98.1
    `core::slice::sort::stable::driftsort_main` (Pod80A8 (80B / align 8)). -/
@[expose] def driftsortMain80A8CanonAtom : CodeAtom := {
  id := ⟨"ruststd_driftsort_canon", 12⟩,
  debugName := ".text.driftsort_main_80a8",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0xfc#8, 0x67#8, 0x01#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xff#8, 0x07#8, 0x40#8, 0xd1#8, 0x09#8, 0xd4#8, 0x90#8, 0x52#8,
    0x28#8, 0x04#8, 0x41#8, 0xcb#8, 0x0a#8, 0x06#8, 0x80#8, 0x52#8, 0x29#8, 0x00#8, 0xa0#8, 0x72#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8,
    0xff#8, 0x03#8, 0x00#8, 0xf9#8, 0x3f#8, 0x00#8, 0x09#8, 0xeb#8, 0x29#8, 0x30#8, 0x89#8, 0x9a#8, 0x3f#8, 0x01#8, 0x08#8, 0xeb#8,
    0x29#8, 0x81#8, 0x88#8, 0x9a#8, 0x3f#8, 0xc1#8, 0x00#8, 0xf1#8, 0x34#8, 0x81#8, 0x8a#8, 0x9a#8, 0x3f#8, 0xd1#8, 0x00#8, 0xf1#8,
    0xc2#8, 0x01#8, 0x00#8, 0x54#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8, 0xe2#8, 0x03#8, 0x00#8, 0x91#8, 0x63#8, 0x06#8, 0x80#8, 0x52#8,
    0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfc#8, 0x67#8, 0x41#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x89#8, 0x0a#8, 0x14#8, 0x8b#8, 0xea#8, 0xe7#8, 0x01#8, 0xb2#8,
    0x2a#8, 0x33#8, 0xe0#8, 0xf2#8, 0x36#8, 0xed#8, 0x7c#8, 0xd3#8, 0x1f#8, 0x01#8, 0x0a#8, 0xeb#8, 0xa9#8, 0x00#8, 0x00#8, 0x54#8,
    0xf7#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xb6#8, 0x01#8, 0x00#8, 0xb4#8, 0xf8#8, 0x03#8, 0x00#8, 0xaa#8, 0xf9#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x01#8, 0x01#8, 0x80#8, 0x52#8, 0x17#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xa0#8, 0xfe#8, 0xff#8, 0xb4#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0xe1#8, 0x03#8, 0x19#8, 0xaa#8, 0xe0#8, 0x03#8, 0x18#8, 0xaa#8,
    0x03#8, 0x00#8, 0x00#8, 0x14#8, 0xf4#8, 0x03#8, 0x1f#8, 0xaa#8, 0x15#8, 0x01#8, 0x80#8, 0x52#8, 0x3f#8, 0x04#8, 0x01#8, 0xf1#8,
    0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0xe3#8, 0x03#8, 0x14#8, 0xaa#8, 0xe4#8, 0x27#8, 0x9f#8, 0x1a#8, 0xe5#8, 0x03#8, 0x13#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x88#8, 0x0a#8, 0x14#8, 0x8b#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0x02#8, 0x01#8, 0x80#8, 0x52#8,
    0x01#8, 0xed#8, 0x7c#8, 0xd3#8, 0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8, 0xf6#8, 0x57#8, 0x43#8, 0xa9#8,
    0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfc#8, 0x67#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8
  ],
  relocs := [
    { offset := 0x068, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x0ac, kind := .call26, target := .sym "__ruststd_drift_handle_error" false, addend := 0 },
    { offset := 0x0bc, kind := .call26, target := .sym "__ruststd_drift_no_alloc_shim" false, addend := 0 },
    { offset := 0x0cc, kind := .call26, target := .sym "__ruststd_drift_alloc" false, addend := 0 },
    { offset := 0x100, kind := .call26, target := .sym "__ruststd_drift_sort" false, addend := 0 },
    { offset := 0x12c, kind := .jump26, target := .sym "__ruststd_drift_dealloc" false, addend := 0 }
  ]
}

/-! ## 3. Sort-Local `TargetRef` Pullback & Generic Transport Lemmas -/

/-- Whether a `TargetRef` is definitely non-weak (an `.atom` reference or strong `.sym`). -/
@[expose] def driftTargetRefNonWeak : TargetRef → Bool
  | .atom _ _ => true
  | .sym _ wk => !wk

/-- Rewrite `.sym`-targeted relocations through an arbitrary `String → TargetRef` map
    (supporting both `.atom` and `.sym` targets in concrete binaries). -/
@[expose] def driftRemapRelocTarget (symToTarget : String → TargetRef) (r : RelocSite) : RelocSite :=
  match r.target with
  | .sym s _ => { r with target := symToTarget s }
  | .atom _ _ => r

/-- Pull a concrete `LinkPlacement` back onto a canonical atom ID and canonical `.sym` names,
    resolving each canonical symbol `s` via `pl.targetBase (symToTarget s)` and preserving
    the concrete atom's address and veneer table. -/
@[expose] def driftPullPlacementTarget (pl : LinkPlacement) (canonId realId : AtomId)
    (symToTarget : String → TargetRef) : LinkPlacement where
  atomAddr id := if id == canonId then pl.atomAddr realId else pl.atomAddr id
  symAddr s := pl.targetBase (symToTarget s)
  undefWeak s := pl.isUndefWeakTarget (symToTarget s)
  gotSlot := pl.gotSlot
  veneerAt id off := if id == canonId then pl.veneerAt realId off else pl.veneerAt id off

@[simp] theorem driftPullPlacementTarget_atomAddr_self (pl : LinkPlacement) (canonId realId : AtomId)
    (symToTarget : String → TargetRef) :
    (driftPullPlacementTarget pl canonId realId symToTarget).atomAddr canonId = pl.atomAddr realId := by
  simp [driftPullPlacementTarget]

@[simp] theorem driftPullPlacementTarget_symAddr (pl : LinkPlacement) (canonId realId : AtomId)
    (symToTarget : String → TargetRef) (s : String) :
    (driftPullPlacementTarget pl canonId realId symToTarget).symAddr s =
      pl.targetBase (symToTarget s) := rfl

@[simp] theorem driftPullPlacementTarget_resolveTarget_sym (pl : LinkPlacement) (canonId realId : AtomId)
    (symToTarget : String → TargetRef) (s : String) (wk : Bool) (addend : Int) :
    (driftPullPlacementTarget pl canonId realId symToTarget).resolveTarget (.sym s wk) addend =
      pl.resolveTarget (symToTarget s) addend := rfl

@[simp] theorem driftPullPlacementTarget_veneerAt_self (pl : LinkPlacement) (canonId realId : AtomId)
    (symToTarget : String → TargetRef) (off : Nat) :
    (driftPullPlacementTarget pl canonId realId symToTarget).veneerAt canonId off =
      pl.veneerAt realId off := by
  simp [driftPullPlacementTarget]

/-- Generic decidable (`by decide`) byte, relocation, alignment, and non-weak matcher for a
    canonical `.sym`-reloc atom under `driftRemapRelocTarget`. -/
@[expose] def isDriftTargetMapAtom (canon atom : CodeAtom)
    (symToTarget : String → TargetRef) : Bool :=
  atom.bytes == canon.bytes &&
  atom.relocs == canon.relocs.map (driftRemapRelocTarget symToTarget) &&
  (Nat.max atom.align 4 % 4 == 0) &&
  atom.relocs.all (fun r => driftTargetRefNonWeak r.target)

private theorem drift_isUndefWeakTarget_false_of_nonWeak (pl : LinkPlacement) {t : TargetRef}
    (h : driftTargetRefNonWeak t = true) : pl.isUndefWeakTarget t = false := by
  cases t with
  | atom _ _ => rfl
  | sym _ wk => cases wk <;> simp [driftTargetRefNonWeak, LinkPlacement.isUndefWeakTarget] at h ⊢

private theorem drift_listForall₂_map_left_relocCompat {pl : LinkPlacement}
    {canonId realId : AtomId} {symToTarget : String → TargetRef} :
    ∀ {rs : List RelocSite},
      (∀ r ∈ rs, (match r.target with | .sym _ false => true | _ => false) = true) →
      (∀ r ∈ rs, r.kind.isGotOrTlsIe = false) →
      (∀ r ∈ rs, driftTargetRefNonWeak (driftRemapRelocTarget symToTarget r).target = true) →
      ListForall₂
        (RelocCompat pl (driftPullPlacementTarget pl canonId realId symToTarget) realId canonId)
        (rs.map (driftRemapRelocTarget symToTarget)) rs
  | [], _, _, _ => .nil
  | r :: rs, hsym, hng, hnw => by
    refine .cons ?_ (drift_listForall₂_map_left_relocCompat
      (fun x hx => hsym x (List.mem_cons_of_mem _ hx))
      (fun x hx => hng x (List.mem_cons_of_mem _ hx))
      (fun x hx => hnw x (List.mem_cons_of_mem _ hx)))
    have hrSym := hsym r List.mem_cons_self
    have hrNg := hng r List.mem_cons_self
    have hrNw := hnw r List.mem_cons_self
    cases ht : r.target with
    | atom _ _ => simp [ht] at hrSym
    | sym s wk =>
      cases wk with
      | true => simp [ht] at hrSym
      | false =>
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [driftRemapRelocTarget, ht]
        · simp [driftRemapRelocTarget, ht]
        · simp [driftRemapRelocTarget, ht, driftPullPlacementTarget_resolveTarget_sym]
        · intro _
          simp only [driftRemapRelocTarget, ht] at hrNw ⊢
          exact ⟨drift_isUndefWeakTarget_false_of_nonWeak pl hrNw,
            (driftPullPlacementTarget_veneerAt_self pl canonId realId symToTarget r.offset).symm⟩
        · intro hgot
          simp [driftRemapRelocTarget, ht, hrNg] at hgot

/-- Generic `CodeAtomLoaded` transport from a concrete atom matching a canonical `.sym`-reloc
    atom via `driftRemapRelocTarget symToTarget` onto `driftPullPlacementTarget`. -/
theorem codeAtomLoaded_of_driftTargetMap_match {real canon : CodeAtom} {pl : LinkPlacement}
    {symToTarget : String → TargetRef}
    (halignCanon : canon.align = 4)
    (halign : Nat.max real.align 4 % 4 = 0)
    (hbytes : real.bytes = canon.bytes)
    (hrels : real.relocs = canon.relocs.map (driftRemapRelocTarget symToTarget))
    (hsym : canon.relocs.all (fun r => match r.target with | .sym _ false => true | _ => false) = true)
    (hng : canon.relocs.all (fun r => !r.kind.isGotOrTlsIe) = true)
    (hnw : real.relocs.all (fun r => driftTargetRefNonWeak r.target) = true)
    (hpairs : relocPairTargetsAgree real.relocs canon.relocs = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded canon (driftPullPlacementTarget pl canon.id real.id symToTarget) := by
  have halign' : Nat.max real.align 4 % Nat.max canon.align 4 = 0 := by
    simpa [halignCanon] using halign
  have hcompat : ListForall₂
      (RelocCompat pl (driftPullPlacementTarget pl canon.id real.id symToTarget) real.id canon.id)
      real.relocs canon.relocs := by
    rw [hrels]
    refine drift_listForall₂_map_left_relocCompat
      (List.all_eq_true.mp hsym)
      (fun r hr => by simpa using List.all_eq_true.mp hng r hr)
      (fun r hr => List.all_eq_true.mp hnw (driftRemapRelocTarget symToTarget r)
        (by rw [hrels]; exact List.mem_map_of_mem hr))
  exact CodeAtomLoaded.transport halign' hbytes
    (driftPullPlacementTarget_atomAddr_self pl canon.id real.id symToTarget).symm hcompat hpairs

/-- Generic `AtomVeneersLoaded` transport from `AtomVeneersLoaded real pl` onto
    `driftPullPlacementTarget pl canon.id real.id symToTarget`. -/
theorem atomVeneersLoaded_of_driftTargetMap_match {real canon : CodeAtom} {pl : LinkPlacement}
    {symToTarget : String → TargetRef}
    (hrels : real.relocs = canon.relocs.map (driftRemapRelocTarget symToTarget))
    (hsym : canon.relocs.all (fun r => match r.target with | .sym _ false => true | _ => false) = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded canon (driftPullPlacementTarget pl canon.id real.id symToTarget) := by
  unfold AtomVeneersLoaded
  refine pers_mono (sepForall_intro fun r => sepForall_intro fun v => sepImp_intro ?_)
  refine pure_sepConj_elim_right fun ⟨hmem, hkind, hven⟩ => ?_
  have hrSym := List.all_eq_true.mp hsym r hmem
  cases ht : r.target with
  | atom _ _ => simp [ht] at hrSym
  | sym s wk =>
    cases wk with
    | true => simp [ht] at hrSym
    | false =>
      have hmem' : driftRemapRelocTarget symToTarget r ∈ real.relocs := by
        rw [hrels]; exact List.mem_map_of_mem hmem
      have hkind' : (driftRemapRelocTarget symToTarget r).kind = .call26 ∨
          (driftRemapRelocTarget symToTarget r).kind = .jump26 := by
        simpa [driftRemapRelocTarget, ht] using hkind
      have hven' : pl.veneerAt real.id (driftRemapRelocTarget symToTarget r).offset = some v := by
        simpa [driftPullPlacementTarget, driftRemapRelocTarget, ht] using hven
      have hres : (driftPullPlacementTarget pl canon.id real.id symToTarget).resolveTarget (.sym s false) r.addend =
          pl.resolveTarget (driftRemapRelocTarget symToTarget r).target (driftRemapRelocTarget symToTarget r).addend := by
        simp [driftRemapRelocTarget, ht, driftPullPlacementTarget_resolveTarget_sym]
      rw [hres]
      let rr := driftRemapRelocTarget symToTarget r
      have h1 :
          (∀ₛ (r0 : RelocSite) (v0 : BitVec 64),
            ⌜r0 ∈ real.relocs ∧ (r0.kind = .call26 ∨ r0.kind = .jump26) ∧
             pl.veneerAt real.id r0.offset = some v0⌝ -∗
            (⌜v0.toNat % 4 = 0⌝ ∗ VeneerLoaded v0 (pl.resolveTarget r0.target r0.addend))) ⊢
          (⌜rr ∈ real.relocs ∧ (rr.kind = .call26 ∨ rr.kind = .jump26) ∧
            pl.veneerAt real.id rr.offset = some v⌝ -∗
           (⌜v.toNat % 4 = 0⌝ ∗ VeneerLoaded v (pl.resolveTarget rr.target rr.addend))) :=
        Entails.trans (sepForall_elim _ rr) (sepForall_elim _ v)
      exact Entails.trans h1 (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (Entails.trans (sepConj_mono_right _ (pure_intro ⟨hmem', hkind', hven'⟩))
          (sepImp_mp _ _)))

/-- Construct `AtomVeneersLoaded canon (driftPullPlacementTarget ...)` directly from per-site
    `pl.veneerAt realId off = none` hypotheses. -/
theorem atomVeneersLoaded_of_driftTargetMap_no_veneers {canon : CodeAtom} {pl : LinkPlacement}
    {realId : AtomId} {symToTarget : String → TargetRef} (ctx : SepProp)
    (hven : ∀ r ∈ canon.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      pl.veneerAt realId r.offset = none) :
    ctx ⊢ AtomVeneersLoaded canon (driftPullPlacementTarget pl canon.id realId symToTarget) :=
  Entails.trans (affine_elim ctx)
    (atomVeneersLoaded_of_relocs fun r hr hk => by
      simpa [driftPullPlacementTarget] using hven r hr hk)

/-- Construct `AtomVeneersLoaded canon (driftPullPlacementTarget ...)` from a uniform
    `∀ off, pl.veneerAt realId off = none` hypothesis. -/
theorem atomVeneersLoaded_of_driftTargetMap_all_no_veneers {canon : CodeAtom} {pl : LinkPlacement}
    {realId : AtomId} {symToTarget : String → TargetRef} (ctx : SepProp)
    (hven : ∀ off, pl.veneerAt realId off = none) :
    ctx ⊢ AtomVeneersLoaded canon (driftPullPlacementTarget pl canon.id realId symToTarget) :=
  atomVeneersLoaded_of_driftTargetMap_no_veneers ctx (fun r _ _ => hven r.offset)

/-- When a canonical atom has no relaxable pair heads (`adrp` / `adrpGot`),
    `relocPairTargetsAgree` holds automatically under `driftRemapRelocTarget`. -/
theorem drift_relocPairTargetsAgree_of_no_relaxPair {rs : List RelocSite}
    {symToTarget : String → TargetRef}
    (hno : rs.all (fun r => !isRelaxPairHead r.kind) = true) :
    relocPairTargetsAgree (rs.map (driftRemapRelocTarget symToTarget)) rs = true := by
  unfold relocPairTargetsAgree
  rw [List.all_eq_true]
  intro p hp
  have hmem : ∃ r ∈ rs, p = (driftRemapRelocTarget symToTarget r, r) := by
    clear hno
    induction rs with
    | nil => cases hp
    | cons x xs ih =>
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | htail
      · exact ⟨x, List.mem_cons_self, rfl⟩
      · rcases ih htail with ⟨r, hr, rfl⟩
        exact ⟨r, List.mem_cons_of_mem _ hr, rfl⟩
  rcases hmem with ⟨r, hr, rfl⟩
  have h1 := List.all_eq_true.mp hno r hr
  simp only [Bool.not_eq_true'] at h1
  cases ht : r.target <;> simp [driftRemapRelocTarget, ht, h1]

/-! ## 4. `driftsort_main` Targets, Matchers, & Specialized Transport Lemmas -/

/-- Relocation targets for any crate-emitted `core::slice::sort::stable::driftsort_main` atom. -/
structure DriftsortMainTargets where
  driftSortTarget : TargetRef
  noAllocShimTarget : TargetRef
  allocTarget : TargetRef
  deallocTarget : TargetRef
  handleErrorTarget : TargetRef

/-- Map canonical `driftsort_main` symbol names to concrete `TargetRef`s. -/
@[expose] def DriftsortMainTargets.symMap (t : DriftsortMainTargets) (s : String) : TargetRef :=
  if s == driftSymSort then t.driftSortTarget
  else if s == driftSymNoAllocShim then t.noAllocShimTarget
  else if s == driftSymAlloc then t.allocTarget
  else if s == driftSymDealloc then t.deallocTarget
  else if s == driftSymHandleError then t.handleErrorTarget
  else .sym s false

/-- Decidable (`by decide`) matcher for `driftsort_main` (`1A1`, `u8`). -/
@[expose] def isDriftsortMain1A1Atom (atom : CodeAtom) (t : DriftsortMainTargets) : Bool :=
  isDriftTargetMapAtom driftsortMain1A1CanonAtom atom t.symMap

theorem codeAtomLoaded_of_isDriftsortMain1A1Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain1A1Atom atom t = true) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded driftsortMain1A1CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain1A1AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain1A1Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨hbytes, hrels⟩, halign⟩, hnw⟩
  exact codeAtomLoaded_of_driftTargetMap_match rfl halign hbytes hrels
    (by decide) (by decide) hnw
    (by rw [hrels]; exact drift_relocPairTargetsAgree_of_no_relaxPair (by decide))

theorem atomVeneersLoaded_of_isDriftsortMain1A1Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain1A1Atom atom t = true) :
    AtomVeneersLoaded atom pl ⊢
      AtomVeneersLoaded driftsortMain1A1CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain1A1AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain1A1Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  exact atomVeneersLoaded_of_driftTargetMap_match hmatch.1.1.2 (by decide)

/-- Decidable (`by decide`) matcher for `driftsort_main` (`2A1`, `Pod2A1`). -/
@[expose] def isDriftsortMain2A1Atom (atom : CodeAtom) (t : DriftsortMainTargets) : Bool :=
  isDriftTargetMapAtom driftsortMain2A1CanonAtom atom t.symMap

theorem codeAtomLoaded_of_isDriftsortMain2A1Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain2A1Atom atom t = true) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded driftsortMain2A1CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain2A1AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain2A1Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨hbytes, hrels⟩, halign⟩, hnw⟩
  exact codeAtomLoaded_of_driftTargetMap_match rfl halign hbytes hrels
    (by decide) (by decide) hnw
    (by rw [hrels]; exact drift_relocPairTargetsAgree_of_no_relaxPair (by decide))

theorem atomVeneersLoaded_of_isDriftsortMain2A1Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain2A1Atom atom t = true) :
    AtomVeneersLoaded atom pl ⊢
      AtomVeneersLoaded driftsortMain2A1CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain2A1AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain2A1Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  exact atomVeneersLoaded_of_driftTargetMap_match hmatch.1.1.2 (by decide)

/-- Decidable (`by decide`) matcher for `driftsort_main` (`2A2`, `u16`). -/
@[expose] def isDriftsortMain2A2Atom (atom : CodeAtom) (t : DriftsortMainTargets) : Bool :=
  isDriftTargetMapAtom driftsortMain2A2CanonAtom atom t.symMap

theorem codeAtomLoaded_of_isDriftsortMain2A2Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain2A2Atom atom t = true) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded driftsortMain2A2CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain2A2AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain2A2Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨hbytes, hrels⟩, halign⟩, hnw⟩
  exact codeAtomLoaded_of_driftTargetMap_match rfl halign hbytes hrels
    (by decide) (by decide) hnw
    (by rw [hrels]; exact drift_relocPairTargetsAgree_of_no_relaxPair (by decide))

theorem atomVeneersLoaded_of_isDriftsortMain2A2Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain2A2Atom atom t = true) :
    AtomVeneersLoaded atom pl ⊢
      AtomVeneersLoaded driftsortMain2A2CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain2A2AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain2A2Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  exact atomVeneersLoaded_of_driftTargetMap_match hmatch.1.1.2 (by decide)

/-- Decidable (`by decide`) matcher for `driftsort_main` (`4A4`, `u32 / char`). -/
@[expose] def isDriftsortMain4A4Atom (atom : CodeAtom) (t : DriftsortMainTargets) : Bool :=
  isDriftTargetMapAtom driftsortMain4A4CanonAtom atom t.symMap

theorem codeAtomLoaded_of_isDriftsortMain4A4Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain4A4Atom atom t = true) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded driftsortMain4A4CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain4A4AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain4A4Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨hbytes, hrels⟩, halign⟩, hnw⟩
  exact codeAtomLoaded_of_driftTargetMap_match rfl halign hbytes hrels
    (by decide) (by decide) hnw
    (by rw [hrels]; exact drift_relocPairTargetsAgree_of_no_relaxPair (by decide))

theorem atomVeneersLoaded_of_isDriftsortMain4A4Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain4A4Atom atom t = true) :
    AtomVeneersLoaded atom pl ⊢
      AtomVeneersLoaded driftsortMain4A4CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain4A4AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain4A4Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  exact atomVeneersLoaded_of_driftTargetMap_match hmatch.1.1.2 (by decide)

/-- Decidable (`by decide`) matcher for `driftsort_main` (`8A4`, `Pod8A4`). -/
@[expose] def isDriftsortMain8A4Atom (atom : CodeAtom) (t : DriftsortMainTargets) : Bool :=
  isDriftTargetMapAtom driftsortMain8A4CanonAtom atom t.symMap

theorem codeAtomLoaded_of_isDriftsortMain8A4Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain8A4Atom atom t = true) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded driftsortMain8A4CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain8A4AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain8A4Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨hbytes, hrels⟩, halign⟩, hnw⟩
  exact codeAtomLoaded_of_driftTargetMap_match rfl halign hbytes hrels
    (by decide) (by decide) hnw
    (by rw [hrels]; exact drift_relocPairTargetsAgree_of_no_relaxPair (by decide))

theorem atomVeneersLoaded_of_isDriftsortMain8A4Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain8A4Atom atom t = true) :
    AtomVeneersLoaded atom pl ⊢
      AtomVeneersLoaded driftsortMain8A4CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain8A4AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain8A4Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  exact atomVeneersLoaded_of_driftTargetMap_match hmatch.1.1.2 (by decide)

/-- Decidable (`by decide`) matcher for `driftsort_main` (`8A8`, `u64 / usize`). -/
@[expose] def isDriftsortMain8A8Atom (atom : CodeAtom) (t : DriftsortMainTargets) : Bool :=
  isDriftTargetMapAtom driftsortMain8A8CanonAtom atom t.symMap

theorem codeAtomLoaded_of_isDriftsortMain8A8Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain8A8Atom atom t = true) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded driftsortMain8A8CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain8A8AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain8A8Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨hbytes, hrels⟩, halign⟩, hnw⟩
  exact codeAtomLoaded_of_driftTargetMap_match rfl halign hbytes hrels
    (by decide) (by decide) hnw
    (by rw [hrels]; exact drift_relocPairTargetsAgree_of_no_relaxPair (by decide))

theorem atomVeneersLoaded_of_isDriftsortMain8A8Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain8A8Atom atom t = true) :
    AtomVeneersLoaded atom pl ⊢
      AtomVeneersLoaded driftsortMain8A8CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain8A8AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain8A8Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  exact atomVeneersLoaded_of_driftTargetMap_match hmatch.1.1.2 (by decide)

/-- Decidable (`by decide`) matcher for `driftsort_main` (`16A8`, `Pod16A8`). -/
@[expose] def isDriftsortMain16A8Atom (atom : CodeAtom) (t : DriftsortMainTargets) : Bool :=
  isDriftTargetMapAtom driftsortMain16A8CanonAtom atom t.symMap

theorem codeAtomLoaded_of_isDriftsortMain16A8Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain16A8Atom atom t = true) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded driftsortMain16A8CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain16A8AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain16A8Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨hbytes, hrels⟩, halign⟩, hnw⟩
  exact codeAtomLoaded_of_driftTargetMap_match rfl halign hbytes hrels
    (by decide) (by decide) hnw
    (by rw [hrels]; exact drift_relocPairTargetsAgree_of_no_relaxPair (by decide))

theorem atomVeneersLoaded_of_isDriftsortMain16A8Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain16A8Atom atom t = true) :
    AtomVeneersLoaded atom pl ⊢
      AtomVeneersLoaded driftsortMain16A8CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain16A8AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain16A8Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  exact atomVeneersLoaded_of_driftTargetMap_match hmatch.1.1.2 (by decide)

/-- Decidable (`by decide`) matcher for `driftsort_main` (`24A8`, `Pod24A8`). -/
@[expose] def isDriftsortMain24A8Atom (atom : CodeAtom) (t : DriftsortMainTargets) : Bool :=
  isDriftTargetMapAtom driftsortMain24A8CanonAtom atom t.symMap

theorem codeAtomLoaded_of_isDriftsortMain24A8Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain24A8Atom atom t = true) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded driftsortMain24A8CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain24A8AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain24A8Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨hbytes, hrels⟩, halign⟩, hnw⟩
  exact codeAtomLoaded_of_driftTargetMap_match rfl halign hbytes hrels
    (by decide) (by decide) hnw
    (by rw [hrels]; exact drift_relocPairTargetsAgree_of_no_relaxPair (by decide))

theorem atomVeneersLoaded_of_isDriftsortMain24A8Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain24A8Atom atom t = true) :
    AtomVeneersLoaded atom pl ⊢
      AtomVeneersLoaded driftsortMain24A8CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain24A8AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain24A8Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  exact atomVeneersLoaded_of_driftTargetMap_match hmatch.1.1.2 (by decide)

/-- Decidable (`by decide`) matcher for `driftsort_main` (`32A8`, `Pod32A8`). -/
@[expose] def isDriftsortMain32A8Atom (atom : CodeAtom) (t : DriftsortMainTargets) : Bool :=
  isDriftTargetMapAtom driftsortMain32A8CanonAtom atom t.symMap

theorem codeAtomLoaded_of_isDriftsortMain32A8Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain32A8Atom atom t = true) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded driftsortMain32A8CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain32A8AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain32A8Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨hbytes, hrels⟩, halign⟩, hnw⟩
  exact codeAtomLoaded_of_driftTargetMap_match rfl halign hbytes hrels
    (by decide) (by decide) hnw
    (by rw [hrels]; exact drift_relocPairTargetsAgree_of_no_relaxPair (by decide))

theorem atomVeneersLoaded_of_isDriftsortMain32A8Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain32A8Atom atom t = true) :
    AtomVeneersLoaded atom pl ⊢
      AtomVeneersLoaded driftsortMain32A8CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain32A8AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain32A8Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  exact atomVeneersLoaded_of_driftTargetMap_match hmatch.1.1.2 (by decide)

/-- Decidable (`by decide`) matcher for `driftsort_main` (`48A8`, `Pod48A8`). -/
@[expose] def isDriftsortMain48A8Atom (atom : CodeAtom) (t : DriftsortMainTargets) : Bool :=
  isDriftTargetMapAtom driftsortMain48A8CanonAtom atom t.symMap

theorem codeAtomLoaded_of_isDriftsortMain48A8Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain48A8Atom atom t = true) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded driftsortMain48A8CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain48A8AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain48A8Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨hbytes, hrels⟩, halign⟩, hnw⟩
  exact codeAtomLoaded_of_driftTargetMap_match rfl halign hbytes hrels
    (by decide) (by decide) hnw
    (by rw [hrels]; exact drift_relocPairTargetsAgree_of_no_relaxPair (by decide))

theorem atomVeneersLoaded_of_isDriftsortMain48A8Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain48A8Atom atom t = true) :
    AtomVeneersLoaded atom pl ⊢
      AtomVeneersLoaded driftsortMain48A8CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain48A8AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain48A8Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  exact atomVeneersLoaded_of_driftTargetMap_match hmatch.1.1.2 (by decide)

/-- Decidable (`by decide`) matcher for `driftsort_main` (`56A8`, `Pod56A8`). -/
@[expose] def isDriftsortMain56A8Atom (atom : CodeAtom) (t : DriftsortMainTargets) : Bool :=
  isDriftTargetMapAtom driftsortMain56A8CanonAtom atom t.symMap

theorem codeAtomLoaded_of_isDriftsortMain56A8Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain56A8Atom atom t = true) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded driftsortMain56A8CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain56A8AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain56A8Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨hbytes, hrels⟩, halign⟩, hnw⟩
  exact codeAtomLoaded_of_driftTargetMap_match rfl halign hbytes hrels
    (by decide) (by decide) hnw
    (by rw [hrels]; exact drift_relocPairTargetsAgree_of_no_relaxPair (by decide))

theorem atomVeneersLoaded_of_isDriftsortMain56A8Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain56A8Atom atom t = true) :
    AtomVeneersLoaded atom pl ⊢
      AtomVeneersLoaded driftsortMain56A8CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain56A8AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain56A8Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  exact atomVeneersLoaded_of_driftTargetMap_match hmatch.1.1.2 (by decide)

/-- Decidable (`by decide`) matcher for `driftsort_main` (`64A16`, `Pod64A16`). -/
@[expose] def isDriftsortMain64A16Atom (atom : CodeAtom) (t : DriftsortMainTargets) : Bool :=
  isDriftTargetMapAtom driftsortMain64A16CanonAtom atom t.symMap

theorem codeAtomLoaded_of_isDriftsortMain64A16Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain64A16Atom atom t = true) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded driftsortMain64A16CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain64A16AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain64A16Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨hbytes, hrels⟩, halign⟩, hnw⟩
  exact codeAtomLoaded_of_driftTargetMap_match rfl halign hbytes hrels
    (by decide) (by decide) hnw
    (by rw [hrels]; exact drift_relocPairTargetsAgree_of_no_relaxPair (by decide))

theorem atomVeneersLoaded_of_isDriftsortMain64A16Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain64A16Atom atom t = true) :
    AtomVeneersLoaded atom pl ⊢
      AtomVeneersLoaded driftsortMain64A16CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain64A16AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain64A16Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  exact atomVeneersLoaded_of_driftTargetMap_match hmatch.1.1.2 (by decide)

/-- Decidable (`by decide`) matcher for `driftsort_main` (`80A8`, `Pod80A8`). -/
@[expose] def isDriftsortMain80A8Atom (atom : CodeAtom) (t : DriftsortMainTargets) : Bool :=
  isDriftTargetMapAtom driftsortMain80A8CanonAtom atom t.symMap

theorem codeAtomLoaded_of_isDriftsortMain80A8Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain80A8Atom atom t = true) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded driftsortMain80A8CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain80A8AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain80A8Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨⟨⟨hbytes, hrels⟩, halign⟩, hnw⟩
  exact codeAtomLoaded_of_driftTargetMap_match rfl halign hbytes hrels
    (by decide) (by decide) hnw
    (by rw [hrels]; exact drift_relocPairTargetsAgree_of_no_relaxPair (by decide))

theorem atomVeneersLoaded_of_isDriftsortMain80A8Atom {atom : CodeAtom} {pl : LinkPlacement}
    {t : DriftsortMainTargets} (hmatch : isDriftsortMain80A8Atom atom t = true) :
    AtomVeneersLoaded atom pl ⊢
      AtomVeneersLoaded driftsortMain80A8CanonAtom
        (driftPullPlacementTarget pl canonDriftsortMain80A8AtomId atom.id t.symMap) := by
  simp only [isDriftsortMain80A8Atom, isDriftTargetMapAtom, Bool.and_eq_true, beq_iff_eq] at hmatch
  exact atomVeneersLoaded_of_driftTargetMap_match hmatch.1.1.2 (by decide)

end VerifiedLibraries.RustStd.Sort

end
