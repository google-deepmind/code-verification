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
# Canonical `.rodata` Atoms for `__floatscan` & `hexfloat` (`VerifiedLibraries.Musl.Proofs.Floatscan.RodataAtoms`)

Stock Zig 0.17.1 / musl 1.2.5 AArch64 read-only constant tables from `floatscan.o`:
- `decfloatP10sCanonAtom` (`32` B, align `4`: `10^1..10^8` as `uint32_t[8]`)
- `cst16OneE9CanonAtom` (`16` B, align `16`: `1e9L`)
- `cst16ZeroCanonAtom` (`16` B, align `16`: `0.0L`)
- `cst16OneCanonAtom` (`16` B, align `16`: `1.0L`)
- `cst16EpsCanonAtom` (`16` B, align `16`: `2^-112`)
- `cst16LdblMinCanonAtom` (`16` B, align `16`: `LDBL_MIN`)
- `cst16LdblMaxCanonAtom` (`16` B, align `16`: `LDBL_MAX`)
- `hexCst16ZeroCanonAtom` (`16` B, align `16`: `0.0L`)
- `hexCst16LdblMinCanonAtom` (`16` B, align `16`: `LDBL_MIN`)
- `hexCst16LdblMaxCanonAtom` (`16` B, align `16`: `LDBL_MAX`)

Also provides `HexfloatRodataBundle` and `FloatscanRodataBundle` with `.canon`, `.loaded`, and
`.matches` helpers. Because a linked ELF may deduplicate identical `.rodata.cst16` entries across
`hexfloat` and `__floatscan`, the two bundles are kept independent with distinct canonical
`AtomId`s so each function can supply its own `idMap`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Floatscan

open AtomSep AtomSep.ObjLink VerifiedLibraries.Musl

public section

/-! ## 1. Canonical `.rodata` `AtomId`s & `ObjDataAtom`s -/

/-- Canonical `AtomId` for musl `decfloat` `p10s` table (`10^1..10^8`). -/
@[expose] def decfloatP10sCanonId : AtomId := ⟨"musl_tpl_floatscan_p10s", 0⟩

/-- Canonical `.rodata` `ObjDataAtom` for musl `decfloat` `p10s` table (`32` B, align `4`). -/
@[expose] def decfloatP10sCanonAtom : ObjDataAtom := {
  id := decfloatP10sCanonId
  debugName := ".rodata.cst32"
  kind := .rodata
  align := 4
  size := 32
  bytes := [
    0x0a#8, 0x00#8, 0x00#8, 0x00#8, 0x64#8, 0x00#8, 0x00#8, 0x00#8, 0xe8#8, 0x03#8, 0x00#8, 0x00#8, 0x10#8, 0x27#8, 0x00#8, 0x00#8,
    0xa0#8, 0x86#8, 0x01#8, 0x00#8, 0x40#8, 0x42#8, 0x0f#8, 0x00#8, 0x80#8, 0x96#8, 0x98#8, 0x00#8, 0x00#8, 0xe1#8, 0xf5#8, 0x05#8
  ]
  relocs := []
}

/-- Canonical `AtomId` for `__floatscan` 16-byte `1e9L` constant. -/
@[expose] def cst16OneE9CanonId : AtomId := ⟨"musl_tpl_floatscan_cst16_1e9", 0⟩

/-- Canonical `.rodata` `ObjDataAtom` for `__floatscan` `1e9L` (`16` B, align `16`). -/
@[expose] def cst16OneE9CanonAtom : ObjDataAtom := {
  id := cst16OneE9CanonId
  debugName := ".rodata.cst16.off0"
  kind := .rodata
  align := 16
  size := 16
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x50#8, 0xd6#8, 0xdc#8, 0x1c#8, 0x40#8
  ]
  relocs := []
}

/-- Canonical `AtomId` for `__floatscan` 16-byte `0.0L` constant. -/
@[expose] def cst16ZeroCanonId : AtomId := ⟨"musl_tpl_floatscan_cst16_zero", 0⟩

/-- Canonical `.rodata` `ObjDataAtom` for `__floatscan` `0.0L` (`16` B, align `16`). -/
@[expose] def cst16ZeroCanonAtom : ObjDataAtom := {
  id := cst16ZeroCanonId
  debugName := ".rodata.cst16.off10"
  kind := .rodata
  align := 16
  size := 16
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8
  ]
  relocs := []
}

/-- Canonical `AtomId` for `__floatscan` 16-byte `1.0L` constant. -/
@[expose] def cst16OneCanonId : AtomId := ⟨"musl_tpl_floatscan_cst16_one", 0⟩

/-- Canonical `.rodata` `ObjDataAtom` for `__floatscan` `1.0L` (`16` B, align `16`). -/
@[expose] def cst16OneCanonAtom : ObjDataAtom := {
  id := cst16OneCanonId
  debugName := ".rodata.cst16.off20"
  kind := .rodata
  align := 16
  size := 16
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0xff#8, 0x3f#8
  ]
  relocs := []
}

/-- Canonical `AtomId` for `__floatscan` 16-byte `2^-112` (`LDBL_EPSILON`) constant. -/
@[expose] def cst16EpsCanonId : AtomId := ⟨"musl_tpl_floatscan_cst16_eps", 0⟩

/-- Canonical `.rodata` `ObjDataAtom` for `__floatscan` `2^-112` (`16` B, align `16`). -/
@[expose] def cst16EpsCanonAtom : ObjDataAtom := {
  id := cst16EpsCanonId
  debugName := ".rodata.cst16.off30"
  kind := .rodata
  align := 16
  size := 16
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x8f#8, 0x3f#8
  ]
  relocs := []
}

/-- Canonical `AtomId` for `__floatscan` 16-byte `LDBL_MIN` (`2^-16382`) constant. -/
@[expose] def cst16LdblMinCanonId : AtomId := ⟨"musl_tpl_floatscan_cst16_ldbl_min", 0⟩

/-- Canonical `.rodata` `ObjDataAtom` for `__floatscan` `LDBL_MIN` (`16` B, align `16`). -/
@[expose] def cst16LdblMinCanonAtom : ObjDataAtom := {
  id := cst16LdblMinCanonId
  debugName := ".rodata.cst16.off40"
  kind := .rodata
  align := 16
  size := 16
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x01#8, 0x00#8
  ]
  relocs := []
}

/-- Canonical `AtomId` for `__floatscan` 16-byte `LDBL_MAX` constant. -/
@[expose] def cst16LdblMaxCanonId : AtomId := ⟨"musl_tpl_floatscan_cst16_ldbl_max", 0⟩

/-- Canonical `.rodata` `ObjDataAtom` for `__floatscan` `LDBL_MAX` (`16` B, align `16`). -/
@[expose] def cst16LdblMaxCanonAtom : ObjDataAtom := {
  id := cst16LdblMaxCanonId
  debugName := ".rodata.cst16.off50"
  kind := .rodata
  align := 16
  size := 16
  bytes := [
    0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xfe#8, 0x7f#8
  ]
  relocs := []
}

/-- Canonical `AtomId` for `hexfloat` 16-byte `0.0L` constant. -/
@[expose] def hexCst16ZeroCanonId : AtomId := ⟨"musl_tpl_hexfloat_cst16_zero", 0⟩

/-- Canonical `.rodata` `ObjDataAtom` for `hexfloat` `0.0L` (`16` B, align `16`). -/
@[expose] def hexCst16ZeroCanonAtom : ObjDataAtom := {
  id := hexCst16ZeroCanonId
  debugName := ".rodata.cst16.off60"
  kind := .rodata
  align := 16
  size := 16
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8
  ]
  relocs := []
}

/-- Canonical `AtomId` for `hexfloat` 16-byte `LDBL_MIN` (`2^-16382`) constant. -/
@[expose] def hexCst16LdblMinCanonId : AtomId := ⟨"musl_tpl_hexfloat_cst16_ldbl_min", 0⟩

/-- Canonical `.rodata` `ObjDataAtom` for `hexfloat` `LDBL_MIN` (`16` B, align `16`). -/
@[expose] def hexCst16LdblMinCanonAtom : ObjDataAtom := {
  id := hexCst16LdblMinCanonId
  debugName := ".rodata.cst16.off70"
  kind := .rodata
  align := 16
  size := 16
  bytes := [
    0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x01#8, 0x00#8
  ]
  relocs := []
}

/-- Canonical `AtomId` for `hexfloat` 16-byte `LDBL_MAX` constant. -/
@[expose] def hexCst16LdblMaxCanonId : AtomId := ⟨"musl_tpl_hexfloat_cst16_ldbl_max", 0⟩

/-- Canonical `.rodata` `ObjDataAtom` for `hexfloat` `LDBL_MAX` (`16` B, align `16`). -/
@[expose] def hexCst16LdblMaxCanonAtom : ObjDataAtom := {
  id := hexCst16LdblMaxCanonId
  debugName := ".rodata.cst16.off80"
  kind := .rodata
  align := 16
  size := 16
  bytes := [
    0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xff#8, 0xfe#8, 0x7f#8
  ]
  relocs := []
}

/-! ## 2. `.rodata` Bundles for `hexfloat` and `__floatscan` -/

/-- Bundle of the 3 `.rodata` 16-byte constants referenced by `hexfloat`. -/
structure HexfloatRodataBundle where
  cst16Zero : ObjDataAtom
  cst16LdblMin : ObjDataAtom
  cst16LdblMax : ObjDataAtom

/-- Canonical `.rodata` bundle for `hexfloat`. -/
@[expose] def HexfloatRodataBundle.canon : HexfloatRodataBundle where
  cst16Zero := hexCst16ZeroCanonAtom
  cst16LdblMin := hexCst16LdblMinCanonAtom
  cst16LdblMax := hexCst16LdblMaxCanonAtom

/-- Decidable check that all 3 `.rodata` atoms match the canonical `hexfloat` constants under `idMap`. -/
@[expose] def HexfloatRodataBundle.matches (b : HexfloatRodataBundle)
    (idMap : AtomId → AtomId) : Bool :=
  matchesRODataAtomTemplate idMap hexCst16ZeroCanonAtom b.cst16Zero &&
  matchesRODataAtomTemplate idMap hexCst16LdblMinCanonAtom b.cst16LdblMin &&
  matchesRODataAtomTemplate idMap hexCst16LdblMaxCanonAtom b.cst16LdblMax

/-- Loaded `.rodata` separation-logic predicate for `hexfloat`'s three 16-byte constants. -/
@[expose] def HexfloatRodataBundle.loaded (b : HexfloatRodataBundle) (pl : LinkPlacement) :
    SepProp :=
  RODataAtomLoaded b.cst16Zero pl ∗
  RODataAtomLoaded b.cst16LdblMin pl ∗
  RODataAtomLoaded b.cst16LdblMax pl

instance instSepPersistentHexfloatRodataBundleLoaded (b : HexfloatRodataBundle)
    (pl : LinkPlacement) : SepPersistent (b.loaded pl) := by
  unfold HexfloatRodataBundle.loaded
  infer_instance

/-- Bundle of the 7 `.rodata` constants referenced by `__floatscan`. -/
structure FloatscanRodataBundle where
  p10s : ObjDataAtom
  cst16OneE9 : ObjDataAtom
  cst16Zero : ObjDataAtom
  cst16One : ObjDataAtom
  cst16Eps : ObjDataAtom
  cst16LdblMin : ObjDataAtom
  cst16LdblMax : ObjDataAtom

/-- Canonical `.rodata` bundle for `__floatscan`. -/
@[expose] def FloatscanRodataBundle.canon : FloatscanRodataBundle where
  p10s := decfloatP10sCanonAtom
  cst16OneE9 := cst16OneE9CanonAtom
  cst16Zero := cst16ZeroCanonAtom
  cst16One := cst16OneCanonAtom
  cst16Eps := cst16EpsCanonAtom
  cst16LdblMin := cst16LdblMinCanonAtom
  cst16LdblMax := cst16LdblMaxCanonAtom

/-- Decidable check that all 7 `.rodata` atoms match the canonical `__floatscan` constants under `idMap`. -/
@[expose] def FloatscanRodataBundle.matches (b : FloatscanRodataBundle)
    (idMap : AtomId → AtomId) : Bool :=
  matchesRODataAtomTemplate idMap decfloatP10sCanonAtom b.p10s &&
  matchesRODataAtomTemplate idMap cst16OneE9CanonAtom b.cst16OneE9 &&
  matchesRODataAtomTemplate idMap cst16ZeroCanonAtom b.cst16Zero &&
  matchesRODataAtomTemplate idMap cst16OneCanonAtom b.cst16One &&
  matchesRODataAtomTemplate idMap cst16EpsCanonAtom b.cst16Eps &&
  matchesRODataAtomTemplate idMap cst16LdblMinCanonAtom b.cst16LdblMin &&
  matchesRODataAtomTemplate idMap cst16LdblMaxCanonAtom b.cst16LdblMax

/-- Loaded `.rodata` separation-logic predicate for `__floatscan`'s seven `.rodata` constants. -/
@[expose] def FloatscanRodataBundle.loaded (b : FloatscanRodataBundle) (pl : LinkPlacement) :
    SepProp :=
  RODataAtomLoaded b.p10s pl ∗
  RODataAtomLoaded b.cst16OneE9 pl ∗
  RODataAtomLoaded b.cst16Zero pl ∗
  RODataAtomLoaded b.cst16One pl ∗
  RODataAtomLoaded b.cst16Eps pl ∗
  RODataAtomLoaded b.cst16LdblMin pl ∗
  RODataAtomLoaded b.cst16LdblMax pl

instance instSepPersistentFloatscanRodataBundleLoaded (b : FloatscanRodataBundle)
    (pl : LinkPlacement) : SepPersistent (b.loaded pl) := by
  unfold FloatscanRodataBundle.loaded
  infer_instance

end

end VerifiedLibraries.Musl.Floatscan
