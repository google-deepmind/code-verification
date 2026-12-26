/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Musl.Proofs.AtomTemplate
public import VerifiedLibraries.Musl.Proofs.Snprintf.ZigAtoms

/-!
# Canonical Float `.rodata` Atoms for Zig 0.17.1 / Musl 1.2.5 `printf_core`
(`VerifiedLibraries.Musl.Proofs.Snprintf.ZigFloatRodataAtoms`)

Companion `.rodata` `ObjDataAtom` templates and arbitrary-atom bundle transport for the 6
floating-point formatting strings referenced by Zig 0.17.1 / musl 1.2.5 `printf_core`:
- `zigFloatPrefixStrAtom` (`"-0X+0X 0X-0x+0x 0x\0"`, 19 B, align 1)
- `zigInfLowerStrAtom` (`"inf\0"`, 4 B, align 1)
- `zigInfUpperStrAtom` (`"INF\0"`, 4 B, align 1)
- `zigNanLowerStrAtom` (`"nan\0"`, 4 B, align 1)
- `zigNanUpperStrAtom` (`"NAN\0"`, 4 B, align 1)
- `zigDotStrAtom` (`".\0"`, 2 B, align 1)

Kept in a sibling module separate from `ZigAtoms.lean` so `ZigSnprintfAtomBundle` /
`ZigSnprintfCtx` and `decompile.toml`'s code-atom source remain unchanged for integer-only callers.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Snprintf.Zig

open AtomSep AtomSep.ObjLink VerifiedLibraries.Musl

public section

/-! ## 1. Canonical Float `.rodata` `ObjDataAtom` Templates -/

/-- Canonical `.rodata` `ObjDataAtom` for float-arm sign/hex prefix string
    `"-0X+0X 0X-0x+0x 0x\0"` (`19` B, align `1`). -/
@[expose] def zigFloatPrefixStrAtom : ObjDataAtom := {
  id := zigFloatPrefixStrAtomId
  debugName := ".rodata.str1.1.float_prefix"
  kind := .rodata
  align := 1
  size := 19
  bytes := [
    0x2d#8, 0x30#8, 0x58#8, 0x2b#8, 0x30#8, 0x58#8, 0x20#8, 0x30#8, 0x58#8,
    0x2d#8, 0x30#8, 0x78#8, 0x2b#8, 0x30#8, 0x78#8, 0x20#8, 0x30#8, 0x78#8, 0x00#8
  ]
  relocs := []
}

/-- Canonical `.rodata` `ObjDataAtom` for lowercase infinity string `"inf\0"` (`4` B, align `1`). -/
@[expose] def zigInfLowerStrAtom : ObjDataAtom := {
  id := zigInfLowerStrAtomId
  debugName := ".rodata.str1.1.inf_lower"
  kind := .rodata
  align := 1
  size := 4
  bytes := [0x69#8, 0x6e#8, 0x66#8, 0x00#8]
  relocs := []
}

/-- Canonical `.rodata` `ObjDataAtom` for uppercase infinity string `"INF\0"` (`4` B, align `1`). -/
@[expose] def zigInfUpperStrAtom : ObjDataAtom := {
  id := zigInfUpperStrAtomId
  debugName := ".rodata.str1.1.inf_upper"
  kind := .rodata
  align := 1
  size := 4
  bytes := [0x49#8, 0x4e#8, 0x46#8, 0x00#8]
  relocs := []
}

/-- Canonical `.rodata` `ObjDataAtom` for lowercase NaN string `"nan\0"` (`4` B, align `1`). -/
@[expose] def zigNanLowerStrAtom : ObjDataAtom := {
  id := zigNanLowerStrAtomId
  debugName := ".rodata.str1.1.nan_lower"
  kind := .rodata
  align := 1
  size := 4
  bytes := [0x6e#8, 0x61#8, 0x6e#8, 0x00#8]
  relocs := []
}

/-- Canonical `.rodata` `ObjDataAtom` for uppercase NaN string `"NAN\0"` (`4` B, align `1`). -/
@[expose] def zigNanUpperStrAtom : ObjDataAtom := {
  id := zigNanUpperStrAtomId
  debugName := ".rodata.str1.1.nan_upper"
  kind := .rodata
  align := 1
  size := 4
  bytes := [0x4e#8, 0x41#8, 0x4e#8, 0x00#8]
  relocs := []
}

/-- Canonical `.rodata` `ObjDataAtom` for decimal point string `".\0"` (`2` B, align `1`). -/
@[expose] def zigDotStrAtom : ObjDataAtom := {
  id := zigDotStrAtomId
  debugName := ".rodata.str1.1.dot_str"
  kind := .rodata
  align := 1
  size := 2
  bytes := [0x2e#8, 0x00#8]
  relocs := []
}

/-! ## 2. Companion Float `.rodata` Bundle & Persistent Context -/

/-- Persistent `.rodata` context for the 6 canonical Zig 0.17.1 / musl 1.2.5 floating-point
    formatting string atoms (`floatPrefixStr`, `infLowerStr`, `infUpperStr`, `nanLowerStr`,
    `nanUpperStr`, `dotStr`). -/
@[expose] def ZigSnprintfFloatRodataCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded zigFloatPrefixStrAtom pl ∗
  RODataAtomLoaded zigInfLowerStrAtom pl ∗
  RODataAtomLoaded zigInfUpperStrAtom pl ∗
  RODataAtomLoaded zigNanLowerStrAtom pl ∗
  RODataAtomLoaded zigNanUpperStrAtom pl ∗
  RODataAtomLoaded zigDotStrAtom pl

instance instSepPersistentZigSnprintfFloatRodataCtx (pl : LinkPlacement) :
    SepPersistent (ZigSnprintfFloatRodataCtx pl) := by
  unfold ZigSnprintfFloatRodataCtx; infer_instance

/-- Companion bundle holding the 6 caller `.rodata` `ObjDataAtom`s read by `printf_core`'s
    floating-point formatting arm. Kept separate from `ZigSnprintfAtomBundle` so integer-only
    callers remain unchanged. -/
structure ZigSnprintfFloatRodataBundle where
  floatPrefixStr : ObjDataAtom
  infLowerStr : ObjDataAtom
  infUpperStr : ObjDataAtom
  nanLowerStr : ObjDataAtom
  nanUpperStr : ObjDataAtom
  dotStr : ObjDataAtom

/-- Canonical `ZigSnprintfFloatRodataBundle` built from the canonical templates in this module. -/
@[expose] def ZigSnprintfFloatRodataBundle.canonical : ZigSnprintfFloatRodataBundle where
  floatPrefixStr := zigFloatPrefixStrAtom
  infLowerStr := zigInfLowerStrAtom
  infUpperStr := zigInfUpperStrAtom
  nanLowerStr := zigNanLowerStrAtom
  nanUpperStr := zigNanUpperStrAtom
  dotStr := zigDotStrAtom

/-- Map the 6 canonical float `.rodata` `AtomId`s onto a caller bundle's `AtomId`s. -/
@[expose] def ZigSnprintfFloatRodataBundle.idMap (b : ZigSnprintfFloatRodataBundle)
    (cid : AtomId) : AtomId :=
  if cid == zigFloatPrefixStrAtomId then b.floatPrefixStr.id
  else if cid == zigInfLowerStrAtomId then b.infLowerStr.id
  else if cid == zigInfUpperStrAtomId then b.infUpperStr.id
  else if cid == zigNanLowerStrAtomId then b.nanLowerStr.id
  else if cid == zigNanUpperStrAtomId then b.nanUpperStr.id
  else if cid == zigDotStrAtomId then b.dotStr.id
  else cid

/-- Persistent context for a caller's `ZigSnprintfFloatRodataBundle`. -/
@[expose] def ZigSnprintfFloatRodataBundleCtx (b : ZigSnprintfFloatRodataBundle)
    (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded b.floatPrefixStr pl ∗
  RODataAtomLoaded b.infLowerStr pl ∗
  RODataAtomLoaded b.infUpperStr pl ∗
  RODataAtomLoaded b.nanLowerStr pl ∗
  RODataAtomLoaded b.nanUpperStr pl ∗
  RODataAtomLoaded b.dotStr pl

instance instSepPersistentZigSnprintfFloatRodataBundleCtx (b : ZigSnprintfFloatRodataBundle)
    (pl : LinkPlacement) : SepPersistent (ZigSnprintfFloatRodataBundleCtx b pl) := by
  unfold ZigSnprintfFloatRodataBundleCtx; infer_instance

/-- Decidable check that all 6 float `.rodata` atoms in `b` match the canonical Zig 0.17.1 /
    musl 1.2.5 templates under an arbitrary `idMap` (e.g. `b.idMap` or `baseBundle.idMap`). -/
@[expose] def ZigSnprintfFloatRodataBundle.matchesWith (b : ZigSnprintfFloatRodataBundle)
    (idMap : AtomId → AtomId) : Bool :=
  matchesRODataAtomTemplate idMap zigFloatPrefixStrAtom b.floatPrefixStr &&
  matchesRODataAtomTemplate idMap zigInfLowerStrAtom b.infLowerStr &&
  matchesRODataAtomTemplate idMap zigInfUpperStrAtom b.infUpperStr &&
  matchesRODataAtomTemplate idMap zigNanLowerStrAtom b.nanLowerStr &&
  matchesRODataAtomTemplate idMap zigNanUpperStrAtom b.nanUpperStr &&
  matchesRODataAtomTemplate idMap zigDotStrAtom b.dotStr

/-- Decidable check that all 6 float `.rodata` atoms in `b` match the canonical templates under
    `b.idMap`. -/
@[expose] def ZigSnprintfFloatRodataBundle.matches (b : ZigSnprintfFloatRodataBundle) : Bool :=
  b.matchesWith b.idMap

/-- The canonical float `.rodata` bundle matches itself. -/
theorem ZigSnprintfFloatRodataBundle.canonical_matches :
    ZigSnprintfFloatRodataBundle.canonical.matches = true := by
  decide

/-- Transport a matched caller `ZigSnprintfFloatRodataBundleCtx b pl` onto canonical
    `ZigSnprintfFloatRodataCtx` under `remapAtomPlacement idMap pl` (allowing callers to reuse
    `ZigSnprintfAtomBundle.idMap` directly). -/
theorem zigSnprintfFloatRodataCtx_of_bundle_with {b : ZigSnprintfFloatRodataBundle}
    {idMap : AtomId → AtomId} {pl : LinkPlacement}
    (hMatch : b.matchesWith idMap = true := by decide) :
    ZigSnprintfFloatRodataBundleCtx b pl ⊢
      ZigSnprintfFloatRodataCtx (remapAtomPlacement idMap pl) := by
  unfold ZigSnprintfFloatRodataBundle.matchesWith at hMatch
  simp only [Bool.and_eq_true] at hMatch
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hMatch
  unfold ZigSnprintfFloatRodataBundleCtx ZigSnprintfFloatRodataCtx
  exact sepConj_mono (roDataAtomLoaded_of_matchesRODataAtomTemplate h1) <|
    sepConj_mono (roDataAtomLoaded_of_matchesRODataAtomTemplate h2) <|
    sepConj_mono (roDataAtomLoaded_of_matchesRODataAtomTemplate h3) <|
    sepConj_mono (roDataAtomLoaded_of_matchesRODataAtomTemplate h4) <|
    sepConj_mono (roDataAtomLoaded_of_matchesRODataAtomTemplate h5) <|
    roDataAtomLoaded_of_matchesRODataAtomTemplate h6

/-- Transport a matched caller `ZigSnprintfFloatRodataBundleCtx b pl` onto canonical
    `ZigSnprintfFloatRodataCtx` under `remapAtomPlacement b.idMap pl`. -/
theorem zigSnprintfFloatRodataCtx_of_bundle {b : ZigSnprintfFloatRodataBundle}
    {pl : LinkPlacement} (hMatch : b.matches = true := by decide) :
    ZigSnprintfFloatRodataBundleCtx b pl ⊢
      ZigSnprintfFloatRodataCtx (remapAtomPlacement b.idMap pl) :=
  zigSnprintfFloatRodataCtx_of_bundle_with hMatch

end

end VerifiedLibraries.Musl.Snprintf.Zig
