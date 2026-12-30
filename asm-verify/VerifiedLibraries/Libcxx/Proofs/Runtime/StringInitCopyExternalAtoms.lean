/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.Object.PlacementTransport

/-!
# Canonical Byte-Matched `CodeAtom` Templates for LLVM 22 `libc++` `basic_string<char>::__init_copy_ctor_external`

Defines the canonical AArch64 `CodeAtom` templates, `by decide` byte/relocation matchers, and
`pullPlacement0` placement-transport lemmas for LLVM 22 `libc++`
`std::__1::basic_string<char>::__init_copy_ctor_external(const char*, size_t)`:

1. `stringInitCopyCtorExtNoEhCanonAtom`: `-fno-exceptions` build (`124` B, `31` insns, `3` non-GOT
   `.sym` relocs: `+0x50` `_Znwm`, `+0x74` `memmove` tail-call, `+0x78` dead
   `__throw_length_error`).
2. `stringInitCopyCtorExtEhCanonAtom`: `-fexceptions` build (`124` B, `31` insns, `3` non-GOT
   `.sym` relocs at the same offsets, with `-fexceptions` frame-pointer prologue scheduling placing
   `cmn x2, #9` at `+0x10` after the callee-saved register spills).

All relocations on both templates are non-GOT `.sym` relocations (zero `.atom` relocations). The
`by decide` matchers parameterize over downstream inline-namespace ABI tags on the dead
`__throw_length_error` symbol (such as `B9nqn220108`, `B9nin220108`, and `B9nqe220108`) via
`pullPlacement0`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 AtomSep AtomSep.ObjLink AtomSep.ABI.V2

public section

/-! ## 1. Canonical Atom IDs, Default Throw Symbols, & Remappers -/

/-- Canonical `AtomId` for `-fno-exceptions`
    `std::__1::basic_string<char>::__init_copy_ctor_external(const char*, size_t)`. -/
@[expose] def canonStringInitCopyCtorExtNoEhId : AtomId :=
  AtomId.mk "libcxx_string_canon" 0

/-- Canonical `AtomId` for `-fexceptions`
    `std::__1::basic_string<char>::__init_copy_ctor_external(const char*, size_t)`. -/
@[expose] def canonStringInitCopyCtorExtEhId : AtomId :=
  AtomId.mk "libcxx_string_canon" 1

/-- Canonical mangled symbol name for `-fno-exceptions`
    `std::__1::basic_string<char>::__throw_length_error()`. -/
@[expose] def stringInitCopyCtorExtNoEhThrowSym : String :=
  "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqn220108Ev"

/-- Canonical mangled symbol name for `-fexceptions`
    `std::__1::basic_string<char>::__throw_length_error()`. -/
@[expose] def stringInitCopyCtorExtEhThrowSym : String :=
  "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqe220108Ev"

/-- Rebind a single canonical `AtomId` (`canonId ↦ realId`), fixing all others. -/
@[expose] def stringInitCopyCtorExtIdMap1 (canonId realId : AtomId) (id : AtomId) : AtomId :=
  if id == canonId then realId else id

/-- Symbol remapper for `-fno-exceptions` `basic_string<char>::__init_copy_ctor_external`,
    rewriting only the dead `__throw_length_error` symbol name. -/
@[expose] def stringInitCopyCtorExtNoEhSymMap
    (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym) : String → String :=
  fun s => if s == stringInitCopyCtorExtNoEhThrowSym then throwLenSym else s

/-- Symbol remapper for `-fexceptions` `basic_string<char>::__init_copy_ctor_external`,
    rewriting only the dead `__throw_length_error` symbol name. -/
@[expose] def stringInitCopyCtorExtEhSymMap
    (throwLenSym : String := stringInitCopyCtorExtEhThrowSym) : String → String :=
  fun s => if s == stringInitCopyCtorExtEhThrowSym then throwLenSym else s

/-! ## 2. Canonical `CodeAtom` Templates -/

/-- Canonical `CodeAtom` (`124` B, `31` insns, `3` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `-fno-exceptions`
    `std::__1::basic_string<char>::__init_copy_ctor_external(const char*, size_t)`. -/
@[expose] def stringInitCopyCtorExtNoEhCanonAtom : CodeAtom := {
  id := canonStringInitCopyCtorExtNoEhId,
  debugName := ".text._ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbd#8, 0xa9#8, 0x5f#8, 0x24#8, 0x00#8, 0xb1#8, 0xf6#8, 0x57#8, 0x01#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
    0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0x22#8, 0x03#8, 0x00#8, 0x54#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8, 0x5f#8, 0x58#8, 0x00#8, 0xf1#8,
    0x88#8, 0x00#8, 0x00#8, 0x54#8, 0x68#8, 0x7a#8, 0x1f#8, 0x53#8, 0x08#8, 0x14#8, 0x00#8, 0x38#8, 0x0e#8, 0x00#8, 0x00#8, 0x14#8,
    0x68#8, 0xf2#8, 0x7d#8, 0x92#8, 0x49#8, 0x03#8, 0x80#8, 0x52#8, 0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0x08#8, 0x21#8, 0x00#8, 0x91#8,
    0xf5#8, 0x03#8, 0x01#8, 0xaa#8, 0x1f#8, 0x61#8, 0x00#8, 0xf1#8, 0x34#8, 0x01#8, 0x88#8, 0x9a#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x88#8, 0x02#8, 0x40#8, 0xb2#8, 0xc0#8, 0x0a#8, 0x00#8, 0xf9#8,
    0xc8#8, 0x4e#8, 0x00#8, 0xa9#8, 0x62#8, 0x06#8, 0x00#8, 0x91#8, 0xf4#8, 0x4f#8, 0x42#8, 0xa9#8, 0xf6#8, 0x57#8, 0x41#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc3#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x50, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x74, kind := .jump26, target := .sym "memmove" false, addend := 0 },
    { offset := 0x78, kind := .call26, target := .sym stringInitCopyCtorExtNoEhThrowSym true, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`124` B, `31` insns, `3` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `-fexceptions`
    `std::__1::basic_string<char>::__init_copy_ctor_external(const char*, size_t)`. -/
@[expose] def stringInitCopyCtorExtEhCanonAtom : CodeAtom := {
  id := canonStringInitCopyCtorExtEhId,
  debugName := ".text._ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE25__init_copy_ctor_externalEPKcm.eh",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbd#8, 0xa9#8, 0xf6#8, 0x57#8, 0x01#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
    0x5f#8, 0x24#8, 0x00#8, 0xb1#8, 0x22#8, 0x03#8, 0x00#8, 0x54#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8, 0x5f#8, 0x58#8, 0x00#8, 0xf1#8,
    0x88#8, 0x00#8, 0x00#8, 0x54#8, 0x68#8, 0x7a#8, 0x1f#8, 0x53#8, 0x08#8, 0x14#8, 0x00#8, 0x38#8, 0x0e#8, 0x00#8, 0x00#8, 0x14#8,
    0x68#8, 0xf2#8, 0x7d#8, 0x92#8, 0x49#8, 0x03#8, 0x80#8, 0x52#8, 0xf6#8, 0x03#8, 0x00#8, 0xaa#8, 0x08#8, 0x21#8, 0x00#8, 0x91#8,
    0xf5#8, 0x03#8, 0x01#8, 0xaa#8, 0x1f#8, 0x61#8, 0x00#8, 0xf1#8, 0x34#8, 0x01#8, 0x88#8, 0x9a#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0x88#8, 0x02#8, 0x40#8, 0xb2#8, 0xc0#8, 0x0a#8, 0x00#8, 0xf9#8,
    0xc8#8, 0x4e#8, 0x00#8, 0xa9#8, 0x62#8, 0x06#8, 0x00#8, 0x91#8, 0xf4#8, 0x4f#8, 0x42#8, 0xa9#8, 0xf6#8, 0x57#8, 0x41#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc3#8, 0xa8#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x50, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x74, kind := .jump26, target := .sym "memmove" false, addend := 0 },
    { offset := 0x78, kind := .call26, target := .sym stringInitCopyCtorExtEhThrowSym true, addend := 0 }
  ]
}

/-! ## 3. Decidable (`by decide`) Matchers & Non-GOT Relocation Facts -/

/-- Decidable (`by decide`) matcher for LLVM 22 `libc++` `-fno-exceptions`
    `std::__1::basic_string<char>::__init_copy_ctor_external(const char*, size_t)`. -/
@[expose] def isStringInitCopyCtorExtNoEhAtom (atom : CodeAtom)
    (throwLenSym : String := stringInitCopyCtorExtNoEhThrowSym) : Bool :=
  let idMap := stringInitCopyCtorExtIdMap1 canonStringInitCopyCtorExtNoEhId atom.id
  let symMap := stringInitCopyCtorExtNoEhSymMap throwLenSym
  atom.bytes == stringInitCopyCtorExtNoEhCanonAtom.bytes &&
  atom.relocs == stringInitCopyCtorExtNoEhCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for LLVM 22 `libc++` `-fexceptions`
    `std::__1::basic_string<char>::__init_copy_ctor_external(const char*, size_t)`. -/
@[expose] def isStringInitCopyCtorExtEhAtom (atom : CodeAtom)
    (throwLenSym : String := stringInitCopyCtorExtEhThrowSym) : Bool :=
  let idMap := stringInitCopyCtorExtIdMap1 canonStringInitCopyCtorExtEhId atom.id
  let symMap := stringInitCopyCtorExtEhSymMap throwLenSym
  atom.bytes == stringInitCopyCtorExtEhCanonAtom.bytes &&
  atom.relocs == stringInitCopyCtorExtEhCanonAtom.relocs.map (remapReloc0 idMap symMap) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- All relocations of `stringInitCopyCtorExtNoEhCanonAtom` are non-GOT. -/
theorem stringInitCopyCtorExtNoEhCanonAtom_nonGot :
    nonGotRelocs stringInitCopyCtorExtNoEhCanonAtom.relocs = true := by
  decide

/-- All relocations of `stringInitCopyCtorExtEhCanonAtom` are non-GOT. -/
theorem stringInitCopyCtorExtEhCanonAtom_nonGot :
    nonGotRelocs stringInitCopyCtorExtEhCanonAtom.relocs = true := by
  decide

/-! ## 4. Placement Transport Lemmas (`pullPlacement0`) -/

private theorem codeAtomLoaded_of_retag0_match {real canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : real.id = idMap canon.id)
    (halignCanon : canon.align = 4)
    (halign : Nat.max real.align 4 % 4 = 0)
    (hbytes : real.bytes = canon.bytes)
    (hrels : real.relocs = canon.relocs.map (remapReloc0 idMap symMap))
    (hng : nonGotRelocs canon.relocs = true) :
    CodeAtomLoaded real pl ⊢ CodeAtomLoaded canon (pullPlacement0 pl idMap symMap) := by
  have halign' : Nat.max real.align 4 % Nat.max canon.align 4 = 0 := by
    simpa [halignCanon] using halign
  have hpairs : relocPairTargetsAgree real.relocs canon.relocs = true := by
    rw [hrels]
    have hmap : canon.relocs.map (remapReloc0 idMap symMap) =
        canon.relocs.map (remapReloc idMap symMap (fun _ => 0#64) 0) :=
      List.map_congr_left fun r _ => (remapReloc_zero_eq idMap symMap r).symm
    rw [hmap]
    exact relocPairTargetsAgree_of_retaggable idMap symMap (fun _ => 0#64) 0
      (retaggableRelocs_of_nonGot hng) (fun r _ => by omega)
  exact CodeAtomLoaded.retag0 hid halign' hbytes hrels hpairs

private theorem atomVeneersLoaded_of_retag0 {real canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : real.id = idMap canon.id)
    (hrels : real.relocs = canon.relocs.map (remapReloc0 idMap symMap)) :
    AtomVeneersLoaded real pl ⊢ AtomVeneersLoaded canon (pullPlacement0 pl idMap symMap) := by
  unfold AtomVeneersLoaded
  apply pers_mono
  apply sepForall_intro; intro r
  apply sepForall_intro; intro v
  apply sepImp_intro
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun ⟨hmem, hkind, hven⟩ => ?_
  have hmem' : remapReloc0 idMap symMap r ∈ real.relocs := by
    rw [hrels]; exact List.mem_map_of_mem hmem
  have hkind' : (remapReloc0 idMap symMap r).kind = .call26 ∨
      (remapReloc0 idMap symMap r).kind = .jump26 := by
    simpa [remapReloc0, remapReloc0For] using hkind
  have hven' : pl.veneerAt real.id (remapReloc0 idMap symMap r).offset = some v := by
    simpa [pullPlacement0, hid, remapReloc0, remapReloc0For] using hven
  have hres : (pullPlacement0 pl idMap symMap).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc0 idMap symMap r).target (remapReloc0 idMap symMap r).addend := by
    simp [pullPlacement0_resolveTarget, remapReloc0, remapReloc0For]
  refine Entails.trans (sepForall_elim _ (remapReloc0 idMap symMap r)) ?_
  refine Entails.trans (sepForall_elim _ v) ?_
  rw [hres]
  exact Entails.trans
    (pure_sepConj_intro_left ⟨hmem', hkind', hven'⟩ Entails.rfl)
    (sepImp_mp_symm _ _)

/-- Transport `CodeAtomLoaded real pl` onto `stringInitCopyCtorExtNoEhCanonAtom` under
    `pullPlacement0`. -/
theorem codeAtomLoaded_of_stringInitCopyCtorExtNoEh_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded stringInitCopyCtorExtNoEhCanonAtom
        (pullPlacement0 pl
          (stringInitCopyCtorExtIdMap1 canonStringInitCopyCtorExtNoEhId real.id)
          (stringInitCopyCtorExtNoEhSymMap throwLenSym)) := by
  unfold isStringInitCopyCtorExtNoEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [stringInitCopyCtorExtIdMap1, stringInitCopyCtorExtNoEhCanonAtom,
      canonStringInitCopyCtorExtNoEhId])
    rfl hAlign hBytes hRels stringInitCopyCtorExtNoEhCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `stringInitCopyCtorExtNoEhCanonAtom` under
    `pullPlacement0`. -/
theorem atomVeneersLoaded_of_stringInitCopyCtorExtNoEh_match {real : CodeAtom}
    {pl : LinkPlacement} {throwLenSym : String}
    (hMatch : isStringInitCopyCtorExtNoEhAtom real throwLenSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded stringInitCopyCtorExtNoEhCanonAtom
        (pullPlacement0 pl
          (stringInitCopyCtorExtIdMap1 canonStringInitCopyCtorExtNoEhId real.id)
          (stringInitCopyCtorExtNoEhSymMap throwLenSym)) := by
  unfold isStringInitCopyCtorExtNoEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [stringInitCopyCtorExtIdMap1, stringInitCopyCtorExtNoEhCanonAtom,
      canonStringInitCopyCtorExtNoEhId])
    hRels

/-- Transport `CodeAtomLoaded real pl` onto `stringInitCopyCtorExtEhCanonAtom` under
    `pullPlacement0`. -/
theorem codeAtomLoaded_of_stringInitCopyCtorExtEh_match {real : CodeAtom} {pl : LinkPlacement}
    {throwLenSym : String}
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded stringInitCopyCtorExtEhCanonAtom
        (pullPlacement0 pl
          (stringInitCopyCtorExtIdMap1 canonStringInitCopyCtorExtEhId real.id)
          (stringInitCopyCtorExtEhSymMap throwLenSym)) := by
  unfold isStringInitCopyCtorExtEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [stringInitCopyCtorExtIdMap1, stringInitCopyCtorExtEhCanonAtom,
      canonStringInitCopyCtorExtEhId])
    rfl hAlign hBytes hRels stringInitCopyCtorExtEhCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `stringInitCopyCtorExtEhCanonAtom` under
    `pullPlacement0`. -/
theorem atomVeneersLoaded_of_stringInitCopyCtorExtEh_match {real : CodeAtom}
    {pl : LinkPlacement} {throwLenSym : String}
    (hMatch : isStringInitCopyCtorExtEhAtom real throwLenSym = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded stringInitCopyCtorExtEhCanonAtom
        (pullPlacement0 pl
          (stringInitCopyCtorExtIdMap1 canonStringInitCopyCtorExtEhId real.id)
          (stringInitCopyCtorExtEhSymMap throwLenSym)) := by
  unfold isStringInitCopyCtorExtEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [stringInitCopyCtorExtIdMap1, stringInitCopyCtorExtEhCanonAtom,
      canonStringInitCopyCtorExtEhId])
    hRels

end -- public section

/-! ## 5. Self-Match Sanity Checks -/

private example : isStringInitCopyCtorExtNoEhAtom stringInitCopyCtorExtNoEhCanonAtom = true := by
  decide

private example :
    isStringInitCopyCtorExtNoEhAtom
      { stringInitCopyCtorExtNoEhCanonAtom with
        id := ⟨"other_obj", 7⟩
        relocs := stringInitCopyCtorExtNoEhCanonAtom.relocs.map
          (remapReloc0 id
            (stringInitCopyCtorExtNoEhSymMap
              "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nin220108Ev")) }
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nin220108Ev" = true := by
  decide

private example : isStringInitCopyCtorExtEhAtom stringInitCopyCtorExtEhCanonAtom = true := by
  decide

private example :
    isStringInitCopyCtorExtEhAtom
      { stringInitCopyCtorExtEhCanonAtom with
        id := ⟨"other_obj", 8⟩
        relocs := stringInitCopyCtorExtEhCanonAtom.relocs.map
          (remapReloc0 id
            (stringInitCopyCtorExtEhSymMap
              "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nie220108Ev")) }
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nie220108Ev" = true := by
  decide

end VerifiedLibraries.Libcxx
