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
# Canonical Byte-Matched `CodeAtom` Templates for LLVM 22 `-fexceptions` `basic_string<char>` Ctor & Append

Defines canonical AArch64 `CodeAtom` templates, dead-reloc-agnostic `by decide` matchers,
live-veneer predicates, and placement-transport lemmas for two LLVM 22 `libc++` `-fexceptions`
`std::__1::basic_string<char>` header templates:
1. `stringCstrCtorEhCanonAtom`: `basic_string<char>::basic_string(const char*)` (`C2`, `148` B / `37` insns,
   live `.call26` relocs at `+0x1c` `strlen`, `+0x58` `_Znwm`, `+0x78` `memmove`, and dead `+0x90`
   `__throw_length_error` unconstrained under `isStringCstrCtorEhAtom`).
2. `stringAppendStrEhCanonAtom`: `basic_string<char>::append(const basic_string&)` (`216` B / `54` insns,
   live `.call26` relocs at `+0x78` `__grow_by_and_replace` and `+0xa0` `memmove`, `0` dead relocs).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace VerifiedLibraries.Libcxx.StringEh

open Arm64 AtomSep AtomSep.ObjLink AtomSep.ABI.V2

@[expose] def canonStringCstrCtorEhId : AtomId := AtomId.mk "libcxx_string_eh_canon" 0
@[expose] def canonStringAppendStrEhId : AtomId := AtomId.mk "libcxx_string_eh_canon" 1

@[expose] def stringEhThrowLenSym : String :=
  "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqe220108Ev"

@[expose] def stringGrowByAndReplaceSym : String :=
  "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc"

@[expose] def stringCstrCtorEhCanonAtom : CodeAtom := {
  id := canonStringCstrCtorEhId,
  debugName := ".text._ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEC2B9nqe220108ILi0EEEPKc",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbd#8, 0xa9#8, 0xf6#8, 0x57#8, 0x01#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
    0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xf4#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x1f#8, 0x24#8, 0x00#8, 0xb1#8, 0x62#8, 0x03#8, 0x00#8, 0x54#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0x1f#8, 0x58#8, 0x00#8, 0xf1#8,
    0x88#8, 0x00#8, 0x00#8, 0x54#8, 0xa8#8, 0x7a#8, 0x1f#8, 0x53#8, 0x68#8, 0x16#8, 0x00#8, 0x38#8, 0x0c#8, 0x00#8, 0x00#8, 0x14#8,
    0xa8#8, 0xf2#8, 0x7d#8, 0x92#8, 0x49#8, 0x03#8, 0x80#8, 0x52#8, 0x08#8, 0x21#8, 0x00#8, 0x91#8, 0x1f#8, 0x61#8, 0x00#8, 0xf1#8,
    0x36#8, 0x01#8, 0x88#8, 0x9a#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc8#8, 0x02#8, 0x40#8, 0xb2#8,
    0x60#8, 0x0a#8, 0x00#8, 0xf9#8, 0x68#8, 0x56#8, 0x00#8, 0xa9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8,
    0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0xe2#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x7f#8, 0x6a#8, 0x35#8, 0x38#8,
    0xf4#8, 0x4f#8, 0x42#8, 0xa9#8, 0xf6#8, 0x57#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc3#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x1c, kind := .call26, target := .sym "strlen" false, addend := 0 },
    { offset := 0x58, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x78, kind := .call26, target := .sym "memmove" false, addend := 0 },
    { offset := 0x90, kind := .call26, target := .sym "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqe220108Ev" true, addend := 0 }
  ]
}

@[expose] def stringAppendStrEhCanonAtom : CodeAtom := {
  id := canonStringAppendStrEhId,
  debugName := ".text._ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendB9nqe220108ERKS5_",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbd#8, 0xa9#8, 0xf6#8, 0x57#8, 0x01#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
    0x2a#8, 0x00#8, 0x40#8, 0x39#8, 0x2c#8, 0xac#8, 0x40#8, 0xa9#8, 0x0d#8, 0x00#8, 0x40#8, 0x39#8, 0xc9#8, 0x02#8, 0x80#8, 0x52#8,
    0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x5f#8, 0x01#8, 0x00#8, 0x72#8, 0x4a#8, 0xfd#8, 0x41#8, 0xd3#8, 0x67#8, 0x15#8, 0x81#8, 0x9a#8,
    0x08#8, 0x2c#8, 0x40#8, 0xa9#8, 0x46#8, 0x01#8, 0x8c#8, 0x9a#8, 0xbf#8, 0x01#8, 0x00#8, 0x72#8, 0x0a#8, 0xf9#8, 0x7f#8, 0x92#8,
    0x0c#8, 0x1d#8, 0x41#8, 0xd3#8, 0x4a#8, 0x05#8, 0x00#8, 0xd1#8, 0x21#8, 0x01#8, 0x8a#8, 0x9a#8, 0x1f#8, 0x01#8, 0x40#8, 0xf2#8,
    0x94#8, 0x01#8, 0x8b#8, 0x9a#8, 0x29#8, 0x00#8, 0x14#8, 0xcb#8, 0x3f#8, 0x01#8, 0x06#8, 0xeb#8, 0x22#8, 0x01#8, 0x00#8, 0x54#8,
    0xc8#8, 0x00#8, 0x01#8, 0xcb#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xe3#8, 0x03#8, 0x14#8, 0xaa#8, 0x02#8, 0x01#8, 0x14#8, 0x8b#8,
    0xe4#8, 0x03#8, 0x14#8, 0xaa#8, 0xe5#8, 0x03#8, 0x1f#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x12#8, 0x00#8, 0x00#8, 0x14#8,
    0x26#8, 0x02#8, 0x00#8, 0xb4#8, 0x69#8, 0x0a#8, 0x40#8, 0xf9#8, 0x1f#8, 0x01#8, 0x40#8, 0xf2#8, 0xe1#8, 0x03#8, 0x07#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x06#8, 0xaa#8, 0xf6#8, 0x03#8, 0x06#8, 0xaa#8, 0x35#8, 0x15#8, 0x93#8, 0x9a#8, 0xa0#8, 0x02#8, 0x14#8, 0x8b#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x69#8, 0x02#8, 0x40#8, 0x39#8, 0x88#8, 0x02#8, 0x16#8, 0x8b#8, 0x89#8, 0x00#8, 0x00#8, 0x37#8,
    0x09#8, 0x79#8, 0x1f#8, 0x53#8, 0x69#8, 0x02#8, 0x00#8, 0x39#8, 0x02#8, 0x00#8, 0x00#8, 0x14#8, 0x68#8, 0x06#8, 0x00#8, 0xf9#8,
    0xbf#8, 0x6a#8, 0x28#8, 0x38#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xf4#8, 0x4f#8, 0x42#8, 0xa9#8, 0xf6#8, 0x57#8, 0x41#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc3#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
    { offset := 0x78, kind := .call26, target := .sym "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE21__grow_by_and_replaceEmmmmmmPKc" false, addend := 0 },
    { offset := 0xa0, kind := .call26, target := .sym "memmove" false, addend := 0 }
  ]
}

@[expose] def stringEhIdMap1 (canonId realId : AtomId) (id : AtomId) : AtomId :=
  if id == canonId then realId else id

@[expose] def stringEhDummyReloc : RelocSite :=
  { offset := 0, kind := .call26, target := .sym "" false, addend := 0 }

/-- Dead-reloc-agnostic `by decide` matcher for `-fexceptions` `basic_string(const char*)` (`C2`).
    Matches exact bytes, alignment, and live relocs (`0x1c` `strlen`, `0x58` `_Znwm`, `0x78` `memmove`)
    while allowing any `.call26` target at the dead throw offset `0x90`. -/
@[expose] def isStringCstrCtorEhAtom (atom : CodeAtom) : Bool :=
  let d := stringEhDummyReloc
  atom.bytes == stringCstrCtorEhCanonAtom.bytes &&
  atom.relocs.length == 4 &&
  atom.relocs.getD 0 d == { offset := 0x1c, kind := .call26, target := .sym "strlen" false, addend := 0 } &&
  atom.relocs.getD 1 d == { offset := 0x58, kind := .call26, target := .sym "_Znwm" false, addend := 0 } &&
  atom.relocs.getD 2 d == { offset := 0x78, kind := .call26, target := .sym "memmove" false, addend := 0 } &&
  (atom.relocs.getD 3 d).offset == 0x90 &&
  (atom.relocs.getD 3 d).kind == .call26 &&
  (Nat.max atom.align 4 % 4 == 0)

/-- `by decide` matcher for `-fexceptions` `basic_string::append(const basic_string&)`. -/
@[expose] def isStringAppendStrEhAtom (atom : CodeAtom) : Bool :=
  let idMap := stringEhIdMap1 canonStringAppendStrEhId atom.id
  atom.bytes == stringAppendStrEhCanonAtom.bytes &&
  atom.relocs == stringAppendStrEhCanonAtom.relocs.map (remapReloc0 idMap id) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Pullback placement for `stringCstrCtorEhCanonAtom` resolving dead throw site `r3` arbitrarily. -/
@[expose] def stringCstrCtorEhPlacement (pl : LinkPlacement) (realId : AtomId)
    (r3 : RelocSite) : LinkPlacement :=
  let base := pullPlacement0 pl (stringEhIdMap1 canonStringCstrCtorEhId realId) id
  { base with
    symAddr := fun s =>
      if s == stringEhThrowLenSym then pl.resolveTarget r3.target r3.addend
      else base.symAddr s
    undefWeak := fun s =>
      if s == stringEhThrowLenSym then pl.isUndefWeakTarget r3.target
      else base.undefWeak s }

@[simp] theorem stringCstrCtorEhPlacement_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (r3 : RelocSite) :
    (stringCstrCtorEhPlacement pl realId r3).atomAddr canonStringCstrCtorEhId = pl.atomAddr realId := by
  simp [stringCstrCtorEhPlacement, stringEhIdMap1]

@[simp] theorem stringCstrCtorEhPlacement_veneerAt (pl : LinkPlacement) (realId : AtomId)
    (r3 : RelocSite) (off : Nat) :
    (stringCstrCtorEhPlacement pl realId r3).veneerAt canonStringCstrCtorEhId off =
      pl.veneerAt realId off := by
  simp [stringCstrCtorEhPlacement, stringEhIdMap1]

@[simp] theorem stringCstrCtorEhPlacement_symAddr_strlen (pl : LinkPlacement) (realId : AtomId)
    (r3 : RelocSite) :
    (stringCstrCtorEhPlacement pl realId r3).symAddr "strlen" = pl.symAddr "strlen" := by
  simp [stringCstrCtorEhPlacement, stringEhThrowLenSym]

@[simp] theorem stringCstrCtorEhPlacement_symAddr_new (pl : LinkPlacement) (realId : AtomId)
    (r3 : RelocSite) :
    (stringCstrCtorEhPlacement pl realId r3).symAddr "_Znwm" = pl.symAddr "_Znwm" := by
  simp [stringCstrCtorEhPlacement, stringEhThrowLenSym]

@[simp] theorem stringCstrCtorEhPlacement_symAddr_memmove (pl : LinkPlacement) (realId : AtomId)
    (r3 : RelocSite) :
    (stringCstrCtorEhPlacement pl realId r3).symAddr "memmove" = pl.symAddr "memmove" := by
  simp [stringCstrCtorEhPlacement, stringEhThrowLenSym]

/-- Transport `CodeAtomLoaded real pl` onto `stringCstrCtorEhCanonAtom`. -/
theorem stringCstrCtorEh_atomCodeLoaded {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isStringCstrCtorEhAtom real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded stringCstrCtorEhCanonAtom
        (stringCstrCtorEhPlacement pl real.id (real.relocs.getD 3 stringEhDummyReloc)) := by
  unfold isStringCstrCtorEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨⟨⟨⟨⟨⟨hBytes, hLen⟩, hR0⟩, hR1⟩, hR2⟩, hR3Off⟩, hR3Kind⟩, hAlign⟩ := hMatch
  rcases real with ⟨rid, rdbg, ralign, rbytes, rrels⟩
  simp only at hBytes hLen hR0 hR1 hR2 hR3Off hR3Kind hAlign
  rcases rrels with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | _⟩⟩⟩⟩
  all_goals try (simp at hLen)
  · simp only [List.getD_cons_zero, List.getD_cons_succ] at hR0 hR1 hR2 hR3Off hR3Kind
    subst hR0 hR1 hR2
    have hCompat : ListForall₂
        (RelocCompat pl (stringCstrCtorEhPlacement pl rid r3) rid canonStringCstrCtorEhId)
        [{ offset := 0x1c, kind := .call26, target := .sym "strlen" false, addend := 0 },
         { offset := 0x58, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
         { offset := 0x78, kind := .call26, target := .sym "memmove" false, addend := 0 },
         r3]
        stringCstrCtorEhCanonAtom.relocs := by
      dsimp only [stringCstrCtorEhCanonAtom]
      refine ListForall₂.cons ?_ (ListForall₂.cons ?_ (ListForall₂.cons ?_
        (ListForall₂.cons ?_ ListForall₂.nil)))
      · refine ⟨rfl, rfl, by simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase],
          fun _ => ⟨by simp [LinkPlacement.isUndefWeakTarget],
            by simp⟩, fun h => by cases h⟩
      · refine ⟨rfl, rfl, by simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase],
          fun _ => ⟨by simp [LinkPlacement.isUndefWeakTarget],
            by simp⟩, fun h => by cases h⟩
      · refine ⟨rfl, rfl, by simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase],
          fun _ => ⟨by simp [LinkPlacement.isUndefWeakTarget],
            by simp⟩, fun h => by cases h⟩
      · refine ⟨hR3Off, hR3Kind,
          by simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, stringCstrCtorEhPlacement, stringEhThrowLenSym],
          fun _ => ⟨by simp [LinkPlacement.isUndefWeakTarget, stringCstrCtorEhPlacement, stringEhThrowLenSym],
            by rw [hR3Off]; simp⟩,
          fun h => by rw [hR3Kind] at h; cases h⟩
    have hPairs : relocPairTargetsAgree
        [{ offset := 0x1c, kind := .call26, target := .sym "strlen" false, addend := 0 },
         { offset := 0x58, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
         { offset := 0x78, kind := .call26, target := .sym "memmove" false, addend := 0 },
         r3]
        stringCstrCtorEhCanonAtom.relocs = true := by
      dsimp only [stringCstrCtorEhCanonAtom, relocPairTargetsAgree]
      simp [hR3Kind, Obj.RelocKind.isGotOrTlsIe, isRelaxPairHead]
    exact CodeAtomLoaded.transport (by simpa [stringCstrCtorEhCanonAtom] using hAlign) hBytes
      (stringCstrCtorEhPlacement_atomAddr pl rid r3).symm hCompat hPairs

/-- Transport `CodeAtomLoaded real pl` onto `stringAppendStrEhCanonAtom`. -/
theorem stringAppendStrEh_atomCodeLoaded {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isStringAppendStrEhAtom real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded stringAppendStrEhCanonAtom
        (pullPlacement0 pl (stringEhIdMap1 canonStringAppendStrEhId real.id) id) := by
  unfold isStringAppendStrEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  have hng : nonGotRelocs stringAppendStrEhCanonAtom.relocs = true := by decide
  have hPairs : relocPairTargetsAgree real.relocs stringAppendStrEhCanonAtom.relocs = true := by
    rw [hRels]
    have hmap : stringAppendStrEhCanonAtom.relocs.map
        (remapReloc0 (stringEhIdMap1 canonStringAppendStrEhId real.id) id) =
        stringAppendStrEhCanonAtom.relocs.map
        (remapReloc (stringEhIdMap1 canonStringAppendStrEhId real.id) id (fun _ => 0#64) 0) :=
      List.map_congr_left fun r _ => (remapReloc_zero_eq _ _ r).symm
    rw [hmap]
    exact relocPairTargetsAgree_of_retaggable _ _ (fun _ => 0#64) 0
      (retaggableRelocs_of_nonGot hng) (fun _ _ => by omega)
  exact CodeAtomLoaded.retag0 (by simp [stringEhIdMap1, stringAppendStrEhCanonAtom])
    (by simpa [stringAppendStrEhCanonAtom] using hAlign) hBytes hRels hPairs

end VerifiedLibraries.Libcxx.StringEh

end

namespace VerifiedLibraries.Libcxx.StringEh

private example : isStringCstrCtorEhAtom stringCstrCtorEhCanonAtom = true := by decide
private example : isStringAppendStrEhAtom stringAppendStrEhCanonAtom = true := by decide

end VerifiedLibraries.Libcxx.StringEh
