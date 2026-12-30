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
# Canonical Byte-Matched `CodeAtom` Templates for LLVM 22 `libc++` `-fexceptions` `stdexcept.cpp`

Defines the canonical AArch64 `CodeAtom` templates, `by decide` byte/relocation matchers, and
placement-transport lemmas for the `-fexceptions` builds of `std::runtime_error` in LLVM 22
`libc++` `stdexcept.cpp`:
1. `runtimeErrorCtorEhCanonAtom`: `std::runtime_error::runtime_error(const char*)`
   (`_ZNSt13runtime_errorC2EPKc` / `_ZNSt13runtime_errorC1EPKc`, `124` B, `31` insns, `7` `.sym`
   relocs: `_ZTVSt13runtime_error + 16`, `strlen`, `_Znwm`, `memcpy`, `_ZNSt9exceptionD2Ev`,
   `_Unwind_Resume`, including the cold unwind landing pad at `+0x68..+0x78`).
2. `runtimeErrorDtorEhCanonAtom`: `std::runtime_error::~runtime_error()`
   (`_ZNSt13runtime_errorD2Ev` / `_ZNSt13runtime_errorD1Ev`, `84` B, `21` insns, `5` `.sym`
   relocs: `_ZTVSt13runtime_error + 16`, `_ZNSt9exceptionD2Ev`, `_ZdlPv`, with `-fexceptions`
   frame-pointer scheduling at `+0x2c..+0x3c`).

All relocations on both templates are non-GOT `.sym` relocations (zero `.atom` relocations), so
`pullPlacement0 pl (stdExceptEhIdMap1 canonId atom.id) id` preserves all symbol addresses verbatim
while transporting `CodeAtomLoaded` and `AtomVeneersLoaded` from any matching downstream ELF atom.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 AtomSep AtomSep.ObjLink AtomSep.ABI.V2

/-! ## 1. Canonical Atom IDs & Placement ID Map -/

/-- Canonical `AtomId` for `-fexceptions` `std::runtime_error::runtime_error(const char*)`. -/
@[expose] public def canonRuntimeErrorCtorEhId : AtomId :=
  AtomId.mk "libcxx_stdexcept_eh_canon" 0

/-- Canonical `AtomId` for `-fexceptions` `std::runtime_error::~runtime_error()`. -/
@[expose] public def canonRuntimeErrorDtorEhId : AtomId :=
  AtomId.mk "libcxx_stdexcept_eh_canon" 1

/-- Rebind a single canonical `AtomId` (`canonId ↦ realId`), fixing all others. -/
@[expose] public def stdExceptEhIdMap1 (canonId realId : AtomId) (id : AtomId) : AtomId :=
  if id == canonId then realId else id

/-! ## 2. Canonical `CodeAtom` Templates -/

/-- Canonical `CodeAtom` (`124` B, `31` insns, `7` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `-fexceptions` `std::runtime_error::runtime_error(const char*)`
    (`_ZNSt13runtime_errorC2EPKc` / `_ZNSt13runtime_errorC1EPKc`). -/
@[expose] public def runtimeErrorCtorEhCanonAtom : CodeAtom := {
  id := canonRuntimeErrorCtorEhId,
  debugName := ".text._ZNSt13runtime_errorC2EPKc",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbd#8, 0xa9#8, 0xf6#8, 0x57#8, 0x01#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
    0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x08#8, 0x00#8, 0x00#8, 0xf9#8,
    0xe0#8, 0x03#8, 0x01#8, 0xaa#8, 0xf4#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8,
    0x00#8, 0x64#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x16#8, 0x60#8, 0x00#8, 0x91#8, 0x15#8, 0x54#8, 0x00#8, 0xa9#8,
    0xa2#8, 0x06#8, 0x00#8, 0x91#8, 0x1f#8, 0x10#8, 0x00#8, 0xb9#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x76#8, 0x06#8, 0x00#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x42#8, 0xa9#8, 0xf6#8, 0x57#8, 0x41#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0xc3#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x10, kind := .adrpHi21, target := .sym "_ZTVSt13runtime_error" false, addend := 16 },
    { offset := 0x14, kind := .addLo12, target := .sym "_ZTVSt13runtime_error" false, addend := 16 },
    { offset := 0x28, kind := .call26, target := .sym "strlen" false, addend := 0 },
    { offset := 0x34, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0x50, kind := .call26, target := .sym "memcpy" false, addend := 0 },
    { offset := 0x70, kind := .call26, target := .sym "_ZNSt9exceptionD2Ev" false, addend := 0 },
    { offset := 0x78, kind := .call26, target := .sym "_Unwind_Resume" false, addend := 0 }
  ]
}

/-- Canonical `CodeAtom` (`84` B, `21` insns, `5` non-GOT `.sym` relocs) for LLVM 22 `libc++`
    `-fexceptions` `std::runtime_error::~runtime_error()`
    (`_ZNSt13runtime_errorD2Ev` / `_ZNSt13runtime_errorD1Ev`). -/
@[expose] public def runtimeErrorDtorEhCanonAtom : CodeAtom := {
  id := canonRuntimeErrorDtorEhId,
  debugName := ".text._ZNSt13runtime_errorD2Ev",
  align := 4,
  bytes := [
    0x08#8, 0x04#8, 0x40#8, 0xf9#8, 0x09#8, 0x00#8, 0x00#8, 0x90#8, 0x29#8, 0x01#8, 0x00#8, 0x91#8, 0x09#8, 0x00#8, 0x00#8, 0xf9#8,
    0x0a#8, 0x81#8, 0x5f#8, 0xb8#8, 0x49#8, 0x05#8, 0x00#8, 0x51#8, 0x5f#8, 0x01#8, 0x00#8, 0x71#8, 0x09#8, 0x81#8, 0x1f#8, 0xb8#8,
    0x4d#8, 0x00#8, 0x00#8, 0x54#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8, 0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf3#8, 0x0b#8, 0x00#8, 0xf9#8,
    0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x08#8, 0x61#8, 0x00#8, 0xd1#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x08#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xf3#8, 0x0b#8, 0x40#8, 0xf9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8,
    0x00#8, 0x00#8, 0x00#8, 0x14#8
  ],
  relocs := [
    { offset := 0x4, kind := .adrpHi21, target := .sym "_ZTVSt13runtime_error" false, addend := 16 },
    { offset := 0x8, kind := .addLo12, target := .sym "_ZTVSt13runtime_error" false, addend := 16 },
    { offset := 0x24, kind := .jump26, target := .sym "_ZNSt9exceptionD2Ev" false, addend := 0 },
    { offset := 0x40, kind := .call26, target := .sym "_ZdlPv" false, addend := 0 },
    { offset := 0x50, kind := .jump26, target := .sym "_ZNSt9exceptionD2Ev" false, addend := 0 }
  ]
}

/-! ## 3. Decidable (`by decide`) Matchers & Non-GOT Relocation Facts -/

/-- Decidable (`by decide`) matcher for LLVM 22 `libc++` `-fexceptions`
    `std::runtime_error::runtime_error(const char*)`. -/
@[expose] public def isRuntimeErrorCtorEhAtom (atom : CodeAtom) : Bool :=
  let idMap := stdExceptEhIdMap1 canonRuntimeErrorCtorEhId atom.id
  atom.bytes == runtimeErrorCtorEhCanonAtom.bytes &&
  atom.relocs == runtimeErrorCtorEhCanonAtom.relocs.map (remapReloc0 idMap id) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Decidable (`by decide`) matcher for LLVM 22 `libc++` `-fexceptions`
    `std::runtime_error::~runtime_error()`. -/
@[expose] public def isRuntimeErrorDtorEhAtom (atom : CodeAtom) : Bool :=
  let idMap := stdExceptEhIdMap1 canonRuntimeErrorDtorEhId atom.id
  atom.bytes == runtimeErrorDtorEhCanonAtom.bytes &&
  atom.relocs == runtimeErrorDtorEhCanonAtom.relocs.map (remapReloc0 idMap id) &&
  (Nat.max atom.align 4 % 4 == 0)

/-- All relocations of `runtimeErrorCtorEhCanonAtom` are non-GOT with matching `.adrpHi21`/`.addLo12`
    pair target and addend. -/
public theorem runtimeErrorCtorEhCanonAtom_nonGot :
    nonGotRelocs runtimeErrorCtorEhCanonAtom.relocs = true := by
  decide

/-- All relocations of `runtimeErrorDtorEhCanonAtom` are non-GOT with matching `.adrpHi21`/`.addLo12`
    pair target and addend. -/
public theorem runtimeErrorDtorEhCanonAtom_nonGot :
    nonGotRelocs runtimeErrorDtorEhCanonAtom.relocs = true := by
  decide

/-! ## 4. Placement Transport Lemmas -/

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

/-- Transport `CodeAtomLoaded real pl` onto `runtimeErrorCtorEhCanonAtom` under `pullPlacement0`. -/
public theorem codeAtomLoaded_of_runtimeErrorCtorEh_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isRuntimeErrorCtorEhAtom real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded runtimeErrorCtorEhCanonAtom
        (pullPlacement0 pl (stdExceptEhIdMap1 canonRuntimeErrorCtorEhId real.id) id) := by
  unfold isRuntimeErrorCtorEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [stdExceptEhIdMap1, runtimeErrorCtorEhCanonAtom, canonRuntimeErrorCtorEhId])
    rfl hAlign hBytes hRels runtimeErrorCtorEhCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `runtimeErrorCtorEhCanonAtom` under `pullPlacement0`. -/
public theorem atomVeneersLoaded_of_runtimeErrorCtorEh_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isRuntimeErrorCtorEhAtom real = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded runtimeErrorCtorEhCanonAtom
        (pullPlacement0 pl (stdExceptEhIdMap1 canonRuntimeErrorCtorEhId real.id) id) := by
  unfold isRuntimeErrorCtorEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [stdExceptEhIdMap1, runtimeErrorCtorEhCanonAtom, canonRuntimeErrorCtorEhId]) hRels

/-- Transport `CodeAtomLoaded real pl` onto `runtimeErrorDtorEhCanonAtom` under `pullPlacement0`. -/
public theorem codeAtomLoaded_of_runtimeErrorDtorEh_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isRuntimeErrorDtorEhAtom real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded runtimeErrorDtorEhCanonAtom
        (pullPlacement0 pl (stdExceptEhIdMap1 canonRuntimeErrorDtorEhId real.id) id) := by
  unfold isRuntimeErrorDtorEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  exact codeAtomLoaded_of_retag0_match
    (by simp [stdExceptEhIdMap1, runtimeErrorDtorEhCanonAtom, canonRuntimeErrorDtorEhId])
    rfl hAlign hBytes hRels runtimeErrorDtorEhCanonAtom_nonGot

/-- Transport `AtomVeneersLoaded real pl` onto `runtimeErrorDtorEhCanonAtom` under `pullPlacement0`. -/
public theorem atomVeneersLoaded_of_runtimeErrorDtorEh_match {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isRuntimeErrorDtorEhAtom real = true) :
    AtomVeneersLoaded real pl ⊢
      AtomVeneersLoaded runtimeErrorDtorEhCanonAtom
        (pullPlacement0 pl (stdExceptEhIdMap1 canonRuntimeErrorDtorEhId real.id) id) := by
  unfold isRuntimeErrorDtorEhAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨_, hRels⟩, _⟩ := hMatch
  exact atomVeneersLoaded_of_retag0
    (by simp [stdExceptEhIdMap1, runtimeErrorDtorEhCanonAtom, canonRuntimeErrorDtorEhId]) hRels

/-! ## 5. Self-Match Sanity Checks -/

private example : isRuntimeErrorCtorEhAtom runtimeErrorCtorEhCanonAtom = true := by decide

private example :
    isRuntimeErrorCtorEhAtom { runtimeErrorCtorEhCanonAtom with id := ⟨"other_obj", 42⟩ } = true := by
  decide

private example : isRuntimeErrorDtorEhAtom runtimeErrorDtorEhCanonAtom = true := by decide

private example :
    isRuntimeErrorDtorEhAtom { runtimeErrorDtorEhCanonAtom with id := ⟨"other_obj", 99⟩ } = true := by
  decide

end VerifiedLibraries.Libcxx
