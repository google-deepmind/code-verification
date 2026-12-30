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
# Canonical Byte-Matched `CodeAtom` Templates for LLVM 22 `libc++` 16-Byte `shared_ptr` `std::vector`

Defines canonical AArch64 `CodeAtom`s, dead-reloc-agnostic / `TargetRef`-parametric `by decide`
matchers, live-veneer predicates, and placement-transport lemmas for LLVM 22 `libc++`
`-fno-exceptions` `std::__1::vector<T>` instantiated on any 16-byte `std::shared_ptr`-layout
move-and-zero element type:
1. `vecSharedPtr16EmplaceBackSlowCanonAtom`: `__emplace_back_slow_path(T&&)` (`316` B / `79` insns,
   live `_Znwm` at `+0x6c` and `_ZdlPvm` at `+0x114`; dead `__release_weak` at `+0xf0`,
   `__throw_length_error` at `+0x134`, and `__throw_bad_array_new_length` at `+0x138`
   unconstrained under `isVecSharedPtr16EmplaceBackSlowAtom`).
2. `vecSharedPtr16PushBackRvalCanonAtom`: `push_back(T&&)` (`76` B / `19` insns,
   `1` live `.call26` reloc at `+0x30` to `__emplace_back_slow_path(T&&)`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace VerifiedLibraries.Libcxx.Vector

open Arm64 AtomSep AtomSep.ObjLink AtomSep.ABI.V2

@[expose] def canonVecSharedPtr16EmplaceBackSlowId : AtomId :=
  AtomId.mk "libcxx_vec_sp16_canon" 0

@[expose] def canonVecSharedPtr16PushBackRvalId : AtomId :=
  AtomId.mk "libcxx_vec_sp16_canon" 1

@[expose] def vecSharedPtr16ReleaseWeakSym : String :=
  "_ZNSt3__119__shared_weak_count14__release_weakEv"

@[expose] def vecSharedPtr16ThrowLenSym : String :=
  "__libcxx_vec_sp16_throw_length_error"

@[expose] def vecSharedPtr16ThrowBadArraySym : String :=
  "_ZSt28__throw_bad_array_new_lengthB9nqn220108v"

@[expose] def vecSharedPtr16SlowSym : String :=
  "__libcxx_vec_sp16_emplace_back_slow_path"

@[expose] def vecSharedPtr16EmplaceBackSlowCanonAtom : CodeAtom := {
  id := canonVecSharedPtr16EmplaceBackSlowId,
  debugName := ".text.__libcxx_vec_sp16_emplace_back_slow_path",
  align := 4,
  bytes := [
    0xfd#8, 0x7b#8, 0xbb#8, 0xa9#8, 0x09#8, 0x20#8, 0x40#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf6#8, 0x57#8, 0x03#8, 0xa9#8,
    0xf9#8, 0x0b#8, 0x00#8, 0xf9#8, 0x16#8, 0x01#8, 0x09#8, 0xcb#8, 0xf8#8, 0x5f#8, 0x02#8, 0xa9#8, 0xc8#8, 0xfe#8, 0x44#8, 0x93#8,
    0xf4#8, 0x4f#8, 0x04#8, 0xa9#8, 0x08#8, 0x05#8, 0x00#8, 0x91#8, 0x0a#8, 0xfd#8, 0x7c#8, 0xd3#8, 0x4a#8, 0x08#8, 0x00#8, 0xb5#8,
    0x0a#8, 0x08#8, 0x40#8, 0xf9#8, 0xeb#8, 0xeb#8, 0x7c#8, 0xb2#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x49#8, 0x01#8, 0x09#8, 0xcb#8,
    0x2a#8, 0xfd#8, 0x43#8, 0x93#8, 0x5f#8, 0x01#8, 0x08#8, 0xeb#8, 0x48#8, 0x81#8, 0x88#8, 0x9a#8, 0x3f#8, 0x01#8, 0x0b#8, 0xeb#8,
    0x09#8, 0x00#8, 0xfe#8, 0x92#8, 0x08#8, 0x31#8, 0x89#8, 0x9a#8, 0x09#8, 0xfd#8, 0x7c#8, 0xd3#8, 0xe9#8, 0x06#8, 0x00#8, 0xb5#8,
    0x15#8, 0xed#8, 0x7c#8, 0xd3#8, 0xf4#8, 0x03#8, 0x01#8, 0xaa#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x88#8, 0x26#8, 0x40#8, 0xa9#8, 0x0a#8, 0x00#8, 0x16#8, 0x8b#8, 0x9f#8, 0x7e#8, 0x00#8, 0xa9#8, 0x17#8, 0x00#8, 0x15#8, 0x8b#8,
    0x55#8, 0x41#8, 0x00#8, 0x91#8, 0x74#8, 0x66#8, 0x40#8, 0xa9#8, 0x48#8, 0x25#8, 0x00#8, 0xa9#8, 0x8b#8, 0x02#8, 0x19#8, 0xeb#8,
    0x58#8, 0x01#8, 0x0b#8, 0x8b#8, 0x40#8, 0x03#8, 0x00#8, 0x54#8, 0xe8#8, 0x03#8, 0x14#8, 0xaa#8, 0xe9#8, 0x03#8, 0x18#8, 0xaa#8,
    0x0a#8, 0x2d#8, 0x40#8, 0xa9#8, 0x2a#8, 0x2d#8, 0x81#8, 0xa8#8, 0x1f#8, 0x7d#8, 0x81#8, 0xa8#8, 0x1f#8, 0x01#8, 0x19#8, 0xeb#8,
    0x81#8, 0xff#8, 0xff#8, 0x54#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8, 0x94#8, 0x42#8, 0x00#8, 0x91#8, 0x9f#8, 0x02#8, 0x19#8, 0xeb#8,
    0xc0#8, 0x01#8, 0x00#8, 0x54#8, 0x96#8, 0x06#8, 0x40#8, 0xf9#8, 0x96#8, 0xff#8, 0xff#8, 0xb4#8, 0xc8#8, 0x06#8, 0x40#8, 0xf9#8,
    0x09#8, 0x05#8, 0x00#8, 0xd1#8, 0xc9#8, 0x06#8, 0x00#8, 0xf9#8, 0x08#8, 0xff#8, 0xff#8, 0xb5#8, 0xc8#8, 0x02#8, 0x40#8, 0xf9#8,
    0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x08#8, 0x09#8, 0x40#8, 0xf9#8, 0x00#8, 0x01#8, 0x3f#8, 0xd6#8, 0xe0#8, 0x03#8, 0x16#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf1#8, 0xff#8, 0xff#8, 0x17#8, 0x74#8, 0x02#8, 0x40#8, 0xf9#8, 0x68#8, 0x0a#8, 0x40#8, 0xf9#8,
    0x78#8, 0x56#8, 0x00#8, 0xa9#8, 0x77#8, 0x0a#8, 0x00#8, 0xf9#8, 0x94#8, 0x00#8, 0x00#8, 0xb4#8, 0x01#8, 0x01#8, 0x14#8, 0xcb#8,
    0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8, 0xf4#8, 0x4f#8, 0x44#8, 0xa9#8,
    0xf6#8, 0x57#8, 0x43#8, 0xa9#8, 0xf9#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc5#8, 0xa8#8,
    0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8
  ],
  relocs := [
    { offset := 0x6c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
    { offset := 0xf0, kind := .call26, target := .sym "_ZNSt3__119__shared_weak_count14__release_weakEv" true, addend := 0 },
    { offset := 0x114, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
    { offset := 0x134, kind := .call26, target := .sym "__libcxx_vec_sp16_throw_length_error" true, addend := 0 },
    { offset := 0x138, kind := .call26, target := .sym "_ZSt28__throw_bad_array_new_lengthB9nqn220108v" true, addend := 0 }
  ]
}

@[expose] def vecSharedPtr16PushBackRvalCanonAtom : CodeAtom := {
  id := canonVecSharedPtr16PushBackRvalId,
  debugName := ".text.__libcxx_vec_sp16_push_back_rval",
  align := 4,
  bytes := [
    0x08#8, 0xa4#8, 0x40#8, 0xa9#8, 0x1f#8, 0x01#8, 0x09#8, 0xeb#8, 0xc2#8, 0x00#8, 0x00#8, 0x54#8, 0x29#8, 0x28#8, 0x40#8, 0xa9#8,
    0x09#8, 0x29#8, 0x81#8, 0xa8#8, 0x3f#8, 0x7c#8, 0x00#8, 0xa9#8, 0x08#8, 0x04#8, 0x00#8, 0xf9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
    0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf3#8, 0x0b#8, 0x00#8, 0xf9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0xf3#8, 0x0b#8, 0x40#8, 0xf9#8,
    0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0x08#8, 0x04#8, 0x00#8, 0xf9#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
  ],
  relocs := [
    { offset := 0x30, kind := .call26, target := .sym "__libcxx_vec_sp16_emplace_back_slow_path" true, addend := 0 }
  ]
}

@[expose] def vecSp16IdMap1 (canonId realId : AtomId) (id : AtomId) : AtomId :=
  if id == canonId then realId else id

@[expose] def vecSp16DummyReloc : RelocSite :=
  { offset := 0, kind := .call26, target := .sym "" false, addend := 0 }

/-- Dead-reloc-agnostic `by decide` matcher for `-fno-exceptions` 16-byte `shared_ptr`
    `std::__1::vector<T>::__emplace_back_slow_path(T&&)`: matches exact bytes, alignment, and
    live relocs (`0x6c` `_Znwm`, `0x114` `_ZdlPvm`), leaving dead relocs at `0xf0`, `0x134`,
    and `0x138` unconstrained in target/weakness. -/
@[expose] def isVecSharedPtr16EmplaceBackSlowAtom (atom : CodeAtom) : Bool :=
  let d := vecSp16DummyReloc
  atom.bytes == vecSharedPtr16EmplaceBackSlowCanonAtom.bytes &&
  atom.relocs.length == 5 &&
  atom.relocs.getD 0 d == { offset := 0x6c, kind := .call26, target := .sym "_Znwm" false, addend := 0 } &&
  (atom.relocs.getD 1 d).offset == 0xf0 &&
  (atom.relocs.getD 1 d).kind == .call26 &&
  atom.relocs.getD 2 d == { offset := 0x114, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 } &&
  (atom.relocs.getD 3 d).offset == 0x134 &&
  (atom.relocs.getD 3 d).kind == .call26 &&
  (atom.relocs.getD 4 d).offset == 0x138 &&
  (atom.relocs.getD 4 d).kind == .call26 &&
  (Nat.max atom.align 4 % 4 == 0)

/-- `TargetRef`-parametric `by decide` matcher for `-fno-exceptions` 16-byte `shared_ptr`
    `std::__1::vector<T>::push_back(T&&)`. -/
@[expose] def isVecSharedPtr16PushBackRvalAtom
    (slowTgt : TargetRef := .sym vecSharedPtr16SlowSym true) (atom : CodeAtom) : Bool :=
  atom.bytes == vecSharedPtr16PushBackRvalCanonAtom.bytes &&
  atom.relocs == [{ offset := 0x30, kind := .call26, target := slowTgt, addend := 0 }] &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Pullback placement for `vecSharedPtr16EmplaceBackSlowCanonAtom` resolving dead reloc sites
    `(r1, r3, r4)` arbitrarily while preserving `_Znwm` and `_ZdlPvm`. -/
@[expose] def vecSp16SlowPlacement (pl : LinkPlacement) (realId : AtomId)
    (r1 r3 r4 : RelocSite) : LinkPlacement :=
  let base := pullPlacement0 pl (vecSp16IdMap1 canonVecSharedPtr16EmplaceBackSlowId realId) id
  { base with
    symAddr := fun s =>
      if s == vecSharedPtr16ReleaseWeakSym then pl.resolveTarget r1.target r1.addend
      else if s == vecSharedPtr16ThrowLenSym then pl.resolveTarget r3.target r3.addend
      else if s == vecSharedPtr16ThrowBadArraySym then pl.resolveTarget r4.target r4.addend
      else base.symAddr s
    undefWeak := fun s =>
      if s == vecSharedPtr16ReleaseWeakSym then pl.isUndefWeakTarget r1.target
      else if s == vecSharedPtr16ThrowLenSym then pl.isUndefWeakTarget r3.target
      else if s == vecSharedPtr16ThrowBadArraySym then pl.isUndefWeakTarget r4.target
      else base.undefWeak s }

@[simp] theorem vecSp16SlowPlacement_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (r1 r3 r4 : RelocSite) :
    (vecSp16SlowPlacement pl realId r1 r3 r4).atomAddr canonVecSharedPtr16EmplaceBackSlowId =
      pl.atomAddr realId := by
  simp [vecSp16SlowPlacement, vecSp16IdMap1]

@[simp] theorem vecSp16SlowPlacement_veneerAt (pl : LinkPlacement) (realId : AtomId)
    (r1 r3 r4 : RelocSite) (off : Nat) :
    (vecSp16SlowPlacement pl realId r1 r3 r4).veneerAt canonVecSharedPtr16EmplaceBackSlowId off =
      pl.veneerAt realId off := by
  simp [vecSp16SlowPlacement, vecSp16IdMap1]

@[simp] theorem vecSp16SlowPlacement_symAddr_new (pl : LinkPlacement) (realId : AtomId)
    (r1 r3 r4 : RelocSite) :
    (vecSp16SlowPlacement pl realId r1 r3 r4).symAddr "_Znwm" = pl.symAddr "_Znwm" := by
  simp [vecSp16SlowPlacement, vecSharedPtr16ReleaseWeakSym, vecSharedPtr16ThrowLenSym,
    vecSharedPtr16ThrowBadArraySym]

@[simp] theorem vecSp16SlowPlacement_symAddr_delete (pl : LinkPlacement) (realId : AtomId)
    (r1 r3 r4 : RelocSite) :
    (vecSp16SlowPlacement pl realId r1 r3 r4).symAddr "_ZdlPvm" = pl.symAddr "_ZdlPvm" := by
  simp [vecSp16SlowPlacement, vecSharedPtr16ReleaseWeakSym, vecSharedPtr16ThrowLenSym,
    vecSharedPtr16ThrowBadArraySym]

/-- Pullback placement for `vecSharedPtr16PushBackRvalCanonAtom` resolving `slowTgt`. -/
@[expose] def vecSp16PushBackPlacement (pl : LinkPlacement) (realId : AtomId)
    (slowTgt : TargetRef) : LinkPlacement :=
  { pl with
    atomAddr := fun id => if id == canonVecSharedPtr16PushBackRvalId then pl.atomAddr realId else pl.atomAddr id
    veneerAt := fun id off => if id == canonVecSharedPtr16PushBackRvalId then pl.veneerAt realId off else pl.veneerAt id off
    symAddr := fun s => if s == vecSharedPtr16SlowSym then pl.resolveTarget slowTgt 0 else pl.symAddr s
    undefWeak := fun s => if s == vecSharedPtr16SlowSym then pl.isUndefWeakTarget slowTgt else pl.undefWeak s }

@[simp] theorem vecSp16PushBackPlacement_atomAddr (pl : LinkPlacement) (realId : AtomId)
    (slowTgt : TargetRef) :
    (vecSp16PushBackPlacement pl realId slowTgt).atomAddr canonVecSharedPtr16PushBackRvalId =
      pl.atomAddr realId := by
  simp [vecSp16PushBackPlacement]

@[simp] theorem vecSp16PushBackPlacement_veneerAt (pl : LinkPlacement) (realId : AtomId)
    (slowTgt : TargetRef) (off : Nat) :
    (vecSp16PushBackPlacement pl realId slowTgt).veneerAt canonVecSharedPtr16PushBackRvalId off =
      pl.veneerAt realId off := by
  simp [vecSp16PushBackPlacement]

@[simp] theorem vecSp16PushBackPlacement_symAddr_slow (pl : LinkPlacement) (realId : AtomId)
    (slowTgt : TargetRef) :
    (vecSp16PushBackPlacement pl realId slowTgt).symAddr vecSharedPtr16SlowSym =
      pl.resolveTarget slowTgt 0 := by
  simp [vecSp16PushBackPlacement]

theorem vecSharedPtr16EmplaceBackSlow_atomCodeLoaded {real : CodeAtom} {pl : LinkPlacement}
    (hMatch : isVecSharedPtr16EmplaceBackSlowAtom real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecSharedPtr16EmplaceBackSlowCanonAtom
        (vecSp16SlowPlacement pl real.id
          (real.relocs.getD 1 vecSp16DummyReloc)
          (real.relocs.getD 3 vecSp16DummyReloc)
          (real.relocs.getD 4 vecSp16DummyReloc)) := by
  unfold isVecSharedPtr16EmplaceBackSlowAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hBytes, hLen⟩, hR0⟩, hR1Off⟩, hR1Kind⟩, hR2⟩, hR3Off⟩, hR3Kind⟩, hR4Off⟩, hR4Kind⟩, hAlign⟩ := hMatch
  rcases real with ⟨rid, rdbg, ralign, rbytes, rrels⟩
  simp only at hBytes hLen hR0 hR1Off hR1Kind hR2 hR3Off hR3Kind hR4Off hR4Kind hAlign
  rcases rrels with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | _⟩⟩⟩⟩⟩
  all_goals try (simp at hLen)
  · simp only [List.getD_cons_zero, List.getD_cons_succ] at hR0 hR1Off hR1Kind hR2 hR3Off hR3Kind hR4Off hR4Kind
    subst hR0 hR2
    have hCompat : ListForall₂
        (RelocCompat pl (vecSp16SlowPlacement pl rid r1 r3 r4) rid canonVecSharedPtr16EmplaceBackSlowId)
        [{ offset := 0x6c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
         r1,
         { offset := 0x114, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
         r3, r4]
        vecSharedPtr16EmplaceBackSlowCanonAtom.relocs := by
      dsimp only [vecSharedPtr16EmplaceBackSlowCanonAtom]
      refine ListForall₂.cons ?_ (ListForall₂.cons ?_ (ListForall₂.cons ?_
        (ListForall₂.cons ?_ (ListForall₂.cons ?_ ListForall₂.nil))))
      · refine ⟨rfl, rfl, by simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase],
          fun _ => ⟨by simp [LinkPlacement.isUndefWeakTarget],
            by simp⟩, fun h => by cases h⟩
      · refine ⟨hR1Off, hR1Kind,
          by simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, vecSp16SlowPlacement,
            vecSharedPtr16ReleaseWeakSym],
          fun _ => ⟨by simp [LinkPlacement.isUndefWeakTarget, vecSp16SlowPlacement,
            vecSharedPtr16ReleaseWeakSym],
            by rw [hR1Off]; simp⟩,
          fun h => by rw [hR1Kind] at h; cases h⟩
      · refine ⟨rfl, rfl, by simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase],
          fun _ => ⟨by simp [LinkPlacement.isUndefWeakTarget],
            by simp⟩, fun h => by cases h⟩
      · refine ⟨hR3Off, hR3Kind,
          by simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, vecSp16SlowPlacement,
            vecSharedPtr16ReleaseWeakSym, vecSharedPtr16ThrowLenSym],
          fun _ => ⟨by simp [LinkPlacement.isUndefWeakTarget, vecSp16SlowPlacement,
            vecSharedPtr16ReleaseWeakSym, vecSharedPtr16ThrowLenSym],
            by rw [hR3Off]; simp⟩,
          fun h => by rw [hR3Kind] at h; cases h⟩
      · refine ⟨hR4Off, hR4Kind,
          by simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, vecSp16SlowPlacement,
            vecSharedPtr16ReleaseWeakSym, vecSharedPtr16ThrowLenSym, vecSharedPtr16ThrowBadArraySym],
          fun _ => ⟨by simp [LinkPlacement.isUndefWeakTarget, vecSp16SlowPlacement,
            vecSharedPtr16ReleaseWeakSym, vecSharedPtr16ThrowLenSym, vecSharedPtr16ThrowBadArraySym],
            by rw [hR4Off]; simp⟩,
          fun h => by rw [hR4Kind] at h; cases h⟩
    have hPairs : relocPairTargetsAgree
        [{ offset := 0x6c, kind := .call26, target := .sym "_Znwm" false, addend := 0 },
         r1,
         { offset := 0x114, kind := .call26, target := .sym "_ZdlPvm" false, addend := 0 },
         r3, r4]
        vecSharedPtr16EmplaceBackSlowCanonAtom.relocs = true := by
      dsimp only [vecSharedPtr16EmplaceBackSlowCanonAtom, relocPairTargetsAgree]
      simp [hR1Kind, hR3Kind, hR4Kind, Obj.RelocKind.isGotOrTlsIe, isRelaxPairHead]
    exact CodeAtomLoaded.transport (by simpa [vecSharedPtr16EmplaceBackSlowCanonAtom] using hAlign)
      hBytes (vecSp16SlowPlacement_atomAddr pl rid r1 r3 r4).symm hCompat hPairs

theorem vecSharedPtr16PushBackRval_atomCodeLoaded {real : CodeAtom} {pl : LinkPlacement}
    {slowTgt : TargetRef}
    (hMatch : isVecSharedPtr16PushBackRvalAtom slowTgt real = true) :
    CodeAtomLoaded real pl ⊢
      CodeAtomLoaded vecSharedPtr16PushBackRvalCanonAtom
        (vecSp16PushBackPlacement pl real.id slowTgt) := by
  unfold isVecSharedPtr16PushBackRvalAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
  obtain ⟨⟨hBytes, hRels⟩, hAlign⟩ := hMatch
  have hCompat : ListForall₂
      (RelocCompat pl (vecSp16PushBackPlacement pl real.id slowTgt)
        real.id canonVecSharedPtr16PushBackRvalId)
      real.relocs vecSharedPtr16PushBackRvalCanonAtom.relocs := by
    rw [hRels]
    dsimp only [vecSharedPtr16PushBackRvalCanonAtom]
    refine ListForall₂.cons ?_ ListForall₂.nil
    refine ⟨rfl, rfl,
      by simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, vecSp16PushBackPlacement,
        vecSharedPtr16SlowSym],
      fun _ => ⟨by simp [LinkPlacement.isUndefWeakTarget, vecSp16PushBackPlacement,
        vecSharedPtr16SlowSym], by simp⟩,
      fun h => by cases h⟩
  have hPairs : relocPairTargetsAgree real.relocs vecSharedPtr16PushBackRvalCanonAtom.relocs = true := by
    rw [hRels]
    dsimp only [vecSharedPtr16PushBackRvalCanonAtom, relocPairTargetsAgree]
    simp [Obj.RelocKind.isGotOrTlsIe, isRelaxPairHead]
  exact CodeAtomLoaded.transport (by simpa [vecSharedPtr16PushBackRvalCanonAtom] using hAlign)
    hBytes (by simp [vecSharedPtr16PushBackRvalCanonAtom]) hCompat hPairs

end VerifiedLibraries.Libcxx.Vector

end

namespace VerifiedLibraries.Libcxx.Vector

private example : isVecSharedPtr16EmplaceBackSlowAtom vecSharedPtr16EmplaceBackSlowCanonAtom = true := by decide
private example : isVecSharedPtr16PushBackRvalAtom (atom := vecSharedPtr16PushBackRvalCanonAtom) = true := by decide

end VerifiedLibraries.Libcxx.Vector
