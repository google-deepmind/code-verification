/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Pure.Utf8LossyPure
public import VerifiedLibraries.RustStd.Proofs.Str.StringRep
public import VerifiedLibraries.RustStd.Proofs.Str.Utf8Chunks
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecGrowOne
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Str.Utf8LossyAtoms
import VerifiedLibraries.RustStd.Generated.Str.FromUtf8LossyDecomp

/-!
# Canonical `alloc::string::String::from_utf8_lossy` Template (`VerifiedLibraries.RustStd.Proofs.Str.FromUtf8Lossy`)

Reusable placement-generic, byte-matched ProofLib V5 Tier-0 (`MidProg`) verification of the
560-byte (`140`-instruction, `13` `.call26` relocations, zero `.rodata` relocations) AArch64 body
emitted by `rustc` for `_RNvMNtCshlmZ2E5RoO1_5alloc6stringNtB2_6String15from_utf8_lossy`.

Provides:
- Zero-allocation `Cow::Borrowed` contracts `fromUtf8LossyValidSpec` (valid UTF-8) and
  `fromUtf8LossyAsciiSpec` (zero-table pure ASCII), requiring only `Utf8Chunks::next` (`stackNeed := 176`).
- Full pool-polymorphic contract `fromUtf8LossySpec` covering BOTH `Cow::Borrowed` (valid UTF-8,
  zero allocations) and `Cow::Owned` (invalid UTF-8: allocates `String`, pushes valid slices and
  UTF-8 replacement bytes `[0xef, 0xbf, 0xbd]` via `Utf8Chunks::next`, `do_reserve_and_handle`,
  and `memcpy`, returning `RustCowStrAt` with `Pure.fromUtf8LossyBytes bs` and `Pure.ValidUtf8`).
- Deterministic capacity/budget evolution (`lossyLoopFinalState`, `lossyLoopCanRun`,
  `fromUtf8LossyFinalState`, `fromUtf8LossyCanRun`) plus capacity bound (`≤ Nat.max (6 * bs.length) 8`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.RustStd.Generated.Str.FromUtf8LossyDecomp

/-! ## 1. Canonical Instruction Words, Relocations & Atom Predicate -/

/-- Canonical symbol name of `alloc::string::String::from_utf8_lossy`. -/
abbrev fromUtf8LossySym : String :=
  "_RNvMNtCshlmZ2E5RoO1_5alloc6stringNtB2_6String15from_utf8_lossy"

/-- Canonical 140-word `String::from_utf8_lossy` template with all 13 `BL` slots zeroed to `0x94000000`. -/
@[expose] def fromUtf8LossyTemplateWords : List (BitVec 32) :=
  [ 0xd102c3ff#32, 0xa9067bfd#32, 0xf9003bf9#32, 0xa9085ff8#32, 0xa90957f6#32, 0xa90a4ff4#32,
    0x910183fd#32, 0xaa0803f3#32, 0xa90087e0#32, 0xd10083a8#32, 0x910023e0#32, 0xaa0103f6#32,
    0x94000000#32, 0xf85e03b5#32, 0xb4000ab5#32, 0xf85f83a8#32, 0xf85e83b4#32, 0xb4000a88#32,
    0xb4000bb6#32, 0x94000000#32, 0xaa1603e0#32, 0x52800021#32, 0x94000000#32, 0xb4000d20#32,
    0xaa0003f7#32, 0xeb16029f#32, 0xa90183f6#32, 0xf90017ff#32, 0x54000b08#32, 0xaa1f03f8#32,
    0xaa1f03e8#32, 0xb40000d4#32, 0x8b1802e0#32, 0xaa1503e1#32, 0xaa1403e2#32, 0x94000000#32,
    0xaa1803e8#32, 0x8b140101#32, 0xcb0102c8#32, 0xf90017e1#32, 0xf100091f#32, 0x54000a49#32,
    0x8b0102e8#32, 0x528017b7#32, 0x5297fdf8#32, 0x39000917#32, 0x91000c34#32, 0x79000118#32,
    0xa940a7e8#32, 0xa902a3f4#32, 0xf9001fe9#32, 0xd10083a8#32, 0x9100c3e0#32, 0x94000000#32,
    0xf85e03b5#32, 0xb40004f5#32, 0xf9400fe8#32, 0xf85e83b6#32, 0xf85f83b9#32, 0xcb140108#32,
    0xeb0802df#32, 0x540002a8#32, 0xb40000d6#32, 0xf94013e8#32, 0xaa1503e1#32, 0xaa1603e2#32,
    0x8b140100#32, 0x94000000#32, 0x8b160294#32, 0xf90017f4#32, 0xb4fffdb9#32, 0xf9400fe8#32,
    0xcb140108#32, 0xf100091f#32, 0x540001c9#32, 0xf94013e8#32, 0x8b140108#32, 0x91000e94#32,
    0x79000118#32, 0x39000917#32, 0xf90017f4#32, 0x17ffffe2#32, 0x910063e0#32, 0xaa1403e1#32,
    0xaa1603e2#32, 0x94000000#32, 0xf94017f4#32, 0x17ffffe8#32, 0x910063e0#32, 0xaa1403e1#32,
    0x52800062#32, 0x94000000#32, 0xf94017f4#32, 0x17ffffee#32, 0x3cc183e0#32, 0xf94017e8#32,
    0x3d800260#32, 0xf9000a68#32, 0x14000006#32, 0xaa1f03f4#32, 0x52800035#32, 0x92800008#32,
    0xa900d275#32, 0xf9000268#32, 0xa94a4ff4#32, 0xf9403bf9#32, 0xa94957f6#32, 0xa9485ff8#32,
    0xa9467bfd#32, 0x9102c3ff#32, 0xd65f03c0#32, 0x52800037#32, 0xeb16029f#32, 0xa901dff6#32,
    0xf90017ff#32, 0x54fff549#32, 0x910063e0#32, 0xaa1f03e1#32, 0xaa1403e2#32, 0x94000000#32,
    0xa94263f7#32, 0xf9400ff6#32, 0x17ffffa6#32, 0x910063e0#32, 0x52800062#32, 0x94000000#32,
    0xa94207f7#32, 0x17ffffab#32, 0x52800020#32, 0xaa1603e1#32, 0x94000000#32, 0x14000001#32,
    0xf9400fe1#32, 0xaa0003f3#32, 0xb4000081#32, 0xf94013e0#32, 0x52800022#32, 0x94000000#32,
    0xaa1303e0#32, 0x94000000#32 ]

/-- Byte encoding of `fromUtf8LossyTemplateWords` (`560` bytes). -/
@[expose] def fromUtf8LossyTemplateBytes : List (BitVec 8) :=
  [ 0xff#8, 0xc3#8, 0x02#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x06#8, 0xa9#8, 0xf9#8, 0x3b#8, 0x00#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x08#8, 0xa9#8,
    0xf6#8, 0x57#8, 0x09#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x0a#8, 0xa9#8, 0xfd#8, 0x83#8, 0x01#8, 0x91#8, 0xf3#8, 0x03#8, 0x08#8, 0xaa#8,
    0xe0#8, 0x87#8, 0x00#8, 0xa9#8, 0xa8#8, 0x83#8, 0x00#8, 0xd1#8, 0xe0#8, 0x23#8, 0x00#8, 0x91#8, 0xf6#8, 0x03#8, 0x01#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb5#8, 0x03#8, 0x5e#8, 0xf8#8, 0xb5#8, 0x0a#8, 0x00#8, 0xb4#8, 0xa8#8, 0x83#8, 0x5f#8, 0xf8#8,
    0xb4#8, 0x83#8, 0x5e#8, 0xf8#8, 0x88#8, 0x0a#8, 0x00#8, 0xb4#8, 0xb6#8, 0x0b#8, 0x00#8, 0xb4#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x20#8, 0x0d#8, 0x00#8, 0xb4#8,
    0xf7#8, 0x03#8, 0x00#8, 0xaa#8, 0x9f#8, 0x02#8, 0x16#8, 0xeb#8, 0xf6#8, 0x83#8, 0x01#8, 0xa9#8, 0xff#8, 0x17#8, 0x00#8, 0xf9#8,
    0x08#8, 0x0b#8, 0x00#8, 0x54#8, 0xf8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xd4#8, 0x00#8, 0x00#8, 0xb4#8,
    0xe0#8, 0x02#8, 0x18#8, 0x8b#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0xe2#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe8#8, 0x03#8, 0x18#8, 0xaa#8, 0x01#8, 0x01#8, 0x14#8, 0x8b#8, 0xc8#8, 0x02#8, 0x01#8, 0xcb#8, 0xe1#8, 0x17#8, 0x00#8, 0xf9#8,
    0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0x49#8, 0x0a#8, 0x00#8, 0x54#8, 0xe8#8, 0x02#8, 0x01#8, 0x8b#8, 0xb7#8, 0x17#8, 0x80#8, 0x52#8,
    0xf8#8, 0xfd#8, 0x97#8, 0x52#8, 0x17#8, 0x09#8, 0x00#8, 0x39#8, 0x34#8, 0x0c#8, 0x00#8, 0x91#8, 0x18#8, 0x01#8, 0x00#8, 0x79#8,
    0xe8#8, 0xa7#8, 0x40#8, 0xa9#8, 0xf4#8, 0xa3#8, 0x02#8, 0xa9#8, 0xe9#8, 0x1f#8, 0x00#8, 0xf9#8, 0xa8#8, 0x83#8, 0x00#8, 0xd1#8,
    0xe0#8, 0xc3#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb5#8, 0x03#8, 0x5e#8, 0xf8#8, 0xf5#8, 0x04#8, 0x00#8, 0xb4#8,
    0xe8#8, 0x0f#8, 0x40#8, 0xf9#8, 0xb6#8, 0x83#8, 0x5e#8, 0xf8#8, 0xb9#8, 0x83#8, 0x5f#8, 0xf8#8, 0x08#8, 0x01#8, 0x14#8, 0xcb#8,
    0xdf#8, 0x02#8, 0x08#8, 0xeb#8, 0xa8#8, 0x02#8, 0x00#8, 0x54#8, 0xd6#8, 0x00#8, 0x00#8, 0xb4#8, 0xe8#8, 0x13#8, 0x40#8, 0xf9#8,
    0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x01#8, 0x14#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x94#8, 0x02#8, 0x16#8, 0x8b#8, 0xf4#8, 0x17#8, 0x00#8, 0xf9#8, 0xb9#8, 0xfd#8, 0xff#8, 0xb4#8, 0xe8#8, 0x0f#8, 0x40#8, 0xf9#8,
    0x08#8, 0x01#8, 0x14#8, 0xcb#8, 0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0xc9#8, 0x01#8, 0x00#8, 0x54#8, 0xe8#8, 0x13#8, 0x40#8, 0xf9#8,
    0x08#8, 0x01#8, 0x14#8, 0x8b#8, 0x94#8, 0x0e#8, 0x00#8, 0x91#8, 0x18#8, 0x01#8, 0x00#8, 0x79#8, 0x17#8, 0x09#8, 0x00#8, 0x39#8,
    0xf4#8, 0x17#8, 0x00#8, 0xf9#8, 0xe2#8, 0xff#8, 0xff#8, 0x17#8, 0xe0#8, 0x63#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf4#8, 0x17#8, 0x40#8, 0xf9#8, 0xe8#8, 0xff#8, 0xff#8, 0x17#8,
    0xe0#8, 0x63#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x62#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf4#8, 0x17#8, 0x40#8, 0xf9#8, 0xee#8, 0xff#8, 0xff#8, 0x17#8, 0xe0#8, 0x83#8, 0xc1#8, 0x3c#8, 0xe8#8, 0x17#8, 0x40#8, 0xf9#8,
    0x60#8, 0x02#8, 0x80#8, 0x3d#8, 0x68#8, 0x0a#8, 0x00#8, 0xf9#8, 0x06#8, 0x00#8, 0x00#8, 0x14#8, 0xf4#8, 0x03#8, 0x1f#8, 0xaa#8,
    0x35#8, 0x00#8, 0x80#8, 0x52#8, 0x08#8, 0x00#8, 0x80#8, 0x92#8, 0x75#8, 0xd2#8, 0x00#8, 0xa9#8, 0x68#8, 0x02#8, 0x00#8, 0xf9#8,
    0xf4#8, 0x4f#8, 0x4a#8, 0xa9#8, 0xf9#8, 0x3b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x49#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x48#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0x46#8, 0xa9#8, 0xff#8, 0xc3#8, 0x02#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x37#8, 0x00#8, 0x80#8, 0x52#8,
    0x9f#8, 0x02#8, 0x16#8, 0xeb#8, 0xf6#8, 0xdf#8, 0x01#8, 0xa9#8, 0xff#8, 0x17#8, 0x00#8, 0xf9#8, 0x49#8, 0xf5#8, 0xff#8, 0x54#8,
    0xe0#8, 0x63#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe2#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf7#8, 0x63#8, 0x42#8, 0xa9#8, 0xf6#8, 0x0f#8, 0x40#8, 0xf9#8, 0xa6#8, 0xff#8, 0xff#8, 0x17#8, 0xe0#8, 0x63#8, 0x00#8, 0x91#8,
    0x62#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf7#8, 0x07#8, 0x42#8, 0xa9#8, 0xab#8, 0xff#8, 0xff#8, 0x17#8,
    0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x01#8, 0x00#8, 0x00#8, 0x14#8,
    0xe1#8, 0x0f#8, 0x40#8, 0xf9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x13#8, 0x40#8, 0xf9#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8 ]

/-- `fromUtf8LossyTemplateBytes` equals the little-endian byte encoding of `fromUtf8LossyTemplateWords`. -/
theorem fromUtf8LossyTemplateBytes_eq :
    fromUtf8LossyTemplateWords.flatMap Arm64.leBytes32 = fromUtf8LossyTemplateBytes := by
  decide +kernel

/-- Callee relocation targets for `String::from_utf8_lossy`. -/
structure FromUtf8LossyTargets where
  utf8ChunksNext : TargetRef := .sym utf8ChunksNextSym false
  noAllocShim : TargetRef :=
    .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false
  rustAlloc : TargetRef := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false
  memcpy : TargetRef := .sym "memcpy" false
  doReserve : TargetRef
  handleError : TargetRef := .sym rawVecHandleErrorSym false
  rustDealloc : TargetRef := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false
  unwindResume : TargetRef := .sym "_Unwind_Resume" false

/-- Expected 13 `.call26` relocation sites for `String::from_utf8_lossy`. -/
@[expose] def fromUtf8LossyRelocsOf (t : FromUtf8LossyTargets) : List RelocSite :=
  [ { offset := 0x030, kind := .call26, target := t.utf8ChunksNext, addend := 0 },
    { offset := 0x04c, kind := .call26, target := t.noAllocShim, addend := 0 },
    { offset := 0x058, kind := .call26, target := t.rustAlloc, addend := 0 },
    { offset := 0x08c, kind := .call26, target := t.memcpy, addend := 0 },
    { offset := 0x0d4, kind := .call26, target := t.utf8ChunksNext, addend := 0 },
    { offset := 0x10c, kind := .call26, target := t.memcpy, addend := 0 },
    { offset := 0x154, kind := .call26, target := t.doReserve, addend := 0 },
    { offset := 0x16c, kind := .call26, target := t.doReserve, addend := 0 },
    { offset := 0x1dc, kind := .call26, target := t.doReserve, addend := 0 },
    { offset := 0x1f4, kind := .call26, target := t.doReserve, addend := 0 },
    { offset := 0x208, kind := .call26, target := t.handleError, addend := 0 },
    { offset := 0x224, kind := .call26, target := t.rustDealloc, addend := 0 },
    { offset := 0x22c, kind := .call26, target := t.unwindResume, addend := 0 } ]

/-- True when a `TargetRef` is non-weak (guaranteed non-`isUndefWeakTarget` under any placement). -/
@[expose] def targetRefNonWeak (t : TargetRef) : Bool :=
  match t with | .sym _ true => false | _ => true

/-- Shape-matching predicate for a `String::from_utf8_lossy` `CodeAtom`. -/
structure FromUtf8LossyAtomOk (t : FromUtf8LossyTargets) (atom : CodeAtom) : Prop where
  align_ok : atom.align = 4 := by decide
  bytes_ok : atom.bytes = fromUtf8LossyTemplateBytes := by decide
  relocs_ok : atom.relocs = fromUtf8LossyRelocsOf t := by rfl
  nonweak_ok : (fromUtf8LossyRelocsOf t).all (fun r => targetRefNonWeak r.target) = true := by rfl

/-! ## 2. Deterministic Capacity & Budget Model for Owned Growth -/

/-- State tracked across the owned `Utf8Chunks` loop in `String::from_utf8_lossy`. -/
structure LossyLoopState (B : Type) where
  cap : Nat
  len : Nat
  budget : B

/-- Capacity after one conditional `u8` `do_reserve_and_handle` (`oldCap > 0`). -/
@[expose] def lossyReserveCap (cap len add : Nat) : Nat :=
  if cap < len + add then Pure.rawVecGrowCap cap (len + add) else cap

/-- Budget after one conditional `u8` `do_reserve_and_handle` (`oldCap > 0`). -/
@[expose] def lossyReserveBudget {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (b : B) (cap len add : Nat) : B :=
  if cap < len + add then ops.afterGrow b 1 cap (Pure.rawVecGrowCap cap (len + add)) else b

/-- Budget/cap side-condition for one conditional `u8` `do_reserve_and_handle` (`oldCap > 0`). -/
@[expose] def lossyReserveOk {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (b : B) (cap len add maxReq : Nat) : Prop :=
  cap < len + add →
    let newCap := Pure.rawVecGrowCap cap (len + add)
    newCap ≤ maxReq ∧ newCap ≤ 2 ^ 62 ∧ ops.CanGrow b 1 1 cap newCap

/-- Exact deterministic state evolution of the owned loop at `+0x0cc`. -/
def lossyLoopFinalState {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (st : LossyLoopState B) (rem : List (BitVec 8)) :
    LossyLoopState B :=
  match h : Pure.utf8ChunkNext rem with
  | none => st
  | some (v, inv, rest) =>
    have _hlt : rest.length < rem.length := Pure.utf8ChunkNext_rest_length_lt h
    let cap1 := lossyReserveCap st.cap st.len v.length
    let b1 := lossyReserveBudget ops st.budget st.cap st.len v.length
    let len1 := st.len + v.length
    let st2 : LossyLoopState B :=
      if inv.isEmpty then ⟨cap1, len1, b1⟩
      else ⟨lossyReserveCap cap1 len1 3, len1 + 3, lossyReserveBudget ops b1 cap1 len1 3⟩
    lossyLoopFinalState ops st2 rest
termination_by rem.length

/-- Exact budget-sufficiency predicate for the owned loop at `+0x0cc`. -/
def lossyLoopCanRun {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (st : LossyLoopState B) (rem : List (BitVec 8))
    (maxReq : Nat) : Prop :=
  match h : Pure.utf8ChunkNext rem with
  | none => True
  | some (v, inv, rest) =>
    have _hlt : rest.length < rem.length := Pure.utf8ChunkNext_rest_length_lt h
    let cap1 := lossyReserveCap st.cap st.len v.length
    let b1 := lossyReserveBudget ops st.budget st.cap st.len v.length
    let len1 := st.len + v.length
    lossyReserveOk ops st.budget st.cap st.len v.length maxReq ∧
    (if inv.isEmpty then
      lossyLoopCanRun ops ⟨cap1, len1, b1⟩ rest maxReq
     else
      lossyReserveOk ops b1 cap1 len1 3 maxReq ∧
      lossyLoopCanRun ops
        ⟨lossyReserveCap cap1 len1 3, len1 + 3, lossyReserveBudget ops b1 cap1 len1 3⟩
        rest maxReq)
termination_by rem.length

/-- Final `(cap, len, budget)` after `String::from_utf8_lossy` on `bs`. -/
def fromUtf8LossyFinalState {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (b : B) (bs : List (BitVec 8)) : LossyLoopState B :=
  if Pure.isUtf8 bs then ⟨0, bs.length, b⟩
  else
    match Pure.utf8ChunkNext bs with
    | none => ⟨0, 0, b⟩
    | some (v0, _, rest0) =>
      let b0 := ops.afterAlloc b bs.length
      let cap1 := lossyReserveCap bs.length v0.length 3
      let b1 := lossyReserveBudget ops b0 bs.length v0.length 3
      lossyLoopFinalState ops ⟨cap1, v0.length + 3, b1⟩ rest0

/-- Exact budget-sufficiency precondition for `String::from_utf8_lossy` on `bs`. -/
@[expose] def fromUtf8LossyCanRun {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (b : B) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : Prop :=
  if Pure.isUtf8 bs then True
  else
    match Pure.utf8ChunkNext bs with
    | none => True
    | some (v0, _, rest0) =>
      bs.length ≤ maxReq ∧ bs.length ≤ 2 ^ 62 ∧ ops.CanAlloc b bs.length 1 ∧
      let b0 := ops.afterAlloc b bs.length
      let cap1 := lossyReserveCap bs.length v0.length 3
      let b1 := lossyReserveBudget ops b0 bs.length v0.length 3
      lossyReserveOk ops b0 bs.length v0.length 3 maxReq ∧
      lossyLoopCanRun ops ⟨cap1, v0.length + 3, b1⟩ rest0 maxReq

theorem lossyLoopFinalState_none {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (st : LossyLoopState B) {rem : List (BitVec 8)}
    (h : Pure.utf8ChunkNext rem = none) : lossyLoopFinalState ops st rem = st := by
  rw [lossyLoopFinalState]; split <;> simp_all

theorem lossyLoopFinalState_some {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (st : LossyLoopState B) {rem v inv rest : List (BitVec 8)}
    (h : Pure.utf8ChunkNext rem = some (v, inv, rest)) :
    lossyLoopFinalState ops st rem =
      let cap1 := lossyReserveCap st.cap st.len v.length
      let b1 := lossyReserveBudget ops st.budget st.cap st.len v.length
      let len1 := st.len + v.length
      let st2 : LossyLoopState B :=
        if inv.isEmpty then ⟨cap1, len1, b1⟩
        else ⟨lossyReserveCap cap1 len1 3, len1 + 3, lossyReserveBudget ops b1 cap1 len1 3⟩
      lossyLoopFinalState ops st2 rest := by
  rw [lossyLoopFinalState]; split <;> simp_all

theorem lossyLoopCanRun_none {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (st : LossyLoopState B) {rem : List (BitVec 8)}
    (maxReq : Nat) (h : Pure.utf8ChunkNext rem = none) :
    lossyLoopCanRun ops st rem maxReq = True := by
  rw [lossyLoopCanRun]; split <;> simp_all

theorem lossyLoopCanRun_some {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (st : LossyLoopState B) {rem v inv rest : List (BitVec 8)}
    (maxReq : Nat) (h : Pure.utf8ChunkNext rem = some (v, inv, rest)) :
    lossyLoopCanRun ops st rem maxReq ↔
      let cap1 := lossyReserveCap st.cap st.len v.length
      let b1 := lossyReserveBudget ops st.budget st.cap st.len v.length
      let len1 := st.len + v.length
      lossyReserveOk ops st.budget st.cap st.len v.length maxReq ∧
      (if inv.isEmpty then
        lossyLoopCanRun ops ⟨cap1, len1, b1⟩ rest maxReq
       else
        lossyReserveOk ops b1 cap1 len1 3 maxReq ∧
        lossyLoopCanRun ops
          ⟨lossyReserveCap cap1 len1 3, len1 + 3, lossyReserveBudget ops b1 cap1 len1 3⟩
          rest maxReq) := by
  rw [lossyLoopCanRun]; split <;> simp_all

theorem fromUtf8LossyCanRun_of_isUtf8 {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (b : B) {bs : List (BitVec 8)}
    {maxReq : Nat} (h : Pure.isUtf8 bs = true) : fromUtf8LossyCanRun ops b bs maxReq := by
  simp [fromUtf8LossyCanRun, h]

private theorem rawVecGrowCap_bounds (oldCap req : Nat) :
    req ≤ Pure.rawVecGrowCap oldCap req ∧ 2 * oldCap ≤ Pure.rawVecGrowCap oldCap req := by
  unfold Pure.rawVecGrowCap Pure.MIN_NON_ZERO_CAP_U8
  exact ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _),
         Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)⟩

private theorem lossyReserveCap_le_bound {cap len add M : Nat}
    (hcap : cap ≤ Nat.max (2 * M) 8) (hneed : len + add ≤ M) :
    lossyReserveCap cap len add ≤ Nat.max (2 * M) 8 := by
  unfold lossyReserveCap
  split
  · rename_i hlt
    unfold Pure.rawVecGrowCap Pure.MIN_NON_ZERO_CAP_U8
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨Nat.le_trans (by omega : len + add ≤ 2 * M) (Nat.le_max_left _ 8),
       Nat.le_trans (by omega : 2 * cap ≤ 2 * M) (Nat.le_max_left _ 8)⟩,
      Nat.le_max_right _ 8⟩
  · exact hcap

/-- Final owned capacity never exceeds `Nat.max (6 * bs.length) 8`. -/
theorem fromUtf8LossyFinalState_cap_le {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (b : B) (bs : List (BitVec 8)) :
    (fromUtf8LossyFinalState ops b bs).cap ≤ Nat.max (6 * bs.length) 8 := by
  have hloop : ∀ (n : Nat) (rem : List (BitVec 8)) (st : LossyLoopState B) (M : Nat),
      n = rem.length → st.cap ≤ Nat.max (2 * M) 8 →
      st.len + (Pure.fromUtf8LossyBytes rem).length ≤ M →
      (lossyLoopFinalState ops st rem).cap ≤ Nat.max (2 * M) 8 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro rem st M hn hcap hM
      cases hnext : Pure.utf8ChunkNext rem with
      | none => rw [lossyLoopFinalState_none ops st hnext]; exact hcap
      | some triple =>
        rcases triple with ⟨v, inv, rest⟩
        have hlt := Pure.utf8ChunkNext_rest_length_lt hnext
        rw [lossyLoopFinalState_some ops st hnext]; dsimp only []
        have hstep := Pure.fromUtf8LossyBytes_step hnext
        rw [hstep] at hM
        by_cases hinv : inv.isEmpty
        · simp only [hinv, ↓reduceIte, List.length_append] at hM ⊢
          exact ih rest.length (by omega) rest
            ⟨lossyReserveCap st.cap st.len v.length, st.len + v.length,
              lossyReserveBudget ops st.budget st.cap st.len v.length⟩ M rfl
            (lossyReserveCap_le_bound hcap (by omega)) (by dsimp only []; omega)
        · simp only [hinv, Bool.false_eq_true, ↓reduceIte, List.length_append,
            Pure.utf8ReplacementBytes_length] at hM ⊢
          have hc1 := lossyReserveCap_le_bound (len := st.len) (add := v.length) hcap (by omega)
          exact ih rest.length (by omega) rest
            ⟨lossyReserveCap (lossyReserveCap st.cap st.len v.length) (st.len + v.length) 3,
              st.len + v.length + 3,
              lossyReserveBudget ops (lossyReserveBudget ops st.budget st.cap st.len v.length)
                (lossyReserveCap st.cap st.len v.length) (st.len + v.length) 3⟩ M rfl
            (lossyReserveCap_le_bound hc1 (by omega)) (by dsimp only []; omega)
  unfold fromUtf8LossyFinalState
  by_cases hu : Pure.isUtf8 bs
  · simp [hu]
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    cases hnext : Pure.utf8ChunkNext bs with
    | none => simp
    | some triple =>
      rcases triple with ⟨v0, inv0, rest0⟩
      dsimp only []
      have hinv_ne : inv0 ≠ [] := fun h0 => hu ((Pure.utf8ChunkNext_invalid_nil_iff hnext).mp h0)
      have hstep := Pure.fromUtf8LossyBytes_step hnext
      have hne_emp : inv0.isEmpty = false := List.isEmpty_eq_false_iff.mpr hinv_ne
      simp only [hne_emp, Bool.false_eq_true, ↓reduceIte] at hstep
      have htot := Pure.fromUtf8LossyBytes_length_le bs
      rw [hstep, List.length_append, List.length_append, Pure.utf8ReplacementBytes_length] at htot
      have hc0 : bs.length ≤ Nat.max (2 * (3 * bs.length)) 8 :=
        Nat.le_trans (by omega : bs.length ≤ 2 * (3 * bs.length)) (Nat.le_max_left _ 8)
      have hc1 := lossyReserveCap_le_bound (len := v0.length) (add := 3) hc0 (by omega)
      have hres := hloop rest0.length rest0
        ⟨lossyReserveCap bs.length v0.length 3, v0.length + 3,
         lossyReserveBudget ops (ops.afterAlloc b bs.length) bs.length v0.length 3⟩
        (3 * bs.length) rfl hc1 (by dsimp only []; omega)
      have hmul : 2 * (3 * bs.length) = 6 * bs.length := by omega
      simpa [hmul] using hres

/-! ## 3. Public `AbiSpec` Contracts & Capability Bundle -/

/-- Zero-allocation `Cow::Borrowed` contract for `String::from_utf8_lossy` on valid UTF-8
    (`Pure.isUtf8 bs = true`, `stackNeed := 176`). Requires only `Utf8Chunks::next`. -/
@[expose] def fromUtf8LossyValidSpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (dqSrc dqTab dqZero : Dfrac) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 176
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = srcPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      Pure.isUtf8 bs = true ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      srcPtr ≠ 0#64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧
      tabAddr.toNat + 256 ≤ 2 ^ 64 ∧ zeroAddr.toNat + 1 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo srcPtr dqSrc bs ∗
    ptsTo tabAddr dqTab Pure.utf8WidthTabBytes ∗ ptsTo zeroAddr dqZero [0#8]
  post := fun _ _ =>
    ptsTo tabAddr dqTab Pure.utf8WidthTabBytes ∗ ptsTo zeroAddr dqZero [0#8] ∗
    RustCowStrAt block sretPtr false 0 (if bs.isEmpty then 1#64 else srcPtr) bs dqSrc maxReq

#derive_abi_frames fromUtf8LossyValidSpec

/-- Zero-allocation, zero-table `Cow::Borrowed` contract for `String::from_utf8_lossy` on pure
    ASCII (`∀ b ∈ bs, b.toNat < 0x80`, `stackNeed := 176`). Requires only `utf8ChunksNextAsciiSpec`. -/
@[expose] def fromUtf8LossyAsciiSpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 176
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = srcPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      (∀ b ∈ bs, b.toNat < 0x80) ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      srcPtr ≠ 0#64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo srcPtr dqSrc bs
  post := fun _ _ =>
    RustCowStrAt block sretPtr false 0 (if bs.isEmpty then 1#64 else srcPtr) bs dqSrc maxReq

#derive_abi_frames fromUtf8LossyAsciiSpec

/-- Pool-polymorphic callee capability bundle for full `String::from_utf8_lossy` verification. -/
structure FromUtf8LossyOps (B : Type) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (t : FromUtf8LossyTargets) where
  rawVec : RawVecPoolOps B onExit pl
  tabAddr : BitVec 64
  zeroAddr : BitVec 64
  dqTab : Dfrac
  dqZero : Dfrac
  reserveStackNeed : Nat
  no_alloc_shim_target_eq :
    pl.resolveTarget t.noAllocShim 0 =
      pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" := by rfl
  rust_alloc_target_eq :
    pl.resolveTarget t.rustAlloc 0 =
      pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" := by rfl
  utf8_chunks_next_ok : ∀ (outPtr iterPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8)),
    AbiCallOk onExit (pl.resolveTarget t.utf8ChunksNext 0) rawVec.Ctx
      (utf8ChunksNextSpec outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
  memcpy_ok : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.resolveTarget t.memcpy 0) rawVec.Ctx (memcpyUninitSpec dq srcBs)
  do_reserve_ok : ∀ (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
      (b : B) (maxReq : Nat),
    AbiCallOk onExit (pl.resolveTarget t.doReserve 0) rawVec.Ctx
      { crateDoReserveU8PoolSpec rawVec selfPtr oldPtr oldCap bs b maxReq with
        stackNeed := reserveStackNeed }

/-- Full pool-polymorphic AAPCS64 `sret` contract for `String::from_utf8_lossy` covering BOTH
    `Cow::Borrowed` (valid UTF-8, zero allocations) and `Cow::Owned` (invalid UTF-8, returning
    `RustCowStrAt` with `Pure.fromUtf8LossyBytes bs` and `Pure.ValidUtf8`). -/
@[expose] def fromUtf8LossySpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {t : FromUtf8LossyTargets}
    (ops : FromUtf8LossyOps B onExit pl t)
    (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 176 + Nat.max ops.rawVec.allocStackNeed ops.reserveStackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = srcPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      srcPtr ≠ 0#64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧
      ops.tabAddr.toNat + 256 ≤ 2 ^ 64 ∧ ops.zeroAddr.toNat + 1 ≤ 2 ^ 64 ∧
      fromUtf8LossyCanRun ops.rawVec b bs maxReq⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo srcPtr dqSrc bs ∗
    ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗
    ptsTo ops.zeroAddr ops.dqZero [0#8] ∗ ops.rawVec.Heap b
  post := fun _ _ =>
    ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗
    ptsTo ops.zeroAddr ops.dqZero [0#8] ∗
    (if Pure.isUtf8 bs then
      RustCowStrAt ops.rawVec.Block sretPtr false 0
        (if bs.isEmpty then 1#64 else srcPtr) bs dqSrc maxReq ∗ ops.rawVec.Heap b
     else
      let st := fromUtf8LossyFinalState ops.rawVec b bs
      ptsTo srcPtr dqSrc bs ∗
      (∃ₛ bufPtr : BitVec 64,
        RustCowStrAt ops.rawVec.Block sretPtr true st.cap bufPtr
          (Pure.fromUtf8LossyBytes bs) dqSrc maxReq) ∗
      ops.rawVec.Heap st.budget)

#derive_abi_frames fromUtf8LossySpec

/-! ## 4. Canonical Atom Transport, Alloca Layout & Memory Helpers -/

private def flCanonPlacement (pl : LinkPlacement) (atomId : AtomId)
    (t : FromUtf8LossyTargets) : LinkPlacement where
  atomAddr id := if id == fromUtf8LossyCanonId then pl.atomAddr atomId else pl.atomAddr id
  symAddr s :=
    if s == flSymUtf8Chunks then pl.targetBase t.utf8ChunksNext
    else if s == flSymNoAllocShim then pl.targetBase t.noAllocShim
    else if s == flSymRustAlloc then pl.targetBase t.rustAlloc
    else if s == flSymMemcpy then pl.targetBase t.memcpy
    else if s == flSymDoReserve then pl.targetBase t.doReserve
    else if s == flSymHandleError then pl.targetBase t.handleError
    else if s == flSymRustDealloc then pl.targetBase t.rustDealloc
    else if s == flSymUnwindResume then pl.targetBase t.unwindResume
    else pl.symAddr s
  undefWeak := fun _ => false
  gotSlot := pl.gotSlot
  veneerAt id off := if id == fromUtf8LossyCanonId then none else pl.veneerAt id off

private theorem fl_isUndefWeak_false (pl : LinkPlacement) {t : TargetRef}
    (h : targetRefNonWeak t = true) : pl.isUndefWeakTarget t = false := by
  cases t with
  | atom _ _ => rfl
  | sym _ wk => cases wk <;> simp [targetRefNonWeak, LinkPlacement.isUndefWeakTarget] at h ⊢

private theorem fl_canon_loaded_eq (pl : LinkPlacement) (t : FromUtf8LossyTargets)
    (atom : CodeAtom) (hok : FromUtf8LossyAtomOk t atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none) :
    CodeAtomLoaded atom pl = CodeAtomLoaded fromUtf8LossyCanonAtom (flCanonPlacement pl atom.id t) := by
  let f : RelocSite → RelocSite := fun r =>
    let tgt : TargetRef :=
      if r.offset == 0x030 || r.offset == 0x0d4 then t.utf8ChunksNext
      else if r.offset == 0x04c then t.noAllocShim
      else if r.offset == 0x058 then t.rustAlloc
      else if r.offset == 0x08c || r.offset == 0x10c then t.memcpy
      else if r.offset == 0x154 || r.offset == 0x16c || r.offset == 0x1dc || r.offset == 0x1f4
        then t.doReserve
      else if r.offset == 0x208 then t.handleError
      else if r.offset == 0x224 then t.rustDealloc
      else t.unwindResume
    { r with target := tgt }
  have hnw : ∀ r ∈ fromUtf8LossyRelocsOf t, pl.isUndefWeakTarget r.target = false :=
    fun r hr => fl_isUndefWeak_false pl (List.all_eq_true.mp hok.nonweak_ok r hr)
  have hrel_map : atom.relocs = fromUtf8LossyCanonAtom.relocs.map f := by
    rw [hok.relocs_ok]; dsimp only [fromUtf8LossyCanonAtom, fromUtf8LossyRelocsOf, f]; simp
  have hid : fromUtf8LossyCanonAtom.id = fromUtf8LossyCanonId := rfl
  symm
  refine codeAtomLoaded_call26_map_eq fromUtf8LossyCanonAtom atom (flCanonPlacement pl atom.id t) pl f
    hok.align_ok.symm (by rw [hok.bytes_ok]; rfl) (by dsimp only [flCanonPlacement]; rw [hid]; simp)
    hrel_map ?_ ?_ (fun _ => by dsimp only [flCanonPlacement]; rw [hid]; simp) hven
  · intro r hr
    dsimp only [fromUtf8LossyCanonAtom] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro r hr
    have hwf : pl.isUndefWeakTarget (f r).target = false :=
      hnw (f r) (by have := List.mem_map_of_mem (f := f) hr; rwa [← hrel_map, hok.relocs_ok] at this)
    dsimp only [fromUtf8LossyCanonAtom] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, rfl, hwf.symm⟩

private theorem fl_canon_veneers (pl : LinkPlacement) (atomId : AtomId) (t : FromUtf8LossyTargets)
    (ctx : SepProp) :
    ctx ⊢ AtomVeneersLoaded fromUtf8LossyCanonAtom (flCanonPlacement pl atomId t) :=
  Entails.trans (affine_elim ctx)
    (atomVeneersLoaded_of_relocs (fun _ _ _ => by
      dsimp only [flCanonPlacement]
      have hid : fromUtf8LossyCanonAtom.id = fromUtf8LossyCanonId := rfl
      rw [hid]; simp))

private theorem fl_isUtf8_of_ascii (bs : List (BitVec 8)) (h : ∀ b ∈ bs, b.toNat < 0x80) :
    Pure.isUtf8 bs = true := by
  induction bs with
  | nil => rfl
  | cons b r ih =>
    rw [Pure.isUtf8_cons_ascii (h b List.mem_cons_self)]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem fl_ab0_bounds {ab : AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayout fromUtf8Lossy_hints.frameSize fromUtf8Lossy_hints.chunks ab)
    (hBnd : (ab 0).toNat + 96 ≤ 2 ^ 64) :
    (ab 0 + 0x08#64).toNat + 16 ≤ 2 ^ 64 ∧ (ab 0 + 0x18#64) ≠ 0#64 ∧
    (ab 0 + 0x18#64).toNat % 8 = 0 ∧ (ab 0 + 0x18#64).toNat + 16 ≤ 2 ^ 64 ∧
    (ab 0 + 0x30#64).toNat + 16 ≤ 2 ^ 64 ∧ (ab 0 + 0x40#64).toNat + 32 ≤ 2 ^ 64 := by
  obtain ⟨sp0, hspAl, rfl⟩ := hLay
  have hoff : (frameChunkAllocaOffAux (-(fromUtf8Lossy_hints.frameSize : Int)) 0
      fromUtf8Lossy_hints.chunks).getD (-(fromUtf8Lossy_hints.frameSize : Int)) = -176 := by decide
  have hab0 : frameChunksAb sp0 fromUtf8Lossy_hints.frameSize fromUtf8Lossy_hints.chunks 0 =
      sp0 + ProofLib.V4.L1.intToBv64 (-176) := by unfold frameChunksAb; dsimp only []; rw [hoff]
  have hmod16 : (frameChunksAb sp0 fromUtf8Lossy_hints.frameSize fromUtf8Lossy_hints.chunks 0).toNat % 16 = 0 := by
    rw [hab0, BitVec.toNat_add, show (ProofLib.V4.L1.intToBv64 (-176)).toNat = 2 ^ 64 - 176 by decide]
    have := sp0.isLt; omega
  rw [hab0] at hBnd hmod16 ⊢
  generalize sp0 + ProofLib.V4.L1.intToBv64 (-176) = a0 at hBnd hmod16 ⊢
  have hadd : ∀ k : Nat, k < 96 → (a0 + BitVec.ofNat 64 k).toNat = a0.toNat + k := fun k hk => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have h08 := hadd 8 (by decide); have h18 := hadd 24 (by decide)
  have h30 := hadd 48 (by decide); have h40 := hadd 64 (by decide)
  refine ⟨by omega, fun h0 => ?_, by omega, by omega, by omega, by omega⟩
  have := congrArg BitVec.toNat h0; have hz : (0#64 : BitVec 64).toNat = 0 := rfl; omega


private theorem fl_src_drop_bnd {srcPtr : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (hoff : off ≤ bs.length) (hbnd : srcPtr.toNat + bs.length ≤ 2 ^ 64) :
    (srcPtr + BitVec.ofNat 64 off).toNat + (bs.drop off).length ≤ 2 ^ 64 := by
  have hdrop : (bs.drop off).length = bs.length - off := List.length_drop
  by_cases hlt : srcPtr.toNat + off < 2 ^ 64
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt hlt, hdrop]; omega
  · have hnil : (bs.drop off).length = 0 := by rw [hdrop]; omega
    have hlt64 := (srcPtr + BitVec.ofNat 64 off).isLt
    rw [hnil]; omega

private theorem fl_remPtr_ne_zero {srcPtr : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (hsrc_nz : srcPtr ≠ 0#64) (hoff : off < bs.length) (hbnd : srcPtr.toNat + bs.length ≤ 2 ^ 64) :
    srcPtr + BitVec.ofNat 64 off ≠ 0#64 := by
  intro h0
  have h1 : srcPtr.toNat ≠ 0 := fun hz => hsrc_nz (BitVec.eq_of_toNat_eq hz)
  have h2 := congrArg BitVec.toNat h0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : srcPtr.toNat + off < 2 ^ 64)] at h2
  have hz : (0#64 : BitVec 64).toNat = 0 := rfl; omega

private theorem fl_ptsTo_split_prefix {p : BitVec 64} {dq : Dfrac} {xs v inv rest : List (BitVec 8)}
    (hpart : v ++ inv ++ rest = xs) (hxs : xs.length ≤ 2 ^ 64) :
    ptsTo p dq xs = (ptsTo p dq v ∗ ptsTo (p + BitVec.ofNat 64 v.length) dq (inv ++ rest)) := by
  have hx : xs = v ++ (inv ++ rest) := by simpa [List.append_assoc] using hpart.symm
  conv => lhs; rw [hx]
  exact ptsTo_append (by rw [← List.length_append, ← hx]; exact hxs)

private theorem fl_assert_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {φ : Prop}
    {A B C P : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ P)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ P)) post :=
  Reaches.assert_pure (φ := φ) (by sep_frame) h

private theorem fl_split_spare3 (p : BitVec 64) (n : Nat) (h3 : 3 ≤ n) (hn : n < 2 ^ 64) :
    ptsToUninit p n =
      (ptsToUninit p 2 ∗ ptsToUninit (p + 2#64) 1 ∗ ptsToUninit (p + 3#64) (n - 3)) := by
  have h1 : ptsToUninit p n = (ptsToUninit p 2 ∗ ptsToUninit (p + 2#64) (n - 2)) := by
    conv => lhs; rw [show n = 2 + (n - 2) by omega, ptsToUninit_split p 2 (n - 2) (by omega)]
  have h2 : ptsToUninit (p + 2#64) (n - 2) =
      (ptsToUninit (p + 2#64) 1 ∗ ptsToUninit (p + 2#64 + 1#64) (n - 3)) := by
    conv => lhs; rw [show n - 2 = 1 + (n - 3) by omega,
      ptsToUninit_split (p + 2#64) 1 (n - 3) (by omega)]
  rw [h1, h2, show p + 2#64 + 1#64 = p + 3#64 by bv_omega]

private theorem fl_bv64_ult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem fl_bv64_ule2 {spare : Nat} (hs : spare < 2 ^ 64) :
    (BitVec.ofNat 64 spare).ule 2#64 = decide (spare < 3) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs,
    Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64)]
  by_cases hlt : spare < 3 <;> simp [hlt, show spare ≤ 2 ↔ spare < 3 by omega]

private theorem fl_bv64_eq_zero {a : Nat} (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a == 0#64) = decide (a = 0) := by
  by_cases h : a = 0
  · subst h; decide
  · have hne : BitVec.ofNat 64 a ≠ 0#64 := by
      intro heq; have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this
      have hz : (0#64 : BitVec 64).toNat = 0 := rfl; omega
    simp [beq_eq_false_iff_ne.mpr hne, h]

private theorem fl_reclaim_chunkOut_some (p a b c d : BitVec 64) :
    ptsToU64 (p + 64#64) .full a ∗ ptsToU64 (p + 72#64) .full b ∗
    ptsToU64 (p + 80#64) .full c ∗ ptsToU64 (p + 88#64) .full d ⊢ |==> ptsToUninit (p + 64#64) 32 := by
  have h1 := ptsToU64_pair_reclaim_uninit (p + 64#64) a b
  have h2 := ptsToU64_pair_reclaim_uninit (p + 80#64) c d
  rw [show p + 64#64 + 8#64 = p + 72#64 by bv_omega] at h1
  rw [show p + 80#64 + 8#64 = p + 88#64 by bv_omega] at h2
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (p + 64#64) .full a ∗ ptsToU64 (p + 72#64) .full b) ∗
    (ptsToU64 (p + 80#64) .full c ∗ ptsToU64 (p + 88#64) .full d)) ?_
  refine Entails.trans (bupd_sep_pair h1 h2) (bupd_mono ?_)
  rw [ptsToUninit_split (p + 64#64) 16 16 (by decide), show p + 64#64 + 16#64 = p + 80#64 by bv_omega]
  exact Entails.refl _

private theorem fl_chunkOut_addrs (a : BitVec 64) :
    a + 64#64 + 8#64 = a + 72#64 ∧ a + 64#64 + 16#64 = a + 80#64 ∧ a + 64#64 + 24#64 = a + 88#64 :=
  ⟨by bv_omega, by bv_omega, by bv_omega⟩

private theorem fl_rawVec_unpack {block : BitVec 64 → Nat → SepProp}
    {selfPtr bufPtr : BitVec 64} {cap : Nat} {acc : List (BitVec 8)} {maxReq : Nat} (hcap : 0 < cap) :
    RustRawVecAt block 1 selfPtr cap bufPtr acc maxReq ⊢
      ⌜acc.length ≤ cap ∧ cap ≤ maxReq ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
        bufPtr.toNat + cap ≤ USER_VA_LIMIT ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
      ptsTo bufPtr .full acc ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
      block bufPtr cap := by
  unfold RustRawVecAt; rw [RustVecBufOwn.pos_eq hcap]
  refine pure_sepConj_elim_left fun _ => Entails.trans (by sep_perm : _ ⊢
      ⌜acc.length ≤ 1 * cap ∧ 1 * cap ≤ maxReq ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat < 2 ^ 63 ∧
        (0 < cap → bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + 1 * cap ≤ USER_VA_LIMIT ∧
          bufPtr.toNat + 1 * cap ≤ 2 ^ 64)⌝ ∗
      (ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
       ptsTo bufPtr .full acc ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (1 * cap - acc.length) ∗
       block bufPtr (1 * cap)))
    (pure_sepConj_elim_left fun ⟨hlen, hreq, hne, _, hok⟩ => by
      obtain ⟨hal, hva, hbnd⟩ := hok hcap
      simp only [Nat.one_mul] at hlen hreq hal hva hbnd ⊢
      exact pure_sepConj_intro_left ⟨hlen, hreq, hne, hal, hva, hbnd⟩ (by sep_perm))

private theorem fl_rawVec_repack {block : BitVec 64 → Nat → SepProp}
    {selfPtr bufPtr : BitVec 64} {cap : Nat} {acc : List (BitVec 8)} {maxReq : Nat}
    (hself_nz : selfPtr ≠ 0#64) (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 16 ≤ 2 ^ 64)
    (hcap : 0 < cap) (hlen : acc.length ≤ cap) (hreq : cap ≤ maxReq) (hne : bufPtr ≠ 0#64)
    (hal : bufPtr.toNat % 16 = 0) (hva : bufPtr.toNat + cap ≤ USER_VA_LIMIT) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
    ptsTo bufPtr .full acc ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
    block bufPtr cap ⊢ RustRawVecAt block 1 selfPtr cap bufPtr acc maxReq := by
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hself_nz, hself_al, hself_bnd⟩ (Entails.refl _))
  rw [RustVecBufOwn.pos_eq hcap]
  have hp : acc.length ≤ 1 * cap ∧ 1 * cap ≤ maxReq ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat < 2 ^ 63 ∧
      (0 < cap → bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + 1 * cap ≤ USER_VA_LIMIT ∧
        bufPtr.toNat + 1 * cap ≤ 2 ^ 64) :=
    ⟨by simpa, by simpa, hne, AtomSep.ABI.Rust.user_va_lt_two_pow_63 hva, fun _ => ⟨hal, by simpa, by simpa⟩⟩
  refine Entails.trans (pure_sepConj_intro_left hp (Entails.refl _)) ?_; simp only [Nat.one_mul]; sep_perm

private theorem fl_memcpy_extend_rawVec {block : BitVec 64 → Nat → SepProp}
    {selfPtr bufPtr : BitVec 64} {cap : Nat} {acc v : List (BitVec 8)} {maxReq : Nat}
    (hself_nz : selfPtr ≠ 0#64) (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 16 ≤ 2 ^ 64)
    (hcap : 0 < cap) (hfit : acc.length + v.length ≤ cap) (hreq : cap ≤ maxReq) (hne : bufPtr ≠ 0#64)
    (hal : bufPtr.toNat % 16 = 0) (hva : bufPtr.toNat + cap ≤ USER_VA_LIMIT) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
    ptsTo bufPtr .full acc ∗ ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full v ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length + BitVec.ofNat 64 v.length) (cap - acc.length - v.length) ∗
    block bufPtr cap ⊢ RustRawVecAt block 1 selfPtr cap bufPtr (acc ++ v) maxReq := by
  have hcat : (ptsTo bufPtr .full acc ∗ ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full v) =
      ptsTo bufPtr .full (acc ++ v) := (ptsTo_append (by omega)).symm
  rw [ProofLib.Core.V5.bv64_add_ofNat, ← List.length_append,
      show cap - acc.length - v.length = cap - (acc ++ v).length by rw [List.length_append]; omega]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
    (ptsTo bufPtr .full acc ∗ ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full v) ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 (acc ++ v).length) (cap - (acc ++ v).length) ∗ block bufPtr cap) ?_
  rw [hcat]
  exact fl_rawVec_repack hself_nz hself_al hself_bnd hcap (by rw [List.length_append]; omega) hreq hne hal hva hbnd

private theorem fl_cc0_eq : fromUtf8Lossy_cc = aapcs64Sret 2 := by decide
private theorem fl_cc0_lookup : fromUtf8Lossy_ccTable.lookup 0 = some (aapcs64Sret 2) := by decide
private theorem fl_cc1_eq : fromUtf8Lossy_ccTable.lookup 1 = some (aapcs64Sret 1) := by decide
private theorem fl_cc2_eq : fromUtf8Lossy_ccTable.lookup 2 = some (aapcs64CallConv 0 0 0 0 false) := by decide
private theorem fl_cc3_eq : fromUtf8Lossy_ccTable.lookup 3 = some (aapcs64CallConv 2 1 0 0 false) := by decide
private theorem fl_cc4_eq : fromUtf8Lossy_ccTable.lookup 4 = some (aapcs64CallConv 3 0 0 0 false) := by decide

private def flSymAddr (plC : LinkPlacement) : SymId → BitVec 64
  | 0 => plC.symAddr flSymUtf8Chunks
  | 1 => plC.symAddr flSymNoAllocShim
  | 2 => plC.symAddr flSymRustAlloc
  | 3 => plC.symAddr flSymMemcpy
  | 4 => plC.symAddr flSymDoReserve
  | _ => plC.atomAddr fromUtf8LossyCanonAtom.id

private theorem fl_ptsTo_pair_w128 (a v0 v1 : BitVec 64) :
    (ptsToU64 a .full v0 ∗ ptsToU64 (a + 8#64) .full v1) =
      ptsTo a .full (Val.encodeLE .w128 (.v128 (v1 ++ v0))) := by
  dsimp only [ptsToU64, Val.encodeLE]
  rw [ProofLib.Core.V5.leBytes128_append64 v1 v0, ptsTo_append (by simp [leBytes64_length])]
  simp [leBytes64_length]

private theorem fl_l2_allocas : fromUtf8Lossy_l2.allocas = [{ size := 96, align := 16 }] := by decide

private theorem fl_midAlloca_eq (ab : AllocaId → BitVec 64) :
    midAllocaRes arm64V4Arch.logic fromUtf8Lossy_l2.allocas ab =
      (⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 96 ∗ emp) := by
  rw [midAllocaRes_arm64_eq, fl_l2_allocas]; rfl

private theorem fl_ptsTo_encodeLE_w64 (p : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsTo p dq (Val.encodeLE .w64 (.int .w64 v)) = ptsToU64 p dq v := rfl

private abbrev flMidFn : MidFn :=
  { fn := fromUtf8Lossy_l2
    cc := 0
    abPred := FrameChunksAbLayout fromUtf8Lossy_hints.frameSize fromUtf8Lossy_hints.chunks }

private def flProg : MidProg := MidProg.add MidProg.empty 5 flMidFn

private theorem fl_progLinked {onExit : ProcessOutcome → Prop} {plC : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {maxCallee : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded fromUtf8LossyCanonAtom plC)
    (hven : ctx ⊢ AtomVeneersLoaded fromUtf8LossyCanonAtom plC)
    (hSym : ext.symAddr = flSymAddr plC)
    (hCc : ext.callConvs = fromUtf8Lossy_ccTable)
    (hStack5 : stackOf 5 = 176 + maxCallee)
    (hStackLe : ∀ d ∈ fromUtf8Lossy_hints.callees, stackOf d.sym ≤ maxCallee)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv) :
    Arm64ProgLinked onExit ctx flProg ext stackOf .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rw [hCc]; exact fl_cc0_lookup) ?_
  intro envCtx _ _ _ hEnvCalls
  have hLo := fromUtf8Lossy_lowerSoundWith onExit plC ctx envCtx maxCallee
    (fun d => stackOf d.sym) hcode hven hStackLe ?_
  · have hEntry : plC.atomAddr fromUtf8LossyCanonAtom.id = ext.symAddr 5 := by rw [hSym]; rfl
    have hSn : fromUtf8Lossy_hints.frameSize + maxCallee = stackOf 5 := hStack5.symm
    simpa only [flMidFn, hEntry, fl_cc0_eq, hSn] using hLo
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [fromUtf8Lossy_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    have hLk' : ext.callConvs.lookup desc.ccId = some calleeCc := by rw [hCc]; exact hLk
    rcases hMem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, by simpa only [hSym, flSymAddr, flSymUtf8Chunks, LinkPlacement.resolveTarget, LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using hEnvCalls 0 1 calleeCc sig spec hLk' hSig hCall⟩
    · exact ⟨rfl, by simpa only [hSym, flSymAddr, flSymNoAllocShim, LinkPlacement.resolveTarget, LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using hEnvCalls 1 2 calleeCc sig spec hLk' hSig hCall⟩
    · exact ⟨rfl, by simpa only [hSym, flSymAddr, flSymRustAlloc, LinkPlacement.resolveTarget, LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using hEnvCalls 2 3 calleeCc sig spec hLk' hSig hCall⟩
    · exact ⟨rfl, by simpa only [hSym, flSymAddr, flSymMemcpy, LinkPlacement.resolveTarget, LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using hEnvCalls 3 4 calleeCc sig spec hLk' hSig hCall⟩
    · exact ⟨rfl, by simpa only [hSym, flSymAddr, flSymDoReserve, LinkPlacement.resolveTarget, LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using hEnvCalls 4 4 calleeCc sig spec hLk' hSig hCall⟩

private theorem fl_canon_addrs (pl : LinkPlacement) (atomId : AtomId) (t : FromUtf8LossyTargets) :
    pl.atomAddr atomId = (flCanonPlacement pl atomId t).atomAddr fromUtf8LossyCanonAtom.id ∧
    (flCanonPlacement pl atomId t).symAddr flSymUtf8Chunks = pl.resolveTarget t.utf8ChunksNext 0 := by
  have hid : fromUtf8LossyCanonAtom.id = fromUtf8LossyCanonId := rfl
  exact ⟨by dsimp only [flCanonPlacement]; rw [hid]; simp,
    by dsimp only [flCanonPlacement, LinkPlacement.resolveTarget]; simp [BitVec.add_zero]⟩

/-! ## 5. Full Pool-Polymorphic `Cow::Owned` + `Cow::Borrowed` Proof (`fromUtf8Lossy_atom_ok`) -/

section Owned

variable {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {t : FromUtf8LossyTargets}

private structure FlOwnedCtx (ops : FromUtf8LossyOps B onExit pl t) (plC : LinkPlacement) where
  sret : BitVec 64
  src : BitVec 64
  dqSrc : Dfrac
  bs : List (BitVec 8)
  bInit : B
  maxReq : Nat
  ab : AllocaId → BitVec 64
  hOk : sret ≠ 0#64 ∧ sret.toNat % 8 = 0 ∧ sret.toNat + 24 ≤ 2 ^ 64 ∧
    src ≠ 0#64 ∧ src.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧
    ops.tabAddr.toNat + 256 ≤ 2 ^ 64 ∧ ops.zeroAddr.toNat + 1 ≤ 2 ^ 64 ∧
    (ab 0).toNat + 96 ≤ 2 ^ 64 ∧ ab 0 + 0x18#64 ≠ 0#64 ∧
    (ab 0 + 0x18#64).toNat % 8 = 0 ∧ (ab 0 + 0x18#64).toNat + 16 ≤ 2 ^ 64 ∧
    (ab 0 + 0x30#64).toNat + 16 ≤ 2 ^ 64 ∧ (ab 0 + 0x40#64).toNat + 32 ≤ 2 ^ 64

private def flUcPre (ops : FromUtf8LossyOps B onExit pl t) (remPtr : BitVec 64) (dqSrc : Dfrac)
    (rem : List (BitVec 8)) : BitVec 64 → List (BitVec 64) → SepProp
  | outPtr, [iterPtr] =>
    ⌜rem.length < 2 ^ 63 ∧ remPtr.toNat + rem.length ≤ 2 ^ 64 ∧ outPtr.toNat + 32 ≤ 2 ^ 64 ∧
      iterPtr.toNat + 16 ≤ 2 ^ 64 ∧ ops.tabAddr.toNat + 256 ≤ 2 ^ 64 ∧ ops.zeroAddr.toNat + 1 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 32 ∗ ptsToU64 iterPtr .full remPtr ∗
    ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 rem.length) ∗ ptsTo remPtr dqSrc rem ∗
    ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗ ptsTo ops.zeroAddr ops.dqZero [0#8]
  | _, _ => ⌜False⌝

private def flUcPost (ops : FromUtf8LossyOps B onExit pl t) (remPtr : BitVec 64) (dqSrc : Dfrac)
    (rem : List (BitVec 8)) : BitVec 64 → List (BitVec 64) → SepProp
  | outPtr, [iterPtr] =>
    ptsTo remPtr dqSrc rem ∗ ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗
    ptsTo ops.zeroAddr ops.dqZero [0#8] ∗ utf8ChunksNextOut outPtr iterPtr remPtr rem
  | _, _ => ⌜False⌝

private def flNoAllocPre : List (BitVec 64) → SepProp := fun _ => emp
private def flNoAllocPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ => emp

private def flRustAllocPre (ops : FromUtf8LossyOps B onExit pl t) (b : B) : List (BitVec 64) → SepProp
  | [reqBv, alignBv] =>
    ⌜1 ≤ reqBv.toNat ∧ reqBv.toNat ≤ 2 ^ 62 ∧ alignBv.toNat ≤ 16 ∧
      alignBv.toNat ≤ reqBv.toNat ∧ ops.rawVec.CanAlloc b reqBv.toNat alignBv.toNat⌝ ∗ ops.rawVec.Heap b
  | _ => ⌜False⌝

private def flRustAllocPost (ops : FromUtf8LossyOps B onExit pl t) (b : B) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [reqBv, _], [ptr] =>
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT ∧
      ptr.toNat + reqBv.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit ptr reqBv.toNat ∗
    ops.rawVec.Block ptr reqBv.toNat ∗ ops.rawVec.Heap (ops.rawVec.afterAlloc b reqBv.toNat)
  | _, _ => ⌜False⌝

private def flMemcpyPre (dq : Dfrac) (srcBs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, len] =>
    ⌜srcBs.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst len.toNat ∗ ptsTo src dq srcBs
  | _ => ⌜False⌝

private def flMemcpyPost (dq : Dfrac) (srcBs : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], _ => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs
  | _, _ => ⌜False⌝

private def flDoReservePre (ops : FromUtf8LossyOps B onExit pl t) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (acc : List (BitVec 8)) (b : B) (maxReq : Nat) : List (BitVec 64) → SepProp
  | [sp, lenBv, addBv] =>
    let newCap := Pure.rawVecGrowCap oldCap (lenBv.toNat + addBv.toNat)
    ⌜sp = selfPtr ∧ newCap ≤ maxReq ∧ newCap ≤ 2 ^ 62 ∧ ops.rawVec.CanGrow b 1 1 oldCap newCap⌝ ∗
    RustRawVecAt ops.rawVec.Block 1 selfPtr oldCap oldPtr acc maxReq ∗ ops.rawVec.Heap b
  | _ => ⌜False⌝

private def flDoReservePost (ops : FromUtf8LossyOps B onExit pl t) (selfPtr : BitVec 64)
    (oldCap : Nat) (acc : List (BitVec 8)) (b : B) (maxReq : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [_, lenBv, addBv], _ =>
    let newCap := Pure.rawVecGrowCap oldCap (lenBv.toNat + addBv.toNat)
    ∃ₛ newPtr : BitVec 64, RustRawVecAt ops.rawVec.Block 1 selfPtr newCap newPtr acc maxReq ∗
      ops.rawVec.Heap (ops.rawVec.afterGrow b 1 oldCap newCap)
  | _, _ => ⌜False⌝

private def flOwnedExt (ops : FromUtf8LossyOps B onExit pl t) (plC : LinkPlacement) : Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty (flSymAddr plC) fromUtf8Lossy_ccTable
    |>.withCallFam 0 1 (fun p : BitVec 64 × Dfrac × List (BitVec 8) =>
        mkV4SretSpec 1 1 (flUcPre ops p.1 p.2.1 p.2.2) (flUcPost ops p.1 p.2.1 p.2.2)))
    |>.withCall 1 2 (mkV4GprSpec 2 0 0 flNoAllocPre flNoAllocPost))
    |>.withCallFam 2 3 (fun b : B => mkV4GprSpec 3 2 1 (flRustAllocPre ops b) (flRustAllocPost ops b)))
    |>.withCallFam 3 4 (fun p : Dfrac × List (BitVec 8) =>
        mkV4GprSpec 4 3 0 (flMemcpyPre p.1 p.2) (flMemcpyPost p.1 p.2)))
    |>.withCallFam 4 4 (fun p : BitVec 64 × BitVec 64 × Nat × List (BitVec 8) × B × Nat =>
        mkV4GprSpec 4 3 0 (flDoReservePre ops p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
          (flDoReservePost ops p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2))

private theorem flExt_uc (ops : FromUtf8LossyOps B onExit pl t) (plC : LinkPlacement)
    (remPtr : BitVec 64) (dqSrc : Dfrac) (rem : List (BitVec 8)) :
    (flOwnedExt ops plC).calls 0 1 (mkV4SretSpec 1 1 (flUcPre ops remPtr dqSrc rem) (flUcPost ops remPtr dqSrc rem)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
    (Arm64EnvCtx.withCall_prev (Arm64EnvCtx.withCallFam_self _ 0 1 _ (remPtr, dqSrc, rem)))))

private theorem flExt_noAlloc (ops : FromUtf8LossyOps B onExit pl t) (plC : LinkPlacement) :
    (flOwnedExt ops plC).calls 1 2 (mkV4GprSpec 2 0 0 flNoAllocPre flNoAllocPost) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCall_self _ 1 2 _)))

private theorem flExt_alloc (ops : FromUtf8LossyOps B onExit pl t) (plC : LinkPlacement) (b : B) :
    (flOwnedExt ops plC).calls 2 3 (mkV4GprSpec 3 2 1 (flRustAllocPre ops b) (flRustAllocPost ops b)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 2 3 _ b))

private theorem flExt_memcpy (ops : FromUtf8LossyOps B onExit pl t) (plC : LinkPlacement)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    (flOwnedExt ops plC).calls 3 4 (mkV4GprSpec 4 3 0 (flMemcpyPre dq srcBs) (flMemcpyPost dq srcBs)) :=
  Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ 3 4 _ (dq, srcBs))

private theorem flExt_reserve (ops : FromUtf8LossyOps B onExit pl t) (plC : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (acc : List (BitVec 8)) (b : B) (maxReq : Nat) :
    (flOwnedExt ops plC).calls 4 4 (mkV4GprSpec 4 3 0 (flDoReservePre ops selfPtr oldPtr oldCap acc b maxReq)
      (flDoReservePost ops selfPtr oldCap acc b maxReq)) :=
  Arm64EnvCtx.withCallFam_self _ 4 4 _ (selfPtr, oldPtr, oldCap, acc, b, maxReq)

private def flOwnedStackOf (ops : FromUtf8LossyOps B onExit pl t) : SymId → Nat
  | 2 => ops.rawVec.allocStackNeed
  | 4 => ops.reserveStackNeed
  | 5 => 176 + Nat.max ops.rawVec.allocStackNeed ops.reserveStackNeed
  | _ => 0

private theorem fl_owned_extSound {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (ops : FromUtf8LossyOps B onExit pl t) (hops_ctx : ctx ⊢ ops.rawVec.Ctx) :
    Arm64ExtSound onExit ctx (flOwnedExt ops (flCanonPlacement pl atom.id t))
      (flOwnedStackOf ops) .sysv := by
  let plC := flCanonPlacement pl atom.id t
  have hSym0 : flSymAddr plC 0 = pl.resolveTarget t.utf8ChunksNext 0 := by
    simp [flSymAddr, plC, flCanonPlacement, LinkPlacement.resolveTarget, flSymUtf8Chunks]
  have hSym1 : flSymAddr plC 1 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" := by
    rw [← ops.no_alloc_shim_target_eq]
    simp [flSymAddr, plC, flCanonPlacement, LinkPlacement.resolveTarget, flSymUtf8Chunks, flSymNoAllocShim]
  have hSym2 : flSymAddr plC 2 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" := by
    rw [← ops.rust_alloc_target_eq]
    simp [flSymAddr, plC, flCanonPlacement, LinkPlacement.resolveTarget, flSymUtf8Chunks, flSymNoAllocShim, flSymRustAlloc]
  have hSym3 : flSymAddr plC 3 = pl.resolveTarget t.memcpy 0 := by
    simp [flSymAddr, plC, flCanonPlacement, LinkPlacement.resolveTarget, flSymUtf8Chunks, flSymNoAllocShim, flSymRustAlloc, flSymMemcpy]
  have hSym4 : flSymAddr plC 4 = pl.resolveTarget t.doReserve 0 := by
    simp [flSymAddr, plC, flCanonPlacement, LinkPlacement.resolveTarget, flSymUtf8Chunks, flSymNoAllocShim, flSymRustAlloc, flSymMemcpy, flSymDoReserve]
  have h0 := arm64ExtSound_withCallFam_sret (flavor := .sysv) (sym := 0) (ccId := 1) (nArgs := 1)
    (preFn := fun p : BitVec 64 × Dfrac × List (BitVec 8) => flUcPre ops p.1 p.2.1 p.2.2)
    (postFn := fun p : BitVec 64 × Dfrac × List (BitVec 8) => flUcPost ops p.1 p.2.1 p.2.2)
    (abiSpec := fun p : BitVec 64 × Dfrac × List (BitVec 8) =>
      { stackNeed := 0, pre := fun rb => flUcPre ops p.1 p.2.1 p.2.2 rb.x8 [rb.x0],
        post := fun rb _ => flUcPost ops p.1 p.2.1 p.2.2 rb.x8 [rb.x0] })
    (arm64ExtSound_empty (flSymAddr plC) fromUtf8Lossy_ccTable (flOwnedStackOf ops))
    fl_cc1_eq (fun _ => Nat.le_refl 0) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fun ⟨remPtr, dqSrc, rem⟩ => by
      change AbiCallOk onExit (flSymAddr plC 0) ctx _ .sysv; rw [hSym0, AbiCallOk.def_iff]
      intro rb cap hsp hcap; dsimp only [flUcPre, flUcPost]
      refine fl_assert_pure fun ⟨h1, h2, h3, h4, h5, h6⟩ => ?_
      refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (by dsimp only [utf8ChunksNextSpec]; exact pure_sepConj_intro_left ⟨rfl, rfl, h1, h2, h3, h4, h5, h6⟩ (by sep_perm)))))
        ((AbiCallOk.def_iff.mp (AbiCallOk.mono_ctx hops_ctx (ops.utf8_chunks_next_ok rb.x8 rb.x0 remPtr dqSrc rem))) rb cap hsp hcap))
  have h1 := arm64ExtSound_withCall_abiCallOk_gpr (sym := 1) (ccId := 2) (nArgs := 0) (nRets := 0)
    (preFn := flNoAllocPre) (postFn := flNoAllocPost)
    h0 fl_cc2_eq (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (by change AbiCallOk onExit (flSymAddr plC 1) ctx _ .sysv; rw [hSym1]
        exact AbiCallOk.mono_ctx hops_ctx ops.rawVec.no_alloc_shim_ok)
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 3) (nArgs := 2) (nRets := 1)
    (preFn := flRustAllocPre ops) (postFn := flRustAllocPost ops)
    h1 fl_cc3_eq (fun _ => Nat.le_refl _) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fun b => by change AbiCallOk onExit (flSymAddr plC 2) ctx _ .sysv; rw [hSym2]
                 exact AbiCallOk.mono_ctx hops_ctx (ops.rawVec.rust_alloc_ok b))
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 3) (ccId := 4) (nArgs := 3) (nRets := 0)
    (preFn := fun p : Dfrac × List (BitVec 8) => flMemcpyPre p.1 p.2)
    (postFn := fun p : Dfrac × List (BitVec 8) => flMemcpyPost p.1 p.2)
    (abiSpec := fun p : Dfrac × List (BitVec 8) => memcpyUninitSpec p.1 p.2)
    h2 fl_cc4_eq (fun _ => Nat.le_refl 0) (fun _ _ => Entails.refl _)
    (fun ⟨dq, srcBs⟩ _ _ => by simp only [memcpyUninitSpec, flMemcpyPost, aapcs64GprVals]; sep_frame)
    (fun ⟨dq, srcBs⟩ => by change AbiCallOk onExit (flSymAddr plC 3) ctx _ .sysv; rw [hSym3]
                           exact AbiCallOk.mono_ctx hops_ctx (ops.memcpy_ok dq srcBs))
  exact arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 4) (ccId := 4) (nArgs := 3) (nRets := 0)
    (preFn := fun p : BitVec 64 × BitVec 64 × Nat × List (BitVec 8) × B × Nat =>
      flDoReservePre ops p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (postFn := fun p : BitVec 64 × BitVec 64 × Nat × List (BitVec 8) × B × Nat =>
      flDoReservePost ops p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × Nat × List (BitVec 8) × B × Nat =>
      { crateDoReserveU8PoolSpec ops.rawVec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 with
        stackNeed := ops.reserveStackNeed })
    h3 fl_cc4_eq (fun _ => Nat.le_refl _) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fun ⟨sp, op, oc, acc, b, mr⟩ => by
      change AbiCallOk onExit (flSymAddr plC 4) ctx _ .sysv; rw [hSym4]
      exact AbiCallOk.mono_ctx hops_ctx (ops.do_reserve_ok sp op oc acc b mr))


section OwnedCtx

variable {ops : FromUtf8LossyOps B onExit pl t} {plC : LinkPlacement}

private abbrev FlOwnedCtx.initLoopSt (c : FlOwnedCtx ops plC) (b0 : B) (v0Len : Nat) :
    LossyLoopState B :=
  ⟨lossyReserveCap c.bs.length v0Len 3, v0Len + 3, lossyReserveBudget ops.rawVec b0 c.bs.length v0Len 3⟩

private abbrev FlOwnedCtx.stFin (c : FlOwnedCtx ops plC) : LossyLoopState B :=
  fromUtf8LossyFinalState ops.rawVec c.bInit c.bs

private abbrev FlOwnedCtx.postRes (c : FlOwnedCtx ops plC) : SepProp :=
  ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗ ptsTo ops.zeroAddr ops.dqZero [0#8] ∗
  ptsTo c.src c.dqSrc c.bs ∗
  (∃ₛ bufPtr : BitVec 64,
    RustCowStrAt ops.rawVec.Block c.sret true c.stFin.cap bufPtr
      (Pure.fromUtf8LossyBytes c.bs) c.dqSrc c.maxReq) ∗
  ops.rawVec.Heap c.stFin.budget

private abbrev FlOwnedCtx.mid (c : FlOwnedCtx ops plC) : MidBlockCtx arm64V4Arch .erased where
  prog := flProg
  ext := flOwnedExt ops plC
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := fromUtf8Lossy_l2
  ab := c.ab
  post := fun rets => |==> (midAllocaRes arm64V4Arch.logic fromUtf8Lossy_l2.allocas c.ab ∗
    matchGprList 0 rets fun _ => c.postRes)

private abbrev FlOwnedCtx.wpBlk (c : FlOwnedCtx ops plC) : BlockId → List Val → SepProp :=
  c.mid.wpBlk

private abbrev FlOwnedCtx.wpBlk9 (c : FlOwnedCtx ops plC) (len : Nat) : SepProp :=
  c.wpBlk 9 [.int .w64 c.sret, .int .w64 (c.ab 0 + 96#64),
             .int .w64 (BitVec.ofNat 64 len), .int .w64 0xbd#64, .int .w64 0xbfef#64]

private abbrev FlOwnedCtx.tables (_c : FlOwnedCtx ops plC) : SepProp :=
  ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗ ptsTo ops.zeroAddr ops.dqZero [0#8]

private abbrev FlOwnedCtx.rv (c : FlOwnedCtx ops plC) (cap : Nat) (bufPtr : BitVec 64)
    (acc : List (BitVec 8)) : SepProp :=
  RustRawVecAt ops.rawVec.Block 1 (c.ab 0 + 24#64) cap bufPtr acc c.maxReq

private abbrev FlOwnedCtx.rvRaw (c : FlOwnedCtx ops plC) (cap : Nat) (bufPtr : BitVec 64)
    (acc : List (BitVec 8)) : SepProp :=
  ptsToU64 (c.ab 0 + 24#64) .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (c.ab 0 + 32#64) .full bufPtr ∗
  ptsTo bufPtr .full acc ∗
  ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
  ops.rawVec.Block bufPtr cap

private abbrev FlOwnedCtx.rvRepRaw (c : FlOwnedCtx ops plC) (cap : Nat) (bufPtr : BitVec 64)
    (acc : List (BitVec 8)) : SepProp :=
  ptsToU64 (c.ab 0 + 24#64) .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (c.ab 0 + 32#64) .full bufPtr ∗
  ptsTo bufPtr .full acc ∗
  ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full [0xef#8, 0xbf#8] ∗
  ptsTo (bufPtr + BitVec.ofNat 64 acc.length + 2#64) .full [0xbd#8] ∗
  ptsToUninit (bufPtr + BitVec.ofNat 64 (acc.length + 3)) (cap - (acc.length + 3)) ∗
  ops.rawVec.Block bufPtr cap

private abbrev FlOwnedCtx.chunkOut (c : FlOwnedCtx ops plC)
    (p vLen invPtr invLen : BitVec 64) : SepProp :=
  ptsToU64 (c.ab 0 + 64#64) .full p ∗ ptsToU64 (c.ab 0 + 72#64) .full vLen ∗
  ptsToU64 (c.ab 0 + 80#64) .full invPtr ∗ ptsToU64 (c.ab 0 + 88#64) .full invLen

private abbrev FlOwnedCtx.iterSlots (c : FlOwnedCtx ops plC)
    (remPtr : BitVec 64) (remLen : Nat) : SepProp :=
  ptsToU64 (c.ab 0 + 48#64) .full remPtr ∗ ptsToU64 (c.ab 0 + 56#64) .full (BitVec.ofNat 64 remLen)

private abbrev FlOwnedCtx.loopState (c : FlOwnedCtx ops plC) (off cap : Nat) (bufPtr : BitVec 64)
    (acc : List (BitVec 8)) (bCur : B) : SepProp :=
  ptsToUninit (c.ab 0) 8 ∗
  (|==> (ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 8 ∗
         ptsToUninit (c.ab 0 + 64#64) 32)) ∗
  c.rv cap bufPtr acc ∗ ptsToU64 (c.ab 0 + 40#64) .full (BitVec.ofNat 64 acc.length) ∗
  c.iterSlots (c.src + BitVec.ofNat 64 off) (c.bs.drop off).length ∗
  ptsToUninit c.sret 24 ∗ ptsTo c.src c.dqSrc c.bs ∗ c.tables ∗ ops.rawVec.Heap bCur

private abbrev FlOwnedCtx.chunkState (c : FlOwnedCtx ops plC) (off cap : Nat) (bufPtr : BitVec 64)
    (acc : List (BitVec 8)) (lenField : Nat) (v inv rest : List (BitVec 8)) (bCur : B)
    (srcRes : SepProp := ptsTo c.src c.dqSrc c.bs) : SepProp :=
  ptsToUninit (c.ab 0) 8 ∗ ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 8 ∗
  c.rv cap bufPtr acc ∗ ptsToU64 (c.ab 0 + 40#64) .full (BitVec.ofNat 64 lenField) ∗
  c.iterSlots ((c.src + BitVec.ofNat 64 off) + BitVec.ofNat 64 (v.length + inv.length)) rest.length ∗
  c.chunkOut (c.src + BitVec.ofNat 64 off) (BitVec.ofNat 64 v.length)
    ((c.src + BitVec.ofNat 64 off) + BitVec.ofNat 64 v.length) (BitVec.ofNat 64 inv.length) ∗
  ptsToUninit c.sret 24 ∗ srcRes ∗ c.tables ∗ ops.rawVec.Heap bCur

private abbrev FlOwnedCtx.initState (c : FlOwnedCtx ops plC) (cap : Nat) (bufPtr : BitVec 64)
    (v0 inv0 rest0 : List (BitVec 8)) (bCur : B) : SepProp :=
  ptsToUninit (c.ab 0) 8 ∗
  ptsToU64 (c.ab 0 + 8#64) .full (c.src + BitVec.ofNat 64 (v0.length + inv0.length)) ∗
  ptsToU64 (c.ab 0 + 16#64) .full (BitVec.ofNat 64 rest0.length) ∗
  c.rv cap bufPtr v0 ∗ ptsToU64 (c.ab 0 + 40#64) .full (BitVec.ofNat 64 v0.length) ∗
  ptsToUninit (c.ab 0 + 48#64) 8 ∗ ptsToUninit (c.ab 0 + 56#64) 8 ∗
  c.chunkOut c.src (BitVec.ofNat 64 v0.length) (c.src + BitVec.ofNat 64 v0.length)
    (BitVec.ofNat 64 inv0.length) ∗
  ptsToUninit c.sret 24 ∗ ptsTo c.src c.dqSrc c.bs ∗ c.tables ∗ ops.rawVec.Heap bCur

private theorem FlOwnedCtx.elimRv (c : FlOwnedCtx ops plC) (cap : Nat) (bufPtr : BitVec 64)
    (acc : List (BitVec 8)) {P F Q : SepProp} (hcap : 0 < cap)
    (hSplit : P ⊢ c.rv cap bufPtr acc ∗ F)
    (hK : acc.length ≤ cap → cap ≤ c.maxReq → bufPtr ≠ 0#64 → bufPtr.toNat % 16 = 0 →
      bufPtr.toNat + cap ≤ USER_VA_LIMIT → bufPtr.toNat + cap ≤ 2 ^ 64 →
      c.rvRaw cap bufPtr acc ∗ F ⊢ Q) : P ⊢ Q := by
  have hunp := fl_rawVec_unpack (block := ops.rawVec.Block) (selfPtr := c.ab 0 + 24#64)
    (bufPtr := bufPtr) (cap := cap) (acc := acc) (maxReq := c.maxReq) hcap
  rw [show c.ab 0 + 24#64 + 8#64 = c.ab 0 + 32#64 by bv_omega] at hunp
  refine Entails.trans hSplit (Entails.trans (sepConj_mono_left _ hunp) ?_)
  rw [sepConj_assoc]
  exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ => hK h1 h2 h3 h4 h5 h6

private theorem FlOwnedCtx.packRv (c : FlOwnedCtx ops plC) {cap : Nat} {bufPtr : BitVec 64}
    {acc : List (BitVec 8)} (hcap : 0 < cap) (hlen : acc.length ≤ cap) (hreq : cap ≤ c.maxReq)
    (hnz : bufPtr ≠ 0#64) (hal : bufPtr.toNat % 16 = 0)
    (hva : bufPtr.toNat + cap ≤ USER_VA_LIMIT) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    c.rvRaw cap bufPtr acc ⊢ c.rv cap bufPtr acc := by
  have h := fl_rawVec_repack (block := ops.rawVec.Block) (selfPtr := c.ab 0 + 24#64)
    (bufPtr := bufPtr) (cap := cap) (acc := acc) (maxReq := c.maxReq)
    c.hOk.2.2.2.2.2.2.2.2.2.1 c.hOk.2.2.2.2.2.2.2.2.2.2.1 c.hOk.2.2.2.2.2.2.2.2.2.2.2.1
    hcap hlen hreq hnz hal hva hbnd
  rwa [show c.ab 0 + 24#64 + 8#64 = c.ab 0 + 32#64 by bv_omega] at h

private theorem FlOwnedCtx.rvWriteRep (c : FlOwnedCtx ops plC) {cap : Nat} {bufPtr : BitVec 64}
    {acc : List (BitVec 8)} (hcap_pos : 0 < cap) (hfit : acc.length + 3 ≤ cap)
    (hreq : cap ≤ c.maxReq) (hnz : bufPtr ≠ 0#64) (hal : bufPtr.toNat % 16 = 0)
    (hva : bufPtr.toNat + cap ≤ USER_VA_LIMIT) :
    c.rvRepRaw cap bufPtr acc ⊢ c.rv cap bufPtr (acc ++ Pure.utf8ReplacementBytes) := by
  dsimp only [FlOwnedCtx.rvRepRaw]
  have hrep : ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full [0xef#8, 0xbf#8] ∗
      ptsTo (bufPtr + BitVec.ofNat 64 acc.length + 2#64) .full [0xbd#8] =
      ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full Pure.utf8ReplacementBytes := by
    change _ = ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full ([0xef#8, 0xbf#8] ++ [0xbd#8])
    rw [ptsTo_append (by decide)]; rfl
  have hext : ptsTo bufPtr .full acc ∗
      ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full Pure.utf8ReplacementBytes ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (acc.length + 3)) (cap - (acc.length + 3)) ∗
      ops.rawVec.Block bufPtr cap ⊢
      RustVecU8BufOwn ops.rawVec.Block cap bufPtr (acc ++ Pure.utf8ReplacementBytes) c.maxReq := by
    simpa [Pure.utf8ReplacementBytes_length, Nat.one_mul] using
      RustVecBufOwn.extend_bytes (block := ops.rawVec.Block) (elemSize := 1) (cap := cap)
        (ptr := bufPtr) (bs := acc) (extra := Pure.utf8ReplacementBytes) (maxReq := c.maxReq)
        hcap_pos (by simpa [Pure.utf8ReplacementBytes_length]) (by simpa) hnz hal (by simpa)
  have hpack : ptsToU64 (c.ab 0 + 24#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (c.ab 0 + 32#64) .full bufPtr ∗
      RustVecU8BufOwn ops.rawVec.Block cap bufPtr (acc ++ Pure.utf8ReplacementBytes) c.maxReq ⊢
      c.rv cap bufPtr (acc ++ Pure.utf8ReplacementBytes) := by
    rw [← show c.ab 0 + 24#64 + 8#64 = c.ab 0 + 32#64 by bv_omega]
    exact pure_sepConj_intro_left
      ⟨c.hOk.2.2.2.2.2.2.2.2.2.1, c.hOk.2.2.2.2.2.2.2.2.2.2.1, c.hOk.2.2.2.2.2.2.2.2.2.2.2.1⟩
      (Entails.refl _)
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 (c.ab 0 + 24#64) .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (c.ab 0 + 32#64) .full bufPtr ∗
    (ptsTo bufPtr .full acc ∗
     (ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full [0xef#8, 0xbf#8] ∗
      ptsTo (bufPtr + BitVec.ofNat 64 acc.length + 2#64) .full [0xbd#8]) ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (acc.length + 3)) (cap - (acc.length + 3)) ∗
     ops.rawVec.Block bufPtr cap)) ?_
  rw [hrep]
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hext)) hpack

private theorem FlOwnedCtx.reclaimChunk (c : FlOwnedCtx ops plC) (p vLen invPtr invLen : BitVec 64) :
    (ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 8 ∗
     c.chunkOut p vLen invPtr invLen) ⊢
      |==> (ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 8 ∗
            ptsToUninit (c.ab 0 + 64#64) 32) := by
  dsimp only [FlOwnedCtx.chunkOut]
  refine Entails.trans (by sep_perm)
    (Entails.trans (bupd_sep_pair (bupd_intro (ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 8))
      (fl_reclaim_chunkOut_some (c.ab 0) p vLen invPtr invLen)) (bupd_mono (by sep_perm)))

private theorem FlOwnedCtx.reclaimInit (c : FlOwnedCtx ops plC) (i0 i1 p vLen invPtr invLen : BitVec 64) :
    (ptsToU64 (c.ab 0 + 8#64) .full i0 ∗ ptsToU64 (c.ab 0 + 16#64) .full i1 ∗
     c.chunkOut p vLen invPtr invLen) ⊢
      |==> (ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 8 ∗
            ptsToUninit (c.ab 0 + 64#64) 32) := by
  dsimp only [FlOwnedCtx.chunkOut]
  have h0 : ptsToU64 (c.ab 0 + 8#64) .full i0 ⊢ |==> ptsToUninit (c.ab 0 + 8#64) 8 :=
    ProofLib.Core.V5.ptsToU64_to_uninit (L := AtomSep.IPM.instIpmLogicAtomSep) _ _
  have h1 : ptsToU64 (c.ab 0 + 16#64) .full i1 ⊢ |==> ptsToUninit (c.ab 0 + 16#64) 8 :=
    ProofLib.Core.V5.ptsToU64_to_uninit (L := AtomSep.IPM.instIpmLogicAtomSep) _ _
  exact Entails.trans (by sep_perm)
    (Entails.trans (bupd_sep_pair (bupd_sep_pair h0 h1)
      (fl_reclaim_chunkOut_some (c.ab 0) p vLen invPtr invLen)) (bupd_mono (by sep_perm)))

private theorem fl_res_pure (ops : FromUtf8LossyOps B onExit pl t) {selfPtr : BitVec 64}
    {cap len add cap' maxReq : Nat} {b : B} {lenBv addBv : BitVec 64}
    (hto : lenBv.toNat + addBv.toNat = len + add) (hcap_g : cap' = Pure.rawVecGrowCap cap (len + add))
    (hreq : cap' ≤ maxReq) (h62 : cap' ≤ 2 ^ 62) (hcg : ops.rawVec.CanGrow b 1 1 cap cap') :
    selfPtr = selfPtr ∧ Pure.rawVecGrowCap cap (lenBv.toNat + addBv.toNat) ≤ maxReq ∧
    Pure.rawVecGrowCap cap (lenBv.toNat + addBv.toNat) ≤ 2 ^ 62 ∧
    ops.rawVec.CanGrow b 1 1 cap (Pure.rawVecGrowCap cap (lenBv.toNat + addBv.toNat)) := by
  rw [hto, ← hcap_g]; exact ⟨rfl, hreq, h62, hcg⟩

/-- Shared reserve-or-skip decision & arithmetic helper across Blocks 14/17, 10/16, and 7/24. -/
private theorem fl_rawVec_reserve_step {cap len add maxReq : Nat} {b : B} {cond : Bool} {P T E : SepProp}
    (hcap_pos : 0 < cap) (hcap_62 : cap ≤ 2 ^ 62) (hle : len ≤ cap)
    (hcond : cond = decide (cap - len < add))
    (hres : lossyReserveOk ops.rawVec b cap len add maxReq)
    (hGrow : ∀ (cap' : Nat) (b' : B),
      cap' = Pure.rawVecGrowCap cap (len + add) → cap' = lossyReserveCap cap len add →
      b' = ops.rawVec.afterGrow b 1 cap cap' → b' = lossyReserveBudget ops.rawVec b cap len add →
      cap' ≤ maxReq → 0 < cap' → cap' ≤ 2 ^ 62 → len + add ≤ cap' →
      ops.rawVec.CanGrow b 1 1 cap cap' → P ⊢ T)
    (hSkip : ∀ (cap' : Nat) (b' : B),
      cap' = cap → cap' = lossyReserveCap cap len add →
      b' = b → b' = lossyReserveBudget ops.rawVec b cap len add →
      0 < cap' → cap' ≤ 2 ^ 62 → len + add ≤ cap' → P ⊢ E) :
    P ⊢ (if cond = true then T else E) := by
  rw [hcond]
  by_cases hgrow : cap - len < add
  · have hlt : cap < len + add := by omega
    simp only [hgrow, decide_true, ↓reduceIte]
    obtain ⟨hreq, h62, hcg⟩ := hres hlt
    have hgb := rawVecGrowCap_bounds cap (len + add)
    have hcap' : lossyReserveCap cap len add = Pure.rawVecGrowCap cap (len + add) := by simp [lossyReserveCap, hlt]
    have hb' : lossyReserveBudget ops.rawVec b cap len add =
        ops.rawVec.afterGrow b 1 cap (lossyReserveCap cap len add) := by simp [lossyReserveBudget, hlt, hcap']
    exact hGrow (lossyReserveCap cap len add) (lossyReserveBudget ops.rawVec b cap len add)
      hcap' rfl hb' rfl (hcap' ▸ hreq) (by omega) (hcap' ▸ h62) (by omega) (hcap' ▸ hcg)
  · have hge : ¬cap < len + add := by omega
    simp only [decide_eq_false hgrow, Bool.false_eq_true, ↓reduceIte]
    exact hSkip cap b rfl (by simp [lossyReserveCap, hge]) rfl
      (by simp [lossyReserveBudget, hge]) hcap_pos hcap_62 (by omega)

/-- Block 18 exit proof: copies `(cap, ptr)` via `.w128` and `len` via `.w64` into `c.sret`,
    reclaims the 96-byte local alloca via `prog_reclaim`, and returns `Cow::Owned`. -/
private theorem fl_owned_blk18_ok (c : FlOwnedCtx ops plC) (cap : Nat) (bufPtr : BitVec 64)
    (acc : List (BitVec 8)) (bCur : B)
    (hcap_pos : 0 < cap) (hcap_62 : cap ≤ 2 ^ 62)
    (hacc_eq : acc = Pure.fromUtf8LossyBytes c.bs) (hst_eq : c.stFin = ⟨cap, acc.length, bCur⟩) :
    (ptsToUninit (c.ab 0) 8 ∗ ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 8 ∗
     c.rv cap bufPtr acc ∗ ptsToU64 (c.ab 0 + 40#64) .full (BitVec.ofNat 64 acc.length) ∗
     ptsToU64 (c.ab 0 + 48#64) .full (c.src + BitVec.ofNat 64 c.bs.length) ∗
     ptsToU64 (c.ab 0 + 56#64) .full 0#64 ∗
     ptsToU64 (c.ab 0 + 64#64) .full 0#64 ∗ ptsToUninit (c.ab 0 + 64#64 + 8#64) 24 ∗
     ptsToUninit c.sret 24 ∗ ptsTo c.src c.dqSrc c.bs ∗ c.tables ∗ ops.rawVec.Heap bCur) ⊢
      c.wpBlk 18 [.int .w64 c.sret] := by
  refine c.elimRv cap bufPtr acc hcap_pos (by sep_perm) fun hacc_le hcap_req hbuf_nz hbuf_al hbuf_va hbuf_64 => ?_
  dsimp only [FlOwnedCtx.rvRaw, FlOwnedCtx.tables]
  rw [ptsToUninit_split c.sret 16 8 (by decide)]
  have hw128_src := fl_ptsTo_pair_w128 (c.ab 0 + 24#64) (BitVec.ofNat 64 cap) bufPtr
  rw [show c.ab 0 + 24#64 + 8#64 = c.ab 0 + 32#64 by bv_omega] at hw128_src
  dsimp only [Val.encodeLE] at hw128_src
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (c.ab 0 + 24#64) .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (c.ab 0 + 32#64) .full bufPtr) ∗ _) ?_
  rw [hw128_src]
  prog_steps_block; prog_steps_block
  rw [← hw128_src, ← fl_ptsTo_pair_w128 c.sret (BitVec.ofNat 64 cap) bufPtr,
      fl_ptsTo_encodeLE_w64, show c.ab 0 + 64#64 + 8#64 = c.ab 0 + 72#64 by bv_omega]
  have hcow : (ptsToU64 c.sret .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (c.sret + 8#64) .full bufPtr ∗
      ptsToU64 (c.sret + 16#64) .full (BitVec.ofNat 64 acc.length) ∗ ptsTo bufPtr .full acc ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗ ops.rawVec.Block bufPtr cap) ⊢
      ∃ₛ bp : BitVec 64, RustCowStrAt ops.rawVec.Block c.sret true c.stFin.cap bp
        (Pure.fromUtf8LossyBytes c.bs) c.dqSrc c.maxReq := by
    rw [hst_eq, ← hacc_eq]; dsimp only []
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    dsimp only [RustCowStrAt, RustStringAtPtr, RustVecU8AtPtr, RustVecAtPtr]
    rw [RustVecBufOwn.pos_eq hcap_pos]; simp only [↓reduceIte]
    have hP1 : c.sret ≠ 0#64 ∧ c.sret.toNat % 8 = 0 ∧ c.sret.toNat + 24 ≤ 2 ^ 64 ∧ acc.length = 1 * acc.length :=
      ⟨c.hOk.1, c.hOk.2.1, c.hOk.2.2.1, by simp⟩
    have hP2 : acc.length ≤ 1 * cap ∧ 1 * cap ≤ c.maxReq ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat < 2 ^ 63 ∧
        (0 < cap → bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + 1 * cap ≤ USER_VA_LIMIT ∧ bufPtr.toNat + 1 * cap ≤ 2 ^ 64) :=
      ⟨by omega, by omega, hbuf_nz, AtomSep.ABI.Rust.user_va_lt_two_pow_63 hbuf_va, fun _ => ⟨hbuf_al, by omega, by omega⟩⟩
    refine Entails.trans (pure_sepConj_intro_left (by omega : cap < 2 ^ 63)
      (pure_sepConj_intro_left (hacc_eq ▸ Pure.validUtf8_fromUtf8LossyBytes c.bs)
        (pure_sepConj_intro_left hP1 (pure_sepConj_intro_left hP2 (Entails.refl _))))) ?_
    simp only [Nat.one_mul]; sep_perm
  dsimp only [matchGprList, FlOwnedCtx.postRes]
  rw [show c.stFin.budget = bCur by rw [hst_eq]]
  refine Entails.trans (pure_sepConj_intro_left c.hOk.2.2.2.2.2.2.2.2.1 (Entails.refl _)) ?_
  prog_reclaim
  exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hcow) (by sep_perm))

/-- Block 15 proof: writes `[0xef, 0xbf, 0xbd]` (`U+FFFD`), updates `len += 3`, jumps to Block 9. -/
private theorem fl_owned_blk15_ok (c : FlOwnedCtx ops plC) {off cap2 : Nat} {bufPtr2 : BitVec 64}
    {acc1 v inv rest : List (BitVec 8)} {b2 : B}
    (hcap2_pos : 0 < cap2) (hcap2_62 : cap2 ≤ 2 ^ 62) (hfit2 : acc1.length + 3 ≤ cap2)
    (hrest_eq : rest = c.bs.drop (off + (v.length + inv.length)))
    (hNext : c.loopState (off + (v.length + inv.length)) cap2 bufPtr2
        (acc1 ++ Pure.utf8ReplacementBytes) b2 ⊢
      c.wpBlk9 (acc1 ++ Pure.utf8ReplacementBytes).length) :
    c.chunkState off cap2 bufPtr2 acc1 acc1.length v inv rest b2 ⊢
      c.wpBlk 15 [.int .w64 c.sret, .int .w64 (c.ab 0 + 96#64),
                  .int .w64 (BitVec.ofNat 64 acc1.length), .int .w64 0xbd#64, .int .w64 0xbfef#64] := by
  dsimp only [FlOwnedCtx.chunkState]
  refine c.elimRv cap2 bufPtr2 acc1 hcap2_pos (by sep_perm) fun _ hreq2 hnz2 hal2 hva2 _ => ?_
  dsimp only [FlOwnedCtx.rvRaw, FlOwnedCtx.iterSlots, FlOwnedCtx.tables]
  dsimp only [FlOwnedCtx.loopState, FlOwnedCtx.iterSlots, FlOwnedCtx.tables] at hNext
  let remPtr := c.src + BitVec.ofNat 64 off
  have hacc2_len : (acc1 ++ Pure.utf8ReplacementBytes).length = acc1.length + 3 := by
    simp [Pure.utf8ReplacementBytes_length]
  rw [fl_split_spare3 (bufPtr2 + BitVec.ofNat 64 acc1.length) (cap2 - acc1.length) (by omega) (by omega)]
  prog_steps_block
  rw [show Val.encodeLE .w16 (.int .w16 49135#16) = [0xef#8, 0xbf#8] by decide,
      show Val.encodeLE .w8 (.int .w8 189#8) = [0xbd#8] by decide,
      ProofLib.Core.V5.bv64_add_ofNat bufPtr2 acc1.length 3,
      show cap2 - acc1.length - 3 = cap2 - (acc1.length + 3) by omega,
      show BitVec.ofNat 64 acc1.length + 3#64 = BitVec.ofNat 64 (acc1 ++ Pure.utf8ReplacementBytes).length by
        rw [hacc2_len, ← BitVec.ofNat_add],
      ProofLib.Core.V5.bv64_add_ofNat c.src off (v.length + inv.length), fl_ptsTo_encodeLE_w64]
  refine Entails.trans (by dsimp only [FlOwnedCtx.rvRepRaw]; sep_perm : _ ⊢
    c.rvRepRaw cap2 bufPtr2 acc1 ∗
    (ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 8 ∗
     c.chunkOut remPtr (BitVec.ofNat 64 v.length) (remPtr + BitVec.ofNat 64 v.length) (BitVec.ofNat 64 inv.length)) ∗ _) ?_
  refine Entails.trans (sepConj_mono (c.rvWriteRep hcap2_pos hfit2 hreq2 hnz2 hal2 hva2)
    (sepConj_mono (c.reclaimChunk _ _ _ _) (Entails.refl _))) ?_
  rw [hrest_eq]; exact Entails.trans (by sep_perm) hNext

/-- Block 13 proof: stores `len := acc.length + v.length`, branches to Block 9 (`inv = []`) or
    Block 14 → (17?) → Block 15 (`inv ≠ []`). -/
private theorem fl_owned_blk13_ok (c : FlOwnedCtx ops plC) {off cap1 : Nat} {bufPtr1 : BitVec 64}
    {acc v inv rest : List (BitVec 8)} {b1 : B}
    (hcap1_pos : 0 < cap1) (hcap1_62 : cap1 ≤ 2 ^ 62) (hinv_lt : inv.length < 2 ^ 64)
    (hrest_eq : rest = c.bs.drop (off + (v.length + inv.length)))
    (hres_3 : inv.isEmpty = false → lossyReserveOk ops.rawVec b1 cap1 (acc ++ v).length 3 c.maxReq)
    (hNextNil : inv.isEmpty = true →
      c.loopState (off + (v.length + inv.length)) cap1 bufPtr1 (acc ++ v) b1 ⊢ c.wpBlk9 (acc ++ v).length)
    (hNextInv : inv.isEmpty = false → ∀ (bufPtr2 : BitVec 64),
      0 < lossyReserveCap cap1 (acc ++ v).length 3 → lossyReserveCap cap1 (acc ++ v).length 3 ≤ 2 ^ 62 →
      c.loopState (off + (v.length + inv.length)) (lossyReserveCap cap1 (acc ++ v).length 3) bufPtr2
        ((acc ++ v) ++ Pure.utf8ReplacementBytes) (lossyReserveBudget ops.rawVec b1 cap1 (acc ++ v).length 3) ⊢
      c.wpBlk9 ((acc ++ v) ++ Pure.utf8ReplacementBytes).length) :
    c.chunkState off cap1 bufPtr1 (acc ++ v) acc.length v inv rest b1 ⊢
      c.wpBlk 13 [.int .w64 c.sret, .int .w64 (BitVec.ofNat 64 v.length),
                  .int .w64 (c.ab 0 + 96#64), .int .w64 (BitVec.ofNat 64 acc.length),
                  .int .w64 0xbd#64, .int .w64 0xbfef#64, .int .w64 (BitVec.ofNat 64 inv.length)] := by
  dsimp only [FlOwnedCtx.chunkState, FlOwnedCtx.iterSlots, FlOwnedCtx.tables]
  let remPtr := c.src + BitVec.ofNat 64 off
  let acc1 := acc ++ v
  prog_steps_block
  rw [← BitVec.ofNat_add, ← List.length_append, fl_ptsTo_encodeLE_w64, fl_bv64_eq_zero hinv_lt]
  by_cases hinv_z : inv.length = 0
  · have hinv_emp : inv.isEmpty = true := by rw [List.eq_nil_of_length_eq_zero hinv_z]; rfl
    rw [ProofLib.Core.V5.bv64_add_ofNat c.src off (v.length + inv.length)]
    simp only [hinv_z, decide_true, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 8 ∗
       c.chunkOut remPtr (BitVec.ofNat 64 v.length) (remPtr + BitVec.ofNat 64 v.length) 0#64) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (c.reclaimChunk _ _ _ _)) ?_
    have hn := hNextNil hinv_emp
    dsimp only [FlOwnedCtx.loopState, FlOwnedCtx.iterSlots, FlOwnedCtx.tables] at hn
    rw [hinv_z] at hn hrest_eq; rw [hrest_eq]; exact Entails.trans (by sep_perm) hn
  · have hinv_emp : inv.isEmpty = false := List.isEmpty_eq_false_iff.mpr (fun h => hinv_z (by simp [h]))
    simp only [decide_eq_false hinv_z, Bool.false_eq_true, ↓reduceIte]
    refine c.elimRv cap1 bufPtr1 acc1 hcap1_pos (by sep_perm) fun hacc1_le hreq1 hnz1 hal1 hva1 hbnd1 => ?_
    dsimp only [FlOwnedCtx.rvRaw]
    prog_steps_block
    refine Entails.trans (by dsimp only [FlOwnedCtx.rvRaw]; sep_perm : _ ⊢ c.rvRaw cap1 bufPtr1 acc1 ∗ _)
      (Entails.trans (sepConj_mono_left _ (c.packRv hcap1_pos hacc1_le hreq1 hnz1 hal1 hva1 hbnd1)) ?_)
    have hfin15 : ∀ (cap2 : Nat) (b2 : B) (bp : BitVec 64),
        cap2 = lossyReserveCap cap1 acc1.length 3 → b2 = lossyReserveBudget ops.rawVec b1 cap1 acc1.length 3 →
        0 < cap2 → cap2 ≤ 2 ^ 62 → acc1.length + 3 ≤ cap2 →
        c.chunkState off cap2 bp acc1 acc1.length v inv rest b2 ⊢
          c.wpBlk 15 [.int .w64 c.sret, .int .w64 (c.ab 0 + 96#64),
                      .int .w64 (BitVec.ofNat 64 acc1.length), .int .w64 0xbd#64, .int .w64 0xbfef#64] := by
      intro cap2 b2 bp hcl hbl hpos h62 hfit
      have hNext' := hNextInv hinv_emp bp (hcl ▸ hpos) (hcl ▸ h62)
      rw [← hcl, ← hbl] at hNext'
      exact fl_owned_blk15_ok c hpos h62 hfit hrest_eq hNext'
    refine fl_rawVec_reserve_step hcap1_pos hcap1_62 hacc1_le
      (by rw [ProofLib.Core.V5.bv64_sub_ofNat hacc1_le, fl_bv64_ule2 (by omega)])
      (hres_3 hinv_emp) ?_ ?_
    · intro cap2 b2 hcap2_g hcap2_l hb2_g hb2_l hreq2 hpos2 h62_2 hfit2 hcg2
      prog_steps_block
      have hto : (BitVec.ofNat 64 acc1.length).toNat + (3#64 : BitVec 64).toNat = acc1.length + 3 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
      have hResPure := fl_res_pure ops (selfPtr := c.ab 0 + 24#64) hto hcap2_g hreq2 h62_2 hcg2
      prog_ext_call! (flExt_reserve ops plC (c.ab 0 + 24#64) bufPtr1 cap1 acc1 b1 c.maxReq) => _
      rw [hto, ← hcap2_g, ← hb2_g, sepExists_sepConj_left]; refine sepExists_elim fun bufPtr2 => ?_
      prog_pure; prog_load; prog_term
      have h15 := hfin15 cap2 b2 bufPtr2 hcap2_l hb2_l hpos2 h62_2 hfit2
      dsimp only [FlOwnedCtx.chunkState, FlOwnedCtx.iterSlots, FlOwnedCtx.tables] at h15
      exact Entails.trans (by sep_perm) h15
    · intro cap2 b2 hcap2_e hcap2_l hb2_e hb2_l hpos2 h62_2 hfit2
      subst hcap2_e; subst hb2_e
      have h15 := hfin15 cap2 b2 bufPtr1 hcap2_l hb2_l hpos2 h62_2 hfit2
      dsimp only [FlOwnedCtx.chunkState, FlOwnedCtx.iterSlots, FlOwnedCtx.tables] at h15
      exact Entails.trans (by sep_perm) h15

/-- Block 12 proof: `memcpy`s valid slice `v` into `bufPtr1 + acc.length`, jumps to Block 13. -/
private theorem fl_owned_blk12_ok (c : FlOwnedCtx ops plC) {off cap1 : Nat} {bufPtr1 : BitVec 64}
    {acc v inv rest : List (BitVec 8)} {b1 : B}
    (hoff : off ≤ c.bs.length) (hpart : v ++ inv ++ rest = c.bs.drop off)
    (hcap1_pos : 0 < cap1) (hcap1_62 : cap1 ≤ 2 ^ 62) (hfit1 : acc.length + v.length ≤ cap1)
    (hBlk13 : c.chunkState off cap1 bufPtr1 (acc ++ v) acc.length v inv rest b1 ⊢
      c.wpBlk 13 [.int .w64 c.sret, .int .w64 (BitVec.ofNat 64 v.length),
                  .int .w64 (c.ab 0 + 96#64), .int .w64 (BitVec.ofNat 64 acc.length),
                  .int .w64 0xbd#64, .int .w64 0xbfef#64, .int .w64 (BitVec.ofNat 64 inv.length)]) :
    c.chunkState off cap1 bufPtr1 acc acc.length v inv rest b1
        (ptsTo c.src c.dqSrc (c.bs.take off) ∗ ptsTo (c.src + BitVec.ofNat 64 off) c.dqSrc (c.bs.drop off)) ⊢
      c.wpBlk 12 [.int .w64 c.sret, .int .w64 (c.src + BitVec.ofNat 64 off),
                  .int .w64 (BitVec.ofNat 64 v.length), .int .w64 (c.ab 0 + 96#64),
                  .int .w64 (BitVec.ofNat 64 acc.length), .int .w64 0xbd#64,
                  .int .w64 0xbfef#64, .int .w64 (BitVec.ofNat 64 inv.length)] := by
  dsimp only [FlOwnedCtx.chunkState]
  refine c.elimRv cap1 bufPtr1 acc hcap1_pos (by sep_perm) fun hacc_le hreq1 hnz1 hal1 hva1 hbnd1 => ?_
  dsimp only [FlOwnedCtx.rvRaw, FlOwnedCtx.chunkState, FlOwnedCtx.iterSlots, FlOwnedCtx.tables] at hBlk13 ⊢
  obtain ⟨_, _, _, _, hsrc_bnd, hlen_lt, _, _, _, h18_nz, h18_al, h18_bnd, _, _⟩ := c.hOk
  let rem := c.bs.drop off; let remPtr := c.src + BitVec.ofNat 64 off
  have hrem_len : rem.length = c.bs.length - off := List.length_drop
  have hrem_bnd : (c.src + BitVec.ofNat 64 off).toNat + rem.length ≤ 2 ^ 64 := fl_src_drop_bnd hoff hsrc_bnd
  have hsrc_sp : ptsTo c.src c.dqSrc c.bs = (ptsTo c.src c.dqSrc (c.bs.take off) ∗ ptsTo remPtr c.dqSrc rem) :=
    ProofLib.Core.V5.ptsTo_split_at (L := AtomSep.IPM.instIpmLogicAtomSep) hoff (by omega)
  have hlen_sum : v.length + inv.length + rest.length = rem.length := by
    have := congrArg List.length hpart; simp [List.length_append] at this; omega
  have hrem_sp := fl_ptsTo_split_prefix (p := remPtr) (dq := c.dqSrc) hpart
    (by rw [List.length_drop]; omega)
  have hsp_un : ptsToUninit (bufPtr1 + BitVec.ofNat 64 acc.length) (cap1 - acc.length) =
      (ptsToUninit (bufPtr1 + BitVec.ofNat 64 acc.length) v.length ∗
       ptsToUninit (bufPtr1 + BitVec.ofNat 64 acc.length + BitVec.ofNat 64 v.length)
         (cap1 - acc.length - v.length)) := by
    conv => lhs; rw [show cap1 - acc.length = v.length + (cap1 - acc.length - v.length) by omega]
    exact ptsToUninit_split _ _ _ (by omega)
  have hvl : (BitVec.ofNat 64 v.length).toNat = v.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hrem_sp, hsp_un]
  prog_steps_block
  rw [show ptsToUninit (bufPtr1 + BitVec.ofNat 64 acc.length) v.length =
        ptsToUninit (bufPtr1 + BitVec.ofNat 64 acc.length) (BitVec.ofNat 64 v.length).toNat by rw [hvl]]
  have hMcPure : v.length = (BitVec.ofNat 64 v.length).toNat ∧
      (bufPtr1 + BitVec.ofNat 64 acc.length).toNat + (BitVec.ofNat 64 v.length).toNat ≤ 2 ^ 64 ∧
      (c.src + BitVec.ofNat 64 off).toNat + (BitVec.ofNat 64 v.length).toNat ≤ 2 ^ 64 := by
    have hva_lt : USER_VA_LIMIT < 2 ^ 64 := by decide
    have hdst_b : (bufPtr1 + BitVec.ofNat 64 acc.length).toNat + v.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : acc.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : bufPtr1.toNat + acc.length < 2 ^ 64)]; omega
    rw [hvl]; exact ⟨rfl, hdst_b, by omega⟩
  prog_ext_call! (flExt_memcpy ops plC c.dqSrc v) => _
  prog_term
  have hext := fl_memcpy_extend_rawVec (block := ops.rawVec.Block) (selfPtr := c.ab 0 + 24#64)
    (bufPtr := bufPtr1) (cap := cap1) (acc := acc) (v := v) (maxReq := c.maxReq)
    h18_nz h18_al h18_bnd hcap1_pos hfit1 hreq1 hnz1 hal1 hva1 hbnd1
  rw [show c.ab 0 + 24#64 + 8#64 = c.ab 0 + 32#64 by bv_omega] at hext
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 (c.ab 0 + 24#64) .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (c.ab 0 + 32#64) .full bufPtr1 ∗
     ptsTo bufPtr1 .full acc ∗ ptsTo (bufPtr1 + BitVec.ofNat 64 acc.length) .full v ∗
     ptsToUninit (bufPtr1 + BitVec.ofNat 64 acc.length + BitVec.ofNat 64 v.length)
       (cap1 - acc.length - v.length) ∗ ops.rawVec.Block bufPtr1 cap1) ∗
    (ptsTo c.src c.dqSrc (c.bs.take off) ∗
     (ptsTo remPtr c.dqSrc v ∗ ptsTo (remPtr + BitVec.ofNat 64 v.length) c.dqSrc (inv ++ rest))) ∗ _) ?_
  rw [← hrem_sp, ← hsrc_sp]
  exact Entails.trans (sepConj_mono_left _ hext) (Entails.trans (by sep_perm) hBlk13)

/-- Block 10 proof: checks `cap - acc.length < v.length`, optional Block 16 grow, then Block 11/12/13. -/
private theorem fl_owned_blk10_ok (c : FlOwnedCtx ops plC) {off cap : Nat} {bufPtr : BitVec 64}
    {acc v inv rest : List (BitVec 8)} {bCur : B}
    (hoff : off ≤ c.bs.length) (hpart : v ++ inv ++ rest = c.bs.drop off)
    (hcap_pos : 0 < cap) (hcap_62 : cap ≤ 2 ^ 62)
    (hres_v : lossyReserveOk ops.rawVec bCur cap acc.length v.length c.maxReq)
    (hBlk13 : ∀ (bufPtr1 : BitVec 64),
      0 < lossyReserveCap cap acc.length v.length →
      lossyReserveCap cap acc.length v.length ≤ 2 ^ 62 →
      c.chunkState off (lossyReserveCap cap acc.length v.length) bufPtr1 (acc ++ v) acc.length v inv rest
        (lossyReserveBudget ops.rawVec bCur cap acc.length v.length) ⊢
      c.wpBlk 13 [.int .w64 c.sret, .int .w64 (BitVec.ofNat 64 v.length),
                  .int .w64 (c.ab 0 + 96#64), .int .w64 (BitVec.ofNat 64 acc.length),
                  .int .w64 0xbd#64, .int .w64 0xbfef#64, .int .w64 (BitVec.ofNat 64 inv.length)]) :
    c.chunkState off cap bufPtr acc acc.length v inv rest bCur
        (ptsTo c.src c.dqSrc (c.bs.take off) ∗ ptsTo (c.src + BitVec.ofNat 64 off) c.dqSrc (c.bs.drop off)) ⊢
      c.wpBlk 10 [.int .w64 c.sret, .int .w64 (c.src + BitVec.ofNat 64 off),
                  .int .w64 (c.ab 0 + 96#64), .int .w64 (BitVec.ofNat 64 acc.length),
                  .int .w64 0xbd#64, .int .w64 0xbfef#64] := by
  dsimp only [FlOwnedCtx.chunkState]
  obtain ⟨_, _, _, _, _, hlen_lt, _, _, _, _, _, _, _, _⟩ := c.hOk
  let rem := c.bs.drop off; let remPtr := c.src + BitVec.ofNat 64 off
  have hrem_len : rem.length = c.bs.length - off := List.length_drop
  have hlen_sum : v.length + inv.length + rest.length = rem.length := by
    have := congrArg List.length hpart; simp [List.length_append] at this; omega
  have hsrc_sp : ptsTo c.src c.dqSrc c.bs = (ptsTo c.src c.dqSrc (c.bs.take off) ∗ ptsTo remPtr c.dqSrc rem) :=
    ProofLib.Core.V5.ptsTo_split_at (L := AtomSep.IPM.instIpmLogicAtomSep) hoff (by omega)
  refine c.elimRv cap bufPtr acc hcap_pos (by sep_perm) fun hacc_le hreq0 hnz0 hal0 hva0 hbnd0 => ?_
  dsimp only [FlOwnedCtx.rvRaw, FlOwnedCtx.iterSlots, FlOwnedCtx.chunkOut, FlOwnedCtx.tables]
  prog_steps_block
  refine Entails.trans (by dsimp only [FlOwnedCtx.rvRaw]; sep_perm : _ ⊢ c.rvRaw cap bufPtr acc ∗ _)
    (Entails.trans (sepConj_mono_left _ (c.packRv hcap_pos hacc_le hreq0 hnz0 hal0 hva0 hbnd0)) ?_)
  refine fl_rawVec_reserve_step hcap_pos hcap_62 hacc_le
    (by rw [ProofLib.Core.V5.bv64_sub_ofNat hacc_le,
        fl_bv64_ult (by omega : cap - acc.length < 2 ^ 64) (by omega : v.length < 2 ^ 64)])
    hres_v ?_ ?_
  · intro cap1' b1' hcap1_g hcap1_l hb1_g hb1_l hreq1 hpos1 h62_1 hfit1 hcg1
    prog_steps_block
    have hto : (BitVec.ofNat 64 acc.length).toNat + (BitVec.ofNat 64 v.length).toNat =
        acc.length + v.length := by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hResPure := fl_res_pure ops (selfPtr := c.ab 0 + 24#64) hto hcap1_g hreq1 h62_1 hcg1
    prog_ext_call! (flExt_reserve ops plC (c.ab 0 + 24#64) bufPtr cap acc bCur c.maxReq) => _
    rw [hto, ← hcap1_g, ← hb1_g, sepExists_sepConj_left]; refine sepExists_elim fun bufPtr1 => ?_
    prog_pure; prog_load; prog_term
    have h13 := hBlk13 bufPtr1 (hcap1_l ▸ hpos1) (hcap1_l ▸ h62_1)
    rw [← hcap1_l, ← hb1_l] at h13
    have h12 := fl_owned_blk12_ok c hoff hpart hpos1 h62_1 hfit1 h13
    dsimp only [FlOwnedCtx.chunkState, FlOwnedCtx.iterSlots, FlOwnedCtx.chunkOut, FlOwnedCtx.tables] at h12
    exact Entails.trans (by sep_perm) h12
  · intro cap1' b1' hcap1_e hcap1_l hb1_e hb1_l hpos1 h62_1 hfit1
    subst hcap1_e; subst hb1_e; prog_steps_block
    rw [fl_bv64_eq_zero (by omega : v.length < 2 ^ 64)]
    have h13 := hBlk13 bufPtr (hcap1_l ▸ hpos1) (hcap1_l ▸ h62_1); rw [← hcap1_l, ← hb1_l] at h13
    by_cases hv_z : v.length = 0
    · have hv_nil : v = [] := List.eq_nil_of_length_eq_zero hv_z
      simp only [hv_z, decide_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo c.src c.dqSrc (c.bs.take off) ∗ ptsTo remPtr c.dqSrc rem) ∗ _) ?_
      rw [← hsrc_sp]
      dsimp only [FlOwnedCtx.chunkState, FlOwnedCtx.iterSlots, FlOwnedCtx.chunkOut, FlOwnedCtx.tables] at h13
      rw [hv_nil, List.append_nil, List.length_nil] at h13; exact Entails.trans (by sep_perm) h13
    · simp only [decide_eq_false hv_z, Bool.false_eq_true, ↓reduceIte]
      have h12 := fl_owned_blk12_ok c hoff hpart hpos1 h62_1 hfit1 h13
      dsimp only [FlOwnedCtx.chunkState, FlOwnedCtx.iterSlots, FlOwnedCtx.chunkOut, FlOwnedCtx.tables] at h12
      exact Entails.trans (by sep_perm) h12

/-- Owned chunk loop at Block 9 by strong induction on `(c.bs.drop off).length`. -/
private theorem fl_owned_blk9_loop (c : FlOwnedCtx ops plC) :
    ∀ (n off : Nat) (acc : List (BitVec 8)) (cap : Nat) (bufPtr : BitVec 64) (bCur : B),
      n = (c.bs.drop off).length → off ≤ c.bs.length → 0 < cap → cap ≤ 2 ^ 62 →
      acc ++ Pure.fromUtf8LossyBytes (c.bs.drop off) = Pure.fromUtf8LossyBytes c.bs →
      c.stFin = lossyLoopFinalState ops.rawVec ⟨cap, acc.length, bCur⟩ (c.bs.drop off) →
      lossyLoopCanRun ops.rawVec ⟨cap, acc.length, bCur⟩ (c.bs.drop off) c.maxReq →
      c.loopState off cap bufPtr acc bCur ⊢ c.wpBlk9 acc.length := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro off acc cap bufPtr bCur hn hoff hcap_pos hcap_62 hacc_eq hst_eq hcan_cur
    dsimp only [FlOwnedCtx.loopState, FlOwnedCtx.iterSlots, FlOwnedCtx.tables]
    obtain ⟨_, _, _, hsrc_nz, hsrc_bnd, hlen_lt, htab_bnd, hzero_bnd, _, _, _, _, h30, h40⟩ := c.hOk
    let rem := c.bs.drop off; let remPtr := c.src + BitVec.ofNat 64 off
    have hrem_len : rem.length = c.bs.length - off := List.length_drop
    have hrem_lt63 : rem.length < 2 ^ 63 := by omega
    have hrem_bnd : remPtr.toNat + rem.length ≤ 2 ^ 64 := fl_src_drop_bnd hoff hsrc_bnd
    have hsrc_sp : ptsTo c.src c.dqSrc c.bs = (ptsTo c.src c.dqSrc (c.bs.take off) ∗ ptsTo remPtr c.dqSrc rem) :=
      ProofLib.Core.V5.ptsTo_split_at (L := AtomSep.IPM.instIpmLogicAtomSep) hoff (by omega)
    have h56 : c.ab 0 + 48#64 + 8#64 = c.ab 0 + 56#64 := by bv_omega
    prog_steps_block
    rw [hsrc_sp, ← h56]
    refine Entails.trans (by sep_perm : _ ⊢
      (|==> (ptsToUninit (c.ab 0 + 8#64) 8 ∗ ptsToUninit (c.ab 0 + 16#64) 8 ∗
             ptsToUninit (c.ab 0 + 64#64) 32)) ∗ _) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    have hUcPure : rem.length < 2 ^ 63 ∧ remPtr.toNat + rem.length ≤ 2 ^ 64 ∧
        (c.ab 0 + 64#64).toNat + 32 ≤ 2 ^ 64 ∧ (c.ab 0 + 48#64).toNat + 16 ≤ 2 ^ 64 ∧
        ops.tabAddr.toNat + 256 ≤ 2 ^ 64 ∧ ops.zeroAddr.toNat + 1 ≤ 2 ^ 64 :=
      ⟨hrem_lt63, hrem_bnd, h40, h30, htab_bnd, hzero_bnd⟩
    prog_ext_call! (flExt_uc ops plC remPtr c.dqSrc rem) => _
    cases hnext : Pure.utf8ChunkNext rem with
    | none =>
      have hrem_nil : rem = [] := Pure.utf8ChunkNext_eq_none_iff.mp hnext
      have hoff_eq : off = c.bs.length := by
        have : rem.length = 0 := by rw [hrem_nil]; rfl
        omega
      have hacc_fin : acc = Pure.fromUtf8LossyBytes c.bs := by
        simpa [rem, hrem_nil, Pure.fromUtf8LossyBytes_nil] using hacc_eq
      have hst_fin : c.stFin = ⟨cap, acc.length, bCur⟩ := by
        rw [hst_eq]; exact lossyLoopFinalState_none ops.rawVec ⟨cap, acc.length, bCur⟩ hnext
      simp only [utf8ChunksNextOut, hnext]; rw [h56]
      prog_pure_n 2; prog_load; prog_pure_n 2; prog_term; prog_term
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo c.src c.dqSrc (c.bs.take off) ∗ ptsTo remPtr c.dqSrc rem) ∗ _) ?_
      rw [← hsrc_sp]
      have h18 := fl_owned_blk18_ok c cap bufPtr acc bCur hcap_pos hcap_62 hacc_fin hst_fin
      dsimp only [FlOwnedCtx.tables] at h18
      rw [show remPtr = c.src + BitVec.ofNat 64 c.bs.length by dsimp only [remPtr]; rw [hoff_eq]]
      exact Entails.trans (by sep_perm) h18
    | some triple =>
      rcases triple with ⟨v, inv, rest⟩
      have hpart := Pure.utf8ChunkNext_concat hnext
      have hrest_lt : rest.length < rem.length := Pure.utf8ChunkNext_rest_length_lt hnext
      have hlen_sum : v.length + inv.length + rest.length = rem.length := by
        have := congrArg List.length hpart; simp [List.length_append] at this; omega
      have hrem_nz : remPtr ≠ 0#64 := fl_remPtr_ne_zero hsrc_nz (by omega) hsrc_bnd
      have hrest_eq : rest = c.bs.drop (off + (v.length + inv.length)) := by
        have hd : rem.drop (v.length + inv.length) = rest := by
          rw [← hpart, show v ++ inv ++ rest = (v ++ inv) ++ rest by simp [List.append_assoc]]
          exact List.drop_left' (by simp [List.length_append])
        rw [← hd, List.drop_drop]
      have hcan_s := (lossyLoopCanRun_some ops.rawVec ⟨cap, acc.length, bCur⟩ c.maxReq hnext).mp hcan_cur
      have hst_s := lossyLoopFinalState_some ops.rawVec ⟨cap, acc.length, bCur⟩ hnext
      dsimp only [] at hcan_s hst_s; rcases hcan_s with ⟨hres_v, hcan_after_v⟩
      let cap1 := lossyReserveCap cap acc.length v.length
      let b1 := lossyReserveBudget ops.rawVec bCur cap acc.length v.length
      let acc1 := acc ++ v
      have hacc1_len : acc1.length = acc.length + v.length := List.length_append
      obtain ⟨h72, h80, h88⟩ := fl_chunkOut_addrs (c.ab 0)
      simp only [utf8ChunksNextOut, hnext]; rw [h56, h72, h80, h88]
      prog_pure_n 2; prog_load; prog_pure_n 2; prog_term; prog_term
      rw [beq_eq_false_iff_ne.mpr hrem_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h10 := fl_owned_blk10_ok c (bufPtr := bufPtr) hoff hpart hcap_pos hcap_62 hres_v fun bufPtr1 hcap1_pos hcap1_62 => by
        refine fl_owned_blk13_ok c hcap1_pos hcap1_62 (by omega) hrest_eq ?_ ?_ ?_
        · intro hinv_emp; rw [hinv_emp] at hcan_after_v
          simp only [Bool.false_eq_true, ↓reduceIte] at hcan_after_v
          simpa [cap1, b1, hacc1_len] using hcan_after_v.1
        · intro hinv_emp
          have hstep_l : Pure.fromUtf8LossyBytes rem = v ++ Pure.fromUtf8LossyBytes rest := by
            simpa [hinv_emp] using Pure.fromUtf8LossyBytes_step hnext
          exact ih rest.length (by dsimp only [rem] at hrest_lt; omega) (off + (v.length + inv.length))
            acc1 cap1 bufPtr1 b1 (by rw [← hrest_eq]) (by omega) hcap1_pos hcap1_62
            (by rw [← hrest_eq]; dsimp only [acc1]; rw [List.append_assoc, ← hstep_l]; exact hacc_eq)
            (by rw [← hrest_eq, hst_eq, hst_s, hinv_emp]; simp [cap1, b1, hacc1_len])
            (by rw [← hrest_eq]; simpa [hinv_emp, cap1, b1, hacc1_len] using hcan_after_v)
        · intro hinv_emp bufPtr2 hcap2_pos hcap2_62
          have hcan_inv : lossyReserveOk ops.rawVec b1 cap1 acc1.length 3 c.maxReq ∧
              lossyLoopCanRun ops.rawVec
                ⟨lossyReserveCap cap1 acc1.length 3, acc1.length + 3,
                 lossyReserveBudget ops.rawVec b1 cap1 acc1.length 3⟩ rest c.maxReq := by
            simpa [hinv_emp, cap1, b1, hacc1_len] using hcan_after_v
          have hstep_l : Pure.fromUtf8LossyBytes rem =
              (v ++ Pure.utf8ReplacementBytes) ++ Pure.fromUtf8LossyBytes rest := by
            simpa [hinv_emp, List.append_assoc] using Pure.fromUtf8LossyBytes_step hnext
          have hacc2_len : (acc1 ++ Pure.utf8ReplacementBytes).length = acc1.length + 3 := by
            simp [Pure.utf8ReplacementBytes_length]
          exact ih rest.length (by dsimp only [rem] at hrest_lt; omega) (off + (v.length + inv.length))
            (acc1 ++ Pure.utf8ReplacementBytes) (lossyReserveCap cap1 acc1.length 3) bufPtr2
            (lossyReserveBudget ops.rawVec b1 cap1 acc1.length 3)
            (by rw [← hrest_eq]) (by omega) hcap2_pos hcap2_62
            (by rw [← hrest_eq]; dsimp only [acc1]
                rw [List.append_assoc, List.append_assoc, ← List.append_assoc v, ← hstep_l]; exact hacc_eq)
            (by rw [← hrest_eq, hst_eq, hst_s, hinv_emp]; simp [cap1, b1, hacc1_len, hacc2_len])
            (by rw [← hrest_eq]; simpa [hacc2_len] using hcan_inv.2)
      dsimp only [FlOwnedCtx.chunkState, FlOwnedCtx.iterSlots, FlOwnedCtx.chunkOut, FlOwnedCtx.tables] at h10
      exact Entails.trans (by sep_perm) h10

/-- Owned Block 8 proof: writes first `U+FFFD`, copies `iter0` to `c.ab 0 + 48..56`, enters Block 9. -/
private theorem fl_owned_blk8_ok (c : FlOwnedCtx ops plC) {v0 inv0 rest0 : List (BitVec 8)}
    {cap01 : Nat} {bufPtr1 : BitVec 64} {b01 : B}
    (hpart0 : v0 ++ inv0 ++ rest0 = c.bs)
    (hcap01_pos : 0 < cap01) (hcap01_62 : cap01 ≤ 2 ^ 62) (hfit01 : v0.length + 3 ≤ cap01)
    (hstep0 : Pure.fromUtf8LossyBytes c.bs =
      (v0 ++ Pure.utf8ReplacementBytes) ++ Pure.fromUtf8LossyBytes rest0)
    (hstFin_eq : c.stFin = lossyLoopFinalState ops.rawVec ⟨cap01, v0.length + 3, b01⟩ rest0)
    (hcan_loop0 : lossyLoopCanRun ops.rawVec ⟨cap01, v0.length + 3, b01⟩ rest0 c.maxReq) :
    c.initState cap01 bufPtr1 v0 inv0 rest0 b01 ⊢
      c.wpBlk 8 [.int .w64 (BitVec.ofNat 64 v0.length), .int .w64 c.sret,
                 .int .w64 (c.ab 0 + 96#64), .int .w64 bufPtr1] := by
  dsimp only [FlOwnedCtx.initState]
  refine c.elimRv cap01 bufPtr1 v0 hcap01_pos (by sep_perm) fun _ hreq01 hnz01 hal01 hva01 _ => ?_
  dsimp only [FlOwnedCtx.rvRaw, FlOwnedCtx.tables]
  let acc0 := v0 ++ Pure.utf8ReplacementBytes
  have hacc0_len : acc0.length = v0.length + 3 := by simp [acc0, Pure.utf8ReplacementBytes_length]
  have hlen_sum0 : v0.length + inv0.length + rest0.length = c.bs.length := by
    have := congrArg List.length hpart0; simp [List.length_append] at this; omega
  have hrest0_eq : rest0 = c.bs.drop (v0.length + inv0.length) := by
    rw [← hpart0, show v0 ++ inv0 ++ rest0 = (v0 ++ inv0) ++ rest0 by simp [List.append_assoc]]
    exact (List.drop_left' (by simp [List.length_append])).symm
  rw [fl_split_spare3 (bufPtr1 + BitVec.ofNat 64 v0.length) (cap01 - v0.length) (by omega) (by omega)]
  prog_steps_block
  rw [show Val.encodeLE .w16 (.int .w16 49135#16) = [0xef#8, 0xbf#8] by decide,
      show Val.encodeLE .w8 (.int .w8 189#8) = [0xbd#8] by decide,
      ProofLib.Core.V5.bv64_add_ofNat bufPtr1 v0.length 3,
      show cap01 - v0.length - 3 = cap01 - (v0.length + 3) by omega,
      show BitVec.ofNat 64 v0.length + 3#64 = BitVec.ofNat 64 acc0.length by
        rw [hacc0_len, ← BitVec.ofNat_add],
      fl_ptsTo_encodeLE_w64, fl_ptsTo_encodeLE_w64, fl_ptsTo_encodeLE_w64]
  refine Entails.trans (by dsimp only [FlOwnedCtx.rvRepRaw]; sep_perm : _ ⊢
    c.rvRepRaw cap01 bufPtr1 v0 ∗
    (ptsToU64 (c.ab 0 + 8#64) .full (c.src + BitVec.ofNat 64 (v0.length + inv0.length)) ∗
     ptsToU64 (c.ab 0 + 16#64) .full (BitVec.ofNat 64 rest0.length) ∗
     c.chunkOut c.src (BitVec.ofNat 64 v0.length) (c.src + BitVec.ofNat 64 v0.length) (BitVec.ofNat 64 inv0.length)) ∗ _) ?_
  refine Entails.trans (sepConj_mono (c.rvWriteRep hcap01_pos hfit01 hreq01 hnz01 hal01 hva01)
    (sepConj_mono (c.reclaimInit _ _ _ _ _ _) (Entails.refl _))) ?_
  rw [hrest0_eq]
  have h9 := fl_owned_blk9_loop c rest0.length (v0.length + inv0.length) acc0 cap01 bufPtr1 b01
    (by rw [← hrest0_eq]) (by omega) hcap01_pos hcap01_62
    (by rw [← hrest0_eq]; exact hstep0.symm)
    (by rw [← hrest0_eq, hacc0_len]; exact hstFin_eq)
    (by rw [← hrest0_eq, hacc0_len]; exact hcan_loop0)
  dsimp only [FlOwnedCtx.loopState, FlOwnedCtx.iterSlots, FlOwnedCtx.tables] at h9
  exact Entails.trans (by sep_perm) h9

/-- Owned Block 7 proof: stores `len := v0.length`, optional Block 24 grow → `fl_owned_blk8_ok`. -/
private theorem fl_owned_blk7_ok (c : FlOwnedCtx ops plC) {v0 inv0 rest0 : List (BitVec 8)}
    {bufPtr0 : BitVec 64} {b0 : B}
    (hpart0 : v0 ++ inv0 ++ rest0 = c.bs) (hbs_pos : 0 < c.bs.length) (hbs_62 : c.bs.length ≤ 2 ^ 62)
    (hres0_ok : lossyReserveOk ops.rawVec b0 c.bs.length v0.length 3 c.maxReq)
    (hstep0 : Pure.fromUtf8LossyBytes c.bs = (v0 ++ Pure.utf8ReplacementBytes) ++ Pure.fromUtf8LossyBytes rest0)
    (hstFin_eq : c.stFin = lossyLoopFinalState ops.rawVec (c.initLoopSt b0 v0.length) rest0)
    (hcan_loop0 : lossyLoopCanRun ops.rawVec (c.initLoopSt b0 v0.length) rest0 c.maxReq) :
    (ptsToUninit (c.ab 0) 8 ∗ ptsToU64 (c.ab 0 + 8#64) .full (c.src + BitVec.ofNat 64 (v0.length + inv0.length)) ∗
     ptsToU64 (c.ab 0 + 16#64) .full (BitVec.ofNat 64 rest0.length) ∗
     c.rv c.bs.length bufPtr0 v0 ∗ ptsToU64 (c.ab 0 + 40#64) .full 0#64 ∗
     ptsToUninit (c.ab 0 + 48#64) 8 ∗ ptsToUninit (c.ab 0 + 56#64) 8 ∗
     c.chunkOut c.src (BitVec.ofNat 64 v0.length) (c.src + BitVec.ofNat 64 v0.length) (BitVec.ofNat 64 inv0.length) ∗
     ptsToUninit c.sret 24 ∗ ptsTo c.src c.dqSrc c.bs ∗ c.tables ∗ ops.rawVec.Heap b0) ⊢
      c.wpBlk 7 [.int .w64 0#64, .int .w64 c.sret, .int .w64 (BitVec.ofNat 64 c.bs.length),
                 .int .w64 (c.ab 0 + 96#64), .int .w64 (BitVec.ofNat 64 v0.length), .int .w64 bufPtr0] := by
  dsimp only [FlOwnedCtx.tables]
  dsimp only [FlOwnedCtx.initLoopSt] at hstFin_eq hcan_loop0
  have hlen_sum0 : v0.length + inv0.length + rest0.length = c.bs.length := by
    have := congrArg List.length hpart0; simp [List.length_append] at this; omega
  prog_steps_block; rw [fl_ptsTo_encodeLE_w64]
  refine fl_rawVec_reserve_step hbs_pos hbs_62 (by omega : v0.length ≤ c.bs.length)
    (by rw [ProofLib.Core.V5.bv64_sub_ofNat (by omega : v0.length ≤ c.bs.length), fl_bv64_ule2 (by omega)])
    hres0_ok ?_ ?_
  · intro cap01 b01 hcap_g hcap_l hb_g hb_l hreq01 hpos01 h62_01 hfit01 hcg01
    prog_steps_block
    have hto : (BitVec.ofNat 64 v0.length).toNat + (3#64 : BitVec 64).toNat = v0.length + 3 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    have hResPure := fl_res_pure ops (selfPtr := c.ab 0 + 24#64) hto hcap_g hreq01 h62_01 hcg01
    prog_ext_call! (flExt_reserve ops plC (c.ab 0 + 24#64) bufPtr0 c.bs.length v0 b0 c.maxReq) => _
    rw [hto, ← hcap_g, ← hb_g, sepExists_sepConj_left]; refine sepExists_elim fun bufPtr1 => ?_
    refine c.elimRv cap01 bufPtr1 v0 hpos01 (by sep_perm) fun hv0_le hreq1 hnz1 hal1 hva1 hbnd1 => ?_
    dsimp only [FlOwnedCtx.rvRaw]
    prog_pure; prog_load; prog_pure_n 4; prog_load; prog_term
    refine Entails.trans (by dsimp only [FlOwnedCtx.rvRaw]; sep_perm : _ ⊢ c.rvRaw cap01 bufPtr1 v0 ∗ _)
      (Entails.trans (sepConj_mono_left _ (c.packRv hpos01 hv0_le hreq1 hnz1 hal1 hva1 hbnd1)) ?_)
    have h8 := fl_owned_blk8_ok c (bufPtr1 := bufPtr1) hpart0 hpos01 h62_01 hfit01 hstep0
      (by rwa [← hcap_l, ← hb_l] at hstFin_eq) (by rwa [← hcap_l, ← hb_l] at hcan_loop0)
    dsimp only [FlOwnedCtx.initState, FlOwnedCtx.tables] at h8; exact Entails.trans (by sep_perm) h8
  · intro cap01 b01 hcap_e hcap_l hb_e hb_l hpos01 h62_01 hfit01
    subst hcap_e; subst hb_e
    have h8 := fl_owned_blk8_ok c (bufPtr1 := bufPtr0) hpart0 hpos01 h62_01 hfit01 hstep0
      (by rwa [← hcap_l, ← hb_l] at hstFin_eq) (by rwa [← hcap_l, ← hb_l] at hcan_loop0)
    dsimp only [FlOwnedCtx.initState, FlOwnedCtx.tables] at h8; exact Entails.trans (by sep_perm) h8

/-- Owned Block 4 proof: stores initial `(cap, ptr, 0)`, optional Block 6 `memcpy` of `v0` → Block 7. -/
private theorem fl_owned_blk4_ok (c : FlOwnedCtx ops plC) {v0 inv0 rest0 : List (BitVec 8)}
    {bufPtr0 : BitVec 64} {b0 : B}
    (hpart0 : v0 ++ inv0 ++ rest0 = c.bs) (hbs_pos : 0 < c.bs.length) (hbs_62 : c.bs.length ≤ 2 ^ 62)
    (hbs_req : c.bs.length ≤ c.maxReq) (hbp0_nz : bufPtr0 ≠ 0#64) (hbp0_al : bufPtr0.toNat % 16 = 0)
    (hbp0_va : bufPtr0.toNat + c.bs.length ≤ USER_VA_LIMIT) (hbp0_64 : bufPtr0.toNat + c.bs.length ≤ 2 ^ 64)
    (hres0_ok : lossyReserveOk ops.rawVec b0 c.bs.length v0.length 3 c.maxReq)
    (hstep0 : Pure.fromUtf8LossyBytes c.bs = (v0 ++ Pure.utf8ReplacementBytes) ++ Pure.fromUtf8LossyBytes rest0)
    (hstFin_eq : c.stFin = lossyLoopFinalState ops.rawVec (c.initLoopSt b0 v0.length) rest0)
    (hcan_loop0 : lossyLoopCanRun ops.rawVec (c.initLoopSt b0 v0.length) rest0 c.maxReq) :
    (ptsToUninit (c.ab 0) 8 ∗ ptsToU64 (c.ab 0 + 8#64) .full (c.src + BitVec.ofNat 64 (v0.length + inv0.length)) ∗
     ptsToU64 (c.ab 0 + 16#64) .full (BitVec.ofNat 64 rest0.length) ∗
     ptsToUninit (c.ab 0 + 24#64) 8 ∗ ptsToUninit (c.ab 0 + 32#64) 8 ∗ ptsToUninit (c.ab 0 + 40#64) 8 ∗
     ptsToUninit (c.ab 0 + 48#64) 8 ∗ ptsToUninit (c.ab 0 + 56#64) 8 ∗
     c.chunkOut c.src (BitVec.ofNat 64 v0.length) (c.src + BitVec.ofNat 64 v0.length) (BitVec.ofNat 64 inv0.length) ∗
     ptsToUninit bufPtr0 c.bs.length ∗ ops.rawVec.Block bufPtr0 c.bs.length ∗
     ptsToUninit c.sret 24 ∗ ptsTo c.src c.dqSrc c.bs ∗ c.tables ∗ ops.rawVec.Heap b0) ⊢
      c.wpBlk 4 [.int .w64 bufPtr0, .int .w64 c.sret, .int .w64 c.src,
                 .int .w64 (BitVec.ofNat 64 c.bs.length), .int .w64 (c.ab 0 + 96#64),
                 .int .w64 (BitVec.ofNat 64 v0.length)] := by
  dsimp only [FlOwnedCtx.chunkOut, FlOwnedCtx.tables]
  obtain ⟨_, _, _, _, hsrc_bnd, hlen_lt, _, _, _, _, _, _, _, _⟩ := c.hOk
  have hlen_sum0 : v0.length + inv0.length + rest0.length = c.bs.length := by
    have := congrArg List.length hpart0; simp [List.length_append] at this; omega
  prog_steps_block
  rw [fl_bv64_ult (by omega : c.bs.length < 2 ^ 64) (by omega : v0.length < 2 ^ 64),
      decide_eq_false (by omega : ¬c.bs.length < v0.length)]
  simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
  rw [fl_bv64_eq_zero (by omega : v0.length < 2 ^ 64)]
  have hpack0 := c.packRv (cap := c.bs.length) (bufPtr := bufPtr0) (acc := v0)
    hbs_pos (by omega) hbs_req hbp0_nz hbp0_al hbp0_va hbp0_64
  have h7 := fl_owned_blk7_ok c (bufPtr0 := bufPtr0) (b0 := b0)
    hpart0 hbs_pos hbs_62 hres0_ok hstep0 hstFin_eq hcan_loop0
  dsimp only [FlOwnedCtx.chunkOut, FlOwnedCtx.tables] at h7
  by_cases hv0_z : v0.length = 0
  · have hv0_nil : v0 = [] := List.eq_nil_of_length_eq_zero hv0_z
    simp only [hv0_z, decide_true, ↓reduceIte]; rw [hv0_nil] at hpack0 h7
    simp only [FlOwnedCtx.rvRaw, List.length_nil, Nat.sub_zero, BitVec.add_zero, ptsTo_nil] at hpack0
    rw [fl_ptsTo_encodeLE_w64, fl_ptsTo_encodeLE_w64, fl_ptsTo_encodeLE_w64]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (c.ab 0 + 24#64) .full (BitVec.ofNat 64 c.bs.length) ∗ ptsToU64 (c.ab 0 + 32#64) .full bufPtr0 ∗
       emp ∗ ptsToUninit bufPtr0 c.bs.length ∗ ops.rawVec.Block bufPtr0 c.bs.length) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hpack0) ?_
    simp only [List.length_nil, Nat.zero_add, BitVec.add_zero] at h7 ⊢; exact Entails.trans (by sep_perm) h7
  · simp only [decide_eq_false hv0_z, Bool.false_eq_true, ↓reduceIte]
    have hbs_sp := fl_ptsTo_split_prefix (p := c.src) (dq := c.dqSrc) hpart0 (by omega)
    have hbp_sp : ptsToUninit bufPtr0 c.bs.length =
        (ptsToUninit bufPtr0 v0.length ∗ ptsToUninit (bufPtr0 + BitVec.ofNat 64 v0.length) (c.bs.length - v0.length)) := by
      conv => lhs; rw [show c.bs.length = v0.length + (c.bs.length - v0.length) by omega]
      exact ptsToUninit_split _ _ _ (by omega)
    have hvl : (BitVec.ofNat 64 v0.length).toNat = v0.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hbs_sp, hbp_sp]; prog_steps_block
    rw [show ptsToUninit bufPtr0 v0.length = ptsToUninit bufPtr0 (BitVec.ofNat 64 v0.length).toNat by rw [hvl]]
    have hMcPure : v0.length = (BitVec.ofNat 64 v0.length).toNat ∧
        bufPtr0.toNat + (BitVec.ofNat 64 v0.length).toNat ≤ 2 ^ 64 ∧
        c.src.toNat + (BitVec.ofNat 64 v0.length).toNat ≤ 2 ^ 64 := by rw [hvl]; exact ⟨rfl, by omega, by omega⟩
    prog_ext_call! (flExt_memcpy ops plC c.dqSrc v0) => _
    prog_pure_n 2; prog_term; prog_term
    rw [fl_ptsTo_encodeLE_w64, fl_ptsTo_encodeLE_w64, fl_ptsTo_encodeLE_w64]
    refine Entails.trans (by dsimp only [FlOwnedCtx.rvRaw]; sep_perm : _ ⊢
      c.rvRaw c.bs.length bufPtr0 v0 ∗
      (ptsTo c.src c.dqSrc v0 ∗ ptsTo (c.src + BitVec.ofNat 64 v0.length) c.dqSrc (inv0 ++ rest0)) ∗ _) ?_
    rw [← hbs_sp]; exact Entails.trans (sepConj_mono_left _ hpack0) (Entails.trans (by sep_perm) h7)

end OwnedCtx

private theorem fl_owned_core_canon_ok {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (ops : FromUtf8LossyOps B onExit pl t) (hops_ctx : ctx ⊢ ops.rawVec.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded fromUtf8LossyCanonAtom (flCanonPlacement pl atom.id t))
    (hven : ctx ⊢ AtomVeneersLoaded fromUtf8LossyCanonAtom (flCanonPlacement pl atom.id t))
    (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8)) (b : B) (maxReq : Nat)
    (hnot_utf8 : Pure.isUtf8 bs = false) (hlen_lt : bs.length < 2 ^ 63)
    (htab_bnd : ops.tabAddr.toNat + 256 ≤ 2 ^ 64) (hzero_bnd : ops.zeroAddr.toNat + 1 ≤ 2 ^ 64)
    (hcan : fromUtf8LossyCanRun ops.rawVec b bs maxReq) :
    AbiCallOk onExit ((flCanonPlacement pl atom.id t).atomAddr fromUtf8LossyCanonAtom.id) ctx
      { stackNeed := 176 + Nat.max ops.rawVec.allocStackNeed ops.reserveStackNeed
        pre := fun rb =>
          ⌜rb.x8 = sretPtr ∧ rb.x0 = srcPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
            sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
            srcPtr ≠ 0#64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
          ptsToUninit sretPtr 24 ∗ ptsTo srcPtr dqSrc bs ∗
          ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗
          ptsTo ops.zeroAddr ops.dqZero [0#8] ∗ ops.rawVec.Heap b
        post := fun _ _ =>
          let st := fromUtf8LossyFinalState ops.rawVec b bs
          ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗
          ptsTo ops.zeroAddr ops.dqZero [0#8] ∗ ptsTo srcPtr dqSrc bs ∗
          (∃ₛ bufPtr : BitVec 64,
            RustCowStrAt ops.rawVec.Block sretPtr true st.cap bufPtr
              (Pure.fromUtf8LossyBytes bs) dqSrc maxReq) ∗
          ops.rawVec.Heap st.budget } .sysv := by
  let plC := flCanonPlacement pl atom.id t
  let ext := flOwnedExt ops plC
  let stackOf := flOwnedStackOf ops
  have hLinked : Arm64ProgLinked onExit ctx flProg ext stackOf .sysv :=
    fl_progLinked (maxCallee := Nat.max ops.rawVec.allocStackNeed ops.reserveStackNeed)
      hcode hven rfl rfl rfl (fun d hd => by
        simp only [fromUtf8Lossy_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp only [stackOf, flOwnedStackOf] <;>
          first | exact Nat.zero_le _ | exact Nat.le_max_left _ _ | exact Nat.le_max_right _ _)
      (fl_owned_extSound ops hops_ctx)
  let stFin := fromUtf8LossyFinalState ops.rawVec b bs
  refine abiCallOk_of_wpProgCall_sret (sym := 5) (ccId := 0) (nArgs := 2) (tp := 0#64)
    hLinked fl_cc0_lookup (Nat.le_refl _)
    (fun sp xs => match xs with
      | [x0, x1] =>
        ⌜sp = sretPtr ∧ x0 = srcPtr ∧ x1 = BitVec.ofNat 64 bs.length ∧
          sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
          srcPtr ≠ 0#64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToUninit sretPtr 24 ∗ ptsTo srcPtr dqSrc bs ∗
        ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗
        ptsTo ops.zeroAddr ops.dqZero [0#8] ∗ ops.rawVec.Heap b
      | _ => ⌜False⌝)
    (fun _ _ =>
      ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗ ptsTo ops.zeroAddr ops.dqZero [0#8] ∗
      ptsTo srcPtr dqSrc bs ∗
      (∃ₛ bufPtr : BitVec 64,
        RustCowStrAt ops.rawVec.Block sretPtr true stFin.cap bufPtr
          (Pure.fromUtf8LossyBytes bs) dqSrc maxReq) ∗
      ops.rawVec.Heap stFin.budget)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun sret xs hLen => by
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hLen
      refine Entails.trans (sepConj_elim_right ctx _) ?_
      refine pure_sepConj_elim_left fun ⟨hsret_eq, hx0_eq, hx1_eq, hsret_nz, hsret_al, hsret_bnd, hsrc_nz, hsrc_bnd⟩ => ?_
      subst hsret_eq; subst hx0_eq; subst hx1_eq
      have hbs_ne : bs ≠ [] := fun h => by subst h; simp [Pure.isUtf8] at hnot_utf8
      cases hnext0 : Pure.utf8ChunkNext bs with
      | none => exact absurd (Pure.utf8ChunkNext_eq_none_iff.mp hnext0) hbs_ne
      | some triple0 =>
      rcases triple0 with ⟨v0, inv0, rest0⟩
      have hinv0_ne : inv0 ≠ [] := fun h => by
        have := (Pure.utf8ChunkNext_invalid_nil_iff hnext0).mp h; rw [this] at hnot_utf8; cases hnot_utf8
      have hpart0 := Pure.utf8ChunkNext_concat hnext0
      have hlen_sum0 : v0.length + inv0.length + rest0.length = bs.length := by
        have := congrArg List.length hpart0; simp [List.length_append] at this; omega
      have hinv0_emp : inv0.isEmpty = false := List.isEmpty_eq_false_iff.mpr hinv0_ne
      have hcan0 : bs.length ≤ maxReq ∧ bs.length ≤ 2 ^ 62 ∧ ops.rawVec.CanAlloc b bs.length 1 ∧
          lossyReserveOk ops.rawVec (ops.rawVec.afterAlloc b bs.length) bs.length v0.length 3 maxReq ∧
          lossyLoopCanRun ops.rawVec
            ⟨lossyReserveCap bs.length v0.length 3, v0.length + 3,
             lossyReserveBudget ops.rawVec (ops.rawVec.afterAlloc b bs.length) bs.length v0.length 3⟩
            rest0 maxReq := by simpa [fromUtf8LossyCanRun, hnot_utf8, hnext0] using hcan
      rcases hcan0 with ⟨hbs_req, hbs_62, hcan_alloc, hres0_ok, hcan_loop0⟩
      have hstFin_eq : stFin = lossyLoopFinalState ops.rawVec
          ⟨lossyReserveCap bs.length v0.length 3, v0.length + 3,
           lossyReserveBudget ops.rawVec (ops.rawVec.afterAlloc b bs.length) bs.length v0.length 3⟩ rest0 := by
        simp [stFin, fromUtf8LossyFinalState, hnot_utf8, hnext0]
      have hstep0 : Pure.fromUtf8LossyBytes bs =
          (v0 ++ Pure.utf8ReplacementBytes) ++ Pure.fromUtf8LossyBytes rest0 := by
        simpa [hinv0_emp, List.append_assoc] using Pure.fromUtf8LossyBytes_step hnext0
      have hbs_pos : 0 < bs.length := List.length_pos_iff.mpr hbs_ne
      prog_inline
      intro ab hLay
      refine Entails.trans (by sep_perm : _ ⊢
        midAllocaRes arm64V4Arch.logic fromUtf8Lossy_l2.allocas ab ∗ _) ?_
      rw [fl_midAlloca_eq, sepConj_assoc]
      refine pure_sepConj_elim_left fun hAbBnd => ?_
      obtain ⟨h08, h18_nz, h18_al, h18_bnd, h30, h40⟩ := fl_ab0_bounds hLay hAbBnd
      let c : FlOwnedCtx ops plC :=
        ⟨sret, x0, dqSrc, bs, b, maxReq, ab,
         ⟨hsret_nz, hsret_al, hsret_bnd, hsrc_nz, hsrc_bnd, hlen_lt, htab_bnd, hzero_bnd,
          hAbBnd, h18_nz, h18_al, h18_bnd, h30, h40⟩⟩
      have h16 : (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 := by bv_omega
      prog_alloca_split (ab 0) into [8, 8, 8, 8, 8, 8, 8, 8, 32]
      prog_steps_block; rw [fl_ptsTo_encodeLE_w64, fl_ptsTo_encodeLE_w64, ← h16]
      have hUcPure : bs.length < 2 ^ 63 ∧ x0.toNat + bs.length ≤ 2 ^ 64 ∧
          (ab 0 + 64#64).toNat + 32 ≤ 2 ^ 64 ∧ (ab 0 + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
          ops.tabAddr.toNat + 256 ≤ 2 ^ 64 ∧ ops.zeroAddr.toNat + 1 ≤ 2 ^ 64 :=
        ⟨hlen_lt, hsrc_bnd, h40, h08, htab_bnd, hzero_bnd⟩
      prog_ext_call! (flExt_uc ops plC x0 dqSrc bs) => _
      obtain ⟨h72, h80, h88⟩ := fl_chunkOut_addrs (ab 0)
      simp only [utf8ChunksNextOut, hnext0]; rw [h16, h72, h80, h88]
      prog_pure_n 2; prog_load; prog_pure_n 2; prog_term; prog_term
      rw [beq_eq_false_iff_ne.mpr hsrc_nz]; simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
      rw [fl_bv64_eq_zero (by omega : inv0.length < 2 ^ 64),
          decide_eq_false (by intro hz; exact hinv0_ne (List.eq_nil_of_length_eq_zero hz))]
      simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
      rw [fl_bv64_eq_zero (by omega : bs.length < 2 ^ 64), decide_eq_false (by omega : bs.length ≠ 0)]
      simp only [Bool.false_eq_true, ↓reduceIte]; prog_steps_block
      prog_ext_call! (flExt_noAlloc ops plC) => _; prog_pure_n 4
      have hbl : (BitVec.ofNat 64 bs.length).toNat = bs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hAllocPure : 1 ≤ (BitVec.ofNat 64 bs.length).toNat ∧ (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 62 ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ (BitVec.ofNat 64 bs.length).toNat ∧
          ops.rawVec.CanAlloc b (BitVec.ofNat 64 bs.length).toNat (1#64 : BitVec 64).toNat := by
        rw [hbl, show (1#64 : BitVec 64).toNat = 1 from rfl]; exact ⟨hbs_pos, hbs_62, by decide, hbs_pos, hcan_alloc⟩
      prog_ext_call! (flExt_alloc ops plC b) => bufPtr0
      rw [hbl, sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hbp0_nz, hbp0_al, hbp0_va, hbp0_64⟩ => ?_
      prog_steps_block; rw [beq_eq_false_iff_ne.mpr hbp0_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h4 := fl_owned_blk4_ok c (bufPtr0 := bufPtr0) (b0 := ops.rawVec.afterAlloc b bs.length)
        hpart0 hbs_pos hbs_62 hbs_req hbp0_nz hbp0_al hbp0_va hbp0_64 hres0_ok hstep0 hstFin_eq hcan_loop0
      dsimp only [FlOwnedCtx.chunkOut, FlOwnedCtx.tables] at h4; exact Entails.trans (by sep_perm) h4)

end Owned

/-! ## 6. Fast `Cow::Borrowed` Proofs (`fromUtf8LossyValid_atom_ok` & `fromUtf8LossyAscii_atom_ok`) -/

private theorem fl_borrowed_core_canon_ok {onExit : ProcessOutcome → Prop} {plC : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {sretPtr srcPtr : BitVec 64}
    {dqSrc : Dfrac} {bs : List (BitVec 8)} {maxReq : Nat} {T : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded fromUtf8LossyCanonAtom plC)
    (hven : ctx ⊢ AtomVeneersLoaded fromUtf8LossyCanonAtom plC)
    (hutf8 : Pure.isUtf8 bs = true)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hsrc_nz : srcPtr ≠ 0#64) (hsrc_bnd : srcPtr.toNat + bs.length ≤ 2 ^ 64)
    (hlen_lt : bs.length < 2 ^ 63)
    (hnext_call : ∀ (outPtr iterPtr : BitVec 64),
      outPtr.toNat + 32 ≤ 2 ^ 64 → iterPtr.toNat + 16 ≤ 2 ^ 64 →
      AbiCallOk onExit (plC.symAddr flSymUtf8Chunks) ctx
        { stackNeed := 0
          pre := fun rb =>
            ⌜rb.x8 = outPtr ∧ rb.x0 = iterPtr⌝ ∗
            ptsToUninit outPtr 32 ∗ ptsToU64 iterPtr .full srcPtr ∗
            ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsTo srcPtr dqSrc bs ∗ T
          post := fun _ _ =>
            ptsTo srcPtr dqSrc bs ∗ T ∗ utf8ChunksNextOut outPtr iterPtr srcPtr bs }) :
    AbiCallOk onExit (plC.atomAddr fromUtf8LossyCanonAtom.id) ctx
      { stackNeed := 176
        pre := fun rb =>
          ⌜rb.x8 = sretPtr ∧ rb.x0 = srcPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length⌝ ∗
          ptsToUninit sretPtr 24 ∗ ptsTo srcPtr dqSrc bs ∗ T
        post := fun _ _ =>
          T ∗ RustCowStrAt block sretPtr false 0
            (if bs.isEmpty then 1#64 else srcPtr) bs dqSrc maxReq } := by
  let ucPre : BitVec 64 → List (BitVec 64) → SepProp
    | outPtr, [iterPtr] =>
      ⌜outPtr.toNat + 32 ≤ 2 ^ 64 ∧ iterPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit outPtr 32 ∗
      ptsToU64 iterPtr .full srcPtr ∗ ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo srcPtr dqSrc bs ∗ T
    | _, _ => ⌜False⌝
  let ucPost : BitVec 64 → List (BitVec 64) → SepProp
    | outPtr, [iterPtr] => ptsTo srcPtr dqSrc bs ∗ T ∗ utf8ChunksNextOut outPtr iterPtr srcPtr bs
    | _, _ => ⌜False⌝
  let ext : Arm64EnvCtx :=
    (Arm64EnvCtx.empty (flSymAddr plC) fromUtf8Lossy_ccTable).withCall 0 1 (mkV4SretSpec 1 1 ucPre ucPost)
  let stackOf : SymId → Nat := fun s => if s == 5 then 176 else 0
  have hUcAbi : AbiCallOk onExit (plC.symAddr flSymUtf8Chunks) ctx
      { stackNeed := 0, pre := fun rb => ucPre rb.x8 [rb.x0], post := fun rb _ => ucPost rb.x8 [rb.x0] } .sysv := by
    rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [ucPre, ucPost]
    refine fl_assert_pure fun ⟨ho, hi⟩ => ?_
    exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨rfl, rfl⟩ (by sep_perm)))))
      ((AbiCallOk.def_iff.mp (hnext_call rb.x8 rb.x0 ho hi)) rb cap hsp hcap)
  have hLinked : Arm64ProgLinked onExit ctx flProg ext stackOf .sysv :=
    fl_progLinked (maxCallee := 0) hcode hven rfl rfl rfl (fun d hd => by
      simp only [fromUtf8Lossy_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_refl 0)
      (arm64ExtSound_withCall (arm64ExtSound_empty (flSymAddr plC) fromUtf8Lossy_ccTable stackOf)
        fl_cc1_eq (callConvToCallSig?_aapcs64Sret 1 (stackOf 0) .sysv (by decide))
        (fnSpecAt_of_abiCallOk_sret (Nat.zero_le _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hUcAbi))
  have hvalid : Pure.ValidUtf8 bs := (Pure.validUtf8_iff_isUtf8 bs).mpr hutf8
  refine abiCallOk_of_wpProgCall_sret (sym := 5) (ccId := 0) (nArgs := 2) (tp := 0#64)
    hLinked fl_cc0_lookup (Nat.le_refl _)
    (fun sp xs => match xs with
      | [x0, x1] => ⌜sp = sretPtr ∧ x0 = srcPtr ∧ x1 = BitVec.ofNat 64 bs.length⌝ ∗
          ptsToUninit sretPtr 24 ∗ ptsTo srcPtr dqSrc bs ∗ T
      | _ => ⌜False⌝)
    (fun _ _ => T ∗ RustCowStrAt block sretPtr false 0 (if bs.isEmpty then 1#64 else srcPtr) bs dqSrc maxReq)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
    (fun sret xs hLen => by
      rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hLen
      refine Entails.trans (sepConj_elim_right ctx _) (pure_sepConj_elim_left fun ⟨hsret_eq, hx0_eq, hx1_eq⟩ => ?_)
      subst hsret_eq; subst hx0_eq; subst hx1_eq
      rw [ptsToUninit_split sret 8 16 (by decide), ptsToUninit_split (sret + 8#64) 8 8 (by decide),
          show sret + 8#64 + 8#64 = sret + 16#64 by bv_omega]
      prog_inline; intro ab hLay
      refine Entails.trans (by sep_perm : _ ⊢
        midAllocaRes arm64V4Arch.logic fromUtf8Lossy_l2.allocas ab ∗ _) ?_
      rw [fl_midAlloca_eq, sepConj_assoc]
      refine pure_sepConj_elim_left fun hAbBnd => ?_
      obtain ⟨h08, _, _, _, _, h40⟩ := fl_ab0_bounds hLay hAbBnd
      prog_alloca_split (ab 0) into [8, 8, 8, 16, 8, 16, 32]
      prog_steps_block
      have h16 : (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 := by bv_omega
      rw [fl_ptsTo_encodeLE_w64, fl_ptsTo_encodeLE_w64, ← h16]
      have hUcPure : (ab 0 + 64#64).toNat + 32 ≤ 2 ^ 64 ∧ (ab 0 + 8#64).toNat + 16 ≤ 2 ^ 64 := ⟨h40, h08⟩
      prog_ext_call! => _
      cases hbs : bs with
      | nil =>
        simp only [List.length_nil, List.isEmpty_nil, ↓reduceIte, utf8ChunksNextOut,
          Pure.utf8ChunkNext]; rw [h16]
        prog_pure_n 2; prog_load; prog_pure_n 2; prog_term; prog_term
        prog_steps_block; prog_steps_block; prog_steps_block
        rw [show ab 0 + 64#64 + 8#64 = ab 0 + 72#64 by bv_omega,
            fl_ptsTo_encodeLE_w64, fl_ptsTo_encodeLE_w64, fl_ptsTo_encodeLE_w64]
        dsimp only [flMidFn, matchGprList, RustCowStrAt, List.length_nil]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans (pure_sepConj_intro_left hAbBnd (pure_sepConj_intro_left
          (⟨⟨[], rfl⟩, hsret_nz, hsret_al, hsret_bnd, by decide, by decide, by decide⟩ :
            Pure.ValidUtf8 [] ∧ sret ≠ 0#64 ∧ sret.toNat % 8 = 0 ∧ sret.toNat + 24 ≤ 2 ^ 64 ∧
            (1#64 : BitVec 64) ≠ 0#64 ∧ (1#64 : BitVec 64).toNat + 0 ≤ 2 ^ 64 ∧ 0 < 2 ^ 63)
          (Entails.refl _))) ?_
        prog_reclaim
        refine Entails.trans (by sep_perm : _ ⊢ ptsTo x0 dqSrc [] ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _
          (show ptsTo x0 dqSrc [] ⊢ ptsTo 1#64 dqSrc [] by rw [ptsTo_nil, ptsTo_nil]; exact Entails.refl _)) ?_
        dsimp only [ptsToU64]; sep_perm
      | cons b0 r0 =>
        have hnext : Pure.utf8ChunkNext (b0 :: r0) = some (b0 :: r0, [], []) :=
          Pure.utf8ChunkNext_of_isUtf8 (List.cons_ne_nil _ _) (hbs ▸ hutf8)
        obtain ⟨h72, h80, h88⟩ := fl_chunkOut_addrs (ab 0)
        simp only [utf8ChunksNextOut, hnext, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.length_nil]; rw [h16, h72, h80, h88]
        prog_pure_n 2; prog_load; prog_pure_n 2; prog_term; prog_term
        rw [beq_eq_false_iff_ne.mpr hsrc_nz]; simp only [Bool.false_eq_true, ↓reduceIte]
        prog_steps_block; prog_steps_block; prog_steps_block
        rw [fl_ptsTo_encodeLE_w64, fl_ptsTo_encodeLE_w64, fl_ptsTo_encodeLE_w64]
        dsimp only [flMidFn, matchGprList, RustCowStrAt]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Entails.trans (pure_sepConj_intro_left hAbBnd (pure_sepConj_intro_left
          (⟨hbs ▸ hvalid, hsret_nz, hsret_al, hsret_bnd, hsrc_nz, hbs ▸ hsrc_bnd, hbs ▸ hlen_lt⟩ :
            Pure.ValidUtf8 (b0 :: r0) ∧ sret ≠ 0#64 ∧ sret.toNat % 8 = 0 ∧ sret.toNat + 24 ≤ 2 ^ 64 ∧
            x0 ≠ 0#64 ∧ x0.toNat + (b0 :: r0).length ≤ 2 ^ 64 ∧ (b0 :: r0).length < 2 ^ 63)
          (Entails.refl _))) ?_
        prog_reclaim
        dsimp only [ptsToU64]; sep_perm)

/-- Zero-allocation `Cow::Borrowed` verification of `String::from_utf8_lossy` on valid UTF-8. -/
theorem fromUtf8LossyValid_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {t : FromUtf8LossyTargets} {atom : CodeAtom}
    (hok : FromUtf8LossyAtomOk t atom) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none) (block : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr tabAddr zeroAddr : BitVec 64) (dqSrc dqTab dqZero : Dfrac) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hnext : ∀ (outPtr iterPtr : BitVec 64), AbiCallOk onExit (pl.resolveTarget t.utf8ChunksNext 0) ctx
      (utf8ChunksNextSpec outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (fromUtf8LossyValidSpec block sretPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs maxReq) := by
  obtain ⟨hbase_eq, hsym_eq⟩ := fl_canon_addrs pl atom.id t
  rw [hbase_eq, AbiCallOk.def_iff]; intro rb0 stackAvail hsp hst; dsimp only [fromUtf8LossyValidSpec]
  refine fl_assert_pure fun ⟨hx8, hx0, hx1, hutf8, hsnz, hsal, hsb, hnz, hbnd, hlt, htb, hzb⟩ => ?_
  have hcore := fl_borrowed_core_canon_ok (block := block) (sretPtr := sretPtr) (srcPtr := srcPtr)
    (dqSrc := dqSrc) (bs := bs) (maxReq := maxReq)
    (T := ptsTo tabAddr dqTab Pure.utf8WidthTabBytes ∗ ptsTo zeroAddr dqZero [0#8])
    (by rw [← fl_canon_loaded_eq pl t atom hok hven]; exact hcode)
    (fl_canon_veneers pl atom.id t ctx) hutf8 hsnz hsal hsb hnz hbnd hlt (fun outPtr iterPtr ho hi => by
      rw [hsym_eq]
      refine AbiCallOk.conseq (Nat.le_refl 0) (fun rb => by
        dsimp only [utf8ChunksNextSpec]
        exact pure_sepConj_elim_left fun ⟨h8, h0⟩ =>
          pure_sepConj_intro_left ⟨h8, h0, hlt, hbnd, ho, hi, htb, hzb⟩ (by sep_perm))
        (fun _ _ => by dsimp only [utf8ChunksNextSpec]; sep_perm) (hnext outPtr iterPtr))
  refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (by dsimp only []; exact pure_sepConj_intro_left ⟨hx8, hx0, hx1⟩ (by sep_perm)))))
    (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => by dsimp only []; sep_frame))
    ((AbiCallOk.def_iff.mp hcore) rb0 stackAvail hsp hst)

/-- Zero-allocation, zero-table `Cow::Borrowed` verification of `String::from_utf8_lossy` on pure ASCII. -/
theorem fromUtf8LossyAscii_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {t : FromUtf8LossyTargets} {atom : CodeAtom}
    (hok : FromUtf8LossyAtomOk t atom) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none) (block : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hnext : ∀ (outPtr iterPtr : BitVec 64), AbiCallOk onExit (pl.resolveTarget t.utf8ChunksNext 0) ctx
      (utf8ChunksNextAsciiSpec outPtr iterPtr srcPtr dqSrc bs)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (fromUtf8LossyAsciiSpec block sretPtr srcPtr dqSrc bs maxReq) := by
  obtain ⟨hbase_eq, hsym_eq⟩ := fl_canon_addrs pl atom.id t
  rw [hbase_eq, AbiCallOk.def_iff]; intro rb0 stackAvail hsp hst; dsimp only [fromUtf8LossyAsciiSpec]
  refine fl_assert_pure fun ⟨hx8, hx0, hx1, hascii, hsnz, hsal, hsb, hnz, hbnd, hlt⟩ => ?_
  have hcore := fl_borrowed_core_canon_ok (block := block) (sretPtr := sretPtr) (srcPtr := srcPtr)
    (dqSrc := dqSrc) (bs := bs) (maxReq := maxReq) (T := emp)
    (by rw [← fl_canon_loaded_eq pl t atom hok hven]; exact hcode)
    (fl_canon_veneers pl atom.id t ctx) (fl_isUtf8_of_ascii bs hascii) hsnz hsal hsb hnz hbnd hlt
    (fun outPtr iterPtr ho hi => by
      rw [hsym_eq]
      refine AbiCallOk.conseq (Nat.le_refl 0) (fun rb => by
        dsimp only [utf8ChunksNextAsciiSpec]
        exact pure_sepConj_elim_left fun ⟨h8, h0⟩ =>
          pure_sepConj_intro_left ⟨h8, h0, hascii, hlt, hbnd, ho, hi⟩ (by sep_perm))
        (fun _ _ => by dsimp only [utf8ChunksNextAsciiSpec]; sep_perm) (hnext outPtr iterPtr))
  refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (by dsimp only []; exact pure_sepConj_intro_left ⟨hx8, hx0, hx1⟩ (by sep_perm)))))
    (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => by dsimp only []; sep_frame))
    ((AbiCallOk.def_iff.mp hcore) rb0 stackAvail hsp hst)


/-- Full pool-polymorphic verification of `String::from_utf8_lossy` covering BOTH `Cow::Borrowed`
    (valid UTF-8, zero allocations) and `Cow::Owned` (invalid UTF-8, returning `RustCowStrAt` with
    `Pure.fromUtf8LossyBytes bs` and `Pure.ValidUtf8`). -/
theorem fromUtf8Lossy_atom_ok {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {t : FromUtf8LossyTargets} {atom : CodeAtom}
    (ops : FromUtf8LossyOps B onExit pl t)
    (hok : FromUtf8LossyAtomOk t atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hops_ctx : ctx ⊢ ops.rawVec.Ctx)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (fromUtf8LossySpec ops sretPtr srcPtr dqSrc bs b maxReq) := by
  by_cases hutf8 : Pure.isUtf8 bs = true
  · have hv := fromUtf8LossyValid_atom_ok hok hcode hven ops.rawVec.Block
      sretPtr srcPtr ops.tabAddr ops.zeroAddr dqSrc ops.dqTab ops.dqZero bs maxReq
      (fun outPtr iterPtr =>
        AbiCallOk.mono_ctx hops_ctx (ops.utf8_chunks_next_ok outPtr iterPtr srcPtr dqSrc bs))
    refine AbiCallOk.conseq
      (by dsimp only [fromUtf8LossySpec, fromUtf8LossyValidSpec, AbiSpec.frame]; omega)
      (fun rb => by
        dsimp only [fromUtf8LossySpec, fromUtf8LossyValidSpec, AbiSpec.frame]
        exact pure_sepConj_elim_left fun ⟨h8, h0, h1, hsnz, hsal, hsb, hnz, hbnd, hlt, htb, hzb, _⟩ =>
          Entails.trans (by sep_perm : _ ⊢
            (ptsToUninit sretPtr 24 ∗ ptsTo srcPtr dqSrc bs ∗
             ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗
             ptsTo ops.zeroAddr ops.dqZero [0#8]) ∗ ops.rawVec.Heap b)
            (sepConj_mono_left _ (pure_sepConj_intro_left
              ⟨h8, h0, h1, hutf8, hsnz, hsal, hsb, hnz, hbnd, hlt, htb, hzb⟩ (Entails.refl _))))
      (fun rb _ => by
        dsimp only [fromUtf8LossySpec, fromUtf8LossyValidSpec, AbiSpec.frame]
        simp only [hutf8, ↓reduceIte]; sep_perm)
      (AbiCallOk.frame (R := ops.rawVec.Heap b) hv)
  · have hnot_utf8 : Pure.isUtf8 bs = false := Bool.eq_false_iff.mpr hutf8
    obtain ⟨hbase_eq, _⟩ := fl_canon_addrs pl atom.id t
    rw [hbase_eq, AbiCallOk.def_iff]; intro rb0 stackAvail hsp hst
    dsimp only [fromUtf8LossySpec]
    refine fl_assert_pure fun ⟨hx8, hx0, hx1, hsnz, hsal, hsb, hnz, hbnd, hlt, htb, hzb, hcan⟩ => ?_
    have hcore := fl_owned_core_canon_ok ops hops_ctx
      (by rw [← fl_canon_loaded_eq pl t atom hok hven]; exact hcode)
      (fl_canon_veneers pl atom.id t ctx) sretPtr srcPtr dqSrc bs b maxReq hnot_utf8 hlt htb hzb hcan
    refine Reaches.conseq
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (by dsimp only []; exact pure_sepConj_intro_left ⟨hx8, hx0, hx1, hsnz, hsal, hsb, hnz, hbnd⟩ (by sep_perm)))))
      (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => by simp only [hnot_utf8, Bool.false_eq_true, ↓reduceIte]; sep_frame))
      ((AbiCallOk.def_iff.mp hcore) rb0 stackAvail hsp hst)

end VerifiedLibraries.RustStd
