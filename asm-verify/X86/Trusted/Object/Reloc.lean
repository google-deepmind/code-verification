/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# x86-64 ELF Relocations and Byte-Patch Helpers

Defines static x86-64 ELF relocation classes (`RelocKind`), relocation and symbol records
(`RelocEntry`, `SymCodeInfo`, `SymDataInfo`), little-endian 4-byte / 8-byte encoding and
patching helpers, and range predicates for PC-relative, absolute, GOT, and TLS relocations.
-/

@[expose] public section

namespace X86.Obj

/-! ## Relocation Classes and Symbol Records -/

/-- x86-64 ELF static relocation classes supported by layout-generic objects. -/
inductive RelocKind where
  /-- `R_X86_64_64` (1): 64-bit direct `S + A`. -/
  | abs64
  /-- `R_X86_64_PC32` (2): signed 32-bit PC-relative `S + A - P`. -/
  | pc32
  /-- `R_X86_64_PLT32` (4): signed 32-bit PLT/PC-relative `L + A - P` (`S + A - P` in static link). -/
  | plt32
  /-- `R_X86_64_32` (10): unsigned 32-bit zero-extended `S + A`. -/
  | abs32
  /-- `R_X86_64_32S` (11): signed 32-bit sign-extended `S + A`. -/
  | abs32s
  /-- `R_X86_64_TPOFF32` (23): signed 32-bit thread-pointer offset `S + A`. -/
  | tpoff32
  /-- `R_X86_64_DTPOFF64` (17): 64-bit dynamic thread-pointer offset `S + A`. -/
  | dtpoff64
  /-- `R_X86_64_TLSGD` (19): General Dynamic TLS sequence (relaxed to Local Exec in static links). -/
  | tlsgd
  /-- `R_X86_64_TLSLD` (20): Local Dynamic TLS sequence (relaxed to Local Exec in static links). -/
  | tlsld
  /-- `R_X86_64_DTPOFF32` (21): signed 32-bit dynamic thread-pointer offset (`S + A` in static LE). -/
  | dtpoff32
  /-- `R_X86_64_GOTPCREL` (9): signed 32-bit GOT-entry PC-relative `G + GOT + A - P`. -/
  | gotpcrel
  /-- `R_X86_64_GOTPCRELX` (41): relaxable signed 32-bit GOT-entry PC-relative. -/
  | gotpcrelx
  /-- `R_X86_64_REX_GOTPCRELX` (42): relaxable REX-prefixed signed 32-bit GOT-entry PC-relative. -/
  | rexGotpcrelx
  deriving DecidableEq, Repr, Inhabited, BEq

namespace RelocKind

/-- Standard ELF `R_X86_64_*` numeric relocation type code. -/
def toElfType : RelocKind → Nat
  | .abs64        => 1
  | .pc32         => 2
  | .plt32        => 4
  | .gotpcrel     => 9
  | .abs32        => 10
  | .abs32s       => 11
  | .dtpoff64     => 17
  | .tlsgd        => 19
  | .tlsld        => 20
  | .dtpoff32     => 21
  | .tpoff32      => 23
  | .gotpcrelx    => 41
  | .rexGotpcrelx => 42

/-- Decode a standard ELF `R_X86_64_*` numeric relocation type code. -/
def ofElfType? : Nat → Option RelocKind
  | 1  => some .abs64
  | 2  => some .pc32
  | 4  => some .plt32
  | 9  => some .gotpcrel
  | 10 => some .abs32
  | 11 => some .abs32s
  | 17 => some .dtpoff64
  | 19 => some .tlsgd
  | 20 => some .tlsld
  | 21 => some .dtpoff32
  | 23 => some .tpoff32
  | 41 => some .gotpcrelx
  | 42 => some .rexGotpcrelx
  | _  => none

/-- Width in bytes (`4` or `8`) patched by this relocation. -/
def patchBytes : RelocKind → Nat
  | .abs64 | .dtpoff64 => 8
  | _                  => 4

/-- Whether this relocation addresses a GOT slot via a PC-relative 32-bit displacement. -/
def isGotPcRel : RelocKind → Bool
  | .gotpcrel | .gotpcrelx | .rexGotpcrelx => true
  | _ => false

/-- Whether this relocation is PC-relative (`target - place`) in the object file. -/
def isPcRel : RelocKind → Bool
  | .pc32 | .plt32 | .gotpcrel | .gotpcrelx | .rexGotpcrelx | .tlsgd | .tlsld => true
  | _ => false

/-- Whether this relocation is a thread-local storage (TLS) relocation. -/
def isTls : RelocKind → Bool
  | .tpoff32 | .dtpoff64 | .tlsgd | .tlsld | .dtpoff32 => true
  | _ => false

end RelocKind

/-- One relocation at byte offset `off` within a function or data symbol, targeting `sym + addend`.
    When `localSym = true`, `sym` is resolved exclusively in the defining object's symbol table
    (`STB_LOCAL`). -/
structure RelocEntry where
  off      : Nat
  kind     : RelocKind
  sym      : String
  addend   : Int := 0
  localSym : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Link-independent facts about one function with code relocations. -/
structure SymCodeInfo where
  sym    : String
  code   : List (BitVec 8)
  relocs : List RelocEntry := []
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Link-independent facts about one `.rodata`, `.data`, `.data.rel.ro`, or `.bss` symbol. -/
structure SymDataInfo where
  sym      : String
  align    : Nat := 1
  readOnly : Bool := true
  bytes    : List (BitVec 8) := []
  zeroTail : Nat := 0
  relocs   : List RelocEntry := []
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## Little-Endian Encoding and Pure Patch Functions -/

/-- 4-byte little-endian encoding of a 32-bit word. -/
def leBytes32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

/-- 8-byte little-endian encoding of a 64-bit word. -/
def leBytes64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8,  v.extractLsb' 8 8,  v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

/-- Decode a 32-bit little-endian word from `xs` at byte offset `off` (0-padded). -/
def word32OfBytesLE (xs : List (BitVec 8)) (off : Nat) : BitVec 32 :=
  (xs.getD (off + 3) 0#8) ++ (xs.getD (off + 2) 0#8) ++
  (xs.getD (off + 1) 0#8) ++ (xs.getD off 0#8)

/-- Decode a 64-bit little-endian word from `xs` at byte offset `off` (0-padded). -/
def word64OfBytesLE (xs : List (BitVec 8)) (off : Nat) : BitVec 64 :=
  (word32OfBytesLE xs (off + 4)) ++ (word32OfBytesLE xs off)

/-- Replace `patch.length` bytes of `xs` starting at byte offset `off`.
    If `off + patch.length > xs.length`, returns `xs` unchanged. -/
def patchBytesAt (xs : List (BitVec 8)) (off : Nat) (patch : List (BitVec 8)) : List (BitVec 8) :=
  if off + patch.length ≤ xs.length then
    xs.take off ++ patch ++ xs.drop (off + patch.length)
  else
    xs

/-- Patch a 4-byte little-endian 32-bit value at offset `off` in `xs`. -/
def patchWord32At (xs : List (BitVec 8)) (off : Nat) (v : BitVec 32) : List (BitVec 8) :=
  patchBytesAt xs off (leBytes32 v)

/-- Patch an 8-byte little-endian 64-bit value at offset `off` in `xs`. -/
def patchWord64At (xs : List (BitVec 8)) (off : Nat) (v : BitVec 64) : List (BitVec 8) :=
  patchBytesAt xs off (leBytes64 v)

/-! ## Range Predicates and Relocation Value Computation -/

/-- Signed 32-bit integer range `[-2^31, 2^31)`. -/
def InSigned32Range (v : Int) : Prop :=
  -(2 ^ 31 : Int) ≤ v ∧ v < (2 ^ 31 : Int)

/-- Decidable signed 32-bit integer range check `[-2^31, 2^31)`. -/
def inSigned32Range (v : Int) : Bool :=
  decide (-(2 ^ 31 : Int) ≤ v) && decide (v < (2 ^ 31 : Int))

/-- Unsigned 32-bit integer range `[0, 2^32)`. -/
def InUnsigned32Range (v : Int) : Prop :=
  0 ≤ v ∧ v < (2 ^ 32 : Int)

/-- Decidable unsigned 32-bit integer range check `[0, 2^32)`. -/
def inUnsigned32Range (v : Int) : Bool :=
  decide (0 ≤ v) && decide (v < (2 ^ 32 : Int))

/-- Propositional range condition for relocation `kind` at virtual address `place` targeting
    `target` with signed relocation `addend` (for TLS relocations `tpoff32`/`dtpoff32`/`dtpoff64`/
    `tlsgd`, `target` is the signed TLS offset relative to the thread pointer). -/
def RelocInRange (kind : RelocKind) (place target : BitVec 64) (addend : Int) : Prop :=
  let sPlusA : Int := (target.toNat : Int) + addend
  let pcRelVal : Int := ((target - place).toInt) + addend
  match kind with
  | .abs64 | .dtpoff64 | .tlsld => True
  | .pc32 | .plt32 | .gotpcrel | .gotpcrelx | .rexGotpcrelx => InSigned32Range pcRelVal
  | .abs32 => InUnsigned32Range sPlusA
  | .abs32s | .tpoff32 | .dtpoff32 => InSigned32Range (target.toInt + addend)
  | .tlsgd => InSigned32Range (target.toInt + (addend + 4))

/-- Decidable range check matching `RelocInRange`. -/
def relocInRange (kind : RelocKind) (place target : BitVec 64) (addend : Int) : Bool :=
  let sPlusA : Int := (target.toNat : Int) + addend
  let pcRelVal : Int := ((target - place).toInt) + addend
  match kind with
  | .abs64 | .dtpoff64 | .tlsld => true
  | .pc32 | .plt32 | .gotpcrel | .gotpcrelx | .rexGotpcrelx => inSigned32Range pcRelVal
  | .abs32 => inUnsigned32Range sPlusA
  | .abs32s | .tpoff32 | .dtpoff32 => inSigned32Range (target.toInt + addend)
  | .tlsgd => inSigned32Range (target.toInt + (addend + 4))

/-- Compute the 4-byte little-endian relocation patch for 32-bit x86-64 relocations
    (`pc32`, `plt32`, `abs32`, `abs32s`, `tpoff32`, `dtpoff32`, `tlsgd`, `tlsld`,
    `gotpcrel`, `gotpcrelx`, `rexGotpcrelx`). -/
def relocWord32 (kind : RelocKind) (place target : BitVec 64) (addend : Int) : BitVec 32 :=
  let add64 := BitVec.ofInt 64 addend
  match kind with
  | .pc32 | .plt32 | .gotpcrel | .gotpcrelx | .rexGotpcrelx =>
    (target + add64 - place).setWidth 32
  | .abs32 | .abs32s | .tpoff32 | .dtpoff32 =>
    (target + add64).setWidth 32
  | .tlsgd =>
    (target + BitVec.ofInt 64 (addend + 4)).setWidth 32
  | .tlsld =>
    0#32
  | .abs64 | .dtpoff64 =>
    (target + add64).setWidth 32

/-- Compute the 8-byte little-endian relocation value for 64-bit x86-64 relocations
    (`abs64`, `dtpoff64`). -/
def relocWord64 (target : BitVec 64) (addend : Int) : BitVec 64 :=
  target + BitVec.ofInt 64 addend

/-- Compute the 4-byte or 8-byte little-endian patch bytes for relocation `kind`. -/
def relocPatchBytes (kind : RelocKind) (place target : BitVec 64) (addend : Int) : List (BitVec 8) :=
  match kind with
  | .abs64 | .dtpoff64 => leBytes64 (relocWord64 target addend)
  | _ => leBytes32 (relocWord32 kind place target addend)

/-- Apply relocation `kind` at byte offset `off` inside byte sequence `xs`, given the relocation
    site's virtual address `place`, resolved `target` address (or TLS offset), and `addend`. -/
def applyReloc (xs : List (BitVec 8)) (off : Nat) (kind : RelocKind)
    (place target : BitVec 64) (addend : Int) : List (BitVec 8) :=
  patchBytesAt xs off (relocPatchBytes kind place target addend)

/-! ## Static Local-Exec (LE) TLS Relaxation Encodings (`TLSGD` / `TLSLD`) -/

/-- 16-byte static Local-Exec instruction sequence emitted by `ld.lld` when relaxing a 16-byte
    `R_X86_64_TLSGD` + `__tls_get_addr` call sequence:
    `movq %fs:0x0, %rax; leaq tpoff32(%rax), %rax`. -/
def tlsGdLe16Bytes (tpoff32 : BitVec 32) : List (BitVec 8) :=
  [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
   0x48#8, 0x8d#8, 0x80#8] ++ leBytes32 tpoff32

/-- 12-byte static Local-Exec instruction sequence emitted by `ld.lld` when relaxing a 12-byte
    `R_X86_64_TLSLD` + `call __tls_get_addr@PLT` sequence:
    `data16 data16 data16 movq %fs:0x0, %rax`. -/
def tlsLdLe12Bytes : List (BitVec 8) :=
  [0x66#8, 0x66#8, 0x66#8, 0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]

/-- 13-byte static Local-Exec instruction sequence emitted by `ld.lld` when relaxing a 13-byte
    `R_X86_64_TLSLD` + `call *__tls_get_addr@GOTPCREL(%rip)` (or `addr32 call`) sequence:
    `data16 data16 data16 data16 movq %fs:0x0, %rax`. -/
def tlsLdLe13Bytes : List (BitVec 8) :=
  [0x66#8, 0x66#8, 0x66#8, 0x66#8, 0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8,
   0x00#8]

end X86.Obj
