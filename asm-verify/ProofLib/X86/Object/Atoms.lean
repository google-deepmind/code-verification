/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Object.RelocCore
public import ProofLib.Core.Object.StaticTypesCore
public import X86.Trusted.Object.Reloc
import ProofLib.Core.Object.ElfSliceRelocCore

/-!
# Fine-Grained x86-64 Object-Atom IR & ELF64 Relocation Checkers (`ProofLib.X86.Object.Atoms`)

- **Layer / Role**: Untrusted x86-64 object-linking infrastructure (`ProofLib.X86.Object`,
  instantiating `ProofLib.Object.RelocCore` with zero `Iris` or other-ISA imports).
- **Purpose & Key Exports**:
  1. Re-exports the ISA-agnostic object-atom IR (`AtomId`, `TargetRef`, `DataKind`, `ExportDef`,
     `LinkPlacement`, placement rebinding/masking, and interval-disjointness helpers) under
     `X86.ObjLink`, and instantiates the parameterized carrier types (`RelocSite`, `CodeAtom`,
     `ObjDataAtom`, `ObjUnit`) via `AtomSep.ObjLink.*For X86.Obj.RelocKind`.
  2. Defines `x86RelocArch : AtomSep.ObjLink.RelocArch X86.Obj.RelocKind` via
     `AtomSep.ObjLink.RelocArch.ofFor` (`eMachine := 62`, `codeWordWidth := 1`).
  3. Provides byte-level x86-64 code relocation patching, GOT/TLS-LE linker-relaxation
     checkers, and computable `PT_LOAD` ELF64 slice checkers (`relocWidth`,
     `patchCodeRelocBytes`, `codeAtomRealizesBytes`, `codeAtomRealizesSlice`,
     `checkPhdrSliceCodeAtom`, `dataAtomRealizesBytes`, `dataAtomRealizesSlice`,
     `checkPhdrSliceRODataAtom`, `checkPhdrBssDataAtom`), together with structural and
     realization soundness lemmas delegating directly to `ProofLib.Object.ElfSliceRelocCore`.
-/

public section

set_option autoImplicit false

namespace X86.ObjLink

/-! ## 1. Shared ISA-Agnostic Object-Atom IR, Placement, & ELF64 Re-Exports -/

export AtomSep.ObjLink (
  AtomId TargetRef DataKind ExportDef DataRelocClass
  StaticAtomKind StaticAtomEntry StaticElfConfig
  findStrongExport? bindTargetExports coneLoopTargets coneVisitedTargets
  LinkPlacement rebindPlSym rebindPlAtom1 maskDeadSyms noDeadSymTarget
  rebindPlSym_atomAddr_self rebindPlSym_atomAddr_ne rebindPlSym_symAddr
  rebindPlSym_undefWeak rebindPlSym_gotSlot rebindPlSym_veneerAt_self
  rebindPlSym_veneerAt_ne rebindPlSym_targetBase_sym rebindPlSym_resolveTarget_sym
  rebindPlSym_isUndefWeakTarget
  rebindPlAtom1_atomAddr_caller rebindPlAtom1_atomAddr_callee rebindPlAtom1_atomAddr_ne
  rebindPlAtom1_symAddr rebindPlAtom1_undefWeak rebindPlAtom1_gotSlot
  rebindPlAtom1_veneerAt_caller rebindPlAtom1_veneerAt_ne rebindPlAtom1_isUndefWeakTarget
  maskDeadSyms_atomAddr maskDeadSyms_undefWeak maskDeadSyms_gotSlot maskDeadSyms_veneerAt
  maskDeadSyms_symAddr_of_mem maskDeadSyms_symAddr_of_not_mem
  maskDeadSyms_targetBase_of_noDead maskDeadSyms_resolveTarget_of_noDead
  maskDeadSyms_isUndefWeakTarget
  elf64HeaderOkFor anyProgramHeader phdrEntryMapsFileSlice phdrMapsFileSliceFor
  phdrEntryMapsBssRange
  intervalLe mergeIntervalsRight mergeIntervals mergeAdjacentPairs mergeAllRuns
  sortIntervals sortedIntervalsOk rangesDisjointIn
  inSigned prel32InRangeBV Prel32InRangeCore prel32InRangeBV_iff_core
)

namespace AtomId
export AtomSep.ObjLink.AtomId (mk unit idx)
end AtomId

namespace TargetRef
export AtomSep.ObjLink.TargetRef (atom sym)
end TargetRef

namespace DataKind
export AtomSep.ObjLink.DataKind (rodata dataRelRo writableData bss isReadOnly)
end DataKind

namespace ExportDef
export AtomSep.ObjLink.ExportDef (mk name atom offset weak)
end ExportDef

namespace LinkPlacement
export AtomSep.ObjLink.LinkPlacement (
  mk atomAddr symAddr undefWeak gotSlot veneerAt
  targetBase resolveTarget isUndefWeakTarget codeTargetBase
)
end LinkPlacement

/-! ## 2. x86-64 Parameterized Object-Atom Carriers & `x86RelocArch` -/

instance : LawfulBEq X86.Obj.RelocKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

/-- Single ELF64 `Rela` relocation site inside an x86-64 code or data atom. -/
abbrev RelocSite := AtomSep.ObjLink.RelocSiteFor X86.Obj.RelocKind

/-- Executable x86-64 section atom (`.text.*`). -/
abbrev CodeAtom := AtomSep.ObjLink.CodeAtomFor X86.Obj.RelocKind

/-- Non-executable allocatable x86-64 section atom (`.rodata.*`, `.data.rel.ro.*`, `.data.*`, `.bss.*`). -/
abbrev ObjDataAtom := AtomSep.ObjLink.ObjDataAtomFor X86.Obj.RelocKind

/-- Bundle of extracted x86-64 code atoms, data atoms, and symbol exports. -/
abbrev ObjUnit := AtomSep.ObjLink.ObjUnitFor X86.Obj.RelocKind

/-- x86-64 `RelocArch` descriptor instantiating `ProofLib.Object.RelocCore` (`EM_X86_64 = 62`,
    1-byte variable-length instruction alignment). -/
abbrev x86RelocArch : AtomSep.ObjLink.RelocArch X86.Obj.RelocKind :=
  AtomSep.ObjLink.RelocArch.ofFor
    (eMachine := 62)
    (dataRelocClass := fun
      | .abs64 | .dtpoff64 => .abs64
      | .abs32 | .abs32s | .tpoff32 | .dtpoff32 => .abs32
      | .pc32 | .plt32 => .prel32
      | .gotpcrel | .gotpcrelx | .rexGotpcrelx | .tlsgd | .tlsld => .none)
    (isCallOrJump := fun
      | .pc32 | .plt32 => true
      | _ => false)
    (isGotOrTlsIe := X86.Obj.RelocKind.isGotPcRel)
    (codeWordWidth := 1)

/-- Direct PC-relative call/jump relocations and GOT PC-relative relocations are disjoint on x86-64. -/
theorem x86RelocArch_call_disjoint_got (k : X86.Obj.RelocKind)
    (h : x86RelocArch.isCallOrJump k = true) :
    x86RelocArch.isGotOrTlsIe k = false := by
  cases k <;> simp [X86.Obj.RelocKind.isGotPcRel] at h ⊢

/-- Look up the first relocation in `relocs` at byte offset `off`. -/
abbrev relocSiteAt (relocs : List RelocSite) (off : Nat) : Option RelocSite :=
  AtomSep.ObjLink.relocSiteAtFor x86RelocArch relocs off

/-- Whether no relocation in `rs` targets any symbol name in `dead`. -/
abbrev noDeadSymRelocs (dead : List String) (rs : List RelocSite) : Bool :=
  AtomSep.ObjLink.noDeadSymRelocsFor x86RelocArch dead rs

/-- Whether every relocation in `rels` targets a named symbol (`.sym _ _`). -/
abbrev allSymCallRelocs (rels : List RelocSite) : Bool :=
  AtomSep.ObjLink.allSymCallRelocsFor x86RelocArch rels

/-- Byte width of a supported x86-64 data-section relocation (`8` for `.abs64`, `4` for `.abs32`/`.prel32`). -/
abbrev dataRelocWidth (k : X86.Obj.RelocKind) : Nat :=
  AtomSep.ObjLink.dataRelocWidthFor x86RelocArch k

/-- Computable check whether byte offset `off` lies strictly inside an earlier data relocation in `atom`. -/
abbrev isInsideDataReloc (atom : ObjDataAtom) (off : Nat) : Bool :=
  AtomSep.ObjLink.isInsideDataRelocFor x86RelocArch atom off

/-- Width in bytes (`4` or `8`) patched by x86-64 relocation kind `k`. -/
abbrev relocWidth (k : X86.Obj.RelocKind) : Nat :=
  k.patchBytes

/-- Relocated little-endian bytes (`4` or `8` bytes) for x86-64 code relocation `kind` at `place`
    targeting `target` with signed `addend`. -/
@[expose] def patchCodeRelocBytes (kind : X86.Obj.RelocKind) (place target : BitVec 64)
    (addend : Int) : List (BitVec 8) :=
  X86.Obj.relocPatchBytes kind place target addend

/-- `patchCodeRelocBytes` always produces exactly `relocWidth kind` bytes. -/
theorem patchCodeRelocBytes_length (kind : X86.Obj.RelocKind) (place target : BitVec 64)
    (addend : Int) :
    (patchCodeRelocBytes kind place target addend).length = relocWidth kind := by
  cases kind <;> rfl

/-! ## 3. ELF64 `PT_LOAD` Header, Slice, & Data-Atom Realization Checkers (`EM_X86_64 = 62`) -/

/-- Validate the 64-byte static x86-64 ELF64 `ET_EXEC` header and program-header table length. -/
abbrev elf64HeaderOk (hdrBytes : List (BitVec 8)) (ePhnum : Nat) : Bool :=
  elf64HeaderOkFor 62 hdrBytes ePhnum

/-- Computable ELF64 `PT_LOAD` file-slice mapping check (`O(ePhnum)`) for `EM_X86_64 = 62`. -/
abbrev phdrMapsFileSlice (hdrBytes : List (BitVec 8)) (ePhnum fileOff : Nat) (vaddr : BitVec 64)
    (len wantFlags forbidFlags : Nat) : Bool :=
  phdrMapsFileSliceFor 62 hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags

/-- Structural byte/relocation realization loop for x86-64 `ObjDataAtom`, instantiating
    `AtomSep.ObjLink.dataAtomRealizesBytesFor x86RelocArch`. -/
abbrev dataAtomRealizesBytes (atom : ObjDataAtom) (pl : LinkPlacement) (base : BitVec 64) :
    Nat → Nat → List (BitVec 8) → List (BitVec 8) → Bool :=
  AtomSep.ObjLink.dataAtomRealizesBytesFor x86RelocArch atom pl base

/-- Computable check that `slice` realizes `atom` at `pl.atomAddr atom.id` under `pl`,
    instantiating `AtomSep.ObjLink.dataAtomRealizesSliceFor x86RelocArch`. -/
abbrev dataAtomRealizesSlice (atom : ObjDataAtom) (pl : LinkPlacement)
    (slice : List (BitVec 8)) : Bool :=
  AtomSep.ObjLink.dataAtomRealizesSliceFor x86RelocArch atom pl slice

/-- Combined `PT_LOAD` read-only (`PF_R`, non-`PF_W`) slice + `dataAtomRealizesSlice` witness
    checker, instantiating `AtomSep.ObjLink.checkPhdrSliceRODataAtomFor x86RelocArch`. -/
abbrev checkPhdrSliceRODataAtom (hdrBytes : List (BitVec 8)) (fileOff : Nat) (atom : ObjDataAtom)
    (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  AtomSep.ObjLink.checkPhdrSliceRODataAtomFor x86RelocArch hdrBytes fileOff atom pl slice

/-- `O(ePhnum)` `.bss` zero-tail `PT_LOAD` witness checker (requires no byte slice),
    instantiating `AtomSep.ObjLink.checkPhdrBssDataAtomFor x86RelocArch`. -/
abbrev checkPhdrBssDataAtom (hdrBytes : List (BitVec 8)) (atom : ObjDataAtom)
    (pl : LinkPlacement) : Bool :=
  AtomSep.ObjLink.checkPhdrBssDataAtomFor x86RelocArch hdrBytes atom pl

/-! ## 4. x86-64 GOT & TLS-LE Linker-Relaxation Checkers -/

/-- Linker relaxation performed on a `GOTPCREL` / `GOTPCRELX` / `REX_GOTPCRELX` site. -/
inductive GotRelaxKind where
  /-- `mov sym@GOTPCREL(%rip), %reg` (`8b`) -> `lea sym(%rip), %reg` (`8d`). -/
  | movToLea
  /-- `mov sym@GOTPCREL(%rip), %reg` (`8b`) -> `mov $sym, %reg` (`c7`), with or without REX prefix. -/
  | movToImm32 (hasRex : Bool)
  /-- `call *sym@GOTPCREL(%rip)` (`ff 15 disp32`) -> `addr32 call rel32` (`67 e8 rel32`). -/
  | callAddr32
  /-- `call *sym@GOTPCREL(%rip)` (`ff 15 disp32`) -> `call rel32; nop` (`e8 rel32 90`). -/
  | callNop
  /-- `jmp *sym@GOTPCREL(%rip)` (`ff 25 disp32`) -> `addr32 jmp rel32` (`67 e9 rel32`). -/
  | jmpAddr32
  /-- `jmp *sym@GOTPCREL(%rip)` (`ff 25 disp32`) -> `jmp rel32; nop` (`e9 rel32 90/66`). -/
  | jmpNop
  deriving DecidableEq, Repr, Inhabited, BEq, ReflBEq, LawfulBEq

/-- Expected relaxed REX prefix byte for `MOV r, [rip+disp32]` -> `MOV r, imm32` (`REX.R -> REX.B`). -/
@[expose] def expectedMovImmRex (rexOrig : BitVec 8) : BitVec 8 :=
  (rexOrig &&& 0xfb#8) ||| ((rexOrig >>> 2) &&& 0x01#8)

/-- Detect whether a `GOTPCREL*` site given its opcode/ModRM/REX/tail bytes was relaxed by the
    static linker. -/
@[expose] def detectGotRelaxBytes (opOrig modrmOrig opElf modrmElf tailElf : BitVec 8)
    (rexOrig? rexElf? : Option (BitVec 8)) : Option GotRelaxKind :=
  if opOrig == 0x8b#8 && (modrmOrig &&& 0xc7#8) == 0x05#8 then
    if opElf == 0x8d#8 && modrmElf == modrmOrig then
      some .movToLea
    else if opElf == 0xc7#8 then
      let reg := (modrmOrig >>> 3) &&& 0x07#8
      if modrmElf == (0xc0#8 ||| reg) then
        match rexOrig?, rexElf? with
        | some rexOrig, some rexElf =>
          if (rexOrig &&& 0xf0#8) == 0x40#8 then
            if rexElf == expectedMovImmRex rexOrig then some (.movToImm32 true) else none
          else
            some (.movToImm32 false)
        | _, _ => some (.movToImm32 false)
      else
        none
    else
      none
  else if opOrig == 0xff#8 && modrmOrig == 0x15#8 then
    if opElf == 0x67#8 && modrmElf == 0xe8#8 then
      some .callAddr32
    else if opElf == 0xe8#8 && tailElf == 0x90#8 then
      some .callNop
    else
      none
  else if opOrig == 0xff#8 && modrmOrig == 0x25#8 then
    if opElf == 0x67#8 && modrmElf == 0xe9#8 then
      some .jmpAddr32
    else if opElf == 0xe9#8 && (tailElf == 0x90#8 || tailElf == 0x66#8) then
      some .jmpNop
    else
      none
  else
    none

/-- Detect whether the static linker relaxed a `GOTPCREL*` relocation site at `off` in `orig`
    into `slice`. -/
@[expose] def detectGotRelaxation (orig slice : List (BitVec 8)) (off : Nat)
    (kind : X86.Obj.RelocKind) : Option GotRelaxKind :=
  if !kind.isGotPcRel || off < 2 || off + 4 > orig.length || orig.length != slice.length then
    none
  else
    let rexOrig? := if decide (off ≥ 3) then some (orig.getD (off - 3) 0#8) else none
    let rexElf? := if decide (off ≥ 3) then some (slice.getD (off - 3) 0#8) else none
    detectGotRelaxBytes
      (orig.getD (off - 2) 0#8) (orig.getD (off - 1) 0#8)
      (slice.getD (off - 2) 0#8) (slice.getD (off - 1) 0#8)
      (slice.getD (off + 3) 0#8) rexOrig? rexElf?

/-- Check whether a 4-byte displacement matches a specific `GotRelaxKind` for `(pc, sBase, addend)`. -/
@[expose] def gotRelaxDispOk (rk : GotRelaxKind) (pc sBase : BitVec 64) (addend : Int)
    (dispAtOff dispAtOffM1 : List (BitVec 8)) : Bool :=
  match rk with
  | .movToLea | .callAddr32 | .jmpAddr32 =>
    X86.Obj.relocInRange .pc32 pc sBase addend &&
    dispAtOff == patchCodeRelocBytes .pc32 pc sBase addend
  | .movToImm32 _ =>
    let effAdd := addend + 4
    X86.Obj.relocInRange .abs32s pc sBase effAdd &&
    dispAtOff == patchCodeRelocBytes .abs32s pc sBase effAdd
  | .callNop | .jmpNop =>
    let adjAdd := addend + 1
    X86.Obj.relocInRange .pc32 pc sBase adjAdd &&
    dispAtOffM1 == patchCodeRelocBytes .pc32 pc sBase adjAdd

/-- Pure predicate checking that `slice` realizes a linker-relaxed `GOTPCREL*` relocation site
    at byte offset `off` in `orig` for `(pc, sBase, addend)`. -/
@[expose] def gotRelaxationRealizesSlice (orig slice : List (BitVec 8)) (off : Nat)
    (kind : X86.Obj.RelocKind) (pc sBase : BitVec 64) (addend : Int) : Bool :=
  match detectGotRelaxation orig slice off kind with
  | none => false
  | some rk =>
    gotRelaxDispOk rk pc sBase addend ((slice.drop off).take 4) ((slice.drop (off - 1)).take 4)

/-- Check the 7-byte window `[off - 3, off + 4)` of a `GOTPCREL*` relocation (either relaxed or
    unrelaxed via `pl.gotSlot r.target`). -/
@[expose] def checkGotWindow7 (kind : X86.Obj.RelocKind) (pc sBase gAddr : BitVec 64) (addend : Int)
    (a0 a1 a2 s0 s1 s2 s3 s4 s5 s6 : BitVec 8) : Bool :=
  match detectGotRelaxBytes a1 a2 s1 s2 s6 (some a0) (some s0) with
  | some (.movToImm32 true) =>
    gotRelaxDispOk (.movToImm32 true) pc sBase addend [s3, s4, s5, s6] [s2, s3, s4, s5]
  | some rk =>
    s0 == a0 && gotRelaxDispOk rk pc sBase addend [s3, s4, s5, s6] [s2, s3, s4, s5]
  | none =>
    s0 == a0 && s1 == a1 && s2 == a2 &&
    X86.Obj.relocInRange kind pc gAddr addend &&
    [s3, s4, s5, s6] == patchCodeRelocBytes kind pc gAddr addend

/-- Check the 6-byte window `[off - 2, off + 4)` of a `GOTPCREL*` relocation when `pos = off - 2`
    (no REX byte available inside `[pos, off)`). -/
@[expose] def checkGotWindow6 (kind : X86.Obj.RelocKind) (pc sBase gAddr : BitVec 64) (addend : Int)
    (a1 a2 s1 s2 s3 s4 s5 s6 : BitVec 8) : Bool :=
  match detectGotRelaxBytes a1 a2 s1 s2 s6 none none with
  | some rk =>
    gotRelaxDispOk rk pc sBase addend [s3, s4, s5, s6] [s2, s3, s4, s5]
  | none =>
    s1 == a1 && s2 == a2 &&
    X86.Obj.relocInRange kind pc gAddr addend &&
    [s3, s4, s5, s6] == patchCodeRelocBytes kind pc gAddr addend

/-- Check the 4-byte unrelaxed window `[off, off + 4)` of a `GOTPCREL*` relocation. -/
@[expose] def checkGotWindow4 (kind : X86.Obj.RelocKind) (pc gAddr : BitVec 64) (addend : Int)
    (s3 s4 s5 s6 : BitVec 8) : Bool :=
  X86.Obj.relocInRange kind pc gAddr addend &&
  [s3, s4, s5, s6] == patchCodeRelocBytes kind pc gAddr addend

/-- Linker relaxation performed on a General-Dynamic (`R_X86_64_TLSGD`) or Local-Dynamic
    (`R_X86_64_TLSLD`) TLS sequence paired with a `__tls_get_addr` call in a static link. -/
inductive TlsRelaxKind where
  /-- 16-byte `TLSGD` + `66 66 48 e8` (`call __tls_get_addr@PLT`) -> `mov %fs:0, %rax; lea tpoff32(%rax), %rax`. -/
  | gdToLePlt
  /-- 16-byte `TLSGD` + `66 48 ff 15` (`call *__tls_get_addr@GOTPCREL(%rip)`) -> `mov %fs:0, %rax; lea tpoff32(%rax), %rax`. -/
  | gdToLeGot
  /-- 12-byte `TLSLD` + `e8` (`call __tls_get_addr@PLT`) -> `66 66 66 mov %fs:0, %rax`. -/
  | ldToLe12Plt
  /-- 13-byte `TLSLD` + `ff 15` (`call *__tls_get_addr@GOTPCREL(%rip)`) -> `66 66 66 66 mov %fs:0, %rax`. -/
  | ldToLe13Got
  /-- 13-byte `TLSLD` + `67 e8` (`addr32 call __tls_get_addr@PLT`) -> `66 66 66 66 mov %fs:0, %rax`. -/
  | ldToLe13Addr32
  deriving DecidableEq, Repr, Inhabited, BEq, ReflBEq, LawfulBEq

/-- Whether `r2` is the `__tls_get_addr` call relocation (`PLT32` or `GOTPCREL*`, addend `-4`)
    paired with a preceding `R_X86_64_TLSGD` or `R_X86_64_TLSLD` relocation. -/
@[expose] def isTlsGetAddrCallReloc (r2 : RelocSite) : Bool :=
  if r2.kind == .plt32 || r2.kind.isGotPcRel then
    match r2.target with
    | .sym "__tls_get_addr" _ => decide (r2.addend = -4)
    | _ => false
  else
    false

/-- Detect whether a `R_X86_64_TLSGD` relocation `r1` at `r1.offset` paired with `r2`
    (`__tls_get_addr` at `r1.offset + 8`) matches a 16-byte static Local-Exec relaxation
    spanning `[r1.offset - 4, r1.offset + 12)`. -/
@[expose] def detectTlsGdRelax (orig slice : List (BitVec 8)) (r1 r2 : RelocSite) :
    Option TlsRelaxKind :=
  let off := r1.offset
  if r1.kind != .tlsgd || !isTlsGetAddrCallReloc r2 || r2.offset != off + 8 ||
      off < 4 || off + 12 > orig.length || orig.length != slice.length then
    none
  else if (orig.drop (off - 4)).take 4 != [0x66#8, 0x48#8, 0x8d#8, 0x3d#8] then
    none
  else if (slice.drop (off - 4)).take 12 !=
      [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
       0x48#8, 0x8d#8, 0x80#8] then
    none
  else
    let callOp := (orig.drop (off + 4)).take 4
    if callOp == [0x66#8, 0x66#8, 0x48#8, 0xe8#8] && r2.kind == .plt32 then
      some .gdToLePlt
    else if callOp == [0x66#8, 0x48#8, 0xff#8, 0x15#8] && r2.kind.isGotPcRel then
      some .gdToLeGot
    else
      none

/-- Detect whether a `R_X86_64_TLSLD` relocation `r1` at `r1.offset` paired with `r2`
    (`__tls_get_addr` at `r1.offset + 5` or `r1.offset + 6`) matches a 12-byte or 13-byte static
    Local-Exec relaxation spanning `[r1.offset - 3, r1.offset + 9)` or `[r1.offset - 3, r1.offset + 10)`. -/
@[expose] def detectTlsLdRelax (orig slice : List (BitVec 8)) (r1 r2 : RelocSite) :
    Option TlsRelaxKind :=
  let off := r1.offset
  if r1.kind != .tlsld || !isTlsGetAddrCallReloc r2 ||
      off < 3 || orig.length != slice.length then
    none
  else if (orig.drop (off - 3)).take 3 != [0x48#8, 0x8d#8, 0x3d#8] then
    none
  else if r2.offset == off + 5 && r2.kind == .plt32 &&
      off + 9 ≤ orig.length &&
      orig.getD (off + 4) 0#8 == 0xe8#8 &&
      (slice.drop (off - 3)).take 12 == X86.Obj.tlsLdLe12Bytes then
    some .ldToLe12Plt
  else if r2.offset == off + 6 && off + 10 ≤ orig.length &&
      (slice.drop (off - 3)).take 13 == X86.Obj.tlsLdLe13Bytes then
    let callOp := (orig.drop (off + 4)).take 2
    if callOp == [0xff#8, 0x15#8] && r2.kind.isGotPcRel then
      some .ldToLe13Got
    else if callOp == [0x67#8, 0xe8#8] && r2.kind == .plt32 then
      some .ldToLe13Addr32
    else
      none
  else
    none

/-- Pure predicate checking that `slice` realizes a 16-byte static Local-Exec `R_X86_64_TLSGD`
    relaxation at `(r1, r2)` for thread-pointer-relative target offset `sBase`. -/
@[expose] def tlsGdRelaxRealizesSlice (orig slice : List (BitVec 8)) (r1 r2 : RelocSite)
    (sBase : BitVec 64) : Bool :=
  match detectTlsGdRelax orig slice r1 r2 with
  | none => false
  | some _ =>
    let tpoff := X86.Obj.relocWord32 .tlsgd 0#64 sBase r1.addend
    X86.Obj.relocInRange .tlsgd 0#64 sBase r1.addend &&
    (slice.drop (r1.offset - 4)).take 16 == X86.Obj.tlsGdLe16Bytes tpoff

/-- Pure predicate checking that `slice` realizes a 12-byte or 13-byte static Local-Exec
    `R_X86_64_TLSLD` relaxation at `(r1, r2)`. -/
@[expose] def tlsLdRelaxRealizesSlice (orig slice : List (BitVec 8)) (r1 r2 : RelocSite) : Bool :=
  (detectTlsLdRelax orig slice r1 r2).isSome

/-- Check the 16-byte static Local-Exec `R_X86_64_TLSGD` relaxation window `[off - 4, off + 12)`
    against `aWin = orig.drop (off - 4)` and `sWin = slice.drop (off - 4)`. -/
@[expose] def checkTlsGdWindow16 (r1 r2 : RelocSite) (sBase : BitVec 64)
    (aWin sWin : List (BitVec 8)) : Bool :=
  let callOp := (aWin.drop 8).take 4
  aWin.take 4 == [0x66#8, 0x48#8, 0x8d#8, 0x3d#8] &&
  ((callOp == [0x66#8, 0x66#8, 0x48#8, 0xe8#8] && r2.kind == .plt32) ||
   (callOp == [0x66#8, 0x48#8, 0xff#8, 0x15#8] && r2.kind.isGotPcRel)) &&
  X86.Obj.relocInRange .tlsgd 0#64 sBase r1.addend &&
  sWin.take 16 == X86.Obj.tlsGdLe16Bytes (X86.Obj.relocWord32 .tlsgd 0#64 sBase r1.addend)

/-- Check the 12-byte static Local-Exec `R_X86_64_TLSLD` + `call __tls_get_addr@PLT` window
    `[off - 3, off + 9)` against `aWin = orig.drop (off - 3)` and `sWin = slice.drop (off - 3)`. -/
@[expose] def checkTlsLdWindow12 (aWin sWin : List (BitVec 8)) : Bool :=
  aWin.take 3 == [0x48#8, 0x8d#8, 0x3d#8] &&
  aWin.getD 7 0#8 == 0xe8#8 &&
  sWin.take 12 == X86.Obj.tlsLdLe12Bytes

/-- Check the 13-byte static Local-Exec `R_X86_64_TLSLD` + GOT/`addr32 call` window
    `[off - 3, off + 10)` against `aWin = orig.drop (off - 3)` and `sWin = slice.drop (off - 3)`. -/
@[expose] def checkTlsLdWindow13 (r2 : RelocSite) (aWin sWin : List (BitVec 8)) : Bool :=
  let callOp := (aWin.drop 7).take 2
  aWin.take 3 == [0x48#8, 0x8d#8, 0x3d#8] &&
  ((callOp == [0xff#8, 0x15#8] && r2.kind.isGotPcRel) ||
   (callOp == [0x67#8, 0xe8#8] && r2.kind == .plt32)) &&
  sWin.take 13 == X86.Obj.tlsLdLe13Bytes

/-! ## 5. Relocation Sorting & x86-64 Code-Atom Realization Checkers -/

/-- Whether a relocation list is already sorted in non-decreasing `offset` order. -/
@[expose] def relocsSortedByOffset : List RelocSite → Bool
  | [] => true
  | [_] => true
  | r1 :: r2 :: rest => decide (r1.offset ≤ r2.offset) && relocsSortedByOffset (r2 :: rest)

/-- Inner right-scan merge helper for `mergeRelocs`. -/
@[expose] def mergeRelocsRight (x : RelocSite) (xs : List RelocSite)
    (mergeXs : List RelocSite → List RelocSite) : List RelocSite → List RelocSite
  | [] => x :: xs
  | y :: ys' =>
    if decide (x.offset ≤ y.offset) then x :: mergeXs (y :: ys')
    else y :: mergeRelocsRight x xs mergeXs ys'

/-- Structural merge of two offset-sorted relocation lists. -/
@[expose] def mergeRelocs : List RelocSite → List RelocSite → List RelocSite
  | [], ys => ys
  | x :: xs, ys => mergeRelocsRight x xs (mergeRelocs xs) ys

/-- Merge adjacent sorted relocation runs. -/
@[expose] def mergeAdjacentRelocRuns : List (List RelocSite) → List (List RelocSite)
  | [] => []
  | [r] => [r]
  | r1 :: r2 :: rest => mergeRelocs r1 r2 :: mergeAdjacentRelocRuns rest

/-- Repeatedly merge relocation runs until at most one sorted list remains. -/
@[expose] def mergeAllRelocRuns : Nat → List (List RelocSite) → List RelocSite
  | _, [] => []
  | _, [r] => r
  | 0, runs => runs.flatten
  | fuel + 1, runs => mergeAllRelocRuns fuel (mergeAdjacentRelocRuns runs)

/-- Sort relocations by ascending `offset`, returning `rs` unchanged in `O(k)` if already sorted. -/
@[expose] def sortRelocsByOffset (rs : List RelocSite) : List RelocSite :=
  if relocsSortedByOffset rs then rs
  else mergeAllRelocRuns rs.length (rs.map (fun r => [r]))

/-- Match `gap` verbatim bytes at the head of `atomRest` and `sliceRest`, returning the remaining
    suffixes after `gap` bytes (or `none` on mismatch/short list). -/
@[expose] def matchVerbatimGap : Nat → List (BitVec 8) → List (BitVec 8) →
    Option (List (BitVec 8) × List (BitVec 8))
  | 0, a, s => some (a, s)
  | n + 1, a0 :: as, s0 :: ss =>
    if a0 == s0 then matchVerbatimGap n as ss else none
  | _ + 1, _, _ => none

/-- Monotonic cursor loop checking every relocation (and every intervening unrelocated byte)
    of an x86-64 `CodeAtom` against `slice`. -/
@[expose] def codeAtomRealizesBytes (pl : LinkPlacement) (base : BitVec 64) :
    Nat → List (BitVec 8) → List (BitVec 8) → List RelocSite → Bool
  | _, atomRest, sliceRest, [] => atomRest == sliceRest
  | pos, atomRest, sliceRest, r :: rs =>
    let off := r.offset
    let pc := base + BitVec.ofNat 64 off
    let sBase := pl.codeTargetBase r.target
    if r.kind.isGotPcRel then
      if decide (off ≥ 3 ∧ pos ≤ off - 3) then
        match matchVerbatimGap ((off - 3) - pos) atomRest sliceRest with
        | some (a0 :: a1 :: a2 :: _ :: _ :: _ :: _ :: aNext,
                s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: sNext) =>
          checkGotWindow7 r.kind pc sBase (pl.gotSlot r.target) r.addend
            a0 a1 a2 s0 s1 s2 s3 s4 s5 s6 &&
          codeAtomRealizesBytes pl base (off + 4) aNext sNext rs
        | _ => false
      else if decide (off ≥ 2 ∧ pos = off - 2) then
        match atomRest, sliceRest with
        | a1 :: a2 :: _ :: _ :: _ :: _ :: aNext,
          s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: sNext =>
          checkGotWindow6 r.kind pc sBase (pl.gotSlot r.target) r.addend
            a1 a2 s1 s2 s3 s4 s5 s6 &&
          codeAtomRealizesBytes pl base (off + 4) aNext sNext rs
        | _, _ => false
      else if decide (pos ≤ off) then
        match matchVerbatimGap (off - pos) atomRest sliceRest with
        | some (_ :: _ :: _ :: _ :: aNext, s3 :: s4 :: s5 :: s6 :: sNext) =>
          checkGotWindow4 r.kind pc (pl.gotSlot r.target) r.addend s3 s4 s5 s6 &&
          codeAtomRealizesBytes pl base (off + 4) aNext sNext rs
        | _ => false
      else
        false
    else if r.kind == .tlsgd then
      match rs with
      | r2 :: rs' =>
        if isTlsGetAddrCallReloc r2 && r2.offset == off + 8 &&
            decide (off ≥ 4 ∧ pos ≤ off - 4) then
          match matchVerbatimGap ((off - 4) - pos) atomRest sliceRest with
          | some (aWin, sWin) =>
            if decide (16 ≤ aWin.length ∧ 16 ≤ sWin.length) then
              checkTlsGdWindow16 r r2 sBase aWin sWin &&
              codeAtomRealizesBytes pl base (off + 12) (aWin.drop 16) (sWin.drop 16) rs'
            else
              false
          | none => false
        else
          false
      | [] => false
    else if r.kind == .tlsld then
      match rs with
      | r2 :: rs' =>
        if isTlsGetAddrCallReloc r2 && decide (off ≥ 3 ∧ pos ≤ off - 3) then
          match matchVerbatimGap ((off - 3) - pos) atomRest sliceRest with
          | some (aWin, sWin) =>
            if r2.offset == off + 5 && r2.kind == .plt32 &&
                decide (12 ≤ aWin.length ∧ 12 ≤ sWin.length) then
              checkTlsLdWindow12 aWin sWin &&
              codeAtomRealizesBytes pl base (off + 9) (aWin.drop 12) (sWin.drop 12) rs'
            else if r2.offset == off + 6 &&
                decide (13 ≤ aWin.length ∧ 13 ≤ sWin.length) then
              checkTlsLdWindow13 r2 aWin sWin &&
              codeAtomRealizesBytes pl base (off + 10) (aWin.drop 13) (sWin.drop 13) rs'
            else
              false
          | none => false
        else
          false
      | [] => false
    else
      let w := relocWidth r.kind
      if decide (pos ≤ off) then
        match matchVerbatimGap (off - pos) atomRest sliceRest with
        | some (aAt, sAt) =>
          if decide (w ≤ aAt.length ∧ w ≤ sAt.length) then
            X86.Obj.relocInRange r.kind pc sBase r.addend &&
            sAt.take w == patchCodeRelocBytes r.kind pc sBase r.addend &&
            codeAtomRealizesBytes pl base (off + w) (aAt.drop w) (sAt.drop w) rs
          else
            false
        | none => false
      else
        false

/-- Computable check that `slice` realizes x86-64 `CodeAtom` `atom` at `pl.atomAddr atom.id`
    under `pl`, validating alignment, VA bounds, all non-relocation bytes, all direct/TLS
    relocations, and any static-linker GOT/TLS-LE relaxations. -/
@[expose] def codeAtomRealizesSlice (atom : CodeAtom) (pl : LinkPlacement)
    (slice : List (BitVec 8)) : Bool :=
  let base := pl.atomAddr atom.id
  let align := Nat.max atom.align 1
  slice.length == atom.bytes.length &&
  base.toNat % align == 0 &&
  decide (base.toNat + atom.bytes.length ≤ 2 ^ 48) &&
  codeAtomRealizesBytes pl base 0 atom.bytes slice (sortRelocsByOffset atom.relocs)

/-- Combined `PT_LOAD` RX slice + `codeAtomRealizesSlice` witness checker (`EM_X86_64 = 62`). -/
@[expose] def checkPhdrSliceCodeAtom (hdrBytes : List (BitVec 8)) (fileOff : Nat) (atom : CodeAtom)
    (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  let ePhnum := AsmCore.Process.listReadU16LE hdrBytes 56
  phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) atom.bytes.length 5 2 &&
  codeAtomRealizesSlice atom pl slice

/-! ## 6. Structural & Realization Soundness Lemmas -/

/-- Any `RelocSite` returned by `relocSiteAt relocs off` belongs to `relocs` at `off`. -/
theorem relocSiteAt_some {relocs : List RelocSite} {off : Nat} {r : RelocSite}
    (h : relocSiteAt relocs off = some r) :
    r ∈ relocs ∧ r.offset = off :=
  AtomSep.ObjLink.relocSiteAtFor_some h

/-- Alignment, length, and address-space bounds extracted from `codeAtomRealizesSlice`. -/
theorem codeAtomRealizesSlice_bounds {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl slice = true) :
    slice.length = atom.bytes.length ∧
    (pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
    (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 48 := by
  unfold codeAtomRealizesSlice at h
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- When `atom.relocs = []`, `codeAtomRealizesSlice` implies `slice = atom.bytes`. -/
theorem codeAtomRealizesSlice_noRelocs_eq {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl slice = true)
    (hnorel : atom.relocs = []) :
    slice = atom.bytes := by
  unfold codeAtomRealizesSlice at h
  rw [hnorel] at h
  simp only [sortRelocsByOffset, relocsSortedByOffset, ↓reduceIte, codeAtomRealizesBytes,
    Bool.and_eq_true, beq_iff_eq] at h
  exact h.2.symm

/-- Alignment, length, and address-space bounds extracted from `dataAtomRealizesSlice`. -/
theorem dataAtomRealizesSlice_bounds {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} (h : dataAtomRealizesSlice atom pl slice = true) :
    slice.length = atom.size ∧
    (pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
    (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48 :=
  AtomSep.ObjLink.dataAtomRealizesSliceFor_bounds h

/-- When `atom.relocs = []`, `dataAtomRealizesSlice` implies every byte of `slice` equals
    `atom.bytes.getD i 0#8`. -/
theorem dataAtomRealizesSlice_noRelocs {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} (hreal : dataAtomRealizesSlice atom pl slice = true)
    (hnorel : atom.relocs = []) :
    slice.length = atom.size ∧
    ∀ (i : Nat) (hi : i < atom.size),
      slice[i]'(by rw [(dataAtomRealizesSlice_bounds hreal).1]; exact hi) =
        atom.bytes.getD i 0#8 :=
  AtomSep.ObjLink.dataAtomRealizesSliceFor_noRelocs hreal hnorel

/-- When `atom.relocs = []` and `atom.bytes.length = atom.size`, `dataAtomRealizesSlice` implies
    `slice = atom.bytes`. -/
theorem dataAtomRealizesSlice_noRelocs_eq {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} (hreal : dataAtomRealizesSlice atom pl slice = true)
    (hnorel : atom.relocs = []) (hlen : atom.bytes.length = atom.size) :
    slice = atom.bytes :=
  AtomSep.ObjLink.dataAtomRealizesSliceFor_noRelocs_eq hreal hnorel hlen

/-- `dataAtomRealizesSlice` is invariant under `maskDeadSyms` when no relocation in `atom`
    references any symbol in `dead`. -/
theorem dataAtomRealizesSlice_maskDeadSyms {atom : ObjDataAtom} {pl : LinkPlacement}
    {dead : List String} {slice : List (BitVec 8)}
    (hno : noDeadSymRelocs dead atom.relocs = true) :
    dataAtomRealizesSlice atom (maskDeadSyms pl dead) slice =
      dataAtomRealizesSlice atom pl slice :=
  AtomSep.ObjLink.dataAtomRealizesSliceFor_maskDeadSyms hno

end X86.ObjLink

end
