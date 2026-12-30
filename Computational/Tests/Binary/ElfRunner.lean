/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Std.Data.HashMap
public meta import Std.Data.HashMap -- shake: keep
public import Arm64
public meta import Arm64 -- shake: keep
public import Arm64.Trusted.Process
public meta import Arm64.Trusted.Process -- shake: keep
public import GeneratedLean.WireAtoms -- shake: keep
public meta import GeneratedLean.WireAtoms -- shake: keep

/-!
# Placement-Free `Program.pureMem` ELF Test Runner (`Computational.Tests.Binary.ElfRunner`)

Shared untrusted `#eval` harness for `Computational/Tests/Binary/`:
loads the zero-stub static `ET_EXEC` AArch64 binary (`.GeneratedLean/GeneratedLean/LibsignalCliBinPlacement.bin`)
into `Arm64.Process.ElfImage`, boots `_start` to `main` under hook-free `Program.pureMem`
(`Syscall.standard`), pre-warms `mallocng` with one alloc/dealloc pair so the heap starts clean and
warm, resolves subroutine and global data symbols by name from `.symtab` with zero hardcoded binary
layout addresses, and executes compiled functions directly under `Program.pureMem` using a 4 KiB
page-indexed `O(1)` memory mirror (`PageMem` / `PagedState`) while passively recording
`__rust_alloc` / `__rust_alloc_zeroed` / `__rust_dealloc` / `__rust_realloc` heap events.
-/

set_option autoImplicit false

@[expose] public section

namespace CryptoVerification.ElfRunner

open Arm64 Arm64.Process

/-- Heap allocation descriptor `(ptr, size, align)`. -/
abbrev Buf := BitVec 64 × Nat × Nat

/-- Sentinel return address placed in `x30` (`lr`); unmapped so stray execution past return halts. -/
def retAddr : BitVec 64 := 0x00dead00#64

/-- Low caller scratch window (`16 KiB`, mapped `Perm.rw` zero-filled after `_start` reaches `main`). -/
def scratchLoBase : BitVec 64 := 0x13000000#64
def scratchLoLen : Nat := 0x4000

/-- High caller scratch window (`16 KiB`, mapped `Perm.rw` zero-filled after `_start` reaches `main`). -/
def scratchHiBase : BitVec 64 := 0x30000000#64
def scratchHiLen : Nat := 0x4000

/-- Starting candidate base address (`0x0000_6000_0000_0000`) for deterministic anonymous `mmap` /
    `mremap` placement in the test runner, and `256 KiB` (`64`-page) default slot stride. -/
def mmapBase : BitVec 64 := 0x0000600000000000#64
def mmapStride : Nat := 0x40000

/-- Path to the built zero-stub static `ET_EXEC` binary materialized by `ensureRustExports`. -/
def cliBinPath : System.FilePath :=
  ".GeneratedLean/GeneratedLean/LibsignalCliBinPlacement.bin"

/-! ## Little-Endian `ByteArray` Helpers & Fast ELF64 Loader -/

def baGet8 (ba : ByteArray) (off : Nat) : Nat :=
  if off < ba.size then (ba.get! off).toNat else 0

def baReadU16LE (ba : ByteArray) (off : Nat) : Nat :=
  baGet8 ba off ||| (baGet8 ba (off + 1) <<< 8)

def baReadU32LE (ba : ByteArray) (off : Nat) : Nat :=
  baReadU16LE ba off ||| (baReadU16LE ba (off + 2) <<< 16)

def baReadU64LE (ba : ByteArray) (off : Nat) : Nat :=
  baReadU32LE ba off ||| (baReadU32LE ba (off + 4) <<< 32)

/-- Tail-recursively convert `ba[off .. off + len)` to `List (BitVec 8)`. -/
def baSliceToBvList (ba : ByteArray) (off len : Nat) : List (BitVec 8) :=
  let rec loop : Nat → List (BitVec 8) → List (BitVec 8)
    | 0, acc => acc
    | k + 1, acc =>
      let b := if off + k < ba.size then ba.get! (off + k) else 0
      loop k (BitVec.ofNat 8 b.toNat :: acc)
  loop len []

/-- Read a NUL-terminated UTF-8/ASCII string from `ba[pos .. endExcl)`. -/
partial def baReadCString (ba : ByteArray) (pos endExcl : Nat) : Option String :=
  let rec loop (i : Nat) (acc : ByteArray) : Option String :=
    if i ≥ endExcl then none
    else
      let b := ba.get! i
      if b == 0 then String.fromUTF8? acc
      else loop (i + 1) (acc.push b)
  loop pos ByteArray.empty

/-- Executable `PT_LOAD` segment bytes for lazy `O(1)` instruction fetch + decode caching. -/
structure ExecSeg where
  base    : Nat
  byteLen : Nat
  bytes   : ByteArray

/-- Contiguous `PT_LOAD` segment backed by a flat `ByteArray`. -/
structure FrozenSeg where
  base       : Nat
  byteLen    : Nat
  perm       : Perm
  nonAnonLen : Nat
  bytes      : ByteArray

def pageAlignDownNat (x : Nat) : Nat := (x / 4096) * 4096
def pageAlignUpNat (x : Nat) : Nat := ((x + 4095) / 4096) * 4096

/-- Parse an ELF64 `ET_EXEC` `ByteArray` into `(ElfImage, allSyms, frozenSegs, rwSegs, execSegs)`. -/
def parseElfByteArray (ba : ByteArray) :
    Except String (ElfImage × Std.HashMap String (BitVec 64) × Array FrozenSeg × Array FrozenSeg × Array ExecSeg) := do
  let fileSize := ba.size
  if fileSize < 64 then
    .error "parseElfByteArray: file shorter than 64-byte ELF64 header"
  if baGet8 ba 0 != 0x7f || baGet8 ba 1 != 0x45 || baGet8 ba 2 != 0x4c || baGet8 ba 3 != 0x46 then
    .error "parseElfByteArray: bad ELF magic"
  if baGet8 ba 4 != 2 || baGet8 ba 5 != 1 || baGet8 ba 6 != 1 then
    .error "parseElfByteArray: expected 64-bit little-endian ELF v1"
  let eType      := baReadU16LE ba 16
  let eMachine   := baReadU16LE ba 18
  let eEntry     := baReadU64LE ba 24
  let ePhoff     := baReadU64LE ba 32
  let eShoff     := baReadU64LE ba 40
  let ePhentsize := baReadU16LE ba 54
  let ePhnum     := baReadU16LE ba 56
  let eShentsize := baReadU16LE ba 58
  let eShnum     := baReadU16LE ba 60
  if eType != 2 || eMachine != 183 || ePhentsize != 56 || ePhnum == 0 then
    .error s!"parseElfByteArray: unsupported header (type={eType}, machine={eMachine}, phent={ePhentsize}, phnum={ePhnum})"
  let ePhBytes := ePhnum * 56
  if ePhoff + ePhBytes > fileSize then
    .error "parseElfByteArray: program header table exceeds file size"
  let mut regions : List Snapshot.Region := []
  let mut frozenSegs : Array FrozenSeg := #[]
  let mut rwSegs : Array FrozenSeg := #[]
  let mut execSegs : Array ExecSeg := #[]
  let mut phdrVaddr : BitVec 64 := 0#64
  let mut maxEnd : Nat := 0
  for idx in [0:ePhnum] do
    let ph := ePhoff + idx * 56
    let pType   := baReadU32LE ba ph
    let pFlags  := baReadU32LE ba (ph + 4)
    let pOffset := baReadU64LE ba (ph + 8)
    let pVaddr  := baReadU64LE ba (ph + 16)
    let pFilesz := baReadU64LE ba (ph + 32)
    let pMemsz  := baReadU64LE ba (ph + 40)
    if pType == 0 then
      pure ()
    else if pType == 2 || pType == 3 then
      throw "parseElfByteArray: dynamic ELF segments are not supported"
    else if pType == 6 then
      phdrVaddr := BitVec.ofNat 64 pVaddr
    else if pType == 0x6474e551 then
      if (pFlags &&& 1) != 0 then
        throw "parseElfByteArray: executable stack is not supported"
    else if pType == 4 || pType == 7 || pType == 0x6474e550 || pType == 0x6474e552 ||
            pType == 0x6474e553 || pType == 0x70000002 then
      pure ()
    else if pType == 1 then
      if pMemsz > 0 then
        if pOffset + pFilesz > fileSize || pFilesz > pMemsz || pVaddr < 4096 ||
           pVaddr % 4096 != pOffset % 4096 then
          throw "parseElfByteArray: invalid PT_LOAD bounds or alignment"
        let perm : Perm :=
          { r := (pFlags &&& 4) != 0
            w := (pFlags &&& 2) != 0
            x := (pFlags &&& 1) != 0 }
        if (perm.w && perm.x) || !(perm.r || perm.w || perm.x) || (pFilesz < pMemsz && !perm.w) then
          throw "parseElfByteArray: invalid PT_LOAD permissions"
        let pageStart := pageAlignDownNat pVaddr
        let lead      := pVaddr - pageStart
        let pageEnd   := pageAlignUpNat (pVaddr + pMemsz)
        if pageEnd > 2 ^ 48 then
          throw "parseElfByteArray: PT_LOAD exceeds 48-bit user address space"
        let regionSize := pageEnd - pageStart
        let regBa : ByteArray :=
          if pFilesz == pMemsz then
            let fileStart := pOffset - lead
            let avail     := Nat.min regionSize (fileSize - fileStart)
            let slice     := ba.extract fileStart (fileStart + avail)
            let padLen    := regionSize - avail
            if padLen == 0 then slice else slice ++ ByteArray.mk (Array.replicate padLen 0)
          else if pFilesz > 0 then
            let fileStart := pOffset - lead
            let fileLen   := (pOffset + pFilesz) - fileStart
            let slice     := ba.extract fileStart (fileStart + fileLen)
            let tailLen   := pageEnd - (pVaddr + pFilesz)
            if tailLen == 0 then slice else slice ++ ByteArray.mk (Array.replicate tailLen 0)
          else
            ByteArray.mk (Array.replicate regionSize 0)
        let nonAnonLen := if pFilesz > 0 then pageAlignUpNat (pVaddr + pFilesz) - pageStart else 0
        let reg : Snapshot.Region :=
          { start      := BitVec.ofNat 64 pageStart
            perm       := perm
            bytes      := baSliceToBvList regBa 0 regBa.size
            nonAnonLen := nonAnonLen }
        regions := insertRegionSorted reg regions
        if !perm.w then
          frozenSegs := frozenSegs.push
            { base := pageStart, byteLen := regionSize, perm := perm,
              nonAnonLen := nonAnonLen, bytes := regBa }
        else
          rwSegs := rwSegs.push
            { base := pageStart, byteLen := regionSize, perm := perm,
              nonAnonLen := nonAnonLen, bytes := regBa }
        if perm.x && !perm.w then
          execSegs := execSegs.push
            { base := pageStart, byteLen := regionSize, bytes := regBa }
        let fileMapStart := if pOffset ≥ lead && pFilesz > 0 then pOffset - lead else pOffset
        let fileMapEnd   := pOffset + pFilesz
        if phdrVaddr == 0#64 && fileMapStart ≤ ePhoff && ePhoff + ePhBytes ≤ fileMapEnd then
          phdrVaddr := BitVec.ofNat 64 (pageStart + (ePhoff - fileMapStart) +
            (if fileMapStart == pOffset then lead else 0))
        maxEnd := Nat.max maxEnd pageEnd
    else
      throw s!"parseElfByteArray: unsupported program header type {pType}"
  -- Parse SHT_SYMTAB + SHT_STRTAB in O(totalEntries)
  let mut globalFuncSyms : Array (String × BitVec 64) := #[]
  let mut allSyms : Std.HashMap String (BitVec 64) := {}
  if eShnum > 0 then
    if eShentsize != 64 || eShoff + eShnum * 64 > fileSize then
      throw "parseElfByteArray: invalid section header table"
    let mut symSh? : Option (Nat × Nat × Nat × Nat × Nat) := none
    for sIdx in [0:eShnum] do
      if symSh?.isNone then
        let sh := eShoff + sIdx * 64
        if baReadU32LE ba (sh + 4) == 2 then
          symSh? := some (baReadU64LE ba (sh + 24), baReadU64LE ba (sh + 32),
            baReadU32LE ba (sh + 40), baReadU32LE ba (sh + 44), baReadU64LE ba (sh + 56))
    if let some (shOffset, shSize, shLink, shInfo, shEntsize) := symSh? then
      if shEntsize != 24 || shOffset + shSize > fileSize || shSize % 24 != 0 then
        throw "parseElfByteArray: invalid SHT_SYMTAB geometry"
      let totalEntries := shSize / 24
      if shInfo > totalEntries || shLink ≥ eShnum then
        throw "parseElfByteArray: invalid SHT_SYMTAB sh_info/sh_link"
      let strSh     := eShoff + shLink * 64
      let strType   := baReadU32LE ba (strSh + 4)
      let strOffset := baReadU64LE ba (strSh + 24)
      let strSize   := baReadU64LE ba (strSh + 32)
      if strType != 3 || strOffset + strSize > fileSize then
        throw "parseElfByteArray: invalid SHT_STRTAB"
      let strEnd := strOffset + strSize
      for idx in [0:totalEntries] do
        let sym := shOffset + idx * 24
        let stType := baGet8 ba (sym + 4) &&& 0xf
        let stShndx := baReadU16LE ba (sym + 6)
        let stName := baReadU32LE ba sym
        if stShndx != 0 && stName != 0 && (stType == 1 || stType == 2) then
          if stName ≥ strSize then
            throw "parseElfByteArray: st_name out of bounds"
          match baReadCString ba (strOffset + stName) strEnd with
          | none => throw "parseElfByteArray: unterminated symbol name"
          | some name =>
            let addr := BitVec.ofNat 64 (baReadU64LE ba (sym + 8))
            allSyms := allSyms.insert name addr
            if idx ≥ shInfo && stType == 2 then
              globalFuncSyms := globalFuncSyms.push (name, addr)
  let img : ElfImage :=
    { entry     := BitVec.ofNat 64 eEntry
      phdrVaddr := phdrVaddr
      phent     := 56
      phnum     := ePhnum
      segments  := regions
      brkStart  := BitVec.ofNat 64 maxEnd
      symbols   := globalFuncSyms.toList }
  if !img.WellFormed then
    .error "parseElfByteArray: ElfImage failed WellFormed check"
  pure (img, allSyms, frozenSegs, rwSegs, execSegs)

/-! ## 4 KiB Page-Indexed `O(1)` Memory (`PageMem` & `PagedState`) -/

def encodeCellPerm : Option (Option (Perm × LinuxVmMeta)) → UInt8
  | none => 0
  | some none => 1
  | some (some (p, v)) =>
    2 +
    (if p.r then 1 else 0) +
    (if p.w then 2 else 0) +
    (if p.x then 4 else 0) +
    (if v.lazyFree then 8 else 0) +
    (if v.anon then 16 else 0)

/-- Encoded tag for anonymous `Perm.rw` (`lazyFree = false, anon = true`: `2 + 1 + 2 + 16 = 21`). -/
def rwAnonTag : UInt8 := encodeCellPerm (some (some (Perm.rw, {})))

def decodeCellPerm (tag b : UInt8) : Option (Option (Perm × LinuxVmMeta) × BitVec 8) :=
  if tag == 0 then none
  else if tag == 1 then some (none, BitVec.ofNat 8 b.toNat)
  else
    let bits := tag - 2
    let p : Perm :=
      { r := (bits &&& 1) != 0
        w := (bits &&& 2) != 0
        x := (bits &&& 4) != 0 }
    let v : LinuxVmMeta :=
      { lazyFree := (bits &&& 8) != 0
        anon := (bits &&& 16) != 0 }
    some (some (p, v), BitVec.ofNat 8 b.toNat)

def frozenCellAt (segs : Array FrozenSeg) (aNat : Nat) : Option (Option (Perm × LinuxVmMeta) × BitVec 8) :=
  segs.findSome? fun s =>
    if s.base ≤ aNat && aNat < s.base + s.byteLen then
      let i := aNat - s.base
      let vm : LinuxVmMeta := { lazyFree := false, anon := if i < s.nonAnonLen then false else true }
      some (some (s.perm, vm), BitVec.ofNat 8 (s.bytes.get! i).toNat)
    else none

/-- Pre-allocated 4 KiB zero `Perm.rw` page template (`O(1)` clone on page fault / `mapZero`). -/
def zeroRwPage : ByteArray × ByteArray :=
  (ByteArray.mk (Array.replicate 4096 rwAnonTag), ByteArray.mk (Array.replicate 4096 0))

/-- 4 KiB page-indexed `O(1)` memory table eliminating `write8` and `evalSvc` closure chains. -/
structure PageMem where
  pages      : Std.HashMap UInt64 (ByteArray × ByteArray)
  stackBase  : Nat
  stackTop   : Nat
  frozenSegs : Array FrozenSeg

def PageMem.toMemory (pm : PageMem) : Memory :=
  ⟨fun a =>
    let aNat := a.toNat
    match pm.pages.get? (UInt64.ofNat (aNat / 4096)) with
    | some (perms, vals) =>
      let off := aNat % 4096
      decodeCellPerm (perms.get! off) (vals.get! off)
    | none =>
      if pm.stackBase ≤ aNat && aNat < pm.stackTop then
        some (some (Perm.rw, {}), 0#8)
      else
        frozenCellAt pm.frozenSegs aNat⟩

/-- Ensure page `pg` is materialized in `pm.pages` (using `zeroRwPage` when inside untouched stack). -/
def PageMem.ensurePage (pm : PageMem) (pg : Nat) : PageMem := Id.run do
  let key := UInt64.ofNat pg
  if pm.pages.contains key then return pm
  let pgBase := pg * 4096
  if pm.stackBase ≤ pgBase && pgBase + 4096 ≤ pm.stackTop then
    return { pm with pages := pm.pages.insert key zeroRwPage }
  let m := pm.toMemory
  let mut ps := ByteArray.emptyWithCapacity 4096
  let mut vs := ByteArray.emptyWithCapacity 4096
  for i in [0:4096] do
    match m.cells (BitVec.ofNat 64 (pgBase + i)) with
    | none => ps := ps.push 0; vs := vs.push 0
    | some (op, v) => ps := ps.push (encodeCellPerm (some op)); vs := vs.push (UInt8.ofNat v.toNat)
  return { pm with pages := pm.pages.insert key (ps, vs) }

/-- Map `[base, base + len)` (page-aligned) with `zeroRwPage` on unmapped pages (`O(len / 4096)`). -/
def PageMem.mapZeroAligned (pm : PageMem) (base len : Nat) : PageMem := Id.run do
  let startPg := base / 4096
  let endPg := (base + len) / 4096
  let mut pages := pm.pages
  for pg in [startPg:endPg] do
    let key := UInt64.ofNat pg
    if !pages.contains key then
      pages := pages.insert key zeroRwPage
  return { pm with pages := pages }

/-- Load page `pg` unconditionally from `m.cells` into `pm.pages`. -/
def PageMem.reloadPageFrom (pm : PageMem) (m : Memory) (pg : Nat) : PageMem := Id.run do
  let pgBase := pg * 4096
  let mut ps := ByteArray.emptyWithCapacity 4096
  let mut vs := ByteArray.emptyWithCapacity 4096
  for i in [0:4096] do
    match m.cells (BitVec.ofNat 64 (pgBase + i)) with
    | none => ps := ps.push 0; vs := vs.push 0
    | some (op, v) => ps := ps.push (encodeCellPerm (some op)); vs := vs.push (UInt8.ofNat v.toNat)
  return { pm with pages := pm.pages.insert (UInt64.ofNat pg) (ps, vs) }

/-- Sync `[ea, ea + nbytes)` from `newMem` into `pm` using RC-1 in-place `ByteArray.set!`. -/
def PageMem.syncSpan (pm : PageMem) (newMem : Memory) (ea : BitVec 64) (nbytes : Nat) : PageMem := Id.run do
  let mut cur := pm
  for k in [0:nbytes] do
    let addr := ea + BitVec.ofNat 64 k
    let aNat := addr.toNat
    let pg := aNat / 4096
    let off := aNat % 4096
    cur := cur.ensurePage pg
    let key := UInt64.ofNat pg
    let (tag, val) : UInt8 × UInt8 :=
      match newMem.cells addr with
      | none => (0, 0)
      | some (op, v) => (encodeCellPerm (some op), UInt8.ofNat v.toNat)
    if let some (ps, vs) := cur.pages.get? key then
      let pages1 := cur.pages.erase key
      let ps' := ps.set! off tag
      let vs' := vs.set! off val
      cur := { cur with pages := pages1.insert key (ps', vs') }
  return cur

/-- Write `bs` directly at `base` in `pm` (updating `vals` and clearing `lazyFree`, matching `Memory.writeBytes`). -/
def PageMem.writeBytes (pm : PageMem) (base : BitVec 64) (bs : List (BitVec 8)) : PageMem := Id.run do
  let mut cur := pm
  let mut offAddr := base
  for b in bs do
    let aNat := offAddr.toNat
    let pg := aNat / 4096
    let off := aNat % 4096
    cur := cur.ensurePage pg
    let key := UInt64.ofNat pg
    if let some (ps, vs) := cur.pages.get? key then
      let oldTag := ps.get! off
      let newTag : UInt8 :=
        if oldTag ≤ 1 then 1
        else
          let bits := (oldTag - 2) &&& (255 - 8) -- clear `lazyFree` bit (`8`)
          2 + bits
      let pages1 := cur.pages.erase key
      let ps' := ps.set! off newTag
      let vs' := vs.set! off (UInt8.ofNat b.toNat)
      cur := { cur with pages := pages1.insert key (ps', vs') }
    offAddr := offAddr + 1#64
  return cur

/-- Reload all pages overlapping `[baseNat, baseNat + lenNat)` from `m` into `pm`. -/
def PageMem.reloadRange (pm : PageMem) (m : Memory) (baseNat lenNat : Nat) : PageMem := Id.run do
  if lenNat == 0 then return pm
  let lo := pageAlignDownNat baseNat
  let hi := pageAlignUpNat (baseNat + lenNat)
  let mut cur := pm
  for pg in [lo / 4096 : hi / 4096] do
    cur := cur.reloadPageFrom m pg
  return cur

/-- Incrementally sync `pm` after an `SVC #0` transition `sOld → sNew` (`brk`, `mmap`, `mprotect`,
    `munmap`, `madvise`, `mremap`, and buffer-writing syscalls) in `O(changed pages)` without
    rescanning unchanged segments or scratch windows. -/
def PageMem.syncAfterSvc (pm : PageMem) (brkStartNat : Nat) (sOld sNew : State) : PageMem := Id.run do
  let nr := sOld.readReg64 .x8
  let ok := sNew.status == .Running
  let ret := sNew.readReg64 .x0
  if nr == SYS_BRK then
    let loBrk := pageAlignDownNat (Nat.min brkStartNat (Nat.min sOld.brk.toNat sNew.brk.toNat))
    let hiBrk := pageAlignUpNat (Nat.max sOld.brk.toNat sNew.brk.toNat)
    if hiBrk > loBrk then return pm.reloadRange sNew.mem loBrk (hiBrk - loBrk)
  else if nr == SYS_MMAP then
    let len := (sOld.readReg64 .x1).toNat
    let size := Arm64.pageAlignUp len
    if ok && len > 0 && ret.toNat + size ≤ USER_VA_LIMIT then
      return pm.reloadRange sNew.mem ret.toNat size
  else if nr == SYS_MUNMAP || nr == SYS_MPROTECT || nr == SYS_MADVISE then
    let addr := (untaggedAddr (sOld.readReg64 .x0)).toNat
    let len := (sOld.readReg64 .x1).toNat
    let size := Arm64.pageAlignUp len
    if len > 0 && addr % PAGE_SIZE == 0 && addr + size ≤ USER_VA_LIMIT then
      return pm.reloadRange sNew.mem addr size
  else if nr == SYS_MREMAP then
    let mut cur := pm
    let oldAddr := (untaggedAddr (sOld.readReg64 .x0)).toNat
    let oldLen := (sOld.readReg64 .x1).toNat
    let newLen := (sOld.readReg64 .x2).toNat
    let oldSize := Arm64.pageAlignUp oldLen
    let newSize := Arm64.pageAlignUp newLen
    if oldLen > 0 && oldAddr % PAGE_SIZE == 0 && oldAddr + oldSize ≤ USER_VA_LIMIT then
      cur := cur.reloadRange sNew.mem oldAddr oldSize
    if ok && newLen > 0 && ret.toNat % PAGE_SIZE == 0 && ret.toNat + newSize ≤ USER_VA_LIMIT then
      cur := cur.reloadRange sNew.mem ret.toNat newSize
    return cur
  else if nr == SYS_READ || nr == SYS_PREAD64 then
    if ok && !ret.slt 0#64 && ret.toNat > 0 then
      return pm.syncSpan sNew.mem (sOld.readReg64 .x1) ret.toNat
  else if nr == SYS_READV then
    if ok && !ret.slt 0#64 then
      let iov := sOld.readReg64 .x1
      let iovcnt := (sOld.readReg64 .x2).toNat
      let mut cur := pm
      for i in [0 : Nat.min iovcnt 1024] do
        let base := sOld.mem.read64 (iov + BitVec.ofNat 64 (i * 16))
        let len := (sOld.mem.read64 (iov + BitVec.ofNat 64 (i * 16 + 8))).toNat
        if len > 0 && base.toNat + len ≤ USER_VA_LIMIT then cur := cur.syncSpan sNew.mem base len
      return cur
  else if nr == SYS_FSTAT && ok && ret == 0#64 then
    return pm.syncSpan sNew.mem (sOld.readReg64 .x1) 128
  else if nr == SYS_IOCTL && ok && ret == 0#64 && sOld.readReg32 .x1 == FIONREAD_W32 then
    return pm.syncSpan sNew.mem (sOld.readReg64 .x2) 4
  else if nr == SYS_CLOCK_GETTIME && ok && ret == 0#64 then
    return pm.syncSpan sNew.mem (sOld.readReg64 .x1) 16
  else if nr == SYS_GETRANDOM && ok && !ret.slt 0#64 && ret.toNat > 0 then
    return pm.syncSpan sNew.mem (sOld.readReg64 .x0) ret.toNat
  else if nr == SYS_SCHED_GETAFFINITY && ok && !ret.slt 0#64 && ret.toNat > 0 then
    return pm.syncSpan sNew.mem (sOld.readReg64 .x2) ret.toNat
  else if nr == SYS_RT_SIGACTION && ok && ret == 0#64 && sOld.readReg64 .x2 != 0#64 then
    return pm.syncSpan sNew.mem (sOld.readReg64 .x2) 32
  else if nr == SYS_RT_SIGPROCMASK && ok && ret == 0#64 && sOld.readReg64 .x2 != 0#64 then
    return pm.syncSpan sNew.mem (sOld.readReg64 .x2) 8
  else if nr == SYS_SIGALTSTACK && ok && ret == 0#64 && sOld.readReg64 .x1 != 0#64 then
    return pm.syncSpan sNew.mem (sOld.readReg64 .x1) 24
  else if nr == SYS_PPOLL && ok && !ret.slt 0#64 then
    let nfds := (sOld.readReg64 .x1).toNat
    if nfds > 0 && nfds ≤ 1024 then return pm.syncSpan sNew.mem (sOld.readReg64 .x0) (nfds * 8)
  return pm

/-- Flatten `RegFile` and `VRegFile` closures into `O(1)` array-backed lookup tables. -/
def compactRegs (s : State) : State :=
  let gprs : Array (BitVec 64) := Array.ofFn fun (i : Fin 32) =>
    s.regs.regs (BitVec.ofNat 5 i.val)
  let vregs : Array (BitVec 128) := Array.ofFn fun (i : Fin 32) =>
    s.vregs.regs (BitVec.ofNat 5 i.val)
  { s with
    regs := { regs := fun idx => gprs[idx.toNat]! }
    vregs := { regs := fun idx => vregs[idx.toNat]! } }

/-- Architectural `State` paired with its exact `O(1)` `PageMem` mirror (`st.mem = pm.toMemory`). -/
structure PagedState where
  st : State
  pm : PageMem

def PagedState.writeBytes (pst : PagedState) (addr : BitVec 64) (bs : List (BitVec 8)) : PagedState :=
  if bs.isEmpty then pst
  else
    let pm' := pst.pm.writeBytes addr bs
    { st := { pst.st with mem := pm'.toMemory }, pm := pm' }

def PagedState.write8 (pst : PagedState) (addr : BitVec 64) (v : BitVec 8) : PagedState :=
  pst.writeBytes addr [v]

def PagedState.write32 (pst : PagedState) (addr : BitVec 64) (v : BitVec 32) : PagedState :=
  pst.writeBytes addr
    [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

def PagedState.write64 (pst : PagedState) (addr : BitVec 64) (v : BitVec 64) : PagedState :=
  pst.writeBytes addr
    [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
     v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

/-- Depth-1 `ByteArray` overlay pointwise identical to `m.writeBytes base bs`. -/
def writeBytesFast (m : Memory) (base : BitVec 64) (bs : List (BitVec 8)) : Memory :=
  if bs.isEmpty then m
  else
    let arr : ByteArray := ByteArray.mk (bs.map fun b => UInt8.ofNat b.toNat).toArray
    let len := arr.size
    ⟨fun a =>
      let off := (a - base).toNat
      if off < len then
        let pv' := match m.cells a with
          | some (some (p, v), _) => some (p, { v with lazyFree := false })
          | _ => none
        some (pv', BitVec.ofNat 8 (arr.get! off).toNat)
      else
        m.cells a⟩

/-- Loaded ELF execution context booted to `main` and allocator-warmed under `Program.pureMem`. -/
structure ElfCtx where
  elf              : ElfImage
  syms             : Std.HashMap String (BitVec 64)
  frozenSegs       : Array FrozenSeg
  rwSegBounds      : Array (Nat × Nat)
  execSegs         : Array ExecSeg
  bootIcache       : Std.HashMap UInt64 (Option Instr)
  stackBaseNat     : Nat
  stackTopNat      : Nat
  minBootSpNat     : Nat
  bootPeakBrkNat   : Nat
  bootPaged        : PagedState
  bootState        : State
  callSp           : BitVec 64
  allocAddr        : BitVec 64
  deallocAddr      : BitVec 64
  reallocAddr      : BitVec 64
  allocZeroedAddr  : BitVec 64
  varintSlowAddr?  : Option (BitVec 64)
  decodeErrFrom?   : Option (BitVec 64)
  decodeErrPush?   : Option (BitVec 64)

/-- Look up a symbol (global or local, code or object) by exact ELF `.symtab` name. -/
def ElfCtx.sym? (ctx : ElfCtx) (name : String) : Option (BitVec 64) :=
  ctx.syms.get? name

/-- Look up a required symbol by exact ELF `.symtab` name, throwing `IO.userError` if absent. -/
def ElfCtx.sym! (ctx : ElfCtx) (name : String) : IO (BitVec 64) := do
  match ctx.sym? name with
  | some addr => pure addr
  | none => throw (IO.userError s!"ElfRunner: required symbol not found in ELF .symtab: {name}")

/-! ## Pure-Memory Instruction Steppers (`Program.pureMem`) -/

/-- Upper-bound `(ea, nbytes)` byte span modified by any non-`SVC` store instruction in `Arm64.Instr`. -/
def storeSpan? (inst : Instr) (s : State) : Option (BitVec 64 × Nat) :=
  match inst with
  | .str sz _ addr => some ((evalAddrMode s addr).1, sz.bytes)
  | .stp w _ _ addr =>
    let b := match w with | .W32 => 4 | .W64 => 8
    some ((evalAddrMode s addr).1, 2 * b)
  | .ldarStlr sz false rn _ => some (s.readReg64 rn, sz.bytes)
  | .stxr sz _ _ rn _ => some (s.readReg64 rn, sz.bytes)
  | .stpSimd sz _ _ addr => some ((evalAddrMode s addr).1, 2 * sz.bytes)
  | .strSimd sz _ addr => some ((evalAddrMode s addr).1, sz.bytes)
  | .st1SinglePost _ _ opcode _ size rn _ =>
    let opcHi := opcode.extractLsb' 1 2
    let n := if opcHi == 0#2 then 1 else if opcHi == 1#2 then 2
      else if size.extractLsb' 0 1 == 0#1 then 4 else 8
    some (s.readReg64 rn, n)
  | .stxp sz _ _ rn _ _ => some (s.readReg64 rn, 2 * sz.bytes)
  | .cas sz _ _ _ rn _ => some (s.readReg64 rn, sz.bytes)
  | .casp sz _ _ _ _ rn _ _ => some (s.readReg64 rn, 2 * sz.bytes)
  | .atomicRmw _ sz _ _ _ rn _ => some (s.readReg64 rn, sz.bytes)
  | .ldapurStlur sz opc rn _ offset =>
    if opc == 0#2 then some (s.readReg64 rn + offset, sz.bytes) else none
  | .stnp sz rn _ _ offset => some (s.readReg64 rn + offset, 2 * sz.bytes)
  | .stnpSimd sz _ _ rn offset => some (s.readReg64 rn + offset, 2 * sz.bytes)
  | .simdLdSt1Single false _ _ _ opcode _ size rn _ =>
    let opcHi := opcode.extractLsb' 1 2
    let n := if opcHi == 0#2 then 1 else if opcHi == 1#2 then 2
      else if size.extractLsb' 0 1 == 0#1 then 4 else 8
    some (s.readReg64 rn, n)
  | .simdLdSt1Multi false q _ nregs rn _ _ _ =>
    some (s.readReg64 rn, nregs * (if q then 16 else 8))
  | .simdLdStMulti false q _ selem rn _ _ _ =>
    some (s.readReg64 rn, selem * (if q then 16 else 8))
  | .dcZva rt => some (s.readReg64 rt &&& ~~~63#64, 64)
  | _ => none

/-- Fetch and lazily decode instruction from frozen `.text` `ExecSeg`s using `icache`. -/
def fetchCached (execSegs : Array ExecSeg) (icache : Std.HashMap UInt64 (Option Instr))
    (m : Memory) (pc : BitVec 64) : Option Instr × Std.HashMap UInt64 (Option Instr) :=
  let pcNat := pc.toNat
  if pcNat % 4 != 0 then (none, icache)
  else
    let key := UInt64.ofNat pcNat
    match icache.get? key with
    | some oi => (oi, icache)
    | none =>
      match execSegs.findSome? (fun seg =>
        if seg.base ≤ pcNat && pcNat + 4 ≤ seg.base + seg.byteLen then
          some (decode (BitVec.ofNat 32 (baReadU32LE seg.bytes (pcNat - seg.base))))
        else none) with
      | some oi => (oi, icache.insert key oi)
      | none => (Program.pureMem.fetchMem m pc, icache)

/-- Page-aligned unmapped-area probe over `[startAddr, USER_VA_LIMIT)` guaranteeing
    `ValidMmapAddr m base size` when returning `some base`. -/
def findMmapAreaFrom (m : Memory) (size startAddr maxSteps : Nat) : Option (BitVec 64) :=
  Id.run do
    if size == 0 || size % PAGE_SIZE != 0 then return none
    let nPages := size / PAGE_SIZE
    let mut addr := startAddr
    for _ in [0:maxSteps] do
      if addr + size > USER_VA_LIMIT then return none
      let mut blocked : Option Nat := none
      for p in [0:nPages] do
        if (m.perm (BitVec.ofNat 64 (addr + p * PAGE_SIZE))).mapped then
          blocked := some p; break
      match blocked with
      | some p => addr := addr + (p + 1) * PAGE_SIZE
      | none =>
        let base := BitVec.ofNat 64 addr
        if m.canMap base size then return some base else addr := addr + PAGE_SIZE
    return none

/-- Deterministic unmapped-range selector starting at `mmapBase` with fallback from `MMAP_MIN_ADDR`. -/
def findMmapArea (m : Memory) (size : Nat) : Option (BitVec 64) :=
  (findMmapAreaFrom m size mmapBase.toNat 65536).orElse fun _ =>
    findMmapAreaFrom m size MMAP_MIN_ADDR 65536

/-- Deterministic executable witness for `execMmapRel`. -/
def execMmapDet (s : State) : State :=
  let len := (s.readReg64 Reg.x1).toNat
  let prot := s.readReg64 Reg.x2
  let flags := s.readReg64 Reg.x3
  if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE) ||
      (flags != MMAP_FLAGS_PRIVATE_ANON && flags != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        flags != MMAP_FLAGS_PRIVATE_ANON_FIXED) || s.readReg64 Reg.x5 != 0#64 then
    s.setStatus (.Exception "unmodeled mmap (only anonymous private mappings, PROT_NONE or PROT_READ|PROT_WRITE)")
  else if len == 0 then (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if flags == MMAP_FLAGS_PRIVATE_ANON_FIXED then
    let addr := s.readReg64 Reg.x0
    let size := Arm64.pageAlignUp len
    if addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR || !decide (addr.toNat + size ≤ 2 ^ 48) then
      s.setStatus (.Exception "unmodeled MAP_FIXED address")
    else if !s.mem.allPerm (fun p => !p.frozen) addr size then
      s.setStatus (.Exception "MAP_FIXED on frozen memory")
    else
      execMmapAt s addr size prot (s.mem.unmapNonFrozen addr size) (s.mem.countRw addr size)
  else
    let size := Arm64.pageAlignUp len
    match findMmapArea s.mem size with
    | some base => execMmapAt s base size prot
    | none => s.setStatus .OutOfMemory

/-- Deterministic executable witness for `execMremapRel`. -/
def execMremapDet (s : State) : State :=
  let oldAddr := untaggedAddr (s.readReg64 Reg.x0)
  let oldLen  := (s.readReg64 Reg.x1).toNat
  let newLen  := (s.readReg64 Reg.x2).toNat
  let flags   := s.readReg64 Reg.x3
  if flags != 0#64 && flags != MREMAP_MAYMOVE then
    s.setStatus (.Exception "unmodeled mremap flags")
  else if oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 || !decide (newLen ≤ USER_VA_LIMIT) then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - PAGE_SIZE) then
    s.setStatus (.Exception "unmodeled mremap (old_size == 0)")
  else
    let oldAligned := Arm64.pageAlignUp oldLen
    let newAligned := Arm64.pageAlignUp newLen
    if !decide (oldAddr.toNat + oldAligned ≤ USER_VA_LIMIT) then
      if !decide (oldAddr.toNat < USER_VA_LIMIT) || s.mem.canMap oldAddr PAGE_SIZE then
        (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
      else if newAligned == oldAligned then (s.writeReg64 Reg.x0 oldAddr).advancePC
      else if decide (newAligned < oldAligned) then (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
      else (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
    else if !s.mem.allPerm (fun p => !p.frozen) oldAddr oldAligned then
      s.setStatus (.Exception "mremap on frozen memory")
    else if s.mem.canMap oldAddr oldAligned then (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
    else if !s.mem.allPerm (· == some Perm.rw) oldAddr oldAligned then
      s.setStatus (.Exception "unmodeled mremap (range not uniformly PROT_READ|PROT_WRITE)")
    else if !s.mem.allAnon oldAddr oldAligned then
      s.setStatus (.Exception "unmodeled mremap on non-anonymous memory")
    else if flags == 0#64 then
      if decide (newAligned ≤ oldAligned) then
        let mem' := s.mem.remapRw oldAddr oldAligned oldAddr newAligned
        (((s.setMem mem').setPhysMemAvail (s.physMemAvail + oldAligned - newAligned)).writeReg64 Reg.x0 oldAddr).advancePC
      else if !decide (oldAddr.toNat + newAligned ≤ USER_VA_LIMIT) ||
          !s.mem.canMap (oldAddr + BitVec.ofNat 64 oldAligned) (newAligned - oldAligned) then
        (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
      else if !decide (newAligned ≤ s.physMemAvail + oldAligned) then s.setStatus .OutOfMemory
      else
        let mem' := s.mem.remapRw oldAddr oldAligned oldAddr newAligned
        (((s.setMem mem').setPhysMemAvail (s.physMemAvail + oldAligned - newAligned)).writeReg64 Reg.x0 oldAddr).advancePC
    else
      match findMmapArea (s.mem.unmapNonFrozen oldAddr oldAligned) newAligned with
      | none => (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC
      | some newBase =>
        if !decide (newAligned ≤ s.physMemAvail + oldAligned) then s.setStatus .OutOfMemory
        else
          let mem' := s.mem.remapRw oldAddr oldAligned newBase newAligned
          (((s.setMem mem').setPhysMemAvail (s.physMemAvail + oldAligned - newAligned)).writeReg64 Reg.x0 newBase).advancePC

/-- Deterministic executable witness for `execSchedGetaffinityRel` (single CPU 0). -/
def execSchedGetaffinityDet (s : State) : State :=
  let pid := s.readReg32 Reg.x0; let len32 := s.readReg32 Reg.x1; let mask := s.readReg64 Reg.x2
  if (len32 * 8#32) == 0#32 || (len32 &&& 7#32) != 0#32 then (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if pid.slt 0#32 then (s.writeReg64 Reg.x0 (-ESRCH)).advancePC
  else if pid != 0#32 && pid != 1#32 then s.setStatus (.Exception "unmodeled sched_getaffinity pid")
  else
    let retlen := min len32.toNat 8
    if !decide (mask.toNat + retlen ≤ USER_VA_LIMIT) || !s.mem.canWrite mask retlen then
      if !decide (mask.toNat + retlen ≤ USER_VA_LIMIT) || !s.mem.canWrite mask 1 then
        (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
      else s.setStatus (.Exception "unmodeled sched_getaffinity partial-fault copy_to_user")
    else
      let outBytes := encodeSchedAffinityMask 1 [1#64] (retlen / 8)
      ((s.setMem (s.mem.writeBytes mask outBytes)).writeReg64 Reg.x0 (BitVec.ofNat 64 retlen)).advancePC

/-- Deterministic executable witness for `execClockGettimeRel` (zeroed `Timespec`). -/
def execClockGettimeDet (s : State) : State :=
  let clk := s.readReg32 Reg.x0; let tp := s.readReg64 Reg.x1
  if clk.toNat > 7 then s.setStatus (.Exception "unmodeled clock_gettime clockid")
  else if !s.mem.canWrite tp 16 then (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
  else ((s.setMem (s.mem.writeBytes tp (encodeTimespec {}))).writeReg64 Reg.x0 0#64).advancePC

/-- Deterministic executable witness for `execGetrandomRel` (zero bytes). -/
def execGetrandomDet (s : State) : State :=
  let buf := s.readReg64 Reg.x0; let count := s.readReg64 Reg.x1; let flags := s.readReg32 Reg.x2
  if (flags &&& ~~~GRND_KNOWN_MASK) != 0#32 ||
      (flags &&& (GRND_RANDOM ||| GRND_INSECURE)) == (GRND_RANDOM ||| GRND_INSECURE) then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if count.toNat > MAX_RW_COUNT then
    s.setStatus (.Exception "unmodeled getrandom count > MAX_RW_COUNT (short read)")
  else if count == 0#64 then
    if !decide (buf.toNat ≤ USER_VA_LIMIT) then (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
    else (s.writeReg64 Reg.x0 0#64).advancePC
  else if !s.mem.canWrite buf count.toNat then
    if !s.mem.canWrite buf 1 then (s.writeReg64 Reg.x0 EFAULT_RET).advancePC
    else s.setStatus (.Exception "unmodeled getrandom partial-fault short read")
  else ((s.setMem (s.mem.writeBytes buf (List.replicate count.toNat 0#8))).writeReg64 Reg.x0 count).advancePC

/-- Deterministic executable witness for `execPread64Rel` (zero bytes on `.opaqueFile`). -/
def execPread64Det (s : State) : State :=
  let args := arm64Args s; let mem := s.mem; let os := s.os
  let (rawFd, buf, count, posR) := (args.a0.truncate 32, args.a1, args.a2, args.a3)
  let vaLim := arm64Abi.userVaLimit.toNat
  let ret := SyscallResult.retVal mem os; let trap := SyscallResult.trap mem os
  applySyscallResult s <|
    if posR.slt 0#64 then ret (-EINVAL)
    else match os.fs.lookupFd rawFd with
      | .errno err => ret (-err)
      | .trap msg  => trap msg
      | .ok (fd, desc) =>
        match desc.kind with
        | .oPath => ret (-EBADF)
        | .socket _ => ret (-ESPIPE)
        | .stdio =>
          match os.fs.stdioKindOf fd desc with
          | .pipe | .tty => ret (-ESPIPE)
          | .regFile => if !desc.accMode.canRead then ret (-EBADF) else trap "unmodeled pread64 on regFile stdio fd"
        | .localDir =>
          if !desc.accMode.canRead then ret (-EBADF)
          else if decide (buf.toNat + count.toNat > vaLim) then ret EFAULT_RET
          else if decide (posR.toNat + count.toNat > MAX_LFS_FILESIZE) then ret (-EINVAL)
          else ret (-EISDIR)
        | .localFile | .memfd =>
          if !desc.accMode.canRead then ret (-EBADF)
          else if decide (buf.toNat + count.toNat > vaLim) then ret EFAULT_RET
          else if decide (posR.toNat + count.toNat > MAX_LFS_FILESIZE) then ret (-EINVAL)
          else
            let pos := posR.toNat; let count' := min count.toNat MAX_RW_COUNT
            let chunk := match os.fs.tree.inodes desc.ino with
              | some { content := .opaqueFile sz, .. } => List.replicate (min count' (sz - pos)) 0#8
              | _ => ((os.fs.fdBytes desc).drop pos).take count'
            if mem.canWrite buf chunk.length then
              SyscallResult.retVal (mem.writeBytes buf chunk) os (BitVec.ofNat 64 chunk.length)
            else if !mem.canWrite buf 1 then ret EFAULT_RET
            else trap "unmodeled partial-fault short read"
        | _ => trap "unmodeled non-file fd"

/-- Deterministic executable witness for `execPpollRel` (zero remaining timeout; `-EINTR` on null-timeout socket waits). -/
def execPpollDet (s : State) : State :=
  let args := arm64Args s; let mem := s.mem; let os := s.os
  let (ufds, nfds, tsp, sigmask, sigsetsize) :=
    (args.a0, (args.a1.truncate 32).toNat, args.a2, args.a3, args.a4)
  let vaLim := arm64Abi.userVaLimit.toNat
  let ret := SyscallResult.retVal mem os; let trap := SyscallResult.trap mem os
  let finishTsp (isZero : Bool) (m1 : Memory) (r : BitVec 64) : SyscallResult :=
    if tsp == 0#64 || isZero then SyscallResult.retVal m1 os r
    else if !mem.canWrite tsp 16 then
      if !mem.canWrite tsp 1 then SyscallResult.retVal m1 os r
      else trap "unmodeled ppoll partial tsp writeback fault"
    else SyscallResult.retVal (m1.writeBytes tsp (List.replicate 16 0#8)) os r
  let checkPostTsp (isZero : Bool) : SyscallResult :=
    if sigmask != 0#64 && sigsetsize != 8#64 then ret (-EINVAL)
    else if sigmask != 0#64 then
      if !decide (sigmask.toNat + 8 ≤ 2 ^ 64) || !mem.allPerm (·.r) sigmask 8 then ret EFAULT_RET
      else trap "unmodeled ppoll (non-null sigmask)"
    else if nfds > FsState.maxOpenFds then finishTsp isZero mem (-EINVAL)
    else if nfds == 0 then
      if !decide (ufds.toNat ≤ vaLim) then finishTsp isZero mem EFAULT_RET
      else if isZero then ret 0#64
      else if tsp == 0#64 then trap "unmodeled ppoll (null timeout)"
      else finishTsp false mem 0#64
    else if !decide (ufds.toNat + nfds * 8 ≤ 2 ^ 64) || !mem.allPerm (·.r) ufds (nfds * 8) then
      finishTsp isZero mem EFAULT_RET
    else if !mem.canRead ufds (nfds * 8) then trap "ppoll ufds in lazy-free memory"
    else
      let revErr := if !anyPpollReventsWritable mem ufds nfds then finishTsp isZero mem EFAULT_RET
        else trap "unmodeled ppoll partial revents fault"
      let runRel : SyscallResult :=
        let allRelOk := (List.range nfds).all fun i =>
          let e := ufds + BitVec.ofNat 64 (i * 8); let fd := mem.read32 e; let ev := mem.read16 (e + 4#64)
          fd.slt 0#32 || match os.fs.fds (fd.zeroExtend 64) with
            | none | some { kind := .oPath, .. } => true
            | some { kind := .socket sock, .. } =>
              sock.isPollable && (ev &&& ~~~(POLLIN ||| POLLOUT ||| POLLERR ||| POLLHUP)) == 0#16
            | _ => false
        let hasSock := (List.range nfds).any fun i =>
          let fd := mem.read32 (ufds + BitVec.ofNat 64 (i * 8))
          !fd.slt 0#32 && match os.fs.fds (fd.zeroExtend 64) with
            | some { kind := .socket sock, .. } => sock.isPollable | _ => false
        if allRelOk && hasSock then
          if !allPpollReventsWritable mem ufds nfds then revErr
          else if tsp == 0#64 && !isZero then
            SyscallResult.retVal (writePollRevents mem ufds (List.replicate nfds 0#16)) os (-EINTR)
          else
            let revs := (List.range nfds).map fun i =>
              let fd := mem.read32 (ufds + BitVec.ofNat 64 (i * 8))
              if fd.slt 0#32 then 0#16 else match os.fs.fds (fd.zeroExtend 64) with
                | none | some { kind := .oPath, .. } => POLLNVAL | _ => 0#16
            finishTsp isZero (writePollRevents mem ufds revs) (BitVec.ofNat 64 (revs.countP (· != 0#16)))
        else if tsp == 0#64 then trap "unmodeled ppoll (null timeout)"
        else if !isZero then trap "unmodeled ppoll (non-zero timeout)"
        else trap "unmodeled ppoll"
      if isZero then match evalPpollEntries os.fs mem ufds nfds 0 0 with
        | some (m', cnt) => if !allPpollReventsWritable mem ufds nfds then revErr
          else SyscallResult.retVal m' os (BitVec.ofNat 64 cnt)
        | none => runRel
      else runRel
  applySyscallResult s <|
    if tsp == 0#64 then checkPostTsp false
    else match readTimespec mem tsp with
      | .errno e => ret (-e) | .trap msg => trap msg
      | .ok (tvSec, tvNsec) =>
        if tvSec.slt 0#64 || tvNsec.slt 0#64 || !decide (tvNsec.toNat < NSEC_PER_SEC) then ret (-EINVAL)
        else checkPostTsp (tvSec == 0#64 && tvNsec == 0#64)

/-- Complete 32-syscall deterministic witness table mirroring `Syscall.standardTable`. -/
def standardDetTable : List (BitVec 64 × (State → State)) :=
  [(SYS_READ, execRead), (SYS_WRITE, execWrite), (SYS_READV, execReadv), (SYS_WRITEV, execWritev),
   (SYS_EXIT, execExit), (SYS_EXIT_GROUP, execExit), (SYS_FCNTL, execFcntl), (SYS_IOCTL, execIoctl),
   (SYS_OPENAT, execOpenat), (SYS_CLOSE, execClose), (SYS_LSEEK, execLseek), (SYS_PREAD64, execPread64Det),
   (SYS_FSTAT, execFstat), (SYS_PPOLL, execPpollDet), (SYS_BRK, execBrk), (SYS_MUNMAP, execMunmap),
   (SYS_MREMAP, execMremapDet), (SYS_MMAP, execMmapDet), (SYS_MPROTECT, execMprotect),
   (SYS_MADVISE, execMadvise), (SYS_TKILL, execTkill), (SYS_TGKILL, execTgkill),
   (SYS_SIGALTSTACK, execSigaltstack), (SYS_RT_SIGACTION, execRtSigaction),
   (SYS_RT_SIGPROCMASK, execRtSigprocmask), (SYS_CLOCK_GETTIME, execClockGettimeDet),
   (SYS_GETRANDOM, execGetrandomDet), (SYS_SET_TID_ADDRESS, execSetTidAddress),
   (SYS_FUTEX, execFutex), (SYS_SCHED_GETAFFINITY, execSchedGetaffinityDet),
   (SYS_GETPID, execGetpid), (SYS_GETTID, execGetpid)]

/-- Deterministic executable witness for relational `Syscall.standard`. -/
def execSyscallPureMem (s : State) : State :=
  match standardDetTable.find? (·.1 == s.readReg64 Reg.x8) with
  | some (_, h) => h s
  | none        => s.setStatus (.Exception "unmodeled syscall (svc)")

/-- Deterministic executable single-instruction witness of `Step Program.pureMem`. -/
def evalInstPureMem (inst : Instr) (s : State) : State :=
  match inst with
  | .system false 0#16 => wrapSvcState s (execSyscallPureMem s)
  | _ => execInstPure inst s

/-- Exact single step of `Step Program.pureMem` via `Program.pureMem.fetchMem` (slow reference). -/
def stepPureMemSlow (s : State) : State :=
  if s.status != .Running then s
  else
    match Program.pureMem.fetchMem s.mem s.pc with
    | some inst => evalInstPureMem inst s
    | none => { s with status := .Halted }

/-- Fuel-bounded reference stepper running `stepPureMemSlow` without `PageMem` or compaction. -/
def execUntilPCPureMem (fuel : Nat) (stopPC : BitVec 64) (s : State) : State :=
  match fuel with
  | 0 => s
  | n + 1 =>
    if s.status != .Running || s.pc == stopPC then s
    else execUntilPCPureMem n stopPC (stepPureMemSlow s)

/-- Fast single step of `Step Program.pureMem` updating `PageMem` in `O(1)` on stores and `O(pages)` on `SVC`. -/
def stepPaged (execSegs : Array ExecSeg) (brkStartNat : Nat)
    (icache : Std.HashMap UInt64 (Option Instr))
    (pst : PagedState) : PagedState × Std.HashMap UInt64 (Option Instr) :=
  let s := pst.st
  if s.status != .Running then (pst, icache)
  else
    let (oi, icache') := fetchCached execSegs icache s.mem s.pc
    match oi with
    | none => ({ pst with st := { s with status := .Halted } }, icache')
    | some inst =>
      let s1 := evalInstPureMem inst s
      match inst with
      | .system false 0#16 =>
        let pm' := pst.pm.syncAfterSvc brkStartNat s s1
        ({ st := { s1 with mem := pm'.toMemory }, pm := pm' }, icache')
      | _ =>
        match storeSpan? inst s with
        | none => ({ pst with st := s1 }, icache')
        | some (ea, nbytes) =>
          if s1.status == .Running then
            let pm' := pst.pm.syncSpan s1.mem ea nbytes
            ({ st := { s1 with mem := pm'.toMemory }, pm := pm' }, icache')
          else
            ({ pst with st := s1 }, icache')

/-! ## Passive Allocator & Call-Site Observation under `Program.pureMem` -/

inductive PendingAlloc where
  | none
  | alloc (retPc entrySp : BitVec 64) (size align : Nat)
  | realloc (retPc entrySp oldPtr : BitVec 64) (oldSize align newSize : Nat)

/-- Passive sidecar log recorded during `fastRunPagedWith` without modifying `State`. -/
structure RunLog (α : Type := Unit) where
  sf       : State
  pm       : PageMem
  steps    : Nat
  minSp    : BitVec 64
  allocs   : List Buf
  deallocs : List Buf
  pushes   : List String
  tags     : List String
  custom   : α

def RunLog.pst {α : Type} (log : RunLog α) : PagedState :=
  { st := log.sf, pm := log.pm }

def readAscii (m : Memory) (ptr : BitVec 64) (len : Nat) : String :=
  let bytes := m.readBytes ptr (Nat.min len 256)
  String.ofList (bytes.map fun b => Char.ofNat b.toNat)

/-- Execute `pst0` under `Program.pureMem` in `O(1)` per instruction (starting directly from
    `pst0.pm` with zero upfront memory scan!). -/
def fastRunPagedWith {α : Type} (ctx : ElfCtx) (fuel : Nat)
    (stopPC : BitVec 64 := retAddr) (initCustom : α)
    (observe : State → α → α) (pst0 : PagedState) : RunLog α := Id.run do
  let mut pst : PagedState :=
    { st := compactRegs { pst0.st with mem := pst0.pm.toMemory }, pm := pst0.pm }
  let mut steps : Nat := 0
  let mut minSpNat : Nat := pst.st.sp.toNat
  let mut pend : PendingAlloc := .none
  let mut allocs : Array Buf := #[]
  let mut deallocs : Array Buf := #[]
  let mut pushes : Array String := #[]
  let mut tags : Array String := #[]
  let mut icache := ctx.bootIcache
  let mut custom : α := initCustom
  let brkStartNat := ctx.elf.brkStart.toNat
  while steps < fuel && pst.st.status == .Running && pst.st.pc != stopPC do
    let s := pst.st
    let pc := s.pc
    match pend with
    | .none => pure ()
    | .alloc retPc entrySp sz al =>
      if pc == retPc && s.sp == entrySp then
        let ptr := s.readReg64 .x0
        if ptr != 0#64 then allocs := allocs.push (ptr, sz, al)
        pend := .none
    | .realloc retPc entrySp oldPtr oldSz al newSz =>
      if pc == retPc && s.sp == entrySp then
        let newPtr := s.readReg64 .x0
        if newPtr != 0#64 then
          deallocs := deallocs.push (oldPtr, oldSz, al)
          allocs := allocs.push (newPtr, newSz, al)
        pend := .none
    if pc == ctx.allocAddr || pc == ctx.allocZeroedAddr then
      tags := tags.push "alloc"
      pend := .alloc (s.readReg64 .x30) s.sp (s.readReg64 .x0).toNat (s.readReg64 .x1).toNat
    else if pc == ctx.deallocAddr then
      tags := tags.push "dealloc"
      deallocs := deallocs.push
        (s.readReg64 .x0, (s.readReg64 .x1).toNat, (s.readReg64 .x2).toNat)
    else if pc == ctx.reallocAddr then
      tags := tags.push "alloc"
      tags := tags.push "dealloc"
      pend := .realloc (s.readReg64 .x30) s.sp
        (s.readReg64 .x0) (s.readReg64 .x1).toNat (s.readReg64 .x2).toNat (s.readReg64 .x3).toNat
    if ctx.varintSlowAddr? == some pc then
      tags := tags.push "varint_slow"
    if ctx.decodeErrFrom? == some pc then
      tags := tags.push "decode_error"
    if ctx.decodeErrPush? == some pc then
      tags := tags.push "push"
      let msg := readAscii s.mem (s.readReg64 .x1) (s.readReg64 .x2).toNat
      let fld := readAscii s.mem (s.readReg64 .x3) (s.readReg64 .x4).toNat
      pushes := pushes.push s!"{msg}.{fld}"
    custom := observe s custom
    let (pstNext, icacheNext) := stepPaged ctx.execSegs brkStartNat icache pst
    pst := pstNext
    icache := icacheNext
    steps := steps + 1
    if pst.st.sp.toNat < minSpNat then
      minSpNat := pst.st.sp.toNat
    if (steps &&& 63) == 0 && pst.st.status == .Running && pst.st.pc != stopPC then
      pst := { pst with st := compactRegs pst.st }
  let sf := pst.st
  match pend with
  | .none => pure ()
  | .alloc retPc entrySp sz al =>
    if sf.pc == retPc && sf.sp == entrySp && sf.readReg64 .x0 != 0#64 then
      allocs := allocs.push (sf.readReg64 .x0, sz, al)
  | .realloc retPc entrySp oldPtr oldSz al newSz =>
    if sf.pc == retPc && sf.sp == entrySp && sf.readReg64 .x0 != 0#64 then
      deallocs := deallocs.push (oldPtr, oldSz, al)
      allocs := allocs.push (sf.readReg64 .x0, newSz, al)
  custom := observe sf custom
  return {
    sf       := sf
    pm       := pst.pm
    steps    := steps
    minSp    := BitVec.ofNat 64 minSpNat
    allocs   := allocs.toList
    deallocs := deallocs.toList
    pushes   := pushes.toList
    tags     := tags.toList
    custom   := custom }

/-- Execute `pst0` under `Program.pureMem` without custom observer state. -/
def fastRunPaged (ctx : ElfCtx) (fuel : Nat)
    (stopPC : BitVec 64 := retAddr) (pst0 : PagedState) : RunLog Unit :=
  fastRunPagedWith ctx fuel stopPC () (fun _ _ => ()) pst0

/-! ## Booting `libsignal-cli.elf` to `main` & Calling Subroutines -/

/-- Callee-saved general-purpose registers `x19..x29` with distinct sentinel values. -/
def calleeSaved : List (Reg × BitVec 64) :=
  [Reg.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29].zipIdx.map fun (r, i) =>
    (r, 0x5a5a000000000000#64 + BitVec.ofNat 64 i)

/-- Prepare a subroutine call state from `baseSt`. -/
def prepCall (ctx : ElfCtx) (baseSt : State) (entryPc : BitVec 64)
    (regVals : List (Reg × BitVec 64))
    (ret : BitVec 64 := retAddr) (spVal : BitVec 64 := ctx.callSp) : State :=
  let sBase : State :=
    { baseSt with
      regs   := RegFile.empty
      vregs  := VRegFile.empty
      sp     := spVal
      pc     := entryPc
      pstate := PState.zero
      fpsr   := 0#32
      os     := { baseSt.os with trace := [] }
      status := .Running }
  let sWithRet := sBase.writeReg64 .x30 ret
  let sWithCs := calleeSaved.foldl (fun acc (r, v) => acc.writeReg64 r v) sWithRet
  regVals.foldl (fun acc (r, v) => acc.writeReg64 r v) sWithCs

/-- Prepare a `PagedState` subroutine call in `O(1)` (`0` memory scans). -/
def prepPagedCall (ctx : ElfCtx) (pst : PagedState) (entryPc : BitVec 64)
    (regVals : List (Reg × BitVec 64))
    (ret : BitVec 64 := retAddr) (spVal : BitVec 64 := ctx.callSp) : PagedState :=
  { st := prepCall ctx { pst.st with mem := pst.pm.toMemory } entryPc regVals ret spVal
    pm := pst.pm }

/-- Whether a subroutine returned normally to `retAddr` preserving `sp`, `tpidrEl0`, and `x19..x29`. -/
def framed (s0 sf : State) (ret : BitVec 64 := retAddr) : Bool :=
  sf.pc == ret &&
  sf.status == .Running &&
  sf.sp == s0.sp &&
  sf.tpidrEl0 == s0.tpidrEl0 &&
  calleeSaved.all (fun (r, _) => sf.readReg64 r == s0.readReg64 r)

/-- Multiset equality of buffer lists (`allocs = deallocs + live`). -/
def sameBufs (xs ys : List Buf) : Bool :=
  xs.length == ys.length && xs.all (fun b => xs.count b == ys.count b)

/-- Allocate a real `mallocng`-owned heap block of `(size, align)` via `__rust_alloc` under
    `Program.pureMem` in `O(1)` (`returning dangling align` when `size == 0`). -/
def allocRawPaged (ctx : ElfCtx) (pst : PagedState) (size align : Nat) : PagedState × BitVec 64 :=
  if size == 0 then
    (pst, BitVec.ofNat 64 align)
  else
    let pCall := prepPagedCall ctx pst ctx.allocAddr
      [(.x0, BitVec.ofNat 64 size), (.x1, BitVec.ofNat 64 align)]
    let log := fastRunPaged ctx 50000 retAddr pCall
    let ptr := log.sf.readReg64 .x0
    let pst' : PagedState :=
      { st := compactRegs
          { pst.st with
            mem       := log.pm.toMemory
            exclFails := log.sf.exclFails
            os        := { pst.st.os with
              brk          := log.sf.brk
              physMemAvail := log.sf.physMemAvail } }
        pm := log.pm }
    (pst', ptr)

/-- Allocate a real `mallocng`-owned buffer of capacity `cap` (with `align`), writing `bytes` at `ptr`. -/
def allocBufPaged (ctx : ElfCtx) (pst : PagedState) (cap : Nat) (bytes : List (BitVec 8))
    (align : Nat := 1) : PagedState × BitVec 64 :=
  let (pst1, ptr) := allocRawPaged ctx pst cap align
  if cap == 0 || bytes.isEmpty then (pst1, ptr)
  else (pst1.writeBytes ptr bytes, ptr)

/-- Construct initial `PageMem` from writable ELF segments and initial stack frame in `O(rwSegs)`. -/
def buildInitPageMem (frozenSegs rwSegs : Array FrozenSeg) (stackRegion : Snapshot.Region)
    (stackBaseNat stackTopNat : Nat) : PageMem := Id.run do
  let mut pages : Std.HashMap UInt64 (ByteArray × ByteArray) := {}
  for seg in rwSegs do
    let nPages := seg.byteLen / 4096
    for p in [0:nPages] do
      let pg := (seg.base / 4096) + p
      let offBase := p * 4096
      let mut ps := ByteArray.emptyWithCapacity 4096
      let mut vs := ByteArray.emptyWithCapacity 4096
      for i in [0:4096] do
        let segOff := offBase + i
        let vm : LinuxVmMeta := { lazyFree := false, anon := if segOff < seg.nonAnonLen then false else true }
        ps := ps.push (encodeCellPerm (some (some (seg.perm, vm))))
        vs := vs.push (seg.bytes.get! segOff)
      pages := pages.insert (UInt64.ofNat pg) (ps, vs)
  let pm0 : PageMem :=
    { pages := pages, stackBase := stackBaseNat, stackTop := stackTopNat, frozenSegs := frozenSegs }
  return pm0.writeBytes stackRegion.start stackRegion.bytes

/-- Load `.GeneratedLean/GeneratedLean/LibsignalCliBinPlacement.bin`, validate `ElfImage.WellFormed`,
    boot `_start` (`elf.entry`) to `main` under `Program.pureMem`, map caller scratch windows,
    and pre-warm `mallocng` with one 64-byte alloc/free pair so `bootPaged` starts clean and warm. -/
def loadCtx (path : System.FilePath := cliBinPath) : IO ElfCtx := do
  let ba ← IO.FS.readBinFile path
  let (elf, syms, frozenSegs, rwSegs, execSegs) ←
    match parseElfByteArray ba with
    | .ok res => pure res
    | .error e => throw (IO.userError e)
  let some mainAddr := syms.get? "main"
    | throw (IO.userError "ElfRunner.loadCtx: `main` symbol missing in ELF")
  let some allocAddr := syms.get? "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
    | throw (IO.userError "ElfRunner.loadCtx: `__rust_alloc` missing in ELF")
  let some deallocAddr := syms.get? "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
    | throw (IO.userError "ElfRunner.loadCtx: `__rust_dealloc` missing in ELF")
  let some reallocAddr := syms.get? "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc"
    | throw (IO.userError "ElfRunner.loadCtx: `__rust_realloc` missing in ELF")
  let some allocZeroedAddr := syms.get? "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed"
    | throw (IO.userError "ElfRunner.loadCtx: `__rust_alloc_zeroed` missing in ELF")
  let inputs : ProcessInputs :=
    { init :=
      { stackTop     := defaultStackTop
        stackSize    := defaultStackSize
        physMemAvail := 2 ^ 30
        auxv         := { hwcap := 0x2319fb#64 } } }
  let cpu : CpuProfile :=
    { CpuProfile.armv8_1 with
      aes := true
      pmull := true
      sha1 := true
      sha256 := true
      sha512 := true
      sha3 := true }
  let sRaw ←
    match elf.loadState inputs cpu with
    | .ok st => pure st
    | .error e => throw (IO.userError s!"ElfRunner.loadCtx: loadState failed: {e}")
  let (_, stackRegion) ←
    match buildInitialStack elf inputs with
    | .ok sr => pure sr
    | .error e => throw (IO.userError s!"ElfRunner.loadCtx: buildInitialStack failed: {e}")
  let stackTopNat := inputs.init.stackTop.toNat
  let stackBaseNat := stackTopNat - inputs.init.stackSize
  let pmInit := buildInitPageMem frozenSegs rwSegs stackRegion stackBaseNat stackTopNat
  let mut pst : PagedState := { st := { sRaw with mem := pmInit.toMemory }, pm := pmInit }
  let mut icache : Std.HashMap UInt64 (Option Instr) := {}
  let mut bootSteps : Nat := 0
  let mut minSpNat : Nat := pst.st.sp.toNat
  let brkStartNat := elf.brkStart.toNat
  while bootSteps < 200000 && pst.st.status == .Running && pst.st.pc != mainAddr do
    let (pstNext, icacheNext) := stepPaged execSegs brkStartNat icache pst
    pst := pstNext
    icache := icacheNext
    bootSteps := bootSteps + 1
    if pst.st.sp.toNat < minSpNat then minSpNat := pst.st.sp.toNat
    if (bootSteps &&& 63) == 0 && pst.st.status == .Running && pst.st.pc != mainAddr then
      pst := { pst with st := compactRegs pst.st }
  unless pst.st.status == .Running && pst.st.pc == mainAddr do
    throw (IO.userError s!"ElfRunner.loadCtx: failed to reach `main` under Program.pureMem (steps={bootSteps}, pc={pst.st.pc.toHex}, status={repr pst.st.status})")
  let pmWithScratch :=
    (pst.pm.mapZeroAligned scratchLoBase.toNat scratchLoLen).mapZeroAligned scratchHiBase.toNat scratchHiLen
  let sWithScratch := compactRegs { pst.st with mem := pmWithScratch.toMemory }
  let pstScratch : PagedState := { st := sWithScratch, pm := pmWithScratch }
  let callSp := (sWithScratch.sp - 0x1000#64) &&& 0xfffffffffffffff0#64
  let rwSegBounds : Array (Nat × Nat) := rwSegs.map fun r => (r.base, r.byteLen)
  let ctx0 : ElfCtx :=
    { elf             := elf
      syms            := syms
      frozenSegs      := frozenSegs
      rwSegBounds     := rwSegBounds
      execSegs        := execSegs
      bootIcache      := icache
      stackBaseNat    := stackBaseNat
      stackTopNat     := stackTopNat
      minBootSpNat    := Nat.min minSpNat callSp.toNat
      bootPeakBrkNat  := sWithScratch.brk.toNat
      bootPaged       := pstScratch
      bootState       := sWithScratch
      callSp          := callSp
      allocAddr       := allocAddr
      deallocAddr     := deallocAddr
      reallocAddr     := reallocAddr
      allocZeroedAddr := allocZeroedAddr
      varintSlowAddr? := syms.get? "_RINvNtNtCslxaXlBbp2xk_5prost8encoding6varint18decode_varint_slowQRShECs9vWyNfiRYgx_4spqr"
      decodeErrFrom?  := syms.get? "_RNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4from"
      decodeErrPush?  := syms.get? "_RNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4push" }
  -- Pre-warm `mallocng` with one 64-byte alloc + dealloc in O(1) via `PagedState`
  let (pstAlloc, warmPtr) := allocRawPaged ctx0 pstScratch 64 8
  let pFree := prepPagedCall ctx0 pstAlloc deallocAddr [(.x0, warmPtr), (.x1, 64#64), (.x2, 8#64)]
  let logFree := fastRunPaged ctx0 50000 retAddr pFree
  let warmState := compactRegs
    { pstAlloc.st with
      mem       := logFree.pm.toMemory
      exclFails := logFree.sf.exclFails
      os        := { pstAlloc.st.os with
        brk          := logFree.sf.brk
        physMemAvail := logFree.sf.physMemAvail } }
  let bootPaged : PagedState := { st := warmState, pm := logFree.pm }
  return { ctx0 with
    bootPeakBrkNat := Nat.max ctx0.bootPeakBrkNat warmState.brk.toNat
    bootPaged      := bootPaged
    bootState      := warmState }

end CryptoVerification.ElfRunner
