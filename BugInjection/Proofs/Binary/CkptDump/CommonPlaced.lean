/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.RadixMemLine
public import BugInjection.Proofs.Spec.CliExec.TreePatch
public import BugInjection.Proofs.Spec.CliExec.FastFs
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.FastEvalAbortCore
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public import BugInjection.Proofs.Spec.CliExec.PrebuildPlaced
public import BugInjection.Proofs.Spec.CliExec.PartialFastState
public import BugInjection.Proofs.Spec.CliExec.PartialEvalCore
public import BugInjection.Proofs.Spec.CliExec.PartialCkptCore
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall
public import BugInjection.Proofs.Spec.CliExec.Reloc.ExecStep

/-!
# Placed Checkpoint Serializer, ELF Symbol Reader, and Adaptive Stepper

Computable serializers inverse to `CkptMacro` and `PartialCkptMacro`, raw ELF64 `.symtab` lookup,
a minimal JSON parser, Stage-1 hook configuration / shadow execution helpers, and adaptive
binary-doubling chunk selection under hook-free `Program.pureMem` (both concrete `FastState` and
partial/relocatable-`mmap` `PartialFastState`), shared by `CkptDump.BasePlaced` and
`CkptDump.RunPlaced`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.CkptDump.CommonPlaced

open Arm64 Arm64.Process
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (BinTree Cell FastRegs Line64 btGet btSet)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.TreePatch (TreePatch applyTreePatch applyLineUpdates)
open Symbolic.BugInjection.Proofs.CliExec.FastFs (FastFs)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (MallocngCallAddrs PrebuiltElfPlaced
  StepEntryPlaced fastEvalInstPlaced fastRunPow2CachedPlacedCore fastStepPlaced
  fastStepPlacedCore lookupStepEntryPlaced progPlacedDepth progPlacedWordBound)
open Symbolic.BugInjection.Proofs.CliExec.FastEvalAbortCore (AbortSigState fastEvalInstAbort
  fastEvalInstAbortSig fastRunPow2CachedPlacedAbortSig fastStepCachedPlacedAbortSig)
open Symbolic.BugInjection.Proofs.CliExec.PrebuildPlaced (prebuildElfPlaced)
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState (ByteTag ByteTag8 LineTag
  MmapRegion PartialFastState RegTag VRegTag)
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState.PartialFastState (HookMemWrite
  ResolvedAddr)
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalCore (fastEvalInstPartial
  fastRunExactPartial fastRunPow2CachedPartial fastStepCachedPartial fastStepPartial)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (RegionInfo RelocMeta RelocState)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall (RelocAbortSigState)
open BugInjection.Proofs.Spec.CliExec.Reloc.ExecStep (
  relocForkStep relocRunPow2Cached relocRunPow2CachedAbortSig relocStepCached
  relocStepCachedAbortSig
)

def hexDigitLower (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat ('0'.toNat + d)
  else Char.ofNat ('a'.toNat + (d - 10))

def hexDigitUpper (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat ('0'.toNat + d)
  else Char.ofNat ('A'.toNat + (d - 10))

partial def natToHexLowerAux (n : Nat) (acc : List Char) : List Char :=
  let d := hexDigitLower (n % 16)
  let q := n / 16
  if q == 0 then d :: acc else natToHexLowerAux q (d :: acc)

def fmtBv64Lit (v : BitVec 64) : String :=
  "0x" ++ String.ofList (natToHexLowerAux v.toNat []) ++ "#64"

def fmtBv32Lit (v : BitVec 32) : String :=
  "0x" ++ String.ofList (natToHexLowerAux v.toNat []) ++ "#32"

def pushAscii (buf : ByteArray) (s : String) : ByteArray :=
  buf ++ s.toByteArray

def pushByteHexLower (buf : ByteArray) (b : UInt8) : ByteArray :=
  let n := b.toNat
  let hi := (hexDigitLower (n / 16)).toNat.toUInt8
  let lo := (hexDigitLower (n % 16)).toNat.toUInt8
  (buf.push hi).push lo

def bytesToHexLower (bs : List (BitVec 8)) : String := Id.run do
  let mut buf := ByteArray.emptyWithCapacity (bs.length * 2)
  for b in bs do
    buf := pushByteHexLower buf b.toNat.toUInt8
  return String.fromUTF8! buf

def byteArrayToBvList (ba : ByteArray) : List (BitVec 8) := Id.run do
  let mut acc : List (BitVec 8) := []
  let n := ba.size
  for idx in [0:n] do
    let b := ba.get! (n - 1 - idx)
    acc := BitVec.ofNat 8 b.toNat :: acc
  return acc

/-- Splits a UTF-8 `ByteArray` into chunks of at least `chunkBytes` bytes at UTF-8 codepoint boundaries. -/
def splitUtf8Chunks (ba : ByteArray) (chunkBytes : Nat := 200) : List String := Id.run do
  if ba.size == 0 then
    return [""]
  let mut out : Array String := #[]
  let mut start : Nat := 0
  while start < ba.size do
    let mut stop := Nat.min (start + chunkBytes) ba.size
    while stop < ba.size && (ba.get! stop &&& 0xc0) == 0x80 do
      stop := stop + 1
    out := out.push (String.fromUTF8! (ba.extract start stop))
    start := stop
  return out.toList

def jsonEscape (s : String) : String := Id.run do
  let ba := s.toByteArray
  let mut buf := ByteArray.emptyWithCapacity (ba.size + 16)
  buf := buf.push '"'.toNat.toUInt8
  for idx in [0:ba.size] do
    let b := ba.get! idx
    if b == '"'.toNat.toUInt8 then
      buf := (buf.push '\\'.toNat.toUInt8).push '"'.toNat.toUInt8
    else if b == '\\'.toNat.toUInt8 then
      buf := (buf.push '\\'.toNat.toUInt8).push '\\'.toNat.toUInt8
    else if b == 10 then
      buf := (buf.push '\\'.toNat.toUInt8).push 'n'.toNat.toUInt8
    else if b == 13 then
      buf := (buf.push '\\'.toNat.toUInt8).push 'r'.toNat.toUInt8
    else if b == 9 then
      buf := (buf.push '\\'.toNat.toUInt8).push 't'.toNat.toUInt8
    else if b.toNat < 0x20 then
      let n := b.toNat
      buf := pushAscii buf ("\\u00" ++ String.ofList [hexDigitUpper (n / 16), hexDigitUpper (n % 16)])
    else
      buf := buf.push b
  buf := buf.push '"'.toNat.toUInt8
  return String.fromUTF8! buf

def jsonStrArray (xs : List String) : String :=
  "[" ++ String.intercalate ", " (xs.map jsonEscape) ++ "]"

def leanQuoteStr (s : String) : String :=
  jsonEscape s

def fmtLeanStrList (elemIndent closeIndent : String) (xs : List String) : String :=
  match xs with
  | [] => "[]"
  | _ =>
    let items := String.intercalate ",\n" (xs.map fun x => elemIndent ++ leanQuoteStr x)
    "[\n" ++ items ++ "\n" ++ closeIndent ++ "]"

def baReadU16LE (ba : ByteArray) (off : Nat) : Nat :=
  (ba.get! off).toNat + ((ba.get! (off + 1)).toNat <<< 8)

def baReadU32LE (ba : ByteArray) (off : Nat) : Nat :=
  baReadU16LE ba off + (baReadU16LE ba (off + 2) <<< 16)

def baReadU64LE (ba : ByteArray) (off : Nat) : Nat :=
  baReadU32LE ba off + (baReadU32LE ba (off + 4) <<< 32)

def baReadCString (ba : ByteArray) (start limit : Nat) : String := Id.run do
  let mut endPos := start
  while endPos < limit && ba.get! endPos != 0 do
    endPos := endPos + 1
  return String.fromUTF8! (ba.extract start endPos)

/-- Extracts all defined (`st_shndx ≠ 0`) symbols from ELF64 `SHT_SYMTAB`, including `STB_LOCAL`
entries below `sh_info` (needed for internal Rust statics `STORAGE.0` and `TOKEN`). -/
def extractAllDefinedElfSyms (ba : ByteArray) : Except String (Array (String × BitVec 64)) := do
  if ba.size < 64 then
    throw "extractAllDefinedElfSyms: ELF shorter than 64 bytes"
  let eShoff := baReadU64LE ba 40
  let eShentsize := baReadU16LE ba 58
  let eShnum := baReadU16LE ba 60
  if eShentsize != 64 || eShoff + eShnum * 64 > ba.size then
    throw s!"extractAllDefinedElfSyms: invalid section header table (shentsize={eShentsize}, shnum={eShnum})"
  let mut symShIdx? : Option Nat := none
  for i in [0:eShnum] do
    let shOff := eShoff + i * 64
    if baReadU32LE ba (shOff + 4) == 2 then
      symShIdx? := some i
  let some symIdx := symShIdx?
    | throw "extractAllDefinedElfSyms: missing SHT_SYMTAB section"
  let symSh := eShoff + symIdx * 64
  let symOff := baReadU64LE ba (symSh + 24)
  let symSize := baReadU64LE ba (symSh + 32)
  let strIdx := baReadU32LE ba (symSh + 40)
  let symEnt := baReadU64LE ba (symSh + 56)
  if symEnt != 24 || symOff + symSize > ba.size || strIdx >= eShnum then
    throw "extractAllDefinedElfSyms: malformed SHT_SYMTAB bounds"
  let strSh := eShoff + strIdx * 64
  let strOff := baReadU64LE ba (strSh + 24)
  let strSize := baReadU64LE ba (strSh + 32)
  if strOff + strSize > ba.size then
    throw "extractAllDefinedElfSyms: malformed SHT_STRTAB bounds"
  let nSyms := symSize / 24
  let mut out : Array (String × BitVec 64) := #[]
  for idx in [1:nSyms] do
    let entOff := symOff + idx * 24
    let stName := baReadU32LE ba entOff
    let stShndx := baReadU16LE ba (entOff + 6)
    let stValue := baReadU64LE ba (entOff + 8)
    if stShndx != 0 && stName < strSize then
      let nm := baReadCString ba (strOff + stName) (strOff + strSize)
      if !nm.isEmpty then
        out := out.push (nm, BitVec.ofNat 64 stValue)
  return out

def lookupUniqueSym (allSyms : Array (String × BitVec 64)) (target : String) :
    Except String (BitVec 64) := do
  let mut hits : Array (BitVec 64) := #[]
  for (nm, va) in allSyms do
    if nm == target then
      hits := hits.push va
  if hits.size == 1 then
    return hits[0]!
  else if hits.isEmpty then
    throw s!"lookupUniqueSym: symbol '{target}' not found in ELF .symtab"
  else
    throw s!"lookupUniqueSym: symbol '{target}' is ambiguous ({hits.size} definitions in .symtab)"

/-- Minimal JSON value type for parsing `link.json` and chunk plans without `Lean.Data.Json` imports. -/
inductive MiniJson where
  | null
  | bool (b : Bool)
  | nat (n : Nat)
  | str (s : String)
  | arr (xs : Array MiniJson)
  | obj (kvs : Array (String × MiniJson))
  deriving Inhabited

def skipWs (ba : ByteArray) (i : Nat) : Nat := Id.run do
  let mut p := i
  while p < ba.size do
    let b := ba.get! p
    if b == 32 || b == 9 || b == 10 || b == 13 then p := p + 1
    else break
  return p

def parseJsonStr (ba : ByteArray) (pos : Nat) : Except String (String × Nat) := do
  if pos >= ba.size || ba.get! pos != '"'.toNat.toUInt8 then
    throw s!"parseJsonStr: expected '\"' at byte {pos}"
  let mut p := pos + 1
  let mut buf := ByteArray.empty
  while p < ba.size do
    let b := ba.get! p
    if b == '"'.toNat.toUInt8 then
      return (String.fromUTF8! buf, p + 1)
    else if b == '\\'.toNat.toUInt8 then
      if p + 1 >= ba.size then throw "parseJsonStr: truncated escape"
      let esc := ba.get! (p + 1)
      if esc == '"'.toNat.toUInt8 || esc == '\\'.toNat.toUInt8 || esc == '/'.toNat.toUInt8 then
        buf := buf.push esc; p := p + 2
      else if esc == 'n'.toNat.toUInt8 then buf := buf.push 10; p := p + 2
      else if esc == 'r'.toNat.toUInt8 then buf := buf.push 13; p := p + 2
      else if esc == 't'.toNat.toUInt8 then buf := buf.push 9; p := p + 2
      else throw s!"parseJsonStr: unsupported JSON escape at byte {p}"
    else
      buf := buf.push b
      p := p + 1
  throw "parseJsonStr: unterminated string"

partial def parseMiniJsonAt (ba : ByteArray) (pos0 : Nat) : Except String (MiniJson × Nat) := do
  let pos := skipWs ba pos0
  if pos >= ba.size then
    throw "parseMiniJson: unexpected EOF"
  let b := ba.get! pos
  if b == '"'.toNat.toUInt8 then
    let (s, p') ← parseJsonStr ba pos
    return (.str s, p')
  else if b == '{'.toNat.toUInt8 then
    let mut p := skipWs ba (pos + 1)
    let mut kvs : Array (String × MiniJson) := #[]
    if p < ba.size && ba.get! p == '}'.toNat.toUInt8 then
      return (.obj kvs, p + 1)
    while p < ba.size do
      let (k, p1) ← parseJsonStr ba (skipWs ba p)
      let pColon := skipWs ba p1
      if pColon >= ba.size || ba.get! pColon != ':'.toNat.toUInt8 then
        throw s!"parseMiniJson: expected ':' after key '{k}'"
      let (v, p2) ← parseMiniJsonAt ba (pColon + 1)
      kvs := kvs.push (k, v)
      let pNext := skipWs ba p2
      if pNext < ba.size && ba.get! pNext == ','.toNat.toUInt8 then
        p := pNext + 1
      else if pNext < ba.size && ba.get! pNext == '}'.toNat.toUInt8 then
        return (.obj kvs, pNext + 1)
      else
        throw s!"parseMiniJson: expected ',' or '}}' at byte {pNext}"
    throw "parseMiniJson: unterminated object"
  else if b == '['.toNat.toUInt8 then
    let mut p := skipWs ba (pos + 1)
    let mut xs : Array MiniJson := #[]
    if p < ba.size && ba.get! p == ']'.toNat.toUInt8 then
      return (.arr xs, p + 1)
    while p < ba.size do
      let (v, p1) ← parseMiniJsonAt ba p
      xs := xs.push v
      let pNext := skipWs ba p1
      if pNext < ba.size && ba.get! pNext == ','.toNat.toUInt8 then
        p := pNext + 1
      else if pNext < ba.size && ba.get! pNext == ']'.toNat.toUInt8 then
        return (.arr xs, pNext + 1)
      else
        throw s!"parseMiniJson: expected ',' or ']' at byte {pNext}"
    throw "parseMiniJson: unterminated array"
  else if '0'.toNat.toUInt8 ≤ b && b ≤ '9'.toNat.toUInt8 then
    let mut p := pos
    let mut acc : Nat := 0
    while p < ba.size do
      let d := ba.get! p
      if '0'.toNat.toUInt8 ≤ d && d ≤ '9'.toNat.toUInt8 then
        acc := acc * 10 + (d.toNat - '0'.toNat)
        p := p + 1
      else break
    return (.nat acc, p)
  else if pos + 4 ≤ ba.size && String.fromUTF8! (ba.extract pos (pos + 4)) == "true" then
    return (.bool true, pos + 4)
  else if pos + 5 ≤ ba.size && String.fromUTF8! (ba.extract pos (pos + 5)) == "false" then
    return (.bool false, pos + 5)
  else if pos + 4 ≤ ba.size && String.fromUTF8! (ba.extract pos (pos + 4)) == "null" then
    return (.null, pos + 4)
  else
    throw s!"parseMiniJson: unexpected token at byte {pos}"

def MiniJson.field? (j : MiniJson) (key : String) : Option MiniJson :=
  match j with
  | .obj kvs => (kvs.find? (fun (k, _) => k == key)).map Prod.snd
  | _ => none

/-- Parses `link.json` bytes into `(base, stubs)`, relocating each stub entry to `(externName, base + off)`. -/
def parseLinkJsonStubs (ba : ByteArray) : Except String (Nat × List (String × Nat)) := do
  let (root, _) ← parseMiniJsonAt ba 0
  let some (.nat base) := root.field? "base"
    | throw "parseLinkJsonStubs: missing integer 'base' field in link.json"
  let some (.arr stubsArr) := root.field? "stubs"
    | throw "parseLinkJsonStubs: missing array 'stubs' field in link.json"
  let mut out : Array (String × Nat) := #[]
  for item in stubsArr do
    let some (.str ext) := item.field? "extern"
      | throw "parseLinkJsonStubs: stub entry missing string 'extern'"
    let some (.nat off) := item.field? "off"
      | throw s!"parseLinkJsonStubs: stub '{ext}' missing integer 'off'"
    out := out.push (ext, base + off)
  return (base, out.toList)

def defaultLinkJsonPath (elfPath : String) : String :=
  let p := System.FilePath.mk elfPath
  match p.parent with
  | some dir => (dir / "link.json").toString
  | none => "link.json"

def extractOptFlag (flag : String) : List String → Option String × List String
  | [] => (none, [])
  | f :: v :: rest =>
    if f == flag then (some v, rest)
    else
      let (found, tail) := extractOptFlag flag (v :: rest)
      (found, f :: tail)
  | [x] => (none, [x])

def extractBoolFlag (flag : String) : List String → Bool × List String
  | [] => (false, [])
  | f :: rest =>
    if f == flag then (true, rest)
    else
      let (found, tail) := extractBoolFlag flag rest
      (found, f :: tail)

/-- Mangled `STB_LOCAL` `.symtab` name of `LibsignalSpqrV1.tokenStorageName` (`STORAGE.0`). -/
def mangledTokStorageSym : String :=
  "_RNvNtNtNtNtCs8JFVmrO4JRH_4spqr8encoding2gf17check_accelerated15use_accelerated7STORAGE.0"

/-- Mangled `STB_LOCAL` `.symtab` name of `LibsignalSpqrV1.tokenName` (`TOKEN`). -/
def mangledTokSym : String :=
  "_RNvNtNtNtCs8JFVmrO4JRH_4spqr8encoding2gf17check_accelerated5TOKEN"

/-- Loads `<elf-path>` (ignoring optional `<link.json>` under hook-free `Program.pureMem`) and
constructs `PrebuiltElfPlaced`. -/
def prebuildPlacedFromPaths (elfPath _linkJsonPath : String) :
    IO (ElfImage × BitVec 64 × BitVec 64 × PrebuiltElfPlaced) := do
  let elfBa ← IO.FS.readBinFile elfPath
  let elf ← match ElfImage.parse (byteArrayToBvList elfBa) with
    | .ok e => pure e
    | .error msg => throw (IO.userError s!"ElfImage.parse failed on {elfPath}: {msg}")
  let allSyms := match extractAllDefinedElfSyms elfBa with
    | .ok s => s
    | .error _ => #[]
  let optSym (nm : String) : BitVec 64 :=
    match lookupUniqueSym allSyms nm with
    | .ok va => va
    | .error _ => 0#64
  let tokStorageAddr := optSym mangledTokStorageSym
  let tokOnceAddr := optSym mangledTokSym
  let callocAddr := optSym "calloc"
  let mallocAddr := optSym "malloc"
  let freeAddr := optSym "free"
  let addrs : MallocngCallAddrs := {
    callocAddr     := callocAddr
    callocSentinel := if callocAddr == 0#64 then 0#64 else callocAddr + 1#64
    mallocAddr     := mallocAddr
    mallocSentinel := if mallocAddr == 0#64 then 0#64 else mallocAddr + 1#64
    freeAddr       := freeAddr
    freeSentinel   := if freeAddr == 0#64 then 0#64 else freeAddr + 1#64
  }
  let pb ← match prebuildElfPlaced elf addrs .empty with
    | some p => pure p
    | none =>
      throw (IO.userError s!"prebuildElfPlaced failed on {elfPath}")
  return (elf, tokStorageAddr, tokOnceAddr, pb)

def hexNibVal? (b : UInt8) : Option Nat :=
  let c := b.toNat
  if '0'.toNat ≤ c && c ≤ '9'.toNat then some (c - '0'.toNat)
  else if 'a'.toNat ≤ c && c ≤ 'f'.toNat then some (c - 'a'.toNat + 10)
  else if 'A'.toNat ≤ c && c ≤ 'F'.toNat then some (c - 'A'.toNat + 10)
  else none

def hexToBvList (s : String) : Except String (List (BitVec 8)) := do
  let ba := s.toByteArray
  if ba.size % 2 != 0 then
    throw s!"hexToBvList: odd hex string length ({ba.size})"
  let n := ba.size / 2
  let mut acc : List (BitVec 8) := []
  for idx in [0:n] do
    let revIdx := n - 1 - idx
    let some hi := hexNibVal? (ba.get! (2 * revIdx))
      | throw s!"hexToBvList: invalid hex byte at {2 * revIdx}"
    let some lo := hexNibVal? (ba.get! (2 * revIdx + 1))
      | throw s!"hexToBvList: invalid hex byte at {2 * revIdx + 1}"
    acc := BitVec.ofNat 8 (16 * hi + lo) :: acc
  return acc

/-- Loads `<elf-path>` directly under hook-free `Program.pureMem` and constructs
`PrebuiltElfPlaced` at `addrs := {}` and empty hooks. -/
def prebuildDirectFromElfPath (elfPath : String) :
    IO (ElfImage × PrebuiltElfPlaced) := do
  let elfBa ← IO.FS.readBinFile elfPath
  let bytes := byteArrayToBvList elfBa
  let elf ← match ElfImage.parse bytes with
    | .ok e => pure e
    | .error msg => throw (IO.userError s!"ElfImage.parse failed on {elfPath}: {msg}")
  let pb ← match prebuildElfPlaced elf {} .empty with
    | some p => pure p
    | none => throw (IO.userError s!"prebuildElfPlaced (direct-ELF) failed on {elfPath}")
  return (elf, pb)

def encodeOptPermByte (cp : Option (Perm × LinuxVmMeta)) : UInt8 :=
  match cp with
  | none => '-'.toNat.toUInt8
  | some (p, v) =>
    let code :=
      (if p.r then 1 else 0) +
      (if p.w then 2 else 0) +
      (if p.x then 4 else 0) +
      (if v.lazyFree then 8 else 0) +
      (if v.anon then 16 else 0)
    ('A'.toNat + code).toUInt8

partial def encodeLine64Rec (buf : ByteArray) : Line64 → ByteArray
  | .empty => buf.push 'E'.toNat.toUInt8
  | .branch l r =>
    let b1 := buf.push 'B'.toNat.toUInt8
    let b2 := encodeLine64Rec b1 l
    encodeLine64Rec b2 r
  | .twig j (cp, bv) =>
    let b1 := pushAscii (buf.push 'T'.toNat.toUInt8) (toString j ++ ";")
    let b2 := b1.push (encodeOptPermByte cp)
    pushByteHexLower b2 bv.toNat.toUInt8

def encodeLine64ToBuf (buf : ByteArray) (ln : Line64) : ByteArray := Id.run do
  match btGet 6 ln 0 with
  | some (cp, _) =>
    let mut uniform := true
    let mut allZero := true
    let mut built : Line64 := .empty
    for j in [0:64] do
      match btGet 6 ln j with
      | some (cpj, bvj) =>
        if cpj != cp then
          uniform := false
        if bvj != 0#8 then
          allZero := false
        built := btSet 6 built j (cpj, bvj)
      | none =>
        uniform := false
    if uniform && built == ln then
      let pByte := encodeOptPermByte cp
      if allZero then
        return (buf.push 'Z'.toNat.toUInt8).push pByte
      else
        let mut out := (buf.push 'F'.toNat.toUInt8).push pByte
        for j in [0:64] do
          match btGet 6 ln j with
          | some (_, bvj) => out := pushByteHexLower out bvj.toNat.toUInt8
          | none => pure ()
        return out
  | none => pure ()
  return encodeLine64Rec buf ln

partial def encodeLineTreeToBuf (buf : ByteArray) : BinTree Line64 → ByteArray
  | .empty => buf.push 'E'.toNat.toUInt8
  | .branch l r =>
    let b1 := buf.push 'B'.toNat.toUInt8
    let b2 := encodeLineTreeToBuf b1 l
    encodeLineTreeToBuf b2 r
  | .twig k ln =>
    let b1 := pushAscii (buf.push 'L'.toNat.toUInt8) (toString k ++ ";")
    encodeLine64ToBuf b1 ln

def encodeLineTree (t : BinTree Line64) (chunkBytes : Nat := 200) : List String :=
  splitUtf8Chunks (encodeLineTreeToBuf ByteArray.empty t) chunkBytes

partial def encodeHooksToBuf (buf : ByteArray) : BinTree String → ByteArray
  | .empty => buf.push 'E'.toNat.toUInt8
  | .branch l r =>
    let b1 := buf.push 'B'.toNat.toUInt8
    let b2 := encodeHooksToBuf b1 l
    encodeHooksToBuf b2 r
  | .twig k nm =>
    let nmBytes := nm.toByteArray
    let hdr := pushAscii (buf.push 'H'.toNat.toUInt8)
      (toString k ++ ";" ++ toString nmBytes.size ++ ";")
    hdr ++ nmBytes

def encodeHooks (t : BinTree String) (chunkBytes : Nat := 200) : List String :=
  splitUtf8Chunks (encodeHooksToBuf ByteArray.empty t) chunkBytes

partial def encodeRegTreeToBuf {w : Nat} (buf : ByteArray) : BinTree (BitVec w) → ByteArray
  | .empty => buf.push 'E'.toNat.toUInt8
  | .branch l r =>
    let b1 := buf.push 'B'.toNat.toUInt8
    let b2 := encodeRegTreeToBuf b1 l
    encodeRegTreeToBuf b2 r
  | .twig k val =>
    pushAscii (buf.push 'T'.toNat.toUInt8) (toString k ++ ";" ++ toString val.toNat ++ ";")

def encodeRegs (r : FastRegs) (chunkBytes : Nat := 200) : List String :=
  let b1 := encodeRegTreeToBuf ByteArray.empty r.gprs
  let b2 := encodeRegTreeToBuf b1 r.vregs
  splitUtf8Chunks b2 chunkBytes

def encodeTraceToBuf (evs : List TraceEvent) : Except String ByteArray := do
  let mut buf := ByteArray.empty
  for ev in evs do
    match ev with
    | .writeByte .stdout b =>
      buf := pushByteHexLower (buf.push 'O'.toNat.toUInt8) b.toNat.toUInt8
    | .writeByte .stderr b =>
      buf := pushByteHexLower (buf.push 'E'.toNat.toUInt8) b.toNat.toUInt8
    | .writeByte (.fd fd) b =>
      let b1 := pushAscii (buf.push 'F'.toNat.toUInt8) (toString fd.toNat ++ ";")
      buf := pushByteHexLower b1 b.toNat.toUInt8
    | .fileChanged path =>
      let pb := path.toByteArray
      let b1 := pushAscii (buf.push 'C'.toNat.toUInt8) (toString pb.size ++ ";")
      buf := b1 ++ pb
  return buf

def encodeTrace (evs : List TraceEvent) (chunkBytes : Nat := 200) : Except String (List String) := do
  let buf ← encodeTraceToBuf evs
  return splitUtf8Chunks buf chunkBytes

def btSplitChildren {α : Type} : BinTree α → BinTree α × BinTree α
  | .empty => (.empty, .empty)
  | .twig kj u =>
    if kj % 2 == 0 then (.twig (kj / 2) u, .empty)
    else (.empty, .twig (kj / 2) u)
  | .branch l r => (l, r)

def line64DecEqFast (a b : Line64) : Decidable (a = b) :=
  withPtrEqDecEq a b fun _ => inferInstance

def line64EqFast (a b : Line64) : Bool :=
  match line64DecEqFast a b with
  | isTrue _ => true
  | isFalse _ => false

def binTreeLine64DecEqFast : (a b : BinTree Line64) → Decidable (a = b)
  | .empty, .empty => isTrue rfl
  | .twig k1 l1, .twig k2 l2 =>
    if hk : k1 = k2 then
      match line64DecEqFast l1 l2 with
      | isTrue hl => isTrue (by subst hk hl; rfl)
      | isFalse hl => isFalse (fun h => by cases h; exact hl rfl)
    else isFalse (fun h => by cases h; exact hk rfl)
  | .branch l1 r1, .branch l2 r2 =>
    match withPtrEqDecEq l1 l2 (fun _ => binTreeLine64DecEqFast l1 l2) with
    | isFalse hl => isFalse (fun h => by cases h; exact hl rfl)
    | isTrue hl =>
      match withPtrEqDecEq r1 r2 (fun _ => binTreeLine64DecEqFast r1 r2) with
      | isTrue hr => isTrue (by subst hl hr; rfl)
      | isFalse hr => isFalse (fun h => by cases h; exact hr rfl)
  | .empty, .twig _ _ | .empty, .branch _ _
  | .twig _ _, .empty | .twig _ _, .branch _ _
  | .branch _ _, .empty | .branch _ _, .twig _ _ => isFalse (fun h => by cases h)

def binTreeLine64EqFast (a b : BinTree Line64) : Bool :=
  match withPtrEqDecEq a b (fun _ => binTreeLine64DecEqFast a b) with
  | isTrue _ => true
  | isFalse _ => false

partial def collectDirtyLineUpdatesFast (base cur : BinTree Line64)
    (pref : Nat := 0) (bitMult : Nat := 1) (acc : Array (Nat × Line64) := #[]) :
    Bool × Bool × Array (Nat × Line64) :=
  if binTreeLine64EqFast base cur then (true, false, acc)
  else
    match base, cur with
    | .empty, .empty => (true, false, acc)
    | .twig k1 l1, .twig k2 l2 =>
      if k1 == k2 && line64EqFast l1 l2 then (true, false, acc)
      else (false, k1 != k2, acc.push (pref + k2 * bitMult, l2))
    | _, .empty => (false, true, acc)
    | .empty, .twig kj ln => (false, false, acc.push (pref + kj * bitMult, ln))
    | .branch _ _, .twig kj ln => (false, true, acc.push (pref + kj * bitMult, ln))
    | _, .branch cl cr =>
      let (bl, br) := btSplitChildren base
      let (eqL, delL, acc1) := collectDirtyLineUpdatesFast bl cl pref (bitMult * 2) acc
      let (eqR, delR, acc2) := collectDirtyLineUpdatesFast br cr (pref + bitMult) (bitMult * 2) acc1
      (eqL && eqR, delL || delR, acc2)

partial def collectDirtyLineUpdates (base cur : BinTree Line64)
    (pref : Nat := 0) (bitMult : Nat := 1) : Array (Nat × Line64) :=
  (collectDirtyLineUpdatesFast base cur pref bitMult #[]).2.2

def encodeLineUpdatesToBuf (upds : List (Nat × Line64)) : ByteArray := Id.run do
  let mut buf := ByteArray.empty
  for (hi, ln) in upds do
    buf := pushAscii buf (toString hi ++ ";")
    buf := encodeLine64ToBuf buf ln
  return buf

partial def buildTreePatchFast (base cur : BinTree Line64) : Bool × TreePatch Line64 :=
  if binTreeLine64EqFast base cur then (true, .keep)
  else
    match base, cur with
    | .empty, .empty => (true, .keep)
    | .twig k1 l1, .twig k2 l2 =>
      if k1 == k2 && line64EqFast l1 l2 then (true, .keep)
      else (false, .set cur)
    | .branch bl br, .branch cl cr =>
      let (eqL, pL) := buildTreePatchFast bl cl
      let (eqR, pR) := buildTreePatchFast br cr
      if eqL && eqR then (true, .keep)
      else (false, .branch pL pR)
    | _, _ => (false, .set cur)

partial def buildTreePatch (base cur : BinTree Line64) : TreePatch Line64 :=
  (buildTreePatchFast base cur).2

partial def encodeTreePatchToBuf (buf : ByteArray) : TreePatch Line64 → ByteArray
  | .keep => buf.push 'K'.toNat.toUInt8
  | .branch l r =>
    let b1 := buf.push 'P'.toNat.toUInt8
    let b2 := encodeTreePatchToBuf b1 l
    encodeTreePatchToBuf b2 r
  | .set t =>
    encodeLineTreeToBuf (buf.push 'S'.toNat.toUInt8) t

def fmtMemLinesExpr (base cur : BinTree Line64) (chunkBytes : Nat := 200) :
    Except String (Nat × String) := do
  let (isEq, hasDel, updsArr) := collectDirtyLineUpdatesFast base cur
  if isEq then
    return (0, "pb.baseLines")
  let upds := updsArr.toList
  if !hasDel && binTreeLine64EqFast (applyLineUpdates base upds) cur then
    let chunks := splitUtf8Chunks (encodeLineUpdatesToBuf upds) chunkBytes
    let listStr := fmtLeanStrList "        " "      " chunks
    return (updsArr.size, s!"applyLineUpdates pb.baseLines (ckpt_lines {listStr})")
  let patch := buildTreePatch base cur
  if binTreeLine64EqFast (applyTreePatch base patch) cur then
    let chunks := splitUtf8Chunks (encodeTreePatchToBuf ByteArray.empty patch) chunkBytes
    let listStr := fmtLeanStrList "        " "      " chunks
    return (updsArr.size, s!"applyTreePatch pb.baseLines (ckpt_patch {listStr})")
  throw "fmtMemLinesExpr: internal error — neither applyLineUpdates nor applyTreePatch matched cur"

def fmtBool (b : Bool) : String :=
  if b then "true" else "false"

def fmtAccMode : FdAccessMode → String
  | .rdonly => ".rdonly"
  | .wronly => ".wronly"
  | .rdwr => ".rdwr"

def fmtFdKind : FdKind → String
  | .localFile => ".localFile"
  | .localDir => ".localDir"
  | .stdio => ".stdio"
  | .custom n => s!"(.custom {n})"

def fmtOptFdEntry : Option FdEntry → String
  | none => "none"
  | some e =>
    s!"some \{ path := {leanQuoteStr e.path}, accMode := {fmtAccMode e.accMode}, " ++
      s!"append := {fmtBool e.append}, cloexec := {fmtBool e.cloexec}, " ++
      s!"offset := {e.offset}, kind := {fmtFdKind e.kind} }"

def fmtBytesFastHex (elemIndent closeIndent : String) (bs : List (BitVec 8)) : String :=
  if bs.isEmpty then "[]"
  else
    let hex := bytesToHexLower bs
    let chunks := splitUtf8Chunks hex.toByteArray 180
    s!"fast_hex_chunks {fmtLeanStrList elemIndent closeIndent chunks}"

def fmtOptFsEntry : Option FsEntry → String
  | none => "none"
  | some .dir => "some .dir"
  | some (.file bs) =>
    if bs.isEmpty then "some (.file [])"
    else s!"some (.file ({fmtBytesFastHex "            " "          " bs}))"

def fmtFsPath (p : FsPath) : String :=
  "[" ++ String.intercalate ", " (p.map leanQuoteStr) ++ "]"

def fmtFastFsExprWith (baseFsRef : String) (fs0 fs : FastFs) : String :=
  if fs.entries == fs0.entries && fs.stdin == fs0.stdin && fs.fds == fs0.fds then
    s!"{baseFsRef}.fs"
  else
    let entriesStr :=
      if fs.entries == fs0.entries then s!"{baseFsRef}.fs.entries"
      else if fs.entries.isEmpty then "[]"
      else
        let rows := fs.entries.map fun (p, oe) =>
          s!"        ({fmtFsPath p}, {fmtOptFsEntry oe})"
        "[\n" ++ String.intercalate ",\n" rows ++ "\n      ]"
    let stdinStr :=
      if fs.stdin == fs0.stdin then s!"{baseFsRef}.fs.stdin"
      else fmtBytesFastHex "        " "      " fs.stdin
    let fdsStr :=
      if fs.fds == fs0.fds then s!"{baseFsRef}.fs.fds"
      else if fs.fds.isEmpty then "[]"
      else
        let rows := fs.fds.map fun (fd, oe) =>
          s!"        ({fmtBv64Lit fd}, {fmtOptFdEntry oe})"
        "[\n" ++ String.intercalate ",\n" rows ++ "\n      ]"
    String.intercalate "\n" [
      "{",
      s!"      entries := {entriesStr}",
      s!"      stdin := {stdinStr}",
      s!"      fds := {fdsStr}",
      "    }"
    ]

def fmtFastFsExpr (fs0 fs : FastFs) : String :=
  fmtFastFsExprWith "fs0" fs0 fs

def fmtHeapIvs (ivs : List (Nat × Nat)) : String := Id.run do
  if ivs.isEmpty then
    return "[]"
  let mut lines : Array String := #[]
  let mut cur : Array String := #[]
  for (a, b) in ivs do
    cur := cur.push s!"({a}, {b})"
    if cur.size >= 5 then
      lines := lines.push ("      " ++ String.intercalate ", " cur.toList)
      cur := #[]
  if !cur.isEmpty then
    lines := lines.push ("      " ++ String.intercalate ", " cur.toList)
  return "[\n" ++ String.intercalate ",\n" lines.toList ++ "\n    ]"

def fmtExecStatus : ExecStatus → String
  | .Running => ".Running"
  | .Halted => ".Halted"
  | .Exited c => s!"(.Exited {fmtBv64Lit c})"
  | .Signaled sig => s!"(.Signaled 0x{String.ofList (natToHexLowerAux sig.toNat [])}#7)"
  | .Panicked => ".Panicked"
  | .OutOfMemory => ".OutOfMemory"
  | .Exception msg => s!"(.Exception {leanQuoteStr msg})"

/-- Formats the `{ regs := ..., ... }` record for `fs` relative to `(pb, fs0)`,
referencing `baseFsRef` (`"fs0"` for `MkCkpt`, `"ps0.fs"` for `MkPartialCkpt`, `"st0.fs"` for `MkRelocCkpt`). -/
def fmtFastStateRecord (baseFsRef : String) (pb : PrebuiltElfPlaced) (fs0 fs : FastState)
    (chunkBytes : Nat := 200) : Except String (Nat × String) := do
  let regsChunks := encodeRegs fs.regs chunkBytes
  let regsStr := fmtLeanStrList "      " "    " regsChunks
  let (dirtyCount, linesExpr) ← fmtMemLinesExpr pb.baseLines fs.mem.lines chunkBytes
  let sbStr := if fs.mem.stackBase == fs0.mem.stackBase then s!"{baseFsRef}.mem.stackBase"
    else toString fs.mem.stackBase
  let stStr := if fs.mem.stackTop == fs0.mem.stackTop then s!"{baseFsRef}.mem.stackTop"
    else toString fs.mem.stackTop
  let tpidrLine :=
    if fs.tpidrEl0 == fs0.tpidrEl0 then
      s!"    tpidrEl0 := {baseFsRef}.tpidrEl0"
    else
      s!"    tpidrEl0 := {fmtBv64Lit fs.tpidrEl0} -- layout-bypass: concrete-mutant-trace-checkpoint"
  let brkStartLine :=
    if fs.brkStart == fs0.brkStart then
      s!"    brkStart := {baseFsRef}.brkStart"
    else
      s!"    brkStart := {fmtBv64Lit fs.brkStart} -- layout-bypass: concrete-mutant-trace-checkpoint"
  let physLine :=
    if fs.physMemAvail == fs0.physMemAvail then s!"{baseFsRef}.physMemAvail"
    else toString fs.physMemAvail
  let exclStr :=
    if fs.exclFails == fs0.exclFails then s!"{baseFsRef}.exclFails"
    else "[" ++ String.intercalate ", " (fs.exclFails.map fmtBool) ++ "]"
  let traceStr ←
    if fs.trace.isEmpty then pure "[]"
    else do
      let tc ← encodeTrace fs.trace chunkBytes
      pure s!"ckpt_trace {fmtLeanStrList "      " "    " tc}"
  let sigAltStr :=
    if fs.sigAltStack == fs0.sigAltStack then s!"{baseFsRef}.sigAltStack"
    else
      s!"\{ sp := {fmtBv64Lit fs.sigAltStack.sp}, " ++
        s!"ssFlags := {fmtBv32Lit fs.sigAltStack.ssFlags}, " ++
        s!"size := {fmtBv64Lit fs.sigAltStack.size} } -- layout-bypass: concrete-mutant-trace-checkpoint"
  let recBody := String.intercalate "\n" [
    s!"  \{ regs := ckpt_regs {regsStr}",
    s!"    sp := {fmtBv64Lit fs.sp} -- layout-bypass: concrete-mutant-trace-checkpoint",
    s!"    pc := {fmtBv64Lit fs.pc} -- layout-bypass: concrete-mutant-trace-checkpoint",
    s!"    pstate := \{ n := {fmtBool fs.pstate.n}, z := {fmtBool fs.pstate.z}, c := {fmtBool fs.pstate.c}, v := {fmtBool fs.pstate.v} }",
    "    mem :=",
    s!"      \{ lines := {linesExpr}",
    s!"        stackBase := {sbStr}",
    s!"        stackTop := {stStr} }",
    tpidrLine,
    s!"    fpsr := {fmtBv32Lit fs.fpsr}",
    brkStartLine,
    s!"    brk := {fmtBv64Lit fs.brk} -- layout-bypass: concrete-mutant-trace-checkpoint",
    s!"    physMemAvail := {physLine}",
    s!"    fs := {fmtFastFsExprWith baseFsRef fs0.fs fs.fs}",
    s!"    exclFails := {exclStr}",
    s!"    trace := {traceStr}",
    s!"    status := {fmtExecStatus fs.status}",
    s!"    sigAltStack := {sigAltStr} }"
  ]
  return (dirtyCount, recBody)

/-- Formats a placed `MkCkpt` body (`fun pb fs0 => { ... }`) for `fs` relative to `(pb, fs0)`,
returning `(dirtyLineCount, mkCkptBody)` with `layout-bypass` annotations on concrete address literals. -/
def fmtMkCkptBody (pb : PrebuiltElfPlaced) (fs0 fs : FastState) (chunkBytes : Nat := 200) :
    Except String (Nat × String) := do
  let (dirtyCount, recBody) ← fmtFastStateRecord "fs0" pb fs0 fs chunkBytes
  return (dirtyCount, "fun pb fs0 =>\n" ++ recBody)

def encodeRelocByteTagToBuf (buf : ByteArray) :
    BugInjection.Proofs.Spec.CliExec.Reloc.Types.ByteTag → ByteArray
  | .concrete => buf.push 'c'.toNat.toUInt8
  | .ptrByte r off lane =>
    let b1 := pushAscii (buf.push 'p'.toNat.toUInt8) (toString r ++ ";" ++ toString off.toNat ++ ";")
    b1.push ('0'.toNat + lane.val).toUInt8
  | .masked m =>
    pushByteHexLower (buf.push 'm'.toNat.toUInt8) m.toNat.toUInt8

def encodeRelocRegTagToBuf (buf : ByteArray) :
    BugInjection.Proofs.Spec.CliExec.Reloc.Types.RegTag → ByteArray
  | .concrete => buf.push 'C'.toNat.toUInt8
  | .ptr r off =>
    pushAscii (buf.push 'P'.toNat.toUInt8) (toString r ++ ";" ++ toString off.toNat ++ ";")
  | .bytes b0 b1 b2 b3 b4 b5 b6 b7 =>
    let buf := buf.push 'Y'.toNat.toUInt8
    let buf := encodeRelocByteTagToBuf buf b0
    let buf := encodeRelocByteTagToBuf buf b1
    let buf := encodeRelocByteTagToBuf buf b2
    let buf := encodeRelocByteTagToBuf buf b3
    let buf := encodeRelocByteTagToBuf buf b4
    let buf := encodeRelocByteTagToBuf buf b5
    let buf := encodeRelocByteTagToBuf buf b6
    encodeRelocByteTagToBuf buf b7

def encodeRelocVRegTagToBuf (buf : ByteArray) :
    BugInjection.Proofs.Spec.CliExec.Reloc.Types.VRegTag → ByteArray
  | .concrete => buf.push 'C'.toNat.toUInt8
  | .lanes lo hi =>
    let b1 := buf.push 'L'.toNat.toUInt8
    let b2 := encodeRelocRegTagToBuf b1 lo
    encodeRelocRegTagToBuf b2 hi

partial def encodeBinTreeToBuf {α : Type} (enc : ByteArray → α → ByteArray)
    (buf : ByteArray) : BinTree α → ByteArray
  | .empty => buf.push 'E'.toNat.toUInt8
  | .branch l r =>
    let b1 := buf.push 'B'.toNat.toUInt8
    let b2 := encodeBinTreeToBuf enc b1 l
    encodeBinTreeToBuf enc b2 r
  | .twig k v =>
    let b1 := pushAscii (buf.push 'T'.toNat.toUInt8) (toString k ++ ";")
    enc b1 v

def encodeRelocMeta (rm : RelocMeta) (chunkBytes : Nat := 200) : List String := Id.run do
  let mut buf := ByteArray.empty
  buf := encodeBinTreeToBuf encodeRelocRegTagToBuf buf rm.gprTags
  buf := encodeBinTreeToBuf encodeRelocVRegTagToBuf buf rm.vregTags
  buf := encodeBinTreeToBuf (encodeBinTreeToBuf encodeRelocByteTagToBuf) buf rm.memTags
  buf := pushAscii buf (toString rm.regions.length ++ ";")
  for reg in rm.regions do
    buf := pushAscii buf (toString reg.canonBase.toNat ++ ";" ++ toString reg.size ++ ";")
    buf := buf.push (if reg.live then '1'.toNat.toUInt8 else '0'.toNat.toUInt8)
  buf := pushAscii buf (toString rm.nextCanonBase.toNat ++ ";")
  return splitUtf8Chunks buf chunkBytes

/-- Formats a relocatable `MkRelocCkpt` body (`fun pb st0 => { fs := ..., rm := ckpt_reloc_meta ... }`)
for `st` relative to `(pb, st0)`. -/
def fmtMkRelocCkptBody (pb : PrebuiltElfPlaced) (st0 st : RelocState) (chunkBytes : Nat := 200) :
    Except String (Nat × String) := do
  let (dirtyCount, fsStructStr) ← fmtFastStateRecord "st0.fs" pb st0.fs st.fs chunkBytes
  let rmChunks := encodeRelocMeta st.rm chunkBytes
  let rmStr := fmtLeanStrList "      " "    " rmChunks
  let body := String.intercalate "\n" [
    "fun pb st0 =>",
    "  { fs :=",
    fsStructStr,
    s!"    rm := ckpt_reloc_meta {rmStr} }"
  ]
  return (dirtyCount, body)

/-- Bounds and cost budget for adaptive `2^exp`-step chunk sizing (`exp ∈ [minExp .. maxExp]`). -/
structure ChunkCfg where
  minExp    : Nat := 9
  maxExp    : Nat := 12
  budget    : Nat := 5000
  maxChunks : Nat := 2048

def containsSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

/-- Estimated kernel WHNF cost of one populated `ICachePlaced` entry under `Program.pureMem`. -/
def entryKernelWeight : StepEntryPlaced → Nat
  | .instr _ => 2
  | .unmapped => 0

def scanICacheWeight : BinTree StepEntryPlaced → Nat
  | .empty => 0
  | .twig _ e => entryKernelWeight e
  | .branch l r => scanICacheWeight l + scanICacheWeight r

def chunkMemPenalty (chunkIdx : Nat) (startFs fs : FastState) : Nat :=
  if chunkIdx ≤ 1 || fs.brk != startFs.brk then
    3200
  else
    0

def chunkCandidateCost (chunkIdx e : Nat) (startFs : FastState)
    (ic : BinTree StepEntryPlaced) (fs : FastState) : Nat :=
  chunkMemPenalty chunkIdx startFs fs + (2 ^ e) + scanICacheWeight ic

def ceilLog2 (n : Nat) : Nat := Id.run do
  let mut e : Nat := 0
  let mut p : Nat := 1
  while p < n do
    e := e + 1
    p := p * 2
  return e

partial def countExactStepsInChunk (pb : PrebuiltElfPlaced) (startFs : FastState) (maxSteps : Nat) :
    Except String Nat := Id.run do
  let mut cur := startFs
  let mut k : Nat := 0
  while k < maxSteps && cur.status == .Running do
    match fastStepPlacedCore fastEvalInstAbort pb.prog cur with
    | some nxt =>
      cur := nxt
      k := k + 1
    | none =>
      let w := cur.mem.read32 cur.pc
      return .error
        s!"step_offset={k} pc={fmtBv64Lit cur.pc} sp={fmtBv64Lit cur.sp} x8={(cur.readReg64 Reg.x8).toNat} word={fmtBv32Lit w} decoded={reprStr (Arm64.decode w)}"
  return .ok k

partial def countExactStepsInChunkAbortSig (pb : PrebuiltElfPlaced) (startFs : FastState)
    (maxSteps : Nat) : Except String (Nat × AbortSigState) := Id.run do
  let mut ic : BinTree StepEntryPlaced := .empty
  let mut st : AbortSigState := { fs := startFs, sigMask := 0#64, sigPending := 0#64 }
  let mut k : Nat := 0
  while k < maxSteps && st.fs.status == .Running do
    match fastStepCachedPlacedAbortSig fastEvalInstAbortSig pb.prog ic st with
    | some (ic', nxt) =>
      ic := ic'
      st := nxt
      k := k + 1
    | none =>
      let cur := st.fs
      let w := cur.mem.read32 cur.pc
      return .error
        s!"step_offset={k} pc={fmtBv64Lit cur.pc} sp={fmtBv64Lit cur.sp} x8={(cur.readReg64 Reg.x8).toNat} sigMask={fmtBv64Lit st.sigMask} sigPending={fmtBv64Lit st.sigPending} word={fmtBv32Lit w} decoded={reprStr (Arm64.decode w)}"
  return .ok (k, st)

/-- Advances one chunk from `startFs` by binary doubling (`fastRunPow2CachedPlacedCore` with
`fastEvalInstAbort`, falling back to `fastRunPow2CachedPlacedAbortSig` only for a halting
`SIGABRT` tail from `sigMask = 0, sigPending = 0`), selecting the largest
`chosenExp ∈ [cfg.minExp .. cfg.maxExp]` within `cfg.budget` and returning
`(chosenExp, fsNext, haltedSteps?, icChunk)`. -/
partial def chooseChunkPlaced (pb : PrebuiltElfPlaced) (cfg : ChunkCfg) (chunkIdx : Nat)
    (startFs : FastState) : Except String (Nat × FastState × Option Nat × BinTree StepEntryPlaced) := do
  if startFs.status != .Running then
    return (cfg.minExp, startFs, some 0, .empty)
  match fastRunPow2CachedPlacedCore fastEvalInstAbort pb.prog
      cfg.minExp .empty startFs with
  | none =>
    let stInit : AbortSigState := { fs := startFs, sigMask := 0#64, sigPending := 0#64 }
    let maxAbortExp := Nat.max cfg.maxExp (cfg.minExp + 2)
    let mut e := cfg.minExp
    while e ≤ maxAbortExp do
      match fastRunPow2CachedPlacedAbortSig fastEvalInstAbortSig pb.prog e .empty stInit with
      | none =>
        match countExactStepsInChunkAbortSig pb startFs (2 ^ e) with
        | .error diag => throw diag
        | .ok (k, _) =>
          throw s!"fastRunPow2CachedPlacedAbortSig=none at exp={e} after {k} steps"
      | some (icEnd, stEnd) =>
        if stEnd.fs.status != .Running then
          let (rem, _) ← countExactStepsInChunkAbortSig pb startFs (2 ^ e)
          return (e, stEnd.fs, some rem, icEnd)
        e := e + 1
    throw s!"AbortSigState entered at chunk={chunkIdx} but remained Running after 2^{maxAbortExp} steps"
  | some (ic0, fs0) =>
    if fs0.status != .Running then
      let rem ← countExactStepsInChunk pb startFs (2 ^ cfg.minExp)
      return (cfg.minExp, fs0, some rem, ic0)
    let mut e := cfg.minExp
    let mut icW := scanICacheWeight ic0
    let mut icCur := ic0
    let mut fsCur := fs0
    let c0 := chunkMemPenalty chunkIdx startFs fsCur + (2 ^ e) + icW
    if e >= cfg.maxExp || c0 > cfg.budget then
      return (e, fsCur, none, icCur)
    while e < cfg.maxExp do
      let lbNext := chunkMemPenalty chunkIdx startFs fsCur + (2 ^ (e + 1)) + icW
      if cfg.minExp < cfg.maxExp && lbNext > cfg.budget then
        return (e, fsCur, none, icCur)
      match fastRunPow2CachedPlacedCore fastEvalInstAbort pb.prog
          e icCur fsCur with
      | none =>
        -- Do not cross into a signal-syscall tail (or error) mid-chunk; emit the clean
        -- `sigMask = 0, sigPending = 0` prefix so the next chunk handles it from a clean boundary.
        return (e, fsCur, none, icCur)
      | some (icNext, fsNext) =>
        let icWNext := scanICacheWeight icNext
        let cNext := chunkMemPenalty chunkIdx startFs fsNext + (2 ^ (e + 1)) + icWNext
        if fsNext.status != .Running then
          if cfg.minExp == cfg.maxExp || cNext ≤ cfg.budget then
            let remTail ← countExactStepsInChunk pb fsCur (2 ^ e)
            return (e + 1, fsNext, some ((2 ^ e) + remTail), icNext)
          else
            return (e, fsCur, none, icCur)
        if cfg.minExp < cfg.maxExp && cNext > cfg.budget then
          return (e, fsCur, none, icCur)
        e := e + 1
        icW := icWNext
        icCur := icNext
        fsCur := fsNext
    return (e, fsCur, none, icCur)

def fmtExpHist (exps : Array Nat) (minExp maxExp : Nat) : String := Id.run do
  let mut parts : Array String := #[]
  for e in [minExp : maxExp + 1] do
    let cnt := exps.foldl (fun acc x => if x == e then acc + 1 else acc) 0
    if cnt > 0 then
      parts := parts.push s!"{e}:{cnt}"
  return "[" ++ String.intercalate ", " parts.toList ++ "]"

/-! ## Partial Checkpoint Tag Encoders (`PartialCkptMacro` Inverse) -/

def encodeByteTagToBuf (buf : ByteArray) : ByteTag → ByteArray
  | .conc => buf.push 'C'.toNat.toUInt8
  | .unknown => buf.push 'U'.toNat.toUInt8
  | .relByte id idx off =>
    pushAscii (buf.push 'R'.toNat.toUInt8)
      (toString id ++ ";" ++ toString idx ++ ";" ++ toString off.toNat ++ ";")

def encodeByteTag8ToBuf (buf : ByteArray) (bs : ByteTag8) : ByteArray :=
  if bs.isAllConc then
    buf.push 'A'.toNat.toUInt8
  else if bs.isAllUnknown then
    buf.push 'X'.toNat.toUInt8
  else
    match bs.b0, bs.b1, bs.b2, bs.b3, bs.b4, bs.b5, bs.b6, bs.b7 with
    | .relByte id0 0 off0, .relByte id1 1 off1, .relByte id2 2 off2, .relByte id3 3 off3,
      .relByte id4 4 off4, .relByte id5 5 off5, .relByte id6 6 off6, .relByte id7 7 off7 =>
      if id1 == id0 && id2 == id0 && id3 == id0 && id4 == id0 && id5 == id0 && id6 == id0 && id7 == id0 &&
         off1 == off0 && off2 == off0 && off3 == off0 && off4 == off0 && off5 == off0 && off6 == off0 && off7 == off0 then
        pushAscii (buf.push 'P'.toNat.toUInt8) (toString id0 ++ ";" ++ toString off0.toNat ++ ";")
      else
        let b := buf.push '8'.toNat.toUInt8
        let b := encodeByteTagToBuf b bs.b0
        let b := encodeByteTagToBuf b bs.b1
        let b := encodeByteTagToBuf b bs.b2
        let b := encodeByteTagToBuf b bs.b3
        let b := encodeByteTagToBuf b bs.b4
        let b := encodeByteTagToBuf b bs.b5
        let b := encodeByteTagToBuf b bs.b6
        encodeByteTagToBuf b bs.b7
    | _, _, _, _, _, _, _, _ =>
      let b := buf.push '8'.toNat.toUInt8
      let b := encodeByteTagToBuf b bs.b0
      let b := encodeByteTagToBuf b bs.b1
      let b := encodeByteTagToBuf b bs.b2
      let b := encodeByteTagToBuf b bs.b3
      let b := encodeByteTagToBuf b bs.b4
      let b := encodeByteTagToBuf b bs.b5
      let b := encodeByteTagToBuf b bs.b6
      encodeByteTagToBuf b bs.b7

def encodeRegTagToBuf (buf : ByteArray) : RegTag → ByteArray
  | .conc => buf.push 'C'.toNat.toUInt8
  | .unknown => buf.push 'U'.toNat.toUInt8
  | .relPtr id off =>
    pushAscii (buf.push 'P'.toNat.toUInt8) (toString id ++ ";" ++ toString off.toNat ++ ";")
  | .bytes bs => encodeByteTag8ToBuf (buf.push 'Y'.toNat.toUInt8) bs

partial def encodeGprTagTreeToBuf (buf : ByteArray) : BinTree RegTag → ByteArray
  | .empty => buf.push 'E'.toNat.toUInt8
  | .branch l r =>
    let b1 := buf.push 'B'.toNat.toUInt8
    let b2 := encodeGprTagTreeToBuf b1 l
    encodeGprTagTreeToBuf b2 r
  | .twig k rt =>
    let b1 := pushAscii (buf.push 'T'.toNat.toUInt8) (toString k ++ ";")
    encodeRegTagToBuf b1 rt

def encodeGprTags (t : BinTree RegTag) (chunkBytes : Nat := 200) : List String :=
  splitUtf8Chunks (encodeGprTagTreeToBuf ByteArray.empty t) chunkBytes

def encodeVRegTagToBuf (buf : ByteArray) : VRegTag → ByteArray
  | .conc => buf.push 'C'.toNat.toUInt8
  | .unknown => buf.push 'U'.toNat.toUInt8
  | .hiUnknown => buf.push 'H'.toNat.toUInt8
  | .bytes lo hi =>
    let b1 := encodeByteTag8ToBuf (buf.push 'Y'.toNat.toUInt8) lo
    encodeByteTag8ToBuf b1 hi

partial def encodeVRegTagTreeToBuf (buf : ByteArray) : BinTree VRegTag → ByteArray
  | .empty => buf.push 'E'.toNat.toUInt8
  | .branch l r =>
    let b1 := buf.push 'B'.toNat.toUInt8
    let b2 := encodeVRegTagTreeToBuf b1 l
    encodeVRegTagTreeToBuf b2 r
  | .twig k vt =>
    let b1 := pushAscii (buf.push 'T'.toNat.toUInt8) (toString k ++ ";")
    encodeVRegTagToBuf b1 vt

def encodeVRegTags (t : BinTree VRegTag) (chunkBytes : Nat := 200) : List String :=
  splitUtf8Chunks (encodeVRegTagTreeToBuf ByteArray.empty t) chunkBytes

partial def encodeByteTagTreeToBuf (buf : ByteArray) : BinTree ByteTag → ByteArray
  | .empty => buf.push 'E'.toNat.toUInt8
  | .branch l r =>
    let b1 := buf.push 'B'.toNat.toUInt8
    let b2 := encodeByteTagTreeToBuf b1 l
    encodeByteTagTreeToBuf b2 r
  | .twig k bt =>
    let b1 := pushAscii (buf.push 'T'.toNat.toUInt8) (toString k ++ ";")
    encodeByteTagToBuf b1 bt

def encodeLineTagToBuf (buf : ByteArray) : LineTag → ByteArray
  | .allUnknown => buf.push 'A'.toNat.toUInt8
  | .sparse bt => encodeByteTagTreeToBuf (buf.push 'S'.toNat.toUInt8) bt

partial def encodeMemTagTreeToBuf (buf : ByteArray) : BinTree LineTag → ByteArray
  | .empty => buf.push 'E'.toNat.toUInt8
  | .branch l r =>
    let b1 := buf.push 'B'.toNat.toUInt8
    let b2 := encodeMemTagTreeToBuf b1 l
    encodeMemTagTreeToBuf b2 r
  | .twig k lt =>
    let b1 := pushAscii (buf.push 'T'.toNat.toUInt8) (toString k ++ ";")
    encodeLineTagToBuf b1 lt

def encodeMemTags (t : BinTree LineTag) (chunkBytes : Nat := 200) : List String :=
  splitUtf8Chunks (encodeMemTagTreeToBuf ByteArray.empty t) chunkBytes

def fmtMmaps (mmaps : List MmapRegion) : String :=
  if mmaps.isEmpty then "[]"
  else
    let rows := mmaps.map fun r =>
      s!"      \{ id := {r.id}, size := {r.size}, protRw := {fmtBool r.protRw}, active := {fmtBool r.active} }"
    "[\n" ++ String.intercalate ",\n" rows ++ "\n    ]"

def fmtGuardedStatic (gs : List (BitVec 64 × Nat)) : String :=
  if gs.isEmpty then "[]"
  else
    let rows := gs.map fun (a, len) =>
      s!"      ({fmtBv64Lit a}, {len}) -- layout-bypass: concrete-mutant-trace-checkpoint"
    "[\n" ++ String.intercalate ",\n" rows ++ "\n    ]"

/-- Formats a placed `MkPartialCkpt` body (`fun pb ps0 => { ... }`) for `ps` relative to `(pb, ps0)`,
returning `(dirtyLineCount, mkCkptBody)`. -/
def fmtMkPartialCkptBody (pb : PrebuiltElfPlaced) (ps0 ps : PartialFastState)
    (chunkBytes : Nat := 200) : Except String (Nat × String) := do
  let (dirtyCount, fsRec) ← fmtFastStateRecord "ps0.fs" pb ps0.fs ps.fs chunkBytes
  let gprTagsExpr :=
    match ps.gprTags with
    | .empty => ".empty"
    | t => s!"ckpt_gpr_tags {fmtLeanStrList "      " "    " (encodeGprTags t chunkBytes)}"
  let vregTagsExpr :=
    match ps.vregTags with
    | .empty => ".empty"
    | t => s!"ckpt_vreg_tags {fmtLeanStrList "      " "    " (encodeVRegTags t chunkBytes)}"
  let memTagsExpr :=
    match ps.memTags with
    | .empty => ".empty"
    | t => s!"ckpt_mem_tags {fmtLeanStrList "      " "    " (encodeMemTags t chunkBytes)}"
  let sloExpr := if ps.staticLoEnd == ps0.staticLoEnd then "ps0.staticLoEnd" else toString ps.staticLoEnd
  let shiExpr := if ps.staticHiStart == ps0.staticHiStart then "ps0.staticHiStart" else toString ps.staticHiStart
  let body := String.intercalate "\n" [
    "fun pb ps0 =>",
    "  { fs :=",
    fsRec,
    s!"    gprTags := {gprTagsExpr}",
    s!"    vregTags := {vregTagsExpr}",
    s!"    memTags := {memTagsExpr}",
    s!"    pstatePoison := {fmtBool ps.pstatePoison}",
    s!"    fpsrPoison := {fmtBool ps.fpsrPoison}",
    s!"    mmaps := {fmtMmaps ps.mmaps}",
    s!"    staticLoEnd := {sloExpr}",
    s!"    staticHiStart := {shiExpr}",
    s!"    guardedStatic := {fmtGuardedStatic ps.guardedStatic} }"
  ]
  return (dirtyCount, body)

/-! ## Stage-1 Hoare Hook Configuration, Shadow Execution, & Partial Adaptive Stepper -/

structure DhHookCfg where
  entryVa   : BitVec 64
  stackNeed : Nat
  deriving DecidableEq, Repr, Inhabited

structure DerivePkHookCfg where
  entryVa   : BitVec 64
  stackNeed : Nat
  deriving DecidableEq, Repr, Inhabited

structure VerifySigHookCfg where
  entryVa       : BitVec 64
  stackNeed     : Nat
  storageVa     : BitVec 64
  libcVa        : BitVec 64
  libcAuxvPtrVa : BitVec 64
  deriving DecidableEq, Repr, Inhabited

structure Stage1HookCfg where
  dh        : Option DhHookCfg := none
  derivePk  : Option DerivePkHookCfg := none
  verifySig : Option VerifySigHookCfg := none
  deriving DecidableEq, Repr, Inhabited

inductive ActiveHook where
  | dh        (cfg : DhHookCfg)
  | derivePk  (cfg : DerivePkHookCfg)
  | verifySig (cfg : VerifySigHookCfg)
  deriving DecidableEq, Repr

def Stage1HookCfg.hookPcs (hcfg : Stage1HookCfg) : List (BitVec 64) :=
  (match hcfg.dh with | some c => [c.entryVa] | none => []) ++
  (match hcfg.derivePk with | some c => [c.entryVa] | none => []) ++
  (match hcfg.verifySig with | some c => [c.entryVa] | none => [])

def Stage1HookCfg.matchPc (hcfg : Stage1HookCfg) (pc : BitVec 64) : Option ActiveHook :=
  if let some c := hcfg.dh then
    if pc == c.entryVa then some (.dh c)
    else if let some c2 := hcfg.derivePk then
      if pc == c2.entryVa then some (.derivePk c2)
      else if let some c3 := hcfg.verifySig then
        if pc == c3.entryVa then some (.verifySig c3) else none
      else none
    else if let some c3 := hcfg.verifySig then
      if pc == c3.entryVa then some (.verifySig c3) else none
    else none
  else if let some c2 := hcfg.derivePk then
    if pc == c2.entryVa then some (.derivePk c2)
    else if let some c3 := hcfg.verifySig then
      if pc == c3.entryVa then some (.verifySig c3) else none
    else none
  else if let some c3 := hcfg.verifySig then
    if pc == c3.entryVa then some (.verifySig c3) else none
  else none

def parseHexNat (raw : String) : Except String Nat := do
  let s0 := raw.trimAscii.toString
  let s : String := if s0.startsWith "0x" || s0.startsWith "0X" then (s0.drop 2).toString else s0
  if s.isEmpty then throw s!"empty hex string '{raw}'"
  let mut acc : Nat := 0
  for b in s.toByteArray do
    let some nib := hexNibVal? b
      | throw s!"invalid hex char in '{raw}'"
    acc := acc * 16 + nib
  return acc

def jsonBv64Field (obj : MiniJson) (intKey hexKey ctx : String) : Except String (BitVec 64) := do
  match obj.field? intKey with
  | some (.nat n) => return BitVec.ofNat 64 n
  | _ =>
    match obj.field? hexKey with
    | some (.str s) => return BitVec.ofNat 64 (← parseHexNat s)
    | _ => throw s!"{ctx}: missing '{intKey}' or '{hexKey}'"

/-- Parses `stage1_hooks.json` emitted by `scripts/gen_mutant_stage1_carve.py`. -/
def parseStage1HooksJson (ba : ByteArray) : Except String Stage1HookCfg := do
  let (root, _) ← parseMiniJsonAt ba 0
  let hooksObj := match root.field? "hooks" with
    | some o => o
    | none => .obj #[]
  let dh ← match hooksObj.field? "dh" with
    | none | some .null => pure none
    | some o => do
      let entryVa ← jsonBv64Field o "entry_va_int" "entry_va" "hooks.dh"
      let some (.nat stackNeed) := o.field? "stack_need"
        | throw "hooks.dh: missing nat 'stack_need'"
      pure (some { entryVa, stackNeed })
  let derivePk ← match hooksObj.field? "derive_pk" with
    | none | some .null => pure none
    | some o => do
      let entryVa ← jsonBv64Field o "entry_va_int" "entry_va" "hooks.derive_pk"
      let some (.nat stackNeed) := o.field? "stack_need"
        | throw "hooks.derive_pk: missing nat 'stack_need'"
      pure (some { entryVa, stackNeed })
  let verifySig ← match hooksObj.field? "verify_sig" with
    | none | some .null => pure none
    | some o => do
      let entryVa ← jsonBv64Field o "entry_va_int" "entry_va" "hooks.verify_sig"
      let some (.nat stackNeed) := o.field? "stack_need"
        | throw "hooks.verify_sig: missing nat 'stack_need'"
      let storageVa ← jsonBv64Field o "storage_va_int" "storage_va" "hooks.verify_sig"
      let libcVa ← jsonBv64Field o "libc_va_int" "libc_va" "hooks.verify_sig"
      let libcAuxvPtrVa ← match o.field? "libc_auxv_ptr_va_int" with
        | some (.nat n) => pure (BitVec.ofNat 64 n)
        | _ => pure (libcVa + 8#64)
      pure (some { entryVa, stackNeed, storageVa, libcVa, libcAuxvPtrVa })
  return { dh, derivePk, verifySig }

def clearUnknownByteTag : ByteTag → ByteTag
  | .unknown => .conc
  | t => t

def clearUnknownByteTag8 (bs : ByteTag8) : ByteTag8 :=
  ⟨clearUnknownByteTag bs.b0, clearUnknownByteTag bs.b1,
   clearUnknownByteTag bs.b2, clearUnknownByteTag bs.b3,
   clearUnknownByteTag bs.b4, clearUnknownByteTag bs.b5,
   clearUnknownByteTag bs.b6, clearUnknownByteTag bs.b7⟩

def clearUnknownRegTag : RegTag → RegTag
  | .unknown => .conc
  | .bytes bs => RegTag.ofByteTag8 (clearUnknownByteTag8 bs)
  | t => t

def clearUnknownVRegTag : VRegTag → VRegTag
  | .unknown | .hiUnknown => .conc
  | .bytes lo hi => VRegTag.ofByteTag8s (clearUnknownByteTag8 lo) (clearUnknownByteTag8 hi)
  | .conc => .conc

partial def clearUnknownByteTree : BinTree ByteTag → BinTree ByteTag
  | .empty => .empty
  | .twig k bt =>
    match clearUnknownByteTag bt with
    | .conc => .empty
    | bt' => .twig k bt'
  | .branch l r =>
    match clearUnknownByteTree l, clearUnknownByteTree r with
    | .empty, .empty => .empty
    | l', r' => .branch l' r'

partial def clearUnknownMemTree : BinTree LineTag → BinTree LineTag
  | .empty => .empty
  | .twig _ .allUnknown => .empty
  | .twig k (.sparse bt) =>
    match clearUnknownByteTree bt with
    | .empty => .empty
    | bt' => .twig k (.sparse bt')
  | .branch l r =>
    match clearUnknownMemTree l, clearUnknownMemTree r with
    | .empty, .empty => .empty
    | l', r' => .branch l' r'

/-- Strips `.unknown` / `.hiUnknown` / `.allUnknown` / `pstatePoison` / `fpsrPoison` /
`guardedStatic` on a transient shadow copy of `ps` while preserving all relocatable `.relPtr` /
`.relByte` tags and `mmaps`, so shadow execution of a hooked crypto function can compute exact
return values even across `.rel` pointers and poisoned `STORAGE.0` without importing crypto specs. -/
def clearUnknownTags (ps : PartialFastState) : PartialFastState := Id.run do
  let mut cur : PartialFastState := {
    ps with
    memTags := clearUnknownMemTree ps.memTags
    pstatePoison := false
    fpsrPoison := false
    guardedStatic := []
  }
  for i in [0:31] do
    let r : Reg := .gpr (BitVec.ofNat 5 i)
    let t := cur.getGprTag r
    let t' := clearUnknownRegTag t
    if t' != t then
      cur := cur.setGprTag r t'
  for i in [0:32] do
    let idx := BitVec.ofNat 5 i
    let vt := cur.getVRegTag idx
    let vt' := clearUnknownVRegTag vt
    if vt' != vt then
      cur := cur.setVRegTag idx vt'
  return cur

def readShadowBytes (fm : FastMem) (addr : BitVec 64) (len : Nat) : List (BitVec 8) := Id.run do
  let mut out : Array (BitVec 8) := Array.mkEmpty len
  for i in [0:len] do
    out := out.push (fm.read8 (addr + BitVec.ofNat 64 i))
  return out.toList

def readShadowAuxvPairs (fm : FastMem) (auxvPtr : BitVec 64) (maxPairs : Nat := 64) :
    Except String (List (BitVec 64 × BitVec 64)) := do
  let mut out : Array (BitVec 64 × BitVec 64) := #[]
  for i in [0:maxPairs] do
    let base := auxvPtr + BitVec.ofNat 64 (16 * i)
    let k := fm.read64 base
    let v := fm.read64 (base + 8#64)
    if k == 0#64 then
      if v != 0#64 then
        throw s!"readShadowAuxvPairs: AT_NULL entry at {fmtBv64Lit base} has non-zero val {fmtBv64Lit v}"
      return out.toList
    out := out.push (k, v)
  throw s!"readShadowAuxvPairs: exceeded {maxPairs} entries without AT_NULL terminator at {fmtBv64Lit auxvPtr}"

/-- Executes a hooked callee natively on `clearUnknownTags psEntry` until `pc == lr ∧ sp == entrySp`,
verifying 0 `SVC` instructions and stack depth `≤ stackNeed`. Returns `(psEnd, shadowSteps)`. -/
def runShadowHookToReturn (pb : PrebuiltElfPlaced) (psEntry : PartialFastState)
    (stackNeed : Nat) (maxSteps : Nat := 2000000) : Except String (PartialFastState × Nat) := do
  let lr := psEntry.fs.readReg64 Reg.x30
  let entrySp := psEntry.fs.sp
  let mut cur := clearUnknownTags psEntry
  let mut ic : BinTree StepEntryPlaced := .empty
  let mut k : Nat := 0
  while k < maxSteps do
    if k > 0 && cur.fs.pc == lr && cur.fs.sp == entrySp then
      return (cur, k)
    if cur.fs.status != .Running then
      throw s!"shadow hook halted unexpectedly after {k} steps (status={reprStr cur.fs.status}, pc={fmtBv64Lit cur.fs.pc})"
    let va := cur.fs.pc.toNat
    if va % 4 != 0 || va / 4 >= progPlacedWordBound then
      throw s!"shadow hook jumped to invalid PC {fmtBv64Lit cur.fs.pc} after {k} steps"
    let entry := match btGet progPlacedDepth ic (va / 4) with
      | some e => e
      | none => lookupStepEntryPlaced pb.prog (va / 4)
    match entry with
    | .instr (.system false imm) =>
      throw s!"shadow hook executed SVC #{imm.toNat} at pc={fmtBv64Lit cur.fs.pc} after {k} steps"
    | .instr (.system true imm) =>
      throw s!"shadow hook executed HLT #{imm.toNat} at pc={fmtBv64Lit cur.fs.pc} after {k} steps"
    | .unmapped =>
      throw s!"shadow hook jumped to unmapped PC {fmtBv64Lit cur.fs.pc} after {k} steps"
    | .instr _ => pure ()
    match fastStepCachedPartial pb.prog ic cur with
    | none =>
      let w := cur.fs.mem.read32 cur.fs.pc
      throw s!"shadow hook stalled at step={k} pc={fmtBv64Lit cur.fs.pc} sp={fmtBv64Lit cur.fs.sp} word={fmtBv32Lit w} decoded={reprStr (Arm64.decode w)}"
    | some (ic', nxt) =>
      ic := ic'
      cur := nxt
      k := k + 1
      if cur.fs.sp.toNat < entrySp.toNat && entrySp.toNat - cur.fs.sp.toNat > stackNeed then
        throw s!"shadow hook exceeded stackNeed={stackNeed} (used {entrySp.toNat - cur.fs.sp.toNat} bytes at pc={fmtBv64Lit cur.fs.pc})"
  throw s!"shadow hook did not return within {maxSteps} steps (last pc={fmtBv64Lit cur.fs.pc})"

/-- Metadata recorded in a `"kind": "hook"` entry of `out-run.json`. -/
inductive HookDumpData where
  | dh
      (entryVa : BitVec 64) (stackNeed shadowSteps : Nat)
      (skBs pkBs outBs : List (BitVec 8)) (sretShadowVa : BitVec 64)
  | derivePk
      (entryVa : BitVec 64) (stackNeed shadowSteps : Nat)
      (skBs outBs : List (BitVec 8)) (sretShadowVa : BitVec 64)
  | verifySig
      (entryVa : BitVec 64) (stackNeed shadowSteps : Nat)
      (storageVa libcVa auxvPtr : BitVec 64)
      (pkBs msgBs sigBs : List (BitVec 8))
      (auxvPairs : List (BitVec 64 × BitVec 64))
      (retBool needStorageConc : Bool)

def HookDumpData.shadowSteps : HookDumpData → Nat
  | .dh _ _ s _ _ _ _ => s
  | .derivePk _ _ s _ _ _ => s
  | .verifySig _ _ s _ _ _ _ _ _ _ _ _ => s

def HookDumpData.hookKind : HookDumpData → String
  | .dh .. => "dh"
  | .derivePk .. => "derive_pk"
  | .verifySig .. => "verify_sig"

def fmtHookRecordJson (emitIdx : Nat) (name src dst : String) (data : HookDumpData) : String :=
  match data with
  | .dh entryVa stackNeed shadowSteps skBs pkBs outBs sretShadowVa =>
    s!"        \{\"idx\": {emitIdx}, \"kind\": \"hook\", \"hookKind\": \"dh\", \"name\": {jsonEscape name}, " ++
      s!"\"src\": {jsonEscape src}, \"dst\": {jsonEscape dst}, " ++
      s!"\"entryVa\": {jsonEscape (fmtBv64Lit entryVa)}, \"stackNeed\": {stackNeed}, \"shadowSteps\": {shadowSteps}, " ++
      s!"\"skHex\": {jsonEscape (bytesToHexLower skBs)}, \"pkHex\": {jsonEscape (bytesToHexLower pkBs)}, " ++
      s!"\"outHex\": {jsonEscape (bytesToHexLower outBs)}, \"sretShadowVa\": {jsonEscape (fmtBv64Lit sretShadowVa)}}"
  | .derivePk entryVa stackNeed shadowSteps skBs outBs sretShadowVa =>
    s!"        \{\"idx\": {emitIdx}, \"kind\": \"hook\", \"hookKind\": \"derive_pk\", \"name\": {jsonEscape name}, " ++
      s!"\"src\": {jsonEscape src}, \"dst\": {jsonEscape dst}, " ++
      s!"\"entryVa\": {jsonEscape (fmtBv64Lit entryVa)}, \"stackNeed\": {stackNeed}, \"shadowSteps\": {shadowSteps}, " ++
      s!"\"skHex\": {jsonEscape (bytesToHexLower skBs)}, \"outHex\": {jsonEscape (bytesToHexLower outBs)}, " ++
      s!"\"sretShadowVa\": {jsonEscape (fmtBv64Lit sretShadowVa)}}"
  | .verifySig entryVa stackNeed shadowSteps storageVa libcVa auxvPtr pkBs msgBs sigBs auxvPairs retBool needStorageConc =>
    let pairsStr := "[" ++ String.intercalate ", "
      (auxvPairs.map fun (k, v) => s!"[{k.toNat}, {v.toNat}]") ++ "]"
    s!"        \{\"idx\": {emitIdx}, \"kind\": \"hook\", \"hookKind\": \"verify_sig\", \"name\": {jsonEscape name}, " ++
      s!"\"src\": {jsonEscape src}, \"dst\": {jsonEscape dst}, " ++
      s!"\"entryVa\": {jsonEscape (fmtBv64Lit entryVa)}, \"stackNeed\": {stackNeed}, \"shadowSteps\": {shadowSteps}, " ++
      s!"\"storageVa\": {jsonEscape (fmtBv64Lit storageVa)}, \"libcVa\": {jsonEscape (fmtBv64Lit libcVa)}, " ++
      s!"\"auxvPtr\": {auxvPtr.toNat}, \"auxvPairs\": {pairsStr}, " ++
      s!"\"pkHex\": {jsonEscape (bytesToHexLower pkBs)}, \"msgHex\": {jsonEscape (bytesToHexLower msgBs)}, " ++
      s!"\"sigHex\": {jsonEscape (bytesToHexLower sigBs)}, \"retBool\": {fmtBool retBool}, " ++
      s!"\"needStorageConc\": {fmtBool needStorageConc}}"

/-- Executes an active Stage-1 hook at `ps` via shadow evaluation, applies
`PartialFastState.applyHookReturn` (plus `withGuardedStatic [(storageVa, 1)]` for `verify_sig`),
and returns `(psPost, hookDumpData)`. -/
def execStage1Hook (pb : PrebuiltElfPlaced) (ps : PartialFastState) (hook : ActiveHook) :
    Except String (PartialFastState × HookDumpData) := do
  if ps.fs.status != .Running then
    throw s!"execStage1Hook: non-Running status {reprStr ps.fs.status}"
  if ps.getGprTag Reg.x30 != .conc then
    throw s!"execStage1Hook: non-concrete x30 (LR) tag at pc={fmtBv64Lit ps.fs.pc}"
  if ps.fs.sp.toNat % 16 != 0 then
    throw s!"execStage1Hook: unaligned sp={fmtBv64Lit ps.fs.sp} at pc={fmtBv64Lit ps.fs.pc}"
  match hook with
  | .dh cfg =>
    if ps.fs.sp.toNat < cfg.stackNeed then
      throw s!"execStage1Hook(dh): sp={fmtBv64Lit ps.fs.sp} < stackNeed={cfg.stackNeed}"
    let some skRa := ps.resolvePtr Reg.x0 32
      | throw "execStage1Hook(dh): cannot resolve x0 (skPtr, 32B)"
    let some pkRa := ps.resolvePtr Reg.x1 32
      | throw "execStage1Hook(dh): cannot resolve x1 (pkPtr, 32B)"
    let some sretRa := ps.resolvePtr Reg.x8 32
      | throw "execStage1Hook(dh): cannot resolve x8 (sretPtr, 32B)"
    if !PartialFastState.memRangeAllConc ps.memTags skRa.shadowEa 32 then
      throw "execStage1Hook(dh): sk bytes not all concrete"
    if !PartialFastState.memRangeAllConc ps.memTags pkRa.shadowEa 32 then
      throw "execStage1Hook(dh): pk bytes not all concrete"
    let skBs := readShadowBytes ps.fs.mem skRa.shadowEa 32
    let pkBs := readShadowBytes ps.fs.mem pkRa.shadowEa 32
    let (psEnd, shadowSteps) ← runShadowHookToReturn pb ps cfg.stackNeed
    let outBs := readShadowBytes psEnd.fs.mem sretRa.shadowEa 32
    let psPost := ps.applyHookReturn cfg.stackNeed
      [{ shadowAddr := sretRa.shadowEa, bytes := outBs }]
      []
      []
    return (psPost, .dh cfg.entryVa cfg.stackNeed shadowSteps skBs pkBs outBs sretRa.shadowEa)
  | .derivePk cfg =>
    if ps.fs.sp.toNat < cfg.stackNeed then
      throw s!"execStage1Hook(derive_pk): sp={fmtBv64Lit ps.fs.sp} < stackNeed={cfg.stackNeed}"
    let some skRa := ps.resolvePtr Reg.x0 32
      | throw "execStage1Hook(derive_pk): cannot resolve x0 (skPtr, 32B)"
    let some sretRa := ps.resolvePtr Reg.x8 32
      | throw "execStage1Hook(derive_pk): cannot resolve x8 (sretPtr, 32B)"
    if !PartialFastState.memRangeAllConc ps.memTags skRa.shadowEa 32 then
      throw "execStage1Hook(derive_pk): sk bytes not all concrete"
    let skBs := readShadowBytes ps.fs.mem skRa.shadowEa 32
    let (psEnd, shadowSteps) ← runShadowHookToReturn pb ps cfg.stackNeed
    let outBs := readShadowBytes psEnd.fs.mem sretRa.shadowEa 32
    let psPost := ps.applyHookReturn cfg.stackNeed
      [{ shadowAddr := sretRa.shadowEa, bytes := outBs }]
      []
      []
    return (psPost, .derivePk cfg.entryVa cfg.stackNeed shadowSteps skBs outBs sretRa.shadowEa)
  | .verifySig cfg =>
    if ps.fs.sp.toNat < cfg.stackNeed then
      throw s!"execStage1Hook(verify_sig): sp={fmtBv64Lit ps.fs.sp} < stackNeed={cfg.stackNeed}"
    if ps.getGprTag Reg.x2 != .conc || ps.getGprTag Reg.x4 != .conc then
      throw "execStage1Hook(verify_sig): non-concrete msgLen (x2) or sigLen (x4)"
    let msgLen := (ps.fs.readReg64 Reg.x2).toNat
    let sigLen := (ps.fs.readReg64 Reg.x4).toNat
    let some pkRa := ps.resolvePtr Reg.x0 32
      | throw "execStage1Hook(verify_sig): cannot resolve x0 (pkPtr, 32B)"
    let some msgRa := ps.resolvePtr Reg.x1 msgLen
      | throw s!"execStage1Hook(verify_sig): cannot resolve x1 (msgPtr, {msgLen}B)"
    let some sigRa := ps.resolvePtr Reg.x3 sigLen
      | throw s!"execStage1Hook(verify_sig): cannot resolve x3 (sigPtr, {sigLen}B)"
    if !PartialFastState.memRangeAllConc ps.memTags pkRa.shadowEa 32 then
      throw "execStage1Hook(verify_sig): pk bytes not all concrete"
    if !PartialFastState.memRangeAllConc ps.memTags msgRa.shadowEa msgLen then
      throw "execStage1Hook(verify_sig): msg bytes not all concrete"
    if !PartialFastState.memRangeAllConc ps.memTags sigRa.shadowEa sigLen then
      throw "execStage1Hook(verify_sig): sig bytes not all concrete"
    if !PartialFastState.memRangeAllConc ps.memTags cfg.libcAuxvPtrVa 8 then
      throw "execStage1Hook(verify_sig): __libc+8 auxv pointer not concrete"
    let auxvPtr := ps.fs.mem.read64 cfg.libcAuxvPtrVa
    let auxvPairs ← readShadowAuxvPairs ps.fs.mem auxvPtr
    let auxvBytesLen := (auxvPairs.length + 1) * 16
    if !PartialFastState.memRangeAllConc ps.memTags auxvPtr auxvBytesLen then
      throw "execStage1Hook(verify_sig): auxv table bytes not all concrete"
    let pkBs := readShadowBytes ps.fs.mem pkRa.shadowEa 32
    let msgBs := readShadowBytes ps.fs.mem msgRa.shadowEa msgLen
    let sigBs := readShadowBytes ps.fs.mem sigRa.shadowEa sigLen
    let needStorageConc := ps.getMemTag cfg.storageVa == .conc
    let (psEnd, shadowSteps) ← runShadowHookToReturn pb ps cfg.stackNeed
    let x0Ret := psEnd.fs.readReg64 Reg.x0
    if x0Ret != 0#64 && x0Ret != 1#64 then
      throw s!"execStage1Hook(verify_sig): unexpected x0 return value {fmtBv64Lit x0Ret}"
    let retBool := x0Ret == 1#64
    let errnoAddr := ps.fs.tpidrEl0 - 0xa4#64
    let psPost0 := ps.applyHookReturn cfg.stackNeed
      []
      [(Reg.x0, if retBool then 1#64 else 0#64)]
      [(cfg.storageVa, 1), (errnoAddr, 4)]
    let hasGuard := psPost0.guardedStatic.any fun (a, l) => a == cfg.storageVa && l == 1
    let gs := if hasGuard then psPost0.guardedStatic else (cfg.storageVa, 1) :: psPost0.guardedStatic
    let psPost := psPost0.withGuardedStatic gs
    return (psPost, .verifySig cfg.entryVa cfg.stackNeed shadowSteps
      cfg.storageVa cfg.libcVa auxvPtr pkBs msgBs sigBs auxvPairs retBool needStorageConc)

/-- Result of single-step walking under `fastStepCachedPartial` looking for hook entry or halt. -/
inductive PartialWalkResult where
  | hitHook (steps : Nat) (psAtHook : PartialFastState) (hook : ActiveHook) (ic : BinTree StepEntryPlaced)
  | halted  (steps : Nat) (psEnd : PartialFastState) (ic : BinTree StepEntryPlaced)
  | ranFull (steps : Nat) (psEnd : PartialFastState) (ic : BinTree StepEntryPlaced)

def icHitsAnyHook (ic : BinTree StepEntryPlaced) (hcfg : Stage1HookCfg) : Bool :=
  hcfg.hookPcs.any fun va => (btGet progPlacedDepth ic (va.toNat / 4)).isSome

def stepToHookOrHaltPartial (pb : PrebuiltElfPlaced) (hcfg : Stage1HookCfg)
    (startPs : PartialFastState) (maxSteps : Nat) : Except String PartialWalkResult := do
  let mut cur := startPs
  let mut ic : BinTree StepEntryPlaced := .empty
  let mut k : Nat := 0
  while k < maxSteps && cur.fs.status == .Running do
    if k > 0 then
      if let some hk := hcfg.matchPc cur.fs.pc then
        return .hitHook k cur hk ic
    match fastStepCachedPartial pb.prog ic cur with
    | some (ic', nxt) =>
      ic := ic'
      cur := nxt
      k := k + 1
    | none =>
      let w := cur.fs.mem.read32 cur.fs.pc
      throw s!"step_offset={k} pc={fmtBv64Lit cur.fs.pc} sp={fmtBv64Lit cur.fs.sp} x8={(cur.fs.readReg64 Reg.x8).toNat} word={fmtBv32Lit w} decoded={reprStr (Arm64.decode w)} pstatePoison={cur.pstatePoison} fpsrPoison={cur.fpsrPoison} mmaps={cur.mmaps.length} gprTagsEmpty={cur.gprTags == .empty} memTagsEmpty={cur.memTags == .empty}"
  if cur.fs.status != .Running then
    return .halted k cur ic
  if k > 0 then
    if let some hk := hcfg.matchPc cur.fs.pc then
      return .hitHook k cur hk ic
  return .ranFull k cur ic

/-- Result of adaptive partial chunk selection from `startPs`. -/
inductive PartialChunkResult where
  | pow2Cont   (exp : Nat) (psNext : PartialFastState) (ic : BinTree StepEntryPlaced)
  | pow2ToHook (exp : Nat) (psAtHook : PartialFastState) (hook : ActiveHook) (ic : BinTree StepEntryPlaced)
  | exactToHook (steps : Nat) (psAtHook : PartialFastState) (hook : ActiveHook) (ic : BinTree StepEntryPlaced)
  | haltedPow2 (exp : Nat) (psEnd : PartialFastState) (remSteps : Nat) (ic : BinTree StepEntryPlaced)

def partialChunkMemPenalty (chunkIdx : Nat) (startPs ps : PartialFastState) : Nat :=
  if chunkIdx ≤ 1 || ps.fs.brk != startPs.fs.brk || ps.mmaps.length != startPs.mmaps.length then
    3200
  else
    0

/-- Adaptive binary-doubling chunk selector over `PartialFastState` (`fastRunPow2CachedPartial`),
stopping cleanly at active Stage-1 hook entry PCs (producing an exact `< 2^minExp` chunk or a
`2^exp` chunk landing directly on hook entry) or program termination. -/
partial def chooseChunkPartial (pb : PrebuiltElfPlaced) (cfg : ChunkCfg) (hcfg : Stage1HookCfg)
    (chunkIdx : Nat) (startPs : PartialFastState) : Except String PartialChunkResult := do
  if startPs.fs.status != .Running then
    return .haltedPow2 cfg.minExp startPs 0 .empty
  match fastRunPow2CachedPartial pb.prog cfg.minExp .empty startPs with
  | none =>
    match ← stepToHookOrHaltPartial pb hcfg startPs (2 ^ cfg.minExp) with
    | .hitHook k psAtHook hk ic =>
      return .exactToHook k psAtHook hk ic
    | .halted rem psEnd ic =>
      return .haltedPow2 cfg.minExp psEnd rem ic
    | .ranFull _ _ _ =>
      throw s!"chooseChunkPartial: fastRunPow2CachedPartial=none at exp={cfg.minExp} but walk succeeded"
  | some (ic0, ps0) =>
    if icHitsAnyHook ic0 hcfg then
      match ← stepToHookOrHaltPartial pb hcfg startPs (2 ^ cfg.minExp) with
      | .hitHook k psAtHook hk ic =>
        return .exactToHook k psAtHook hk ic
      | .halted rem psEnd ic =>
        return .haltedPow2 cfg.minExp psEnd rem ic
      | .ranFull _ _ _ =>
        throw s!"chooseChunkPartial: icHitsAnyHook=true at exp={cfg.minExp} but walk found no hook"
    if ps0.fs.status != .Running then
      match ← stepToHookOrHaltPartial pb hcfg startPs (2 ^ cfg.minExp) with
      | .hitHook k psAtHook hk ic =>
        return .exactToHook k psAtHook hk ic
      | .halted rem psEnd ic =>
        return .haltedPow2 cfg.minExp psEnd rem ic
      | .ranFull _ _ _ =>
        throw s!"chooseChunkPartial: halted at exp={cfg.minExp} but walk stayed Running"
    if let some hk := hcfg.matchPc ps0.fs.pc then
      return .pow2ToHook cfg.minExp ps0 hk ic0
    let mut e := cfg.minExp
    let mut icW := scanICacheWeight ic0
    let mut icCur := ic0
    let mut psCur := ps0
    let c0 := partialChunkMemPenalty chunkIdx startPs psCur + (2 ^ e) + icW
    if e >= cfg.maxExp || c0 > cfg.budget then
      return .pow2Cont e psCur icCur
    while e < cfg.maxExp do
      let lbNext := partialChunkMemPenalty chunkIdx startPs psCur + (2 ^ (e + 1)) + icW
      if cfg.minExp < cfg.maxExp && lbNext > cfg.budget then
        return .pow2Cont e psCur icCur
      match fastRunPow2CachedPartial pb.prog e icCur psCur with
      | none =>
        -- Do not cross into a hook or stall mid-chunk; emit clean prefix.
        return .pow2Cont e psCur icCur
      | some (icNext, psNext) =>
        if icHitsAnyHook icNext hcfg then
          -- Hook occurs strictly inside the second half; emit clean prefix.
          return .pow2Cont e psCur icCur
        let icWNext := scanICacheWeight icNext
        let cNext := partialChunkMemPenalty chunkIdx startPs psNext + (2 ^ (e + 1)) + icWNext
        if psNext.fs.status != .Running then
          if cfg.minExp == cfg.maxExp || cNext ≤ cfg.budget then
            match ← stepToHookOrHaltPartial pb hcfg psCur (2 ^ e) with
            | .hitHook _ _ _ _ =>
              return .pow2Cont e psCur icCur
            | .halted remTail psEnd _ =>
              return .haltedPow2 (e + 1) psEnd ((2 ^ e) + remTail) icNext
            | .ranFull _ _ _ =>
              return .pow2Cont e psCur icCur
          else
            return .pow2Cont e psCur icCur
        if let some hk := hcfg.matchPc psNext.fs.pc then
          if cfg.minExp == cfg.maxExp || cNext ≤ cfg.budget then
            return .pow2ToHook (e + 1) psNext hk icNext
          else
            return .pow2Cont e psCur icCur
        if cfg.minExp < cfg.maxExp && cNext > cfg.budget then
          return .pow2Cont e psCur icCur
        e := e + 1
        icW := icWNext
        icCur := icNext
        psCur := psNext
    return .pow2Cont e psCur icCur

/-! ## Relocatable Adaptive Stepper (`chooseChunkReloc`) -/

/-- Result of adaptive chunk selection on `RelocState`. -/
inductive RelocChunkChoice where
  | running (exp : Nat) (stNext : RelocState) (ic : BinTree StepEntryPlaced)
  | halted (exp : Nat) (stNext : RelocState) (remSteps : Nat)
      (ic : BinTree StepEntryPlaced) (usedAbortSig : Bool)
  | forkAt (stepsBefore : Nat) (forkSt b0 b1 : RelocState)

partial def countExactStepsInChunkReloc (pb : PrebuiltElfPlaced) (startSt : RelocState)
    (maxSteps : Nat) : Except String Nat := Id.run do
  let mut ic : BinTree StepEntryPlaced := .empty
  let mut cur := startSt
  let mut k : Nat := 0
  while k < maxSteps && cur.fs.status == .Running do
    match relocStepCached pb.prog ic cur with
    | some (ic', nxt) =>
      ic := ic'
      cur := nxt
      k := k + 1
    | none =>
      let w := cur.fs.mem.read32 cur.fs.pc
      return .error
        s!"step_offset={k} pc={fmtBv64Lit cur.fs.pc} sp={fmtBv64Lit cur.fs.sp} x8={(cur.fs.readReg64 Reg.x8).toNat} word={fmtBv32Lit w} decoded={reprStr (Arm64.decode w)}"
  return .ok k

partial def countExactStepsInChunkRelocAbortSig (pb : PrebuiltElfPlaced) (startSt : RelocState)
    (maxSteps : Nat) : Except String (Nat × RelocAbortSigState) := Id.run do
  let mut ic : BinTree StepEntryPlaced := .empty
  let mut ast : RelocAbortSigState := { st := startSt, sigMask := 0#64, sigPending := 0#64 }
  let mut k : Nat := 0
  while k < maxSteps && ast.st.fs.status == .Running do
    match relocStepCachedAbortSig pb.prog ic ast with
    | some (ic', nxt) =>
      ic := ic'
      ast := nxt
      k := k + 1
    | none =>
      let cur := ast.st.fs
      let w := cur.mem.read32 cur.pc
      return .error
        s!"step_offset={k} pc={fmtBv64Lit cur.pc} sp={fmtBv64Lit cur.sp} x8={(cur.readReg64 Reg.x8).toNat} sigMask={fmtBv64Lit ast.sigMask} sigPending={fmtBv64Lit ast.sigPending} word={fmtBv32Lit w} decoded={reprStr (Arm64.decode w)}"
  return .ok (k, ast)

def chunkRelocMemPenalty (chunkIdx : Nat) (startSt st : RelocState) : Nat :=
  if st.fs.physMemAvail != startSt.fs.physMemAvail || st.rm.regions != startSt.rm.regions then
    4500
  else
    chunkMemPenalty chunkIdx startSt.fs st.fs

/-- Advances one chunk from `startSt` using `relocRunPow2Cached`, detecting explicit non-reconverging
`cbz` forks via `relocForkStep` and falling back to `relocRunPow2CachedAbortSig` for `SIGABRT` tails. -/
partial def chooseChunkReloc (pb : PrebuiltElfPlaced) (cfg : ChunkCfg) (chunkIdx : Nat)
    (startSt : RelocState) : Except String RelocChunkChoice := do
  if startSt.fs.status != .Running then
    return .halted cfg.minExp startSt 0 .empty false
  match relocRunPow2Cached pb.prog cfg.minExp .empty startSt with
  | none =>
    -- Locate the exact step within `2 ^ cfg.minExp` where `relocStepCached` returns `none`.
    let mut ic : BinTree StepEntryPlaced := .empty
    let mut cur := startSt
    let mut k : Nat := 0
    let limit := 2 ^ cfg.minExp
    let mut foundNone := false
    while k < limit && cur.fs.status == .Running do
      match relocStepCached pb.prog ic cur with
      | some (ic', nxt) =>
        ic := ic'
        cur := nxt
        k := k + 1
      | none =>
        foundNone := true
        break
    if foundNone then
      match relocForkStep pb.prog cur with
      | some (b0, b1) =>
        return .forkAt k cur b0 b1
      | none => pure ()
    -- Otherwise try the `SIGABRT` signal-tracking tail from `sigMask = 0, sigPending = 0`.
    let astInit : RelocAbortSigState := { st := startSt, sigMask := 0#64, sigPending := 0#64 }
    let maxAbortExp := Nat.max cfg.maxExp (cfg.minExp + 2)
    let mut e := cfg.minExp
    while e ≤ maxAbortExp do
      match relocRunPow2CachedAbortSig pb.prog e .empty astInit with
      | none =>
        match countExactStepsInChunkRelocAbortSig pb startSt (2 ^ e) with
        | .error diag => throw diag
        | .ok (ka, _) =>
          throw s!"relocRunPow2CachedAbortSig=none at exp={e} after {ka} steps"
      | some (icEnd, astEnd) =>
        if astEnd.st.fs.status != .Running then
          let (rem, _) ← countExactStepsInChunkRelocAbortSig pb startSt (2 ^ e)
          return .halted e astEnd.st rem icEnd true
        e := e + 1
    throw s!"RelocAbortSigState entered at chunk={chunkIdx} but remained Running after 2^{maxAbortExp} steps"
  | some (ic0, st0) =>
    if st0.fs.status != .Running then
      let rem ← countExactStepsInChunkReloc pb startSt (2 ^ cfg.minExp)
      return .halted cfg.minExp st0 rem ic0 false
    let mut e := cfg.minExp
    let mut icW := scanICacheWeight ic0
    let mut icCur := ic0
    let mut stCur := st0
    let c0 := chunkRelocMemPenalty chunkIdx startSt stCur + (2 ^ e) + icW
    if e >= cfg.maxExp || c0 > cfg.budget then
      return .running e stCur icCur
    while e < cfg.maxExp do
      let lbNext := chunkRelocMemPenalty chunkIdx startSt stCur + (2 ^ (e + 1)) + icW
      if cfg.minExp < cfg.maxExp && lbNext > cfg.budget then
        return .running e stCur icCur
      match relocRunPow2Cached pb.prog e icCur stCur with
      | none =>
        return .running e stCur icCur
      | some (icNext, stNext) =>
        let icWNext := scanICacheWeight icNext
        let cNext := chunkRelocMemPenalty chunkIdx startSt stNext + (2 ^ (e + 1)) + icWNext
        if stNext.fs.status != .Running then
          if cfg.minExp == cfg.maxExp || cNext ≤ cfg.budget then
            let remTail ← countExactStepsInChunkReloc pb stCur (2 ^ e)
            return .halted (e + 1) stNext ((2 ^ e) + remTail) icNext false
          else
            return .running e stCur icCur
        if cfg.minExp < cfg.maxExp && cNext > cfg.budget then
          return .running e stCur icCur
        e := e + 1
        icW := icWNext
        icCur := icNext
        stCur := stNext
    return .running e stCur icCur

end Symbolic.BugInjection.Disproofs.Impl.CkptDump.CommonPlaced
