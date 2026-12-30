/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Lean.Data.Json
public import X86.Trusted

/-!
# Line-Delimited JSON Oracle Server (`X86.Testing.Harness.Serve`)

- **Layer / Role**: Untrusted `X86/Testing/Harness/` differential oracle server (`Role::Test`).
- **Purpose & Key Exports**: Implements the line-delimited JSON stdin/stdout wire protocol for
  `x86_diff_eval --serve`, matching the Rust `X86TestInput` / `X86State` / `X86StepOutput` /
  `X86Outcome` / `X86FaultKind` data model in `tools/isa-oracle/src/x86.rs`.
  Supports commands `"load"`, `"step"`, `"run"`, `"run_batch"`, and `"decode"`.
-/

public section

namespace X86.Testing.Harness

open Lean
open X86

/-- Sentinel `exit_rip` (`u64::MAX`) indicating no early-exit RIP stop condition. -/
def noExitRip : UInt64 := 0xffffffffffffffff

/-- Default user-space `RFLAGS` value (`IF | reserved_bit_1 = 0x202`). -/
def defaultRflags : UInt64 := 0x0202

/-- Default architectural `MXCSR` value (`0x1F80`). -/
def defaultMxcsr : UInt32 := 0x1f80

/-- All 16 architectural GPRs in hardware encoding order (`RAX..R15`). -/
def allGprOrder : Array Reg64 :=
  #[.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
    .r8,  .r9,  .r10, .r11, .r12, .r13, .r14, .r15]

/-- All 16 architectural XMM registers in hardware encoding order (`XMM0..XMM15`). -/
def allXmmOrder : Array XmmReg :=
  #[.xmm0,  .xmm1,  .xmm2,  .xmm3,  .xmm4,  .xmm5,  .xmm6,  .xmm7,
    .xmm8,  .xmm9,  .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]

/-- Upper 16 AVX-512 ZMM registers in hardware encoding order (`ZMM16..ZMM31`). -/
def allZmm16_31Order : Array ZmmReg :=
  #[.zmm16, .zmm17, .zmm18, .zmm19, .zmm20, .zmm21, .zmm22, .zmm23,
    .zmm24, .zmm25, .zmm26, .zmm27, .zmm28, .zmm29, .zmm30, .zmm31]

/-- All 8 architectural AVX-512 opmask registers in hardware encoding order (`k0..k7`). -/
def allKMaskOrder : Array KMaskReg :=
  #[.k0, .k1, .k2, .k3, .k4, .k5, .k6, .k7]

/-- Loaded session state for `x86_diff_eval --serve`. -/
structure ServedSession where
  state    : X86.State := { cpu := CpuProfile.x86_64_v3_crypto, os := {} }
  watch    : Array (UInt64 × Nat) := #[]
  exitRip  : UInt64 := noExitRip
  maxSteps : Nat := 1
  deriving Inhabited

/-- Execution outcome returned by `step`, `run`, and `run_batch`. -/
inductive ServedOutcome where
  | ok (state : X86.State) (watch : Array (UInt64 × Nat))
      (undefFlags : UInt64) (undefGpr : UInt16) (undefGprHi32 : UInt16) (steps : Nat)
  | unmodeled (rip : UInt64) (bytes : List UInt8) (msg : String)
  | fault (rip : UInt64) (kind : String) (msg : String)
  | stepLimit (state : X86.State) (watch : Array (UInt64 × Nat)) (steps : Nat)
  | error (msg : String)

/-! ## Undefined-Output Mask Conversion & Fault Classification -/

/-- Pack an `RFlagsMask` into the architectural `RFLAGS` bitmask (`CF=0, PF=2, AF=4, ZF=6,
    SF=7, OF=11`), matching `RFLAGS_*` constants in `tools/isa-oracle/src/x86.rs`. -/
def undefFlagsToU64 (m : RFlagsMask) : UInt64 :=
  (if m.cf then (1 : UInt64) <<< 0 else 0) |||
  (if m.pf then (1 : UInt64) <<< 2 else 0) |||
  (if m.af then (1 : UInt64) <<< 4 else 0) |||
  (if m.zf then (1 : UInt64) <<< 6 else 0) |||
  (if m.sf then (1 : UInt64) <<< 7 else 0) |||
  (if m.of then (1 : UInt64) <<< 11 else 0)

/-- Classify an x86-64 `ExecStatus` exception string into `X86FaultKind` wire names
    (`"unmapped"`, `"misaligned"`, `"undefined"`, `"arithmetic"`, `"trap"`, `"syscall"`, `"other"`). -/
def classifyFaultMsg (msg : String) : String :=
  if msg.startsWith "#PF" then "unmapped"
  else if msg.startsWith "#AC" then "misaligned"
  else if msg.startsWith "#UD" then "undefined"
  else if msg.startsWith "#DE" || msg.startsWith "#OF" || msg.startsWith "#XM" then "arithmetic"
  else if msg.startsWith "#BP" then "trap"
  else if msg == "unmodeled syscall" then "syscall"
  else "other"

/-! ## Flexible JSON Parsing Helpers -/

private def hexDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def parseNatStr (s : String) : Except String Nat :=
  let t := s.trimAscii.toString
  if t.startsWith "0x" || t.startsWith "0X" then
    let hex := (t.drop 2).toString
    if hex.isEmpty then .error s!"empty hex integer: {s}"
    else
      hex.toList.foldlM (fun acc c =>
        if c == '_' then .ok acc
        else match hexDigitVal c with
          | some d => .ok (acc * 16 + d)
          | none   => .error s!"invalid hex digit '{c}' in {s}") 0
  else
    match t.toNat? with
    | some n => .ok n
    | none   => .error s!"invalid integer string: {s}"

private def parseNatJson (j : Json) : Except String Nat :=
  match j with
  | .num n =>
    if n.exponent == 0 && n.mantissa ≥ 0 then .ok n.mantissa.toNat
    else .error s!"expected non-negative integer, got {j.compress}"
  | .str s => parseNatStr s
  | _ => .error s!"expected integer, got {j.compress}"

private def parseU64Json (j : Json) : Except String UInt64 := do
  let n ← parseNatJson j
  pure n.toUInt64

private def parseU32Json (j : Json) : Except String UInt32 := do
  let n ← parseNatJson j
  pure n.toUInt32

private def parseU8Json (j : Json) : Except String UInt8 := do
  let n ← parseNatJson j
  if n < 256 then pure n.toUInt8
  else .error s!"byte out of range: {n}"

private def parseU128Json (j : Json) : Except String (BitVec 128) :=
  match j with
  | .arr #[loJ, hiJ] => do
    let lo ← parseU64Json loJ
    let hi ← parseU64Json hiJ
    pure ((BitVec.ofNat 64 hi.toNat) ++ (BitVec.ofNat 64 lo.toNat))
  | .num _ | .str _ => do
    let n ← parseNatJson j
    pure (BitVec.ofNat 128 n)
  | _ => .error s!"expected [lo64, hi64] or integer/hex u128, got {j.compress}"

private def parseU64ChunkArray (expected : Nat) (label : String) (j : Json) :
    Except String (Array UInt64) :=
  match j with
  | .arr arr => do
    if arr.size != expected then
      throw s!"'{label}' entry must have length {expected}, got {arr.size}"
    arr.mapM parseU64Json
  | _ => .error s!"'{label}' entry must be an array of {expected} u64s, got {j.compress}"

private def parseHexBytes (s : String) : Except String ByteArray := do
  let t0 := s.trimAscii.toString
  let t := if t0.startsWith "0x" || t0.startsWith "0X" then (t0.drop 2).toString else t0
  let chars := t.toList.filter fun c => !c.isWhitespace && c != '_'
  if chars.length % 2 != 0 then
    .error s!"odd number of hex digits in byte string: {s}"
  let mut out := ByteArray.emptyWithCapacity (chars.length / 2)
  let mut rem := chars
  while !rem.isEmpty do
    match rem with
    | c1 :: c2 :: rest =>
      match hexDigitVal c1, hexDigitVal c2 with
      | some hi, some lo =>
        out := out.push (hi * 16 + lo).toUInt8
        rem := rest
      | _, _ =>
        throw s!"invalid hex byte '{c1}{c2}' in {s}"
    | _ =>
      throw s!"odd hex byte tail in {s}"
  pure out

private def parseBytesJson (j : Json) : Except String ByteArray :=
  match j with
  | .arr arr => do
    let mut out := ByteArray.emptyWithCapacity arr.size
    for item in arr do
      let b ← parseU8Json item
      out := out.push b
    pure out
  | .str s => parseHexBytes s
  | _ => .error s!"expected byte array or hex string, got {j.compress}"

private def getObjField? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok v    => some v
  | .error _ => none

private def parseAddrBytesEntry (j : Json) : Except String (UInt64 × ByteArray) :=
  match j with
  | .arr #[addrJ, bytesJ] => do
    let addr ← parseU64Json addrJ
    let bs ← parseBytesJson bytesJ
    pure (addr, bs)
  | .obj _ => do
    let addrJ ← j.getObjVal? "addr"
    let bytesJ ← j.getObjVal? "bytes"
    let addr ← parseU64Json addrJ
    let bs ← parseBytesJson bytesJ
    pure (addr, bs)
  | _ => .error s!"expected [addr, bytes] or object, got {j.compress}"

private def parseMappedEntry (j : Json) : Except String (UInt64 × UInt64 × UInt8) :=
  match j with
  | .arr #[addrJ, lenJ, permsJ] => do
    let addr ← parseU64Json addrJ
    let len ← parseU64Json lenJ
    let perms ← parseU8Json permsJ
    pure (addr, len, perms)
  | .obj _ => do
    let addrJ ← j.getObjVal? "addr"
    let lenJ ← j.getObjVal? "len"
    let permsJ ← j.getObjVal? "perms"
    let addr ← parseU64Json addrJ
    let len ← parseU64Json lenJ
    let perms ← parseU8Json permsJ
    pure (addr, len, perms)
  | _ => .error s!"expected [addr, len, perms] or object, got {j.compress}"

private def parseWatchEntry (j : Json) : Except String (UInt64 × Nat) :=
  match j with
  | .arr #[addrJ, lenJ] => do
    let addr ← parseU64Json addrJ
    let len ← parseNatJson lenJ
    pure (addr, len)
  | .obj _ => do
    let addrJ ← j.getObjVal? "addr"
    let lenJ ← j.getObjVal? "len"
    let addr ← parseU64Json addrJ
    let len ← parseNatJson lenJ
    pure (addr, len)
  | _ => .error s!"expected [addr, len] or object, got {j.compress}"

private def parseInitialMem (j : Json) : Except String (Array (UInt64 × UInt8)) :=
  match j with
  | .obj kvs => do
    let mut out : Array (UInt64 × UInt8) := #[]
    for (k, v) in kvs.toList do
      let addr ← parseNatStr k
      let b ← parseU8Json v
      out := out.push (addr.toUInt64, b)
    pure out
  | .arr arr => do
    let mut out := Array.mkEmpty arr.size
    for item in arr do
      match item with
      | .arr #[aJ, bJ] =>
        let a ← parseU64Json aJ
        let b ← parseU8Json bJ
        out := out.push (a, b)
      | _ => throw s!"expected [addr, byte] in initial.mem, got {item.compress}"
    pure out
  | _ => .error s!"expected object or array for initial.mem, got {j.compress}"

/-! ## Memory Construction & Session Loading -/

private def lookupBlockByte (blocks : Array (UInt64 × ByteArray)) (au : UInt64) : Option UInt8 :=
  Id.run do
    let mut res : Option UInt8 := none
    for (base, bs) in blocks do
      if au ≥ base then
        let idx := (au - base).toNat
        if idx < bs.size then
          res := some (bs.get! idx)
    return res

private def lookupInitialMemByte (initMem : Array (UInt64 × UInt8)) (au : UInt64) : Option UInt8 :=
  Id.run do
    let mut res : Option UInt8 := none
    for (addr, b) in initMem do
      if addr == au then
        res := some b
    return res

private def lookupMappedPerms (mapped : Array (UInt64 × UInt64 × UInt8)) (au : UInt64) :
    Option UInt8 := Id.run do
  let mut found := false
  let mut acc : UInt8 := 0
  for (base, len, perms) in mapped do
    if len > 0 && au ≥ base && (au - base) < len then
      found := true
      acc := acc ||| perms
  return if found then some acc else none

private def permOfBits (bits : UInt8) : AsmCore.Perm :=
  { r := (bits &&& 1) != 0
    w := (bits &&& 2) != 0
    x := (bits &&& 4) != 0 }

/-- Parse an optional `"cpu_profile"` string into a `CpuProfile`. -/
def parseCpuProfile (s : String) : Except String CpuProfile :=
  match s with
  | "baseline"         => .ok CpuProfile.baseline
  | "x86_64_v2"        => .ok CpuProfile.x86_64_v2
  | "x86_64_v3"        => .ok CpuProfile.x86_64_v3
  | "x86_64_v3_crypto" => .ok CpuProfile.x86_64_v3_crypto
  | "x86_64_v4_crypto" => .ok CpuProfile.x86_64_v4_crypto
  | other              => .error s!"unknown cpu_profile: {other}"

private def parseBoolJson (k : String) (j : Json) : Except String Bool :=
  match j with
  | .bool b => .ok b
  | other   => .error s!"cpu_profile.{k} must be a bool, got {other.compress}"

/-- Parse a `"cpu_profile"` JSON value (either a preset string or an object with optional
    `"base"`/`"preset"` plus per-feature boolean overrides including all AVX-512 flags). -/
def parseCpuProfileJson (j : Json) : Except String CpuProfile :=
  match j with
  | .str s => parseCpuProfile s
  | .obj kvs => do
    let mut prof ←
      match (getObjField? j "base").orElse (fun _ => getObjField? j "preset") with
      | none | some .null => pure CpuProfile.baseline
      | some (.str s)     => parseCpuProfile s
      | some other        => throw s!"cpu_profile.base must be a string, got {other.compress}"
    for (k, v) in kvs.toList do
      match k with
      | "base" | "preset" => pure ()
      | "vendor" =>
        match v with
        | .str "generic" => prof := { prof with vendor := .generic }
        | .str "intel"   => prof := { prof with vendor := .intel }
        | .str "amd"     => prof := { prof with vendor := .amd }
        | other          => throw s!"invalid cpu_profile.vendor: {other.compress}"
      | "sse3"            => prof := { prof with sse3            := (← parseBoolJson k v) }
      | "pclmulqdq"       => prof := { prof with pclmulqdq       := (← parseBoolJson k v) }
      | "ssse3"           => prof := { prof with ssse3           := (← parseBoolJson k v) }
      | "fma"             => prof := { prof with fma             := (← parseBoolJson k v) }
      | "cmpxchg16b"      => prof := { prof with cmpxchg16b      := (← parseBoolJson k v) }
      | "sse4_1"          => prof := { prof with sse4_1          := (← parseBoolJson k v) }
      | "sse4_2"          => prof := { prof with sse4_2          := (← parseBoolJson k v) }
      | "movbe"           => prof := { prof with movbe           := (← parseBoolJson k v) }
      | "popcnt"          => prof := { prof with popcnt          := (← parseBoolJson k v) }
      | "aes"             => prof := { prof with aes             := (← parseBoolJson k v) }
      | "xsave"           => prof := { prof with xsave           := (← parseBoolJson k v) }
      | "osxsave"         => prof := { prof with osxsave         := (← parseBoolJson k v) }
      | "avx"             => prof := { prof with avx             := (← parseBoolJson k v) }
      | "f16c"            => prof := { prof with f16c            := (← parseBoolJson k v) }
      | "rdrand"          => prof := { prof with rdrand          := (← parseBoolJson k v) }
      | "fsgsbase"        => prof := { prof with fsgsbase        := (← parseBoolJson k v) }
      | "bmi1"            => prof := { prof with bmi1            := (← parseBoolJson k v) }
      | "avx2"            => prof := { prof with avx2            := (← parseBoolJson k v) }
      | "bmi2"            => prof := { prof with bmi2            := (← parseBoolJson k v) }
      | "erms"            => prof := { prof with erms            := (← parseBoolJson k v) }
      | "avx512f"         => prof := { prof with avx512f         := (← parseBoolJson k v) }
      | "avx512dq"        => prof := { prof with avx512dq        := (← parseBoolJson k v) }
      | "rdseed"          => prof := { prof with rdseed          := (← parseBoolJson k v) }
      | "adx"             => prof := { prof with adx             := (← parseBoolJson k v) }
      | "avx512ifma"      => prof := { prof with avx512ifma      := (← parseBoolJson k v) }
      | "clflushopt"      => prof := { prof with clflushopt      := (← parseBoolJson k v) }
      | "clwb"            => prof := { prof with clwb            := (← parseBoolJson k v) }
      | "avx512cd"        => prof := { prof with avx512cd        := (← parseBoolJson k v) }
      | "sha"             => prof := { prof with sha             := (← parseBoolJson k v) }
      | "avx512bw"        => prof := { prof with avx512bw        := (← parseBoolJson k v) }
      | "avx512vl"        => prof := { prof with avx512vl        := (← parseBoolJson k v) }
      | "avx512vbmi"      => prof := { prof with avx512vbmi      := (← parseBoolJson k v) }
      | "avx512vbmi2"     => prof := { prof with avx512vbmi2     := (← parseBoolJson k v) }
      | "gfni"            => prof := { prof with gfni            := (← parseBoolJson k v) }
      | "vaes"            => prof := { prof with vaes            := (← parseBoolJson k v) }
      | "vpclmulqdq"      => prof := { prof with vpclmulqdq      := (← parseBoolJson k v) }
      | "avx512vnni"      => prof := { prof with avx512vnni      := (← parseBoolJson k v) }
      | "avx512bitalg"    => prof := { prof with avx512bitalg    := (← parseBoolJson k v) }
      | "avx512vpopcntdq" => prof := { prof with avx512vpopcntdq := (← parseBoolJson k v) }
      | "rdpid"           => prof := { prof with rdpid           := (← parseBoolJson k v) }
      | "fsrm"            => prof := { prof with fsrm            := (← parseBoolJson k v) }
      | "lahf_lm" | "lahfLm" => prof := { prof with lahfLm       := (← parseBoolJson k v) }
      | "lzcnt"           => prof := { prof with lzcnt           := (← parseBoolJson k v) }
      | "prefetchw"       => prof := { prof with prefetchw       := (← parseBoolJson k v) }
      | "rdtscp"          => prof := { prof with rdtscp          := (← parseBoolJson k v) }
      | "os_avx" | "osAvx"       => prof := { prof with osAvx    := (← parseBoolJson k v) }
      | "os_avx512" | "osAvx512" => prof := { prof with osAvx512 := (← parseBoolJson k v) }
      | other => throw s!"unknown cpu_profile field: {other}"
    pure prof
  | other => .error s!"'cpu_profile' must be a string or object, got {other.compress}"

private def parseCpuProfileField (j : Json) (fallback : Option Json := none) :
    Except String CpuProfile :=
  match (getObjField? j "cpu_profile").orElse (fun _ => fallback) with
  | none | some .null => .ok CpuProfile.x86_64_v3_crypto
  | some v            => parseCpuProfileJson v

/-- Decode an `X86TestInput` JSON object into a `ServedSession`. -/
def loadSessionFromJson (j : Json) (fallbackCpu : Option Json := none) :
    Except String ServedSession := do
  let cpuProfile ← parseCpuProfileField j fallbackCpu
  let codeBlocks ←
    match getObjField? j "code" with
    | some (.arr arr) => arr.mapM parseAddrBytesEntry
    | none            => pure #[]
    | some other      => throw s!"'code' must be an array, got {other.compress}"
  let memWrites ←
    match getObjField? j "mem" with
    | some (.arr arr) => arr.mapM parseAddrBytesEntry
    | none            => pure #[]
    | some other      => throw s!"'mem' must be an array, got {other.compress}"
  let mapped ←
    match getObjField? j "mapped" with
    | some (.arr arr) => arr.mapM parseMappedEntry
    | none            => pure #[]
    | some other      => throw s!"'mapped' must be an array, got {other.compress}"
  let watch ←
    match getObjField? j "watch" with
    | some (.arr arr) => arr.mapM parseWatchEntry
    | none            => pure #[]
    | some other      => throw s!"'watch' must be an array, got {other.compress}"
  let exitRip ←
    match getObjField? j "exit_rip" with
    | none | some .null => pure noExitRip
    | some v            => parseU64Json v
  let maxSteps ←
    match getObjField? j "max_steps" with
    | none | some .null => pure 1
    | some v            => parseNatJson v

  let initJ := (getObjField? j "initial").getD (Json.mkObj [])
  let mut rf : RegFile := RegFile.empty
  match getObjField? initJ "gpr" with
  | some (.arr arr) =>
    if arr.size != 16 then
      throw s!"'initial.gpr' must have length 16, got {arr.size}"
    for idx in [0:16] do
      let v ← parseU64Json arr[idx]!
      rf := rf.set allGprOrder[idx]! (BitVec.ofNat 64 v.toNat)
  | none => pure ()
  | some other => throw s!"'initial.gpr' must be an array, got {other.compress}"

  let mut xf : XmmRegFile := XmmRegFile.empty
  match getObjField? initJ "xmm" with
  | some (.arr arr) =>
    if arr.size != 16 then
      throw s!"'initial.xmm' must have length 16, got {arr.size}"
    for idx in [0:16] do
      let v ← parseU128Json arr[idx]!
      xf := xf.set allXmmOrder[idx]! v
  | none => pure ()
  | some other => throw s!"'initial.xmm' must be an array, got {other.compress}"

  let mut vf : VecHiFile := VecHiFile.empty
  match (getObjField? initJ "ymm_hi").orElse (fun _ => getObjField? j "ymm_hi") with
  | some (.arr arr) =>
    if arr.size != 16 then
      throw s!"'ymm_hi' must have length 16, got {arr.size}"
    for idx in [0:16] do
      let v ← parseU128Json arr[idx]!
      vf := vf.setHi16 allXmmOrder[idx]! (v.zeroExtend 384)
  | none | some .null => pure ()
  | some other => throw s!"'ymm_hi' must be an array, got {other.compress}"

  match (getObjField? initJ "zmm_hi").orElse (fun _ => getObjField? j "zmm_hi") with
  | some (.arr arr) =>
    if arr.size != 16 then
      throw s!"'zmm_hi' must have length 16, got {arr.size}"
    for idx in [0:16] do
      let qs ← parseU64ChunkArray 4 "zmm_hi" arr[idx]!
      let r := allXmmOrder[idx]!
      let lo128 : BitVec 128 := (vf.getHi16 r).extractLsb' 0 128
      let hi256 : BitVec 256 :=
        (BitVec.ofNat 64 qs[3]!.toNat) ++ (BitVec.ofNat 64 qs[2]!.toNat) ++
        (BitVec.ofNat 64 qs[1]!.toNat) ++ (BitVec.ofNat 64 qs[0]!.toNat)
      vf := vf.setHi16 r (hi256 ++ lo128)
  | none | some .null => pure ()
  | some other => throw s!"'zmm_hi' must be an array, got {other.compress}"

  match (getObjField? initJ "zmm16_31").orElse (fun _ => getObjField? j "zmm16_31") with
  | some (.arr arr) =>
    if arr.size != 16 then
      throw s!"'zmm16_31' must have length 16, got {arr.size}"
    for idx in [0:16] do
      let qs ← parseU64ChunkArray 8 "zmm16_31" arr[idx]!
      let z512 : BitVec 512 :=
        (BitVec.ofNat 64 qs[7]!.toNat) ++ (BitVec.ofNat 64 qs[6]!.toNat) ++
        (BitVec.ofNat 64 qs[5]!.toNat) ++ (BitVec.ofNat 64 qs[4]!.toNat) ++
        (BitVec.ofNat 64 qs[3]!.toNat) ++ (BitVec.ofNat 64 qs[2]!.toNat) ++
        (BitVec.ofNat 64 qs[1]!.toNat) ++ (BitVec.ofNat 64 qs[0]!.toNat)
      vf := vf.setZ16_31 allZmm16_31Order[idx]! z512
  | none | some .null => pure ()
  | some other => throw s!"'zmm16_31' must be an array, got {other.compress}"

  let mut kf : KMaskRegFile := KMaskRegFile.empty
  match (getObjField? initJ "kmasks").orElse (fun _ => getObjField? j "kmasks") with
  | some (.arr arr) =>
    if arr.size != 8 then
      throw s!"'kmasks' must have length 8, got {arr.size}"
    for idx in [0:8] do
      let v ← parseU64Json arr[idx]!
      kf := kf.set allKMaskOrder[idx]! (BitVec.ofNat 64 v.toNat)
  | none | some .null => pure ()
  | some other => throw s!"'kmasks' must be an array, got {other.compress}"

  let rip ←
    match getObjField? initJ "rip" with
    | some v => parseU64Json v
    | none   => pure 0
  let rflags ←
    match getObjField? initJ "rflags" with
    | some v => parseU64Json v
    | none   => pure defaultRflags
  let fsBase ←
    match getObjField? initJ "fs_base" with
    | some v => parseU64Json v
    | none   => pure 0
  let gsBase ←
    match getObjField? initJ "gs_base" with
    | some v => parseU64Json v
    | none   => pure 0
  let mxcsr ←
    match getObjField? initJ "mxcsr" with
    | some v => parseU32Json v
    | none   => pure defaultMxcsr
  let initMemBytes ←
    match getObjField? initJ "mem" with
    | some v => parseInitialMem v
    | none   => pure #[]

  let mem : X86.Memory := AsmCore.Mem.ofFn
    (fun a =>
      let au := a.toNat.toUInt64
      match lookupBlockByte memWrites au with
      | some b => BitVec.ofNat 8 b.toNat
      | none =>
        match lookupInitialMemByte initMemBytes au with
        | some b => BitVec.ofNat 8 b.toNat
        | none =>
          match lookupBlockByte codeBlocks au with
          | some b => BitVec.ofNat 8 b.toNat
          | none   => 0#8)
    (fun a =>
      let au := a.toNat.toUInt64
      match lookupMappedPerms mapped au with
      | some bits => some (permOfBits bits)
      | none =>
        if (lookupBlockByte codeBlocks au).isSome then
          some AsmCore.Perm.rx
        else if (lookupBlockByte memWrites au).isSome ||
                (lookupInitialMemByte initMemBytes au).isSome then
          some AsmCore.Perm.rw
        else
          none)

  let st : X86.State := {
    regs   := rf
    xmms   := xf
    vecHi  := vf
    kmasks := kf
    rip    := BitVec.ofNat 64 rip.toNat
    rflags := RFlags.ofBitVec64 (BitVec.ofNat 64 rflags.toNat)
    mxcsr  := BitVec.ofNat 32 mxcsr.toNat
    fsBase := BitVec.ofNat 64 fsBase.toNat
    gsBase := BitVec.ofNat 64 gsBase.toNat
    mem    := mem
    status := .Running
    cpu    := cpuProfile
    os     := {}
  }
  pure { state := st, watch := watch, exitRip := exitRip, maxSteps := maxSteps }

/-! ## Stepping & Running Sessions -/

set_option maxHeartbeats 800000 in
@[noinline, nospecialize] private def applyExec {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    (svc : CpuState OsExt VmExt → CpuState OsExt VmExt) (inst : Instr) (len : Nat)
    (st : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  execInstWithSvc svc inst len st

/-- Dispatch one instruction via the precompiled polymorphic `X86.execInstWithSvc` without
    re-specializing all 207 instruction arms into downstream harness C files. -/
@[noinline] def execStepWithSvc (svc : X86.State → X86.State) (inst : Instr) (len : Nat)
    (st : X86.State) : EvalResult AsmCore.LinuxOsState AsmCore.LinuxVmMeta :=
  applyExec svc inst len st

/-- Step a single x86-64 instruction in `sess` using `X86.fetchInst` + `execStepWithSvc`. -/
def stepSession (sess : ServedSession) : ServedSession × ServedOutcome :=
  let st := sess.state
  let ripU64 := st.rip.toNat.toUInt64
  if !st.mem.canExec st.rip 1 then
    (sess, .fault ripU64 "unmapped" "#PF: non-executable RIP")
  else
    let execBytes := readExecBytes st.mem st.rip 15
    match fetchInst st.mem st.rip with
    | none =>
      let rawBytes := execBytes.map (fun b => b.toNat.toUInt8)
      (sess, .unmodeled ripU64 rawBytes "decode returned none")
    | some (inst, len) =>
      let res := execStepWithSvc X86.noSyscalls inst len st
      match res.state.status with
      | .Running =>
        let sess' := { sess with state := res.state }
        (sess', .ok res.state sess.watch
          (undefFlagsToU64 res.undefFlags) res.undefGpr.toNat.toUInt16
          res.undefGprHi32.toNat.toUInt16 1)
      | .Exception msg =>
        (sess, .fault ripU64 (classifyFaultMsg msg) msg)
      | .Halted =>
        (sess, .fault ripU64 "other" "hlt")
      | other =>
        (sess, .fault ripU64 "other" (reprStr other))

/-- Execute `sess` up to `sess.maxSteps` instructions until `RIP == sess.exitRip`, accumulating
    undefined flag and GPR masks across steps (matching `X86Oracle::run`). -/
def runSession (sess : ServedSession) : ServedOutcome := Id.run do
  let mut cur := sess
  let mut steps := 0
  let mut accumFlags : UInt64 := 0
  let mut accumGpr : UInt16 := 0
  let mut accumGprHi32 : UInt16 := 0
  if cur.maxSteps == 0 then
    if cur.state.rip.toNat.toUInt64 == cur.exitRip then
      return .ok cur.state cur.watch 0 0 0 0
    else
      return .stepLimit cur.state cur.watch 0
  while steps < cur.maxSteps do
    let (nextSess, out) := stepSession cur
    cur := nextSess
    match out with
    | .ok sf watch uf ug ugh _ =>
      steps := steps + 1
      accumFlags := accumFlags ||| uf
      accumGpr := accumGpr ||| ug
      accumGprHi32 := accumGprHi32 ||| ugh
      let ripU64 := sf.rip.toNat.toUInt64
      if ripU64 == cur.exitRip || (cur.exitRip == noExitRip && steps >= cur.maxSteps) then
        return .ok sf watch accumFlags accumGpr accumGprHi32 steps
    | other =>
      return other
  return .stepLimit cur.state cur.watch steps

/-! ## JSON Serialization -/

private def hexDigitChar (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat ('0'.toNat + d)
  else Char.ofNat ('a'.toNat + (d - 10))

private def formatHex128 (v : BitVec 128) : String := Id.run do
  let mut chars : List Char := []
  let mut n := v.toNat
  for _ in [0:32] do
    chars := hexDigitChar (n % 16) :: chars
    n := n / 16
  return "0x" ++ String.ofList chars

/-- Serialize an `X86.State` and its watched memory spans into JSON matching `X86State`. -/
def stateToJson (st : X86.State) (watch : Array (UInt64 × Nat)) : Json :=
  let gprJson : Array Json :=
    allGprOrder.map fun r => Json.num (st.regs.get r).toNat
  let xmmJson : Array Json :=
    allXmmOrder.map fun r =>
      let v := st.xmms.get r
      let lo := (v.extractLsb' 0 64).toNat
      let hi := (v.extractLsb' 64 64).toNat
      Json.arr #[Json.num lo, Json.num hi]
  let ymmHiJson : Array Json :=
    allXmmOrder.map fun r =>
      Json.str (formatHex128 ((st.vecHi.getHi16 r).extractLsb' 0 128))
  let zmmHiJson : Array Json :=
    allXmmOrder.map fun r =>
      let hi := st.vecHi.getHi16 r
      Json.arr #[
        Json.num (hi.extractLsb' 128 64).toNat,
        Json.num (hi.extractLsb' 192 64).toNat,
        Json.num (hi.extractLsb' 256 64).toNat,
        Json.num (hi.extractLsb' 320 64).toNat]
  let zmm16_31Json : Array Json :=
    allZmm16_31Order.map fun r =>
      let v := st.vecHi.getZ16_31 r
      Json.arr #[
        Json.num (v.extractLsb' 0 64).toNat,
        Json.num (v.extractLsb' 64 64).toNat,
        Json.num (v.extractLsb' 128 64).toNat,
        Json.num (v.extractLsb' 192 64).toNat,
        Json.num (v.extractLsb' 256 64).toNat,
        Json.num (v.extractLsb' 320 64).toNat,
        Json.num (v.extractLsb' 384 64).toNat,
        Json.num (v.extractLsb' 448 64).toNat]
  let kmasksJson : Array Json :=
    allKMaskOrder.map fun k => Json.num (st.kmasks.get k).toNat
  let memEntries : List (String × Json) := Id.run do
    let mut entries : List (String × Json) := []
    for (base, len) in watch do
      let baseBv := BitVec.ofNat 64 base.toNat
      for j in [0:len] do
        let addr := baseBv + BitVec.ofNat 64 j
        let b := st.mem.read8 addr
        entries := (toString addr.toNat, Json.num b.toNat) :: entries
    return entries.reverse
  Json.mkObj [
    ("gpr", Json.arr gprJson),
    ("rip", Json.num st.rip.toNat),
    ("rflags", Json.num st.rflags.toBitVec64.toNat),
    ("fs_base", Json.num st.fsBase.toNat),
    ("xmm", Json.arr xmmJson),
    ("ymm_hi", Json.arr ymmHiJson),
    ("zmm_hi", Json.arr zmmHiJson),
    ("zmm16_31", Json.arr zmm16_31Json),
    ("kmasks", Json.arr kmasksJson),
    ("mxcsr", Json.num st.mxcsr.toNat),
    ("mem", Json.mkObj memEntries)
  ]

/-- Serialize a `ServedOutcome` into a JSON response object. -/
def outcomeToJson (out : ServedOutcome) : Json :=
  match out with
  | .ok st watch uf ug ugh steps =>
    Json.mkObj [
      ("status", Json.str "ok"),
      ("steps", Json.num steps),
      ("state", stateToJson st watch),
      ("undef_flags_mask", Json.num uf.toNat),
      ("undef_gpr_mask", Json.num ug.toNat),
      ("undef_gpr_hi32_mask", Json.num ugh.toNat)
    ]
  | .unmodeled rip bs msg =>
    Json.mkObj [
      ("status", Json.str "unmodeled"),
      ("rip", Json.num rip.toNat),
      ("bytes", Json.arr (bs.toArray.map fun b => Json.num b.toNat)),
      ("message", Json.str msg)
    ]
  | .fault rip kind msg =>
    Json.mkObj [
      ("status", Json.str "fault"),
      ("rip", Json.num rip.toNat),
      ("fault_kind", Json.str kind),
      ("message", Json.str msg)
    ]
  | .stepLimit st watch steps =>
    Json.mkObj [
      ("status", Json.str "step_limit"),
      ("steps", Json.num steps),
      ("state", stateToJson st watch)
    ]
  | .error msg =>
    Json.mkObj [
      ("status", Json.str "error"),
      ("message", Json.str msg)
    ]

/-! ## Request Dispatch & Persistent Server Loop -/

/-- Execute a batch of `X86TestInput` JSON objects in parallel using Lean tasks. -/
def runBatchJson (inputs : Array Json) (fallbackCpu : Option Json := none) : Json := Id.run do
  let n := inputs.size
  if n == 0 then
    return Json.mkObj [("status", Json.str "ok"), ("results", Json.arr #[])]
  let numWorkers := Nat.min n 8
  let chunk := (n + numWorkers - 1) / numWorkers
  let mut tasks : Array (Task (Array Json)) := Array.mkEmpty numWorkers
  for w in [0:numWorkers] do
    let lo := w * chunk
    let hi := Nat.min n ((w + 1) * chunk)
    if lo < hi then
      tasks := tasks.push <| Task.spawn fun () => Id.run do
        let mut sub := Array.mkEmpty (hi - lo)
        for i in [lo:hi] do
          let res :=
            match loadSessionFromJson inputs[i]! fallbackCpu with
            | .ok sess   => outcomeToJson (runSession sess)
            | .error msg => outcomeToJson (.error msg)
          sub := sub.push res
        return sub
  let mut results := Array.mkEmpty n
  for t in tasks do
    results := results ++ t.get
  return Json.mkObj [("status", Json.str "ok"), ("results", Json.arr results)]

/-- Handle one parsed JSON request against the current session, returning `(nextSession, response)`. -/
def handleRequest (sess : ServedSession) (req : Json) : ServedSession × Json :=
  let reqCpu := getObjField? req "cpu_profile"
  match req.getObjValAs? String "cmd" with
  | .error _ =>
    (sess, outcomeToJson (.error "missing string 'cmd' field"))
  | .ok "load" =>
    let payload := (getObjField? req "input").getD req
    match loadSessionFromJson payload reqCpu with
    | .ok sess' =>
      (sess', Json.mkObj [("status", Json.str "ok")])
    | .error msg =>
      (sess, outcomeToJson (.error msg))
  | .ok "step" =>
    let (sess', out) := stepSession sess
    (sess', outcomeToJson out)
  | .ok "run" =>
    match getObjField? req "input" with
    | some payload =>
      match loadSessionFromJson payload reqCpu with
      | .ok sess' => (sess', outcomeToJson (runSession sess'))
      | .error msg => (sess, outcomeToJson (.error msg))
    | none =>
      (sess, outcomeToJson (runSession sess))
  | .ok "run_batch" =>
    match getObjField? req "inputs" with
    | some (.arr arr) => (sess, runBatchJson arr reqCpu)
    | _ => (sess, outcomeToJson (.error "'run_batch' requires an 'inputs' array"))
  | .ok "decode" =>
    match getObjField? req "bytes" with
    | none => (sess, outcomeToJson (.error "'decode' requires a 'bytes' field"))
    | some bsJ =>
      match parseBytesJson bsJ with
      | .error msg => (sess, outcomeToJson (.error msg))
      | .ok ba =>
        let byteList := ba.toList.map fun b => BitVec.ofNat 8 b.toNat
        match decode byteList with
        | some (inst, len) =>
          (sess, Json.mkObj [
            ("status", Json.str "ok"),
            ("len", Json.num len),
            ("instr", Json.str (reprStr inst))
          ])
        | none =>
          (sess, Json.mkObj [
            ("status", Json.str "unmodeled"),
            ("message", Json.str "decode returned none")
          ])
  | .ok cmd =>
    (sess, outcomeToJson (.error s!"unknown cmd: {cmd}"))

/-- Run the persistent line-delimited JSON oracle server on stdin/stdout until EOF. -/
def serveLoop : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut sess : ServedSession := default
  repeat do
    let line ← stdin.getLine
    if line.isEmpty then
      break
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then
      continue
    let mut resp : Json := Json.null
    match Json.parse trimmed with
    | .error err => resp := outcomeToJson (.error s!"invalid json: {err}")
    | .ok req =>
      let (sess', r) := handleRequest sess req
      sess := sess'
      resp := r
    stdout.putStrLn resp.compress
    stdout.flush
  return 0

end X86.Testing.Harness
