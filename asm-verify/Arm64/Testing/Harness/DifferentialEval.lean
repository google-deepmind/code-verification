/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Lean.Data.Json
public import Arm64
import Arm64.Trusted.Process
public import Specs.Dsl.RustDemangle
public import Arm64.Testing.Harness.TestCase
public import Arm64.Testing.Harness.FpEval
public import Arm64.Testing.Harness.Compare
public import Arm64.Testing.Harness.Serve
public import Arm64.Testing.Harness.SveEvalCli
public import Arm64.Testing.Harness.SyscallRelCheck
public import Arm64.Testing.Generators.SyscallTraces
public import Arm64.Testing.Generators.TrustedSuite

/-!
# Differential Execution CLI Driver

Standalone `diff_eval` executable for ISA differential testing against Unicorn, ARM Sail, and
Berkeley SoftFloat 3e. Supports persistent binary oracle serving (`--serve`), static AArch64 ELF
execution (`--run-elf`), deterministic and random test-suite JSON export (`--dump-suite`,
`--dump-random`), batch and single floating-point evaluation (`--batch-fp`, `--eval-fp`), syscall
differential traces (`--fs-diff-trace`, `--mmap-diff-trace`, `--sigaltstack-diff-trace`,
`--madvise-diff-trace`, `--fs-ext-diff-trace`, `--net-diff-trace`, `--aarch64-abi-constants`), and
JSON suite verification (`--verify`).
-/

public section

namespace Testing.DifferentialEval

open Lean
open Arm64
open Testing.Harness
open Testing.TrustedSuite

def runTestCase (tc : Json) : Json :=
  (evalTestCase tc).json

def verifySuiteJson (arr : Array Json) (oracleMode : String := "all") : IO UInt32 := do
  let mut passed := 0
  let mut failed := 0
  let mut totalWords := 0
  let mut executedBoth := 0
  let mut skippedSail := 0
  let mut unmodeledDecode := 0
  let mut execException := 0

  for tc in arr do
    let o := evalTestCase tc
    let errs := o.mismatches
    match o.outcomeClass with
    | .executed => executedBoth := executedBoth + 1
    | .skippedOracle _ => skippedSail := skippedSail + 1
    | .unmodeledDecode => unmodeledDecode := unmodeledDecode + 1
    | .execException => execException := execException + 1
    | .nonNopHint => pure ()
    totalWords := totalWords + o.totalWords
    if errs.isEmpty then
      passed := passed + 1
    else
      failed := failed + 1
      IO.println s!"[FAIL] {o.name}:"
      for m in errs.extract 0 8 do
        IO.println s!"    {m}"

  IO.println s!"\nDifferential Validation Summary (Lean `diff_eval --verify`, mode={oracleMode}):"
  IO.println s!"  Total test cases        : {arr.size}"
  IO.println s!"  Total instruction words : {totalWords}"
  IO.println s!"  Outcome classification  : executed={executedBoth}, skipped_sail={skippedSail}, unmodeled_decode={unmodeledDecode}, exec_exception={execException}"
  IO.println s!"  Passed                  : {passed}"
  IO.println s!"  Failed                  : {failed}"
  return if failed == 0 then 0 else 1

def runFpBatch (inPath outPath : String) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile inPath
  let count := bytes.size / 32
  let numTasks := 32
  let chunk := (count + numTasks - 1) / numTasks
  let mut tasks : Array (Task ByteArray) := Array.mkEmpty numTasks
  for t in [0:numTasks] do
    let startIdx := t * chunk
    let endIdx := Nat.min count ((t + 1) * chunk)
    if startIdx < endIdx then
      tasks := tasks.push <| Task.spawn fun () => Id.run do
        let mut sub := ByteArray.emptyWithCapacity ((endIdx - startIdx) * 16)
        for i in [startIdx:endIdx] do
          let off := i * 32
          let m := readU64LE bytes off
          let a := readU64LE bytes (off + 8)
          let b := readU64LE bytes (off + 16)
          let c := readU64LE bytes (off + 24)
          let (val, flags) := evalFpBatchRecordWithFlags m a b c
          sub := pushU64LE sub val
          sub := pushU64LE sub flags
        return sub
  let mut out := ByteArray.emptyWithCapacity (count * 16)
  for task in tasks do
    out := out ++ task.get
  IO.FS.writeBinFile outPath out
  return 0

/-! ## Static AArch64 ELF Execution Runner (`--run-elf`) -/

private def bytesToAsciiString (bs : List (BitVec 8)) : String :=
  let ba := ByteArray.mk (bs.toArray.map fun b => b.toNat.toUInt8)
  String.fromUTF8! ba

private def byteArrayToBitVecList (ba : ByteArray) : List (BitVec 8) := Id.run do
  let mut res : List (BitVec 8) := []
  let mut i := ba.size
  while i > 0 do
    i := i - 1
    res := BitVec.ofNat 8 (ba.get! i).toNat :: res
  return res

private structure FastRegion where
  start      : UInt64
  perm       : AsmCore.Perm
  bytes      : ByteArray
  nonAnonLen : Nat

private def toFastRegion (r : AsmCore.Snapshot.Region) : FastRegion :=
  { start      := r.start.toNat.toUInt64
    perm       := r.perm
    bytes      := ByteArray.mk (r.bytes.toArray.map fun b => b.toNat.toUInt8)
    nonAnonLen := r.nonAnonLen }

private def fastLoadCellAt (regions : Array FastRegion) (a : BitVec 64) :
    Option (Option (AsmCore.Perm × AsmCore.LinuxVmMeta) × BitVec 8) := Id.run do
  let au := a.toNat.toUInt64
  for r in regions do
    let i := (au - r.start).toNat
    if i < r.bytes.size then
      let vm : AsmCore.LinuxVmMeta := { lazyFree := false, anon := !(i < r.nonAnonLen) }
      return some (some (r.perm, vm), BitVec.ofNat 8 (r.bytes.get! i).toNat)
  return none

/-- Build a `ByteArray`-backed initial `Arm64.Memory` extensionally identical to
    `Arm64.Process.ElfImage.loadState`. -/
private def buildFastInitMem (img : AsmCore.Process.ElfImage)
    (inputs : AsmCore.Process.ProcessInputs) : Except String Arm64.Memory := do
  let (sp0, stackRegion) ← Arm64.Process.buildInitialStack img inputs
  let initStackMapped := AsmCore.Process.initialMappedStackBytes inputs sp0.toNat
  let mappedStackSize :=
    if inputs.init.rlimits.rlimAs.isSome then initStackMapped else inputs.init.stackSize
  let stackBase := BitVec.ofNat 64 (inputs.init.stackTop.toNat - mappedStackSize)
  let fastRegs : Array FastRegion := (img.segments ++ [stackRegion]).toArray.map toFastRegion
  let baseMem : Arm64.Memory := ⟨fastLoadCellAt fastRegs⟩
  pure (baseMem.mapZero stackBase mappedStackSize)

/-- Step a loaded static AArch64 ELF `State` under deterministic `execSyscallDefault` and full
    I-cache coherency checking (`allIcacheSynced`) for up to `maxSteps` instructions. -/
private def execElfState (s0 : Arm64.State) (maxSteps : Nat) (trace : Bool := false) :
    IO (Arm64.State × Nat × String) := do
  let mut st := s0
  let mut steps := 0
  while steps < maxSteps do
    match st.status with
    | .Running =>
      if st.pc.toNat % 4 != 0 then
        return (st, steps, s!"fault: misaligned PC {hex64 st.pc}")
      if !st.mem.canExec st.pc 4 then
        return (st, steps, s!"fault: non-executable PC {hex64 st.pc}")
      if !st.allIcacheSynced st.pc 4 then
        return (st, steps, s!"fault: unsynced I-cache at PC {hex64 st.pc}")
      let w := st.mem.read32 st.pc
      match decode w with
      | none =>
        return (st, steps, s!"unmodeled instruction at {hex64 st.pc}: {hex32 w}")
      | some inst =>
        if trace then
          IO.eprintln s!"[{steps}] {hex64 st.pc} ({hex32 w}): {reprStr inst}"
        st := execInstLinuxDefault inst st
        steps := steps + 1
    | .Exited code =>
      return (st, steps, s!"exited({code.toNat})")
    | .Signaled sig =>
      return (st, steps, s!"signaled({sig.toNat})")
    | .Halted =>
      return (st, steps, "halted")
    | .Panicked =>
      return (st, steps, "panicked")
    | .OutOfMemory =>
      return (st, steps, "oom")
    | .Exception msg =>
      return (st, steps, s!"exception: {msg}")
  return (st, steps, s!"step_limit({maxSteps})")

/-- Load and execute a static AArch64 `ET_EXEC` ELF file from disk. -/
private def runElfFile (path : String) (stdinBytes : List (BitVec 8)) (maxSteps : Nat)
    (trace : Bool) (cpu : CpuProfile := CpuProfile.baseline) : IO UInt32 := do
  let raw ← IO.FS.readBinFile path
  let elfBytes := byteArrayToBitVecList raw
  let img ←
    match Arm64.Process.ElfImage.parse elfBytes with
    | .ok img => pure img
    | .error err =>
      IO.eprintln s!"ELF parse error: {err}"
      return 1
  let baseInputs : AsmCore.Process.ProcessInputs :=
    AsmCore.Process.ProcessInputs.ofStrings (argv := [path]) (stdin := stdinBytes)
  let inputs : AsmCore.Process.ProcessInputs :=
    { baseInputs with
      init := { baseInputs.init with
        auxv := { baseInputs.init.auxv with
          hwcap := cpu.hwcap
          hwcap2 := cpu.hwcap2 } } }
  let s0 ←
    match Arm64.Process.ElfImage.loadState img inputs cpu with
    | .ok s => pure s
    | .error err =>
      IO.eprintln s!"ELF loadState error: {err}"
      return 1
  let fastMem ←
    match buildFastInitMem img inputs with
    | .ok m => pure m
    | .error err =>
      IO.eprintln s!"ELF fastMem error: {err}"
      return 1
  if fastMem.cells img.entry != s0.mem.cells img.entry ||
     fastMem.cells s0.sp != s0.mem.cells s0.sp then
    IO.eprintln "internal error: fastMem diverges from Arm64.Process.ElfImage.loadState"
    return 1
  let sInit : Arm64.State := { s0 with mem := fastMem }
  let (sf, steps, reason) ← execElfState sInit maxSteps trace
  let outStr := bytesToAsciiString sf.stdoutBytes
  let errStr := bytesToAsciiString sf.stderrBytes
  IO.println s!"status: {reason}"
  IO.println s!"steps: {steps}"
  IO.println s!"pc: {hex64 sf.pc}"
  if !outStr.isEmpty then
    IO.print s!"stdout:\n{outStr}"
    if !outStr.endsWith "\n" then IO.println ""
  else
    IO.println "stdout: <empty>"
  if !errStr.isEmpty then
    IO.print s!"stderr:\n{errStr}"
    if !errStr.endsWith "\n" then IO.println ""
  match sf.status with
  | .Exited code => return code.toNat.toUInt32
  | _ => return 1

private structure RunElfOpts where
  path       : String
  stdinText  : Option String := none
  stdinFile  : Option String := none
  readStdin  : Bool := false
  maxSteps   : Nat := 500000
  trace      : Bool := false
  cpuProfile : CpuProfile := CpuProfile.baseline

private def parseRunElfArgs (path : String) (rest : List String) : Except String RunElfOpts :=
  go { path := path } rest
where
  go (acc : RunElfOpts) : List String → Except String RunElfOpts
    | [] => .ok acc
    | "--stdin" :: s :: tl => go { acc with stdinText := some s } tl
    | "--stdin-file" :: p :: tl => go { acc with stdinFile := some p } tl
    | "--read-stdin" :: tl => go { acc with readStdin := true } tl
    | "--max-steps" :: nStr :: tl =>
      match nStr.toNat? with
      | some n => go { acc with maxSteps := n } tl
      | none   => .error s!"invalid --max-steps value: {nStr}"
    | "--cpu-profile" :: spec :: tl => do
      let prof ← parseArm64CpuProfileArg spec
      go { acc with cpuProfile := prof } tl
    | "--trace" :: tl => go { acc with trace := true } tl
    | flag :: _ => .error s!"unknown flag for --run-elf: {flag}"

private def readAllStdinBytes : IO (List (BitVec 8)) := do
  let stdin ← IO.getStdin
  let mut out : ByteArray := ByteArray.empty
  repeat do
    let chunk ← stdin.read 4096
    if chunk.isEmpty then break
    out := out ++ chunk
  pure (byteArrayToBitVecList out)

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--serve"] =>
    serveLoop
  | ["--serve", "--cpu-profile", spec] =>
    match parseArm64CpuProfileArg spec with
    | .ok prof => serveLoop prof
    | .error err =>
      IO.eprintln err
      return 2
  | "--run-elf" :: path :: rest =>
    match parseRunElfArgs path rest with
    | .error err =>
      IO.eprintln err
      return 2
    | .ok opts =>
      let stdinBytes ←
        if let some s := opts.stdinText then
          pure (byteArrayToBitVecList s.toUTF8)
        else if let some f := opts.stdinFile then
          let ba ← IO.FS.readBinFile f
          pure (byteArrayToBitVecList ba)
        else if opts.readStdin then
          readAllStdinBytes
        else
          pure []
      runElfFile opts.path stdinBytes opts.maxSteps opts.trace opts.cpuProfile
  | ["--dump-suite"] =>
    IO.println (dumpTrustedSuiteJson none)
    return 0
  | ["--dump-suite", "--filter", pat] =>
    IO.println (dumpTrustedSuiteJson (some pat))
    return 0
  | ["--dump-random", seedStr, countStr] =>
    let seed := (parseNat (Json.str seedStr)).toUInt64
    let count := Nat.max 1 (parseNat (Json.str countStr))
    IO.println (dumpRandomSuiteJson seed count 8)
    return 0
  | ["--dump-random", seedStr, countStr, insnsStr] =>
    let seed := (parseNat (Json.str seedStr)).toUInt64
    let count := Nat.max 1 (parseNat (Json.str countStr))
    let insns := Nat.max 1 (parseNat (Json.str insnsStr))
    IO.println (dumpRandomSuiteJson seed count insns)
    return 0
  | ["--eval-fp", opStr, rmStr, aStr, bStr] =>
    let fpRec : FpBatchRecord := {
      op := parseNat (Json.str opStr)
      rmCode := (parseNat (Json.str rmStr)).toUInt64
      fbits := 0
      a := (parseNat (Json.str aStr)).toUInt64
      b := (parseNat (Json.str bStr)).toUInt64
      c := 0
    }
    IO.println (evalFpRecordJson fpRec).compress
    return 0
  | ["--eval-fp", opStr, rmStr, aStr, bStr, cStr] =>
    let fpRec : FpBatchRecord := {
      op := parseNat (Json.str opStr)
      rmCode := (parseNat (Json.str rmStr)).toUInt64
      fbits := 0
      a := (parseNat (Json.str aStr)).toUInt64
      b := (parseNat (Json.str bStr)).toUInt64
      c := (parseNat (Json.str cStr)).toUInt64
    }
    IO.println (evalFpRecordJson fpRec).compress
    return 0
  | ["--batch-fp", inPath, outPath] =>
    runFpBatch inPath outPath
  | ["--fs-diff-trace"] =>
    Testing.Generators.dumpFsDiffTrace
    return 0
  | ["--mmap-diff-trace"] =>
    Testing.Generators.dumpMmapDiffTrace
    return 0
  | ["--sigaltstack-diff-trace"] =>
    Testing.Generators.dumpSigaltstackDiffTrace
    return 0
  | ["--madvise-diff-trace"] =>
    Testing.Generators.dumpMadviseDiffTrace
    return 0
  | ["--fs-ext-diff-trace"] =>
    Testing.Generators.dumpFsExtDiffTrace
    return 0
  | ["--net-diff-trace"] =>
    Testing.Generators.dumpNetDiffTrace
    return 0
  | ["--aarch64-abi-constants"] =>
    Testing.Generators.dumpAarch64AbiConstants
    return 0
  | ["--check-nondet-syscalls"] =>
    let input ← (← IO.getStdin).readToEnd
    Arm64.Testing.Harness.runCheckNondetSyscalls input
  | ["--check-nondet-syscalls", path] =>
    let input ← IO.FS.readFile path
    Arm64.Testing.Harness.runCheckNondetSyscalls input
  | ["--eval-sve"] =>
    let input ← (← IO.getStdin).readToEnd
    Arm64.Testing.Harness.SveEvalCli.runEvalSve input
  | ["--eval-sve", path] =>
    let input ← IO.FS.readFile path
    Arm64.Testing.Harness.SveEvalCli.runEvalSve input
  | ["--demangle-rust-v0"] =>
    let input ← (← IO.getStdin).readToEnd
    for rawLine in input.splitOn "\n" do
      let line := if rawLine.endsWith "\r" then (rawLine.dropEnd 1).toString else rawLine
      if !line.isEmpty then
        match Specs.Dsl.demangleRustV0 line with
        | some dem => IO.println (Json.str dem).compress
        | none => IO.println "null"
    return 0
  | ["--demangle-rust-v0", path] =>
    let input ← IO.FS.readFile path
    for rawLine in input.splitOn "\n" do
      let line := if rawLine.endsWith "\r" then (rawLine.dropEnd 1).toString else rawLine
      if !line.isEmpty then
        match Specs.Dsl.demangleRustV0 line with
        | some dem => IO.println (Json.str dem).compress
        | none => IO.println "null"
    return 0
  | ["--verify", path] =>
    let input ← IO.FS.readFile path
    match Json.parse input with
    | .error err =>
      IO.eprintln s!"Failed to parse JSON input: {err}"
      return 1
    | .ok j =>
      match j.getArr? with
      | .ok arr => verifySuiteJson arr "all"
      | .error err =>
        IO.eprintln s!"Expected JSON array of test cases: {err}"
        return 1
  | ["--verify", "--oracle", mode, path] =>
    let input ← IO.FS.readFile path
    match Json.parse input with
    | .error err =>
      IO.eprintln s!"Failed to parse JSON input: {err}"
      return 1
    | .ok j =>
      match j.getArr? with
      | .ok arr => verifySuiteJson arr mode
      | .error err =>
        IO.eprintln s!"Expected JSON array of test cases: {err}"
        return 1
  | _ =>
    let input ← match args with
      | path :: _ => IO.FS.readFile path
      | [] => (← IO.getStdin).readToEnd
    match Json.parse input with
    | .error err =>
      IO.eprintln s!"Failed to parse JSON input: {err}"
      return 1
    | .ok j =>
      match j.getArr? with
      | .ok arr =>
        let results := arr.map runTestCase
        IO.println (Json.arr results).compress
        return 0
      | .error _ =>
        let res := runTestCase j
        IO.println res.compress
        return 0

end Testing.DifferentialEval

def main (args : List String) : IO UInt32 :=
  Testing.DifferentialEval.main args
