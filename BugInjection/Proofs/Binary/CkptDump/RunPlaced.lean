/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public meta import Arm64
public import ProofLib.Core.FastExec
public meta import ProofLib.Core.FastExec
public import ProofLib.Arm64.FastExec.Runner
public meta import ProofLib.Arm64.FastExec.Runner
public import ProofLib.Arm64.FastExec.Chunked
public meta import ProofLib.Arm64.FastExec.Chunked
public import BugInjection.Proofs.Spec.CliExec.FastCliInputs
public meta import BugInjection.Proofs.Spec.CliExec.FastCliInputs
public import BugInjection.Proofs.Spec.CliExec.AbortNonEmptyStdoutCore
public meta import BugInjection.Proofs.Spec.CliExec.AbortNonEmptyStdoutCore
public import BugInjection.Proofs.Binary.CkptDump.CommonPlaced
public meta import BugInjection.Proofs.Binary.CkptDump.CommonPlaced

/-!
# Direct-ELF Partial Checkpoint Run-Trace Dumper and Call Probe

Loads an AArch64 CLI ELF directly via `loadElfFromPath` (`FastElfCore.FastElfDesc`, hook-free
`Program.pureMem`), steps each witness CLI call uniformly on Engine `Arm64PartialFastState` using
either adaptive `2^exp`-step binary-doubling chunks (`chooseChunkPartial`) with optional Stage-1 /
Stage-2a / Stage-2b Hoare hooks (`--hooks-json`, `--stage2a-hooks-json`, `--stage2b-hooks-json`) or
a fixed chunk schedule (`--plan <plan.json>`), verifies the expected termination status
(`checkPartialExitedExcluding`, `checkPartialAbortedNonEmptyStdout`, or `SIGABRT`), and writes the
run-trace JSON consumed by `scripts/bug_injection_ckpt.py`. Also supports JSON call specs
(`--spec-json <path>` or per-bug `BugInjection/Proofs/Binary/<BugDir>/calls_spec.json`) and
single-call probing (`--probe <probe_in.json> <elf-path> <probe_out.json>`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.CkptDump.RunPlaced

open Arm64 Arm64.Process
open ProofLib.Core.FastExec (FastFs)
open ProofLib.Arm64.FastExec (Arm64PartialFastState DecCache checkPartialAbortedNonEmptyStdout
  checkPartialExitedExcluding checkSignaledWith fastRunExactPartial tryForkCbzPartial)
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)
open Symbolic.BugInjection.Disproofs.Impl.CkptDump.CommonPlaced (ActiveHook ChunkCfg HookDumpData
  LoadedElf MiniJson PartialChunkResult Stage1HookCfg bytesToHexLower ceilLog2 chooseChunkPartial
  countExactStepsPartial countFastMemDirtyCells decCacheHitsPc execStage1Hook extractBoolFlag
  extractOptFlag fmtBv64Lit fmtExpHist fmtHookRecordJson fmtMkPartialCkptBody hexNibVal?
  hexToBvList jsonEscape loadElfFromPath parseMiniJsonAt parseStage1HooksJson
  parseStage2aHooksJson parseStage2bHooksJson runPow2WithDecCache)

/-- Specification of one CLI call in a multi-call counterexample carrier. -/
structure CallSpec where
  callIdx                  : Nat
  inpIdent                 : String
  inp                      : FastCliInputs
  expectedExit             : Option Nat := some 0
  allowNonEmptyAbortStdout : Bool := false
  outStdoutExpr            : String
  outStdout                : List (BitVec 8)
  outFilesIdent            : String
  outFiles                 : List (String × List (BitVec 8))

def knownBugDirs : List (String × String × String) :=
  [ ("cheval26-small-subgroup", "small-subgroup", "SmallSubgroup"),
    ("small-subgroup", "small-subgroup", "SmallSubgroup"),
    ("cheval26-weak-state", "weak-state", "WeakState"),
    ("weak-state", "weak-state", "WeakState"),
    ("cv2fstar26-wrong-receiver-uks", "wrong-receiver-uks", "WrongReceiverUks"),
    ("wrong-receiver-uks", "wrong-receiver-uks", "WrongReceiverUks"),
    ("cv2fstar26-wrong-sender-uks", "wrong-sender-uks", "WrongSenderUks"),
    ("wrong-sender-uks", "wrong-sender-uks", "WrongSenderUks"),
    ("synthetic-addr-key-leak", "addr-key-leak", "AddrKeyLeak"),
    ("addr-key-leak", "addr-key-leak", "AddrKeyLeak"),
    ("synthetic-unack-prekey-omitted", "unack-prekey-omitted", "UnackPrekeyOmitted"),
    ("unack-prekey-omitted", "unack-prekey-omitted", "UnackPrekeyOmitted"),
    ("synthetic-recv-chain-priv-retained", "recv-chain-priv-retained", "RecvChainPrivRetained"),
    ("recv-chain-priv-retained", "recv-chain-priv-retained", "RecvChainPrivRetained"),
    ("synthetic-keep-opk", "keep-opk", "KeepOpk"),
    ("keep-opk", "keep-opk", "KeepOpk"),
    ("synthetic-verify-mac-skip", "verify-mac-skip", "VerifyMacSkip"),
    ("verify-mac-skip", "verify-mac-skip", "VerifyMacSkip"),
    ("synthetic-promoted-prekey-headers", "promoted-prekey-headers", "PromotedPrekeyHeaders"),
    ("promoted-prekey-headers", "promoted-prekey-headers", "PromotedPrekeyHeaders"),
    ("synthetic-implicit-reject-mac", "implicit-reject-mac", "ImplicitRejectMac"),
    ("implicit-reject-mac", "implicit-reject-mac", "ImplicitRejectMac"),
    ("synthetic-evicted-chain-skipped-key", "evicted-chain-skipped-key", "EvictedChainSkippedKey"),
    ("evicted-chain-skipped-key", "evicted-chain-skipped-key", "EvictedChainSkippedKey"),
    ("synthetic-zero-base-key-pqxdh", "zero-base-key-pqxdh", "ZeroBaseKeyPqxdh"),
    ("zero-base-key-pqxdh", "zero-base-key-pqxdh", "ZeroBaseKeyPqxdh"),
    ("synthetic-pqxdh-kem-ss-omitted", "pqxdh-kem-ss-omitted", "PqxdhKemSsOmitted"),
    ("pqxdh-kem-ss-omitted", "pqxdh-kem-ss-omitted", "PqxdhKemSsOmitted"),
    ("synthetic-dh-ratchet-no-send-step", "dh-ratchet-no-send-step", "DhRatchetNoSendStep"),
    ("dh-ratchet-no-send-step", "dh-ratchet-no-send-step", "DhRatchetNoSendStep"),
    ("synthetic-decrypt-clone-not-persisted", "decrypt-clone-not-persisted", "DecryptCloneNotPersisted"),
    ("decrypt-clone-not-persisted", "decrypt-clone-not-persisted", "DecryptCloneNotPersisted"),
    ("synthetic-signal-msg-canonical-mac", "signal-msg-canonical-mac", "SignalMsgCanonicalMac"),
    ("signal-msg-canonical-mac", "signal-msg-canonical-mac", "SignalMsgCanonicalMac"),
    ("synthetic-prekey-start-v3-accept", "prekey-start-v3-accept", "PrekeyStartV3Accept"),
    ("prekey-start-v3-accept", "prekey-start-v3-accept", "PrekeyStartV3Accept"),
    ("synthetic-skipped-key-replay", "skipped-key-replay", "SkippedKeyReplay"),
    ("skipped-key-replay", "skipped-key-replay", "SkippedKeyReplay"),
    ("synthetic-exit1-eager-session-commit", "exit1-eager-session-commit", "Exit1EagerSessionCommit"),
    ("exit1-eager-session-commit", "exit1-eager-session-commit", "Exit1EagerSessionCommit"),
    ("synthetic-pre-abort-stdout-exfil", "pre-abort-stdout-exfil", "PreAbortStdoutExfil"),
    ("pre-abort-stdout-exfil", "pre-abort-stdout-exfil", "PreAbortStdoutExfil") ]

def parseStrListField (obj : MiniJson) (key ctx : String) : Except String (List String) := do
  let some (.arr xs) := obj.field? key
    | throw s!"{ctx}: missing array '{key}'"
  let mut out : Array String := #[]
  for x in xs do
    let .str s := x
      | throw s!"{ctx}: '{key}' elements must be strings"
    out := out.push s
  return out.toList

def parseHexFilesField (obj : MiniJson) (key ctx : String) :
    Except String (List (String × List (BitVec 8))) := do
  let some (.arr xs) := obj.field? key
    | throw s!"{ctx}: missing array '{key}'"
  let mut out : Array (String × List (BitVec 8)) := #[]
  for item in xs do
    match item with
    | .arr pair =>
      if pair.size != 2 then
        throw s!"{ctx}: '{key}' entry must be [path, hex]"
      let .str p := pair[0]!
        | throw s!"{ctx}: '{key}' path must be string"
      let .str hx := pair[1]!
        | throw s!"{ctx}: '{key}' hex for '{p}' must be string"
      let bs ← hexToBvList hx
      out := out.push (p, bs)
    | _ =>
      let some (.str p) := item.field? "path"
        | throw s!"{ctx}: '{key}' entry must be [path, hex] or object with 'path'"
      let some (.str hx) := item.field? "hex"
        | throw s!"{ctx}: '{key}' entry for '{p}' missing 'hex'"
      let bs ← hexToBvList hx
      out := out.push (p, bs)
  return out.toList

def parseInputsJson (obj : MiniJson) (ctx : String) : Except String FastCliInputs := do
  let argv ← parseStrListField obj "argv" ctx
  let dirs ← parseStrListField obj "dirs" ctx
  let filesKey := if (obj.field? "inFiles").isSome then "inFiles" else "files"
  let files ← parseHexFilesField obj filesKey ctx
  let stdinHex ← match obj.field? "stdinHex" with
    | none => pure ""
    | some (.str s) => pure s
    | _ => throw s!"{ctx}: 'stdinHex' must be a string"
  let stdin ← hexToBvList stdinHex
  return { argv, dirs, files, stdin }

def loadJsonCallSpecs (specJsonPath : String) (fallbackCanon : String) :
    IO (String × List CallSpec) := do
  let ba ← IO.FS.readBinFile specJsonPath
  let root ← match parseMiniJsonAt ba 0 with
    | .ok (j, _) => pure j
    | .error msg => throw (IO.userError s!"{specJsonPath}: {msg}")
  let bugCanon := match root.field? "bug" with
    | some (.str b) => b
    | _ => fallbackCanon
  let some (.arr rawCalls) := root.field? "calls"
    | throw (IO.userError s!"{specJsonPath}: missing 'calls' array")
  let mut out : Array CallSpec := #[]
  for idx in [0:rawCalls.size] do
    let item := rawCalls[idx]!
    let ctx := s!"{specJsonPath}.calls[{idx}]"
    let some (.nat callIdx) := item.field? "call"
      | throw (IO.userError s!"{ctx}: missing nat 'call'")
    let some (.str inpIdent) := item.field? "inpIdent"
      | throw (IO.userError s!"{ctx}: missing string 'inpIdent'")
    let inp ← match parseInputsJson item ctx with
      | .ok i => pure i
      | .error e => throw (IO.userError e)
    let expectedExit ← match item.field? "exitCode" with
      | none => pure (some 0)
      | some .null => pure none
      | some (.nat c) => pure (some c)
      | _ => throw (IO.userError s!"{ctx}: invalid 'exitCode' (expected nat or null)")
    let outStdoutExpr ← match item.field? "outStdoutExpr" with
      | none => pure "[]"
      | some (.str s) => pure s
      | _ => throw (IO.userError s!"{ctx}: invalid 'outStdoutExpr'")
    let outStdoutHex ← match item.field? "outStdoutHex" with
      | none => pure ""
      | some (.str s) => pure s
      | _ => throw (IO.userError s!"{ctx}: invalid 'outStdoutHex'")
    let outStdout ← match hexToBvList outStdoutHex with
      | .ok bs => pure bs
      | .error e => throw (IO.userError s!"{ctx} outStdoutHex: {e}")
    let outFilesIdent ← match item.field? "outFilesIdent" with
      | none => pure "[]"
      | some (.str s) => pure s
      | _ => throw (IO.userError s!"{ctx}: invalid 'outFilesIdent'")
    let outFiles ← match item.field? "outFiles" with
      | none => pure []
      | some _ =>
        match parseHexFilesField item "outFiles" ctx with
        | .ok fs => pure fs
        | .error e => throw (IO.userError e)
    let allowNonEmptyAbortStdout ← match item.field? "allowNonEmptyAbortStdout" with
      | none => pure (expectedExit.isNone && !outStdout.isEmpty)
      | some (.bool b) => pure b
      | _ => throw (IO.userError s!"{ctx}: invalid 'allowNonEmptyAbortStdout' (expected bool)")
    out := out.push {
      callIdx, inpIdent, inp, expectedExit, allowNonEmptyAbortStdout, outStdoutExpr, outStdout,
      outFilesIdent, outFiles
    }
  return (bugCanon, out.toList)

def stripBugPrefix (s : String) : String :=
  let prefixes := ["cheval26-", "cv2fstar26-", "synthetic-", "natural-"]
  match prefixes.find? (fun p => s.startsWith p) with
  | some p => (s.drop p.length).toString
  | none => s

def findBugSpecByDirScan (rawBug : String) : IO (Option (String × String)) := do
  let target := rawBug.trimAscii.toString.toLower
  if target.isEmpty then
    return none
  let root : System.FilePath := "BugInjection/Proofs/Binary"
  if !(← root.pathExists) then
    return none
  let entries := (← root.readDir).qsort (fun a b => a.fileName < b.fileName)
  for ent in entries do
    let specPath := ent.path / "calls_spec.json"
    if ← specPath.pathExists then
      let cfgPath := ent.path / "bug_config.json"
      if ← cfgPath.pathExists then
        let ba ← IO.FS.readBinFile cfgPath
        if let .ok (j, _) := parseMiniJsonAt ba 0 then
          let bugId := match j.field? "bug_id" with | some (.str s) => s | _ => ""
          let sub := match j.field? "impl_subdir" with | some (.str s) => s | _ => ent.fileName
          let bugLow := bugId.toLower
          let subLow := sub.toLower
          let stripped := stripBugPrefix bugLow
          let matchesCfg :=
            (!bugLow.isEmpty && (bugLow == target || (!stripped.isEmpty && stripped == target))) ||
            (!subLow.isEmpty && subLow == target) ||
            ent.fileName.toLower == target
          if matchesCfg then
            let fallbackCanon :=
              if bugId.isEmpty then ent.fileName
              else
                let s := stripBugPrefix bugId
                if s.isEmpty then bugId else s
            return some (fallbackCanon, specPath.toString)
      let sba ← IO.FS.readBinFile specPath
      if let .ok (sj, _) := parseMiniJsonAt sba 0 then
        if let some (.str b) := sj.field? "bug" then
          let bLow := b.toLower
          let bStripped := stripBugPrefix bLow
          if (!bLow.isEmpty && (bLow == target || (!bStripped.isEmpty && bStripped == target))) ||
              ent.fileName.toLower == target then
            return some (b, specPath.toString)
  return none

def resolveBugSpecs (rawBug : String) (specJsonOpt : Option String := none) :
    IO (String × List CallSpec) := do
  let target := rawBug.trimAscii.toString.toLower
  let knownMatch := knownBugDirs.find? (fun (k, _, d) => k.toLower == target || d.toLower == target)
  match specJsonOpt with
  | some specPath =>
    let canon := match knownMatch with
      | some (_, c, _) => c
      | none => rawBug
    loadJsonCallSpecs specPath canon
  | none =>
    match knownMatch with
    | some (_, canon, bugDir) =>
      let defaultSpecPath := s!"BugInjection/Proofs/Binary/{bugDir}/calls_spec.json"
      if (← System.FilePath.pathExists defaultSpecPath) then
        loadJsonCallSpecs defaultSpecPath canon
      else
        throw (IO.userError s!"Missing {defaultSpecPath} for bug '{rawBug}' (pass --spec-json <path>)")
    | none =>
      match ← findBugSpecByDirScan rawBug with
      | some (canon, specPath) => loadJsonCallSpecs specPath canon
      | none => throw (IO.userError s!"Unknown bug '{rawBug}'")

/-- One deterministic chunk transition from `ckpt_chunk_plan.json`. -/
structure PlannedChunk where
  name  : String
  kind  : String := "pow2"
  exp   : Nat := 0
  steps : Nat := 0
  dst   : Option String := none
  deriving Inhabited

def loadPlannedChunks (planPath bugCanon : String) (callIdx : Nat) :
    IO (Array PlannedChunk) := do
  let ba ← IO.FS.readBinFile planPath
  let root ← match parseMiniJsonAt ba 0 with
    | .ok (j, _) => pure j
    | .error msg => throw (IO.userError s!"{planPath}: {msg}")
  let bugObj ← match root.field? bugCanon with
    | some o => pure o
    | none =>
      if (root.field? (toString callIdx)).isSome then pure root
      else throw (IO.userError s!"{planPath}: missing bug entry '{bugCanon}'")
  let callKey := toString callIdx
  let some (.arr rawChunks) := bugObj.field? callKey
    | throw (IO.userError s!"{planPath}: missing call array '{bugCanon}.{callKey}'")
  if rawChunks.isEmpty then
    throw (IO.userError s!"{planPath}: empty chunk plan for '{bugCanon}.{callKey}'")
  let mut out : Array PlannedChunk := #[]
  for idx in [0:rawChunks.size] do
    let item := rawChunks[idx]!
    let some (.str name) := item.field? "name"
      | throw (IO.userError s!"{planPath}: {bugCanon}.{callKey}[{idx}] missing string 'name'")
    let kind := match item.field? "kind" with
      | some (.str k) => if k == "chunk" then "pow2" else k
      | _ => "pow2"
    let exp := match item.field? "exp" with
      | some (.nat e) => e
      | _ => 0
    let steps := match item.field? "steps" with
      | some (.nat s) => s
      | _ => 0
    let dst ← match item.field? "dst" with
      | none | some .null => pure none
      | some (.str d) => pure (some d)
      | _ => throw (IO.userError s!"{planPath}: {bugCanon}.{callKey}[{idx}] ('{name}') invalid 'dst'")
    if dst.isNone && idx + 1 != rawChunks.size then
      throw (IO.userError s!"{planPath}: {bugCanon}.{callKey}[{idx}] ('{name}') has null dst before final chunk")
    if dst.isSome && idx + 1 == rawChunks.size then
      throw (IO.userError s!"{planPath}: {bugCanon}.{callKey}[{idx}] ('{name}') final chunk must have null dst")
    out := out.push { name, kind, exp, steps, dst }
  return out

def cliStdioPaths : List String :=
  ["<stdin>", "<stdout>", "<stderr>"]

def checkPartialCallOutcome (ps : Arm64PartialFastState) (cs : CallSpec) : Bool :=
  match cs.expectedExit with
  | some c =>
    checkPartialExitedExcluding ps (BitVec.ofNat 64 c) cs.outStdout cliStdioPaths cs.outFiles &&
    FastFs.checkStderr ps.fs.trace []
  | none =>
    if cs.allowNonEmptyAbortStdout then
      checkPartialAbortedNonEmptyStdout ps &&
        (cs.outStdout.isEmpty || FastFs.checkStdout ps.fs.trace cs.outStdout)
    else
      checkSignaledWith ps 6#7 && FastFs.checkStdout ps.fs.trace []

def fmtExitCodeJson : Option Nat → String
  | some c => toString c
  | none   => "null"

def parseHexPcList (raw : String) : Except String (List (BitVec 64)) := do
  let parts := raw.splitOn ","
  let mut out : Array (BitVec 64) := #[]
  for p in parts do
    let s0 := p.trimAscii.toString
    if !s0.isEmpty then
      let s : String := if s0.startsWith "0x" || s0.startsWith "0X" then (s0.drop 2).toString else s0
      if s.isEmpty then throw s!"empty hex PC '{s0}'"
      let mut acc : Nat := 0
      for b in s.toByteArray do
        let some nib := hexNibVal? b
          | throw s!"invalid hex char in PC '{s0}'"
        acc := acc * 16 + nib
      out := out.push (BitVec.ofNat 64 acc)
  return out.toList

def extractVisibleOutFiles (ps : Arm64PartialFastState) : List (String × List (BitVec 8)) := Id.run do
  let mut out : Array (String × List (BitVec 8)) := #[]
  let mut seen : List FsPath := []
  for (p, ino) in ps.fs.fs.names do
    if !seen.contains p then
      seen := p :: seen
      if !p.isEmpty && p != ["<stdin>"] && p != ["<stdout>"] && p != ["<stderr>"] then
        if let some (_, some inode) := ps.fs.fs.inodes.find? (fun kv => kv.1 == ino) then
          if let .file bs := inode.content then
            out := out.push (String.intercalate "/" p, bs)
  return out.toList

def runAndFormatPlannedCall (le : LoadedElf) (cs : CallSpec)
    (plan : Array PlannedChunk) (tracePcs : List (BitVec 64) := []) : IO String := do
  let t0 ← IO.monoMsNow
  let ps0 ← match le.initPartialState cs.inp.toProcessInputs with
    | some s => pure s
    | none => throw (IO.userError s!"Call {cs.callIdx}: initPartialState returned none")
  let mut ps := ps0
  let mut curSrc := "init"
  let mut fullSteps : Nat := 0
  let mut totalSteps : Nat := 0
  let mut chunkObjs : Array String := #[]
  let mut ckptObjs : Array String := #[]

  for chunkIdx in [0:plan.size] do
    let ch := plan[chunkIdx]!
    if ps.fs.status != .Running then
      throw (IO.userError s!"Call {cs.callIdx}: halted before planned chunk {chunkIdx} ('{ch.name}')")
    let (psNext, dcChunk, stepBudget) ←
      if ch.kind == "exact" then
        match fastRunExactPartial ch.steps ps with
        | some s => pure (s, DecCache.empty, ch.steps)
        | none =>
          match countExactStepsPartial ps ch.steps with
          | .error diag =>
            throw (IO.userError s!"FIRST_NONE call={cs.callIdx} chunk={ch.name} base_step={fullSteps} {diag}")
          | .ok k =>
            throw (IO.userError s!"Call {cs.callIdx} chunk {ch.name}: fastRunExactPartial=none after {k} steps")
      else if ch.kind == "pow2" then
        match runPow2WithDecCache ch.exp ps with
        | some (s, dc) => pure (s, dc, 2 ^ ch.exp)
        | none =>
          match countExactStepsPartial ps (2 ^ ch.exp) with
          | .error diag =>
            throw (IO.userError s!"FIRST_NONE call={cs.callIdx} chunk={ch.name} base_step={fullSteps} {diag}")
          | .ok k =>
            throw (IO.userError s!"Call {cs.callIdx} chunk {ch.name}: fastRunPowPartial=none after {k} steps")
      else
        throw (IO.userError s!"Call {cs.callIdx} chunk {ch.name}: unsupported planned chunk kind '{ch.kind}'")
    let mut traceHit := false
    for va in tracePcs do
      if decCacheHitsPc dcChunk va then
        traceHit := true
        IO.println s!"TRACE_PC call={cs.callIdx} chunk={ch.name} exp={ch.exp} dst={reprStr ch.dst} hit={fmtBv64Lit va}"
    let traceHitField := if traceHit then ", \"tracePcHit\": true" else ""
    let kindFields :=
      if ch.kind == "exact" then s!"\"kind\": \"exact\", \"steps\": {ch.steps}"
      else s!"\"kind\": \"pow2\", \"exp\": {ch.exp}"
    match ch.dst with
    | some dstName =>
      if psNext.fs.status != .Running then
        throw (IO.userError s!"Call {cs.callIdx} chunk {ch.name}: halted early before planned dst {dstName} (status={reprStr psNext.fs.status})")
      let (dirtyCount, mkBody) ← match fmtMkPartialCkptBody ps0 psNext 180 with
        | .ok res => pure res
        | .error e => throw (IO.userError s!"Call {cs.callIdx} ckpt {dstName}: {e}")
      let cObj :=
        s!"        \{\"idx\": {chunkIdx}, {kindFields}, \"name\": {jsonEscape ch.name}, \"src\": {jsonEscape curSrc}, \"dst\": {jsonEscape dstName}, \"dirtyCount\": {dirtyCount}{traceHitField}}"
      let kObj :=
        s!"        \{\"name\": {jsonEscape dstName}, \"mkCkptBody\": {jsonEscape mkBody}}"
      chunkObjs := chunkObjs.push cObj
      ckptObjs := ckptObjs.push kObj
      curSrc := dstName
      ps := psNext
      fullSteps := fullSteps + stepBudget
    | none =>
      let remSteps ← match countExactStepsPartial ps stepBudget with
        | .ok k => pure k
        | .error diag =>
          throw (IO.userError s!"FIRST_NONE call={cs.callIdx} chunk={ch.name} base_step={fullSteps} {diag}")
      totalSteps := fullSteps + remSteps
      unless checkPartialCallOutcome psNext cs do
        throw (IO.userError s!"FALSIFIED call={cs.callIdx}: checkPartialCallOutcome = false (expectedExit={reprStr cs.expectedExit}, status={reprStr psNext.fs.status}, totalSteps={totalSteps})")
      let dirtyCount := countFastMemDirtyCells psNext.fs.mem
      let cObj :=
        s!"        \{\"idx\": {chunkIdx}, {kindFields}, \"name\": {jsonEscape ch.name}, \"src\": {jsonEscape curSrc}, \"dst\": null, \"dirtyCount\": {dirtyCount}{traceHitField}}"
      chunkObjs := chunkObjs.push cObj
      ps := psNext

  let dt := (← IO.monoMsNow) - t0
  IO.println s!"OK CkptDump.RunPlaced (plan) call={cs.callIdx} ({cs.inpIdent}): totalSteps={totalSteps} chunks={chunkObjs.size} ckpts={ckptObjs.size} ({dt} ms)"
  let chunksStr := "[\n" ++ String.intercalate ",\n" chunkObjs.toList ++ "\n      ]"
  let ckptsStr :=
    if ckptObjs.isEmpty then "[]"
    else "[\n" ++ String.intercalate ",\n" ckptObjs.toList ++ "\n      ]"
  return String.intercalate "\n" [
    "    {",
    s!"      \"call\": {cs.callIdx},",
    "      \"partialMode\": true,",
    s!"      \"inpIdent\": {jsonEscape cs.inpIdent},",
    s!"      \"exitCode\": {fmtExitCodeJson cs.expectedExit},",
    s!"      \"outStdoutExpr\": {jsonEscape cs.outStdoutExpr},",
    s!"      \"outFilesIdent\": {jsonEscape cs.outFilesIdent},",
    s!"      \"totalSteps\": {totalSteps},",
    s!"      \"chunks\": {chunksStr},",
    s!"      \"ckpts\": {ckptsStr}",
    "    }"
  ]

partial def probeSingleCallJson (probeInPath elfPath outPath : String) (cfg : ChunkCfg := {}) :
    IO Unit := do
  let t0 ← IO.monoMsNow
  let ba ← IO.FS.readBinFile probeInPath
  let root ← match parseMiniJsonAt ba 0 with
    | .ok (j, _) => pure j
    | .error msg => throw (IO.userError s!"{probeInPath}: {msg}")
  let inp ← match parseInputsJson root probeInPath with
    | .ok i => pure i
    | .error e => throw (IO.userError e)
  let le ← loadElfFromPath elfPath
  let ps0 ← match le.initPartialState inp.toProcessInputs with
    | some s => pure s
    | none => throw (IO.userError s!"{probeInPath}: initPartialState returned none")
  let mut ps := ps0
  let mut chunkIdx : Nat := 0
  let mut fullSteps : Nat := 0
  let mut totalSteps : Nat := 0
  let mut planObjs : Array String := #[]
  while chunkIdx < cfg.maxChunks && ps.fs.status == .Running do
    let chunkName := toString chunkIdx
    match chooseChunkPartial cfg {} chunkIdx ps with
    | .error diag =>
      throw (IO.userError s!"PROBE_NONE chunk={chunkIdx} base_step={fullSteps} {diag}")
    | .ok (.pow2Cont chosenExp psNext _) =>
      let dstName := toString (chunkIdx + 1)
      planObjs := planObjs.push
        s!"    \{\"name\": {jsonEscape chunkName}, \"kind\": \"pow2\", \"exp\": {chosenExp}, \"dst\": {jsonEscape dstName}}"
      ps := psNext
      fullSteps := fullSteps + (2 ^ chosenExp)
      chunkIdx := chunkIdx + 1
    | .ok (.pow2ToHook chosenExp psNext _ _) =>
      let dstName := toString (chunkIdx + 1)
      planObjs := planObjs.push
        s!"    \{\"name\": {jsonEscape chunkName}, \"kind\": \"pow2\", \"exp\": {chosenExp}, \"dst\": {jsonEscape dstName}}"
      ps := psNext
      fullSteps := fullSteps + (2 ^ chosenExp)
      chunkIdx := chunkIdx + 1
    | .ok (.exactToHook exactSteps psNext _ _) =>
      let dstName := toString (chunkIdx + 1)
      planObjs := planObjs.push
        s!"    \{\"name\": {jsonEscape chunkName}, \"kind\": \"exact\", \"steps\": {exactSteps}, \"dst\": {jsonEscape dstName}}"
      ps := psNext
      fullSteps := fullSteps + exactSteps
      chunkIdx := chunkIdx + 1
    | .ok (.forkAt stepsBefore forkPs _ _ _) =>
      throw (IO.userError s!"PROBE_FORK chunk={chunkIdx} base_step={fullSteps + stepsBefore} pc={fmtBv64Lit forkPs.fs.pc}: --probe does not support branching cbz forks")
    | .ok (.haltedPow2 chosenExp psEnd remSteps _) =>
      totalSteps := fullSteps + remSteps
      let mut rem := remSteps
      let mut subPs := ps
      let mut sub : Nat := 0
      let mut b := chosenExp
      while b > 8 do
        b := b - 1
        if rem > (2 ^ b) then
          match runPow2WithDecCache b subPs with
          | some (subPsNext, _) =>
            if subPsNext.fs.status == .Running then
              let sname := s!"{chunkName}s{sub}"
              planObjs := planObjs.push
                s!"    \{\"name\": {jsonEscape sname}, \"kind\": \"pow2\", \"exp\": {b}, \"dst\": {jsonEscape sname}}"
              subPs := subPsNext
              rem := rem - (2 ^ b)
              sub := sub + 1
          | none => pure ()
      let finalName := if sub == 0 then chunkName else s!"{chunkName}s{sub}"
      let finalExp := Nat.max (Nat.min chosenExp 8) (ceilLog2 rem)
      match runPow2WithDecCache finalExp subPs with
      | some (psChk, _) =>
        if psChk.fs.status != psEnd.fs.status then
          throw (IO.userError s!"probe final sub-chunk status mismatch at {finalName} (exp={finalExp}, rem={rem})")
      | none =>
        throw (IO.userError s!"probe final sub-chunk failed at {finalName} (exp={finalExp}, rem={rem})")
      planObjs := planObjs.push
        s!"    \{\"name\": {jsonEscape finalName}, \"kind\": \"pow2\", \"exp\": {finalExp}, \"dst\": null}"
      ps := psEnd
      chunkIdx := chunkIdx + 1
  if ps.fs.status == .Running then
    throw (IO.userError s!"{probeInPath}: exceeded maxChunks={cfg.maxChunks} while still Running")
  let stdoutBs := FastFs.stdoutBytes ps.fs.trace
  let outFiles := extractVisibleOutFiles ps
  let (statusTag, exitCodeStr) ← match ps.fs.status with
    | .Exited c =>
      unless checkPartialExitedExcluding ps c stdoutBs cliStdioPaths outFiles do
        throw (IO.userError s!"probe internal mismatch: checkPartialExitedExcluding failed at exitCode={c.toNat}")
      pure ("exited", toString (c.toNat % 256))
    | .Signaled sig =>
      if sig == 6#7 then
        pure ("aborted", "null")
      else
        throw (IO.userError s!"probe unexpected signal {sig.toNat}")
    | other =>
      throw (IO.userError s!"probe unexpected terminal status {reprStr other}")
  let outFilesRows := outFiles.map fun (p, bs) =>
    s!"    [{jsonEscape p}, {jsonEscape (bytesToHexLower bs)}]"
  let outFilesJson :=
    if outFilesRows.isEmpty then "[]"
    else "[\n" ++ String.intercalate ",\n" outFilesRows ++ "\n  ]"
  let planJson := "[\n" ++ String.intercalate ",\n" planObjs.toList ++ "\n  ]"
  let doc := String.intercalate "\n" [
    "{",
    s!"  \"status\": {jsonEscape statusTag},",
    s!"  \"exitCode\": {exitCodeStr},",
    s!"  \"totalSteps\": {totalSteps},",
    s!"  \"stdoutEmpty\": {stdoutBs.isEmpty},",
    s!"  \"stdoutHex\": {jsonEscape (bytesToHexLower stdoutBs)},",
    s!"  \"outFiles\": {outFilesJson},",
    s!"  \"planChunks\": {planJson}",
    "}\n"
  ]
  IO.FS.writeFile outPath doc
  let dt := (← IO.monoMsNow) - t0
  IO.println s!"OK CkptDump.RunPlaced --probe: status={statusTag} exitCode={exitCodeStr} totalSteps={totalSteps} chunks={planObjs.size} outFiles={outFiles.length} ({dt} ms) -> {outPath}"

def loadStage1HookCfg (hooksJsonOpt stage2aHooksJsonOpt stage2bHooksJsonOpt : Option String) :
    IO Stage1HookCfg := do
  let baseCfg ← match hooksJsonOpt with
    | none => pure {}
    | some p =>
      let ba ← IO.FS.readBinFile p
      match parseStage1HooksJson ba with
      | .ok cfg => pure cfg
      | .error e => throw (IO.userError s!"{p}: {e}")
  let s2aSites ← match stage2aHooksJsonOpt with
    | none => pure []
    | some p =>
      let ba ← IO.FS.readBinFile p
      match parseStage2aHooksJson ba with
      | .ok sites => pure sites
      | .error e => throw (IO.userError s!"{p}: {e}")
  let s2bCfg ← match stage2bHooksJsonOpt with
    | none => pure {}
    | some p =>
      let ba ← IO.FS.readBinFile p
      match parseStage2bHooksJson ba with
      | .ok cfg => pure cfg
      | .error e => throw (IO.userError s!"{p}: {e}")
  return { baseCfg with edwardsMulCompress := s2aSites, stage2b := s2bCfg }

structure PartialDumpAcc where
  emitIdx                 : Nat := 0
  hookSeq                 : Nat := 0
  totalSteps              : Nat := 0
  shadowStepsSkipped      : Nat := 0
  forkCount               : Nat := 0
  maxMmaps                : Nat := 0
  dhCount                 : Nat := 0
  derivePkCount           : Nat := 0
  verifySigCount          : Nat := 0
  edwardsMulCompressCount : Nat := 0
  kyberKeygenCount        : Nat := 0
  kyberEncapsCount        : Nat := 0
  kyberDecapsCount        : Nat := 0
  mlkemFromSeedCount      : Nat := 0
  mlkemEncaps1Count       : Nat := 0
  mlkemDecapsCount        : Nat := 0
  chunkObjs               : Array String := #[]
  ckptObjs                : Array String := #[]
  expUsed                 : Array Nat := #[]

def PartialDumpAcc.recordHook (acc : PartialDumpAcc) (hdata : HookDumpData)
    (hObj hkObj : String) : PartialDumpAcc :=
  let acc := { acc with
    emitIdx := acc.emitIdx + 1
    shadowStepsSkipped := acc.shadowStepsSkipped + hdata.shadowSteps
    chunkObjs := acc.chunkObjs.push hObj
    ckptObjs := acc.ckptObjs.push hkObj
  }
  match hdata with
  | .dh .. => { acc with dhCount := acc.dhCount + 1 }
  | .derivePk .. => { acc with derivePkCount := acc.derivePkCount + 1 }
  | .verifySig .. => { acc with verifySigCount := acc.verifySigCount + 1 }
  | .edwardsMulCompress .. => { acc with edwardsMulCompressCount := acc.edwardsMulCompressCount + 1 }
  | .kyberKeygen .. => { acc with kyberKeygenCount := acc.kyberKeygenCount + 1 }
  | .kyberEncaps .. => { acc with kyberEncapsCount := acc.kyberEncapsCount + 1 }
  | .kyberDecaps .. => { acc with kyberDecapsCount := acc.kyberDecapsCount + 1 }
  | .mlkemFromSeed .. => { acc with mlkemFromSeedCount := acc.mlkemFromSeedCount + 1 }
  | .mlkemEncaps1 .. => { acc with mlkemEncaps1Count := acc.mlkemEncaps1Count + 1 }
  | .mlkemDecaps .. => { acc with mlkemDecapsCount := acc.mlkemDecapsCount + 1 }

def mkBranchChunkName (pfx : String) (chunkIdx : Nat) : String :=
  if pfx.isEmpty then toString chunkIdx else s!"{pfx}c{chunkIdx}"

def mkBranchDstName (pfx : String) (chunkIdx : Nat) : String :=
  if pfx.isEmpty then toString (chunkIdx + 1) else s!"{pfx}c{chunkIdx + 1}"

def mkBranchSubName (pfx : String) (chunkIdx sub : Nat) : String :=
  if pfx.isEmpty then s!"{chunkIdx}s{sub}" else s!"{pfx}c{chunkIdx}x{sub}"

def mkBranchPreForkName (pfx : String) (chunkIdx : Nat) : String :=
  if pfx.isEmpty then s!"{chunkIdx}sp" else s!"{pfx}c{chunkIdx}p"

def mkBranchHookAtPcName (pfx : String) (chunkIdx hookSeq : Nat) : String :=
  if pfx.isEmpty then s!"{chunkIdx}sh{hookSeq}" else s!"{pfx}c{chunkIdx}h{hookSeq}"

def mkBranchPostHookName (pfx dstName : String) : String :=
  if pfx.isEmpty then s!"{dstName}sh" else s!"{dstName}h"

def mkBranchForkNames (pfx : String) (chunkIdx : Nat) :
    String × String × String × String × String :=
  if pfx.isEmpty then
    (s!"{chunkIdx}sf", s!"{chunkIdx}sa0", s!"{chunkIdx}sb0", s!"{chunkIdx}sa", s!"{chunkIdx}sb")
  else
    (s!"{pfx}c{chunkIdx}f", s!"{pfx}c{chunkIdx}a0", s!"{pfx}c{chunkIdx}b0",
      s!"{pfx}c{chunkIdx}a", s!"{pfx}c{chunkIdx}b")

partial def runPartialBranch (cs : CallSpec) (ps0 : Arm64PartialFastState)
    (cfg : ChunkCfg) (hcfg : Stage1HookCfg) (tracePcs : List (BitVec 64))
    (pfx srcInit : String) (startPs : Arm64PartialFastState)
    (acc0 : PartialDumpAcc) : IO PartialDumpAcc := do
  let mut ps := startPs
  let mut curSrc := srcInit
  let mut chunkIdx : Nat := 0
  let mut branchSteps : Nat := 0
  let mut acc := acc0

  let fireHook := fun (psAtHook : Arm64PartialFastState) (hk : ActiveHook)
      (srcName hookDstName : String) (curEmitIdx : Nat) => do
    let (psPost, hdata) ← match execStage1Hook psAtHook hk with
      | .ok res => pure res
      | .error e =>
        throw (IO.userError s!"HOOK_ERR call={cs.callIdx} hook={hookDstName} pc={fmtBv64Lit psAtHook.fs.pc}: {e}")
    let (_, postMkBody) ← match fmtMkPartialCkptBody ps0 psPost 180 with
      | .ok res => pure res
      | .error e => throw (IO.userError s!"Call {cs.callIdx} post-hook ckpt {hookDstName}: {e}")
    let hObj := fmtHookRecordJson curEmitIdx hookDstName srcName hookDstName hdata
    let hkObj := s!"        \{\"name\": {jsonEscape hookDstName}, \"mkCkptBody\": {jsonEscape postMkBody}}"
    return (psPost, hdata, hObj, hkObj)

  while chunkIdx < cfg.maxChunks && ps.fs.status == .Running do
    if let some hk := hcfg.matchPc ps.fs.pc then
      let hookDstName := mkBranchHookAtPcName pfx chunkIdx acc.hookSeq
      let (psPost, hdata, hObj, hkObj) ← fireHook ps hk curSrc hookDstName acc.emitIdx
      acc := { (acc.recordHook hdata hObj hkObj) with hookSeq := acc.hookSeq + 1 }
      curSrc := hookDstName
      ps := psPost
      continue

    let chunkName := mkBranchChunkName pfx chunkIdx
    match chooseChunkPartial cfg hcfg chunkIdx ps with
    | .error diag =>
      throw (IO.userError s!"FIRST_NONE (partial) call={cs.callIdx} chunk={chunkName} base_step={branchSteps} {diag}")
    | .ok (.pow2Cont chosenExp psNext dcChunk) =>
      let dstName := mkBranchDstName pfx chunkIdx
      let mut traceHit := false
      for va in tracePcs do
        if decCacheHitsPc dcChunk va then
          traceHit := true
          IO.println s!"TRACE_PC call={cs.callIdx} chunk={chunkName} exp={chosenExp} dst=some \"{dstName}\" hit={fmtBv64Lit va}"
      let traceHitField := if traceHit then ", \"tracePcHit\": true" else ""
      let (dirtyCount, mkBody) ← match fmtMkPartialCkptBody ps0 psNext 180 with
        | .ok res => pure res
        | .error e => throw (IO.userError s!"Call {cs.callIdx} ckpt {dstName}: {e}")
      let cObj :=
        s!"        \{\"idx\": {acc.emitIdx}, \"kind\": \"pow2\", \"name\": {jsonEscape chunkName}, \"exp\": {chosenExp}, \"src\": {jsonEscape curSrc}, \"dst\": {jsonEscape dstName}, \"dirtyCount\": {dirtyCount}{traceHitField}}"
      let kObj :=
        s!"        \{\"name\": {jsonEscape dstName}, \"mkCkptBody\": {jsonEscape mkBody}}"
      acc := { acc with
        emitIdx := acc.emitIdx + 1
        totalSteps := acc.totalSteps + (2 ^ chosenExp)
        chunkObjs := acc.chunkObjs.push cObj
        ckptObjs := acc.ckptObjs.push kObj
        expUsed := acc.expUsed.push chosenExp
      }
      curSrc := dstName
      ps := psNext
      branchSteps := branchSteps + (2 ^ chosenExp)
      chunkIdx := chunkIdx + 1
    | .ok (.pow2ToHook chosenExp psAtHook hk dcChunk) =>
      let dstName := mkBranchDstName pfx chunkIdx
      let mut traceHit := false
      for va in tracePcs do
        if decCacheHitsPc dcChunk va then
          traceHit := true
          IO.println s!"TRACE_PC call={cs.callIdx} chunk={chunkName} exp={chosenExp} dst=some \"{dstName}\" hit={fmtBv64Lit va}"
      let traceHitField := if traceHit then ", \"tracePcHit\": true" else ""
      let (dirtyCount, mkBody) ← match fmtMkPartialCkptBody ps0 psAtHook 180 with
        | .ok res => pure res
        | .error e => throw (IO.userError s!"Call {cs.callIdx} ckpt {dstName}: {e}")
      let cObj :=
        s!"        \{\"idx\": {acc.emitIdx}, \"kind\": \"pow2\", \"name\": {jsonEscape chunkName}, \"exp\": {chosenExp}, \"src\": {jsonEscape curSrc}, \"dst\": {jsonEscape dstName}, \"dirtyCount\": {dirtyCount}{traceHitField}}"
      let kObj :=
        s!"        \{\"name\": {jsonEscape dstName}, \"mkCkptBody\": {jsonEscape mkBody}}"
      acc := { acc with
        emitIdx := acc.emitIdx + 1
        totalSteps := acc.totalSteps + (2 ^ chosenExp)
        chunkObjs := acc.chunkObjs.push cObj
        ckptObjs := acc.ckptObjs.push kObj
        expUsed := acc.expUsed.push chosenExp
      }
      branchSteps := branchSteps + (2 ^ chosenExp)
      let hookDstName := mkBranchPostHookName pfx dstName
      let (psPost, hdata, hObj, hkObj) ← fireHook psAtHook hk dstName hookDstName acc.emitIdx
      acc := acc.recordHook hdata hObj hkObj
      curSrc := hookDstName
      ps := psPost
      chunkIdx := chunkIdx + 1
    | .ok (.exactToHook exactSteps psWalkHook hk dcChunk) =>
      let psExact ← match fastRunExactPartial exactSteps ps with
        | some s =>
          if s.fs.pc != psWalkHook.fs.pc || s.fs.sp != psWalkHook.fs.sp then
            throw (IO.userError s!"Call {cs.callIdx} chunk {chunkName}: fastRunExactPartial mismatch at steps={exactSteps}")
          pure s
        | none =>
          throw (IO.userError s!"Call {cs.callIdx} chunk {chunkName}: fastRunExactPartial=none at steps={exactSteps}")
      let dstName := mkBranchDstName pfx chunkIdx
      let mut traceHit := false
      for va in tracePcs do
        if decCacheHitsPc dcChunk va then
          traceHit := true
          IO.println s!"TRACE_PC call={cs.callIdx} chunk={chunkName} steps={exactSteps} dst=some \"{dstName}\" hit={fmtBv64Lit va}"
      let traceHitField := if traceHit then ", \"tracePcHit\": true" else ""
      let (dirtyCount, mkBody) ← match fmtMkPartialCkptBody ps0 psExact 180 with
        | .ok res => pure res
        | .error e => throw (IO.userError s!"Call {cs.callIdx} ckpt {dstName}: {e}")
      let cObj :=
        s!"        \{\"idx\": {acc.emitIdx}, \"kind\": \"exact\", \"name\": {jsonEscape chunkName}, \"steps\": {exactSteps}, \"src\": {jsonEscape curSrc}, \"dst\": {jsonEscape dstName}, \"dirtyCount\": {dirtyCount}{traceHitField}}"
      let kObj :=
        s!"        \{\"name\": {jsonEscape dstName}, \"mkCkptBody\": {jsonEscape mkBody}}"
      acc := { acc with
        emitIdx := acc.emitIdx + 1
        totalSteps := acc.totalSteps + exactSteps
        chunkObjs := acc.chunkObjs.push cObj
        ckptObjs := acc.ckptObjs.push kObj
      }
      branchSteps := branchSteps + exactSteps
      let hookDstName := mkBranchPostHookName pfx dstName
      let (psPost, hdata, hObj, hkObj) ← fireHook psExact hk dstName hookDstName acc.emitIdx
      acc := acc.recordHook hdata hObj hkObj
      curSrc := hookDstName
      ps := psPost
      chunkIdx := chunkIdx + 1
    | .ok (.forkAt stepsBefore forkPs _b0 _b1 dcPre) =>
      if acc.forkCount >= cfg.maxForks then
        throw (IO.userError s!"Call {cs.callIdx}: exceeded maxForks={cfg.maxForks} at pc={fmtBv64Lit forkPs.fs.pc} (chunk={chunkName})")
      let mut curPs := ps
      if stepsBefore > 0 then
        let psExact ← match fastRunExactPartial stepsBefore ps with
          | some s =>
            if s.fs.pc != forkPs.fs.pc || s.fs.sp != forkPs.fs.sp then
              throw (IO.userError s!"Call {cs.callIdx} pre-fork {chunkName}: fastRunExactPartial mismatch at steps={stepsBefore}")
            pure s
          | none =>
            throw (IO.userError s!"Call {cs.callIdx} pre-fork {chunkName}: fastRunExactPartial=none at steps={stepsBefore}")
        let preName := mkBranchPreForkName pfx chunkIdx
        let mut preTraceHit := false
        for va in tracePcs do
          if decCacheHitsPc dcPre va then
            preTraceHit := true
            IO.println s!"TRACE_PC call={cs.callIdx} chunk={preName} steps={stepsBefore} dst=some \"{preName}\" hit={fmtBv64Lit va}"
        let preTraceField := if preTraceHit then ", \"tracePcHit\": true" else ""
        let (dirtyCount, mkBody) ← match fmtMkPartialCkptBody ps0 psExact 180 with
          | .ok res => pure res
          | .error e => throw (IO.userError s!"Call {cs.callIdx} pre-fork ckpt {preName}: {e}")
        let cObj :=
          s!"        \{\"idx\": {acc.emitIdx}, \"kind\": \"exact\", \"name\": {jsonEscape preName}, \"steps\": {stepsBefore}, \"src\": {jsonEscape curSrc}, \"dst\": {jsonEscape preName}, \"dirtyCount\": {dirtyCount}{preTraceField}}"
        let kObj :=
          s!"        \{\"name\": {jsonEscape preName}, \"mkCkptBody\": {jsonEscape mkBody}}"
        acc := { acc with
          emitIdx := acc.emitIdx + 1
          totalSteps := acc.totalSteps + stepsBefore
          chunkObjs := acc.chunkObjs.push cObj
          ckptObjs := acc.ckptObjs.push kObj
        }
        curSrc := preName
        curPs := psExact
      let (fb0, fb1) ← match tryForkCbzPartial curPs with
        | some pair => pure pair
        | none =>
          throw (IO.userError s!"Call {cs.callIdx}: tryForkCbzPartial returned none at {chunkName} after {stepsBefore} pre-fork steps (pc={fmtBv64Lit curPs.fs.pc})")
      let (forkName, dst0, dst1, pfx0, pfx1) := mkBranchForkNames pfx chunkIdx
      let (_, mkBody0) ← match fmtMkPartialCkptBody ps0 fb0 180 with
        | .ok res => pure res
        | .error e => throw (IO.userError s!"Call {cs.callIdx} fork ckpt {dst0}: {e}")
      let (_, mkBody1) ← match fmtMkPartialCkptBody ps0 fb1 180 with
        | .ok res => pure res
        | .error e => throw (IO.userError s!"Call {cs.callIdx} fork ckpt {dst1}: {e}")
      let fObj :=
        s!"        \{\"idx\": {acc.emitIdx}, \"kind\": \"fork\", \"name\": {jsonEscape forkName}, \"exp\": 0, \"src\": {jsonEscape curSrc}, \"dst\": null, \"dst0\": {jsonEscape dst0}, \"dst1\": {jsonEscape dst1}}"
      let kObj0 :=
        s!"        \{\"name\": {jsonEscape dst0}, \"mkCkptBody\": {jsonEscape mkBody0}}"
      let kObj1 :=
        s!"        \{\"name\": {jsonEscape dst1}, \"mkCkptBody\": {jsonEscape mkBody1}}"
      acc := { acc with
        emitIdx := acc.emitIdx + 1
        totalSteps := acc.totalSteps + 1
        forkCount := acc.forkCount + 1
        chunkObjs := acc.chunkObjs.push fObj
        ckptObjs := (acc.ckptObjs.push kObj0).push kObj1
      }
      IO.println s!"PARTIAL_FORK call={cs.callIdx} fork={forkName} pc={fmtBv64Lit curPs.fs.pc} -> ({dst0}, {dst1})"
      acc ← runPartialBranch cs ps0 cfg hcfg tracePcs pfx0 dst0 fb0 acc
      acc ← runPartialBranch cs ps0 cfg hcfg tracePcs pfx1 dst1 fb1 acc
      return acc
    | .ok (.haltedPow2 chosenExp psEnd remSteps _dcChunk) =>
      acc := { acc with
        expUsed := acc.expUsed.push chosenExp
        totalSteps := acc.totalSteps + remSteps
      }
      branchSteps := branchSteps + remSteps
      unless checkPartialCallOutcome psEnd cs do
        throw (IO.userError s!"FALSIFIED (partial) call={cs.callIdx}: checkPartialCallOutcome = false (expectedExit={reprStr cs.expectedExit}, status={reprStr psEnd.fs.status}, branchSteps={branchSteps})")
      let mut rem := remSteps
      let mut subPs := ps
      let mut sub : Nat := 0
      let mut b := chosenExp
      while b > 8 do
        b := b - 1
        if rem > (2 ^ b) then
          match runPow2WithDecCache b subPs with
          | some (subPsNext, subDc) =>
            if subPsNext.fs.status == .Running then
              let sname := mkBranchSubName pfx chunkIdx sub
              let mut subTraceHit := false
              for va in tracePcs do
                if decCacheHitsPc subDc va then
                  subTraceHit := true
                  IO.println s!"TRACE_PC call={cs.callIdx} chunk={sname} exp={b} dst=some \"{sname}\" hit={fmtBv64Lit va}"
              let subTraceField := if subTraceHit then ", \"tracePcHit\": true" else ""
              let (sDirtyCount, sMkBody) ← match fmtMkPartialCkptBody ps0 subPsNext 180 with
                | .ok res => pure res
                | .error e => throw (IO.userError s!"Call {cs.callIdx} ckpt {sname}: {e}")
              let scObj :=
                s!"        \{\"idx\": {acc.emitIdx}, \"kind\": \"pow2\", \"name\": {jsonEscape sname}, \"exp\": {b}, \"src\": {jsonEscape curSrc}, \"dst\": {jsonEscape sname}, \"dirtyCount\": {sDirtyCount}{subTraceField}}"
              let skObj :=
                s!"        \{\"name\": {jsonEscape sname}, \"mkCkptBody\": {jsonEscape sMkBody}}"
              acc := { acc with
                emitIdx := acc.emitIdx + 1
                chunkObjs := acc.chunkObjs.push scObj
                ckptObjs := acc.ckptObjs.push skObj
              }
              curSrc := sname
              subPs := subPsNext
              rem := rem - (2 ^ b)
              sub := sub + 1
          | none => pure ()
      let finalName := if sub == 0 then chunkName else mkBranchSubName pfx chunkIdx sub
      let finalExp := Nat.max (Nat.min chosenExp 8) (ceilLog2 rem)
      let finDc ← match runPow2WithDecCache finalExp subPs with
        | some (psChk, dcF) =>
          if psChk.fs.status != psEnd.fs.status || !checkPartialCallOutcome psChk cs then
            throw (IO.userError s!"Call {cs.callIdx} final partial sub-chunk mismatch at {finalName} (exp={finalExp}, rem={rem})")
          pure dcF
        | none =>
          throw (IO.userError s!"Call {cs.callIdx} final partial sub-chunk failed at {finalName} (exp={finalExp}, rem={rem})")
      let mut finTraceHit := false
      for va in tracePcs do
        if decCacheHitsPc finDc va then
          finTraceHit := true
          IO.println s!"TRACE_PC call={cs.callIdx} chunk={finalName} exp={finalExp} dst=none hit={fmtBv64Lit va}"
      let finTraceField := if finTraceHit then ", \"tracePcHit\": true" else ""
      let dirtyCount := countFastMemDirtyCells psEnd.fs.mem
      let cObj :=
        s!"        \{\"idx\": {acc.emitIdx}, \"kind\": \"pow2\", \"name\": {jsonEscape finalName}, \"exp\": {finalExp}, \"src\": {jsonEscape curSrc}, \"dst\": null, \"dirtyCount\": {dirtyCount}{finTraceField}}"
      acc := { acc with
        emitIdx := acc.emitIdx + 1
        chunkObjs := acc.chunkObjs.push cObj
      }
      ps := psEnd
      chunkIdx := chunkIdx + 1

  if ps.fs.status == .Running then
    throw (IO.userError s!"Call {cs.callIdx}: exceeded maxChunks={cfg.maxChunks} while still Running (partial, branch={pfx})")
  return { acc with maxMmaps := Nat.max acc.maxMmaps ps.mmaps.length }

partial def runAndFormatPartialCall (le : LoadedElf) (cs : CallSpec)
    (cfg : ChunkCfg := {}) (hcfg : Stage1HookCfg := {})
    (tracePcs : List (BitVec 64) := []) : IO String := do
  let t0 ← IO.monoMsNow
  let ps0 ← match le.initPartialState cs.inp.toProcessInputs with
    | some s => pure s
    | none => throw (IO.userError s!"Call {cs.callIdx}: initPartialState returned none")
  let acc ← runPartialBranch cs ps0 cfg hcfg tracePcs "" "init" ps0 {}
  let hookTotal := acc.dhCount + acc.derivePkCount + acc.verifySigCount +
    acc.edwardsMulCompressCount + acc.kyberKeygenCount + acc.kyberEncapsCount +
    acc.kyberDecapsCount + acc.mlkemFromSeedCount + acc.mlkemEncaps1Count + acc.mlkemDecapsCount
  let dt := (← IO.monoMsNow) - t0
  let histLo := acc.expUsed.foldl Nat.min cfg.minExp
  let hist := fmtExpHist acc.expUsed histLo cfg.maxExp
  IO.println s!"OK CkptDump.RunPlaced (partial) call={cs.callIdx} ({cs.inpIdent}): outcomeOk=true exp={cfg.minExp}..{cfg.maxExp} hist={hist} totalSteps={acc.totalSteps} shadowStepsSkipped={acc.shadowStepsSkipped} hooks={hookTotal} (dh={acc.dhCount}, derive_pk={acc.derivePkCount}, verify_sig={acc.verifySigCount}, edwards_mul_compress={acc.edwardsMulCompressCount}, kyber_keygen={acc.kyberKeygenCount}, kyber_encaps={acc.kyberEncapsCount}, kyber_decaps={acc.kyberDecapsCount}, mlkem_from_seed={acc.mlkemFromSeedCount}, mlkem_encaps1={acc.mlkemEncaps1Count}, mlkem_decaps={acc.mlkemDecapsCount}) forks={acc.forkCount} chunks={acc.chunkObjs.size} ckpts={acc.ckptObjs.size} mmaps={acc.maxMmaps} ({dt} ms)"
  let chunksStr := "[\n" ++ String.intercalate ",\n" acc.chunkObjs.toList ++ "\n      ]"
  let ckptsStr :=
    if acc.ckptObjs.isEmpty then "[]"
    else "[\n" ++ String.intercalate ",\n" acc.ckptObjs.toList ++ "\n      ]"
  return String.intercalate "\n" [
    "    {",
    s!"      \"call\": {cs.callIdx},",
    "      \"partialMode\": true,",
    s!"      \"inpIdent\": {jsonEscape cs.inpIdent},",
    s!"      \"exitCode\": {fmtExitCodeJson cs.expectedExit},",
    s!"      \"outStdoutExpr\": {jsonEscape cs.outStdoutExpr},",
    s!"      \"outFilesIdent\": {jsonEscape cs.outFilesIdent},",
    s!"      \"totalSteps\": {acc.totalSteps},",
    s!"      \"shadowStepsSkipped\": {acc.shadowStepsSkipped},",
    s!"      \"hookCount\": {hookTotal},",
    s!"      \"forkCount\": {acc.forkCount},",
    s!"      \"chunks\": {chunksStr},",
    s!"      \"ckpts\": {ckptsStr}",
    "    }"
  ]

def dumpAllCallsJson (rawBug elfPath outPath : String)
    (cfg : ChunkCfg := {}) (planOpt specJsonOpt : Option String := none)
    (tracePcs : List (BitVec 64) := [])
    (hooksJsonOpt stage2aHooksJsonOpt stage2bHooksJsonOpt : Option String := none) : IO Unit := do
  let (bugCanon, specs) ← resolveBugSpecs rawBug specJsonOpt
  let le ← loadElfFromPath elfPath
  let hcfg ← loadStage1HookCfg hooksJsonOpt stage2aHooksJsonOpt stage2bHooksJsonOpt
  let mut callJsons : Array String := #[]
  for cs in specs do
    let cj ← match planOpt with
      | some planPath => do
        let plan ← loadPlannedChunks planPath bugCanon cs.callIdx
        runAndFormatPlannedCall le cs plan tracePcs
      | none =>
        runAndFormatPartialCall le cs cfg hcfg tracePcs
    callJsons := callJsons.push cj
  let callsBlock := "[\n" ++ String.intercalate ",\n" callJsons.toList ++ "\n  ]"
  let doc := String.intercalate "\n" [
    "{",
    s!"  \"bug\": {jsonEscape bugCanon},",
    "  \"partialMode\": true,",
    s!"  \"calls\": {callsBlock}",
    "}\n"
  ]
  IO.FS.writeFile outPath doc
  IO.println s!"OK CkptDump.RunPlaced: {bugCanon} ({specs.length} calls, exp={cfg.minExp}..{cfg.maxExp}, partial=true) -> {outPath}"

def dumpSingleCallJson (rawBug callStr elfPath outPath : String)
    (cfg : ChunkCfg := {}) (planOpt specJsonOpt : Option String := none)
    (tracePcs : List (BitVec 64) := [])
    (hooksJsonOpt stage2aHooksJsonOpt stage2bHooksJsonOpt : Option String := none) : IO Unit := do
  let (bugCanon, specs) ← resolveBugSpecs rawBug specJsonOpt
  let k ← match callStr.toNat? with
    | some n => pure n
    | none => throw (IO.userError s!"Invalid call index: {callStr}")
  let cs ← match specs.find? (fun s => s.callIdx == k) with
    | some s => pure s
    | none => throw (IO.userError s!"Call {k} out of range for {rawBug}")
  let le ← loadElfFromPath elfPath
  let hcfg ← loadStage1HookCfg hooksJsonOpt stage2aHooksJsonOpt stage2bHooksJsonOpt
  let cj ← match planOpt with
    | some planPath => do
      let plan ← loadPlannedChunks planPath bugCanon cs.callIdx
      runAndFormatPlannedCall le cs plan tracePcs
    | none =>
      runAndFormatPartialCall le cs cfg hcfg tracePcs
  IO.FS.writeFile outPath (cj ++ "\n")

def parseNatOpt (flag : String) (dflt : Nat) : Option String → IO Nat
  | none => pure dflt
  | some s =>
    match s.toNat? with
    | some n => pure n
    | none => throw (IO.userError s!"Invalid natural number for {flag}: {s}")

def runMain (args : List String) : IO Unit := do
  let (probeOpt, args0) := extractOptFlag "--probe" args
  let (specJsonOpt, args0b) := extractOptFlag "--spec-json" args0
  let (callOpt, args1) := extractOptFlag "--call" args0b
  let (minExpOpt, args2) := extractOptFlag "--min-exp" args1
  let (expOpt, args3) := extractOptFlag "--exp" args2
  let (budgetOpt, args4) := extractOptFlag "--budget" args3
  let (maxChunksOpt, args5) := extractOptFlag "--max-chunks" args4
  let (maxForksOpt, args5b) := extractOptFlag "--max-forks" args5
  let (planOpt, args6) := extractOptFlag "--plan" args5b
  let (tracePcsOpt, args7) := extractOptFlag "--trace-pcs" args6
  let (hooksJsonOpt, args8) := extractOptFlag "--hooks-json" args7
  let (stage2aHooksJsonOpt, args8b) := extractOptFlag "--stage2a-hooks-json" args8
  let (stage2bHooksJsonOpt, args8c) := extractOptFlag "--stage2b-hooks-json" args8b
  let (_partialFlag, args9) := extractBoolFlag "--partial" args8c
  let (_linkOpt, posArgs) := extractOptFlag "--link-json" args9
  let tracePcs ← match tracePcsOpt with
    | none => pure []
    | some raw =>
      match parseHexPcList raw with
      | .ok pcs => pure pcs
      | .error e => throw (IO.userError s!"Invalid --trace-pcs: {e}")
  let maxExp ← parseNatOpt "--exp" 12 expOpt
  if maxExp == 0 || maxExp > 20 then
    throw (IO.userError s!"--exp must be in 1..20, got {maxExp}")
  let rawMinExp ← parseNatOpt "--min-exp" 9 minExpOpt
  if rawMinExp == 0 || rawMinExp > 20 then
    throw (IO.userError s!"--min-exp must be in 1..20, got {rawMinExp}")
  let minExp := Nat.min rawMinExp maxExp
  let budget ← parseNatOpt "--budget" 5000 budgetOpt
  let maxChunks ← parseNatOpt "--max-chunks" 8192 maxChunksOpt
  let maxForks ← parseNatOpt "--max-forks" 32 maxForksOpt
  let cfg : ChunkCfg := { minExp, maxExp, budget, maxChunks, maxForks }
  match probeOpt, posArgs with
  | some probeInPath, [elfPath, outPath] =>
    probeSingleCallJson probeInPath elfPath outPath cfg
  | some probeInPath, [elfPath, _linkJsonPath, outPath] =>
    probeSingleCallJson probeInPath elfPath outPath cfg
  | none, _ =>
    match posArgs, callOpt with
    | [rawBug, elfPath, outPath], none =>
      dumpAllCallsJson rawBug elfPath outPath cfg planOpt specJsonOpt tracePcs hooksJsonOpt stage2aHooksJsonOpt stage2bHooksJsonOpt
    | [rawBug, elfPath, _linkJsonPath, outPath], none =>
      dumpAllCallsJson rawBug elfPath outPath cfg planOpt specJsonOpt tracePcs hooksJsonOpt stage2aHooksJsonOpt stage2bHooksJsonOpt
    | [rawBug, elfPath, outPath], some callStr =>
      dumpSingleCallJson rawBug callStr elfPath outPath cfg planOpt specJsonOpt tracePcs hooksJsonOpt stage2aHooksJsonOpt stage2bHooksJsonOpt
    | [rawBug, elfPath, _linkJsonPath, outPath], some callStr =>
      dumpSingleCallJson rawBug callStr elfPath outPath cfg planOpt specJsonOpt tracePcs hooksJsonOpt stage2aHooksJsonOpt stage2bHooksJsonOpt
    | _, _ =>
      IO.eprintln
        "Usage: lake env lean --run BugInjection/Proofs/Binary/CkptDump/RunPlaced.lean (<bug> [--spec-json <calls_spec.json>] [--call <k>] [--plan <plan.json>] [--partial] [--hooks-json <stage1_hooks.json>] [--stage2a-hooks-json <stage2a_hooks.json>] [--stage2b-hooks-json <stage2b_hooks.json>] <elf-path> <out.json> | --probe <probe_in.json> <elf-path> <probe_out.json>)"
      IO.Process.exit 1
  | _, _ =>
    IO.eprintln
      "Usage: lake env lean --run BugInjection/Proofs/Binary/CkptDump/RunPlaced.lean --probe <probe_in.json> <elf-path> <probe_out.json>"
    IO.Process.exit 1

end Symbolic.BugInjection.Disproofs.Impl.CkptDump.RunPlaced

public def main (args : List String) : IO Unit :=
  Symbolic.BugInjection.Disproofs.Impl.CkptDump.RunPlaced.runMain args
