/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public meta import Arm64
public import BugInjection.Proofs.Spec.CliExec.FastCliInputs
public meta import BugInjection.Proofs.Spec.CliExec.FastCliInputs
public import BugInjection.Proofs.Spec.CliExec.FastState
public meta import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public meta import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.FastEvalAbortCore
public meta import BugInjection.Proofs.Spec.CliExec.FastEvalAbortCore
public import BugInjection.Proofs.Spec.CliExec.PartialFastState
public meta import BugInjection.Proofs.Spec.CliExec.PartialFastState
public import BugInjection.Proofs.Spec.CliExec.PartialEvalCore
public meta import BugInjection.Proofs.Spec.CliExec.PartialEvalCore
public import BugInjection.Proofs.Spec.CliExec.PartialCkptCore
public meta import BugInjection.Proofs.Spec.CliExec.PartialCkptCore
public import BugInjection.Proofs.Binary.CkptDump.CommonPlaced
public meta import BugInjection.Proofs.Binary.CkptDump.CommonPlaced
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public meta import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.ExecStep
public meta import BugInjection.Proofs.Spec.CliExec.Reloc.ExecStep

/-!
# Direct-ELF Checkpoint Run-Trace Dumper and Call Probe

Loads `PrebuiltElfPlaced` directly from a mutant CLI ELF (`prebuildDirectFromElfPath`, 0 non-panic
hooks), steps each witness CLI call using either adaptive `2^exp`-step chunks (`chooseChunkPlaced`),
a fixed chunk schedule (`--plan <plan.json>`), or partial/relocatable-`mmap` execution with optional
Stage-1 Hoare hooks (`--partial` / `--hooks-json <stage1_hooks.json>`), verifies the expected
termination status (`checkFastExited0`, `checkFastExited`, or `checkFastAborted`), and writes the
run-trace JSON consumed by `scripts/bug_injection_ckpt.py`. Also supports JSON call specs
(`--spec-json <path>` or per-bug `BugInjection/Proofs/Binary/<BugDir>/calls_spec.json`) and
single-call probing (`--probe <probe_in.json> <elf-path> <probe_out.json>`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.CkptDump.RunPlaced

open Arm64 Arm64.Process
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (btGet)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (PrebuiltElfPlaced checkFastAborted
  checkFastExited checkFastExited0 fastEvalInstPlaced fastRunPow2CachedPlacedCore fastSigAbrt
  fastStepPlaced initFastStateFromBasePlacedProcess isSignaledWith progPlacedDepth)
open Symbolic.BugInjection.Proofs.CliExec.FastEvalAbortCore (AbortSigState fastEvalInstAbort
  fastEvalInstAbortSig fastRunPow2CachedPlacedAbortSig)
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState (PartialFastState)
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState.PartialFastState
  (initPartialStateFromBasePlacedProcess)
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalCore (fastRunExactPartial
  fastRunPow2CachedPartial)
open Symbolic.BugInjection.Disproofs.Impl.CkptDump.CommonPlaced (ActiveHook ChunkCfg HookDumpData
  MiniJson PartialChunkResult RelocChunkChoice Stage1HookCfg bytesToHexLower ceilLog2
  chooseChunkPartial chooseChunkPlaced chooseChunkReloc collectDirtyLineUpdates
  countExactStepsInChunk countExactStepsInChunkAbortSig execStage1Hook extractBoolFlag
  extractOptFlag fmtBv64Lit fmtExpHist fmtHookRecordJson fmtMkCkptBody fmtMkPartialCkptBody
  fmtMkRelocCkptBody hexNibVal? hexToBvList jsonEscape parseMiniJsonAt parseStage1HooksJson
  prebuildDirectFromElfPath)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (RelocState)
open BugInjection.Proofs.Spec.CliExec.Reloc.ExecStep (
  relocForkStep relocRunPow2Cached relocRunPow2CachedAbortSig
)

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
  name    : String
  exp     : Nat
  dst     : Option String
  batched : Bool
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
      -- Also allow per-bug plan JSON whose top-level keys are call indices `"0"`, `"1"`, ...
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
    let some (.nat exp) := item.field? "exp"
      | throw (IO.userError s!"{planPath}: {bugCanon}.{callKey}[{idx}] ('{name}') missing nat 'exp'")
    let dst ← match item.field? "dst" with
      | none | some .null => pure none
      | some (.str d) => pure (some d)
      | _ => throw (IO.userError s!"{planPath}: {bugCanon}.{callKey}[{idx}] ('{name}') invalid 'dst'")
    let batched ← match item.field? "batched" with
      | none | some .null => pure false
      | some (.bool b) => pure b
      | _ => throw (IO.userError s!"{planPath}: {bugCanon}.{callKey}[{idx}] ('{name}') invalid 'batched'")
    if dst.isNone && idx + 1 != rawChunks.size then
      throw (IO.userError s!"{planPath}: {bugCanon}.{callKey}[{idx}] ('{name}') has null dst before final chunk")
    if dst.isSome && idx + 1 == rawChunks.size then
      throw (IO.userError s!"{planPath}: {bugCanon}.{callKey}[{idx}] ('{name}') final chunk must have null dst")
    out := out.push { name, exp, dst, batched }
  return out

def checkCallOutcome (fsNext : FastState) (cs : CallSpec) : Bool :=
  match cs.expectedExit with
  | some 0 => checkFastExited0 fsNext cs.outStdout cs.outFiles
  | some c => checkFastExited fsNext (BitVec.ofNat 64 c) cs.outStdout cs.outFiles
  | none   =>
    if cs.allowNonEmptyAbortStdout then
      let outBs := ProcessOutcome.traceStreamBytes .stdout fsNext.trace
      isSignaledWith fsNext.status fastSigAbrt && !outBs.isEmpty &&
        (cs.outStdout.isEmpty || outBs == cs.outStdout)
    else
      checkFastAborted fsNext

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

def runAndFormatPlannedCall (elf : ElfImage) (pb : PrebuiltElfPlaced) (cs : CallSpec)
    (plan : Array PlannedChunk) (tracePcs : List (BitVec 64) := []) : IO String := do
  let t0 ← IO.monoMsNow
  let fs0 ← match initFastStateFromBasePlacedProcess elf pb cs.inp.toProcessInputs with
    | some s => pure s
    | none => throw (IO.userError s!"Call {cs.callIdx}: initFastStateFromBasePlacedProcess returned none")
  let mut fs := fs0
  let mut curSrc := "init"
  let mut fullSteps : Nat := 0
  let mut totalSteps : Nat := 0
  let mut chunkObjs : Array String := #[]
  let mut ckptObjs : Array String := #[]

  for chunkIdx in [0:plan.size] do
    let ch := plan[chunkIdx]!
    if fs.status != .Running then
      throw (IO.userError s!"Call {cs.callIdx}: halted before planned chunk {chunkIdx} ('{ch.name}')")
    let (icChunk, fsNext, usedAbortSig) ← match fastRunPow2CachedPlacedCore fastEvalInstAbort
        pb.prog ch.exp .empty fs with
      | some (ic, s) => pure (ic, s, false)
      | none =>
        if ch.dst.isNone && cs.expectedExit.isNone then
          match fastRunPow2CachedPlacedAbortSig fastEvalInstAbortSig
              pb.prog ch.exp .empty { fs, sigMask := 0#64, sigPending := 0#64 } with
          | some (ic, stEnd) => pure (ic, stEnd.fs, true)
          | none =>
            match countExactStepsInChunkAbortSig pb fs (2 ^ ch.exp) with
            | .error diag =>
              throw (IO.userError s!"FIRST_NONE call={cs.callIdx} chunk={ch.name} base_step={fullSteps} {diag}")
            | .ok (k, _) =>
              throw (IO.userError s!"Call {cs.callIdx} chunk {ch.name}: fastRunPow2CachedPlacedAbortSig=none after {k} steps")
        else
          match countExactStepsInChunk pb fs (2 ^ ch.exp) with
          | .error diag =>
            throw (IO.userError s!"FIRST_NONE call={cs.callIdx} chunk={ch.name} base_step={fullSteps} {diag}")
          | .ok k =>
            throw (IO.userError s!"Call {cs.callIdx} chunk {ch.name}: fastRunPow2CachedPlacedCore=none after {k} steps")
    let mut traceHit := false
    for va in tracePcs do
      if (btGet progPlacedDepth icChunk (va.toNat / 4)).isSome then
        traceHit := true
        IO.println s!"TRACE_PC call={cs.callIdx} chunk={ch.name} exp={ch.exp} dst={reprStr ch.dst} hit={fmtBv64Lit va}"
    let batchedField := if ch.batched then ", \"batched\": true" else ""
    let traceHitField := if traceHit then ", \"tracePcHit\": true" else ""
    match ch.dst with
    | some dstName =>
      if fsNext.status != .Running then
        throw (IO.userError s!"Call {cs.callIdx} chunk {ch.name}: halted early before planned dst {dstName} (status={reprStr fsNext.status})")
      let (dirtyCount, mkBody) ← match fmtMkCkptBody pb fs0 fsNext 200 with
        | .ok res => pure res
        | .error e => throw (IO.userError s!"Call {cs.callIdx} ckpt {dstName}: {e}")
      let cObj :=
        s!"        \{\"idx\": {chunkIdx}, \"name\": {jsonEscape ch.name}, \"exp\": {ch.exp}, \"src\": {jsonEscape curSrc}, \"dst\": {jsonEscape dstName}, \"dirtyCount\": {dirtyCount}{batchedField}{traceHitField}}"
      let kObj :=
        s!"        \{\"name\": {jsonEscape dstName}, \"mkCkptBody\": {jsonEscape mkBody}}"
      chunkObjs := chunkObjs.push cObj
      ckptObjs := ckptObjs.push kObj
      curSrc := dstName
      fs := fsNext
      fullSteps := fullSteps + (2 ^ ch.exp)
    | none =>
      let remSteps ← if usedAbortSig then
          match countExactStepsInChunkAbortSig pb fs (2 ^ ch.exp) with
          | .ok (k, _) => pure k
          | .error diag =>
            throw (IO.userError s!"FIRST_NONE call={cs.callIdx} chunk={ch.name} base_step={fullSteps} {diag}")
        else
          match countExactStepsInChunk pb fs (2 ^ ch.exp) with
          | .ok k => pure k
          | .error diag =>
            throw (IO.userError s!"FIRST_NONE call={cs.callIdx} chunk={ch.name} base_step={fullSteps} {diag}")
      totalSteps := fullSteps + remSteps
      unless checkCallOutcome fsNext cs do
        throw (IO.userError s!"FALSIFIED call={cs.callIdx}: checkCallOutcome = false (expectedExit={reprStr cs.expectedExit}, status={reprStr fsNext.status}, totalSteps={totalSteps})")
      let dirtyCount := (collectDirtyLineUpdates pb.baseLines fsNext.mem.lines).size
      let cObj :=
        s!"        \{\"idx\": {chunkIdx}, \"name\": {jsonEscape ch.name}, \"exp\": {ch.exp}, \"src\": {jsonEscape curSrc}, \"dst\": null, \"dirtyCount\": {dirtyCount}{batchedField}{traceHitField}}"
      chunkObjs := chunkObjs.push cObj
      fs := fsNext

  let dt := (← IO.monoMsNow) - t0
  IO.println s!"OK CkptDump.RunPlaced (plan) call={cs.callIdx} ({cs.inpIdent}): totalSteps={totalSteps} chunks={chunkObjs.size} ckpts={ckptObjs.size} ({dt} ms)"
  let chunksStr := "[\n" ++ String.intercalate ",\n" chunkObjs.toList ++ "\n      ]"
  let ckptsStr :=
    if ckptObjs.isEmpty then "[]"
    else "[\n" ++ String.intercalate ",\n" ckptObjs.toList ++ "\n      ]"
  return String.intercalate "\n" [
    "    {",
    s!"      \"call\": {cs.callIdx},",
    s!"      \"inpIdent\": {jsonEscape cs.inpIdent},",
    s!"      \"exitCode\": {fmtExitCodeJson cs.expectedExit},",
    s!"      \"outStdoutExpr\": {jsonEscape cs.outStdoutExpr},",
    s!"      \"outFilesIdent\": {jsonEscape cs.outFilesIdent},",
    s!"      \"totalSteps\": {totalSteps},",
    s!"      \"chunks\": {chunksStr},",
    s!"      \"ckpts\": {ckptsStr}",
    "    }"
  ]

structure RelocDumpAcc where
  emitIdx    : Nat := 0
  totalSteps : Nat := 0
  forkCount  : Nat := 0
  chunkObjs  : Array String := #[]
  ckptObjs   : Array String := #[]
  expUsed    : Array Nat := #[]

def mkRelocChunkName (pfx : String) (chunkIdx : Nat) : String :=
  if pfx.isEmpty then toString chunkIdx else s!"{pfx}c{chunkIdx}"

def mkRelocNextDst (pfx : String) (chunkIdx : Nat) : String :=
  if pfx.isEmpty then toString (chunkIdx + 1) else s!"{pfx}c{chunkIdx + 1}"

def mkRelocSubName (pfx : String) (chunkIdx sub : Nat) : String :=
  if pfx.isEmpty then s!"{chunkIdx}s{sub}" else s!"{pfx}c{chunkIdx}x{sub}"

def mkRelocForkNames (pfx : String) (chunkIdx : Nat) :
    String × String × String × String × String :=
  if pfx.isEmpty then
    (s!"{chunkIdx}sf", s!"{chunkIdx}sa0", s!"{chunkIdx}sb0", s!"{chunkIdx}sa", s!"{chunkIdx}sb")
  else
    (s!"{pfx}c{chunkIdx}f", s!"{pfx}c{chunkIdx}a0", s!"{pfx}c{chunkIdx}b0",
      s!"{pfx}c{chunkIdx}a", s!"{pfx}c{chunkIdx}b")

partial def runRelocBranch (pb : PrebuiltElfPlaced) (cs : CallSpec) (st0 : RelocState)
    (cfg : ChunkCfg) (tracePcs : List (BitVec 64))
    (pfx initSrc : String) (startSt : RelocState) (acc0 : RelocDumpAcc) :
    IO RelocDumpAcc := do
  let mut st := startSt
  let mut curSrc := initSrc
  let mut chunkIdx : Nat := 0
  let mut branchSteps : Nat := 0
  let mut acc := acc0

  while chunkIdx < cfg.maxChunks && st.fs.status == .Running do
    let chunkName := mkRelocChunkName pfx chunkIdx
    match chooseChunkReloc pb cfg chunkIdx st with
    | .error diag =>
      throw (IO.userError s!"FIRST_NONE call={cs.callIdx} chunk={chunkName} base_step={branchSteps} {diag}")
    | .ok (.running chosenExp stNext icChunk) =>
      acc := { acc with expUsed := acc.expUsed.push chosenExp }
      let dstName := mkRelocNextDst pfx chunkIdx
      let mut traceHit := false
      for va in tracePcs do
        if (btGet progPlacedDepth icChunk (va.toNat / 4)).isSome then
          traceHit := true
          IO.println s!"TRACE_PC call={cs.callIdx} chunk={chunkName} exp={chosenExp} dst=some \"{dstName}\" hit={fmtBv64Lit va}"
      let traceHitField := if traceHit then ", \"tracePcHit\": true" else ""
      let (dirtyCount, mkBody) ← match fmtMkRelocCkptBody pb st0 stNext 200 with
        | .ok res => pure res
        | .error e => throw (IO.userError s!"Call {cs.callIdx} ckpt {dstName}: {e}")
      let cObj :=
        s!"        \{\"idx\": {acc.emitIdx}, \"name\": {jsonEscape chunkName}, \"exp\": {chosenExp}, \"src\": {jsonEscape curSrc}, \"dst\": {jsonEscape dstName}, \"dirtyCount\": {dirtyCount}{traceHitField}}"
      let kObj :=
        s!"        \{\"name\": {jsonEscape dstName}, \"mkCkptBody\": {jsonEscape mkBody}}"
      acc := {
        acc with
        emitIdx := acc.emitIdx + 1
        totalSteps := acc.totalSteps + (2 ^ chosenExp)
        chunkObjs := acc.chunkObjs.push cObj
        ckptObjs := acc.ckptObjs.push kObj
      }
      curSrc := dstName
      st := stNext
      branchSteps := branchSteps + (2 ^ chosenExp)
      chunkIdx := chunkIdx + 1
    | .ok (.forkAt stepsBefore _ b0 b1) =>
      let mut curSt := st
      let mut sub : Nat := 0
      if stepsBefore > 0 then
        let mut b := cfg.minExp
        while b > 0 do
          b := b - 1
          if ((stepsBefore >>> b) &&& 1) == 1 then
            match relocRunPow2Cached pb.prog b .empty curSt with
            | some (subIc, subStNext) =>
              let sname := mkRelocSubName pfx chunkIdx sub
              let mut subTraceHit := false
              for va in tracePcs do
                if (btGet progPlacedDepth subIc (va.toNat / 4)).isSome then
                  subTraceHit := true
                  IO.println s!"TRACE_PC call={cs.callIdx} chunk={sname} exp={b} dst=some \"{sname}\" hit={fmtBv64Lit va}"
              let subTraceField := if subTraceHit then ", \"tracePcHit\": true" else ""
              let (sDirtyCount, sMkBody) ← match fmtMkRelocCkptBody pb st0 subStNext 200 with
                | .ok res => pure res
                | .error e => throw (IO.userError s!"Call {cs.callIdx} ckpt {sname}: {e}")
              let scObj :=
                s!"        \{\"idx\": {acc.emitIdx}, \"name\": {jsonEscape sname}, \"exp\": {b}, \"src\": {jsonEscape curSrc}, \"dst\": {jsonEscape sname}, \"dirtyCount\": {sDirtyCount}{subTraceField}}"
              let skObj :=
                s!"        \{\"name\": {jsonEscape sname}, \"mkCkptBody\": {jsonEscape sMkBody}}"
              acc := {
                acc with
                emitIdx := acc.emitIdx + 1
                totalSteps := acc.totalSteps + (2 ^ b)
                chunkObjs := acc.chunkObjs.push scObj
                ckptObjs := acc.ckptObjs.push skObj
              }
              curSrc := sname
              curSt := subStNext
              sub := sub + 1
            | none =>
              throw (IO.userError s!"Call {cs.callIdx}: pre-fork 2^{b} step failed before fork at {chunkName}")
      let (fb0, fb1) ← match relocForkStep pb.prog curSt with
        | some pair => pure pair
        | none =>
          throw (IO.userError s!"Call {cs.callIdx}: relocForkStep returned none at {chunkName} after {stepsBefore} pre-fork steps (pc={fmtBv64Lit curSt.fs.pc})")
      let _ := (b0, b1)
      let (forkName, dst0, dst1, pfx0, pfx1) := mkRelocForkNames pfx chunkIdx
      let (_, mkBody0) ← match fmtMkRelocCkptBody pb st0 fb0 200 with
        | .ok res => pure res
        | .error e => throw (IO.userError s!"Call {cs.callIdx} fork ckpt {dst0}: {e}")
      let (_, mkBody1) ← match fmtMkRelocCkptBody pb st0 fb1 200 with
        | .ok res => pure res
        | .error e => throw (IO.userError s!"Call {cs.callIdx} fork ckpt {dst1}: {e}")
      let fObj :=
        s!"        \{\"idx\": {acc.emitIdx}, \"kind\": \"fork\", \"name\": {jsonEscape forkName}, \"exp\": 0, \"src\": {jsonEscape curSrc}, \"dst\": null, \"dst0\": {jsonEscape dst0}, \"dst1\": {jsonEscape dst1}}"
      let kObj0 :=
        s!"        \{\"name\": {jsonEscape dst0}, \"mkCkptBody\": {jsonEscape mkBody0}}"
      let kObj1 :=
        s!"        \{\"name\": {jsonEscape dst1}, \"mkCkptBody\": {jsonEscape mkBody1}}"
      acc := {
        acc with
        emitIdx := acc.emitIdx + 1
        totalSteps := acc.totalSteps + 1
        forkCount := acc.forkCount + 1
        chunkObjs := acc.chunkObjs.push fObj
        ckptObjs := (acc.ckptObjs.push kObj0).push kObj1
      }
      IO.println s!"RELOC_FORK call={cs.callIdx} fork={forkName} pc={fmtBv64Lit curSt.fs.pc} -> ({dst0}, {dst1})"
      acc ← runRelocBranch pb cs st0 cfg tracePcs pfx0 dst0 fb0 acc
      acc ← runRelocBranch pb cs st0 cfg tracePcs pfx1 dst1 fb1 acc
      return acc
    | .ok (.halted chosenExp stNext remSteps _ usedAbortSig) =>
      acc := { acc with expUsed := acc.expUsed.push chosenExp }
      unless checkCallOutcome stNext.fs cs do
        throw (IO.userError s!"FALSIFIED call={cs.callIdx}: checkCallOutcome = false (expectedExit={reprStr cs.expectedExit}, status={reprStr stNext.fs.status}, branchSteps={branchSteps + remSteps})")
      let mut rem := remSteps
      let mut subSt := st
      let mut sub : Nat := 0
      let mut b := chosenExp
      while b > 8 do
        b := b - 1
        if rem > (2 ^ b) then
          match relocRunPow2Cached pb.prog b .empty subSt with
          | some (subIc, subStNext) =>
            if subStNext.fs.status == .Running then
              let sname := mkRelocSubName pfx chunkIdx sub
              let mut subTraceHit := false
              for va in tracePcs do
                if (btGet progPlacedDepth subIc (va.toNat / 4)).isSome then
                  subTraceHit := true
                  IO.println s!"TRACE_PC call={cs.callIdx} chunk={sname} exp={b} dst=some \"{sname}\" hit={fmtBv64Lit va}"
              let subTraceField := if subTraceHit then ", \"tracePcHit\": true" else ""
              let (sDirtyCount, sMkBody) ← match fmtMkRelocCkptBody pb st0 subStNext 200 with
                | .ok res => pure res
                | .error e => throw (IO.userError s!"Call {cs.callIdx} ckpt {sname}: {e}")
              let scObj :=
                s!"        \{\"idx\": {acc.emitIdx}, \"name\": {jsonEscape sname}, \"exp\": {b}, \"src\": {jsonEscape curSrc}, \"dst\": {jsonEscape sname}, \"dirtyCount\": {sDirtyCount}{subTraceField}}"
              let skObj :=
                s!"        \{\"name\": {jsonEscape sname}, \"mkCkptBody\": {jsonEscape sMkBody}}"
              acc := {
                acc with
                emitIdx := acc.emitIdx + 1
                totalSteps := acc.totalSteps + (2 ^ b)
                chunkObjs := acc.chunkObjs.push scObj
                ckptObjs := acc.ckptObjs.push skObj
              }
              curSrc := sname
              subSt := subStNext
              rem := rem - (2 ^ b)
              sub := sub + 1
          | none => pure ()
      let finalName := if sub == 0 then chunkName else mkRelocSubName pfx chunkIdx sub
      let finalExp := Nat.max (Nat.min chosenExp 8) (ceilLog2 rem)
      let finIc ← if usedAbortSig || (match stNext.fs.status with | .Signaled _ => true | _ => false) then
          match relocRunPow2CachedAbortSig pb.prog finalExp .empty
              { st := subSt, sigMask := 0#64, sigPending := 0#64 } with
          | some (icF, astChk) =>
            if astChk.st.fs.status != stNext.fs.status then
              throw (IO.userError s!"Call {cs.callIdx} final sub-chunk status mismatch at {finalName} (exp={finalExp}, rem={rem})")
            pure icF
          | none =>
            throw (IO.userError s!"Call {cs.callIdx} final sub-chunk failed at {finalName} (exp={finalExp}, rem={rem})")
        else
          match relocRunPow2Cached pb.prog finalExp .empty subSt with
          | some (icF, stChk) =>
            if stChk.fs.status != stNext.fs.status then
              throw (IO.userError s!"Call {cs.callIdx} final sub-chunk status mismatch at {finalName} (exp={finalExp}, rem={rem})")
            pure icF
          | none =>
            throw (IO.userError s!"Call {cs.callIdx} final sub-chunk failed at {finalName} (exp={finalExp}, rem={rem})")
      let mut finTraceHit := false
      for va in tracePcs do
        if (btGet progPlacedDepth finIc (va.toNat / 4)).isSome then
          finTraceHit := true
          IO.println s!"TRACE_PC call={cs.callIdx} chunk={finalName} exp={finalExp} dst=none hit={fmtBv64Lit va}"
      let finTraceField := if finTraceHit then ", \"tracePcHit\": true" else ""
      let dirtyCount := (collectDirtyLineUpdates pb.baseLines stNext.fs.mem.lines).size
      let cObj :=
        s!"        \{\"idx\": {acc.emitIdx}, \"name\": {jsonEscape finalName}, \"exp\": {finalExp}, \"src\": {jsonEscape curSrc}, \"dst\": null, \"dirtyCount\": {dirtyCount}{finTraceField}}"
      acc := {
        acc with
        emitIdx := acc.emitIdx + 1
        totalSteps := acc.totalSteps + rem
        chunkObjs := acc.chunkObjs.push cObj
      }
      st := stNext
      chunkIdx := chunkIdx + 1

  if st.fs.status == .Running then
    throw (IO.userError s!"Call {cs.callIdx}: exceeded maxChunks={cfg.maxChunks} while still Running (pfx={pfx})")
  return acc

partial def runAndFormatCall (elf : ElfImage) (pb : PrebuiltElfPlaced) (cs : CallSpec)
    (cfg : ChunkCfg := {}) (tracePcs : List (BitVec 64) := []) : IO String := do
  let t0 ← IO.monoMsNow
  let fs0 ← match initFastStateFromBasePlacedProcess elf pb cs.inp.toProcessInputs with
    | some s => pure s
    | none => throw (IO.userError s!"Call {cs.callIdx}: initFastStateFromBasePlacedProcess returned none")
  let st0 := RelocState.ofFast fs0
  let acc ← runRelocBranch pb cs st0 cfg tracePcs "" "init" st0 {}
  let dt := (← IO.monoMsNow) - t0
  let hist := fmtExpHist acc.expUsed cfg.minExp cfg.maxExp
  IO.println s!"OK CkptDump.RunPlaced (reloc) call={cs.callIdx} ({cs.inpIdent}): exp={cfg.minExp}..{cfg.maxExp} hist={hist} totalSteps={acc.totalSteps} chunks={acc.chunkObjs.size} ckpts={acc.ckptObjs.size} forks={acc.forkCount} ({dt} ms)"
  let chunksStr := "[\n" ++ String.intercalate ",\n" acc.chunkObjs.toList ++ "\n      ]"
  let ckptsStr :=
    if acc.ckptObjs.isEmpty then "[]"
    else "[\n" ++ String.intercalate ",\n" acc.ckptObjs.toList ++ "\n      ]"
  return String.intercalate "\n" [
    "    {",
    s!"      \"call\": {cs.callIdx},",
    "      \"reloc\": true,",
    s!"      \"inpIdent\": {jsonEscape cs.inpIdent},",
    s!"      \"exitCode\": {fmtExitCodeJson cs.expectedExit},",
    s!"      \"outStdoutExpr\": {jsonEscape cs.outStdoutExpr},",
    s!"      \"outFilesIdent\": {jsonEscape cs.outFilesIdent},",
    s!"      \"totalSteps\": {acc.totalSteps},",
    s!"      \"chunks\": {chunksStr},",
    s!"      \"ckpts\": {ckptsStr}",
    "    }"
  ]

def extractVisibleOutFiles (fs : FastState) : List (String × List (BitVec 8)) := Id.run do
  let mut out : Array (String × List (BitVec 8)) := #[]
  for (p, oe) in fs.fs.entries do
    if !p.isEmpty && p != ["<stdin>"] && p != ["<stdout>"] && p != ["<stderr>"] then
      if let some (.file bs) := oe then
        out := out.push (String.intercalate "/" p, bs)
  return out.toList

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
  let (elf, pb) ← prebuildDirectFromElfPath elfPath
  let fs0 ← match initFastStateFromBasePlacedProcess elf pb inp.toProcessInputs with
    | some s => pure s
    | none => throw (IO.userError s!"{probeInPath}: initFastStateFromBasePlacedProcess returned none")
  let mut fs := fs0
  let mut chunkIdx : Nat := 0
  let mut fullSteps : Nat := 0
  let mut totalSteps : Nat := 0
  let mut planObjs : Array String := #[]
  while chunkIdx < cfg.maxChunks && fs.status == .Running do
    let chunkName := toString chunkIdx
    match chooseChunkPlaced pb cfg chunkIdx fs with
    | .error diag =>
      throw (IO.userError s!"PROBE_NONE chunk={chunkIdx} base_step={fullSteps} {diag}")
    | .ok (chosenExp, fsNext, haltedOpt, _) =>
      match haltedOpt with
      | none =>
        let dstName := toString (chunkIdx + 1)
        planObjs := planObjs.push
          s!"    \{\"name\": {jsonEscape chunkName}, \"exp\": {chosenExp}, \"dst\": {jsonEscape dstName}, \"batched\": true}"
        fs := fsNext
        fullSteps := fullSteps + (2 ^ chosenExp)
        chunkIdx := chunkIdx + 1
      | some remSteps =>
        totalSteps := fullSteps + remSteps
        let mut rem := remSteps
        let mut subFs := fs
        let mut sub : Nat := 0
        let mut b := chosenExp
        while b > 8 do
          b := b - 1
          if rem > (2 ^ b) then
            match fastRunPow2CachedPlacedCore fastEvalInstAbort pb.prog b .empty subFs with
            | some (_, subFsNext) =>
              if subFsNext.status == .Running then
                let sname := s!"{chunkName}s{sub}"
                planObjs := planObjs.push
                  s!"    \{\"name\": {jsonEscape sname}, \"exp\": {b}, \"dst\": {jsonEscape sname}, \"batched\": true}"
                subFs := subFsNext
                rem := rem - (2 ^ b)
                sub := sub + 1
            | none => pure ()
        let finalName := if sub == 0 then chunkName else s!"{chunkName}s{sub}"
        let finalExp := Nat.max (Nat.min chosenExp 8) (ceilLog2 rem)
        match fsNext.status with
        | .Signaled _ =>
          match fastRunPow2CachedPlacedAbortSig fastEvalInstAbortSig pb.prog finalExp .empty
              { fs := subFs, sigMask := 0#64, sigPending := 0#64 } with
          | some (_, stChk) =>
            if stChk.fs.status != fsNext.status then
              throw (IO.userError s!"probe final sub-chunk status mismatch at {finalName} (exp={finalExp}, rem={rem})")
          | none =>
            throw (IO.userError s!"probe final sub-chunk failed at {finalName} (exp={finalExp}, rem={rem})")
        | _ =>
          match fastRunPow2CachedPlacedCore fastEvalInstAbort pb.prog finalExp .empty subFs with
          | some (_, fsChk) =>
            if fsChk.status != fsNext.status then
              throw (IO.userError s!"probe final sub-chunk status mismatch at {finalName} (exp={finalExp}, rem={rem})")
          | none =>
            throw (IO.userError s!"probe final sub-chunk failed at {finalName} (exp={finalExp}, rem={rem})")
        planObjs := planObjs.push
          s!"    \{\"name\": {jsonEscape finalName}, \"exp\": {finalExp}, \"dst\": null}"
        fs := fsNext
        chunkIdx := chunkIdx + 1
  if fs.status == .Running then
    throw (IO.userError s!"{probeInPath}: exceeded maxChunks={cfg.maxChunks} while still Running")
  let stdoutBs := ProcessOutcome.traceStreamBytes .stdout fs.trace
  let outFiles := extractVisibleOutFiles fs
  let (statusTag, exitCodeStr) ← match fs.status with
    | .Exited c =>
      unless checkFastExited fs c stdoutBs outFiles do
        throw (IO.userError s!"probe internal mismatch: checkFastExited failed at exitCode={c.toNat}")
      pure ("exited", toString (c.toNat % 256))
    | .Signaled sig =>
      if sig == fastSigAbrt then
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

def loadStage1HookCfg (hooksJsonOpt : Option String) : IO Stage1HookCfg := do
  match hooksJsonOpt with
  | none => pure {}
  | some p =>
    let ba ← IO.FS.readBinFile p
    match parseStage1HooksJson ba with
    | .ok cfg => pure cfg
    | .error e => throw (IO.userError s!"{p}: {e}")

partial def runAndFormatPartialCall (elf : ElfImage) (pb : PrebuiltElfPlaced) (cs : CallSpec)
    (cfg : ChunkCfg := {}) (hcfg : Stage1HookCfg := {})
    (tracePcs : List (BitVec 64) := []) : IO String := do
  let t0 ← IO.monoMsNow
  let ps0 ← match initPartialStateFromBasePlacedProcess elf pb cs.inp.toProcessInputs with
    | some s => pure s
    | none => throw (IO.userError s!"Call {cs.callIdx}: initPartialStateFromBasePlacedProcess returned none")
  let mut ps := ps0
  let mut curSrc := "init"
  let mut chunkIdx : Nat := 0
  let mut emitIdx : Nat := 0
  let mut hookSeq : Nat := 0
  let mut fullSteps : Nat := 0
  let mut totalSteps : Nat := 0
  let mut shadowStepsSkipped : Nat := 0
  let mut dhCount : Nat := 0
  let mut derivePkCount : Nat := 0
  let mut verifySigCount : Nat := 0
  let mut chunkObjs : Array String := #[]
  let mut ckptObjs : Array String := #[]
  let mut expUsed : Array Nat := #[]

  let fireHook := fun (psAtHook : PartialFastState) (hk : ActiveHook) (srcName hookDstName : String)
      (curEmitIdx : Nat) => do
    let (psPost, hdata) ← match execStage1Hook pb psAtHook hk with
      | .ok res => pure res
      | .error e =>
        throw (IO.userError s!"HOOK_ERR call={cs.callIdx} hook={hookDstName} pc={fmtBv64Lit psAtHook.fs.pc}: {e}")
    let (_, postMkBody) ← match fmtMkPartialCkptBody pb ps0 psPost 200 with
      | .ok res => pure res
      | .error e => throw (IO.userError s!"Call {cs.callIdx} post-hook ckpt {hookDstName}: {e}")
    let hObj := fmtHookRecordJson curEmitIdx hookDstName srcName hookDstName hdata
    let hkObj := s!"        \{\"name\": {jsonEscape hookDstName}, \"mkCkptBody\": {jsonEscape postMkBody}}"
    return (psPost, hdata, hObj, hkObj)

  while chunkIdx < cfg.maxChunks && ps.fs.status == .Running do
    if let some hk := hcfg.matchPc ps.fs.pc then
      let hookDstName := s!"{chunkIdx}sh{hookSeq}"
      let (psPost, hdata, hObj, hkObj) ← fireHook ps hk curSrc hookDstName emitIdx
      chunkObjs := chunkObjs.push hObj
      ckptObjs := ckptObjs.push hkObj
      shadowStepsSkipped := shadowStepsSkipped + hdata.shadowSteps
      match hdata with
      | .dh .. => dhCount := dhCount + 1
      | .derivePk .. => derivePkCount := derivePkCount + 1
      | .verifySig .. => verifySigCount := verifySigCount + 1
      curSrc := hookDstName
      ps := psPost
      emitIdx := emitIdx + 1
      hookSeq := hookSeq + 1
      continue

    let chunkName := toString chunkIdx
    match chooseChunkPartial pb cfg hcfg chunkIdx ps with
    | .error diag =>
      throw (IO.userError s!"FIRST_NONE (partial) call={cs.callIdx} chunk={chunkIdx} base_step={fullSteps} {diag}")
    | .ok (.pow2Cont chosenExp psNext icChunk) =>
      expUsed := expUsed.push chosenExp
      let dstName := toString (chunkIdx + 1)
      let mut traceHit := false
      for va in tracePcs do
        if (btGet progPlacedDepth icChunk (va.toNat / 4)).isSome then
          traceHit := true
          IO.println s!"TRACE_PC call={cs.callIdx} chunk={chunkName} exp={chosenExp} dst=some \"{dstName}\" hit={fmtBv64Lit va}"
      let traceHitField := if traceHit then ", \"tracePcHit\": true" else ""
      let (dirtyCount, mkBody) ← match fmtMkPartialCkptBody pb ps0 psNext 200 with
        | .ok res => pure res
        | .error e => throw (IO.userError s!"Call {cs.callIdx} ckpt {dstName}: {e}")
      let cObj :=
        s!"        \{\"idx\": {emitIdx}, \"kind\": \"pow2\", \"name\": {jsonEscape chunkName}, \"exp\": {chosenExp}, \"src\": {jsonEscape curSrc}, \"dst\": {jsonEscape dstName}, \"dirtyCount\": {dirtyCount}{traceHitField}}"
      let kObj :=
        s!"        \{\"name\": {jsonEscape dstName}, \"mkCkptBody\": {jsonEscape mkBody}}"
      chunkObjs := chunkObjs.push cObj
      ckptObjs := ckptObjs.push kObj
      curSrc := dstName
      ps := psNext
      fullSteps := fullSteps + (2 ^ chosenExp)
      chunkIdx := chunkIdx + 1
      emitIdx := emitIdx + 1
    | .ok (.pow2ToHook chosenExp psAtHook hk icChunk) =>
      expUsed := expUsed.push chosenExp
      let dstName := toString (chunkIdx + 1)
      let mut traceHit := false
      for va in tracePcs do
        if (btGet progPlacedDepth icChunk (va.toNat / 4)).isSome then
          traceHit := true
          IO.println s!"TRACE_PC call={cs.callIdx} chunk={chunkName} exp={chosenExp} dst=some \"{dstName}\" hit={fmtBv64Lit va}"
      let traceHitField := if traceHit then ", \"tracePcHit\": true" else ""
      let (dirtyCount, mkBody) ← match fmtMkPartialCkptBody pb ps0 psAtHook 200 with
        | .ok res => pure res
        | .error e => throw (IO.userError s!"Call {cs.callIdx} ckpt {dstName}: {e}")
      let cObj :=
        s!"        \{\"idx\": {emitIdx}, \"kind\": \"pow2\", \"name\": {jsonEscape chunkName}, \"exp\": {chosenExp}, \"src\": {jsonEscape curSrc}, \"dst\": {jsonEscape dstName}, \"dirtyCount\": {dirtyCount}{traceHitField}}"
      let kObj :=
        s!"        \{\"name\": {jsonEscape dstName}, \"mkCkptBody\": {jsonEscape mkBody}}"
      chunkObjs := chunkObjs.push cObj
      ckptObjs := ckptObjs.push kObj
      fullSteps := fullSteps + (2 ^ chosenExp)
      emitIdx := emitIdx + 1
      let hookDstName := s!"{dstName}sh"
      let (psPost, hdata, hObj, hkObj) ← fireHook psAtHook hk dstName hookDstName emitIdx
      chunkObjs := chunkObjs.push hObj
      ckptObjs := ckptObjs.push hkObj
      shadowStepsSkipped := shadowStepsSkipped + hdata.shadowSteps
      match hdata with
      | .dh .. => dhCount := dhCount + 1
      | .derivePk .. => derivePkCount := derivePkCount + 1
      | .verifySig .. => verifySigCount := verifySigCount + 1
      curSrc := hookDstName
      ps := psPost
      chunkIdx := chunkIdx + 1
      emitIdx := emitIdx + 1
    | .ok (.exactToHook exactSteps psWalkHook hk icChunk) =>
      let psExact ← match fastRunExactPartial pb.prog exactSteps ps with
        | some s =>
          if s.fs.pc != psWalkHook.fs.pc || s.fs.sp != psWalkHook.fs.sp then
            throw (IO.userError s!"Call {cs.callIdx} chunk {chunkName}: fastRunExactPartial mismatch at steps={exactSteps}")
          pure s
        | none =>
          throw (IO.userError s!"Call {cs.callIdx} chunk {chunkName}: fastRunExactPartial=none at steps={exactSteps}")
      let dstName := toString (chunkIdx + 1)
      let mut traceHit := false
      for va in tracePcs do
        if (btGet progPlacedDepth icChunk (va.toNat / 4)).isSome then
          traceHit := true
          IO.println s!"TRACE_PC call={cs.callIdx} chunk={chunkName} steps={exactSteps} dst=some \"{dstName}\" hit={fmtBv64Lit va}"
      let traceHitField := if traceHit then ", \"tracePcHit\": true" else ""
      let (dirtyCount, mkBody) ← match fmtMkPartialCkptBody pb ps0 psExact 200 with
        | .ok res => pure res
        | .error e => throw (IO.userError s!"Call {cs.callIdx} ckpt {dstName}: {e}")
      let cObj :=
        s!"        \{\"idx\": {emitIdx}, \"kind\": \"exact\", \"name\": {jsonEscape chunkName}, \"steps\": {exactSteps}, \"src\": {jsonEscape curSrc}, \"dst\": {jsonEscape dstName}, \"dirtyCount\": {dirtyCount}{traceHitField}}"
      let kObj :=
        s!"        \{\"name\": {jsonEscape dstName}, \"mkCkptBody\": {jsonEscape mkBody}}"
      chunkObjs := chunkObjs.push cObj
      ckptObjs := ckptObjs.push kObj
      fullSteps := fullSteps + exactSteps
      emitIdx := emitIdx + 1
      let hookDstName := s!"{dstName}sh"
      let (psPost, hdata, hObj, hkObj) ← fireHook psExact hk dstName hookDstName emitIdx
      chunkObjs := chunkObjs.push hObj
      ckptObjs := ckptObjs.push hkObj
      shadowStepsSkipped := shadowStepsSkipped + hdata.shadowSteps
      match hdata with
      | .dh .. => dhCount := dhCount + 1
      | .derivePk .. => derivePkCount := derivePkCount + 1
      | .verifySig .. => verifySigCount := verifySigCount + 1
      curSrc := hookDstName
      ps := psPost
      chunkIdx := chunkIdx + 1
      emitIdx := emitIdx + 1
    | .ok (.haltedPow2 chosenExp psEnd remSteps _icChunk) =>
      expUsed := expUsed.push chosenExp
      totalSteps := fullSteps + remSteps
      unless checkCallOutcome psEnd.fs cs do
        throw (IO.userError s!"FALSIFIED (partial) call={cs.callIdx}: checkCallOutcome = false (expectedExit={reprStr cs.expectedExit}, status={reprStr psEnd.fs.status}, totalSteps={totalSteps})")
      let mut rem := remSteps
      let mut subPs := ps
      let mut sub : Nat := 0
      let mut b := chosenExp
      while b > 8 do
        b := b - 1
        if rem > (2 ^ b) then
          match fastRunPow2CachedPartial pb.prog b .empty subPs with
          | some (subIc, subPsNext) =>
            if subPsNext.fs.status == .Running then
              let sname := s!"{chunkName}s{sub}"
              let mut subTraceHit := false
              for va in tracePcs do
                if (btGet progPlacedDepth subIc (va.toNat / 4)).isSome then
                  subTraceHit := true
                  IO.println s!"TRACE_PC call={cs.callIdx} chunk={sname} exp={b} dst=some \"{sname}\" hit={fmtBv64Lit va}"
              let subTraceField := if subTraceHit then ", \"tracePcHit\": true" else ""
              let (sDirtyCount, sMkBody) ← match fmtMkPartialCkptBody pb ps0 subPsNext 200 with
                | .ok res => pure res
                | .error e => throw (IO.userError s!"Call {cs.callIdx} ckpt {sname}: {e}")
              let scObj :=
                s!"        \{\"idx\": {emitIdx}, \"kind\": \"pow2\", \"name\": {jsonEscape sname}, \"exp\": {b}, \"src\": {jsonEscape curSrc}, \"dst\": {jsonEscape sname}, \"dirtyCount\": {sDirtyCount}{subTraceField}}"
              let skObj :=
                s!"        \{\"name\": {jsonEscape sname}, \"mkCkptBody\": {jsonEscape sMkBody}}"
              chunkObjs := chunkObjs.push scObj
              ckptObjs := ckptObjs.push skObj
              curSrc := sname
              subPs := subPsNext
              rem := rem - (2 ^ b)
              sub := sub + 1
              emitIdx := emitIdx + 1
          | none => pure ()
      let finalName := if sub == 0 then chunkName else s!"{chunkName}s{sub}"
      let finalExp := Nat.max (Nat.min chosenExp 8) (ceilLog2 rem)
      let finIc ← match fastRunPow2CachedPartial pb.prog finalExp .empty subPs with
        | some (icF, psChk) =>
          if psChk.fs.status != psEnd.fs.status || !checkCallOutcome psChk.fs cs then
            throw (IO.userError s!"Call {cs.callIdx} final partial sub-chunk mismatch at {finalName} (exp={finalExp}, rem={rem})")
          pure icF
        | none =>
          throw (IO.userError s!"Call {cs.callIdx} final partial sub-chunk failed at {finalName} (exp={finalExp}, rem={rem})")
      let mut finTraceHit := false
      for va in tracePcs do
        if (btGet progPlacedDepth finIc (va.toNat / 4)).isSome then
          finTraceHit := true
          IO.println s!"TRACE_PC call={cs.callIdx} chunk={finalName} exp={finalExp} dst=none hit={fmtBv64Lit va}"
      let finTraceField := if finTraceHit then ", \"tracePcHit\": true" else ""
      let dirtyCount := (collectDirtyLineUpdates pb.baseLines psEnd.fs.mem.lines).size
      let cObj :=
        s!"        \{\"idx\": {emitIdx}, \"kind\": \"pow2\", \"name\": {jsonEscape finalName}, \"exp\": {finalExp}, \"src\": {jsonEscape curSrc}, \"dst\": null, \"dirtyCount\": {dirtyCount}{finTraceField}}"
      chunkObjs := chunkObjs.push cObj
      ps := psEnd
      chunkIdx := chunkIdx + 1
      emitIdx := emitIdx + 1

  if ps.fs.status == .Running then
    throw (IO.userError s!"Call {cs.callIdx}: exceeded maxChunks={cfg.maxChunks} while still Running (partial)")

  let hookTotal := dhCount + derivePkCount + verifySigCount
  let dt := (← IO.monoMsNow) - t0
  let hist := fmtExpHist expUsed cfg.minExp cfg.maxExp
  IO.println s!"OK CkptDump.RunPlaced (partial) call={cs.callIdx} ({cs.inpIdent}): outcomeOk=true exp={cfg.minExp}..{cfg.maxExp} hist={hist} totalSteps={totalSteps} shadowStepsSkipped={shadowStepsSkipped} hooks={hookTotal} (dh={dhCount}, derive_pk={derivePkCount}, verify_sig={verifySigCount}) chunks={chunkObjs.size} ckpts={ckptObjs.size} mmaps={ps.mmaps.length} ({dt} ms)"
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
    s!"      \"shadowStepsSkipped\": {shadowStepsSkipped},",
    s!"      \"hookCount\": {hookTotal},",
    s!"      \"chunks\": {chunksStr},",
    s!"      \"ckpts\": {ckptsStr}",
    "    }"
  ]

def dumpAllCallsJson (rawBug elfPath outPath : String)
    (cfg : ChunkCfg := {}) (planOpt specJsonOpt : Option String := none)
    (tracePcs : List (BitVec 64) := [])
    (partialMode : Bool := false) (hooksJsonOpt : Option String := none) : IO Unit := do
  let (bugCanon, specs) ← resolveBugSpecs rawBug specJsonOpt
  let (elf, pb) ← prebuildDirectFromElfPath elfPath
  let usePartial := partialMode || hooksJsonOpt.isSome
  let hcfg ← if usePartial then loadStage1HookCfg hooksJsonOpt else pure {}
  let mut callJsons : Array String := #[]
  for cs in specs do
    let cj ←
      if usePartial then
        runAndFormatPartialCall elf pb cs cfg hcfg tracePcs
      else
        match planOpt with
        | some planPath => do
          let plan ← loadPlannedChunks planPath bugCanon cs.callIdx
          runAndFormatPlannedCall elf pb cs plan tracePcs
        | none =>
          runAndFormatCall elf pb cs cfg tracePcs
    callJsons := callJsons.push cj
  let callsBlock := "[\n" ++ String.intercalate ",\n" callJsons.toList ++ "\n  ]"
  let partialLine := if usePartial then ["  \"partialMode\": true,"] else []
  let doc := String.intercalate "\n" (
    ["{", s!"  \"bug\": {jsonEscape bugCanon},"] ++ partialLine ++
    [s!"  \"calls\": {callsBlock}", "}\n"]
  )
  IO.FS.writeFile outPath doc
  IO.println s!"OK CkptDump.RunPlaced: {bugCanon} ({specs.length} calls, exp={cfg.minExp}..{cfg.maxExp}, partial={usePartial}) -> {outPath}"

def dumpSingleCallJson (rawBug callStr elfPath outPath : String)
    (cfg : ChunkCfg := {}) (planOpt specJsonOpt : Option String := none)
    (tracePcs : List (BitVec 64) := [])
    (partialMode : Bool := false) (hooksJsonOpt : Option String := none) : IO Unit := do
  let (bugCanon, specs) ← resolveBugSpecs rawBug specJsonOpt
  let k ← match callStr.toNat? with
    | some n => pure n
    | none => throw (IO.userError s!"Invalid call index: {callStr}")
  let cs ← match specs.find? (fun s => s.callIdx == k) with
    | some s => pure s
    | none => throw (IO.userError s!"Call {k} out of range for {rawBug}")
  let (elf, pb) ← prebuildDirectFromElfPath elfPath
  let usePartial := partialMode || hooksJsonOpt.isSome
  let hcfg ← if usePartial then loadStage1HookCfg hooksJsonOpt else pure {}
  let cj ←
    if usePartial then
      runAndFormatPartialCall elf pb cs cfg hcfg tracePcs
    else
      match planOpt with
      | some planPath => do
        let plan ← loadPlannedChunks planPath bugCanon cs.callIdx
        runAndFormatPlannedCall elf pb cs plan tracePcs
      | none =>
        runAndFormatCall elf pb cs cfg tracePcs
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
  let (planOpt, args6) := extractOptFlag "--plan" args5
  let (tracePcsOpt, args7) := extractOptFlag "--trace-pcs" args6
  let (hooksJsonOpt, args8) := extractOptFlag "--hooks-json" args7
  let (partialFlag, args9) := extractBoolFlag "--partial" args8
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
  let cfg : ChunkCfg := { minExp, maxExp, budget, maxChunks }
  match probeOpt, posArgs with
  | some probeInPath, [elfPath, outPath] =>
    probeSingleCallJson probeInPath elfPath outPath cfg
  | some probeInPath, [elfPath, _linkJsonPath, outPath] =>
    probeSingleCallJson probeInPath elfPath outPath cfg
  | none, _ =>
    match posArgs, callOpt with
    | [rawBug, elfPath, outPath], none =>
      dumpAllCallsJson rawBug elfPath outPath cfg planOpt specJsonOpt tracePcs partialFlag hooksJsonOpt
    | [rawBug, elfPath, _linkJsonPath, outPath], none =>
      dumpAllCallsJson rawBug elfPath outPath cfg planOpt specJsonOpt tracePcs partialFlag hooksJsonOpt
    | [rawBug, elfPath, outPath], some callStr =>
      dumpSingleCallJson rawBug callStr elfPath outPath cfg planOpt specJsonOpt tracePcs partialFlag hooksJsonOpt
    | [rawBug, elfPath, _linkJsonPath, outPath], some callStr =>
      dumpSingleCallJson rawBug callStr elfPath outPath cfg planOpt specJsonOpt tracePcs partialFlag hooksJsonOpt
    | _, _ =>
      IO.eprintln
        "Usage: lake env lean --run BugInjection/Proofs/Binary/CkptDump/RunPlaced.lean (<bug> [--spec-json <calls_spec.json>] [--call <k>] [--plan <plan.json>] [--partial] [--hooks-json <stage1_hooks.json>] <elf-path> <out.json> | --probe <probe_in.json> <elf-path> <probe_out.json>)"
      IO.Process.exit 1
  | _, _ =>
    IO.eprintln
      "Usage: lake env lean --run BugInjection/Proofs/Binary/CkptDump/RunPlaced.lean --probe <probe_in.json> <elf-path> <probe_out.json>"
    IO.Process.exit 1

end Symbolic.BugInjection.Disproofs.Impl.CkptDump.RunPlaced

def main (args : List String) : IO Unit :=
  Symbolic.BugInjection.Disproofs.Impl.CkptDump.RunPlaced.runMain args
