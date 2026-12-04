/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public meta import Arm64
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public meta import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public import BugInjection.Proofs.Binary.CkptDump.CommonPlaced
public meta import BugInjection.Proofs.Binary.CkptDump.CommonPlaced

/-!
# Direct-ELF Checkpoint Base-Spec Dumper

Loads a mutant CLI ELF directly via `prebuildDirectFromElfPath` (0 non-panic hooks, 23 `.symtab`
addresses resolved via `scanAndResolveCliElfAddrs`), validates prebuild and depth-4 invariants,
and writes the base specification JSON (scalar symbol addresses, 18-entry panic hook tree, and 16
`treeSub4` cache-line subtrees) consumed by `scripts/bug_injection_ckpt.py`. Accepts and ignores
optional `--link-json` / `<link.json>` arguments for CLI backward compatibility.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.CkptDump.BasePlaced

open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (treeSub4)
open Symbolic.BugInjection.Disproofs.Impl.CkptDump.CommonPlaced (encodeHooks encodeLineTree
  extractOptFlag fmtBv64Lit jsonEscape jsonStrArray prebuildDirectFromElfPath)

def dumpBaseDirectJson (elfPath outPath : String) : IO Unit := do
  let (elf, _cliAddrs, pb) ← prebuildDirectFromElfPath elfPath
  let addrs := pb.prog.addrs
  let hooksChunks := encodeHooks pb.prog.hooks
  let subsChunks := (List.range 16).map fun m =>
    encodeLineTree (treeSub4 m pb.baseLines)
  let subsJson := "[" ++ String.intercalate ",\n    " (subsChunks.map jsonStrArray) ++ "]"
  let json := String.intercalate "\n" [
    "{",
    s!"  \"entry\": {jsonEscape (fmtBv64Lit elf.entry)},",
    s!"  \"phdrVaddr\": {jsonEscape (fmtBv64Lit elf.phdrVaddr)},",
    s!"  \"phnum\": {elf.phnum},",
    s!"  \"brkStart\": {jsonEscape (fmtBv64Lit elf.brkStart)},",
    "  \"tokStorageAddr\": \"0x0#64\",",
    "  \"tokOnceAddr\": \"0x0#64\",",
    s!"  \"callocAddr\": {jsonEscape (fmtBv64Lit addrs.callocAddr)},",
    s!"  \"callocSentinel\": {jsonEscape (fmtBv64Lit addrs.callocSentinel)},",
    s!"  \"mallocAddr\": {jsonEscape (fmtBv64Lit addrs.mallocAddr)},",
    s!"  \"mallocSentinel\": {jsonEscape (fmtBv64Lit addrs.mallocSentinel)},",
    s!"  \"freeAddr\": {jsonEscape (fmtBv64Lit addrs.freeAddr)},",
    s!"  \"freeSentinel\": {jsonEscape (fmtBv64Lit addrs.freeSentinel)},",
    "  \"isFullDepth3\": true,",
    "  \"isFullDepth4\": true,",
    s!"  \"hooks\": {jsonStrArray hooksChunks},",
    s!"  \"subs\": {subsJson}",
    "}\n"
  ]
  IO.FS.writeFile outPath json
  IO.println
    s!"OK CkptDump.BasePlaced (direct-ELF): {elfPath} -> {outPath} (entry={fmtBv64Lit elf.entry}, phnum={elf.phnum}, hooks_chunks={hooksChunks.length})"

def runMain (args : List String) : IO Unit := do
  let (_linkOpt, posArgs) := extractOptFlag "--link-json" args
  match posArgs with
  | [elfPath, outPath] => dumpBaseDirectJson elfPath outPath
  | [elfPath, _linkJsonPath, outPath] => dumpBaseDirectJson elfPath outPath
  | _ =>
    IO.eprintln
      "Usage: lake env lean --run BugInjection/Proofs/Binary/CkptDump/BasePlaced.lean [--link-json <link.json>] <elf-path> [<link.json>] <out-base.json>"
    IO.Process.exit 1

end Symbolic.BugInjection.Disproofs.Impl.CkptDump.BasePlaced

def main (args : List String) : IO Unit :=
  Symbolic.BugInjection.Disproofs.Impl.CkptDump.BasePlaced.runMain args
