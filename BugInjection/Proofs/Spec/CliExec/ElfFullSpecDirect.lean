/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Framework.DirectElfCompat
public import BugInjection.Proofs.Spec.CliExec.CompHooks0
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMemLine
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public import BugInjection.Proofs.Spec.CliExec.PrebuildPlaced
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlaced

/-!
# Direct-ELF Validation and Extractors (`Program.pureMem`)

Bridges `ElfFullValidElf` and direct-ELF depth-4 `BinTree` validation helpers to `ElfFullSpecPlaced`
under hook-free `Program.pureMem` execution.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect

open Arm64 Arm64.Process
open CryptoVerification.SignalSession (CliElfAddrs CliHooks)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0 (compHooks0)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (BinTree Line64)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (PrebuiltElfPlaced checkElfPrebuildOkPlaced
  mapRegionsWithLen)
open Symbolic.BugInjection.Proofs.CliExec.PrebuildPlaced (prebuildElfPlaced)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlaced (ElfFullValidPlaced
  checkElfBaseLinesPlacedDepth4 elfFullValidPlaced_of_depth4 elfFullValidPlaced_of_parts
  extractElfBaseLinesPlaced extractElfRawLinesPlaced extractElfScalarsAndOkPlaced)

set_option linter.dupNamespace false in
export Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (
  ElfFullSpecPlaced headerElfOfFullPlaced addrsOfFullPlaced prebuiltOfFullPlaced
  MkCkpt ckptInit initFastStateFromBasePlacedProcess_congr
  treeL treeR isFullDepth3 treeSub3 mkDepth3 eq_mkDepth3
  isFullDepth4 treeSub4 mkDepth4 eq_mkDepth4
  runElfChunkPlacedLHS runElfChunkPlacedRHS
  checkElfFinalChunkPlacedExited0 checkElfFinalChunkPlacedExited checkElfFinalChunkPlacedAborted
  ElfCkptReachablePlaced
)
export Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (initFastStateFromBasePlaced_congr)

/-- Direct-ELF execution (`cliProgElf _ = Program.pureMem`) has zero extern interception stubs. -/
def stubsOfCliElfAddrs (_addrs : CliElfAddrs) : List (String × Nat) :=
  []

/-- Trivially satisfied hook-alignment check for zero-hook direct-ELF execution. -/
def checkHooksAlignedElf (_addrs : CliElfAddrs) : Bool :=
  true

/-- Validate `elf` (`WellFormed` and non-wrapping `brkStart ≤ 2 ^ 48`) for plain direct-ELF runs. -/
def checkElfPrebuildOkDirect (elf : ElfImage) (regsWithLen : List (Snapshot.Region × Nat)) : Bool :=
  checkElfPrebuildOkPlaced elf regsWithLen

/-- Build an unpatched `PrebuiltElfPlaced` bundle from `elf` under hook-free `Program.pureMem`. -/
def prebuildElfDirect (_W : CliHooks) (elf : ElfImage)
    (_stubs : List (String × Nat)) : Option PrebuiltElfPlaced :=
  prebuildElfPlaced elf {} .empty

abbrev prebuildElfDirect0 : ElfImage → List (String × Nat) → Option PrebuiltElfPlaced :=
  prebuildElfDirect compHooks0

def extractElfRawLinesElf (elf : ElfImage) : BinTree Line64 :=
  extractElfRawLinesPlaced elf

def extractImageHooksElf (_addrs : CliElfAddrs) : BinTree String :=
  .empty

/-- Extract and validate the 4 header scalars of `elf` when `elf.phent == 56` and
`checkElfPrebuildOkPlaced` hold. -/
def extractElfScalarsAndOkElf (_addrs : CliElfAddrs) (elf : ElfImage) :
    Option (BitVec 64 × BitVec 64 × Nat × BitVec 64) :=
  extractElfScalarsAndOkPlaced elf

def extractElfBaseLinesElf (_addrs : CliElfAddrs) (elf : ElfImage) : BinTree Line64 :=
  extractElfBaseLinesPlaced elf

/-- Check that `extractElfBaseLinesElf addrs elf` has a full depth-4 `BinTree` spine. -/
def checkElfBaseLinesElfDepth4 (_addrs : CliElfAddrs) (elf : ElfImage) : Bool :=
  checkElfBaseLinesPlacedDepth4 elf

/-- Validity invariant tying an image-free `fs : ElfFullSpecPlaced` directly to `(addrs, elf)`. -/
abbrev ElfFullValidElf (_addrs : CliElfAddrs) (elf : ElfImage)
    (fs : ElfFullSpecPlaced) : Prop :=
  ElfFullValidPlaced elf fs

theorem elfFullValidElf_of_parts
    {addrs : CliElfAddrs} {elf : ElfImage} {fs : ElfFullSpecPlaced}
    (hsc : extractElfScalarsAndOkElf addrs elf = some (
      fs.entry, fs.phdrVaddr, fs.phnum, fs.brkStart))
    (_haddrs : addrsOfFullPlaced fs = {})
    (_hhk : extractImageHooksElf addrs = fs.hooks)
    (hd4_fs : isFullDepth4 fs.baseLines = true)
    (hbl : extractElfBaseLinesElf addrs elf = fs.baseLines) :
    ElfFullValidElf addrs elf fs :=
  elfFullValidPlaced_of_parts hsc hd4_fs hbl

theorem elfFullValidElf_of_depth4
    {addrs : CliElfAddrs} {elf : ElfImage} {fs : ElfFullSpecPlaced}
    {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BinTree Line64}
    (hsc : extractElfScalarsAndOkElf addrs elf = some (
      fs.entry, fs.phdrVaddr, fs.phnum, fs.brkStart))
    (_hhk : extractImageHooksElf addrs = fs.hooks)
    (hd4 : checkElfBaseLinesElfDepth4 addrs elf = true)
    (h0 : treeSub4 0 (extractElfBaseLinesElf addrs elf) = b0)
    (h1 : treeSub4 1 (extractElfBaseLinesElf addrs elf) = b1)
    (h2 : treeSub4 2 (extractElfBaseLinesElf addrs elf) = b2)
    (h3 : treeSub4 3 (extractElfBaseLinesElf addrs elf) = b3)
    (h4 : treeSub4 4 (extractElfBaseLinesElf addrs elf) = b4)
    (h5 : treeSub4 5 (extractElfBaseLinesElf addrs elf) = b5)
    (h6 : treeSub4 6 (extractElfBaseLinesElf addrs elf) = b6)
    (h7 : treeSub4 7 (extractElfBaseLinesElf addrs elf) = b7)
    (h8 : treeSub4 8 (extractElfBaseLinesElf addrs elf) = b8)
    (h9 : treeSub4 9 (extractElfBaseLinesElf addrs elf) = b9)
    (h10 : treeSub4 10 (extractElfBaseLinesElf addrs elf) = b10)
    (h11 : treeSub4 11 (extractElfBaseLinesElf addrs elf) = b11)
    (h12 : treeSub4 12 (extractElfBaseLinesElf addrs elf) = b12)
    (h13 : treeSub4 13 (extractElfBaseLinesElf addrs elf) = b13)
    (h14 : treeSub4 14 (extractElfBaseLinesElf addrs elf) = b14)
    (h15 : treeSub4 15 (extractElfBaseLinesElf addrs elf) = b15)
    (hbl : mkDepth4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 = fs.baseLines)
    (_haddrs : addrsOfFullPlaced fs = {} := by rfl) :
    ElfFullValidElf addrs elf fs :=
  elfFullValidPlaced_of_depth4 hsc hd4 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 hbl

end Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect
