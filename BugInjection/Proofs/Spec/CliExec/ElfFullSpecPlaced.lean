/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMemLine
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public import BugInjection.Proofs.Spec.CliExec.PrebuildPlaced

/-!
# ELF Validation and Depth-4 Extractors (`ElfFullSpecPlaced`)

Ties an image-free `fs : ElfFullSpecPlaced` to a concrete `elf : ElfImage` via `ElfFullValidPlaced`
and provides 16-way depth-4 `BinTree` validation helpers (`extractElfScalarsAndOkPlaced`,
`extractElfBaseLinesPlaced`, `checkElfBaseLinesPlacedDepth4`, `elfFullValidPlaced_of_depth4`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlaced

open Arm64 Arm64.Process
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (BinTree Line64)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemLine (loadRegionsLines)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (checkElfPrebuildOkPlaced
  mapRegionsWithLen)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (ElfFullSpecPlaced
  addrsOfFullPlaced eq_mkDepth4 isFullDepth4 mkDepth3 mkDepth4 prebuiltOfFullPlaced treeSub4)
open Symbolic.BugInjection.Proofs.CliExec.PrebuildPlaced (prebuildElfPlaced
  prebuildElfPlaced_eq_some_of_parts)

export Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (treeSub4 mkDepth3 mkDepth4)

def extractElfRawLinesPlaced (elf : ElfImage) : BinTree Line64 :=
  loadRegionsLines elf.segments

def extractElfBaseLinesPlaced (elf : ElfImage) : BinTree Line64 :=
  extractElfRawLinesPlaced elf

def checkElfBaseLinesPlacedDepth4 (elf : ElfImage) : Bool :=
  isFullDepth4 (extractElfBaseLinesPlaced elf)

/-- Extract and validate the 4 header scalars `(entry, phdrVaddr, phnum, brkStart)` of `elf` when
`elf.phent == 56` and `checkElfPrebuildOkPlaced` hold. -/
def extractElfScalarsAndOkPlaced (elf : ElfImage) :
    Option (BitVec 64 × BitVec 64 × Nat × BitVec 64) :=
  if elf.phent == 56 && checkElfPrebuildOkPlaced elf (mapRegionsWithLen elf.segments) then
    some (elf.entry, elf.phdrVaddr, elf.phnum, elf.brkStart)
  else
    none

/-- Validity invariant tying an image-free `fs : ElfFullSpecPlaced` to `elf : ElfImage` via
`prebuildElfPlaced`. Depends on `elf` only through `(entry, phdrVaddr, phent, phnum, segments, brkStart)`. -/
structure ElfFullValidPlaced (elf : ElfImage) (fs : ElfFullSpecPlaced) : Prop where
  prebuild_eq  : prebuildElfPlaced elf (addrsOfFullPlaced fs) fs.hooks =
                   some (prebuiltOfFullPlaced fs)
  entry_eq     : elf.entry = fs.entry
  phdrVaddr_eq : elf.phdrVaddr = fs.phdrVaddr
  phent_eq     : elf.phent = 56
  phnum_eq     : elf.phnum = fs.phnum
  brkStart_eq  : elf.brkStart = fs.brkStart

/-- `ElfFullValidPlaced` is invariant under replacing `elf.symbols` (such as via
`ElfImage.exists_parse_of_fastCheck`). -/
theorem ElfFullValidPlaced.withSymbols {elf : ElfImage} {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidPlaced elf fs) (syms : List (String × BitVec 64)) :
    ElfFullValidPlaced { elf with symbols := syms } fs := by
  rcases elf with ⟨entry, phdr, phent, phnum, segs, brk, _⟩
  exact {
    prebuild_eq  := hv.prebuild_eq
    entry_eq     := hv.entry_eq
    phdrVaddr_eq := hv.phdrVaddr_eq
    phent_eq     := hv.phent_eq
    phnum_eq     := hv.phnum_eq
    brkStart_eq  := hv.brkStart_eq
  }

/-- Assemble `ElfFullValidPlaced elf fs` from `extractElfScalarsAndOkPlaced`,
`isFullDepth4 fs.baseLines = true`, and `extractElfBaseLinesPlaced elf = fs.baseLines`. -/
theorem elfFullValidPlaced_of_parts
    {elf : ElfImage} {fs : ElfFullSpecPlaced}
    (hsc : extractElfScalarsAndOkPlaced elf =
      some (fs.entry, fs.phdrVaddr, fs.phnum, fs.brkStart))
    (hd4_fs : isFullDepth4 fs.baseLines = true)
    (hbl : extractElfBaseLinesPlaced elf = fs.baseLines) :
    ElfFullValidPlaced elf fs := by
  unfold extractElfScalarsAndOkPlaced at hsc
  split at hsc
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨hphent, hpre⟩
    injection hsc with hsc
    rcases Prod.mk.inj hsc with ⟨hentry, hsc⟩
    rcases Prod.mk.inj hsc with ⟨hphdr, hsc⟩
    rcases Prod.mk.inj hsc with ⟨hphnum, hbrk⟩
    have hpb_eq :
        prebuildElfPlaced elf (addrsOfFullPlaced fs) fs.hooks =
          some (prebuiltOfFullPlaced fs) :=
      prebuildElfPlaced_eq_some_of_parts hphent hpre hd4_fs hbl
    exact {
      prebuild_eq  := hpb_eq
      entry_eq     := hentry
      phdrVaddr_eq := hphdr
      phent_eq     := hphent
      phnum_eq     := hphnum
      brkStart_eq  := hbrk
    }
  · nomatch hsc

/-- Assemble `ElfFullValidPlaced elf fs` from `extractElfScalarsAndOkPlaced`,
`checkElfBaseLinesPlacedDepth4`, and 16 `treeSub4` subtree equalities. -/
theorem elfFullValidPlaced_of_depth4
    {elf : ElfImage} {fs : ElfFullSpecPlaced}
    {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BinTree Line64}
    (hsc : extractElfScalarsAndOkPlaced elf =
      some (fs.entry, fs.phdrVaddr, fs.phnum, fs.brkStart))
    (hd4 : checkElfBaseLinesPlacedDepth4 elf = true)
    (h0 : treeSub4 0 (extractElfBaseLinesPlaced elf) = b0)
    (h1 : treeSub4 1 (extractElfBaseLinesPlaced elf) = b1)
    (h2 : treeSub4 2 (extractElfBaseLinesPlaced elf) = b2)
    (h3 : treeSub4 3 (extractElfBaseLinesPlaced elf) = b3)
    (h4 : treeSub4 4 (extractElfBaseLinesPlaced elf) = b4)
    (h5 : treeSub4 5 (extractElfBaseLinesPlaced elf) = b5)
    (h6 : treeSub4 6 (extractElfBaseLinesPlaced elf) = b6)
    (h7 : treeSub4 7 (extractElfBaseLinesPlaced elf) = b7)
    (h8 : treeSub4 8 (extractElfBaseLinesPlaced elf) = b8)
    (h9 : treeSub4 9 (extractElfBaseLinesPlaced elf) = b9)
    (h10 : treeSub4 10 (extractElfBaseLinesPlaced elf) = b10)
    (h11 : treeSub4 11 (extractElfBaseLinesPlaced elf) = b11)
    (h12 : treeSub4 12 (extractElfBaseLinesPlaced elf) = b12)
    (h13 : treeSub4 13 (extractElfBaseLinesPlaced elf) = b13)
    (h14 : treeSub4 14 (extractElfBaseLinesPlaced elf) = b14)
    (h15 : treeSub4 15 (extractElfBaseLinesPlaced elf) = b15)
    (hbl : mkDepth4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 = fs.baseLines) :
    ElfFullValidPlaced elf fs := by
  unfold checkElfBaseLinesPlacedDepth4 at hd4
  have hbl_eq : extractElfBaseLinesPlaced elf = fs.baseLines :=
    (eq_mkDepth4 hd4 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15).trans hbl
  have hd4_fs : isFullDepth4 fs.baseLines = true :=
    hbl_eq ▸ hd4
  exact elfFullValidPlaced_of_parts hsc hd4_fs hbl_eq

example (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BinTree Line64) :
    mkDepth4 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 =
      mkDepth3
        (.branch b0 b8) (.branch b1 b9) (.branch b2 b10) (.branch b3 b11)
        (.branch b4 b12) (.branch b5 b13) (.branch b6 b14) (.branch b7 b15) :=
  rfl

end Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlaced
