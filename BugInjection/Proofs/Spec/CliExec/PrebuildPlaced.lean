/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.RadixMemLine
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore

/-!
# Hook-Free `Program.pureMem` ELF Prebuilder and Soundness (`PrebuildPlaced`)

Constructs a `PrebuiltElfPlaced` bundle from an `ElfImage` by validating ELF header and segment
bounds (`checkElfPrebuildOkPlaced`), loading initial segment lines (`loadRegionsLines`), and
checking depth-4 radix-tree spine fullness, together with its soundness specification
`PrebuildSpecPlaced` (`prebuildElfPlaced_sound`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.PrebuildPlaced

open Arm64 Arm64.Process
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (BinTree Line64 rawCellAt
  withForcedBinTree withForcedBinTree_eq)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemLine (loadRegionsLines
  rawCellAt_loadRegionsLines)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (MallocngCallAddrs PrebuiltElfPlaced
  checkElfPrebuildOkPlaced checkElfPrebuildOkPlaced_sound mapRegionsWithLen)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (ElfFullSpecPlaced isFullDepth3
  isFullDepth4 prebuiltOfFullPlaced)

theorem isFullDepth3_of_isFullDepth4 {α : Type} {t : BinTree α}
    (h : isFullDepth4 t = true) : isFullDepth3 t = true := by
  cases t with
  | empty | twig _ _ => nomatch h
  | branch l r =>
    simp only [isFullDepth4, Bool.and_eq_true] at h
    rcases h with ⟨hl, hr⟩
    unfold isFullDepth3 at hl hr
    split at hl
    · split at hr
      · rfl
      · nomatch hr
    · nomatch hl

/-- Variant of `prebuildElfPlaced` taking precomputed `(region, length)` pairs `regsWithLen`. -/
def prebuildElfPlacedWithLens (elf : ElfImage)
    (regsWithLen : List (Snapshot.Region × Nat))
    (addrs : MallocngCallAddrs := {})
    (hooks : BinTree String := .empty) : Option PrebuiltElfPlaced :=
  if elf.phent == 56 && checkElfPrebuildOkPlaced elf regsWithLen then
    withForcedBinTree (loadRegionsLines elf.segments) fun baseLines =>
      if isFullDepth3 baseLines && isFullDepth4 baseLines then
        some {
          baseLines := baseLines
          prog := { addrs := addrs, hooks := hooks, rxLines := baseLines }
        }
      else
        none
  else
    none

/-- Build a `PrebuiltElfPlaced` bundle from `elf` under hook-free `Program.pureMem`. -/
def prebuildElfPlaced (elf : ElfImage)
    (addrs : MallocngCallAddrs := {})
    (hooks : BinTree String := .empty) : Option PrebuiltElfPlaced :=
  prebuildElfPlacedWithLens elf (mapRegionsWithLen elf.segments) addrs hooks

/-- Assemble `prebuildElfPlaced = some _` from pre-checked component equalities without
re-evaluating `elf.segments`. -/
theorem prebuildElfPlaced_eq_some_of_parts
    {elf : ElfImage} {addrs : MallocngCallAddrs} {hooks : BinTree String}
    {baseLines : BinTree Line64}
    (hphent : elf.phent = 56)
    (hpre : checkElfPrebuildOkPlaced elf (mapRegionsWithLen elf.segments) = true)
    (hd4 : isFullDepth4 baseLines = true)
    (hbl : loadRegionsLines elf.segments = baseLines) :
    prebuildElfPlaced elf addrs hooks =
      some { baseLines := baseLines,
             prog := { addrs := addrs, hooks := hooks, rxLines := baseLines } } := by
  unfold prebuildElfPlaced prebuildElfPlacedWithLens
  have hcond1 :
      (elf.phent == 56 &&
        checkElfPrebuildOkPlaced elf (mapRegionsWithLen elf.segments)) = true := by
    simp only [hphent, hpre, beq_self_eq_true, Bool.and_self]
  rw [hcond1]
  simp only [↓reduceIte, withForcedBinTree_eq, hbl,
    isFullDepth3_of_isFullDepth4 hd4, hd4, Bool.and_self]

/-- Semantic invariant established by `prebuildElfPlaced elf addrs hooks = some pb`. -/
structure PrebuildSpecPlaced (elf : ElfImage) (pb : PrebuiltElfPlaced) : Prop where
  wellFormed : elf.WellFormed = true
  seg_le_brk : ∀ r ∈ elf.segments, r.start.toNat + r.bytes.length ≤ elf.brkStart.toNat
  brk_le     : elf.brkStart.toNat ≤ 2 ^ 48
  cells      : ∀ a : BitVec 64, rawCellAt pb.baseLines a.toNat = Snapshot.loadCellAt elf.segments a
  rxLines_eq : pb.prog.rxLines = pb.baseLines

private theorem segments_all_noWrap_of_le_brk {elf : ElfImage}
    (hseg_brk : ∀ r ∈ elf.segments, r.start.toNat + r.bytes.length ≤ elf.brkStart.toNat)
    (hbrk_le : elf.brkStart.toNat ≤ 2 ^ 48) :
    elf.segments.all (fun r => decide (r.start.toNat + r.bytes.length ≤ 2 ^ 64)) = true := by
  rw [List.all_eq_true]
  intro r hr
  rw [decide_eq_true_eq]
  have h1 := hseg_brk r hr
  omega

/-- Soundness of `prebuildElfPlaced`: the boolean header, segment, and spine checks imply
`PrebuildSpecPlaced`. -/
theorem prebuildElfPlaced_sound
    {elf : ElfImage} {addrs : MallocngCallAddrs} {hooks : BinTree String} {pb : PrebuiltElfPlaced}
    (hpb : prebuildElfPlaced elf addrs hooks = some pb) :
    PrebuildSpecPlaced elf pb := by
  unfold prebuildElfPlaced prebuildElfPlacedWithLens at hpb
  split at hpb
  · rename_i hcond0
    simp only [Bool.and_eq_true, beq_iff_eq, withForcedBinTree_eq] at hcond0 hpb
    rcases hcond0 with ⟨_, hok⟩
    split at hpb
    · injection hpb with hpb
      subst hpb
      obtain ⟨hwf, hseg_brk, hbrk_48⟩ := checkElfPrebuildOkPlaced_sound hok
      have hwrap := segments_all_noWrap_of_le_brk hseg_brk hbrk_48
      exact {
        wellFormed := hwf
        seg_le_brk := hseg_brk
        brk_le     := hbrk_48
        cells      := fun a => rawCellAt_loadRegionsLines elf.segments hwrap a
        rxLines_eq := rfl
      }
    · nomatch hpb
  · nomatch hpb

end Symbolic.BugInjection.Proofs.CliExec.PrebuildPlaced
