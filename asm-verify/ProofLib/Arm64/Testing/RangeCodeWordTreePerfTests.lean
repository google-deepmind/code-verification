/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.Core.ObjUnit
import ProofLib.Arm64.SymExec.Stepper
meta import Lean
meta import ProofLib.Arm64.SymExec.Stepper

/-!
# Regression & Perf Tests: `CodeWordTree` Lookup for Full & Presliced `CodeAtomRangeLoaded`

Covers:
1. Direct unit tests for `CodeWordTree.codeWordAtRange_of_lookup`,
   `CodeWordTree.codeWordAtRange_of_chunkLookup`, `CodeWordTree.codeWordAtRange_of_chunkLookup_of_len`,
   `CodeWordTree.codeWordAtRange_of_slicedLookup`, `CodeWordTree.codeWordAtRange_of_slicedChunkLookup`,
   and `CodeAtomRangeLoaded.sliceSubRange` (from both full and already-presliced ranges).
2. `sym_step` / `sym_steps` / `sym_branch` / `sym_ret` / intra-atom `BL` on `CodeAtomRangeLoaded`
   covering:
   - pre-derived whole-atom `CodeWordTree` (`codeWordAtRange_of_lookup`),
   - on-demand 256-word chunked fallback on un-derived full atoms (`codeWordAtRange_of_chunkLookup`
     and `codeWordAtRange_of_chunkLookup_of_len`),
   - on-demand whole-atom and 256-word chunked trees on presliced sub-atoms with parent-offset
     relocations (`codeWordAtRange_of_slicedLookup` and `codeWordAtRange_of_slicedChunkLookup`),
   - clean fallback to `codeAtomRangeLoaded_word_noReloc` on tiny (`< 8`-word) presliced sub-atoms.
3. Elaboration + kernel type-checking performance benchmark on 512-instruction un-derived full and
   704-instruction presliced `CodeAtomRangeLoaded` subranges.
-/

set_option autoImplicit false

namespace AtomSep.Testing.RangeCodeWordTreePerf

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Fixtures -/

/-- Helper encoding a list of 32-bit AArch64 words to little-endian bytes. -/
private def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-- 64-byte (16-word) chunk of `ADD X0, X0, #1` (`0x91000400#32`, little-endian). -/
private def addX0OneBytes64 : List (BitVec 8) :=
  [ 0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8,
    0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8,
    0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8,
    0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8,
    0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8,
    0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8,
    0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8,
    0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8 ]

/-- Strictly right-associated 64-byte chunk concatenation (`n * 64` bytes). -/
private def repAddX0One64 : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => addX0OneBytes64 ++ repAddX0One64 n

/-- 512-instruction (`2048`-byte) `CodeAtom` WITH a pre-derived `CodeWordTree` and an earlier
    `.call26` relocation at `0x100`. -/
private def rangeBigWithTreeAtom : CodeAtom :=
  { id := { unit := "range_wtree_perf.o", idx := 0 }
    debugName := "range_big_with_tree"
    align := 4
    bytes := repAddX0One64 32
    relocs := [{ offset := 0x100, kind := .call26, target := .sym "helper" false, addend := 0 }] }

private #derive_code_word_tree rangeBigWithTreeAtom

/-- Identical 512-instruction (`2048`-byte) `CodeAtom` WITHOUT a pre-derived `CodeWordTree`,
    exercising the on-demand 256-word chunked range lookup. -/
private def rangeBigNoTreeAtom : CodeAtom :=
  { id := { unit := "range_wtree_perf.o", idx := 1 }
    debugName := "range_big_no_tree"
    align := 4
    bytes := repAddX0One64 32
    relocs := [{ offset := 0x100, kind := .call26, target := .sym "helper" false, addend := 0 }] }

/-- Atom with a derived `CodeWordTree` containing a branch, intra-atom `BL`, and return inside
    `[0x40, 0x70)` after a 16-word prefix. -/
private def rangeBranchAtom : CodeAtom :=
  { id := { unit := "range_wtree_perf.o", idx := 2 }
    debugName := "range_branch"
    align := 4
    bytes := addX0OneBytes64 ++ wordsToBytes [
      0xb4000040#32, -- 0x40: cbz x0, +8 (-> 0x48)
      0x91000400#32, -- 0x44: add x0, x0, #1
      0x91000800#32, -- 0x48: add x0, x0, #2
      0xd65f03c0#32, -- 0x4c: ret
      0xd10043ff#32, -- 0x50: sub sp, sp, #16
      0xf90003fe#32, -- 0x54: str x30, [sp]
      0x94000004#32, -- 0x58: bl +16 (-> 0x68)
      0xf94003fe#32, -- 0x5c: ldr x30, [sp]
      0x910043ff#32, -- 0x60: add sp, sp, #16
      0xd65f03c0#32, -- 0x64: ret
      0x91001c00#32, -- 0x68: add x0, x0, #7
      0xd65f03c0#32  -- 0x6c: ret
    ]
    relocs := [] }

private #derive_code_word_tree rangeBranchAtom

/-- Tiny 4-word (`16`-byte) presliced sub-atom representing `[0x20, 0x30)` (`< 8` words),
    exercising clean fallback to `codeAtomRangeLoaded_word_noReloc`. -/
private def rangePreslicedSubAtom : CodeAtom :=
  { id := { unit := "range_wtree_perf.o", idx := 3 }
    debugName := "range_presliced_sub"
    align := 4
    bytes := wordsToBytes [
      0x91000400#32, -- range offset 0x20 (sub byte 0x00): add x0, x0, #1
      0x91000800#32, -- range offset 0x24 (sub byte 0x04): add x0, x0, #2
      0x91000c00#32, -- range offset 0x28 (sub byte 0x08): add x0, x0, #3
      0xd65f03c0#32  -- range offset 0x2c (sub byte 0x0c): ret
    ]
    relocs := [] }

private #derive_code_word_tree rangePreslicedSubAtom

/-- Medium 20-word (`80`-byte) presliced sub-atom representing `[0x400, 0x450)` with a
    parent-offset `.call26` relocation at `0x404` and a `cbz` branch + `ret` at `[0x440, 0x450)`,
    exercising whole-atom `ValidSliced` + `codeWordAtRange_of_slicedLookup`. -/
private def rangeMedPreslicedAtom : CodeAtom :=
  { id := { unit := "range_wtree_perf.o", idx := 4 }
    debugName := "range_med_presliced"
    align := 4
    bytes := addX0OneBytes64 ++ wordsToBytes [
      0xb4000040#32, -- 0x440: cbz x0, +8 (-> 0x448)
      0x91000400#32, -- 0x444: add x0, x0, #1
      0x91000800#32, -- 0x448: add x0, x0, #2
      0xd65f03c0#32  -- 0x44c: ret
    ]
    relocs := [{ offset := 0x404, kind := .call26, target := .sym "helper" false, addend := 0 }] }

/-- Large 704-instruction (`2816`-byte) presliced sub-atom representing `[0x15f8, 0x20f8)` with
    parent-offset `.call26` relocations in chunks 0 and 1, exercising on-demand 256-word
    `ValidSlicedChunk` + `codeWordAtRange_of_slicedChunkLookup`. -/
private def rangeBigPreslicedAtom : CodeAtom :=
  { id := { unit := "range_wtree_perf.o", idx := 5 }
    debugName := "range_big_presliced"
    align := 4
    bytes := repAddX0One64 44
    relocs := [
      { offset := 0x1600, kind := .call26, target := .sym "helper1" false, addend := 0 },
      { offset := 0x1a00, kind := .call26, target := .sym "helper2" false, addend := 0 }
    ] }

/-- Presliced 16-word child sub-atom of `rangeBigWithTreeAtom` for `[0x140, 0x180)` (no relocs). -/
private def rangeChildOfFullAtom : CodeAtom :=
  { id := { unit := "range_wtree_perf.o", idx := 0 }
    debugName := "range_child_of_full"
    align := 4
    bytes := addX0OneBytes64
    relocs := [] }

/-- Presliced 4-word child sub-atom of `rangeMedPreslicedAtom` for `[0x440, 0x450)`. -/
private def rangeChildOfPreslicedAtom : CodeAtom :=
  { id := { unit := "range_wtree_perf.o", idx := 4 }
    debugName := "range_child_of_presliced"
    align := 4
    bytes := wordsToBytes [
      0xb4000040#32,
      0x91000400#32,
      0x91000800#32,
      0xd65f03c0#32
    ]
    relocs := [] }

/-! ## 2. Direct Unit Tests for Range Lookup & `sliceSubRange` Theorems -/

theorem test_codeWordAtRange_of_lookup_unit (pl : LinkPlacement) :
    CodeAtomRangeLoaded rangeBigWithTreeAtom pl 0x780 0x800 ⊢
      CodeWordAt rangeBigWithTreeAtom.id pl 0x7bc 0x91000400#32 :=
  CodeWordTree.codeWordAtRange_of_lookup rangeBigWithTreeAtom_wtree_ok

private def tailChunk4 : CodeWordTree :=
  .branch 2
    (.branch 1 (.leaf (some 0x91000400#32)) (.leaf (some 0x91000400#32)))
    (.branch 1 (.leaf (some 0x91000400#32)) (.leaf (some 0x91000400#32)))

private theorem tailChunk4_ok :
    tailChunk4.ValidChunk rangeBigNoTreeAtom 480 4 = true := rfl

theorem test_codeWordAtRange_of_chunkLookup_nonzero_start (pl : LinkPlacement) :
    CodeAtomRangeLoaded rangeBigNoTreeAtom pl 0x780 0x800 ⊢
      CodeWordAt rangeBigNoTreeAtom.id pl 0x788 0x91000400#32 :=
  CodeWordTree.codeWordAtRange_of_chunkLookup tailChunk4_ok (localIdx := 2)

theorem test_codeWordAtRange_of_chunkLookup_zero_start (pl : LinkPlacement) :
    CodeAtomRangeLoaded rangeBigNoTreeAtom pl 0x0 0x800 ⊢
      CodeWordAt rangeBigNoTreeAtom.id pl 0x78c 0x91000400#32 :=
  CodeWordTree.codeWordAtRange_of_chunkLookup tailChunk4_ok (localIdx := 3)

private theorem earlyChunk4_ok :
    tailChunk4.ValidChunk rangeBigNoTreeAtom 68 4 = true := rfl

theorem test_codeWordAtRange_of_chunkLookup_of_len_unit (pl : LinkPlacement) :
    CodeAtomRangeLoaded rangeBigNoTreeAtom pl 0x110 0x700 ⊢
      CodeWordAt rangeBigNoTreeAtom.id pl 0x118 0x91000400#32 :=
  CodeWordTree.codeWordAtRange_of_chunkLookup_of_len earlyChunk4_ok
    (hfull_len := by decide +kernel) (localIdx := 2)

private def preslicedRelocTree4 : CodeWordTree :=
  .branch 2
    (.branch 1 (.leaf (some 0x91000400#32)) (.relocLeaf 0x91000400#32))
    (.branch 1 (.leaf (some 0x91000400#32)) (.leaf (some 0x91000400#32)))

private def tinyPreslicedWithReloc : CodeAtom :=
  { id := { unit := "range_wtree_perf.o", idx := 6 }
    debugName := "tiny_presliced_reloc"
    align := 4
    bytes := wordsToBytes [0x91000400#32, 0x91000400#32, 0x91000400#32, 0x91000400#32]
    relocs := [{ offset := 0x204, kind := .call26, target := .sym "helper" false, addend := 0 }] }

private theorem preslicedRelocTree4_ok :
    preslicedRelocTree4.ValidSliced tinyPreslicedWithReloc 0x200 4 = true := rfl

theorem test_codeWordAtRange_of_slicedLookup_unit (pl : LinkPlacement) :
    CodeAtomRangeLoaded tinyPreslicedWithReloc pl 0x200 0x210 ⊢
      CodeWordAt tinyPreslicedWithReloc.id pl 0x208 0x91000400#32 :=
  CodeWordTree.codeWordAtRange_of_slicedLookup preslicedRelocTree4_ok (localIdx := 2)

private theorem slicedChunk4_ok :
    tailChunk4.ValidSlicedChunk rangeBigPreslicedAtom 0x15f8 0x20f8 672 4 = true := rfl

theorem test_codeWordAtRange_of_slicedChunkLookup_unit (pl : LinkPlacement) :
    CodeAtomRangeLoaded rangeBigPreslicedAtom pl 0x15f8 0x20f8 ⊢
      CodeWordAt rangeBigPreslicedAtom.id pl 0x2080 0x91000400#32 :=
  CodeWordTree.codeWordAtRange_of_slicedChunkLookup slicedChunk4_ok (localIdx := 2)

theorem test_sliceSubRange_from_full (pl : LinkPlacement) :
    CodeAtomRangeLoaded rangeBigWithTreeAtom pl 0x100 0x200 ⊢
      CodeAtomRangeLoaded rangeChildOfFullAtom pl 0x140 0x180 :=
  CodeAtomRangeLoaded.sliceSubRange

theorem test_sliceSubRange_from_presliced (pl : LinkPlacement) :
    CodeAtomRangeLoaded rangeMedPreslicedAtom pl 0x400 0x450 ⊢
      CodeAtomRangeLoaded rangeChildOfPreslicedAtom pl 0x440 0x450 :=
  CodeAtomRangeLoaded.sliceSubRange

/-! ## 3. `sym_step` / `sym_steps` / `sym_branch` / Fallback Tests & Proof-Term Inspection -/

theorem test_range_with_tree_step (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr rangeBigWithTreeAtom.id + 0x780#64)
      (CodeAtomRangeLoaded rangeBigWithTreeAtom pl 0x780 0x800 ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr rangeBigWithTreeAtom.id + 0x784#64⌝ ∗
        (CodeAtomRangeLoaded rangeBigWithTreeAtom pl 0x780 0x800 ∗
          regsOwn { rb with x0 := rb.x0 + 1#64 } ∗ R)) := by
  sym_step
  exact Reaches.refl _ _ _

theorem test_range_with_tree_steps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr rangeBigWithTreeAtom.id + 0x780#64)
      (CodeAtomRangeLoaded rangeBigWithTreeAtom pl 0x780 0x800 ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr rangeBigWithTreeAtom.id + 0x7c0#64⌝ ∗
        (CodeAtomRangeLoaded rangeBigWithTreeAtom pl 0x780 0x800 ∗
          regsOwn { rb with x0 := rb.x0 + 16#64 } ∗ R)) := by
  sym_steps to 0x7c0
  exact Reaches.refl _ _ _

theorem test_range_without_tree_steps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr rangeBigNoTreeAtom.id + 0x780#64)
      (CodeAtomRangeLoaded rangeBigNoTreeAtom pl 0x780 0x800 ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr rangeBigNoTreeAtom.id + 0x7c0#64⌝ ∗
        (CodeAtomRangeLoaded rangeBigNoTreeAtom pl 0x780 0x800 ∗
          regsOwn { rb with x0 := rb.x0 + 16#64 } ∗ R)) := by
  sym_steps to 0x7c0
  exact Reaches.refl _ _ _

theorem test_range_without_tree_long_span_steps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr rangeBigNoTreeAtom.id + 0x110#64)
      (CodeAtomRangeLoaded rangeBigNoTreeAtom pl 0x110 0x700 ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr rangeBigNoTreeAtom.id + 0x130#64⌝ ∗
        (CodeAtomRangeLoaded rangeBigNoTreeAtom pl 0x110 0x700 ∗
          regsOwn { rb with x0 := rb.x0 + 8#64 } ∗ R)) := by
  sym_steps to 0x130
  exact Reaches.refl _ _ _

theorem test_range_with_tree_branch (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr rangeBranchAtom.id + 0x40#64)
      (CodeAtomRangeLoaded rangeBranchAtom pl 0x40 0x50 ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        (CodeAtomRangeLoaded rangeBranchAtom pl 0x40 0x50 ∗
          regsOwn { rb with x0 := if rb.x0 == 0#64 then rb.x0 + 2#64 else rb.x0 + 3#64 } ∗ R)) := by
  sym_branch hbr
  · sym_steps 2
    simp only [hbr, ↓reduceIte]
    exact Reaches.refl _ _ _
  · sym_steps 3
    simp only [hbr, Bool.false_eq_true, ↓reduceIte]
    exact Reaches.refl _ _ _

private def rangeAdd7Spec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0 + 7#64⌝

private theorem rangeAdd7_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr rangeBranchAtom.id + 0x68#64)
      (CodeAtomRangeLoaded rangeBranchAtom pl 0x40 0x70) rangeAdd7Spec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only [rangeAdd7Spec]
  sym_steps
  sym_ret

theorem test_range_with_tree_intra_bl (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr rangeBranchAtom.id + 0x50#64)
      (CodeAtomRangeLoaded rangeBranchAtom pl 0x40 0x70)
      { stackNeed := 16
        pre := fun _ => emp
        post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0 + 7#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_stack_alloc 16
  sym_steps to 0x58
  sym_call (rangeAdd7_ok onExit pl)
  sym_steps
  sym_stack_free
  sym_ret

theorem test_range_med_presliced_steps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr rangeMedPreslicedAtom.id + 0x408#64)
      (CodeAtomRangeLoaded rangeMedPreslicedAtom pl 0x400 0x450 ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr rangeMedPreslicedAtom.id + 0x428#64⌝ ∗
        (CodeAtomRangeLoaded rangeMedPreslicedAtom pl 0x400 0x450 ∗
          regsOwn { rb with x0 := rb.x0 + 8#64 } ∗ R)) := by
  sym_steps to 0x428
  exact Reaches.refl _ _ _

theorem test_range_med_presliced_branch (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr rangeMedPreslicedAtom.id + 0x440#64)
      (CodeAtomRangeLoaded rangeMedPreslicedAtom pl 0x400 0x450 ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        (CodeAtomRangeLoaded rangeMedPreslicedAtom pl 0x400 0x450 ∗
          regsOwn { rb with x0 := if rb.x0 == 0#64 then rb.x0 + 2#64 else rb.x0 + 3#64 } ∗ R)) := by
  sym_branch hbr
  · sym_steps 2
    simp only [hbr, ↓reduceIte]
    exact Reaches.refl _ _ _
  · sym_steps 3
    simp only [hbr, Bool.false_eq_true, ↓reduceIte]
    exact Reaches.refl _ _ _

theorem test_range_big_presliced_steps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr rangeBigPreslicedAtom.id + 0x2078#64)
      (CodeAtomRangeLoaded rangeBigPreslicedAtom pl 0x15f8 0x20f8 ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr rangeBigPreslicedAtom.id + 0x20f8#64⌝ ∗
        (CodeAtomRangeLoaded rangeBigPreslicedAtom pl 0x15f8 0x20f8 ∗
          regsOwn { rb with x0 := rb.x0 + 32#64 } ∗ R)) := by
  sym_steps to 0x20f8
  exact Reaches.refl _ _ _

theorem test_range_presliced_fallback (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr rangePreslicedSubAtom.id + 0x20#64)
      (CodeAtomRangeLoaded rangePreslicedSubAtom pl 0x20 0x30 ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr rangePreslicedSubAtom.id + 0x2c#64⌝ ∗
        (CodeAtomRangeLoaded rangePreslicedSubAtom pl 0x20 0x30 ∗
          regsOwn { rb with x0 := rb.x0 + 6#64 } ∗ R)) := by
  sym_steps to 0x2c
  exact Reaches.refl _ _ _

-- Proof-term inspection: verify every `CodeWordTree` range path vs. tiny-atom fallback.
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env := (← getEnv).setExporting false
  let assertUsesOnly (thmNm expectedConst : Name) (okNm? : Option Name := none) : CommandElabM Unit := do
    let some (.thmInfo info) := env.find? thmNm
      | throwError "expected theorem `{thmNm}` in environment"
    let consts := info.value.getUsedConstants
    unless consts.contains expectedConst do
      throwError "theorem `{thmNm}` did not use `{expectedConst}`"
    if let some okNm := okNm? then
      unless consts.contains okNm do
        throwError "theorem `{thmNm}` did not reuse `{okNm}`"
    if consts.contains ``codeAtomRangeLoaded_word_noReloc then
      throwError "theorem `{thmNm}` unexpectedly fell back to `codeAtomRangeLoaded_word_noReloc`"
    if consts.contains ``CodeAtomFor.wordAtRange then
      throwError "theorem `{thmNm}` unexpectedly referenced `CodeAtomFor.wordAtRange`"
  assertUsesOnly ``test_range_with_tree_step ``CodeWordTree.codeWordAtRange_of_lookup (some ``rangeBigWithTreeAtom_wtree_ok)
  assertUsesOnly ``test_range_with_tree_steps ``CodeWordTree.codeWordAtRange_of_lookup (some ``rangeBigWithTreeAtom_wtree_ok)
  assertUsesOnly ``test_range_with_tree_branch ``CodeWordTree.codeWordAtRange_of_lookup (some ``rangeBranchAtom_wtree_ok)
  assertUsesOnly ``test_range_with_tree_intra_bl ``CodeWordTree.codeWordAtRange_of_lookup (some ``rangeBranchAtom_wtree_ok)
  assertUsesOnly ``test_range_without_tree_steps ``CodeWordTree.codeWordAtRange_of_chunkLookup
  assertUsesOnly ``test_range_without_tree_long_span_steps ``CodeWordTree.codeWordAtRange_of_chunkLookup_of_len
  assertUsesOnly ``test_range_med_presliced_steps ``CodeWordTree.codeWordAtRange_of_slicedLookup
  assertUsesOnly ``test_range_med_presliced_branch ``CodeWordTree.codeWordAtRange_of_slicedLookup
  assertUsesOnly ``test_range_big_presliced_steps ``CodeWordTree.codeWordAtRange_of_slicedChunkLookup
  let some (.thmInfo fbInfo) := env.find? ``test_range_presliced_fallback
    | throwError "expected theorem `test_range_presliced_fallback` in environment"
  let fbConsts := fbInfo.value.getUsedConstants
  unless fbConsts.contains ``codeAtomRangeLoaded_word_noReloc do
    throwError "tiny presliced fallback theorem did not use `codeAtomRangeLoaded_word_noReloc`"
  if fbConsts.contains ``CodeWordTree.codeWordAtRange_of_lookup ||
     fbConsts.contains ``CodeWordTree.codeWordAtRange_of_slicedLookup ||
     fbConsts.contains ``CodeWordTree.codeWordAtRange_of_slicedChunkLookup then
    throwError "tiny presliced fallback theorem unexpectedly used a CodeWordTree lookup"

/-! ## 4. Elaboration & Kernel Type-Checking Benchmarks -/

private def benchRangeGoalSpan (atom : CodeAtom)
    (rangeStart rangeEnd startOff targetOff nSteps : Nat) : Prop :=
  ∀ (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb : MachineRegs) (R : SepProp),
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 startOff)
      (CodeAtomRangeLoaded atom pl rangeStart rangeEnd ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 targetOff⌝ ∗
        (CodeAtomRangeLoaded atom pl rangeStart rangeEnd ∗
          regsOwn { rb with x0 := rb.x0 + BitVec.ofNat 64 nSteps } ∗ R))

open Lean Meta Elab Command in
private meta def benchRangeStepsSpan (label : String) (atomNm : Name)
    (rangeStart rangeEnd startOff targetOff nSteps : Nat) :
    CommandElabM (Nat × Nat) := do
  liftTermElabM do
    let env0 ← getEnv
    let goalTy ← whnf (mkAppN (mkConst ``benchRangeGoalSpan)
      #[mkConst atomNm, mkNatLit rangeStart, mkNatLit rangeEnd,
        mkNatLit startOff, mkNatLit targetOff, mkNatLit nSteps])
    let t0 ← IO.monoNanosNow
    let mvar ← mkFreshExprMVar goalTy
    let (_, g0) ← mvar.mvarId!.introN 4
    let g1 ← SymExecImpl.symStepsCore g0 nSteps
    g1.withContext do
      let gTy := (← instantiateMVars (← g1.getType)).cleanupAnnotations
      let reflPrf := mkApp3 (mkConst ``Reaches.refl) (gTy.getArg! 0) (gTy.getArg! 1) (gTy.getArg! 2)
      g1.assign reflPrf
    let proofVal ← instantiateMVars mvar
    let t1 ← IO.monoNanosNow
    let declNm := mkPrivateName env0 ((← getCurrNamespace) ++ Name.mkSimple s!"_bench_{label}")
    let decl := Declaration.thmDecl { name := declNm, levelParams := [], type := goalTy, value := proofVal }
    let envCur ← getEnv
    match envCur.toKernelEnv.addDecl (← getOptions) decl with
    | Except.ok _ => Pure.pure ()
    | Except.error ex => throwError "kernel check failed for `{label}`: {ex.toMessageData (← getOptions)}"
    let t2 ← IO.monoNanosNow
    return ((t1 - t0) / 1000, (t2 - t1) / 1000)

open Lean Elab Command in
#eval show CommandElabM Unit from do
  -- 32 steps near the tail of:
  -- 1. 512-instruction full atom WITH pre-derived tree (`codeWordAtRange_of_lookup`),
  -- 2. 512-instruction full atom WITHOUT pre-derived tree (on-demand `codeWordAtRange_of_chunkLookup`),
  -- 3. 704-instruction presliced sub-atom (on-demand `codeWordAtRange_of_slicedChunkLookup`).
  let (elabTreeUs, kernTreeUs) ←
    benchRangeStepsSpan "with_tree" ``rangeBigWithTreeAtom 0x780 0x800 0x780 0x800 32
  let (elabNoTreeUs, kernNoTreeUs) ←
    benchRangeStepsSpan "full_chunked" ``rangeBigNoTreeAtom 0x780 0x800 0x780 0x800 32
  let (elabPreslUs, kernPreslUs) ←
    benchRangeStepsSpan "presliced_chunked" ``rangeBigPreslicedAtom 0x15f8 0x20f8 0x2078 0x20f8 32
  -- All three paths must stay well below 1.5s elab and 0.5s kernel check (vs. >16s elab / >11s kernel
  -- on the linear `wordAtRange` fallback).
  unless elabTreeUs < 1500000 && kernTreeUs < 500000 do
    throwError "pre-derived range tree regression: elab={elabTreeUs}us, kernel={kernTreeUs}us"
  unless elabNoTreeUs < 1500000 && kernNoTreeUs < 500000 do
    throwError "on-demand chunked full range regression: elab={elabNoTreeUs}us, kernel={kernNoTreeUs}us"
  unless elabPreslUs < 1500000 && kernPreslUs < 500000 do
    throwError "on-demand chunked presliced range regression: elab={elabPreslUs}us, kernel={kernPreslUs}us"

end AtomSep.Testing.RangeCodeWordTreePerf
