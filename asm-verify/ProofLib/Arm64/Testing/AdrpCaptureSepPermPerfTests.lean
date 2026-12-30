/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.SymExec.InvFrame
meta import Lean
meta import ProofLib.Core.Sep.TacticsCore
meta import ProofLib.Arm64.Sep.Arm64

/-!
# Regression & Perf Tests: `CodeWordTree` Relaxable Pairs, `sym_capture_regs`, & `sep_perm` Fast-Path

Covers:
1. `O(log K)` / chunked `CodeWordTree.lookupRaw` certification of `relaxableAdrpAddAt`,
   `relaxableGotPairAt`, `relaxableTlsIePairAt`, and `*Range` variants on a `2,368`-byte /
   `116`-relocation `cons16` atom at offsets `>= 0x580`, both WITH `#derive_code_word_tree` and
   WITHOUT `#derive_code_word_tree` (on-demand 256-word `ValidChunk`), plus full-range, presliced,
   and tiny-atom fallback tests, with proof-term verification and tight heartbeat/recursion bounds.
2. Native `sym_capture_regs` tactic across `Reaches` and `Entails` goals (GPR + SIMD + `sp`,
   default `h<v>` names, explicit `with [...]` names, omitted `as [...]`, wildcards, and negative
   `#guard_msgs` tests).
3. `isKnownStrictlyLinearAtom` fast-reject in `isSepPersistentOps` and lazy persistence checking in
   `proveSepPermEntailsOps`: 20-atom linear permutations, persistent duplication (`Ctx ⊢ Ctx ∗ Ctx`,
   `ptsTo _ .discarded _`, trailing `?R` preserving persistent atoms), and negative `#guard_msgs`
   tests rejecting linear duplication.
-/

set_option autoImplicit false

namespace AtomSep.Testing.AdrpCaptureSepPermPerf

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. `CodeWordTree` Relaxable Relocation Pair Tests & Perf Benchmarks -/

/-- Prepend 64 bytes (`16 × ADD X0, X0, #1`) using `cons16` chains matching object-atom output. -/
private def prependAdd64 (rest : List (BitVec 8)) : List (BitVec 8) :=
  cons16 0x00#8 0x04#8 0x00#8 0x91#8 0x00#8 0x04#8 0x00#8 0x91#8
         0x00#8 0x04#8 0x00#8 0x91#8 0x00#8 0x04#8 0x00#8 0x91#8 <|
  cons16 0x00#8 0x04#8 0x00#8 0x91#8 0x00#8 0x04#8 0x00#8 0x91#8
         0x00#8 0x04#8 0x00#8 0x91#8 0x00#8 0x04#8 0x00#8 0x91#8 <|
  cons16 0x00#8 0x04#8 0x00#8 0x91#8 0x00#8 0x04#8 0x00#8 0x91#8
         0x00#8 0x04#8 0x00#8 0x91#8 0x00#8 0x04#8 0x00#8 0x91#8 <|
  cons16 0x00#8 0x04#8 0x00#8 0x91#8 0x00#8 0x04#8 0x00#8 0x91#8
         0x00#8 0x04#8 0x00#8 0x91#8 0x00#8 0x04#8 0x00#8 0x91#8 rest

private def repPrepend64 : Nat → List (BitVec 8) → List (BitVec 8)
  | 0, rest => rest
  | n + 1, rest => prependAdd64 (repPrepend64 n rest)

/-- 64 bytes (`8` relaxable pairs: 6 `ADRP+ADD`, 1 `ADRP+LDR :got:`, 1 `ADRP+LDR :gottprel:`). -/
private def prependPairs64 (rest : List (BitVec 8)) : List (BitVec 8) :=
  cons16 0x01#8 0x00#8 0x00#8 0x90#8 0x21#8 0x00#8 0x00#8 0x91#8
         0x02#8 0x00#8 0x00#8 0x90#8 0x42#8 0x00#8 0x00#8 0x91#8 <|
  cons16 0x03#8 0x00#8 0x00#8 0x90#8 0x63#8 0x00#8 0x00#8 0x91#8
         0x04#8 0x00#8 0x00#8 0x90#8 0x84#8 0x00#8 0x00#8 0x91#8 <|
  cons16 0x05#8 0x00#8 0x00#8 0x90#8 0xa5#8 0x00#8 0x00#8 0x91#8
         0x06#8 0x00#8 0x00#8 0x90#8 0xc6#8 0x00#8 0x00#8 0x91#8 <|
  cons16 0x07#8 0x00#8 0x00#8 0x90#8 0xe7#8 0x00#8 0x40#8 0xf9#8
         0x08#8 0x00#8 0x00#8 0x90#8 0x08#8 0x01#8 0x40#8 0xf9#8 rest

private def mkPrefixRelocs : Nat → Nat → List RelocSite
  | 0, _ => []
  | n + 1, off =>
    { offset := off, kind := .call26,
      target := .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17prefix_helper_entry_h0123456789abcdefE" false,
      addend := 0 } ::
    mkPrefixRelocs n (off + 12)

private def pairRelocsAt580 : List RelocSite :=
  [ { offset := 0x580, kind := .adrpHi21, target := .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_101_h0123456789abcdefE" false, addend := 0 }
  , { offset := 0x584, kind := .addLo12,  target := .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_101_h0123456789abcdefE" false, addend := 0 }
  , { offset := 0x588, kind := .adrpHi21, target := .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_102_h0123456789abcdefE" false, addend := 0 }
  , { offset := 0x58c, kind := .addLo12,  target := .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_102_h0123456789abcdefE" false, addend := 0 }
  , { offset := 0x590, kind := .adrpHi21, target := .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_103_h0123456789abcdefE" false, addend := 0 }
  , { offset := 0x594, kind := .addLo12,  target := .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_103_h0123456789abcdefE" false, addend := 0 }
  , { offset := 0x598, kind := .adrpHi21, target := .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_104_h0123456789abcdefE" false, addend := 0 }
  , { offset := 0x59c, kind := .addLo12,  target := .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_104_h0123456789abcdefE" false, addend := 0 }
  , { offset := 0x5a0, kind := .adrpHi21, target := .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_105_h0123456789abcdefE" false, addend := 0 }
  , { offset := 0x5a4, kind := .addLo12,  target := .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_105_h0123456789abcdefE" false, addend := 0 }
  , { offset := 0x5a8, kind := .adrpHi21, target := .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_106_h0123456789abcdefE" false, addend := 0 }
  , { offset := 0x5ac, kind := .addLo12,  target := .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_106_h0123456789abcdefE" false, addend := 0 }
  , { offset := 0x5b0, kind := .adrGotPage,    target := .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_107_h0123456789abcdefE" false, addend := 0 }
  , { offset := 0x5b4, kind := .ld64GotLo12Nc, target := .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_107_h0123456789abcdefE" false, addend := 0 }
  , { offset := 0x5b8, kind := .tlsieAdrGottprelPage21,    target := .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_108_h0123456789abcdefE" false, addend := 0 }
  , { offset := 0x5bc, kind := .tlsieLd64GottprelLo12Nc, target := .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_108_h0123456789abcdefE" false, addend := 0 } ]

private def benchRelocs : List RelocSite :=
  mkPrefixRelocs 100 0x00 ++ pairRelocsAt580

-- 37 * 64 = 2,368 bytes, 116 relocations, WITH `#derive_code_word_tree`.
private def bigPairAtomWithTree : CodeAtom :=
  { id := { unit := "bench_pair.o", idx := 0 }
    debugName := "big_pair_with_tree"
    align := 4
    bytes := repPrepend64 22 (prependPairs64 (repPrepend64 14 []))
    relocs := benchRelocs }

private #derive_code_word_tree bigPairAtomWithTree

-- Identical 2,368-byte / 116-reloc atom WITHOUT `#derive_code_word_tree` (on-demand 256-word chunks).
private def bigPairAtomNoTree : CodeAtom :=
  { id := { unit := "bench_pair.o", idx := 1 }
    debugName := "big_pair_no_tree"
    align := 4
    bytes := repPrepend64 22 (prependPairs64 (repPrepend64 14 []))
    relocs := benchRelocs }

-- Presliced 16-word (64-byte) sub-atom for `[0x580, 0x5c0)` with parent-offset relocations.
private def preslicedPairSubAtom : CodeAtom :=
  { id := { unit := "bench_pair.o", idx := 2 }
    debugName := "presliced_pair_sub"
    align := 4
    bytes := prependPairs64 []
    relocs := pairRelocsAt580 }

-- Tiny 2-word (`< 8`-word) atom exercising the clean fallback path.
private def tinyPairAtom : CodeAtom :=
  { id := { unit := "bench_pair.o", idx := 3 }
    debugName := "tiny_pair"
    align := 4
    bytes := Arm64.leBytes32 0x90000001#32 ++ Arm64.leBytes32 0x91000021#32
    relocs :=
      [ { offset := 0, kind := .adrpHi21, target := .sym "tiny_sym" false, addend := 0 }
      , { offset := 4, kind := .addLo12,  target := .sym "tiny_sym" false, addend := 0 } ] }

-- 16-word atom where `.adrpHi21` is followed by `.addLo12` with `sh = 1` (bit 22 set: `0x91400021`),
-- which is NOT relaxable (`isAddImm64Word` requires `sh = 0`) and must fall back cleanly to
-- `step_atom_single_adrp`.
private def nonRelaxableShiftedAddAtom : CodeAtom :=
  { id := { unit := "bench_pair.o", idx := 4 }
    debugName := "non_relaxable_shifted_add"
    align := 4
    bytes := Arm64.leBytes32 0x90000001#32 ++ Arm64.leBytes32 0x91400021#32 ++
      repPrepend64 1 []
    relocs :=
      [ { offset := 0, kind := .adrpHi21, target := .sym "shifted_sym" false, addend := 0 }
      , { offset := 4, kind := .addLo12,  target := .sym "shifted_sym" false, addend := 0 } ] }

set_option maxHeartbeats 200000 in
set_option maxRecDepth 1024 in
theorem bench_adrp_with_tree (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp)
    (hgot0 : pl.gotSlot (.sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_108_h0123456789abcdefE" false) = 0#64) :
    Reaches onExit (pl.atomAddr bigPairAtomWithTree.id + 0x580#64)
      (CodeAtomLoaded bigPairAtomWithTree pl ∗
       GotSlotFrozen pl (.sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_107_h0123456789abcdefE" false) ∗
       regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr bigPairAtomWithTree.id + 0x5c0#64⌝ ∗
        (CodeAtomLoaded bigPairAtomWithTree pl ∗
         GotSlotFrozen pl (.sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_107_h0123456789abcdefE" false) ∗
         regsOwn { rb with
           x1 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_101_h0123456789abcdefE"
           x2 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_102_h0123456789abcdefE"
           x3 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_103_h0123456789abcdefE"
           x4 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_104_h0123456789abcdefE"
           x5 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_105_h0123456789abcdefE"
           x6 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_106_h0123456789abcdefE"
           x7 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_107_h0123456789abcdefE"
           x8 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_108_h0123456789abcdefE" } ∗ R)) := by
  sym_steps to 0x5c0
  exact Reaches.mono_pre (by sep_perm) (Reaches.refl _ _ _)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 1024 in
theorem bench_adrp_no_tree (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp)
    (hgot0 : pl.gotSlot (.sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_108_h0123456789abcdefE" false) = 0#64) :
    Reaches onExit (pl.atomAddr bigPairAtomNoTree.id + 0x580#64)
      (CodeAtomLoaded bigPairAtomNoTree pl ∗
       GotSlotFrozen pl (.sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_107_h0123456789abcdefE" false) ∗
       regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr bigPairAtomNoTree.id + 0x5c0#64⌝ ∗
        (CodeAtomLoaded bigPairAtomNoTree pl ∗
         GotSlotFrozen pl (.sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_107_h0123456789abcdefE" false) ∗
         regsOwn { rb with
           x1 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_101_h0123456789abcdefE"
           x2 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_102_h0123456789abcdefE"
           x3 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_103_h0123456789abcdefE"
           x4 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_104_h0123456789abcdefE"
           x5 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_105_h0123456789abcdefE"
           x6 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_106_h0123456789abcdefE"
           x7 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_107_h0123456789abcdefE"
           x8 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_108_h0123456789abcdefE" } ∗ R)) := by
  sym_steps to 0x5c0
  exact Reaches.mono_pre (by sep_perm) (Reaches.refl _ _ _)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 1024 in
theorem test_range_pairs_with_tree (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp)
    (hgot0 : pl.gotSlot (.sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_108_h0123456789abcdefE" false) = 0#64) :
    Reaches onExit (pl.atomAddr bigPairAtomWithTree.id + 0x580#64)
      (CodeAtomRangeLoaded bigPairAtomWithTree pl 0x580 0x5c0 ∗
       GotSlotFrozen pl (.sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_107_h0123456789abcdefE" false) ∗
       regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr bigPairAtomWithTree.id + 0x5c0#64⌝ ∗
        (CodeAtomRangeLoaded bigPairAtomWithTree pl 0x580 0x5c0 ∗
         GotSlotFrozen pl (.sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_107_h0123456789abcdefE" false) ∗
         regsOwn { rb with
           x1 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_101_h0123456789abcdefE"
           x2 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_102_h0123456789abcdefE"
           x3 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_103_h0123456789abcdefE"
           x4 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_104_h0123456789abcdefE"
           x5 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_105_h0123456789abcdefE"
           x6 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_106_h0123456789abcdefE"
           x7 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_107_h0123456789abcdefE"
           x8 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_108_h0123456789abcdefE" } ∗ R)) := by
  sym_steps to 0x5c0
  exact Reaches.mono_pre (by sep_perm) (Reaches.refl _ _ _)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 1024 in
theorem test_range_pairs_no_tree (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp)
    (hgot0 : pl.gotSlot (.sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_108_h0123456789abcdefE" false) = 0#64) :
    Reaches onExit (pl.atomAddr bigPairAtomNoTree.id + 0x580#64)
      (CodeAtomRangeLoaded bigPairAtomNoTree pl 0x580 0x5c0 ∗
       GotSlotFrozen pl (.sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_107_h0123456789abcdefE" false) ∗
       regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr bigPairAtomNoTree.id + 0x5c0#64⌝ ∗
        (CodeAtomRangeLoaded bigPairAtomNoTree pl 0x580 0x5c0 ∗
         GotSlotFrozen pl (.sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_107_h0123456789abcdefE" false) ∗
         regsOwn { rb with
           x1 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_101_h0123456789abcdefE"
           x2 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_102_h0123456789abcdefE"
           x3 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_103_h0123456789abcdefE"
           x4 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_104_h0123456789abcdefE"
           x5 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_105_h0123456789abcdefE"
           x6 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_106_h0123456789abcdefE"
           x7 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_107_h0123456789abcdefE"
           x8 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_108_h0123456789abcdefE" } ∗ R)) := by
  sym_steps to 0x5c0
  exact Reaches.mono_pre (by sep_perm) (Reaches.refl _ _ _)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 1024 in
theorem test_presliced_range_pair (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr preslicedPairSubAtom.id + 0x580#64)
      (CodeAtomRangeLoaded preslicedPairSubAtom pl 0x580 0x5c0 ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr preslicedPairSubAtom.id + 0x588#64⌝ ∗
        (CodeAtomRangeLoaded preslicedPairSubAtom pl 0x580 0x5c0 ∗
         regsOwn { rb with
           x1 := pl.symAddr "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_101_h0123456789abcdefE" } ∗ R)) := by
  sym_steps to 0x588
  exact Reaches.mono_pre (by sep_perm) (Reaches.refl _ _ _)

theorem test_tiny_atom_pair_fallback (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr tinyPairAtom.id)
      (CodeAtomLoaded tinyPairAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr tinyPairAtom.id + 8#64⌝ ∗
        (CodeAtomLoaded tinyPairAtom pl ∗
         regsOwn { rb with x1 := pl.symAddr "tiny_sym" } ∗ R)) := by
  sym_step
  exact Reaches.refl _ _ _

theorem test_shifted_add_falls_back_to_single_adrp (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr nonRelaxableShiftedAddAtom.id)
      (CodeAtomLoaded nonRelaxableShiftedAddAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr nonRelaxableShiftedAddAtom.id + 4#64⌝ ∗
        (CodeAtomLoaded nonRelaxableShiftedAddAtom pl ∗
         regsOwn { rb with x1 := Arm64.Obj.pageOf (pl.symAddr "shifted_sym") } ∗ R)) := by
  sym_step
  exact Reaches.refl _ _ _

-- Verify proof terms actually use the `O(log K)` `*_of_words` + `CodeWordTree.*lookupRaw` lemmas.
open Lean Meta in
run_meta do
  let env ← getEnv
  let checkUses (thmNm : Name) (req : Array Name) : MetaM Unit := do
    let some (.thmInfo ti) := env.find? thmNm
      | throwError "missing theorem {thmNm}"
    let used := ti.value.getUsedConstants
    for c in req do
      unless used.contains c do
        throwError "{thmNm}: expected proof term to reference `{c}`"
  checkUses ``bench_adrp_with_tree #[
    ``ObjLink.relaxableAdrpAddAt_of_words,
    ``ObjLink.relaxableGotPairAt_of_words,
    ``ObjLink.relaxableTlsIePairAt_of_words,
    ``ObjLink.CodeWordTree.word32OfBytesLE_of_lookupRaw
  ]
  checkUses ``bench_adrp_no_tree #[
    ``ObjLink.relaxableAdrpAddAt_of_words,
    ``ObjLink.relaxableGotPairAt_of_words,
    ``ObjLink.relaxableTlsIePairAt_of_words,
    ``ObjLink.CodeWordTree.word32OfBytesLE_of_chunkLookupRaw
  ]
  checkUses ``test_range_pairs_with_tree #[
    ``ObjLink.relaxableAdrpAddAtRange_of_words,
    ``ObjLink.relaxableGotPairAtRange_of_words,
    ``ObjLink.relaxableTlsIePairAtRange_of_words,
    ``ObjLink.CodeWordTree.wordAtRange_of_lookupRaw
  ]
  checkUses ``test_range_pairs_no_tree #[
    ``ObjLink.relaxableAdrpAddAtRange_of_words,
    ``ObjLink.relaxableGotPairAtRange_of_words,
    ``ObjLink.relaxableTlsIePairAtRange_of_words,
    ``ObjLink.CodeWordTree.wordAtRange_of_chunkLookupRaw
  ]
  checkUses ``test_presliced_range_pair #[
    ``ObjLink.relaxableAdrpAddAtRange_of_words,
    ``ObjLink.CodeWordTree.wordAtRange_of_slicedLookupRaw
  ]

/-! ## 2. Native `sym_capture_regs` Unit & Negative Tests -/

theorem test_sym_capture_regs_gpr_simd_sp
    (onExit : ProcessOutcome → Prop) (pc slot : BitVec 64) (rb0 : MachineRegs)
    (hcont : ∀ (a b s lr : BitVec 64) (q0 q15 : BitVec 128),
      a = rb0.x0 + 4#64 →
      b = rb0.x8 →
      s = rb0.sp - 32#64 →
      lr = rb0.x30 →
      q0 = rb0.simd.v0 →
      q15 = rb0.simd.v15 →
      Reaches onExit pc
        (regsOwn { rb0 with
          x0 := a, x8 := b, sp := s, x30 := lr,
          simd := { rb0.simd with v0 := q0, v15 := q15 } } ∗
         ptsToU64 slot .full (rb0.x0 + 4#64))
        (fun _ => emp)) :
    Reaches onExit pc
      (regsOwn { rb0 with x0 := rb0.x0 + 4#64, sp := rb0.sp - 32#64 } ∗
       ptsToU64 slot .full (rb0.x0 + 4#64))
      (fun _ => emp) := by
  sym_capture_regs [x0, x8, sp, x30, v0, v15] as [a, b, s, lr, q0, q15]
  exact hcont a b s lr q0 q15 ha hb hs hlr hq0 hq15

theorem test_sym_capture_regs_entails_explicit_with
    (rb0 : MachineRegs) (Q : SepProp)
    (hcont : ∀ (a b : BitVec 64), a = rb0.x1 → b = rb0.x2 →
      regsOwn { rb0 with x1 := a, x2 := b } ⊢ Q) :
    regsOwn rb0 ⊢ Q := by
  sym_capture_regs [x1, x2] as [a, b] with [h_first, h_second]
  exact hcont a b h_first h_second

theorem test_sym_capture_regs_default_names_and_wildcard
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (rb0 : MachineRegs)
    (hcont : ∀ (a b : BitVec 64), a = rb0.x0 → b = rb0.x1 →
      Reaches onExit pc (regsOwn { rb0 with x0 := a, x1 := b }) (fun _ => emp)) :
    Reaches onExit pc (regsOwn rb0) (fun _ => emp) := by
  sym_capture_regs [x0, x1] as [_, w1]
  exact hcont _ w1 ‹_ = rb0.x0› hw1

/--
error: sym_capture_regs: duplicate register `x8`
-/
#guard_msgs in
theorem test_sym_capture_regs_dup_err (rb0 : MachineRegs) (Q : SepProp) :
    regsOwn rb0 ⊢ Q := by
  sym_capture_regs [x8, x8] as [a, b]

/--
error: sym_capture_regs: expected 2 binder names in `as [...]`, got 1
-/
#guard_msgs in
theorem test_sym_capture_regs_arity_err (rb0 : MachineRegs) (Q : SepProp) :
    regsOwn rb0 ⊢ Q := by
  sym_capture_regs [x8, x9] as [a]

/--
error: sym_capture_regs: expected 2 hypothesis names in `with [...]`, got 1
-/
#guard_msgs in
theorem test_sym_capture_regs_with_arity_err (rb0 : MachineRegs) (Q : SepProp) :
    regsOwn rb0 ⊢ Q := by
  sym_capture_regs [x8, x9] as [a, b] with [ha]

/-! ## 3. `isSepPersistentOps` Fast-Reject & Lazy Persistence in `sep_perm` -/

opaque CustomLinPred : BitVec 64 → Nat → SepProp

set_option maxHeartbeats 100000 in
theorem bench_sep_perm_20_linear
    (rb : MachineRegs) (sp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : BitVec 64)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64) (bs0 bs1 : List (BitVec 8)) (cap : Nat) :
    (regsOwn rb ∗ StackBelow sp cap ∗ ptsToUninit p0 64 ∗ ptsToUninit p1 32 ∗
     ptsTo p2 .full bs0 ∗ ptsTo p3 .full bs1 ∗
     ptsToU64 p4 .full v0 ∗ ptsToU64 p5 .full v1 ∗ ptsToU64 p6 .full v2 ∗ ptsToU64 p7 .full v3 ∗
     ptsToU64 p8 .full v4 ∗ ptsToU64 p9 .full v5 ∗ ptsToU64 (p0 + 8#64) .full v6 ∗ ptsToU64 (p1 + 8#64) .full v7 ∗
     CustomLinPred p0 1 ∗ CustomLinPred p1 2 ∗ CustomLinPred p2 3 ∗ CustomLinPred p3 4 ∗
     CustomLinPred p4 5 ∗ CustomLinPred p5 6)
    ⊢
    (CustomLinPred p5 6 ∗ CustomLinPred p4 5 ∗ CustomLinPred p3 4 ∗ CustomLinPred p2 3 ∗
     CustomLinPred p1 2 ∗ CustomLinPred p0 1 ∗
     ptsToU64 (p1 + 8#64) .full v7 ∗ ptsToU64 (p0 + 8#64) .full v6 ∗ ptsToU64 p9 .full v5 ∗ ptsToU64 p8 .full v4 ∗
     ptsToU64 p7 .full v3 ∗ ptsToU64 p6 .full v2 ∗ ptsToU64 p5 .full v1 ∗ ptsToU64 p4 .full v0 ∗
     ptsTo p3 .full bs1 ∗ ptsTo p2 .full bs0 ∗
     ptsToUninit p1 32 ∗ ptsToUninit p0 64 ∗ StackBelow sp cap ∗ regsOwn rb) := by
  sep_perm

theorem test_sep_perm_persistent_dup (Ctx : SepProp) [SepPersistent Ctx] :
    Ctx ⊢ Ctx ∗ Ctx := by
  sep_perm

theorem test_sep_perm_persistent_triple (Ctx A : SepProp) [SepPersistent Ctx] :
    (Ctx ∗ A) ⊢ (Ctx ∗ A ∗ Ctx ∗ Ctx) := by
  sep_perm

theorem test_sep_perm_ptsTo_discarded_dup (p : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo p .discarded bs ⊢ ptsTo p .discarded bs ∗ ptsTo p .discarded bs := by
  sep_perm

theorem test_sep_perm_ptsTo_var_dq_dup (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    [SepPersistent (ptsTo p dq bs)] :
    ptsTo p dq bs ⊢ ptsTo p dq bs ∗ ptsTo p dq bs := by
  sep_perm

theorem test_sep_perm_trailing_mvar_preserves_persistent
    (Ctx A B : SepProp) [SepPersistent Ctx] :
    ∃ R : SepProp, ((Ctx ∗ A ∗ B) ⊢ (Ctx ∗ A ∗ R)) ∧ (R ⊢ (Ctx ∗ B)) := by
  refine Exists.intro ?R ⟨?_, ?_⟩
  rotate_left
  · sep_perm
  · sep_perm

private abbrev ReducibleWildcardSlot (p v : BitVec 64) : SepProp :=
  ptsToU64 p .full v

theorem test_sep_perm_trailing_mvar_pure_with_reducible_wildcards
    (rb0 : MachineRegs) (p1 p2 p3 : BitVec 64) (φ : Prop) :
    ∃ F : SepProp,
      ((⌜φ⌝ ∗ ReducibleWildcardSlot p1 rb0.x0 ∗ ReducibleWildcardSlot p2 rb0.x1 ∗
        ptsToU64 p3 .full rb0.x2) ⊢
        (⌜φ⌝ ∗ ptsToU64 p3 .full rb0.x2 ∗ F)) ∧
      (F ⊢ (⌜φ⌝ ∗ ReducibleWildcardSlot p1 rb0.x0 ∗ ReducibleWildcardSlot p2 rb0.x1)) := by
  refine Exists.intro ?F ⟨?_, ?_⟩
  rotate_left
  · sep_perm
  · sep_perm

/--
error: sep_perm: could not derive RHS from LHS:
  LHS: ptsTo p Dfrac.full bs
  RHS: ptsTo p Dfrac.full bs ∗ ptsTo p Dfrac.full bs
-/
#guard_msgs in
theorem test_sep_perm_reject_full_dup (p : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo p .full bs ⊢ ptsTo p .full bs ∗ ptsTo p .full bs := by
  sep_perm

/--
error: sep_perm: could not derive RHS from LHS:
  LHS: CustomLinPred p 1
  RHS: CustomLinPred p 1 ∗ CustomLinPred p 1
-/
#guard_msgs in
theorem test_sep_perm_reject_custom_lin_dup (p : BitVec 64) :
    CustomLinPred p 1 ⊢ CustomLinPred p 1 ∗ CustomLinPred p 1 := by
  sep_perm

-- Unit-test `SepTacImpl.isKnownStrictlyLinearAtom` directly on positive and negative cases.
open Lean Meta in
run_meta do
  let ops := AtomSep.carbonSepOps
  withLocalDeclD `rb (mkConst ``MachineRegs) fun rb =>
  withLocalDeclD `sp (mkApp (mkConst ``BitVec) (mkNatLit 64)) fun sp =>
  withLocalDeclD `bs (mkApp (mkConst ``List [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8))) fun bs =>
  withLocalDeclD `v64 (mkApp (mkConst ``BitVec) (mkNatLit 64)) fun v64 =>
  withLocalDeclD `dq (mkConst ``AtomSep.Dfrac) fun dq =>
  withLocalDeclD `q (mkConst ``AtomSep.Qp) fun q => do
    let fullE := mkConst ``AtomSep.Dfrac.full
    let ownE := mkApp (mkConst ``AtomSep.Dfrac.own) q
    let discE := mkConst ``AtomSep.Dfrac.discarded
    let shouldReject : Array (String × Expr) := #[
      ("regsOwn", mkApp (mkConst ``AtomSep.regsOwn) rb),
      ("StackBelow", mkApp2 (mkConst ``AtomSep.StackBelow) sp (mkNatLit 64)),
      ("ptsToUninit", mkApp2 (mkConst ``AtomSep.ptsToUninit) sp (mkNatLit 16)),
      ("ptsTo .full", mkApp3 (mkConst ``AtomSep.ptsTo) sp fullE bs),
      ("ptsTo (.own q)", mkApp3 (mkConst ``AtomSep.ptsTo) sp ownE bs),
      ("ptsToU64 .full", mkApp3 (mkConst ``AtomSep.ptsToU64) sp fullE v64),
      ("ptsToU64 (.own q)", mkApp3 (mkConst ``AtomSep.ptsToU64) sp ownE v64)
    ]
    for (lbl, e) in shouldReject do
      unless AtomSep.SepTacImpl.isKnownStrictlyLinearAtom e ops do
        throwError "expected isKnownStrictlyLinearAtom = true for `{lbl}`"
    let shouldNotReject : Array (String × Expr) := #[
      ("ptsTo .discarded", mkApp3 (mkConst ``AtomSep.ptsTo) sp discE bs),
      ("ptsTo dq", mkApp3 (mkConst ``AtomSep.ptsTo) sp dq bs),
      ("ptsToU64 .discarded", mkApp3 (mkConst ``AtomSep.ptsToU64) sp discE v64),
      ("ptsToU64 dq", mkApp3 (mkConst ``AtomSep.ptsToU64) sp dq v64),
      ("pers (ptsTo .full)", mkApp (mkConst ``AtomSep.pers) (mkApp3 (mkConst ``AtomSep.ptsTo) sp fullE bs)),
      ("emp", mkConst ``AtomSep.emp)
    ]
    for (lbl, e) in shouldNotReject do
      if AtomSep.SepTacImpl.isKnownStrictlyLinearAtom e ops then
        throwError "expected isKnownStrictlyLinearAtom = false for `{lbl}`"

/-! ## 4. User-Facing `O(log K)` `prove_relaxable_pair` Tactic Tests & 7 KiB Perf Benchmarks -/

private def bigTlsSym : String :=
  "_ZN6widget10alpha_mod124WidgetRecordFromWireData17tls_random_keys_state_h0123456789abcdefE"

private def bigGotSym : String :=
  "_ZN6widget10alpha_mod124WidgetRecordFromWireData17got_global_table_h0123456789abcdefE"

private def bigAdrpSym : String :=
  "_ZN6widget10alpha_mod124WidgetRecordFromWireData17adrp_const_table_h0123456789abcdefE"

-- 64 bytes with 3 relaxable pairs at offsets +0x0c (ADRP+ADD x1), +0x14 (ADRP+LDR :got: x7),
-- and +0x1c (ADRP+LDR :gottprel: x8), matching realistic 4-byte-aligned non-16-byte-aligned offsets.
private def prependPairsAt1c (rest : List (BitVec 8)) : List (BitVec 8) :=
  cons16 0x00#8 0x04#8 0x00#8 0x91#8 0x00#8 0x04#8 0x00#8 0x91#8
         0x00#8 0x04#8 0x00#8 0x91#8 0x01#8 0x00#8 0x00#8 0x90#8 <|
  cons16 0x21#8 0x00#8 0x00#8 0x91#8 0x07#8 0x00#8 0x00#8 0x90#8
         0xe7#8 0x00#8 0x40#8 0xf9#8 0x08#8 0x00#8 0x00#8 0x90#8 <|
  cons16 0x08#8 0x01#8 0x40#8 0xf9#8 0x00#8 0x04#8 0x00#8 0x91#8
         0x00#8 0x04#8 0x00#8 0x91#8 0x00#8 0x04#8 0x00#8 0x91#8 <|
  cons16 0x00#8 0x04#8 0x00#8 0x91#8 0x00#8 0x04#8 0x00#8 0x91#8
         0x00#8 0x04#8 0x00#8 0x91#8 0x00#8 0x04#8 0x00#8 0x91#8 rest

-- 106 * 64 = 6,784 = 0x1a80; pairs sit at 0x1a8c (ADRP+ADD), 0x1a94 (GOT), and 0x1a9c (TLS-IE).
-- Total size: 112 * 64 = 7,168 bytes (1,792 words), WITHOUT `#derive_code_word_tree`.
private def largeNoTreePairAtom : CodeAtom :=
  { id := { unit := "bench_large_pair.o", idx := 0 }
    debugName := "large_no_tree_pair"
    align := 4
    bytes := repPrepend64 106 (prependPairsAt1c (repPrepend64 5 []))
    relocs :=
      mkPrefixRelocs 100 0x00 ++
      [ { offset := 0x1a8c, kind := .adrpHi21, target := .sym bigAdrpSym false, addend := 0 }
      , { offset := 0x1a90, kind := .addLo12,  target := .sym bigAdrpSym false, addend := 0 }
      , { offset := 0x1a94, kind := .adrGotPage,    target := .sym bigGotSym false, addend := 0 }
      , { offset := 0x1a98, kind := .ld64GotLo12Nc, target := .sym bigGotSym false, addend := 0 }
      , { offset := 0x1a9c, kind := .tlsieAdrGottprelPage21,    target := .sym bigTlsSym false, addend := 0 }
      , { offset := 0x1aa0, kind := .tlsieLd64GottprelLo12Nc, target := .sym bigTlsSym false, addend := 0 } ] }

-- 7 KiB atom, `off = 0x1a9c` (`6,812` bytes), no `#derive_code_word_tree`,
-- default `maxRecDepth` (`512`).
set_option maxHeartbeats 200000 in
theorem test_prove_relaxable_pair_tls_match_1a9c :
    (match relaxableTlsIePairAt largeNoTreePairAtom 0x1a9c with
     | some (_, r) => r.target == .sym bigTlsSym false
     | none => false) = true := by
  prove_relaxable_pair

set_option maxHeartbeats 200000 in
theorem test_prove_relaxable_pair_tls_direct_1a9c :
    relaxableTlsIePairAt largeNoTreePairAtom 0x1a9c =
      some (8#32, { offset := 0x1a9c, kind := .tlsieAdrGottprelPage21,
                    target := .sym bigTlsSym false, addend := 0 }) := by
  prove_relaxable_pair

set_option maxHeartbeats 200000 in
theorem test_prove_relaxable_pair_got_match_1a94 :
    (match relaxableGotPairAt largeNoTreePairAtom 0x1a94 with
     | some (rd, r) => rd == 7#32 && r.target == .sym bigGotSym false
     | none => false) = true := by
  prove_relaxable_pair

set_option maxHeartbeats 200000 in
theorem test_prove_relaxable_pair_adrp_match_1a8c :
    (match relaxableAdrpAddAt largeNoTreePairAtom 0x1a8c with
     | some (rd, r) => rd == 1#32 && r.target == .sym bigAdrpSym false
     | none => false) = true := by
  prove_relaxable_pair

set_option maxHeartbeats 200000 in
theorem test_prove_relaxable_pair_with_tree_5b8 :
    (match relaxableTlsIePairAt bigPairAtomWithTree 0x5b8 with
     | some (_, r) =>
       r.target == .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_108_h0123456789abcdefE" false
     | none => false) = true := by
  prove_relaxable_pair

set_option maxHeartbeats 200000 in
theorem test_prove_relaxable_pair_range_with_tree :
    (match relaxableTlsIePairAtRange bigPairAtomWithTree 0x580 0x5c0 0x5b8 with
     | some (_, r) =>
       r.target == .sym "_ZN6widget10alpha_mod124WidgetRecordFromWireData17long_symbol_entry_108_h0123456789abcdefE" false
     | none => false) = true := by
  prove_relaxable_pair

set_option maxHeartbeats 200000 in
theorem test_prove_relaxable_pair_isSome_1a9c :
    (relaxableTlsIePairAt largeNoTreePairAtom 0x1a9c).isSome = true := by
  prove_relaxable_pair

set_option maxHeartbeats 200000 in
theorem test_prove_relaxable_pair_tiny_fallback :
    (match relaxableAdrpAddAt tinyPairAtom 0 with
     | some (_, r) => r.target == .sym "tiny_sym" false
     | none => false) = true := by
  prove_relaxable_pair

/-- error: prove_relaxable_pair: `relaxableAdrpAddAt nonRelaxableShiftedAddAtom 0` is not a valid relaxable pair at offset 0 -/
#guard_msgs in
theorem test_prove_relaxable_pair_reject_non_relaxable :
    (relaxableAdrpAddAt nonRelaxableShiftedAddAtom 0).isSome = true := by
  prove_relaxable_pair

/--
error: prove_relaxable_pair: substituted `relaxableTlsIePairAt largeNoTreePairAtom
  6812 = some
  (8#32,
    { offset := 6812, kind := RelocKind.tlsieAdrGottprelPage21,
      target := TargetRef.sym bigTlsSym false })`, but could not close residual goal:
(match
    some
      (8#32, { offset := 6812, kind := RelocKind.tlsieAdrGottprelPage21, target := TargetRef.sym bigTlsSym false }) with
  | some (fst, r) => r.target == TargetRef.sym "wrong_sym" false
  | none => false) =
  true
-/
#guard_msgs in
theorem test_prove_relaxable_pair_reject_wrong_target :
    (match relaxableTlsIePairAt largeNoTreePairAtom 0x1a9c with
     | some (_, r) => r.target == .sym "wrong_sym" false
     | none => false) = true := by
  prove_relaxable_pair

-- Verify `prove_relaxable_pair` proof terms actually use `O(log K)` `*_of_words` + `CodeWordTree`
-- + `beq_self_eq_true` (zero linear `List.drop` or `String.beq`).
open Lean Meta in
run_meta do
  let env ← getEnv
  let checkUses (thmNm : Name) (req : Array Name) : MetaM Unit := do
    let some (.thmInfo ti) := env.find? thmNm
      | throwError "missing theorem {thmNm}"
    let used := ti.value.getUsedConstants
    for c in req do
      unless used.contains c do
        throwError "{thmNm}: expected proof term to reference `{c}`"
  checkUses ``test_prove_relaxable_pair_tls_match_1a9c #[
    ``ObjLink.relaxableTlsIePairAt_of_words,
    ``ObjLink.CodeWordTree.word32OfBytesLE_of_chunkLookupRaw,
    ``beq_self_eq_true
  ]
  checkUses ``test_prove_relaxable_pair_with_tree_5b8 #[
    ``ObjLink.relaxableTlsIePairAt_of_words,
    ``ObjLink.CodeWordTree.word32OfBytesLE_of_lookupRaw,
    ``beq_self_eq_true
  ]
  checkUses ``test_prove_relaxable_pair_range_with_tree #[
    ``ObjLink.relaxableTlsIePairAtRange_of_words,
    ``ObjLink.CodeWordTree.wordAtRange_of_lookupRaw,
    ``beq_self_eq_true
  ]

end AtomSep.Testing.AdrpCaptureSepPermPerf
