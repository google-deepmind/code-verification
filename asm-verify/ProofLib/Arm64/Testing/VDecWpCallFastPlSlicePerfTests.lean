/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64
import ProofLib.Arm64.VDec.V2

/-!
# Regression & Performance Tests for `nat_max_le` / `wp_call`, Multi-Layer `fast_pl`, & Fast `validSlicedSubAtom`

Covers:
1. **Algebraic `nat_max_le` & VDec V2 `solveCheckCallGoal` / `wp_call`**:
   - 11-callee nested `max`-tree `wp_call` in a crowded 16-`FnSpecAt` + 12-`ptsTo` + 15-pure-hyp
     context (both inline `max`-trees and transparent `def` stack formulas) at tight `maxHeartbeats`.
   - Standalone `nat_max_le` unit tests (additive offsets, LHS `max`, `Nat.max`, `<`/`≥`/`>`,
     symbolic sums, local `≤`/`=` hypothesis chaining, explicit unfold lists, negative `#guard_msgs`).
2. **Multi-layer wrapped `LinkPlacement` & `∀` veneer fields in `fast_pl`**:
   - Multi-layer `pullPlacement0` + `{ baseBinPl with atomAddr := if id == ..., symAddr := if s == ... }`
     + `lookupOrId` over 250-char mangled symbols and 80-char unit names at default `maxRecDepth`.
   - `∀ a b, pl.veneerAt a b = none` and `TargetRef` `.atom`/`.sym` comparisons inside a single
     `fast_pl` call (zero `intro _ _; rfl` boilerplate), plus negative `#guard_msgs`.
3. **Zero-allocation `fastSliceBytesEq`, `validSlicedSubAtom_of_fast`, & `BytesPartTree` bridges**:
   - 10 KiB `CodeAtom` × 6 sliced sub-atoms via `validSlicedSubAtom_of_fast`,
     `validSlicedSubAtom_of_partTree`, `codeAtomLoaded_of_slicedSubAtom_fast`, default
     `CodeAtomLoaded.sliceRangeLoaded`, `CodeAtomLoaded.sliceSubAtom_noReloc_fast`,
     `CodeAtomLoaded.sliceSubAtom_of_partTree`, and relocation-bearing `validSlicedSubAtom_of_fast_reloc`
     at default `maxRecDepth`, plus negative `fastSliceBytesEq` checks.
-/

set_option autoImplicit false

namespace ProofLib.Testing.VDecWpCallFastPlSlicePerf

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VDec.IR VDec.V2

/-! ## 1. `nat_max_le` & 11-Callee Nested `max`-Tree `wp_call` -/

private abbrev mkSpec (need : Nat) : CallSpec :=
  { sig := { argLocs := [.x 0], retLocs := [.x 0], stackNeed := need }
    pre := fun _ => emp
    post := fun _ _ => emp }

private def calleeStack11 (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : Nat) : Nat :=
  max (64 + s0)
    (max (32 + s1)
      (max (128 + s2)
        (max (16 + s3)
          (max (48 + s4)
            (max (80 + s5)
              (max (96 + s6)
                (max (112 + s7)
                  (max (144 + s8)
                    (max (160 + s9) (192 + s10))))))))))

private def elevenCallFn : IRFn := {
  name := "widget_11_callees"
  entry := 0
  params := [.i64]
  retTys := [.i64]
  allocas := []
  blocks := [
    { params := [.i64]
      ops := [
        .call 0 [0] 1 0,
        .call 1 [0] 1 0,
        .call 2 [0] 1 0,
        .call 3 [0] 1 0,
        .call 4 [0] 1 0,
        .call 5 [0] 1 0,
        .call 6 [0] 1 0,
        .call 7 [0] 1 0,
        .call 8 [0] 1 0,
        .call 9 [0] 1 0,
        .call 10 [0] 1 0
      ]
      term := .ret [0] }
  ]
}

-- 1a. Inline 11-callee `max`-tree `wp_call` in crowded context (tight `maxHeartbeats 250000`).
set_option maxHeartbeats 250000 in
theorem bench_11callee_wp_call
    (onExit : ProcessOutcome → Prop) (base p : BitVec 64)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : Nat)
    (v0 v1 v2 v3 : BitVec 64) (bs : List (BitVec 8))
    (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 : Nat)
    (_hn1 : h1 ≤ h2) (_hn2 : h2 ≤ h3) (_hn3 : h3 ≤ h4) (_hn4 : h4 ≤ h5)
    (_hn5 : h5 ≤ h6) (_hn6 : h6 ≤ h7) (_hn7 : h7 ≤ h8) (_hn8 : h8 ≤ h9)
    (_hn9 : h9 ≤ h10) (_hn10 : h10 ≤ h11) (_hn11 : h11 ≤ h12) (_hn12 : h12 ≤ h13)
    (_hn13 : h13 ≤ h14) (_hn14 : h14 ≤ h15) (_hn15 : h15 ≤ h16) :
    let cfg : CallCfg := {
      symAddr := fun i => base + BitVec.ofNat 64 ((i + 1) * 0x100)
      maxCalleeStack :=
        max (64 + s0)
          (max (32 + s1)
            (max (128 + s2)
              (max (16 + s3)
                (max (48 + s4)
                  (max (80 + s5)
                    (max (96 + s6)
                      (max (112 + s7)
                        (max (144 + s8)
                          (max (160 + s9) (192 + s10))))))))))
    }
    let ctx : SepProp :=
      □ FnSpecAt onExit (base + 0x100#64) (mkSpec (64 + s0)) ∗
      □ FnSpecAt onExit (base + 0x200#64) (mkSpec (32 + s1)) ∗
      □ FnSpecAt onExit (base + 0x300#64) (mkSpec (128 + s2)) ∗
      □ FnSpecAt onExit (base + 0x400#64) (mkSpec (16 + s3)) ∗
      □ FnSpecAt onExit (base + 0x500#64) (mkSpec (48 + s4)) ∗
      □ FnSpecAt onExit (base + 0x600#64) (mkSpec (80 + s5)) ∗
      □ FnSpecAt onExit (base + 0x700#64) (mkSpec (96 + s6)) ∗
      □ FnSpecAt onExit (base + 0x800#64) (mkSpec (112 + s7)) ∗
      □ FnSpecAt onExit (base + 0x900#64) (mkSpec (144 + s8)) ∗
      □ FnSpecAt onExit (base + 0xa00#64) (mkSpec (160 + s9)) ∗
      □ FnSpecAt onExit (base + 0xb00#64) (mkSpec (192 + s10)) ∗
      □ FnSpecAt onExit (base + 0xc00#64) (mkSpec 64) ∗
      □ FnSpecAt onExit (base + 0xd00#64) (mkSpec 64) ∗
      □ FnSpecAt onExit (base + 0xe00#64) (mkSpec 64) ∗
      □ FnSpecAt onExit (base + 0xf00#64) (mkSpec 64) ∗
      □ FnSpecAt onExit (base + 0x1000#64) (mkSpec 64)
    let noiseHeap : SepProp :=
      ptsToU64 (p + 8#64) .full v0 ∗ ptsToU64 (p + 16#64) .full v1 ∗
      ptsToU64 (p + 24#64) .full v2 ∗ ptsToU64 (p + 32#64) .full v3 ∗
      ptsToU64 (p + 40#64) .full v0 ∗ ptsToU64 (p + 48#64) .full v1 ∗
      ptsToU64 (p + 56#64) .full v2 ∗ ptsToU64 (p + 64#64) .full v3 ∗
      ptsToU64 (p + 72#64) .full v0 ∗ ptsToU64 (p + 80#64) .full v1 ∗
      ptsTo (p + 136#64) .full bs ∗ ptsTo (p + 168#64) .full bs
    let callerSpec : CallSpec := {
      sig := { argLocs := [.x 0], retLocs := [.x 0], stackNeed := 256 + calleeStack11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 }
      pre := fun args => match args with | [.gpr _] => noiseHeap | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | [.gpr _], [.gpr _] => noiseHeap
        | _, _ => ⌜False⌝
    }
    FnV2Ok onExit cfg ctx elevenCallFn callerSpec := by
  intro cfg ctx noiseHeap callerSpec
  dsimp only [cfg, ctx, noiseHeap, callerSpec]
  v2_start
  ipm enter
  wp_block
  wp_call (mkSpec (64 + s0))
  wp_call (mkSpec (32 + s1))
  wp_call (mkSpec (128 + s2))
  wp_call (mkSpec (16 + s3))
  wp_call (mkSpec (48 + s4))
  wp_call (mkSpec (80 + s5))
  wp_call (mkSpec (96 + s6))
  wp_call (mkSpec (112 + s7))
  wp_call (mkSpec (144 + s8))
  wp_call (mkSpec (160 + s9))
  wp_call (mkSpec (192 + s10))
  wp_ret

-- 1b. Non-`abbrev` `def calleeStack11` unfolded automatically inside `solveCheckCallGoal` via `nat_max_le`.
set_option maxHeartbeats 250000 in
theorem test_11callee_wp_call_def_stack
    (onExit : ProcessOutcome → Prop) (base : BitVec 64)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : Nat) :
    let cfg : CallCfg := {
      symAddr := fun i => base + BitVec.ofNat 64 ((i + 1) * 0x100)
      maxCalleeStack := calleeStack11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    }
    let ctx : SepProp :=
      □ FnSpecAt onExit (base + 0x100#64) (mkSpec (64 + s0)) ∗
      □ FnSpecAt onExit (base + 0x200#64) (mkSpec (32 + s1)) ∗
      □ FnSpecAt onExit (base + 0x300#64) (mkSpec (128 + s2)) ∗
      □ FnSpecAt onExit (base + 0x400#64) (mkSpec (16 + s3)) ∗
      □ FnSpecAt onExit (base + 0x500#64) (mkSpec (48 + s4)) ∗
      □ FnSpecAt onExit (base + 0x600#64) (mkSpec (80 + s5)) ∗
      □ FnSpecAt onExit (base + 0x700#64) (mkSpec (96 + s6)) ∗
      □ FnSpecAt onExit (base + 0x800#64) (mkSpec (112 + s7)) ∗
      □ FnSpecAt onExit (base + 0x900#64) (mkSpec (144 + s8)) ∗
      □ FnSpecAt onExit (base + 0xa00#64) (mkSpec (160 + s9)) ∗
      □ FnSpecAt onExit (base + 0xb00#64) (mkSpec (192 + s10))
    let callerSpec : CallSpec := {
      sig := { argLocs := [.x 0], retLocs := [.x 0], stackNeed := 256 + calleeStack11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 }
      pre := fun args => match args with | [.gpr _] => emp | _ => ⌜False⌝
      post := fun args rets => match args, rets with
        | [.gpr _], [.gpr _] => emp
        | _, _ => ⌜False⌝
    }
    FnV2Ok onExit cfg ctx elevenCallFn callerSpec := by
  intro cfg ctx callerSpec
  dsimp only [cfg, ctx, callerSpec]
  v2_start
  ipm enter
  wp_block
  wp_call (mkSpec (64 + s0))
  wp_call (mkSpec (32 + s1))
  wp_call (mkSpec (128 + s2))
  wp_call (mkSpec (16 + s3))
  wp_call (mkSpec (48 + s4))
  wp_call (mkSpec (80 + s5))
  wp_call (mkSpec (96 + s6))
  wp_call (mkSpec (112 + s7))
  wp_call (mkSpec (144 + s8))
  wp_call (mkSpec (160 + s9))
  wp_call (mkSpec (192 + s10))
  wp_ret

-- 1c. Standalone `nat_max_le` unit tests.
theorem test_nat_max_le_deep_and_offsets (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 frame maxStack : Nat)
    (hle : calleeStack11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ≤ maxStack)
    (heq : frame = 256 + calleeStack11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) :
    (320 + s5 ≤ 256 + max s0 (max (64 + s5) s1)) ∧
    (max (64 + s0) (max (128 + s2) (192 + s10)) ≤ calleeStack11 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10) ∧
    (Nat.max s1 s2 ≤ 16 + Nat.max s2 (32 + s1)) ∧
    (s2 < 1 + max s0 (max s1 s2)) ∧
    (max (32 + s1) (160 + s9) ≤ maxStack) ∧
    (448 + s10 ≤ frame) ∧
    (s1 + s2 ≤ (s1 + 16) + max s0 (s2 + 32)) ∧
    (s3 ≤ frame + max s0 (max s3 s4)) := by
  refine ⟨by nat_max_le, by nat_max_le, by nat_max_le, by nat_max_le,
          by nat_max_le, by nat_max_le, by nat_max_le, by nat_max_le⟩

-- 1c'. Zero-addend peeling regression (`0 + x`, `x + 0`, `(4 - 4) + x`, `y + 0`, `0 + y`).
theorem test_nat_max_le_zero_addends (s0 s1 : Nat) :
    (0 + s0 ≤ max s0 s1) ∧
    (s0 + 0 ≤ max s0 s1) ∧
    (s0 ≤ 0 + max s0 s1) ∧
    (s0 ≤ max s0 s1 + 0) ∧
    ((4 - 4) + s0 ≤ max s0 s1 + (8 - 8)) := by
  refine ⟨by nat_max_le, by nat_max_le, by nat_max_le, by nat_max_le, by nat_max_le⟩

-- 1c''. `wp_tail_call` discharging `checkTailCall ... = true` from a `checkCall ... = true`
--       local hypothesis via `VDec.V2.V2Arch.checkCall_to_tail` (even for abstract `cfg`).
theorem test_wp_tail_call_from_checkCall_hyp
    (onExit : ProcessOutcome → Prop) (cfg : CallCfg) (spec : CallSpec)
    (ab : AllocaId → BitVec 64) (x : BitVec 64)
    (hchk : arm64V2Arch.checkCall cfg (some 0) 1
      (arm64V2Arch.symRetCount cfg 0 (arm64V2Arch.sigRetCount spec.sig - (arm64V2Arch.symSimdSig cfg 0).2))
      spec.sig false (arm64V2Arch.symSimdSig cfg 0).1 (arm64V2Arch.symSimdSig cfg 0).2 = true)
    (hpre : spec.pre [.gpr x] = emp) :
    FnSpecAt onExit (cfg.symAddr 0) spec ⊢
      wpBlock onExit cfg
        { entry := 0, params := [.i64], retTys := [.i64], allocas := [],
          blocks := [{ params := [.i64], ops := [], term := .tailCall 0 [0] }] }
        ab (fun rv => spec.post [.gpr x] (abiValsOfVals rv)) 0 [.i64 x] := by
  ipm enter as pers hfn
  wp_steps
  wp_tail_call spec
  rw [hpre]
  ipm goal split
  · ipm frame!
  · ipm intro retVals, hpost
    ipm update intro
    ipm frame!

-- Regression: non-reducible user `CallSpec` def closes `flavor == .sysv` via `rfl` even when
-- parameterized by FVars, while leaving the opaque `stackNeed` inequality for an explicit bullet.
private def opaqueUserCallSpec (tag : Nat) (need : Nat) : CallSpec :=
  CallSpec.fn1 need
    (pre := fun _ => ⌜tag = tag⌝)
    (post := fun _ _ => ⌜tag = tag⌝)

private def oneCallFn : IRFn := {
  name := "widget_one_call"
  entry := 0
  params := [.i64]
  retTys := [.i64]
  allocas := []
  blocks := [
    { params := [.i64]
      ops := [.call 0 [0] 1 0]
      term := .ret [0] }
  ]
}

theorem test_wp_call_opaque_spec_leaves_stack_goal
    (onExit : ProcessOutcome → Prop) (base : BitVec 64) (tag s : Nat) :
    let cfg : CallCfg := {
      symAddr := fun _ => base + 0x100#64
      maxCalleeStack := 64 + s
    }
    let ctx : SepProp := □ FnSpecAt onExit (base + 0x100#64) (opaqueUserCallSpec tag s)
    let callerSpec : CallSpec := {
      sig := { argLocs := [.x 0], retLocs := [.x 0], stackNeed := 128 + s }
      pre := fun _ => emp
      post := fun _ _ => emp
    }
    FnV2Ok onExit cfg ctx oneCallFn callerSpec := by
  intro cfg ctx callerSpec
  dsimp only [cfg, ctx, callerSpec]
  v2_start
  ipm enter
  wp_block
  wp_call (opaqueUserCallSpec tag s)
  · exact Nat.le_add_left s 64
  ipm ctx unfold [opaqueUserCallSpec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  ipm goal split
  · exact rfl
  ipm intro r0, hpost
  ipm have [pure _] from hyp hpost
  wp_ret

-- Regression: a late `hchk : cfg.checkCall ... = true` hypothesis matching an opaque user
-- `CallSpec` def must still be found by `tryAssumptionDefaultPruned` even after many unrelated
-- `Eq` hypotheses (e.g., `BitVec`, `Nat`, `Bool = false`, other `checkCall`s).
theorem test_wp_call_opaque_spec_from_hchk_hyp
    (onExit : ProcessOutcome → Prop) (base v0 v1 v2 : BitVec 64) (tag s mcs : Nat)
    (_heq1 : v0 = 0#64) (_heq2 : v1 = 1#64) (_heq3 : v2 = 2#64)
    (_hneq : (v0 == 1#64) = false) (_hnat : tag = tag) :
    let cfg : CallCfg := {
      symAddr := fun _ => base + 0x100#64
      maxCalleeStack := mcs
    }
    let ctx : SepProp := □ FnSpecAt onExit (base + 0x100#64) (opaqueUserCallSpec tag s)
    let callerSpec : CallSpec := {
      sig := { argLocs := [.x 0], retLocs := [.x 0], stackNeed := 128 + mcs }
      pre := fun _ => emp
      post := fun _ _ => emp
    }
    cfg.checkCall (some 1) 1 1 (CallSig.c 1 1 s .sysv) false 0 0 = true →
    cfg.checkCall (some 0) 1 1 (CallSig.c 1 1 s .sysv) false 0 0 = true →
    FnV2Ok onExit cfg ctx oneCallFn callerSpec := by
  intro cfg ctx callerSpec _hchkOther _hchk
  dsimp only [cfg, ctx, callerSpec]
  v2_start
  ipm enter
  wp_block
  wp_call (opaqueUserCallSpec tag s)
  ipm ctx unfold [opaqueUserCallSpec, CallSpec.fn1, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  ipm goal split
  · exact rfl
  ipm intro r0, hpost
  ipm have [pure _] from hyp hpost
  wp_ret

-- Regression: cyclic `List (BitVec 8)` local equalities (`line = pfx ++ rest` and
-- `rest = List.drop pfx.length line`) plus `SepProp` equalities must never loop `simp` in `wp_call`.
private abbrev sliceArgCallSpec (p : BitVec 64) (bs : List (BitVec 8)) (need : Nat) : CallSpec :=
  CallSpec.fn1 need
    (pre := fun _ => ⌜p = p ∧ bs = bs⌝)
    (post := fun _ _ => ⌜p = p ∧ bs = bs⌝)

theorem test_wp_call_cyclic_list_eq_hyps
    (onExit : ProcessOutcome → Prop) (base linePtr : BitVec 64) (s : Nat)
    (pfx line rest : List (BitVec 8))
    (_hline_eq : line = pfx ++ rest)
    (_hdrop : rest = List.drop pfx.length line)
    (_hsplit : ptsTo linePtr .full line =
      (ptsTo linePtr .full pfx ∗ ptsTo (linePtr + BitVec.ofNat 64 pfx.length) .full rest)) :
    let cfg : CallCfg := {
      symAddr := fun _ => base + 0x100#64
      maxCalleeStack := 64 + s
    }
    let ctx : SepProp :=
      □ FnSpecAt onExit (base + 0x100#64)
        (sliceArgCallSpec (linePtr + BitVec.ofNat 64 pfx.length) rest s)
    let callerSpec : CallSpec := {
      sig := { argLocs := [.x 0], retLocs := [.x 0], stackNeed := 128 + s }
      pre := fun _ => emp
      post := fun _ _ => emp
    }
    FnV2Ok onExit cfg ctx oneCallFn callerSpec := by
  intro cfg ctx callerSpec
  dsimp only [cfg, ctx, callerSpec]
  v2_start
  ipm enter
  wp_block
  wp_call (sliceArgCallSpec (linePtr + BitVec.ofNat 64 pfx.length) rest s)
  ipm have [pure _] from hyp hCallPost
  wp_ret

-- 1d. Negative `#guard_msgs` test: `nat_max_le` rejects invalid inequalities cleanly.
/--
error: nat_max_le: could not prove goal `65 + s0 ≤ 64 + s0` algebraically
-/
#guard_msgs in
example (s0 : Nat) : 65 + s0 ≤ 64 + s0 := by
  nat_max_le

/--
error: nat_max_le: could not prove goal `s1 ≤ max s0 s2` algebraically
-/
#guard_msgs in
example (s0 s1 s2 : Nat) : s1 ≤ max s0 s2 := by
  nat_max_le

/-! ## 2. Multi-Layer Wrapped `pullPlacement0` + `{ baseBinPl with ... }` + `∀` Veneers in `fast_pl` -/

private def bSym0 : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtCs2kXltWtc1W_4core3mem12maybe_uninit10MaybeUninitThEENtB7_6GlobalE8grow_oneCs49NmRnDmOGq_13widget_bin_extra_padding_to_reach_250_characters_long_rust_mangled_symbol_name_0123456789abcdefghijklm0"
private def bSym1 : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtCs2kXltWtc1W_4core3mem12maybe_uninit10MaybeUninitThEENtB7_6GlobalE8grow_oneCs49NmRnDmOGq_13widget_bin_extra_padding_to_reach_250_characters_long_rust_mangled_symbol_name_0123456789abcdefghijklm1"
private def bSym2 : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtCs2kXltWtc1W_4core3mem12maybe_uninit10MaybeUninitThEENtB7_6GlobalE8grow_oneCs49NmRnDmOGq_13widget_bin_extra_padding_to_reach_250_characters_long_rust_mangled_symbol_name_0123456789abcdefghijklm2"
private def bUnit0 : String :=
  "widget_crypto_bn_montgomery_words_very_long_object_unit_name_for_benchmark_000.o"
private def bUnit1 : String :=
  "widget_crypto_bn_montgomery_words_very_long_object_unit_name_for_benchmark_001.o"
private def bUnit2 : String :=
  "widget_crypto_bn_montgomery_words_very_long_object_unit_name_for_benchmark_002.o"

private def _b_d4 (bs : List UInt8) : List UInt8 :=
  List.casesOn bs [] fun _ bs1 =>
  List.casesOn bs1 [] fun _ bs2 =>
  List.casesOn bs2 [] fun _ bs3 =>
  List.casesOn bs3 [] fun _ bs4 => bs4

private def _b_d16 (bs : List UInt8) : List UInt8 :=
  _b_d4 (_b_d4 (_b_d4 (_b_d4 bs)))

private def _b_hcode (bs : List UInt8) : Nat :=
  List.casesOn bs 0 fun b _ => Nat.succ b.toBitVec.toFin.val

private def _b_drop249 (bs : List UInt8) : List UInt8 :=
  let bs := _b_d16 (_b_d16 (_b_d16 (_b_d16 (_b_d16 bs))))
  let bs := _b_d16 (_b_d16 (_b_d16 (_b_d16 (_b_d16 bs))))
  let bs := _b_d16 (_b_d16 (_b_d16 (_b_d16 (_b_d16 bs))))
  (_b_d4 (_b_d4 bs)).tail

private def _b_symAddrBytes (bs : List UInt8) : BitVec 64 :=
  let c := _b_hcode (_b_drop249 bs)
  bif Nat.beq c 49 then 0x200100#64
  else bif Nat.beq c 50 then 0x200140#64
  else bif Nat.beq c 51 then 0x200180#64
  else 0#64

private def _b_atomAddrBytes (idx : Nat) (unitBytes : List UInt8) : BitVec 64 :=
  let tail := _b_d16 (_b_d16 (_b_d16 (_b_d16 (_b_d4 (_b_d4 (_b_d4 unitBytes))))))
  let c := _b_hcode tail.tail
  bif Nat.beq c 49 then
    bif Nat.beq idx 0 then 0x300000#64 else 0x300100#64
  else bif Nat.beq c 50 then
    bif Nat.beq idx 0 then 0x300200#64 else 0x300300#64
  else 0#64

private def _b_gotSlotBytes (bs : List UInt8) : BitVec 64 :=
  bif Nat.beq (_b_hcode (_b_drop249 bs)) 50 then 0x209000#64 else 0#64

private def baseBinPl : LinkPlacement where
  atomAddr id := _b_atomAddrBytes id.idx id.unit.toByteArray.data.toList
  symAddr name := _b_symAddrBytes name.toByteArray.data.toList
  undefWeak _ := false
  gotSlot t :=
    match t with
    | .atom _ _ => 0#64
    | .sym name _ => _b_gotSlotBytes name.toByteArray.data.toList

private def plExtra : LinkPlacement :=
  { baseBinPl with
    atomAddr := fun id =>
      if id == ⟨bUnit2, 0⟩ then 0x400000#64
      else baseBinPl.atomAddr id
    symAddr := fun s =>
      if s == bSym2 then 0x400500#64
      else baseBinPl.symAddr s }

private def wrapIdMap (id : AtomId) : AtomId :=
  lookupOrId [(⟨bUnit0, 7⟩, ⟨bUnit1, 0⟩), (⟨bUnit1, 9⟩, ⟨bUnit2, 0⟩)] id

private def wrapSymMap (s : String) : String :=
  if s == bSym0 then bSym1 else s

private def wrappedPullPl (base : LinkPlacement) : LinkPlacement :=
  pullPlacement0 base wrapIdMap wrapSymMap

private def outerPullPl (base : LinkPlacement) : LinkPlacement :=
  pullPlacement0 (wrappedPullPl base) (fun id => if id == ⟨bUnit2, 3⟩ then ⟨bUnit0, 7⟩ else id) id

private structure WrappedPlEnv (pl : LinkPlacement) : Prop where
  a0 : pl.atomAddr ⟨bUnit0, 7⟩ = 0x300200#64
  a1 : pl.atomAddr ⟨bUnit1, 9⟩ = 0x400000#64
  s0 : pl.symAddr bSym0 = 0x200140#64
  s2 : pl.symAddr bSym2 = 0x400500#64
  g0 : pl.gotSlot (.sym bSym0 false) = 0x209000#64
  u0 : pl.undefWeak bSym0 = false
  veneer : ∀ a b, pl.veneerAt a b = none

-- 2a. Multi-layer wrapped `pullPlacement0` + `{ baseBinPl with ... }` + `∀` veneer field
--     discharged in one `fast_pl` at default `maxRecDepth`!
theorem bench_wrapped_pl_fast_pl : WrappedPlEnv (wrappedPullPl plExtra) := by
  fast_pl

-- 2b. 3-layer nested `pullPlacement0` + `TargetRef.atom`/`.sym` comparisons at default `maxRecDepth`.
theorem test_3layer_pull_and_targetRef_fast_pl :
    (outerPullPl plExtra).atomAddr ⟨bUnit2, 3⟩ = 0x300200#64 ∧
    (∀ a b, (outerPullPl plExtra).veneerAt a b = none) ∧
    ((TargetRef.atom ⟨bUnit0, 0⟩ 16) == (TargetRef.atom ⟨bUnit0, 0⟩ 16)) = true ∧
    ((TargetRef.atom ⟨bUnit0, 0⟩ 16) == (TargetRef.atom ⟨bUnit1, 0⟩ 16)) = false ∧
    ((TargetRef.sym bSym0 false) == (TargetRef.atom ⟨bUnit0, 0⟩ 0)) = false ∧
    ((TargetRef.atom ⟨bUnit0, 0⟩ 0) == (TargetRef.sym bSym0 false)) = false := by
  fast_pl

-- 2b'. `ite`/`cond` inside a binder (`∀`) does not crash `reduceGoalFastIte` on loose bvars.
private def plWithBinderIteVeneer : LinkPlacement :=
  { wrappedPullPl plExtra with
    veneerAt := fun a b => if a == ⟨bUnit0, 0⟩ then none else (wrappedPullPl plExtra).veneerAt a b }

theorem test_fast_pl_binder_ite_veneer :
    plWithBinderIteVeneer.symAddr bSym0 = 0x200140#64 ∧
    (∀ a b, plWithBinderIteVeneer.veneerAt a b = none) := by
  fast_pl

-- 2c. Negative `#guard_msgs` test: `fast_pl` rejects a wrong address cleanly.
/--
error: Tactic `decide` proved that the proposition
  _b_symAddrBytes
      (FastStrCore.asciiNatsToUInt8
        [95, 82, 78, 118, 77, 115, 52, 95, 78, 116, 67, 115, 104, 108, 109, 90, 50, 69, 53, 82, 111, 79, 49, 95, 53, 97,
          108, 108, 111, 99, 55, 114, 97, 119, 95, 118, 101, 99, 73, 78, 116, 66, 53, 95, 54, 82, 97, 119, ⋯]) =
    3735928559#64
is false
-/
#guard_msgs (error, drop info) in
example : (wrappedPullPl plExtra).symAddr bSym0 = 0xdeadbeef#64 := by
  fast_pl

/-! ## 3. 10 KiB `validSlicedSubAtom` Fast Single-Pass & `BytesPartTree` Helpers -/

private def rep4 (n : Nat) (b : BitVec 8) : List (BitVec 8) :=
  match n with
  | 0 => []
  | k + 1 => 0x1f#8 :: 0x20#8 :: 0x03#8 :: b :: rep4 k b

private def parent10k : CodeAtom :=
  { id := { unit := bUnit0, idx := 0 }
    align := 16
    bytes := rep4 2560 0xd5#8
    relocs := [] }

private def sub256 : CodeAtom :=
  { id := { unit := bUnit0, idx := 0 }
    align := 4
    bytes := rep4 64 0xd5#8
    relocs := [] }

-- 3a. 10 KiB × 6 slices via `validSlicedSubAtom_of_fast` at default `maxRecDepth`.
theorem bench_validSlicedSubAtom_10k_fast :
    validSlicedSubAtom parent10k sub256 0 256 = true ∧
    validSlicedSubAtom parent10k sub256 1024 1280 = true ∧
    validSlicedSubAtom parent10k sub256 3072 3328 = true ∧
    validSlicedSubAtom parent10k sub256 5120 5376 = true ∧
    validSlicedSubAtom parent10k sub256 7168 7424 = true ∧
    validSlicedSubAtom parent10k sub256 9984 10240 = true :=
  ⟨validSlicedSubAtom_of_fast, validSlicedSubAtom_of_fast, validSlicedSubAtom_of_fast,
   validSlicedSubAtom_of_fast, validSlicedSubAtom_of_fast, validSlicedSubAtom_of_fast⟩

-- 3b. 10 KiB × 6 slices via `validSlicedSubAtom_of_partTree` (single `O(N)` check, `O(log K)` per slice).
private def leaf256 : BytesPartTree := .leaf sub256.bytes
private def node512 : BytesPartTree := .node 256 leaf256 leaf256
private def node1024 : BytesPartTree := .node 512 node512 node512
private def node2048 : BytesPartTree := .node 1024 node1024 node1024
private def node4096 : BytesPartTree := .node 2048 node2048 node2048
private def node8192 : BytesPartTree := .node 4096 node4096 node4096
private def partTree10k : BytesPartTree := .node 8192 node8192 node2048

theorem partTree10k_ok : partTree10k.check parent10k.bytes 10240 = true := by
  decide +kernel

theorem bench_validSlicedSubAtom_10k_partTree :
    validSlicedSubAtom parent10k sub256 0 256 = true ∧
    validSlicedSubAtom parent10k sub256 1024 1280 = true ∧
    validSlicedSubAtom parent10k sub256 3072 3328 = true ∧
    validSlicedSubAtom parent10k sub256 5120 5376 = true ∧
    validSlicedSubAtom parent10k sub256 7168 7424 = true ∧
    validSlicedSubAtom parent10k sub256 9984 10240 = true :=
  ⟨validSlicedSubAtom_of_partTree partTree10k_ok,
   validSlicedSubAtom_of_partTree partTree10k_ok,
   validSlicedSubAtom_of_partTree partTree10k_ok,
   validSlicedSubAtom_of_partTree partTree10k_ok,
   validSlicedSubAtom_of_partTree partTree10k_ok,
   validSlicedSubAtom_of_partTree partTree10k_ok⟩

-- 3c. `codeAtomLoaded_of_slicedSubAtom_fast`, default `CodeAtomLoaded.sliceRangeLoaded`,
--     `CodeAtomLoaded.sliceSubAtom_noReloc_fast`, and `CodeAtomLoaded.sliceSubAtom_of_partTree`.
theorem bench_codeAtomLoaded_10k_fast (pl pl' : LinkPlacement)
    (haddr : pl'.atomAddr sub256.id = pl.atomAddr parent10k.id + BitVec.ofNat 64 9984) :
    (CodeAtomLoaded parent10k pl ⊢ CodeAtomRangeLoaded sub256 pl 9984 10240) ∧
    (CodeAtomLoaded parent10k pl ⊢ CodeAtomRangeLoaded sub256 pl 5120 5376) ∧
    (CodeAtomLoaded parent10k pl ⊢ CodeAtomLoaded sub256 pl') ∧
    (CodeAtomLoaded parent10k pl ⊢ CodeAtomLoaded sub256 pl') :=
  ⟨codeAtomLoaded_of_slicedSubAtom_fast,
   CodeAtomLoaded.sliceRangeLoaded,
   CodeAtomLoaded.sliceSubAtom_noReloc_fast 256 haddr,
   CodeAtomLoaded.sliceSubAtom_of_partTree partTree10k_ok haddr⟩

-- 3d. Relocation-bearing boundary (`validSlicedSubAtom_of_fast_reloc`) and negative `fastSliceBytesEq`.
private def relocParent : CodeAtom :=
  { id := { unit := bUnit0, idx := 0 }
    align := 4
    bytes := rep4 6 0xd5#8
    relocs := [{ offset := 8, kind := .call26, target := .sym bSym0 false, addend := 0 }] }

private def relocSub : CodeAtom :=
  { id := { unit := bUnit0, idx := 0 }
    align := 4
    bytes := rep4 4 0xd5#8
    relocs := [{ offset := 8, kind := .call26, target := .sym bSym0 false, addend := 0 }] }

theorem test_validSlicedSubAtom_fast_reloc :
    validSlicedSubAtom relocParent relocSub 8 24 = true :=
  validSlicedSubAtom_of_fast_reloc

theorem test_fastSliceBytesEq_negative :
    fastSliceBytesEq parent10k.bytes sub256.bytes 10240 256 = false ∧
    fastSliceBytesEq parent10k.bytes sub256.bytes 10112 256 = false ∧
    fastSliceBytesEq parent10k.bytes (rep4 64 0xd4#8) 0 256 = false ∧
    fastSliceBytesEq parent10k.bytes (rep4 63 0xd5#8) 0 256 = false := by
  decide +kernel

end ProofLib.Testing.VDecWpCallFastPlSlicePerf
