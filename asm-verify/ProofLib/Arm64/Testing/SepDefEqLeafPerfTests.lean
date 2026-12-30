/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.Core
public import ProofLib.Arm64.Logic.World
import ProofLib.Arm64.Sep.Tactics
meta import ProofLib.Arm64.Sep.Tactics

/-!
# Regression & Perf Tests for Deep `BitVec` Leaf `sep_apply` Matching

Covers:
1. 12-deep nested `BitVec 32` ripple-carry `sep_apply` matching where goal and hypothesis differ
   only at the deepest closed leaf (`BitVec.truncate 32 1#64` vs `1#32`), both instantiated and
   universally quantified (exercising `isDefEqOpenSafe` and `matchControlledArg` metavariable mode),
   completing well under `< 200 ms` and tight `maxHeartbeats 50000`.
2. Negative mismatch test on the same 12-deep ripple-carry tree (`BitVec.truncate 32 1#64` vs `2#32`),
   verifying fast rejection with zero exponential typeclass-projection backtracking.
3. Cross-head class projection matching (`BitVec.add` vs `HAdd.hAdd`), open `List.length` literal
   equality under `sep_frame`, and same-head `List.length` spine matching under `sep_perm`.
4. Standard-axiom hygiene (`#print axioms`).
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.SepDefEqLeafPerf

open Arm64 AtomSep

/-! ## 1. 12-Deep Nested `BitVec 32` Ripple-Carry `sep_apply` (Concrete & Quantified) -/

set_option maxHeartbeats 50000 in
theorem test_sep_apply_12deep_leaf_diff
    (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : BitVec 8)
    (Q F : SepProp)
    (h96 :
      (ptsToU8 (p + 0#64) .full ((b0.zeroExtend 32 + ((b1.zeroExtend 32 + ((b2.zeroExtend 32 + ((b3.zeroExtend 32 + ((b4.zeroExtend 32 + ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (p + 1#64) .full ((b1.zeroExtend 32 + ((b2.zeroExtend 32 + ((b3.zeroExtend 32 + ((b4.zeroExtend 32 + ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (p + 2#64) .full ((b2.zeroExtend 32 + ((b3.zeroExtend 32 + ((b4.zeroExtend 32 + ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (p + 3#64) .full ((b3.zeroExtend 32 + ((b4.zeroExtend 32 + ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (p + 4#64) .full ((b4.zeroExtend 32 + ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (p + 5#64) .full ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (p + 6#64) .full ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (p + 7#64) .full ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (p + 8#64) .full ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (p + 9#64) .full ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (p + 10#64) .full ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + 1#32) >>> 8)).truncate 8) ∗
       ptsToU8 (p + 11#64) .full ((b11.zeroExtend 32 + 1#32).truncate 8)) ⊢ Q) :
    (ptsToU8 (p + 0#64) .full ((b0.zeroExtend 32 + ((b1.zeroExtend 32 + ((b2.zeroExtend 32 + ((b3.zeroExtend 32 + ((b4.zeroExtend 32 + ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 1#64) .full ((b1.zeroExtend 32 + ((b2.zeroExtend 32 + ((b3.zeroExtend 32 + ((b4.zeroExtend 32 + ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 2#64) .full ((b2.zeroExtend 32 + ((b3.zeroExtend 32 + ((b4.zeroExtend 32 + ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 3#64) .full ((b3.zeroExtend 32 + ((b4.zeroExtend 32 + ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 4#64) .full ((b4.zeroExtend 32 + ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 5#64) .full ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 6#64) .full ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 7#64) .full ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 8#64) .full ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 9#64) .full ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 10#64) .full ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 11#64) .full ((b11.zeroExtend 32 + BitVec.truncate 32 1#64).truncate 8) ∗
     F) ⊢ Q ∗ F := by
  sep_apply h96
  sep_perm

-- Quantified hypothesis exercises `matchControlledArg` metavariable mode across the 12-deep tree.
set_option maxHeartbeats 50000 in
theorem test_sep_apply_12deep_leaf_diff_quantified
    (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : BitVec 8)
    (Q : BitVec 64 → SepProp) (F : SepProp)
    (h96 : ∀ (q : BitVec 64) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : BitVec 8),
      (ptsToU8 (q + 0#64) .full ((c0.zeroExtend 32 + ((c1.zeroExtend 32 + ((c2.zeroExtend 32 + ((c3.zeroExtend 32 + ((c4.zeroExtend 32 + ((c5.zeroExtend 32 + ((c6.zeroExtend 32 + ((c7.zeroExtend 32 + ((c8.zeroExtend 32 + ((c9.zeroExtend 32 + ((c10.zeroExtend 32 + ((c11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (q + 1#64) .full ((c1.zeroExtend 32 + ((c2.zeroExtend 32 + ((c3.zeroExtend 32 + ((c4.zeroExtend 32 + ((c5.zeroExtend 32 + ((c6.zeroExtend 32 + ((c7.zeroExtend 32 + ((c8.zeroExtend 32 + ((c9.zeroExtend 32 + ((c10.zeroExtend 32 + ((c11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (q + 2#64) .full ((c2.zeroExtend 32 + ((c3.zeroExtend 32 + ((c4.zeroExtend 32 + ((c5.zeroExtend 32 + ((c6.zeroExtend 32 + ((c7.zeroExtend 32 + ((c8.zeroExtend 32 + ((c9.zeroExtend 32 + ((c10.zeroExtend 32 + ((c11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (q + 3#64) .full ((c3.zeroExtend 32 + ((c4.zeroExtend 32 + ((c5.zeroExtend 32 + ((c6.zeroExtend 32 + ((c7.zeroExtend 32 + ((c8.zeroExtend 32 + ((c9.zeroExtend 32 + ((c10.zeroExtend 32 + ((c11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (q + 4#64) .full ((c4.zeroExtend 32 + ((c5.zeroExtend 32 + ((c6.zeroExtend 32 + ((c7.zeroExtend 32 + ((c8.zeroExtend 32 + ((c9.zeroExtend 32 + ((c10.zeroExtend 32 + ((c11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (q + 5#64) .full ((c5.zeroExtend 32 + ((c6.zeroExtend 32 + ((c7.zeroExtend 32 + ((c8.zeroExtend 32 + ((c9.zeroExtend 32 + ((c10.zeroExtend 32 + ((c11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (q + 6#64) .full ((c6.zeroExtend 32 + ((c7.zeroExtend 32 + ((c8.zeroExtend 32 + ((c9.zeroExtend 32 + ((c10.zeroExtend 32 + ((c11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (q + 7#64) .full ((c7.zeroExtend 32 + ((c8.zeroExtend 32 + ((c9.zeroExtend 32 + ((c10.zeroExtend 32 + ((c11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (q + 8#64) .full ((c8.zeroExtend 32 + ((c9.zeroExtend 32 + ((c10.zeroExtend 32 + ((c11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (q + 9#64) .full ((c9.zeroExtend 32 + ((c10.zeroExtend 32 + ((c11.zeroExtend 32 + 1#32) >>> 8)) >>> 8)).truncate 8) ∗
       ptsToU8 (q + 10#64) .full ((c10.zeroExtend 32 + ((c11.zeroExtend 32 + 1#32) >>> 8)).truncate 8) ∗
       ptsToU8 (q + 11#64) .full ((c11.zeroExtend 32 + 1#32).truncate 8)) ⊢ Q q) :
    (ptsToU8 (p + 0#64) .full ((b0.zeroExtend 32 + ((b1.zeroExtend 32 + ((b2.zeroExtend 32 + ((b3.zeroExtend 32 + ((b4.zeroExtend 32 + ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 1#64) .full ((b1.zeroExtend 32 + ((b2.zeroExtend 32 + ((b3.zeroExtend 32 + ((b4.zeroExtend 32 + ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 2#64) .full ((b2.zeroExtend 32 + ((b3.zeroExtend 32 + ((b4.zeroExtend 32 + ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 3#64) .full ((b3.zeroExtend 32 + ((b4.zeroExtend 32 + ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 4#64) .full ((b4.zeroExtend 32 + ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 5#64) .full ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 6#64) .full ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 7#64) .full ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 8#64) .full ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 9#64) .full ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 10#64) .full ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)).truncate 8) ∗
     ptsToU8 (p + 11#64) .full ((b11.zeroExtend 32 + BitVec.truncate 32 1#64).truncate 8) ∗
     F) ⊢ Q p ∗ F := by
  sep_apply h96
  sep_perm

-- Cross-head class projection matching (`BitVec.add` vs `HAdd.hAdd`) works cleanly.
set_option maxHeartbeats 50000 in
theorem test_sep_apply_cross_head_class_proj
    (p : BitVec 64) (b0 b1 : BitVec 8) (Q F : SepProp)
    (h : ptsToU8 p .full ((BitVec.add (b0.zeroExtend 32) ((b1.zeroExtend 32 + 1#32) >>> 8)).truncate 8) ⊢ Q) :
    (ptsToU8 p .full ((b0.zeroExtend 32 + ((b1.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)).truncate 8) ∗ F) ⊢
      Q ∗ F := by
  sep_apply h
  sep_perm

-- Open `List.length` literal equality (`[x, y, z, w].length = 4`) still closes via `isDefEqOpenSafe`
-- when `sep_frame` discharges pure conjunctions containing an open list length and a `BEq` hyp.
set_option maxHeartbeats 50000 in
theorem test_sep_frame_open_list_length_and_beq
    (x : BitVec 64) (hEq : ((x &&& 15#64) == 0#64) = true) (P : SepProp) :
    P ⊢ ⌜[(x &&& 15#64) == 0#64, true, false, true].length = 4 ∧ ((x &&& 0xf#64) == 0#64) = true⌝ ∗ P := by
  sep_frame

-- Same-head `List.length` on concrete cons-spines with non-defEq elements still matches in `sep_perm`.
def dummyLenPre (args : List (BitVec 64)) : Prop := args.length = 2

set_option maxHeartbeats 50000 in
theorem test_sep_perm_same_head_list_length_diff_elems
    (a b c : BitVec 64) (P : SepProp) :
    (⌜dummyLenPre [a, b]⌝ ∗ P) ⊢
      (P ∗ ⌜dummyLenPre [([a].reverse ++ [b, c]).getD 0 0#64, ([a].reverse ++ [b, c]).getD 1 0#64]⌝) := by
  sep_perm

-- `let`-bound list `out3.length + 1 + tail.length = 4` matches literal `[x, y, z].length + 1 + tail.length = 4`.
set_option maxHeartbeats 50000 in
theorem test_sep_perm_let_list_length_arith
    (b0 b1 b2 : BitVec 8) (P : SepProp) :
    let out3 : List (BitVec 8) := [b0, b1, b2]
    (sepExists fun tail : List (BitVec 8) => ⌜out3.length + 1 + tail.length = 4⌝ ∗ P) ⊢
      (sepExists fun tail : List (BitVec 8) => ⌜[b0, b1, b2].length + 1 + tail.length = 4⌝ ∗ P) := by
  intro out3
  sep_perm

-- Wide (>4 field) structure returned from a non-recursive `def` with a leading `let` binding
-- still matches its unfolded constructor under `sepExists` in `sep_perm`.
structure WideStructFixture where
  f0 : BitVec 64
  f1 : BitVec 64
  f2 : BitVec 64
  f3 : BitVec 64
  f4 : BitVec 64
  f5 : BitVec 32

def mkWideStructFixture (base : BitVec 64) (xs : List (BitVec 8)) (rOff : Nat) (x : BitVec 64) (m : BitVec 32) :
    WideStructFixture :=
  let b := base + 240#64
  { f0 := b, f1 := if xs.isEmpty then x else b + BitVec.ofNat 64 rOff
  , f2 := if xs.isEmpty then x else b + BitVec.ofNat 64 (rOff + xs.length)
  , f3 := 0#64, f4 := 1#64, f5 := m ||| 2#32 }

def wideStructAtom (s : WideStructFixture) : SepProp :=
  ptsToU64 s.f0 .full s.f1

set_option maxHeartbeats 80000 in
theorem test_sep_perm_let_wrapped_wide_struct
    (base : BitVec 64) (P : SepProp) :
    (sepExists fun rOff : Nat => sepExists fun x : BitVec 64 => sepExists fun m : BitVec 32 =>
      wideStructAtom
        { f0 := base + 240#64, f1 := if ([] : List (BitVec 8)).isEmpty then x else base + 240#64 + BitVec.ofNat 64 rOff
        , f2 := if ([] : List (BitVec 8)).isEmpty then x else base + 240#64 + BitVec.ofNat 64 rOff
        , f3 := 0#64, f4 := 1#64, f5 := m ||| 2#32 } ∗ P) ⊢
    (sepExists fun rOff : Nat => sepExists fun x : BitVec 64 => sepExists fun m : BitVec 32 =>
      wideStructAtom (mkWideStructFixture base [] rOff x m) ∗ P) := by
  sep_perm

/-! ## 2. Negative Test: Unequal Deep Closed Leaf Rejects Fast Without Backtracking -/

/-- error: pullAtomsToFrontOps: could not match target -/
#guard_msgs (substring := true) in
set_option maxHeartbeats 50000 in
theorem test_sep_apply_12deep_leaf_mismatch_fast_reject
    (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : BitVec 8)
    (Q F : SepProp)
    (h96 :
      ptsToU8 (p + 0#64) .full ((b0.zeroExtend 32 + ((b1.zeroExtend 32 + ((b2.zeroExtend 32 + ((b3.zeroExtend 32 + ((b4.zeroExtend 32 + ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + 2#32) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ⊢ Q) :
    (ptsToU8 (p + 0#64) .full ((b0.zeroExtend 32 + ((b1.zeroExtend 32 + ((b2.zeroExtend 32 + ((b3.zeroExtend 32 + ((b4.zeroExtend 32 + ((b5.zeroExtend 32 + ((b6.zeroExtend 32 + ((b7.zeroExtend 32 + ((b8.zeroExtend 32 + ((b9.zeroExtend 32 + ((b10.zeroExtend 32 + ((b11.zeroExtend 32 + BitVec.truncate 32 1#64) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)) >>> 8)).truncate 8) ∗ F) ⊢ Q ∗ F := by
  sep_apply h96
  sep_perm

/-! ## 3. Standard-Axiom Hygiene -/

/--
info: 'AtomSep.Testing.SepDefEqLeafPerf.test_sep_apply_12deep_leaf_diff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_sep_apply_12deep_leaf_diff

/--
info: 'AtomSep.Testing.SepDefEqLeafPerf.test_sep_apply_12deep_leaf_diff_quantified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_sep_apply_12deep_leaf_diff_quantified

end AtomSep.Testing.SepDefEqLeafPerf
