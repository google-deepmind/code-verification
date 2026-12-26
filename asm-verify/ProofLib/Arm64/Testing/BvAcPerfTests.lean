/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Core.BV.AC

/-!
# Unit, Negative, & Performance Tests for `bv_ac` (`ProofLib.Testing.BvAcPerfTests`)

- **Layer / Role**: Hermetic tactic regression & performance test suite (`ProofLib:Testing`,
  zero ISA imports, zero extra axioms).
- **Purpose**: Exercises `bv_ac` across:
  1. All four `BitVec w` AC operators (`+`, `^^^`, `&&&`, `|||`) and raw `BitVec.{add,xor,and,or}`.
  2. Concrete widths (`8`, `16`, `32`, `64`, `128`) and polymorphic `w : Nat`.
  3. Duplicate operands, 1/2/8/16-term trees, deeply nested mixed-operator combinations,
     `let` bindings, `id`, and reducible `BitVec` type aliases.
  4. Negative `#guard_msgs` tests (mismatched multisets, duplicate-count mismatch, mismatched
     operators, non-`BitVec` equality, non-equality goal).
  5. Six realistic 6–8 term `BitVec 64` hash-round AC goals proved by both `bv_ac` and `ac_rfl`
     for direct elaboration + kernel profiling comparison.
-/

set_option autoImplicit false

namespace ProofLib.Testing.BvAcPerfTests

/-! ## 1. Core Operators & Widths (`8`, `16`, `32`, `64`, `128`, Polymorphic `w`) -/

theorem add_bv8 (a b c : BitVec 8) : (a + b) + c = c + (b + a) := by
  bv_ac

theorem xor_bv16 (a b c : BitVec 16) : (a ^^^ b) ^^^ c = b ^^^ (c ^^^ a) := by
  bv_ac

theorem and_bv32 (a b c : BitVec 32) : (a &&& b) &&& c = c &&& (a &&& b) := by
  bv_ac

theorem or_bv64 (a b c : BitVec 64) : (a ||| b) ||| c = b ||| (a ||| c) := by
  bv_ac

theorem add_bv128 (a b c d : BitVec 128) :
    ((a + b) + c) + d = (d + b) + (c + a) := by
  bv_ac

theorem poly_add {w : Nat} (a b c d : BitVec w) :
    ((a + b) + c) + d = d + (b + (a + c)) := by
  bv_ac

theorem poly_xor {w : Nat} (a b c d : BitVec w) :
    a ^^^ (b ^^^ (c ^^^ d)) = (d ^^^ b) ^^^ (c ^^^ a) := by
  bv_ac

theorem poly_and {w : Nat} (a b c d : BitVec w) :
    (a &&& b) &&& (c &&& d) = d &&& (c &&& (b &&& a)) := by
  bv_ac

theorem poly_or {w : Nat} (a b c d : BitVec w) :
    ((a ||| b) ||| c) ||| d = (c ||| a) ||| (d ||| b) := by
  bv_ac

/-! ## 2. Raw `BitVec.{add,xor,and,or}` Forms & Mixed Syntax -/

theorem raw_add_mixed {w : Nat} (a b c : BitVec w) :
    BitVec.add (BitVec.add a b) c = c + (b + a) := by
  bv_ac

theorem raw_xor_mixed (a b c : BitVec 64) :
    BitVec.xor a (BitVec.xor b c) = (c ^^^ a) ^^^ b := by
  bv_ac

theorem raw_and_mixed (a b c : BitVec 32) :
    BitVec.and (a &&& b) c = BitVec.and c (BitVec.and b a) := by
  bv_ac

theorem raw_or_mixed (a b c : BitVec 64) :
    (a ||| BitVec.or b c) = BitVec.or (c ||| a) b := by
  bv_ac

/-! ## 3. Single-Term, 2-Term, Duplicate Operands, 8-Term, & 16-Term Trees -/

theorem single_term (a : BitVec 64) : a = a := by
  bv_ac

theorem two_term_add (a b : BitVec 64) : a + b = b + a := by
  bv_ac

theorem dup_add (a b : BitVec 64) : a + b + a = a + a + b := by
  bv_ac

theorem dup_xor (a b c : BitVec 64) :
    a ^^^ b ^^^ a ^^^ c ^^^ b = c ^^^ a ^^^ b ^^^ a ^^^ b := by
  bv_ac

theorem dup_and (a b c : BitVec 32) :
    (a &&& b) &&& (a &&& c) &&& b = a &&& (b &&& (a &&& (b &&& c))) := by
  bv_ac

theorem tree_8_terms (a b c d e f g h : BitVec 64) :
    (((((((a + b) + c) + d) + e) + f) + g) + h) =
      h + (f + (d + (b + (g + (e + (c + a)))))) := by
  bv_ac

public theorem tree_16_terms
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : BitVec 64) :
    (((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) +
      (((x8 + x9) + (x10 + x11)) + ((x12 + x13) + (x14 + x15))) =
    (x15 + x13 + x11 + x9 + x7 + x5 + x3 + x1) +
      (x14 + x12 + x10 + x8 + x6 + x4 + x2 + x0) := by
  bv_ac

/-! ## 4. Deeply Nested Mixed-Operator Combinations -/

theorem nested_xor_and_in_add (a b c d : BitVec 64) :
    (a ^^^ b) + (c &&& d) = (d &&& c) + (b ^^^ a) := by
  bv_ac

theorem nested_add_xor_in_or (a b c d : BitVec 64) :
    (a + (b ^^^ c)) ||| d = d ||| ((c ^^^ b) + a) := by
  bv_ac

theorem nested_three_levels {w : Nat} (a b c d e f g h i : BitVec w) :
    (((a + b + c) ^^^ (d &&& e &&& f)) ||| (g + (h ||| i))) =
      (((i ||| h) + g) ||| ((f &&& d &&& e) ^^^ (c + a + b))) := by
  bv_ac

public theorem nested_four_levels (a b c d e f g h : BitVec 64) :
    (((a &&& b) + (c ||| d)) ^^^ ((e + f) &&& (g ^^^ h))) + (a ^^^ b) =
      (b ^^^ a) + ((((h ^^^ g) &&& (f + e)) ^^^ ((d ||| c) + (b &&& a)))) := by
  bv_ac

/-! ## 5. Transparent `let`, `id`, & Reducible Type Alias Handling -/

abbrev Word64 := BitVec 64

theorem word64_alias (a b c : Word64) : (a + b) + c = c + (a + b) := by
  bv_ac

theorem transparent_id (a b c : BitVec 64) :
    id (a + b) + c = c + id (b + a) := by
  bv_ac

theorem let_shared_fast_path (a b c : BitVec 64) :
    let x := a + b
    x + c = c + x := by
  intro x
  bv_ac

theorem let_unfold_cross_side (a b c : BitVec 64) :
    let x := a + b
    x + c = c + (b + a) := by
  intro x
  bv_ac

theorem let_inline_expr (a b c : BitVec 64) :
    (let x := a ^^^ b; x + c) = c + (b ^^^ a) := by
  bv_ac

/-! ## 6. Negative Tests (`#guard_msgs`) -/

/--
error: bv_ac: normalized `BitVec` AC expressions do not match
  LHS (canonical): a + (b + c)
  RHS (canonical): a + (b + d)
-/
#guard_msgs in
theorem neg_mismatched_multiset (a b c d : BitVec 64) :
    (a + b) + c = (d + b) + a := by
  bv_ac

/--
error: bv_ac: normalized `BitVec` AC expressions do not match
  LHS (canonical): a + (a + b)
  RHS (canonical): a + (b + b)
-/
#guard_msgs in
theorem neg_duplicate_count_mismatch (a b : BitVec 64) :
    a + b + a = b + a + b := by
  bv_ac

/--
error: bv_ac: normalized `BitVec` AC expressions do not match
  LHS (canonical): a + b
  RHS (canonical): a ^^^ b
-/
#guard_msgs in
theorem neg_mismatched_operator (a b : BitVec 64) :
    a + b = b ^^^ a := by
  bv_ac

/--
error: bv_ac: expected a `BitVec` equality goal, got equality on `Nat`
-/
#guard_msgs in
theorem neg_non_bitvec_eq (a b : Nat) : a + b = b + a := by
  bv_ac

/--
error: bv_ac: expected a `BitVec` equality goal, got
  True
-/
#guard_msgs in
theorem neg_non_eq : True := by
  bv_ac

/-! ## 7. Axiom Hygiene Checks -/

/--
info: 'ProofLib.Testing.BvAcPerfTests.nested_four_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nested_four_levels

/--
info: 'ProofLib.Testing.BvAcPerfTests.tree_16_terms' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms tree_16_terms

/-! ## 8. Benchmark: 6 Realistic 6–8 Term `BitVec 64` Hash-Round AC Goals (`bv_ac` vs `ac_rfl`) -/

private def rotr64 (x : BitVec 64) (n : Nat) : BitVec 64 := x.rotateRight n
private def ch64 (e f g : BitVec 64) : BitVec 64 := (e &&& f) ^^^ (~~~e &&& g)
private def maj64 (a b c : BitVec 64) : BitVec 64 := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
private def s0_64 (a : BitVec 64) : BitVec 64 := rotr64 a 28 ^^^ rotr64 a 34 ^^^ rotr64 a 39
private def s1_64 (e : BitVec 64) : BitVec 64 := rotr64 e 14 ^^^ rotr64 e 18 ^^^ rotr64 e 41

/-! ### 8.1 `bv_ac` Suite (6 Goals, Tight Heartbeat Budget) -/

section BvAcSuite

set_option maxHeartbeats 8000

theorem bench_bvac_1 (h s1 ch k w t1 t2 : BitVec 64) :
    ((((((h + s1) + ch) + k) + w) + t1) + t2) =
      t2 + (w + (ch + (h + (t1 + (k + s1))))) := by
  bv_ac

theorem bench_bvac_2 (a b c d e f g h k w : BitVec 64) :
    h + s1_64 e + ch64 e f g + k + w + s0_64 a + maj64 a b c + d =
      (maj64 a b c + s0_64 a) + (d + w + k) + (ch64 e f g + s1_64 e + h) := by
  bv_ac

theorem bench_bvac_3 (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    (rotr64 w0 1 ^^^ rotr64 w0 8 ^^^ (w0 >>> 7)) +
      (rotr64 w1 19 ^^^ rotr64 w1 61 ^^^ (w1 >>> 6)) +
      w2 + w3 + w4 + w5 + w6 + w7 =
    w7 + w5 + w3 + (rotr64 w1 61 ^^^ (w1 >>> 6) ^^^ rotr64 w1 19) +
      w6 + w4 + w2 + ((w0 >>> 7) ^^^ rotr64 w0 8 ^^^ rotr64 w0 1) := by
  bv_ac

theorem bench_bvac_4 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 64) :
    (x0 ^^^ x1 ^^^ x2 ^^^ x3 ^^^ x4 ^^^ x5 ^^^ x6 ^^^ x7) =
      (x7 ^^^ x4) ^^^ (x2 ^^^ x6) ^^^ (x0 ^^^ x5) ^^^ (x3 ^^^ x1) := by
  bv_ac

theorem bench_bvac_5 (a b c d e f g h : BitVec 64) :
    ((a &&& b) ^^^ (c &&& d) ^^^ (e &&& f) ^^^ (g &&& h)) +
      (rotr64 a 14 + rotr64 b 18 + rotr64 c 41 + rotr64 d 28 + rotr64 e 34 + rotr64 f 39) =
    (rotr64 f 39 + rotr64 d 28 + rotr64 b 18) +
      ((h &&& g) ^^^ (d &&& c) ^^^ (f &&& e) ^^^ (b &&& a)) +
      (rotr64 e 34 + rotr64 c 41 + rotr64 a 14) := by
  bv_ac

theorem bench_bvac_6 (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64) :
    (v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7) =
      ((v6 + v2) + (v4 + v0)) + ((v7 + v3) + (v5 + v1)) := by
  bv_ac

end BvAcSuite

/-! ### 8.2 `ac_rfl` Baseline Suite (Identical 6 Goals) -/

theorem bench_acrfl_1 (h s1 ch k w t1 t2 : BitVec 64) :
    ((((((h + s1) + ch) + k) + w) + t1) + t2) =
      t2 + (w + (ch + (h + (t1 + (k + s1))))) := by
  ac_rfl

theorem bench_acrfl_2 (a b c d e f g h k w : BitVec 64) :
    h + s1_64 e + ch64 e f g + k + w + s0_64 a + maj64 a b c + d =
      (maj64 a b c + s0_64 a) + (d + w + k) + (ch64 e f g + s1_64 e + h) := by
  ac_rfl

theorem bench_acrfl_3 (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    (rotr64 w0 1 ^^^ rotr64 w0 8 ^^^ (w0 >>> 7)) +
      (rotr64 w1 19 ^^^ rotr64 w1 61 ^^^ (w1 >>> 6)) +
      w2 + w3 + w4 + w5 + w6 + w7 =
    w7 + w5 + w3 + (rotr64 w1 61 ^^^ (w1 >>> 6) ^^^ rotr64 w1 19) +
      w6 + w4 + w2 + ((w0 >>> 7) ^^^ rotr64 w0 8 ^^^ rotr64 w0 1) := by
  ac_rfl

theorem bench_acrfl_4 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 64) :
    (x0 ^^^ x1 ^^^ x2 ^^^ x3 ^^^ x4 ^^^ x5 ^^^ x6 ^^^ x7) =
      (x7 ^^^ x4) ^^^ (x2 ^^^ x6) ^^^ (x0 ^^^ x5) ^^^ (x3 ^^^ x1) := by
  ac_rfl

theorem bench_acrfl_5 (a b c d e f g h : BitVec 64) :
    ((a &&& b) ^^^ (c &&& d) ^^^ (e &&& f) ^^^ (g &&& h)) +
      (rotr64 a 14 + rotr64 b 18 + rotr64 c 41 + rotr64 d 28 + rotr64 e 34 + rotr64 f 39) =
    (rotr64 f 39 + rotr64 d 28 + rotr64 b 18) +
      ((h &&& g) ^^^ (d &&& c) ^^^ (f &&& e) ^^^ (b &&& a)) +
      (rotr64 e 34 + rotr64 c 41 + rotr64 a 14) := by
  ac_rfl

theorem bench_acrfl_6 (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64) :
    (v0 + v1 + v2 + v3 + v4 + v5 + v6 + v7) =
      ((v6 + v2) + (v4 + v0)) + ((v7 + v3) + (v5 + v1)) := by
  ac_rfl

end ProofLib.Testing.BvAcPerfTests
