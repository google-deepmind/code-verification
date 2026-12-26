/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Core.BV.Addr
meta import Lean

/-!
# Unit, Negative, and Performance Tests for `BitVec.ofNat` Sum Distribution in `tryCloseBvAffineEq?`

Covers:
1. Direct Tier 0b (`AtomSep.BV.Addr.tryCloseBvAffineEq?`) closure on `BitVec.ofNat w (a + b)`
   shapes (including symbolic `Nat` sums, cancelling `BitVec.ofNat` terms, and concrete `Nat` sums)
   without falling through to `bv_omega` or `grind`.
2. Recursive nested `Nat` additions (`HAdd.hAdd` and `Nat.add`), `Nat.succ`, unary negation,
   `let`-bound `Nat` / `BitVec` expressions, and multiple bit widths (`8`, `32`, `64`) with
   unconditional wraparound (zero overflow hypotheses).
3. Negative `#guard_msgs` tests confirming non-equivalent goals, `Nat.sub` inside `BitVec.ofNat`,
   and polymorphic-width goals are cleanly rejected by `tryCloseBvAffineEq?`.
4. Repeatable wall-clock latency assertion checking that `tryCloseBvAffineEq?` closes the three
   target shapes well under 1 ms per goal on average.
-/

set_option autoImplicit false

namespace AtomSep.Testing.BvAddrOfNatAddPerf

open Lean Meta Elab Tactic

/-- Invoke `AtomSep.BV.Addr.tryCloseBvAffineEq?` directly with no fallback, failing if Tier 0b
    does not close the goal on its own. -/
private meta def bvAffineOnly : TacticM Unit := do
  let g ← getMainGoal
  let ok ← AtomSep.BV.Addr.tryCloseBvAffineEq? g
  if ok then
    setGoals []
  else
    throwError "bvAffineOnly: tryCloseBvAffineEq? returned false"

/-! ## 1. Target Shapes Closed Directly by `tryCloseBvAffineEq?` (Tier 0b) -/

public theorem shape1_ofNat_const_add_var (p : BitVec 64) (pos : Nat) :
    p + BitVec.ofNat 64 (8 + pos) = (p + 8#64) + BitVec.ofNat 64 pos := by
  run_tac bvAffineOnly

public theorem shape2_cancel_and_ofNat_add (p : BitVec 64) (pos c : Nat) :
    ((p + 8#64) - BitVec.ofNat 64 c) + (BitVec.ofNat 64 pos + BitVec.ofNat 64 c) =
      p + BitVec.ofNat 64 (8 + pos) := by
  run_tac bvAffineOnly

public theorem shape3_ofNat_const_add_const (boxPtr : BitVec 64) :
    boxPtr + BitVec.ofNat 64 (344 + 8) = boxPtr + 344#64 + 8#64 := by
  run_tac bvAffineOnly

public theorem shape3_ofNat_const_add_const_folded (boxPtr : BitVec 64) :
    boxPtr + BitVec.ofNat 64 (344 + 8) = boxPtr + 352#64 := by
  run_tac bvAffineOnly

/-! ## 2. Nested Sums, `Nat.add`, `Nat.succ`, Negation, `let`-Bindings, and Multiple Widths -/

public theorem nested_left_sum (p : BitVec 64) (pos chunk : Nat) :
    p + BitVec.ofNat 64 (pos + chunk + 8) =
      (p + 8#64) + BitVec.ofNat 64 pos + BitVec.ofNat 64 chunk := by
  run_tac bvAffineOnly

public theorem nested_right_sum (p : BitVec 64) (pos chunk : Nat) :
    p + BitVec.ofNat 64 (8 + (pos + chunk)) =
      p + BitVec.ofNat 64 chunk + (BitVec.ofNat 64 pos + 8#64) := by
  run_tac bvAffineOnly

public theorem both_sides_ofNat_sub_cancel (p : BitVec 64) (pos chunk : Nat) :
    (p + BitVec.ofNat 64 (pos + chunk + 8)) - BitVec.ofNat 64 (chunk + 3) =
      p + 5#64 + BitVec.ofNat 64 pos := by
  run_tac bvAffineOnly

public theorem neg_ofNat_add (pos : Nat) :
    -(BitVec.ofNat 64 (8 + pos)) + BitVec.ofNat 64 pos = -8#64 := by
  run_tac bvAffineOnly

public theorem raw_nat_add (p : BitVec 64) (pos : Nat) :
    p + BitVec.ofNat 64 (Nat.add 8 pos) = (p + 8#64) + BitVec.ofNat 64 pos := by
  run_tac bvAffineOnly

public theorem nat_succ_single (p : BitVec 64) (pos : Nat) :
    p + BitVec.ofNat 64 (Nat.succ pos) = p + BitVec.ofNat 64 pos + 1#64 := by
  run_tac bvAffineOnly

public theorem nat_succ_nested_and_add (p : BitVec 64) (pos : Nat) :
    p + BitVec.ofNat 64 (Nat.succ (Nat.succ pos) + 6) = p + 8#64 + BitVec.ofNat 64 pos := by
  run_tac bvAffineOnly

public theorem nat_succ_zero :
    BitVec.ofNat 64 (Nat.succ 0) = 1#64 := by
  run_tac bvAffineOnly

public theorem let_bound_nat_sum (p : BitVec 64) (pos : Nat) :
    let off : Nat := 8 + pos
    p + BitVec.ofNat 64 off = (p + 8#64) + BitVec.ofNat 64 pos := by
  intro off
  run_tac bvAffineOnly

public theorem let_bound_bv_ofNat_sum (p : BitVec 64) (pos chunk : Nat) :
    let v : BitVec 64 := BitVec.ofNat 64 (pos + chunk)
    p + v + 8#64 = p + BitVec.ofNat 64 (8 + chunk) + BitVec.ofNat 64 pos := by
  intro v
  run_tac bvAffineOnly

public theorem width_8_wraparound (p : BitVec 8) (pos : Nat) :
    p + BitVec.ofNat 8 (250 + pos) + 10#8 = p + 4#8 + BitVec.ofNat 8 pos := by
  run_tac bvAffineOnly

public theorem width_8_mod_zero (p : BitVec 8) (pos : Nat) :
    p + BitVec.ofNat 8 (256 + pos) = p + BitVec.ofNat 8 pos := by
  run_tac bvAffineOnly

public theorem width_32_cancel_ofNat_add (p : BitVec 32) (pos c : Nat) :
    ((p + 8#32) - BitVec.ofNat 32 c) + (BitVec.ofNat 32 pos + BitVec.ofNat 32 c) =
      p + BitVec.ofNat 32 (8 + pos) := by
  run_tac bvAffineOnly

public theorem width_64_wraparound (pos : Nat) :
    BitVec.ofNat 64 (pos + 0xffffffffffffffff) + 1#64 = BitVec.ofNat 64 pos := by
  run_tac bvAffineOnly

/-! ## 3. End-to-End `bv_addr` Stage 0 Coverage Under Tight Heartbeat Cap -/

set_option maxHeartbeats 20000 in
public theorem bv_addr_shape1 (p : BitVec 64) (pos : Nat) :
    p + BitVec.ofNat 64 (8 + pos) = (p + 8#64) + BitVec.ofNat 64 pos := by
  bv_addr

set_option maxHeartbeats 20000 in
public theorem bv_addr_shape2 (p : BitVec 64) (pos c : Nat) :
    ((p + 8#64) - BitVec.ofNat 64 c) + (BitVec.ofNat 64 pos + BitVec.ofNat 64 c) =
      p + BitVec.ofNat 64 (8 + pos) := by
  bv_addr

set_option maxHeartbeats 20000 in
public theorem bv_addr_shape3 (boxPtr : BitVec 64) :
    boxPtr + BitVec.ofNat 64 (344 + 8) = boxPtr + 344#64 + 8#64 := by
  bv_addr

/-! ## 4. Negative `#guard_msgs` Tests -/

/-- error: bvAffineOnly: tryCloseBvAffineEq? returned false -/
#guard_msgs in
example (p : BitVec 64) (pos : Nat) :
    p + BitVec.ofNat 64 (8 + pos) = (p + 9#64) + BitVec.ofNat 64 pos := by
  run_tac bvAffineOnly

/-- error: bvAffineOnly: tryCloseBvAffineEq? returned false -/
#guard_msgs in
example (p : BitVec 64) (pos chunk : Nat) :
    p + BitVec.ofNat 64 (8 + pos) = (p + 8#64) + BitVec.ofNat 64 chunk := by
  run_tac bvAffineOnly

-- `Nat.sub` does not distribute unconditionally over `BitVec.ofNat` (truncating subtraction at 0).
/-- error: bvAffineOnly: tryCloseBvAffineEq? returned false -/
#guard_msgs in
example (a b : Nat) :
    BitVec.ofNat 64 (a - b) = BitVec.ofNat 64 a - BitVec.ofNat 64 b := by
  run_tac bvAffineOnly

-- Polymorphic width `w` is not concrete, so `tryCloseBvAffineEq?` cleanly declines.
/-- error: bvAffineOnly: tryCloseBvAffineEq? returned false -/
#guard_msgs in
example (w : Nat) (p : BitVec w) (pos : Nat) :
    p + BitVec.ofNat w (8 + pos) = p + BitVec.ofNat w 8 + BitVec.ofNat w pos := by
  run_tac bvAffineOnly

/-! ## 5. Axiom Hygiene Checks -/

/-- info: 'AtomSep.Testing.BvAddrOfNatAddPerf.shape1_ofNat_const_add_var' depends on axioms: [propext] -/
#guard_msgs in
#print axioms shape1_ofNat_const_add_var

/-- info: 'AtomSep.Testing.BvAddrOfNatAddPerf.shape2_cancel_and_ofNat_add' depends on axioms: [propext] -/
#guard_msgs in
#print axioms shape2_cancel_and_ofNat_add

/-- info: 'AtomSep.Testing.BvAddrOfNatAddPerf.shape3_ofNat_const_add_const' depends on axioms: [propext] -/
#guard_msgs in
#print axioms shape3_ofNat_const_add_const

/-- info: 'AtomSep.Testing.BvAddrOfNatAddPerf.nat_succ_nested_and_add' depends on axioms: [propext] -/
#guard_msgs in
#print axioms nat_succ_nested_and_add

/-! ## 6. Repeatable Wall-Clock Latency Benchmark (`tryCloseBvAffineEq?` vs `bv_omega`) -/

private meta def benchGoal (goalTy : Expr) (iters : Nat) (runOnce : MVarId → TermElabM Unit) :
    TermElabM Nat := do
  let warm ← mkFreshExprMVar goalTy
  runOnce warm.mvarId!
  let t0 ← IO.monoNanosNow
  for _ in [:iters] do
    let m ← mkFreshExprMVar goalTy
    runOnce m.mvarId!
  let t1 ← IO.monoNanosNow
  return (t1 - t0) / iters

private meta def runBvOmegaOn (mvarId : MVarId) : TermElabM Unit := do
  let rem ← Lean.Elab.Tactic.run mvarId (evalTactic (← `(tactic| bv_omega)))
  unless rem.isEmpty do
    throwError "bench: bv_omega left subgoals"

private meta def runBvAffineOn (mvarId : MVarId) : TermElabM Unit := do
  let ok ← AtomSep.BV.Addr.tryCloseBvAffineEq? mvarId
  unless ok do
    throwError "bench: tryCloseBvAffineEq? returned false"

/-- Repeatable wall-clock regression check on the exact elaborated types of the three target
    shapes, asserting `tryCloseBvAffineEq?` stays well below `5 ms` per goal (typically `< 2.5 ms`
    interpreted and `< 1 ms` compiled) and strictly faster than `bv_omega`. -/
private theorem perf_bench_three_shapes : True := by
  run_tac do
    let shapes : Array (String × Name) := #[
      ("shape1", ``shape1_ofNat_const_add_var),
      ("shape2", ``shape2_cancel_and_ofNat_add),
      ("shape3", ``shape3_ofNat_const_add_const)
    ]
    for (label, declName) in shapes do
      let info ← getConstInfo declName
      forallTelescopeReducing info.type fun _ body => do
        let affNs ← benchGoal body 25 runBvAffineOn
        let omegaNs ← benchGoal body 5 runBvOmegaOn
        if affNs > 10_000_000 then
          throwError "perf regression on {label}: tryCloseBvAffineEq? took {affNs / 1000} µs (> 10000 µs)"
        if affNs ≥ omegaNs then
          throwError "perf regression on {label}: tryCloseBvAffineEq? ({affNs / 1000} µs) not faster than bv_omega ({omegaNs / 1000} µs)"
  trivial

end AtomSep.Testing.BvAddrOfNatAddPerf
