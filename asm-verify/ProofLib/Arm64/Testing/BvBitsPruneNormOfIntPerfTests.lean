/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
meta import Lean

/-!
# Performance & Regression Tests for Tier 2 `bv_bits` Pruning, `bv_norm`, and `bv_arith` `ofInt`

Covers:
1. Nested `truncate` / `zeroExtend` width-cast collapse (`bvSetWidthSetWidthSimproc`) in Tier 1
   under a realistic 160-hypothesis spatial context.
2. Zero-shift normalization (`x <<< ((BitVec.zeroExtend 64 0#32).toNat % 64) = x`) in Tier 1
   under a realistic 160-hypothesis spatial context.
3. Direct `BEq` / `BNe` hypothesis closing (`== true`, `== false`, `!= true`, `!= false`, both
   orientations and reverse direction) in Tier 1 under a realistic 160-hypothesis spatial context.
4. Context pruning and heartbeat-capped `grind` inside Tier 2 `bv_bits` (both positive bitwise
   extensionality and fast no-progress skip on unrelated `Bool` equalities under 160 spatial hyps).
5. `BitVec.ofInt` lowering (`BitVec.toNat_ofInt` / `BitVec.toInt_ofInt`) and bounded multi-branch
   split handling in `bvArithCore` (closing multi-branch `BitVec.ofInt 32` equalities via `omega`
   and failing fast on unsolvable multi-branch goals without sequential `grind` explosions).
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.BvBitsPruneNormOfIntPerf

open AtomSep

/-- Populate the local context with `n` realistic spatial hypotheses (`ptsToUninit`, `sepConj`,
    `Entails`, `bupd`) so `bv_solve` / `bv_bits` pruning and caps are exercised under load. -/
meta def addSpatialNoise (n : Nat) : Lean.Elab.Tactic.TacticM Unit := do
  let mut g ← Lean.Elab.Tactic.getMainGoal
  let spExpr := Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (Lean.mkNatLit 0x10000)
  for i in [:n] do
    let off := Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64) (Lean.mkNatLit (i * 8))
    let addr ← g.withContext do Lean.Meta.mkAppM ``HAdd.hAdd #[spExpr, off]
    let p1 ← g.withContext do Lean.Meta.mkAppM ``ptsToUninit #[addr, Lean.mkNatLit 8]
    let p2 ← g.withContext do Lean.Meta.mkAppM ``ptsToUninit #[addr, Lean.mkNatLit 8]
    let prop ← g.withContext do
      if i % 3 == 0 then
        Lean.Meta.mkAppM ``AtomSep.Entails #[p1, p2]
      else if i % 3 == 1 then
        let sep ← Lean.Meta.mkAppM ``AtomSep.sepConj #[p1, p2]
        Lean.Meta.mkAppM ``AtomSep.Entails #[sep, sep]
      else
        let bu ← Lean.Meta.mkAppM ``AtomSep.bupd #[p1]
        Lean.Meta.mkAppM ``AtomSep.Entails #[p1, bu]
    let prf ← g.withContext do
      if i % 3 == 0 then
        Lean.Meta.mkAppM ``AtomSep.Entails.refl #[p1]
      else if i % 3 == 1 then
        let sep ← Lean.Meta.mkAppM ``AtomSep.sepConj #[p1, p2]
        Lean.Meta.mkAppM ``AtomSep.Entails.refl #[sep]
      else
        Lean.Meta.mkAppM ``AtomSep.bupd_intro #[p1]
    let (_, g') ← (← g.assert (Lean.Name.mkSimple s!"_hSp{i}") prop prf).intro1P
    g := g'
  Lean.Elab.Tactic.replaceMainGoal [g]

elab "add_spatial_noise" n:num : tactic => addSpatialNoise n.getNat

/-! ## 1. Nested `truncate` / `zeroExtend` Width-Cast Collapse -/

def packWord32LE (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) |||
  (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24)

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 40000 in
theorem test_truncate_zeroExtend_160_spatial (b0 b1 b2 b3 : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 128 (packWord32LE b0 b1 b2 b3)) =
      packWord32LE b0 b1 b2 b3 := by
  add_spatial_noise 160
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 40000 in
theorem test_truncate_truncate_160_spatial (x : BitVec 64) :
    (x.truncate 32).truncate 8 = x.truncate 8 := by
  add_spatial_noise 160
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 40000 in
theorem test_zeroExtend_zeroExtend_160_spatial (x : BitVec 32) :
    ((x.zeroExtend 64).zeroExtend 128) = x.setWidth 128 := by
  add_spatial_noise 160
  bv_solve

/-! ## 2. Zero-Shift Normalization (`zeroExtend 64 0#32`, `0 % 64`) -/

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 40000 in
theorem test_shiftLeft_zeroExtend_zero_mod_160_spatial (mant0 : BitVec 64) :
    mant0 <<< ((BitVec.zeroExtend 64 0#32).toNat % 64) = mant0 := by
  add_spatial_noise 160
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 40000 in
theorem test_ushiftRight_zeroExtend_zero_mod_160_spatial (mant0 : BitVec 64) :
    mant0 >>> ((BitVec.zeroExtend 64 0#32).toNat % 64) = mant0 := by
  add_spatial_noise 160
  bv_solve

/-! ## 3. Direct `BEq` / `BNe` Hypothesis Matching -/

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 40000 in
theorem test_beq_true_shift_160_spatial (x10 x12 : BitVec 64)
    (hbr : (x10 <<< (x12.toNat % 64) == 0#64) = true) :
    x10 <<< (x12.toNat % 64) = 0#64 := by
  add_spatial_noise 160
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 40000 in
theorem test_beq_true_symm_160_spatial (x10 x12 : BitVec 64)
    (hbr : (x10 <<< (x12.toNat % 64) == 0#64) = true) :
    0#64 = x10 <<< (x12.toNat % 64) := by
  add_spatial_noise 160
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 40000 in
theorem test_beq_false_ne_160_spatial (x10 x12 : BitVec 64)
    (hbr : (x10 <<< (x12.toNat % 64) == 0#64) = false) :
    x10 <<< (x12.toNat % 64) ≠ 0#64 := by
  add_spatial_noise 160
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 40000 in
theorem test_bne_true_ne_160_spatial (x10 x12 : BitVec 64)
    (hbr : (x10 <<< (x12.toNat % 64) != 0#64) = true) :
    x10 <<< (x12.toNat % 64) ≠ 0#64 := by
  add_spatial_noise 160
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 40000 in
theorem test_bne_false_eq_160_spatial (x10 x12 : BitVec 64)
    (hbr : (x10 <<< (x12.toNat % 64) != 0#64) = false) :
    x10 <<< (x12.toNat % 64) = 0#64 := by
  add_spatial_noise 160
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 40000 in
theorem test_eq_to_beq_true_160_spatial (x10 x12 : BitVec 64)
    (hbr : x10 <<< (x12.toNat % 64) = 0#64) :
    (x10 <<< (x12.toNat % 64) == 0#64) = true := by
  add_spatial_noise 160
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 40000 in
theorem test_ne_to_bne_true_160_spatial (x10 x12 : BitVec 64)
    (hbr : x10 <<< (x12.toNat % 64) ≠ 0#64) :
    (x10 <<< (x12.toNat % 64) != 0#64) = true := by
  add_spatial_noise 160
  bv_solve

-- Unassigned outer metavariables must not be unified by `tryCloseBeqBneFromHyp?` (no ill-typed
-- `False` proof assignment when `heq : a = ?y` is checked against `hne : (a == 0#64) = false`).
/-- error: bv_solve: all kernel tiers (0–5) failed to close the goal -/
#guard_msgs (substring := true) in
set_option proofLib.bv.useKernelSat false in
set_option proofLib.bv.useSmt false in
example (a : BitVec 64) (hne : (a == 0#64) = false) :
    ∃ y : BitVec 64, (a = y → False) := by
  refine ⟨?_, ?_⟩
  rotate_left
  · intro heq
    bv_solve
  · exact 1#64

/-! ## 4. Tier 2 `bv_bits` Context Pruning & Capped `grind` -/

/-- info: [bv_solve] closed by Tier 2 (bv_bits) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 40000 in
theorem test_bv_bits_extract_append_160_spatial (x : BitVec 16) :
    BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 0 8 x = x := by
  add_spatial_noise 160
  bv_solve

-- Standalone `bv_bits` also strips spatial hypotheses before running capped `grind`.
set_option maxHeartbeats 40000 in
theorem test_standalone_bv_bits_160_spatial (x : BitVec 32) :
    (x &&& 0xff#32) ||| (x &&& ~~~0xff#32) = x := by
  add_spatial_noise 160
  bv_bits

-- Unrelated `Bool` equalities that make zero bitwise progress skip `grind` inside `bv_bits`.
/-- error: bv_bits: Bool equality made no bitwise progress; skipping grind -/
#guard_msgs (substring := true) in
set_option maxHeartbeats 40000 in
example (a b c : BitVec 64) : ((a + b) == c) = true := by
  add_spatial_noise 160
  bv_bits

-- Pure 32-bit and 64-bit byte-swap `BitVec` bitwise extensionality goals under `bv_solve_fast`
-- (`useSat := false`, no `bv_kernel` fallback) must still close in Tier 2 (`bv_bits`).
theorem test_bswap32_bv_solve_fast (b0 b1 b2 b3 : BitVec 8) :
    let x := ((((b3.zeroExtend 32 <<< 24) ||| (b2.zeroExtend 32 <<< 16)) |||
               (b1.zeroExtend 32 <<< 8)) ||| b0.zeroExtend 32)
    (x.extractLsb' 0 8) ++ (x.extractLsb' 8 8) ++ (x.extractLsb' 16 8) ++ (x.extractLsb' 24 8) =
      ((((b0.zeroExtend 32 <<< 24) ||| (b1.zeroExtend 32 <<< 16)) |||
        (b2.zeroExtend 32 <<< 8)) ||| b3.zeroExtend 32) := by
  dsimp only
  bv_solve_fast

theorem test_neon_bswap64_bv_solve_fast (h : BitVec 64) :
    let lo8 := ((0#8 ++ h.extractLsb' 24 8) ++ (0#8 ++ h.extractLsb' 16 8)) ++
               ((0#8 ++ h.extractLsb' 8 8)  ++ (0#8 ++ h.extractLsb' 0 8))
    let hi8 := ((0#8 ++ h.extractLsb' 56 8) ++ (0#8 ++ h.extractLsb' 48 8)) ++
               ((0#8 ++ h.extractLsb' 40 8) ++ (0#8 ++ h.extractLsb' 32 8))
    let t4 (x : BitVec 64) := (0#16 ++ x.extractLsb' 16 16) ++ (0#16 ++ x.extractLsb' 0 16)
    let e4 (x : BitVec 64) := (0#16 ++ x.extractLsb' 48 16) ++ (0#16 ++ x.extractLsb' 32 16)
    let t2 (x : BitVec 64) := 0#32 ++ x.extractLsb' 0 32
    let e2 (x : BitVec 64) := 0#32 ++ x.extractLsb' 32 32
    (t2 (t4 lo8) <<< 56 ||| e2 (t4 lo8) <<< 48 |||
     t2 (e4 lo8) <<< 40 ||| e2 (e4 lo8) <<< 32 |||
     t2 (t4 hi8) <<< 24 ||| e2 (t4 hi8) <<< 16 |||
     t2 (e4 hi8) <<< 8  ||| e2 (e4 hi8)) =
      (h.extractLsb' 0 8) ++ (h.extractLsb' 8 8) ++
      (h.extractLsb' 16 8) ++ (h.extractLsb' 24 8) ++
      (h.extractLsb' 32 8) ++ (h.extractLsb' 40 8) ++
      (h.extractLsb' 48 8) ++ (h.extractLsb' 56 8) := by
  dsimp only
  bv_solve_fast

/-! ## 5. `BitVec.ofInt` Lowering & Bounded Multi-Branch `bvArithCore` -/

set_option maxHeartbeats 40000 in
theorem test_ofInt32_multi_branch_bv_arith (a b c d : BitVec 32)
    (ha : -10000 ≤ a.toInt ∧ a.toInt ≤ 10000)
    (hb : -10000 ≤ b.toInt ∧ b.toInt ≤ 10000)
    (hc : -10000 ≤ c.toInt ∧ c.toInt ≤ 10000)
    (hd : -10000 ≤ d.toInt ∧ d.toInt ≤ 10000) :
    (if a.toInt < b.toInt then a + c else b - d) =
      BitVec.ofInt 32 (if a.toInt < b.toInt then a.toInt + c.toInt else b.toInt - d.toInt) := by
  bv_arith

set_option maxHeartbeats 40000 in
theorem test_ofInt32_signed_offset_chain_bv_arith (a b c : BitVec 32)
    (ha : -5000 ≤ a.toInt ∧ a.toInt ≤ 5000)
    (hb : -5000 ≤ b.toInt ∧ b.toInt ≤ 5000)
    (_hc : -5000 ≤ c.toInt ∧ c.toInt ≤ 5000) :
    BitVec.ofInt 32 (a.toInt + b.toInt - c.toInt + 7) = a + b - c + 7#32 := by
  bv_arith

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 40000 in
theorem test_ofInt64_neg16_add_bv_solve (p : BitVec 64) :
    p + BitVec.ofInt 64 (-16) = p - 16#64 := by
  bv_solve

set_option maxHeartbeats 40000 in
theorem test_ofInt64_neg16_toNat_bv_arith (p : BitVec 64) (hp : 16 ≤ p.toNat) :
    (p + BitVec.ofInt 64 (-16)).toNat = p.toNat - 16 := by
  bv_arith

set_option maxHeartbeats 40000 in
theorem test_ofInt64_neg16_toNat_bv_solve (p : BitVec 64) (hp : 16 ≤ p.toNat) :
    (p + BitVec.ofInt 64 (-16)).toNat = p.toNat - 16 := by
  bv_solve

set_option maxHeartbeats 40000 in
theorem test_ofInt128_neg16_toNat_bv_arith (p : BitVec 128) (hp : 16 ≤ p.toNat) :
    (p + BitVec.ofInt 128 (-16)).toNat = p.toNat - 16 := by
  bv_arith

set_option maxHeartbeats 40000 in
theorem test_add_u64_two_compl_toNat_bv_arith (p : BitVec 64) (hp : 16 ≤ p.toNat) :
    (p + 18446744073709551600#64).toNat = p.toNat - 16 := by
  bv_arith

set_option maxHeartbeats 40000 in
theorem test_ofInt64_standalone_neg16_toNat_bv_arith :
    (BitVec.ofInt 64 (-16)).toNat = 2 ^ 64 - 16 := by
  bv_arith

set_option maxHeartbeats 40000 in
theorem test_ofInt64_symbolic_bv_arith (a b : BitVec 64) :
    BitVec.ofInt 64 (a.toInt + b.toInt) = a + b := by
  bv_arith

-- `BitVec.ofInt 32` goal with a 3-way branch ladder (8+ split leaves) closes via `omega`
-- inside `bv_arith` without burning sequential `grind` calls.
set_option maxHeartbeats 60000 in
theorem test_ofInt32_branch_ladder_bv_arith (e1 e2 : Int) (flag1 flag2 : Bool)
    (h1 : -1000 ≤ e1 ∧ e1 ≤ 1000) (h2 : -1000 ≤ e2 ∧ e2 ≤ 1000) :
    BitVec.ofInt 32
      ((if flag1 then e1 + 64 else e1 - 64) + (if flag2 then e2 else -e2)) =
    (if flag1 then BitVec.ofInt 32 e1 + 64#32 else BitVec.ofInt 32 e1 - 64#32) +
      (if flag2 then BitVec.ofInt 32 e2 else -BitVec.ofInt 32 e2) := by
  bv_arith

-- `bv_solve` closes the same `BitVec.ofInt 32` branch ladder cleanly under a tight cap.
set_option maxHeartbeats 80000 in
theorem test_ofInt32_branch_ladder_bv_solve (e1 e2 : Int) (flag1 flag2 : Bool)
    (h1 : -1000 ≤ e1 ∧ e1 ≤ 1000) (h2 : -1000 ≤ e2 ∧ e2 ≤ 1000) :
    BitVec.ofInt 32
      ((if flag1 then e1 + 64 else e1 - 64) + (if flag2 then e2 else -e2)) =
    (if flag1 then BitVec.ofInt 32 e1 + 64#32 else BitVec.ofInt 32 e1 - 64#32) +
      (if flag2 then BitVec.ofInt 32 e2 else -BitVec.ofInt 32 e2) := by
  bv_solve

-- Unsolvable multi-branch goal fails fast under `bv_solve` instead of burning sequential
-- `grind` calls across 8+ split branches.
/-- error: bv_solve: all kernel tiers (0–5) failed to close the goal -/
#guard_msgs (substring := true) in
set_option proofLib.bv.useKernelSat false in
set_option proofLib.bv.useSmt false in
set_option maxHeartbeats 120000 in
example (f : Int → Int) (a b c d : Bool) (x y : BitVec 32) :
    BitVec.ofInt 32
      ((if a then f x.toInt else 0) + (if b then f y.toInt else 1) +
       (if c then 2 else 3) + (if d then 4 else 5)) = x + y := by
  bv_solve

/-! ## 6. Axiom Hygiene Checks -/

/--
info: 'AtomSep.Testing.BvBitsPruneNormOfIntPerf.test_truncate_zeroExtend_160_spatial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_truncate_zeroExtend_160_spatial

/--
info: 'AtomSep.Testing.BvBitsPruneNormOfIntPerf.test_shiftLeft_zeroExtend_zero_mod_160_spatial' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms test_shiftLeft_zeroExtend_zero_mod_160_spatial

/--
info: 'AtomSep.Testing.BvBitsPruneNormOfIntPerf.test_beq_true_shift_160_spatial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_beq_true_shift_160_spatial

/--
info: 'AtomSep.Testing.BvBitsPruneNormOfIntPerf.test_beq_false_ne_160_spatial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_beq_false_ne_160_spatial

/--
info: 'AtomSep.Testing.BvBitsPruneNormOfIntPerf.test_bv_bits_extract_append_160_spatial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_bv_bits_extract_append_160_spatial

/--
info: 'AtomSep.Testing.BvBitsPruneNormOfIntPerf.test_ofInt32_branch_ladder_bv_arith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_ofInt32_branch_ladder_bv_arith

end AtomSep.Testing.BvBitsPruneNormOfIntPerf

end
