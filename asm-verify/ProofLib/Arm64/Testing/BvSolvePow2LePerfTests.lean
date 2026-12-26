/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Bytes
import ProofLib.Arm64
meta import Lean
meta import ProofLib.Core.BV.Solve

/-!
# Performance & Regression Tests for Power-of-Two `BitVec.mul` & LE Byte Reassembly in `bv_solve`

Covers:
1. Constant power-of-two `BitVec` multiplication (`bvMulPow2Simproc`) combined with shifted-nibble
   disjoint-OR lowering (`bvDisjointOrCore`) closing in Tier 1c under tight `maxHeartbeats`.
2. 4-byte (`BitVec 32`) and 2-byte (`BitVec 16`) little-endian shift-OR and 4-byte `++`
   reassembly (`extractLsb'`, `truncate`/`setWidth` of `v >>> k`, low-to-high, high-to-low,
   left- or right-associated, balanced, and `word32OfBytesLE`/`wordOfBytesLE`) closing in Tier 1.
3. 64-bit constant power-of-two, `1`, and `0` multiplication normalization (`1 <<< 60`,
   `BitVec.twoPow`, decimal literals, both operand orders) closing in Tier 1 with zero unary
   kernel reduction.
4. `AtomSep.BV.hasBitVecMulOp` predicate hygiene: constant power-of-two / zero / one / `allOnes`
   multiplications return `false` (without recursing into `BitVec.instMul`), whereas nonlinear
   `x * y` and non-power-of-two wide constants return `true` and do not defer to `bv_kernel`.
5. Width-parametric `BitVec w` and `bv_solve_fast` preservation under Tier 2 heartbeat caps.
6. Standard-axiom hygiene (`#print axioms`).
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.BvSolvePow2LePerf

/-! ## 1. Constant Power-of-Two Multiplication & Disjoint Nibble Packing -/

/-- info: [bv_solve] closed by Tier 1c (disjoint-OR bv_omega) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 30000 in
theorem test_decode_u16_bv4 (x0 x1 x2 x3 : BitVec 4) :
    ((BitVec.zeroExtend 16 x0 <<< 12) ||| (BitVec.zeroExtend 16 x1 <<< 8) |||
     (BitVec.zeroExtend 16 x2 <<< 4) ||| BitVec.zeroExtend 16 x3) =
      BitVec.zeroExtend 16 x0 * 4096#16 + BitVec.zeroExtend 16 x1 * 256#16 +
      BitVec.zeroExtend 16 x2 * 16#16 + BitVec.zeroExtend 16 x3 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1c (disjoint-OR bv_omega) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 30000 in
theorem test_decode_u16_bv8_lt (x0 x1 x2 x3 : BitVec 8)
    (_h0 : x0 < 16#8) (_h1 : x1 < 16#8) (_h2 : x2 < 16#8) (_h3 : x3 < 16#8) :
    ((BitVec.zeroExtend 16 x0 <<< 12) ||| (BitVec.zeroExtend 16 x1 <<< 8) |||
     (BitVec.zeroExtend 16 x2 <<< 4) ||| BitVec.zeroExtend 16 x3) =
      BitVec.zeroExtend 16 x0 * 4096#16 + BitVec.zeroExtend 16 x1 * 256#16 +
      BitVec.zeroExtend 16 x2 * 16#16 + BitVec.zeroExtend 16 x3 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1c (disjoint-OR bv_omega) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 30000 in
theorem test_decode_u16_bv4_rev_mul (x0 x1 x2 x3 : BitVec 4) :
    ((BitVec.zeroExtend 16 x0 <<< 12) ||| (BitVec.zeroExtend 16 x1 <<< 8) |||
     (BitVec.zeroExtend 16 x2 <<< 4) ||| BitVec.zeroExtend 16 x3) =
      4096#16 * BitVec.zeroExtend 16 x0 + 256#16 * BitVec.zeroExtend 16 x1 +
      16#16 * BitVec.zeroExtend 16 x2 + BitVec.zeroExtend 16 x3 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1c (disjoint-OR bv_omega) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 30000 in
theorem test_decode_u16_bv4_lo_to_hi (x0 x1 x2 x3 : BitVec 4) :
    (BitVec.zeroExtend 16 x3 ||| (BitVec.zeroExtend 16 x2 <<< 4) |||
     (BitVec.zeroExtend 16 x1 <<< 8) ||| (BitVec.zeroExtend 16 x0 <<< 12)) =
      BitVec.zeroExtend 16 x3 + BitVec.zeroExtend 16 x2 * 16#16 +
      BitVec.zeroExtend 16 x1 * 256#16 + BitVec.zeroExtend 16 x0 * 4096#16 := by
  bv_solve

/-! ## 2. 4-Byte & 2-Byte Little-Endian Reassembly -/

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_word32_extract_lo_to_hi_lassoc (v : BitVec 32) :
    BitVec.zeroExtend 32 (v.extractLsb' 0 8) |||
    (BitVec.zeroExtend 32 (v.extractLsb' 8 8) <<< 8) |||
    (BitVec.zeroExtend 32 (v.extractLsb' 16 8) <<< 16) |||
    (BitVec.zeroExtend 32 (v.extractLsb' 24 8) <<< 24) = v := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_word32_extract_hi_to_lo_lassoc (v : BitVec 32) :
    (BitVec.zeroExtend 32 (v.extractLsb' 24 8) <<< 24) |||
    (BitVec.zeroExtend 32 (v.extractLsb' 16 8) <<< 16) |||
    (BitVec.zeroExtend 32 (v.extractLsb' 8 8) <<< 8) |||
    BitVec.zeroExtend 32 (v.extractLsb' 0 8) = v := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_word32_extract_lo_to_hi_rassoc (v : BitVec 32) :
    BitVec.zeroExtend 32 (v.extractLsb' 0 8) |||
    ((BitVec.zeroExtend 32 (v.extractLsb' 8 8) <<< 8) |||
     ((BitVec.zeroExtend 32 (v.extractLsb' 16 8) <<< 16) |||
      (BitVec.zeroExtend 32 (v.extractLsb' 24 8) <<< 24))) = v := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_word32_truncate_shift_lassoc (v : BitVec 32) :
    BitVec.zeroExtend 32 (BitVec.truncate 8 v) |||
    (BitVec.zeroExtend 32 (BitVec.truncate 8 (v >>> 8)) <<< 8) |||
    (BitVec.zeroExtend 32 (BitVec.truncate 8 (v >>> 16)) <<< 16) |||
    (BitVec.zeroExtend 32 (BitVec.truncate 8 (v >>> 24)) <<< 24) = v := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_word32_setWidth_shift_hi_to_lo_rassoc (v : BitVec 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 8 (v >>> 24)) <<< 24) |||
    ((BitVec.setWidth 32 (BitVec.setWidth 8 (v >>> 16)) <<< 16) |||
     ((BitVec.setWidth 32 (BitVec.setWidth 8 (v >>> 8)) <<< 8) |||
      BitVec.setWidth 32 (BitVec.setWidth 8 v))) = v := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_word32_append_extract_lassoc (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_word32_append_extract_rassoc (v : BitVec 32) :
    v.extractLsb' 24 8 ++ (v.extractLsb' 16 8 ++ (v.extractLsb' 8 8 ++ v.extractLsb' 0 8)) = v := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_word32_append_extract_bal (v : BitVec 32) :
    (v.extractLsb' 24 8 ++ v.extractLsb' 16 8) ++ (v.extractLsb' 8 8 ++ v.extractLsb' 0 8) = v := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_word32OfBytesLE_leBytes32_direct (v : BitVec 32) :
    AsmCore.word32OfBytesLE (AsmCore.leBytes32 v) 0 = v := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_word32OfBytesLE_leBytes32_unfolded (v : BitVec 32) :
    AsmCore.word32OfBytesLE (AsmCore.leBytes32 v) 0 = v := by
  simp only [AsmCore.word32OfBytesLE, AsmCore.leBytes32, List.getD_cons_zero, List.getD_cons_succ]
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_wordOfBytesLE_leBytes32_direct (v : BitVec 32) :
    AsmCore.Obj.wordOfBytesLE (AsmCore.leBytes32 v) 0 = v := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_wordOfBytesLE_leBytes32_unfolded (v : BitVec 32) :
    AsmCore.Obj.wordOfBytesLE (AsmCore.leBytes32 v) 0 = v := by
  simp only [AsmCore.Obj.wordOfBytesLE, AsmCore.leBytes32, List.getD_cons_zero, List.getD_cons_succ]
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_word16_extract_lo_to_hi (v : BitVec 16) :
    BitVec.zeroExtend 16 (v.extractLsb' 0 8) |||
    (BitVec.zeroExtend 16 (v.extractLsb' 8 8) <<< 8) = v := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_word16_truncate_hi_to_lo (v : BitVec 16) :
    (BitVec.zeroExtend 16 (BitVec.truncate 8 (v >>> 8)) <<< 8) |||
    BitVec.zeroExtend 16 (BitVec.truncate 8 v) = v := by
  bv_solve

/-! ## 3. 64-Bit Constant Power-of-Two, `1`, and `0` Multiplication -/

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_mul_pow2_64_rhs (x : BitVec 64) :
    x * BitVec.ofNat 64 (1 <<< 60) = x <<< 60 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_mul_pow2_64_lhs (x : BitVec 64) :
    BitVec.ofNat 64 (1 <<< 60) * x = x <<< 60 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_mul_pow2_64_numeral (x : BitVec 64) :
    x * 1152921504606846976#64 = x <<< 60 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_mul_twoPow_64 (x : BitVec 64) :
    x * BitVec.twoPow 64 60 = x <<< 60 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_mul_one_rhs_64 (x : BitVec 64) : x * 1#64 = x := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_mul_one_lhs_64 (x : BitVec 64) : 1#64 * x = x := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_mul_zero_rhs_64 (x : BitVec 64) : x * 0#64 = 0#64 := by
  bv_solve

/-- info: [bv_solve] closed by Tier 1 (bv_norm) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 15000 in
theorem test_mul_zero_lhs_64 (x : BitVec 64) : 0#64 * x = 0#64 := by
  bv_solve

/-! ## 4. `hasBitVecMulOp` Predicate & Nonlinear Non-Deferral Checks -/

/-- Direct `MetaM` check that `hasBitVecMulOp` ignores power-of-two / `0` / `1` / `allOnes`
    constant multiplications while still returning `true` for nonlinear `x * y`, nested
    `(x * y) * 16#64`, and non-power-of-two wide constants. -/
theorem test_hasBitVecMulOp_predicate (_x _y : BitVec 64) : True := by
  run_tac do
    let lctx ← Lean.getLCtx
    let xE := Lean.mkFVar (lctx.findFromUserName? `_x).get!.fvarId
    let yE := Lean.mkFVar (lctx.findFromUserName? `_y).get!.fvarId
    let bv64 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 64)
    let c4096 ← Lean.Meta.mkNumeral bv64 4096
    let c0 ← Lean.Meta.mkNumeral bv64 0
    let c1 ← Lean.Meta.mkNumeral bv64 1
    let cPow60 := Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 64)
      (← Lean.Meta.mkAppM ``HShiftLeft.hShiftLeft #[Lean.mkNatLit 1, Lean.mkNatLit 60])
    let cTwoPow := Lean.mkApp2 (Lean.mkConst ``BitVec.twoPow) (Lean.mkNatLit 64) (Lean.mkNatLit 60)
    let cZero := Lean.mkApp (Lean.mkConst ``BitVec.zero) (Lean.mkNatLit 64)
    let cAllOnes := Lean.mkApp (Lean.mkConst ``BitVec.allOnes) (Lean.mkNatLit 64)
    let cInv ← Lean.Meta.mkNumeral bv64 0x6db6db6db6db6db7
    let checkFalse (label : String) (e : Lean.Expr) : Lean.Meta.MetaM Unit := do
      if AtomSep.BV.hasBitVecMulOp e then
        throwError "expected hasBitVecMulOp = false on {label}, got true"
    let checkTrue (label : String) (e : Lean.Expr) : Lean.Meta.MetaM Unit := do
      if !AtomSep.BV.hasBitVecMulOp e then
        throwError "expected hasBitVecMulOp = true on {label}, got false"
    checkFalse "x * 4096#64" (← Lean.Meta.mkAppM ``HMul.hMul #[xE, c4096])
    checkFalse "4096#64 * x" (← Lean.Meta.mkAppM ``HMul.hMul #[c4096, xE])
    checkFalse "x * 0#64" (← Lean.Meta.mkAppM ``HMul.hMul #[xE, c0])
    checkFalse "1#64 * x" (← Lean.Meta.mkAppM ``HMul.hMul #[c1, xE])
    checkFalse "x * (1 <<< 60)" (← Lean.Meta.mkAppM ``HMul.hMul #[xE, cPow60])
    checkFalse "x * twoPow 64 60" (← Lean.Meta.mkAppM ``HMul.hMul #[xE, cTwoPow])
    checkFalse "x * zero 64" (← Lean.Meta.mkAppM ``HMul.hMul #[xE, cZero])
    checkFalse "x * allOnes 64" (← Lean.Meta.mkAppM ``HMul.hMul #[xE, cAllOnes])
    let xy ← Lean.Meta.mkAppM ``HMul.hMul #[xE, yE]
    checkTrue "x * y" xy
    checkTrue "(x * y) * 4096#64" (← Lean.Meta.mkAppM ``HMul.hMul #[xy, c4096])
    checkTrue "x * 0x6db6db6db6db6db7#64" (← Lean.Meta.mkAppM ``HMul.hMul #[xE, cInv])
  trivial

-- Nonlinear `x * y` combined with bitwise `|||` must NOT defer past Tier 3b to `bv_kernel`.
/-- info: [bv_solve] closed by Tier 3b (pruned bv_omega/grind) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
set_option maxHeartbeats 40000 in
theorem test_nonlinear_mul_bitwise_no_kernel_defer (x y : BitVec 64) :
    ((x * y) ||| 0#64) = y * x := by
  bv_solve

/-! ## 5. Width-Parametric & `bv_solve_fast` Preservation -/

/-- info: [bv_solve] closed by Tier 2 (bv_bits) -/
#guard_msgs (substring := true) in
set_option proofLib.bv.trace true in
theorem test_width_parametric_bv_bits {w : Nat} (x y : BitVec w) :
    (x &&& y) ||| (x &&& ~~~y) = x := by
  bv_solve

theorem test_word32_reassemble_bv_solve_fast (v : BitVec 32) :
    BitVec.zeroExtend 32 (v.extractLsb' 0 8) |||
    (BitVec.zeroExtend 32 (v.extractLsb' 8 8) <<< 8) |||
    (BitVec.zeroExtend 32 (v.extractLsb' 16 8) <<< 16) |||
    (BitVec.zeroExtend 32 (v.extractLsb' 24 8) <<< 24) = v := by
  bv_solve_fast

/-- Disjoint-OR + large 32-bit constant addition (`0x38000000#32`): ensures `tryProveAndZero`
    uses non-`rfl` `BitVec.toNat_*` wrappers so kernel checking stays shallow at default
    `maxRecDepth` without unrolling large constants in unary. -/
theorem test_disjoint_or_large_const_add (signBit : BitVec 1) (exp : BitVec 5)
    (frac : BitVec 10) (he0 : exp ≠ 0#5) (he31 : exp ≠ 31#5) :
    ((((frac.zeroExtend 32 <<< 13) ||| (exp.zeroExtend 32 <<< 23)) + 0x38000000#32) |||
      (signBit.zeroExtend 32 <<< 31)) =
      (signBit.zeroExtend 32 <<< 31) |||
      ((exp.zeroExtend 32 + 112#32) <<< 23) |||
      (frac.zeroExtend 32 <<< 13) := by
  have he0' : exp.toNat ≠ 0 := by intro h; apply he0; bv_omega
  have he31' : exp.toNat ≠ 31 := by intro h; apply he31; bv_omega
  have _hs := signBit.isLt; have _he := exp.isLt; have _hf := frac.isLt
  bv_solve

/-- Big-endian 4-byte shift-OR chain wrapped in `truncate 32 ∘ zeroExtend 64` against a
    `BitVec.ofNat 32` byte-sum: ensures `minShiftLeftAlign?` sees through `setWidth` /
    `zeroExtend` / `truncate` wrappers and closes via disjoint-OR arithmetic. -/
theorem test_u32_be_shift_or_to_ofNat (b0 b1 b2 b3 : BitVec 8) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64
                    (BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b0 <<< 24)) |||
                        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b1 <<< 16))) |||
                  BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 8))) |||
            BitVec.zeroExtend 64 b3))) =
      BitVec.ofNat 32 (b3.toNat + 256 * b2.toNat + 65536 * b1.toNat + 16777216 * b0.toNat) := by
  bv_solve

/-- Standalone `bv_disjoint_or` (`fastOnly := false`) preserves top-down order so `bv_bits`
    disjointness probes see pure `|||` trees before inner shifts rewrite to `+`. -/
theorem test_u32_be_standalone_bv_disjoint_or (b0 b1 b2 b3 : BitVec 8) :
    BitVec.truncate 32
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64
                    (BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b0 <<< 24)) |||
                        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b1 <<< 16))) |||
                  BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b2 <<< 8))) |||
            BitVec.zeroExtend 64 b3))) =
      BitVec.ofNat 32 (b3.toNat + 256 * b2.toNat + 65536 * b1.toNat + 16777216 * b0.toNat) := by
  simp only [bv_norm]
  bv_disjoint_or
  bv_omega

/-! ## 6. Axiom Hygiene Checks -/

/--
info: 'AtomSep.Testing.BvSolvePow2LePerf.test_decode_u16_bv4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms test_decode_u16_bv4

/--
info: 'AtomSep.Testing.BvSolvePow2LePerf.test_word32_extract_lo_to_hi_lassoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms test_word32_extract_lo_to_hi_lassoc

/--
info: 'AtomSep.Testing.BvSolvePow2LePerf.test_mul_pow2_64_rhs' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms test_mul_pow2_64_rhs

end AtomSep.Testing.BvSolvePow2LePerf

end
