/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5Encaps1DecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import

import ProofLib.Arm64.Sep.Tactics
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Common.FastSep

/-!
# ProofLib V5 Verification of `mlkem768::incremental::encapsulate1_serialized` Phase 5 (`b192..b230` -> `b231`)

Proves the complete Phase 5 sub-CFG of `mlkemV5Encaps1_l1`:
1. `b192` + `b193` (ops `0..7`): spills `e2` from `alloca 0 + [0x10d0..0x12d0)` into
   `e2SpillSlots` at `[0x500..0x720)` (leaving `0x6e0` and `0x700` untouched).
2. `b193` (op `8`): calls `memset(alloca 0 + 0x8b0, 0, 0x600)` to zero `u[0..2]`.
3. `b193` (ops `9..52`) + `b194..b230`: 3-row loop computing
   `u[i] = Barrett(e1[i] + MontMul(neonInvNttMontgomery16 (∑_k nttMul A^T[i][k] rHat[k]), 1441))`
   stored at `alloca 0 + [0x8b0..0xeb0)`, exiting to `b231 []`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option linter.unusedVariables false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5DotInvNtt
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64.Process (ProcessOutcome)
open AsmCore (leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open AtomSep (Dfrac SepProp Entails emp ptsTo ptsTo_append)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.MlKemV5Encaps1Decomp (mlkemV5Encaps1_l1)
open LibsignalBinary.Generated.Crypto (
  libcrux_ml_kem_cst16_off1b0Atom libcrux_ml_kem_cst16_off1c0Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  SymVal SymBuf SymBufsMatch symBases lookupNat symEnvGet
  addPtrU64 symBufLoad symBufStore stepMlKemPure stepMlKemOp stepMlKemOps stepMlKemOpsFast
  stepMlKemOpsFast_eq stepMlKemOpsFast_append stepMlKemOpsFast_preserves_bases
  symBufsMatch_nil symBufsMatch_nil_elim symBufsMatch_cons symBufsMatch_cons_elim
  envGetList_map_symVal
  bufFuncMReaches_of_stepMlKemOpsFast bufReaches_br_of_stepMlKemOpsFast
  bufReaches_condBr_of_stepMlKemOpsFast keptAllocaPlan bufReaches_keptAllocaPlan
  arm64WpFuncM_of_stepMlKemOpsFast evalPromotedOps_append_bind
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  zetaAtom poly16VecBytes poly16VecBytes_length vecs128BytesFrom e2RevBytesFrom e2RevBytesFrom_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase (
  zeroPoly16 polyVec128_zeroPoly16 polyAdd16_zero_left
  nttMulPreVecs nttMulPostVecs nttMulIterVecs nttMulIterVecs_eq_polyVec128
  simdAdd8h_polyVec128 zetaTableAt_ne_0x8000
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase (
  invNttNormOut16 invNttNormOut16_spec postInvNtt_vec_eq cst1b0Val cst1c0Val
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (
  hwBarrett8h hwBarrett8h_eq hwMontMulVec8h hwMontMulTwisted8h hwZetaTblLayer2 hwInvNttLayer2Pair
  hwZetaTblLayer4 hwInvNttLayer4Pair neonInvNttStage16_size
  polyVec128_invNttStage2 polyVec128_invNttStage4
  Vec32 hwStage3 hwStage4 hwStage5 hwStage6 hwStage7 hwStage8Barrett
  hwInvNttTailVecs hwInvNttFull_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdRev64_4s simdUzp1_4s simdZip1_2d simdZip2_2d simdIns16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 zeroPoly polyAdd vecDotNtt polyInvNtt
  neonBarrettReduce16 neonPolyNttMul16 neonInvNttStage16 neonInvNttMontgomery16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  PolyVec128 dup8x16 lane16 ext_lane16 lane16_polyVec128 lane16_dup8x16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (simdMontMul8h lane16_simdMontMul8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv polyAdd16 neonVecDotNtt3_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  neonPolyInvNttFromMontInv16 simdBarrett8h simdBarrett8h_eq_mla
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdMla8h simdSshr8h
  lane16_simdSub8h lane16_simdSshr8h lane16_simdSqdmulh8h lane16_simdMul8h
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s
  simdExt16b simdTbl16b simdSmull4s simdSmlal4s
)

/-! ## 1. Public Interface Contracts & Pure Specification -/

/-- External `memset` contract at `(sym := 1, ccId := 1)` for 1536-byte full-ownership zeroing
    of `u[0..2]` at `ab 0 + 0x8b0`. -/
@[expose] def Encaps1Memset1536Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (dstBs : List (BitVec 8)),
    dstBs.length = 1536 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 1 1 spec ∧
      (∀ dst : BitVec 64,
        dst.toNat + 1536 ≤ 2 ^ 64 →
        ptsTo dst .full dstBs ⊢
          spec.pre [.int .w64 dst, .int .w64 0#64, .int .w64 1536#64]) ∧
      (∀ dst : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 0#64, .int .w64 1536#64] rets ⊢
          ptsTo dst .full (List.replicate 1536 0#8) ∗ ⌜∃ rv, rets = [rv]⌝)

/-- Three-term NEON NTT dot product accumulator (`((a0·r0) + (a1·r1)) + (a2·r2)`). -/
@[expose] def dot3Poly16 (a0 a1 a2 r0 r1 r2 : Poly16) : Poly16 :=
  polyAdd16 (polyAdd16 (neonPolyNttMul16 a0 r0) (neonPolyNttMul16 a1 r1)) (neonPolyNttMul16 a2 r2)

/-- Pure `Poly16` computed by Phase 5 for one row `i` of `u = InvNTT(A^T · rHat) + e1`. -/
@[expose] def encaps1Phase5U (a0 a1 a2 r0 r1 r2 e1 : Poly16) : Poly16 :=
  (polyAdd16 (neonPolyInvNttFromMontInv16 (dot3Poly16 a0 a1 a2 r0 r1 r2)) e1).map neonBarrettReduce16

/-- Pure functional correctness bridge from `encaps1Phase5U` to `encaps1SerTriple`'s `uVec` row:
    `PolyBounded16 1664` and `PolyRepresents ... (polyAdd (polyInvNtt (vecDotNtt 3 aRow rHat)) fe1)`. -/
theorem encaps1Phase5U_spec
    {a0 a1 a2 r0 r1 r2 e1 : Poly16} {aRow rHat : Array Poly} {fe1 : Poly}
    (ha0_b : PolyBounded16 4095 a0) (ha1_b : PolyBounded16 4095 a1) (ha2_b : PolyBounded16 4095 a2)
    (hr0_b : PolyBounded16 4095 r0) (hr1_b : PolyBounded16 4095 r1) (hr2_b : PolyBounded16 4095 r2)
    (ha0_r : PolyRepresents a0 (aRow.getD 0 zeroPoly))
    (ha1_r : PolyRepresents a1 (aRow.getD 1 zeroPoly))
    (ha2_r : PolyRepresents a2 (aRow.getD 2 zeroPoly))
    (hr0_r : PolyRepresents r0 (rHat.getD 0 zeroPoly))
    (hr1_r : PolyRepresents r1 (rHat.getD 1 zeroPoly))
    (hr2_r : PolyRepresents r2 (rHat.getD 2 zeroPoly))
    (he1_b : PolyBounded16 2 e1) (he1_r : PolyRepresents e1 fe1) :
    PolyBounded16 1664 (encaps1Phase5U a0 a1 a2 r0 r1 r2 e1) ∧
    PolyRepresents (encaps1Phase5U a0 a1 a2 r0 r1 r2 e1)
      (polyAdd (polyInvNtt (vecDotNtt 3 aRow rHat)) fe1) := by
  have hdot := neonVecDotNtt3_spec ha0_b ha1_b ha2_b hr0_b hr1_b hr2_b
    ha0_r ha1_r ha2_r hr0_r hr1_r hr2_r
  exact invNttNormOut16_spec hdot.1 hdot.2 he1_b he1_r

/-! ## 2. Pure Byte-Slice, Rodata, & `SymBuf` Helpers -/

private theorem checkMem2Reg_encaps1Plan :
    checkMem2Reg mlkemV5Encaps1_l1 (keptAllocaPlan 16896) = true := by decide

private abbrev blk194 : V4Block := mlkemV5Encaps1_l1.blocks[194]!
private abbrev blk195 : V4Block := mlkemV5Encaps1_l1.blocks[195]!
private abbrev blk196 : V4Block := mlkemV5Encaps1_l1.blocks[196]!
private abbrev blk197 : V4Block := mlkemV5Encaps1_l1.blocks[197]!
private abbrev blk198 : V4Block := mlkemV5Encaps1_l1.blocks[198]!
private abbrev blk199 : V4Block := mlkemV5Encaps1_l1.blocks[199]!
private abbrev blk200 : V4Block := mlkemV5Encaps1_l1.blocks[200]!
private abbrev blk201 : V4Block := mlkemV5Encaps1_l1.blocks[201]!
private abbrev blk202 : V4Block := mlkemV5Encaps1_l1.blocks[202]!
private theorem hBlk194 : mlkemV5Encaps1_l1.blocks[194]? = some blk194 := rfl
private theorem hBlk195 : mlkemV5Encaps1_l1.blocks[195]? = some blk195 := rfl
private theorem hBlk196 : mlkemV5Encaps1_l1.blocks[196]? = some blk196 := rfl
private theorem hBlk197 : mlkemV5Encaps1_l1.blocks[197]? = some blk197 := rfl
private theorem hBlk198 : mlkemV5Encaps1_l1.blocks[198]? = some blk198 := rfl
private theorem hBlk199 : mlkemV5Encaps1_l1.blocks[199]? = some blk199 := rfl
private theorem hBlk200 : mlkemV5Encaps1_l1.blocks[200]? = some blk200 := rfl
private theorem hBlk201 : mlkemV5Encaps1_l1.blocks[201]? = some blk201 := rfl
private theorem hBlk202 : mlkemV5Encaps1_l1.blocks[202]? = some blk202 := rfl

private theorem list_split2 {α : Type} (l : List α) (a : Nat) : l = l.take a ++ l.drop a :=
  (List.take_append_drop a l).symm

private theorem list_split3 {α : Type} (l : List α) (a b : Nat) :
    l = l.take a ++ ((l.drop a).take b ++ l.drop (a + b)) := by
  have h1 : (l.drop a).take b ++ l.drop (a + b) = l.drop a := by
    rw [show l.drop (a + b) = (l.drop a).drop b by rw [List.drop_drop], List.take_append_drop]
  rw [h1, List.take_append_drop]

private theorem list_split5 {α : Type} (l : List α) (a b c d : Nat) :
    l = l.take a ++ ((l.drop a).take b ++ (((l.drop (a + b)).take c) ++
      (((l.drop (a + b + c)).take d) ++ l.drop (a + b + c + d)))) := by
  have h1 : (l.drop (a + b + c)).take d ++ l.drop (a + b + c + d) = l.drop (a + b + c) := by
    rw [show l.drop (a + b + c + d) = (l.drop (a + b + c)).drop d by rw [List.drop_drop], List.take_append_drop]
  have h2 : (l.drop (a + b)).take c ++ l.drop (a + b + c) = l.drop (a + b) := by
    rw [show l.drop (a + b + c) = (l.drop (a + b)).drop c by rw [List.drop_drop], List.take_append_drop]
  have h3 : (l.drop a).take b ++ l.drop (a + b) = l.drop a := by
    rw [show l.drop (a + b) = (l.drop a).drop b by rw [List.drop_drop], List.take_append_drop]
  rw [h1, h2, h3, List.take_append_drop]

private theorem blk196_ops : blk196.ops =
    [.pure (.const .w64 18446744073709551610#64) [], .pure (.bin .add .w64) [5, 0], .load .w16 0,
     .pure (.zext .w16 .w64) [0], .pure (.trunc .w64 .w32) [0], .pure (.const .w32 32768#32) [],
     .pure (.bin .sub .w32) [1, 0], .pure (.const .w32 0#32) [], .pure (.cmp .slt .w32) [1, 0],
     .pure (.cmp .eq .w32) [2, 1], .pure (.cmp .uge .w32) [5, 4], .pure (.ovf .subS .w32) [6, 5]] := rfl
private theorem blk196_term : blk196.term = .condBr 2 241 [] 197
    [38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 8, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] := rfl
private theorem blk197_ops : blk197.ops =
    [.pure (.const .w64 18446744073709551614#64) [], .pure (.bin .add .w64) [5, 0], .load .w16 0,
     .pure (.zext .w16 .w64) [0], .pure (.trunc .w64 .w32) [0], .pure (.const .w32 32768#32) [],
     .pure (.bin .sub .w32) [1, 0], .pure (.const .w32 0#32) [], .pure (.cmp .slt .w32) [1, 0],
     .pure (.cmp .eq .w32) [2, 1], .pure (.cmp .uge .w32) [5, 4], .pure (.ovf .subS .w32) [6, 5]] := rfl
private theorem blk197_term : blk197.term = .condBr 2 242 [] 198
    [39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 8, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12] := rfl
private theorem blk198_ops : blk198.ops =
    [.pure (.const .w64 18446744073709551612#64) [], .pure (.bin .add .w64) [5, 0], .load .w16 0,
     .pure (.zext .w16 .w64) [0], .pure (.trunc .w64 .w32) [0], .pure (.const .w32 32768#32) [],
     .pure (.bin .sub .w32) [1, 0], .pure (.const .w32 0#32) [], .pure (.cmp .slt .w32) [1, 0],
     .pure (.cmp .eq .w32) [2, 1], .pure (.cmp .uge .w32) [5, 4], .pure (.ovf .subS .w32) [6, 5]] := rfl
private theorem blk198_term : blk198.term = .condBr 2 243 [] 199
    [40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 8] := rfl
private theorem blk199_ops : blk199.ops =
    [.pure (.const .w64 8#64) [], .pure (.bin .add .w64) [6, 0], .load .w16 7,
     .pure (.zext .w16 .w64) [0], .pure (.trunc .w64 .w32) [0], .pure (.const .w32 32768#32) [],
     .pure (.bin .sub .w32) [1, 0], .pure (.const .w32 0#32) [], .pure (.cmp .slt .w32) [1, 0],
     .pure (.cmp .eq .w32) [2, 1], .pure (.cmp .uge .w32) [5, 4], .pure (.ovf .subS .w32) [6, 5]] := rfl
private theorem blk199_term : blk199.term = .condBr 2 244 [] 200
    [41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 8, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 10, 16, 15, 14, 13, 12] := rfl
private theorem blk200_take11 : blk200.ops.take 11 =
    [.pure (.bin .add .w64) [10, 22], .pure (.bin .add .w64) [22, 23], .pure (.bin .add .w64) [23, 24],
     .load .w128 0, .load .w128 3, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [5, 0],
     .load .w128 0, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [7, 0], .load .w128 0] := rfl
private theorem blk200_drop87 : blk200.ops.drop 87 =
    [.store .w128 38 1, .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [39, 0], .store .w128 0 2, .pure .boolNot [32]] := rfl
private theorem blk200_term : blk200.term = .condBr 0 196
    [120, 119, 118, 117, 116, 115, 114, 113, 38, 111, 110, 107, 106, 105, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91] 201
    [120, 119, 118, 117, 116, 115, 114, 113, 110, 107, 106, 105, 103, 78, 102, 101, 77, 100, 99, 98, 97, 96, 94, 93, 92, 91] := rfl
private theorem blk201_term : blk201.term = .br 202
    [196, 195, 194, 193, 192, 191, 190, 189, 188, 187, 186, 185, 184, 105, 183, 102, 148, 182, 181, 0, 1, 180, 136, 162, 154, 178, 177, 176, 175, 174, 173, 172, 171] := rfl
private theorem blk202_term : blk202.term = .condBr 0 195
    [123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 106, 105, 99, 98, 97, 96, 95, 94, 93, 92, 91] 203
    [123, 122, 121, 120, 119, 118, 116, 115, 114, 113, 112, 111, 109, 106, 105, 102, 98, 97, 96, 95, 94, 93, 92, 91] := rfl
private theorem blk201_ops_split : blk201.ops = blk201.ops.take 64 ++ ((blk201.ops.drop 64).take 64 ++ blk201.ops.drop 128) := by
  have h := list_split3 blk201.ops 64 64; rw [show (64 : Nat) + 64 = 128 by decide] at h; exact h
private theorem blk202_ops_split : blk202.ops = blk202.ops.take 55 ++ blk202.ops.drop 55 := list_split2 blk202.ops 55

private theorem encodeLE_w128_eq (v : BitVec 128) : Val.encodeLE .w128 (.v128 v) = leBytes128 v := rfl

private theorem chunk16_eq_encodeLE (bs : List (BitVec 8)) (off : Nat) (h : off + 16 ≤ bs.length) :
    (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 (word128OfBytesLE bs off)) := by
  rw [encodeLE_w128_eq, AtomSep.Pure.leBytes128_word128OfBytesLE h]

private theorem take16_mul_eq_of_chunks {a b : List (BitVec 8)} :
    ∀ (n base : Nat), base + 16 * n ≤ a.length → base + 16 * n ≤ b.length →
      (∀ k < n, (a.drop (base + 16 * k)).take 16 = (b.drop (base + 16 * k)).take 16) →
      (a.drop base).take (16 * n) = (b.drop base).take (16 * n)
  | 0, _, _, _, _ => by simp
  | n + 1, base, ha, hb, h => by
      have h0 := h 0 (Nat.zero_lt_succ n); simp only [Nat.mul_zero, Nat.add_zero] at h0
      have hrest := take16_mul_eq_of_chunks (a := a) (b := b) n (base + 16) (by omega) (by omega)
        (fun k hk => by have hk' := h (k + 1) (by omega); rwa [show base + 16 * (k + 1) = base + 16 + 16 * k by omega] at hk')
      have hsp : ∀ xs : List (BitVec 8), (xs.drop base).take (16 * (n + 1)) =
          (xs.drop base).take 16 ++ (xs.drop (base + 16)).take (16 * n) := fun xs => by
        rw [show 16 * (n + 1) = 16 + 16 * n by omega, List.take_add, List.drop_drop, Nat.add_comm base 16]
      rw [hsp a, hsp b, h0, hrest]

private theorem list_eq_of_chunks16 {a b : List (BitVec 8)} {n : Nat}
    (ha : a.length = 16 * n) (hb : b.length = 16 * n)
    (h : ∀ k < n, (a.drop (16 * k)).take 16 = (b.drop (16 * k)).take 16) : a = b := by
  have hEq := take16_mul_eq_of_chunks (a := a) (b := b) n 0 (by omega) (by omega) (by simpa using h)
  rw [List.drop_zero, List.drop_zero, ← ha, List.take_length, ha, ← hb, List.take_length] at hEq
  exact hEq

private theorem vecs128BytesFrom_chunk16 (vecs : Fin 32 → BitVec 128) :
    ∀ (n k0 j : Nat), j < n →
      ((vecs128BytesFrom vecs k0 n).drop (16 * j)).take 16 =
        Val.encodeLE .w128 (.v128 (vecs ⟨(k0 + j) % 32, Nat.mod_lt _ (by decide)⟩))
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ + 1, k0, 0, _ => by
      dsimp only [vecs128BytesFrom]
      simp only [Nat.mul_zero, Nat.add_zero, List.drop_zero]
      rw [List.take_left' (AtomSep.length_leBytes128 _), encodeLE_w128_eq]
  | n + 1, k0, j + 1, hj => by
      dsimp only [vecs128BytesFrom]
      have hlen : (leBytes128 (vecs ⟨k0 % 32, Nat.mod_lt _ (by decide)⟩)).length = 16 := AtomSep.length_leBytes128 _
      rw [show 16 * (j + 1) = 16 + 16 * j by omega, ← List.drop_drop, List.drop_left' hlen]
      have ih := vecs128BytesFrom_chunk16 vecs n (k0 + 1) j (by omega)
      rwa [show k0 + 1 + j = k0 + (j + 1) by omega] at ih

private theorem poly16VecBytes_chunk16 (p : Poly16) {j : Nat} (hj : j < 32) :
    ((poly16VecBytes p).drop (16 * j)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨j, hj⟩)) := by
  have h := vecs128BytesFrom_chunk16 (PolyVec128 p) 32 0 j hj
  simp only [Nat.zero_add, Nat.mod_eq_of_lt hj] at h; exact h

private theorem slice512_eq_poly16VecBytes {bs : List (BitVec 8)} {base : Nat} {p : Poly16}
    (hlen : base + 512 ≤ bs.length)
    (h : ∀ j (hj : j < 32), (bs.drop (base + 16 * j)).take 16 =
      Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨j, hj⟩))) :
    (bs.drop base).take 512 = poly16VecBytes p := by
  have hEq := take16_mul_eq_of_chunks (a := bs.drop base) (b := poly16VecBytes p) 32 0
    (by simp [List.length_drop]; omega) (by simp [poly16VecBytes_length])
    (fun k hk => by simp only [Nat.zero_add, List.drop_drop]; rw [h k hk, poly16VecBytes_chunk16 p hk])
  simp only [List.drop_zero, show 16 * 32 = 512 by decide] at hEq
  rw [hEq, List.take_of_length_le (by simp [poly16VecBytes_length])]

private theorem word128_of_slice512 {bs : List (BitVec 8)} {base : Nat} {p : Poly16}
    (hlen : base + 512 ≤ bs.length) (hSlice : (bs.drop base).take 512 = poly16VecBytes p)
    {j : Nat} (hj : j < 32) :
    word128OfBytesLE bs (base + 16 * j) = PolyVec128 p ⟨j, hj⟩ := by
  have h1 : (bs.drop (base + 16 * j)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p ⟨j, hj⟩)) := by
    have hsub : (((bs.drop base).take 512).drop (16 * j)).take 16 = (bs.drop (base + 16 * j)).take 16 := by
      rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]
    rw [← hsub, hSlice]; exact poly16VecBytes_chunk16 p hj
  rw [chunk16_eq_encodeLE bs (base + 16 * j) (by omega)] at h1
  have h2 : leBytes128 (word128OfBytesLE bs (base + 16 * j)) = leBytes128 (PolyVec128 p ⟨j, hj⟩) := h1
  exact (AtomSep.Pure.word128OfBytesLE_leBytes128 _).symm.trans <|
    (congrArg (fun l => word128OfBytesLE l 0) h2).trans (AtomSep.Pure.word128OfBytesLE_leBytes128 _)

private theorem word128_chunk_of_slice512 {bs : List (BitVec 8)} {base idx j : Nat} {p : Poly16}
    (hlen : base + 512 ≤ bs.length) (hSlice : (bs.drop base).take 512 = poly16VecBytes p)
    (hj : j < 32) (hIdx : 16 * idx = base + 16 * j) :
    word128OfBytesLE bs (16 * idx) = PolyVec128 p ⟨j, hj⟩ := by
  rw [hIdx]; exact word128_of_slice512 hlen hSlice hj

private theorem poly16VecBytes_zeroPoly16 : poly16VecBytes zeroPoly16 = List.replicate 512 0#8 := by
  have h := slice512_eq_poly16VecBytes (bs := List.replicate 512 0#8) (base := 0) (p := zeroPoly16)
    (by rw [List.length_replicate]) (fun j hj => by
      rw [polyVec128_zeroPoly16]
      have h0 : Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 0#8 := by decide
      rw [h0, Nat.zero_add, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)])
  rw [List.drop_zero, List.take_of_length_le (by rw [List.length_replicate])] at h
  exact h.symm

private theorem zetaAtom_bytes_len : zetaAtom.bytes.length = 256 := Ntt1024Rodata.zetaAtom_bytes_len
private theorem zeta_decodeLE_w16_fin (idx : Fin 128) :
    Val.decodeLE .w16 ((zetaAtom.bytes.drop (2 * idx.val)).take 2) = .int .w16 (zetaTableAt idx.val) := by
  revert idx; decide +kernel
private theorem zeta_decodeLE_w64_fin (c : Fin 16) :
    Val.decodeLE .w64 ((zetaAtom.bytes.drop (248 - 8 * c.val)).take 8) =
      .int .w64 (word64OfBytesLE zetaAtom.bytes (248 - 8 * c.val)) := by revert c; decide +kernel
private theorem zeta_decodeLE_w32_fin (c : Fin 16) :
    Val.decodeLE .w32 ((zetaAtom.bytes.drop (124 - 4 * c.val)).take 4) =
      .int .w32 (word32OfBytesLE zetaAtom.bytes (124 - 4 * c.val)) := by revert c; decide +kernel
private theorem cst1b0_bytes_eq : libcrux_ml_kem_cst16_off1b0Atom.bytes = leBytes128 cst1b0Val := by decide
private theorem cst1c0_bytes_eq : libcrux_ml_kem_cst16_off1c0Atom.bytes = leBytes128 cst1c0Val := by decide

private theorem ptsTo_split_at (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (k : Nat) (hk : k ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs = (ptsTo base dq (bs.take k) ∗ ptsTo (base + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have hLen : (bs.take k).length = k := List.length_take_of_le hk
  conv_lhs => rw [← List.take_append_drop k bs]
  rw [ptsTo_append (by rw [hLen, List.length_drop]; omega), hLen]

private theorem ptsTo_split_mid (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off len : Nat) (hBound : off + len ≤ bs.length) (hMax : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
       ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len))) := by
  rw [ptsTo_split_at base dq bs off (by omega) hMax]
  rw [ptsTo_split_at (base + BitVec.ofNat 64 off) dq (bs.drop off) len
    (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega)]
  rw [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem splice_ptsTo_eq (base : BitVec 64) (dq : Dfrac) (bs mid : List (BitVec 8))
    (off len : Nat) (hBound : off + len ≤ bs.length) (hMid : mid.length = len) (hMax : bs.length ≤ 2 ^ 64) :
    (ptsTo base dq (bs.take off) ∗
     ptsTo (base + BitVec.ofNat 64 off) dq mid ∗
     ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len))) =
    ptsTo base dq (bs.take off ++ mid ++ bs.drop (off + len)) := by
  have hLen : (bs.take off ++ mid ++ bs.drop (off + len)).length = bs.length := by
    simp only [List.length_append, List.length_take, List.length_drop, hMid]; omega
  have hT : (bs.take off ++ mid ++ bs.drop (off + len)).take off = bs.take off := by
    rw [List.append_assoc, List.take_left' (List.length_take_of_le (by omega))]
  have hM : ((bs.take off ++ mid ++ bs.drop (off + len)).drop off).take len = mid := by
    rw [List.append_assoc, List.drop_left' (List.length_take_of_le (by omega)), List.take_left' hMid]
  have hD : (bs.take off ++ mid ++ bs.drop (off + len)).drop (off + len) = bs.drop (off + len) := by
    rw [List.drop_left' (by rw [List.length_append, List.length_take_of_le (by omega), hMid])]
  symm
  rw [ptsTo_split_mid base dq (bs.take off ++ mid ++ bs.drop (off + len)) off len (by omega) (by omega), hT, hM, hD]

/-! ### Compact `SymBuf` & `BufFuncMReaches` Stepping Combinators -/

private theorem addPtrU64_pos {i off : Nat} {k : BitVec 64} (hk : k.toNat < 0x8000000000000000) :
    addPtrU64 i off k = .ptr i (off + k.toNat) := by
  unfold addPtrU64
  have h : Nat.ble 0x8000000000000000 k.toNat = false :=
    Bool.eq_false_iff.mpr fun h => by have := Nat.ble_eq.mp h; omega
  simp only [h, Bool.false_eq_true, ↓reduceIte]

private theorem addPtrU64_neg {i off : Nat} {k : BitVec 64}
    (hk : 0x8000000000000000 ≤ k.toNat) (hoff : 0x10000000000000000 - k.toNat ≤ off) :
    addPtrU64 i off k = .ptr i (off - (0x10000000000000000 - k.toNat)) := by
  unfold addPtrU64; simp only [Nat.ble_eq.mpr hk, Nat.ble_eq.mpr hoff, ↓reduceIte]

private theorem stepMlKemOpsFast_split3 {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops ops1 ops2 ops3 : List Op} {senv senv1 senv2 senv3 : List SymVal}
    {sbufs sbufs1 sbufs2 sbufs3 : List SymBuf}
    (hSp : ops = ops1 ++ (ops2 ++ ops3))
    (h1 : stepMlKemOpsFast symMap allocaMap ops1 senv sbufs = some (senv1, sbufs1))
    (h2 : stepMlKemOpsFast symMap allocaMap ops2 senv1 sbufs1 = some (senv2, sbufs2))
    (h3 : stepMlKemOpsFast symMap allocaMap ops3 senv2 sbufs2 = some (senv3, sbufs3)) :
    stepMlKemOpsFast symMap allocaMap ops senv sbufs = some (senv3, sbufs3) := by
  rw [hSp, stepMlKemOpsFast_append, h1, Option.bind_some]; dsimp only
  rw [stepMlKemOpsFast_append, h2, Option.bind_some]; exact h3

private theorem stepMlKemOps_cons {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {op : Op} {rest : List Op} {senv senv1 senv2 : List SymVal} {sbufs sbufs1 sbufs2 : List SymBuf}
    (h1 : stepMlKemOp symMap allocaMap op senv sbufs = some (senv1, sbufs1))
    (h2 : stepMlKemOpsFast symMap allocaMap rest senv1 sbufs1 = some (senv2, sbufs2)) :
    stepMlKemOpsFast symMap allocaMap (op :: rest) senv sbufs = some (senv2, sbufs2) := by
  rw [stepMlKemOpsFast_eq]; simp only [stepMlKemOps, h1, Option.bind_some]
  exact (stepMlKemOpsFast_eq symMap allocaMap rest senv1 sbufs1).symm.trans h2

private theorem stepOp_addPtr_pos {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {senv : List SymVal} {sbufs : List SymBuf} {pv kv idx off : Nat} {k : BitVec 64}
    (hP : symEnvGet senv pv = .ptr idx off) (hK : symEnvGet senv kv = .val (.int .w64 k))
    (hLt : k.toNat < 0x8000000000000000) :
    stepMlKemOp symMap allocaMap (.pure (.bin .add .w64) [pv, kv]) senv sbufs =
      some (.ptr idx (off + k.toNat) :: senv, sbufs) := by
  simp only [stepMlKemOp, List.map, hP, hK, stepMlKemPure, addPtrU64_pos hLt, Option.map_some]

private theorem stepOp_addPtr_sub {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {senv : List SymVal} {sbufs : List SymBuf} {pv kv idx off d : Nat} {k : BitVec 64}
    (hP : symEnvGet senv pv = .ptr idx off) (hK : symEnvGet senv kv = .val (.int .w64 k))
    (hk : 0x8000000000000000 ≤ k.toNat) (hd : 0x10000000000000000 - k.toNat = d) (hoff : d ≤ off) :
    stepMlKemOp symMap allocaMap (.pure (.bin .add .w64) [pv, kv]) senv sbufs =
      some (.ptr idx (off - d) :: senv, sbufs) := by
  have h2 : 0x10000000000000000 - k.toNat ≤ off := by rw [hd]; exact hoff
  rw [← hd]; simp only [stepMlKemOp, List.map, hP, hK, stepMlKemPure, addPtrU64_neg hk h2, Option.map_some]

private theorem stepOp_load16 {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {senv : List SymVal} {sbufs : List SymBuf} {av idx off : Nat} {sb : SymBuf} {cb : List (BitVec 8)} {v : BitVec 16}
    (hAddr : symEnvGet senv av = .ptr idx off) (hBuf : sbufs[idx]? = some sb) (hBnd : off + 2 ≤ sb.len)
    (hCb : sb.constBytes = some cb) (hDec : Val.decodeLE .w16 ((cb.drop off).take 2) = .int .w16 v) :
    stepMlKemOp symMap allocaMap (.load .w16 av) senv sbufs = some (.val (.int .w16 v) :: senv, sbufs) := by
  simp only [stepMlKemOp, hAddr, hBuf, symBufLoad, MemW.bytes, Nat.ble_eq.mpr hBnd, ↓reduceIte,
    hCb, Option.map_some, hDec, Option.bind_some]

private theorem stepOp_load32 {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {senv : List SymVal} {sbufs : List SymBuf} {av idx off : Nat} {sb : SymBuf} {cb : List (BitVec 8)} {v : BitVec 32}
    (hAddr : symEnvGet senv av = .ptr idx off) (hBuf : sbufs[idx]? = some sb) (hBnd : off + 4 ≤ sb.len)
    (hCb : sb.constBytes = some cb) (hDec : Val.decodeLE .w32 ((cb.drop off).take 4) = .int .w32 v) :
    stepMlKemOp symMap allocaMap (.load .w32 av) senv sbufs = some (.val (.int .w32 v) :: senv, sbufs) := by
  simp only [stepMlKemOp, hAddr, hBuf, symBufLoad, MemW.bytes, Nat.ble_eq.mpr hBnd, ↓reduceIte,
    hCb, Option.map_some, hDec, Option.bind_some]

private theorem stepOp_load64 {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {senv : List SymVal} {sbufs : List SymBuf} {av idx off : Nat} {sb : SymBuf} {cb : List (BitVec 8)} {v : BitVec 64}
    (hAddr : symEnvGet senv av = .ptr idx off) (hBuf : sbufs[idx]? = some sb) (hBnd : off + 8 ≤ sb.len)
    (hC8 : sb.cache8 = []) (hCb : sb.constBytes = some cb)
    (hDec : Val.decodeLE .w64 ((cb.drop off).take 8) = .int .w64 v) :
    stepMlKemOp symMap allocaMap (.load .w64 av) senv sbufs = some (.val (.int .w64 v) :: senv, sbufs) := by
  simp only [stepMlKemOp, hAddr, hBuf, symBufLoad, MemW.bytes, Nat.ble_eq.mpr hBnd, ↓reduceIte,
    hC8, lookupNat, hCb, Option.map_some, hDec, Option.bind_some]
  split <;> rfl

private theorem stepOp_load128 {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {senv : List SymVal} {sbufs : List SymBuf} {av idx off : Nat} {sb : SymBuf} {f : Nat → BitVec 128}
    (hAddr : symEnvGet senv av = .ptr idx off) (hBuf : sbufs[idx]? = some sb) (hBnd : off + 16 ≤ sb.len)
    (hAl : off % 16 = 0) (hC16 : lookupNat sb.cache16 off = none) (hF : sb.chunk16 = some f) :
    stepMlKemOp symMap allocaMap (.load .w128 av) senv sbufs = some (.val (.v128 (f (off / 16))) :: senv, sbufs) := by
  simp only [stepMlKemOp, hAddr, hBuf, symBufLoad, MemW.bytes,
    Nat.ble_eq.mpr hBnd, Nat.beq_eq.mpr hAl, ↓reduceIte, hC16, hF, Option.bind_some, Option.map_some]

private theorem stepOp_addPtr_pos' {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {senv : List SymVal} {sbufs : List SymBuf} {pv kv idx off off' : Nat} {k : BitVec 64}
    (hP : symEnvGet senv pv = .ptr idx off) (hK : symEnvGet senv kv = .val (.int .w64 k))
    (hLt : k.toNat < 0x8000000000000000) (hOff : off + k.toNat = off') :
    stepMlKemOp symMap allocaMap (.pure (.bin .add .w64) [pv, kv]) senv sbufs =
      some (.ptr idx off' :: senv, sbufs) := hOff ▸ stepOp_addPtr_pos hP hK hLt

private theorem stepOp_addPtr_sub' {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {senv : List SymVal} {sbufs : List SymBuf} {pv kv idx off d off' : Nat} {k : BitVec 64}
    (hP : symEnvGet senv pv = .ptr idx off) (hK : symEnvGet senv kv = .val (.int .w64 k))
    (hk : 0x8000000000000000 ≤ k.toNat) (hd : 0x10000000000000000 - k.toNat = d)
    (hoff : d ≤ off) (hOff : off - d = off') :
    stepMlKemOp symMap allocaMap (.pure (.bin .add .w64) [pv, kv]) senv sbufs =
      some (.ptr idx off' :: senv, sbufs) := hOff ▸ stepOp_addPtr_sub hP hK hk hd hoff

private theorem stepOp_load128' {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {senv : List SymVal} {sbufs : List SymBuf} {av idx off j : Nat} {sb : SymBuf} {f : Nat → BitVec 128}
    (hAddr : symEnvGet senv av = .ptr idx off) (hBuf : sbufs[idx]? = some sb) (hBnd : off + 16 ≤ sb.len)
    (hAl : off % 16 = 0) (hC16 : lookupNat sb.cache16 off = none) (hF : sb.chunk16 = some f)
    (hDiv : off / 16 = j) :
    stepMlKemOp symMap allocaMap (.load .w128 av) senv sbufs = some (.val (.v128 (f j)) :: senv, sbufs) :=
  hDiv ▸ stepOp_load128 hAddr hBuf hBnd hAl hC16 hF

private theorem stepOp_store128 {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {senv : List SymVal} {sbufs : List SymBuf} {av vv idx off : Nat} {sb : SymBuf} {v : BitVec 128}
    (hAddr : symEnvGet senv av = .ptr idx off) (hVal : symEnvGet senv vv = .val (.v128 v))
    (hBuf : sbufs[idx]? = some sb) (hFull : sb.dq = .full) (hBnd : off + 16 ≤ sb.len)
    (hAl : off % 16 = 0) (hC8 : sb.cache8 = []) :
    stepMlKemOp symMap allocaMap (.store .w128 av vv) senv sbufs =
      some (senv, sbufs.set idx { sb with
        constBytes := none,
        cache16 := (off, v) :: sb.cache16.filter (fun p => !Nat.beq p.1 off), cache8 := [] }) := by
  simp only [stepMlKemOp, hAddr, hVal, hBuf, symBufStore, MemW.bytes, hFull,
    MlKemV5BufSim.isDfracFull, Nat.ble_eq.mpr hBnd, Nat.beq_eq.mpr hAl, hC8,
    ↓reduceIte, List.filter_nil, Option.bind_some]; rfl

private theorem bufFuncMReaches_orZero_ptr {α : Type} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {m : BufMem} {Q : α → BufMem → Prop}
    {zVar pVar : VarId} {rest : List PromotedOp} {senv : List SymVal} {bases : Nat → BitVec 64}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {i off : Nat}
    (hZ : symEnvGet senv zVar = .val (.int .w64 0#64)) (hP : symEnvGet senv pVar = .ptr i off)
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest ((SymVal.ptr i off :: senv).map (SymVal.eval bases)) regs k)
      Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.pure (.bin .or .w64) [zVar, pVar]) :: rest)
        (senv.map (SymVal.eval bases)) regs k) Q arm64BufRawSem := by
  dsimp only [evalPromotedOps]
  have h1 : evalCorePureOp symAddr ab tls (.bin .or .w64)
      (envGetList (senv.map (SymVal.eval bases)) [zVar, pVar]) = (SymVal.ptr i off).eval bases := by
    rw [MlKemV5BufSim.envGetList_map_symVal]
    simp only [List.map, hZ, hP]
    cases off <;> simp only [SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte, BitVec.zero_or]
  rw [h1]; exact hCont

private theorem bufReaches_eq_sargs {pfn : PromotedFn} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop} {b : BlockId} {bases : Nat → BitVec 64}
    {s1 s2 : List SymVal} {rs : RegEnv} {m : BufMem} (hEq : s1 = s2)
    (h : BufReaches pfn symAddr ab tls Stop b (s2.map (SymVal.eval bases)) rs m arm64BufRawSem) :
    BufReaches pfn symAddr ab tls Stop b (s1.map (SymVal.eval bases)) rs m arm64BufRawSem := hEq ▸ h

private theorem bufReaches_br_of_step3 {fn : V4Fn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    {b nextBlk : BlockId} {blk : V4Block} {ops1 ops2 ops3 : List Op} {nextArgs : List VarId}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {bases : Nat → BitVec 64} {sargs senv1 senv2 senv3 : List SymVal}
    {sbufs sbufs1 sbufs2 sbufs3 : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hOps : blk.ops = ops1 ++ (ops2 ++ ops3))
    (hTerm : blk.term = .br nextBlk nextArgs)
    (hBases : ∀ j sb, sbufs[j]? = some sb → sb.base = bases j)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep1 : stepMlKemOpsFast symMap allocaMap ops1 sargs.reverse sbufs = some (senv1, sbufs1))
    (hStep2 : stepMlKemOpsFast symMap allocaMap ops2 senv1 sbufs1 = some (senv2, sbufs2))
    (hStep3 : stepMlKemOpsFast symMap allocaMap ops3 senv2 sbufs2 = some (senv3, sbufs3))
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs3 m' → (∀ j sb, sbufs3[j]? = some sb → sb.base = bases j) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nextBlk
        ((nextArgs.map (symEnvGet senv3)).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem :=
  have hAll : stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs = some (senv3, sbufs3) := by
    rw [hOps, stepMlKemOpsFast_append, hStep1]; dsimp only [Option.bind]
    rw [stepMlKemOpsFast_append, hStep2]; dsimp only [Option.bind]; exact hStep3
  bufReaches_br_of_stepMlKemOpsFast hBlk hTerm hBases hSym hAlloca hAll hMatch
    fun m' hM' => hNext m' hM' (stepMlKemOpsFast_preserves_bases hAll hBases)

private theorem bufReaches_condBr_of_step2 {fn : V4Fn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    {b tb eb : BlockId} {blk : V4Block} {ops1 ops2 : List Op} {condVar : VarId}
    {tArgs eArgs : List VarId} {cond : Bool} {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {bases : Nat → BitVec 64}
    {sargs senv1 senv2 : List SymVal} {sbufs sbufs1 sbufs2 : List SymBuf} {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hOps : blk.ops = ops1 ++ ops2)
    (hTerm : blk.term = .condBr condVar tb tArgs eb eArgs)
    (hBases : ∀ j sb, sbufs[j]? = some sb → sb.base = bases j)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep1 : stepMlKemOpsFast symMap allocaMap ops1 sargs.reverse sbufs = some (senv1, sbufs1))
    (hStep2 : stepMlKemOpsFast symMap allocaMap ops2 senv1 sbufs1 = some (senv2, sbufs2))
    (hCond : (symEnvGet senv2 condVar).eval bases = .bool cond) (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs2 m' →
      if cond then
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop tb
          ((tArgs.map (symEnvGet senv2)).map (SymVal.eval bases)) rs m' arm64BufRawSem
      else
        BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop eb
          ((eArgs.map (symEnvGet senv2)).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem :=
  bufReaches_condBr_of_stepMlKemOpsFast hBlk hTerm hBases hSym hAlloca
    (by rw [hOps, stepMlKemOpsFast_append, hStep1]; dsimp only [Option.bind]; exact hStep2) hCond hMatch hNext

private theorem symBuf_init_chunk16 {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hLen : bs.length = n) (hB : n ≤ 2 ^ 64) :
    SymBuf.Matches { base := base, len := n, dq := dq, chunk16 := some (fun k => word128OfBytesLE bs (16 * k)) }
      (.init base dq bs) :=
  ⟨bs, rfl, hLen, by omega, (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ k hF _ hk => by cases hF; dsimp only at hk; exact chunk16_eq_encodeLE bs (16 * k) (by omega))⟩

private theorem lookupNat_none_of_all_ge {α : Type} {xs : List (Nat × α)} {lo k : Nat}
    (hall : xs.all (fun p => decide (lo ≤ p.1)) = true) (hlt : k < lo) : lookupNat xs k = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hne : Nat.beq hd.1 k = false := Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega
    simp only [lookupNat, hne, Bool.false_eq_true, ↓reduceIte]; exact ih hall.2

private theorem lookupNat_none_of_all_in {α : Type} {xs : List (Nat × α)} {lo hi k : Nat}
    (hall : xs.all (fun p => decide (lo ≤ p.1 ∧ p.1 < hi)) = true) (hout : k < lo ∨ hi ≤ k) :
    lookupNat xs k = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hne : Nat.beq hd.1 k = false := Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega
    simp only [lookupNat, hne, Bool.false_eq_true, ↓reduceIte]; exact ih hall.2

private theorem bufReaches_br_split_movPtr {fn : V4Fn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    {b nextBlk : BlockId} {blk : V4Block} {ops1 ops2a ops2b : List Op} {zVar pVar : VarId}
    {nextArgs : List VarId} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {bases : Nat → BitVec 64} {sargs senv1 senv2a senv2b : List SymVal}
    {sbufs sbufs1 sbufs2a sbufs2b : List SymBuf} {rs : RegEnv} {m : BufMem} {i off : Nat}
    (hBlk : fn.blocks[b]? = some blk)
    (hOps : blk.ops = ops1 ++ (.pure (.bin .or .w64) [zVar, pVar] :: (ops2a ++ ops2b)))
    (hTerm : blk.term = .br nextBlk nextArgs)
    (hBases : ∀ j sb, sbufs[j]? = some sb → sb.base = bases j)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep1 : stepMlKemOpsFast symMap allocaMap ops1 sargs.reverse sbufs = some (senv1, sbufs1))
    (hZ : symEnvGet senv1 zVar = .val (.int .w64 0#64)) (hP : symEnvGet senv1 pVar = .ptr i off)
    (hStep2a : stepMlKemOpsFast symMap allocaMap ops2a (.ptr i off :: senv1) sbufs1 = some (senv2a, sbufs2a))
    (hStep2b : stepMlKemOpsFast symMap allocaMap ops2b senv2a sbufs2a = some (senv2b, sbufs2b))
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs2b m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nextBlk
        ((nextArgs.map (symEnvGet senv2b)).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  refine BufReachesAux.stepMid b (sargs.map (SymVal.eval bases)) rs m
    (fun out m' => match out with
      | .jump nb nvs nrs => BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nb nvs nrs m' arm64BufRawSem
      | .ret vals nrs => Stop (.ret vals nrs) m')
    ?_ (fun _ _ _ h => h) (fun _ _ _ _ h => h)
  have hPBlk := promoteFn_blocks_getElem?_of_eq fn Mem2RegPlan.empty b hBlk
  have hPOps : (promoteBlock Mem2RegPlan.empty b blk).ops =
      ops1.map PromotedOp.orig ++ (.orig (.pure (.bin .or .w64) [zVar, pVar]) ::
        (ops2a.map PromotedOp.orig ++ (ops2b.map PromotedOp.orig ++ []))) := by
    rw [promoteBlock_ops_empty Mem2RegPlan.empty b blk rfl rfl, hOps,
      List.map_append, List.map_cons, List.map_append, List.append_nil]
  have hPTerm : (promoteBlock Mem2RegPlan.empty b blk).term = blk.term := rfl
  simp only [evalPromotedBlockStep, hPBlk, hPOps, hPTerm, ← List.map_reverse]
  refine bufFuncMReaches_of_stepMlKemOpsFast hBases hSym hAlloca hStep1 hMatch fun m1 hM1 => ?_
  refine bufFuncMReaches_orZero_ptr hZ hP ?_
  have hB1 := stepMlKemOpsFast_preserves_bases hStep1 hBases
  refine bufFuncMReaches_of_stepMlKemOpsFast hB1 hSym hAlloca hStep2a hM1 fun m2a hM2a => ?_
  refine bufFuncMReaches_of_stepMlKemOpsFast (stepMlKemOpsFast_preserves_bases hStep2a hB1)
    hSym hAlloca hStep2b hM2a fun m2 hM2 => ?_
  simp only [evalPromotedOps, evalPromotedTerm, hTerm, MlKemV5BufSim.envGetList_map_symVal]
  exact BufFuncMReachesAux.ret (hNext m2 hM2)

/-! ## 3. Dot-Product Region (`b194..b202 -> b203`) in Tier-1 `BufReaches` -/

private structure DotCtx where
  symAddr : SymId → BitVec 64
  ab : AllocaId → BitVec 64
  tls : BitVec 64
  aRowBase : BitVec 64
  rHatBase : BitVec 64
  zetasPtr : BitVec 64
  x0Val : BitVec 64
  x2Val : BitVec 64
  x9Val : BitVec 64
  x11Val : BitVec 64
  x12Val : BitVec 64
  hSym33 : symAddr 33 = zetasPtr + 134#64

private def dotSymMap : SymId → Option SymVal | 33 => some (.ptr 3 134) | _ => none
private def dotAllocaMap : AllocaId → Option SymVal | 0 => some (.ptr 0 0) | _ => none

private def DotCtx.bases (ctx : DotCtx) : Nat → BitVec 64
  | 0 => ctx.ab 0 | 1 => ctx.aRowBase | 2 => ctx.rHatBase | 3 => ctx.zetasPtr | _ => 0#64

private def DotCtx.sbufs (ctx : DotCtx) (fSt fA fR : Nat → BitVec 128) (c16 : List (Nat × BitVec 128) := []) : List SymBuf :=
  [ { base := ctx.ab 0, len := 4816, dq := .full, chunk16 := some fSt, cache16 := c16 },
    { base := ctx.aRowBase, len := 1536, dq := .full, chunk16 := some fA },
    { base := ctx.rHatBase, len := 1536, dq := .full, chunk16 := some fR },
    { base := ctx.zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes } ]

private def DotCtx.mem (ctx : DotCtx) (st aRowBs rHatBs : List (BitVec 8)) : BufMem :=
  [.init (ctx.ab 0) .full st, .init ctx.aRowBase .full aRowBs,
   .init ctx.rHatBase .full rHatBs, .init ctx.zetasPtr .discarded zetaAtom.bytes]

private theorem DotCtx.hBases (ctx : DotCtx) (fSt fA fR : Nat → BitVec 128) (c16 : List (Nat × BitVec 128)) :
    ∀ i sb, (ctx.sbufs fSt fA fR c16)[i]? = some sb → sb.base = ctx.bases i := by
  intro i sb h; rcases i with _ | _ | _ | _ | i <;> simp [DotCtx.sbufs] at h <;> subst h <;> rfl

private theorem DotCtx.hSym (ctx : DotCtx) :
    ∀ s sv, dotSymMap s = some sv → sv.eval ctx.bases = .int .w64 (ctx.symAddr s) := by
  intro s sv h; unfold dotSymMap at h; split at h <;> cases h; simp [SymVal.eval, DotCtx.bases, ctx.hSym33]

private theorem DotCtx.hAlloca (ctx : DotCtx) :
    ∀ slot sv, dotAllocaMap slot = some sv → sv.eval ctx.bases = .int .w64 (ctx.ab slot) := by
  intro slot sv h; unfold dotAllocaMap at h; split at h <;> cases h; simp [SymVal.eval, DotCtx.bases]

private theorem dot_match_init (ctx : DotCtx) {st aRowBs rHatBs : List (BitVec 8)}
    (hSt : st.length = 4816) (hA : aRowBs.length = 1536) (hR : rHatBs.length = 1536) :
    SymBufsMatch (ctx.sbufs (fun k => word128OfBytesLE st (16 * k))
      (fun k => word128OfBytesLE aRowBs (16 * k)) (fun k => word128OfBytesLE rHatBs (16 * k)))
      (ctx.mem st aRowBs rHatBs) := by
  dsimp only [DotCtx.sbufs, DotCtx.mem]
  refine symBufsMatch_cons (symBuf_init_chunk16 hSt (by decide))
    (symBufsMatch_cons (symBuf_init_chunk16 hA (by decide))
    (symBufsMatch_cons (symBuf_init_chunk16 hR (by decide))
    (symBufsMatch_cons ?_ symBufsMatch_nil)))
  rw [← zetaAtom_bytes_len]; exact SymBuf.Matches.init_constBytes (by rw [zetaAtom_bytes_len]; decide)

private theorem dot_match_elim (ctx : DotCtx) {st aRowBs rHatBs : List (BitVec 8)}
    {c16 : List (Nat × BitVec 128)} {m' : BufMem}
    (hSt : st.length = 4816) (hA : aRowBs.length = 1536) (hR : rHatBs.length = 1536)
    (hM : SymBufsMatch (ctx.sbufs (fun k => word128OfBytesLE st (16 * k))
      (fun k => word128OfBytesLE aRowBs (16 * k)) (fun k => word128OfBytesLE rHatBs (16 * k)) c16) m') :
    ∃ st' : List (BitVec 8), m' = ctx.mem st' aRowBs rHatBs ∧ st'.length = 4816 ∧
      (∀ off v, lookupNat c16 off = some v → (st'.drop off).take 16 = Val.encodeLE .w128 (.v128 v)) ∧
      (∀ k, lookupNat c16 (16 * k) = none → 16 * k + 16 ≤ 4816 →
        (st'.drop (16 * k)).take 16 = (st.drop (16 * k)).take 16) := by
  rcases symBufsMatch_cons_elim hM with ⟨c0, r0, rfl, h0, hM1⟩
  rcases symBufsMatch_cons_elim hM1 with ⟨c1, r1, rfl, h1, hM2⟩
  rcases symBufsMatch_cons_elim hM2 with ⟨c2, r2, rfl, h2, hM3⟩
  rcases symBufsMatch_cons_elim hM3 with ⟨c3, r3, rfl, h3, hM4⟩
  cases MlKemV5BufSim.symBufsMatch_nil_elim hM4
  rcases h0 with ⟨st', rfl, hSt', _, _, hStC, _, hStCh⟩
  rcases h1 with ⟨aBs', rfl, hA', _, _, _, _, hACh⟩
  rcases h2 with ⟨rBs', rfl, hR', _, _, _, _, hRCh⟩
  rcases h3 with ⟨zBs', rfl, _, _, hZCb, _, _, _⟩
  dsimp only at hSt' hA' hR' hStC hStCh hACh hRCh
  have hz : zBs' = zetaAtom.bytes := hZCb zetaAtom.bytes rfl
  have ha : aBs' = aRowBs := list_eq_of_chunks16 (n := 96) hA' hA fun k hk => by
    rw [hACh _ k rfl rfl (by omega), chunk16_eq_encodeLE aRowBs (16 * k) (by omega)]
  have hr : rBs' = rHatBs := list_eq_of_chunks16 (n := 96) hR' hR fun k hk => by
    rw [hRCh _ k rfl rfl (by omega), chunk16_eq_encodeLE rHatBs (16 * k) (by omega)]
  subst hz; subst ha; subst hr
  exact ⟨st', rfl, hSt', fun off v h => (hStC off v h).2.2,
    fun k hN hL => by rw [hStCh _ k rfl hN hL, chunk16_eq_encodeLE st (16 * k) (by omega)]⟩

private theorem symEnvGet_cons_zero (x : SymVal) (xs : List SymVal) : symEnvGet (x :: xs) 0 = x := rfl
private theorem symEnvGet_cons_succ (x : SymVal) (xs : List SymVal) (n : Nat) :
    symEnvGet (x :: xs) (n + 1) = symEnvGet xs n := rfl

private theorem map_symEnvGet_drop {e e' : List SymVal} {n : Nat} (hd : e.drop n = e') (ks : List VarId) :
    ks.map (symEnvGet e) = ks.map (fun k => if Nat.ble n k then symEnvGet e' (k - n) else symEnvGet e k) := by
  apply List.map_congr_left; intro k _; split
  · rename_i hge
    have hle := Nat.ble_eq.mp hge
    simp only [symEnvGet, List.getD, ← hd, List.getElem?_drop, show n + (k - n) = k by omega]
  · rfl

private theorem extractVals_map_val (xs : List Val) : MlKemV5BufSim.extractVals (xs.map SymVal.val) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, MlKemV5BufSim.extractVals, ih, Option.map_some]

private theorem stepOp_isaRaw {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {senv : List SymVal} {sbufs : List SymBuf} {id : RawId} {vs : List VarId} {ins : List Val} {v : Val}
    (hArgs : vs.map (symEnvGet senv) = ins.map SymVal.val) (hEval : MlKemV5BufSim.evalMlKemRaw id ins = some [v]) :
    stepMlKemOp symMap allocaMap (.isaRaw id vs) senv sbufs = some (.val v :: senv, sbufs) := by
  simp only [stepMlKemOp, hArgs, extractVals_map_val, Option.bind_some, hEval, Option.map_some,
    List.reverse_singleton, List.map_singleton, List.singleton_append]

private theorem stepOp_raw1 {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {senv : List SymVal} {sbufs : List SymBuf} {id : RawId} {a : VarId} {va v : Val}
    (ha : symEnvGet senv a = .val va) (hEval : MlKemV5BufSim.evalMlKemRaw id [va] = some [v]) :
    stepMlKemOp symMap allocaMap (.isaRaw id [a]) senv sbufs = some (.val v :: senv, sbufs) :=
  stepOp_isaRaw (ins := [va]) (by simp only [List.map, ha]) hEval

private theorem stepOp_raw2 {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {senv : List SymVal} {sbufs : List SymBuf} {id : RawId} {a b : VarId} {va vb v : Val}
    (ha : symEnvGet senv a = .val va) (hb : symEnvGet senv b = .val vb)
    (hEval : MlKemV5BufSim.evalMlKemRaw id [va, vb] = some [v]) :
    stepMlKemOp symMap allocaMap (.isaRaw id [a, b]) senv sbufs = some (.val v :: senv, sbufs) :=
  stepOp_isaRaw (ins := [va, vb]) (by simp only [List.map, ha, hb]) hEval

private theorem stepOp_raw3 {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {senv : List SymVal} {sbufs : List SymBuf} {id : RawId} {a b c : VarId} {va vb vc v : Val}
    (ha : symEnvGet senv a = .val va) (hb : symEnvGet senv b = .val vb) (hc : symEnvGet senv c = .val vc)
    (hEval : MlKemV5BufSim.evalMlKemRaw id [va, vb, vc] = some [v]) :
    stepMlKemOp symMap allocaMap (.isaRaw id [a, b, c]) senv sbufs = some (.val v :: senv, sbufs) :=
  stepOp_isaRaw (ins := [va, vb, vc]) (by simp only [List.map, ha, hb, hc]) hEval

private def b200Mid (a1b1 v1 v2 v19 v20 oddLo oddHi v18 v16 : BitVec 128) : BitVec 128 × BitVec 128 :=
  let evenLo := simdSmlal4s false (simdSmull4s false a1b1 v19) v1 v2
  let evenHi := simdSmlal4s true (simdSmull4s false (simdExt16b a1b1 a1b1 8) v20) v1 v2
  let oddRed := simdSub8h (simdTrn2_8h oddLo oddHi)
    (simdSshr8h (simdSqdmulh8h (simdMul8h (simdTrn1_8h oddLo oddHi) v18) v16) 1)
  let evenRed := simdSub8h (simdTrn2_8h evenLo evenHi)
    (simdSshr8h (simdSqdmulh8h (simdMul8h (simdTrn1_8h evenLo evenHi) v18) v16) 1)
  (evenRed, oddRed)

private def b200Post (evenRed oddRed : BitVec 128) : BitVec 128 × BitVec 128 :=
  let t0 := simdTrn1_8h evenRed oddRed; let t1 := simdTrn2_8h evenRed oddRed
  let u0 := simdTrn1_4s t0 t1; let u1 := simdTrn2_4s t0 t1
  (simdUzp1_4s u0 (simdRev64_4s u0), simdUzp1_4s u1 (simdRev64_4s u1))

private def b200Pre (va0 va1 vr0 vr1 : BitVec 128) (z0 z1 z2 z3 : BitVec 16) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let v18 := dup8x16 ((62209#64).truncate 16); let v16 := dup8x16 ((3329#64).truncate 16)
  let v6 := simdTrn2_8h vr0 vr1; let v5 := simdTrn2_8h va0 va1
  let v1 := simdTrn1_8h vr0 vr1; let v2 := simdTrn1_8h va0 va1
  let neg16 := fun z : BitVec 16 => ((0#32 - (z.zeroExtend 64).truncate 32).zeroExtend 64).truncate 16
  let v19 := simdIns16 (simdIns16 (simdIns16 (((z0.zeroExtend 64).truncate 32).zeroExtend 128)
    1 ((z2.zeroExtend 64).truncate 16)) 2 (neg16 z0)) 3 (neg16 z2)
  let v20 := simdIns16 (simdIns16 (simdIns16 (((z1.zeroExtend 64).truncate 32).zeroExtend 128)
    1 ((z3.zeroExtend 64).truncate 16)) 2 (neg16 z1)) 3 (neg16 z3)
  let a1b1 := simdSub8h (simdSshr8h (simdSqdmulh8h v5 v6) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h v5 v6) v18) v16) 1)
  let oddLo := simdSmlal4s false (simdSmull4s false v1 v5) v6 v2
  let oddHi := simdSmlal4s true (simdSmull4s true v1 v5) v6 v2
  (a1b1, v1, v2, v19, v20, oddLo, oddHi)

private theorem b200_ops11_61 (va0 va1 vr0 vr1 : BitVec 128) (z0 z1 z2 z3 : BitVec 16) (c : Nat)
    (hC : c < 16) (sbufs : List SymBuf)
    (x1 x2 x4 x5 x8 x9 x10 x12 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x31 x32 : SymVal)
    (tail : List SymVal) :
    let e11 : List SymVal :=
      [.val (.v128 vr1), x1, x2, .val (.v128 va1), x4, x5, .val (.v128 va0), .val (.v128 vr0),
       x8, x9, x10, .val (.int .w64 (z1.zeroExtend 64)), x12, .val (.int .w64 3329#64),
       .ptr 0 4304, .val (.int .w64 62209#64), x16, x17, x18, x19, x20, x21, x22, x23, x24,
       .val (.int .w64 (z2.zeroExtend 64)), x26, x27, x28, .val (.int .w64 (z3.zeroExtend 64)),
       .val (.int .w64 (z0.zeroExtend 64)), x31, x32, .val (.int .w64 (BitVec.ofNat 64 (32 * c)))] ++ tail
    let p := b200Pre va0 va1 vr0 vr1 z0 z1 z2 z3
    ∃ e62, stepMlKemOpsFast dotSymMap dotAllocaMap ((blk200.ops.drop 11).take 51) e11 sbufs = some (e62, sbufs) ∧
      symEnvGet e62 0 = .val (.v128 p.1) ∧ symEnvGet e62 12 = .val (.v128 p.2.2.2.2.1) ∧
      symEnvGet e62 14 = .val (.v128 p.2.2.2.2.2.2) ∧ symEnvGet e62 15 = .val (.v128 p.2.2.2.1) ∧
      symEnvGet e62 16 = .val (.v128 p.2.2.2.2.2.1) ∧ symEnvGet e62 34 = .val (.v128 p.2.2.1) ∧
      symEnvGet e62 36 = .val (.v128 p.2.1) ∧ symEnvGet e62 49 = .val (.v128 (dup8x16 ((3329#64).truncate 16))) ∧
      symEnvGet e62 50 = .val (.v128 (dup8x16 ((62209#64).truncate 16))) ∧ symEnvGet e62 13 = .ptr 0 (4304 + 32 * c) ∧
      symEnvGet e62 5 = .val (.bool (BitVec.ofNat 64 (32 * c) + 32#64 - 512#64 == 0#64)) ∧
      symEnvGet e62 10 = .val (.int .w64 (BitVec.ofNat 64 (32 * c) + 32#64)) ∧ e62.drop 51 = e11 := by
  intro e11 p
  have h32c : (BitVec.ofNat 64 (32 * c)).toNat = 32 * c := by rw [BitVec.toNat_ofNat]; omega
  have hsp : (blk200.ops.drop 11).take 51 =
    (blk200.ops.drop 11).take 37 ++ (.pure (.bin .add .w64) [51, 70] :: (blk200.ops.drop 49).take 13) := rfl
  have h1 : ∃ e48, stepMlKemOpsFast dotSymMap dotAllocaMap ((blk200.ops.drop 11).take 37) e11 sbufs = some (e48, sbufs) ∧
      symEnvGet e48 51 = .ptr 0 4304 ∧ symEnvGet e48 70 = .val (.int .w64 (BitVec.ofNat 64 (32 * c))) ∧
      ∃ e62, stepMlKemOpsFast dotSymMap dotAllocaMap ((blk200.ops.drop 49).take 13) (.ptr 0 (4304 + 32 * c) :: e48) sbufs = some (e62, sbufs) ∧
      symEnvGet e62 0 = .val (.v128 p.1) ∧ symEnvGet e62 12 = .val (.v128 p.2.2.2.2.1) ∧
      symEnvGet e62 14 = .val (.v128 p.2.2.2.2.2.2) ∧ symEnvGet e62 15 = .val (.v128 p.2.2.2.1) ∧
      symEnvGet e62 16 = .val (.v128 p.2.2.2.2.2.1) ∧ symEnvGet e62 34 = .val (.v128 p.2.2.1) ∧
      symEnvGet e62 36 = .val (.v128 p.2.1) ∧ symEnvGet e62 49 = .val (.v128 (dup8x16 ((3329#64).truncate 16))) ∧
      symEnvGet e62 50 = .val (.v128 (dup8x16 ((62209#64).truncate 16))) ∧ symEnvGet e62 13 = .ptr 0 (4304 + 32 * c) ∧
      symEnvGet e62 5 = .val (.bool (BitVec.ofNat 64 (32 * c) + 32#64 - 512#64 == 0#64)) ∧
      symEnvGet e62 10 = .val (.int .w64 (BitVec.ofNat 64 (32 * c) + 32#64)) ∧ e62.drop 51 = e11 :=
    ⟨_, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases h1 with ⟨e48, he48, h51, h70, e62, he62, hrest⟩
  refine ⟨e62, ?_, hrest⟩
  rw [hsp, stepMlKemOpsFast_append, he48]; dsimp only [Option.bind]
  exact stepMlKemOps_cons (by simpa [h32c] using stepOp_addPtr_pos h51 h70 (by omega)) he62

private theorem b200_ops62_78 (e62 : List SymVal) (sbufs : List SymBuf)
    (a1b1 v1 v2 v19 v20 oddLo oddHi v18 v16 : BitVec 128)
    (h0 : symEnvGet e62 0 = .val (.v128 a1b1)) (h12 : symEnvGet e62 12 = .val (.v128 v20))
    (h14 : symEnvGet e62 14 = .val (.v128 oddHi)) (h15 : symEnvGet e62 15 = .val (.v128 v19))
    (h16 : symEnvGet e62 16 = .val (.v128 oddLo)) (h34 : symEnvGet e62 34 = .val (.v128 v2))
    (h36 : symEnvGet e62 36 = .val (.v128 v1)) (h49 : symEnvGet e62 49 = .val (.v128 v16))
    (h50 : symEnvGet e62 50 = .val (.v128 v18)) :
    ∃ e79, stepMlKemOpsFast dotSymMap dotAllocaMap ((blk200.ops.drop 62).take 17) e62 sbufs = some (e79, sbufs) ∧
      symEnvGet e79 0 = .val (.v128 (b200Mid a1b1 v1 v2 v19 v20 oddLo oddHi v18 v16).1) ∧
      symEnvGet e79 2 = .val (.v128 (b200Mid a1b1 v1 v2 v19 v20 oddLo oddHi v18 v16).2) ∧ e79.drop 17 = e62 := by
  have hsp : (blk200.ops.drop 62).take 17 =
    [.isaRaw 2136 [0, 0], .isaRaw 2332 [1, 16], .isaRaw 2332 [1, 14], .isaRaw 2328 [1, 39, 37],
     .isaRaw 2456 [1, 40, 38], .isaRaw 2090 [21, 19], .isaRaw 2094 [22, 20], .isaRaw 2090 [3, 2],
     .isaRaw 819 [2, 58], .isaRaw 2094 [5, 4], .isaRaw 819 [2, 60], .isaRaw 822 [2, 60],
     .isaRaw 822 [1, 61], .isaRaw 25568 [1], .isaRaw 944 [7, 0], .isaRaw 25568 [2], .isaRaw 944 [6, 0]] := rfl
  let r62 := simdExt16b a1b1 a1b1 8
  let r63 := simdSmull4s false a1b1 v19; let r64 := simdSmull4s false r62 v20
  let evenLo := simdSmlal4s false r63 v1 v2; let evenHi := simdSmlal4s true r64 v1 v2
  let r67 := simdTrn1_8h oddLo oddHi; let r68 := simdTrn2_8h oddLo oddHi
  let r69 := simdTrn1_8h evenLo evenHi; let r70 := simdMul8h r67 v18
  let r71 := simdTrn2_8h evenLo evenHi; let r72 := simdMul8h r69 v18
  let r73 := simdSqdmulh8h r70 v16; let r74 := simdSqdmulh8h r72 v16
  let r75 := simdSshr8h r73 1; let oddRed := simdSub8h r68 r75
  let r77 := simdSshr8h r74 1; let evenRed := simdSub8h r71 r77
  let e79 : List SymVal := .val (.v128 evenRed) :: .val (.v128 r77) :: .val (.v128 oddRed) :: .val (.v128 r75) ::
    .val (.v128 r74) :: .val (.v128 r73) :: .val (.v128 r72) :: .val (.v128 r71) :: .val (.v128 r70) ::
    .val (.v128 r69) :: .val (.v128 r68) :: .val (.v128 r67) :: .val (.v128 evenHi) :: .val (.v128 evenLo) ::
    .val (.v128 r64) :: .val (.v128 r63) :: .val (.v128 r62) :: e62
  refine ⟨e79, ?_, rfl, rfl, rfl⟩
  rw [hsp]
  refine stepMlKemOps_cons (stepOp_raw2 h0 h0 rfl)
    (stepMlKemOps_cons (stepOp_raw2 h0 h15 rfl)
    (stepMlKemOps_cons (stepOp_raw2 rfl h12 rfl)
    (stepMlKemOps_cons (stepOp_raw3 rfl h36 h34 rfl)
    (stepMlKemOps_cons (stepOp_raw3 rfl h36 h34 rfl)
    (stepMlKemOps_cons (stepOp_raw2 h16 h14 rfl)
    (stepMlKemOps_cons (stepOp_raw2 h16 h14 rfl)
    (stepMlKemOps_cons (stepOp_raw2 rfl rfl rfl)
    (stepMlKemOps_cons (stepOp_raw2 rfl h50 rfl)
    (stepMlKemOps_cons (stepOp_raw2 rfl rfl rfl)
    (stepMlKemOps_cons (stepOp_raw2 rfl h50 rfl)
    (stepMlKemOps_cons (stepOp_raw2 rfl h49 rfl)
    (stepMlKemOps_cons (stepOp_raw2 rfl h49 rfl)
    (stepMlKemOps_cons (stepOp_raw1 rfl rfl)
    (stepMlKemOps_cons (stepOp_raw2 rfl rfl rfl)
    (stepMlKemOps_cons (stepOp_raw1 rfl rfl)
    (stepMlKemOps_cons (stepOp_raw2 rfl rfl rfl) rfl))))))))))))))))

private theorem b200_ops79_86 (e79 : List SymVal) (sbufs : List SymBuf) (evenRed oddRed : BitVec 128)
    (h0 : symEnvGet e79 0 = .val (.v128 evenRed)) (h2 : symEnvGet e79 2 = .val (.v128 oddRed)) :
    ∃ e87, stepMlKemOpsFast dotSymMap dotAllocaMap ((blk200.ops.drop 79).take 8) e79 sbufs = some (e87, sbufs) ∧
      symEnvGet e87 1 = .val (.v128 (b200Post evenRed oddRed).1) ∧
      symEnvGet e87 0 = .val (.v128 (b200Post evenRed oddRed).2) ∧ e87.drop 8 = e79 := by
  have hsp : (blk200.ops.drop 79).take 8 =
    [.isaRaw 2090 [0, 2], .isaRaw 2094 [1, 3], .isaRaw 2098 [1, 0], .isaRaw 2102 [2, 1],
     .isaRaw 1344 [1], .isaRaw 1344 [1], .isaRaw 2097 [3, 1], .isaRaw 2097 [3, 1]] := rfl
  let t0 := simdTrn1_8h evenRed oddRed; let t1 := simdTrn2_8h evenRed oddRed
  let u0 := simdTrn1_4s t0 t1; let u1 := simdTrn2_4s t0 t1
  let e87 : List SymVal := .val (.v128 (simdUzp1_4s u1 (simdRev64_4s u1))) ::
    .val (.v128 (simdUzp1_4s u0 (simdRev64_4s u0))) :: .val (.v128 (simdRev64_4s u1)) ::
    .val (.v128 (simdRev64_4s u0)) :: .val (.v128 u1) :: .val (.v128 u0) ::
    .val (.v128 t1) :: .val (.v128 t0) :: e79
  refine ⟨e87, ?_, rfl, rfl, rfl⟩
  rw [hsp]
  refine stepMlKemOps_cons (stepOp_raw2 h0 h2 rfl)
    (stepMlKemOps_cons (stepOp_raw2 h0 h2 rfl)
    (stepMlKemOps_cons (stepOp_raw2 rfl rfl rfl)
    (stepMlKemOps_cons (stepOp_raw2 rfl rfl rfl)
    (stepMlKemOps_cons (stepOp_raw1 rfl rfl)
    (stepMlKemOps_cons (stepOp_raw1 rfl rfl)
    (stepMlKemOps_cons (stepOp_raw2 rfl rfl rfl)
    (stepMlKemOps_cons (stepOp_raw2 rfl rfl rfl) rfl)))))))

private theorem b200_simd_mid_eq (va0 va1 vr0 vr1 : BitVec 128) (z0 z1 z2 z3 : BitVec 16) :
    let p := b200Pre va0 va1 vr0 vr1 z0 z1 z2 z3
    let m := b200Mid p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
      (dup8x16 ((62209#64).truncate 16)) (dup8x16 ((3329#64).truncate 16))
    b200Post m.1 m.2 = nttMulIterVecs va0 va1 vr0 vr1 z0 z1 z2 z3 := by
  have h1 : ∀ z : BitVec 16, ((z.zeroExtend 64).truncate 32).zeroExtend 128 = z.zeroExtend 128 := fun z => by bv_solve
  have h2 : ∀ z : BitVec 16, (z.zeroExtend 64).truncate 16 = z := fun z => by bv_solve
  have h3 : ∀ z : BitVec 16, ((0#32 - (z.zeroExtend 64).truncate 32).zeroExtend 64).truncate 16 = -z := fun z => by bv_solve
  have h4 : (62209#64).truncate 16 = 62209#16 := by decide
  have h5 : (3329#64).truncate 16 = 3329#16 := by decide
  dsimp only [b200Pre, b200Mid, b200Post, nttMulIterVecs, nttMulPreVecs, nttMulPostVecs]
  simp only [h1, h2, h3, h4, h5]

private theorem b200_ops11_86 (va0 va1 vr0 vr1 : BitVec 128) (z0 z1 z2 z3 : BitVec 16) (c : Nat)
    (hC : c < 16) (sbufs : List SymBuf)
    (x1 x2 x4 x5 x8 x9 x10 x12 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x31 x32 : SymVal)
    (tail : List SymVal) :
    let e11 : List SymVal :=
      [.val (.v128 vr1), x1, x2, .val (.v128 va1), x4, x5, .val (.v128 va0), .val (.v128 vr0),
       x8, x9, x10, .val (.int .w64 (z1.zeroExtend 64)), x12, .val (.int .w64 3329#64),
       .ptr 0 4304, .val (.int .w64 62209#64), x16, x17, x18, x19, x20, x21, x22, x23, x24,
       .val (.int .w64 (z2.zeroExtend 64)), x26, x27, x28, .val (.int .w64 (z3.zeroExtend 64)),
       .val (.int .w64 (z0.zeroExtend 64)), x31, x32, .val (.int .w64 (BitVec.ofNat 64 (32 * c)))] ++ tail
    ∃ e87, stepMlKemOpsFast dotSymMap dotAllocaMap ((blk200.ops.drop 11).take 76) e11 sbufs = some (e87, sbufs) ∧
      symEnvGet e87 1 = .val (.v128 (nttMulIterVecs va0 va1 vr0 vr1 z0 z1 z2 z3).1) ∧
      symEnvGet e87 0 = .val (.v128 (nttMulIterVecs va0 va1 vr0 vr1 z0 z1 z2 z3).2) ∧
      symEnvGet e87 38 = .ptr 0 (4304 + 32 * c) ∧
      symEnvGet e87 30 = .val (.bool (BitVec.ofNat 64 (32 * c) + 32#64 - 512#64 == 0#64)) ∧
      symEnvGet e87 35 = .val (.int .w64 (BitVec.ofNat 64 (32 * c) + 32#64)) ∧
      symEnvGet e87 75 = .val (.v128 (dup8x16 62209#16)) ∧
      symEnvGet e87 74 = .val (.v128 (dup8x16 3329#16)) ∧
      e87.drop 76 = e11 := by
  intro e11
  rcases b200_ops11_61 va0 va1 vr0 vr1 z0 z1 z2 z3 c hC sbufs
      x1 x2 x4 x5 x8 x9 x10 x12 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x31 x32 tail
    with ⟨e62, he62, h0, h12v, h14, h15, h16, h34, h36, h49, h50, hPtr62, hCond62, hNext62, hDrop62⟩
  rcases b200_ops62_78 e62 sbufs _ _ _ _ _ _ _ _ _ h0 h12v h14 h15 h16 h34 h36 h49 h50 with ⟨e79, he79, hEven, hOdd, hDrop79⟩
  rcases b200_ops79_86 e79 sbufs _ _ hEven hOdd with ⟨e87, he87, hOut0', hOut1', hDrop87'⟩
  have h25 : e87.drop 25 = e62 := by
    rw [show (25 : Nat) = 8 + 17 by decide, ← List.drop_drop, hDrop87', hDrop79]
  have hGet25 : ∀ n, symEnvGet e87 (25 + n) = symEnvGet e62 n := fun n => by
    simp only [symEnvGet, List.getD, ← List.getElem?_drop, h25]
  have hDrop76 : e87.drop 76 = e11 := by
    rw [show (76 : Nat) = 25 + 51 by decide, ← List.drop_drop, h25, hDrop62]
  have hSimd := b200_simd_mid_eq va0 va1 vr0 vr1 z0 z1 z2 z3
  have hSplit : (blk200.ops.drop 11).take 76 =
      (blk200.ops.drop 11).take 51 ++ (((blk200.ops.drop 62).take 17) ++ (blk200.ops.drop 79).take 8) := by
    have h1 : ∀ l : List Op, l.take 76 = l.take 51 ++ ((l.drop 51).take 17 ++ (l.drop 68).take 8) := fun l => by
      have ha : (l.drop 51).take 25 = (l.drop 51).take 17 ++ (l.drop 68).take 8 := by
        rw [show (25 : Nat) = 17 + 8 by decide, List.take_add, List.drop_drop]
      rw [show (76 : Nat) = 51 + 25 by decide, List.take_add, ha]
    have h2 := h1 (blk200.ops.drop 11)
    rw [List.drop_drop, List.drop_drop] at h2; exact h2
  refine ⟨e87, ?_,
    hOut0'.trans (congrArg (fun v => SymVal.val (.v128 v)) (congrArg Prod.fst hSimd)),
    hOut1'.trans (congrArg (fun v => SymVal.val (.v128 v)) (congrArg Prod.snd hSimd)),
    (hGet25 13).trans hPtr62, (hGet25 5).trans hCond62, (hGet25 10).trans hNext62,
    by rw [hGet25 50, h50]; exact congrArg (fun x => SymVal.val (.v128 (dup8x16 x))) (by decide),
    by rw [hGet25 49, h49]; exact congrArg (fun x => SymVal.val (.v128 (dup8x16 x))) (by decide),
    hDrop76⟩
  rw [hSplit, stepMlKemOpsFast_append, he62]; dsimp only [Option.bind]
  rw [stepMlKemOpsFast_append, he79]; dsimp only [Option.bind]; exact he87

private theorem zeta_ne_0x8000_cond (z : BitVec 16) (hz : z ≠ 0x8000#16) :
    ((z.zeroExtend 64).truncate 32 - 32768#32 == 0#32) = false := by
  cases h : ((z.zeroExtend 64).truncate 32 - 32768#32 == 0#32) with
  | false => rfl
  | true => exfalso; apply hz; have := beq_iff_eq.mp h; bv_solve

private theorem dot_step_zeta_guard (ctx : DotCtx) {Stop : StepOutcome → BufMem → Prop}
    {b tb eb : BlockId} {blk : V4Block} {eArgs : List VarId} {sargs nextSargs : List SymVal}
    {sbufs : List SymBuf} {m : BufMem} {zOff ptrOut zIdx : Nat} {kConst : BitVec 64} {addVar ldVar : VarId}
    (hBlk : mlkemV5Encaps1_l1.blocks[b]? = some blk)
    (hOps : blk.ops =
      [.pure (.const .w64 kConst) [], .pure (.bin .add .w64) [addVar, 0], .load .w16 ldVar,
       .pure (.zext .w16 .w64) [0], .pure (.trunc .w64 .w32) [0], .pure (.const .w32 32768#32) [],
       .pure (.bin .sub .w32) [1, 0], .pure (.const .w32 0#32) [], .pure (.cmp .slt .w32) [1, 0],
       .pure (.cmp .eq .w32) [2, 1], .pure (.cmp .uge .w32) [5, 4], .pure (.ovf .subS .w32) [6, 5]])
    (hTerm : blk.term = .condBr 2 tb [] eb eArgs)
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = ctx.bases i)
    (hBuf3 : sbufs[3]? = some { base := ctx.zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes })
    (hAdd : stepMlKemOp dotSymMap dotAllocaMap (.pure (.bin .add .w64) [addVar, 0])
      (.val (.int .w64 kConst) :: sargs.reverse) sbufs =
      some (.ptr 3 ptrOut :: .val (.int .w64 kConst) :: sargs.reverse, sbufs))
    (hLdPtr : symEnvGet (.ptr 3 ptrOut :: .val (.int .w64 kConst) :: sargs.reverse) ldVar = .ptr 3 zOff)
    (hZIdx : zIdx < 128) (hZOff : zOff = 2 * zIdx)
    (hArgs : let z := zetaTableAt zIdx
      let z32 := (z.zeroExtend 64).truncate 32
      let eEnd :=
        .val (.bool (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.ovf .subS .w32)
          [.int .w32 z32, .int .w32 32768#32]).asBool) ::
        .val (.bool (z32 ≥ 32768#32)) :: .val (.bool (z32 - 32768#32 == 0#32)) ::
        .val (.bool (BitVec.slt (z32 - 32768#32) 0#32)) :: .val (.int .w32 0#32) ::
        .val (.int .w32 (z32 - 32768#32)) :: .val (.int .w32 32768#32) :: .val (.int .w32 z32) ::
        .val (.int .w64 (z.zeroExtend 64)) :: .val (.int .w16 z) ::
        .ptr 3 ptrOut :: .val (.int .w64 kConst) :: sargs.reverse
      eArgs.map (symEnvGet eEnd) = nextSargs)
    (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufs m' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop eb
        (nextSargs.map (SymVal.eval ctx.bases)) [] m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop b
      (sargs.map (SymVal.eval ctx.bases)) [] m arm64BufRawSem := by
  let z := zetaTableAt zIdx
  let z32 := (z.zeroExtend 64).truncate 32
  let eEnd : List SymVal :=
    .val (.bool (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.ovf .subS .w32)
      [.int .w32 z32, .int .w32 32768#32]).asBool) ::
    .val (.bool (z32 ≥ 32768#32)) :: .val (.bool (z32 - 32768#32 == 0#32)) ::
    .val (.bool (BitVec.slt (z32 - 32768#32) 0#32)) :: .val (.int .w32 0#32) ::
    .val (.int .w32 (z32 - 32768#32)) :: .val (.int .w32 32768#32) :: .val (.int .w32 z32) ::
    .val (.int .w64 (z.zeroExtend 64)) :: .val (.int .w16 z) ::
    .ptr 3 ptrOut :: .val (.int .w64 kConst) :: sargs.reverse
  have hLd := stepOp_load16 (symMap := dotSymMap) (allocaMap := dotAllocaMap) hLdPtr hBuf3
    (by change zOff + 2 ≤ 256; omega) rfl (by rw [hZOff]; exact zeta_decodeLE_w16_fin ⟨zIdx, hZIdx⟩)
  have hStep : stepMlKemOpsFast dotSymMap dotAllocaMap blk.ops sargs.reverse sbufs = some (eEnd, sbufs) := by
    rw [hOps]; exact stepMlKemOps_cons rfl (stepMlKemOps_cons hAdd (stepMlKemOps_cons hLd rfl))
  refine bufReaches_condBr_of_stepMlKemOpsFast hBlk hTerm hBases ctx.hSym ctx.hAlloca hStep
    (by change Val.bool (z32 - 32768#32 == 0#32) = Val.bool false
        rw [zeta_ne_0x8000_cond _ (zetaTableAt_ne_0x8000 hZIdx)]) hMatch ?_
  intro m' hM'; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hArgs]; exact hCont m' hM'

private def dotSargs194 (ctx : DotCtx) (rowIdx : Nat) : List SymVal :=
  [.val (.int .w64 ctx.x0Val), .val (.int .w64 20159#64), .val (.int .w64 ctx.x2Val),
   .val (.int .w64 1441#64), .val (.int .w64 55457#64), .ptr 0 2224,
   .ptr 1 0, .ptr 3 134, .val (.v128 0#128), .val (.int .w64 (BitVec.ofNat 64 (1536 * rowIdx))),
   .ptr 3 0, .val (.v128 5316993114016037027336470557871834112#128),
   .val (.v128 323002139300386343124531078118684750591#128), .val (.int .w64 ctx.x9Val),
   .val (.int .w64 ctx.x11Val), .val (.int .w64 ctx.x12Val), .val (.int .w64 (BitVec.ofNat 64 rowIdx)),
   .ptr 2 0, .val (.int .w64 62209#64), .ptr 0 4304, .val (.int .w64 3329#64)]

private def dotSargs195 (ctx : DotCtx) (rowIdx kIdx : Nat) : List SymVal :=
  [.val (.int .w64 ctx.x0Val), .val (.int .w64 20159#64), .val (.int .w64 ctx.x2Val),
   .val (.int .w64 1441#64), .val (.int .w64 55457#64), .ptr 0 2224,
   .val (.int .w64 (BitVec.ofNat 64 (512 * kIdx))), .ptr 1 0, .ptr 3 134, .val (.v128 0#128),
   .val (.int .w64 (BitVec.ofNat 64 (1536 * (rowIdx + 1)))), .ptr 3 0,
   .val (.v128 5316993114016037027336470557871834112#128),
   .val (.v128 323002139300386343124531078118684750591#128), .val (.int .w64 ctx.x9Val),
   .ptr 1 (512 * kIdx), .val (.int .w64 ctx.x11Val), .val (.int .w64 ctx.x12Val),
   .val (.int .w64 (BitVec.ofNat 64 (rowIdx + 1))), .ptr 2 0, .val (.int .w64 62209#64),
   .ptr 0 4304, .val (.int .w64 3329#64), .ptr 0 (2224 + 512 * rowIdx)]

private def dotSargs196 (ctx : DotCtx) (rowIdx kIdx c : Nat) : List SymVal :=
  [.val (.int .w64 ctx.x0Val), .val (.int .w64 20159#64), .val (.int .w64 ctx.x2Val),
   .val (.int .w64 1441#64), .val (.int .w64 55457#64), .ptr 0 2224,
   .val (.int .w64 (BitVec.ofNat 64 (512 * (kIdx + 1)))), .ptr 1 0,
   .val (.int .w64 (BitVec.ofNat 64 (32 * c))), .ptr 2 (512 * kIdx), .ptr 3 134, .val (.v128 0#128),
   .val (.int .w64 (BitVec.ofNat 64 (1536 * (rowIdx + 1)))), .ptr 3 0,
   .val (.v128 5316993114016037027336470557871834112#128),
   .val (.v128 323002139300386343124531078118684750591#128), .val (.int .w64 ctx.x9Val),
   .ptr 1 (512 * kIdx), .val (.int .w64 ctx.x11Val), .val (.int .w64 ctx.x12Val),
   .val (.int .w64 (BitVec.ofNat 64 (rowIdx + 1))), .ptr 2 0, .ptr 3 (134 + 8 * c),
   .val (.int .w64 62209#64), .ptr 0 4304, .val (.int .w64 3329#64), .ptr 0 (2224 + 512 * rowIdx)]

private def dotSargs201 (ctx : DotCtx) (rowIdx kIdx : Nat) : List SymVal :=
  [.val (.int .w64 ctx.x0Val), .val (.int .w64 20159#64), .val (.int .w64 ctx.x2Val),
   .val (.int .w64 1441#64), .val (.int .w64 55457#64), .ptr 0 2224,
   .val (.int .w64 (BitVec.ofNat 64 (512 * (kIdx + 1)))), .ptr 1 0, .ptr 3 134, .val (.v128 0#128),
   .val (.int .w64 (BitVec.ofNat 64 (1536 * (rowIdx + 1)))), .ptr 3 0,
   .val (.v128 5316993114016037027336470557871834112#128), .val (.v128 (dup8x16 62209#16)),
   .val (.v128 323002139300386343124531078118684750591#128), .val (.int .w64 ctx.x9Val),
   .val (.v128 (dup8x16 3329#16)), .ptr 1 (512 * kIdx), .val (.int .w64 ctx.x11Val), .val (.int .w64 ctx.x12Val),
   .val (.int .w64 (BitVec.ofNat 64 (rowIdx + 1))), .ptr 2 0, .val (.int .w64 62209#64),
   .ptr 0 4304, .val (.int .w64 3329#64), .ptr 0 (2224 + 512 * rowIdx)]

private def dotSargs203 (ctx : DotCtx) (rowIdx : Nat) : List SymVal :=
  [.val (.int .w64 ctx.x0Val), .val (.int .w64 20159#64), .val (.int .w64 ctx.x2Val),
   .val (.int .w64 1441#64), .val (.int .w64 55457#64), .ptr 0 2224,
   .ptr 1 0, .ptr 3 134, .val (.v128 0#128),
   .val (.int .w64 (BitVec.ofNat 64 (1536 * (rowIdx + 1)))), .ptr 3 0,
   .val (.v128 5316993114016037027336470557871834112#128), .val (.v128 (dup8x16 62209#16)),
   .val (.v128 323002139300386343124531078118684750591#128), .val (.int .w64 ctx.x9Val),
   .val (.v128 (dup8x16 3329#16)), .val (.int .w64 ctx.x11Val), .val (.int .w64 ctx.x12Val),
   .val (.int .w64 (BitVec.ofNat 64 (rowIdx + 1))), .ptr 2 0, .val (.int .w64 62209#64),
   .ptr 0 4304, .val (.int .w64 3329#64), .ptr 0 (2224 + 512 * rowIdx)]

private theorem dot_step_b194 (ctx : DotCtx) {Stop : StepOutcome → BufMem → Prop}
    {st aRowBs rHatBs : List (BitVec 8)} {rowIdx : Nat} (hRow : rowIdx = 0 ∨ rowIdx = 1 ∨ rowIdx = 2)
    (hSt : st.length = 4816) (hA : aRowBs.length = 1536) (hR : rHatBs.length = 1536)
    (hCont : BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 195
      ((dotSargs195 ctx rowIdx 0).map (SymVal.eval ctx.bases)) [] (ctx.mem st aRowBs rHatBs) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 194
      ((dotSargs194 ctx rowIdx).map (SymVal.eval ctx.bases)) [] (ctx.mem st aRowBs rHatBs) arm64BufRawSem := by
  let fSt := fun k => word128OfBytesLE st (16 * k); let fA := fun k => word128OfBytesLE aRowBs (16 * k)
  let fR := fun k => word128OfBytesLE rHatBs (16 * k); have hM0 := dot_match_init ctx hSt hA hR
  rcases hRow with rfl | rfl | rfl
  all_goals
    refine bufReaches_br_split_movPtr (b := 194) (nextBlk := 195) (blk := blk194)
      (ops1 := blk194.ops.take 11) (ops2a := []) (ops2b := []) (zVar := 0) (pVar := 25) (i := 1) (off := 0)
      hBlk194 rfl rfl (ctx.hBases fSt fA fR []) ctx.hSym ctx.hAlloca rfl rfl rfl rfl rfl hM0 fun m' hM' => ?_
    rcases dot_match_elim ctx hSt hA hR hM' with ⟨st', rfl, hSt', _, hPres⟩
    have hEq : st' = st := list_eq_of_chunks16 (n := 301) hSt' hSt fun k hk => hPres k rfl (by omega)
    subst hEq; exact hCont

private theorem dot_step_b195 (ctx : DotCtx) {Stop : StepOutcome → BufMem → Prop}
    {st aRowBs rHatBs : List (BitVec 8)} {rowIdx kIdx : Nat} (hK : kIdx = 0 ∨ kIdx = 1 ∨ kIdx = 2)
    (hSt : st.length = 4816) (hA : aRowBs.length = 1536) (hR : rHatBs.length = 1536)
    (hCont : ∀ st' : List (BitVec 8), st'.length = 4816 →
      (∀ k, 16 * k + 16 ≤ 4304 → (st'.drop (16 * k)).take 16 = (st.drop (16 * k)).take 16) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 196
        ((dotSargs196 ctx rowIdx kIdx 0).map (SymVal.eval ctx.bases)) [] (ctx.mem st' aRowBs rHatBs) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 195
      ((dotSargs195 ctx rowIdx kIdx).map (SymVal.eval ctx.bases)) [] (ctx.mem st aRowBs rHatBs) arm64BufRawSem := by
  let fSt := fun k => word128OfBytesLE st (16 * k); let fA := fun k => word128OfBytesLE aRowBs (16 * k)
  let fR := fun k => word128OfBytesLE rHatBs (16 * k); have hM0 := dot_match_init ctx hSt hA hR
  rcases hK with rfl | rfl | rfl
  all_goals
    refine bufReaches_br_split_movPtr (b := 195) (nextBlk := 196) (blk := blk195)
      (ops1 := blk195.ops.take 7) (ops2a := (blk195.ops.drop 8).take 50) (ops2b := (blk195.ops.drop 8).drop 50)
      (zVar := 0) (pVar := 22) (i := 3) (off := 134) hBlk195 rfl rfl (ctx.hBases fSt fA fR []) ctx.hSym ctx.hAlloca
      rfl rfl rfl rfl rfl hM0 fun m' hM' => ?_
    rcases dot_match_elim ctx hSt hA hR hM' with ⟨st', rfl, hSt', _, hPres⟩
    exact hCont st' hSt' fun k hk => hPres k (lookupNat_none_of_all_ge (lo := 4304) (by decide) (by omega)) (by omega)

private def dotSargs200 (ctx : DotCtx) (rowIdx kIdx c : Nat) : List SymVal :=
  let z0 := zetaTableAt (64 + 4 * c); let z1 := zetaTableAt (64 + 4 * c + 1)
  let z2 := zetaTableAt (64 + 4 * c + 2); let z3 := zetaTableAt (64 + 4 * c + 3)
  [.val (.int .w64 ctx.x0Val), .val (.int .w64 20159#64), .val (.int .w64 ctx.x2Val),
   .val (.int .w64 1441#64), .val (.int .w64 55457#64), .ptr 0 2224,
   .val (.int .w64 (BitVec.ofNat 64 (512 * (kIdx + 1)))), .ptr 1 0,
   .val (.int .w64 (BitVec.ofNat 64 (32 * c))), .ptr 2 (512 * kIdx), .ptr 3 134,
   .val (.int .w64 (z0.zeroExtend 64)), .val (.int .w64 (z3.zeroExtend 64)), .val (.v128 0#128),
   .val (.int .w64 (BitVec.ofNat 64 (1536 * (rowIdx + 1)))), .ptr 3 0,
   .val (.int .w64 (z2.zeroExtend 64)), .val (.v128 5316993114016037027336470557871834112#128),
   .val (.v128 323002139300386343124531078118684750591#128), .val (.int .w64 ctx.x9Val),
   .ptr 1 (512 * kIdx), .val (.int .w64 ctx.x11Val), .val (.int .w64 ctx.x12Val),
   .val (.int .w64 (BitVec.ofNat 64 (rowIdx + 1))), .ptr 2 0, .ptr 3 (134 + 8 * c + 8),
   .val (.int .w64 62209#64), .ptr 0 4304, .val (.int .w64 3329#64), .ptr 0 (2224 + 512 * rowIdx),
   .val (.int .w64 (z1.zeroExtend 64))]

private theorem dot_step_b196_to_b200 (ctx : DotCtx) {Stop : StepOutcome → BufMem → Prop}
    {fSt fA fR : Nat → BitVec 128} {m : BufMem} {rowIdx kIdx c : Nat} (hC : c < 16)
    (hM0 : SymBufsMatch (ctx.sbufs fSt fA fR) m)
    (hCont : ∀ m', SymBufsMatch (ctx.sbufs fSt fA fR) m' →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 200
        ((dotSargs200 ctx rowIdx kIdx c).map (SymVal.eval ctx.bases)) [] m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 196
      ((dotSargs196 ctx rowIdx kIdx c).map (SymVal.eval ctx.bases)) [] m arm64BufRawSem := by
  have hB0 := ctx.hBases fSt fA fR []
  let z0 := zetaTableAt (64 + 4 * c); let z1 := zetaTableAt (64 + 4 * c + 1)
  let z2 := zetaTableAt (64 + 4 * c + 2)
  let s197 : List SymVal :=
    [.val (.int .w64 ctx.x0Val), .val (.int .w64 20159#64), .val (.int .w64 ctx.x2Val),
     .val (.int .w64 1441#64), .val (.int .w64 55457#64), .ptr 0 2224,
     .val (.int .w64 (BitVec.ofNat 64 (512 * (kIdx + 1)))), .ptr 1 0,
     .val (.int .w64 (BitVec.ofNat 64 (32 * c))), .ptr 2 (512 * kIdx), .ptr 3 134,
     .val (.int .w64 (z0.zeroExtend 64)), .val (.v128 0#128),
     .val (.int .w64 (BitVec.ofNat 64 (1536 * (rowIdx + 1)))), .ptr 3 0,
     .val (.v128 5316993114016037027336470557871834112#128),
     .val (.v128 323002139300386343124531078118684750591#128), .val (.int .w64 ctx.x9Val),
     .ptr 1 (512 * kIdx), .val (.int .w64 ctx.x11Val), .val (.int .w64 ctx.x12Val),
     .val (.int .w64 (BitVec.ofNat 64 (rowIdx + 1))), .ptr 2 0, .ptr 3 (134 + 8 * c),
     .val (.int .w64 62209#64), .ptr 0 4304, .val (.int .w64 3329#64), .ptr 0 (2224 + 512 * rowIdx)]
  let s198 : List SymVal :=
    [.val (.int .w64 ctx.x0Val), .val (.int .w64 20159#64), .val (.int .w64 ctx.x2Val),
     .val (.int .w64 1441#64), .val (.int .w64 55457#64), .ptr 0 2224,
     .val (.int .w64 (BitVec.ofNat 64 (512 * (kIdx + 1)))), .ptr 1 0,
     .val (.int .w64 (BitVec.ofNat 64 (32 * c))), .ptr 2 (512 * kIdx), .ptr 3 134,
     .val (.int .w64 (z0.zeroExtend 64)), .val (.v128 0#128),
     .val (.int .w64 (BitVec.ofNat 64 (1536 * (rowIdx + 1)))), .ptr 3 0,
     .val (.int .w64 (z2.zeroExtend 64)), .val (.v128 5316993114016037027336470557871834112#128),
     .val (.v128 323002139300386343124531078118684750591#128), .val (.int .w64 ctx.x9Val),
     .ptr 1 (512 * kIdx), .val (.int .w64 ctx.x11Val), .val (.int .w64 ctx.x12Val),
     .val (.int .w64 (BitVec.ofNat 64 (rowIdx + 1))), .ptr 2 0, .ptr 3 (134 + 8 * c),
     .val (.int .w64 62209#64), .ptr 0 4304, .val (.int .w64 3329#64), .ptr 0 (2224 + 512 * rowIdx)]
  let s199 : List SymVal :=
    [.val (.int .w64 ctx.x0Val), .val (.int .w64 20159#64), .val (.int .w64 ctx.x2Val),
     .val (.int .w64 1441#64), .val (.int .w64 55457#64), .ptr 0 2224,
     .val (.int .w64 (BitVec.ofNat 64 (512 * (kIdx + 1)))), .ptr 1 0,
     .val (.int .w64 (BitVec.ofNat 64 (32 * c))), .ptr 2 (512 * kIdx), .ptr 3 134,
     .val (.int .w64 (z0.zeroExtend 64)), .val (.v128 0#128),
     .val (.int .w64 (BitVec.ofNat 64 (1536 * (rowIdx + 1)))), .ptr 3 0,
     .val (.int .w64 (z2.zeroExtend 64)), .val (.v128 5316993114016037027336470557871834112#128),
     .val (.v128 323002139300386343124531078118684750591#128), .val (.int .w64 ctx.x9Val),
     .ptr 1 (512 * kIdx), .val (.int .w64 ctx.x11Val), .val (.int .w64 ctx.x12Val),
     .val (.int .w64 (BitVec.ofNat 64 (rowIdx + 1))), .ptr 2 0, .ptr 3 (134 + 8 * c),
     .val (.int .w64 62209#64), .ptr 0 4304, .val (.int .w64 3329#64), .ptr 0 (2224 + 512 * rowIdx),
     .val (.int .w64 (z1.zeroExtend 64))]
  refine dot_step_zeta_guard ctx (b := 196) (tb := 241) (eb := 197) (blk := blk196) (sargs := dotSargs196 ctx rowIdx kIdx c) (nextSargs := s197)
    (zOff := 128 + 8 * c) (ptrOut := 128 + 8 * c) (zIdx := 64 + 4 * c) hBlk196 blk196_ops blk196_term hB0 rfl
    (by simpa [show 134 + 8 * c - 6 = 128 + 8 * c by omega] using
      (stepOp_addPtr_sub (pv := 5) (kv := 0) (idx := 3) (off := 134 + 8 * c) (d := 6) (k := 18446744073709551610#64)
        rfl rfl (by decide) (by decide) (by omega)))
    rfl (by omega) (by omega) rfl hM0 fun m1 hM1 => ?_
  refine dot_step_zeta_guard ctx (b := 197) (tb := 242) (eb := 198) (blk := blk197) (sargs := s197) (nextSargs := s198)
    (zOff := 132 + 8 * c) (ptrOut := 132 + 8 * c) (zIdx := 64 + 4 * c + 2) hBlk197 blk197_ops blk197_term hB0 rfl
    (by simpa [show 134 + 8 * c - 2 = 132 + 8 * c by omega] using
      (stepOp_addPtr_sub (pv := 5) (kv := 0) (idx := 3) (off := 134 + 8 * c) (d := 2) (k := 18446744073709551614#64)
        rfl rfl (by decide) (by decide) (by omega)))
    rfl (by omega) (by omega) rfl hM1 fun m2 hM2 => ?_
  refine dot_step_zeta_guard ctx (b := 198) (tb := 243) (eb := 199) (blk := blk198) (sargs := s198) (nextSargs := s199)
    (zOff := 130 + 8 * c) (ptrOut := 130 + 8 * c) (zIdx := 64 + 4 * c + 1) hBlk198 blk198_ops blk198_term hB0 rfl
    (by simpa [show 134 + 8 * c - 4 = 130 + 8 * c by omega] using
      (stepOp_addPtr_sub (pv := 5) (kv := 0) (idx := 3) (off := 134 + 8 * c) (d := 4) (k := 18446744073709551612#64)
        rfl rfl (by decide) (by decide) (by omega)))
    rfl (by omega) (by omega) rfl hM2 fun m3 hM3 => ?_
  exact dot_step_zeta_guard ctx (b := 199) (tb := 244) (eb := 200) (blk := blk199) (sargs := s199)
    (nextSargs := dotSargs200 ctx rowIdx kIdx c) (zOff := 134 + 8 * c) (ptrOut := 134 + 8 * c + 8)
    (zIdx := 64 + 4 * c + 3) hBlk199 blk199_ops blk199_term hB0 rfl
    (stepOp_addPtr_pos (pv := 6) (kv := 0) (idx := 3) (off := 134 + 8 * c) (k := 8#64) rfl rfl (by decide))
    rfl (by omega) (by omega) rfl hM3 hCont

private theorem dot_b196_to_b200_iter (ctx : DotCtx) {Stop : StepOutcome → BufMem → Prop}
    {st aRowBs rHatBs : List (BitVec 8)} {aPoly rPoly : Poly16} {rowIdx kIdx c : Nat}
    (hRow : rowIdx < 3) (hK : kIdx < 3) (hC : c < 16)
    (hSt : st.length = 4816) (hA : aRowBs.length = 1536) (hR : rHatBs.length = 1536)
    (hAK : (aRowBs.drop (512 * kIdx)).take 512 = poly16VecBytes aPoly)
    (hRK : (rHatBs.drop (512 * kIdx)).take 512 = poly16VecBytes rPoly)
    (hCont : ∀ st' : List (BitVec 8), st'.length = 4816 →
      (st'.drop (4304 + 32 * c)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 (neonPolyNttMul16 aPoly rPoly) ⟨2 * c, by omega⟩)) →
      (st'.drop (4304 + 32 * c + 16)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 (neonPolyNttMul16 aPoly rPoly) ⟨2 * c + 1, by omega⟩)) →
      (∀ k, 16 * k + 16 ≤ 4816 → 16 * k ≠ 4304 + 32 * c → 16 * k ≠ 4304 + 32 * c + 16 →
        (st'.drop (16 * k)).take 16 = (st.drop (16 * k)).take 16) →
      if decide (c + 1 < 16) then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 196
          ((dotSargs196 ctx rowIdx kIdx (c + 1)).map (SymVal.eval ctx.bases)) [] (ctx.mem st' aRowBs rHatBs) arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 201
          ((dotSargs201 ctx rowIdx kIdx).map (SymVal.eval ctx.bases)) [] (ctx.mem st' aRowBs rHatBs) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 196
      ((dotSargs196 ctx rowIdx kIdx c).map (SymVal.eval ctx.bases)) [] (ctx.mem st aRowBs rHatBs) arm64BufRawSem := by
  let fSt := fun k => word128OfBytesLE st (16 * k); let fA := fun k => word128OfBytesLE aRowBs (16 * k)
  let fR := fun k => word128OfBytesLE rHatBs (16 * k); let sbufs0 := ctx.sbufs fSt fA fR
  have hB0 := ctx.hBases fSt fA fR []
  refine dot_step_b196_to_b200 ctx hC (dot_match_init ctx hSt hA hR) fun m4 hM4 => ?_
  let z0 := zetaTableAt (64 + 4 * c); let z1 := zetaTableAt (64 + 4 * c + 1)
  let z2 := zetaTableAt (64 + 4 * c + 2); let z3 := zetaTableAt (64 + 4 * c + 3)
  let s200 := dotSargs200 ctx rowIdx kIdx c
  let va0 := fA ((512 * kIdx + 32 * c) / 16); let va1 := fA ((512 * kIdx + 32 * c + 16) / 16)
  let vr0 := fR ((512 * kIdx + 32 * c) / 16); let vr1 := fR ((512 * kIdx + 32 * c + 16) / 16)
  have h32c : (BitVec.ofNat 64 (32 * c)).toNat = 32 * c := by rw [BitVec.toNat_ofNat]; omega
  let e11 : List SymVal :=
    .val (.v128 vr1) :: .ptr 2 (512 * kIdx + 32 * c + 16) :: .val (.int .w64 16#64) ::
    .val (.v128 va1) :: .ptr 1 (512 * kIdx + 32 * c + 16) :: .val (.int .w64 16#64) ::
    .val (.v128 va0) :: .val (.v128 vr0) ::
    .ptr 2 (512 * kIdx + 32 * c) :: .ptr 2 (512 * kIdx + 32 * c) :: .ptr 1 (512 * kIdx + 32 * c) :: s200.reverse
  have hPre200 : stepMlKemOpsFast dotSymMap dotAllocaMap (blk200.ops.take 11) s200.reverse sbufs0 = some (e11, sbufs0) := by
    rw [blk200_take11]
    refine stepMlKemOps_cons (by simpa [h32c] using stepOp_addPtr_pos (pv := 10) (kv := 22) (idx := 1) (off := 512 * kIdx) (k := BitVec.ofNat 64 (32 * c)) rfl rfl (by omega))
      (stepMlKemOps_cons (by simpa [h32c] using stepOp_addPtr_pos (pv := 22) (kv := 23) (idx := 2) (off := 512 * kIdx) (k := BitVec.ofNat 64 (32 * c)) rfl rfl (by omega))
      (stepMlKemOps_cons (by simpa [h32c] using stepOp_addPtr_pos (pv := 23) (kv := 24) (idx := 2) (off := 512 * kIdx) (k := BitVec.ofNat 64 (32 * c)) rfl rfl (by omega))
      (stepMlKemOps_cons (stepOp_load128 (av := 0) (idx := 2) (off := 512 * kIdx + 32 * c) (f := fR) rfl rfl (by dsimp only; omega) (by omega) rfl rfl)
      (stepMlKemOps_cons (stepOp_load128 (av := 3) (idx := 1) (off := 512 * kIdx + 32 * c) (f := fA) rfl rfl (by dsimp only; omega) (by omega) rfl rfl)
      (stepMlKemOps_cons rfl (stepMlKemOps_cons (stepOp_addPtr_pos (pv := 5) (kv := 0) (idx := 1) (off := 512 * kIdx + 32 * c) (k := 16#64) rfl rfl (by decide))
      (stepMlKemOps_cons (stepOp_load128 (av := 0) (idx := 1) (off := 512 * kIdx + 32 * c + 16) (f := fA) rfl rfl (by dsimp only; omega) (by omega) rfl rfl)
      (stepMlKemOps_cons rfl (stepMlKemOps_cons (stepOp_addPtr_pos (pv := 7) (kv := 0) (idx := 2) (off := 512 * kIdx + 32 * c) (k := 16#64) rfl rfl (by decide))
      (stepMlKemOps_cons (stepOp_load128 (av := 0) (idx := 2) (off := 512 * kIdx + 32 * c + 16) (f := fR) rfl rfl (by dsimp only; omega) (by omega) rfl rfl) rfl))))))))))
  let out0 := (nttMulIterVecs va0 va1 vr0 vr1 z0 z1 z2 z3).1
  let out1 := (nttMulIterVecs va0 va1 vr0 vr1 z0 z1 z2 z3).2
  rcases b200_ops11_86 va0 va1 vr0 vr1 z0 z1 z2 z3 c hC sbufs0
      (.ptr 2 (512 * kIdx + 32 * c + 16)) (.val (.int .w64 16#64))
      (.ptr 1 (512 * kIdx + 32 * c + 16)) (.val (.int .w64 16#64))
      (.ptr 2 (512 * kIdx + 32 * c)) (.ptr 2 (512 * kIdx + 32 * c)) (.ptr 1 (512 * kIdx + 32 * c))
      (.ptr 0 (2224 + 512 * rowIdx)) (.ptr 3 (134 + 8 * c + 8)) (.ptr 2 0)
      (.val (.int .w64 (BitVec.ofNat 64 (rowIdx + 1)))) (.val (.int .w64 ctx.x12Val))
      (.val (.int .w64 ctx.x11Val)) (.ptr 1 (512 * kIdx)) (.val (.int .w64 ctx.x9Val))
      (.val (.v128 323002139300386343124531078118684750591#128))
      (.val (.v128 5316993114016037027336470557871834112#128))
      (.ptr 3 0) (.val (.int .w64 (BitVec.ofNat 64 (1536 * (rowIdx + 1)))))
      (.val (.v128 0#128)) (.ptr 3 134) (.ptr 2 (512 * kIdx))
      ([.ptr 1 0, .val (.int .w64 (BitVec.ofNat 64 (512 * (kIdx + 1)))), .ptr 0 2224,
        .val (.int .w64 55457#64), .val (.int .w64 1441#64), .val (.int .w64 ctx.x2Val),
        .val (.int .w64 20159#64), .val (.int .w64 ctx.x0Val)])
    with ⟨e87, he87, hOut0, hOut1, hPtrSt, hCond200, hNextC, hDup1, hDup2, hDrop87⟩
  let e11Flat : List SymVal :=
    [.val (.v128 vr1), .ptr 2 (512 * kIdx + 32 * c + 16), .val (.int .w64 16#64),
     .val (.v128 va1), .ptr 1 (512 * kIdx + 32 * c + 16), .val (.int .w64 16#64),
     .val (.v128 va0), .val (.v128 vr0),
     .ptr 2 (512 * kIdx + 32 * c), .ptr 2 (512 * kIdx + 32 * c), .ptr 1 (512 * kIdx + 32 * c),
     .val (.int .w64 (z1.zeroExtend 64)), .ptr 0 (2224 + 512 * rowIdx), .val (.int .w64 3329#64),
     .ptr 0 4304, .val (.int .w64 62209#64), .ptr 3 (134 + 8 * c + 8), .ptr 2 0,
     .val (.int .w64 (BitVec.ofNat 64 (rowIdx + 1))), .val (.int .w64 ctx.x12Val),
     .val (.int .w64 ctx.x11Val), .ptr 1 (512 * kIdx), .val (.int .w64 ctx.x9Val),
     .val (.v128 323002139300386343124531078118684750591#128),
     .val (.v128 5316993114016037027336470557871834112#128),
     .val (.int .w64 (z2.zeroExtend 64)), .ptr 3 0,
     .val (.int .w64 (BitVec.ofNat 64 (1536 * (rowIdx + 1)))), .val (.v128 0#128),
     .val (.int .w64 (z3.zeroExtend 64)), .val (.int .w64 (z0.zeroExtend 64)),
     .ptr 3 134, .ptr 2 (512 * kIdx), .val (.int .w64 (BitVec.ofNat 64 (32 * c)))] ++
    [.ptr 1 0, .val (.int .w64 (BitVec.ofNat 64 (512 * (kIdx + 1)))), .ptr 0 2224,
     .val (.int .w64 55457#64), .val (.int .w64 1441#64), .val (.int .w64 ctx.x2Val),
     .val (.int .w64 20159#64), .val (.int .w64 ctx.x0Val)]
  have hE11Eq : e11 = e11Flat := rfl
  let sbufs1 := ctx.sbufs fSt fA fR [(4304 + 32 * c, out0)]
  let sbufs2 := ctx.sbufs fSt fA fR [(4304 + 32 * c + 16, out1), (4304 + 32 * c, out0)]
  have hSuf200 : stepMlKemOpsFast dotSymMap dotAllocaMap (blk200.ops.drop 87) e87 sbufs0 =
      some (.val (.bool (!(BitVec.ofNat 64 (32 * c) + 32#64 - 512#64 == 0#64))) ::
        .ptr 0 (4304 + 32 * c + 16) :: .val (.int .w64 16#64) :: e87, sbufs2) := by
    have hst0 := stepOp_store128 (symMap := dotSymMap) (allocaMap := dotAllocaMap) (sbufs := sbufs0) hPtrSt hOut0 rfl rfl (by dsimp only; omega) (by omega) rfl
    have hst1 := stepOp_store128 (symMap := dotSymMap) (allocaMap := dotAllocaMap)
      (senv := .ptr 0 (4304 + 32 * c + 16) :: .val (.int .w64 16#64) :: e87) (sbufs := sbufs1) (av := 0) (vv := 2) (idx := 0) (off := 4304 + 32 * c + 16)
      rfl hOut1 rfl rfl (by dsimp only; omega) (by omega) rfl
    have hne : Nat.beq (4304 + 32 * c) (4304 + 32 * c + 16) = false := Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega
    have hflt : [(4304 + 32 * c, out0)].filter (fun p => !Nat.beq p.1 (4304 + 32 * c + 16)) = [(4304 + 32 * c, out0)] := by simp [hne]
    rw [hflt] at hst1
    have hsb1 : sbufs0.set 0 { base := ctx.ab 0, len := 4816, dq := .full, chunk16 := some fSt, cache16 := [(4304 + 32 * c, out0)], cache8 := [] } = sbufs1 := rfl
    have hsb2 : sbufs1.set 0 { base := ctx.ab 0, len := 4816, dq := .full, chunk16 := some fSt, cache16 := [(4304 + 32 * c + 16, out1), (4304 + 32 * c, out0)], cache8 := [] } = sbufs2 := rfl
    dsimp only [List.filter] at hst0 hst1
    rw [hsb1] at hst0; rw [hsb2] at hst1
    rw [blk200_drop87]
    refine stepMlKemOps_cons hst0 (stepMlKemOps_cons rfl
      (stepMlKemOps_cons (stepOp_addPtr_pos (pv := 39) (kv := 0) (k := 16#64) hPtrSt rfl (by decide))
      (stepMlKemOps_cons hst1 ?_)))
    rw [stepMlKemOpsFast_eq]
    simp only [stepMlKemOps, stepMlKemOp, List.map, symEnvGet_cons_succ, hCond200, stepMlKemPure,
      MlKemV5BufSim.extractVals, evalCorePureOp, Option.map_some, Option.bind_some]; rfl
  have hAll200 : stepMlKemOpsFast dotSymMap dotAllocaMap blk200.ops s200.reverse sbufs0 =
      some (.val (.bool (!(BitVec.ofNat 64 (32 * c) + 32#64 - 512#64 == 0#64))) ::
        .ptr 0 (4304 + 32 * c + 16) :: .val (.int .w64 16#64) :: e87, sbufs2) := by
    have hsp := list_split3 blk200.ops 11 76
    rw [show (11 : Nat) + 76 = 87 by decide] at hsp
    rw [hE11Eq] at hPre200
    exact stepMlKemOpsFast_split3 hsp hPre200 he87 hSuf200
  have hNextCEq : BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hCondVal : (!(BitVec.ofNat 64 (32 * c) + 32#64 - 512#64 == 0#64)) = decide (c + 1 < 16) := by
    rw [hNextCEq]; by_cases hlt : c + 1 < 16
    · simp only [hlt, decide_true]
      have hne : BitVec.ofNat 64 (32 * (c + 1)) - 512#64 ≠ 0#64 := fun heq => by
        have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this; omega
      simp [hne]
    · have h15 : c + 1 = 16 := by omega
      simp [h15]
  refine bufReaches_condBr_of_stepMlKemOpsFast (fn := mlkemV5Encaps1_l1) (b := 200) (tb := 196) (eb := 201)
    (blk := blk200) (cond := decide (c + 1 < 16))
    hBlk200 blk200_term hB0 ctx.hSym ctx.hAlloca hAll200 (by simp only [symEnvGet_cons_zero, SymVal.eval, hCondVal]) hM4 fun m5 hM5 => ?_
  rcases dot_match_elim ctx hSt hA hR hM5 with ⟨st', rfl, hSt', hC16, hStCh⟩
  have hva0 : va0 = PolyVec128 aPoly ⟨2 * c, by omega⟩ := word128_chunk_of_slice512 (by omega) hAK (by omega) (by omega)
  have hva1 : va1 = PolyVec128 aPoly ⟨2 * c + 1, by omega⟩ := word128_chunk_of_slice512 (by omega) hAK (by omega) (by omega)
  have hvr0 : vr0 = PolyVec128 rPoly ⟨2 * c, by omega⟩ := word128_chunk_of_slice512 (by omega) hRK (by omega) (by omega)
  have hvr1 : vr1 = PolyVec128 rPoly ⟨2 * c + 1, by omega⟩ := word128_chunk_of_slice512 (by omega) hRK (by omega) (by omega)
  have hIter := nttMulIterVecs_eq_polyVec128 aPoly rPoly hC
  have hO0 : out0 = PolyVec128 (neonPolyNttMul16 aPoly rPoly) ⟨2 * c, by omega⟩ := by
    dsimp only [out0]; rw [hva0, hva1, hvr0, hvr1]; exact congrArg Prod.fst hIter
  have hO1 : out1 = PolyVec128 (neonPolyNttMul16 aPoly rPoly) ⟨2 * c + 1, by omega⟩ := by
    dsimp only [out1]; rw [hva0, hva1, hvr0, hvr1]; exact congrArg Prod.snd hIter
  have hne16 : Nat.beq (4304 + 32 * c + 16) (4304 + 32 * c) = false :=
    Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega
  have hCont' := hCont st' hSt'
    (by rw [← hO0]; exact hC16 _ out0 (by simp [lookupNat, hne16]))
    (by rw [← hO1]; exact hC16 _ out1 (by simp [lookupNat]))
    (fun k hk hne0 hne1 => hStCh k (by simp [lookupNat, Bool.eq_false_iff.mpr fun h => hne1 (Nat.beq_eq.mp h).symm,
      Bool.eq_false_iff.mpr fun h => hne0 (Nat.beq_eq.mp h).symm]) hk)
  have hDrop87_3 : (.val (.bool (!(BitVec.ofNat 64 (32 * c) + 32#64 - 512#64 == 0#64))) ::
      .ptr 0 (4304 + 32 * c + 16) :: .val (.int .w64 16#64) :: e87).drop 79 = e11 := hDrop87.trans hE11Eq.symm
  by_cases hlt : c + 1 < 16 <;> simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont' ⊢
  · refine bufReaches_eq_sargs ?_ hCont'
    refine (map_symEnvGet_drop hDrop87_3 _).trans ?_
    change [symEnvGet e11 41, symEnvGet e11 40, symEnvGet e11 39, symEnvGet e11 38, symEnvGet e11 37,
      symEnvGet e11 36, symEnvGet e11 35, symEnvGet e11 34, symEnvGet e87 35, symEnvGet e11 32,
      symEnvGet e11 31, symEnvGet e11 28, symEnvGet e11 27, symEnvGet e11 26, symEnvGet e11 24,
      symEnvGet e11 23, symEnvGet e11 22, symEnvGet e11 21, symEnvGet e11 20, symEnvGet e11 19,
      symEnvGet e11 18, symEnvGet e11 17, symEnvGet e11 16, symEnvGet e11 15, symEnvGet e11 14,
      symEnvGet e11 13, symEnvGet e11 12] = _
    rw [hNextC, hNextCEq]; rfl
  · refine bufReaches_eq_sargs ?_ hCont'
    refine (map_symEnvGet_drop hDrop87_3 _).trans ?_
    change [symEnvGet e11 41, symEnvGet e11 40, symEnvGet e11 39, symEnvGet e11 38, symEnvGet e11 37,
      symEnvGet e11 36, symEnvGet e11 35, symEnvGet e11 34, symEnvGet e11 31, symEnvGet e11 28,
      symEnvGet e11 27, symEnvGet e11 26, symEnvGet e11 24, symEnvGet e87 75, symEnvGet e11 23,
      symEnvGet e11 22, symEnvGet e87 74, symEnvGet e11 21, symEnvGet e11 20, symEnvGet e11 19,
      symEnvGet e11 18, symEnvGet e11 17, symEnvGet e11 15, symEnvGet e11 14, symEnvGet e11 13,
      symEnvGet e11 12] = _
    rw [hDup1, hDup2]; rfl

private theorem dot_b196_to_b201_loop (ctx : DotCtx) {Stop : StepOutcome → BufMem → Prop}
    {aRowBs rHatBs : List (BitVec 8)} {aPoly rPoly : Poly16} {rowIdx kIdx : Nat}
    (hRow : rowIdx < 3) (hK : kIdx < 3) (hA : aRowBs.length = 1536) (hR : rHatBs.length = 1536)
    (hAK : (aRowBs.drop (512 * kIdx)).take 512 = poly16VecBytes aPoly)
    (hRK : (rHatBs.drop (512 * kIdx)).take 512 = poly16VecBytes rPoly) :
    ∀ (rem c : Nat) (st : List (BitVec 8)) (hsum : c + rem = 16), 0 < rem → st.length = 4816 →
      (∀ j (hj : j < 2 * c), (st.drop (4304 + 16 * j)).take 16 =
        Val.encodeLE .w128 (.v128 (PolyVec128 (neonPolyNttMul16 aPoly rPoly) ⟨j, by omega⟩))) →
      (∀ st' : List (BitVec 8), st'.length = 4816 →
        (st'.drop 4304).take 512 = poly16VecBytes (neonPolyNttMul16 aPoly rPoly) →
        (∀ k, 16 * k + 16 ≤ 4304 → (st'.drop (16 * k)).take 16 = (st.drop (16 * k)).take 16) →
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 201
          ((dotSargs201 ctx rowIdx kIdx).map (SymVal.eval ctx.bases)) [] (ctx.mem st' aRowBs rHatBs) arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 196
        ((dotSargs196 ctx rowIdx kIdx c).map (SymVal.eval ctx.bases)) [] (ctx.mem st aRowBs rHatBs) arm64BufRawSem
  | 0, _, _, _, hpos, _, _, _ => absurd hpos (Nat.lt_irrefl 0)
  | rem + 1, c, st, hsum, _, hSt, hDone, hCont => by
      refine dot_b196_to_b200_iter ctx hRow hK (by omega) hSt hA hR hAK hRK fun st1 hSt1 h0 h1 hPres => ?_
      have hDone1 : ∀ j (hj : j < 2 * (c + 1)), (st1.drop (4304 + 16 * j)).take 16 =
          Val.encodeLE .w128 (.v128 (PolyVec128 (neonPolyNttMul16 aPoly rPoly) ⟨j, by omega⟩)) := by
        intro j hj; by_cases hlt : j < 2 * c
        · have := hPres (269 + j) (by omega) (by omega) (by omega)
          rw [show 16 * (269 + j) = 4304 + 16 * j by omega] at this; rw [this]; exact hDone j hlt
        · by_cases heq : j = 2 * c
          · subst heq; simpa [show 4304 + 16 * (2 * c) = 4304 + 32 * c by omega] using h0
          · have h2 : j = 2 * c + 1 := by omega
            subst h2; simpa [show 4304 + 16 * (2 * c + 1) = 4304 + 32 * c + 16 by omega] using h1
      have hPresLow : ∀ k, 16 * k + 16 ≤ 4304 → (st1.drop (16 * k)).take 16 = (st.drop (16 * k)).take 16 :=
        fun k hk => hPres k (by omega) (by omega) (by omega)
      cases rem with
      | zero =>
        simp only [show ¬(c + 1 < 16) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hCont st1 hSt1 (slice512_eq_poly16VecBytes (by omega) fun j hj => hDone1 j (by omega)) hPresLow
      | succ rem' =>
        simp only [show c + 1 < 16 by omega, decide_true, ↓reduceIte]
        exact dot_b196_to_b201_loop ctx hRow hK hA hR hAK hRK (rem' + 1) (c + 1) st1 (by omega) (by omega) hSt1 hDone1
          fun st' hSt' hSc hP => hCont st' hSt' hSc fun k hk => (hP k hk).trans (hPresLow k hk)

private def dotStep201_202Stmt (ctx : DotCtx) (Stop : StepOutcome → BufMem → Prop)
    (st aRowBs rHatBs : List (BitVec 8)) (uAcc prodPoly : Poly16) (rowIdx kIdx : Nat) : Prop :=
  (kIdx = 0 ∨ kIdx = 1 ∨ kIdx = 2) → st.length = 4816 → aRowBs.length = 1536 → rHatBs.length = 1536 →
  (st.drop (2224 + 512 * rowIdx)).take 512 = poly16VecBytes uAcc →
  (st.drop 4304).take 512 = poly16VecBytes prodPoly →
  (∀ st' : List (BitVec 8), st'.length = 4816 →
    (st'.drop (2224 + 512 * rowIdx)).take 512 = poly16VecBytes (polyAdd16 uAcc prodPoly) →
    (∀ k, 16 * k + 16 ≤ 4304 → (16 * k < 2224 + 512 * rowIdx ∨ 2224 + 512 * rowIdx + 512 ≤ 16 * k) →
      (st'.drop (16 * k)).take 16 = (st.drop (16 * k)).take 16) →
    if decide (kIdx < 2) then
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 195
        ((dotSargs195 ctx rowIdx (kIdx + 1)).map (SymVal.eval ctx.bases)) [] (ctx.mem st' aRowBs rHatBs) arm64BufRawSem
    else
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 203
        ((dotSargs203 ctx rowIdx).map (SymVal.eval ctx.bases)) [] (ctx.mem st' aRowBs rHatBs) arm64BufRawSem) →
  BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 201
    ((dotSargs201 ctx rowIdx kIdx).map (SymVal.eval ctx.bases)) [] (ctx.mem st aRowBs rHatBs) arm64BufRawSem

private theorem slice512_of_cache16_add {st st' : List (BitVec 8)} {baseDiv16 : Nat} {uAcc prodPoly : Poly16}
    {c16 : List (Nat × BitVec 128)} (hSt' : 16 * baseDiv16 + 512 ≤ st'.length) (hSt : st.length = 4816)
    (hBase : 16 * baseDiv16 + 512 ≤ 4816)
    (hU : (st.drop (16 * baseDiv16)).take 512 = poly16VecBytes uAcc)
    (hSc : (st.drop 4304).take 512 = poly16VecBytes prodPoly)
    (hC16 : ∀ off v, lookupNat c16 off = some v → (st'.drop off).take 16 = Val.encodeLE .w128 (.v128 v))
    (hMatch : ∀ j : Fin 32,
      lookupNat c16 (16 * baseDiv16 + 16 * j.val) =
        some (simdAdd8h (word128OfBytesLE st (16 * (269 + j.val)))
          (word128OfBytesLE st (16 * (baseDiv16 + j.val))))) :
    (st'.drop (16 * baseDiv16)).take 512 = poly16VecBytes (polyAdd16 uAcc prodPoly) :=
  slice512_eq_poly16VecBytes hSt' fun j hj => by
    have hm := hMatch ⟨j, hj⟩; dsimp only at hm
    rw [hC16 _ _ hm, word128_chunk_of_slice512 (by omega) hSc hj (by omega),
        word128_chunk_of_slice512 (by omega) hU hj (by omega), simdAdd8h_polyVec128]

private theorem hCond202_eq {kIdx : Nat} (hK : kIdx = 0 ∨ kIdx = 1 ∨ kIdx = 2) :
    (!(BitVec.ofNat 64 (512 * (kIdx + 1)) - 1536#64 == 0#64)) = decide (kIdx < 2) := by
  rcases hK with rfl | rfl | rfl <;> decide

private theorem bufReaches_br_step1 {fn : V4Fn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId}
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {bases : Nat → BitVec 64} {sargs senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    {rs : RegEnv} {m : BufMem}
    (hBlk : fn.blocks[b]? = some blk) (hTerm : blk.term = .br nextBlk nextArgs)
    (hBases : ∀ j sb, sbufs[j]? = some sb → sb.base = bases j)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' → (∀ j sb, sbufs'[j]? = some sb → sb.base = bases j) →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop nextBlk
        ((nextArgs.map (symEnvGet senv')).map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop b
      (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem :=
  bufReaches_br_of_stepMlKemOpsFast hBlk hTerm hBases hSym hAlloca hStep hMatch
    fun m' hM' => hNext m' hM' (stepMlKemOpsFast_preserves_bases hStep hBases)

local macro "prove_dot_b201_202" ctx:ident st:ident aRowBs:ident rHatBs:ident uAcc:ident prodPoly:ident row:num kIdx:ident : tactic => `(tactic| (
  intro hK hSt hA hR hU hSc hCont
  let fSt := fun k => word128OfBytesLE $st (16 * k); let fA := fun k => word128OfBytesLE $aRowBs (16 * k)
  let fR := fun k => word128OfBytesLE $rHatBs (16 * k); have hM0 := dot_match_init $ctx hSt hA hR
  have hCond202 := hCond202_eq hK
  have hKAdd : 512 * $kIdx + (512#64).toNat = 512 * ($kIdx + 1) := by simp only [BitVec.toNat_ofNat]; omega
  refine bufReaches_br_step1 (fn := mlkemV5Encaps1_l1) (b := 201) (nextBlk := 202) (blk := blk201)
    hBlk201 blk201_term (($ctx).hBases fSt fA fR []) ($ctx).hSym ($ctx).hAlloca rfl hM0 fun m1 hM1 hB1 => ?_
  refine bufReaches_condBr_of_stepMlKemOpsFast (fn := mlkemV5Encaps1_l1) (b := 202) (tb := 195) (eb := 203) (blk := blk202)
    (cond := decide ($kIdx < 2)) hBlk202 blk202_term hB1 ($ctx).hSym ($ctx).hAlloca rfl
    (by change Val.bool (!(BitVec.ofNat 64 (512 * ($kIdx + 1)) - 1536#64 == 0#64)) = Val.bool (decide ($kIdx < 2)); rw [hCond202])
    hM1 fun m2 hM2 => ?_
  rcases dot_match_elim $ctx hSt hA hR hM2 with ⟨st', hm2, hSt', hC16, hStCh⟩
  subst hm2
  have hC := hCont st' hSt'
    (slice512_of_cache16_add (baseDiv16 := 139 + 32 * $row) (by omega) hSt (by omega) hU hSc hC16 (fun jf => by fin_cases jf <;> rfl))
    (fun k hk hOut => hStCh k (lookupNat_none_of_all_in (by rfl) hOut) (by omega))
  by_cases hlt : $kIdx < 2 <;> simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hC ⊢
  · refine bufReaches_eq_sargs ?_ hC; simp only [List.map, symEnvGet, hKAdd]; rfl
  · refine bufReaches_eq_sargs ?_ hC; rfl))

private theorem dot_step_b201_b202_0 (ctx : DotCtx) {Stop st aRowBs rHatBs uAcc prodPoly kIdx} :
    dotStep201_202Stmt ctx Stop st aRowBs rHatBs uAcc prodPoly 0 kIdx := by
  prove_dot_b201_202 ctx st aRowBs rHatBs uAcc prodPoly 0 kIdx
private theorem dot_step_b201_b202_1 (ctx : DotCtx) {Stop st aRowBs rHatBs uAcc prodPoly kIdx} :
    dotStep201_202Stmt ctx Stop st aRowBs rHatBs uAcc prodPoly 1 kIdx := by
  prove_dot_b201_202 ctx st aRowBs rHatBs uAcc prodPoly 1 kIdx
private theorem dot_step_b201_b202_2 (ctx : DotCtx) {Stop st aRowBs rHatBs uAcc prodPoly kIdx} :
    dotStep201_202Stmt ctx Stop st aRowBs rHatBs uAcc prodPoly 2 kIdx := by
  prove_dot_b201_202 ctx st aRowBs rHatBs uAcc prodPoly 2 kIdx

private theorem dot_step_b201_b202 (ctx : DotCtx) {Stop st aRowBs rHatBs uAcc prodPoly rowIdx kIdx}
    (hRow : rowIdx = 0 ∨ rowIdx = 1 ∨ rowIdx = 2) :
    dotStep201_202Stmt ctx Stop st aRowBs rHatBs uAcc prodPoly rowIdx kIdx := by
  rcases hRow with rfl | rfl | rfl
  · exact dot_step_b201_b202_0 ctx
  · exact dot_step_b201_b202_1 ctx
  · exact dot_step_b201_b202_2 ctx

private theorem dot_k_step (ctx : DotCtx) {Stop : StepOutcome → BufMem → Prop}
    {st aRowBs rHatBs : List (BitVec 8)} {uAcc aPoly rPoly : Poly16} {rowIdx kIdx : Nat}
    (hRow : rowIdx = 0 ∨ rowIdx = 1 ∨ rowIdx = 2) (hK : kIdx = 0 ∨ kIdx = 1 ∨ kIdx = 2)
    (hSt : st.length = 4816) (hA : aRowBs.length = 1536) (hR : rHatBs.length = 1536)
    (hU : (st.drop (2224 + 512 * rowIdx)).take 512 = poly16VecBytes uAcc)
    (hAK : (aRowBs.drop (512 * kIdx)).take 512 = poly16VecBytes aPoly)
    (hRK : (rHatBs.drop (512 * kIdx)).take 512 = poly16VecBytes rPoly)
    (hCont : ∀ st' : List (BitVec 8), st'.length = 4816 →
      (st'.drop (2224 + 512 * rowIdx)).take 512 = poly16VecBytes (polyAdd16 uAcc (neonPolyNttMul16 aPoly rPoly)) →
      (∀ k, 16 * k + 16 ≤ 4304 → (16 * k < 2224 + 512 * rowIdx ∨ 2224 + 512 * rowIdx + 512 ≤ 16 * k) →
        (st'.drop (16 * k)).take 16 = (st.drop (16 * k)).take 16) →
      if decide (kIdx < 2) then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 195
          ((dotSargs195 ctx rowIdx (kIdx + 1)).map (SymVal.eval ctx.bases)) [] (ctx.mem st' aRowBs rHatBs) arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 203
          ((dotSargs203 ctx rowIdx).map (SymVal.eval ctx.bases)) [] (ctx.mem st' aRowBs rHatBs) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 195
      ((dotSargs195 ctx rowIdx kIdx).map (SymVal.eval ctx.bases)) [] (ctx.mem st aRowBs rHatBs) arm64BufRawSem := by
  have hRL : rowIdx < 3 := by rcases hRow with rfl | rfl | rfl <;> omega
  have hKL : kIdx < 3 := by rcases hK with rfl | rfl | rfl <;> omega
  refine dot_step_b195 ctx hK hSt hA hR fun st1 hSt1 hP1 => ?_
  refine dot_b196_to_b201_loop ctx hRL hKL hA hR hAK hRK 16 0 st1 rfl (by decide) hSt1
    (fun _ hj => absurd hj (Nat.not_lt_zero _)) fun st2 hSt2 hSc2 hP2 => ?_
  have hU2 : (st2.drop (2224 + 512 * rowIdx)).take 512 = poly16VecBytes uAcc := by
    rw [← hU]; exact take16_mul_eq_of_chunks 32 (2224 + 512 * rowIdx) (by omega) (by omega) fun j hj => by
      have h := (hP2 (139 + 32 * rowIdx + j) (by omega)).trans (hP1 (139 + 32 * rowIdx + j) (by omega))
      simpa [show 16 * (139 + 32 * rowIdx + j) = 2224 + 512 * rowIdx + 16 * j by omega] using h
  exact dot_step_b201_b202 ctx hRow hK hSt2 hA hR hU2 hSc2 fun st3 hSt3 hU3 hP3 =>
    hCont st3 hSt3 hU3 fun k hk hOut => (hP3 k hk hOut).trans ((hP2 k hk).trans (hP1 k hk))

private theorem dot_b194_to_b203 (ctx : DotCtx) {Stop : StepOutcome → BufMem → Prop}
    {st aRowBs rHatBs : List (BitVec 8)} {a0 a1 a2 r0 r1 r2 : Poly16} {rowIdx : Nat}
    (hRow : rowIdx = 0 ∨ rowIdx = 1 ∨ rowIdx = 2)
    (hSt : st.length = 4816) (hA : aRowBs.length = 1536) (hR : rHatBs.length = 1536)
    (hU0 : (st.drop (2224 + 512 * rowIdx)).take 512 = List.replicate 512 0#8)
    (hA0 : (aRowBs.drop 0).take 512 = poly16VecBytes a0) (hA1 : (aRowBs.drop 512).take 512 = poly16VecBytes a1)
    (hA2 : (aRowBs.drop 1024).take 512 = poly16VecBytes a2)
    (hR0 : (rHatBs.drop 0).take 512 = poly16VecBytes r0) (hR1 : (rHatBs.drop 512).take 512 = poly16VecBytes r1)
    (hR2 : (rHatBs.drop 1024).take 512 = poly16VecBytes r2)
    (hCont : ∀ st' : List (BitVec 8), st'.length = 4816 →
      (st'.drop (2224 + 512 * rowIdx)).take 512 = poly16VecBytes (dot3Poly16 a0 a1 a2 r0 r1 r2) →
      (∀ k, 16 * k + 16 ≤ 4304 → (16 * k < 2224 + 512 * rowIdx ∨ 2224 + 512 * rowIdx + 512 ≤ 16 * k) →
        (st'.drop (16 * k)).take 16 = (st.drop (16 * k)).take 16) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 203
        ((dotSargs203 ctx rowIdx).map (SymVal.eval ctx.bases)) [] (ctx.mem st' aRowBs rHatBs) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 194
      ((dotSargs194 ctx rowIdx).map (SymVal.eval ctx.bases)) [] (ctx.mem st aRowBs rHatBs) arm64BufRawSem := by
  refine dot_step_b194 ctx hRow hSt hA hR ?_
  rw [← poly16VecBytes_zeroPoly16] at hU0
  refine dot_k_step ctx hRow (Or.inl rfl) hSt hA hR hU0 hA0 hR0 fun st1 hSt1 hU1 hP1 => ?_
  simp only [show decide (0 < 2) = true by rfl, ↓reduceIte]
  rw [polyAdd16_zero_left (by simp [neonPolyNttMul16])] at hU1
  refine dot_k_step ctx hRow (Or.inr (Or.inl rfl)) hSt1 hA hR hU1 hA1 hR1 fun st2 hSt2 hU2 hP2 => ?_
  simp only [show decide (1 < 2) = true by rfl, ↓reduceIte]
  refine dot_k_step ctx hRow (Or.inr (Or.inr rfl)) hSt2 hA hR hU2 hA2 hR2 fun st3 hSt3 hU3 hP3 => ?_
  simp only [show decide (2 < 2) = false by rfl, Bool.false_eq_true, ↓reduceIte]
  exact hCont st3 hSt3 hU3 fun k hk hOut => (hP3 k hk hOut).trans ((hP2 k hk hOut).trans (hP1 k hk hOut))

/-! ## 4. InvNTT Layers 1 & 2 (`b203..b206 -> b207`) in Tier-1 `BufReaches` -/

private abbrev blk203 : V4Block := mlkemV5Encaps1_l1.blocks[203]!
private abbrev blk204 : V4Block := mlkemV5Encaps1_l1.blocks[204]!
private abbrev blk205 : V4Block := mlkemV5Encaps1_l1.blocks[205]!
private abbrev blk206 : V4Block := mlkemV5Encaps1_l1.blocks[206]!
private theorem hBlk203 : mlkemV5Encaps1_l1.blocks[203]? = some blk203 := rfl
private theorem hBlk204 : mlkemV5Encaps1_l1.blocks[204]? = some blk204 := rfl
private theorem hBlk205 : mlkemV5Encaps1_l1.blocks[205]? = some blk205 := rfl
private theorem hBlk206 : mlkemV5Encaps1_l1.blocks[206]? = some blk206 := rfl

private theorem blk203_ops : blk203.ops =
    [.pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 10],
     .pure (.const .w32 248#32) [], .pure (.zext .w32 .w64) [0]] := rfl
private theorem blk203_term : blk203.term = .br 204
    [27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 2, 11, 10, 9, 8, 0, 7, 6, 5, 4] := rfl
private theorem blk204_take15 : blk204.ops.take 15 =
    [.pure (.bin .add .w64) [15, 4], .load .w64 0, .isaRaw 259 [0], .pure (.symAddr 34 0) [],
     .pure (.const .w64 4095#64) [], .pure (.bin .and .w64) [1, 0], .pure (.bin .add .w64) [31, 0],
     .load .w128 0, .isaRaw 5153 [32], .pure (.const .w64 18446744073709551600#64) [],
     .pure (.bin .add .w64) [19, 0], .load .w128 0, .pure (.const .w64 16#64) [],
     .pure (.bin .add .w64) [2, 0], .load .w128 0] := rfl
private theorem blk204_drop42 : blk204.ops.drop 42 =
    [.pure (.const .w64 18446744073709551600#64) [], .pure (.bin .add .w64) [52, 0], .store .w128 0 3,
     .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [1, 0], .store .w128 0 4,
     .pure (.const .w64 32#64) [], .pure (.bin .add .w64) [56, 0], .pure .boolNot [25]] := rfl
private theorem blk204_term : blk204.term = .condBr 0 204
    [74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 1, 57, 56, 55, 54, 32, 52, 51, 50, 49] 205
    [74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 40, 62, 60, 59, 57, 56, 55, 54, 52, 51, 50, 49] := rfl
private theorem blk205_ops : blk205.ops =
    [.pure (.const .w64 0#64) [], .pure (.bin .or .w64) [0, 10],
     .pure (.const .w32 124#32) [], .pure (.zext .w32 .w64) [0]] := rfl
private theorem blk205_term : blk205.term = .br 206
    [27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 2, 11, 10, 9, 8, 0, 7, 6, 5, 4] := rfl
private theorem blk206_take16 : blk206.ops.take 16 =
    [.pure (.bin .add .w64) [15, 4], .load .w32 0, .isaRaw 258 [0], .pure (.symAddr 35 0) [],
     .pure (.const .w64 4095#64) [], .pure (.bin .and .w64) [1, 0], .pure (.bin .add .w64) [29, 0],
     .load .w128 0, .pure (.const .w64 4#64) [], .pure (.bin .sub .w64) [13, 0],
     .pure (.const .w64 18446744073709551600#64) [], .pure (.bin .add .w64) [20, 0], .load .w128 0,
     .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0] := rfl
private theorem blk206_drop38 : blk206.ops.drop 38 =
    [.pure (.const .w64 18446744073709551600#64) [], .pure (.bin .add .w64) [48, 0], .store .w128 0 3,
     .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [1, 0], .store .w128 0 4,
     .pure (.const .w64 32#64) [], .pure (.bin .add .w64) [52, 0], .pure .boolNot [23]] := rfl
private theorem blk206_term : blk206.term = .condBr 0 206
    [70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 1, 53, 52, 51, 50, 35, 48, 47, 46, 45] 207
    [70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 56, 55, 53, 52, 51, 50, 48, 47, 46, 45] := rfl

private theorem zeta_tbl_layer2_fin (c : Fin 16) :
    simdTbl16b ((word64OfBytesLE zetaAtom.bytes (248 - 8 * c.val)).zeroExtend 128) cst1b0Val =
      hwZetaTblLayer2 c.val := by revert c; decide +kernel

private theorem zeta_tbl_layer4_fin (c : Fin 16) :
    simdTbl16b ((word32OfBytesLE zetaAtom.bytes (124 - 4 * c.val)).zeroExtend 128) cst1c0Val =
      hwZetaTblLayer4 c.val := by revert c; decide +kernel

private theorem insertLane128_64_or_eq_zip1 (a b : BitVec 128) :
    (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.insertLane128 64 64)
      [.v128 (a ||| a), .v128 b]) = .v128 (simdZip1_2d a b) := by
  simp only [evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.as128, bvInsertBits, simdZip1_2d,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64,
    Fin.val_zero, Fin.val_one, Nat.mul_zero, ↓reduceIte]
  apply congrArg Val.v128
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ofNat, Nat.zero_add, hi, decide_true, Bool.true_and, Bool.or_self]
  by_cases h64 : i < 64
  · simp [h64]
  · have hi64 : i - 64 < 128 := by omega
    have hlt64 : i - 64 < 64 := by omega
    have htest : Nat.testBit 18446744073709551615 (i - 64) = true := by
      rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 by decide, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hlt64
    simp [h64, decide_eq_true hi64, hlt64, htest]

private structure InvCtx where
  symAddr : SymId → BitVec 64
  ab : AllocaId → BitVec 64
  tls : BitVec 64
  uPtr : BitVec 64
  zetasPtr : BitVec 64
  ro1b0Ptr : BitVec 64
  ro1c0Ptr : BitVec 64
  aRowBase : BitVec 64
  rHatBase : BitVec 64
  e1Ptr16 : BitVec 64
  uOff16 : BitVec 64
  row1Val : BitVec 64
  row1536Val : BitVec 64
  hSym33 : symAddr 33 = zetasPtr + 134#64
  hSym34 : symAddr 34 = ro1b0Ptr
  hSym35 : symAddr 35 = ro1c0Ptr

private def invSymMap : SymId → Option SymVal
  | 34 => some (.ptr 3 0) | 35 => some (.ptr 4 0) | _ => none
private def invAllocaMap : AllocaId → Option SymVal | 0 => some (.ptr 0 0) | _ => none

private def InvCtx.bases (ctx : InvCtx) : Nat → BitVec 64
  | 0 => ctx.ab 0 | 1 => ctx.uPtr | 2 => ctx.zetasPtr
  | 3 => ctx.ro1b0Ptr | 4 => ctx.ro1c0Ptr | _ => 0#64

private def InvCtx.sbufs (ctx : InvCtx) (fLo fU : Nat → BitVec 128)
    (cLo cU : List (Nat × BitVec 128) := []) : List SymBuf :=
  [ { base := ctx.ab 0, len := 2224, dq := .full, chunk16 := some fLo, cache16 := cLo },
    { base := ctx.uPtr, len := 512, dq := .full, chunk16 := some fU, cache16 := cU },
    { base := ctx.zetasPtr, len := 256, dq := .discarded, constBytes := some zetaAtom.bytes },
    { base := ctx.ro1b0Ptr, len := 16, dq := .discarded, chunk16 := some (fun _ => cst1b0Val) },
    { base := ctx.ro1c0Ptr, len := 16, dq := .discarded, chunk16 := some (fun _ => cst1c0Val) } ]

private def InvCtx.mem (ctx : InvCtx) (loBs uBs : List (BitVec 8)) : BufMem :=
  [.init (ctx.ab 0) .full loBs, .init ctx.uPtr .full uBs,
   .init ctx.zetasPtr .discarded zetaAtom.bytes,
   .init ctx.ro1b0Ptr .discarded (leBytes128 cst1b0Val),
   .init ctx.ro1c0Ptr .discarded (leBytes128 cst1c0Val)]

private theorem InvCtx.hBases (ctx : InvCtx) (fLo fU : Nat → BitVec 128)
    (cLo cU : List (Nat × BitVec 128)) :
    ∀ i sb, (ctx.sbufs fLo fU cLo cU)[i]? = some sb → sb.base = ctx.bases i := by
  intro i sb h; rcases i with _ | _ | _ | _ | _ | i <;> simp [InvCtx.sbufs] at h <;> subst h <;> rfl

private theorem InvCtx.hSym (ctx : InvCtx) :
    ∀ s sv, invSymMap s = some sv → sv.eval ctx.bases = .int .w64 (ctx.symAddr s) := by
  intro s sv h; unfold invSymMap at h; split at h <;> cases h
  · simp [SymVal.eval, InvCtx.bases, ctx.hSym34]
  · simp [SymVal.eval, InvCtx.bases, ctx.hSym35]

private theorem InvCtx.hAlloca (ctx : InvCtx) :
    ∀ slot sv, invAllocaMap slot = some sv → sv.eval ctx.bases = .int .w64 (ctx.ab slot) := by
  intro slot sv h; unfold invAllocaMap at h; split at h <;> cases h; simp [SymVal.eval, InvCtx.bases]

private theorem symBuf_ro16_init (base : BitVec 64) (v : BitVec 128) :
    SymBuf.Matches { base := base, len := 16, dq := .discarded, chunk16 := some (fun _ => v) }
      (.init base .discarded (leBytes128 v)) := by
  refine ⟨leBytes128 v, rfl, AtomSep.length_leBytes128 v, by dsimp only; decide,
    (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
    fun _ k hF _ hk => ?_⟩
  cases hF; dsimp only at hk
  have hk0 : k = 0 := by omega
  subst hk0; simp only [Nat.mul_zero, List.drop_zero, List.take_of_length_le (Nat.le_of_eq (AtomSep.length_leBytes128 v))]; rfl

private theorem inv_match_init (ctx : InvCtx) {loBs uBs : List (BitVec 8)}
    (hLo : loBs.length = 2224) (hU : uBs.length = 512) :
    SymBufsMatch (ctx.sbufs (fun k => word128OfBytesLE loBs (16 * k)) (fun k => word128OfBytesLE uBs (16 * k)))
      (ctx.mem loBs uBs) := by
  dsimp only [InvCtx.sbufs, InvCtx.mem]
  refine symBufsMatch_cons (symBuf_init_chunk16 hLo (by decide))
    (symBufsMatch_cons (symBuf_init_chunk16 hU (by decide))
    (symBufsMatch_cons ?_
    (symBufsMatch_cons (symBuf_ro16_init ctx.ro1b0Ptr cst1b0Val)
    (symBufsMatch_cons (symBuf_ro16_init ctx.ro1c0Ptr cst1c0Val) symBufsMatch_nil))))
  rw [← zetaAtom_bytes_len]; exact SymBuf.Matches.init_constBytes (by rw [zetaAtom_bytes_len]; decide)

private theorem inv_match_elim (ctx : InvCtx) {loBs uBs : List (BitVec 8)}
    {cLo cU : List (Nat × BitVec 128)} {m' : BufMem}
    (hLo : loBs.length = 2224) (hU : uBs.length = 512)
    (hM : SymBufsMatch (ctx.sbufs (fun k => word128OfBytesLE loBs (16 * k))
      (fun k => word128OfBytesLE uBs (16 * k)) cLo cU) m') :
    ∃ loBs' uBs' : List (BitVec 8), m' = ctx.mem loBs' uBs' ∧ loBs'.length = 2224 ∧ uBs'.length = 512 ∧
      (∀ k, lookupNat cLo (16 * k) = none → 16 * k + 16 ≤ 2224 →
        (loBs'.drop (16 * k)).take 16 = (loBs.drop (16 * k)).take 16) ∧
      (∀ off v, lookupNat cU off = some v → (uBs'.drop off).take 16 = Val.encodeLE .w128 (.v128 v)) ∧
      (∀ k, lookupNat cU (16 * k) = none → 16 * k + 16 ≤ 512 →
        (uBs'.drop (16 * k)).take 16 = (uBs.drop (16 * k)).take 16) := by
  rcases symBufsMatch_cons_elim hM with ⟨b0, r0, rfl, h0, hM1⟩
  rcases symBufsMatch_cons_elim hM1 with ⟨b1, r1, rfl, h1, hM2⟩
  rcases symBufsMatch_cons_elim hM2 with ⟨b2, r2, rfl, h2, hM3⟩
  rcases symBufsMatch_cons_elim hM3 with ⟨b3, r3, rfl, h3, hM4⟩
  rcases symBufsMatch_cons_elim hM4 with ⟨b4, r4, rfl, h4, hM5⟩
  cases MlKemV5BufSim.symBufsMatch_nil_elim hM5
  rcases h0 with ⟨lo', rfl, hLo', _, _, _, _, hLoCh⟩
  rcases h1 with ⟨u', rfl, hU', _, _, hUC, _, hUCh⟩
  rcases h2 with ⟨z', rfl, _, _, hZCb, _, _, _⟩
  rcases h3 with ⟨r3', rfl, h3L, _, _, _, _, h3Ch⟩
  rcases h4 with ⟨r4', rfl, h4L, _, _, _, _, h4Ch⟩
  dsimp only at hLo' hU' hLoCh hUC hUCh h3L h4L h3Ch h4Ch
  have hz : z' = zetaAtom.bytes := hZCb zetaAtom.bytes rfl
  have hr3 : r3' = leBytes128 cst1b0Val := list_eq_of_chunks16 (n := 1) h3L (AtomSep.length_leBytes128 _) fun k hk => by
    have hk0 : k = 0 := by omega
    subst hk0; rw [h3Ch _ 0 rfl rfl (by omega), Nat.mul_zero, List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq (AtomSep.length_leBytes128 _))]; rfl
  have hr4 : r4' = leBytes128 cst1c0Val := list_eq_of_chunks16 (n := 1) h4L (AtomSep.length_leBytes128 _) fun k hk => by
    have hk0 : k = 0 := by omega
    subst hk0; rw [h4Ch _ 0 rfl rfl (by omega), Nat.mul_zero, List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq (AtomSep.length_leBytes128 _))]; rfl
  subst hz; subst hr3; subst hr4
  exact ⟨lo', u', rfl, hLo', hU',
    fun k hN hL => by rw [hLoCh _ k rfl hN hL, chunk16_eq_encodeLE loBs (16 * k) (by omega)],
    fun off v h => (hUC off v h).2.2,
    fun k hN hL => by rw [hUCh _ k rfl hN hL, chunk16_eq_encodeLE uBs (16 * k) (by omega)]⟩

private def invSargs203 (ctx : InvCtx) : List SymVal :=
  [.ptrPage 3 0, .val (.int .w64 20159#64), .ptrPage 4 0, .val (.int .w64 1441#64),
   .val (.int .w64 55457#64), .val (.int .w64 (ctx.ab 0 + 2224#64)), .val (.int .w64 ctx.aRowBase),
   .val (.int .w64 (ctx.zetasPtr + 134#64)), .val (.v128 0#128), .val (.int .w64 ctx.row1536Val),
   .ptr 2 0, .val (.v128 5316993114016037027336470557871834112#128), .val (.v128 (dup8x16 62209#16)),
   .val (.v128 323002139300386343124531078118684750591#128), .ptr 1 16, .val (.v128 (dup8x16 3329#16)),
   .val (.int .w64 ctx.e1Ptr16), .val (.int .w64 ctx.uOff16), .val (.int .w64 ctx.row1Val),
   .val (.int .w64 ctx.rHatBase), .val (.int .w64 62209#64), .val (.int .w64 (ctx.ab 0 + 4304#64)),
   .val (.int .w64 3329#64), .ptr 1 0]

private def invSargs204 (ctx : InvCtx) (c : Nat) : List SymVal :=
  [.ptrPage 3 0, .val (.int .w64 20159#64), .ptrPage 4 0, .val (.int .w64 1441#64),
   .val (.int .w64 55457#64), .val (.int .w64 (ctx.ab 0 + 2224#64)), .val (.int .w64 ctx.aRowBase),
   .val (.int .w64 (ctx.zetasPtr + 134#64)), .val (.v128 0#128), .val (.int .w64 ctx.row1536Val),
   .ptr 2 0, .val (.v128 5316993114016037027336470557871834112#128), .val (.v128 (dup8x16 62209#16)),
   .val (.v128 323002139300386343124531078118684750591#128), .ptr 1 16, .val (.v128 (dup8x16 3329#16)),
   .ptr 1 (16 + 32 * c), .val (.int .w64 ctx.e1Ptr16), .val (.int .w64 ctx.uOff16),
   .val (.int .w64 ctx.row1Val), .val (.int .w64 ctx.rHatBase), .val (.int .w64 (BitVec.ofNat 64 (248 - 8 * c))),
   .val (.int .w64 62209#64), .val (.int .w64 (ctx.ab 0 + 4304#64)), .val (.int .w64 3329#64), .ptr 1 0]

private def invSargs205 (ctx : InvCtx) : List SymVal :=
  [.ptrPage 3 0, .val (.int .w64 20159#64), .ptrPage 4 0, .val (.int .w64 1441#64),
   .val (.int .w64 55457#64), .val (.int .w64 (ctx.ab 0 + 2224#64)), .val (.int .w64 ctx.aRowBase),
   .val (.int .w64 (ctx.zetasPtr + 134#64)), .val (.v128 0#128), .val (.int .w64 ctx.row1536Val),
   .ptr 2 0, .val (.v128 5316993114016037027336470557871834112#128), .val (.v128 (dup8x16 20159#16)),
   .val (.v128 (dup8x16 62209#16)), .ptr 1 16, .val (.v128 (dup8x16 3329#16)),
   .val (.int .w64 ctx.e1Ptr16), .val (.int .w64 ctx.uOff16), .val (.int .w64 ctx.row1Val),
   .val (.int .w64 ctx.rHatBase), .val (.int .w64 62209#64), .val (.int .w64 (ctx.ab 0 + 4304#64)),
   .val (.int .w64 3329#64), .ptr 1 0]

private def invSargs206 (ctx : InvCtx) (c : Nat) : List SymVal :=
  [.ptrPage 3 0, .val (.int .w64 20159#64), .ptrPage 4 0, .val (.int .w64 1441#64),
   .val (.int .w64 55457#64), .val (.int .w64 (ctx.ab 0 + 2224#64)), .val (.int .w64 ctx.aRowBase),
   .val (.int .w64 (ctx.zetasPtr + 134#64)), .val (.v128 0#128), .val (.int .w64 ctx.row1536Val),
   .ptr 2 0, .val (.v128 5316993114016037027336470557871834112#128), .val (.v128 (dup8x16 20159#16)),
   .val (.v128 (dup8x16 62209#16)), .ptr 1 16, .val (.v128 (dup8x16 3329#16)),
   .ptr 1 (16 + 32 * c), .val (.int .w64 ctx.e1Ptr16), .val (.int .w64 ctx.uOff16),
   .val (.int .w64 ctx.row1Val), .val (.int .w64 ctx.rHatBase), .val (.int .w64 (BitVec.ofNat 64 (124 - 4 * c))),
   .val (.int .w64 62209#64), .val (.int .w64 (ctx.ab 0 + 4304#64)), .val (.int .w64 3329#64), .ptr 1 0]

private def invSargs207 (ctx : InvCtx) : List SymVal :=
  [.ptrPage 3 0, .val (.int .w64 20159#64), .ptrPage 4 0, .val (.int .w64 1441#64),
   .val (.int .w64 55457#64), .val (.int .w64 (ctx.ab 0 + 2224#64)), .val (.int .w64 ctx.aRowBase),
   .val (.int .w64 (ctx.zetasPtr + 134#64)), .val (.v128 0#128), .val (.int .w64 ctx.row1536Val),
   .ptr 2 0, .val (.v128 5316993114016037027336470557871834112#128), .val (.v128 (dup8x16 20159#16)),
   .ptr 1 16, .val (.v128 (dup8x16 3329#16)), .val (.int .w64 ctx.e1Ptr16), .val (.int .w64 ctx.uOff16),
   .val (.int .w64 ctx.row1Val), .val (.int .w64 ctx.rHatBase), .val (.int .w64 62209#64),
   .val (.int .w64 (ctx.ab 0 + 4304#64)), .val (.int .w64 3329#64), .ptr 1 0]

private theorem b204_ops15_41 (vLo vHi zRaw : BitVec 128) (zOff : BitVec 64) (sbufs : List SymBuf)
    (x1 x2 x4 x5 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x26 : SymVal)
    (tail : List SymVal) :
    let e15 : List SymVal :=
      [.val (.v128 vHi), x1, x2, .val (.v128 vLo), x4, x5,
       .val (.v128 (dup8x16 ((20159#64).truncate 16))), .val (.v128 cst1b0Val),
       x8, x9, x10, x11, .val (.v128 zRaw), x13, x14,
       x15, x16, x17, x18, .val (.int .w64 zOff), x20, x21, x22, x23, x24,
       .val (.v128 (dup8x16 3329#16)), x26,
       .val (.v128 323002139300386343124531078118684750591#128),
       .val (.v128 (dup8x16 62209#16)),
       .val (.v128 5316993114016037027336470557871834112#128)] ++ tail
    let pair := hwInvNttLayer2Pair vLo vHi (simdTbl16b zRaw cst1b0Val)
    ∃ e42, stepMlKemOpsFast invSymMap invAllocaMap ((blk204.ops.drop 15).take 27) e15 sbufs = some (e42, sbufs) ∧
      symEnvGet e42 1 = .val (.v128 pair.1) ∧ symEnvGet e42 0 = .val (.v128 pair.2) ∧
      symEnvGet e42 19 = .val (.bool (zOff - 8#64 - 120#64 == 0#64)) ∧
      symEnvGet e42 25 = .val (.int .w64 (zOff - 8#64)) ∧
      symEnvGet e42 33 = .val (.v128 (dup8x16 20159#16)) ∧ e42.drop 27 = e15 := by
  intro e15 pair
  have h1024 : (5316993114016037027336470557871834112#128 : BitVec 128) = dup8x16 1024#16 := by decide
  have hm3329 : (323002139300386343124531078118684750591#128 : BitVec 128) = dup8x16 0xf2ff#16 := by decide
  have h20159 : (20159#64).truncate 16 = 20159#16 := by decide
  have hEq : ∃ e42, stepMlKemOpsFast invSymMap invAllocaMap ((blk204.ops.drop 15).take 27) e15 sbufs = some (e42, sbufs) ∧
      symEnvGet e42 1 = .val (.v128 (let a := simdTrn1_4s vLo vHi; let b := simdTrn2_4s vLo vHi
        let zt := simdTbl16b zRaw cst1b0Val
        let a' := simdMla8h (simdAdd8h b a) (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h b a) (dup8x16 ((20159#64).truncate 16))) 5316993114016037027336470557871834112#128) 11) 323002139300386343124531078118684750591#128
        let b' := simdSub8h (simdSshr8h (simdSqdmulh8h (simdSub8h b a) zt) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h b a) (simdMul8h zt (dup8x16 62209#16))) (dup8x16 3329#16)) 1)
        simdTrn1_4s a' b')) ∧
      symEnvGet e42 0 = .val (.v128 (let a := simdTrn1_4s vLo vHi; let b := simdTrn2_4s vLo vHi
        let zt := simdTbl16b zRaw cst1b0Val
        let a' := simdMla8h (simdAdd8h b a) (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h b a) (dup8x16 ((20159#64).truncate 16))) 5316993114016037027336470557871834112#128) 11) 323002139300386343124531078118684750591#128
        let b' := simdSub8h (simdSshr8h (simdSqdmulh8h (simdSub8h b a) zt) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h b a) (simdMul8h zt (dup8x16 62209#16))) (dup8x16 3329#16)) 1)
        simdTrn2_4s a' b')) ∧
      symEnvGet e42 19 = .val (.bool (zOff - 8#64 - 120#64 == 0#64)) ∧
      symEnvGet e42 25 = .val (.int .w64 (zOff - 8#64)) ∧
      symEnvGet e42 33 = .val (.v128 (dup8x16 ((20159#64).truncate 16))) ∧ e42.drop 27 = e15 :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hEq with ⟨e42, hSt, h1, h0, hc, hz, hd, hdr⟩
  refine ⟨e42, hSt, ?_, ?_, hc, hz, ?_, hdr⟩
  · rw [h1, h1024, hm3329, h20159]; rfl
  · rw [h0, h1024, hm3329, h20159]; rfl
  · rw [hd, h20159]

private theorem b206_ops16_37 (vLo vHi zRaw : BitVec 128) (zNext : BitVec 64) (sbufs : List SymBuf)
    (x1 x2 x4 x5 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 : SymVal)
    (tail : List SymVal) :
    let e16 : List SymVal :=
      [.val (.v128 vHi), x1, x2, .val (.v128 vLo), x4, x5, .val (.int .w64 zNext), x7,
       .val (.v128 cst1c0Val), x8, x9, x10, x11, .val (.v128 zRaw), x12, x14,
       x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, .val (.v128 (dup8x16 3329#16)),
       x25, .val (.v128 (dup8x16 62209#16))] ++ tail
    let pair := hwInvNttLayer4Pair vLo vHi (simdTbl16b zRaw cst1c0Val)
    ∃ e38, stepMlKemOpsFast invSymMap invAllocaMap ((blk206.ops.drop 16).take 22) e16 sbufs = some (e38, sbufs) ∧
      symEnvGet e38 1 = .val (.v128 pair.1) ∧ symEnvGet e38 0 = .val (.v128 pair.2) ∧
      symEnvGet e38 17 = .val (.bool (zNext - 60#64 == 0#64)) ∧ e38.drop 22 = e16 := by
  intro e16 pair
  have hEq : ∃ e38, stepMlKemOpsFast invSymMap invAllocaMap ((blk206.ops.drop 16).take 22) e16 sbufs = some (e38, sbufs) ∧
      symEnvGet e38 1 = .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (.insertLane128 64 64)
        [.v128 (let a := simdZip1_2d vLo vHi; let b := simdZip2_2d vLo vHi; simdAdd8h b a ||| simdAdd8h b a),
         .v128 (let a := simdZip1_2d vLo vHi; let b := simdZip2_2d vLo vHi; let zt := simdTbl16b zRaw cst1c0Val
          hwMontMulVec8h (simdSub8h b a) zt)]) ∧
      symEnvGet e38 0 = .val (.v128 pair.2) ∧
      symEnvGet e38 17 = .val (.bool (zNext - 60#64 == 0#64)) ∧ e38.drop 22 = e16 :=
    ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  rcases hEq with ⟨e38, hSt, h1, h0, hc, hdr⟩
  refine ⟨e38, hSt, ?_, h0, hc, hdr⟩
  rw [h1, insertLane128_64_or_eq_zip1]; rfl

private theorem inv_step_b203 (ctx : InvCtx) {Stop : StepOutcome → BufMem → Prop}
    {loBs uBs : List (BitVec 8)} (hLo : loBs.length = 2224) (hU : uBs.length = 512)
    (hCont : BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 204
      ((invSargs204 ctx 0).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs uBs) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 203
      ((invSargs203 ctx).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs uBs) arm64BufRawSem := by
  let fLo := fun k => word128OfBytesLE loBs (16 * k); let fU := fun k => word128OfBytesLE uBs (16 * k)
  refine bufReaches_br_split_movPtr (b := 203) (nextBlk := 204) (blk := blk203)
    (ops1 := [.pure (.const .w64 0#64) []]) (ops2a := [.pure (.const .w32 248#32) [], .pure (.zext .w32 .w64) [0]])
    (ops2b := []) (zVar := 0) (pVar := 10) (i := 1) (off := 16)
    hBlk203 blk203_ops blk203_term (ctx.hBases fLo fU [] []) ctx.hSym ctx.hAlloca
    rfl rfl rfl rfl rfl (inv_match_init ctx hLo hU) fun m' hM' => ?_
  rcases inv_match_elim ctx hLo hU hM' with ⟨lo', u', rfl, hLo', hU', hLoP, _, hUP⟩
  have h1 : lo' = loBs := list_eq_of_chunks16 (n := 139) hLo' hLo fun k hk => hLoP k rfl (by omega)
  have h2 : u' = uBs := list_eq_of_chunks16 (n := 32) hU' hU fun k hk => hUP k rfl (by omega)
  subst h1; subst h2; exact hCont

private theorem inv_step_b205 (ctx : InvCtx) {Stop : StepOutcome → BufMem → Prop}
    {loBs uBs : List (BitVec 8)} (hLo : loBs.length = 2224) (hU : uBs.length = 512)
    (hCont : BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 206
      ((invSargs206 ctx 0).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs uBs) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 205
      ((invSargs205 ctx).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs uBs) arm64BufRawSem := by
  let fLo := fun k => word128OfBytesLE loBs (16 * k); let fU := fun k => word128OfBytesLE uBs (16 * k)
  refine bufReaches_br_split_movPtr (b := 205) (nextBlk := 206) (blk := blk205)
    (ops1 := [.pure (.const .w64 0#64) []]) (ops2a := [.pure (.const .w32 124#32) [], .pure (.zext .w32 .w64) [0]])
    (ops2b := []) (zVar := 0) (pVar := 10) (i := 1) (off := 16)
    hBlk205 blk205_ops blk205_term (ctx.hBases fLo fU [] []) ctx.hSym ctx.hAlloca
    rfl rfl rfl rfl rfl (inv_match_init ctx hLo hU) fun m' hM' => ?_
  rcases inv_match_elim ctx hLo hU hM' with ⟨lo', u', rfl, hLo', hU', hLoP, _, hUP⟩
  have h1 : lo' = loBs := list_eq_of_chunks16 (n := 139) hLo' hLo fun k hk => hLoP k rfl (by omega)
  have h2 : u' = uBs := list_eq_of_chunks16 (n := 32) hU' hU fun k hk => hUP k rfl (by omega)
  subst h1; subst h2; exact hCont

private theorem inv_b204_iter (ctx : InvCtx) {Stop : StepOutcome → BufMem → Prop}
    {loBs uBs : List (BitVec 8)} {pIn : Poly16} {c : Nat}
    (hpSize : pIn.size = 256) (hC : c < 16) (hLo : loBs.length = 2224) (hU : uBs.length = 512)
    (hV0 : word128OfBytesLE uBs (32 * c) = PolyVec128 pIn ⟨2 * c, by omega⟩)
    (hV1 : word128OfBytesLE uBs (32 * c + 16) = PolyVec128 pIn ⟨2 * c + 1, by omega⟩)
    (hCont : ∀ uBs' : List (BitVec 8), uBs'.length = 512 →
      (uBs'.drop (32 * c)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 (neonInvNttStage16 2 127 true pIn).1 ⟨2 * c, by omega⟩)) →
      (uBs'.drop (32 * c + 16)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 (neonInvNttStage16 2 127 true pIn).1 ⟨2 * c + 1, by omega⟩)) →
      (∀ k, 16 * k + 16 ≤ 512 → 16 * k ≠ 32 * c → 16 * k ≠ 32 * c + 16 →
        (uBs'.drop (16 * k)).take 16 = (uBs.drop (16 * k)).take 16) →
      if decide (c + 1 < 16) then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 204
          ((invSargs204 ctx (c + 1)).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs uBs') arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 205
          ((invSargs205 ctx).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs uBs') arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 204
      ((invSargs204 ctx c).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs uBs) arm64BufRawSem := by
  let fLo := fun k => word128OfBytesLE loBs (16 * k); let fU := fun k => word128OfBytesLE uBs (16 * k)
  let sbufs0 := ctx.sbufs fLo fU; have hB0 := ctx.hBases fLo fU [] []
  let z64 := word64OfBytesLE zetaAtom.bytes (248 - 8 * c)
  let zRaw : BitVec 128 := z64.zeroExtend 128
  let vLo := fU (2 * c); let vHi := fU (2 * c + 1)
  have hzOffN : (BitVec.ofNat 64 (248 - 8 * c)).toNat = 248 - 8 * c := by rw [BitVec.toNat_ofNat]; omega
  let e15 : List SymVal :=
    [.val (.v128 vHi), .ptr 1 (32 * c + 16), .val (.int .w64 16#64), .val (.v128 vLo),
     .ptr 1 (32 * c), .val (.int .w64 18446744073709551600#64),
     .val (.v128 (dup8x16 ((20159#64).truncate 16))), .val (.v128 cst1b0Val),
     .ptr 3 0, .ptrPageOff 3 0, .val (.int .w64 4095#64), .ptr 3 0,
     .val (.v128 zRaw), .val (.int .w64 z64), .ptr 2 (248 - 8 * c)] ++ (invSargs204 ctx c).reverse
  have hz64Dec : Val.decodeLE .w64 ((zetaAtom.bytes.drop (248 - 8 * c)).take 8) = .int .w64 z64 :=
    zeta_decodeLE_w64_fin ⟨c, hC⟩
  have hPre : stepMlKemOpsFast invSymMap invAllocaMap (blk204.ops.take 15) (invSargs204 ctx c).reverse sbufs0 = some (e15, sbufs0) := by
    rw [blk204_take15]
    refine stepMlKemOps_cons (stepOp_addPtr_pos' (pv := 15) (kv := 4) (idx := 2) (off := 0) (off' := 248 - 8 * c) (k := BitVec.ofNat 64 (248 - 8 * c)) rfl rfl (by omega) (by omega))
      (stepMlKemOps_cons (stepOp_load64 (av := 0) (idx := 2) (off := 248 - 8 * c) (v := z64) rfl rfl (by change _ ≤ 256; omega) rfl rfl hz64Dec)
      (stepMlKemOps_cons rfl (stepMlKemOps_cons rfl (stepMlKemOps_cons rfl (stepMlKemOps_cons rfl (stepMlKemOps_cons rfl
      (stepMlKemOps_cons rfl (stepMlKemOps_cons rfl (stepMlKemOps_cons rfl
      (stepMlKemOps_cons (stepOp_addPtr_sub' (pv := 19) (kv := 0) (idx := 1) (off := 16 + 32 * c) (d := 16) (off' := 32 * c) (k := 18446744073709551600#64) rfl rfl (by decide) (by decide) (by omega) (by omega))
      (stepMlKemOps_cons (stepOp_load128' (av := 0) (idx := 1) (off := 32 * c) (j := 2 * c) (f := fU) rfl rfl (by change _ ≤ 512; omega) (by omega) rfl rfl (by omega))
      (stepMlKemOps_cons rfl
      (stepMlKemOps_cons (stepOp_addPtr_pos' (pv := 2) (kv := 0) (idx := 1) (off := 32 * c) (off' := 32 * c + 16) (k := 16#64) rfl rfl (by decide) rfl)
      (stepMlKemOps_cons (stepOp_load128' (av := 0) (idx := 1) (off := 32 * c + 16) (j := 2 * c + 1) (f := fU) rfl rfl (by change _ ≤ 512; omega) (by omega) rfl rfl (by omega))
        (by dsimp only [stepMlKemOpsFast, e15, zRaw, vLo, vHi, evalCorePureOp, evalBinOp, argAt, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte]
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              List.map_cons, List.map_nil, Nat.add_zero])))))))))))))))
  let out0 := (hwInvNttLayer2Pair vLo vHi (simdTbl16b zRaw cst1b0Val)).1
  let out1 := (hwInvNttLayer2Pair vLo vHi (simdTbl16b zRaw cst1b0Val)).2
  rcases b204_ops15_41 vLo vHi zRaw (BitVec.ofNat 64 (248 - 8 * c)) sbufs0
      (.ptr 1 (32 * c + 16)) (.val (.int .w64 16#64)) (.ptr 1 (32 * c)) (.val (.int .w64 18446744073709551600#64))
      (.ptr 3 0) (.ptrPageOff 3 0) (.val (.int .w64 4095#64)) (.ptr 3 0)
      (.val (.int .w64 z64)) (.ptr 2 (248 - 8 * c))
      (.ptr 1 0) (.val (.int .w64 3329#64)) (.val (.int .w64 (ctx.ab 0 + 4304#64))) (.val (.int .w64 62209#64))
      (.val (.int .w64 ctx.rHatBase)) (.val (.int .w64 ctx.row1Val)) (.val (.int .w64 ctx.uOff16))
      (.val (.int .w64 ctx.e1Ptr16)) (.ptr 1 (16 + 32 * c)) (.ptr 1 16)
      ([.ptr 2 0, .val (.int .w64 ctx.row1536Val), .val (.v128 0#128), .val (.int .w64 (ctx.zetasPtr + 134#64)),
        .val (.int .w64 ctx.aRowBase), .val (.int .w64 (ctx.ab 0 + 2224#64)), .val (.int .w64 55457#64),
        .val (.int .w64 1441#64), .ptrPage 4 0, .val (.int .w64 20159#64), .ptrPage 3 0])
    with ⟨e42, he42, hOut0, hOut1, hCondEq, hZNext, hDup20159, hDrop42⟩
  have hE15Eq : e15 =
      ([.val (.v128 vHi), .ptr 1 (32 * c + 16), .val (.int .w64 16#64), .val (.v128 vLo),
        .ptr 1 (32 * c), .val (.int .w64 18446744073709551600#64),
        .val (.v128 (dup8x16 ((20159#64).truncate 16))), .val (.v128 cst1b0Val),
        .ptr 3 0, .ptrPageOff 3 0, .val (.int .w64 4095#64), .ptr 3 0,
        .val (.v128 zRaw), .val (.int .w64 z64), .ptr 2 (248 - 8 * c),
        .ptr 1 0, .val (.int .w64 3329#64), .val (.int .w64 (ctx.ab 0 + 4304#64)), .val (.int .w64 62209#64),
        .val (.int .w64 (BitVec.ofNat 64 (248 - 8 * c))), .val (.int .w64 ctx.rHatBase),
        .val (.int .w64 ctx.row1Val), .val (.int .w64 ctx.uOff16), .val (.int .w64 ctx.e1Ptr16),
        .ptr 1 (16 + 32 * c), .val (.v128 (dup8x16 3329#16)), .ptr 1 16,
        .val (.v128 323002139300386343124531078118684750591#128), .val (.v128 (dup8x16 62209#16)),
        .val (.v128 5316993114016037027336470557871834112#128)] ++
       [.ptr 2 0, .val (.int .w64 ctx.row1536Val), .val (.v128 0#128), .val (.int .w64 (ctx.zetasPtr + 134#64)),
        .val (.int .w64 ctx.aRowBase), .val (.int .w64 (ctx.ab 0 + 2224#64)), .val (.int .w64 55457#64),
        .val (.int .w64 1441#64), .ptrPage 4 0, .val (.int .w64 20159#64), .ptrPage 3 0]) := rfl
  have hDrop42' : e42.drop 27 = e15 := hDrop42.trans hE15Eq.symm
  have hCurU16 : symEnvGet e42 51 = .ptr 1 (16 + 32 * c) := by
    rw [show (51 : Nat) = 27 + 24 by decide]; simp only [symEnvGet, List.getD, ← List.getElem?_drop, hDrop42']; rfl
  let sbufs1 := ctx.sbufs fLo fU [] [(32 * c, out0)]
  let sbufs2 := ctx.sbufs fLo fU [] [(32 * c + 16, out1), (32 * c, out0)]
  let eEnd : List SymVal :=
    .val (.bool (!(BitVec.ofNat 64 (248 - 8 * c) - 8#64 - 120#64 == 0#64))) ::
    .ptr 1 (16 + 32 * c + 32) :: .val (.int .w64 32#64) :: .ptr 1 (32 * c + 16) ::
    .val (.int .w64 16#64) :: .ptr 1 (32 * c) :: .val (.int .w64 18446744073709551600#64) :: e42
  have hSuf : stepMlKemOpsFast invSymMap invAllocaMap (blk204.ops.drop 42) e42 sbufs0 = some (eEnd, sbufs2) := by
    have hSub16 : 16 + 32 * c - 16 = 32 * c := by omega
    have hst0 := stepOp_store128 (symMap := invSymMap) (allocaMap := invAllocaMap)
      (senv := .ptr 1 (32 * c) :: .val (.int .w64 18446744073709551600#64) :: e42) (sbufs := sbufs0)
      (av := 0) (vv := 3) (idx := 1) (off := 32 * c) rfl hOut0 rfl rfl (by dsimp only; omega) (by omega) rfl
    have hst1 := stepOp_store128 (symMap := invSymMap) (allocaMap := invAllocaMap)
      (senv := .ptr 1 (32 * c + 16) :: .val (.int .w64 16#64) :: .ptr 1 (32 * c) :: .val (.int .w64 18446744073709551600#64) :: e42)
      (sbufs := sbufs1) (av := 0) (vv := 4) (idx := 1) (off := 32 * c + 16)
      rfl hOut1 rfl rfl (by dsimp only; omega) (by omega) rfl
    have hne : Nat.beq (32 * c) (32 * c + 16) = false := Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega
    have hflt : [(32 * c, out0)].filter (fun p => !Nat.beq p.1 (32 * c + 16)) = [(32 * c, out0)] := by simp [hne]
    rw [hflt] at hst1
    have hsb1 : sbufs0.set 1 { base := ctx.uPtr, len := 512, dq := .full, chunk16 := some fU, cache16 := [(32 * c, out0)], cache8 := [] } = sbufs1 := rfl
    have hsb2 : sbufs1.set 1 { base := ctx.uPtr, len := 512, dq := .full, chunk16 := some fU, cache16 := [(32 * c + 16, out1), (32 * c, out0)], cache8 := [] } = sbufs2 := rfl
    dsimp only [List.filter] at hst0 hst1; rw [hsb1] at hst0; rw [hsb2] at hst1
    rw [blk204_drop42]
    refine stepMlKemOps_cons rfl
      (stepMlKemOps_cons (stepOp_addPtr_sub' (pv := 52) (kv := 0) (idx := 1) (off := 16 + 32 * c) (d := 16) (k := 18446744073709551600#64) (by rw [symEnvGet_cons_succ]; exact hCurU16) rfl (by decide) (by decide) (by omega) (by omega))
      (stepMlKemOps_cons hst0 (stepMlKemOps_cons rfl
      (stepMlKemOps_cons (stepOp_addPtr_pos (pv := 1) (kv := 0) (idx := 1) (off := 32 * c) (k := 16#64) rfl rfl (by decide))
      (stepMlKemOps_cons hst1 (stepMlKemOps_cons rfl
      (stepMlKemOps_cons (stepOp_addPtr_pos (pv := 56) (kv := 0) (idx := 1) (off := 16 + 32 * c) (k := 32#64) (by simp only [symEnvGet_cons_succ]; exact hCurU16) rfl (by decide)) ?_)))))))
    rw [stepMlKemOpsFast_eq]
    simp only [stepMlKemOps, stepMlKemOp, List.map, symEnvGet_cons_succ, hCondEq, stepMlKemPure,
      MlKemV5BufSim.extractVals, evalCorePureOp, Option.map_some, Option.bind_some]; rfl
  have hAll : stepMlKemOpsFast invSymMap invAllocaMap blk204.ops (invSargs204 ctx c).reverse sbufs0 = some (eEnd, sbufs2) := by
    have hsp := list_split3 blk204.ops 15 27; rw [show (15 : Nat) + 27 = 42 by decide] at hsp
    rw [hE15Eq] at hPre; exact stepMlKemOpsFast_split3 hsp hPre he42 hSuf
  have hZNextEq : BitVec.ofNat 64 (248 - 8 * c) - 8#64 = BitVec.ofNat 64 (248 - 8 * (c + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hCondVal : (!(BitVec.ofNat 64 (248 - 8 * c) - 8#64 - 120#64 == 0#64)) = decide (c + 1 < 16) := by
    rw [hZNextEq]; by_cases hlt : c + 1 < 16
    · simp only [hlt, decide_true]
      have hne : BitVec.ofNat 64 (248 - 8 * (c + 1)) - 120#64 ≠ 0#64 := fun heq => by
        have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this; omega
      simp [hne]
    · have h15 : c + 1 = 16 := by omega
      simp [h15]
  refine bufReaches_condBr_of_stepMlKemOpsFast (fn := mlkemV5Encaps1_l1) (b := 204) (tb := 204) (eb := 205)
    (blk := blk204) (cond := decide (c + 1 < 16))
    hBlk204 blk204_term hB0 ctx.hSym ctx.hAlloca hAll
    (by dsimp only [eEnd]; simp only [symEnvGet_cons_zero, SymVal.eval, hCondVal])
    (inv_match_init ctx hLo hU) fun m' hM' => ?_
  rcases inv_match_elim ctx hLo hU hM' with ⟨lo', u', rfl, hLo', hU', hLoP, hUC, hUCh⟩
  have hLoEq : lo' = loBs := list_eq_of_chunks16 (n := 139) hLo' hLo fun k hk => hLoP k rfl (by omega)
  subst hLoEq
  have hPairEq : (out0, out1) =
      (PolyVec128 (neonInvNttStage16 2 127 true pIn).1 ⟨2 * c, by omega⟩,
       PolyVec128 (neonInvNttStage16 2 127 true pIn).1 ⟨2 * c + 1, by omega⟩) := by
    rw [polyVec128_invNttStage2 hpSize hC, ← zeta_tbl_layer2_fin ⟨c, hC⟩]
    have hv0 : vLo = PolyVec128 pIn ⟨2 * c, by omega⟩ := by simpa [vLo, fU, show 16 * (2 * c) = 32 * c by omega] using hV0
    have hv1 : vHi = PolyVec128 pIn ⟨2 * c + 1, by omega⟩ := by simpa [vHi, fU, show 16 * (2 * c + 1) = 32 * c + 16 by omega] using hV1
    dsimp only [out0, out1]; rw [hv0, hv1]
  have hO0 : out0 = PolyVec128 (neonInvNttStage16 2 127 true pIn).1 ⟨2 * c, by omega⟩ := congrArg Prod.fst hPairEq
  have hO1 : out1 = PolyVec128 (neonInvNttStage16 2 127 true pIn).1 ⟨2 * c + 1, by omega⟩ := congrArg Prod.snd hPairEq
  have hne16 : Nat.beq (32 * c + 16) (32 * c) = false := Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega
  have hCont' := hCont u' hU'
    (by rw [← hO0]; exact hUC _ out0 (by simp [lookupNat, hne16]))
    (by rw [← hO1]; exact hUC _ out1 (by simp [lookupNat]))
    (fun k hk hne0 hne1 => hUCh k (by simp [lookupNat, Bool.eq_false_iff.mpr fun h => hne1 (Nat.beq_eq.mp h).symm,
      Bool.eq_false_iff.mpr fun h => hne0 (Nat.beq_eq.mp h).symm]) hk)
  have hDrop49 : eEnd.drop 49 = (invSargs204 ctx c).reverse := by
    have h34 : eEnd.drop 34 = e15 := hDrop42'
    rw [show (49 : Nat) = 34 + 15 by decide, ← List.drop_drop, h34]; exact List.drop_left' rfl
  by_cases hlt : c + 1 < 16 <;> simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont' ⊢
  · refine bufReaches_eq_sargs ?_ hCont'
    refine (map_symEnvGet_drop hDrop49 _).trans ?_
    change [symEnvGet (invSargs204 ctx c).reverse 25, symEnvGet (invSargs204 ctx c).reverse 24,
      symEnvGet (invSargs204 ctx c).reverse 23, symEnvGet (invSargs204 ctx c).reverse 22,
      symEnvGet (invSargs204 ctx c).reverse 21, symEnvGet (invSargs204 ctx c).reverse 20,
      symEnvGet (invSargs204 ctx c).reverse 19, symEnvGet (invSargs204 ctx c).reverse 18,
      symEnvGet (invSargs204 ctx c).reverse 17, symEnvGet (invSargs204 ctx c).reverse 16,
      symEnvGet (invSargs204 ctx c).reverse 15, symEnvGet (invSargs204 ctx c).reverse 14,
      symEnvGet (invSargs204 ctx c).reverse 13, symEnvGet (invSargs204 ctx c).reverse 12,
      symEnvGet (invSargs204 ctx c).reverse 11, symEnvGet (invSargs204 ctx c).reverse 10,
      .ptr 1 (16 + 32 * c + 32), symEnvGet (invSargs204 ctx c).reverse 8,
      symEnvGet (invSargs204 ctx c).reverse 7, symEnvGet (invSargs204 ctx c).reverse 6,
      symEnvGet (invSargs204 ctx c).reverse 5, symEnvGet e42 25,
      symEnvGet (invSargs204 ctx c).reverse 3, symEnvGet (invSargs204 ctx c).reverse 2,
      symEnvGet (invSargs204 ctx c).reverse 1, symEnvGet (invSargs204 ctx c).reverse 0] = _
    rw [hZNext, hZNextEq]; rfl
  · refine bufReaches_eq_sargs ?_ hCont'
    refine (map_symEnvGet_drop hDrop49 _).trans ?_
    change [symEnvGet (invSargs204 ctx c).reverse 25, symEnvGet (invSargs204 ctx c).reverse 24,
      symEnvGet (invSargs204 ctx c).reverse 23, symEnvGet (invSargs204 ctx c).reverse 22,
      symEnvGet (invSargs204 ctx c).reverse 21, symEnvGet (invSargs204 ctx c).reverse 20,
      symEnvGet (invSargs204 ctx c).reverse 19, symEnvGet (invSargs204 ctx c).reverse 18,
      symEnvGet (invSargs204 ctx c).reverse 17, symEnvGet (invSargs204 ctx c).reverse 16,
      symEnvGet (invSargs204 ctx c).reverse 15, symEnvGet (invSargs204 ctx c).reverse 14,
      symEnvGet e42 33, symEnvGet (invSargs204 ctx c).reverse 13,
      symEnvGet (invSargs204 ctx c).reverse 11, symEnvGet (invSargs204 ctx c).reverse 10,
      symEnvGet (invSargs204 ctx c).reverse 8, symEnvGet (invSargs204 ctx c).reverse 7,
      symEnvGet (invSargs204 ctx c).reverse 6, symEnvGet (invSargs204 ctx c).reverse 5,
      symEnvGet (invSargs204 ctx c).reverse 3, symEnvGet (invSargs204 ctx c).reverse 2,
      symEnvGet (invSargs204 ctx c).reverse 1, symEnvGet (invSargs204 ctx c).reverse 0] = _
    rw [hDup20159]; rfl

private theorem inv_b204_loop (ctx : InvCtx) {Stop : StepOutcome → BufMem → Prop}
    {loBs : List (BitVec 8)} {pIn : Poly16} (hpSize : pIn.size = 256) (hLo : loBs.length = 2224) :
    ∀ (rem c : Nat) (uBs : List (BitVec 8)) (hsum : c + rem = 16), 0 < rem → uBs.length = 512 →
      (∀ j (hj : j < 2 * c), (uBs.drop (16 * j)).take 16 =
        Val.encodeLE .w128 (.v128 (PolyVec128 (neonInvNttStage16 2 127 true pIn).1 ⟨j, by omega⟩))) →
      (∀ j (hj : 2 * c ≤ j) (h32 : j < 32), word128OfBytesLE uBs (16 * j) = PolyVec128 pIn ⟨j, h32⟩) →
      (∀ uBs' : List (BitVec 8), uBs'.length = 512 →
        uBs' = poly16VecBytes (neonInvNttStage16 2 127 true pIn).1 →
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 205
          ((invSargs205 ctx).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs uBs') arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 204
        ((invSargs204 ctx c).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs uBs) arm64BufRawSem
  | 0, _, _, _, hpos, _, _, _, _ => absurd hpos (Nat.lt_irrefl 0)
  | rem + 1, c, uBs, hsum, _, hU, hDone, hTodo, hCont => by
      have hv0 : word128OfBytesLE uBs (32 * c) = PolyVec128 pIn ⟨2 * c, by omega⟩ := by
        simpa [show 16 * (2 * c) = 32 * c by omega] using hTodo (2 * c) (by omega) (by omega)
      have hv1 : word128OfBytesLE uBs (32 * c + 16) = PolyVec128 pIn ⟨2 * c + 1, by omega⟩ := by
        simpa [show 16 * (2 * c + 1) = 32 * c + 16 by omega] using hTodo (2 * c + 1) (by omega) (by omega)
      refine inv_b204_iter ctx hpSize (by omega) hLo hU hv0 hv1 fun u1 hU1 h0 h1 hPres => ?_
      have hDone1 : ∀ j (hj : j < 2 * (c + 1)), (u1.drop (16 * j)).take 16 =
          Val.encodeLE .w128 (.v128 (PolyVec128 (neonInvNttStage16 2 127 true pIn).1 ⟨j, by omega⟩)) := by
        intro j hj; by_cases hlt : j < 2 * c
        · rw [hPres j (by omega) (by omega) (by omega)]; exact hDone j hlt
        · by_cases heq : j = 2 * c
          · subst heq; simpa [show 16 * (2 * c) = 32 * c by omega] using h0
          · have h2 : j = 2 * c + 1 := by omega
            subst h2; simpa [show 16 * (2 * c + 1) = 32 * c + 16 by omega] using h1
      cases rem with
      | zero =>
        simp only [show ¬(c + 1 < 16) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hEq := slice512_eq_poly16VecBytes (bs := u1) (base := 0) (by omega) fun j hj => by
          simpa using hDone1 j (by omega)
        rw [List.drop_zero, List.take_of_length_le (by omega)] at hEq
        exact hCont u1 hU1 hEq
      | succ rem' =>
        simp only [show c + 1 < 16 by omega, decide_true, ↓reduceIte]
        have hTodo1 : ∀ j (hj : 2 * (c + 1) ≤ j) (h32 : j < 32), word128OfBytesLE u1 (16 * j) = PolyVec128 pIn ⟨j, h32⟩ := by
          intro j hj h32
          have hp := hPres j (by omega) (by omega) (by omega)
          rw [chunk16_eq_encodeLE u1 (16 * j) (by omega), chunk16_eq_encodeLE uBs (16 * j) (by omega)] at hp
          have hle : leBytes128 (word128OfBytesLE u1 (16 * j)) = leBytes128 (word128OfBytesLE uBs (16 * j)) := hp
          have heq := (AtomSep.Pure.word128OfBytesLE_leBytes128 _).symm.trans <|
            (congrArg (fun l => word128OfBytesLE l 0) hle).trans (AtomSep.Pure.word128OfBytesLE_leBytes128 _)
          exact heq.trans (hTodo j (by omega) h32)
        exact inv_b204_loop ctx hpSize hLo (rem' + 1) (c + 1) u1 (by omega) (by omega) hU1 hDone1 hTodo1 hCont

private theorem inv_b206_iter (ctx : InvCtx) {Stop : StepOutcome → BufMem → Prop}
    {loBs uBs : List (BitVec 8)} {pIn : Poly16} {c : Nat}
    (hpSize : pIn.size = 256) (hC : c < 16) (hLo : loBs.length = 2224) (hU : uBs.length = 512)
    (hV0 : word128OfBytesLE uBs (32 * c) = PolyVec128 pIn ⟨2 * c, by omega⟩)
    (hV1 : word128OfBytesLE uBs (32 * c + 16) = PolyVec128 pIn ⟨2 * c + 1, by omega⟩)
    (hCont : ∀ uBs' : List (BitVec 8), uBs'.length = 512 →
      (uBs'.drop (32 * c)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 (neonInvNttStage16 4 63 false pIn).1 ⟨2 * c, by omega⟩)) →
      (uBs'.drop (32 * c + 16)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 (neonInvNttStage16 4 63 false pIn).1 ⟨2 * c + 1, by omega⟩)) →
      (∀ k, 16 * k + 16 ≤ 512 → 16 * k ≠ 32 * c → 16 * k ≠ 32 * c + 16 →
        (uBs'.drop (16 * k)).take 16 = (uBs.drop (16 * k)).take 16) →
      if decide (c + 1 < 16) then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 206
          ((invSargs206 ctx (c + 1)).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs uBs') arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 207
          ((invSargs207 ctx).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs uBs') arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 206
      ((invSargs206 ctx c).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs uBs) arm64BufRawSem := by
  let fLo := fun k => word128OfBytesLE loBs (16 * k); let fU := fun k => word128OfBytesLE uBs (16 * k)
  let sbufs0 := ctx.sbufs fLo fU; have hB0 := ctx.hBases fLo fU [] []
  let z32 := word32OfBytesLE zetaAtom.bytes (124 - 4 * c)
  let zRaw : BitVec 128 := z32.zeroExtend 128
  let zNext : BitVec 64 := BitVec.ofNat 64 (124 - 4 * c) - 4#64
  let vLo := fU (2 * c); let vHi := fU (2 * c + 1)
  have hzOffN : (BitVec.ofNat 64 (124 - 4 * c)).toNat = 124 - 4 * c := by rw [BitVec.toNat_ofNat]; omega
  let e16 : List SymVal :=
    [.val (.v128 vHi), .ptr 1 (32 * c + 16), .val (.int .w64 16#64), .val (.v128 vLo),
     .ptr 1 (32 * c), .val (.int .w64 18446744073709551600#64), .val (.int .w64 zNext), .val (.int .w64 4#64),
     .val (.v128 cst1c0Val), .ptr 4 0, .ptrPageOff 4 0, .val (.int .w64 4095#64), .ptr 4 0,
     .val (.v128 zRaw), .val (.int .w32 z32), .ptr 2 (124 - 4 * c)] ++ (invSargs206 ctx c).reverse
  have hz32Dec : Val.decodeLE .w32 ((zetaAtom.bytes.drop (124 - 4 * c)).take 4) = .int .w32 z32 :=
    zeta_decodeLE_w32_fin ⟨c, hC⟩
  have hPre : stepMlKemOpsFast invSymMap invAllocaMap (blk206.ops.take 16) (invSargs206 ctx c).reverse sbufs0 = some (e16, sbufs0) := by
    rw [blk206_take16]
    refine stepMlKemOps_cons (stepOp_addPtr_pos' (pv := 15) (kv := 4) (idx := 2) (off := 0) (off' := 124 - 4 * c) (k := BitVec.ofNat 64 (124 - 4 * c)) rfl rfl (by omega) (by omega))
      (stepMlKemOps_cons (stepOp_load32 (av := 0) (idx := 2) (off := 124 - 4 * c) (v := z32) rfl rfl (by change _ ≤ 256; omega) rfl hz32Dec)
      (stepMlKemOps_cons rfl (stepMlKemOps_cons rfl (stepMlKemOps_cons rfl (stepMlKemOps_cons rfl (stepMlKemOps_cons rfl
      (stepMlKemOps_cons rfl (stepMlKemOps_cons rfl (stepMlKemOps_cons rfl (stepMlKemOps_cons rfl
      (stepMlKemOps_cons (stepOp_addPtr_sub' (pv := 20) (kv := 0) (idx := 1) (off := 16 + 32 * c) (d := 16) (off' := 32 * c) (k := 18446744073709551600#64) rfl rfl (by decide) (by decide) (by omega) (by omega))
      (stepMlKemOps_cons (stepOp_load128' (av := 0) (idx := 1) (off := 32 * c) (j := 2 * c) (f := fU) rfl rfl (by change _ ≤ 512; omega) (by omega) rfl rfl (by omega))
      (stepMlKemOps_cons rfl
      (stepMlKemOps_cons (stepOp_addPtr_pos' (pv := 2) (kv := 0) (idx := 1) (off := 32 * c) (off' := 32 * c + 16) (k := 16#64) rfl rfl (by decide) rfl)
      (stepMlKemOps_cons (stepOp_load128' (av := 0) (idx := 1) (off := 32 * c + 16) (j := 2 * c + 1) (f := fU) rfl rfl (by change _ ≤ 512; omega) (by omega) rfl rfl (by omega))
        (by dsimp only [stepMlKemOpsFast, e16, zRaw, zNext, vLo, vHi, evalCorePureOp, evalBinOp, argAt, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte]
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
              List.map_cons, List.map_nil, Nat.add_zero, ↓reduceDIte]))))))))))))))))
  let out0 := (hwInvNttLayer4Pair vLo vHi (simdTbl16b zRaw cst1c0Val)).1
  let out1 := (hwInvNttLayer4Pair vLo vHi (simdTbl16b zRaw cst1c0Val)).2
  rcases b206_ops16_37 vLo vHi zRaw zNext sbufs0
      (.ptr 1 (32 * c + 16)) (.val (.int .w64 16#64)) (.ptr 1 (32 * c)) (.val (.int .w64 18446744073709551600#64))
      (.val (.int .w64 4#64)) (.ptr 4 0) (.ptrPageOff 4 0) (.val (.int .w64 4095#64)) (.ptr 4 0)
      (.val (.int .w32 z32)) (.ptr 2 (124 - 4 * c))
      (.ptr 1 0) (.val (.int .w64 3329#64)) (.val (.int .w64 (ctx.ab 0 + 4304#64))) (.val (.int .w64 62209#64))
      (.val (.int .w64 (BitVec.ofNat 64 (124 - 4 * c)))) (.val (.int .w64 ctx.rHatBase))
      (.val (.int .w64 ctx.row1Val)) (.val (.int .w64 ctx.uOff16)) (.val (.int .w64 ctx.e1Ptr16))
      (.ptr 1 (16 + 32 * c)) (.ptr 1 16)
      ([.val (.v128 (dup8x16 20159#16)), .val (.v128 5316993114016037027336470557871834112#128),
        .ptr 2 0, .val (.int .w64 ctx.row1536Val), .val (.v128 0#128), .val (.int .w64 (ctx.zetasPtr + 134#64)),
        .val (.int .w64 ctx.aRowBase), .val (.int .w64 (ctx.ab 0 + 2224#64)), .val (.int .w64 55457#64),
        .val (.int .w64 1441#64), .ptrPage 4 0, .val (.int .w64 20159#64), .ptrPage 3 0])
    with ⟨e38, he38, hOut0, hOut1, hCondEq, hDrop38⟩
  have hE16Eq : e16 =
      ([.val (.v128 vHi), .ptr 1 (32 * c + 16), .val (.int .w64 16#64), .val (.v128 vLo),
        .ptr 1 (32 * c), .val (.int .w64 18446744073709551600#64), .val (.int .w64 zNext), .val (.int .w64 4#64),
        .val (.v128 cst1c0Val), .ptr 4 0, .ptrPageOff 4 0, .val (.int .w64 4095#64), .ptr 4 0,
        .val (.v128 zRaw), .val (.int .w32 z32), .ptr 2 (124 - 4 * c),
        .ptr 1 0, .val (.int .w64 3329#64), .val (.int .w64 (ctx.ab 0 + 4304#64)), .val (.int .w64 62209#64),
        .val (.int .w64 (BitVec.ofNat 64 (124 - 4 * c))), .val (.int .w64 ctx.rHatBase),
        .val (.int .w64 ctx.row1Val), .val (.int .w64 ctx.uOff16), .val (.int .w64 ctx.e1Ptr16),
        .ptr 1 (16 + 32 * c), .val (.v128 (dup8x16 3329#16)), .ptr 1 16, .val (.v128 (dup8x16 62209#16))] ++
       [.val (.v128 (dup8x16 20159#16)), .val (.v128 5316993114016037027336470557871834112#128),
        .ptr 2 0, .val (.int .w64 ctx.row1536Val), .val (.v128 0#128), .val (.int .w64 (ctx.zetasPtr + 134#64)),
        .val (.int .w64 ctx.aRowBase), .val (.int .w64 (ctx.ab 0 + 2224#64)), .val (.int .w64 55457#64),
        .val (.int .w64 1441#64), .ptrPage 4 0, .val (.int .w64 20159#64), .ptrPage 3 0]) := rfl
  have hDrop38' : e38.drop 22 = e16 := hDrop38.trans hE16Eq.symm
  have hCurU16 : symEnvGet e38 47 = .ptr 1 (16 + 32 * c) := by
    rw [show (47 : Nat) = 22 + 25 by decide]; simp only [symEnvGet, List.getD, ← List.getElem?_drop, hDrop38']; rfl
  have hZNextVal : symEnvGet e38 28 = .val (.int .w64 zNext) := by
    rw [show (28 : Nat) = 22 + 6 by decide]; simp only [symEnvGet, List.getD, ← List.getElem?_drop, hDrop38']; rfl
  let sbufs1 := ctx.sbufs fLo fU [] [(32 * c, out0)]
  let sbufs2 := ctx.sbufs fLo fU [] [(32 * c + 16, out1), (32 * c, out0)]
  let eEnd : List SymVal :=
    .val (.bool (!(zNext - 60#64 == 0#64))) ::
    .ptr 1 (16 + 32 * c + 32) :: .val (.int .w64 32#64) :: .ptr 1 (32 * c + 16) ::
    .val (.int .w64 16#64) :: .ptr 1 (32 * c) :: .val (.int .w64 18446744073709551600#64) :: e38
  have hSuf : stepMlKemOpsFast invSymMap invAllocaMap (blk206.ops.drop 38) e38 sbufs0 = some (eEnd, sbufs2) := by
    have hSub16 : 16 + 32 * c - 16 = 32 * c := by omega
    have hst0 := stepOp_store128 (symMap := invSymMap) (allocaMap := invAllocaMap)
      (senv := .ptr 1 (32 * c) :: .val (.int .w64 18446744073709551600#64) :: e38) (sbufs := sbufs0)
      (av := 0) (vv := 3) (idx := 1) (off := 32 * c) rfl hOut0 rfl rfl (by dsimp only; omega) (by omega) rfl
    have hst1 := stepOp_store128 (symMap := invSymMap) (allocaMap := invAllocaMap)
      (senv := .ptr 1 (32 * c + 16) :: .val (.int .w64 16#64) :: .ptr 1 (32 * c) :: .val (.int .w64 18446744073709551600#64) :: e38)
      (sbufs := sbufs1) (av := 0) (vv := 4) (idx := 1) (off := 32 * c + 16)
      rfl hOut1 rfl rfl (by dsimp only; omega) (by omega) rfl
    have hne : Nat.beq (32 * c) (32 * c + 16) = false := Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega
    have hflt : [(32 * c, out0)].filter (fun p => !Nat.beq p.1 (32 * c + 16)) = [(32 * c, out0)] := by simp [hne]
    rw [hflt] at hst1
    have hsb1 : sbufs0.set 1 { base := ctx.uPtr, len := 512, dq := .full, chunk16 := some fU, cache16 := [(32 * c, out0)], cache8 := [] } = sbufs1 := rfl
    have hsb2 : sbufs1.set 1 { base := ctx.uPtr, len := 512, dq := .full, chunk16 := some fU, cache16 := [(32 * c + 16, out1), (32 * c, out0)], cache8 := [] } = sbufs2 := rfl
    dsimp only [List.filter] at hst0 hst1; rw [hsb1] at hst0; rw [hsb2] at hst1
    rw [blk206_drop38]
    refine stepMlKemOps_cons rfl
      (stepMlKemOps_cons (stepOp_addPtr_sub' (pv := 48) (kv := 0) (idx := 1) (off := 16 + 32 * c) (d := 16) (k := 18446744073709551600#64) (by rw [symEnvGet_cons_succ]; exact hCurU16) rfl (by decide) (by decide) (by omega) (by omega))
      (stepMlKemOps_cons hst0 (stepMlKemOps_cons rfl
      (stepMlKemOps_cons (stepOp_addPtr_pos (pv := 1) (kv := 0) (idx := 1) (off := 32 * c) (k := 16#64) rfl rfl (by decide))
      (stepMlKemOps_cons hst1 (stepMlKemOps_cons rfl
      (stepMlKemOps_cons (stepOp_addPtr_pos (pv := 52) (kv := 0) (idx := 1) (off := 16 + 32 * c) (k := 32#64) (by simp only [symEnvGet_cons_succ]; exact hCurU16) rfl (by decide)) ?_)))))))
    rw [stepMlKemOpsFast_eq]
    simp only [stepMlKemOps, stepMlKemOp, List.map, symEnvGet_cons_succ, hCondEq, stepMlKemPure,
      MlKemV5BufSim.extractVals, evalCorePureOp, Option.map_some, Option.bind_some]; rfl
  have hAll : stepMlKemOpsFast invSymMap invAllocaMap blk206.ops (invSargs206 ctx c).reverse sbufs0 = some (eEnd, sbufs2) := by
    have hsp := list_split3 blk206.ops 16 22; rw [show (16 : Nat) + 22 = 38 by decide] at hsp
    rw [hE16Eq] at hPre; exact stepMlKemOpsFast_split3 hsp hPre he38 hSuf
  have hZNextEq : zNext = BitVec.ofNat 64 (124 - 4 * (c + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [zNext, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hCondVal : (!(zNext - 60#64 == 0#64)) = decide (c + 1 < 16) := by
    rw [hZNextEq]; by_cases hlt : c + 1 < 16
    · simp only [hlt, decide_true]
      have hne : BitVec.ofNat 64 (124 - 4 * (c + 1)) - 60#64 ≠ 0#64 := fun heq => by
        have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this; omega
      simp [hne]
    · have h15 : c + 1 = 16 := by omega
      simp [h15]
  refine bufReaches_condBr_of_stepMlKemOpsFast (fn := mlkemV5Encaps1_l1) (b := 206) (tb := 206) (eb := 207)
    (blk := blk206) (cond := decide (c + 1 < 16))
    hBlk206 blk206_term hB0 ctx.hSym ctx.hAlloca hAll
    (by dsimp only [eEnd]; simp only [symEnvGet_cons_zero, SymVal.eval, hCondVal])
    (inv_match_init ctx hLo hU) fun m' hM' => ?_
  rcases inv_match_elim ctx hLo hU hM' with ⟨lo', u', rfl, hLo', hU', hLoP, hUC, hUCh⟩
  have hLoEq : lo' = loBs := list_eq_of_chunks16 (n := 139) hLo' hLo fun k hk => hLoP k rfl (by omega)
  subst hLoEq
  have hPairEq : (out0, out1) =
      (PolyVec128 (neonInvNttStage16 4 63 false pIn).1 ⟨2 * c, by omega⟩,
       PolyVec128 (neonInvNttStage16 4 63 false pIn).1 ⟨2 * c + 1, by omega⟩) := by
    rw [polyVec128_invNttStage4 hpSize hC, ← zeta_tbl_layer4_fin ⟨c, hC⟩]
    have hv0 : vLo = PolyVec128 pIn ⟨2 * c, by omega⟩ := by simpa [vLo, fU, show 16 * (2 * c) = 32 * c by omega] using hV0
    have hv1 : vHi = PolyVec128 pIn ⟨2 * c + 1, by omega⟩ := by simpa [vHi, fU, show 16 * (2 * c + 1) = 32 * c + 16 by omega] using hV1
    dsimp only [out0, out1]; rw [hv0, hv1]
  have hO0 : out0 = PolyVec128 (neonInvNttStage16 4 63 false pIn).1 ⟨2 * c, by omega⟩ := congrArg Prod.fst hPairEq
  have hO1 : out1 = PolyVec128 (neonInvNttStage16 4 63 false pIn).1 ⟨2 * c + 1, by omega⟩ := congrArg Prod.snd hPairEq
  have hne16 : Nat.beq (32 * c + 16) (32 * c) = false := Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega
  have hCont' := hCont u' hU'
    (by rw [← hO0]; exact hUC _ out0 (by simp [lookupNat, hne16]))
    (by rw [← hO1]; exact hUC _ out1 (by simp [lookupNat]))
    (fun k hk hne0 hne1 => hUCh k (by simp [lookupNat, Bool.eq_false_iff.mpr fun h => hne1 (Nat.beq_eq.mp h).symm,
      Bool.eq_false_iff.mpr fun h => hne0 (Nat.beq_eq.mp h).symm]) hk)
  have hDrop45 : eEnd.drop 45 = (invSargs206 ctx c).reverse := by
    have h29 : eEnd.drop 29 = e16 := hDrop38'
    rw [show (45 : Nat) = 29 + 16 by decide, ← List.drop_drop, h29]; exact List.drop_left' rfl
  by_cases hlt : c + 1 < 16 <;> simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont' ⊢
  · refine bufReaches_eq_sargs ?_ hCont'
    refine (map_symEnvGet_drop hDrop45 _).trans ?_
    change [symEnvGet (invSargs206 ctx c).reverse 25, symEnvGet (invSargs206 ctx c).reverse 24,
      symEnvGet (invSargs206 ctx c).reverse 23, symEnvGet (invSargs206 ctx c).reverse 22,
      symEnvGet (invSargs206 ctx c).reverse 21, symEnvGet (invSargs206 ctx c).reverse 20,
      symEnvGet (invSargs206 ctx c).reverse 19, symEnvGet (invSargs206 ctx c).reverse 18,
      symEnvGet (invSargs206 ctx c).reverse 17, symEnvGet (invSargs206 ctx c).reverse 16,
      symEnvGet (invSargs206 ctx c).reverse 15, symEnvGet (invSargs206 ctx c).reverse 14,
      symEnvGet (invSargs206 ctx c).reverse 13, symEnvGet (invSargs206 ctx c).reverse 12,
      symEnvGet (invSargs206 ctx c).reverse 11, symEnvGet (invSargs206 ctx c).reverse 10,
      .ptr 1 (16 + 32 * c + 32), symEnvGet (invSargs206 ctx c).reverse 8,
      symEnvGet (invSargs206 ctx c).reverse 7, symEnvGet (invSargs206 ctx c).reverse 6,
      symEnvGet (invSargs206 ctx c).reverse 5, symEnvGet e38 28,
      symEnvGet (invSargs206 ctx c).reverse 3, symEnvGet (invSargs206 ctx c).reverse 2,
      symEnvGet (invSargs206 ctx c).reverse 1, symEnvGet (invSargs206 ctx c).reverse 0] = _
    rw [hZNextVal, hZNextEq]; rfl
  · refine bufReaches_eq_sargs ?_ hCont'
    refine (map_symEnvGet_drop hDrop45 _).trans ?_
    change [symEnvGet (invSargs206 ctx c).reverse 25, symEnvGet (invSargs206 ctx c).reverse 24,
      symEnvGet (invSargs206 ctx c).reverse 23, symEnvGet (invSargs206 ctx c).reverse 22,
      symEnvGet (invSargs206 ctx c).reverse 21, symEnvGet (invSargs206 ctx c).reverse 20,
      symEnvGet (invSargs206 ctx c).reverse 19, symEnvGet (invSargs206 ctx c).reverse 18,
      symEnvGet (invSargs206 ctx c).reverse 17, symEnvGet (invSargs206 ctx c).reverse 16,
      symEnvGet (invSargs206 ctx c).reverse 15, symEnvGet (invSargs206 ctx c).reverse 14,
      symEnvGet (invSargs206 ctx c).reverse 13, symEnvGet (invSargs206 ctx c).reverse 11,
      symEnvGet (invSargs206 ctx c).reverse 10, symEnvGet (invSargs206 ctx c).reverse 8,
      symEnvGet (invSargs206 ctx c).reverse 7, symEnvGet (invSargs206 ctx c).reverse 6,
      symEnvGet (invSargs206 ctx c).reverse 5, symEnvGet (invSargs206 ctx c).reverse 3,
      symEnvGet (invSargs206 ctx c).reverse 2, symEnvGet (invSargs206 ctx c).reverse 1,
      symEnvGet (invSargs206 ctx c).reverse 0] = _
    rfl

private theorem inv_b206_loop (ctx : InvCtx) {Stop : StepOutcome → BufMem → Prop}
    {loBs : List (BitVec 8)} {pIn : Poly16} (hpSize : pIn.size = 256) (hLo : loBs.length = 2224) :
    ∀ (rem c : Nat) (uBs : List (BitVec 8)) (hsum : c + rem = 16), 0 < rem → uBs.length = 512 →
      (∀ j (hj : j < 2 * c), (uBs.drop (16 * j)).take 16 =
        Val.encodeLE .w128 (.v128 (PolyVec128 (neonInvNttStage16 4 63 false pIn).1 ⟨j, by omega⟩))) →
      (∀ j (hj : 2 * c ≤ j) (h32 : j < 32), word128OfBytesLE uBs (16 * j) = PolyVec128 pIn ⟨j, h32⟩) →
      (∀ uBs' : List (BitVec 8), uBs'.length = 512 →
        uBs' = poly16VecBytes (neonInvNttStage16 4 63 false pIn).1 →
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 207
          ((invSargs207 ctx).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs uBs') arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 206
        ((invSargs206 ctx c).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs uBs) arm64BufRawSem
  | 0, _, _, _, hpos, _, _, _, _ => absurd hpos (Nat.lt_irrefl 0)
  | rem + 1, c, uBs, hsum, _, hU, hDone, hTodo, hCont => by
      have hv0 : word128OfBytesLE uBs (32 * c) = PolyVec128 pIn ⟨2 * c, by omega⟩ := by
        simpa [show 16 * (2 * c) = 32 * c by omega] using hTodo (2 * c) (by omega) (by omega)
      have hv1 : word128OfBytesLE uBs (32 * c + 16) = PolyVec128 pIn ⟨2 * c + 1, by omega⟩ := by
        simpa [show 16 * (2 * c + 1) = 32 * c + 16 by omega] using hTodo (2 * c + 1) (by omega) (by omega)
      refine inv_b206_iter ctx hpSize (by omega) hLo hU hv0 hv1 fun u1 hU1 h0 h1 hPres => ?_
      have hDone1 : ∀ j (hj : j < 2 * (c + 1)), (u1.drop (16 * j)).take 16 =
          Val.encodeLE .w128 (.v128 (PolyVec128 (neonInvNttStage16 4 63 false pIn).1 ⟨j, by omega⟩)) := by
        intro j hj; by_cases hlt : j < 2 * c
        · rw [hPres j (by omega) (by omega) (by omega)]; exact hDone j hlt
        · by_cases heq : j = 2 * c
          · subst heq; simpa [show 16 * (2 * c) = 32 * c by omega] using h0
          · have h2 : j = 2 * c + 1 := by omega
            subst h2; simpa [show 16 * (2 * c + 1) = 32 * c + 16 by omega] using h1
      cases rem with
      | zero =>
        simp only [show ¬(c + 1 < 16) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hEq := slice512_eq_poly16VecBytes (bs := u1) (base := 0) (by omega) fun j hj => by
          simpa using hDone1 j (by omega)
        rw [List.drop_zero, List.take_of_length_le (by omega)] at hEq
        exact hCont u1 hU1 hEq
      | succ rem' =>
        simp only [show c + 1 < 16 by omega, decide_true, ↓reduceIte]
        have hTodo1 : ∀ j (hj : 2 * (c + 1) ≤ j) (h32 : j < 32), word128OfBytesLE u1 (16 * j) = PolyVec128 pIn ⟨j, h32⟩ := by
          intro j hj h32
          have hp := hPres j (by omega) (by omega) (by omega)
          rw [chunk16_eq_encodeLE u1 (16 * j) (by omega), chunk16_eq_encodeLE uBs (16 * j) (by omega)] at hp
          have hle : leBytes128 (word128OfBytesLE u1 (16 * j)) = leBytes128 (word128OfBytesLE uBs (16 * j)) := hp
          have heq := (AtomSep.Pure.word128OfBytesLE_leBytes128 _).symm.trans <|
            (congrArg (fun l => word128OfBytesLE l 0) hle).trans (AtomSep.Pure.word128OfBytesLE_leBytes128 _)
          exact heq.trans (hTodo j (by omega) h32)
        exact inv_b206_loop ctx hpSize hLo (rem' + 1) (c + 1) u1 (by omega) (by omega) hU1 hDone1 hTodo1 hCont

private theorem inv_b203_to_b207 (ctx : InvCtx) {Stop : StepOutcome → BufMem → Prop}
    {loBs uBs : List (BitVec 8)} {dot : Poly16}
    (hDot : dot.size = 256) (hLo : loBs.length = 2224) (hU : uBs.length = 512)
    (hUDot : uBs = poly16VecBytes dot)
    (hCont : let s1 := (neonInvNttStage16 2 127 true dot).1
      let s2 := (neonInvNttStage16 4 63 false s1).1
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 207
        ((invSargs207 ctx).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs (poly16VecBytes s2)) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 203
      ((invSargs203 ctx).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs uBs) arm64BufRawSem := by
  dsimp only at hCont
  refine inv_step_b203 ctx hLo hU ?_
  have hS1Size : (neonInvNttStage16 2 127 true dot).1.size = 256 :=
    neonInvNttStage16_size hDot (by decide) (by decide)
  refine inv_b204_loop ctx hDot hLo 16 0 uBs rfl (by decide) hU
    (fun _ hj => absurd hj (Nat.not_lt_zero _))
    (fun j _ hj => by
      have hSl : (uBs.drop 0).take 512 = poly16VecBytes dot := by rw [List.drop_zero, List.take_of_length_le (by omega), hUDot]
      simpa using word128_of_slice512 (by omega) hSl hj)
    fun u1 hU1 hEq1 => ?_
  refine inv_step_b205 ctx hLo hU1 ?_
  refine inv_b206_loop ctx hS1Size hLo 16 0 u1 rfl (by decide) hU1
    (fun _ hj => absurd hj (Nat.not_lt_zero _))
    (fun j _ hj => by
      have hSl : (u1.drop 0).take 512 = poly16VecBytes (neonInvNttStage16 2 127 true dot).1 := by
        rw [List.drop_zero, List.take_of_length_le (by omega), hEq1]
      simpa using word128_of_slice512 (by omega) hSl hj)
    fun u2 hU2 hEq2 => by subst hEq2; exact hCont

/-! ## 5. InvNTT Layers 3–7 & Final Barrett (`b207..b228 -> b229`) in Tier-1 `BufReaches` -/

private abbrev blk207 : V4Block := mlkemV5Encaps1_l1.blocks[207]!
private abbrev blk208 : V4Block := mlkemV5Encaps1_l1.blocks[208]!
private abbrev blk209 : V4Block := mlkemV5Encaps1_l1.blocks[209]!
private abbrev blk210 : V4Block := mlkemV5Encaps1_l1.blocks[210]!
private abbrev blk211 : V4Block := mlkemV5Encaps1_l1.blocks[211]!
private abbrev blk212 : V4Block := mlkemV5Encaps1_l1.blocks[212]!
private abbrev blk213 : V4Block := mlkemV5Encaps1_l1.blocks[213]!
private abbrev blk214 : V4Block := mlkemV5Encaps1_l1.blocks[214]!
private abbrev blk215 : V4Block := mlkemV5Encaps1_l1.blocks[215]!
private abbrev blk216 : V4Block := mlkemV5Encaps1_l1.blocks[216]!
private abbrev blk217 : V4Block := mlkemV5Encaps1_l1.blocks[217]!
private abbrev blk218 : V4Block := mlkemV5Encaps1_l1.blocks[218]!
private abbrev blk219 : V4Block := mlkemV5Encaps1_l1.blocks[219]!
private abbrev blk220 : V4Block := mlkemV5Encaps1_l1.blocks[220]!
private abbrev blk221 : V4Block := mlkemV5Encaps1_l1.blocks[221]!
private abbrev blk222 : V4Block := mlkemV5Encaps1_l1.blocks[222]!
private abbrev blk223 : V4Block := mlkemV5Encaps1_l1.blocks[223]!
private abbrev blk224 : V4Block := mlkemV5Encaps1_l1.blocks[224]!
private abbrev blk225 : V4Block := mlkemV5Encaps1_l1.blocks[225]!
private abbrev blk226 : V4Block := mlkemV5Encaps1_l1.blocks[226]!
private abbrev blk227 : V4Block := mlkemV5Encaps1_l1.blocks[227]!
private abbrev blk228 : V4Block := mlkemV5Encaps1_l1.blocks[228]!
private theorem hBlk207 : mlkemV5Encaps1_l1.blocks[207]? = some blk207 := rfl
private theorem hBlk208 : mlkemV5Encaps1_l1.blocks[208]? = some blk208 := rfl
private theorem hBlk209 : mlkemV5Encaps1_l1.blocks[209]? = some blk209 := rfl
private theorem hBlk210 : mlkemV5Encaps1_l1.blocks[210]? = some blk210 := rfl
private theorem hBlk211 : mlkemV5Encaps1_l1.blocks[211]? = some blk211 := rfl
private theorem hBlk212 : mlkemV5Encaps1_l1.blocks[212]? = some blk212 := rfl
private theorem hBlk213 : mlkemV5Encaps1_l1.blocks[213]? = some blk213 := rfl
private theorem hBlk214 : mlkemV5Encaps1_l1.blocks[214]? = some blk214 := rfl
private theorem hBlk215 : mlkemV5Encaps1_l1.blocks[215]? = some blk215 := rfl
private theorem hBlk216 : mlkemV5Encaps1_l1.blocks[216]? = some blk216 := rfl
private theorem hBlk217 : mlkemV5Encaps1_l1.blocks[217]? = some blk217 := rfl
private theorem hBlk218 : mlkemV5Encaps1_l1.blocks[218]? = some blk218 := rfl
private theorem hBlk219 : mlkemV5Encaps1_l1.blocks[219]? = some blk219 := rfl
private theorem hBlk220 : mlkemV5Encaps1_l1.blocks[220]? = some blk220 := rfl
private theorem hBlk221 : mlkemV5Encaps1_l1.blocks[221]? = some blk221 := rfl
private theorem hBlk222 : mlkemV5Encaps1_l1.blocks[222]? = some blk222 := rfl
private theorem hBlk223 : mlkemV5Encaps1_l1.blocks[223]? = some blk223 := rfl
private theorem hBlk224 : mlkemV5Encaps1_l1.blocks[224]? = some blk224 := rfl
private theorem hBlk225 : mlkemV5Encaps1_l1.blocks[225]? = some blk225 := rfl
private theorem hBlk226 : mlkemV5Encaps1_l1.blocks[226]? = some blk226 := rfl
private theorem hBlk227 : mlkemV5Encaps1_l1.blocks[227]? = some blk227 := rfl
private theorem hBlk228 : mlkemV5Encaps1_l1.blocks[228]? = some blk228 := rfl

private def vec32GetNat (s : Vec32) : Nat → BitVec 128
  | 0 => s.v0 | 1 => s.v1 | 2 => s.v2 | 3 => s.v3 | 4 => s.v4 | 5 => s.v5 | 6 => s.v6 | 7 => s.v7
  | 8 => s.v8 | 9 => s.v9 | 10 => s.v10 | 11 => s.v11 | 12 => s.v12 | 13 => s.v13 | 14 => s.v14 | 15 => s.v15
  | 16 => s.v16 | 17 => s.v17 | 18 => s.v18 | 19 => s.v19 | 20 => s.v20 | 21 => s.v21 | 22 => s.v22 | 23 => s.v23
  | 24 => s.v24 | 25 => s.v25 | 26 => s.v26 | 27 => s.v27 | 28 => s.v28 | 29 => s.v29 | 30 => s.v30 | 31 => s.v31
  | _ => 0#128

private theorem vec32GetNat_eq_get (s : Vec32) (i : Fin 32) : vec32GetNat s i.val = s.get i := by
  rcases i with ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
  | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl
  | 16, _ => rfl | 17, _ => rfl | 18, _ => rfl | 19, _ => rfl | 20, _ => rfl | 21, _ => rfl | 22, _ => rfl | 23, _ => rfl
  | 24, _ => rfl | 25, _ => rfl | 26, _ => rfl | 27, _ => rfl | 28, _ => rfl | 29, _ => rfl | 30, _ => rfl | 31, _ => rfl
  | _ + 32, h => omega

private theorem bufReaches_br_fold {b nextBlk : BlockId} {blk : V4Block} {nextArgs : List VarId}
    {ctx : InvCtx} {Stop : StepOutcome → BufMem → Prop} {m : BufMem}
    {sargs sargs' senv' : List SymVal} {sbufs sbufs' sbufsFold : List SymBuf}
    (hBlk : mlkemV5Encaps1_l1.blocks[b]? = some blk)
    (hTerm : blk.term = .br nextBlk nextArgs)
    (hB : ∀ i sb, sbufs[i]? = some sb → sb.base = ctx.bases i)
    (hStep : stepMlKemOpsFast invSymMap invAllocaMap blk.ops sargs.reverse sbufs = some (senv', sbufs'))
    (hArgs : nextArgs.map (symEnvGet senv') = sargs')
    (hBufs : sbufs' = sbufsFold)
    (hMatch : SymBufsMatch sbufs m)
    (hCont : ∀ m', SymBufsMatch sbufsFold m' →
      (∀ i sb, sbufsFold[i]? = some sb → sb.base = ctx.bases i) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop nextBlk
        (sargs'.map (SymVal.eval ctx.bases)) [] m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop b
      (sargs.map (SymVal.eval ctx.bases)) [] m arm64BufRawSem :=
  bufReaches_br_of_stepMlKemOpsFast hBlk hTerm hB ctx.hSym ctx.hAlloca hStep hMatch fun m' hM' =>
    hArgs ▸ hCont m' (hBufs ▸ hM') (hBufs ▸ stepMlKemOpsFast_preserves_bases hStep hB)

private theorem toNat_ofNat64 (n : Nat) : (BitVec.ofNat 64 n).toNat = n % 18446744073709551616 := by
  rw [BitVec.toNat_ofNat]

private theorem fold_const32 (f : SymId → BitVec 64) (g : AllocaId → BitVec 64) (t : BitVec 64) (v : BitVec 32) :
    evalCorePureOp f g t (.const .w32 v) [] = .int .w32 v := rfl

private theorem fold_asInt_argAt0 (v : BitVec 32) :
    Val.asInt W.w32 (argAt [.int .w32 v] 0) = v := rfl

private theorem fold_zext64_ofNat32 (n : Nat) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 (n % 4294967296) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem fold_trunc16_ofNat64 (n : Nat) :
    BitVec.truncate 16 (BitVec.ofNat 64 n) = BitVec.ofNat 16 (n % 65536) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show (2 ^ 16 : Nat) = 65536 by decide, Nat.mod_mod_of_dvd _ (by decide : 65536 ∣ 2 ^ 64), Nat.mod_mod]

private theorem fold_zext64_const32_16 (f : SymId → BitVec 64) (g : AllocaId → BitVec 64) (t : BitVec 64) :
    evalCorePureOp f g t (.zext .w32 .w64) [.int .w32 16#32] = .int .w64 16#64 := rfl

private theorem fold_or_zero_w64 (f : SymId → BitVec 64) (g : AllocaId → BitVec 64) (t : BitVec 64) (x : BitVec 64) :
    evalCorePureOp f g t (.bin .or .w64) [evalCorePureOp f g t (.const .w64 0#64) [], .int .w64 x] =
    .int .w64 x := by
  simp only [evalCorePureOp, evalBinOp, argAt, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte, BitVec.zero_or]

private theorem fold_inv_consts :
    (5316993114016037027336470557871834112#128 = dup8x16 1024#16) ∧
    (323002139300386343124531078118684750591#128 = dup8x16 0xf2ff#16) ∧
    (945012447998944081030505509309251766#128 = dup8x16 182#16) ∧
    (1048859969757069804220670949892686026#128 = dup8x16 202#16) ∧
    (339223122199005581086834919937817182003#128 = dup8x16 65331#16) ∧
    (339399662985994394816258201186809020245#128 = dup8x16 65365#16) ∧
    (339612550405598552548798040340005060478#128 = dup8x16 65406#16) ∧
    (∀ f g t (c : BitVec 128), evalCorePureOp f g t (.const128 c) [] = .v128 c) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, fun _ _ _ _ => rfl⟩

private theorem fold_hwBarrett8h (v : BitVec 128) :
    simdMla8h v (simdSshr8h (simdAdd8h (simdSqdmulh8h v (dup8x16 20159#16)) (dup8x16 1024#16)) 11) (dup8x16 0xf2ff#16) =
      hwBarrett8h v := rfl

private theorem fold_mont_s3 :
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 573#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 59709#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 16) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64211#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 17363#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 17) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 264#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 39176#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 18) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 383#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 36479#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 19) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64707#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 5571#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 20) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1458#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 64434#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 21) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 63934#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 21438#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 22) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 65406#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 39294#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 23) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64855#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 37463#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 24) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1017#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 24313#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 25) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 732#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 55004#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 26) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 608#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 8800#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 27) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 63994#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 18426#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 28) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 411#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 8859#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 29) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 65331#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 26675#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 30) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 63965#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 49373#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 31) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem fold_mont_s4 :
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 65365#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 44629#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 8) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 622#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 27758#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 9) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1577#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 61737#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 10) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 182#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 49846#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 11) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 962#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 10690#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 12) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64334#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 1358#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 13) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64062#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 54334#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 14) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1468#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 31164#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 15) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem fold_mont_s5 :
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1493#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 13525#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 4) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 1422#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 53134#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 5) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 287#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 28191#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 6) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 202#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 48842#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 7) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem fold_mont_s6 :
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 65177#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 14745#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 2) ∧
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64019#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 787#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 3) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

private theorem fold_mont_s7 :
    (∀ d : BitVec 128, simdSub8h (simdSshr8h (simdSqdmulh8h d (dup8x16 64778#16)) 1) (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 31498#16)) (dup8x16 3329#16)) 1) = hwMontMulTwisted8h d 1) :=
  fun _ => rfl

private theorem fold_s3 {s t : Vec32} (h : hwStage3 s = t) :
    (simdAdd8h s.v0 s.v1 = t.v0) ∧ (hwMontMulTwisted8h (simdSub8h s.v1 s.v0) 31 = t.v1) ∧
    (simdAdd8h s.v2 s.v3 = t.v2) ∧ (hwMontMulTwisted8h (simdSub8h s.v3 s.v2) 30 = t.v3) ∧
    (simdAdd8h s.v4 s.v5 = t.v4) ∧ (hwMontMulTwisted8h (simdSub8h s.v5 s.v4) 29 = t.v5) ∧
    (simdAdd8h s.v6 s.v7 = t.v6) ∧ (hwMontMulTwisted8h (simdSub8h s.v7 s.v6) 28 = t.v7) ∧
    (simdAdd8h s.v8 s.v9 = t.v8) ∧ (hwMontMulTwisted8h (simdSub8h s.v9 s.v8) 27 = t.v9) ∧
    (simdAdd8h s.v10 s.v11 = t.v10) ∧ (hwMontMulTwisted8h (simdSub8h s.v11 s.v10) 26 = t.v11) ∧
    (simdAdd8h s.v12 s.v13 = t.v12) ∧ (hwMontMulTwisted8h (simdSub8h s.v13 s.v12) 25 = t.v13) ∧
    (simdAdd8h s.v14 s.v15 = t.v14) ∧ (hwMontMulTwisted8h (simdSub8h s.v15 s.v14) 24 = t.v15) ∧
    (simdAdd8h s.v16 s.v17 = t.v16) ∧ (hwMontMulTwisted8h (simdSub8h s.v17 s.v16) 23 = t.v17) ∧
    (simdAdd8h s.v18 s.v19 = t.v18) ∧ (hwMontMulTwisted8h (simdSub8h s.v19 s.v18) 22 = t.v19) ∧
    (simdAdd8h s.v20 s.v21 = t.v20) ∧ (hwMontMulTwisted8h (simdSub8h s.v21 s.v20) 21 = t.v21) ∧
    (simdAdd8h s.v22 s.v23 = t.v22) ∧ (hwMontMulTwisted8h (simdSub8h s.v23 s.v22) 20 = t.v23) ∧
    (simdAdd8h s.v24 s.v25 = t.v24) ∧ (hwMontMulTwisted8h (simdSub8h s.v25 s.v24) 19 = t.v25) ∧
    (simdAdd8h s.v26 s.v27 = t.v26) ∧ (hwMontMulTwisted8h (simdSub8h s.v27 s.v26) 18 = t.v27) ∧
    (simdAdd8h s.v28 s.v29 = t.v28) ∧ (hwMontMulTwisted8h (simdSub8h s.v29 s.v28) 17 = t.v29) ∧
    (simdAdd8h s.v30 s.v31 = t.v30) ∧ (hwMontMulTwisted8h (simdSub8h s.v31 s.v30) 16 = t.v31) := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fold_s4 {s t : Vec32} (h : hwStage4 s = t) :
    (hwBarrett8h (simdAdd8h s.v2 s.v0) = t.v0) ∧ (hwBarrett8h (simdAdd8h s.v3 s.v1) = t.v1) ∧
    (hwMontMulTwisted8h (simdSub8h s.v2 s.v0) 15 = t.v2) ∧ (hwMontMulTwisted8h (simdSub8h s.v3 s.v1) 15 = t.v3) ∧
    (hwBarrett8h (simdAdd8h s.v6 s.v4) = t.v4) ∧ (hwBarrett8h (simdAdd8h s.v7 s.v5) = t.v5) ∧
    (hwMontMulTwisted8h (simdSub8h s.v6 s.v4) 14 = t.v6) ∧ (hwMontMulTwisted8h (simdSub8h s.v7 s.v5) 14 = t.v7) ∧
    (hwBarrett8h (simdAdd8h s.v10 s.v8) = t.v8) ∧ (hwBarrett8h (simdAdd8h s.v11 s.v9) = t.v9) ∧
    (hwMontMulTwisted8h (simdSub8h s.v10 s.v8) 13 = t.v10) ∧ (hwMontMulTwisted8h (simdSub8h s.v11 s.v9) 13 = t.v11) ∧
    (hwBarrett8h (simdAdd8h s.v14 s.v12) = t.v12) ∧ (hwBarrett8h (simdAdd8h s.v15 s.v13) = t.v13) ∧
    (hwMontMulTwisted8h (simdSub8h s.v14 s.v12) 12 = t.v14) ∧ (hwMontMulTwisted8h (simdSub8h s.v15 s.v13) 12 = t.v15) ∧
    (hwBarrett8h (simdAdd8h s.v18 s.v16) = t.v16) ∧ (hwBarrett8h (simdAdd8h s.v19 s.v17) = t.v17) ∧
    (hwMontMulTwisted8h (simdSub8h s.v18 s.v16) 11 = t.v18) ∧ (hwMontMulTwisted8h (simdSub8h s.v19 s.v17) 11 = t.v19) ∧
    (hwBarrett8h (simdAdd8h s.v22 s.v20) = t.v20) ∧ (hwBarrett8h (simdAdd8h s.v23 s.v21) = t.v21) ∧
    (hwMontMulTwisted8h (simdSub8h s.v22 s.v20) 10 = t.v22) ∧ (hwMontMulTwisted8h (simdSub8h s.v23 s.v21) 10 = t.v23) ∧
    (hwBarrett8h (simdAdd8h s.v26 s.v24) = t.v24) ∧ (hwBarrett8h (simdAdd8h s.v27 s.v25) = t.v25) ∧
    (hwMontMulTwisted8h (simdSub8h s.v26 s.v24) 9 = t.v26) ∧ (hwMontMulTwisted8h (simdSub8h s.v27 s.v25) 9 = t.v27) ∧
    (hwBarrett8h (simdAdd8h s.v30 s.v28) = t.v28) ∧ (hwBarrett8h (simdAdd8h s.v31 s.v29) = t.v29) ∧
    (hwMontMulTwisted8h (simdSub8h s.v30 s.v28) 8 = t.v30) ∧ (hwMontMulTwisted8h (simdSub8h s.v31 s.v29) 8 = t.v31) := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fold_s5 {s t : Vec32} (h : hwStage5 s = t) :
    (hwBarrett8h (simdAdd8h s.v4 s.v0) = t.v0) ∧ (hwBarrett8h (simdAdd8h s.v5 s.v1) = t.v1) ∧
    (hwBarrett8h (simdAdd8h s.v6 s.v2) = t.v2) ∧ (hwBarrett8h (simdAdd8h s.v7 s.v3) = t.v3) ∧
    (hwMontMulTwisted8h (simdSub8h s.v4 s.v0) 7 = t.v4) ∧ (hwMontMulTwisted8h (simdSub8h s.v5 s.v1) 7 = t.v5) ∧
    (hwMontMulTwisted8h (simdSub8h s.v6 s.v2) 7 = t.v6) ∧ (hwMontMulTwisted8h (simdSub8h s.v7 s.v3) 7 = t.v7) ∧
    (hwBarrett8h (simdAdd8h s.v12 s.v8) = t.v8) ∧ (hwBarrett8h (simdAdd8h s.v13 s.v9) = t.v9) ∧
    (hwBarrett8h (simdAdd8h s.v14 s.v10) = t.v10) ∧ (hwBarrett8h (simdAdd8h s.v15 s.v11) = t.v11) ∧
    (hwMontMulTwisted8h (simdSub8h s.v12 s.v8) 6 = t.v12) ∧ (hwMontMulTwisted8h (simdSub8h s.v13 s.v9) 6 = t.v13) ∧
    (hwMontMulTwisted8h (simdSub8h s.v14 s.v10) 6 = t.v14) ∧ (hwMontMulTwisted8h (simdSub8h s.v15 s.v11) 6 = t.v15) ∧
    (hwBarrett8h (simdAdd8h s.v20 s.v16) = t.v16) ∧ (hwBarrett8h (simdAdd8h s.v21 s.v17) = t.v17) ∧
    (hwBarrett8h (simdAdd8h s.v22 s.v18) = t.v18) ∧ (hwBarrett8h (simdAdd8h s.v23 s.v19) = t.v19) ∧
    (hwMontMulTwisted8h (simdSub8h s.v20 s.v16) 5 = t.v20) ∧ (hwMontMulTwisted8h (simdSub8h s.v21 s.v17) 5 = t.v21) ∧
    (hwMontMulTwisted8h (simdSub8h s.v22 s.v18) 5 = t.v22) ∧ (hwMontMulTwisted8h (simdSub8h s.v23 s.v19) 5 = t.v23) ∧
    (hwBarrett8h (simdAdd8h s.v28 s.v24) = t.v24) ∧ (hwBarrett8h (simdAdd8h s.v29 s.v25) = t.v25) ∧
    (hwBarrett8h (simdAdd8h s.v30 s.v26) = t.v26) ∧ (hwBarrett8h (simdAdd8h s.v31 s.v27) = t.v27) ∧
    (hwMontMulTwisted8h (simdSub8h s.v28 s.v24) 4 = t.v28) ∧ (hwMontMulTwisted8h (simdSub8h s.v29 s.v25) 4 = t.v29) ∧
    (hwMontMulTwisted8h (simdSub8h s.v30 s.v26) 4 = t.v30) ∧ (hwMontMulTwisted8h (simdSub8h s.v31 s.v27) 4 = t.v31) := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fold_s6 {s t : Vec32} (h : hwStage6 s = t) :
    (hwBarrett8h (simdAdd8h s.v8 s.v0) = t.v0) ∧ (hwBarrett8h (simdAdd8h s.v9 s.v1) = t.v1) ∧
    (hwBarrett8h (simdAdd8h s.v10 s.v2) = t.v2) ∧ (hwBarrett8h (simdAdd8h s.v11 s.v3) = t.v3) ∧
    (hwBarrett8h (simdAdd8h s.v12 s.v4) = t.v4) ∧ (hwBarrett8h (simdAdd8h s.v13 s.v5) = t.v5) ∧
    (hwBarrett8h (simdAdd8h s.v14 s.v6) = t.v6) ∧ (hwBarrett8h (simdAdd8h s.v15 s.v7) = t.v7) ∧
    (hwMontMulTwisted8h (simdSub8h s.v8 s.v0) 3 = t.v8) ∧ (hwMontMulTwisted8h (simdSub8h s.v9 s.v1) 3 = t.v9) ∧
    (hwMontMulTwisted8h (simdSub8h s.v10 s.v2) 3 = t.v10) ∧ (hwMontMulTwisted8h (simdSub8h s.v11 s.v3) 3 = t.v11) ∧
    (hwMontMulTwisted8h (simdSub8h s.v12 s.v4) 3 = t.v12) ∧ (hwMontMulTwisted8h (simdSub8h s.v13 s.v5) 3 = t.v13) ∧
    (hwMontMulTwisted8h (simdSub8h s.v14 s.v6) 3 = t.v14) ∧ (hwMontMulTwisted8h (simdSub8h s.v15 s.v7) 3 = t.v15) ∧
    (hwBarrett8h (simdAdd8h s.v24 s.v16) = t.v16) ∧ (hwBarrett8h (simdAdd8h s.v25 s.v17) = t.v17) ∧
    (hwBarrett8h (simdAdd8h s.v26 s.v18) = t.v18) ∧ (hwBarrett8h (simdAdd8h s.v27 s.v19) = t.v19) ∧
    (hwBarrett8h (simdAdd8h s.v28 s.v20) = t.v20) ∧ (hwBarrett8h (simdAdd8h s.v29 s.v21) = t.v21) ∧
    (hwBarrett8h (simdAdd8h s.v30 s.v22) = t.v22) ∧ (hwBarrett8h (simdAdd8h s.v31 s.v23) = t.v23) ∧
    (hwMontMulTwisted8h (simdSub8h s.v24 s.v16) 2 = t.v24) ∧ (hwMontMulTwisted8h (simdSub8h s.v25 s.v17) 2 = t.v25) ∧
    (hwMontMulTwisted8h (simdSub8h s.v26 s.v18) 2 = t.v26) ∧ (hwMontMulTwisted8h (simdSub8h s.v27 s.v19) 2 = t.v27) ∧
    (hwMontMulTwisted8h (simdSub8h s.v28 s.v20) 2 = t.v28) ∧ (hwMontMulTwisted8h (simdSub8h s.v29 s.v21) 2 = t.v29) ∧
    (hwMontMulTwisted8h (simdSub8h s.v30 s.v22) 2 = t.v30) ∧ (hwMontMulTwisted8h (simdSub8h s.v31 s.v23) 2 = t.v31) := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fold_s7 {s t : Vec32} (h : hwStage7 s = t) :
    (hwBarrett8h (simdAdd8h s.v16 s.v0) = t.v0) ∧ (hwBarrett8h (simdAdd8h s.v17 s.v1) = t.v1) ∧
    (hwBarrett8h (simdAdd8h s.v18 s.v2) = t.v2) ∧ (hwBarrett8h (simdAdd8h s.v19 s.v3) = t.v3) ∧
    (hwBarrett8h (simdAdd8h s.v20 s.v4) = t.v4) ∧ (hwBarrett8h (simdAdd8h s.v21 s.v5) = t.v5) ∧
    (hwBarrett8h (simdAdd8h s.v22 s.v6) = t.v6) ∧ (hwBarrett8h (simdAdd8h s.v23 s.v7) = t.v7) ∧
    (hwBarrett8h (simdAdd8h s.v24 s.v8) = t.v8) ∧ (hwBarrett8h (simdAdd8h s.v25 s.v9) = t.v9) ∧
    (hwBarrett8h (simdAdd8h s.v26 s.v10) = t.v10) ∧ (hwBarrett8h (simdAdd8h s.v27 s.v11) = t.v11) ∧
    (hwBarrett8h (simdAdd8h s.v28 s.v12) = t.v12) ∧ (hwBarrett8h (simdAdd8h s.v29 s.v13) = t.v13) ∧
    (hwBarrett8h (simdAdd8h s.v30 s.v14) = t.v14) ∧ (hwBarrett8h (simdAdd8h s.v31 s.v15) = t.v15) ∧
    (hwMontMulTwisted8h (simdSub8h s.v16 s.v0) 1 = t.v16) ∧ (hwMontMulTwisted8h (simdSub8h s.v17 s.v1) 1 = t.v17) ∧
    (hwMontMulTwisted8h (simdSub8h s.v18 s.v2) 1 = t.v18) ∧ (hwMontMulTwisted8h (simdSub8h s.v19 s.v3) 1 = t.v19) ∧
    (hwMontMulTwisted8h (simdSub8h s.v20 s.v4) 1 = t.v20) ∧ (hwMontMulTwisted8h (simdSub8h s.v21 s.v5) 1 = t.v21) ∧
    (hwMontMulTwisted8h (simdSub8h s.v22 s.v6) 1 = t.v22) ∧ (hwMontMulTwisted8h (simdSub8h s.v23 s.v7) 1 = t.v23) ∧
    (hwMontMulTwisted8h (simdSub8h s.v24 s.v8) 1 = t.v24) ∧ (hwMontMulTwisted8h (simdSub8h s.v25 s.v9) 1 = t.v25) ∧
    (hwMontMulTwisted8h (simdSub8h s.v26 s.v10) 1 = t.v26) ∧ (hwMontMulTwisted8h (simdSub8h s.v27 s.v11) 1 = t.v27) ∧
    (hwMontMulTwisted8h (simdSub8h s.v28 s.v12) 1 = t.v28) ∧ (hwMontMulTwisted8h (simdSub8h s.v29 s.v13) 1 = t.v29) ∧
    (hwMontMulTwisted8h (simdSub8h s.v30 s.v14) 1 = t.v30) ∧ (hwMontMulTwisted8h (simdSub8h s.v31 s.v15) 1 = t.v31) := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fold_s8 {s t : Vec32} (h : hwStage8Barrett s = t) :
    (hwBarrett8h s.v0 = t.v0) ∧ (hwBarrett8h s.v1 = t.v1) ∧
    (hwBarrett8h s.v2 = t.v2) ∧ (hwBarrett8h s.v3 = t.v3) ∧
    (hwBarrett8h s.v4 = t.v4) ∧ (hwBarrett8h s.v5 = t.v5) ∧
    (hwBarrett8h s.v6 = t.v6) ∧ (hwBarrett8h s.v7 = t.v7) ∧
    (hwBarrett8h s.v8 = t.v8) ∧ (hwBarrett8h s.v9 = t.v9) ∧
    (hwBarrett8h s.v10 = t.v10) ∧ (hwBarrett8h s.v11 = t.v11) ∧
    (hwBarrett8h s.v12 = t.v12) ∧ (hwBarrett8h s.v13 = t.v13) ∧
    (hwBarrett8h s.v14 = t.v14) ∧ (hwBarrett8h s.v15 = t.v15) ∧
    (hwBarrett8h s.v16 = t.v16) ∧ (hwBarrett8h s.v17 = t.v17) ∧
    (hwBarrett8h s.v18 = t.v18) ∧ (hwBarrett8h s.v19 = t.v19) ∧
    (hwBarrett8h s.v20 = t.v20) ∧ (hwBarrett8h s.v21 = t.v21) ∧
    (hwBarrett8h s.v22 = t.v22) ∧ (hwBarrett8h s.v23 = t.v23) ∧
    (hwBarrett8h s.v24 = t.v24) ∧ (hwBarrett8h s.v25 = t.v25) ∧
    (hwBarrett8h s.v26 = t.v26) ∧ (hwBarrett8h s.v27 = t.v27) ∧
    (hwBarrett8h s.v28 = t.v28) ∧ (hwBarrett8h s.v29 = t.v29) ∧
    (hwBarrett8h s.v30 = t.v30) ∧ (hwBarrett8h s.v31 = t.v31) := by
  subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def invSargs229 (ctx : InvCtx) : List SymVal :=
  [.ptrPage 3 0, .val (.int .w64 20159#64), .ptrPage 4 0, .val (.int .w64 1441#64),
   .val (.int .w64 55457#64), .val (.int .w64 (ctx.ab 0 + 2224#64)), .val (.int .w64 ctx.aRowBase),
   .val (.int .w64 (ctx.zetasPtr + 134#64)), .val (.v128 0#128), .val (.int .w64 ctx.row1536Val),
   .ptr 2 0, .val (.v128 (dup8x16 1024#16)), .val (.v128 (dup8x16 20159#16)),
   .val (.v128 (dup8x16 0xf2ff#16)), .ptr 1 16, .val (.v128 (dup8x16 3329#16)),
   .val (.int .w64 ctx.e1Ptr16), .val (.int .w64 ctx.e1Ptr16), .val (.int .w64 ctx.uOff16),
   .val (.int .w64 ctx.row1Val), .val (.int .w64 ctx.rHatBase), .val (.int .w64 ctx.uOff16),
   .val (.int .w64 62209#64), .val (.int .w64 (ctx.ab 0 + 4304#64)), .val (.int .w64 3329#64),
   .val (.int .w64 16#64)]

private theorem symBuf_init_vec32 {base : BitVec 64} {bs : List (BitVec 8)} {s : Vec32}
    (hLen : bs.length = 512)
    (hVec : ∀ k (hk : k < 32), word128OfBytesLE bs (16 * k) = vec32GetNat s k) :
    SymBuf.Matches { base := base, len := 512, dq := .full, chunk16 := some (vec32GetNat s) } (.init base .full bs) := by
  refine ⟨bs, rfl, hLen, by dsimp only; decide, ?_, ?_, ?_, ?_⟩
  · intro cb h; cases h
  · intro off v h; simp [lookupNat] at h
  · intro off v h; simp [lookupNat] at h
  · intro f k hf _ hk
    dsimp only at hk; cases hf; rw [← hVec k (by omega)]; exact chunk16_eq_encodeLE bs (16 * k) (by omega)

private theorem inv_match_elim_vec32 (ctx : InvCtx) {loBs : List (BitVec 8)} {fU : Nat → BitVec 128}
    {cLo cU : List (Nat × BitVec 128)} {m' : BufMem}
    (hLo : loBs.length = 2224)
    (hM : SymBufsMatch (ctx.sbufs (fun k => word128OfBytesLE loBs (16 * k)) fU cLo cU) m') :
    ∃ loBs' uBs' : List (BitVec 8), m' = ctx.mem loBs' uBs' ∧ loBs'.length = 2224 ∧ uBs'.length = 512 ∧
      (∀ k, lookupNat cLo (16 * k) = none → 16 * k + 16 ≤ 2224 →
        (loBs'.drop (16 * k)).take 16 = (loBs.drop (16 * k)).take 16) ∧
      (∀ off v, lookupNat cU off = some v → (uBs'.drop off).take 16 = Val.encodeLE .w128 (.v128 v)) := by
  rcases symBufsMatch_cons_elim hM with ⟨b0, r0, rfl, h0, hM1⟩
  rcases symBufsMatch_cons_elim hM1 with ⟨b1, r1, rfl, h1, hM2⟩
  rcases symBufsMatch_cons_elim hM2 with ⟨b2, r2, rfl, h2, hM3⟩
  rcases symBufsMatch_cons_elim hM3 with ⟨b3, r3, rfl, h3, hM4⟩
  rcases symBufsMatch_cons_elim hM4 with ⟨b4, r4, rfl, h4, hM5⟩
  cases MlKemV5BufSim.symBufsMatch_nil_elim hM5
  rcases h0 with ⟨lo', rfl, hLo', _, _, _, _, hLoCh⟩
  rcases h1 with ⟨u', rfl, hU', _, _, hUC, _, _⟩
  rcases h2 with ⟨z', rfl, _, _, hZCb, _, _, _⟩
  rcases h3 with ⟨r3', rfl, h3L, _, _, _, _, h3Ch⟩
  rcases h4 with ⟨r4', rfl, h4L, _, _, _, _, h4Ch⟩
  dsimp only at hLo' hU' hLoCh hUC h3L h4L h3Ch h4Ch
  have hz : z' = zetaAtom.bytes := hZCb zetaAtom.bytes rfl
  have hr3 : r3' = leBytes128 cst1b0Val := list_eq_of_chunks16 (n := 1) h3L (AtomSep.length_leBytes128 _) fun k hk => by
    have hk0 : k = 0 := by omega
    subst hk0; rw [h3Ch _ 0 rfl rfl (by omega), Nat.mul_zero, List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq (AtomSep.length_leBytes128 _))]; rfl
  have hr4 : r4' = leBytes128 cst1c0Val := list_eq_of_chunks16 (n := 1) h4L (AtomSep.length_leBytes128 _) fun k hk => by
    have hk0 : k = 0 := by omega
    subst hk0; rw [h4Ch _ 0 rfl rfl (by omega), Nat.mul_zero, List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq (AtomSep.length_leBytes128 _))]; rfl
  subst hz; subst hr3; subst hr4
  exact ⟨lo', u', rfl, hLo', hU',
    fun k hN hL => by rw [hLoCh _ k rfl hN hL, chunk16_eq_encodeLE loBs (16 * k) (by omega)],
    fun off v h => (hUC off v h).2.2⟩

private def invSargs211 (ctx : InvCtx) (s3 : Vec32) : List SymVal :=
  [.ptrPage 3 0, .val (.int .w64 20159#64), .ptrPage 4 0, .val (.int .w64 1441#64),
   .val (.int .w64 55457#64), .val (.int .w64 (ctx.ab 0 + 2224#64)),
   .val (.int .w64 ctx.aRowBase), .val (.int .w64 (ctx.zetasPtr + 134#64)),
   .val (.v128 0#128), .val (.int .w64 ctx.row1536Val), .ptr 2 0,
   .val (.v128 (simdAdd8h s3.v3 s3.v1)),
   .val (.v128 (simdSshr8h (simdSqdmulh8h (simdSub8h s3.v2 s3.v0) (dup8x16 1468#16)) 1)),
   .val (.v128 (dup8x16 1024#16)), .val (.v128 (dup8x16 20159#16)),
   .val (.v128 (simdAdd8h (simdSqdmulh8h (simdAdd8h s3.v2 s3.v0) (dup8x16 20159#16)) (dup8x16 1024#16))),
   .val (.v128 s3.v31), .val (.v128 (simdSqdmulh8h (simdSub8h s3.v3 s3.v1) (dup8x16 1468#16))),
   .val (.v128 (simdAdd8h s3.v7 s3.v5)), .val (.v128 (dup8x16 31164#16)),
   .val (.v128 (simdSub8h s3.v6 s3.v4)), .val (.v128 (simdSub8h s3.v7 s3.v5)),
   .val (.v128 (dup8x16 54334#16)), .ptr 1 16,
   .val (.v128 (simdMul8h (simdSub8h s3.v3 s3.v1) (dup8x16 31164#16))),
   .val (.v128 (dup8x16 1024#16)), .val (.v128 (simdSub8h s3.v2 s3.v0)),
   .val (.v128 (simdAdd8h s3.v2 s3.v0)),
   .val (.v128 (simdAdd8h (simdSqdmulh8h (simdAdd8h s3.v3 s3.v1) (dup8x16 20159#16)) (dup8x16 1024#16))),
   .val (.v128 (dup8x16 3329#16)), .val (.v128 (simdAdd8h s3.v6 s3.v4)),
   .val (.v128 (dup8x16 64062#16)), .val (.int .w64 ctx.e1Ptr16),
   .val (.int .w64 ctx.uOff16), .val (.int .w64 ctx.row1Val),
   .val (.int .w64 ctx.rHatBase), .val (.int .w64 ctx.uOff16),
   .val (.int .w64 62209#64), .val (.int .w64 (ctx.ab 0 + 4304#64)),
   .val (.int .w64 3329#64), .ptr 1 0]

private def invCLo211 (s3 : Vec32) : List (Nat × BitVec 128) :=
  [(2160, s3.v30), (2208, s3.v29), (2176, s3.v28), (2144, s3.v25), (2048, s3.v27), (2064, s3.v24), (1968, s3.v26)]

private def invCU211 (s3 : Vec32) : List (Nat × BitVec 128) :=
  [(368, s3.v23), (352, s3.v22), (336, s3.v21), (320, s3.v20), (304, s3.v19), (288, s3.v18), (272, s3.v17),
   (256, s3.v16), (240, s3.v15), (224, s3.v14), (208, s3.v13), (192, s3.v12), (144, s3.v9), (128, s3.v8),
   (176, s3.v11), (160, s3.v10), (112, s3.v7), (96, s3.v6), (80, s3.v5), (64, s3.v4), (48, s3.v3), (16, s3.v1),
   (0, s3.v0), (32, s3.v2)]

private def invSargs215 (ctx : InvCtx) (s3 s4 : Vec32) : List SymVal :=
  [.ptrPage 3 0, .val (.int .w64 20159#64), .ptrPage 4 0, .val (.int .w64 1441#64),
   .val (.int .w64 55457#64), .val (.int .w64 (ctx.ab 0 + 2224#64)),
   .val (.int .w64 ctx.aRowBase), .val (.int .w64 (ctx.zetasPtr + 134#64)),
   .val (.v128 0#128), .val (.int .w64 ctx.row1536Val), .ptr 2 0,
   .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h s3.v30 s3.v28) (dup8x16 44629#16)) (dup8x16 3329#16)) 1)),
   .val (.v128 s4.v7), .val (.v128 (dup8x16 62207#16)),
   .val (.v128 (simdAdd8h s3.v31 s3.v29)),
   .val (.v128 (simdMul8h (simdSub8h s3.v31 s3.v29) (dup8x16 44629#16))), .val (.v128 s4.v17),
   .val (.v128 (dup8x16 20159#16)), .val (.v128 (simdSub8h s3.v31 s3.v29)),
   .val (.v128 (dup8x16 1024#16)), .val (.v128 s4.v12), .val (.v128 (dup8x16 28191#16)),
   .val (.v128 (simdMul8h (simdSub8h s4.v4 s4.v0) (dup8x16 48842#16))), .val (.v128 s4.v13),
   .val (.v128 s4.v5),
   .val (.v128 (simdSshr8h (simdSqdmulh8h (simdSub8h s3.v30 s3.v28) (dup8x16 65365#16)) 1)),
   .val (.v128 s4.v21), .val (.v128 (simdSub8h s4.v4 s4.v0)),
   .val (.v128 (simdAdd8h s3.v30 s3.v28)), .ptr 1 16, .val (.v128 (simdAdd8h s4.v4 s4.v0)),
   .val (.v128 (simdAdd8h s4.v5 s4.v1)),
   .val (.v128 (simdAdd8h (simdSqdmulh8h (simdAdd8h s3.v31 s3.v29) (dup8x16 20159#16)) (dup8x16 1024#16))),
   .val (.v128 (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s3.v30 s3.v28) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)),
   .val (.v128 (dup8x16 65365#16)), .val (.v128 (dup8x16 48842#16)),
   .val (.v128 (dup8x16 3329#16)), .val (.v128 s4.v1), .val (.v128 s4.v20),
   .val (.v128 s4.v9), .val (.v128 (simdSqdmulh8h (simdAdd8h s4.v4 s4.v0) (dup8x16 20159#16))),
   .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (CorePureOp.zext W.w32 W.w64) [Val.int W.w32 287#32]),
   .val (.int .w64 ctx.e1Ptr16), .val (.int .w64 ctx.uOff16),
   .val (.int .w64 ctx.row1Val), .val (.int .w64 ctx.rHatBase),
   .val (.int .w64 ctx.uOff16), .val (.int .w64 62209#64),
   .val (.int .w64 (ctx.ab 0 + 4304#64)), .val (.int .w64 3329#64), .ptr 1 0]

private def invCLo215 (s3 s4 : Vec32) : List (Nat × BitVec 128) :=
  [(2064, s4.v27), (1904, s4.v24), (2144, s4.v26), (1920, s4.v25), (1824, s4.v23), (1888, s4.v22), (1936, s4.v19),
   (1856, s4.v16), (1840, s4.v15), (2112, s4.v18), (2000, s4.v14), (2016, s4.v10), (2032, s4.v11), (2080, s4.v8),
   (1984, s4.v1), (1952, s4.v0), (2096, s4.v6), (2128, s4.v2), (2192, s4.v3), (2160, s3.v30), (2208, s3.v29),
   (2176, s3.v28), (2048, s3.v27), (1968, s3.v26)]

private def invCU215 (s3 : Vec32) : List (Nat × BitVec 128) :=
  [(480, s3.v30), (464, s3.v29), (448, s3.v28), (432, s3.v27), (416, s3.v26), (400, s3.v25), (384, s3.v24),
   (496, s3.v31), (368, s3.v23), (352, s3.v22), (336, s3.v21), (320, s3.v20), (304, s3.v19), (288, s3.v18),
   (272, s3.v17), (256, s3.v16), (240, s3.v15), (224, s3.v14), (208, s3.v13), (192, s3.v12), (144, s3.v9),
   (128, s3.v8), (176, s3.v11), (160, s3.v10), (112, s3.v7), (96, s3.v6), (80, s3.v5), (64, s3.v4), (48, s3.v3),
   (16, s3.v1), (0, s3.v0), (32, s3.v2)]

private def invSargs219 (ctx : InvCtx) (s4 s5 : Vec32) : List SymVal :=
  [.ptrPage 3 0, .val (.int .w64 20159#64), .ptrPage 4 0, .val (.int .w64 1441#64),
   .val (.int .w64 55457#64), .val (.int .w64 (ctx.ab 0 + 2224#64)),
   .val (.int .w64 ctx.aRowBase), .val (.int .w64 (ctx.zetasPtr + 134#64)),
   .val (.v128 0#128), .val (.int .w64 ctx.row1536Val), .ptr 2 0,
   .val (.v128 (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s4.v31 s4.v27) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)),
   .val (.v128 s5.v1), .val (.v128 (dup8x16 62207#16)), .val (.v128 (dup8x16 1024#16)),
   .val (.v128 (dup8x16 20159#16)), .val (.v128 s5.v10),
   .val (.v128 (simdAdd8h (simdSqdmulh8h (simdAdd8h s5.v8 s5.v0) (dup8x16 20159#16)) (dup8x16 1024#16))),
   .val (.v128 (simdSshr8h (simdSqdmulh8h (simdSub8h s4.v30 s4.v26) (dup8x16 1493#16)) 1)),
   .val (.v128 s5.v3), .val (.v128 s5.v11),
   .val (.v128 (simdSqdmulh8h (simdMul8h (simdSub8h s4.v30 s4.v26) (dup8x16 13525#16)) (dup8x16 3329#16))),
   .val (.v128 (simdAdd8h s5.v8 s5.v0)), .val (.v128 s5.v26), .val (.v128 s5.v15),
   .val (.v128 s5.v9), .val (.v128 s5.v14), .ptr 1 16,
   .val (.v128 (simdAdd8h s5.v9 s5.v1)),
   .val (.v128 (simdMul8h (simdSub8h s4.v31 s4.v27) (dup8x16 13525#16))),
   .val (.v128 (simdSqdmulh8h (simdSub8h s4.v31 s4.v27) (dup8x16 1493#16))),
   .val (.v128 (simdSub8h s5.v8 s5.v0)), .val (.v128 (dup8x16 787#16)),
   .val (.v128 (dup8x16 3329#16)), .val (.v128 (simdAdd8h s4.v31 s4.v27)),
   .val (evalCorePureOp (fun _ => 0#64) (fun _ => 0#64) 0#64 (CorePureOp.zext W.w32 W.w64) [Val.int W.w32 64019#32]),
   .val (.int .w64 ctx.e1Ptr16), .val (.int .w64 ctx.uOff16),
   .val (.int .w64 ctx.row1Val), .val (.int .w64 ctx.rHatBase),
   .val (.int .w64 ctx.uOff16), .val (.int .w64 62209#64),
   .val (.int .w64 (ctx.ab 0 + 4304#64)), .val (.int .w64 3329#64), .ptr 1 0]

private def invCLo219 (s4 s5 : Vec32) : List (Nat × BitVec 128) :=
  [(1968, s5.v13), (1984, s5.v12), (2080, s5.v3), (2192, s5.v7), (2176, s5.v6), (2096, s5.v2), (2160, s5.v5),
   (2208, s5.v4), (2048, s5.v0), (2128, s5.v1), (1872, s4.v31), (1952, s4.v30), (2064, s4.v27), (1904, s4.v24),
   (2144, s4.v26), (1920, s4.v25), (1824, s4.v23), (1888, s4.v22), (1936, s4.v19), (1856, s4.v16),
   (1840, s4.v15), (2112, s4.v18), (2000, s4.v14), (2016, s4.v10), (2032, s4.v11)]

private def invCU219 (s3 s5 : Vec32) : List (Nat × BitVec 128) :=
  [(464, s5.v29), (448, s5.v28), (400, s5.v25), (384, s5.v24), (368, s5.v23), (352, s5.v22), (304, s5.v19),
   (288, s5.v18), (336, s5.v21), (320, s5.v20), (272, s5.v17), (256, s5.v16), (480, s3.v30), (432, s3.v27),
   (416, s3.v26), (496, s3.v31), (240, s3.v15), (224, s3.v14), (208, s3.v13), (192, s3.v12), (144, s3.v9),
   (128, s3.v8), (176, s3.v11), (160, s3.v10), (112, s3.v7), (96, s3.v6), (80, s3.v5), (64, s3.v4), (48, s3.v3),
   (16, s3.v1), (0, s3.v0), (32, s3.v2)]

private def invSargs223 (ctx : InvCtx) (s6 : Vec32) : List SymVal :=
  [.ptrPage 3 0, .val (.int .w64 20159#64), .ptrPage 4 0, .val (.int .w64 1441#64),
   .val (.int .w64 55457#64), .val (.int .w64 (ctx.ab 0 + 2224#64)),
   .val (.int .w64 ctx.aRowBase), .val (.int .w64 (ctx.zetasPtr + 134#64)),
   .val (.v128 0#128), .val (.int .w64 ctx.row1536Val), .ptr 2 0,
   .val (.v128 (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s6.v17 s6.v1) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)),
   .val (.v128 s6.v30), .val (.v128 (dup8x16 62207#16)), .val (.v128 (dup8x16 1024#16)),
   .val (.v128 (dup8x16 20159#16)), .val (.v128 (dup8x16 64778#16)),
   .val (.v128 (dup8x16 31498#16)), .val (.v128 s6.v31),
   .val (.v128 (simdSub8h s6.v17 s6.v1)),
   .val (.v128 (simdMul8h (simdSub8h s6.v17 s6.v1) (dup8x16 31498#16))), .val (.v128 s6.v2),
   .val (.v128 s6.v3), .val (.v128 s6.v19), .val (.v128 s6.v18), .ptr 1 16,
   .val (.v128 (simdAdd8h s6.v18 s6.v2)),
   .val (.v128 (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s6.v16 s6.v0) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)),
   .val (.v128 (simdAdd8h s6.v19 s6.v3)), .val (.v128 (simdAdd8h s6.v16 s6.v0)),
   .val (.v128 (simdAdd8h s6.v17 s6.v1)), .val (.v128 (dup8x16 3329#16)),
   .val (.v128 (simdSqdmulh8h (simdSub8h s6.v16 s6.v0) (dup8x16 64778#16))),
   .val (.v128 (simdSqdmulh8h (simdMul8h (simdSub8h s6.v16 s6.v0) (dup8x16 31498#16)) (dup8x16 3329#16))),
   .val (.int .w64 ctx.e1Ptr16), .val (.int .w64 ctx.e1Ptr16),
   .val (.int .w64 ctx.uOff16), .val (.int .w64 ctx.row1Val),
   .val (.int .w64 ctx.rHatBase), .val (.int .w64 ctx.uOff16),
   .val (.int .w64 62209#64), .val (.int .w64 (ctx.ab 0 + 4304#64)),
   .val (.int .w64 3329#64), .ptr 1 0]

private def invCU223 (s5 s6 : Vec32) : List (Nat × BitVec 128) :=
  [(368, s6.v23), (352, s6.v22), (464, s6.v29), (448, s6.v28), (336, s6.v21), (320, s6.v20), (432, s6.v27),
   (416, s6.v26), (304, s6.v19), (288, s6.v18), (400, s6.v25), (384, s6.v24), (272, s6.v17), (256, s6.v16),
   (240, s6.v15), (224, s6.v14), (112, s6.v7), (96, s6.v6), (208, s6.v13), (192, s6.v12), (80, s6.v5),
   (64, s6.v4), (176, s6.v11), (160, s6.v10), (48, s6.v3), (32, s6.v2), (144, s6.v9), (128, s6.v8), (16, s6.v1),
   (0, s6.v0), (496, s5.v31), (480, s5.v30)]

private def invSargs226 (ctx : InvCtx) (s6 s7 : Vec32) : List SymVal :=
  [.ptrPage 3 0, .val (.int .w64 20159#64), .ptrPage 4 0, .val (.int .w64 1441#64),
   .val (.int .w64 55457#64), .val (.int .w64 (ctx.ab 0 + 2224#64)),
   .val (.int .w64 ctx.aRowBase), .val (.int .w64 (ctx.zetasPtr + 134#64)),
   .val (.v128 0#128), .val (.int .w64 ctx.row1536Val), .ptr 2 0,
   .val (.v128 s7.v29), .val (.v128 (simdAdd8h s6.v31 s6.v15)),
   .val (.v128 (dup8x16 62207#16)), .val (.v128 (dup8x16 1024#16)),
   .val (.v128 (dup8x16 20159#16)),
   .val (.v128 (simdSqdmulh8h (simdSub8h s6.v31 s6.v15) (dup8x16 64778#16))),
   .val (.v128 (simdMul8h (simdSub8h s6.v31 s6.v15) (dup8x16 31498#16))),
   .val (.v128 (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s6.v30 s6.v14) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)),
   .val (.v128 (simdAdd8h (simdSqdmulh8h (simdAdd8h s6.v31 s6.v15) (dup8x16 20159#16)) (dup8x16 1024#16))),
   .val (.v128 (simdMul8h (simdSub8h s6.v30 s6.v14) (dup8x16 31498#16))), .ptr 1 16,
   .val (.v128 s7.v0), .val (.v128 (simdSqdmulh8h (simdSub8h s6.v30 s6.v14) (dup8x16 64778#16))),
   .val (.v128 s7.v1), .val (.v128 s7.v28), .val (.v128 (simdAdd8h s6.v30 s6.v14)),
   .val (.v128 (dup8x16 3329#16)), .val (.int .w64 ctx.e1Ptr16),
   .val (.int .w64 ctx.e1Ptr16), .val (.int .w64 ctx.uOff16),
   .val (.int .w64 ctx.row1Val), .val (.int .w64 ctx.rHatBase),
   .val (.int .w64 ctx.uOff16), .val (.int .w64 62209#64),
   .val (.int .w64 (ctx.ab 0 + 4304#64)), .val (.int .w64 3329#64), .ptr 1 0]

private def invCU226 (s6 s7 : Vec32) : List (Nat × BitVec 128) :=
  [(208, s7.v13), (192, s7.v12), (432, s7.v27), (416, s7.v26), (176, s7.v11), (160, s7.v10), (400, s7.v25),
   (384, s7.v24), (144, s7.v9), (128, s7.v8), (368, s7.v23), (352, s7.v22), (112, s7.v7), (96, s7.v6),
   (336, s7.v21), (320, s7.v20), (80, s7.v5), (64, s7.v4), (304, s7.v19), (288, s7.v18), (48, s7.v3),
   (32, s7.v2), (272, s7.v17), (256, s7.v16), (16, s7.v1), (0, s7.v0), (496, s6.v31), (480, s6.v30),
   (464, s6.v29), (448, s6.v28), (240, s6.v15), (224, s6.v14)]

private theorem inv_b207_to_b211 (ctx : InvCtx) {Stop : StepOutcome → BufMem → Prop}
    {fLo : Nat → BitVec 128} {s2 s3 : Vec32} {m : BufMem}
    (hs3 : hwStage3 s2 = s3)
    (hB0 : ∀ i sb, (ctx.sbufs fLo (vec32GetNat s2))[i]? = some sb → sb.base = ctx.bases i)
    (hM0 : SymBufsMatch (ctx.sbufs fLo (vec32GetNat s2)) m)
    (hCont : ∀ m',
      SymBufsMatch (ctx.sbufs fLo (vec32GetNat s2) (invCLo211 s3) (invCU211 s3)) m' →
      (∀ i sb, (ctx.sbufs fLo (vec32GetNat s2) (invCLo211 s3) (invCU211 s3))[i]? = some sb → sb.base = ctx.bases i) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 211
        ((invSargs211 ctx s3).map (SymVal.eval ctx.bases)) [] m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 207
      ((invSargs207 ctx).map (SymVal.eval ctx.bases)) [] m arm64BufRawSem := by
  refine bufReaches_br_fold hBlk207 rfl hB0 (hStep := rfl)
    (by conv_lhs => dsimp only [invSargs207, W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, vec32GetNat, fold_mont_s3, fold_s3 hs3])
    (by conv_lhs => dsimp only [W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, vec32GetNat, fold_mont_s3, fold_s3 hs3])
    hM0 fun m208 hM208 hB208 => ?_
  clear hM0 hB0
  refine bufReaches_br_fold hBlk208 rfl hB208 (hStep := rfl)
    (by conv_lhs => dsimp only [W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, vec32GetNat, fold_mont_s3, fold_s3 hs3, fold_or_zero_w64])
    (by conv_lhs => dsimp only [W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, vec32GetNat, fold_mont_s3, fold_s3 hs3])
    hM208 fun m209 hM209 hB209 => ?_
  clear hM208 hB208
  refine bufReaches_br_fold hBlk209 rfl hB209 (hStep := rfl)
    (by conv_lhs => dsimp only [W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, vec32GetNat, fold_mont_s3, fold_s3 hs3])
    (by conv_lhs => dsimp only [W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, vec32GetNat, fold_mont_s3, fold_s3 hs3])
    hM209 fun m210 hM210 hB210 => ?_
  clear hM209 hB209
  refine bufReaches_br_fold hBlk210 rfl hB210 (hStep := rfl)
    (by conv_lhs => dsimp only [W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, vec32GetNat, fold_hwBarrett8h, fold_mont_s3, fold_s3 hs3])
    (by conv_lhs => dsimp only [W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, vec32GetNat, fold_hwBarrett8h, fold_mont_s3, fold_s3 hs3])
    hM210 fun m211 hM211 hB211 => ?_
  exact hCont m211 hM211 hB211

private theorem inv_b211_to_b215 (ctx : InvCtx) {Stop : StepOutcome → BufMem → Prop}
    {fLo : Nat → BitVec 128} {s2 s3 s4 : Vec32} {m : BufMem}
    (hs4 : hwStage4 s3 = s4)
    (hB211 : ∀ i sb, (ctx.sbufs fLo (vec32GetNat s2) (invCLo211 s3) (invCU211 s3))[i]? = some sb → sb.base = ctx.bases i)
    (hM211 : SymBufsMatch (ctx.sbufs fLo (vec32GetNat s2) (invCLo211 s3) (invCU211 s3)) m)
    (hCont : ∀ m',
      SymBufsMatch (ctx.sbufs fLo (vec32GetNat s2) (invCLo215 s3 s4) (invCU215 s3)) m' →
      (∀ i sb, (ctx.sbufs fLo (vec32GetNat s2) (invCLo215 s3 s4) (invCU215 s3))[i]? = some sb → sb.base = ctx.bases i) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 215
        ((invSargs215 ctx s3 s4).map (SymVal.eval ctx.bases)) [] m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 211
      ((invSargs211 ctx s3).map (SymVal.eval ctx.bases)) [] m arm64BufRawSem := by
  refine bufReaches_br_fold hBlk211 rfl hB211 (hStep := rfl)
    (by conv_lhs => dsimp only [invSargs211, InvCtx.sbufs, invCLo211, invCU211, W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s4, fold_s4 hs4])
    (by conv_lhs => dsimp only [InvCtx.sbufs, invCLo211, invCU211, W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s4, fold_s4 hs4])
    hM211 fun m212 hM212 hB212 => ?_
  clear hM211 hB211
  refine bufReaches_br_fold hBlk212 rfl hB212 (hStep := rfl)
    (by conv_lhs => dsimp only [W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, BitVec.or_self, fold_hwBarrett8h, fold_mont_s4, fold_s4 hs4])
    (by conv_lhs => dsimp only [W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, BitVec.or_self, fold_hwBarrett8h, fold_mont_s4, fold_s4 hs4])
    hM212 fun m213 hM213 hB213 => ?_
  clear hM212 hB212
  refine bufReaches_br_fold hBlk213 rfl hB213 (hStep := rfl)
    (by conv_lhs => dsimp only [W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s4, fold_s4 hs4])
    (by conv_lhs => dsimp only [W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s4, fold_s4 hs4])
    hM213 fun m214 hM214 hB214 => ?_
  clear hM213 hB213
  refine bufReaches_br_fold hBlk214 rfl hB214 (hStep := rfl)
    (by conv_lhs => dsimp only [W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, BitVec.or_self, fold_hwBarrett8h, fold_mont_s4, fold_s4 hs4])
    (by conv_lhs => dsimp only [W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, BitVec.or_self, fold_hwBarrett8h, fold_mont_s4, fold_s4 hs4])
    hM214 fun m215 hM215 hB215 => ?_
  exact hCont m215 hM215 hB215

private theorem inv_b215_to_b219 (ctx : InvCtx) {Stop : StepOutcome → BufMem → Prop}
    {fLo : Nat → BitVec 128} {s2 s3 s4 s5 : Vec32} {m : BufMem}
    (hs4 : hwStage4 s3 = s4) (hs5 : hwStage5 s4 = s5)
    (hB215 : ∀ i sb, (ctx.sbufs fLo (vec32GetNat s2) (invCLo215 s3 s4) (invCU215 s3))[i]? = some sb → sb.base = ctx.bases i)
    (hM215 : SymBufsMatch (ctx.sbufs fLo (vec32GetNat s2) (invCLo215 s3 s4) (invCU215 s3)) m)
    (hCont : ∀ m',
      SymBufsMatch (ctx.sbufs fLo (vec32GetNat s2) (invCLo219 s4 s5) (invCU219 s3 s5)) m' →
      (∀ i sb, (ctx.sbufs fLo (vec32GetNat s2) (invCLo219 s4 s5) (invCU219 s3 s5))[i]? = some sb → sb.base = ctx.bases i) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 219
        ((invSargs219 ctx s4 s5).map (SymVal.eval ctx.bases)) [] m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 215
      ((invSargs215 ctx s3 s4).map (SymVal.eval ctx.bases)) [] m arm64BufRawSem := by
  refine bufReaches_br_fold hBlk215 rfl hB215 (hStep := rfl)
    (by conv_lhs => dsimp only [invSargs215, InvCtx.sbufs, invCLo215, invCU215, W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, BitVec.or_self, fold_hwBarrett8h, fold_mont_s4, fold_s4 hs4, fold_mont_s5, fold_s5 hs5])
    (by conv_lhs => dsimp only [InvCtx.sbufs, invCLo215, invCU215, W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, BitVec.or_self, fold_hwBarrett8h, fold_mont_s4, fold_s4 hs4, fold_mont_s5, fold_s5 hs5])
    hM215 fun m216 hM216 hB216 => ?_
  clear hM215 hB215
  refine bufReaches_br_fold hBlk216 rfl hB216 (hStep := rfl)
    (by conv_lhs => dsimp only [W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s5, fold_s5 hs5])
    (by conv_lhs => dsimp only [W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s5, fold_s5 hs5])
    hM216 fun m217 hM217 hB217 => ?_
  clear hM216 hB216
  refine bufReaches_br_fold hBlk217 rfl hB217 (hStep := rfl)
    (by conv_lhs => dsimp only [W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s5, fold_s5 hs5])
    (by conv_lhs => dsimp only [W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s5, fold_s5 hs5])
    hM217 fun m218 hM218 hB218 => ?_
  clear hM217 hB217
  refine bufReaches_br_fold hBlk218 rfl hB218 (hStep := rfl)
    (by conv_lhs => dsimp only [W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s5, fold_s5 hs5])
    (by conv_lhs => dsimp only [W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s5, fold_s5 hs5])
    hM218 fun m219 hM219 hB219 => ?_
  exact hCont m219 hM219 hB219

private theorem inv_b219_to_b223 (ctx : InvCtx) {Stop : StepOutcome → BufMem → Prop}
    {fLo : Nat → BitVec 128} {s2 s3 s4 s5 s6 : Vec32} {m : BufMem}
    (hs5 : hwStage5 s4 = s5) (hs6 : hwStage6 s5 = s6)
    (hB219 : ∀ i sb, (ctx.sbufs fLo (vec32GetNat s2) (invCLo219 s4 s5) (invCU219 s3 s5))[i]? = some sb → sb.base = ctx.bases i)
    (hM219 : SymBufsMatch (ctx.sbufs fLo (vec32GetNat s2) (invCLo219 s4 s5) (invCU219 s3 s5)) m)
    (hCont : ∀ m',
      SymBufsMatch (ctx.sbufs fLo (vec32GetNat s2) (invCLo219 s4 s5) (invCU223 s5 s6)) m' →
      (∀ i sb, (ctx.sbufs fLo (vec32GetNat s2) (invCLo219 s4 s5) (invCU223 s5 s6))[i]? = some sb → sb.base = ctx.bases i) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 223
        ((invSargs223 ctx s6).map (SymVal.eval ctx.bases)) [] m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 219
      ((invSargs219 ctx s4 s5).map (SymVal.eval ctx.bases)) [] m arm64BufRawSem := by
  refine bufReaches_br_fold hBlk219 rfl hB219 (hStep := rfl)
    (by conv_lhs => dsimp only [invSargs219, InvCtx.sbufs, invCLo219, invCU219, W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s5, fold_s5 hs5, fold_mont_s6, fold_s6 hs6])
    (by conv_lhs => dsimp only [InvCtx.sbufs, invCLo219, invCU219, W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s5, fold_s5 hs5, fold_mont_s6, fold_s6 hs6])
    hM219 fun m220 hM220 hB220 => ?_
  clear hM219 hB219
  refine bufReaches_br_fold hBlk220 rfl hB220 (hStep := rfl)
    (by conv_lhs => dsimp only [W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s6, fold_s6 hs6])
    (by conv_lhs => dsimp only [W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s6, fold_s6 hs6])
    hM220 fun m221 hM221 hB221 => ?_
  clear hM220 hB220
  refine bufReaches_br_fold hBlk221 rfl hB221 (hStep := rfl)
    (by conv_lhs => dsimp only [W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s6, fold_s6 hs6])
    (by conv_lhs => dsimp only [W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s6, fold_s6 hs6])
    hM221 fun m222 hM222 hB222 => ?_
  clear hM221 hB221
  refine bufReaches_br_fold hBlk222 rfl hB222 (hStep := rfl)
    (by conv_lhs => dsimp only [W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s6, fold_s6 hs6, fold_or_zero_w64])
    (by conv_lhs => dsimp only [W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s6, fold_s6 hs6])
    hM222 fun m223 hM223 hB223 => ?_
  exact hCont m223 hM223 hB223

private theorem inv_b223_to_b226 (ctx : InvCtx) {Stop : StepOutcome → BufMem → Prop}
    {fLo : Nat → BitVec 128} {s2 s4 s5 s6 s7 : Vec32} {m : BufMem}
    (hs7 : hwStage7 s6 = s7)
    (hB223 : ∀ i sb, (ctx.sbufs fLo (vec32GetNat s2) (invCLo219 s4 s5) (invCU223 s5 s6))[i]? = some sb → sb.base = ctx.bases i)
    (hM223 : SymBufsMatch (ctx.sbufs fLo (vec32GetNat s2) (invCLo219 s4 s5) (invCU223 s5 s6)) m)
    (hCont : ∀ m',
      SymBufsMatch (ctx.sbufs fLo (vec32GetNat s2) (invCLo219 s4 s5) (invCU226 s6 s7)) m' →
      (∀ i sb, (ctx.sbufs fLo (vec32GetNat s2) (invCLo219 s4 s5) (invCU226 s6 s7))[i]? = some sb → sb.base = ctx.bases i) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 226
        ((invSargs226 ctx s6 s7).map (SymVal.eval ctx.bases)) [] m' arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 223
      ((invSargs223 ctx s6).map (SymVal.eval ctx.bases)) [] m arm64BufRawSem := by
  refine bufReaches_br_fold hBlk223 rfl hB223 (hStep := rfl)
    (by conv_lhs => dsimp only [invSargs223, InvCtx.sbufs, invCLo219, invCU223, W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some])
    (by conv_lhs => dsimp only [InvCtx.sbufs, invCLo219, invCU223, W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s7, fold_s7 hs7])
    hM223 fun m224 hM224 hB224 => ?_
  clear hM223 hB223
  refine bufReaches_br_fold hBlk224 rfl hB224 (hStep := rfl)
    (by conv_lhs => dsimp only [W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s7, fold_s7 hs7])
    (by conv_lhs => dsimp only [W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s7, fold_s7 hs7])
    hM224 fun m225 hM225 hB225 => ?_
  clear hM224 hB224
  refine bufReaches_br_fold hBlk225 rfl hB225 (hStep := rfl)
    (by conv_lhs => dsimp only [W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s7, fold_s7 hs7])
    (by conv_lhs => dsimp only [W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s7, fold_s7 hs7])
    hM225 fun m226 hM226 hB226 => ?_
  exact hCont m226 hM226 hB226

private theorem inv_b226_to_b229 (ctx : InvCtx) {Stop : StepOutcome → BufMem → Prop}
    {loBs : List (BitVec 8)} {s2 s4 s5 s6 s7 s8 : Vec32} {m : BufMem}
    (hLo : loBs.length = 2224)
    (hs7 : hwStage7 s6 = s7) (hs8 : hwStage8Barrett s7 = s8)
    (hB226 : ∀ i sb, (ctx.sbufs (fun k => word128OfBytesLE loBs (16 * k)) (vec32GetNat s2) (invCLo219 s4 s5) (invCU226 s6 s7))[i]? = some sb → sb.base = ctx.bases i)
    (hM226 : SymBufsMatch (ctx.sbufs (fun k => word128OfBytesLE loBs (16 * k)) (vec32GetNat s2) (invCLo219 s4 s5) (invCU226 s6 s7)) m)
    (hCont : ∀ loBs' uBs' : List (BitVec 8), loBs'.length = 2224 → uBs'.length = 512 →
      (∀ k, 16 * k < 1824 → (loBs'.drop (16 * k)).take 16 = (loBs.drop (16 * k)).take 16) →
      (∀ i : Fin 32, (uBs'.drop (16 * i.val)).take 16 = Val.encodeLE .w128 (.v128 (s8.get i))) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 229
        ((invSargs229 ctx).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs' uBs') arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 226
      ((invSargs226 ctx s6 s7).map (SymVal.eval ctx.bases)) [] m arm64BufRawSem := by
  refine bufReaches_br_fold hBlk226 rfl hB226 (hStep := rfl)
    (by conv_lhs => dsimp only [invSargs226, InvCtx.sbufs, invCLo219, invCU226, W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s7, fold_s7 hs7, fold_s8 hs8])
    (by conv_lhs => dsimp only [InvCtx.sbufs, invCLo219, invCU226, W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_mont_s7, fold_s7 hs7, fold_s8 hs8])
    hM226 fun m227 hM227 hB227 => ?_
  clear hM226 hB226
  refine bufReaches_br_fold hBlk227 rfl hB227 (hStep := rfl)
    (by conv_lhs => dsimp only [W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_s8 hs8])
    (by conv_lhs => dsimp only [W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_s8 hs8])
    hM227 fun m228 hM228 hB228 => ?_
  clear hM227 hB227
  refine bufReaches_br_fold hBlk228 rfl hB228 (hStep := rfl)
    (by conv_lhs => dsimp only [W.bits, List.map, List.append, List.nil_append, List.cons_append, List.reverse, List.reverseAux, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_s8 hs8, fold_zext64_const32_16])
    (by conv_lhs => dsimp only [W.bits]; try simp only [toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, fold_const32, fold_asInt_argAt0, fold_zext64_ofNat32, fold_trunc16_ofNat64, fold_inv_consts, fold_hwBarrett8h, fold_s8 hs8])
    hM228 fun m229 hM229 hB229 => ?_
  clear hM228 hB228
  rcases inv_match_elim_vec32 ctx hLo hM229 with ⟨lo', u', rfl, hLo', hU', hLoP, hUC⟩
  refine bufReaches_eq_sargs rfl (hCont lo' u' hLo' hU' ?_ ?_)
  · intro k hk
    exact hLoP k (lookupNat_none_of_all_ge (lo := 1824) (by simp only [List.all_cons, List.all_nil]; rfl) (by omega)) (by omega)
  · intro i
    exact hUC (16 * i.val) (s8.get i) (by
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
      | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl
      | 16, _ => rfl | 17, _ => rfl | 18, _ => rfl | 19, _ => rfl | 20, _ => rfl | 21, _ => rfl | 22, _ => rfl | 23, _ => rfl
      | 24, _ => rfl | 25, _ => rfl | 26, _ => rfl | 27, _ => rfl | 28, _ => rfl | 29, _ => rfl | 30, _ => rfl | 31, _ => rfl
      | _ + 32, h => omega)

private theorem inv_b207_to_b229_core (ctx : InvCtx) {Stop : StepOutcome → BufMem → Prop}
    {loBs uBs : List (BitVec 8)} (s2 : Vec32)
    (hLo : loBs.length = 2224) (hU : uBs.length = 512)
    (hUVec : ∀ k (hk : k < 32), word128OfBytesLE uBs (16 * k) = vec32GetNat s2 k)
    (hCont : ∀ loBs' uBs' : List (BitVec 8), loBs'.length = 2224 → uBs'.length = 512 →
      (∀ k, 16 * k < 1824 → (loBs'.drop (16 * k)).take 16 = (loBs.drop (16 * k)).take 16) →
      (∀ i : Fin 32, (uBs'.drop (16 * i.val)).take 16 =
        Val.encodeLE .w128 (.v128 ((hwStage8Barrett (hwStage7 (hwStage6 (hwStage5 (hwStage4 (hwStage3 s2)))))).get i))) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 229
        ((invSargs229 ctx).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs' uBs') arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 207
      ((invSargs207 ctx).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs uBs) arm64BufRawSem := by
  let fLo := fun k => word128OfBytesLE loBs (16 * k)
  let sbufs0 := ctx.sbufs fLo (vec32GetNat s2)
  have hB0 : ∀ i sb, sbufs0[i]? = some sb → sb.base = ctx.bases i := ctx.hBases fLo (vec32GetNat s2) [] []
  have hM0 : SymBufsMatch sbufs0 (ctx.mem loBs uBs) := by
    refine symBufsMatch_cons (symBuf_init_chunk16 hLo (by decide))
      (symBufsMatch_cons (symBuf_init_vec32 hU hUVec)
      (symBufsMatch_cons ?_
      (symBufsMatch_cons (symBuf_ro16_init ctx.ro1b0Ptr cst1b0Val)
      (symBufsMatch_cons (symBuf_ro16_init ctx.ro1c0Ptr cst1c0Val) symBufsMatch_nil))))
    rw [← zetaAtom_bytes_len]; exact SymBuf.Matches.init_constBytes (by rw [zetaAtom_bytes_len]; decide)
  generalize hs3 : hwStage3 s2 = s3
  generalize hs4 : hwStage4 s3 = s4
  generalize hs5 : hwStage5 s4 = s5
  generalize hs6 : hwStage6 s5 = s6
  generalize hs7 : hwStage7 s6 = s7
  generalize hs8 : hwStage8Barrett s7 = s8
  refine inv_b207_to_b211 ctx hs3 hB0 hM0 fun m211 hM211 hB211 => ?_
  refine inv_b211_to_b215 ctx hs4 hB211 hM211 fun m215 hM215 hB215 => ?_
  refine inv_b215_to_b219 ctx hs4 hs5 hB215 hM215 fun m219 hM219 hB219 => ?_
  refine inv_b219_to_b223 ctx hs5 hs6 hB219 hM219 fun m223 hM223 hB223 => ?_
  refine inv_b223_to_b226 ctx hs7 hB223 hM223 fun m226 hM226 hB226 => ?_
  refine inv_b226_to_b229 ctx hLo hs7 hs8 hB226 hM226 fun lo' u' hLo' hU' hLoP hUOut => ?_
  exact hCont lo' u' hLo' hU' hLoP (fun i => by rw [hs3, hs4, hs5, hs6, hs7, hs8]; exact hUOut i)

private theorem inv_b203_to_b229 (ctx : InvCtx) {Stop : StepOutcome → BufMem → Prop}
    {loBs uBs : List (BitVec 8)} {dot : Poly16}
    (hDot : dot.size = 256) (hLo : loBs.length = 2224) (hU : uBs.length = 512)
    (hUDot : uBs = poly16VecBytes dot)
    (hCont : ∀ loBs' : List (BitVec 8), loBs'.length = 2224 →
      (∀ k, 16 * k < 1824 → (loBs'.drop (16 * k)).take 16 = (loBs.drop (16 * k)).take 16) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 229
        ((invSargs229 ctx).map (SymVal.eval ctx.bases)) []
        (ctx.mem loBs' (poly16VecBytes (neonInvNttMontgomery16 dot))) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 203
      ((invSargs203 ctx).map (SymVal.eval ctx.bases)) [] (ctx.mem loBs uBs) arm64BufRawSem := by
  refine inv_b203_to_b207 ctx hDot hLo hU hUDot ?_
  let s1Poly := (neonInvNttStage16 2 127 true dot).1
  let s2Poly := (neonInvNttStage16 4 63 false s1Poly).1
  have hS1Size : s1Poly.size = 256 := neonInvNttStage16_size hDot (by decide) (by decide)
  have hS2Len : (poly16VecBytes s2Poly).length = 512 := poly16VecBytes_length _
  have hUVec : ∀ k (hk : k < 32), word128OfBytesLE (poly16VecBytes s2Poly) (16 * k) =
      vec32GetNat (Vec32.ofFn (PolyVec128 s2Poly)) k := by
    intro k hk
    rw [vec32GetNat_eq_get _ ⟨k, hk⟩, Vec32.get_ofFn]
    have hSl : ((poly16VecBytes s2Poly).drop 0).take 512 = poly16VecBytes s2Poly := by
      rw [List.drop_zero, List.take_of_length_le (by omega)]
    simpa using word128_of_slice512 (by omega) hSl hk
  refine inv_b207_to_b229_core ctx (Vec32.ofFn (PolyVec128 s2Poly)) hLo hS2Len hUVec fun lo' u' hLo' hU' hLoP hUOut => ?_
  have hFull : hwInvNttTailVecs (PolyVec128 s2Poly) = PolyVec128 (neonInvNttMontgomery16 dot) :=
    hwInvNttFull_polyVec128 hDot
      (fun c hc => polyVec128_invNttStage2 hDot hc)
      (fun c hc => polyVec128_invNttStage4 hS1Size hc)
  have hUEq : u' = poly16VecBytes (neonInvNttMontgomery16 dot) := by
    have hEq := slice512_eq_poly16VecBytes (bs := u') (base := 0) (by omega) fun j hj => by
      have h1 := hUOut ⟨j, hj⟩
      have h2 : (hwStage8Barrett (hwStage7 (hwStage6 (hwStage5 (hwStage4 (hwStage3 (Vec32.ofFn (PolyVec128 s2Poly)))))))).get ⟨j, hj⟩ =
          PolyVec128 (neonInvNttMontgomery16 dot) ⟨j, hj⟩ := congrFun hFull ⟨j, hj⟩
      simpa [h2] using h1
    rw [List.drop_zero, List.take_of_length_le (by omega)] at hEq
    exact hEq
  subst hUEq
  exact hCont lo' hLo' hLoP



/-! ## 6. Post-InvNTT (`b229..b230`), 3-Row Lift (`b194..b230 -> b231`), & Entry (`b192..b193`) -/

private abbrev blk192 : V4Block := mlkemV5Encaps1_l1.blocks[192]!
private abbrev blk193 : V4Block := mlkemV5Encaps1_l1.blocks[193]!
private abbrev blk229 : V4Block := mlkemV5Encaps1_l1.blocks[229]!
private abbrev blk230 : V4Block := mlkemV5Encaps1_l1.blocks[230]!
private theorem hBlk192 : mlkemV5Encaps1_l1.blocks[192]? = some blk192 := rfl
private theorem hBlk193 : mlkemV5Encaps1_l1.blocks[193]? = some blk193 := rfl
private theorem hBlk229 : mlkemV5Encaps1_l1.blocks[229]? = some blk229 := rfl
private theorem hBlk230 : mlkemV5Encaps1_l1.blocks[230]? = some blk230 := rfl

private theorem blk192_term : blk192.term = .br 193 [95, 91, 89, 88, 98] := rfl
private theorem blk193_term : blk193.term = .br 194
    [11, 9, 4, 2, 0, 52, 28, 20, 23, 35, 51, 8, 7, 30, 26, 24, 32, 21, 18, 14, 16] := rfl
private theorem blk229_take9 : blk229.ops.take 9 =
    [.pure (.bin .add .w64) [20, 4], .isaRaw 5153 [22], .isaRaw 5153 [24],
     .pure (.const .w64 18446744073709551600#64) [], .pure (.bin .add .w64) [3, 0], .load .w128 0,
     .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0] := rfl
private theorem blk229_mid30_37 : (blk229.ops.drop 30).take 8 =
    [.pure (.const .w64 18446744073709551600#64) [], .pure (.bin .add .w64) [40, 0], .load .w128 0,
     .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [2, 0], .load .w128 0,
     .pure (.const .w64 32#64) [], .pure (.bin .add .w64) [46, 0]] := rfl
private theorem blk229_drop48 : blk229.ops.drop 48 =
    [.pure (.const .w64 18446744073709551600#64) [], .pure (.bin .add .w64) [48, 0], .store .w128 0 3,
     .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [1, 0], .store .w128 0 4,
     .pure .boolNot [38]] := rfl
private theorem blk229_term : blk229.term = .condBr 0 229
    [78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 15, 61, 60, 59, 58, 35, 56, 55, 54, 42]
    230 [78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 65, 64, 61, 60, 59, 58, 56, 55, 54] := rfl
private theorem blk230_term : blk230.term = .condBr 0 194
    [37, 36, 35, 34, 33, 32, 13, 30, 29, 28, 27, 26, 25, 11, 1, 3, 21, 20, 19, 18, 17] 231 [] := rfl

private def hwMontMul1441 (v : BitVec 128) : BitVec 128 :=
  simdSub8h
    (simdSshr8h (simdSqdmulh8h v (dup8x16 1441#16)) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 55457#16)) (dup8x16 3329#16)) 1)

private theorem hwMontMul1441_eq (v : BitVec 128) : hwMontMul1441 v = simdMontMul8h v (dup8x16 1441#16) := by
  apply ext_lane16; intro i
  simp only [hwMontMul1441, lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h,
    lane16_simdMul8h, lane16_dup8x16, lane16_simdMontMul8h,
    CryptoGames.MLKEM.neonMontgomeryMul16, CryptoGames.MLKEM.neonMontgomeryReduce16]
  rw [BitVec.mul_assoc, show (1441#16 : BitVec 16) * 62209#16 = 55457#16 by decide]

private theorem symEnvGet_drop {e : List SymVal} {n k : Nat} (h : n ≤ k) :
    symEnvGet e k = symEnvGet (e.drop n) (k - n) := by
  simp only [symEnvGet, List.getD, List.getElem?_drop, show n + (k - n) = k by omega]

private structure PostCtx where
  symAddr : SymId → BitVec 64
  ab : AllocaId → BitVec 64
  tls : BitVec 64
  ro1b0Page : BitVec 64
  ro1c0Page : BitVec 64
  zetasPtr : BitVec 64
  rowIdx : Nat
  aRowBase : BitVec 64
  rHatBase : BitVec 64
  uPtr16 : BitVec 64
  e1RowPtr : BitVec 64

private def postSymMap : SymId → Option SymVal := fun _ => none
private def postAllocaMap : AllocaId → Option SymVal := fun _ => none

private def PostCtx.bases (ctx : PostCtx) : Nat → BitVec 64
  | 0 => ctx.ab 0 + 2224#64
  | 1 => ctx.e1RowPtr
  | _ => 0#64

private def PostCtx.sbufs (ctx : PostCtx) (fU fE1 : Nat → BitVec 128)
    (cU : List (Nat × BitVec 128) := []) : List SymBuf :=
  [ { base := ctx.ab 0 + 2224#64, len := 1536, dq := .full, chunk16 := some fU, cache16 := cU },
    { base := ctx.e1RowPtr, len := 512, dq := .full, chunk16 := some fE1 } ]

private def PostCtx.mem (ctx : PostCtx) (uBs e1Bs : List (BitVec 8)) : BufMem :=
  [.init (ctx.ab 0 + 2224#64) .full uBs, .init ctx.e1RowPtr .full e1Bs]

private theorem PostCtx.hBases (ctx : PostCtx) (fU fE1 : Nat → BitVec 128)
    (cU : List (Nat × BitVec 128)) :
    ∀ i sb, (ctx.sbufs fU fE1 cU)[i]? = some sb → sb.base = ctx.bases i := by
  intro i sb h; rcases i with _ | _ | i <;> simp [PostCtx.sbufs] at h <;> subst h <;> rfl

private theorem PostCtx.hSym (ctx : PostCtx) :
    ∀ s sv, postSymMap s = some sv → sv.eval ctx.bases = .int .w64 (ctx.symAddr s) := by
  intro s sv h; cases h

private theorem PostCtx.hAlloca (ctx : PostCtx) :
    ∀ slot sv, postAllocaMap slot = some sv → sv.eval ctx.bases = .int .w64 (ctx.ab slot) := by
  intro slot sv h; cases h

private theorem post_match_init (ctx : PostCtx) {uBs e1Bs : List (BitVec 8)}
    (hU : uBs.length = 1536) (hE1 : e1Bs.length = 512) :
    SymBufsMatch (ctx.sbufs (fun k => word128OfBytesLE uBs (16 * k))
      (fun k => word128OfBytesLE e1Bs (16 * k))) (ctx.mem uBs e1Bs) :=
  symBufsMatch_cons (symBuf_init_chunk16 hU (by decide))
    (symBufsMatch_cons (symBuf_init_chunk16 hE1 (by decide)) symBufsMatch_nil)

private theorem post_match_elim (ctx : PostCtx) {uBs e1Bs : List (BitVec 8)}
    {cU : List (Nat × BitVec 128)} {m' : BufMem}
    (hU : uBs.length = 1536) (hE1 : e1Bs.length = 512)
    (hM : SymBufsMatch (ctx.sbufs (fun k => word128OfBytesLE uBs (16 * k))
      (fun k => word128OfBytesLE e1Bs (16 * k)) cU) m') :
    ∃ uBs' : List (BitVec 8), m' = ctx.mem uBs' e1Bs ∧ uBs'.length = 1536 ∧
      (∀ off v, lookupNat cU off = some v → (uBs'.drop off).take 16 = Val.encodeLE .w128 (.v128 v)) ∧
      (∀ k, lookupNat cU (16 * k) = none → 16 * k + 16 ≤ 1536 →
        (uBs'.drop (16 * k)).take 16 = (uBs.drop (16 * k)).take 16) := by
  rcases symBufsMatch_cons_elim hM with ⟨b0, r0, rfl, h0, hM1⟩
  rcases symBufsMatch_cons_elim hM1 with ⟨b1, r1, rfl, h1, hM2⟩
  cases symBufsMatch_nil_elim hM2
  rcases h0 with ⟨u', rfl, hU', _, _, hUC, _, hUCh⟩
  rcases h1 with ⟨e', rfl, hE', _, _, _, _, hECh⟩
  dsimp only at hU' hE' hUC hUCh hECh
  have heEq : e' = e1Bs := list_eq_of_chunks16 (n := 32) hE' hE1 fun k hk => by
    rw [hECh _ k rfl rfl (by omega), chunk16_eq_encodeLE e1Bs (16 * k) (by omega)]
  subst heEq
  exact ⟨u', rfl, hU', fun off v h => (hUC off v h).2.2,
    fun k hN hL => by rw [hUCh _ k rfl hN hL, chunk16_eq_encodeLE uBs (16 * k) (by omega)]⟩

private def postSargs229 (ctx : PostCtx) (c : Nat) : List SymVal :=
  [.val (.int .w64 ctx.ro1b0Page), .val (.int .w64 20159#64), .val (.int .w64 ctx.ro1c0Page),
   .val (.int .w64 1441#64), .val (.int .w64 55457#64), .ptr 0 0, .val (.int .w64 ctx.aRowBase),
   .val (.int .w64 (ctx.zetasPtr + 134#64)), .val (.v128 0#128),
   .val (.int .w64 (BitVec.ofNat 64 (1536 * (ctx.rowIdx + 1)))), .val (.int .w64 ctx.zetasPtr),
   .val (.v128 (dup8x16 1024#16)), .val (.v128 (dup8x16 20159#16)), .val (.v128 (dup8x16 0xf2ff#16)),
   .val (.int .w64 ctx.uPtr16), .val (.v128 (dup8x16 3329#16)), .ptr 1 (16 + 32 * c),
   .val (.int .w64 (ctx.e1RowPtr + 16#64)), .val (.int .w64 (BitVec.ofNat 64 (512 * ctx.rowIdx + 16))),
   .val (.int .w64 (BitVec.ofNat 64 (ctx.rowIdx + 1))), .val (.int .w64 ctx.rHatBase),
   .val (.int .w64 (BitVec.ofNat 64 (512 * ctx.rowIdx + 16 + 32 * c))), .val (.int .w64 62209#64),
   .val (.int .w64 (ctx.ab 0 + 4304#64)), .val (.int .w64 3329#64), .val (.int .w64 (BitVec.ofNat 64 (16 - c)))]

private def postSargs230 (ctx : PostCtx) : List SymVal :=
  [.val (.int .w64 ctx.ro1b0Page), .val (.int .w64 20159#64), .val (.int .w64 ctx.ro1c0Page),
   .val (.int .w64 1441#64), .val (.int .w64 55457#64), .ptr 0 0, .val (.int .w64 ctx.aRowBase),
   .val (.int .w64 (ctx.zetasPtr + 134#64)), .val (.v128 0#128),
   .val (.int .w64 (BitVec.ofNat 64 (1536 * (ctx.rowIdx + 1)))), .val (.int .w64 ctx.zetasPtr),
   .val (.v128 (dup8x16 1024#16)), .val (.v128 (dup8x16 0xf2ff#16)), .val (.int .w64 ctx.uPtr16),
   .val (.int .w64 (ctx.e1RowPtr + 16#64)), .val (.int .w64 (BitVec.ofNat 64 (512 * ctx.rowIdx + 16))),
   .val (.int .w64 (BitVec.ofNat 64 (ctx.rowIdx + 1))), .val (.int .w64 ctx.rHatBase),
   .val (.int .w64 62209#64), .val (.int .w64 (ctx.ab 0 + 4304#64)), .val (.int .w64 3329#64)]

private theorem b229_ops9_29 (uHi uLo : BitVec 128) (rem uCurOff : BitVec 64) (sbufs : List SymBuf)
    (x1 x2 x4 x5 x8 x10 x11 x12 x14 x15 x16 x17 x18 : SymVal) (tail : List SymVal) :
    let eIn :=
      .val (.v128 uHi) :: x1 :: x2 :: .val (.v128 uLo) :: x4 :: x5 ::
      .val (.v128 (dup8x16 1441#16)) :: .val (.v128 (dup8x16 55457#16)) :: x8 ::
      .val (.int .w64 rem) :: x10 :: x11 :: x12 :: .val (.int .w64 uCurOff) ::
      x14 :: x15 :: x16 :: x17 :: x18 :: .val (.v128 (dup8x16 3329#16)) :: tail
    ∃ eOut,
      stepMlKemOpsFast postSymMap postAllocaMap ((blk229.ops.drop 9).take 21) eIn sbufs = some (eOut, sbufs) ∧
      symEnvGet eOut 0 = .val (.v128 (hwMontMul1441 uHi)) ∧
      symEnvGet eOut 1 = .val (.v128 (hwMontMul1441 uLo)) ∧
      symEnvGet eOut 12 = .val (.int .w64 (uCurOff + 32#64)) ∧
      symEnvGet eOut 16 = .val (.bool (rem - 1#64 == 0#64)) ∧
      symEnvGet eOut 19 = .val (.int .w64 (rem - 1#64)) ∧
      eOut.drop 21 = eIn :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem list_len_38 {α : Type} (l : List α) (h : l.length = 38) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
      a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37,
      l = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
           a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37] := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6,
    _ | ⟨a7, _ | ⟨a8, _ | ⟨a9, _ | ⟨a10, _ | ⟨a11, _ | ⟨a12, _ | ⟨a13, _ | ⟨a14, _ | ⟨a15, _ | ⟨a16, _ | ⟨a17, _ | ⟨a18,
    _ | ⟨a19, _ | ⟨a20, _ | ⟨a21, _ | ⟨a22, _ | ⟨a23, _ | ⟨a24, _ | ⟨a25, _ | ⟨a26, _ | ⟨a27,
    _ | ⟨a28, _ | ⟨a29, _ | ⟨a30, _ | ⟨a31, _ | ⟨a32, _ | ⟨a33, _ | ⟨a34, _ | ⟨a35, _ | ⟨a36, _ | ⟨a37, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
         a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, rfl⟩

private theorem b229_ops38_47 (eHi eLo mHi mLo : BitVec 128) (sbufs : List SymBuf)
    (x0 x1 x3 x4 x6 x7 : SymVal) (mid38 : List SymVal) (hMidLen : mid38.length = 38)
    (x49 : SymVal) (tail : List SymVal) :
    let eIn :=
      x0 :: x1 :: .val (.v128 eHi) :: x3 :: x4 :: .val (.v128 eLo) :: x6 :: x7 ::
      .val (.v128 mHi) :: .val (.v128 mLo) :: (mid38 ++
        [.val (.v128 (dup8x16 3329#16)), x49, .val (.v128 (dup8x16 0xf2ff#16)),
         .val (.v128 (dup8x16 20159#16)), .val (.v128 (dup8x16 1024#16))] ++ tail)
    ∃ eOut,
      stepMlKemOpsFast postSymMap postAllocaMap ((blk229.ops.drop 38).take 10) eIn sbufs = some (eOut, sbufs) ∧
      symEnvGet eOut 0 = .val (.v128 (hwBarrett8h (simdAdd8h eHi mHi))) ∧
      symEnvGet eOut 1 = .val (.v128 (hwBarrett8h (simdAdd8h eLo mLo))) ∧
      eOut.drop 10 = eIn := by
  rcases list_len_38 mid38 hMidLen with
    ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
     a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, rfl⟩
  exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem b229_ops48_54 (ctx : PostCtx) (c : Nat) (fU fE1 : Nat → BitVec 128)
    (v0 v1 : BitVec 128) (e48 : List SymVal)
    (hRow : ctx.rowIdx < 3) (hC : c < 16)
    (hV0 : symEnvGet e48 47 = .ptr 0 (512 * ctx.rowIdx + 16 + 32 * c))
    (hOut1 : symEnvGet e48 0 = .val (.v128 v1))
    (hOut0 : symEnvGet e48 1 = .val (.v128 v0))
    (hEq48 : symEnvGet e48 34 = .val (.bool (BitVec.ofNat 64 (16 - c) - 1#64 == 0#64))) :
    stepMlKemOpsFast postSymMap postAllocaMap (blk229.ops.drop 48) e48 (ctx.sbufs fU fE1) =
      some (.val (.bool (!(BitVec.ofNat 64 (16 - c) - 1#64 == 0#64))) ::
            .ptr 0 (512 * ctx.rowIdx + 32 * c + 16) :: .val (.int .w64 16#64) ::
            .ptr 0 (512 * ctx.rowIdx + 32 * c) :: .val (.int .w64 18446744073709551600#64) :: e48,
            ctx.sbufs fU fE1 [(512 * ctx.rowIdx + 32 * c + 16, v1), (512 * ctx.rowIdx + 32 * c, v0)]) := by
  let sbufs0 := ctx.sbufs fU fE1
  let sbufs1 := ctx.sbufs fU fE1 [(512 * ctx.rowIdx + 32 * c, v0)]
  let sbufs2 := ctx.sbufs fU fE1 [(512 * ctx.rowIdx + 32 * c + 16, v1), (512 * ctx.rowIdx + 32 * c, v0)]
  have hst0 := stepOp_store128 (symMap := postSymMap) (allocaMap := postAllocaMap)
    (senv := .ptr 0 (512 * ctx.rowIdx + 32 * c) :: .val (.int .w64 18446744073709551600#64) :: e48) (sbufs := sbufs0)
    (av := 0) (vv := 3) (idx := 0) (off := 512 * ctx.rowIdx + 32 * c) (v := v0)
    rfl (by simp only [symEnvGet_cons_succ]; exact hOut0) rfl rfl (by dsimp only; omega) (by omega) rfl
  have hst1 := stepOp_store128 (symMap := postSymMap) (allocaMap := postAllocaMap)
    (senv := .ptr 0 (512 * ctx.rowIdx + 32 * c + 16) :: .val (.int .w64 16#64) ::
      .ptr 0 (512 * ctx.rowIdx + 32 * c) :: .val (.int .w64 18446744073709551600#64) :: e48)
    (sbufs := sbufs1) (av := 0) (vv := 4) (idx := 0) (off := 512 * ctx.rowIdx + 32 * c + 16) (v := v1)
    rfl (by simp only [symEnvGet_cons_succ]; exact hOut1) rfl rfl (by dsimp only; omega) (by omega) rfl
  have hne : Nat.beq (512 * ctx.rowIdx + 32 * c) (512 * ctx.rowIdx + 32 * c + 16) = false :=
    Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega
  have hflt : [(512 * ctx.rowIdx + 32 * c, v0)].filter (fun p => !Nat.beq p.1 (512 * ctx.rowIdx + 32 * c + 16)) =
      [(512 * ctx.rowIdx + 32 * c, v0)] := by simp [hne]
  rw [hflt] at hst1
  have hsb1 : sbufs0.set 0 { base := ctx.ab 0 + 2224#64, len := 1536, dq := .full, chunk16 := some fU, cache16 := [(512 * ctx.rowIdx + 32 * c, v0)], cache8 := [] } = sbufs1 := rfl
  have hsb2 : sbufs1.set 0 { base := ctx.ab 0 + 2224#64, len := 1536, dq := .full, chunk16 := some fU, cache16 := [(512 * ctx.rowIdx + 32 * c + 16, v1), (512 * ctx.rowIdx + 32 * c, v0)], cache8 := [] } = sbufs2 := rfl
  dsimp only [List.filter] at hst0 hst1; rw [hsb1] at hst0; rw [hsb2] at hst1
  rw [blk229_drop48]
  refine stepMlKemOps_cons rfl
    (stepMlKemOps_cons (stepOp_addPtr_sub' (pv := 48) (kv := 0) (idx := 0) (off := 512 * ctx.rowIdx + 16 + 32 * c) (d := 16) (off' := 512 * ctx.rowIdx + 32 * c) (k := 18446744073709551600#64)
      (by rw [symEnvGet_cons_succ]; exact hV0) rfl (by decide) (by decide) (by omega) (by omega))
    (stepMlKemOps_cons hst0
    (stepMlKemOps_cons rfl
    (stepMlKemOps_cons (stepOp_addPtr_pos' (pv := 1) (kv := 0) (idx := 0) (off := 512 * ctx.rowIdx + 32 * c) (off' := 512 * ctx.rowIdx + 32 * c + 16) (k := 16#64)
      rfl rfl (by decide) rfl)
    (stepMlKemOps_cons hst1 ?_)))))
  rw [stepMlKemOpsFast_eq]
  simp only [stepMlKemOps, stepMlKemOp, List.map_cons, List.map_nil, symEnvGet_cons_succ, hEq48, stepMlKemPure,
    MlKemV5BufSim.extractVals, evalCorePureOp, Option.map_some, Option.bind_some]; rfl

private theorem stepMlKemOpsFast_split5 {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops ops1 ops2 ops3 ops4 ops5 : List Op} {senv senv1 senv2 senv3 senv4 senv5 : List SymVal}
    {sbufs sbufs1 sbufs2 sbufs3 sbufs4 sbufs5 : List SymBuf}
    (hSp : ops = ops1 ++ (ops2 ++ (ops3 ++ (ops4 ++ ops5))))
    (h1 : stepMlKemOpsFast symMap allocaMap ops1 senv sbufs = some (senv1, sbufs1))
    (h2 : stepMlKemOpsFast symMap allocaMap ops2 senv1 sbufs1 = some (senv2, sbufs2))
    (h3 : stepMlKemOpsFast symMap allocaMap ops3 senv2 sbufs2 = some (senv3, sbufs3))
    (h4 : stepMlKemOpsFast symMap allocaMap ops4 senv3 sbufs3 = some (senv4, sbufs4))
    (h5 : stepMlKemOpsFast symMap allocaMap ops5 senv4 sbufs4 = some (senv5, sbufs5)) :
    stepMlKemOpsFast symMap allocaMap ops senv sbufs = some (senv5, sbufs5) := by
  rw [hSp, stepMlKemOpsFast_append, h1, Option.bind_some]; dsimp only
  rw [stepMlKemOpsFast_append, h2, Option.bind_some]; dsimp only
  rw [stepMlKemOpsFast_append, h3, Option.bind_some]; dsimp only
  rw [stepMlKemOpsFast_append, h4, Option.bind_some]; exact h5

private theorem post_b229_iter (ctx : PostCtx) {Stop : StepOutcome → BufMem → Prop}
    {uBs e1Bs : List (BitVec 8)} {dot e1Poly : Poly16} {c : Nat}
    (hRow : ctx.rowIdx < 3) (hDot : dot.size = 256) (hC : c < 16)
    (hU : uBs.length = 1536) (hE1 : e1Bs.length = 512)
    (hULo : word128OfBytesLE uBs (512 * ctx.rowIdx + 32 * c) = PolyVec128 (neonInvNttMontgomery16 dot) ⟨2 * c, by omega⟩)
    (hUHi : word128OfBytesLE uBs (512 * ctx.rowIdx + 32 * c + 16) = PolyVec128 (neonInvNttMontgomery16 dot) ⟨2 * c + 1, by omega⟩)
    (hELo : word128OfBytesLE e1Bs (32 * c) = PolyVec128 e1Poly ⟨2 * c, by omega⟩)
    (hEHi : word128OfBytesLE e1Bs (32 * c + 16) = PolyVec128 e1Poly ⟨2 * c + 1, by omega⟩)
    (hCont : ∀ uBs' : List (BitVec 8), uBs'.length = 1536 →
      (uBs'.drop (512 * ctx.rowIdx + 32 * c)).take 16 =
        Val.encodeLE .w128 (.v128 (PolyVec128 (invNttNormOut16 dot e1Poly) ⟨2 * c, by omega⟩)) →
      (uBs'.drop (512 * ctx.rowIdx + 32 * c + 16)).take 16 =
        Val.encodeLE .w128 (.v128 (PolyVec128 (invNttNormOut16 dot e1Poly) ⟨2 * c + 1, by omega⟩)) →
      (∀ k, 16 * k + 16 ≤ 1536 → 16 * k ≠ 512 * ctx.rowIdx + 32 * c →
        16 * k ≠ 512 * ctx.rowIdx + 32 * c + 16 →
        (uBs'.drop (16 * k)).take 16 = (uBs.drop (16 * k)).take 16) →
      if decide (c + 1 < 16) then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 229
          ((postSargs229 ctx (c + 1)).map (SymVal.eval ctx.bases)) [] (ctx.mem uBs' e1Bs) arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 230
          ((postSargs230 ctx).map (SymVal.eval ctx.bases)) [] (ctx.mem uBs' e1Bs) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 229
      ((postSargs229 ctx c).map (SymVal.eval ctx.bases)) [] (ctx.mem uBs e1Bs) arm64BufRawSem := by
  let fU := fun k => word128OfBytesLE uBs (16 * k)
  let fE1 := fun k => word128OfBytesLE e1Bs (16 * k)
  let sbufs0 := ctx.sbufs fU fE1
  have hB0 := ctx.hBases fU fE1 []
  let uLo := fU (32 * ctx.rowIdx + 2 * c); let uHi := fU (32 * ctx.rowIdx + 2 * c + 1)
  let eLo := fE1 (2 * c); let eHi := fE1 (2 * c + 1)
  let uOffN := 512 * ctx.rowIdx + 16 + 32 * c
  have huOffToNat : (BitVec.ofNat 64 uOffN).toNat = uOffN := by rw [BitVec.toNat_ofNat]; omega
  let e9 : List SymVal :=
    [.val (.v128 uHi), .ptr 0 (512 * ctx.rowIdx + 32 * c + 16), .val (.int .w64 16#64),
     .val (.v128 uLo), .ptr 0 (512 * ctx.rowIdx + 32 * c), .val (.int .w64 18446744073709551600#64),
     .val (.v128 (dup8x16 1441#16)), .val (.v128 (dup8x16 55457#16)), .ptr 0 uOffN] ++ (postSargs229 ctx c).reverse
  have hPre : stepMlKemOpsFast postSymMap postAllocaMap (blk229.ops.take 9) (postSargs229 ctx c).reverse sbufs0 = some (e9, sbufs0) := by
    have hD1 : MlKemV5BufSim.evalMlKemRaw 5153 [.int .w64 55457#64] = some [.v128 (dup8x16 55457#16)] :=
      congrArg (fun x => some [Val.v128 (dup8x16 x)]) (by decide : (55457#64).truncate 16 = 55457#16)
    have hD2 : MlKemV5BufSim.evalMlKemRaw 5153 [.int .w64 1441#64] = some [.v128 (dup8x16 1441#16)] :=
      congrArg (fun x => some [Val.v128 (dup8x16 x)]) (by decide : (1441#64).truncate 16 = 1441#16)
    have hOp1 : stepMlKemOp postSymMap postAllocaMap (.isaRaw 5153 [22])
        (.ptr 0 uOffN :: (postSargs229 ctx c).reverse) sbufs0 =
        some (.val (.v128 (dup8x16 55457#16)) :: .ptr 0 uOffN :: (postSargs229 ctx c).reverse, sbufs0) := by
      have hG : symEnvGet (.ptr 0 uOffN :: (postSargs229 ctx c).reverse) 22 = .val (.int .w64 55457#64) := rfl
      simp only [stepMlKemOp, List.map_cons, List.map_nil, hG, MlKemV5BufSim.extractVals, Option.bind_some,
        hD1, Option.map_some, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    have hOp2 : stepMlKemOp postSymMap postAllocaMap (.isaRaw 5153 [24])
        (.val (.v128 (dup8x16 55457#16)) :: .ptr 0 uOffN :: (postSargs229 ctx c).reverse) sbufs0 =
        some (.val (.v128 (dup8x16 1441#16)) :: .val (.v128 (dup8x16 55457#16)) :: .ptr 0 uOffN :: (postSargs229 ctx c).reverse, sbufs0) := by
      have hG : symEnvGet (.val (.v128 (dup8x16 55457#16)) :: .ptr 0 uOffN :: (postSargs229 ctx c).reverse) 24 = .val (.int .w64 1441#64) := rfl
      simp only [stepMlKemOp, List.map_cons, List.map_nil, hG, MlKemV5BufSim.extractVals, Option.bind_some,
        hD2, Option.map_some, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    rw [blk229_take9]
    refine stepMlKemOps_cons (stepOp_addPtr_pos' (pv := 20) (kv := 4) (idx := 0) (off := 0) (off' := uOffN) (k := BitVec.ofNat 64 uOffN) rfl rfl (by omega) (by omega))
      (stepMlKemOps_cons hOp1
      (stepMlKemOps_cons hOp2
      (stepMlKemOps_cons rfl
      (stepMlKemOps_cons (stepOp_addPtr_sub' (pv := 3) (kv := 0) (idx := 0) (off := uOffN) (d := 16) (off' := 512 * ctx.rowIdx + 32 * c) (k := 18446744073709551600#64) rfl rfl (by decide) (by decide) (by omega) (by omega))
      (stepMlKemOps_cons (stepOp_load128' (av := 0) (idx := 0) (off := 512 * ctx.rowIdx + 32 * c) (j := 32 * ctx.rowIdx + 2 * c) (f := fU) rfl rfl (by change _ ≤ 1536; omega) (by omega) rfl rfl (by omega))
      (stepMlKemOps_cons rfl
      (stepMlKemOps_cons (stepOp_addPtr_pos' (pv := 2) (kv := 0) (idx := 0) (off := 512 * ctx.rowIdx + 32 * c) (off' := 512 * ctx.rowIdx + 32 * c + 16) (k := 16#64) rfl rfl (by decide) rfl)
      (stepMlKemOps_cons (stepOp_load128' (av := 0) (idx := 0) (off := 512 * ctx.rowIdx + 32 * c + 16) (j := 32 * ctx.rowIdx + 2 * c + 1) (f := fU) rfl rfl (by change _ ≤ 1536; omega) (by omega) rfl rfl (by omega))
        (by dsimp only [stepMlKemOpsFast, e9, uLo, uHi, evalCorePureOp, List.cons_append, List.nil_append])))))))))
  let mLo := hwMontMul1441 uLo; let mHi := hwMontMul1441 uHi
  rcases b229_ops9_29 uHi uLo (BitVec.ofNat 64 (16 - c)) (BitVec.ofNat 64 uOffN) sbufs0
      (.ptr 0 (512 * ctx.rowIdx + 32 * c + 16)) (.val (.int .w64 16#64))
      (.ptr 0 (512 * ctx.rowIdx + 32 * c)) (.val (.int .w64 18446744073709551600#64))
      (.ptr 0 uOffN) (.val (.int .w64 3329#64)) (.val (.int .w64 (ctx.ab 0 + 4304#64)))
      (.val (.int .w64 62209#64)) (.val (.int .w64 ctx.rHatBase))
      (.val (.int .w64 (BitVec.ofNat 64 (ctx.rowIdx + 1))))
      (.val (.int .w64 (BitVec.ofNat 64 (512 * ctx.rowIdx + 16))))
      (.val (.int .w64 (ctx.e1RowPtr + 16#64))) (.ptr 1 (16 + 32 * c))
      ([.val (.int .w64 ctx.uPtr16), .val (.v128 (dup8x16 0xf2ff#16)),
        .val (.v128 (dup8x16 20159#16)), .val (.v128 (dup8x16 1024#16)),
        .val (.int .w64 ctx.zetasPtr), .val (.int .w64 (BitVec.ofNat 64 (1536 * (ctx.rowIdx + 1)))),
        .val (.v128 0#128), .val (.int .w64 (ctx.zetasPtr + 134#64)), .val (.int .w64 ctx.aRowBase),
        .ptr 0 0, .val (.int .w64 55457#64), .val (.int .w64 1441#64),
        .val (.int .w64 ctx.ro1c0Page), .val (.int .w64 20159#64), .val (.int .w64 ctx.ro1b0Page)])
    with ⟨e30, he30, hMHi, hMLo, hUOffN, hEqZ, hRemN, hDrop30⟩
  have hE9Eq : e9 =
      (.val (.v128 uHi) :: .ptr 0 (512 * ctx.rowIdx + 32 * c + 16) :: .val (.int .w64 16#64) ::
       .val (.v128 uLo) :: .ptr 0 (512 * ctx.rowIdx + 32 * c) :: .val (.int .w64 18446744073709551600#64) ::
       .val (.v128 (dup8x16 1441#16)) :: .val (.v128 (dup8x16 55457#16)) :: .ptr 0 uOffN ::
       .val (.int .w64 (BitVec.ofNat 64 (16 - c))) :: .val (.int .w64 3329#64) ::
       .val (.int .w64 (ctx.ab 0 + 4304#64)) :: .val (.int .w64 62209#64) ::
       .val (.int .w64 (BitVec.ofNat 64 uOffN)) :: .val (.int .w64 ctx.rHatBase) ::
       .val (.int .w64 (BitVec.ofNat 64 (ctx.rowIdx + 1))) ::
       .val (.int .w64 (BitVec.ofNat 64 (512 * ctx.rowIdx + 16))) ::
       .val (.int .w64 (ctx.e1RowPtr + 16#64)) :: .ptr 1 (16 + 32 * c) ::
       .val (.v128 (dup8x16 3329#16)) ::
       [.val (.int .w64 ctx.uPtr16), .val (.v128 (dup8x16 0xf2ff#16)),
        .val (.v128 (dup8x16 20159#16)), .val (.v128 (dup8x16 1024#16)),
        .val (.int .w64 ctx.zetasPtr), .val (.int .w64 (BitVec.ofNat 64 (1536 * (ctx.rowIdx + 1)))),
        .val (.v128 0#128), .val (.int .w64 (ctx.zetasPtr + 134#64)), .val (.int .w64 ctx.aRowBase),
        .ptr 0 0, .val (.int .w64 55457#64), .val (.int .w64 1441#64),
        .val (.int .w64 ctx.ro1c0Page), .val (.int .w64 20159#64), .val (.int .w64 ctx.ro1b0Page)]) := rfl
  have hDrop30' : e30.drop 21 = e9 := hDrop30.trans hE9Eq.symm
  have hE1Cur : symEnvGet e30 39 = .ptr 1 (16 + 32 * c) := by
    rw [symEnvGet_drop (by decide : 21 ≤ 39), hDrop30']; rfl
  let e38 : List SymVal :=
    .ptr 1 (16 + 32 * c + 32) :: .val (.int .w64 32#64) :: .val (.v128 eHi) ::
    .ptr 1 (32 * c + 16) :: .val (.int .w64 16#64) :: .val (.v128 eLo) ::
    .ptr 1 (32 * c) :: .val (.int .w64 18446744073709551600#64) :: e30
  have hMid30 : stepMlKemOpsFast postSymMap postAllocaMap ((blk229.ops.drop 30).take 8) e30 sbufs0 = some (e38, sbufs0) := by
    rw [blk229_mid30_37]
    refine stepMlKemOps_cons rfl
      (stepMlKemOps_cons (stepOp_addPtr_sub' (pv := 40) (kv := 0) (idx := 1) (off := 16 + 32 * c) (d := 16) (off' := 32 * c) (k := 18446744073709551600#64)
        (by rw [symEnvGet_cons_succ]; exact hE1Cur) rfl (by decide) (by decide) (by omega) (by omega))
      (stepMlKemOps_cons (stepOp_load128' (av := 0) (idx := 1) (off := 32 * c) (j := 2 * c) (f := fE1) rfl rfl (by change _ ≤ 512; omega) (by omega) rfl rfl (by omega))
      (stepMlKemOps_cons rfl
      (stepMlKemOps_cons (stepOp_addPtr_pos' (pv := 2) (kv := 0) (idx := 1) (off := 32 * c) (off' := 32 * c + 16) (k := 16#64) rfl rfl (by decide) rfl)
      (stepMlKemOps_cons (stepOp_load128' (av := 0) (idx := 1) (off := 32 * c + 16) (j := 2 * c + 1) (f := fE1) rfl rfl (by change _ ≤ 512; omega) (by omega) rfl rfl (by omega))
      (stepMlKemOps_cons rfl
      (stepMlKemOps_cons (stepOp_addPtr_pos' (pv := 46) (kv := 0) (idx := 1) (off := 16 + 32 * c) (off' := 16 + 32 * c + 32) (k := 32#64)
        (by simp only [symEnvGet_cons_succ]; exact hE1Cur) rfl (by decide) rfl)
        (by dsimp only [stepMlKemOpsFast, e38, eLo, eHi, evalCorePureOp]))))))))
  have hE30Split : ∃ mid38 : List SymVal, mid38.length = 38 ∧
      e30 = .val (.v128 mHi) :: .val (.v128 mLo) :: (mid38 ++
        [.val (.v128 (dup8x16 3329#16)), .val (.int .w64 ctx.uPtr16), .val (.v128 (dup8x16 0xf2ff#16)),
         .val (.v128 (dup8x16 20159#16)), .val (.v128 (dup8x16 1024#16))] ++
        [.val (.int .w64 ctx.zetasPtr), .val (.int .w64 (BitVec.ofNat 64 (1536 * (ctx.rowIdx + 1)))),
         .val (.v128 0#128), .val (.int .w64 (ctx.zetasPtr + 134#64)), .val (.int .w64 ctx.aRowBase),
         .ptr 0 0, .val (.int .w64 55457#64), .val (.int .w64 1441#64),
         .val (.int .w64 ctx.ro1c0Page), .val (.int .w64 20159#64), .val (.int .w64 ctx.ro1b0Page)]) := by
    have hE9Len : e9.length = 35 := by rw [hE9Eq]; rfl
    refine ⟨(e30.drop 2).take 38, ?_, ?_⟩
    · have hLen : e30.length = 56 := by
        have h1 := congrArg List.length hDrop30'; simp only [List.length_drop, hE9Len] at h1
        have h2 : 21 ≤ e30.length := by
          by_contra hlt; have hNil : e30.drop 21 = [] := List.drop_eq_nil_of_le (by omega)
          have hL := congrArg List.length (hDrop30'.symm.trans hNil)
          rw [hE9Len] at hL; simp at hL
        omega
      rw [List.length_take, List.length_drop, hLen]; decide
    · have h0 : e30 = symEnvGet e30 0 :: symEnvGet e30 1 :: e30.drop 2 := by
        cases e30 with
        | nil => have hL := congrArg List.length hDrop30'; rw [hE9Len] at hL; simp at hL
        | cons x xs =>
          cases xs with
          | nil => have hL := congrArg List.length hDrop30'; rw [hE9Len] at hL; simp at hL
          | cons y ys => rfl
      have hDrop2 : e30.drop 2 = (e30.drop 2).take 38 ++
          ([.val (.v128 (dup8x16 3329#16)), .val (.int .w64 ctx.uPtr16), .val (.v128 (dup8x16 0xf2ff#16)),
            .val (.v128 (dup8x16 20159#16)), .val (.v128 (dup8x16 1024#16))] ++
           [.val (.int .w64 ctx.zetasPtr), .val (.int .w64 (BitVec.ofNat 64 (1536 * (ctx.rowIdx + 1)))),
            .val (.v128 0#128), .val (.int .w64 (ctx.zetasPtr + 134#64)), .val (.int .w64 ctx.aRowBase),
            .ptr 0 0, .val (.int .w64 55457#64), .val (.int .w64 1441#64),
            .val (.int .w64 ctx.ro1c0Page), .val (.int .w64 20159#64), .val (.int .w64 ctx.ro1b0Page)]) := by
        conv_lhs => rw [← List.take_append_drop 38 (e30.drop 2)]
        apply congrArg ((e30.drop 2).take 38 ++ ·)
        rw [List.drop_drop, show (2 : Nat) + 38 = 21 + 19 by decide, ← List.drop_drop, hDrop30', hE9Eq]; rfl
      exact h0.trans (congrArg₂ List.cons hMHi (congrArg₂ List.cons hMLo (hDrop2.trans (List.append_assoc _ _ _).symm)))
  rcases hE30Split with ⟨mid38, hMidLen, hE30Form⟩
  let out0 := hwBarrett8h (simdAdd8h eLo mLo); let out1 := hwBarrett8h (simdAdd8h eHi mHi)
  rcases b229_ops38_47 eHi eLo mHi mLo sbufs0
      (.ptr 1 (16 + 32 * c + 32)) (.val (.int .w64 32#64)) (.ptr 1 (32 * c + 16)) (.val (.int .w64 16#64))
      (.ptr 1 (32 * c)) (.val (.int .w64 18446744073709551600#64)) mid38 hMidLen
      (.val (.int .w64 ctx.uPtr16))
      ([.val (.int .w64 ctx.zetasPtr), .val (.int .w64 (BitVec.ofNat 64 (1536 * (ctx.rowIdx + 1)))),
        .val (.v128 0#128), .val (.int .w64 (ctx.zetasPtr + 134#64)), .val (.int .w64 ctx.aRowBase),
        .ptr 0 0, .val (.int .w64 55457#64), .val (.int .w64 1441#64),
        .val (.int .w64 ctx.ro1c0Page), .val (.int .w64 20159#64), .val (.int .w64 ctx.ro1b0Page)])
    with ⟨e48, he48, hOut1, hOut0, hDrop48⟩
  rw [← hE30Form] at he48 hDrop48
  have hE38Eq : e38 =
      (.ptr 1 (16 + 32 * c + 32) :: .val (.int .w64 32#64) :: .val (.v128 eHi) ::
       .ptr 1 (32 * c + 16) :: .val (.int .w64 16#64) :: .val (.v128 eLo) ::
       .ptr 1 (32 * c) :: .val (.int .w64 18446744073709551600#64) :: e30) := rfl
  have hDrop48' : e48.drop 10 = e38 := hDrop48.trans hE38Eq.symm
  have hV0 : symEnvGet e48 47 = .ptr 0 uOffN := by
    rw [symEnvGet_drop (by decide : 10 ≤ 47), hDrop48']
    dsimp only [e38]
    simp only [symEnvGet_cons_succ]
    rw [symEnvGet_drop (by decide : 21 ≤ 29), hDrop30']; rfl
  have hEq48 : symEnvGet e48 34 = .val (.bool (BitVec.ofNat 64 (16 - c) - 1#64 == 0#64)) := by
    rw [symEnvGet_drop (by decide : 10 ≤ 34), hDrop48']
    dsimp only [e38]; simp only [symEnvGet_cons_succ]; exact hEqZ
  let sbufs1 := ctx.sbufs fU fE1 [(512 * ctx.rowIdx + 32 * c, out0)]
  let sbufs2 := ctx.sbufs fU fE1 [(512 * ctx.rowIdx + 32 * c + 16, out1), (512 * ctx.rowIdx + 32 * c, out0)]
  let eEnd : List SymVal :=
    .val (.bool (!(BitVec.ofNat 64 (16 - c) - 1#64 == 0#64))) ::
    .ptr 0 (512 * ctx.rowIdx + 32 * c + 16) :: .val (.int .w64 16#64) ::
    .ptr 0 (512 * ctx.rowIdx + 32 * c) :: .val (.int .w64 18446744073709551600#64) :: e48
  have hPost : stepMlKemOpsFast postSymMap postAllocaMap (blk229.ops.drop 48) e48 sbufs0 = some (eEnd, sbufs2) :=
    b229_ops48_54 ctx c fU fE1 out0 out1 e48 hRow hC hV0 hOut1 hOut0 hEq48
  have hAll : stepMlKemOpsFast postSymMap postAllocaMap blk229.ops (postSargs229 ctx c).reverse sbufs0 = some (eEnd, sbufs2) := by
    have hsp := list_split5 blk229.ops 9 21 8 10
    rw [show (9 : Nat) + 21 = 30 by decide, show (30 : Nat) + 8 = 38 by decide, show (38 : Nat) + 10 = 48 by decide] at hsp
    rw [hE9Eq] at hPre
    rw [hE38Eq] at hMid30
    exact stepMlKemOpsFast_split5 hsp hPre he30 hMid30 he48 hPost
  have hCondVal : (!(BitVec.ofNat 64 (16 - c) - 1#64 == 0#64)) = decide (c + 1 < 16) := by
    by_cases hlt : c + 1 < 16
    · simp only [hlt, decide_true, Bool.not_eq_true', beq_eq_false_iff_ne]
      intro heq; have := congrArg BitVec.toNat heq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this; omega
    · have h15 : c = 15 := by omega
      subst h15; decide
  refine bufReaches_condBr_of_stepMlKemOpsFast (fn := mlkemV5Encaps1_l1) (b := 229) (tb := 229) (eb := 230)
    (blk := blk229) (cond := decide (c + 1 < 16))
    hBlk229 blk229_term hB0 ctx.hSym ctx.hAlloca hAll
    (by dsimp only [eEnd]; simp only [symEnvGet_cons_zero, SymVal.eval, hCondVal])
    (post_match_init ctx hU hE1) fun m' hM' => ?_
  rcases post_match_elim ctx hU hE1 hM' with ⟨u', rfl, hU', hUC, hUCh⟩
  have hO0 : out0 = PolyVec128 (invNttNormOut16 dot e1Poly) ⟨2 * c, by omega⟩ := by
    have hu0 : uLo = PolyVec128 (neonInvNttMontgomery16 dot) ⟨2 * c, by omega⟩ := by
      simpa [uLo, fU, show 16 * (32 * ctx.rowIdx + 2 * c) = 512 * ctx.rowIdx + 32 * c by omega] using hULo
    have he0 : eLo = PolyVec128 e1Poly ⟨2 * c, by omega⟩ := by
      simpa [eLo, fE1, show 16 * (2 * c) = 32 * c by omega] using hELo
    dsimp only [out0, mLo]; rw [hwBarrett8h_eq, hwMontMul1441_eq, hu0, he0]
    exact postInvNtt_vec_eq hDot ⟨2 * c, by omega⟩
  have hO1 : out1 = PolyVec128 (invNttNormOut16 dot e1Poly) ⟨2 * c + 1, by omega⟩ := by
    have hu1 : uHi = PolyVec128 (neonInvNttMontgomery16 dot) ⟨2 * c + 1, by omega⟩ := by
      simpa [uHi, fU, show 16 * (32 * ctx.rowIdx + 2 * c + 1) = 512 * ctx.rowIdx + 32 * c + 16 by omega] using hUHi
    have he1 : eHi = PolyVec128 e1Poly ⟨2 * c + 1, by omega⟩ := by
      simpa [eHi, fE1, show 16 * (2 * c + 1) = 32 * c + 16 by omega] using hEHi
    dsimp only [out1, mHi]; rw [hwBarrett8h_eq, hwMontMul1441_eq, hu1, he1]
    exact postInvNtt_vec_eq hDot ⟨2 * c + 1, by omega⟩
  have hne16 : Nat.beq (512 * ctx.rowIdx + 32 * c + 16) (512 * ctx.rowIdx + 32 * c) = false :=
    Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega
  have hCont' := hCont u' hU'
    (by rw [← hO0]; exact hUC _ out0 (by simp [lookupNat, hne16]))
    (by rw [← hO1]; exact hUC _ out1 (by simp [lookupNat]))
    (fun k hk hne0 hne1 => hUCh k (by simp [lookupNat,
      Bool.eq_false_iff.mpr fun h => hne1 (Nat.beq_eq.mp h).symm,
      Bool.eq_false_iff.mpr fun h => hne0 (Nat.beq_eq.mp h).symm]) hk)
  have hDrop53 : eEnd.drop 53 = (postSargs229 ctx c).reverse := by
    have h44 : eEnd.drop 44 = e9 := by
      have h15 : eEnd.drop 15 = e38 := by dsimp only [eEnd]; exact hDrop48'
      have h23 : eEnd.drop 23 = e30 := by
        rw [show (23 : Nat) = 15 + 8 by decide, ← List.drop_drop, h15]; rfl
      rw [show (44 : Nat) = 23 + 21 by decide, ← List.drop_drop, h23]; exact hDrop30'
    rw [show (53 : Nat) = 44 + 9 by decide, ← List.drop_drop, h44]; exact List.drop_left' rfl
  have hUOffNext : symEnvGet eEnd 35 = .val (.int .w64 (BitVec.ofNat 64 (512 * ctx.rowIdx + 16 + 32 * (c + 1)))) := by
    have h15 : eEnd.drop 15 = e38 := by dsimp only [eEnd]; exact hDrop48'
    rw [symEnvGet_drop (by decide : 15 ≤ 35), h15]; dsimp only [e38]
    simp only [symEnvGet_cons_succ]; rw [hUOffN]
    congr 2; apply BitVec.eq_of_toNat_eq; simp [uOffN]; omega
  have hRemNext : symEnvGet eEnd 42 = .val (.int .w64 (BitVec.ofNat 64 (16 - (c + 1)))) := by
    have h15 : eEnd.drop 15 = e38 := by dsimp only [eEnd]; exact hDrop48'
    rw [symEnvGet_drop (by decide : 15 ≤ 42), h15]; dsimp only [e38]
    simp only [symEnvGet_cons_succ]; rw [hRemN]
    congr 2; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have hE1Next : symEnvGet eEnd 15 = .ptr 1 (16 + 32 * (c + 1)) := by
    have h15 : eEnd.drop 15 = e38 := by dsimp only [eEnd]; exact hDrop48'
    rw [symEnvGet_drop (by decide : 15 ≤ 15), h15]; dsimp only [e38]
    simp only [Nat.sub_self, symEnvGet_cons_zero, show 16 + 32 * c + 32 = 16 + 32 * (c + 1) by omega]
  by_cases hlt : c + 1 < 16 <;> simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont' ⊢
  · refine bufReaches_eq_sargs ?_ hCont'
    refine (map_symEnvGet_drop hDrop53 _).trans ?_
    change [symEnvGet (postSargs229 ctx c).reverse 25, symEnvGet (postSargs229 ctx c).reverse 24,
      symEnvGet (postSargs229 ctx c).reverse 23, symEnvGet (postSargs229 ctx c).reverse 22,
      symEnvGet (postSargs229 ctx c).reverse 21, symEnvGet (postSargs229 ctx c).reverse 20,
      symEnvGet (postSargs229 ctx c).reverse 19, symEnvGet (postSargs229 ctx c).reverse 18,
      symEnvGet (postSargs229 ctx c).reverse 17, symEnvGet (postSargs229 ctx c).reverse 16,
      symEnvGet (postSargs229 ctx c).reverse 15, symEnvGet (postSargs229 ctx c).reverse 14,
      symEnvGet (postSargs229 ctx c).reverse 13, symEnvGet (postSargs229 ctx c).reverse 12,
      symEnvGet (postSargs229 ctx c).reverse 11, symEnvGet (postSargs229 ctx c).reverse 10,
      symEnvGet eEnd 15, symEnvGet (postSargs229 ctx c).reverse 8,
      symEnvGet (postSargs229 ctx c).reverse 7, symEnvGet (postSargs229 ctx c).reverse 6,
      symEnvGet (postSargs229 ctx c).reverse 5, symEnvGet eEnd 35,
      symEnvGet (postSargs229 ctx c).reverse 3, symEnvGet (postSargs229 ctx c).reverse 2,
      symEnvGet (postSargs229 ctx c).reverse 1, symEnvGet eEnd 42] = _
    rw [hE1Next, hUOffNext, hRemNext]; rfl
  · refine bufReaches_eq_sargs ?_ hCont'
    refine (map_symEnvGet_drop hDrop53 _).trans ?_
    change [symEnvGet (postSargs229 ctx c).reverse 25, symEnvGet (postSargs229 ctx c).reverse 24,
      symEnvGet (postSargs229 ctx c).reverse 23, symEnvGet (postSargs229 ctx c).reverse 22,
      symEnvGet (postSargs229 ctx c).reverse 21, symEnvGet (postSargs229 ctx c).reverse 20,
      symEnvGet (postSargs229 ctx c).reverse 19, symEnvGet (postSargs229 ctx c).reverse 18,
      symEnvGet (postSargs229 ctx c).reverse 17, symEnvGet (postSargs229 ctx c).reverse 16,
      symEnvGet (postSargs229 ctx c).reverse 15, symEnvGet (postSargs229 ctx c).reverse 14,
      symEnvGet (postSargs229 ctx c).reverse 12, symEnvGet (postSargs229 ctx c).reverse 11,
      symEnvGet (postSargs229 ctx c).reverse 8, symEnvGet (postSargs229 ctx c).reverse 7,
      symEnvGet (postSargs229 ctx c).reverse 6, symEnvGet (postSargs229 ctx c).reverse 5,
      symEnvGet (postSargs229 ctx c).reverse 3, symEnvGet (postSargs229 ctx c).reverse 2,
      symEnvGet (postSargs229 ctx c).reverse 1] = _
    rfl

private theorem post_b229_loop (ctx : PostCtx) {Stop : StepOutcome → BufMem → Prop}
    {e1Bs : List (BitVec 8)} {dot e1Poly : Poly16}
    (hRow : ctx.rowIdx < 3) (hDot : dot.size = 256) (hE1 : e1Bs.length = 512)
    (hE1Eq : e1Bs = poly16VecBytes e1Poly) :
    ∀ (rem c : Nat) (uBs : List (BitVec 8)) (hsum : c + rem = 16), 0 < rem → uBs.length = 1536 →
      (∀ j (hj : j < 2 * c), (uBs.drop (512 * ctx.rowIdx + 16 * j)).take 16 =
        Val.encodeLE .w128 (.v128 (PolyVec128 (invNttNormOut16 dot e1Poly) ⟨j, by omega⟩))) →
      (∀ j (hj : 2 * c ≤ j) (h32 : j < 32),
        word128OfBytesLE uBs (512 * ctx.rowIdx + 16 * j) = PolyVec128 (neonInvNttMontgomery16 dot) ⟨j, h32⟩) →
      (∀ uBs' : List (BitVec 8), uBs'.length = 1536 →
        (uBs'.drop (512 * ctx.rowIdx)).take 512 = poly16VecBytes (invNttNormOut16 dot e1Poly) →
        (∀ k, 16 * k + 16 ≤ 1536 → (16 * k < 512 * ctx.rowIdx ∨ 512 * ctx.rowIdx + 512 ≤ 16 * k) →
          (uBs'.drop (16 * k)).take 16 = (uBs.drop (16 * k)).take 16) →
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 230
          ((postSargs230 ctx).map (SymVal.eval ctx.bases)) [] (ctx.mem uBs' e1Bs) arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 229
        ((postSargs229 ctx c).map (SymVal.eval ctx.bases)) [] (ctx.mem uBs e1Bs) arm64BufRawSem
  | 0, _, _, _, hpos, _, _, _, _ => absurd hpos (Nat.lt_irrefl 0)
  | rem + 1, c, uBs, hsum, _, hU, hDone, hTodo, hCont => by
      have huLo : word128OfBytesLE uBs (512 * ctx.rowIdx + 32 * c) =
          PolyVec128 (neonInvNttMontgomery16 dot) ⟨2 * c, by omega⟩ := by
        simpa [show 16 * (2 * c) = 32 * c by omega] using hTodo (2 * c) (by omega) (by omega)
      have huHi : word128OfBytesLE uBs (512 * ctx.rowIdx + 32 * c + 16) =
          PolyVec128 (neonInvNttMontgomery16 dot) ⟨2 * c + 1, by omega⟩ := by
        simpa [show 16 * (2 * c + 1) = 32 * c + 16 by omega, Nat.add_assoc] using hTodo (2 * c + 1) (by omega) (by omega)
      have hSlE1 : (e1Bs.drop 0).take 512 = poly16VecBytes e1Poly := by
        rw [List.drop_zero, List.take_of_length_le (by omega), hE1Eq]
      have heLo : word128OfBytesLE e1Bs (32 * c) = PolyVec128 e1Poly ⟨2 * c, by omega⟩ := by
        simpa [show 16 * (2 * c) = 32 * c by omega] using word128_of_slice512 (by omega) hSlE1 (j := 2 * c) (by omega)
      have heHi : word128OfBytesLE e1Bs (32 * c + 16) = PolyVec128 e1Poly ⟨2 * c + 1, by omega⟩ := by
        simpa [show 16 * (2 * c + 1) = 32 * c + 16 by omega] using word128_of_slice512 (by omega) hSlE1 (j := 2 * c + 1) (by omega)
      refine post_b229_iter ctx hRow hDot (by omega) hU hE1 huLo huHi heLo heHi fun u1 hU1 h0 h1 hPres => ?_
      have hDone1 : ∀ j (hj : j < 2 * (c + 1)), (u1.drop (512 * ctx.rowIdx + 16 * j)).take 16 =
          Val.encodeLE .w128 (.v128 (PolyVec128 (invNttNormOut16 dot e1Poly) ⟨j, by omega⟩)) := by
        intro j hj; by_cases hlt : j < 2 * c
        · have hp := hPres (32 * ctx.rowIdx + j) (by omega) (by omega) (by omega)
          rw [show 16 * (32 * ctx.rowIdx + j) = 512 * ctx.rowIdx + 16 * j by omega] at hp
          exact hp.trans (hDone j hlt)
        · by_cases heq : j = 2 * c
          · subst heq; simpa [show 16 * (2 * c) = 32 * c by omega] using h0
          · have h2 : j = 2 * c + 1 := by omega
            subst h2; simpa [show 16 * (2 * c + 1) = 32 * c + 16 by omega, Nat.add_assoc] using h1
      cases rem with
      | zero =>
        simp only [show ¬(c + 1 < 16) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hEq := slice512_eq_poly16VecBytes (bs := u1) (base := 512 * ctx.rowIdx) (by omega) fun j hj =>
          hDone1 j (by omega)
        exact hCont u1 hU1 hEq fun k hk hOut => hPres k hk (by omega) (by omega)
      | succ rem' =>
        simp only [show c + 1 < 16 by omega, decide_true, ↓reduceIte]
        have hTodo1 : ∀ j (hj : 2 * (c + 1) ≤ j) (h32 : j < 32),
            word128OfBytesLE u1 (512 * ctx.rowIdx + 16 * j) = PolyVec128 (neonInvNttMontgomery16 dot) ⟨j, h32⟩ := by
          intro j hj h32
          have hp := hPres (32 * ctx.rowIdx + j) (by omega) (by omega) (by omega)
          have hOffEq : 16 * (32 * ctx.rowIdx + j) = 512 * ctx.rowIdx + 16 * j := by omega
          rw [hOffEq, chunk16_eq_encodeLE u1 _ (by omega), chunk16_eq_encodeLE uBs _ (by omega)] at hp
          have hle : leBytes128 (word128OfBytesLE u1 (512 * ctx.rowIdx + 16 * j)) =
              leBytes128 (word128OfBytesLE uBs (512 * ctx.rowIdx + 16 * j)) := hp
          have heq := (AtomSep.Pure.word128OfBytesLE_leBytes128 _).symm.trans <|
            (congrArg (fun l => word128OfBytesLE l 0) hle).trans (AtomSep.Pure.word128OfBytesLE_leBytes128 _)
          exact heq.trans (hTodo j (by omega) h32)
        refine post_b229_loop ctx hRow hDot hE1 hE1Eq (rem' + 1) (c + 1) u1 (by omega) (by omega) hU1 hDone1 hTodo1
          fun u2 hU2 hEq2 hP2 => hCont u2 hU2 hEq2 fun k hk hOut => (hP2 k hk hOut).trans (hPres k hk (by omega) (by omega))

private def b194NextArgs (ctx : PostCtx) : List SymVal :=
  [.val (.int .w64 ctx.ro1b0Page), .val (.int .w64 20159#64), .val (.int .w64 ctx.ro1c0Page),
   .val (.int .w64 1441#64), .val (.int .w64 55457#64), .ptr 0 0, .val (.int .w64 (ctx.aRowBase + 1536#64)),
   .val (.int .w64 (ctx.zetasPtr + 134#64)), .val (.v128 0#128),
   .val (.int .w64 (BitVec.ofNat 64 (1536 * (ctx.rowIdx + 1)))), .val (.int .w64 ctx.zetasPtr),
   .val (.v128 (dup8x16 1024#16)), .val (.v128 (dup8x16 0xf2ff#16)),
   .val (.int .w64 (ctx.uPtr16 + 512#64)), .val (.int .w64 (ctx.e1RowPtr + 16#64 + 512#64)),
   .val (.int .w64 (BitVec.ofNat 64 (512 * ctx.rowIdx + 16) + 512#64)),
   .val (.int .w64 (BitVec.ofNat 64 (ctx.rowIdx + 1))), .val (.int .w64 ctx.rHatBase),
   .val (.int .w64 62209#64), .val (.int .w64 (ctx.ab 0 + 4304#64)), .val (.int .w64 3329#64)]

private theorem post_step_b230 (ctx : PostCtx) {Stop : StepOutcome → BufMem → Prop}
    {uBs e1Bs : List (BitVec 8)} (hRow : ctx.rowIdx = 0 ∨ ctx.rowIdx = 1 ∨ ctx.rowIdx = 2)
    (hU : uBs.length = 1536) (hE1 : e1Bs.length = 512)
    (hCont : if decide (ctx.rowIdx < 2) then
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 194
          ((b194NextArgs ctx).map (SymVal.eval ctx.bases)) [] (ctx.mem uBs e1Bs) arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 231
          [] [] (ctx.mem uBs e1Bs) arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop 230
      ((postSargs230 ctx).map (SymVal.eval ctx.bases)) [] (ctx.mem uBs e1Bs) arm64BufRawSem := by
  let fU := fun k => word128OfBytesLE uBs (16 * k); let fE1 := fun k => word128OfBytesLE e1Bs (16 * k)
  let sbufs0 := ctx.sbufs fU fE1
  have hCond : (!(BitVec.ofNat 64 (1536 * (ctx.rowIdx + 1)) - (4608#32).zeroExtend 64 == 0#64)) =
      decide (ctx.rowIdx < 2) := by rcases hRow with h | h | h <;> (rw [h]; decide)
  refine bufReaches_condBr_of_stepMlKemOpsFast (fn := mlkemV5Encaps1_l1) (b := 230) (tb := 194) (eb := 231)
    (blk := blk230) (cond := decide (ctx.rowIdx < 2))
    hBlk230 blk230_term (ctx.hBases fU fE1 []) ctx.hSym ctx.hAlloca rfl
    (by
      dsimp only [symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asBool, Val.asInt, ↓reduceDIte, W.bits]
      exact congrArg Val.bool hCond)
    (post_match_init ctx hU hE1) fun m' hM' => ?_
  rcases post_match_elim ctx hU hE1 hM' with ⟨u', rfl, hU', _, hUCh⟩
  have huEq : u' = uBs := list_eq_of_chunks16 (n := 96) hU' hU fun k hk => hUCh k rfl (by omega)
  subst huEq
  by_cases hlt : ctx.rowIdx < 2 <;> simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hCont ⊢
  · refine bufReaches_eq_sargs ?_ hCont
    conv_lhs =>
      dsimp only [postSargs230, b194NextArgs, List.map, List.reverse, List.reverseAux, symEnvGet,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        evalCorePureOp, evalBinOp, argAt, Val.asInt, ↓reduceDIte, W.bits]
    rfl
  · exact hCont

/-! ### 6B. `ptsTo` Slice Helpers & Lifted Single-Row / 3-Row Proof (`b194 -> b231`) -/

private theorem symVal_eval_ptr (bases : Nat → BitVec 64) (i off : Nat) :
    (SymVal.ptr i off).eval bases = .int .w64 (bases i + BitVec.ofNat 64 off) := by
  cases off <;> simp [SymVal.eval]

private theorem bv64_add_ofNat_assoc (a : BitVec 64) (m n : Nat) :
    (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_add_ofNat_16 (a : BitVec 64) (m : Nat) :
    a + BitVec.ofNat 64 m + 16#64 = a + BitVec.ofNat 64 (m + 16) := by
  rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]

private theorem bv64_add_ofNat_512 (a : BitVec 64) (m : Nat) :
    a + BitVec.ofNat 64 m + 512#64 = a + BitVec.ofNat 64 (m + 512) := by
  rw [BitVec.add_assoc, show (512#64 : BitVec 64) = BitVec.ofNat 64 512 from rfl, ← BitVec.ofNat_add]

private theorem bv64_add_ofNat_1536 (a : BitVec 64) (m : Nat) :
    a + BitVec.ofNat 64 m + 1536#64 = a + BitVec.ofNat 64 (m + 1536) := by
  rw [BitVec.add_assoc, show (1536#64 : BitVec 64) = BitVec.ofNat 64 1536 from rfl, ← BitVec.ofNat_add]

private theorem list_drop_append_ge {α : Type} {l₁ l₂ : List α} {n : Nat} (h : l₁.length ≤ n) :
    (l₁ ++ l₂).drop n = l₂.drop (n - l₁.length) := by
  rw [List.drop_append, List.drop_eq_nil_of_le h, List.nil_append]

private theorem word128OfBytesLE_eq_of_chunk16 {bs : List (BitVec 8)} {off : Nat} {v : BitVec 128}
    (hBound : off + 16 ≤ bs.length) (hCh : (bs.drop off).take 16 = leBytes128 v) :
    word128OfBytesLE bs off = v := by
  have h1 := chunk16_eq_encodeLE bs off hBound
  rw [hCh, encodeLE_w128_eq] at h1
  exact (AtomSep.Pure.word128OfBytesLE_leBytes128 _).symm.trans <|
    (congrArg (fun l => word128OfBytesLE l 0) h1.symm).trans (AtomSep.Pure.word128OfBytesLE_leBytes128 _)

private theorem ptsTo_full_split_prefix {base : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hBnd : base.toNat + bs.length ≤ 2 ^ 64) (hn : n ≤ bs.length) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take n) ∗ ptsTo (base + BitVec.ofNat 64 n) .full (bs.drop n)) :=
  ptsTo_split_at base .full bs n hn (by omega)

private theorem ptsTo_full_split_mid {base : BitVec 64} {bs : List (BitVec 8)} {off len : Nat}
    (hBnd : base.toNat + bs.length ≤ 2 ^ 64) (hOff : off + len ≤ bs.length) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take off) ∗
       ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len) ∗
       ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len))) :=
  ptsTo_split_mid base .full bs off len hOff (by omega)

private theorem ptsTo_full_join_mid {base : BitVec 64} {pre mid suf : List (BitVec 8)} {off len : Nat}
    (hPre : pre.length = off) (hMid : mid.length = len)
    (hBnd : base.toNat + (pre.length + mid.length + suf.length) ≤ 2 ^ 64) :
    (ptsTo base .full pre ∗
     ptsTo (base + BitVec.ofNat 64 off) .full mid ∗
     ptsTo (base + BitVec.ofNat 64 (off + len)) .full suf) =
    ptsTo base .full (pre ++ mid ++ suf) := by
  have hLen : (pre ++ mid ++ suf).length = pre.length + mid.length + suf.length := by simp [Nat.add_assoc]
  rw [ptsTo_full_split_mid (bs := pre ++ mid ++ suf) (off := off) (len := len) (by rw [hLen]; exact hBnd) (by rw [hLen]; omega)]
  rw [List.append_assoc, List.take_left' hPre, List.drop_left' hPre, List.take_left' hMid,
    show off + len = pre.length + mid.length by omega, ← List.drop_drop, List.drop_left' rfl, List.drop_left' rfl]

private theorem drop_take_of_splice {bs mid : List (BitVec 8)} {off len : Nat}
    (hOff : off + len ≤ bs.length) (hMid : mid.length = len) :
    let bs' := bs.take off ++ mid ++ bs.drop (off + len)
    bs'.length = bs.length ∧
    ((bs'.drop off).take len = mid) ∧
    (∀ a b : Nat, a + b ≤ off → (bs'.drop a).take b = (bs.drop a).take b) ∧
    (∀ a b : Nat, off + len ≤ a → (bs'.drop a).take b = (bs.drop a).take b) := by
  have hTakeLen : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hPreLen : (bs.take off ++ mid).length = off + len := by simp [hTakeLen, hMid]
  refine ⟨by simp [List.length_take, List.length_drop, hMid]; omega, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.drop_left' hTakeLen, List.take_left' hMid]
  · intro a b hab
    rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hTakeLen]; omega)]
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  · intro a b ha
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hPreLen]; exact ha), List.nil_append,
      hPreLen, List.drop_drop, show off + len + (a - (off + len)) = a by omega]

private def phase5RowArgs (ab0 zetasPtr ro1b0Ptr ro1c0Ptr : BitVec 64) (rowIdx : Nat) : List Val :=
  [.int .w64 (ro1b0Ptr &&& 18446744073709547520#64), .int .w64 20159#64,
   .int .w64 (ro1c0Ptr &&& 18446744073709547520#64), .int .w64 1441#64, .int .w64 55457#64,
   .int .w64 (ab0 + 2224#64), .int .w64 (ab0 + BitVec.ofNat 64 (6864 + 1536 * rowIdx)),
   .int .w64 (zetasPtr + 134#64), .v128 0#128, .int .w64 (BitVec.ofNat 64 (1536 * rowIdx)),
   .int .w64 zetasPtr, .v128 (dup8x16 1024#16), .v128 (dup8x16 0xf2ff#16),
   .int .w64 (ab0 + BitVec.ofNat 64 (2240 + 512 * rowIdx)),
   .int .w64 (ab0 + BitVec.ofNat 64 (14032 + 512 * rowIdx)),
   .int .w64 (BitVec.ofNat 64 (16 + 512 * rowIdx)), .int .w64 (BitVec.ofNat 64 rowIdx),
   .int .w64 (ab0 + 12480#64), .int .w64 62209#64, .int .w64 (ab0 + 4304#64), .int .w64 3329#64]

private theorem b194NextArgs_eq_phase5RowArgs (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls zetasPtr ro1b0Ptr ro1c0Ptr : BitVec 64) (rowIdx : Nat) :
    let pctx : PostCtx :=
      { symAddr := symAddr, ab := ab, tls := tls,
        ro1b0Page := ro1b0Ptr &&& 18446744073709547520#64,
        ro1c0Page := ro1c0Ptr &&& 18446744073709547520#64,
        zetasPtr := zetasPtr, rowIdx := rowIdx,
        aRowBase := ab 0 + BitVec.ofNat 64 (6864 + 1536 * rowIdx), rHatBase := ab 0 + 12480#64,
        uPtr16 := ab 0 + BitVec.ofNat 64 (2240 + 512 * rowIdx),
        e1RowPtr := ab 0 + BitVec.ofNat 64 (14016 + 512 * rowIdx) }
    (b194NextArgs pctx).map (SymVal.eval pctx.bases) =
      phase5RowArgs (ab 0) zetasPtr ro1b0Ptr ro1c0Ptr (rowIdx + 1) := by
  intro pctx
  simp only [b194NextArgs, phase5RowArgs, List.map]
  simp only [symVal_eval_ptr]
  simp only [SymVal.eval, PostCtx.bases, pctx, BitVec.add_zero,
    bv64_add_ofNat_16, bv64_add_ofNat_512, bv64_add_ofNat_1536,
    show (BitVec.ofNat 64 (512 * rowIdx + 16)) + 512#64 = BitVec.ofNat 64 (16 + 512 * (rowIdx + 1)) by
      rw [show (512#64 : BitVec 64) = BitVec.ofNat 64 512 from rfl, ← BitVec.ofNat_add]; congr 1; omega,
    show 6864 + 1536 * rowIdx + 1536 = 6864 + 1536 * (rowIdx + 1) by omega,
    show 2240 + 512 * rowIdx + 512 = 2240 + 512 * (rowIdx + 1) by omega,
    show 14016 + 512 * rowIdx + 16 + 512 = 14032 + 512 * (rowIdx + 1) by omega]

private theorem encaps1V5_row_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {zetasPtr ro1b0Ptr ro1c0Ptr : BitVec 64} {stack : List (BitVec 8)}
    {a0 a1 a2 r0 r1 r2 e1Poly : Poly16} {rowIdx : Nat}
    (hRow : rowIdx = 0 ∨ rowIdx = 1 ∨ rowIdx = 2)
    (hAb : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hSym33 : envCtx.symAddr 33 = zetasPtr + 134#64)
    (hSym34 : envCtx.symAddr 34 = ro1b0Ptr)
    (hSym35 : envCtx.symAddr 35 = ro1c0Ptr)
    (hStackLen : stack.length = 16896)
    (hU0 : (stack.drop (2224 + 512 * rowIdx)).take 512 = List.replicate 512 0#8)
    (hA0 : (stack.drop (6864 + 1536 * rowIdx)).take 512 = poly16VecBytes a0)
    (hA1 : (stack.drop (6864 + 1536 * rowIdx + 512)).take 512 = poly16VecBytes a1)
    (hA2 : (stack.drop (6864 + 1536 * rowIdx + 1024)).take 512 = poly16VecBytes a2)
    (hR0 : (stack.drop 12480).take 512 = poly16VecBytes r0)
    (hR1 : (stack.drop 12992).take 512 = poly16VecBytes r1)
    (hR2 : (stack.drop 13504).take 512 = poly16VecBytes r2)
    (hE1 : (stack.drop (14016 + 512 * rowIdx)).take 512 = poly16VecBytes e1Poly)
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 16896 →
      stack'.take 1824 = stack.take 1824 →
      (stack'.drop (2224 + 512 * rowIdx)).take 512 = poly16VecBytes (encaps1Phase5U a0 a1 a2 r0 r1 r2 e1Poly) →
      (∀ r' : Nat, r' < 3 → r' ≠ rowIdx →
        (stack'.drop (2224 + 512 * r')).take 512 = (stack.drop (2224 + 512 * r')).take 512) →
      (stack'.drop 3760).take 544 = (stack.drop 3760).take 544 →
      stack'.drop 4816 = stack.drop 4816 →
      (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr .discarded zetaAtom.bytes ∗
       ptsTo ro1b0Ptr .discarded (leBytes128 cst1b0Val) ∗
       ptsTo ro1c0Ptr .discarded (leBytes128 cst1c0Val) ∗ F) ⊢
        if decide (rowIdx < 2) then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896) post tailPost
            194 (phase5RowArgs (ab 0) zetasPtr ro1b0Ptr ro1c0Ptr (rowIdx + 1)) []
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896) post tailPost
            231 [] []) :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr .discarded zetaAtom.bytes ∗
     ptsTo ro1b0Ptr .discarded (leBytes128 cst1b0Val) ∗
     ptsTo ro1c0Ptr .discarded (leBytes128 cst1c0Val) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896) post tailPost
        194 (phase5RowArgs (ab 0) zetasPtr ro1b0Ptr ro1c0Ptr rowIdx) [] := by
  have hRL : rowIdx < 3 := by rcases hRow with rfl | rfl | rfl <;> omega
  let dot := dot3Poly16 a0 a1 a2 r0 r1 r2
  have hDotSize : dot.size = 256 := by simp [dot, dot3Poly16, polyAdd16]
  let aOff := 6864 + 1536 * rowIdx
  let dctx : DotCtx :=
    { symAddr := envCtx.symAddr, ab := ab, tls := cfg.tlsBase,
      aRowBase := ab 0 + BitVec.ofNat 64 aOff, rHatBase := ab 0 + 12480#64, zetasPtr := zetasPtr,
      x0Val := ro1b0Ptr &&& 18446744073709547520#64, x2Val := ro1c0Ptr &&& 18446744073709547520#64,
      x9Val := ab 0 + BitVec.ofNat 64 (2240 + 512 * rowIdx),
      x11Val := ab 0 + BitVec.ofNat 64 (14032 + 512 * rowIdx),
      x12Val := BitVec.ofNat 64 (16 + 512 * rowIdx), hSym33 := hSym33 }
  -- Step 1: Split stack into [0..4816), [4816..aOff), [aOff..aOff+1536), [aOff+1536..12480), [12480..14016), [14016..16896)
  let s0 := stack.take 4816; let g1 := (stack.drop 4816).take (aOff - 4816)
  let aRowBs := (stack.drop aOff).take 1536; let g2 := (stack.drop (aOff + 1536)).take (12480 - (aOff + 1536))
  let rHatBs := (stack.drop 12480).take 1536; let tail14 := stack.drop 14016
  have hStackSplit1 : ptsTo (ab 0) .full stack =
      (ptsTo (ab 0) .full s0 ∗ ptsTo (ab 0 + 4816#64) .full g1 ∗
       ptsTo (ab 0 + BitVec.ofNat 64 aOff) .full aRowBs ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (aOff + 1536)) .full g2 ∗
       ptsTo (ab 0 + 12480#64) .full rHatBs ∗ ptsTo (ab 0 + 14016#64) .full tail14) := by
    rw [ptsTo_full_split_prefix (n := 4816) (by omega) (by omega)]
    have hD1 : (ab 0 + 4816#64).toNat + (stack.drop 4816).length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_drop]; simp only [show 4816 % 2 ^ 64 = 4816 by decide]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [ptsTo_full_split_mid (off := aOff - 4816) (len := 1536) hD1 (by rw [List.length_drop]; omega)]
    rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, List.drop_drop, List.drop_drop,
      show 4816 + (aOff - 4816) = aOff by omega, show 4816 + (aOff - 4816 + 1536) = aOff + 1536 by omega]
    have hD2 : (ab 0 + BitVec.ofNat 64 (aOff + 1536)).toNat + (stack.drop (aOff + 1536)).length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_drop]
      rw [Nat.mod_eq_of_lt (by omega : aOff + 1536 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ptsTo_full_split_mid (off := 12480 - (aOff + 1536)) (len := 1536) hD2 (by rw [List.length_drop]; omega)]
    rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, List.drop_drop, List.drop_drop,
      show aOff + 1536 + (12480 - (aOff + 1536)) = 12480 by omega,
      show aOff + 1536 + (12480 - (aOff + 1536) + 1536) = 14016 by omega]
  have hS0Len : s0.length = 4816 := List.length_take_of_le (by omega)
  have hALen : aRowBs.length = 1536 := by simp [aRowBs, List.length_take, List.length_drop]; omega
  have hRLen : rHatBs.length = 1536 := by simp [rHatBs, List.length_take, List.length_drop]; omega
  have hArgs194 : phase5RowArgs (ab 0) zetasPtr ro1b0Ptr ro1c0Ptr rowIdx =
      (dotSargs194 dctx rowIdx).map (SymVal.eval dctx.bases) := by
    simp only [phase5RowArgs, dotSargs194, List.map, SymVal.eval, DotCtx.bases, dctx,
      ← fold_inv_consts.1, ← fold_inv_consts.2.1]; rfl
  rw [hArgs194]
  let F1 : SepProp :=
    ptsTo (ab 0 + 4816#64) .full g1 ∗ ptsTo (ab 0 + BitVec.ofNat 64 (aOff + 1536)) .full g2 ∗
    ptsTo (ab 0 + 14016#64) .full tail14 ∗
    ptsTo ro1b0Ptr .discarded (leBytes128 cst1b0Val) ∗
    ptsTo ro1c0Ptr .discarded (leBytes128 cst1c0Val) ∗ F
  have hPre1 : (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr .discarded zetaAtom.bytes ∗
      ptsTo ro1b0Ptr .discarded (leBytes128 cst1b0Val) ∗
      ptsTo ro1c0Ptr .discarded (leBytes128 cst1c0Val) ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic (dctx.mem s0 aRowBs rHatBs) ∗ F1) := by
    rw [hStackSplit1]; dsimp only [DotCtx.mem, F1, dctx]; simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
    sep_perm
  refine AtomSep.Entails.trans hPre1 ?_
  have hDotReach : BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) dctx.symAddr dctx.ab dctx.tls
      (fun out m' => ∃ st1 : List (BitVec 8), st1.length = 4816 ∧
        (st1.drop (2224 + 512 * rowIdx)).take 512 = poly16VecBytes dot ∧
        (∀ k, 16 * k + 16 ≤ 4304 → (16 * k < 2224 + 512 * rowIdx ∨ 2224 + 512 * rowIdx + 512 ≤ 16 * k) →
          (st1.drop (16 * k)).take 16 = (s0.drop (16 * k)).take 16) ∧
        out = .jump 203 ((dotSargs203 dctx rowIdx).map (SymVal.eval dctx.bases)) [] ∧
        m' = dctx.mem st1 aRowBs rHatBs)
      194 ((dotSargs194 dctx rowIdx).map (SymVal.eval dctx.bases)) [] (dctx.mem s0 aRowBs rHatBs) arm64BufRawSem :=
    dot_b194_to_b203 dctx hRow hS0Len hALen hRLen
      (by simpa [s0, List.drop_take, List.take_take, show min 512 (4816 - (2224 + 512 * rowIdx)) = 512 by omega] using hU0)
      (by simpa [aRowBs, List.drop_zero, List.take_take] using hA0)
      (by simpa [aRowBs, List.drop_take, List.drop_drop, List.take_take] using hA1)
      (by simpa [aRowBs, List.drop_take, List.drop_drop, List.take_take] using hA2)
      (by simpa [rHatBs, List.drop_zero, List.take_take] using hR0)
      (by simpa [rHatBs, List.drop_take, List.drop_drop, List.take_take] using hR1)
      (by simpa [rHatBs, List.drop_take, List.drop_drop, List.take_take] using hR2)
      fun st1 hSt1 hUD1 hP1 => BufReachesAux.done _ _ _ _ ⟨st1, hSt1, hUD1, hP1, rfl, rfl⟩
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_encaps1Plan
    (bufReaches_keptAllocaPlan hDotReach)
    (fun nb nvs nrs m1 hStop => ?_)
    (fun _ _ _ hStop => by rcases hStop with ⟨_, _, _, _, hEq, _⟩; cases hEq)
  rcases hStop with ⟨st1, hSt1Len, hSt1U, hSt1Pres, hJmp, rfl⟩
  injection hJmp with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
  -- Step 2: Lift InvCtx (b203..b228 -> b229) by splitting st1 into [0..2224), [2224..uOff), [uOff..uOff+512), [uOff+512..4816)
  let uRowOff := 2224 + 512 * rowIdx
  let lo1 := st1.take 2224; let uPre := (st1.drop 2224).take (512 * rowIdx)
  let uRow1 := (st1.drop uRowOff).take 512; let st1Tail := st1.drop (uRowOff + 512)
  have hSt1Split : ptsTo (ab 0) .full st1 =
      (ptsTo (ab 0) .full lo1 ∗ ptsTo (ab 0 + 2224#64) .full uPre ∗
       ptsTo (ab 0 + BitVec.ofNat 64 uRowOff) .full uRow1 ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (uRowOff + 512)) .full st1Tail) := by
    rw [ptsTo_full_split_prefix (n := 2224) (by omega) (by omega)]
    have hD : (ab 0 + 2224#64).toNat + (st1.drop 2224).length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_drop]; simp only [show 2224 % 2 ^ 64 = 2224 by decide]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [ptsTo_full_split_mid (off := 512 * rowIdx) (len := 512) hD (by rw [List.length_drop]; omega),
      bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, List.drop_drop, List.drop_drop,
      show 2224 + 512 * rowIdx = uRowOff by omega, show 2224 + (512 * rowIdx + 512) = uRowOff + 512 by omega]
  let ictx : InvCtx :=
    { symAddr := envCtx.symAddr, ab := ab, tls := cfg.tlsBase,
      uPtr := ab 0 + BitVec.ofNat 64 uRowOff, zetasPtr := zetasPtr,
      ro1b0Ptr := ro1b0Ptr, ro1c0Ptr := ro1c0Ptr,
      aRowBase := ab 0 + BitVec.ofNat 64 aOff, rHatBase := ab 0 + 12480#64,
      e1Ptr16 := ab 0 + BitVec.ofNat 64 (14032 + 512 * rowIdx),
      uOff16 := BitVec.ofNat 64 (16 + 512 * rowIdx),
      row1Val := BitVec.ofNat 64 (rowIdx + 1),
      row1536Val := BitVec.ofNat 64 (1536 * (rowIdx + 1)),
      hSym33 := hSym33, hSym34 := hSym34, hSym35 := hSym35 }
  have hArgs203 : (dotSargs203 dctx rowIdx).map (SymVal.eval dctx.bases) =
      (invSargs203 ictx).map (SymVal.eval ictx.bases) := by
    simp only [dotSargs203, invSargs203, List.map]
    simp only [symVal_eval_ptr]
    simp only [SymVal.eval, DotCtx.bases, InvCtx.bases, dctx, ictx, BitVec.add_zero,
      bv64_add_ofNat_16, show uRowOff + 16 = 2240 + 512 * rowIdx by omega,
      show (2224 + 512 * rowIdx : Nat) = uRowOff from rfl]
  rw [hArgs203]
  let F2 : SepProp :=
    ptsTo (ab 0 + 2224#64) .full uPre ∗ ptsTo (ab 0 + BitVec.ofNat 64 (uRowOff + 512)) .full st1Tail ∗
    ptsTo (ab 0 + 4816#64) .full g1 ∗ ptsTo (ab 0 + BitVec.ofNat 64 aOff) .full aRowBs ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (aOff + 1536)) .full g2 ∗ ptsTo (ab 0 + 12480#64) .full rHatBs ∗
    ptsTo (ab 0 + 14016#64) .full tail14 ∗ F
  have hPre2 : (interpBufMem arm64V4Arch.logic (dctx.mem st1 aRowBs rHatBs) ∗ F1) ⊢
      (interpBufMem arm64V4Arch.logic (ictx.mem lo1 uRow1) ∗ F2) := by
    dsimp only [DotCtx.mem, InvCtx.mem, F1, F2, dctx, ictx]; simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
    rw [hSt1Split]; sep_perm
  refine AtomSep.Entails.trans hPre2 ?_
  have hLo1Len : lo1.length = 2224 := List.length_take_of_le (by omega)
  have hUR1Len : uRow1.length = 512 := by simp [uRow1, List.length_take, List.length_drop]; omega
  have hInvReach : BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) ictx.symAddr ictx.ab ictx.tls
      (fun out m' => ∃ lo2 : List (BitVec 8), lo2.length = 2224 ∧
        (∀ k, 16 * k < 1824 → (lo2.drop (16 * k)).take 16 = (lo1.drop (16 * k)).take 16) ∧
        out = .jump 229 ((invSargs229 ictx).map (SymVal.eval ictx.bases)) [] ∧
        m' = ictx.mem lo2 (poly16VecBytes (neonInvNttMontgomery16 dot)))
      203 ((invSargs203 ictx).map (SymVal.eval ictx.bases)) [] (ictx.mem lo1 uRow1) arm64BufRawSem :=
    inv_b203_to_b229 ictx hDotSize hLo1Len hUR1Len hSt1U fun lo2 hLo2 hLo2P =>
      BufReachesAux.done _ _ _ _ ⟨lo2, hLo2, hLo2P, rfl, rfl⟩
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_encaps1Plan
    (bufReaches_keptAllocaPlan hInvReach)
    (fun nb nvs nrs m2 hStop => ?_)
    (fun _ _ _ hStop => by rcases hStop with ⟨_, _, _, hEq, _⟩; cases hEq)
  rcases hStop with ⟨lo2, hLo2Len, hLo2Pres, hJmp2, rfl⟩
  injection hJmp2 with hNb2 hNvs2 hNrs2; subst hNb2; subst hNvs2; subst hNrs2
  -- Step 3: Reassemble u[0..2] (1536 B) and e1[rowIdx] (512 B) for PostCtx (b229..b230)
  let st2 := lo2 ++ uPre ++ poly16VecBytes (neonInvNttMontgomery16 dot) ++ st1Tail
  have hSt2Len : st2.length = 4816 := by
    simp only [st2, List.length_append, hLo2Len, uPre, st1Tail, List.length_take, List.length_drop,
      poly16VecBytes_length, hSt1Len]; omega
  have hSt2Pts : (ptsTo (ab 0) .full lo2 ∗ ptsTo (ab 0 + 2224#64) .full uPre ∗
      ptsTo (ab 0 + BitVec.ofNat 64 uRowOff) .full (poly16VecBytes (neonInvNttMontgomery16 dot)) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (uRowOff + 512)) .full st1Tail) = ptsTo (ab 0) .full st2 := by
    have hUPreLen : uPre.length = 512 * rowIdx := by simp [uPre, List.length_take, List.length_drop]; omega
    have hTailLen : st1Tail.length = 4816 - (uRowOff + 512) := by simp [st1Tail, List.length_drop]; omega
    have h1 := ptsTo_full_join_mid (base := ab 0) (pre := lo2) (mid := uPre)
      (suf := poly16VecBytes (neonInvNttMontgomery16 dot) ++ st1Tail) (off := 2224) (len := 512 * rowIdx)
      hLo2Len hUPreLen (by simp [hLo2Len, hUPreLen, hTailLen]; omega)
    have hD : (ab 0 + BitVec.ofNat 64 (2224 + 512 * rowIdx)).toNat +
        (poly16VecBytes (neonInvNttMontgomery16 dot) ++ st1Tail).length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_append, poly16VecBytes_length, hTailLen]
      rw [Nat.mod_eq_of_lt (by omega : 2224 + 512 * rowIdx < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ptsTo_full_split_prefix (n := 512) hD (by simp), List.take_left' (poly16VecBytes_length _),
      List.drop_left' (poly16VecBytes_length _), bv64_add_ofNat_assoc,
      show 2224 + 512 * rowIdx = uRowOff by omega] at h1
    simp only [st2, List.append_assoc] at h1 ⊢; rw [← h1]
  let uAll2 := (st2.drop 2224).take 1536
  let sc2 := st2.drop 3760
  have hSt2SplitPost : ptsTo (ab 0) .full st2 =
      (ptsTo (ab 0) .full lo2 ∗ ptsTo (ab 0 + 2224#64) .full uAll2 ∗ ptsTo (ab 0 + 3760#64) .full sc2) := by
    have h := ptsTo_full_split_mid (base := ab 0) (bs := st2) (off := 2224) (len := 1536) (by omega) (by omega)
    have hTake : st2.take 2224 = lo2 := by
      simp only [st2, List.append_assoc]; exact List.take_left' hLo2Len
    rw [hTake] at h; exact h
  let e1Pre := tail14.take (512 * rowIdx)
  let e1Row := (tail14.drop (512 * rowIdx)).take 512
  let e1Suf := tail14.drop (512 * rowIdx + 512)
  have hTail14Split : ptsTo (ab 0 + 14016#64) .full tail14 =
      (ptsTo (ab 0 + 14016#64) .full e1Pre ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (14016 + 512 * rowIdx)) .full e1Row ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (14016 + 512 * rowIdx + 512)) .full e1Suf) := by
    have hD14 : (ab 0 + 14016#64).toNat + tail14.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_drop]
      simp only [show 14016 % 2 ^ 64 = 14016 by decide]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [ptsTo_full_split_mid (off := 512 * rowIdx) (len := 512) hD14 (by simp [tail14, List.length_drop]; omega),
      bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, Nat.add_assoc]
  let pctx : PostCtx :=
    { symAddr := envCtx.symAddr, ab := ab, tls := cfg.tlsBase,
      ro1b0Page := ro1b0Ptr &&& 18446744073709547520#64,
      ro1c0Page := ro1c0Ptr &&& 18446744073709547520#64,
      zetasPtr := zetasPtr, rowIdx := rowIdx,
      aRowBase := ab 0 + BitVec.ofNat 64 aOff, rHatBase := ab 0 + 12480#64,
      uPtr16 := ab 0 + BitVec.ofNat 64 (2240 + 512 * rowIdx),
      e1RowPtr := ab 0 + BitVec.ofNat 64 (14016 + 512 * rowIdx) }
  have hArgs229 : (invSargs229 ictx).map (SymVal.eval ictx.bases) =
      (postSargs229 pctx 0).map (SymVal.eval pctx.bases) := by
    simp only [invSargs229, postSargs229, List.map]
    simp only [symVal_eval_ptr]
    simp only [SymVal.eval, InvCtx.bases, PostCtx.bases, ictx, pctx, BitVec.add_zero,
      bv64_add_ofNat_16, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
      show uRowOff + 16 = 2240 + 512 * rowIdx by omega,
      show 14016 + 512 * rowIdx + 16 = 14032 + 512 * rowIdx by omega,
      show 16 + 512 * rowIdx = 512 * rowIdx + 16 by omega]
  rw [hArgs229]
  let F3 : SepProp :=
    ptsTo (ab 0) .full lo2 ∗ ptsTo (ab 0 + 3760#64) .full sc2 ∗
    ptsTo (ab 0 + 4816#64) .full g1 ∗ ptsTo (ab 0 + BitVec.ofNat 64 aOff) .full aRowBs ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (aOff + 1536)) .full g2 ∗ ptsTo (ab 0 + 12480#64) .full rHatBs ∗
    ptsTo (ab 0 + 14016#64) .full e1Pre ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (14016 + 512 * rowIdx + 512)) .full e1Suf ∗
    ptsTo zetasPtr .discarded zetaAtom.bytes ∗
    ptsTo ro1b0Ptr .discarded (leBytes128 cst1b0Val) ∗
    ptsTo ro1c0Ptr .discarded (leBytes128 cst1c0Val) ∗ F
  have hPre3 : (interpBufMem arm64V4Arch.logic (ictx.mem lo2 (poly16VecBytes (neonInvNttMontgomery16 dot))) ∗ F2) ⊢
      (interpBufMem arm64V4Arch.logic (pctx.mem uAll2 e1Row) ∗ F3) := by
    have hSwap : (ptsTo (ab 0) .full lo2 ∗
        ptsTo (ab 0 + BitVec.ofNat 64 uRowOff) .full (poly16VecBytes (neonInvNttMontgomery16 dot)) ∗
        ptsTo (ab 0 + 2224#64) .full uPre ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (uRowOff + 512)) .full st1Tail) =
        (ptsTo (ab 0) .full lo2 ∗ ptsTo (ab 0 + 2224#64) .full uAll2 ∗ ptsTo (ab 0 + 3760#64) .full sc2) := by
      rw [← hSt2SplitPost, ← hSt2Pts]; sep_perm
    have hL : (interpBufMem arm64V4Arch.logic (ictx.mem lo2 (poly16VecBytes (neonInvNttMontgomery16 dot))) ∗ F2) =
      ((ptsTo (ab 0) .full lo2 ∗
        ptsTo (ab 0 + BitVec.ofNat 64 uRowOff) .full (poly16VecBytes (neonInvNttMontgomery16 dot)) ∗
        ptsTo (ab 0 + 2224#64) .full uPre ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (uRowOff + 512)) .full st1Tail) ∗
       ptsTo (ab 0 + 14016#64) .full tail14 ∗
       ptsTo (ab 0 + 4816#64) .full g1 ∗ ptsTo (ab 0 + BitVec.ofNat 64 aOff) .full aRowBs ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (aOff + 1536)) .full g2 ∗ ptsTo (ab 0 + 12480#64) .full rHatBs ∗
       ptsTo zetasPtr .discarded zetaAtom.bytes ∗
       ptsTo ro1b0Ptr .discarded (leBytes128 cst1b0Val) ∗
       ptsTo ro1c0Ptr .discarded (leBytes128 cst1c0Val) ∗ F) := by
      dsimp only [InvCtx.mem, F2, ictx]; simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm
    rw [hL, hSwap, hTail14Split]
    dsimp only [PostCtx.mem, F3, pctx]; simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm
  refine AtomSep.Entails.trans hPre3 ?_
  have hUAll2Len : uAll2.length = 1536 := by simp [uAll2, List.length_take, List.length_drop, hSt2Len]
  have hE1RowLen : e1Row.length = 512 := by simp [e1Row, tail14, List.length_take, List.length_drop, hStackLen]; omega
  have hE1RowEq : e1Row = poly16VecBytes e1Poly := by
    simpa [e1Row, tail14, List.drop_drop, show 14016 + 512 * rowIdx = 14016 + 512 * rowIdx by rfl] using hE1
  have hUAll2Row : (uAll2.drop (512 * rowIdx)).take 512 = poly16VecBytes (neonInvNttMontgomery16 dot) := by
    have hUPreLen : uPre.length = 512 * rowIdx := by simp [uPre, List.length_take, List.length_drop]; omega
    have hDrop2224 : st2.drop 2224 = uPre ++ poly16VecBytes (neonInvNttMontgomery16 dot) ++ st1Tail := by
      simp only [st2, List.append_assoc]; exact List.drop_left' hLo2Len
    rw [show uAll2 = (st2.drop 2224).take 1536 from rfl, hDrop2224, List.drop_take,
      List.take_take, show min 512 (1536 - 512 * rowIdx) = 512 by omega,
      List.append_assoc, List.drop_left' hUPreLen, List.take_left' (poly16VecBytes_length _)]
  have hPostReach : BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) pctx.symAddr pctx.ab pctx.tls
      (fun out m' => ∃ uAll3 : List (BitVec 8), uAll3.length = 1536 ∧
        (uAll3.drop (512 * rowIdx)).take 512 = poly16VecBytes (invNttNormOut16 dot e1Poly) ∧
        (∀ k, 16 * k + 16 ≤ 1536 → (16 * k < 512 * rowIdx ∨ 512 * rowIdx + 512 ≤ 16 * k) →
          (uAll3.drop (16 * k)).take 16 = (uAll2.drop (16 * k)).take 16) ∧
        m' = pctx.mem uAll3 e1Row ∧
        (if decide (rowIdx < 2) then out = .jump 194 ((b194NextArgs pctx).map (SymVal.eval pctx.bases)) []
         else out = .jump 231 [] []))
      229 ((postSargs229 pctx 0).map (SymVal.eval pctx.bases)) [] (pctx.mem uAll2 e1Row) arm64BufRawSem := by
    refine post_b229_loop pctx hRL hDotSize hE1RowLen hE1RowEq 16 0 uAll2 rfl (by decide) hUAll2Len
      (fun _ hj => absurd hj (Nat.not_lt_zero _))
      (fun j _ hj => word128_of_slice512 (by omega) hUAll2Row hj)
      fun uAll3 hU3Len hU3Row hU3Pres => ?_
    refine post_step_b230 pctx hRow hU3Len hE1RowLen ?_
    dsimp only [pctx]
    by_cases hlt : rowIdx < 2 <;> simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    · refine BufReachesAux.done _ _ _ _ ?_; exact ⟨uAll3, hU3Len, hU3Row, hU3Pres, rfl, by simp⟩
    · refine BufReachesAux.done _ _ _ _ ?_; exact ⟨uAll3, hU3Len, hU3Row, hU3Pres, rfl, by simp⟩
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_encaps1Plan
    (bufReaches_keptAllocaPlan hPostReach)
    (fun nb nvs nrs m3 hStop => ?_)
    (fun _ _ _ hStop => by
      rcases hStop with ⟨_, _, _, _, _, hOut⟩
      by_cases hlt : rowIdx < 2 <;> simp [hlt] at hOut)
  rcases hStop with ⟨uAll3, hU3Len, hU3Row, hU3Pres, rfl, hOut⟩
  -- Step 4: Rejoin full 16896-byte stack' and invoke hCont
  let st3 := lo2 ++ uAll3 ++ sc2
  let stack' := st3 ++ stack.drop 4816
  have hSc2Len : sc2.length = 1056 := by simp [sc2, List.length_drop, hSt2Len]
  have hSt3Len : st3.length = 4816 := by simp [st3, hLo2Len, hU3Len, hSc2Len]
  have hStack'Len : stack'.length = 16896 := by simp [stack', hSt3Len, List.length_drop, hStackLen]
  have hRejoin : (interpBufMem arm64V4Arch.logic (pctx.mem uAll3 e1Row) ∗ F3) ⊢
      (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr .discarded zetaAtom.bytes ∗
       ptsTo ro1b0Ptr .discarded (leBytes128 cst1b0Val) ∗
       ptsTo ro1c0Ptr .discarded (leBytes128 cst1c0Val) ∗ F) := by
    dsimp only [PostCtx.mem, F3, pctx]; simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
    have hSt3Pts : (ptsTo (ab 0) .full lo2 ∗ ptsTo (ab 0 + 2224#64) .full uAll3 ∗
        ptsTo (ab 0 + 3760#64) .full sc2) = ptsTo (ab 0) .full st3 :=
      ptsTo_full_join_mid hLo2Len hU3Len (by simp [hLo2Len, hU3Len, hSc2Len]; omega)
    have hTail14Pts : (ptsTo (ab 0 + 14016#64) .full e1Pre ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (14016 + 512 * rowIdx)) .full e1Row ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (14016 + 512 * rowIdx + 512)) .full e1Suf) =
        ptsTo (ab 0 + 14016#64) .full tail14 := hTail14Split.symm
    have hDrop4816Pts : (ptsTo (ab 0 + 4816#64) .full g1 ∗ ptsTo (ab 0 + BitVec.ofNat 64 aOff) .full aRowBs ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (aOff + 1536)) .full g2 ∗ ptsTo (ab 0 + 12480#64) .full rHatBs ∗
        ptsTo (ab 0 + 14016#64) .full tail14) = ptsTo (ab 0 + 4816#64) .full (stack.drop 4816) := by
      have hD1 : (ab 0 + 4816#64).toNat + (stack.drop 4816).length ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_drop]; simp only [show 4816 % 2 ^ 64 = 4816 by decide]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hS := ptsTo_full_split_mid (off := aOff - 4816) (len := 1536) hD1 (by rw [List.length_drop]; omega)
      rw [bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, List.drop_drop, List.drop_drop,
        show 4816 + (aOff - 4816) = aOff by omega, show 4816 + (aOff - 4816 + 1536) = aOff + 1536 by omega] at hS
      have hD2 : (ab 0 + BitVec.ofNat 64 (aOff + 1536)).toNat + (stack.drop (aOff + 1536)).length ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_drop]
        rw [Nat.mod_eq_of_lt (by omega : aOff + 1536 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]; omega
      rw [ptsTo_full_split_mid (off := 12480 - (aOff + 1536)) (len := 1536) hD2 (by rw [List.length_drop]; omega),
        bv64_add_ofNat_assoc, bv64_add_ofNat_assoc, List.drop_drop, List.drop_drop,
        show aOff + 1536 + (12480 - (aOff + 1536)) = 12480 by omega,
        show aOff + 1536 + (12480 - (aOff + 1536) + 1536) = 14016 by omega] at hS
      rw [hS]
    have hStack'Pts : (ptsTo (ab 0) .full st3 ∗ ptsTo (ab 0 + 4816#64) .full (stack.drop 4816)) =
        ptsTo (ab 0) .full stack' := by
      have h := ptsTo_full_split_prefix (base := ab 0) (bs := stack') (n := 4816) (by omega) (by omega)
      rw [show stack'.take 4816 = st3 from List.take_left' hSt3Len,
        show stack'.drop 4816 = stack.drop 4816 from List.drop_left' hSt3Len] at h
      exact h.symm
    have hEqSep : ((ptsTo (ab 0 + 2224#64) .full uAll3 ∗ (ptsTo (ab 0 + BitVec.ofNat 64 (14016 + 512 * rowIdx)) .full e1Row ∗ emp)) ∗
        (ptsTo (ab 0) .full lo2 ∗ ptsTo (ab 0 + 3760#64) .full sc2 ∗
         ptsTo (ab 0 + 4816#64) .full g1 ∗ ptsTo (ab 0 + BitVec.ofNat 64 aOff) .full aRowBs ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (aOff + 1536)) .full g2 ∗ ptsTo (ab 0 + 12480#64) .full rHatBs ∗
         ptsTo (ab 0 + 14016#64) .full e1Pre ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (14016 + 512 * rowIdx + 512)) .full e1Suf ∗
         ptsTo zetasPtr .discarded zetaAtom.bytes ∗
         ptsTo ro1b0Ptr .discarded (leBytes128 cst1b0Val) ∗
         ptsTo ro1c0Ptr .discarded (leBytes128 cst1c0Val) ∗ F)) =
      ((ptsTo (ab 0) .full lo2 ∗ ptsTo (ab 0 + 2224#64) .full uAll3 ∗ ptsTo (ab 0 + 3760#64) .full sc2) ∗
       (ptsTo (ab 0 + 4816#64) .full g1 ∗ ptsTo (ab 0 + BitVec.ofNat 64 aOff) .full aRowBs ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (aOff + 1536)) .full g2 ∗ ptsTo (ab 0 + 12480#64) .full rHatBs ∗
        (ptsTo (ab 0 + 14016#64) .full e1Pre ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (14016 + 512 * rowIdx)) .full e1Row ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (14016 + 512 * rowIdx + 512)) .full e1Suf)) ∗
       ptsTo zetasPtr .discarded zetaAtom.bytes ∗
       ptsTo ro1b0Ptr .discarded (leBytes128 cst1b0Val) ∗
       ptsTo ro1c0Ptr .discarded (leBytes128 cst1c0Val) ∗ F) := by sep_perm
    rw [hEqSep, hSt3Pts, hTail14Pts, hDrop4816Pts, ← AtomSep.sepConj_assoc, hStack'Pts]
    exact AtomSep.Entails.rfl
  refine AtomSep.Entails.trans hRejoin ?_
  have hTake1824 : stack'.take 1824 = stack.take 1824 := by
    have h1 : stack'.take 1824 = lo2.take 1824 := by
      simp only [stack', st3, List.append_assoc, List.take_append_of_le_length (by omega : 1824 ≤ lo2.length)]
    have h2 : stack.take 1824 = s0.take 1824 := by simp [s0, List.take_take]
    rw [h1, h2]
    refine list_eq_of_chunks16 (n := 114) (by simp [hLo2Len]) (by simp [hS0Len]) fun k hk => ?_
    have hLk : ((lo2.take 1824).drop (16 * k)).take 16 = (lo2.drop (16 * k)).take 16 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have hRk : ((s0.take 1824).drop (16 * k)).take 16 = (s0.drop (16 * k)).take 16 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [hLk, hRk, hLo2Pres k (by omega)]
    have hL1k : (lo1.drop (16 * k)).take 16 = (st1.drop (16 * k)).take 16 := by
      simp only [lo1, List.drop_take, List.take_take, show min 16 (2224 - 16 * k) = 16 by omega]
    rw [hL1k]; exact hSt1Pres k (by omega) (Or.inl (by omega))
  have hUOut : (stack'.drop (2224 + 512 * rowIdx)).take 512 =
      poly16VecBytes (encaps1Phase5U a0 a1 a2 r0 r1 r2 e1Poly) := by
    have h1 : (stack'.drop (2224 + 512 * rowIdx)).take 512 = (uAll3.drop (512 * rowIdx)).take 512 := by
      simp only [stack', st3, List.append_assoc]
      rw [list_drop_append_ge (by omega : lo2.length ≤ 2224 + 512 * rowIdx), hLo2Len,
        show 2224 + 512 * rowIdx - 2224 = 512 * rowIdx by omega,
        List.drop_append_of_le_length (by omega : 512 * rowIdx ≤ uAll3.length),
        List.take_append_of_le_length (by simp [hU3Len]; omega)]
    rw [h1, hU3Row]; rfl
  have hOtherRows : ∀ r' : Nat, r' < 3 → r' ≠ rowIdx →
      (stack'.drop (2224 + 512 * r')).take 512 = (stack.drop (2224 + 512 * r')).take 512 := by
    intro r' hr' hne
    have hL : (stack'.drop (2224 + 512 * r')).take 512 = (uAll3.drop (512 * r')).take 512 := by
      simp only [stack', st3, List.append_assoc]
      rw [list_drop_append_ge (by omega : lo2.length ≤ 2224 + 512 * r'), hLo2Len,
        show 2224 + 512 * r' - 2224 = 512 * r' by omega,
        List.drop_append_of_le_length (by omega : 512 * r' ≤ uAll3.length),
        List.take_append_of_le_length (by simp [hU3Len]; omega)]
    have hR : (stack.drop (2224 + 512 * r')).take 512 = ((s0.drop 2224).drop (512 * r')).take 512 := by
      rw [List.drop_drop]; simp [s0, List.drop_take, List.take_take, show min 512 (4816 - (2224 + 512 * r')) = 512 by omega]
    rw [hL, hR]
    refine take16_mul_eq_of_chunks 32 (512 * r') (by omega) (by simp [List.length_drop, hS0Len]; omega) fun j hj => ?_
    have h32 := hU3Pres (32 * r' + j) (by omega) (by omega)
    have hOff : 16 * (32 * r' + j) = 512 * r' + 16 * j := by omega
    rw [hOff] at h32
    have hMid : (uAll2.drop (512 * r' + 16 * j)).take 16 = (st1.drop (2224 + 512 * r' + 16 * j)).take 16 := by
      have hDrop2224 : st2.drop 2224 = uPre ++ poly16VecBytes (neonInvNttMontgomery16 dot) ++ st1Tail := by
        simp only [st2, List.append_assoc]; exact List.drop_left' hLo2Len
      have hUPreLen : uPre.length = 512 * rowIdx := by simp [uPre, List.length_take, List.length_drop]; omega
      rw [show uAll2 = (st2.drop 2224).take 1536 from rfl, hDrop2224, List.drop_take,
        List.take_take, show min 16 (1536 - (512 * r' + 16 * j)) = 16 by omega]
      by_cases hlt : r' < rowIdx
      · rw [List.append_assoc, List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp [hUPreLen]; omega)]
        simp only [uPre, List.drop_take, List.drop_drop, List.take_take,
          show min 16 (512 * rowIdx - (512 * r' + 16 * j)) = 16 by omega, Nat.add_assoc]
      · have hgt : rowIdx < r' := by omega
        have hPreLen2 : (uPre ++ poly16VecBytes (neonInvNttMontgomery16 dot)).length = 512 * rowIdx + 512 := by
          simp [hUPreLen]
        rw [list_drop_append_ge (by rw [hPreLen2]; omega), hPreLen2]
        simp only [st1Tail, List.drop_drop, show uRowOff + 512 + (512 * r' + 16 * j - (512 * rowIdx + 512)) =
          2224 + 512 * r' + 16 * j by omega]
    have hP1 := hSt1Pres (139 + 32 * r' + j) (by omega) (by omega)
    rw [show 16 * (139 + 32 * r' + j) = 2224 + 512 * r' + 16 * j by omega] at hP1
    rw [List.drop_drop, show 2224 + (512 * r' + 16 * j) = 2224 + 512 * r' + 16 * j by omega]
    exact h32.trans (hMid.trans hP1)
  have hMidPres : (stack'.drop 3760).take 544 = (stack.drop 3760).take 544 := by
    have hL : (stack'.drop 3760).take 544 = sc2.take 544 := by
      simp only [stack', st3, List.append_assoc]
      rw [list_drop_append_ge (by omega : lo2.length ≤ 3760), hLo2Len,
        show 3760 - 2224 = 1536 by decide, list_drop_append_ge (by omega : uAll3.length ≤ 1536),
        hU3Len, Nat.sub_self, List.drop_zero, List.take_append_of_le_length (by omega : 544 ≤ sc2.length)]
    have hR : (stack.drop 3760).take 544 = (s0.drop 3760).take 544 := by
      simp [s0, List.drop_take, List.take_take]
    rw [hL, hR]
    refine list_eq_of_chunks16 (n := 34) (by simp [hSc2Len]) (by simp [hS0Len]) fun j hj => ?_
    have h1 : ((sc2.take 544).drop (16 * j)).take 16 = (st1.drop (3760 + 16 * j)).take 16 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      have hPreLen : (lo2 ++ uPre ++ poly16VecBytes (neonInvNttMontgomery16 dot)).length = uRowOff + 512 := by
        simp [hLo2Len, uPre, List.length_take, List.length_drop]; omega
      simp only [sc2, st2]
      rw [list_drop_append_ge (by rw [hPreLen]; omega), hPreLen,
        List.drop_drop, List.drop_drop, show uRowOff + 512 + (3760 - (uRowOff + 512) + 16 * j) = 3760 + 16 * j by omega]
    have h2 : (((s0.drop 3760).take 544).drop (16 * j)).take 16 = (s0.drop (3760 + 16 * j)).take 16 := by
      rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
    rw [h1, h2]
    have hP1 := hSt1Pres (235 + j) (by omega) (Or.inr (by omega))
    simpa [show 16 * (235 + j) = 3760 + 16 * j by omega] using hP1
  have hDrop4816 : stack'.drop 4816 = stack.drop 4816 := List.drop_left' hSt3Len
  have hCont' := hCont stack' hStack'Len hTake1824 hUOut hOtherRows hMidPres hDrop4816
  by_cases hlt : rowIdx < 2 <;> simp only [hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hOut hCont'
  · injection hOut with hNb3 hNvs3 hNrs3; subst hNb3; subst hNvs3; subst hNrs3
    rw [b194NextArgs_eq_phase5RowArgs envCtx.symAddr ab cfg.tlsBase zetasPtr ro1b0Ptr ro1c0Ptr rowIdx]
    exact hCont'
  · injection hOut with hNb3 hNvs3 hNrs3; subst hNb3; subst hNvs3; subst hNrs3
    exact hCont'

private theorem encaps1V5_rows012_ok {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {zetasPtr ro1b0Ptr ro1c0Ptr : BitVec 64} {stack : List (BitVec 8)}
    {aT : Fin 3 → Fin 3 → Poly16} {rHat e1 : Fin 3 → Poly16}
    (hAb : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hSym33 : envCtx.symAddr 33 = zetasPtr + 134#64)
    (hSym34 : envCtx.symAddr 34 = ro1b0Ptr)
    (hSym35 : envCtx.symAddr 35 = ro1c0Ptr)
    (hStackLen : stack.length = 16896)
    (hUZero : (stack.drop 2224).take 1536 = List.replicate 1536 0#8)
    (hAT : ∀ i j : Fin 3, (stack.drop (6864 + 1536 * i.val + 512 * j.val)).take 512 = poly16VecBytes (aT i j))
    (hRHat : ∀ j : Fin 3, (stack.drop (12480 + 512 * j.val)).take 512 = poly16VecBytes (rHat j))
    (hE1 : ∀ i : Fin 3, (stack.drop (14016 + 512 * i.val)).take 512 = poly16VecBytes (e1 i))
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 16896 →
      stack'.take 1824 = stack.take 1824 →
      (∀ i : Fin 3, (stack'.drop (2224 + 512 * i.val)).take 512 =
        poly16VecBytes (encaps1Phase5U (aT i 0) (aT i 1) (aT i 2) (rHat 0) (rHat 1) (rHat 2) (e1 i))) →
      (stack'.drop 3760).take 544 = (stack.drop 3760).take 544 →
      stack'.drop 4816 = stack.drop 4816 →
      (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr .discarded zetaAtom.bytes ∗
       ptsTo ro1b0Ptr .discarded (leBytes128 cst1b0Val) ∗
       ptsTo ro1c0Ptr .discarded (leBytes128 cst1c0Val) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896) post tailPost 231 [] []) :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr .discarded zetaAtom.bytes ∗
     ptsTo ro1b0Ptr .discarded (leBytes128 cst1b0Val) ∗
     ptsTo ro1c0Ptr .discarded (leBytes128 cst1c0Val) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896) post tailPost
        194 (phase5RowArgs (ab 0) zetasPtr ro1b0Ptr ro1c0Ptr 0) [] := by
  have hU0Of : ∀ r < 3, (stack.drop (2224 + 512 * r)).take 512 = List.replicate 512 0#8 := by
    intro r hr
    have h1 := congrArg (fun l => (l.drop (512 * r)).take 512) hUZero
    rw [List.drop_take, List.drop_drop, List.take_take, show min 512 (1536 - 512 * r) = 512 by omega,
      List.drop_replicate, List.take_replicate, show min 512 (1536 - 512 * r) = 512 by omega] at h1
    exact h1
  have hDropEq : ∀ {s s' : List (BitVec 8)} {off len : Nat}, s'.drop 4816 = s.drop 4816 → 4816 ≤ off →
      (s'.drop off).take len = (s.drop off).take len := by
    intro s s' off len h hge
    have := congrArg (fun l => (l.drop (off - 4816)).take len) h
    simpa [List.drop_drop, show 4816 + (off - 4816) = off by omega] using this
  -- Row 0
  refine encaps1V5_row_ok (rowIdx := 0) (Or.inl rfl) hAb hSym33 hSym34 hSym35 hStackLen
    (hU0Of 0 (by decide)) (hAT 0 0) (hAT 0 1) (hAT 0 2) (hRHat 0) (hRHat 1) (hRHat 2) (hE1 0)
    fun st1 hSt1 hT1 hU0Out hO1 hM1 hD1 => ?_
  simp only [show decide (0 < 2) = true by decide, ↓reduceIte]
  -- Row 1
  refine encaps1V5_row_ok (rowIdx := 1) (Or.inr (Or.inl rfl)) hAb hSym33 hSym34 hSym35 hSt1
    ((hO1 1 (by decide) (by decide)).trans (hU0Of 1 (by decide)))
    ((hDropEq hD1 (by decide)).trans (hAT 1 0)) ((hDropEq hD1 (by decide)).trans (hAT 1 1))
    ((hDropEq hD1 (by decide)).trans (hAT 1 2)) ((hDropEq hD1 (by decide)).trans (hRHat 0))
    ((hDropEq hD1 (by decide)).trans (hRHat 1)) ((hDropEq hD1 (by decide)).trans (hRHat 2))
    ((hDropEq hD1 (by decide)).trans (hE1 1))
    fun st2 hSt2 hT2 hU1Out hO2 hM2 hD2 => ?_
  simp only [show decide (1 < 2) = true by decide, ↓reduceIte]
  have hD20 : st2.drop 4816 = stack.drop 4816 := hD2.trans hD1
  -- Row 2
  refine encaps1V5_row_ok (rowIdx := 2) (Or.inr (Or.inr rfl)) hAb hSym33 hSym34 hSym35 hSt2
    ((hO2 2 (by decide) (by decide)).trans ((hO1 2 (by decide) (by decide)).trans (hU0Of 2 (by decide))))
    ((hDropEq hD20 (by decide)).trans (hAT 2 0)) ((hDropEq hD20 (by decide)).trans (hAT 2 1))
    ((hDropEq hD20 (by decide)).trans (hAT 2 2)) ((hDropEq hD20 (by decide)).trans (hRHat 0))
    ((hDropEq hD20 (by decide)).trans (hRHat 1)) ((hDropEq hD20 (by decide)).trans (hRHat 2))
    ((hDropEq hD20 (by decide)).trans (hE1 2))
    fun st3 hSt3 hT3 hU2Out hO3 hM3 hD3 => ?_
  simp only [show decide (2 < 2) = false by decide, Bool.false_eq_true, ↓reduceIte]
  refine hCont st3 hSt3 (hT3.trans (hT2.trans hT1)) (fun i => ?_) (hM3.trans (hM2.trans hM1)) (hD3.trans hD20)
  fin_cases i
  · exact (hO3 0 (by decide) (by decide)).trans ((hO2 0 (by decide) (by decide)).trans hU0Out)
  · exact (hO3 1 (by decide) (by decide)).trans hU1Out
  · exact hU2Out

/-! ### 6C. Entry `e2` Spill (`b192..b193[0..7]`), `memset` (`b193[8]`), & Setup (`b193[9..52]`) -/

private theorem lookupNat_none_of_all_prop {α : Type} {xs : List (Nat × α)} {P : Nat → Bool} {k : Nat}
    (hall : xs.all (fun p => P p.1) = true) (hk : P k = false) : lookupNat xs k = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hne : Nat.beq hd.1 k = false := Bool.eq_false_iff.mpr fun h => by
      have heq := Nat.beq_eq.mp h; subst heq; rw [hall.1] at hk; cases hk
    simp only [lookupNat, hne, Bool.false_eq_true, ↓reduceIte]; exact ih hall.2

private def spillSymMap : SymId → Option SymVal := fun _ => none
private def spillAllocaMap : AllocaId → Option SymVal | 0 => some (.ptr 0 0) | _ => none

private theorem step_sb1_append {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops1 ops2 : List Op} {e0 e1 e2 : List SymVal} {b0 b1 b1' b2 : List SymBuf}
    (h1 : stepMlKemOpsFast symMap allocaMap ops1 e0 b0 = some (e1, b1))
    (hb : b1 = b1')
    (h2 : stepMlKemOpsFast symMap allocaMap ops2 e1 b1' = some (e2, b2)) :
    stepMlKemOpsFast symMap allocaMap (ops1 ++ ops2) e0 b0 = some (e2, b2) := by
  rw [stepMlKemOpsFast_append, h1, hb]; exact h2

private theorem spill_b192_to_b193 {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls zetasPtr : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    {loBs : List (BitVec 8)} {e2 : Poly16}
    (hLo : loBs.length = 4816) (hE2 : (loBs.drop 4304).take 512 = poly16VecBytes e2)
    (hCont : ∀ loBs' : List (BitVec 8), loBs'.length = 4816 →
      (∀ i : Fin 27, (loBs'.drop (1312 + 16 * i.val)).take 16 =
        leBytes128 (PolyVec128 e2 ⟨29 - i.val, by omega⟩)) →
      (loBs'.drop 1744).take 16 = leBytes128 (PolyVec128 e2 ⟨2, by decide⟩) →
      (loBs'.drop 1776).take 16 = leBytes128 (PolyVec128 e2 ⟨1, by decide⟩) →
      (loBs'.drop 1808).take 16 = leBytes128 (PolyVec128 e2 ⟨0, by decide⟩) →
      (∀ k, 16 * k + 16 ≤ 4816 →
        (16 * k < 1312 ∨ 16 * k = 1760 ∨ 16 * k = 1792 ∨ 1824 ≤ 16 * k) →
        (loBs'.drop (16 * k)).take 16 = (loBs.drop (16 * k)).take 16) →
      BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 193
        [.int .w64 (ab 0 + 2224#64), .int .w64 0#64, .int .w64 1536#64,
         .int .w64 (ab 0 + 2224#64), .int .w64 zetasPtr]
        [] [.init (ab 0) .full loBs'] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) symAddr ab tls Stop 192
      [.int .w64 zetasPtr] [] [.init (ab 0) .full loBs] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun | 0 => ab 0 | _ => 0#64
  let fLo := fun k => word128OfBytesLE loBs (16 * k)
  let sb0 : List SymBuf := [{ base := ab 0, len := 4816, dq := .full, chunk16 := some fLo }]
  have hB0 : ∀ j sb, sb0[j]? = some sb → sb.base = bases j := by
    intro j sb h; rcases j with _ | j <;> simp [sb0] at h; subst h; rfl
  have hSym : ∀ s sv, spillSymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := by intro _ _ h; cases h
  have hAll : ∀ slot sv, spillAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; unfold spillAllocaMap at h; split at h <;> cases h; rfl
  have hM0 : SymBufsMatch sb0 [.init (ab 0) .full loBs] :=
    symBufsMatch_cons (symBuf_init_chunk16 hLo (by decide)) symBufsMatch_nil
  have hStep : ∃ e3 c3,
      stepMlKemOpsFast spillSymMap spillAllocaMap blk192.ops [.val (.int .w64 zetasPtr)] sb0 =
        some (e3, [{ base := ab 0, len := 4816, dq := .full, chunk16 := some fLo, cache16 := c3 }]) ∧
      ([95, 91, 89, 88, 98].map (symEnvGet e3)).map (SymVal.eval bases) =
        [.int .w64 (ab 0 + 2224#64), .int .w64 0#64, .int .w64 1536#64,
         .int .w64 (ab 0 + 2224#64), .int .w64 zetasPtr] ∧
      c3 = [(1312, fLo 298), (1328, fLo 297), (1344, fLo 296), (1360, fLo 295), (1376, fLo 294),
            (1392, fLo 293), (1408, fLo 292), (1424, fLo 291), (1440, fLo 290), (1456, fLo 289),
            (1472, fLo 288), (1488, fLo 287), (1504, fLo 286), (1520, fLo 285), (1536, fLo 284),
            (1552, fLo 283), (1568, fLo 282), (1584, fLo 281), (1600, fLo 280), (1616, fLo 279),
            (1632, fLo 278), (1648, fLo 277), (1664, fLo 276), (1680, fLo 275), (1696, fLo 274),
            (1712, fLo 273), (1728, fLo 272), (1744, fLo 271), (1776, fLo 270), (1808, fLo 269)] := by
    have hOpsSplit : blk192.ops = blk192.ops.take 44 ++ ((blk192.ops.drop 44).take 44 ++ blk192.ops.drop 88) :=
      list_split3 blk192.ops 44 44
    rw [hOpsSplit]
    refine ⟨_, _, step_sb1_append rfl (by conv_lhs => dsimp only [W.bits])
      (step_sb1_append rfl (by conv_lhs => dsimp only [W.bits])
        (by
          refine (Eq.trans rfl (congrArg Option.some (congrArg (Prod.mk _) ?_)))
          conv_lhs => dsimp only [W.bits])), ?_, rfl⟩
    conv_lhs =>
      dsimp only [List.map, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, SymVal.eval, bases, W.bits]
    rfl
  rcases hStep with ⟨e3, c3, hAllStep, hArgs193, hC3Eq⟩
  have h192Args : [.int .w64 zetasPtr] = ([SymVal.val (.int .w64 zetasPtr)]).map (SymVal.eval bases) := rfl
  rw [h192Args]
  refine bufReaches_br_of_stepMlKemOpsFast (fn := mlkemV5Encaps1_l1) (b := 192) (nextBlk := 193)
    (blk := blk192) hBlk192 blk192_term hB0 hSym hAll hAllStep hM0 fun m' hM' => ?_
  rw [hArgs193]
  rcases symBufsMatch_cons_elim hM' with ⟨b0, r0, rfl, h0, hNil⟩
  cases symBufsMatch_nil_elim hNil
  rcases h0 with ⟨lo', rfl, hLo', _, _, hC16, _, hCh⟩
  dsimp only at hLo' hC16 hCh
  have hFLoEq : ∀ j (hj : j < 32), fLo (269 + j) = PolyVec128 e2 ⟨j, hj⟩ := by
    intro j hj
    have h := word128_of_slice512 (by omega) hE2 hj
    simpa [fLo, show 16 * (269 + j) = 4304 + 16 * j by omega] using h
  refine hCont lo' hLo' ?_ ?_ ?_ ?_ ?_
  · intro i
    have h1 := (hC16 (1312 + 16 * i.val) (fLo (298 - i.val)) (by rw [hC3Eq]; fin_cases i <;> rfl)).2.2
    rw [show 298 - i.val = 269 + (29 - i.val) by omega, hFLoEq (29 - i.val) (by omega)] at h1
    exact h1
  · have h1 := (hC16 1744 (fLo 271) (by rw [hC3Eq]; rfl)).2.2
    rw [show (271 : Nat) = 269 + 2 by decide, hFLoEq 2 (by decide)] at h1; exact h1
  · have h1 := (hC16 1776 (fLo 270) (by rw [hC3Eq]; rfl)).2.2
    rw [show (270 : Nat) = 269 + 1 by decide, hFLoEq 1 (by decide)] at h1; exact h1
  · have h1 := (hC16 1808 (fLo 269) (by rw [hC3Eq]; rfl)).2.2
    rw [show (269 : Nat) = 269 + 0 by decide, hFLoEq 0 (by decide)] at h1; exact h1
  · intro k hk hOut
    have hNone : lookupNat c3 (16 * k) = none := by
      rw [hC3Eq]
      exact lookupNat_none_of_all_prop (P := fun x => decide (1312 ≤ x ∧ x < 1824 ∧ x ≠ 1760 ∧ x ≠ 1792))
        (by simp only [List.all_cons, List.all_nil]; rfl)
        (by simp only [decide_eq_false_iff_not]; omega)
    rw [hCh fLo k rfl hNone hk, chunk16_eq_encodeLE loBs (16 * k) (by omega)]

private theorem b193_ops9_52 (ab0 zetasPtr ro1b0Ptr ro1c0Ptr : BitVec 64)
    (rv : Val) (v300 v299 : BitVec 128) :
    let bases0 : Nat → BitVec 64 := fun | 0 => ab0 | _ => 0#64
    let symMap93 : SymId → Option SymVal := fun
      | 33 => some (.val (.int .w64 (zetasPtr + 134#64)))
      | 34 => some (.val (.int .w64 ro1b0Ptr))
      | 35 => some (.val (.int .w64 ro1c0Ptr))
      | _ => none
    let envBefore9 : List SymVal :=
      [.val rv, .val (.int .w64 (ab0 + 1280#64)), .val (.v128 v300), .val (.int .w64 (ab0 + 4800#64)),
       .val (.int .w64 (ab0 + 1296#64)), .val (.v128 v299), .val (.int .w64 (ab0 + 4784#64)),
       .val (.int .w64 zetasPtr), .val (.int .w64 (ab0 + 2224#64)), .val (.int .w64 1536#64),
       .val (.int .w64 0#64), .val (.int .w64 (ab0 + 2224#64))]
    ∃ e93,
      stepMlKemOpsFast symMap93 spillAllocaMap (blk193.ops.drop 9) envBefore9 [] = some (e93, []) ∧
      ([11, 9, 4, 2, 0, 52, 28, 20, 23, 35, 51, 8, 7, 30, 26, 24, 32, 21, 18, 14, 16].map (symEnvGet e93)).map
        (SymVal.eval bases0) = phase5RowArgs ab0 zetasPtr ro1b0Ptr ro1c0Ptr 0 := by
  intro bases0 symMap93 envBefore9
  refine ⟨_, rfl, ?_⟩
  conv_lhs =>
    dsimp only [List.map, symEnvGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, evalCorePureOp, evalBinOp, argAt, Val.asInt, W.bits, envBefore9]
    simp only [symVal_eval_ptr, SymVal.eval, bases0, ↓reduceDIte, BitVec.or_zero, BitVec.add_zero,
      toNat_ofNat64, Nat.reduceMod, Nat.reduceAdd, fold_zext64_ofNat32, fold_inv_consts.1, fold_inv_consts.2.1,
      show BitVec.ofInt 64 0 = 0#64 by decide,
      show ab0 + 2224#64 + 16#64 = ab0 + 2240#64 by rw [BitVec.add_assoc]; rfl]
  rfl

private theorem encaps1V5_b193_to_b194 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {zetasPtr ro1b0Ptr ro1c0Ptr : BitVec 64} {loBs tail4816 : List (BitVec 8)} {e2 : Poly16}
    (hAb : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hSym33 : envCtx.symAddr 33 = zetasPtr + 134#64)
    (hSym34 : envCtx.symAddr 34 = ro1b0Ptr)
    (hSym35 : envCtx.symAddr 35 = ro1c0Ptr)
    (hMemset : Encaps1Memset1536Ok envCtx)
    (hLo : loBs.length = 4816) (hTail : tail4816.length = 12080)
    (hE2_30 : (loBs.drop 4784).take 16 = leBytes128 (PolyVec128 e2 ⟨30, by decide⟩))
    (hE2_31 : (loBs.drop 4800).take 16 = leBytes128 (PolyVec128 e2 ⟨31, by decide⟩))
    (hCont : ∀ stack2 : List (BitVec 8), stack2.length = 16896 →
      (stack2.drop 1280).take 16 = leBytes128 (PolyVec128 e2 ⟨31, by decide⟩) →
      (stack2.drop 1296).take 16 = leBytes128 (PolyVec128 e2 ⟨30, by decide⟩) →
      (stack2.drop 2224).take 1536 = List.replicate 1536 0#8 →
      stack2.take 1280 = loBs.take 1280 →
      (stack2.drop 1312).take 912 = (loBs.drop 1312).take 912 →
      (stack2.drop 3760).take 544 = (loBs.drop 3760).take 544 →
      stack2.drop 4816 = tail4816 →
      (ptsTo (ab 0) .full stack2 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896) post tailPost
          194 (phase5RowArgs (ab 0) zetasPtr ro1b0Ptr ro1c0Ptr 0) []) :
    (ptsTo (ab 0) .full (loBs ++ tail4816) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896) post tailPost
        193 [.int .w64 (ab 0 + 2224#64), .int .w64 0#64, .int .w64 1536#64,
             .int .w64 (ab 0 + 2224#64), .int .w64 zetasPtr] [] := by
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_encaps1Plan)
  have hPBlk : (promoteFn mlkemV5Encaps1_l1 (keptAllocaPlan 16896)).blocks[193]? =
      some (promoteBlock (keptAllocaPlan 16896) 193 blk193) :=
    promoteFn_blocks_getElem?_of_eq mlkemV5Encaps1_l1 (keptAllocaPlan 16896) 193 hBlk193
  have hPOps : (promoteBlock (keptAllocaPlan 16896) 193 blk193).ops =
      (blk193.ops.take 8).map PromotedOp.orig ++
        (.orig (.call 1 1 [10, 9, 8]) :: ((blk193.ops.drop 9).map PromotedOp.orig ++ [])) := by
    have hPlan : (promoteBlock (keptAllocaPlan 16896) 193 blk193).ops = blk193.ops.map PromotedOp.orig :=
      promoteBlock_ops_empty (keptAllocaPlan 16896) 193 blk193 rfl rfl
    have hSp : blk193.ops = blk193.ops.take 8 ++ (.call 1 1 [10, 9, 8] :: blk193.ops.drop 9) := by decide
    rw [hPlan, List.append_nil]
    conv_lhs => rw [hSp]
    rw [List.map_append, List.map_cons]
  have hPTerm : (promoteBlock (keptAllocaPlan 16896) 193 blk193).term = blk193.term := rfl
  simp only [evalPromotedBlockStep, hPBlk, hPOps, hPTerm]
  -- Step 1: ops 0..7 spill e2[30] -> 1296 and e2[31] -> 1280
  let bases0 : Nat → BitVec 64 := fun | 0 => ab 0 | _ => 0#64
  let fLo := fun k => word128OfBytesLE loBs (16 * k)
  let sb0 : List SymBuf := [{ base := ab 0, len := 4816, dq := .full, chunk16 := some fLo }]
  let sargs193 : List SymVal :=
    [.val (.int .w64 (ab 0 + 2224#64)), .val (.int .w64 0#64), .val (.int .w64 1536#64),
     .val (.int .w64 (ab 0 + 2224#64)), .val (.int .w64 zetasPtr)]
  have hSplit0 : (ptsTo (ab 0) .full (loBs ++ tail4816) ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full loBs] ∗ (ptsTo (ab 0 + 4816#64) .full tail4816 ∗ F)) := by
    rw [ptsTo_append (by simp [hLo, hTail]), hLo]; simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm
  refine AtomSep.Entails.trans hSplit0 ?_
  have hArgsEq : ([Val.int .w64 (ab 0 + 2224#64), Val.int .w64 0#64, Val.int .w64 1536#64,
      Val.int .w64 (ab 0 + 2224#64), Val.int .w64 zetasPtr]).reverse =
      sargs193.reverse.map (SymVal.eval bases0) := rfl
  rw [hArgsEq]
  have hStep8 : stepMlKemOpsFast spillSymMap spillAllocaMap (blk193.ops.take 8) sargs193.reverse sb0 =
      some ([.ptr 0 1280, .val (.v128 (fLo 300)), .ptr 0 4800,
             .ptr 0 1296, .val (.v128 (fLo 299)), .ptr 0 4784] ++ sargs193.reverse,
        [{ base := ab 0, len := 4816, dq := .full, chunk16 := some fLo,
           cache16 := [(1280, fLo 300), (1296, fLo 299)] }]) := rfl
  refine arm64WpFuncM_of_stepMlKemOpsFast
    (by intro j sb h; rcases j with _ | j <;> simp [sb0] at h; subst h; rfl)
    (by intro _ _ h; cases h)
    (by intro slot sv h; unfold spillAllocaMap at h; split at h <;> cases h; rfl)
    hStep8 (symBufsMatch_cons (symBuf_init_chunk16 hLo (by decide)) symBufsMatch_nil) fun m1 hM1 => ?_
  rcases symBufsMatch_cons_elim hM1 with ⟨b0, r0, rfl, h0, hNil⟩
  cases symBufsMatch_nil_elim hNil
  rcases h0 with ⟨lo1, rfl, hLo1, _, _, hC16, _, hCh⟩
  dsimp only at hLo1 hC16 hCh
  -- Step 2: op 8 = Op.call 1 1 [10, 9, 8] = memset(ab 0 + 2224, 0, 1536)
  dsimp only [evalPromotedOps, envGetList, envGet, List.map, sargs193,
    List.reverse, List.reverseAux, List.cons_append, List.nil_append, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [SymVal.eval, bases0]
  let uOld := (lo1.drop 2224).take 1536
  have hUOldLen : uOld.length = 1536 := by simp [uOld, List.length_take, List.length_drop, hLo1]
  rcases hMemset uOld hUOldLen with ⟨spec, hCall, hSpecPre, hSpecPost⟩
  have hDstBnd : (ab 0 + 2224#64).toNat + 1536 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [show 2224 % 2 ^ 64 = 2224 by decide]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  let Fcall : SepProp :=
    ptsTo (ab 0) .full (lo1.take 2224) ∗ ptsTo (ab 0 + 3760#64) .full (lo1.drop 3760) ∗
    ptsTo (ab 0 + 4816#64) .full tail4816 ∗ F
  refine arm64WpFuncM_call spec hCall (F := Fcall) ?_ fun rets => ?_
  · have hL : (interpBufMem arm64V4Arch.logic [.init (ab 0) .full lo1] ∗ (ptsTo (ab 0 + 4816#64) .full tail4816 ∗ F)) =
        (ptsTo (ab 0 + 2224#64) .full uOld ∗ Fcall) := by
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
      rw [ptsTo_full_split_mid (off := 2224) (len := 1536) (by omega) (by omega)]
      dsimp only [Fcall, uOld]; sep_perm
    rw [hL]
    exact AtomSep.sepConj_mono (hSpecPre (ab 0 + 2224#64) hDstBnd) AtomSep.Entails.rfl
  · refine AtomSep.Entails.trans (AtomSep.sepConj_mono AtomSep.Entails.rfl (hSpecPost (ab 0 + 2224#64) rets)) ?_
    have hPull : (Fcall ∗ (ptsTo (ab 0 + 2224#64) .full (List.replicate 1536 0#8) ∗ ⌜∃ rv, rets = [rv]⌝)) =
        (⌜∃ rv, rets = [rv]⌝ ∗ (ptsTo (ab 0 + 2224#64) .full (List.replicate 1536 0#8) ∗ Fcall)) := by sep_perm
    rw [hPull]
    refine AtomSep.pure_sepConj_elim_left fun ⟨rv, hRets⟩ => ?_
    subst hRets
    let lo2 := lo1.take 2224 ++ List.replicate 1536 0#8 ++ lo1.drop 3760
    let stack2 := lo2 ++ tail4816
    have hLo2Len : lo2.length = 4816 := by
      simp only [lo2, List.length_append, List.length_take, List.length_drop, List.length_replicate, hLo1]; omega
    have hStack2Len : stack2.length = 16896 := by simp only [stack2, List.length_append, hLo2Len, hTail]
    have hRejoin2 : (ptsTo (ab 0 + 2224#64) .full (List.replicate 1536 0#8) ∗ Fcall) ⊢
        (interpBufMem arm64V4Arch.logic [] ∗ (ptsTo (ab 0) .full stack2 ∗ F)) := by
      dsimp only [Fcall]; simp only [interpBufMem_arm64_nil]
      have hLo2Pts := ptsTo_full_join_mid (base := ab 0) (pre := lo1.take 2224) (mid := List.replicate 1536 0#8)
        (suf := lo1.drop 3760) (off := 2224) (len := 1536) (List.length_take_of_le (by omega))
        (List.length_replicate)
        (by rw [List.length_take_of_le (by omega), List.length_replicate, List.length_drop, hLo1]
            exact Nat.le_trans (Nat.add_le_add_left (by decide) _) hAb)
      have hS2Pts : (ptsTo (ab 0) .full lo2 ∗ ptsTo (ab 0 + 4816#64) .full tail4816) =
          ptsTo (ab 0) .full stack2 := by
        conv_rhs => rw [show stack2 = lo2 ++ tail4816 from rfl, ptsTo_append (by rw [hLo2Len, hTail]; decide), hLo2Len]
      have hPerm : (ptsTo (ab 0 + 2224#64) .full (List.replicate 1536 0#8) ∗
          (ptsTo (ab 0) .full (lo1.take 2224) ∗ ptsTo (ab 0 + 3760#64) .full (lo1.drop 3760) ∗
           ptsTo (ab 0 + 4816#64) .full tail4816 ∗ F)) =
        (((ptsTo (ab 0) .full (lo1.take 2224) ∗ ptsTo (ab 0 + 2224#64) .full (List.replicate 1536 0#8) ∗
           ptsTo (ab 0 + 3760#64) .full (lo1.drop 3760)) ∗ ptsTo (ab 0 + 4816#64) .full tail4816) ∗ F) := by sep_perm
      rw [hPerm, hLo2Pts, hS2Pts]; sep_perm
    refine AtomSep.Entails.trans hRejoin2 ?_
    -- Step 3: ops 9..52 (44 pure ops on empty BufMem) -> b194 with exact row-0 args!
    let symMap93 : SymId → Option SymVal := fun
      | 33 => some (.val (.int .w64 (zetasPtr + 134#64)))
      | 34 => some (.val (.int .w64 ro1b0Ptr))
      | 35 => some (.val (.int .w64 ro1c0Ptr))
      | _ => none
    let envBefore9 : List SymVal :=
      [.val rv, .val (.int .w64 (ab 0 + 1280#64)), .val (.v128 (fLo 300)), .val (.int .w64 (ab 0 + 4800#64)),
       .val (.int .w64 (ab 0 + 1296#64)), .val (.v128 (fLo 299)), .val (.int .w64 (ab 0 + 4784#64)),
       .val (.int .w64 zetasPtr), .val (.int .w64 (ab 0 + 2224#64)), .val (.int .w64 1536#64),
       .val (.int .w64 0#64), .val (.int .w64 (ab 0 + 2224#64))]
    have hEnv9Eq : (rv :: [Val.int .w64 (ab 0 + 1280#64), Val.v128 (fLo 300), Val.int .w64 (ab 0 + 4800#64),
        Val.int .w64 (ab 0 + 1296#64), Val.v128 (fLo 299), Val.int .w64 (ab 0 + 4784#64),
        Val.int .w64 zetasPtr, Val.int .w64 (ab 0 + 2224#64), Val.int .w64 1536#64,
        Val.int .w64 0#64, Val.int .w64 (ab 0 + 2224#64)]) = envBefore9.map (SymVal.eval bases0) := rfl
    dsimp only [List.reverseAux, List.cons_append, List.nil_append]
    rw [hEnv9Eq]
    rcases b193_ops9_52 (ab 0) zetasPtr ro1b0Ptr ro1c0Ptr rv (fLo 300) (fLo 299) with ⟨e93, hAll9, hArgs194⟩
    refine arm64WpFuncM_of_stepMlKemOpsFast
      (by intro _ _ h; cases h)
      (by intro s sv h; split at h <;> cases h <;> simp [SymVal.eval, hSym33, hSym34, hSym35])
      (by intro slot sv h; unfold spillAllocaMap at h; split at h <;> cases h; rfl)
      hAll9 symBufsMatch_nil fun m2 hM2 => ?_
    cases symBufsMatch_nil_elim hM2
    simp only [evalPromotedOps, evalPromotedTerm, blk193_term, envGetList_map_symVal, bases0,
      hArgs194, arm64WpFuncM_ret]
    have hUnpack : (interpBufMem arm64V4Arch.logic [] ∗ (ptsTo (ab 0) .full stack2 ∗ F)) =
        (ptsTo (ab 0) .full stack2 ∗ F) := by simp only [interpBufMem_arm64_nil]; sep_perm
    rw [hUnpack]
    have hE31 : fLo 300 = PolyVec128 e2 ⟨31, by decide⟩ :=
      word128OfBytesLE_eq_of_chunk16 (by omega) (by simpa [show (16 * 300 : Nat) = 4800 by decide] using hE2_31)
    have hE30 : fLo 299 = PolyVec128 e2 ⟨30, by decide⟩ :=
      word128OfBytesLE_eq_of_chunk16 (by omega) (by simpa [show (16 * 299 : Nat) = 4784 by decide] using hE2_30)
    have hSpl := drop_take_of_splice (bs := lo1) (mid := List.replicate 1536 0#8) (off := 2224) (len := 1536)
      (by omega) List.length_replicate
    refine hCont stack2 hStack2Len ?_ ?_ ?_ ?_ ?_ ?_ (List.drop_left' hLo2Len)
    · have h1 := hSpl.2.2.1 1280 16 (by omega)
      have h2 := (hC16 1280 (fLo 300) rfl).2.2
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hLo2Len]),
        h1, h2, hE31]; rfl
    · have h1 := hSpl.2.2.1 1296 16 (by omega)
      have h2 := (hC16 1296 (fLo 299) rfl).2.2
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hLo2Len]),
        h1, h2, hE30]; rfl
    · rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hLo2Len])]
      exact hSpl.2.1
    · rw [List.take_append_of_le_length (by omega)]
      have hT : lo2.take 1280 = lo1.take 1280 := by
        have hT0 := hSpl.2.2.1 0 1280 (by omega)
        rw [List.drop_zero, List.drop_zero] at hT0; exact hT0
      rw [hT]
      refine list_eq_of_chunks16 (n := 80) (by simp [hLo1]) (by simp [hLo]) fun k hk => ?_
      have hLk : ((lo1.take 1280).drop (16 * k)).take 16 = (lo1.drop (16 * k)).take 16 := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      have hRk : ((loBs.take 1280).drop (16 * k)).take 16 = (loBs.drop (16 * k)).take 16 := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      rw [hLk, hRk, hCh fLo k rfl (by simp [lookupNat, show Nat.beq 1280 (16 * k) = false from Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega,
        show Nat.beq 1296 (16 * k) = false from Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega]) (by omega),
        chunk16_eq_encodeLE loBs (16 * k) (by omega)]
    · rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hLo2Len]),
        hSpl.2.2.1 1312 912 (by omega)]
      refine take16_mul_eq_of_chunks 57 1312 (by omega) (by omega) fun j hj => ?_
      have hP := hCh fLo (82 + j) rfl (by simp [lookupNat,
        show Nat.beq 1280 (16 * (82 + j)) = false from Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega,
        show Nat.beq 1296 (16 * (82 + j)) = false from Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega]) (by omega)
      dsimp only [fLo] at hP; rw [show 16 * (82 + j) = 1312 + 16 * j by omega] at hP
      rw [hP, chunk16_eq_encodeLE loBs (1312 + 16 * j) (by omega)]
    · rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hLo2Len]),
        hSpl.2.2.2 3760 544 (by omega)]
      refine take16_mul_eq_of_chunks 34 3760 (by omega) (by omega) fun j hj => ?_
      have hP := hCh fLo (235 + j) rfl (by simp [lookupNat,
        show Nat.beq 1280 (16 * (235 + j)) = false from Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega,
        show Nat.beq 1296 (16 * (235 + j)) = false from Bool.eq_false_iff.mpr fun h => by have := Nat.beq_eq.mp h; omega]) (by omega)
      dsimp only [fLo] at hP; rw [show 16 * (235 + j) = 3760 + 16 * j by omega] at hP
      rw [hP, chunk16_eq_encodeLE loBs (3760 + 16 * j) (by omega)]

/-! ### 6D. Exported Phase 5 Headline Theorem (`b192..b230 -> b231`) -/

private theorem e2RevBytesFrom_eq_chunks (vecs : Fin 32 → BitVec 128) (bs : List (BitVec 8))
    (hLen : bs.length = 464)
    (hCh : ∀ i : Fin 29, (bs.drop (16 * i.val)).take 16 = leBytes128 (vecs ⟨31 - i.val, by omega⟩)) :
    bs = e2RevBytesFrom vecs 29 := by
  refine list_eq_of_chunks16 (n := 29) hLen (by simp [e2RevBytesFrom_length]) fun k hk => ?_
  rw [hCh ⟨k, hk⟩]
  have hRec : ∀ (n m : Nat), m < n → n ≤ 29 →
      ((e2RevBytesFrom vecs n).drop (16 * m)).take 16 = leBytes128 (vecs ⟨(2 + n - m) % 32, Nat.mod_lt _ (by decide)⟩) := by
    intro n; induction n with
    | zero => intro m hm; omega
    | succ n' ih =>
      intro m hm hle
      dsimp only [e2RevBytesFrom]
      cases m with
      | zero =>
        rw [Nat.mul_zero, List.drop_zero, List.take_left' (AtomSep.length_leBytes128 _)]
        congr 2; ext; simp [Nat.add_comm]
      | succ m' =>
        rw [show 16 * (m' + 1) = 16 + 16 * m' by omega, ← List.drop_drop,
          List.drop_left' (AtomSep.length_leBytes128 _)]
        have h := ih m' (by omega) (by omega)
        simpa [show 2 + (n' + 1) - (m' + 1) = 2 + n' - m' by omega] using h
  rw [hRec 29 k hk (by decide)]
  congr 2; ext; simp only [show 2 + 29 - k = 31 - k by omega, Nat.mod_eq_of_lt (by omega : 31 - k < 32)]

/-- Complete ProofLib V5 verification of **Wave 4A Phase 5** (`b192..b230` -> `b231`) of
    `mlkem768::incremental::encapsulate1_serialized`:
    - Entry `b192` takes 1 argument `[.int .w64 zetasPtr]` (the base address of `zetaAtom`).
    - Spills `e2` (`alloca 0 + [0x10d0..0x12d0)`) to `e2SpillSlots` at `[0x500..0x720)` (leaving
      the two 16-byte gaps `0x6e0` and `0x700` untouched).
    - Zeroes `u[0..2]` at `[0x8b0..0xeb0)` via external `memset` (`sym 1, ccId 1`).
    - Computes all 3 rows `u[i] = encaps1Phase5U (aT i 0) (aT i 1) (aT i 2) (rHat 0) (rHat 1) (rHat 2) (e1 i)`
      at `[0x8b0..0xeb0)` and arrives at `b231 [] []`.
    - Preserves byte-for-byte every unwritten range of the 16,896-byte `alloca 0` frame:
      `[0x0000..0x0500)`, `[0x06e0..0x06f0)`, `[0x0700..0x0710)`, `[0x0eb0..0x10d0)`, and `[0x12d0..0x4200)`. -/
theorem encaps1V5_phase5_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {zetasPtr ro1b0Ptr ro1c0Ptr : BitVec 64} {stack : List (BitVec 8)}
    {aT : Fin 3 → Fin 3 → Poly16} {rHat e1 : Fin 3 → Poly16} {e2 : Poly16}
    (hAb : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hSym33 : envCtx.symAddr 33 = zetasPtr + 134#64)
    (hSym34 : envCtx.symAddr 34 = ro1b0Ptr)
    (hSym35 : envCtx.symAddr 35 = ro1c0Ptr)
    (hMemset : Encaps1Memset1536Ok envCtx)
    (hStackLen : stack.length = 16896)
    (hAT : ∀ i j : Fin 3, (stack.drop (0x1ad0 + 1536 * i.val + 512 * j.val)).take 512 = poly16VecBytes (aT i j))
    (hRHat : ∀ j : Fin 3, (stack.drop (0x30c0 + 512 * j.val)).take 512 = poly16VecBytes (rHat j))
    (hE1 : ∀ i : Fin 3, (stack.drop (0x36c0 + 512 * i.val)).take 512 = poly16VecBytes (e1 i))
    (hE2 : (stack.drop 0x10d0).take 512 = poly16VecBytes e2)
    (hCont : ∀ stack' : List (BitVec 8), stack'.length = 16896 →
      -- Exact e2 spill matching `Encaps1Defs.e2SpillSlots`:
      (stack'.drop 0x500).take 464 = e2RevBytesFrom (PolyVec128 e2) 29 →
      (stack'.drop 0x6d0).take 16 = leBytes128 (PolyVec128 e2 ⟨2, by decide⟩) →
      (stack'.drop 0x6f0).take 16 = leBytes128 (PolyVec128 e2 ⟨1, by decide⟩) →
      (stack'.drop 0x710).take 16 = leBytes128 (PolyVec128 e2 ⟨0, by decide⟩) →
      -- Exact u[0..2] output:
      (∀ i : Fin 3, (stack'.drop (0x8b0 + 512 * i.val)).take 512 =
        poly16VecBytes (encaps1Phase5U (aT i 0) (aT i 1) (aT i 2) (rHat 0) (rHat 1) (rHat 2) (e1 i))) →
      -- Exact preserved unwritten ranges of `alloca 0` (`16896` B):
      stack'.take 0x500 = stack.take 0x500 →
      (stack'.drop 0x6e0).take 16 = (stack.drop 0x6e0).take 16 →
      (stack'.drop 0x700).take 16 = (stack.drop 0x700).take 16 →
      (stack'.drop 0xeb0).take 544 = (stack.drop 0xeb0).take 544 →
      stack'.drop 0x12d0 = stack.drop 0x12d0 →
      (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr .discarded zetaAtom.bytes ∗
       ptsTo ro1b0Ptr .discarded (leBytes128 0x01000100050405040302030207060706#128) ∗
       ptsTo ro1c0Ptr .discarded (leBytes128 0x01000100010001000302030203020302#128) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896) post tailPost 231 [] []) :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr .discarded zetaAtom.bytes ∗
     ptsTo ro1b0Ptr .discarded (leBytes128 0x01000100050405040302030207060706#128) ∗
     ptsTo ro1c0Ptr .discarded (leBytes128 0x01000100010001000302030203020302#128) ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896) post tailPost
        192 [.int .w64 zetasPtr] [] := by
  let lo0 := stack.take 4816; let tail0 := stack.drop 4816
  have hLo0Len : lo0.length = 4816 := List.length_take_of_le (by omega)
  have hTail0Len : tail0.length = 12080 := by simp [tail0, List.length_drop, hStackLen]
  have hE2Lo0 : (lo0.drop 4304).take 512 = poly16VecBytes e2 := by
    simpa [lo0, List.drop_take, List.take_take] using hE2
  let FRo : SepProp :=
    ptsTo zetasPtr .discarded zetaAtom.bytes ∗
    ptsTo ro1b0Ptr .discarded (leBytes128 cst1b0Val) ∗
    ptsTo ro1c0Ptr .discarded (leBytes128 cst1c0Val) ∗ F
  have hPre192 : (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr .discarded zetaAtom.bytes ∗
      ptsTo ro1b0Ptr .discarded (leBytes128 0x01000100050405040302030207060706#128) ∗
      ptsTo ro1c0Ptr .discarded (leBytes128 0x01000100010001000302030203020302#128) ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full lo0] ∗ (ptsTo (ab 0 + 4816#64) .full tail0 ∗ FRo)) := by
    rw [ptsTo_full_split_prefix (n := 4816) (by omega) (by omega)]
    dsimp only [FRo, cst1b0Val, cst1c0Val]; simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm
  refine AtomSep.Entails.trans hPre192 ?_
  have hReach192 : BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase
      (fun out m' => ∃ lo1 : List (BitVec 8), lo1.length = 4816 ∧
        (∀ i : Fin 27, (lo1.drop (1312 + 16 * i.val)).take 16 = leBytes128 (PolyVec128 e2 ⟨29 - i.val, by omega⟩)) ∧
        (lo1.drop 1744).take 16 = leBytes128 (PolyVec128 e2 ⟨2, by decide⟩) ∧
        (lo1.drop 1776).take 16 = leBytes128 (PolyVec128 e2 ⟨1, by decide⟩) ∧
        (lo1.drop 1808).take 16 = leBytes128 (PolyVec128 e2 ⟨0, by decide⟩) ∧
        (∀ k, 16 * k + 16 ≤ 4816 → (16 * k < 1312 ∨ 16 * k = 1760 ∨ 16 * k = 1792 ∨ 1824 ≤ 16 * k) →
          (lo1.drop (16 * k)).take 16 = (lo0.drop (16 * k)).take 16) ∧
        out = .jump 193 [.int .w64 (ab 0 + 2224#64), .int .w64 0#64, .int .w64 1536#64,
                         .int .w64 (ab 0 + 2224#64), .int .w64 zetasPtr] [] ∧
        m' = [.init (ab 0) .full lo1])
      192 [.int .w64 zetasPtr] [] [.init (ab 0) .full lo0] arm64BufRawSem :=
    spill_b192_to_b193 hLo0Len hE2Lo0 fun lo1 h1 h2 h3 h4 h5 h6 =>
      BufReachesAux.done _ _ _ _ ⟨lo1, h1, h2, h3, h4, h5, h6, rfl, rfl⟩
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_encaps1Plan
    (bufReaches_keptAllocaPlan hReach192)
    (fun nb nvs nrs m1 hStop => ?_)
    (fun _ _ _ hStop => by rcases hStop with ⟨_, _, _, _, _, _, _, hEq, _⟩; cases hEq)
  rcases hStop with ⟨lo1, hLo1Len, hSp27, hSp2, hSp1, hSp0, hLo1Pres, hJmp, rfl⟩
  injection hJmp with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
  have hJoin193 : (interpBufMem arm64V4Arch.logic [.init (ab 0) .full lo1] ∗
      (ptsTo (ab 0 + 4816#64) .full tail0 ∗ FRo)) ⊢
      (ptsTo (ab 0) .full (lo1 ++ tail0) ∗ FRo) := by
    simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
    rw [ptsTo_append (by simp [hLo1Len, hTail0Len]), hLo1Len]; sep_perm
  refine AtomSep.Entails.trans hJoin193 ?_
  have hE30 : (lo1.drop 4784).take 16 = leBytes128 (PolyVec128 e2 ⟨30, by decide⟩) := by
    have hp := hLo1Pres 299 (by decide) (Or.inr (Or.inr (Or.inr (by decide))))
    have h0 := word128_of_slice512 (by omega) hE2Lo0 (j := 30) (by decide)
    have h1 := chunk16_eq_encodeLE lo0 4784 (by omega)
    rw [show (16 * 299 : Nat) = 4784 by decide] at hp
    rw [hp, h1, encodeLE_w128_eq]; simpa [show 4304 + 16 * 30 = 4784 by decide] using congrArg leBytes128 h0
  have hE31 : (lo1.drop 4800).take 16 = leBytes128 (PolyVec128 e2 ⟨31, by decide⟩) := by
    have hp := hLo1Pres 300 (by decide) (Or.inr (Or.inr (Or.inr (by decide))))
    have h0 := word128_of_slice512 (by omega) hE2Lo0 (j := 31) (by decide)
    have h1 := chunk16_eq_encodeLE lo0 4800 (by omega)
    rw [show (16 * 300 : Nat) = 4800 by decide] at hp
    rw [hp, h1, encodeLE_w128_eq]; simpa [show 4304 + 16 * 31 = 4800 by decide] using congrArg leBytes128 h0
  refine encaps1V5_b193_to_b194 hAb hSym33 hSym34 hSym35 hMemset hLo1Len hTail0Len hE30 hE31
    fun stack2 hSt2Len hS2_31 hS2_30 hS2U0 hS2T1280 hS2M1312 hS2M3760 hS2D4816 => ?_
  have hDropEq2 : ∀ {off len : Nat}, 4816 ≤ off → (stack2.drop off).take len = (stack.drop off).take len := by
    intro off len hge
    have := congrArg (fun l => (l.drop (off - 4816)).take len) hS2D4816
    simpa [tail0, List.drop_drop, show 4816 + (off - 4816) = off by omega] using this
  dsimp only [FRo]
  refine encaps1V5_rows012_ok hAb hSym33 hSym34 hSym35 hSt2Len hS2U0
    (fun i j => (hDropEq2 (by omega)).trans (hAT i j))
    (fun j => (hDropEq2 (by omega)).trans (hRHat j))
    (fun i => (hDropEq2 (by omega)).trans (hE1 i))
    fun stack' hSt'Len hT1824 hUOut hM3760 hD4816 => ?_
  have hSubTake : ∀ {a b : Nat}, a + b ≤ 1824 → (stack'.drop a).take b = (stack2.drop a).take b := by
    intro a b hab
    have := congrArg (fun l => (l.drop a).take b) hT1824
    simpa [List.drop_take, List.take_take, show min b (1824 - a) = b by omega] using this
  have hSub1312 : ∀ {a b : Nat}, 1312 ≤ a → a + b ≤ 2224 → (stack2.drop a).take b = (lo1.drop a).take b := by
    intro a b ha hb
    have := congrArg (fun l => (l.drop (a - 1312)).take b) hS2M1312
    simpa [List.drop_drop, List.drop_take, List.take_take, show 1312 + (a - 1312) = a by omega,
      show min b (912 - (a - 1312)) = b by omega] using this
  have hRev29 : (stack'.drop 0x500).take 464 = e2RevBytesFrom (PolyVec128 e2) 29 := by
    refine e2RevBytesFrom_eq_chunks _ _ (by simp [List.length_take, List.length_drop, hSt'Len]) fun i => ?_
    rw [List.drop_take, List.drop_drop, List.take_take, show min 16 (464 - 16 * i.val) = 16 by omega]
    rcases i with ⟨i, hi⟩
    dsimp only
    match i, hi with
    | 0, _ => rw [show (0x500 + 16 * 0 : Nat) = 0x500 by decide, hSubTake (a := 0x500) (b := 16) (by decide)]; exact hS2_31
    | 1, _ => rw [show (0x500 + 16 * 1 : Nat) = 0x510 by decide, hSubTake (a := 0x510) (b := 16) (by decide)]; exact hS2_30
    | k + 2, hk =>
      rw [show 0x500 + 16 * (k + 2) = 1312 + 16 * k by omega,
        hSubTake (a := 1312 + 16 * k) (b := 16) (by omega),
        hSub1312 (a := 1312 + 16 * k) (b := 16) (by omega) (by omega)]
      simpa [show 31 - (k + 2) = 29 - k by omega] using hSp27 ⟨k, by omega⟩
  have hTake1280 : stack'.take 0x500 = stack.take 0x500 := by
    have h1 : stack'.take 1280 = stack2.take 1280 := by
      simpa [List.drop_zero] using hSubTake (a := 0) (b := 1280) (by decide)
    rw [h1, hS2T1280]
    have h2 : stack.take 1280 = lo0.take 1280 := by simp [lo0, List.take_take]
    rw [h2]
    refine list_eq_of_chunks16 (n := 80) (by simp [hLo1Len]) (by simp [hLo0Len]) fun k hk => ?_
    have hLk : ((lo1.take 1280).drop (16 * k)).take 16 = (lo1.drop (16 * k)).take 16 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have hRk : ((lo0.take 1280).drop (16 * k)).take 16 = (lo0.drop (16 * k)).take 16 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [hLk, hRk]; exact hLo1Pres k (by omega) (Or.inl (by omega))
  have hGap1 : (stack'.drop 0x6e0).take 16 = (stack.drop 0x6e0).take 16 := by
    rw [hSubTake (a := 0x6e0) (b := 16) (by decide), hSub1312 (a := 0x6e0) (b := 16) (by decide) (by decide)]
    have hp := hLo1Pres 110 (by decide) (Or.inr (Or.inl (by decide)))
    simpa [lo0, List.drop_take, List.take_take] using hp
  have hGap2 : (stack'.drop 0x700).take 16 = (stack.drop 0x700).take 16 := by
    rw [hSubTake (a := 0x700) (b := 16) (by decide), hSub1312 (a := 0x700) (b := 16) (by decide) (by decide)]
    have hp := hLo1Pres 112 (by decide) (Or.inr (Or.inr (Or.inl (by decide))))
    simpa [lo0, List.drop_take, List.take_take] using hp
  have hMid544 : (stack'.drop 0xeb0).take 544 = (stack.drop 0xeb0).take 544 := by
    rw [hM3760, hS2M3760]
    refine take16_mul_eq_of_chunks 34 3760 (by omega) (by omega) fun j hj => ?_
    have hp := hLo1Pres (235 + j) (by omega) (Or.inr (Or.inr (Or.inr (by omega))))
    simpa [lo0, List.drop_take, List.take_take, show 16 * (235 + j) = 3760 + 16 * j by omega,
      show min 16 (4816 - (3760 + 16 * j)) = 16 by omega] using hp
  have hTailAll : stack'.drop 0x12d0 = stack.drop 0x12d0 := hD4816.trans hS2D4816
  exact hCont stack' hSt'Len hRev29
    ((hSubTake (a := 0x6d0) (b := 16) (by decide)).trans ((hSub1312 (a := 0x6d0) (b := 16) (by decide) (by decide)).trans hSp2))
    ((hSubTake (a := 0x6f0) (b := 16) (by decide)).trans ((hSub1312 (a := 0x6f0) (b := 16) (by decide) (by decide)).trans hSp1))
    ((hSubTake (a := 0x710) (b := 16) (by decide)).trans ((hSub1312 (a := 0x710) (b := 16) (by decide) (by decide)).trans hSp0))
    hUOut hTake1280 hGap1 hGap2 hMid544 hTailAll

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5DotInvNtt
