/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5Encaps2DecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase

/-!
# ProofLib V5 Tier-1 Phase 4 Proof for `mlkem768::incremental::encapsulate2`

Pure Tier-1 `BufFuncMReaches` / `BufReaches` proof (zero separation logic) covering the
call-free tail of `mlkemV5Encaps2_l1`:
1. `b51` post-`memcpy` (`ops.drop 28`) → `b52` (`P9` loop × 16): computes
   `vPoly = vPolyOf inv err2 msgPoly` in place at `stack[0xd70..0xf70]`.
2. `b53..b54` (`P10` loop × 16): computes `compress_4` + `serialize_4` of `vPoly` into
   `stack[0x8f0..0x970]` (`128` bytes = `neonCompressSerialize4 vPoly`).
3. `b55`: copies `128` bytes from `stack[0x8f0..0x970]` into `sret` (`buf 0`, `sretPtr`)
   and executes `Term.ret []`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2V5Compress

public section

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open AtomSep (Dfrac)
open AtomSep.Pure (leBytes128_length leBytes128_word128OfBytesLE word128OfBytesLE_leBytes128)
open CryptoGames.MLKEM (Poly16 bytesToPoly16 byteDecodeRaw decodeAndDecompress
  neonPolyNttMul16 neonInvNttMontgomery16 neonMontgomeryMul16 neonMontgomeryReduce16
  neonBarrettReduce16 neonCompressSerialize4 mlkem768Encaps2List)
open GeneratedLean.VDec.MlKemV5Encaps2Decomp (mlkemV5Encaps2_l1)
open ProofLib.V4 (Val evalBinOp bvInsertBits envGet envGetList)
open ProofLib.Core.V5 (BufCell BufMem BufFuncMReaches BufReaches StepOutcome
  Mem2RegPlan PromotedOp promoteFn evalPromotedOps evalPromotedTerm)
open ProofLib.Arm64.V5 (arm64BufRawSem)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (cst3bb0Vec poly16ToBytes
  poly16ToBytes_length word128_eq_polyVec128 polyVec128_bytesToPoly16_poly16ToBytes
  serialize4_gpr_pack_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (SymVal SymBuf SymBufsMatch
  symBases symBases_agree symBufsMatch_nil symBufsMatch_cons symBufsMatch_nil_elim
  symBufsMatch_cons_elim stepMlKemOps symEnvGet lookupNat
  bufFuncMReaches_of_stepMlKemOps bufReaches_br_of_stepMlKemOps
  bufReaches_condBr_of_stepMlKemOps bufReaches_ret_of_stepMlKemOps)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane32 pack4x32 dup8x16
  ext_lane16 ext_lane32 lane32_pack4x32 lane16_dup8x16 PolyVec128 lane16_polyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h simdSub8h
  simdMul8h simdMla8h simdSqdmulh8h simdSqdmulh4s simdSshr8h simdUshl8h simdCmltZero8h
  simdExt16b simdTrn1_8h lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h
  lane16_simdMla8h lane16_simdSqdmulh8h lane16_simdSshr8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (neonCompress8h
  lane16_neonCompress8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (simdAddv4h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow (neonSerialize4Bytes
  neonCompressSerialize4_eq_flatten)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (simdAdd4s simdShl4s simdUshr4s dup4x32
  lane32_simdAdd4s lane32_simdShl4s lane32_simdUshr4s)

/-! ## 1. Pure Byte-Slice & NEON Arithmetic Lemmas -/

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hEq : Nat.beq a b with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hEq) h

private theorem val_encodeLE_w128_eq (v : BitVec 128) : Val.encodeLE .w128 (.v128 v) = leBytes128 v := by
  simp only [Val.encodeLE, leBytes128]

private theorem val_encodeLE_w64_eq (v : BitVec 64) : Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := by
  simp only [Val.encodeLE, leBytes64]

private theorem slice16_eq_encodeLE_word128 (bs : List (BitVec 8)) (off : Nat) (hLt : off + 16 ≤ bs.length) :
    (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 (word128OfBytesLE bs off)) := by
  rw [val_encodeLE_w128_eq, ← leBytes128_word128OfBytesLE hLt]

private theorem drop_take_sub (bs : List (BitVec 8)) (a b n m : Nat) (h : b + m ≤ n) :
    (((bs.drop a).take n).drop b).take m = (bs.drop (a + b)).take m := by
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

private theorem word128_of_slice16_eq {bs : List (BitVec 8)} {off : Nat} {v : BitVec 128}
    (hLt : off + 16 ≤ bs.length) (h : (bs.drop off).take 16 = leBytes128 v) :
    word128OfBytesLE bs off = v := by
  have h1 : leBytes128 (word128OfBytesLE bs off) = leBytes128 v := by
    rw [leBytes128_word128OfBytesLE hLt]; exact h
  simpa [word128OfBytesLE_leBytes128] using congrArg (fun l => word128OfBytesLE l 0) h1

private theorem poly16_chunk16_eq (stack : List (BitVec 8)) (baseOff : Nat) (p : Poly16)
    (hSl : (stack.drop baseOff).take 512 = poly16ToBytes p) (j : Nat) (hj : j < 32) :
    word128OfBytesLE stack (baseOff + 16 * j) = PolyVec128 p ⟨j, hj⟩ := by
  have hStackLen : baseOff + 512 ≤ stack.length := by
    have h1 := congrArg List.length hSl; rw [List.length_take, List.length_drop, poly16ToBytes_length] at h1; omega
  have hSub : (stack.drop (baseOff + 16 * j)).take 16 = leBytes128 (word128OfBytesLE (poly16ToBytes p) (16 * j)) := by
    rw [leBytes128_word128OfBytesLE (by rw [poly16ToBytes_length]; omega), ← hSl,
        drop_take_sub stack baseOff (16 * j) 512 16 (by omega)]
  rw [word128_of_slice16_eq (by omega) hSub, word128_eq_polyVec128 (poly16ToBytes p) ⟨j, hj⟩,
      polyVec128_bytesToPoly16_poly16ToBytes]

private theorem list_eq_of_chunks (bs cs : List (BitVec 8)) (k n : Nat)
    (hb : bs.length = n * k) (hc : cs.length = n * k)
    (hChunk : ∀ j < n, (bs.drop (k * j)).take k = (cs.drop (k * j)).take k) : bs = cs := by
  refine List.ext_getElem (by omega) fun i hi1 hi2 => ?_
  by_cases hk : k = 0
  · subst hk; omega
  · have hq : i / k < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hr : i % k < k := Nat.mod_lt i (Nat.pos_of_ne_zero hk)
    have hEq := congrArg (fun l => l[i % k]?) (hChunk (i / k) hq)
    have hPos : k * (i / k) + i % k = i := Nat.div_add_mod i k
    rw [List.getElem?_take_of_lt hr, List.getElem?_take_of_lt hr, List.getElem?_drop, List.getElem?_drop,
        hPos, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hEq
    exact Option.some.inj hEq

private theorem flatten_chunks8_slice (chunks : Nat → List (BitVec 8))
    (hLen : ∀ j < 16, (chunks j).length = 8) :
    ((List.range 16).map chunks).flatten.length = 128 ∧
    ∀ j < 16, ((((List.range 16).map chunks).flatten).drop (8 * j)).take 8 = chunks j := by
  have hAux : ∀ m ≤ 16, (((List.range m).map chunks).flatten).length = 8 * m ∧
      ∀ j < m, ((((List.range m).map chunks).flatten).drop (8 * j)).take 8 = chunks j := by
    intro m hm; induction m with
    | zero => exact ⟨rfl, fun _ hj => by omega⟩
    | succ m ih =>
        have ⟨hL, hS⟩ := ih (by omega)
        rw [List.range_succ, List.map_append, List.flatten_append]
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
        have hcm : (chunks m).length = 8 := hLen m (by omega)
        refine ⟨by rw [List.length_append, hL, hcm]; omega, fun j hj => ?_⟩
        by_cases hjm : j < m
        · rw [List.drop_append_of_le_length (by omega),
              List.take_append_of_le_length (by rw [List.length_drop, hL]; omega)]; exact hS j hjm
        · have hjeq : j = m := by omega
          subst j
          rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
              List.nil_append, List.take_of_length_le (by omega)]
  exact hAux 16 (Nat.le_refl 16)

/-- Combined ciphertext `v` polynomial: `barrett(montMul(inv, 1441) + (err2 + msgPoly))`. -/
@[expose] def vPolyOf (inv err2 msgPoly : Poly16) : Poly16 :=
  Array.ofFn (n := 256) fun ⟨i, _⟩ =>
    let normal := neonMontgomeryMul16 (inv.getD i 0#16) 1441#16
    let sum1 := err2.getD i 0#16 + msgPoly.getD i 0#16
    neonBarrettReduce16 (normal + sum1)

private def polyPairFn (p : Poly16) (c : Nat) : BitVec 128 × BitVec 128 :=
  (PolyVec128 p ⟨(2 * c) % 32, by omega⟩, PolyVec128 p ⟨(2 * c + 1) % 32, by omega⟩)

private theorem lane32_and (a b : BitVec 128) (i : Fin 4) :
    lane32 (a &&& b) i = lane32 a i &&& lane32 b i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [lane32, hk]

private theorem p10_compress_step_eq (vn : BitVec 128) :
    let u := simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn
    let evenIn := simdAdd4s (simdShl4s u 4 &&& dup4x32 0x000ffff0#32) (dup4x32 1664#32)
    let oddIn := simdAdd4s (simdUshr4s u 12 &&& dup4x32 0xfffffff0#32) (dup4x32 1664#32)
    let evenOut := simdUshr4s (simdSqdmulh4s evenIn (dup4x32 10321340#32)) 4
    let oddOut := simdUshr4s (simdSqdmulh4s oddIn (dup4x32 10321340#32)) 4
    (simdTrn1_8h evenOut oddOut &&& dup8x16 0x000f#16) = neonCompress8h 4 vn := by
  dsimp only
  unfold neonCompress8h
  have hu : simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn =
      simdAdd8h vn (simdCmltZero8h vn &&& dup8x16 3329#16) := by
    apply ext_lane16; intro i; simp [lane16_simdAdd8h, BitVec.add_comm]
  rw [hu]
  set u := simdAdd8h vn (simdCmltZero8h vn &&& dup8x16 3329#16)
  have heven : simdAdd4s (simdShl4s u 4 &&& dup4x32 0x000ffff0#32) (dup4x32 1664#32) =
      pack4x32 (fun k => ((lane32 u k <<< 4) &&& (0x0000ffff#32 <<< 4)) + 1664#32) := by
    apply ext_lane32; intro k
    simp [lane32_simdAdd4s, lane32_simdShl4s, lane32_pack4x32, dup4x32, lane32_and,
      show (0x0000ffff#32 <<< 4 : BitVec 32) = 0x000ffff0#32 by decide]
  have hodd : simdAdd4s (simdUshr4s u 12 &&& dup4x32 0xfffffff0#32) (dup4x32 1664#32) =
      pack4x32 (fun k => ((lane32 u k >>> (16 - 4)) &&& (0x0000ffff#32 <<< 4)) + 1664#32) := by
    apply ext_lane32; intro k
    simp only [Nat.reduceSub, lane32_simdAdd4s, lane32_and, lane32_simdUshr4s, dup4x32, lane32_pack4x32]
    congr 1
    have hlow20 : (lane32 u k >>> 12) &&& 0x000fffff#32 = lane32 u k >>> 12 := by
      apply BitVec.eq_of_toNat_eq
      change ((lane32 u k).toNat >>> 12) &&& (2 ^ 20 - 1) = (lane32 u k).toNat >>> 12
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
      exact Nat.mod_eq_of_lt (by have := (lane32 u k).isLt; omega)
    calc (lane32 u k >>> 12) &&& 0xfffffff0#32
      _ = ((lane32 u k >>> 12) &&& 0x000fffff#32) &&& 0xfffffff0#32 := by rw [hlow20]
      _ = (lane32 u k >>> 12) &&& (0x000fffff#32 &&& 0xfffffff0#32) := BitVec.and_assoc _ _ _
      _ = (lane32 u k >>> 12) &&& (0x0000ffff#32 <<< 4) := by
          rw [show (0x000fffff#32 &&& 0xfffffff0#32 : BitVec 32) = 0x0000ffff#32 <<< 4 by decide]
  rw [heven, hodd]
  rfl

private theorem p10_serialize_pair_eq (v0 v1 : BitVec 128) :
    simdUshl8h (neonCompress8h 4 v0) cst3bb0Vec =
      simdUshl8h (neonCompress8h 4 v0 &&& dup8x16 0x000f#16) cst3bb0Vec ∧
    simdUshl8h (neonCompress8h 4 v1) cst3bb0Vec =
      simdUshl8h (neonCompress8h 4 v1 &&& dup8x16 0x000f#16) cst3bb0Vec := by
  have hand (w : BitVec 128) : (neonCompress8h 4 w &&& dup8x16 0x000f#16) = neonCompress8h 4 w := by
    unfold neonCompress8h
    change (_ &&& dup8x16 0x000f#16) &&& dup8x16 0x000f#16 = _ &&& dup8x16 0x000f#16
    rw [BitVec.and_assoc, BitVec.and_self]
  exact ⟨by rw [hand], by rw [hand]⟩

private theorem p10_flatten_eq_compressSerialize4 (vPoly : Poly16) :
    ((List.range 16).map fun c =>
      neonSerialize4Bytes (neonCompress8h 4 (polyPairFn vPoly c).1)
                          (neonCompress8h 4 (polyPairFn vPoly c).2)).flatten =
    neonCompressSerialize4 vPoly := by
  refine neonCompressSerialize4_eq_flatten vPoly
    (fun c => neonCompress8h 4 (polyPairFn vPoly c).1)
    (fun c => neonCompress8h 4 (polyPairFn vPoly c).2) ?_ ?_
  · intro c hc j
    rw [lane16_neonCompress8h (by decide) (by decide)]
    dsimp only [polyPairFn]
    rw [lane16_polyVec128]
    dsimp only
    rw [Nat.mod_eq_of_lt (show 2 * c < 32 by omega),
        show 8 * (2 * c) + j.val = 16 * c + j.val by omega]
    rfl
  · intro c hc j
    rw [lane16_neonCompress8h (by decide) (by decide)]
    dsimp only [polyPairFn]
    rw [lane16_polyVec128]
    dsimp only
    rw [Nat.mod_eq_of_lt (show 2 * c + 1 < 32 by omega),
        show 8 * (2 * c + 1) + j.val = 16 * c + 8 + j.val by omega]
    rfl

private def p9StepVec0 (i e m : BitVec 128) : BitVec 128 :=
  let normal := simdSub8h
    (simdSshr8h (simdSqdmulh8h i (dup8x16 ((1441#64).truncate 16))) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h i (dup8x16 ((55457#64).truncate 16))) (dup8x16 3329#16)) 1)
  let tot := simdAdd8h (simdAdd8h e m) normal
  simdMla8h tot (simdSshr8h (simdAdd8h (simdSqdmulh8h tot (dup8x16 20159#16)) (dup8x16 1024#16)) 11)
    (dup8x16 0xf2ff#16)

private def p9StepVec1 (i e m : BitVec 128) : BitVec 128 :=
  let normal := simdSub8h
    (simdSshr8h (simdSqdmulh8h i (dup8x16 ((1441#64).truncate 16))) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h i (dup8x16 ((55457#64).truncate 16))) (dup8x16 3329#16)) 1)
  let tot := simdAdd8h normal (simdAdd8h e m)
  simdMla8h tot (simdSshr8h (simdAdd8h (simdSqdmulh8h tot (dup8x16 20159#16)) (dup8x16 1024#16)) 11)
    (dup8x16 0xf2ff#16)

private theorem p9_step0_eq (inv err2 msgPoly : Poly16) (vIdx : Fin 32) :
    p9StepVec0 (PolyVec128 inv vIdx) (PolyVec128 err2 vIdx) (PolyVec128 msgPoly vIdx) =
      PolyVec128 (vPolyOf inv err2 msgPoly) vIdx := by
  dsimp only [p9StepVec0]; apply ext_lane16; intro k
  simp only [lane16_simdMla8h, lane16_simdSshr8h, lane16_simdAdd8h, lane16_simdSqdmulh8h,
    lane16_simdSub8h, lane16_simdMul8h, lane16_dup8x16, lane16_polyVec128]
  have hLt : 8 * vIdx.val + k.val < 256 := by omega
  have hRhs : (vPolyOf inv err2 msgPoly).getD (8 * vIdx.val + k.val) 0#16 =
      neonBarrettReduce16 (neonMontgomeryMul16 (inv.getD (8 * vIdx.val + k.val) 0#16) 1441#16 +
        (err2.getD (8 * vIdx.val + k.val) 0#16 + msgPoly.getD (8 * vIdx.val + k.val) 0#16)) := by
    unfold vPolyOf; rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]; simp [hLt]
  rw [hRhs]; simp only [neonBarrettReduce16, neonMontgomeryMul16, neonMontgomeryReduce16]
  have hMul : ∀ x : BitVec 16, x * (55457#64).truncate 16 = x * (1441#64).truncate 16 * 62209#16 := fun x => by
    rw [BitVec.mul_assoc]; congr 1
  have hNeg : ∀ a b : BitVec 16, a + b * 0xf2ff#16 = a - b * 3329#16 := fun a b => by bv_solve
  rw [hMul, BitVec.add_comm (err2.getD _ _ + msgPoly.getD _ _), hNeg]; rfl

private theorem p9_step1_eq (inv err2 msgPoly : Poly16) (vIdx : Fin 32) :
    p9StepVec1 (PolyVec128 inv vIdx) (PolyVec128 err2 vIdx) (PolyVec128 msgPoly vIdx) =
      PolyVec128 (vPolyOf inv err2 msgPoly) vIdx := by
  have hEq : ∀ i e m, p9StepVec1 i e m = p9StepVec0 i e m := fun i e m => by
    dsimp only [p9StepVec1, p9StepVec0]
    have hComm : ∀ a b : BitVec 128, simdAdd8h a b = simdAdd8h b a := fun a b => by
      apply ext_lane16; intro k; simp [lane16_simdAdd8h, BitVec.add_comm]
    rw [hComm]
  rw [hEq]; exact p9_step0_eq inv err2 msgPoly vIdx

private def p10StepWord (v0 v1 : BitVec 128) : BitVec 64 :=
  let u0 := simdAdd8h (simdCmltZero8h v0 &&& dup8x16 3329#16) v0
  let u1 := simdAdd8h (simdCmltZero8h v1 &&& dup8x16 3329#16) v1
  let e0 := simdUshr4s (simdSqdmulh4s (simdAdd4s (simdShl4s u0 4 &&& dup4x32 0x000ffff0#32) (dup4x32 1664#32)) (dup4x32 10321340#32)) 4
  let o0 := simdUshr4s (simdSqdmulh4s (simdAdd4s (simdUshr4s u0 12 &&& dup4x32 0xfffffff0#32) (dup4x32 1664#32)) (dup4x32 10321340#32)) 4
  let e1 := simdUshr4s (simdSqdmulh4s (simdAdd4s (simdShl4s u1 4 &&& dup4x32 0x000ffff0#32) (dup4x32 1664#32)) (dup4x32 10321340#32)) 4
  let o1 := simdUshr4s (simdSqdmulh4s (simdAdd4s (simdUshr4s u1 12 &&& dup4x32 0xfffffff0#32) (dup4x32 1664#32)) (dup4x32 10321340#32)) 4
  let low0 := simdUshl8h (simdTrn1_8h e0 o0 &&& dup8x16 0x000f#16) cst3bb0Vec
  let low1 := simdUshl8h (simdTrn1_8h e1 o1 &&& dup8x16 0x000f#16) cst3bb0Vec
  let s0_lo : BitVec 64 := (((simdAddv4h low0).zeroExtend 128).truncate 32).zeroExtend 64
  let s0_hi : BitVec 64 := (((simdAddv4h (simdExt16b low0 low0 8)).zeroExtend 128).truncate 32).zeroExtend 64
  let s1_lo : BitVec 64 := (((simdAddv4h low1).zeroExtend 128).truncate 32).zeroExtend 64
  let s1_hi : BitVec 64 := (((simdAddv4h (simdExt16b low1 low1 8)).zeroExtend 128).truncate 32).zeroExtend 64
  let w11_b : BitVec 64 := bvInsertBits 0 16 ((evalBinOp .shl .w32 (s0_hi.truncate 32) 16#32).zeroExtend 64) s0_lo
  evalBinOp .or .w64 (evalBinOp .or .w64 w11_b (evalBinOp .shl .w64 s1_lo 32#64))
    (evalBinOp .shl .w64 s1_hi 48#64)

private theorem p10StepWord_leBytes64 (v0 v1 : BitVec 128) :
    leBytes64 (p10StepWord v0 v1) = neonSerialize4Bytes (neonCompress8h 4 v0) (neonCompress8h 4 v1) := by
  unfold p10StepWord; dsimp only
  have hc0 := p10_compress_step_eq v0; have hc1 := p10_compress_step_eq v1
  dsimp only at hc0 hc1; rw [hc0, hc1]
  have ⟨hs0, hs1⟩ := p10_serialize_pair_eq v0 v1; rw [hs0, hs1]
  have hPack := serialize4_gpr_pack_eq (neonCompress8h 4 v0) (neonCompress8h 4 v1)
  dsimp only at hPack; rw [← hPack]; congr 1; simp only [evalBinOp, bvInsertBits]; bv_solve

/-! ## 2. 10-Cell `Enc2Ctx` & `SymBuf` Helpers -/

private def enc2SymMap : ProofLib.V4.SymId → Option SymVal | 8 => some (.ptr 8 0) | _ => none
private def enc2AllocaMap : ProofLib.V4.AllocaId → Option SymVal | 0 => some (.ptr 3 0) | _ => none

private theorem matches_constBytes {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hL : bs.length = n) (hB : n ≤ 2 ^ 64) :
    SymBuf.Matches { base := base, len := n, dq := dq, constBytes := some bs } (.init base dq bs) := by
  subst hL; exact SymBuf.Matches.init_constBytes hB

private theorem matches_scratch {base : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hL : bs.length = n) (hB : n ≤ 2 ^ 64) :
    SymBuf.Matches { base := base, len := n } (.init base .full bs) := by
  subst hL; exact SymBuf.Matches.init_scratch hB

private theorem matches_cache16 {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    {c16 : List (Nat × BitVec 128)} {cb : Option (List (BitVec 8))} {ch : Option (Nat → BitVec 128)}
    (hL : bs.length = n) (hB : n ≤ 2 ^ 64) (hConst : ∀ b, cb = some b → bs = b)
    (hC16 : ∀ off v, lookupNat c16 off = some v →
      off % 16 = 0 ∧ off + 16 ≤ n ∧ (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v))
    (hCh : ∀ f k, ch = some f → lookupNat c16 (16 * k) = none →
      16 * k + 16 ≤ n → (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (f k))) :
    SymBuf.Matches { base := base, len := n, dq := dq, constBytes := cb, chunk16 := ch, cache16 := c16 }
      (.init base dq bs) :=
  ⟨bs, rfl, hL, hB, hConst, hC16, (fun _ _ h => nomatch h), hCh⟩

private structure FixedCell where
  base : BitVec 64
  dq : Dfrac
  bytes : List (BitVec 8)
  hLen : bytes.length ≤ 2 ^ 64

private def FixedCell.toBuf (u : FixedCell) : BufCell := .init u.base u.dq u.bytes
private def FixedCell.toSym (u : FixedCell) : SymBuf :=
  { base := u.base, len := u.bytes.length, dq := u.dq, constBytes := some u.bytes }
private theorem FixedCell.matches (u : FixedCell) : u.toSym.Matches u.toBuf :=
  SymBuf.Matches.init_constBytes u.hLen
private theorem FixedCell.elim {u : FixedCell} {c : BufCell} (h : u.toSym.Matches c) : c = u.toBuf := by
  rcases h with ⟨bs, rfl, _, _, hC, _⟩; rw [hC u.bytes rfl]; rfl

private structure Enc2Ctx where
  symAddr : ProofLib.V4.SymId → BitVec 64
  ab : ProofLib.V4.AllocaId → BitVec 64
  tls : BitVec 64
  sretPtr : BitVec 64
  ro3bb0 : BitVec 64
  c1 : FixedCell
  c2 : FixedCell
  c4 : FixedCell
  c5 : FixedCell
  c6 : FixedCell
  c7 : FixedCell
  c9 : FixedCell
  hsym8 : symAddr 8 = ro3bb0

private def Enc2Ctx.mkMem (ctx : Enc2Ctx) (sretBytes stackBytes : List (BitVec 8)) : BufMem :=
  [ .init ctx.sretPtr .full sretBytes, ctx.c1.toBuf, ctx.c2.toBuf, .init (ctx.ab 0) .full stackBytes,
    ctx.c4.toBuf, ctx.c5.toBuf, ctx.c6.toBuf, ctx.c7.toBuf,
    .init ctx.ro3bb0 .discarded (leBytes128 cst3bb0Vec), ctx.c9.toBuf ]

private def Enc2Ctx.mkSymBufs (ctx : Enc2Ctx) (sretSb stackSb : SymBuf) : List SymBuf :=
  [ sretSb, ctx.c1.toSym, ctx.c2.toSym, stackSb,
    ctx.c4.toSym, ctx.c5.toSym, ctx.c6.toSym, ctx.c7.toSym,
    { base := ctx.ro3bb0, len := 16, dq := .discarded,
      constBytes := some (leBytes128 cst3bb0Vec), cache16 := [(0, cst3bb0Vec)] },
    ctx.c9.toSym ]

private theorem Enc2Ctx.symBases_eq (ctx : Enc2Ctx) {s1 s2 k1 k2 : SymBuf}
    (h0 : s1.base = s2.base) (h3 : k1.base = k2.base) :
    symBases (ctx.mkSymBufs s1 k1) = symBases (ctx.mkSymBufs s2 k2) := by
  funext i; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [symBases, Enc2Ctx.mkSymBufs, h0, h3]

private theorem Enc2Ctx.hSym_ok (ctx : Enc2Ctx) (sretSb stackSb : SymBuf) :
    ∀ s sv, enc2SymMap s = some sv →
      sv.eval (symBases (ctx.mkSymBufs sretSb stackSb)) = .int .w64 (ctx.symAddr s) := by
  intro s sv h; unfold enc2SymMap at h; split at h
  · cases h; simp [SymVal.eval, symBases, Enc2Ctx.mkSymBufs, ctx.hsym8]
  · cases h

private theorem Enc2Ctx.hAlloca_ok (ctx : Enc2Ctx) (sretSb stackSb : SymBuf)
    (hBase : stackSb.base = ctx.ab 0) :
    ∀ slot sv, enc2AllocaMap slot = some sv →
      sv.eval (symBases (ctx.mkSymBufs sretSb stackSb)) = .int .w64 (ctx.ab slot) := by
  intro slot sv h; unfold enc2AllocaMap at h; split at h
  · cases h; simp [SymVal.eval, symBases, Enc2Ctx.mkSymBufs, hBase]
  · cases h

private theorem Enc2Ctx.match_mk (ctx : Enc2Ctx)
    {sretBytes stackBytes : List (BitVec 8)} {sretSb stackSb : SymBuf}
    (hSret : sretSb.Matches (.init ctx.sretPtr .full sretBytes))
    (hStack : stackSb.Matches (.init (ctx.ab 0) .full stackBytes)) :
    SymBufsMatch (ctx.mkSymBufs sretSb stackSb) (ctx.mkMem sretBytes stackBytes) := by
  have hRo3bb0 : SymBuf.Matches
      { base := ctx.ro3bb0, len := 16, dq := .discarded,
        constBytes := some (leBytes128 cst3bb0Vec), cache16 := [(0, cst3bb0Vec)] }
      (.init ctx.ro3bb0 .discarded (leBytes128 cst3bb0Vec)) :=
    matches_cache16 (leBytes128_length cst3bb0Vec) (by decide) (fun _ h => by cases h; rfl)
      (fun off v h => by
        simp only [lookupNat] at h; split at h
        · cases h; rename_i heq
          have h0 : off = 0 := (Nat.eq_of_beq_eq_true heq).symm; subst h0
          exact ⟨by decide, by decide, by
            rw [List.drop_zero, List.take_of_length_le (by rw [leBytes128_length]), val_encodeLE_w128_eq]⟩
        · cases h)
      (fun _ _ h _ _ => nomatch h)
  exact symBufsMatch_cons hSret (symBufsMatch_cons ctx.c1.matches (symBufsMatch_cons ctx.c2.matches
    (symBufsMatch_cons hStack (symBufsMatch_cons ctx.c4.matches (symBufsMatch_cons ctx.c5.matches
    (symBufsMatch_cons ctx.c6.matches (symBufsMatch_cons ctx.c7.matches
    (symBufsMatch_cons hRo3bb0 (symBufsMatch_cons ctx.c9.matches symBufsMatch_nil)))))))))

private theorem Enc2Ctx.elim_mk (ctx : Enc2Ctx) {sretSb stackSb : SymBuf} {m' : BufMem}
    (hB0 : sretSb.base = ctx.sretPtr) (hDq0 : sretSb.dq = .full)
    (hB3 : stackSb.base = ctx.ab 0) (hDq3 : stackSb.dq = .full)
    (hMatch : SymBufsMatch (ctx.mkSymBufs sretSb stackSb) m') :
    ∃ sretBytes' stackBytes', m' = ctx.mkMem sretBytes' stackBytes' ∧
      sretSb.Matches (.init ctx.sretPtr .full sretBytes') ∧
      stackSb.Matches (.init (ctx.ab 0) .full stackBytes') := by
  rcases symBufsMatch_cons_elim hMatch with ⟨_, _, rfl, h0, hMatch⟩
  rcases symBufsMatch_cons_elim hMatch with ⟨_, _, rfl, h1, hMatch⟩
  rcases symBufsMatch_cons_elim hMatch with ⟨_, _, rfl, h2, hMatch⟩
  rcases symBufsMatch_cons_elim hMatch with ⟨_, _, rfl, h3, hMatch⟩
  rcases symBufsMatch_cons_elim hMatch with ⟨_, _, rfl, h4, hMatch⟩
  rcases symBufsMatch_cons_elim hMatch with ⟨_, _, rfl, h5, hMatch⟩
  rcases symBufsMatch_cons_elim hMatch with ⟨_, _, rfl, h6, hMatch⟩
  rcases symBufsMatch_cons_elim hMatch with ⟨_, _, rfl, h7, hMatch⟩
  rcases symBufsMatch_cons_elim hMatch with ⟨_, _, rfl, h8, hMatch⟩
  rcases symBufsMatch_cons_elim hMatch with ⟨_, _, rfl, h9, hMatch⟩
  have h10 := symBufsMatch_nil_elim hMatch; subst h10
  rcases h0 with ⟨bs0, rfl, h0r⟩; rcases h3 with ⟨bs3, rfl, h3r⟩
  rcases h8 with ⟨bs8, rfl, _, _, h8c, _⟩; have := h8c (leBytes128 cst3bb0Vec) rfl; subst this
  rw [FixedCell.elim h1, FixedCell.elim h2, FixedCell.elim h4, FixedCell.elim h5,
      FixedCell.elim h6, FixedCell.elim h7, FixedCell.elim h9]
  exact ⟨bs0, bs3, by simp [Enc2Ctx.mkMem, hB0, hDq0, hB3, hDq3],
    by rw [← hB0, ← hDq0]; exact ⟨bs0, rfl, h0r⟩, by rw [← hB3, ← hDq3]; exact ⟨bs3, rfl, h3r⟩⟩

/-! ## 3. Block Steppers (`b55`, `b54`, `b53`, `b52`, `b51` post-`memcpy`) -/

private theorem b55_step_aux (ctx : Enc2Ctx) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 128) :
    let sretSb : SymBuf := { base := ctx.sretPtr, len := 128 }
    let stackSb : SymBuf :=
      { base := ctx.ab 0, len := 6000,
        cache16 := [(2288, w0), (2304, w1), (2320, w2), (2336, w3),
                    (2352, w4), (2368, w5), (2384, w6), (2400, w7)] }
    let sretSb' : SymBuf :=
      { base := ctx.sretPtr, len := 128,
        cache16 := [(48, w3), (32, w2), (16, w1), (0, w0),
                    (112, w7), (96, w6), (80, w5), (64, w4)] }
    ∃ senv', stepMlKemOps enc2SymMap enc2AllocaMap mlkemV5Encaps2_l1.blocks[55]!.ops
      [SymVal.ptr 0 0] (ctx.mkSymBufs sretSb stackSb) =
      some (senv', ctx.mkSymBufs sretSb' stackSb) := ⟨_, rfl⟩

private theorem encaps2_v5_b55 (ctx : Enc2Ctx) {Stop : StepOutcome → BufMem → Prop}
    {sretBytes stackBytes outBytes : List (BitVec 8)}
    (hsretLen : sretBytes.length = 128) (hstackLen : stackBytes.length = 6000)
    (houtLen : outBytes.length = 128) (hOut : (stackBytes.drop 2288).take 128 = outBytes)
    (hStop : ∀ stack', stack'.length = 6000 → Stop (.ret [] []) (ctx.mkMem outBytes stack')) :
    BufReaches (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop
      55 [.int .w64 ctx.sretPtr] [] (ctx.mkMem sretBytes stackBytes) arm64BufRawSem := by
  let w : Nat → BitVec 128 := fun k => word128OfBytesLE outBytes (16 * k)
  let sretSb : SymBuf := { base := ctx.sretPtr, len := 128 }
  let stackSb : SymBuf :=
    { base := ctx.ab 0, len := 6000,
      cache16 := [(2288, w 0), (2304, w 1), (2320, w 2), (2336, w 3),
                  (2352, w 4), (2368, w 5), (2384, w 6), (2400, w 7)] }
  let sbufs := ctx.mkSymBufs sretSb stackSb
  have hStackM : stackSb.Matches (.init (ctx.ab 0) .full stackBytes) := by
    refine matches_cache16 hstackLen (by decide) (fun _ h => nomatch h) (fun off v h => ?_)
      (fun _ _ h _ _ => nomatch h)
    have hSlot (k : Nat) (hk : k < 8) :
        (2288 + 16 * k) % 16 = 0 ∧ (2288 + 16 * k) + 16 ≤ 6000 ∧
        (stackBytes.drop (2288 + 16 * k)).take 16 = Val.encodeLE .w128 (.v128 (w k)) :=
      ⟨by omega, by omega, by
        rw [← drop_take_sub stackBytes 2288 (16 * k) 128 16 (by omega), hOut]
        exact slice16_eq_encodeLE_word128 outBytes (16 * k) (by omega)⟩
    simp only [lookupNat] at h
    repeat (split at h <;> [
      (cases h; rename_i heq; have hEq : off = _ := (Nat.eq_of_beq_eq_true heq).symm; subst hEq;
       first | exact hSlot 0 (by omega) | exact hSlot 1 (by omega) | exact hSlot 2 (by omega)
             | exact hSlot 3 (by omega) | exact hSlot 4 (by omega) | exact hSlot 5 (by omega)
             | exact hSlot 6 (by omega) | exact hSlot 7 (by omega));
      skip])
    cases h
  rcases b55_step_aux ctx (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) with ⟨senv', hStep⟩
  have hArgs : ([SymVal.ptr 0 0].map (SymVal.eval (symBases sbufs))) = [.int .w64 ctx.sretPtr] := by
    simp [SymVal.eval, symBases, sbufs, Enc2Ctx.mkSymBufs, sretSb]
  rw [← hArgs]
  refine bufReaches_ret_of_stepMlKemOps (b := 55) (blk := mlkemV5Encaps2_l1.blocks[55]!)
    (retVars := []) (sargs := [SymVal.ptr 0 0]) (senv' := senv')
    (hBlk := rfl) (hTerm := rfl) (hBases := symBases_agree sbufs)
    (hSym := ctx.hSym_ok sretSb stackSb) (hAlloca := ctx.hAlloca_ok sretSb stackSb rfl)
    (hStep := hStep) (hMatch := ctx.match_mk (matches_scratch hsretLen (by decide)) hStackM) fun m' hMatch' => ?_
  rcases ctx.elim_mk rfl rfl rfl rfl hMatch' with ⟨sretBytes', stackBytes', rfl, hSret', hStack'⟩
  have hSretLen' : sretBytes'.length = 128 := by rcases hSret' with ⟨_, hEq, hL, _⟩; cases hEq; exact hL
  have hStackLen' : stackBytes'.length = 6000 := by rcases hStack' with ⟨_, hEq, hL, _⟩; cases hEq; exact hL
  have hSretEq : sretBytes' = outBytes := by
    refine list_eq_of_chunks sretBytes' outBytes 16 8 (by omega) (by omega) fun k hk => ?_
    rw [slice16_eq_encodeLE_word128 outBytes (16 * k) (by omega)]
    match k, hk with
    | 0, _ => exact (hSret'.get_cache16 (off := 0) (v := w 0) rfl).2.2
    | 1, _ => exact (hSret'.get_cache16 (off := 16) (v := w 1) rfl).2.2
    | 2, _ => exact (hSret'.get_cache16 (off := 32) (v := w 2) rfl).2.2
    | 3, _ => exact (hSret'.get_cache16 (off := 48) (v := w 3) rfl).2.2
    | 4, _ => exact (hSret'.get_cache16 (off := 64) (v := w 4) rfl).2.2
    | 5, _ => exact (hSret'.get_cache16 (off := 80) (v := w 5) rfl).2.2
    | 6, _ => exact (hSret'.get_cache16 (off := 96) (v := w 6) rfl).2.2
    | 7, _ => exact (hSret'.get_cache16 (off := 112) (v := w 7) rfl).2.2
  rw [hSretEq]; exact hStop stackBytes' hStackLen'

private def vPolyCache16 (v : Nat → BitVec 128) : List (Nat × BitVec 128) :=
  [ (3440, v 0), (3456, v 1), (3472, v 2), (3488, v 3), (3504, v 4), (3520, v 5), (3536, v 6), (3552, v 7),
    (3568, v 8), (3584, v 9), (3600, v 10), (3616, v 11), (3632, v 12), (3648, v 13), (3664, v 14), (3680, v 15),
    (3696, v 16), (3712, v 17), (3728, v 18), (3744, v 19), (3760, v 20), (3776, v 21), (3792, v 22), (3808, v 23),
    (3824, v 24), (3840, v 25), (3856, v 26), (3872, v 27), (3888, v 28), (3904, v 29), (3920, v 30), (3936, v 31) ]

private def p10Cache8 (w : Nat → BitVec 64) : Nat → List (Nat × BitVec 64)
  | 0 => []
  | n + 1 => (2288 + 8 * n, w n) :: p10Cache8 w n

private theorem lookupNat_p10Cache8 (w : Nat → BitVec 64) :
    ∀ n j, j < n → lookupNat (p10Cache8 w n) (2288 + 8 * j) = some (w j)
  | 0, _, hj => by omega
  | n + 1, j, hj => by
      simp only [p10Cache8, lookupNat]
      by_cases hjn : j = n
      · subst hjn; simp
      · simp only [nat_beq_false (show 2288 + 8 * n ≠ 2288 + 8 * j by omega), Bool.false_eq_true, ↓reduceIte]
        exact lookupNat_p10Cache8 w n j (by omega)

private def b54Args (c : Nat) : List SymVal :=
  [ .val (.int .w64 (BitVec.ofNat 64 (8 * c))), .ptr 3 (3456 + 32 * c), .ptr 0 0,
    .val (.v128 (dup4x32 1664#32)), .val (.v128 (dup8x16 3329#16)),
    .val (.v128 (dup4x32 0x000ffff0#32)), .val (.v128 (dup8x16 0x000f#16)),
    .ptr 3 2288, .val (.v128 (dup4x32 10321340#32)), .val (.v128 cst3bb0Vec) ]

private abbrev b54StepProp (ctx : Enc2Ctx) (sretBytes : List (BitVec 8))
    (v : Nat → BitVec 128) (w : Nat → BitVec 64) (c : Nat) : Prop :=
  let sretSb : SymBuf := { base := ctx.sretPtr, len := 128, constBytes := some sretBytes }
  let stackSb : SymBuf := { base := ctx.ab 0, len := 6000, cache16 := vPolyCache16 v, cache8 := p10Cache8 w c }
  let stackSb' : SymBuf :=
    { base := ctx.ab 0, len := 6000, cache16 := vPolyCache16 v,
      cache8 := (2288 + 8 * c, p10StepWord (v (2 * c)) (v (2 * c + 1))) :: p10Cache8 w c }
  ∃ senv',
    stepMlKemOps enc2SymMap enc2AllocaMap mlkemV5Encaps2_l1.blocks[54]!.ops
      (b54Args c).reverse (ctx.mkSymBufs sretSb stackSb) =
    some (senv', ctx.mkSymBufs sretSb stackSb') ∧
    symEnvGet senv' 0 = .val (.bool (decide (c + 1 < 16))) ∧
    [8, 64, 79, 78, 77, 76, 75, 74, 73, 72].map (symEnvGet senv') = b54Args (c + 1) ∧
    [79].map (symEnvGet senv') = [SymVal.ptr 0 0]

private theorem b54_step_lo (ctx : Enc2Ctx) (sretBytes : List (BitVec 8))
    (v : Nat → BitVec 128) (w : Nat → BitVec 64) (c : Fin 8) : b54StepProp ctx sretBytes v w c.val := by
  fin_cases c <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem b54_step_hi (ctx : Enc2Ctx) (sretBytes : List (BitVec 8))
    (v : Nat → BitVec 128) (w : Nat → BitVec 64) (c : Fin 8) : b54StepProp ctx sretBytes v w (c.val + 8) := by
  fin_cases c <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem b54_step_aux (ctx : Enc2Ctx) (sretBytes : List (BitVec 8))
    (v : Nat → BitVec 128) (w : Nat → BitVec 64) (c : Nat) (hc : c < 16) :
    b54StepProp ctx sretBytes v w c := by
  by_cases hlt : c < 8
  · exact b54_step_lo ctx sretBytes v w ⟨c, hlt⟩
  · have hEq : c - 8 + 8 = c := by omega
    simpa [hEq] using b54_step_hi ctx sretBytes v w ⟨c - 8, by omega⟩

private theorem encaps2_v5_b54_loop (ctx : Enc2Ctx) {Stop : StepOutcome → BufMem → Prop}
    {sretBytes : List (BitVec 8)} (vPoly : Poly16) (hsretLen : sretBytes.length = 128)
    (hStop : ∀ stack', stack'.length = 6000 →
      Stop (.ret [] []) (ctx.mkMem (neonCompressSerialize4 vPoly) stack')) :
    let v : Nat → BitVec 128 := fun j => PolyVec128 vPoly ⟨j % 32, Nat.mod_lt _ (by decide)⟩
    let w : Nat → BitVec 64 := fun c => p10StepWord (v (2 * c)) (v (2 * c + 1))
    ∀ (rem c : Nat) (_hsum : c + rem = 16) (_hpos : 0 < rem) (stackBytes : List (BitVec 8)),
      let sretSb : SymBuf := { base := ctx.sretPtr, len := 128, constBytes := some sretBytes }
      let stackSb : SymBuf := { base := ctx.ab 0, len := 6000, cache16 := vPolyCache16 v, cache8 := p10Cache8 w c }
      stackSb.Matches (.init (ctx.ab 0) .full stackBytes) →
      BufReaches (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop
        54 ((b54Args c).map (SymVal.eval (symBases (ctx.mkSymBufs sretSb stackSb)))) []
        (ctx.mkMem sretBytes stackBytes) arm64BufRawSem := by
  intro v w rem
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem ih =>
      intro c hsum _ stackBytes sretSb stackSb hStackM
      let sbufs := ctx.mkSymBufs sretSb stackSb
      rcases b54_step_aux ctx sretBytes v w c (by omega) with ⟨senv', hStep, hCondEq, hLoopArgs, hExitArgs⟩
      refine bufReaches_condBr_of_stepMlKemOps (b := 54) (blk := mlkemV5Encaps2_l1.blocks[54]!)
        (condVar := 0) (tb := 54) (tArgs := [8, 64, 79, 78, 77, 76, 75, 74, 73, 72])
        (eb := 55) (eArgs := [79]) (cond := decide (c + 1 < 16))
        (sargs := b54Args c) (senv' := senv')
        (hBlk := rfl) (hTerm := rfl) (hBases := symBases_agree sbufs)
        (hSym := ctx.hSym_ok sretSb stackSb) (hAlloca := ctx.hAlloca_ok sretSb stackSb rfl)
        (hStep := hStep) (hCond := by rw [hCondEq]; rfl)
        (hMatch := ctx.match_mk (matches_constBytes hsretLen (by decide)) hStackM)
        fun m' hMatch' => ?_
      rcases ctx.elim_mk rfl rfl rfl rfl hMatch' with ⟨sretBytes', stackBytes', rfl, hSret', hStack'⟩
      have hSretEq : sretBytes' = sretBytes := hSret'.get_constBytes rfl; subst hSretEq
      by_cases hMore : c + 1 < 16
      · simp only [decide_eq_true hMore, ↓reduceIte, hLoopArgs]
        rw [ctx.symBases_eq rfl rfl]
        exact ih (c + 1) (by omega) (by omega) stackBytes' hStack'
      · simp only [decide_eq_false hMore, Bool.false_eq_true, ↓reduceIte, hExitArgs]
        have hc15 : c = 15 := by omega
        subst hc15
        have hStackLen' : stackBytes'.length = 6000 := by
          rcases hStack' with ⟨_, hEq, hL, _⟩; cases hEq; exact hL
        have hFlat := flatten_chunks8_slice
          (fun j => neonSerialize4Bytes (neonCompress8h 4 (polyPairFn vPoly j).1)
                                        (neonCompress8h 4 (polyPairFn vPoly j).2))
          (fun j _ => by rw [← p10StepWord_leBytes64]; simp [leBytes64])
        have hOutEq : (stackBytes'.drop 2288).take 128 = neonCompressSerialize4 vPoly := by
          rw [← p10_flatten_eq_compressSerialize4 vPoly]
          refine list_eq_of_chunks ((stackBytes'.drop 2288).take 128) _ 8 16
            (by rw [List.length_take, List.length_drop, hStackLen']; omega) hFlat.1 fun j hj => ?_
          rw [drop_take_sub stackBytes' 2288 (8 * j) 128 8 (by omega), hFlat.2 j hj,
              (hStack'.get_cache8 (lookupNat_p10Cache8 w 16 j hj)).2.2, val_encodeLE_w64_eq]
          exact p10StepWord_leBytes64 (polyPairFn vPoly j).1 (polyPairFn vPoly j).2
        have hArgs55 : ([SymVal.ptr 0 0].map (SymVal.eval (symBases sbufs))) = [.int .w64 ctx.sretPtr] := by
          simp [SymVal.eval, symBases, sbufs, Enc2Ctx.mkSymBufs, sretSb]
        rw [hArgs55]
        exact encaps2_v5_b55 ctx hsretLen hStackLen'
          (by rw [← p10_flatten_eq_compressSerialize4]; exact hFlat.1) hOutEq hStop

private theorem b53_step_aux (ctx : Enc2Ctx) (sretBytes : List (BitVec 8)) (v : Nat → BitVec 128) :
    let sretSb : SymBuf := { base := ctx.sretPtr, len := 128, constBytes := some sretBytes }
    let stackSb : SymBuf := { base := ctx.ab 0, len := 6000, cache16 := vPolyCache16 v }
    ∃ senv',
      stepMlKemOps enc2SymMap enc2AllocaMap mlkemV5Encaps2_l1.blocks[53]!.ops
        [SymVal.ptr 0 0] (ctx.mkSymBufs sretSb stackSb) =
      some (senv', ctx.mkSymBufs sretSb stackSb) ∧
      [14, 1, 34, 13, 23, 26, 27, 0, 12, 3].map (symEnvGet senv') = b54Args 0 := ⟨_, rfl, rfl⟩

private theorem encaps2_v5_b53_to_ret (ctx : Enc2Ctx) {Stop : StepOutcome → BufMem → Prop}
    {sretBytes stackBytes : List (BitVec 8)} (vPoly : Poly16)
    (hsretLen : sretBytes.length = 128) (hstackLen : stackBytes.length = 6000)
    (hVPoly : ∀ j (hj : j < 32), (stackBytes.drop (3440 + 16 * j)).take 16 =
      Val.encodeLE .w128 (.v128 (PolyVec128 vPoly ⟨j, hj⟩)))
    (hStop : ∀ stack', stack'.length = 6000 →
      Stop (.ret [] []) (ctx.mkMem (neonCompressSerialize4 vPoly) stack')) :
    BufReaches (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop
      53 [.int .w64 ctx.sretPtr] [] (ctx.mkMem sretBytes stackBytes) arm64BufRawSem := by
  let v : Nat → BitVec 128 := fun j => PolyVec128 vPoly ⟨j % 32, Nat.mod_lt _ (by decide)⟩
  let sretSb : SymBuf := { base := ctx.sretPtr, len := 128, constBytes := some sretBytes }
  let stackSb : SymBuf := { base := ctx.ab 0, len := 6000, cache16 := vPolyCache16 v }
  let sbufs := ctx.mkSymBufs sretSb stackSb
  have hStackM : stackSb.Matches (.init (ctx.ab 0) .full stackBytes) := by
    refine matches_cache16 hstackLen (by decide) (fun _ h => nomatch h) (fun off val h => ?_)
      (fun _ _ h _ _ => nomatch h)
    have hCacheEq : vPolyCache16 v = (List.range 32).map (fun j => (3440 + 16 * j, v j)) := rfl
    have hLk : ∀ (xs : List Nat), lookupNat (xs.map fun j => (3440 + 16 * j, v j)) off = some val →
        ∃ j ∈ xs, off = 3440 + 16 * j ∧ val = v j := by
      intro xs; induction xs with
      | nil => intro h0; cases h0
      | cons a rest ih =>
          intro h0; simp only [List.map_cons, lookupNat] at h0; split at h0
          · cases h0; rename_i heq; exact ⟨a, List.mem_cons_self, (Nat.eq_of_beq_eq_true heq).symm, rfl⟩
          · rcases ih h0 with ⟨j, hj, hOff, hVal⟩; exact ⟨j, List.mem_cons_of_mem a hj, hOff, hVal⟩
    rw [hCacheEq] at h
    rcases hLk (List.range 32) h with ⟨j, hjMem, rfl, rfl⟩
    have hj : j < 32 := List.mem_range.mp hjMem
    refine ⟨by omega, by omega, ?_⟩
    dsimp only [v]
    rw [show (⟨j % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨j, hj⟩ from Fin.ext (Nat.mod_eq_of_lt hj)]
    exact hVPoly j hj
  rcases b53_step_aux ctx sretBytes v with ⟨senv', hStep, hNextArgs⟩
  have hArgs53 : ([SymVal.ptr 0 0].map (SymVal.eval (symBases sbufs))) = [.int .w64 ctx.sretPtr] := by
    simp [SymVal.eval, symBases, sbufs, Enc2Ctx.mkSymBufs, sretSb]
  rw [← hArgs53]
  refine bufReaches_br_of_stepMlKemOps (b := 53) (blk := mlkemV5Encaps2_l1.blocks[53]!)
    (nextBlk := 54) (nextArgs := [14, 1, 34, 13, 23, 26, 27, 0, 12, 3])
    (sargs := [SymVal.ptr 0 0]) (senv' := senv')
    (hBlk := rfl) (hTerm := rfl) (hBases := symBases_agree sbufs)
    (hSym := ctx.hSym_ok sretSb stackSb) (hAlloca := ctx.hAlloca_ok sretSb stackSb rfl)
    (hStep := hStep) (hMatch := ctx.match_mk (matches_constBytes hsretLen (by decide)) hStackM)
    fun m' hMatch' => ?_
  rcases ctx.elim_mk rfl rfl rfl rfl hMatch' with ⟨sretBytes', stackBytes', rfl, hSret', hStack'⟩
  have hSretEq : sretBytes' = sretBytes := hSret'.get_constBytes rfl; subst hSretEq
  rw [hNextArgs]
  exact encaps2_v5_b54_loop ctx vPoly hsretLen hStop 16 0 (by omega) (by omega) stackBytes' hStack'

private def b52Args (c : Nat) : List SymVal :=
  [ .ptr 3 (3456 + 32 * c), .ptr 3 (2432 + 32 * c), .ptr 0 0, .ptr 3 (1760 + 32 * c),
    .val (.v128 (dup8x16 3329#16)), .val (.v128 (dup8x16 20159#16)),
    .val (.v128 (dup8x16 1024#16)), .val (.v128 (dup8x16 0xf2ff#16)),
    .val (.int .w64 1441#64), .val (.int .w64 (BitVec.ofNat 64 (16 - c))), .val (.int .w64 55457#64) ]

private theorem b52_step_aux (ctx : Enc2Ctx) (sretBytes : List (BitVec 8))
    (f : Nat → BitVec 128) (c : Fin 16) :
    let sretSb : SymBuf := { base := ctx.sretPtr, len := 128, constBytes := some sretBytes }
    let stackSb : SymBuf := { base := ctx.ab 0, len := 6000, chunk16 := some f }
    let w0 := p9StepVec0 (f (215 + 2 * c.val)) (f (109 + 2 * c.val)) (f (151 + 2 * c.val))
    let w1 := p9StepVec1 (f (216 + 2 * c.val)) (f (110 + 2 * c.val)) (f (152 + 2 * c.val))
    let stackSb' : SymBuf :=
      { base := ctx.ab 0, len := 6000, chunk16 := some f,
        cache16 := [(3456 + 32 * c.val, w1), (3440 + 32 * c.val, w0)] }
    ∃ senv',
      stepMlKemOps enc2SymMap enc2AllocaMap mlkemV5Encaps2_l1.blocks[52]!.ops
        (b52Args c.val).reverse (ctx.mkSymBufs sretSb stackSb) =
      some (senv', ctx.mkSymBufs sretSb stackSb') ∧
      symEnvGet senv' 0 = .val (.bool (decide (c.val + 1 < 16))) ∧
      [1, 27, 70, 39, 68, 67, 66, 65, 64, 46, 62].map (symEnvGet senv') = b52Args (c.val + 1) ∧
      [70].map (symEnvGet senv') = [SymVal.ptr 0 0] := by
  fin_cases c <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem encaps2_v5_b52_loop (ctx : Enc2Ctx) {Stop : StepOutcome → BufMem → Prop}
    {sretBytes : List (BitVec 8)} (inv err2 msgPoly : Poly16) (hsretLen : sretBytes.length = 128)
    (hStop : ∀ stack', stack'.length = 6000 →
      Stop (.ret [] []) (ctx.mkMem (neonCompressSerialize4 (vPolyOf inv err2 msgPoly)) stack')) :
    ∀ (rem c : Nat) (_hsum : c + rem = 16) (_hpos : 0 < rem)
      (stackBytes : List (BitVec 8)) (f : Nat → BitVec 128),
      stackBytes.length = 6000 →
      (∀ k, 16 * k + 16 ≤ 6000 → (stackBytes.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (f k))) →
      (∀ j (hj : j < 32), f (109 + j) = PolyVec128 err2 ⟨j, hj⟩) →
      (∀ j (hj : j < 32), f (151 + j) = PolyVec128 msgPoly ⟨j, hj⟩) →
      (∀ j (_hj : j < 2 * c) (hj32 : j < 32), f (215 + j) = PolyVec128 (vPolyOf inv err2 msgPoly) ⟨j, hj32⟩) →
      (∀ j, 2 * c ≤ j → ∀ (hj : j < 32), f (215 + j) = PolyVec128 inv ⟨j, hj⟩) →
      let sretSb : SymBuf := { base := ctx.sretPtr, len := 128, constBytes := some sretBytes }
      let stackSb : SymBuf := { base := ctx.ab 0, len := 6000, chunk16 := some f }
      BufReaches (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty) ctx.symAddr ctx.ab ctx.tls Stop
        52 ((b52Args c).map (SymVal.eval (symBases (ctx.mkSymBufs sretSb stackSb)))) []
        (ctx.mkMem sretBytes stackBytes) arm64BufRawSem := by
  intro rem
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ rem ih =>
      intro c hsum _ stackBytes f hstackLen hChunk hErr hMsg hDone hTodo sretSb stackSb
      let sbufs := ctx.mkSymBufs sretSb stackSb
      have hStackM : stackSb.Matches (.init (ctx.ab 0) .full stackBytes) :=
        matches_cache16 hstackLen (by decide) (fun _ h => nomatch h) (fun _ _ h => nomatch h)
          (fun _ k hCh _ hLt => by cases hCh; exact hChunk k hLt)
      rcases b52_step_aux ctx sretBytes f ⟨c, by omega⟩ with ⟨senv', hStep, hCondEq, hLoopArgs, hExitArgs⟩
      refine bufReaches_condBr_of_stepMlKemOps (b := 52) (blk := mlkemV5Encaps2_l1.blocks[52]!)
        (condVar := 0) (tb := 52) (tArgs := [1, 27, 70, 39, 68, 67, 66, 65, 64, 46, 62])
        (eb := 53) (eArgs := [70]) (cond := decide (c + 1 < 16))
        (sargs := b52Args c) (senv' := senv')
        (hBlk := rfl) (hTerm := rfl) (hBases := symBases_agree sbufs)
        (hSym := ctx.hSym_ok sretSb stackSb) (hAlloca := ctx.hAlloca_ok sretSb stackSb rfl)
        (hStep := hStep) (hCond := by rw [hCondEq]; rfl)
        (hMatch := ctx.match_mk (matches_constBytes hsretLen (by decide)) hStackM)
        fun m' hMatch' => ?_
      rcases ctx.elim_mk rfl rfl rfl rfl hMatch' with ⟨sretBytes', stackBytes', rfl, hSret', hStack'⟩
      have hSretEq : sretBytes' = sretBytes := hSret'.get_constBytes rfl; subst hSretEq
      have hStackLen' : stackBytes'.length = 6000 := by
        rcases hStack' with ⟨_, hEq, hL, _⟩; cases hEq; exact hL
      let w0 := p9StepVec0 (f (215 + 2 * c)) (f (109 + 2 * c)) (f (151 + 2 * c))
      let w1 := p9StepVec1 (f (216 + 2 * c)) (f (110 + 2 * c)) (f (152 + 2 * c))
      have hw0Eq : w0 = PolyVec128 (vPolyOf inv err2 msgPoly) ⟨2 * c, by omega⟩ := by
        dsimp only [w0]; rw [hTodo (2 * c) (by omega) (by omega), hErr (2 * c) (by omega), hMsg (2 * c) (by omega)]
        exact p9_step0_eq inv err2 msgPoly ⟨2 * c, by omega⟩
      have hw1Eq : w1 = PolyVec128 (vPolyOf inv err2 msgPoly) ⟨2 * c + 1, by omega⟩ := by
        dsimp only [w1]
        rw [show 216 + 2 * c = 215 + (2 * c + 1) by omega, show 110 + 2 * c = 109 + (2 * c + 1) by omega,
            show 152 + 2 * c = 151 + (2 * c + 1) by omega,
            hTodo (2 * c + 1) (by omega) (by omega), hErr (2 * c + 1) (by omega), hMsg (2 * c + 1) (by omega)]
        exact p9_step1_eq inv err2 msgPoly ⟨2 * c + 1, by omega⟩
      let f' : Nat → BitVec 128 := fun k =>
        if k = 215 + 2 * c then w0 else if k = 216 + 2 * c then w1 else f k
      have hChunk' : ∀ k, 16 * k + 16 ≤ 6000 →
          (stackBytes'.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (f' k)) := by
        intro k hk
        by_cases hk0 : k = 215 + 2 * c
        · subst hk0
          have hLk : lookupNat [(3456 + 32 * c, w1), (3440 + 32 * c, w0)] (3440 + 32 * c) = some w0 := by
            simp only [lookupNat, nat_beq_false (show 3456 + 32 * c ≠ 3440 + 32 * c by omega),
              Bool.false_eq_true, ↓reduceIte, Nat.beq_refl]
          simpa [f', show 16 * (215 + 2 * c) = 3440 + 32 * c by omega] using (hStack'.get_cache16 hLk).2.2
        · by_cases hk1 : k = 216 + 2 * c
          · subst hk1
            have hLk : lookupNat [(3456 + 32 * c, w1), (3440 + 32 * c, w0)] (3456 + 32 * c) = some w1 := by
              simp only [lookupNat, Nat.beq_refl, ↓reduceIte]
            have hne : 216 + 2 * c ≠ 215 + 2 * c := by omega
            simpa [f', hne, show 16 * (216 + 2 * c) = 3456 + 32 * c by omega] using (hStack'.get_cache16 hLk).2.2
          · have hMiss : lookupNat [(3456 + 32 * c, w1), (3440 + 32 * c, w0)] (16 * k) = none := by
              simp only [lookupNat, nat_beq_false (show 3456 + 32 * c ≠ 16 * k by omega),
                nat_beq_false (show 3440 + 32 * c ≠ 16 * k by omega), Bool.false_eq_true, ↓reduceIte]
            simpa [f', hk0, hk1] using hStack'.get_chunk16 (f := f) (k := k) rfl hMiss hk
      have hDone' : ∀ j (_hj : j < 2 * (c + 1)) (hj32 : j < 32),
          f' (215 + j) = PolyVec128 (vPolyOf inv err2 msgPoly) ⟨j, hj32⟩ := by
        intro j hj hj32
        by_cases hj0 : j = 2 * c
        · subst hj0; simpa [f'] using hw0Eq
        · by_cases hj1 : j = 2 * c + 1
          · subst hj1
            have h1 : 215 + (2 * c + 1) ≠ 215 + 2 * c := by omega
            have h2 : 215 + (2 * c + 1) = 216 + 2 * c := by omega
            simpa [f', h1, h2] using hw1Eq
          · have h2 : 215 + j ≠ 216 + 2 * c := by omega
            simpa [f', hj0, h2] using hDone j (by omega) hj32
      by_cases hMore : c + 1 < 16
      · simp only [decide_eq_true hMore, ↓reduceIte, hLoopArgs]
        rw [ctx.symBases_eq rfl rfl]
        refine ih (c + 1) (by omega) (by omega) stackBytes' f' hStackLen' hChunk'
          (fun j hj => by
            have h1 : 109 + j ≠ 215 + 2 * c := by omega
            have h2 : 109 + j ≠ 216 + 2 * c := by omega
            simpa [f', h1, h2] using hErr j hj)
          (fun j hj => by
            have h1 : 151 + j ≠ 215 + 2 * c := by omega
            have h2 : 151 + j ≠ 216 + 2 * c := by omega
            simpa [f', h1, h2] using hMsg j hj)
          hDone'
          (fun j hj1 hj2 => by
            have h1 : j ≠ 2 * c := by omega
            have h2 : 215 + j ≠ 216 + 2 * c := by omega
            simpa [f', h1, h2] using hTodo j (by omega) hj2)
      · simp only [decide_eq_false hMore, Bool.false_eq_true, ↓reduceIte, hExitArgs]
        have hc15 : c = 15 := by omega
        subst hc15
        have hArgs53 : ([SymVal.ptr 0 0].map (SymVal.eval (symBases sbufs))) = [.int .w64 ctx.sretPtr] := by
          simp [SymVal.eval, symBases, sbufs, Enc2Ctx.mkSymBufs, sretSb]
        rw [hArgs53]
        refine encaps2_v5_b53_to_ret ctx (vPolyOf inv err2 msgPoly) hsretLen hStackLen' (fun j hj => ?_) hStop
        have hSl := hChunk' (215 + j) (by omega)
        rwa [show 16 * (215 + j) = 3440 + 16 * j by omega, hDone' j (by omega) hj] at hSl

private def senv51Canon : List SymVal :=
  List.replicate 36 (.val (.int .w64 0#64)) ++ [.ptr 3 3440, .ptr 0 0]

private theorem b51_postMemcpy_step_aux (ctx : Enc2Ctx) (sretBytes : List (BitVec 8))
    (f : Nat → BitVec 128) :
    let sretSb : SymBuf := { base := ctx.sretPtr, len := 128, constBytes := some sretBytes }
    let stackSb : SymBuf :=
      { base := ctx.ab 0, len := 6000, chunk16 := some f,
        cache16 := [(96, dup8x16 20159#16), (176, dup8x16 3329#16)] }
    ∃ senv',
      stepMlKemOps enc2SymMap enc2AllocaMap (mlkemV5Encaps2_l1.blocks[51]!.ops.drop 28)
        senv51Canon (ctx.mkSymBufs sretSb stackSb) =
      some (senv', ctx.mkSymBufs sretSb stackSb) ∧
      [10, 8, 57, 6, 14, 16, 19, 18, 2, 4, 0].map (symEnvGet senv') = b52Args 0 := ⟨_, rfl, rfl⟩

private theorem evalPromotedOps_b51_postMemcpy_congr
    (symAddr : ProofLib.V4.SymId → BitVec 64) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (tls : BitVec 64) (env1 env2 : List Val)
    (h36 : envGet env1 36 = envGet env2 36) (h37 : envGet env1 37 = envGet env2 37) :
    evalPromotedOps symAddr ab tls ((mlkemV5Encaps2_l1.blocks[51]!.ops.drop 28).map .orig) env1 []
      (fun env' regs' => evalPromotedTerm mlkemV5Encaps2_l1.blocks[51]!.term env' regs') =
    evalPromotedOps symAddr ab tls ((mlkemV5Encaps2_l1.blocks[51]!.ops.drop 28).map .orig) env2 []
      (fun env' regs' => evalPromotedTerm mlkemV5Encaps2_l1.blocks[51]!.term env' regs') := by
  have hDrop : mlkemV5Encaps2_l1.blocks[51]!.ops.drop 28 =
      [ .pure (.const128 5316993114016037027336470557871834112#128) [],
        .pure (.const128 323002139300386343124531078118684750591#128) [],
        .pure (.allocaAddr 0 96) [], .load .w128 0, .pure (.allocaAddr 0 176) [], .load .w128 0,
        .pure (.allocaAddr 0 2416) [], .pure (.allocaAddr 0 208) [],
        .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [45, 0],
        .pure (.const .w64 16#64) [], .pure (.bin .add .w64) [4, 0],
        .pure (.const .w64 1552#64) [], .pure (.bin .add .w64) [5, 0],
        .pure (.const .w32 16#32) [], .pure (.zext .w32 .w64) [0],
        .pure (.const .w32 1441#32) [], .pure (.zext .w32 .w64) [0],
        .pure (.const .w32 55457#32) [], .pure (.zext .w32 .w64) [0] ] := rfl
  have hTerm : mlkemV5Encaps2_l1.blocks[51]!.term = .br 52 [10, 8, 57, 6, 14, 16, 19, 18, 2, 4, 0] := rfl
  rw [hDrop, hTerm]
  simp only [List.map_cons, List.map_nil, evalPromotedOps, evalPromotedTerm, envGetList, envGet,
    List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero] at h36 h37 ⊢
  congr 1; funext v1; rw [h36, h37]

/-! ## 4. Public Phase 4 Theorems (`b51` post-`memcpy` → `b55` `Term.ret []`) -/

/-- Phase 4 of `mlkem768::incremental::encapsulate2` (`b51` post-`memcpy` through `b52` [`P9`],
    `b53..b54` [`P10`], and `b55` [128-B copy to `sret` + `Term.ret []`]) in pure Tier-1
    `BufFuncMReaches` / `BufReaches` (`arm64BufRawSem`, zero separation logic). -/
theorem encaps2_v5_b51_postMemcpy_to_ret
    {symAddr : ProofLib.V4.SymId → BitVec 64} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {tls : BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    {sretPtr esPtr ekPtr ro3b70 ro3b80 ro3b90 ro3ba0 ro3bb0 roZetas : BitVec 64}
    {dqEs dqEk : Dfrac}
    {sretBytes esBytes ekBytes stack
      ro3b70Bytes ro3b80Bytes ro3b90Bytes ro3ba0Bytes roZetasBytes : List (BitVec 8)}
    {inv err2 msgPoly : Poly16} {env51 : List Val}
    (hsym8 : symAddr 8 = ro3bb0)
    (hsretLen : sretBytes.length = 128) (hesLen : esBytes.length = 2080)
    (hekLen : ekBytes.length = 1152) (hstackLen : stack.length = 6000)
    (h3b70Len : ro3b70Bytes.length = 16) (h3b80Len : ro3b80Bytes.length = 16)
    (h3b90Len : ro3b90Bytes.length = 16) (h3ba0Len : ro3ba0Bytes.length = 16)
    (hZetasLen : roZetasBytes.length = 256)
    (hEnv36 : envGet env51 36 = .int .w64 (ab 0 + 0xd70#64))
    (hEnv37 : envGet env51 37 = .int .w64 sretPtr)
    (hCst20159 : (stack.drop 0x60).take 16 = leBytes128 (dup8x16 20159#16))
    (hCst3329 : (stack.drop 0xb0).take 16 = leBytes128 (dup8x16 3329#16))
    (hErr2 : (stack.drop 0x6d0).take 512 = poly16ToBytes err2)
    (hMsgPoly : (stack.drop 0x970).take 512 = poly16ToBytes msgPoly)
    (hInv : (stack.drop 0xd70).take 512 = poly16ToBytes inv)
    (hStop : ∀ stack', stack'.length = 6000 →
      Stop (.ret [] [])
        [ .init sretPtr .full (neonCompressSerialize4 (vPolyOf inv err2 msgPoly)),
          .init esPtr dqEs esBytes, .init ekPtr dqEk ekBytes, .init (ab 0) .full stack',
          .init ro3b70 .discarded ro3b70Bytes, .init ro3b80 .discarded ro3b80Bytes,
          .init ro3b90 .discarded ro3b90Bytes, .init ro3ba0 .discarded ro3ba0Bytes,
          .init ro3bb0 .discarded (leBytes128 cst3bb0Vec), .init roZetas .discarded roZetasBytes ]) :
    BufFuncMReaches
      [ .init sretPtr .full sretBytes, .init esPtr dqEs esBytes, .init ekPtr dqEk ekBytes,
        .init (ab 0) .full stack, .init ro3b70 .discarded ro3b70Bytes,
        .init ro3b80 .discarded ro3b80Bytes, .init ro3b90 .discarded ro3b90Bytes,
        .init ro3ba0 .discarded ro3ba0Bytes, .init ro3bb0 .discarded (leBytes128 cst3bb0Vec),
        .init roZetas .discarded roZetasBytes ]
      (evalPromotedOps symAddr ab tls ((mlkemV5Encaps2_l1.blocks[51]!.ops.drop 28).map .orig)
        env51 [] (fun env' regs' => evalPromotedTerm mlkemV5Encaps2_l1.blocks[51]!.term env' regs'))
      (fun out m₁ =>
        match out with
        | .ret vals nrs => Stop (.ret vals nrs) m₁
        | .jump nb nvs nrs =>
            BufReaches (promoteFn mlkemV5Encaps2_l1 Mem2RegPlan.empty) symAddr ab tls Stop
              nb nvs nrs m₁ arm64BufRawSem)
      arm64BufRawSem := by
  let ctx : Enc2Ctx :=
    { symAddr, ab, tls, sretPtr, ro3bb0, hsym8,
      c1 := ⟨esPtr, dqEs, esBytes, by omega⟩, c2 := ⟨ekPtr, dqEk, ekBytes, by omega⟩,
      c4 := ⟨ro3b70, .discarded, ro3b70Bytes, by omega⟩, c5 := ⟨ro3b80, .discarded, ro3b80Bytes, by omega⟩,
      c6 := ⟨ro3b90, .discarded, ro3b90Bytes, by omega⟩, c7 := ⟨ro3ba0, .discarded, ro3ba0Bytes, by omega⟩,
      c9 := ⟨roZetas, .discarded, roZetasBytes, by omega⟩ }
  let f : Nat → BitVec 128 := fun k => word128OfBytesLE stack (16 * k)
  let sretSb : SymBuf := { base := ctx.sretPtr, len := 128, constBytes := some sretBytes }
  let stackSb : SymBuf :=
    { base := ctx.ab 0, len := 6000, chunk16 := some f,
      cache16 := [(96, dup8x16 20159#16), (176, dup8x16 3329#16)] }
  let sbufs := ctx.mkSymBufs sretSb stackSb
  have hStackM : stackSb.Matches (.init (ctx.ab 0) .full stack) := by
    refine matches_cache16 hstackLen (by decide) (fun _ h => nomatch h) (fun off v h => ?_)
      (fun _ k hCh _ hLt => by cases hCh; exact slice16_eq_encodeLE_word128 stack (16 * k) (by omega))
    simp only [lookupNat] at h; split at h
    · cases h; rename_i heq
      have h96 : off = 96 := (Nat.eq_of_beq_eq_true heq).symm; subst h96
      exact ⟨by decide, by decide, by rw [val_encodeLE_w128_eq]; exact hCst20159⟩
    · split at h
      · cases h; rename_i heq
        have h176 : off = 176 := (Nat.eq_of_beq_eq_true heq).symm; subst h176
        exact ⟨by decide, by decide, by rw [val_encodeLE_w128_eq]; exact hCst3329⟩
      · cases h
  rcases b51_postMemcpy_step_aux ctx sretBytes f with ⟨senv', hStep, hB52Args⟩
  have hCanon36 : envGet (senv51Canon.map (SymVal.eval (symBases sbufs))) 36 = .int .w64 (ab 0 + 0xd70#64) := by
    simp [envGet, senv51Canon, SymVal.eval, symBases, sbufs, Enc2Ctx.mkSymBufs, stackSb, ctx]
  have hCanon37 : envGet (senv51Canon.map (SymVal.eval (symBases sbufs))) 37 = .int .w64 sretPtr := by
    simp [envGet, senv51Canon, SymVal.eval, symBases, sbufs, Enc2Ctx.mkSymBufs, sretSb, ctx]
  rw [evalPromotedOps_b51_postMemcpy_congr symAddr ab tls env51
        (senv51Canon.map (SymVal.eval (symBases sbufs)))
        (by rw [hEnv36, hCanon36]) (by rw [hEnv37, hCanon37])]
  rw [← List.append_nil ((mlkemV5Encaps2_l1.blocks[51]!.ops.drop 28).map PromotedOp.orig)]
  refine bufFuncMReaches_of_stepMlKemOps (bases := symBases sbufs)
    (symMap := enc2SymMap) (allocaMap := enc2AllocaMap)
    (hBases := symBases_agree sbufs) (hSym := ctx.hSym_ok sretSb stackSb)
    (hAlloca := ctx.hAlloca_ok sretSb stackSb rfl)
    (hStep := hStep) (hMatch := ctx.match_mk (matches_constBytes hsretLen (by decide)) hStackM)
    fun m' hMatch' => ?_
  rcases ctx.elim_mk rfl rfl rfl rfl hMatch' with ⟨sretBytes', stackBytes', rfl, hSret', hStack'⟩
  have hSretEq : sretBytes' = sretBytes := hSret'.get_constBytes rfl; subst hSretEq
  have hStackLen' : stackBytes'.length = 6000 := by
    rcases hStack' with ⟨_, hEq, hL, _⟩; cases hEq; exact hL
  have hTerm51 : mlkemV5Encaps2_l1.blocks[51]!.term = .br 52 [10, 8, 57, 6, 14, 16, 19, 18, 2, 4, 0] := rfl
  simp only [evalPromotedOps, hTerm51, evalPromotedTerm]
  apply BufFuncMReaches.ret
  have hEnvGetMap : envGetList (senv'.map (SymVal.eval (symBases sbufs)))
      [10, 8, 57, 6, 14, 16, 19, 18, 2, 4, 0] =
      ([10, 8, 57, 6, 14, 16, 19, 18, 2, 4, 0].map (symEnvGet senv')).map (SymVal.eval (symBases sbufs)) := by
    simp only [envGetList, List.map_map]; refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp, envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases senv'[v]? <;> rfl
  rw [hEnvGetMap, hB52Args, ctx.symBases_eq rfl rfl]
  refine encaps2_v5_b52_loop ctx inv err2 msgPoly hsretLen hStop
    16 0 (by omega) (by omega) stackBytes' f hStackLen' (fun k hk => ?_)
    (fun j hj => by dsimp only [f]; rw [show 16 * (109 + j) = 0x6d0 + 16 * j by omega]; exact poly16_chunk16_eq stack 0x6d0 err2 hErr2 j hj)
    (fun j hj => by dsimp only [f]; rw [show 16 * (151 + j) = 0x970 + 16 * j by omega]; exact poly16_chunk16_eq stack 0x970 msgPoly hMsgPoly j hj)
    (fun j hj _ => by omega)
    (fun j _ hj => by dsimp only [f]; rw [show 16 * (215 + j) = 0xd70 + 16 * j by omega]; exact poly16_chunk16_eq stack 0xd70 inv hInv j hj)
  by_cases hk6 : k = 6
  · subst hk6
    rw [show f 6 = dup8x16 20159#16 from word128_of_slice16_eq (by omega) hCst20159]
    exact (hStack'.get_cache16 (off := 96) (v := dup8x16 20159#16) rfl).2.2
  · by_cases hk11 : k = 11
    · subst hk11
      rw [show f 11 = dup8x16 3329#16 from word128_of_slice16_eq (by omega) hCst3329]
      exact (hStack'.get_cache16 (off := 176) (v := dup8x16 3329#16) rfl).2.2
    · have hMiss : lookupNat [(96, dup8x16 20159#16), (176, dup8x16 3329#16)] (16 * k) = none := by
        simp only [lookupNat, nat_beq_false (show 96 ≠ 16 * k by omega),
          nat_beq_false (show 176 ≠ 16 * k by omega), Bool.false_eq_true, ↓reduceIte]
      exact hStack'.get_chunk16 (f := f) (k := k) rfl hMiss hk

/-- Pure definitional identity tying `neonCompressSerialize4 (vPolyOf inv err2 msgPoly)` to
    `mlkem768Encaps2List es ek` when `inv`, `err2`, `msgPoly` are instantiated from `es`, `ek`. -/
theorem neonCompressSerialize4_vPolyOf_eq_mlkem768Encaps2List (es ek : List (BitVec 8)) :
    let tHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
      (byteDecodeRaw 12 ((ek.drop (384 * i)).take 384)).map fun c => BitVec.ofNat 16 c
    let rHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
      bytesToPoly16 ((es.drop (512 * i)).take 512)
    let err2 : Poly16 := bytesToPoly16 ((es.drop 1536).take 512)
    let msgPoly : Poly16 :=
      (decodeAndDecompress 1 ((es.drop 2048).take 32)).map fun c => BitVec.ofNat 16 c
    let dot : Poly16 := (List.range 3).foldl
      (fun acc j =>
        let prod := neonPolyNttMul16 (tHat.getD j #[]) (rHat.getD j #[])
        Array.ofFn (n := 256) fun ⟨i, _⟩ => acc.getD i 0#16 + prod.getD i 0#16)
      (Array.replicate 256 0#16)
    let inv := neonInvNttMontgomery16 dot
    neonCompressSerialize4 (vPolyOf inv err2 msgPoly) = mlkem768Encaps2List es ek := rfl

end

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2V5Compress
