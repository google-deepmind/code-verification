/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import ProofLib.Arm64.BV.SimdEval
import ProofLib.Arm64.SymExec.BlockChunk

/-!
# ProofLib V5 NEON SIMD Bridges for ML-KEM (`MlKemV5SimdBridges`)

Bridges `ProofLib.Arm64.V4.arm64RawSimdEval` and Tier-1 `BufFuncMReaches ... arm64BufRawSem`
directly to the pure ML-KEM NEON operators in `Poly.{Lane16,SimdOps,Serialize.Common}` and
`Ntt768SimdBase`, covering all 46 `Op.isaRaw` IDs occurring in `MlKemV5Encaps2Decomp` plus
`@[buf_isa_raw]` Tier-1 steppers (`0x0303`/`0x0323`/`0x0343` reuse `Arm64RawStep`'s existing
`@[buf_isa_raw]` entries; `0xbbf0` registers an exact-ID override).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridges

public section

open Arm64 ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 lane64 pack16x8 pack8x16 pack4x32 pack2x64 dup8x16
  ext_lane16 ext_lane32 lane16_pack8x16 lane32_pack4x32 lane64_pack2x64
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSqdmulh4s
  simdSshr8h simdSshl8h simdSshlElem16 simdUshl8h simdUshlElem16
  simdCmeqZero8h simdCmltZero8h simdTbl16b simdExt16b
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdSmull4s simdSmlal4s
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (simdAddv4h)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdAdd4s simdShl4s simdUshr4s simdRev64_4s simdUzp1_4s simdZip1_2d simdZip2_2d
  dup4x32 simdIns16 simdIns32 evalPure_simdSqdmulh8h evalPure_simdSqdmulh4s
  lane16_zipSimdLanes lane32_zipSimdLanes lane16_mapSimdLanes lane32_mapSimdLanes
)

/-! ## 1. Private Lane & Evaluator Helpers -/

private theorem some_v128_eq {u v : BitVec 128} (h : u = v) :
    (some [Val.v128 u] : Option (List Val)) = some [Val.v128 v] := by rw [h]

private theorem mask16_lt {k : Nat} (hk : k < 16) : (0xffff#128).getLsbD k = true := by
  rw [show (0xffff#128 : BitVec 128) = (BitVec.allOnes 16).zeroExtend 128 by decide,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hk, show k < 128 by omega]
private theorem mask16_ge {k : Nat} (hk : 16 ≤ k) : (0xffff#128).getLsbD k = false := by
  rw [show (0xffff#128 : BitVec 128) = BitVec.setWidth 128 (0xffff#16) by decide,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge (0xffff#16) k hk, Bool.and_false]
private theorem mask32_lt {k : Nat} (hk : k < 32) : (0xffffffff#128).getLsbD k = true := by
  rw [show (0xffffffff#128 : BitVec 128) = (BitVec.allOnes 32).zeroExtend 128 by decide,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hk, show k < 128 by omega]
private theorem mask32_ge {k : Nat} (hk : 32 ≤ k) : (0xffffffff#128).getLsbD k = false := by
  rw [show (0xffffffff#128 : BitVec 128) = BitVec.setWidth 128 (0xffffffff#32) by decide,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge (0xffffffff#32) k hk, Bool.and_false]

private theorem setWidth16_and_mask (x : BitVec 128) : (x &&& 0xffff#128).setWidth 16 = x.setWidth 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, mask16_lt hk, Bool.and_true]
private theorem setWidth32_and_mask (x : BitVec 128) : (x &&& 0xffffffff#128).setWidth 32 = x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, mask32_lt hk, Bool.and_true]

private theorem pure_lane8_eq (v : BitVec 128) (i : Fin 16) : AtomSep.Pure.lane8 v i.val = lane8 v i := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [AtomSep.Pure.lane8, lane8, hb, Nat.mul_comm]
private theorem pure_lane16_eq (v : BitVec 128) (i : Fin 8) : AtomSep.Pure.lane16 v i.val = lane16 v i := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [AtomSep.Pure.lane16, lane16, hb, Nat.mul_comm]
private theorem pure_lane32_eq (v : BitVec 128) (i : Fin 4) : AtomSep.Pure.lane32 v i.val = lane32 v i := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [AtomSep.Pure.lane32, lane32, hb, Nat.mul_comm]
private theorem pure_lane64_eq (v : BitVec 128) (i : Fin 2) : AtomSep.Pure.lane64 v i.val = lane64 v i := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [AtomSep.Pure.lane64, lane64, hb, Nat.mul_comm]

private theorem ext_lane64 {u v : BitVec 128} (h : ∀ i : Fin 2, lane64 u i = lane64 v i) : u = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  by_cases h64 : k < 64
  · simpa [lane64, h64] using congrArg (fun x => x.getLsbD k) (h 0)
  · simpa [lane64, show k - 64 < 64 by omega, show 64 + (k - 64) = k by omega] using
      congrArg (fun x => x.getLsbD (k - 64)) (h 1)

private theorem ext_lane8 {u v : BitVec 128} (h : ∀ i : Fin 16, lane8 u i = lane8 v i) : u = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simpa [lane8, show k % 8 < 8 by omega, show 8 * (k / 8) + k % 8 = k by omega] using
    congrArg (fun x => x.getLsbD (k % 8)) (h ⟨k / 8, by omega⟩)

private theorem getLsbD_app8_lo {w : Nat} (hi : BitVec w) (lo : BitVec 8) {b : Nat} (hb : b < 8) :
    (hi ++ lo).getLsbD (8 * 0 + b) = lo.getLsbD b := by rw [BitVec.getLsbD_append]; simp [hb]
private theorem getLsbD_app8_hi {w : Nat} (hi : BitVec w) (lo : BitVec 8) {n b : Nat} :
    (hi ++ lo).getLsbD (8 * (n + 1) + b) = hi.getLsbD (8 * n + b) := by
  rw [BitVec.getLsbD_append]
  simp [show ¬(8 * (n + 1) + b < 8) by omega, show 8 * (n + 1) + b - 8 = 8 * n + b by omega]

private theorem lane8_pack16x8 (f : Fin 16 → BitVec 8) (i : Fin 16) : lane8 (pack16x8 f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb; rcases i with ⟨v, hv⟩
  simp only [lane8, pack16x8, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  match v, hv with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    repeat rw [getLsbD_app8_hi]
    first | exact getLsbD_app8_lo _ _ hb | (simp only [Nat.mul_zero, Nat.zero_add]; rfl)
  | _ + 16, h => omega

private theorem zip16_pack (vn vm : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128)
    (g : BitVec 16 → BitVec 16 → BitVec 16) (h : ∀ a b : BitVec 16, (f (a.zeroExtend 128) (b.zeroExtend 128)).setWidth 16 = g a b) :
    zipSimdLanes true 16 vn vm f = pack8x16 fun i => g (lane16 vn i) (lane16 vm i) := by
  apply ext_lane16; intro i; rw [lane16_zipSimdLanes, lane16_pack8x16, h]
private theorem zip32_pack (vn vm : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128)
    (g : BitVec 32 → BitVec 32 → BitVec 32) (h : ∀ a b : BitVec 32, (f (a.zeroExtend 128) (b.zeroExtend 128)).setWidth 32 = g a b) :
    zipSimdLanes true 32 vn vm f = pack4x32 fun i => g (lane32 vn i) (lane32 vm i) := by
  apply ext_lane32; intro i; rw [lane32_zipSimdLanes, lane32_pack4x32, h]
private theorem map16_pack (vn : BitVec 128) (f : BitVec 128 → BitVec 128) (g : BitVec 16 → BitVec 16)
    (h : ∀ a : BitVec 16, (f (a.zeroExtend 128)).setWidth 16 = g a) :
    mapSimdLanes true 16 vn f = pack8x16 fun i => g (lane16 vn i) := by
  apply ext_lane16; intro i; rw [lane16_mapSimdLanes, lane16_pack8x16, h]
private theorem map32_pack (vn : BitVec 128) (f : BitVec 128 → BitVec 128) (g : BitVec 32 → BitVec 32)
    (h : ∀ a : BitVec 32, (f (a.zeroExtend 128)).setWidth 32 = g a) :
    mapSimdLanes true 32 vn f = pack4x32 fun i => g (lane32 vn i) := by
  apply ext_lane32; intro i; rw [lane32_mapSimdLanes, lane32_pack4x32, h]

private theorem pure_simdSqdmulh16_eq (vn vm : BitVec 128) : AtomSep.Pure.simdSqdmulh16 vn vm = simdSqdmulh8h vn vm := by
  let rb : AtomSep.MachineRegs := { simd := { v0 := vn, v1 := vm } }
  have h1 : AtomSep.evalSimdThreeSamePure? 0#64 true false 1#2 1#5 22#5 0#5 2#5 rb = _ := evalPure_simdSqdmulh8h 0#64 1#5 0#5 2#5 rb
  rw [AtomSep.evalSimdThreeSamePure?_sqdmulh_8h] at h1
  have h3 := congrArg (fun o => o.map fun p => p.2.simd.v2) h1
  simp only [Option.map_some, Option.some.injEq, AtomSep.MachineRegs.orFpsr, AtomSep.MachineRegs.writeVReg128,
    AtomSep.MachineRegs.readVReg128, AtomSep.SimdRegs.write, AtomSep.SimdRegs.read, rb] at h3; exact h3
private theorem pure_simdSqdmulh32_eq (vn vm : BitVec 128) : AtomSep.Pure.simdSqdmulh32 vn vm = simdSqdmulh4s vn vm := by
  let rb : AtomSep.MachineRegs := { simd := { v0 := vn, v1 := vm } }
  have h1 : AtomSep.evalSimdThreeSamePure? 0#64 true false 2#2 1#5 22#5 0#5 2#5 rb = _ := evalPure_simdSqdmulh4s 0#64 1#5 0#5 2#5 rb
  rw [AtomSep.evalSimdThreeSamePure?_sqdmulh_4s] at h1
  have h3 := congrArg (fun o => o.map fun p => p.2.simd.v2) h1
  simp only [Option.map_some, Option.some.injEq, AtomSep.MachineRegs.orFpsr, AtomSep.MachineRegs.writeVReg128,
    AtomSep.MachineRegs.readVReg128, AtomSep.SimdRegs.write, AtomSep.SimdRegs.read, rb] at h3; exact h3
private theorem pure_simdSshr16_eq (vn : BitVec 128) (s : Nat) :
    AtomSep.Pure.simdSshr16 vn s = simdSshr8h vn s := by
  apply ext_lane16; intro i
  rw [← pure_lane16_eq, AtomSep.Pure.lane16_simdSshr16 vn s i.isLt, pure_lane16_eq]; simp [simdSshr8h]

private theorem shift_lane16_eq (u : Bool) (a b : BitVec 16) :
    (let shInt : Int := ((b.zeroExtend 128).truncate 8).toInt
     if shInt ≥ 0 then
       let amt := shInt.toNat; if amt ≥ 16 then 0#128 else ((a.zeroExtend 128) <<< amt) &&& 0xffff#128
     else
       let amt := (-shInt).toNat
       if u || !(a.zeroExtend 128).getLsbD 15 then if amt ≥ 16 then 0#128 else (a.zeroExtend 128) >>> amt
       else if amt ≥ 16 then 0xffff#128
            else (((a.zeroExtend 128) >>> amt) ||| (0xffff#128 <<< (16 - amt))) &&& 0xffff#128
    ).setWidth 16 = if u then simdUshlElem16 a b else simdSshlElem16 a b := by
  have htr : (b.zeroExtend 128).truncate 8 = b.truncate 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk]
  have hmsb : (a.zeroExtend 128).getLsbD 15 = a.msb := by simp [BitVec.msb_eq_getLsbD_last]
  simp only [htr, hmsb, simdSshlElem16, simdUshlElem16]; set s := (b.truncate 8).toInt
  by_cases hs : s ≥ 0
  · simp only [hs, ↓reduceIte, ite_self]; set amt := s.toNat; by_cases h16 : amt ≥ 16
    · simp only [h16, ↓reduceIte]; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk, show k < amt by omega]
    · simp only [h16, ↓reduceIte, setWidth16_and_mask]; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [BitVec.zeroExtend, hk]
  · simp only [hs, ↓reduceIte]; set amt := (-s).toNat; cases u
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk; rw [BitVec.getLsbD_sshiftRight]; cases hma : a.msb
      · simp only [Bool.not_false, ↓reduceIte]; by_cases h16 : amt ≥ 16
        · simp [h16, show ¬(amt + k < 16) by omega]
        · simp only [h16, ↓reduceIte, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
            hk, decide_true, Bool.true_and]
          by_cases hak : amt + k < 16
          · simp [hak, show ¬(16 ≤ k) by omega, show amt + k < 128 by omega]
          · simp [hak, show ¬(16 ≤ k) by omega, BitVec.getLsbD_of_ge a (amt + k) (by omega)]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; by_cases h16 : amt ≥ 16
        · simp only [h16, ↓reduceIte, BitVec.getLsbD_setWidth, mask16_lt hk, hk,
            show ¬(16 ≤ k) by omega, show ¬(amt + k < 16) by omega, decide_true, Bool.true_and, decide_false, Bool.not_false]
        · simp only [h16, ↓reduceIte, setWidth16_and_mask, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
            BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
            hk, decide_true, Bool.true_and]
          by_cases hak : amt + k < 16
          · simp [hak, show ¬(16 ≤ k) by omega, show amt + k < 128 by omega, show k < 16 - amt by omega]
          · simp [hak, show ¬(16 ≤ k) by omega, show k < 128 by omega, show ¬(k < 16 - amt) by omega,
              mask16_lt (show k - (16 - amt) < 16 by omega)]
    · simp only [Bool.true_or, ↓reduceIte]; by_cases h16 : amt ≥ 16
      · simp only [h16, ↓reduceIte]; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.getLsbD_of_ge a (amt + k) (by omega)]
      · simp only [h16, ↓reduceIte]; apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk, show k + amt < 128 by omega, Nat.add_comm]

private theorem insGpr16_eq_simdIns16 (vd : BitVec 128) (xn : BitVec 64) (idx : Fin 8) :
    (vd &&& ~~~(0xffff#128 <<< (idx.val * 16))) ||| ((xn.zeroExtend 128 &&& 0xffff#128) <<< (idx.val * 16)) =
    simdIns16 vd idx.val (xn.truncate 16) := by
  apply ext_lane16; intro i; simp only [simdIns16, lane16_pack8x16]
  apply BitVec.eq_of_getLsbD_eq; intro b hb; have hpos : 16 * i.val + b < 128 := by omega
  simp only [lane16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hb, hpos, decide_true, Bool.true_and]
  by_cases heq : i.val = idx.val
  · have hi : i = idx := Fin.ext heq; subst hi
    simp [show ¬(16 * i.val + b < i.val * 16) by omega, show 16 * i.val + b - i.val * 16 = b by omega,
      hb, show b < 128 by omega, BitVec.zeroExtend, BitVec.truncate]
  · simp only [heq, ↓reduceIte]; by_cases hlt : 16 * i.val + b < idx.val * 16
    · simp [hlt, hb]
    · simp [hlt, hb, mask16_ge (show 16 ≤ 16 * i.val + b - idx.val * 16 by omega)]

private theorem getSimdLane16_half (q : Bool) (v : BitVec 128) (i : Fin 4) :
    getSimdLane (if q then v >>> 64 else v) 16 i.val =
      (lane16 v (if q then ⟨4 + i.val, by omega⟩ else ⟨i.val, by omega⟩)).zeroExtend 128 := by
  have h16 : ((1#128 <<< 16) - 1#128 : BitVec 128) = 0xffff#128 := by decide
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getSimdLane, h16, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  by_cases hk16 : k < 16
  · rw [mask16_lt hk16, Bool.and_true]; cases q
    · simp [lane16, hk16, show 16 * i.val + k = i.val * 16 + k by omega]
    · simp [lane16, hk16, show 16 * (4 + i.val) + k = 64 + (i.val * 16 + k) by omega]
  · rw [mask16_ge (show 16 ≤ k by omega), Bool.and_false]; exact (BitVec.getLsbD_of_ge _ k (by omega)).symm
private theorem getSimdLane32_eq (v : BitVec 128) (i : Fin 4) :
    getSimdLane v 32 i.val = (lane32 v i).zeroExtend 128 := by
  have h32 : ((1#128 <<< 32) - 1#128 : BitVec 128) = 0xffffffff#128 := by decide
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [getSimdLane, h32, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  by_cases hk32 : k < 32
  · rw [mask32_lt hk32, Bool.and_true]; simp [lane32, hk32, show 32 * i.val + k = i.val * 32 + k by omega]
  · rw [mask32_ge (show 32 ≤ k by omega), Bool.and_false]; exact (BitVec.getLsbD_of_ge _ k (by omega)).symm

private theorem simdLaneSInt_zext {w : Nat} (hw : w ≤ 128) (a : BitVec w)
    (hm : ((1#128 <<< w) - 1#128 : BitVec 128) = (BitVec.allOnes w).zeroExtend 128) :
    simdLaneSInt w (a.zeroExtend 128) = a.toInt := by
  have hmask : (a.zeroExtend 128 &&& ((1#128 <<< w) - 1#128)) = a.zeroExtend 128 := by
    rw [hm]; apply BitVec.eq_of_getLsbD_eq; intro k hk
    by_cases hkw : k < w
    · simp [BitVec.zeroExtend, hk, hkw]
    · simp [BitVec.zeroExtend, hk, hkw, BitVec.getLsbD_of_ge a k (by omega)]
  have hmsb : (a.zeroExtend 128).getLsbD (w - 1) = a.msb := by
    rw [BitVec.msb_eq_getLsbD_last]; simp [BitVec.zeroExtend, show w - 1 < 128 by omega]
  have hlt : a.toNat < 2 ^ 128 := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hw)
  simp only [simdLaneSInt, simdLaneUInt, hmask, hmsb, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
  rw [BitVec.toInt_eq_msb_cond]; cases a.msb <;> simp [Nat.shiftLeft_eq]
private theorem setWidth32_ofInt128 (z : Int) : (BitVec.ofInt 128 z).setWidth 32 = BitVec.ofInt 32 z := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]; omega
private theorem ofInt32_mul_sext (a b : BitVec 16) : BitVec.ofInt 32 (a.toInt * b.toInt) = a.signExtend 32 * b.signExtend 32 := by
  apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_ofInt, BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_signExtend_of_le (by omega)]
private theorem evalSimdThreeDiff_smull4s_eq (q : Bool) (vn vm : BitVec 128) :
    AsmCore.evalSimdThreeDiff q false 1#2 12#4 0#128 vn vm = simdSmull4s q vn vm := by
  apply ext_lane32; intro i; rw [← pure_lane32_eq]
  change AtomSep.Pure.lane32 ((List.range 4).foldl (fun acc j =>
    acc ||| (((BitVec.ofInt 128 (simdLaneSInt 16 (getSimdLane (if q then vn >>> 64 else vn) 16 j) *
      simdLaneSInt 16 (getSimdLane (if q then vm >>> 64 else vm) 16 j))) &&& 0xffffffff#128) <<< (j * 32))) 0#128) i.val = _
  rw [AtomSep.lane32_foldl_range 4 _ i.isLt]; simp only [i.isLt, ↓reduceIte]
  rw [setWidth32_ofInt128, getSimdLane16_half, getSimdLane16_half,
      simdLaneSInt_zext (by omega) _ (by decide), simdLaneSInt_zext (by omega) _ (by decide), ofInt32_mul_sext]; simp [simdSmull4s]
private theorem evalSimdThreeDiff_smlal4s_eq (q : Bool) (vd vn vm : BitVec 128) :
    AsmCore.evalSimdThreeDiff q false 1#2 8#4 vd vn vm = simdSmlal4s q vd vn vm := by
  apply ext_lane32; intro i; rw [← pure_lane32_eq]
  change AtomSep.Pure.lane32 ((List.range 4).foldl (fun acc j =>
    acc ||| (((BitVec.ofInt 128 (simdLaneSInt 32 (getSimdLane vd 32 j) +
      simdLaneSInt 16 (getSimdLane (if q then vn >>> 64 else vn) 16 j) *
      simdLaneSInt 16 (getSimdLane (if q then vm >>> 64 else vm) 16 j))) &&& 0xffffffff#128) <<< (j * 32))) 0#128) i.val = _
  rw [AtomSep.lane32_foldl_range 4 _ i.isLt]; simp only [i.isLt, ↓reduceIte]
  rw [setWidth32_ofInt128, getSimdLane32_eq, getSimdLane16_half, getSimdLane16_half,
      simdLaneSInt_zext (by omega) _ (by decide), simdLaneSInt_zext (by omega) _ (by decide),
      simdLaneSInt_zext (by omega) _ (by decide), BitVec.ofInt_add, BitVec.ofInt_toInt, ofInt32_mul_sext]; simp [simdSmlal4s]
private theorem revDword_32_eq (d : BitVec 64) :
    ((0#64 ||| (((d >>> 0) &&& 0xffffffff#64) <<< 32)) ||| (((d >>> 32) &&& 0xffffffff#64) <<< 0)) =
      d.extractLsb' 0 32 ++ d.extractLsb' 32 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [show (0xffffffff#64 : BitVec 64) = (BitVec.allOnes 32).zeroExtend 64 by decide, BitVec.getLsbD_append]
  by_cases h32 : k < 32
  · simp [BitVec.zeroExtend, h32, hk, show 32 + k = k + 32 by omega]
  · simp [BitVec.zeroExtend, h32, hk, show k - 32 < 32 by omega, show k - 32 < 64 by omega]

/-! ## 2. `arm64RawSimdEval` Bridge Theorems (All 46 `MlKemV5Encaps2Decomp` IDs) -/

/-! ### 2.1 Scalar ↔ V128, FMOV, & Bitwise 16B -/

theorem arm64RawSimdEval_scalarToV128_w32 (v : BitVec 32) : arm64RawSimdEval 0x0102 [.int .w32 v] = some [.v128 (v.zeroExtend 128)] := rfl
theorem arm64RawSimdEval_scalarToV128_w64 (v : BitVec 64) : arm64RawSimdEval 0x0103 [.int .w64 v] = some [.v128 (v.zeroExtend 128)] := rfl
theorem arm64RawSimdEval_fmovWFromS (vn : BitVec 128) : arm64RawSimdEval 0x0110 [.v128 vn] = some [.int .w64 ((vn.truncate 32).zeroExtend 64)] := rfl
theorem arm64RawSimdEval_fmovSFromW (xn : BitVec 64) : arm64RawSimdEval 0x0113 [.int .w64 xn] = some [.v128 ((xn.truncate 32).zeroExtend 128)] := rfl
theorem arm64RawSimdEval_and16b (vn vm : BitVec 128) : arm64RawSimdEval 0x0303 [.v128 vn, .v128 vm] = some [.v128 (vn &&& vm)] := rfl
theorem arm64RawSimdEval_bic16b (vn vm : BitVec 128) : arm64RawSimdEval 0x0323 [.v128 vn, .v128 vm] = some [.v128 (vn &&& ~~~vm)] := rfl
theorem arm64RawSimdEval_orr16b (vn vm : BitVec 128) : arm64RawSimdEval 0x0343 [.v128 vn, .v128 vm] = some [.v128 (vn ||| vm)] := rfl

/-! ### 2.2 8H & 4S Arithmetic & Variable Shifts -/

private theorem evalThreeSame_eq {r : RawId} (u : Bool) (sz : BitVec 2) (opc : BitVec 5) {vn vm out : BitVec 128}
    (hk : SimdRawKey.ofRawId? r = some (.threeSame true u sz opc)) (h5 : (opc == 5#5) = false)
    (hv : simdThreeSameValid true u sz opc = true) (hrd : simdThreeSameReadsRd u sz opc = false)
    (heq : evalSimdThreeSameVal true u sz opc 0#128 vn vm = some out) :
    arm64RawSimdEval r [.v128 vn, .v128 vm] = some [.v128 out] := by
  unfold arm64RawSimdEval; rw [hk]; simp only [h5, hv, hrd, Bool.false_eq_true, ↓reduceIte, heq, Option.map]
theorem arm64RawSimdEval_sshl8h (vn vm : BitVec 128) : arm64RawSimdEval 0x0328 [.v128 vn, .v128 vm] = some [.v128 (simdSshl8h vn vm)] :=
  evalThreeSame_eq false 1#2 8#5 (by decide) (by decide) (by decide) (by decide) <| by
    simp only [evalSimdThreeSameVal, show (8 <<< (1#2).toNat) = 16 by decide, show (1#128 <<< 16) - 1#128 = (0xffff#128 : BitVec 128) by decide, ↓reduceIte]
    exact congrArg some (zip16_pack vn vm _ simdSshlElem16 fun a b => by simpa using shift_lane16_eq false a b)
theorem arm64RawSimdEval_add8h (vn vm : BitVec 128) : arm64RawSimdEval 0x0330 [.v128 vn, .v128 vm] = some [.v128 (simdAdd8h vn vm)] :=
  evalThreeSame_eq false 1#2 16#5 (by decide) (by decide) (by decide) (by decide) <| by
    simp only [evalSimdThreeSameVal, show (8 <<< (1#2).toNat) = 16 by decide, Bool.false_eq_true, ↓reduceIte]
    exact congrArg some (zip16_pack vn vm _ (· + ·) fun a b => by rw [BitVec.setWidth_add _ _ (by omega)]; simp)
theorem arm64RawSimdEval_mla8h (vd vn vm : BitVec 128) : arm64RawSimdEval 0x0332 [.v128 vd, .v128 vn, .v128 vm] = some [.v128 (simdMla8h vd vn vm)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x0332 = some (.threeSame true false 1#2 18#5) by decide]
  simp only [simdThreeSameValid, simdThreeSameReadsRd, evalSimdThreeSameVal, evalSimdThreeSameExt,
    show (8 <<< (1#2).toNat) = 16 by decide, Bool.false_eq_true, ↓reduceIte, Except.toOption, Option.map]
  refine some_v128_eq ?_; apply ext_lane16; intro i
  rw [lane16_zipSimdLanes, lane16_zipSimdLanes]; simp only [simdMla8h, lane16_pack8x16, BitVec.zeroExtend]
  rw [BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_mul _ _ (by omega)]; simp
theorem arm64RawSimdEval_mul8h (vn vm : BitVec 128) : arm64RawSimdEval 0x0333 [.v128 vn, .v128 vm] = some [.v128 (simdMul8h vn vm)] :=
  evalThreeSame_eq false 1#2 19#5 (by decide) (by decide) (by decide) (by decide) <| by
    simp only [evalSimdThreeSameVal, evalSimdThreeSameExt, show (8 <<< (1#2).toNat) = 16 by decide, ↓reduceIte, Except.toOption]
    exact congrArg some (zip16_pack vn vm _ (· * ·) fun a b => by rw [BitVec.setWidth_mul _ _ (by omega)]; simp)
theorem arm64RawSimdEval_sqdmulh8h (vn vm : BitVec 128) : arm64RawSimdEval 0x0336 [.v128 vn, .v128 vm] = some [.v128 (simdSqdmulh8h vn vm)] :=
  evalThreeSame_eq false 1#2 22#5 (by decide) (by decide) (by decide) (by decide) <| by dsimp only [evalSimdThreeSameVal]; rw [AtomSep.evalSimdThreeSameExt_sqdmulh_8h, pure_simdSqdmulh16_eq]; rfl
theorem arm64RawSimdEval_add4s (vn vm : BitVec 128) : arm64RawSimdEval 0x0350 [.v128 vn, .v128 vm] = some [.v128 (simdAdd4s vn vm)] :=
  evalThreeSame_eq false 2#2 16#5 (by decide) (by decide) (by decide) (by decide) <| by
    simp only [evalSimdThreeSameVal, show (8 <<< (2#2).toNat) = 32 by decide, Bool.false_eq_true, ↓reduceIte]
    exact congrArg some (zip32_pack vn vm _ (· + ·) fun a b => by rw [BitVec.setWidth_add _ _ (by omega)]; simp)
theorem arm64RawSimdEval_sqdmulh4s (vn vm : BitVec 128) : arm64RawSimdEval 0x0356 [.v128 vn, .v128 vm] = some [.v128 (simdSqdmulh4s vn vm)] :=
  evalThreeSame_eq false 2#2 22#5 (by decide) (by decide) (by decide) (by decide) <| by dsimp only [evalSimdThreeSameVal]; rw [AtomSep.evalSimdThreeSameExt_sqdmulh_4s, pure_simdSqdmulh32_eq]; rfl
theorem arm64RawSimdEval_ushl8h (vn vm : BitVec 128) : arm64RawSimdEval 0x03a8 [.v128 vn, .v128 vm] = some [.v128 (simdUshl8h vn vm)] :=
  evalThreeSame_eq true 1#2 8#5 (by decide) (by decide) (by decide) (by decide) <| by
    simp only [evalSimdThreeSameVal, show (8 <<< (1#2).toNat) = 16 by decide, show (1#128 <<< 16) - 1#128 = (0xffff#128 : BitVec 128) by decide, ↓reduceIte]
    exact congrArg some (zip16_pack vn vm _ simdUshlElem16 fun a b => by simpa using shift_lane16_eq true a b)
theorem arm64RawSimdEval_sub8h (vn vm : BitVec 128) : arm64RawSimdEval 0x03b0 [.v128 vn, .v128 vm] = some [.v128 (simdSub8h vn vm)] :=
  evalThreeSame_eq true 1#2 16#5 (by decide) (by decide) (by decide) (by decide) <| by
    simp only [evalSimdThreeSameVal, show (8 <<< (1#2).toNat) = 16 by decide, ↓reduceIte]
    exact congrArg some (zip16_pack vn vm _ (· - ·) fun a b => by rw [AtomSep.BV.bv_setWidth_sub_of_le _ _ (by omega)]; simp)

/-! ### 2.3 Two-Reg Misc & Across-Lanes (`0x0529`, `0x052a`, `0x0540`, `0x063b`) -/

theorem arm64RawSimdEval_cmeqZero8h (vn : BitVec 128) : arm64RawSimdEval 0x0529 [.v128 vn] = some [.v128 (simdCmeqZero8h vn)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x0529 = some (.twoRegMisc true false 1#2 9#5) by decide]
  simp only [simdTwoRegMiscValid, simdTwoRegMiscReadsRd, evalSimdTwoRegMiscVal, show (8 <<< (1#2).toNat) = 16 by decide,
    show (1#128 <<< 16) - 1#128 = (0xffff#128 : BitVec 128) by decide, ↓reduceIte, Option.map]
  exact some_v128_eq (map16_pack vn _ (fun a => if a == 0#16 then 0xffff#16 else 0#16) fun a => by
    by_cases h : a = 0#16
    · subst h; decide
    · have h1 : (a.zeroExtend 128 == 0#128) = false := by
        rw [beq_eq_false_iff_ne]; intro heq; apply h; simpa using congrArg (BitVec.setWidth 16) heq
      simp [h1, beq_eq_false_iff_ne.mpr h])
theorem arm64RawSimdEval_cmltZero8h (vn : BitVec 128) : arm64RawSimdEval 0x052a [.v128 vn] = some [.v128 (simdCmltZero8h vn)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x052a = some (.twoRegMisc true false 1#2 10#5) by decide]
  simp only [simdTwoRegMiscValid, simdTwoRegMiscReadsRd, evalSimdTwoRegMiscVal, show (8 <<< (1#2).toNat) = 16 by decide,
    show (1#128 <<< 16) - 1#128 = (0xffff#128 : BitVec 128) by decide, ↓reduceIte, Option.map]
  exact some_v128_eq (map16_pack vn _ (fun a => if a.toInt < 0 then 0xffff#16 else 0#16) fun a => by
    have hbit : (a.zeroExtend 128).getLsbD 15 = a.msb := by simp [BitVec.msb_eq_getLsbD_last]
    have hlt : a.msb = decide (a.toInt < 0) := by rw [BitVec.toInt_eq_msb_cond]; have := a.isLt; cases a.msb <;> simp; omega
    rw [hbit, hlt]; by_cases h : a.toInt < 0 <;> simp [h])
theorem arm64RawSimdEval_rev64_4s (vn : BitVec 128) : arm64RawSimdEval 0x0540 [.v128 vn] = some [.v128 (simdRev64_4s vn)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x0540 = some (.twoRegMisc true false 2#2 0#5) by decide]
  simp only [simdTwoRegMiscValid, simdTwoRegMiscReadsRd, evalSimdTwoRegMiscVal, show (8 <<< (2#2).toNat) = 32 by decide,
    show (64 / 32 : Nat) = 2 by decide, show (1#64 <<< 32) - 1#64 = (0xffffffff#64 : BitVec 64) by decide, ↓reduceIte, Option.map]
  refine some_v128_eq ?_
  have hrun : ∀ d : BitVec 64, Id.run (do
      let mut acc : BitVec 64 := 0#64
      for i in [0:2] do acc := acc ||| (((d >>> (i * 32)) &&& 0xffffffff#64) <<< ((2 - 1 - i) * 32))
      return acc) = d.extractLsb' 0 32 ++ d.extractLsb' 32 32 := fun d => by simpa [Id.run, List.range', Pure.pure, Bind.bind] using revDword_32_eq d
  simp only [hrun]; apply ext_lane32; intro ⟨v, hv⟩; simp only [simdRev64_4s, lane32_pack4x32]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [lane32, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]; rw [BitVec.getLsbD_append]
  match v, hv with
  | 0, _ => simp only [show 32 * 0 + b < 64 by omega, ↓reduceIte]; rw [BitVec.getLsbD_append]; simp [hb, show 32 + b < 64 by omega]
  | 1, _ => simp only [show 32 * 1 + b < 64 by omega, ↓reduceIte]; rw [BitVec.getLsbD_append]; simp [show ¬(32 + b < 32) by omega, hb, show b < 64 by omega]
  | 2, _ => simp only [show ¬(32 * 2 + b < 64) by omega, ↓reduceIte]; rw [BitVec.getLsbD_append]; simp [hb, show 32 + b < 64 by omega, show 64 + (32 + b) = 96 + b by omega]
  | 3, _ => simp only [show ¬(32 * 3 + b < 64) by omega, ↓reduceIte]; rw [BitVec.getLsbD_append]; simp [show 96 + b - 64 = 32 + b by omega, show ¬(32 + b < 32) by omega, hb, show b < 64 by omega]
  | _ + 4, h => omega
theorem arm64RawSimdEval_addv4h (vn : BitVec 128) : arm64RawSimdEval 0x063b [.v128 vn] = some [.v128 ((simdAddv4h vn).zeroExtend 128)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x063b = some (.acrossLanes false false 1#2 27#5) by decide]
  simp only [simdAcrossLanesValid, evalSimdAcrossLanesVal, show (8 <<< (1#2).toNat) = 16 by decide, show (64 / 16 : Nat) = 4 by decide,
    show (1#128 <<< 16) - 1#128 = (0xffff#128 : BitVec 128) by decide, show (27#5 == 3#5) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.map]
  refine some_v128_eq ?_
  have htot : Id.run (do
      let mut acc : BitVec 128 := 0#128; for i in [0:4] do acc := acc + ((vn >>> (i * 16)) &&& 0xffff#128)
      return acc) = (vn &&& 0xffff#128) + ((vn >>> 16) &&& 0xffff#128) + ((vn >>> 32) &&& 0xffff#128) + ((vn >>> 48) &&& 0xffff#128) := by
    simp [Id.run, List.range', Pure.pure, Bind.bind]
  have hand : ∀ x : BitVec 128, x &&& 0xffff#128 = (x.setWidth 16).zeroExtend 128 := fun x => by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    by_cases hk16 : k < 16
    · simp [BitVec.zeroExtend, hk16, hk]
    · simp [mask16_ge (show 16 ≤ k by omega), BitVec.zeroExtend, hk16]
  have hlane : ∀ i : Fin 4, ((vn >>> (i.val * 16)) &&& 0xffff#128).setWidth 16 = lane16 vn ⟨i.val, by omega⟩ := fun i => by
    rw [setWidth16_and_mask]; apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [lane16, hb, show 16 * i.val + b = i.val * 16 + b by omega, show b < 128 by omega]
  rw [htot, hand, BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_add _ _ (by omega)]
  have h0 : (vn &&& 0xffff#128).setWidth 16 = lane16 vn 0 := by simpa using hlane 0
  have h1 : ((vn >>> 16) &&& 0xffff#128).setWidth 16 = lane16 vn 1 := hlane 1
  have h2 : ((vn >>> 32) &&& 0xffff#128).setWidth 16 = lane16 vn 2 := hlane 2
  have h3 : ((vn >>> 48) &&& 0xffff#128).setWidth 16 = lane16 vn 3 := hlane 3
  rw [h0, h1, h2, h3, simdAddv4h, BitVec.add_assoc]

/-! ### 2.4 Permute, `EXT`, `TBL` (`0x082a`..`0x0888`) -/

private theorem evalPermute_eq {r : RawId} (size : BitVec 2) (opc : BitVec 3) {vn vm out : BitVec 128}
    (hk : SimdRawKey.ofRawId? r = some (.permute true size opc)) (hv : simdPermuteValid true size opc = true)
    (heq : AtomSep.evalSimdPermuteVal true size opc vn vm = out) :
    arm64RawSimdEval r [.v128 vn, .v128 vm] = some [.v128 out] := by unfold arm64RawSimdEval; rw [hk]; simp only [hv, ↓reduceIte, heq]
theorem arm64RawSimdEval_trn1_8h (vn vm : BitVec 128) : arm64RawSimdEval 0x082a [.v128 vn, .v128 vm] = some [.v128 (simdTrn1_8h vn vm)] :=
  evalPermute_eq 1#2 2#3 (by decide) (by decide) <| by
    rw [AtomSep.evalSimdPermuteVal_trn1_8h]; apply ext_lane16; intro ⟨v, hv⟩
    rw [← pure_lane16_eq, AtomSep.Pure.lane16_trn1 vn vm hv]; simp only [simdTrn1_8h, lane16_pack8x16]
    match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp; rw [← pure_lane16_eq]; rfl | _ + 8, h => omega
theorem arm64RawSimdEval_trn2_8h (vn vm : BitVec 128) : arm64RawSimdEval 0x082e [.v128 vn, .v128 vm] = some [.v128 (simdTrn2_8h vn vm)] :=
  evalPermute_eq 1#2 6#3 (by decide) (by decide) <| by
    rw [AtomSep.evalSimdPermuteVal_trn2_8h]; apply ext_lane16; intro ⟨v, hv⟩
    rw [← pure_lane16_eq, AtomSep.Pure.lane16_trn2 vn vm hv]; simp only [simdTrn2_8h, lane16_pack8x16]
    match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp; rw [← pure_lane16_eq]; rfl | _ + 8, h => omega
theorem arm64RawSimdEval_uzp1_4s (vn vm : BitVec 128) : arm64RawSimdEval 0x0831 [.v128 vn, .v128 vm] = some [.v128 (simdUzp1_4s vn vm)] :=
  evalPermute_eq 2#2 1#3 (by decide) (by decide) <| by
    rw [AtomSep.evalSimdPermuteVal_uzp1_4s]; apply ext_lane32; intro ⟨v, hv⟩
    rw [← pure_lane32_eq, AtomSep.Pure.lane32_uzp1 vn vm hv]; simp only [simdUzp1_4s, lane32_pack4x32]
    match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ => simp; rw [← pure_lane32_eq]; rfl | _ + 4, h => omega
theorem arm64RawSimdEval_trn1_4s (vn vm : BitVec 128) : arm64RawSimdEval 0x0832 [.v128 vn, .v128 vm] = some [.v128 (simdTrn1_4s vn vm)] :=
  evalPermute_eq 2#2 2#3 (by decide) (by decide) <| by
    rw [AtomSep.evalSimdPermuteVal_trn1_4s]; apply ext_lane32; intro ⟨v, hv⟩
    rw [← pure_lane32_eq, AtomSep.Pure.lane32_trn1 vn vm hv]; simp only [simdTrn1_4s, lane32_pack4x32]
    match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ => simp; rw [← pure_lane32_eq]; rfl | _ + 4, h => omega
theorem arm64RawSimdEval_trn2_4s (vn vm : BitVec 128) : arm64RawSimdEval 0x0836 [.v128 vn, .v128 vm] = some [.v128 (simdTrn2_4s vn vm)] :=
  evalPermute_eq 2#2 6#3 (by decide) (by decide) <| by
    rw [AtomSep.evalSimdPermuteVal_trn2_4s]; apply ext_lane32; intro ⟨v, hv⟩
    rw [← pure_lane32_eq, AtomSep.Pure.lane32_trn2 vn vm hv]; simp only [simdTrn2_4s, lane32_pack4x32]
    match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ => simp; rw [← pure_lane32_eq]; rfl | _ + 4, h => omega
theorem arm64RawSimdEval_zip1_2d (vn vm : BitVec 128) : arm64RawSimdEval 0x083b [.v128 vn, .v128 vm] = some [.v128 (simdZip1_2d vn vm)] :=
  evalPermute_eq 3#2 3#3 (by decide) (by decide) <| by
    rw [AtomSep.evalSimdPermuteVal_zip1_2d]; apply ext_lane64; intro ⟨v, hv⟩
    rw [← pure_lane64_eq, AtomSep.Pure.lane64_zip1 vn vm hv]; simp only [simdZip1_2d, lane64_pack2x64]
    match v, hv with | 0, _ | 1, _ => simp; rw [← pure_lane64_eq]; rfl | _ + 2, h => omega
theorem arm64RawSimdEval_zip2_2d (vn vm : BitVec 128) : arm64RawSimdEval 0x083f [.v128 vn, .v128 vm] = some [.v128 (simdZip2_2d vn vm)] :=
  evalPermute_eq 3#2 7#3 (by decide) (by decide) <| by
    rw [AtomSep.evalSimdPermuteVal_zip2_2d]; apply ext_lane64; intro ⟨v, hv⟩
    rw [← pure_lane64_eq, AtomSep.Pure.lane64_zip2 vn vm hv]; simp only [simdZip2_2d, lane64_pack2x64]
    match v, hv with | 0, _ | 1, _ => simp; rw [← pure_lane64_eq]; rfl | _ + 2, h => omega
theorem arm64RawSimdEval_ext16b_8 (vn vm : BitVec 128) : arm64RawSimdEval 0x0858 [.v128 vn, .v128 vm] = some [.v128 (simdExt16b vn vm 8)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x0858 = some (.ext true 8#4) by decide]
  simp only [simdExtValid, evalSimdExtVal, ↓reduceIte]; refine some_v128_eq ?_; apply ext_lane8; intro i; rw [simdExt16b, lane8_pack16x8]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have hpos : 8 * i.val + b < 128 := by omega
  have h8 : (8#4).toNat * 8 = 64 := by decide
  simp only [lane8, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, h8, hb, hpos, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_append]; by_cases hi8 : i.val + 8 < 16
  · simp [hi8, hb, show 64 + (8 * i.val + b) < 128 by omega, show 8 * (i.val + 8) + b = 64 + (8 * i.val + b) by omega]
  · simp [hi8, hb, show i.val - 8 < 16 by omega, show ¬(64 + (8 * i.val + b) < 128) by omega, show 8 * (i.val - 8) + b = 64 + (8 * i.val + b) - 128 by omega]
theorem arm64RawSimdEval_tbl16b (vn vm : BitVec 128) : arm64RawSimdEval 0x0888 [.v128 vn, .v128 vm] = some [.v128 (simdTbl16b vn vm)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x0888 = some (.tbl true 0#2 false) by decide]
  simp only [evalSimdTblArgs, Bool.false_eq_true, ↓reduceIte]; rw [AtomSep.evalSimdTblVal_tbl1]
  refine some_v128_eq ?_; apply ext_lane8; intro i
  rw [← pure_lane8_eq, AtomSep.Pure.lane8_tbl1 vn vm i.isLt, pure_lane8_eq, simdTbl16b, lane8_pack16x8]
  by_cases h : (lane8 vm i).toNat < 16
  · simp only [h, ↓reduceIte, ↓reduceDIte]; exact pure_lane8_eq vn ⟨(lane8 vm i).toNat, h⟩
  · simp [h]

/-! ### 2.5 Widening `threeDiff` & Lane Insert (`0x0918`..`0x0a22`) -/

theorem arm64RawSimdEval_smlal4s (vd vn vm : BitVec 128) : arm64RawSimdEval 0x0918 [.v128 vd, .v128 vn, .v128 vm] = some [.v128 (simdSmlal4s false vd vn vm)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x0918 = some (.threeDiff false false 1#2 8#4) by decide]; dsimp only [validSimdThreeDiff, simdThreeDiffReadsRd]; exact some_v128_eq (evalSimdThreeDiff_smlal4s_eq false vd vn vm)
theorem arm64RawSimdEval_smull4s (vn vm : BitVec 128) : arm64RawSimdEval 0x091c [.v128 vn, .v128 vm] = some [.v128 (simdSmull4s false vn vm)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x091c = some (.threeDiff false false 1#2 12#4) by decide]; dsimp only [validSimdThreeDiff, simdThreeDiffReadsRd]; exact some_v128_eq (evalSimdThreeDiff_smull4s_eq false vn vm)
theorem arm64RawSimdEval_smlal2_4s (vd vn vm : BitVec 128) : arm64RawSimdEval 0x0998 [.v128 vd, .v128 vn, .v128 vm] = some [.v128 (simdSmlal4s true vd vn vm)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x0998 = some (.threeDiff true false 1#2 8#4) by decide]; dsimp only [validSimdThreeDiff, simdThreeDiffReadsRd]; exact some_v128_eq (evalSimdThreeDiff_smlal4s_eq true vd vn vm)
theorem arm64RawSimdEval_smull2_4s (vn vm : BitVec 128) : arm64RawSimdEval 0x099c [.v128 vn, .v128 vm] = some [.v128 (simdSmull4s true vn vm)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x099c = some (.threeDiff true false 1#2 12#4) by decide]; dsimp only [validSimdThreeDiff, simdThreeDiffReadsRd]; exact some_v128_eq (evalSimdThreeDiff_smull4s_eq true vn vm)
theorem arm64RawSimdEval_ins32_2 (vt : BitVec 128) (v : BitVec 32) : arm64RawSimdEval 0x0a22 [.v128 vt, .int .w32 v] = some [.v128 (simdIns32 vt 2 v)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x0a22 = some (.simdLaneInsert .w32 2#4) by decide]
  refine some_v128_eq ?_; apply ext_lane32; intro i
  simp only [simdIns32, lane32_pack4x32, setSimdLane, show ((1#128 <<< 32) - 1#128 : BitVec 128) = 0xffffffff#128 by decide, show (2#4).toNat * 32 = 64 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro b hb; have hpos : 32 * i.val + b < 128 := by omega
  simp only [lane32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hb, hpos, decide_true, Bool.true_and]
  by_cases hi2 : i.val = 2
  · simp [hi2, show ¬(64 + b < 64) by omega, hb, show b < 128 by omega, BitVec.zeroExtend]
  · simp only [hi2, ↓reduceIte]; by_cases hlt : 32 * i.val + b < 64
    · simp [hlt, hb]
    · simp [hlt, hb, mask32_ge (show 32 ≤ 32 * i.val + b - 64 by omega)]

/-! ### 2.6 `DUP` / `INS` GPR, Immediate Shifts, & Modified-Immediate `BIC` -/

theorem arm64RawSimdEval_dup8h (xn : BitVec 64) : arm64RawSimdEval 0x1421 [.int .w64 xn] = some [.v128 (dup8x16 (xn.truncate 16))] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x1421 = some (.insDup true false 2#5 1#4) by decide]
  dsimp only; rw [show simdInsDupEsize 2#5 = 16 by decide, show simdInsDupKind? true false 2#5 1#4 = some .dupGpr by decide]
  dsimp only; refine some_v128_eq (map16_pack 0#128 _ (fun _ => xn.truncate 16) fun _ => ?_)
  rw [show ((1#128 <<< 16) - 1#128 : BitVec 128) = 0xffff#128 by decide, setWidth16_and_mask]; exact BitVec.setWidth_setWidth_of_le xn (by omega)
theorem arm64RawSimdEval_dup4s (xn : BitVec 64) : arm64RawSimdEval 0x1441 [.int .w64 xn] = some [.v128 (dup4x32 (xn.truncate 32))] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x1441 = some (.insDup true false 4#5 1#4) by decide]
  dsimp only; rw [show simdInsDupEsize 4#5 = 32 by decide, show simdInsDupKind? true false 4#5 1#4 = some .dupGpr by decide]
  dsimp only; refine some_v128_eq (map32_pack 0#128 _ (fun _ => xn.truncate 32) fun _ => ?_)
  rw [show ((1#128 <<< 32) - 1#128 : BitVec 128) = 0xffffffff#128 by decide, setWidth32_and_mask]; exact BitVec.setWidth_setWidth_of_le xn (by omega)
private theorem evalIns16_eq {r : RawId} (imm5 : BitVec 5) (idx : Fin 8) {vd : BitVec 128} {xn : BitVec 64}
    (hk : SimdRawKey.ofRawId? r = some (.insDup true false imm5 3#4)) (he : simdInsDupEsize imm5 = 16)
    (hd : simdInsDupDstIdx imm5 = idx.val) (hkind : simdInsDupKind? true false imm5 3#4 = some .insGpr) :
    arm64RawSimdEval r [.v128 vd, .int .w64 xn] = some [.v128 (simdIns16 vd idx.val (xn.truncate 16))] := by
  unfold arm64RawSimdEval; rw [hk]; simp only [he, hd, hkind, show ((1#128 <<< 16) - 1#128 : BitVec 128) = 0xffff#128 by decide]
  exact some_v128_eq (insGpr16_eq_simdIns16 vd xn idx)
theorem arm64RawSimdEval_ins16_1 (vd : BitVec 128) (xn : BitVec 64) : arm64RawSimdEval 0x1463 [.v128 vd, .int .w64 xn] = some [.v128 (simdIns16 vd 1 (xn.truncate 16))] := evalIns16_eq 6#5 1 (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_ins16_2 (vd : BitVec 128) (xn : BitVec 64) : arm64RawSimdEval 0x14a3 [.v128 vd, .int .w64 xn] = some [.v128 (simdIns16 vd 2 (xn.truncate 16))] := evalIns16_eq 10#5 2 (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_ins16_3 (vd : BitVec 128) (xn : BitVec 64) : arm64RawSimdEval 0x14e3 [.v128 vd, .int .w64 xn] = some [.v128 (simdIns16 vd 3 (xn.truncate 16))] := evalIns16_eq 14#5 3 (by decide) (by decide) (by decide) (by decide)
private theorem evalSshr8h_eq {r : RawId} (immh : BitVec 4) (immb : BitVec 3) (n sh : Nat) (vn : BitVec 128)
    (hk : SimdRawKey.ofRawId? r = some (.immShift true false immh immb 0#5)) (hv : simdImmShiftValid true false immh 0#5 = true)
    (hnz : (immh == 0#4) = false) (hm3 : immh.getLsbD 3 = false) (hn : (immh ++ immb).toNat = n) (hlo : 16 ≤ n) (hhi : n < 32) (hsh : 32 - n = sh) :
    arm64RawSimdEval r [.v128 vn] = some [.v128 (simdSshr8h vn sh)] := by
  unfold arm64RawSimdEval; rw [hk]
  simp only [hv, simdImmShiftReadsRd, evalSimdImmShiftVal, evalSimdImmShiftNonZeroExt, hnz, hm3, hn,
    show ¬(n ≥ 64) by omega, show ¬(n ≥ 32) by omega, show n ≥ 16 by omega, show 2 * 16 - n = sh by omega,
    show (0#5 == 2#5) = false by decide, show (0#5 == 4#5) = false by decide, show (0#5 == 6#5) = false by decide,
    show (0#5 == 8#5) = false by decide, show (0#5 == 10#5) = false by decide, show (0#5 == 16#5) = false by decide,
    show (0#5 == 17#5) = false by decide, show (0#5 == 20#5) = false by decide,
    Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Except.toOption, Option.map]
  exact some_v128_eq (by rw [AtomSep.zipSimdLanes_sshr_8h, pure_simdSshr16_eq])
theorem arm64RawSimdEval_sshr8h_11 (vn : BitVec 128) : arm64RawSimdEval 0x62a0 [.v128 vn] = some [.v128 (simdSshr8h vn 11)] := evalSshr8h_eq 2#4 5#3 21 11 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_sshr8h_1 (vn : BitVec 128) : arm64RawSimdEval 0x63e0 [.v128 vn] = some [.v128 (simdSshr8h vn 1)] := evalSshr8h_eq 3#4 7#3 31 1 vn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_shl4s_4 (vn : BitVec 128) : arm64RawSimdEval 0x648a [.v128 vn] = some [.v128 (simdShl4s vn 4)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x648a = some (.immShift true false 4#4 4#3 10#5) by decide]
  simp only [simdImmShiftValid, simdImmShiftReadsRd, evalSimdImmShiftVal, show (4#4 ++ 4#3).toNat = 36 by decide, ↓reduceIte, Option.map]
  exact some_v128_eq (map32_pack vn _ (fun a => a <<< 4) fun a => by apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [hk])
private theorem ushr4s_map32_eq (vn : BitVec 128) (sh : Nat) (hsh : sh < 32) : mapSimdLanes true 32 vn (fun lane => lane >>> sh) = simdUshr4s vn sh :=
  map32_pack vn _ (fun a => a >>> sh) fun a => by apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.zeroExtend, hk, show sh + k < 128 by omega]
theorem arm64RawSimdEval_ushr4s_12 (vn : BitVec 128) : arm64RawSimdEval 0x7680 [.v128 vn] = some [.v128 (simdUshr4s vn 12)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x7680 = some (.immShift true true 6#4 4#3 0#5) by decide]
  dsimp only [simdImmShiftValid, simdImmShiftReadsRd, evalSimdImmShiftVal, Option.map]; exact some_v128_eq (ushr4s_map32_eq vn 12 (by omega))
theorem arm64RawSimdEval_ushr4s_4 (vn : BitVec 128) : arm64RawSimdEval 0x7780 [.v128 vn] = some [.v128 (simdUshr4s vn 4)] := by
  unfold arm64RawSimdEval; rw [show SimdRawKey.ofRawId? 0x7780 = some (.immShift true true 7#4 4#3 0#5) by decide]
  dsimp only [simdImmShiftValid, simdImmShiftReadsRd, evalSimdImmShiftVal, Option.map]; exact some_v128_eq (ushr4s_map32_eq vn 4 (by omega))
private theorem evalBicRmw_eq {r : RawId} (cmode : BitVec 4) (imm8 : BitVec 8) {vd mask : BitVec 128}
    (hk : SimdRawKey.ofRawId? r = some (.modImmRmw true true cmode imm8)) (hv : simdModImmRmwValid cmode = true)
    (hm : ~~~(advSimdExpandImm true cmode imm8) ++ ~~~(advSimdExpandImm true cmode imm8) = mask) :
    arm64RawSimdEval r [.v128 vd] = some [.v128 (vd &&& mask)] := by
  unfold arm64RawSimdEval; rw [hk]; dsimp only; rw [hv]; simp only [evalSimdModImmRmwVal, ↓reduceIte, hm]
theorem arm64RawSimdEval_bic4s_0xf (vd : BitVec 128) : arm64RawSimdEval 0xb10f [.v128 vd] = some [.v128 (vd &&& dup4x32 0xfffffff0#32)] := evalBicRmw_eq 1#4 0x0f#8 (by decide) (by decide) (by decide)
theorem arm64RawSimdEval_bic8h_0xf0_lsl8 (vd : BitVec 128) : arm64RawSimdEval 0xbbf0 [.v128 vd] = some [.v128 (vd &&& dup8x16 0x0fff#16)] := evalBicRmw_eq 11#4 0xf0#8 (by decide) (by decide) (by decide)

/-! ## 3. Tier-1 `BufFuncMReaches` Combinator & `@[buf_isa_raw]` Steppers -/

section Tier1Steppers

variable {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
  {argVars : List VarId} {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
  {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop}

/-- Polymorphic single-output Tier-1 `BufFuncMReaches` stepper for any deterministic ML-KEM
    SIMD `Op.isaRaw` (`id ≥ 0x100`, `id ≠ 0x118`) evaluated via an `arm64RawSimdEval` bridge. -/
theorem buf_step_mlkem_simd1 {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty} {ins : List Val} {out : Val}
    (hGe : 0x100 ≤ id) (hNe : id ≠ 0x118) (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins) (hEv : arm64RawSimdEval id ins = some [out])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (out :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw id argVars) :: rest) env regs k) Q arm64BufRawSem :=
  buf_step_isaRaw_arm64_simd_eval1 hGe hNe hTab hIns hEv hCont

-- Note: `0x0303`/`0x0323`/`0x0343` (`AND`/`BIC`/`ORR` 16B) reuse `Arm64RawStep`'s existing `@[buf_isa_raw]` entries.
@[buf_isa_raw 0x0102] theorem buf_step_isaRaw_scalarToV128_w32 {v : BitVec 32} (hIns : envGetList env argVars = [.int .w32 v]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (v.zeroExtend 128) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0102 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_scalarToV128_w32 v) hCont
@[buf_isa_raw 0x0103] theorem buf_step_isaRaw_scalarToV128_w64 {v : BitVec 64} (hIns : envGetList env argVars = [.int .w64 v]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (v.zeroExtend 128) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0103 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_scalarToV128_w64 v) hCont
@[buf_isa_raw 0x0110] theorem buf_step_isaRaw_fmovWFromS {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 ((vn.truncate 32).zeroExtend 64) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0110 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_fmovWFromS vn) hCont
@[buf_isa_raw 0x0113] theorem buf_step_isaRaw_fmovSFromW {xn : BitVec 64} (hIns : envGetList env argVars = [.int .w64 xn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 ((xn.truncate 32).zeroExtend 128) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0113 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_fmovSFromW xn) hCont
@[buf_isa_raw 0x0328] theorem buf_step_isaRaw_sshl8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdSshl8h vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0328 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_sshl8h vn vm) hCont
@[buf_isa_raw 0x0330] theorem buf_step_isaRaw_add8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdAdd8h vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0330 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_add8h vn vm) hCont
@[buf_isa_raw 0x0332] theorem buf_step_isaRaw_mla8h {vd vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdMla8h vd vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0332 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_mla8h vd vn vm) hCont
@[buf_isa_raw 0x0333] theorem buf_step_isaRaw_mul8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdMul8h vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0333 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_mul8h vn vm) hCont
@[buf_isa_raw 0x0336] theorem buf_step_isaRaw_sqdmulh8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdSqdmulh8h vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0336 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_sqdmulh8h vn vm) hCont
@[buf_isa_raw 0x0350] theorem buf_step_isaRaw_add4s {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdAdd4s vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0350 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_add4s vn vm) hCont
@[buf_isa_raw 0x0356] theorem buf_step_isaRaw_sqdmulh4s {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdSqdmulh4s vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0356 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_sqdmulh4s vn vm) hCont
@[buf_isa_raw 0x03a8] theorem buf_step_isaRaw_ushl8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshl8h vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x03a8 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushl8h vn vm) hCont
@[buf_isa_raw 0x03b0] theorem buf_step_isaRaw_sub8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdSub8h vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x03b0 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_sub8h vn vm) hCont
@[buf_isa_raw 0x0529] theorem buf_step_isaRaw_cmeqZero8h {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdCmeqZero8h vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0529 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_cmeqZero8h vn) hCont
@[buf_isa_raw 0x052a] theorem buf_step_isaRaw_cmltZero8h {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdCmltZero8h vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x052a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_cmltZero8h vn) hCont
@[buf_isa_raw 0x0540] theorem buf_step_isaRaw_rev64_4s {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdRev64_4s vn) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0540 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_rev64_4s vn) hCont
@[buf_isa_raw 0x063b] theorem buf_step_isaRaw_addv4h {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 ((simdAddv4h vn).zeroExtend 128) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x063b argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_addv4h vn) hCont
@[buf_isa_raw 0x082a] theorem buf_step_isaRaw_trn1_8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdTrn1_8h vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x082a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_trn1_8h vn vm) hCont
@[buf_isa_raw 0x082e] theorem buf_step_isaRaw_trn2_8h {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdTrn2_8h vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x082e argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_trn2_8h vn vm) hCont
@[buf_isa_raw 0x0831] theorem buf_step_isaRaw_uzp1_4s {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUzp1_4s vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0831 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_uzp1_4s vn vm) hCont
@[buf_isa_raw 0x0832] theorem buf_step_isaRaw_trn1_4s {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdTrn1_4s vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0832 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_trn1_4s vn vm) hCont
@[buf_isa_raw 0x0836] theorem buf_step_isaRaw_trn2_4s {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdTrn2_4s vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0836 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_trn2_4s vn vm) hCont
@[buf_isa_raw 0x083b] theorem buf_step_isaRaw_zip1_2d {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdZip1_2d vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x083b argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_zip1_2d vn vm) hCont
@[buf_isa_raw 0x083f] theorem buf_step_isaRaw_zip2_2d {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdZip2_2d vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x083f argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_zip2_2d vn vm) hCont
@[buf_isa_raw 0x0858] theorem buf_step_isaRaw_ext16b_8 {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdExt16b vn vm 8) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0858 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ext16b_8 vn vm) hCont
@[buf_isa_raw 0x0888] theorem buf_step_isaRaw_tbl16b {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdTbl16b vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0888 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_tbl16b vn vm) hCont
@[buf_isa_raw 0x0918] theorem buf_step_isaRaw_smlal4s {vd vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdSmlal4s false vd vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0918 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_smlal4s vd vn vm) hCont
@[buf_isa_raw 0x091c] theorem buf_step_isaRaw_smull4s {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdSmull4s false vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x091c argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_smull4s vn vm) hCont
@[buf_isa_raw 0x0998] theorem buf_step_isaRaw_smlal2_4s {vd vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vd, .v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdSmlal4s true vd vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0998 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_smlal2_4s vd vn vm) hCont
@[buf_isa_raw 0x099c] theorem buf_step_isaRaw_smull2_4s {vn vm : BitVec 128} (hIns : envGetList env argVars = [.v128 vn, .v128 vm]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdSmull4s true vn vm) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x099c argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_smull2_4s vn vm) hCont
@[buf_isa_raw 0x0a22] theorem buf_step_isaRaw_ins32_2 {vt : BitVec 128} {v : BitVec 32} (hIns : envGetList env argVars = [.v128 vt, .int .w32 v]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdIns32 vt 2 v) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x0a22 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ins32_2 vt v) hCont
@[buf_isa_raw 0x1421] theorem buf_step_isaRaw_dup8h {xn : BitVec 64} (hIns : envGetList env argVars = [.int .w64 xn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (dup8x16 (xn.truncate 16)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1421 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_dup8h xn) hCont
@[buf_isa_raw 0x1441] theorem buf_step_isaRaw_dup4s {xn : BitVec 64} (hIns : envGetList env argVars = [.int .w64 xn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (dup4x32 (xn.truncate 32)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1441 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_dup4s xn) hCont
@[buf_isa_raw 0x1463] theorem buf_step_isaRaw_ins16_1 {vd : BitVec 128} {xn : BitVec 64} (hIns : envGetList env argVars = [.v128 vd, .int .w64 xn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdIns16 vd 1 (xn.truncate 16)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x1463 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ins16_1 vd xn) hCont
@[buf_isa_raw 0x14a3] theorem buf_step_isaRaw_ins16_2 {vd : BitVec 128} {xn : BitVec 64} (hIns : envGetList env argVars = [.v128 vd, .int .w64 xn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdIns16 vd 2 (xn.truncate 16)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x14a3 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ins16_2 vd xn) hCont
@[buf_isa_raw 0x14e3] theorem buf_step_isaRaw_ins16_3 {vd : BitVec 128} {xn : BitVec 64} (hIns : envGetList env argVars = [.v128 vd, .int .w64 xn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdIns16 vd 3 (xn.truncate 16)) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x14e3 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ins16_3 vd xn) hCont
@[buf_isa_raw 0x62a0] theorem buf_step_isaRaw_sshr8h_11 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdSshr8h vn 11) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x62a0 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_sshr8h_11 vn) hCont
@[buf_isa_raw 0x63e0] theorem buf_step_isaRaw_sshr8h_1 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdSshr8h vn 1) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x63e0 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_sshr8h_1 vn) hCont
@[buf_isa_raw 0x648a] theorem buf_step_isaRaw_shl4s_4 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdShl4s vn 4) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x648a argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_shl4s_4 vn) hCont
@[buf_isa_raw 0x7680] theorem buf_step_isaRaw_ushr4s_12 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshr4s vn 12) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x7680 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushr4s_12 vn) hCont
@[buf_isa_raw 0x7780] theorem buf_step_isaRaw_ushr4s_4 {vn : BitVec 128} (hIns : envGetList env argVars = [.v128 vn]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (simdUshr4s vn 4) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0x7780 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_ushr4s_4 vn) hCont
@[buf_isa_raw 0xb10f] theorem buf_step_isaRaw_bic4s_0xf {vd : BitVec 128} (hIns : envGetList env argVars = [.v128 vd]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vd &&& dup4x32 0xfffffff0#32) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0xb10f argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_bic4s_0xf vd) hCont
@[buf_isa_raw 0xbbf0] theorem buf_step_isaRaw_bic8h_0xf0_lsl8 {vd : BitVec 128} (hIns : envGetList env argVars = [.v128 vd]) (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.v128 (vd &&& dup8x16 0x0fff#16) :: env) regs k) Q arm64BufRawSem) : BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 0xbbf0 argVars) :: rest) env regs k) Q arm64BufRawSem := buf_step_mlkem_simd1 (by decide) (by decide) rfl hIns (arm64RawSimdEval_bic8h_0xf0_lsl8 vd) hCont

end Tier1Steppers
end
end LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridges
