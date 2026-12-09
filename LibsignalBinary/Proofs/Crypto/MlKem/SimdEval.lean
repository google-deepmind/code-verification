/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux -- proof-setup: allow-public-import
import Mathlib.Tactic.Ring

/-!
# Shared AdvSIMD Evaluator Bridges (`LibsignalBinary.Proofs.Crypto.MlKem.SimdEval`)

Evaluator-level `@[simp]` bridges for extended AdvSIMD pure instructions used across `libcrux_sha3`
and `libcrux_ml_kem` (`USRA.2D`, `SSHR.8H`, `SHRN.4H`, `MUL.8H`, `MLA.8H`, `MLS.8H`, `SQDMULH.4S`,
`BIT.16B`, `XTN.4H`) and 64-bit lane rotation algebra (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.SimdEval

open Arm64 (
  Instr VReg evalSimdImmShiftNonZeroExt evalSimdImmShiftNonZeroExtSatFlags
  evalSimdModImmExt advSimdExpandImm evalSimdThreeSameExt evalSimdThreeSameExtSatFlags
  evalSimdTwoRegMiscExt evalSimdTwoRegMiscExtSatFlags
  zipSimdLanes mapSimdLanes narrowSimdLanes getSimdLane
  anyZipSimdLane aslSignedSatFlag aslRShr simdLaneSInt simdLaneUInt intToSimdLane fpsrQC
)
open AtomSep (
  MachineRegs Reaches regsOwn sepConj
  evalPureInstr? evalSimdImmShiftPure? evalSimdThreeSamePure? evalSimdTwoRegMiscPure?
  liftSimdResult? liftSimdSatResult?
  evalSimdThreeSameExt_sqdmulh_4s
  evalSimdThreeSamePure?_sqdmulh_8h evalSimdThreeSamePure?_sqrdmulh_8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane16 lane32 lane64 pack8x16 pack4x32 pack2x64 ext_lane16 ext_lane32
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdMls8h simdSqdmulh4s simdSshr8h simdUshr8h simdShl8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux (
  getLsbD_eq_testBit_toNat pure_lane16_eq zipSimdLanes_true_16 lane16_foldl_range
  simdLaneSInt32_eq_sLane32 zipSimdLanes_true_64 mapSimdLanes_true_64 getLsbD_mask64
  lane64_lo_mask lane64_hi_mask or_lo_hi_eq_pack2x64 zeroExtend128_add_mask64
  uint64_ushr_eq sint16_sshr_eq lane16_zip_trunc zipSimdLanes_mul_8h pack4x16_low64
)

export LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux (
  ext_lane64 getLsbD_0xffff_128 getLsbD_0xffff_64 getLsbD_0xffffffff_64 getLsbD_0xffffffff_128
)
export LibsignalBinary.Proofs.Crypto.MlKem.SimdEvalAux (getLsbD_0xffffffffffffffff_128)

/-! ## 1. 2D 64-Bit & Narrowing Primitives -/

@[expose] def simdAdd2d (vn vm : BitVec 128) : BitVec 128 :=
  pack2x64 fun i => lane64 vn i + lane64 vm i
@[expose] def simdShl2d (vn : BitVec 128) (sh : Nat) : BitVec 128 :=
  pack2x64 fun i => lane64 vn i <<< sh
@[expose] def simdUsra2d (vd vn : BitVec 128) (sh : Nat) : BitVec 128 :=
  pack2x64 fun i => lane64 vd i + (lane64 vn i >>> sh)
@[expose] def simdXtn4h (vn : BitVec 128) : BitVec 128 :=
  pack8x16 fun i => if h : i.val < 4 then (lane32 vn ⟨i.val, h⟩).truncate 16 else 0#16
@[expose] def simdShrn4h16 (vn : BitVec 128) : BitVec 128 :=
  pack8x16 fun i => if h : i.val < 4 then (lane32 vn ⟨i.val, h⟩ >>> 16).truncate 16 else 0#16

@[simp] theorem lane64_simdAdd2d (vn vm : BitVec 128) (i : Fin 2) :
    lane64 (simdAdd2d vn vm) i = lane64 vn i + lane64 vm i := by simp [simdAdd2d]
@[simp] theorem lane64_simdShl2d (vn : BitVec 128) (sh : Nat) (i : Fin 2) :
    lane64 (simdShl2d vn sh) i = lane64 vn i <<< sh := by simp [simdShl2d]
@[simp] theorem lane64_simdUsra2d (vd vn : BitVec 128) (sh : Nat) (i : Fin 2) :
    lane64 (simdUsra2d vd vn sh) i = lane64 vd i + (lane64 vn i >>> sh) := by simp [simdUsra2d]
@[simp] theorem lane16_simdXtn4h (vn : BitVec 128) (i : Fin 8) :
    lane16 (simdXtn4h vn) i =
      if h : i.val < 4 then (lane32 vn ⟨i.val, h⟩).truncate 16 else 0#16 := by simp [simdXtn4h]
@[simp] theorem lane16_simdShrn4h16 (vn : BitVec 128) (i : Fin 8) :
    lane16 (simdShrn4h16 vn) i =
      if h : i.val < 4 then (lane32 vn ⟨i.val, h⟩ >>> 16).truncate 16 else 0#16 := by simp [simdShrn4h16]

@[simp] theorem lane64_xor (vn vm : BitVec 128) (i : Fin 2) :
    lane64 (vn ^^^ vm) i = lane64 vn i ^^^ lane64 vm i := by
  rcases i with ⟨_ | _ | n, hi⟩ <;> try omega
  all_goals (apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane64, hk])

@[simp] theorem lane64_and (vn vm : BitVec 128) (i : Fin 2) :
    lane64 (vn &&& vm) i = lane64 vn i &&& lane64 vm i := by
  rcases i with ⟨_ | _ | n, hi⟩ <;> try omega
  all_goals (apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane64, hk])

@[simp] theorem lane64_not (vn : BitVec 128) (i : Fin 2) :
    lane64 (~~~vn) i = ~~~(lane64 vn i) := by
  rcases i with ⟨_ | _ | n, hi⟩ <;> try omega
  · apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane64, hk, show k < 128 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane64, hk, show 64 + k < 128 by omega]

/-- Disjoint shift-left + shift-right addition on `BitVec 64` equals `BitVec.rotateLeft`. -/
theorem shl_add_ushr_eq_rotateLeft (a : BitVec 64) {k : Nat} (hk0 : 0 < k) (hk64 : k < 64) :
    (a <<< k) + (a >>> (64 - k)) = a.rotateLeft k := by
  have hp : 2 ^ k * 2 ^ (64 - k) = 2 ^ 64 := by
    rw [← Nat.pow_add, show k + (64 - k) = 64 by omega]
  have hpos_k : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hpos_r : 0 < 2 ^ (64 - k) := Nat.pow_pos (by decide)
  let q := a.toNat / 2 ^ (64 - k)
  let r := a.toNat % 2 ^ (64 - k)
  have hdiv : a.toNat = 2 ^ (64 - k) * q + r := (Nat.div_add_mod a.toNat (2 ^ (64 - k))).symm
  have hr_lt : r < 2 ^ (64 - k) := Nat.mod_lt _ hpos_r
  have hq_lt : q < 2 ^ k := by
    apply Nat.div_lt_of_lt_mul; rw [Nat.mul_comm, hp]; exact a.isLt
  have hshl : (a <<< k).toNat = r * 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hmul : a.toNat * 2 ^ k = q * 2 ^ 64 + r * 2 ^ k := by
      calc a.toNat * 2 ^ k
        _ = (2 ^ (64 - k) * q + r) * 2 ^ k := by rw [← hdiv]
        _ = q * (2 ^ k * 2 ^ (64 - k)) + r * 2 ^ k := by ring
        _ = q * 2 ^ 64 + r * 2 ^ k := by rw [hp]
    have hrk : r * 2 ^ k < 2 ^ 64 := by
      calc r * 2 ^ k < 2 ^ (64 - k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hr_lt hpos_k
        _ = 2 ^ 64 := by rw [← Nat.pow_add, show (64 - k) + k = 64 by omega]
    rw [hmul, Nat.mul_comm q, Nat.mul_add_mod, Nat.mod_eq_of_lt hrk]
  have hushr : (a >>> (64 - k)).toNat = q := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hsum_lt : r * 2 ^ k + q < 2 ^ 64 := by
    have h1 : (r + 1) * 2 ^ k ≤ 2 ^ (64 - k) * 2 ^ k := Nat.mul_le_mul_right _ hr_lt
    have h2 : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by
      rw [← Nat.pow_add, show (64 - k) + k = 64 by omega]
    calc r * 2 ^ k + q < r * 2 ^ k + 2 ^ k := by omega
      _ = (r + 1) * 2 ^ k := by ring
      _ ≤ 2 ^ 64 := by omega
  have hadd : ((a <<< k) + (a >>> (64 - k))).toNat = r * 2 ^ k + q := by
    rw [BitVec.toNat_add, hshl, hushr, Nat.mod_eq_of_lt hsum_lt]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hadd,
    BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hk64]
  by_cases hik : i < k
  · have hsub : k = i + (k - i) := by omega
    have hdiv_i : (r * 2 ^ k + q) / 2 ^ i = r * 2 ^ (k - i) + q / 2 ^ i := by
      have hrw : r * 2 ^ k + q = q + (r * 2 ^ (k - i)) * 2 ^ i := by
        calc r * 2 ^ k + q = q + r * (2 ^ i * 2 ^ (k - i)) := by rw [← Nat.pow_add, ← hsub]; ring
          _ = q + (r * 2 ^ (k - i)) * 2 ^ i := by ring
      rw [hrw, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]; omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - i ≠ 0)
    have hmul2 : r * 2 ^ (k - i) + q / 2 ^ i = q / 2 ^ i + (r * 2 ^ m) * 2 := by
      rw [hm, Nat.pow_succ]; ring
    have htb : (r * 2 ^ k + q).testBit i = q.testBit i := by
      dsimp only [Nat.testBit]
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv_i, hmul2,
        Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.add_mul_mod_self_right]
    have hq_tb : q.testBit i = a.getLsbD (64 - k + i) := by
      rw [← hushr, ← getLsbD_eq_testBit_toNat, BitVec.getLsbD_ushiftRight, Nat.add_comm]
    rw [htb, hq_tb]; simp [hik]
  · have hdiv_k : (r * 2 ^ k + q) / 2 ^ k = r := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos_k, Nat.div_eq_of_lt hq_lt, Nat.zero_add]
    have htb : (r * 2 ^ k + q).testBit i = r.testBit (i - k) := by
      dsimp only [Nat.testBit]
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        show i = k + (i - k) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv_k, Nat.add_sub_cancel_left]
    have hr_tb : r.testBit (i - k) = a.getLsbD (i - k) := by
      have hik_lt : i - k < 64 - k := by omega
      dsimp only [r]
      rw [Nat.testBit_mod_two_pow, decide_eq_true_eq.mpr hik_lt, Bool.true_and, getLsbD_eq_testBit_toNat]
    simp [hik, hi, htb, hr_tb]

theorem add_self_add_ushr63_eq_rotateLeft1 (a : BitVec 64) :
    (a + a) + (a >>> 63) = a.rotateLeft 1 := by
  have h2 : a + a = a <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
    congr 1; omega
  rw [h2]
  exact shl_add_ushr_eq_rotateLeft a (by decide) (by decide)

/-! ## 2. Mask & `zipSimdLanes` / `mapSimdLanes` Bridges -/

@[simp] theorem getElem_0xffff_128 (t : Nat) (ht : t < 128) : (0xffff#128)[t] = decide (t < 16) := by
  rw [← BitVec.getLsbD_eq_getElem ht, getLsbD_0xffff_128]
@[simp] theorem getElem_0xffff_64 (t : Nat) (ht : t < 64) : (0xffff#64)[t] = decide (t < 16) := by
  rw [← BitVec.getLsbD_eq_getElem ht, getLsbD_0xffff_64]
@[simp] theorem getElem_0xffffffff_64 (t : Nat) (ht : t < 64) : (0xffffffff#64)[t] = decide (t < 32) := by
  rw [← BitVec.getLsbD_eq_getElem ht, getLsbD_0xffffffff_64]
@[simp] theorem getElem_0xffffffff_128 (t : Nat) (ht : t < 128) : (0xffffffff#128)[t] = decide (t < 32) := by
  rw [← BitVec.getLsbD_eq_getElem ht, getLsbD_0xffffffff_128]
@[simp] theorem getElem_0xffffffffffffffff_128 (t : Nat) (ht : t < 128) :
    (0xffffffffffffffff#128)[t] = decide (t < 64) := by
  rw [← BitVec.getLsbD_eq_getElem ht, getLsbD_0xffffffffffffffff_128]

@[simp] theorem zipSimdLanes_add_2d (vn vm : BitVec 128) :
    zipSimdLanes true 64 vn vm (fun a b => a + b) = simdAdd2d vn vm := by
  rw [zipSimdLanes_true_64, lane64_lo_mask vn, lane64_lo_mask vm,
    lane64_hi_mask vn, lane64_hi_mask vm, zeroExtend128_add_mask64, zeroExtend128_add_mask64,
    or_lo_hi_eq_pack2x64]
  apply ext_lane64 <;> simp [simdAdd2d]

@[simp] theorem mapSimdLanes_shl_2d (vn : BitVec 128) (sh : Nat) :
    mapSimdLanes true 64 vn (fun a => a <<< sh) = simdShl2d vn sh := by
  rw [mapSimdLanes_true_64, lane64_lo_mask vn, lane64_hi_mask vn]
  have hshl64 : ∀ a : BitVec 64,
      (((a.zeroExtend 128) <<< sh) &&& 0xffffffffffffffff#128) = (a <<< sh).zeroExtend 128 := by
    intro a; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [getLsbD_mask64, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases hk64 : k < 64
    · by_cases hksh : k < sh
      · simp [hk, hk64, hksh]
      · simp [hk, hk64, hksh, show k - sh < 64 by omega, show k - sh < 128 by omega]
    · simp [hk, hk64, BitVec.getLsbD_of_ge (a <<< sh) k (by omega)]
  rw [hshl64, hshl64, or_lo_hi_eq_pack2x64]
  apply ext_lane64 <;> simp [simdShl2d]

/-! ## 3. Evaluator-Level `@[simp]` Bridges for Extended Pure SIMD Instructions -/

/-- `USRA Vd.2D, Vn.2D, #(128 - (immh ++ immb))` (`q = true, op = true, opc = 2#5, immh ≥ 8`). -/
@[simp] theorem evalSimdImmShiftPure?_usra_2d (pc : BitVec 64) (immh : BitVec 4) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (hhi : immh.getLsbD 3 = true) :
    evalSimdImmShiftPure? pc true true immh immb 2#5 rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdUsra2d (rb.readVReg128 rd) (rb.readVReg128 rn) (128 - (immh ++ immb).toNat))) := by
  have himmh_cases : immh = 8#4 ∨ immh = 9#4 ∨ immh = 10#4 ∨ immh = 11#4 ∨
      immh = 12#4 ∨ immh = 13#4 ∨ immh = 14#4 ∨ immh = 15#4 := by revert immh hhi; decide
  have hge64 : 64 ≤ (immh ++ immb).toNat := by
    have hb : (immh ++ immb).getLsbD 6 = true := by rw [BitVec.getLsbD_append]; simpa using hhi
    by_contra hlt
    have hfalse : ((immh ++ immb).toNat >>> 6) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (by omega)
    rw [getLsbD_eq_testBit_toNat, Nat.testBit, hfalse] at hb; simp at hb
  have hlt128 : (immh ++ immb).toNat < 128 := (immh ++ immb).isLt
  have hlhs : evalSimdImmShiftPure? pc true true immh immb 2#5 rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd (zipSimdLanes true 64 (rb.readVReg128 rn) (rb.readVReg128 rd)
        fun lane acc => acc + intToSimdLane 64
          (aslRShr (simdLaneUInt 64 lane) (128 - (immh ++ immb).toNat) false))) := by
    rcases himmh_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> {
      dsimp only [evalSimdImmShiftPure?, evalSimdImmShiftNonZeroExt, evalSimdImmShiftNonZeroExtSatFlags]
      simp only [hge64, ↓reduceIte]
      simp (config := { decide := true }) only [↓reduceIte]
      rfl }
  rw [hlhs]; congr 2; congr 1
  rw [zipSimdLanes_true_64, lane64_lo_mask (rb.readVReg128 rn), lane64_lo_mask (rb.readVReg128 rd),
    lane64_hi_mask (rb.readVReg128 rn), lane64_hi_mask (rb.readVReg128 rd),
    uint64_ushr_eq _ (by omega), uint64_ushr_eq _ (by omega),
    zeroExtend128_add_mask64, zeroExtend128_add_mask64, or_lo_hi_eq_pack2x64]
  apply ext_lane64 <;> simp [simdUsra2d]

/-- `SSHR Vd.8H, Vn.8H, #(32 - (immh ++ immb))` (`q = true, op = false, opc = 0#5, immh ∈ {2, 3}`). -/
@[simp] theorem evalSimdImmShiftPure?_sshr_8h (pc : BitVec 64) (immh : BitVec 4) (immb : BitVec 3)
    (rn rd : VReg) (rb : MachineRegs) (h16 : 16 ≤ (immh ++ immb).toNat)
    (h32 : (immh ++ immb).toNat < 32) :
    evalSimdImmShiftPure? pc true false immh immb 0#5 rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (simdSshr8h (rb.readVReg128 rn) (32 - (immh ++ immb).toNat))) := by
  have hn64 : ¬ (64 ≤ (immh ++ immb).toNat) := by omega
  have hn32 : ¬ (32 ≤ (immh ++ immb).toNat) := by omega
  have hlhs : evalSimdImmShiftPure? pc true false immh immb 0#5 rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd (zipSimdLanes true 16 (rb.readVReg128 rn) (rb.readVReg128 rd)
        fun lane _ => intToSimdLane 16
          (aslRShr (simdLaneSInt 16 lane) (32 - (immh ++ immb).toNat) false))) := by
    have himmh_cases : immh = 2#4 ∨ immh = 3#4 := by revert immh immb h16 h32; decide
    rcases himmh_cases with rfl | rfl <;> {
      dsimp only [evalSimdImmShiftPure?, evalSimdImmShiftNonZeroExt, evalSimdImmShiftNonZeroExtSatFlags]
      simp only [hn64, hn32, h16, ↓reduceIte]
      simp (config := { decide := true }) only [↓reduceIte]
      rfl }
  rw [hlhs]; congr 2; congr 1
  apply ext_lane16; intro ⟨i, hi⟩
  rw [← pure_lane16_eq _ hi, ← pure_lane16_eq _ hi, zipSimdLanes_true_16, lane16_foldl_range 8 _ hi]
  simp only [hi, ↓reduceIte, pure_lane16_eq _ hi, simdSshr8h,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16_pack8x16]
  have hl : ((rb.readVReg128 rn >>> (i * 16)) &&& 0xffff#128) =
      ((lane16 (rb.readVReg128 rn) ⟨i, hi⟩).zeroExtend 128 &&& 0xffff#128) := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, getLsbD_0xffff_128, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth]
    by_cases hk16 : k < 16
    · simp [lane16, hk, hk16, Nat.mul_comm i 16]
    · simp [hk, hk16]
  rw [hl, sint16_sshr_eq _ (by omega)]

/-- `MUL Vd.8H, Vn.8H, Vm.8H` (`q = true, u = false, size = 1#2, opcode = 19#5`). -/
@[simp] theorem evalSimdThreeSamePure?_mul_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    evalSimdThreeSamePure? pc true false 1#2 rm 19#5 rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdMul8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [evalSimdThreeSamePure?, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags]
  simp (config := { decide := true }) only [↓reduceIte]
  congr 2; congr 1
  exact zipSimdLanes_mul_8h (rb.readVReg128 rn) (rb.readVReg128 rm)

/-- `MLA Vd.8H, Vn.8H, Vm.8H` (`q = true, u = false, size = 1#2, opcode = 18#5`). -/
@[simp] theorem evalSimdThreeSamePure?_mla_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    evalSimdThreeSamePure? pc true false 1#2 rm 18#5 rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdMla8h (rb.readVReg128 rd) (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [evalSimdThreeSamePure?, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags]
  simp (config := { decide := true }) only [↓reduceIte]; congr 2; congr 1
  rw [show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl, zipSimdLanes_mul_8h]
  apply ext_lane16; intro ⟨i, hi⟩
  rw [← pure_lane16_eq _ hi, ← pure_lane16_eq _ hi, zipSimdLanes_true_16, lane16_foldl_range 8 _ hi]
  simp only [hi, ↓reduceIte, pure_lane16_eq _ hi, simdMla8h,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16_pack8x16]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, lane16_zip_trunc _ hi, lane16_zip_trunc _ hi,
    simdMul8h, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16_pack8x16,
    BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide)]

/-- `MLS Vd.8H, Vn.8H, Vm.8H` (`q = true, u = true, size = 1#2, opcode = 18#5`). -/
@[simp] theorem evalSimdThreeSamePure?_mls_8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    evalSimdThreeSamePure? pc true true 1#2 rm 18#5 rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdMls8h (rb.readVReg128 rd) (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [evalSimdThreeSamePure?, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags]
  simp (config := { decide := true }) only [↓reduceIte]; congr 2; congr 1
  rw [show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl, zipSimdLanes_mul_8h]
  apply ext_lane16; intro ⟨i, hi⟩
  rw [← pure_lane16_eq _ hi, ← pure_lane16_eq _ hi, zipSimdLanes_true_16, lane16_foldl_range 8 _ hi]
  simp only [hi, ↓reduceIte, pure_lane16_eq _ hi, simdMls8h,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16_pack8x16]
  have hl16 : ∀ w : BitVec 128, ((w >>> (i * 16)) &&& 0xffff#128) = (lane16 w ⟨i, hi⟩).zeroExtend 128 := by
    intro w; apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_and, getLsbD_0xffff_128, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    by_cases hj16 : j < 16
    · simp [lane16, hj, hj16, Nat.mul_comm i 16]
    · simp [hj, hj16, BitVec.getLsbD_of_ge (lane16 w ⟨i, hi⟩) j (by omega)]
  rw [hl16, hl16]
  have hsub16 : ∀ a b : BitVec 16, (a.zeroExtend 128 - b.zeroExtend 128).setWidth 16 = a - b := by
    intro a b; apply BitVec.eq_of_toNat_eq
    have ha128 : a.toNat < 2 ^ 128 := by have := a.isLt; omega
    have hb128 : b.toNat < 2 ^ 128 := by have := b.isLt; omega
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha128, Nat.mod_eq_of_lt hb128]
    by_cases hlt : a.toNat < b.toNat
    · rw [Nat.mod_eq_of_lt (by have := a.isLt; have := b.isLt; omega : 2 ^ 128 - b.toNat + a.toNat < 2 ^ 128),
        show 2 ^ 128 - b.toNat + a.toNat = 65536 * (2 ^ 112 - 1) + (65536 - b.toNat + a.toNat) by
          have := a.isLt; have := b.isLt; omega,
        show 2 ^ 16 = 65536 from rfl, Nat.mul_add_mod]
    · rw [show 2 ^ 128 - b.toNat + a.toNat = 2 ^ 128 + (a.toNat - b.toNat) by have := a.isLt; omega,
        show 2 ^ 16 - b.toNat + a.toNat = 2 ^ 16 + (a.toNat - b.toNat) by have := a.isLt; omega,
        Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := a.isLt; omega),
        Nat.mod_eq_of_lt (by have := a.isLt; omega), Nat.mod_eq_of_lt (by have := a.isLt; omega)]
  rw [hsub16, simdMul8h, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16_pack8x16]

/-- `SQDMULH Vd.4S, Vn.4S, Vm.4S` (`q = true, u = false, size = 2#2, opcode = 22#5`). -/
@[simp] theorem evalSimdThreeSamePure?_sqdmulh_4s
    (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    evalSimdThreeSamePure? pc true false 2#2 rm 22#5 rn rd rb =
      some (pc + 4#64,
        (rb.writeVReg128 rd (AtomSep.Pure.simdSqdmulh32 (rb.readVReg128 rn) (rb.readVReg128 rm))).orFpsr
          (if (List.range 4).any (fun i =>
              AtomSep.Pure.sqdmulh32Sat (AtomSep.Pure.lane32 (rb.readVReg128 rn) i) (AtomSep.Pure.lane32 (rb.readVReg128 rm) i))
           then fpsrQC else 0#32)) := by
  dsimp only [evalSimdThreeSamePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [evalSimdThreeSameExt_sqdmulh_4s]
  have hflags :
      evalSimdThreeSameExtSatFlags true false 2#2 22#5 (rb.readVReg128 rn) (rb.readVReg128 rm) =
        some (if (List.range 4).any (fun i =>
            AtomSep.Pure.sqdmulh32Sat (AtomSep.Pure.lane32 (rb.readVReg128 rn) i) (AtomSep.Pure.lane32 (rb.readVReg128 rm) i))
          then fpsrQC else 0#32) := by
    dsimp only [evalSimdThreeSameExtSatFlags]
    simp (config := { decide := true }) only [↓reduceIte]
    have hany :
        anyZipSimdLane true (8 <<< (2#2).toNat) (rb.readVReg128 rn) (rb.readVReg128 rm)
          (fun a b => aslSignedSatFlag (8 <<< (2#2).toNat)
            (aslRShr (2 * simdLaneSInt (8 <<< (2#2).toNat) a * simdLaneSInt (8 <<< (2#2).toNat) b)
              (8 <<< (2#2).toNat) false)) =
        (List.range 4).any (fun i =>
          AtomSep.Pure.sqdmulh32Sat (AtomSep.Pure.lane32 (rb.readVReg128 rn) i) (AtomSep.Pure.lane32 (rb.readVReg128 rm) i)) := by
      change (List.range 4).any (fun i =>
          aslSignedSatFlag 32 (aslRShr
            (2 * simdLaneSInt 32 (((rb.readVReg128 rn) >>> (i * 32)) &&& 0xffffffff#128) *
                 simdLaneSInt 32 (((rb.readVReg128 rm) >>> (i * 32)) &&& 0xffffffff#128)) 32 false)) =
        (List.range 4).any (fun i =>
          AtomSep.Pure.sqdmulh32Sat (AtomSep.Pure.lane32 (rb.readVReg128 rn) i) (AtomSep.Pure.lane32 (rb.readVReg128 rm) i))
      congr 1; funext i
      rw [simdLaneSInt32_eq_sLane32, simdLaneSInt32_eq_sLane32]
      dsimp only [aslSignedSatFlag, aslRShr, AtomSep.Pure.sqdmulh32Sat, AtomSep.Pure.sLane32]
      simp (config := { decide := true }) only [↓reduceIte]
      let q := (2 * (AtomSep.Pure.lane32 (rb.readVReg128 rn) i).toInt * (AtomSep.Pure.lane32 (rb.readVReg128 rm) i).toInt) / 4294967296
      change (decide (2147483647 < q) || decide (q < -2147483648)) = decide (2147483647 < q ∨ q < -2147483648)
      by_cases h1 : 2147483647 < q <;> by_cases h2 : q < -2147483648 <;> simp [h1, h2]
    exact congrArg (fun b : Bool => some (if b then fpsrQC else 0#32)) hany
  rw [hflags]
  rfl

/-- `BIT Vd.16B, Vn.16B, Vm.16B` (`q = true, u = true, size = 2#2, opcode = 3#5`). -/
@[simp] theorem evalSimdThreeSamePure?_bit_16b
    (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    evalSimdThreeSamePure? pc true true 2#2 rm 3#5 rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd
        (rb.readVReg128 rd ^^^ ((rb.readVReg128 rd ^^^ rb.readVReg128 rn) &&& rb.readVReg128 rm))) := by
  dsimp only [evalSimdThreeSamePure?, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags]
  simp (config := { decide := true }) only [↓reduceIte]

/-- `XTN Vd.4H, Vn.4S` (`q = false, u = false, size = 1#2, opcode = 18#5`). -/
@[simp] theorem evalSimdTwoRegMiscPure?_xtn_4h
    (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    evalSimdTwoRegMiscPure? pc false false 1#2 18#5 rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdXtn4h (rb.readVReg128 rn))) := by
  dsimp only [evalSimdTwoRegMiscPure?, evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags]
  simp (config := { decide := true }) only [↓reduceIte]
  dsimp only [liftSimdSatResult?, narrowSimdLanes]
  simp (config := { decide := true }) only [↓reduceIte]
  congr 2; congr 1
  have hlane : ∀ (e : Nat) (he : e < 4),
      ((getSimdLane (rb.readVReg128 rn) 32 e).truncate 64 &&& 0xffff#64) =
        ((lane32 (rb.readVReg128 rn) ⟨e, he⟩).truncate 16).zeroExtend 64 := by
    intro e he; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, getLsbD_0xffff_64, BitVec.getLsbD_setWidth,
      getSimdLane, show (1#128 <<< 32 - 1#128) = 0xffffffff#128 from rfl,
      BitVec.getLsbD_and, getLsbD_0xffffffff_128, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    by_cases hk16 : k < 16
    · simp [lane32, hk, hk16, show k < 32 by omega, Nat.mul_comm e 32]
    · have hge0 : ((lane32 (rb.readVReg128 rn) ⟨e, he⟩).truncate 16).getLsbD k = false :=
        BitVec.getLsbD_of_ge _ k (by omega)
      rw [hge0]; simp [hk, hk16]
  rw [show List.range (64 / (8 <<< (1#2 : BitVec 2).toNat)) = [0, 1, 2, 3] from rfl]
  simp only [List.foldl, show 8 <<< (1#2 : BitVec 2).toNat = 16 from rfl,
    show 2 * 16 = 32 from rfl, show 3 * 16 = 48 from rfl,
    Nat.zero_mul, Nat.one_mul, BitVec.shiftLeft_zero, BitVec.zero_or,
    show (1#64 <<< 16 - 1#64) = 0xffff#64 from rfl,
    hlane 0 (by decide), hlane 1 (by decide), hlane 2 (by decide), hlane 3 (by decide), simdXtn4h]
  exact pack4x16_low64 (fun i => (lane32 (rb.readVReg128 rn) i).truncate 16)

/-- `SHRN Vd.4H, Vn.4S, #16` (`q = false, op = false, immh = 2#4, immb = 0#3, opc = 16#5`). -/
@[simp] theorem evalSimdImmShiftPure?_shrn_4h_16
    (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    evalSimdImmShiftPure? pc false false 2#4 0#3 16#5 rn rd rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdShrn4h16 (rb.readVReg128 rn))) := by
  dsimp only [evalSimdImmShiftPure?, evalSimdImmShiftNonZeroExt, evalSimdImmShiftNonZeroExtSatFlags]
  simp (config := { decide := true }) only [↓reduceIte]
  dsimp only [liftSimdSatResult?, narrowSimdLanes, aslRShr, simdLaneUInt, intToSimdLane]
  simp (config := { decide := true }) only [↓reduceIte]
  congr 2; congr 1
  have hdiv32 : ∀ w : BitVec 32,
      ((BitVec.ofInt 128 (Int.ofNat ((w.zeroExtend 128 &&& 0xffffffff#128).toNat) / 65536) &&&
        0xffff#128).truncate 64 &&& 0xffff#64) = ((w >>> 16).truncate 16).zeroExtend 64 := by
    intro w
    have hw : (w.zeroExtend 128 &&& 0xffffffff#128).toNat = w.toNat := by
      have heq : (w.zeroExtend 128 &&& 0xffffffff#128) = w.zeroExtend 128 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [BitVec.getLsbD_and, getLsbD_0xffffffff_128, BitVec.getLsbD_setWidth]
        by_cases hk32 : k < 32
        · simp [hk, hk32]
        · simp [hk, hk32, BitVec.getLsbD_of_ge w k (by omega)]
      have hw128 : w.toNat < 2 ^ 128 := by have := w.isLt; omega
      rw [heq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hw128]
    have hdiv_nat : Int.ofNat w.toNat / (65536 : Int) = Int.ofNat (w.toNat / 65536) := rfl
    rw [hw, hdiv_nat]
    have hlt : w.toNat / 65536 < 65536 := by have := w.isLt; omega
    have h16 : BitVec.ofNat 16 (w.toNat / 65536) = (w >>> 16).truncate 16 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, show 2 ^ 16 = 65536 from rfl, Nat.mod_eq_of_lt hlt]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, getLsbD_0xffff_64, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
      getLsbD_0xffff_128, BitVec.getLsbD_setWidth]
    by_cases hk16 : k < 16
    · have htr := congrArg (fun u => u.getLsbD k) h16
      have hof : (BitVec.ofInt 128 (Int.ofNat (w.toNat / 65536))).getLsbD k =
          (BitVec.ofNat 16 (w.toNat / 65536)).getLsbD k := by
        change (BitVec.ofNat 128 (w.toNat / 65536)).getLsbD k = _
        rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]; simp [hk16, show k < 128 by omega]
      rw [hof, htr]; simp [hk, hk16]
    · have hge0 : ((w >>> 16).truncate 16).getLsbD k = false := BitVec.getLsbD_of_ge _ k (by omega)
      rw [hge0]; simp [hk, hk16]
  have hget32 : ∀ (e : Nat) (he : e < 4),
      getSimdLane (rb.readVReg128 rn) 32 e = (lane32 (rb.readVReg128 rn) ⟨e, he⟩).zeroExtend 128 &&& 0xffffffff#128 := by
    intro e he; apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [getSimdLane, show (1#128 <<< 32 - 1#128) = 0xffffffff#128 from rfl,
      BitVec.getLsbD_and, BitVec.getLsbD_and, getLsbD_0xffffffff_128, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth]
    by_cases hk32 : k < 32
    · simp [lane32, hk, hk32, Nat.mul_comm e 32]
    · simp [hk, hk32]
  rw [show List.range (64 / 16) = [0, 1, 2, 3] from rfl]
  simp only [List.foldl, show (2#4 ++ 0#3).toNat = 16 from rfl,
    show 2 * 16 = 32 from rfl, show 3 * 16 = 48 from rfl, show 32 - 16 = 16 from rfl,
    Nat.shiftLeft_eq, one_mul, Nat.zero_mul,
    BitVec.shiftLeft_zero, BitVec.zero_or, show (Int.ofNat (2 ^ 16)) = 65536 from rfl,
    show (1#128 <<< 32 - 1#128) = 0xffffffff#128 from rfl,
    show (1#128 <<< 16 - 1#128) = 0xffff#128 from rfl, show (1#64 <<< 16 - 1#64) = 0xffff#64 from rfl,
    hget32 0 (by decide), hget32 1 (by decide), hget32 2 (by decide), hget32 3 (by decide),
    BitVec.and_assoc, BitVec.and_self, hdiv32, simdShrn4h16]
  exact pack4x16_low64 (fun i => (lane32 (rb.readVReg128 rn) i >>> 16).truncate 16)

end LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
