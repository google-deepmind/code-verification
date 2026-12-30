/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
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

/-! ## `O(1)` `Arm64.decode` Header-Bypass Lemmas (Shared Across All `MlKem` Steppers) -/

theorem decode_eq_of_word_eq {w0 w : BitVec 32} {inst : Arm64.Instr}
    (hw : w0 = w) (hdec : Arm64.decode w = some inst) : Arm64.decode w0 = some inst :=
  hw ▸ hdec

private theorem ntt_ite_true {α : Sort _} {c : Prop} [inst : Decidable c] (hc : c) (t e : α) :
    (if c then t else e) = t := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact absurd hc h

private theorem ntt_ite_false {α : Sort _} {c : Prop} [inst : Decidable c] (hc : ¬c) (t e : α) :
    (if c then t else e) = e := by
  cases inst with
  | isTrue h => exact absurd h hc
  | isFalse _ => rfl

private theorem ntt_and_submask {u M V M' V' : BitVec 32}
    (hu : u &&& M = V) (hsub : M &&& M' = M') (hval : V &&& M' = V') :
    u &&& M' = V' := by
  calc u &&& M' = u &&& (M &&& M') := by rw [hsub]
    _ = (u &&& M) &&& M' := (BitVec.and_assoc u M M').symm
    _ = V &&& M' := by rw [hu]
    _ = V' := hval

private theorem ntt_guard_false {u M V M' V' : BitVec 32}
    (hu : u &&& M = V) (hdisj : ((V &&& M') == (V' &&& M)) = false) :
    ¬(((u &&& M') == V') = true) := by
  intro heq
  have h1 : u &&& M' = V' := eq_of_beq heq
  have h2 : V &&& M' = V' &&& M := by
    calc V &&& M' = (u &&& M) &&& M' := by rw [hu]
      _ = u &&& (M &&& M') := BitVec.and_assoc u M M'
      _ = u &&& (M' &&& M) := by rw [BitVec.and_comm M M']
      _ = (u &&& M') &&& M := (BitVec.and_assoc u M' M).symm
      _ = V' &&& M := by rw [h1]
  rw [h2, beq_self_eq_true] at hdisj; cases hdisj

private theorem ntt_guard_eq_false {u M V C : BitVec 32}
    (hu : u &&& M = V) (hdisj : ((C &&& M) == V) = false) : ¬((u == C) = true) := by
  intro heq; have h1 : u = C := eq_of_beq heq
  rw [← h1, hu, beq_self_eq_true] at hdisj; cases hdisj

private theorem ntt_guard_and_false {u M V M' V' : BitVec 32} {b : Bool}
    (hu : u &&& M = V) (hdisj : ((V &&& M') == (V' &&& M)) = false) :
    ¬((((u &&& M') == V') && b) = true) := by
  intro heq; rw [Bool.and_eq_true] at heq; exact ntt_guard_false hu hdisj heq.1

private theorem ntt_guard_or_false {u M V M1 V1 M2 V2 : BitVec 32}
    (hu : u &&& M = V)
    (hd1 : ((V &&& M1) == (V1 &&& M)) = false)
    (hd2 : ((V &&& M2) == (V2 &&& M)) = false) :
    ¬((((u &&& M1) == V1) || ((u &&& M2) == V2)) = true) := by
  intro heq; rw [Bool.or_eq_true] at heq
  cases heq with
  | inl h1 => exact ntt_guard_false hu hd1 h1
  | inr h2 => exact ntt_guard_false hu hd2 h2

private theorem ntt_ite_guard_false {α : Sort _} {u M V M' V' : BitVec 32} {t e : α}
    (hu : u &&& M = V) (hdisj : ((V &&& M') == (V' &&& M)) = false := by rfl) :
    (if ((u &&& M') == V') = true then t else e) = e := ntt_ite_false (ntt_guard_false hu hdisj) t e

private theorem ntt_ite_guard_eq_false {α : Sort _} {u M V C : BitVec 32} {t e : α}
    (hu : u &&& M = V) (hdisj : ((C &&& M) == V) = false := by rfl) :
    (if (u == C) = true then t else e) = e := ntt_ite_false (ntt_guard_eq_false hu hdisj) t e

private theorem ntt_ite_guard_and_false {α : Sort _} {u M V M' V' : BitVec 32} {b : Bool} {t e : α}
    (hu : u &&& M = V) (hdisj : ((V &&& M') == (V' &&& M)) = false := by rfl) :
    (if (((u &&& M') == V') && b) = true then t else e) = e := ntt_ite_false (ntt_guard_and_false hu hdisj) t e

private theorem ntt_ite_guard_or_false {α : Sort _} {u M V M1 V1 M2 V2 : BitVec 32} {t e : α}
    (hu : u &&& M = V)
    (hd1 : ((V &&& M1) == (V1 &&& M)) = false := by rfl)
    (hd2 : ((V &&& M2) == (V2 &&& M)) = false := by rfl) :
    (if (((u &&& M1) == V1) || ((u &&& M2) == V2)) = true then t else e) = e :=
  ntt_ite_false (ntt_guard_or_false hu hd1 hd2) t e

private theorem ntt_ite_guard_true {α : Sort _} {u M V M' V' : BitVec 32} {t e : α}
    (hu : u &&& M = V)
    (hsub : (M &&& M' == M') = true := by rfl)
    (hval : (V &&& M' == V') = true := by rfl) :
    (if ((u &&& M') == V') = true then t else e) = t :=
  ntt_ite_true (by rw [ntt_and_submask hu (eq_of_beq hsub) (eq_of_beq hval), beq_self_eq_true]) t e

private theorem ntt_ite_guard_or_true_l {α : Sort _} {u M V M1 V1 : BitVec 32} {b2 : Bool} {t e : α}
    (hu : u &&& M = V)
    (hsub : (M &&& M1 == M1) = true := by rfl)
    (hval : (V &&& M1 == V1) = true := by rfl) :
    (if (((u &&& M1) == V1) || b2) = true then t else e) = t :=
  ntt_ite_true (by rw [ntt_and_submask hu (eq_of_beq hsub) (eq_of_beq hval), beq_self_eq_true, Bool.true_or]) t e

local macro "ntt_step_decode_false " hu:ident : tactic =>
  `(tactic| first | rw [ntt_ite_guard_false $hu] | rw [ntt_ite_guard_eq_false $hu]
                  | rw [ntt_ite_guard_and_false $hu] | rw [ntt_ite_guard_or_false $hu])

local macro "ntt_prove_decode" hu:ident hf:ident : tactic =>
  `(tactic| (refine Eq.trans ?_ $hf
             dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
             repeat ntt_step_decode_false $hu
             first | (rw [ntt_ite_guard_true $hu]; try rfl)
                   | (rw [ntt_ite_guard_or_true_l $hu]; try rfl)))

theorem decode_addSubImm_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x1f800000#32 = 0x11000000#32)
    (hf : (let op := Arm64.AddSubOp.ofBits (u.getLsbD 30) (u.getLsbD 29)
      let rdBits := u.extractLsb' 0 5
      some (.addSubImm (Arm64.RegWidth.ofBool (u.getLsbD 31)) op
        (if op.setsFlags then Arm64.Reg.fromZRBits rdBits else Arm64.Reg.fromSPBits rdBits)
        (Arm64.Reg.fromSPBits (u.extractLsb' 5 5)) (u.extractLsb' 10 12) (u.getLsbD 22))) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_logicalImm_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x1f800000#32 = 0x12000000#32)
    (hf : (let sf := u.getLsbD 31; let width := Arm64.RegWidth.ofBool sf
      let opc := u.extractLsb' 29 2; let immN := u.getLsbD 22
      let immr := u.extractLsb' 16 6; let imms := u.extractLsb' 10 6
      let rn := Arm64.Reg.fromZRBits (u.extractLsb' 5 5); let rdBits := u.extractLsb' 0 5
      if (!sf && immN) = true then none
      else match Arm64.decodeBitMasks immN imms immr with
        | none => none
        | some mask =>
          some (.logicalImm width (Arm64.LogicalOp.ofBits opc false)
            (if opc == 3#2 then Arm64.Reg.fromZRBits rdBits else Arm64.Reg.fromSPBits rdBits)
            rn mask)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_moveWide_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x1f800000#32 = 0x12800000#32)
    (hf : (let sf := u.getLsbD 31; let width := Arm64.RegWidth.ofBool sf
      let opc := (u.extractLsb' 29 2).toNat; let hwBits := (u.extractLsb' 21 2).toNat
      let imm16 := u.extractLsb' 5 16; let rd := Arm64.Reg.fromZRBits (u.extractLsb' 0 5)
      if (!sf && decide (hwBits ≥ 2)) = true then none
      else match opc with
        | 0 => some (.moveWide width .MOVN rd imm16 (hwBits * 16))
        | 2 => some (.moveWide width .MOVZ rd imm16 (hwBits * 16))
        | 3 => some (.moveWide width .MOVK rd imm16 (hwBits * 16))
        | _ => none) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_bitfield_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x1f800000#32 = 0x13000000#32)
    (hf : (let sf := u.getLsbD 31; let width := Arm64.RegWidth.ofBool sf
      let opc := (u.extractLsb' 29 2).toNat; let nBit := u.getLsbD 22
      let immr := (u.extractLsb' 16 6).toNat; let imms := (u.extractLsb' 10 6).toNat
      let rn := Arm64.Reg.fromZRBits (u.extractLsb' 5 5); let rd := Arm64.Reg.fromZRBits (u.extractLsb' 0 5)
      if (sf != nBit) = true then none
      else if (!sf && (decide (immr ≥ 32) || decide (imms ≥ 32))) = true then none
      else match opc with
        | 0 => some (.bitfield width .SBFM rd rn immr imms)
        | 1 => some (.bitfield width .BFM  rd rn immr imms)
        | 2 => some (.bitfield width .UBFM rd rn immr imms)
        | _ => none) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_extr_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x7f800000#32 = 0x13800000#32)
    (hf : (let sf := u.getLsbD 31; let width := Arm64.RegWidth.ofBool sf
      let nBit := u.getLsbD 22; let o0 := u.getLsbD 21
      let rm := Arm64.Reg.fromZRBits (u.extractLsb' 16 5); let imms := (u.extractLsb' 10 6).toNat
      let rn := Arm64.Reg.fromZRBits (u.extractLsb' 5 5); let rd := Arm64.Reg.fromZRBits (u.extractLsb' 0 5)
      if ((sf != nBit) || o0 || (!sf && decide (imms ≥ 32))) = true then none
      else some (.extr width rd rn rm imms)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_branchImm_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x7c000000#32 = 0x14000000#32)
    (hf : (let offset : BitVec 64 := ((u.extractLsb' 0 26).signExtend 64) <<< 2
      if u.getLsbD 31 = true then some (.bl offset) else some (.b offset)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_cbz_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x7e000000#32 = 0x34000000#32)
    (hf : some (.cbz (Arm64.RegWidth.ofBool (u.getLsbD 31)) (u.getLsbD 24)
      (Arm64.Reg.fromZRBits (u.extractLsb' 0 5)) (((u.extractLsb' 5 19).signExtend 64) <<< 2)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_tbz_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x7e000000#32 = 0x36000000#32)
    (hf : (let b5 := u.getLsbD 31
      let bitPos := (if b5 then 32 else 0) + (u.extractLsb' 19 5).toNat
      let offset : BitVec 64 := ((u.extractLsb' 5 14).signExtend 64) <<< 2
      let tbzW : Arm64.RegWidth := if b5 then .W64 else .W32
      some (.tbz tbzW (u.getLsbD 24) (Arm64.Reg.fromZRBits (u.extractLsb' 0 5)) bitPos offset)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_bCond_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0xff000010#32 = 0x54000000#32)
    (hf : some (.bCond (Arm64.CondCode.ofBits (u.extractLsb' 0 4))
      (((u.extractLsb' 5 19).signExtend 64) <<< 2)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_logicalShift_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x1f000000#32 = 0x0a000000#32)
    (hf : (let sf := u.getLsbD 31; let imm6 := (u.extractLsb' 10 6).toNat
      if (!sf && decide (imm6 ≥ 32)) = true then none
      else some (.logicalShift (Arm64.RegWidth.ofBool sf)
        (Arm64.LogicalOp.ofBits (u.extractLsb' 29 2) (u.getLsbD 21))
        (Arm64.Reg.fromZRBits (u.extractLsb' 0 5)) (Arm64.Reg.fromZRBits (u.extractLsb' 5 5))
        (Arm64.Reg.fromZRBits (u.extractLsb' 16 5)) (Arm64.ShiftType.ofBits (u.extractLsb' 22 2)) imm6)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_addSubShift_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x1f200000#32 = 0x0b000000#32)
    (hf : (let sf := u.getLsbD 31; let shiftBits := u.extractLsb' 22 2; let imm6 := (u.extractLsb' 10 6).toNat
      if (shiftBits == 3#2) = true then none
      else if (!sf && decide (imm6 ≥ 32)) = true then none
      else some (.addSubShift (Arm64.RegWidth.ofBool sf) (Arm64.AddSubOp.ofBits (u.getLsbD 30) (u.getLsbD 29))
        (Arm64.Reg.fromZRBits (u.extractLsb' 0 5)) (Arm64.Reg.fromZRBits (u.extractLsb' 5 5))
        (Arm64.Reg.fromZRBits (u.extractLsb' 16 5)) (Arm64.ShiftType.ofBits shiftBits) imm6)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_addSubExt_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x1fe00000#32 = 0x0b200000#32)
    (hf : (let op := Arm64.AddSubOp.ofBits (u.getLsbD 30) (u.getLsbD 29)
      let imm3 := (u.extractLsb' 10 3).toNat; let rdBits := u.extractLsb' 0 5
      if imm3 > 4 then none
      else some (.addSubExt (Arm64.RegWidth.ofBool (u.getLsbD 31)) op
        (if op.setsFlags then Arm64.Reg.fromZRBits rdBits else Arm64.Reg.fromSPBits rdBits)
        (Arm64.Reg.fromSPBits (u.extractLsb' 5 5)) (Arm64.Reg.fromZRBits (u.extractLsb' 16 5))
        (Arm64.ExtendType.ofBits (u.extractLsb' 13 3)) imm3)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_addSubCarry_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x1fe0fc00#32 = 0x1a000000#32)
    (hf : some (.addSubCarry (Arm64.RegWidth.ofBool (u.getLsbD 31))
      (Arm64.AddSubOp.ofBits (u.getLsbD 30) (u.getLsbD 29))
      (Arm64.Reg.fromZRBits (u.extractLsb' 0 5)) (Arm64.Reg.fromZRBits (u.extractLsb' 5 5))
      (Arm64.Reg.fromZRBits (u.extractLsb' 16 5))) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_condSelect_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x3fe00800#32 = 0x1a800000#32)
    (hf : some (.condSelect (Arm64.RegWidth.ofBool (u.getLsbD 31))
      (Arm64.CondSelectOp.ofBits (u.getLsbD 30) (u.getLsbD 10))
      (Arm64.Reg.fromZRBits (u.extractLsb' 0 5)) (Arm64.Reg.fromZRBits (u.extractLsb' 5 5))
      (Arm64.Reg.fromZRBits (u.extractLsb' 16 5)) (Arm64.CondCode.ofBits (u.extractLsb' 12 4))) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_dataProc1_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x7fff0000#32 = 0x5ac00000#32)
    (hf : (let sf := u.getLsbD 31; let width := Arm64.RegWidth.ofBool sf
      let rn := Arm64.Reg.fromZRBits (u.extractLsb' 5 5); let rd := Arm64.Reg.fromZRBits (u.extractLsb' 0 5)
      match (u.extractLsb' 10 6).toNat with
      | 0 => some (.dataProc1 width .RBIT rd rn)
      | 1 => some (.dataProc1 width .REV16 rd rn)
      | 2 => if sf then some (.dataProc1 .W64 .REV32 rd rn) else some (.dataProc1 .W32 .REV rd rn)
      | 3 => if sf then some (.dataProc1 .W64 .REV rd rn) else none
      | 4 => some (.dataProc1 width .CLZ rd rn)
      | 5 => some (.dataProc1 width .CLS rd rn)
      | _ => none) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_dataProc2_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x7fe00000#32 = 0x1ac00000#32)
    (hnoCrc : ((u &&& 0x7fe0e000#32) == 0x1ac04000#32) = false)
    (hf : (let width := Arm64.RegWidth.ofBool (u.getLsbD 31)
      let rm := Arm64.Reg.fromZRBits (u.extractLsb' 16 5)
      let rn := Arm64.Reg.fromZRBits (u.extractLsb' 5 5); let rd := Arm64.Reg.fromZRBits (u.extractLsb' 0 5)
      match (u.extractLsb' 10 6).toNat with
      | 2 => some (.dataProc2 width .UDIV rd rn rm)
      | 3 => some (.dataProc2 width .SDIV rd rn rm)
      | 8 => some (.dataProc2 width .LSLV rd rn rm)
      | 9 => some (.dataProc2 width .LSRV rd rn rm)
      | 10 => some (.dataProc2 width .ASRV rd rn rm)
      | 11 => some (.dataProc2 width .RORV rd rn rm)
      | _ => none) = some inst) :
    Arm64.decode u = some inst := by
  refine Eq.trans ?_ hf
  dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
  repeat ntt_step_decode_false hu
  rw [ntt_ite_false (by rw [hnoCrc]; decide), ntt_ite_guard_true hu]; rfl

theorem decode_dataProc3_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x7f000000#32 = 0x1b000000#32)
    (hf : (let sf := u.getLsbD 31; let width := Arm64.RegWidth.ofBool sf
      let rm := Arm64.Reg.fromZRBits (u.extractLsb' 16 5); let raBits := u.extractLsb' 10 5
      let ra := Arm64.Reg.fromZRBits raBits
      let rn := Arm64.Reg.fromZRBits (u.extractLsb' 5 5); let rd := Arm64.Reg.fromZRBits (u.extractLsb' 0 5)
      match sf, (u.extractLsb' 21 3).toNat, u.getLsbD 15 with
      | _, 0, false => some (.dataProc3 width .MADD rd rn rm ra)
      | _, 0, true => some (.dataProc3 width .MSUB rd rn rm ra)
      | true, 1, false => some (.dataProc3 .W64 .SMADDL rd rn rm ra)
      | true, 1, true => some (.dataProc3 .W64 .SMSUBL rd rn rm ra)
      | true, 2, false => if raBits == 0b11111#5 then some (.dataProc3 .W64 .SMULH rd rn rm .xzr) else none
      | true, 5, false => some (.dataProc3 .W64 .UMADDL rd rn rm ra)
      | true, 5, true => some (.dataProc3 .W64 .UMSUBL rd rn rm ra)
      | true, 6, false => if raBits == 0b11111#5 then some (.dataProc3 .W64 .UMULH rd rn rm .xzr) else none
      | _, _, _ => none) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_ldpStpGpr_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x3e000000#32 = 0x28000000#32)
    (hnoNp : ((u &&& 0x7f800000#32) == 0x28000000#32) = false)
    (hf : (let opc := (u.extractLsb' 30 2).toNat; let modeBits := (u.extractLsb' 23 2).toNat
      let isLoad := u.getLsbD 22; let rt2Bits := u.extractLsb' 10 5
      let rnBits := u.extractLsb' 5 5; let rt1Bits := u.extractLsb' 0 5
      let scale : Nat := if opc == 2 then 3 else 2
      let offset : BitVec 64 := ((u.extractLsb' 15 7).signExtend 64) <<< scale
      let rn := Arm64.Reg.fromSPBits rnBits; let rt1 := Arm64.Reg.fromZRBits rt1Bits; let rt2 := Arm64.Reg.fromZRBits rt2Bits
      let addr? : Option Arm64.AddrMode := match modeBits with
        | 1 => some (.PostIndex rn offset) | 2 => some (.Offset rn offset)
        | 3 => some (.PreIndex rn offset) | _ => none
      let wbOverlap := (modeBits == 1 || modeBits == 3) && rnBits != 31#5 && (rt1Bits == rnBits || rt2Bits == rnBits)
      let loadPairOverlap := isLoad && rt1Bits == rt2Bits
      match addr? with
      | none => none
      | some addr =>
        if (wbOverlap || loadPairOverlap) = true then none
        else match opc, isLoad with
          | 0, true => some (.ldp .W32 false rt1 rt2 addr)
          | 0, false => some (.stp .W32 rt1 rt2 addr)
          | 1, true => some (.ldp .W64 true rt1 rt2 addr)
          | 2, true => some (.ldp .W64 false rt1 rt2 addr)
          | 2, false => some (.stp .W64 rt1 rt2 addr)
          | _, _ => none) = some inst) :
    Arm64.decode u = some inst := by
  refine Eq.trans ?_ hf
  dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
  repeat ntt_step_decode_false hu
  rw [ntt_ite_false (by rw [hnoNp]; decide), ntt_ite_guard_true hu]; rfl

theorem decode_ldstUnsignedGpr_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x3f000000#32 = 0x39000000#32)
    (hnoPrfm : ((u &&& 0xffc00000#32) == 0xf9800000#32) = false)
    (hf : (let sizeBits := (u.extractLsb' 30 2).toNat
      Arm64.mkLoadStoreInst sizeBits (u.extractLsb' 22 2).toNat (Arm64.Reg.fromZRBits (u.extractLsb' 0 5))
        (.Offset (Arm64.Reg.fromSPBits (u.extractLsb' 5 5)) (((u.extractLsb' 10 12).zeroExtend 64) <<< sizeBits))) = some inst) :
    Arm64.decode u = some inst := by
  refine Eq.trans ?_ hf
  dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
  repeat ntt_step_decode_false hu
  rw [ntt_ite_false (by rw [hnoPrfm]; decide)]
  repeat ntt_step_decode_false hu
  rw [ntt_ite_guard_true hu]

theorem decode_ldstUnscaledPrePostRegGpr_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x3f000000#32 = 0x38000000#32)
    (hnoPrfmU : ((u &&& 0xffe00c00#32) == 0xf8800000#32) = false)
    (hnoPrfmR : ((u &&& 0xffe00c00#32) == 0xf8a00800#32) = false)
    (hnoAtom : ((u &&& 0x3f200c00#32) == 0x38200000#32) = false)
    (hf : (let sizeBits := (u.extractLsb' 30 2).toNat; let opc := (u.extractLsb' 22 2).toNat
      let rnBits := u.extractLsb' 5 5; let rtBits := u.extractLsb' 0 5
      let rn := Arm64.Reg.fromSPBits rnBits; let rt := Arm64.Reg.fromZRBits rtBits
      if (!(u.getLsbD 21)) = true then
        let offset : BitVec 64 := (u.extractLsb' 12 9).signExtend 64
        let mode2 := (u.extractLsb' 10 2).toNat
        let wbOverlap := (mode2 == 1 || mode2 == 3) && rnBits != 31#5 && rtBits == rnBits
        if wbOverlap = true then none
        else match mode2 with
          | 0 => Arm64.mkLoadStoreInst sizeBits opc rt (.UnscaledOffset rn offset)
          | 1 => Arm64.mkLoadStoreInst sizeBits opc rt (.PostIndex rn offset)
          | 3 => Arm64.mkLoadStoreInst sizeBits opc rt (.PreIndex rn offset)
          | _ => none
      else if ((u.extractLsb' 10 2) == 2#2) = true then
        let rm := Arm64.Reg.fromZRBits (u.extractLsb' 16 5)
        let extBits := u.extractLsb' 13 3; let ext := Arm64.ExtendType.ofBits extBits
        let sBit := u.getLsbD 12
        if (!(extBits.getLsbD 1) || (sizeBits == 0 && sBit)) = true then none
        else Arm64.mkLoadStoreInst sizeBits opc rt (.RegOffset rn rm ext (if sBit then sizeBits else 0))
      else none) = some inst) :
    Arm64.decode u = some inst := by
  refine Eq.trans ?_ hf
  dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
  repeat ntt_step_decode_false hu
  rw [ntt_ite_false (by rw [hnoPrfmU]; decide)]
  rw [ntt_ite_false (by rw [hnoPrfmR]; decide)]
  rw [ntt_ite_false (by rw [hnoAtom]; decide)]
  repeat ntt_step_decode_false hu
  rw [ntt_ite_guard_true hu]; rfl

theorem decode_simdLdpStpPair_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x3e000000#32 = 0x2c000000#32)
    (hnoNp : ((u &&& 0x3f800000#32) == 0x2c000000#32) = false)
    (hf : (match (match (u.extractLsb' 30 2).toNat with
        | 0 => some (Arm64.SimdMemSize.S32, 2) | 1 => some (.D64, 3) | 2 => some (.Q128, 4) | _ => none) with
      | none => none
      | some (sz, scale) =>
        let offset : BitVec 64 := ((u.extractLsb' 15 7).signExtend 64) <<< scale
        let vt2 := u.extractLsb' 10 5; let rn := Arm64.Reg.fromSPBits (u.extractLsb' 5 5); let vt1 := u.extractLsb' 0 5
        match (match (u.extractLsb' 23 2).toNat with
          | 1 => some (Arm64.AddrMode.PostIndex rn offset) | 2 => some (.Offset rn offset)
          | 3 => some (.PreIndex rn offset) | _ => none) with
        | some addr => if u.getLsbD 22 then (if vt1 == vt2 then none else some (.ldpSimd sz vt1 vt2 addr))
                       else some (.stpSimd sz vt1 vt2 addr)
        | none => none) = some inst) :
    Arm64.decode u = some inst := by
  refine Eq.trans ?_ hf
  dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
  repeat ntt_step_decode_false hu
  rw [ntt_ite_false (by rw [hnoNp]; decide), ntt_ite_guard_true hu]; rfl

theorem decode_simdLdstUnsigned_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x3f000000#32 = 0x3d000000#32)
    (hf : (match Arm64.decodeSimdLoadStoreType (u.extractLsb' 30 2).toNat (u.extractLsb' 22 2).toNat with
      | some (isLoad, sz, scale) =>
        let addr := Arm64.AddrMode.Offset (Arm64.Reg.fromSPBits (u.extractLsb' 5 5)) (((u.extractLsb' 10 12).zeroExtend 64) <<< scale)
        let vt := u.extractLsb' 0 5
        if isLoad then some (.ldrSimd sz vt addr) else some (.strSimd sz vt addr)
      | none => none) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdLdstUnscaledPrePostReg_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x3f000000#32 = 0x3c000000#32)
    (hf : (match Arm64.decodeSimdLoadStoreType (u.extractLsb' 30 2).toNat (u.extractLsb' 22 2).toNat with
      | some (isLoad, sz, scale) =>
        let rn := Arm64.Reg.fromSPBits (u.extractLsb' 5 5); let vt := u.extractLsb' 0 5
        let addr? : Option Arm64.AddrMode :=
          if (!(u.getLsbD 21)) = true then
            let offset : BitVec 64 := (u.extractLsb' 12 9).signExtend 64
            match (u.extractLsb' 10 2).toNat with
            | 0 => some (.UnscaledOffset rn offset)
            | 1 => some (.PostIndex rn offset)
            | 3 => some (.PreIndex rn offset)
            | _ => none
          else if ((u.extractLsb' 10 2) == 2#2) = true then
            let rm := Arm64.Reg.fromZRBits (u.extractLsb' 16 5)
            let extBits := u.extractLsb' 13 3; let ext := Arm64.ExtendType.ofBits extBits
            let sBit := u.getLsbD 12
            if (!(extBits.getLsbD 1) || (scale == 0 && sBit)) = true then none
            else some (.RegOffset rn rm ext (if sBit then scale else 0))
          else none
        match addr? with
        | some addr => if isLoad then some (.ldrSimd sz vt addr) else some (.strSimd sz vt addr)
        | none => none
      | none => none) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdLd1r_noPost_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0xbfdfd000#32 = 0x0d40c000#32)
    (hf : (let q := u.getLsbD 30; let size := u.extractLsb' 10 2
      let rn := Arm64.Reg.fromSPBits (u.extractLsb' 5 5); let postIdx := u.getLsbD 23
      let rm := u.extractLsb' 16 5; let vt := u.extractLsb' 0 5
      match u.getLsbD 13, u.getLsbD 21 with
      | false, false => some (.simdLd1r q size rn postIdx rm vt)
      | false, true  => some (.simdLd2r q size rn postIdx rm vt)
      | true,  false => some (.simdLd3r q size rn postIdx rm vt)
      | true,  true  => some (.simdLd4r q size rn postIdx rm vt)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_fmovGprVec_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x7f20fc00#32 = 0x1e200000#32)
    (hf : some (.fmovGprVec (u.getLsbD 31) (u.extractLsb' 22 2) (u.extractLsb' 19 2)
      (u.extractLsb' 16 3) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdImmShift_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9f800400#32 = 0x0f000400#32)
    (hf : some (.simdImmShift (u.getLsbD 30) (u.getLsbD 29) (u.extractLsb' 19 4) (u.extractLsb' 16 3) (u.extractLsb' 11 5) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdTbl_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0xbfe08c00#32 = 0x0e000000#32)
    (hf : some (.simdTbl (u.getLsbD 30) (u.extractLsb' 16 5) (u.extractLsb' 13 2) (u.getLsbD 12) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdDupScalar_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0xffe0fc00#32 = 0x5e000400#32)
    (hf : (let imm5 := u.extractLsb' 16 5
      if (imm5.extractLsb' 0 4 != 0#4) = true then some (.simdDupScalar imm5 (u.extractLsb' 5 5) (u.extractLsb' 0 5)) else none) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdInsDup_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9fe08400#32 = 0x0e000400#32)
    (hf : some (.simdInsDup (u.getLsbD 30) (u.getLsbD 29) (u.extractLsb' 16 5) (u.extractLsb' 11 4) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdThreeSame_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9f200400#32 = 0x0e200400#32)
    (hf : some (.simdThreeSame (u.getLsbD 30) (u.getLsbD 29) (u.extractLsb' 22 2) (u.extractLsb' 16 5) (u.extractLsb' 11 5) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdTwoRegMisc_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9f3e0c00#32 = 0x0e200800#32)
    (hf : some (.simdTwoRegMisc (u.getLsbD 30) (u.getLsbD 29) (u.extractLsb' 22 2) (u.extractLsb' 12 5) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdAcrossLanes_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9f3e0c00#32 = 0x0e300800#32)
    (hf : some (.simdAcrossLanes (u.getLsbD 30) (u.getLsbD 29) (u.extractLsb' 22 2) (u.extractLsb' 12 5) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdPermute_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0xbf208c00#32 = 0x0e000800#32)
    (hf : some (.simdPermute (u.getLsbD 30) (u.extractLsb' 22 2) (u.extractLsb' 16 5) (u.extractLsb' 12 3) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdExt_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0xbfe08400#32 = 0x2e000000#32)
    (hf : some (.simdExt (u.getLsbD 30) (u.extractLsb' 16 5) (u.extractLsb' 11 4) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdThreeDiff_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9f200c00#32 = 0x0e200000#32)
    (hnoPmull : ((u &&& 0xbf20fc00#32) == 0x0e20e000#32) = false)
    (hf : (let size := u.extractLsb' 22 2; let opcode := u.extractLsb' 12 4
      if Arm64.validSimdThreeDiff size opcode = true then
        some (.simdThreeDiff (u.getLsbD 30) (u.getLsbD 29) size (u.extractLsb' 16 5) opcode (u.extractLsb' 5 5) (u.extractLsb' 0 5))
      else none) = some inst) :
    Arm64.decode u = some inst := by
  refine Eq.trans ?_ hf
  dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
  repeat ntt_step_decode_false hu
  rw [ntt_ite_false (by rw [hnoPmull]; decide), ntt_ite_guard_true hu]

theorem decode_cryptoSha512Reg3_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0xffe0f000#32 = 0xce608000#32)
    (hf : some (.cryptoSha512Reg3 (u.extractLsb' 10 2) (u.extractLsb' 16 5) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_cryptoSha3FourReg_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0xffc08000#32 = 0xce000000#32)
    (hf : some (.cryptoSha3FourReg (u.getLsbD 21) (u.extractLsb' 16 5) (u.extractLsb' 10 5) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_cryptoXar_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0xffe00000#32 = 0xce800000#32)
    (hf : some (.cryptoXar (u.extractLsb' 16 5) (u.extractLsb' 10 6) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdElem_vec_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9f000400#32 = 0x0f000000#32)
    (hnoFmul2s : ((u &&& 0xffc0f400#32) == 0x0f809000#32) = false)
    (hf : (match Arm64.decodeSimdElem u with
      | some op => some (.simdElem op)
      | none => (Arm64.decodeSimdScalar u).map .simdScalar) = some inst) :
    Arm64.decode u = some inst := by
  refine Eq.trans ?_ hf
  dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
  repeat ntt_step_decode_false hu
  rw [ntt_ite_false (by rw [hnoFmul2s]; decide)]
  repeat ntt_step_decode_false hu
  rfl

end LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
