/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Proofs.Shared.Format32.PrettyLemmas
public import CaseStudies.Ryu.Proofs.Shared.Format32.Step3Arith
public import CaseStudies.Ryu.Proofs.Math.F2DModel
public import ProofLib.Core.V4.Core.Eval

import CaseStudies.Ryu.Proofs.Shared.Format32.Step4Lemmas
import ProofLib.Core.V5

/-!
# Shared BitVec & Slice Lemmas for `format32` (`CaseStudies.Ryu.Proofs.X86.Format32.PrettyArith`)

Pure arithmetic, bitvector, and `writeSlice` helpers shared across all `Format32` submodules.
-/

set_option autoImplicit false

namespace CaseStudies.Ryu.X86.Format32

open AtomSep.Pure (writeSlice)
open ProofLib.V4
open CaseStudies.Ryu (digitsToAscii decimalLength mulShift32 wsub32 f32_lane_eq f32_ze_tr f32_umull_div5)
open CaseStudies.Ryu.Format32Pretty
open CaseStudies.Ryu.Format32Step4 (magic10_toNat)

public section

theorem writeSlice_len {bs src : List (BitVec 8)} {off : Nat} (h : off + src.length ≤ bs.length) : (writeSlice bs off src).length = bs.length := by
  simp only [writeSlice, List.length_append, List.length_take, List.length_drop]; omega

theorem writeSlice_take_before {bs src : List (BitVec 8)} {off n : Nat} (hn : n ≤ off) (hoff : off ≤ bs.length) : (writeSlice bs off src).take n = bs.take n := by
  simp only [writeSlice]
  rw [List.append_assoc, List.take_append_of_le_length (by rw [List.length_take, Nat.min_eq_left hoff]; exact hn), List.take_take, Nat.min_eq_left hn]

theorem writeSlice_drop_take_prepend {bs src suf : List (BitVec 8)} {off : Nat} (hoff : off + src.length ≤ bs.length)
    (hSuf : (bs.drop (off + src.length)).take suf.length = suf) : ((writeSlice bs off src).drop off).take (src ++ suf).length = src ++ suf := by
  simp only [writeSlice, List.length_append]
  have hTakeLen : (bs.take off).length = off := List.length_take_of_le (by omega)
  rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append,
    List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hSuf]

theorem bv64_add_ofNat (p : BitVec 64) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add a b).symm

theorem bv64_sub_ofNat {p : BitVec 64} {a b : Nat} (h : b ≤ a) : p + BitVec.ofNat 64 a + (-BitVec.ofNat 64 b) = p + BitVec.ofNat 64 (a - b) := by
  rw [BitVec.add_assoc]; congr 1
  rw [← show BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b = BitVec.ofNat 64 a by rw [← BitVec.ofNat_add, Nat.sub_add_cancel h],
    BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]

theorem bv64_add_neg1 {p : BitVec 64} {a : Nat} (h : 1 ≤ a) : p + BitVec.ofNat 64 a + 0xffffffffffffffff#64 = p + BitVec.ofNat 64 (a - 1) := by
  rw [show (0xffffffffffffffff#64 : BitVec 64) = -BitVec.ofNat 64 1 by decide]; exact bv64_sub_ofNat h
theorem bv64_add_neg2 {p : BitVec 64} {a : Nat} (h : 2 ≤ a) : p + BitVec.ofNat 64 a + 0xfffffffffffffffe#64 = p + BitVec.ofNat 64 (a - 2) := by
  rw [show (0xfffffffffffffffe#64 : BitVec 64) = -BitVec.ofNat 64 2 by decide]; exact bv64_sub_ofNat h
theorem bv64_add_neg4 {p : BitVec 64} {a : Nat} (h : 4 ≤ a) : p + BitVec.ofNat 64 a + 0xfffffffffffffffc#64 = p + BitVec.ofNat 64 (a - 4) := by
  rw [show (0xfffffffffffffffc#64 : BitVec 64) = -BitVec.ofNat 64 4 by decide]; exact bv64_sub_ofNat h

theorem bv32_trunc_ofNat64 {n : Nat} (hn : n < 2 ^ 32) : BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]

theorem bv64_zext_ofNat32 {v : Nat} (hv : v < 2 ^ 32) : BitVec.zeroExtend 64 (BitVec.ofNat 32 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)]

theorem bv64_zext32_ofNat32 {n : Nat} (hn : n < 2 ^ 32) : BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := bv64_zext_ofNat32 hn
theorem bv64_zext32_ofNat {v : Nat} (hv : v < 2 ^ 32) : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 v)) = BitVec.ofNat 64 v := by
  rw [bv32_trunc_ofNat64 hv, bv64_zext_ofNat32 hv]

theorem bv8_trunc_ofNat64 {n : Nat} (hn : n < 2 ^ 8) : BitVec.truncate 8 (BitVec.ofNat 64 n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]

theorem bv64_div1e4 {v : Nat} (hv : v < 10 ^ 9) :
    ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 v)) * 0xd1b71759#64) >>> 45) = BitVec.ofNat 64 (v / 10000) := by
  rw [bv64_zext32_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v < 2 ^ 64),
    show (0xd1b71759#64).toNat = 0xd1b71759 by decide, Nat.mod_eq_of_lt (by omega : v * 0xd1b71759 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v / 10000 < 2 ^ 64)]; exact div1e4 (by omega)

theorem bv32_mod1e4 {v : Nat} (hv : v < 10 ^ 9) :
    (BitVec.truncate 32 (BitVec.ofNat 64 (v / 10000)) * 0xffffd8f0#32 + BitVec.truncate 32 (BitVec.ofNat 64 v)) = BitVec.ofNat 32 (v % 10000) := by
  rw [bv32_trunc_ofNat64 (by omega), bv32_trunc_ofNat64 (by omega)]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (0xffffd8f0#32).toNat = 2 ^ 32 - 10000 by decide,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v / 10000 < 2 ^ 32),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v < 2 ^ 32),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v % 10000 < 2 ^ 32),
    Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show v / 10000 * (2 ^ 32 - 10000) + v = v / 10000 * 2 ^ 32 + v % 10000 by omega,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem bv64_div100_rem {r : Nat} (hr : r < 10000) : ((BitVec.zeroExtend 64 (BitVec.ofNat 32 r) * 0x51eb851f#64) >>> 37) = BitVec.ofNat 64 (r / 100) := by
  rw [bv64_zext_ofNat32 (by omega)]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64),
    show (0x51eb851f#64).toNat = 0x51eb851f by decide, Nat.mod_eq_of_lt (by omega : r * 0x51eb851f < 2 ^ 64),
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r / 100 < 2 ^ 64)]; exact div100 (by omega)

theorem bv32_rem100 {r : Nat} (hr : r < 10000) : (BitVec.ofNat 32 r - BitVec.truncate 32 (BitVec.ofNat 64 (r / 100)) * 0x64#32) = BitVec.ofNat 32 (r % 100) := by
  rw [bv32_trunc_ofNat64 (by omega)]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_mul, show (0x64#32).toNat = 100 by decide,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r / 100 < 2 ^ 32),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 32),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r % 100 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : r / 100 * 100 < 2 ^ 32)]; omega

theorem bv32_div100_small {v : Nat} (hv : v < 10000) :
    (((BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.ofNat 64 v)) >>> 2) * 0x147b#32) >>> 17) = BitVec.ofNat 32 (v / 100) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ushiftRight,
    show (BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.ofNat 64 v))).toNat = v by simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v < 2 ^ 64), Nat.mod_eq_of_lt (by omega : v < 2 ^ 16), Nat.mod_eq_of_lt (by omega : v < 2 ^ 32)],
    show (0x147b#32).toNat = 5243 by decide, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 2 = 4 from rfl,
    Nat.mod_eq_of_lt (by omega : v / 4 * 5243 < 2 ^ 32), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v / 100 < 2 ^ 32)]; exact div100_small hv

theorem bv32_mod100_small {v : Nat} (hv : v < 10000) : (BitVec.truncate 32 (BitVec.ofNat 64 v) - BitVec.ofNat 32 (v / 100) * 0x64#32) = BitVec.ofNat 32 (v % 100) := by
  rw [bv32_trunc_ofNat64 (by omega)]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_mul, show (0x64#32).toNat = 100 by decide,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v / 100 < 2 ^ 32),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v < 2 ^ 32),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v % 100 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : v / 100 * 100 < 2 ^ 32)]; omega

theorem bv64_add_self_ofNat (i : Nat) : BitVec.ofNat 64 i + BitVec.ofNat 64 i = BitVec.ofNat 64 (2 * i) := by rw [← BitVec.ofNat_add]; congr 1; omega
theorem bv64_zext_ofNat_2x {i : Nat} (hi : i < 100) : BitVec.zeroExtend 64 (BitVec.ofNat 32 i) + BitVec.zeroExtend 64 (BitVec.ofNat 32 i) = BitVec.ofNat 64 (2 * i) := by
  rw [bv64_zext_ofNat32 (by omega), bv64_add_self_ofNat]
theorem bv64_zext16_ofNat_2x {i : Nat} (hi : i < 100) :
    BitVec.zeroExtend 64 (BitVec.truncate 16 (BitVec.ofNat 32 i)) + BitVec.zeroExtend 64 (BitVec.truncate 16 (BitVec.ofNat 32 i)) = BitVec.ofNat 64 (2 * i) := by
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 16 (BitVec.ofNat 32 i)) = BitVec.ofNat 64 i by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 32), Nat.mod_eq_of_lt (by omega : i < 2 ^ 16), Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)], bv64_add_self_ofNat]

theorem bv8_or48_eq {v : Nat} (hv : v < 10) : (BitVec.truncate 8 (BitVec.ofNat 64 v) ||| 0x30#8) = BitVec.ofNat 8 (48 + v) := by
  rw [bv8_trunc_ofNat64 (by omega)]; exact (by decide : ∀ n < 10, (BitVec.ofNat 8 n ||| 0x30#8) = BitVec.ofNat 8 (48 + n)) v hv
theorem bv8_add48_eq {v : Nat} (hv : v < 10) : (BitVec.truncate 8 (BitVec.ofNat 64 v) + 0x30#8) = BitVec.ofNat 8 (48 + v) := by
  rw [bv8_trunc_ofNat64 (by omega), show (0x30#8 : BitVec 8) = BitVec.ofNat 8 48 from rfl, ← BitVec.ofNat_add]; congr 1; omega
theorem encodeLE_w16_pair (i : Nat) : Val.encodeLE .w16 (.int .w16 (BitVec.ofNat 8 (48 + i % 10) ++ BitVec.ofNat 8 (48 + i / 10))) = pr i := by
  simp only [Val.encodeLE, Val.asInt, ↓reduceDIte, pr, leBytes16_append_bytes]

theorem bv32_ult_ofNat {v c : Nat} (hv : v < 2 ^ 32) (hc : c < 2 ^ 32) : (BitVec.truncate 32 (BitVec.ofNat 64 v)).ult (BitVec.ofNat 32 c) = true ↔ v < c := by
  simp only [BitVec.ult, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v < 2 ^ 64), Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hc, decide_eq_true_eq]
theorem bv32_ult_c {c v : Nat} (hc : c < 2 ^ 32) (hv : v < 2 ^ 32) : (BitVec.ofNat 32 c).ult (BitVec.truncate 32 (BitVec.ofNat 64 v)) = true ↔ c < v := by
  simp only [BitVec.ult, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v < 2 ^ 64), Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hc, decide_eq_true_eq]
theorem bv32_ule_ofNat {v c : Nat} (hv : v < 2 ^ 32) (hc : c < 2 ^ 32) : (BitVec.truncate 32 (BitVec.ofNat 64 v)).ule (BitVec.ofNat 32 c) = true ↔ v ≤ c := by
  simp only [BitVec.ule, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v < 2 ^ 64), Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hc, decide_eq_true_eq]
theorem bv64_ule_ofNat {v c : Nat} (hv : v < 2 ^ 64) (hc : c < 2 ^ 64) : (BitVec.ofNat 64 v).ule (BitVec.ofNat 64 c) = true ↔ v ≤ c := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hc, decide_eq_true_eq]
theorem bv64_ofInt_eq_ofNat {e : Int} (he : 0 ≤ e) : BitVec.ofInt 64 e = BitVec.ofNat 64 e.toNat := by rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg he]

theorem bv64_one_sub_kk {kk : Int} (hLo : -100 ≤ kk) (hNeg : kk ≤ 0) : 1#64 - BitVec.ofInt 64 kk = BitVec.ofNat 64 (1 - kk).toNat := by
  rw [← bv64_ofInt_eq_ofNat (by omega)]; apply BitVec.eq_of_toInt_eq
  have h1 : kk.bmod (2 ^ 64) = kk := Int.bmod_eq_of_le (by omega) (by omega)
  have h2 : (1 - kk).bmod (2 ^ 64) = 1 - kk := Int.bmod_eq_of_le (by omega) (by omega)
  rw [BitVec.toInt_sub, show (1#64 : BitVec 64).toInt = 1 by decide, BitVec.toInt_ofInt, BitVec.toInt_ofInt, h1, h2]

theorem bv64_ofInt_slt_zero {z : Int} (hlo : -100 ≤ z) (hhi : z ≤ 100) : (BitVec.ofInt 64 z).slt 0#64 = true ↔ z < 0 := by
  simp only [BitVec.slt, BitVec.toInt_ofInt, BitVec.toInt_zero]; rw [Int.bmod_eq_of_le (by omega) (by omega)]; exact decide_eq_true_iff

theorem bv64_ofInt_eq_zero {z : Int} (hlo : -100 ≤ z) (hhi : z ≤ 100) : (BitVec.ofInt 64 z == 0#64) = true ↔ z = 0 := by
  simp only [beq_iff_eq]
  exact ⟨fun h => by have hi := congrArg BitVec.toInt h; simp only [BitVec.toInt_ofInt, BitVec.toInt_zero] at hi; rwa [Int.bmod_eq_of_le (by omega) (by omega)] at hi,
    fun h => by subst h; exact BitVec.ofInt_natCast 64 0⟩

theorem bv64_ofInt_lshr63 {z : Int} (hlo : -100 ≤ z) (hhi : z ≤ 100) : BitVec.ofInt 64 z >>> (63#64 : BitVec 64) = if z < 0 then 1#64 else 0#64 := by
  change BitVec.ofInt 64 z >>> 63 = _; apply BitVec.eq_of_toNat_eq; by_cases hz : z < 0
  · simp only [hz, ↓reduceIte]; rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, show z % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 : Nat) : Int) - z.natAbs by omega, Nat.shiftRight_eq_div_pow, show (1#64 : BitVec 64).toNat = 1 by decide]; omega
  · simp only [hz, ↓reduceIte]; rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, Int.emod_eq_of_lt (by omega) (by omega), Nat.shiftRight_eq_div_pow, show (0#64 : BitVec 64).toNat = 0 by decide]; omega

theorem bv64_or2_sign (sign : Bool) : (BitVec.ofNat 64 sign.toNat ||| 2#64) = BitVec.ofNat 64 (sign.toNat + 2) := by cases sign <;> decide
theorem bv64_or2_bit (b : Bool) : ((if b then (1#64 : BitVec 64) else 0#64) ||| 2#64) = BitVec.ofNat 64 (b.toNat + 2) := by cases b <;> decide
theorem sign_toNat_le1 (sign : Bool) : sign.toNat ≤ 1 := by cases sign <;> decide
theorem dl_split_eq {d v : Nat} {suf : List (BitVec 8)} (h : asc d = asc v ++ suf) : decimalLength d = decimalLength v + suf.length := by
  have := congrArg List.length h; simpa [asc_length] using this

theorem expBytes_of_lt10 {e : Int} (hlo : -9 ≤ e) (hhi : e ≤ 9) : expBytes e = (if e < 0 then [asciic!"-"] else []) ++ [BitVec.ofNat 8 (48 + e.natAbs)] := by
  unfold expBytes; change (if e < 0 then ascii!"-" else []) ++ asc e.natAbs = _; rw [asc_lt10 (by omega)]
theorem expBytes_of_ge10 {e : Int} (hge : 10 ≤ e.natAbs) (hlt : e.natAbs < 100) : expBytes e = (if e < 0 then [asciic!"-"] else []) ++ pr e.natAbs := by
  unfold expBytes; change (if e < 0 then ascii!"-" else []) ++ asc e.natAbs = _; rw [asc_2 hge hlt]

theorem lshr64_63 (x : BitVec 64) : evalBinOp BinOp.lshr W.w64 x (BitVec.ofNat 64 (63#8).toNat) = x >>> (63#64 : BitVec 64) := by simp only [evalBinOp, W.bits]; rfl
theorem lshr64_45 (x : BitVec 64) : evalBinOp BinOp.lshr W.w64 x (BitVec.ofNat 64 (45#8).toNat) = x >>> 45 := by simp only [evalBinOp, W.bits]; rfl
theorem lshr64_37 (x : BitVec 64) : evalBinOp BinOp.lshr W.w64 x (BitVec.ofNat 64 (37#8).toNat) = x >>> 37 := by simp only [evalBinOp, W.bits]; rfl
theorem lshr32_2 (x : BitVec 32) : evalBinOp BinOp.lshr W.w32 x (BitVec.ofNat 32 (2#8).toNat) = x >>> 2 := by simp only [evalBinOp, W.bits]; rfl
theorem lshr32_17 (x : BitVec 32) : evalBinOp BinOp.lshr W.w32 x (BitVec.ofNat 32 (17#8).toNat) = x >>> 17 := by simp only [evalBinOp, W.bits]; rfl

theorem bv64_shl4_ofNat {n : Nat} (hn : n < 2 ^ 20) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n * 2 ^ 4 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 16 * n < 2 ^ 64)]; omega
theorem bv64_zext_shl4_ofNat32 {n : Nat} (hn : n < 2 ^ 20) : BitVec.zeroExtend 64 (BitVec.ofNat 32 n <<< 4) = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n * 2 ^ 4 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n * 2 ^ 4 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 16 * n < 2 ^ 64)]; omega

theorem bv32_ofNat_eq_ofInt (n : Nat) : BitVec.ofNat 32 n = BitVec.ofInt 32 n := (BitVec.ofInt_natCast 32 n).symm
theorem bv32_ule_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : (BitVec.ofNat 32 a).ule (BitVec.ofNat 32 b) = decide (a ≤ b) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
theorem bv32_ult_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : (BitVec.ofNat 32 a).ult (BitVec.ofNat 32 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
theorem bv32_eq_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : (BitVec.ofNat 32 a == BitVec.ofNat 32 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]; intro heq; have := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; exact h this

theorem div10_magic {n : Nat} (hn : n < 2 ^ 32) : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n) * 0x00000000cccccccd#64) >>> 35 = BitVec.ofNat 64 (n / 10) := by
  apply BitVec.eq_of_toNat_eq
  rw [show (0x00000000cccccccd#64 : BitVec 64) = 3435973837#64 from rfl, magic10_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n / 10 < 2 ^ 64)]
theorem div10_magic64 {n : Nat} (hn : n < 2 ^ 32) : (BitVec.ofNat 64 n * 0x00000000cccccccd#64) >>> 35 = BitVec.ofNat 64 (n / 10) := by
  rw [← bv64_zext32_ofNat32 hn]; exact div10_magic hn
theorem div5_magic {n : Nat} (hn : n < 2 ^ 32) : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n) * 0x00000000cccccccd#64) >>> 34 = BitVec.ofNat 64 (n / 5) := by
  rw [← bv32_trunc_ofNat64 hn, show (0x00000000cccccccd#64 : BitVec 64) = 3435973837#64 from rfl]; exact f32_umull_div5 n hn

theorem mul10_32 {d : Nat} (hd : d ≤ 2 ^ 32 / 10) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 d + BitVec.ofNat 32 d) + (BitVec.zeroExtend 64 (BitVec.ofNat 32 d + BitVec.ofNat 32 d) <<< 2)) = BitVec.ofNat 32 (10 * d) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : d < 2 ^ 32), Nat.mod_eq_of_lt (by omega : d + d < 2 ^ 32), Nat.mod_eq_of_lt (by omega : d + d < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (d + d) * 2 ^ 2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d + d + (d + d) * 2 ^ 2 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 10 * d < 2 ^ 32)]; omega

theorem sub_mul10_32 {n : Nat} (hn : n < 2 ^ 32) : BitVec.ofNat 32 n - BitVec.ofNat 32 (10 * (n / 10)) = BitVec.ofNat 32 (n % 10) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : 10 * (n / 10) < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n % 10 < 2 ^ 32)]; omega

theorem wsub32_raw {r : BitVec 64} {a : Nat} (ha : a < 2 ^ 32) (hr : BitVec.truncate 32 r = BitVec.ofNat 32 a) :
    BitVec.truncate 32 (r + 0xffffffffffffffff#64) = BitVec.ofNat 32 (wsub32 a 1) := by
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_add _ _ (by omega), show BitVec.setWidth 32 0xffffffffffffffff#64 = -1#32 by decide, ← BitVec.sub_eq_add_neg,
    show BitVec.setWidth 32 r = BitVec.ofNat 32 a from hr]
  apply BitVec.eq_of_toNat_eq; simp only [wsub32, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]; omega

theorem bv32_sub1_wsub32 {a : Nat} (ha : a < 2 ^ 32) : BitVec.ofNat 32 a - 1#32 = BitVec.ofNat 32 (wsub32 a 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [wsub32, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]; omega

theorem insertBits_low8_mod64 (x : BitVec 64) (b : BitVec 8) : (bvInsertBits 0 8 x (BitVec.zeroExtend 64 b)).toNat % 64 = b.toNat % 64 := by
  have h := congrArg BitVec.toNat (trunc_w8_insertBits_low8 x b); simp only [BitVec.truncate, BitVec.toNat_setWidth] at h; omega

theorem x86_lane_trunc32 (F : BitVec 64) (f m sh : Nat) (hF : F.toNat = f) (hm : m < 2 ^ 32) :
    BitVec.truncate 32 (((BitVec.zeroExtend 64 (BitVec.truncate 32 F) * BitVec.ofNat 64 m) >>> 32 + (F >>> 32) * BitVec.ofNat 64 m) >>> sh) = BitVec.ofNat 32 (mulShift32 m f (sh + 32)) := by
  have hZe : BitVec.zeroExtend 64 (BitVec.truncate 32 (F >>> 32)) = F >>> 32 := by
    apply BitVec.eq_of_toNat_eq; have hlt : (F >>> 32).toNat < 2 ^ 32 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := F.isLt; omega
    simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : (F >>> 32).toNat < 2 ^ 64)]
  rw [← hZe, ← f32_ze_tr m hm]; exact f32_lane_eq F f m sh hF hm

theorem x86_lane_trunc32_comm (F : BitVec 64) (f m sh : Nat) (hF : F.toNat = f) (hm : m < 2 ^ 32) :
    BitVec.truncate 32 (((BitVec.zeroExtend 64 (BitVec.truncate 32 F) * BitVec.ofNat 64 m) >>> 32 + BitVec.ofNat 64 m * (F >>> 32)) >>> sh) = BitVec.ofNat 32 (mulShift32 m f (sh + 32)) := by
  rw [BitVec.mul_comm (BitVec.ofNat 64 m) (F >>> 32)]; exact x86_lane_trunc32 F f m sh hF hm

theorem mulShift32_lt (m f sh : Nat) : mulShift32 m f sh < 2 ^ 32 := by unfold mulShift32; exact Nat.mod_lt _ (by omega)

theorem bv8_m2_odd (m2 : Nat) : ((BitVec.truncate 8 (BitVec.ofNat 64 m2) &&& 1#8) != 0#8) = !(m2 % 2 == 0) := by
  have h1 : (BitVec.truncate 8 (BitVec.ofNat 64 m2) &&& 1#8).toNat = m2 % 2 := by
    simp only [BitVec.truncate, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; change (m2 % 2 ^ 64 % 2 ^ 8) &&& 1 = m2 % 2
    have hd1 : (2 ^ 8 : Nat) ∣ 2 ^ 64 := ⟨2 ^ 56, by rw [← Nat.pow_add]⟩; have hd2 : (2 : Nat) ∣ 2 ^ 8 := ⟨128, by decide⟩
    rw [Nat.and_one_is_mod, Nat.mod_mod_of_dvd _ hd1, Nat.mod_mod_of_dvd _ hd2]
  by_cases h : m2 % 2 = 0
  · simp only [h, beq_self_eq_true, Bool.not_true, bne_eq_false_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [h1, h]; rfl
  · rw [beq_false_of_ne h]; simp only [Bool.not_false, bne_iff_ne, ne_eq]; intro heq; have := congrArg BitVec.toNat heq; rw [h1] at this; exact h this

theorem bv8_m2_even (m2 : Nat) : ((BitVec.truncate 8 (BitVec.ofNat 64 m2) &&& 1#8) == 0#8) = (m2 % 2 == 0) := by
  have h := bv8_m2_odd m2; cases hm : (m2 % 2 == 0) <;> simp_all

theorem writeSlice_step_2d {buf suf pre : List (BitVec 8)} {base off d v : Nat} (hLen : buf.length = 24) (hBnd : base + off + 2 ≤ 24)
    (hPre : buf.take base = pre) (hSuf : (buf.drop (base + off + 2)).take suf.length = suf) (hv : 100 ≤ v) (hSplit : asc d = asc v ++ suf) :
    let buf1 := writeSlice buf (base + off) (pr (v % 100))
    buf1.length = 24 ∧ buf1.take base = pre ∧ (buf1.drop (base + off)).take (pr (v % 100) ++ suf).length = pr (v % 100) ++ suf ∧ asc d = asc (v / 100) ++ (pr (v % 100) ++ suf) :=
  ⟨by rw [writeSlice_len (by simp [pr, hLen]; omega), hLen], by rw [writeSlice_take_before (by omega) (by omega), hPre],
   writeSlice_drop_take_prepend (by simp [pr, hLen]; omega) (by simpa [pr] using hSuf), by rw [hSplit, asc_ge100 hv, List.append_assoc]⟩

theorem writeSlice_step_4d {buf suf pre : List (BitVec 8)} {base off d v : Nat} (hLen : buf.length = 24) (hBnd : base + off + 4 ≤ 24)
    (hPre : buf.take base = pre) (hSuf : (buf.drop (base + off + 4)).take suf.length = suf) (hv : 10000 ≤ v) (hSplit : asc d = asc v ++ suf) :
    let r := v % 10000; let buf1 := writeSlice buf (base + off + 2) (pr (r % 100)); let buf2 := writeSlice buf1 (base + off) (pr (r / 100))
    buf2.length = 24 ∧ buf2.take base = pre ∧ (buf2.drop (base + off)).take (pr (r / 100) ++ pr (r % 100) ++ suf).length = pr (r / 100) ++ pr (r % 100) ++ suf ∧
      asc d = asc (v / 10000) ++ (pr (r / 100) ++ pr (r % 100) ++ suf) := by
  intro r buf1 buf2; have hL1 : buf1.length = 24 := by rw [writeSlice_len (by simp [pr, hLen]; omega), hLen]
  have hS1 := writeSlice_drop_take_prepend (bs := buf) (src := pr (r % 100)) (suf := suf) (off := base + off + 2) (by simp [pr, hLen]; omega) (by simpa [pr, Nat.add_assoc] using hSuf)
  refine ⟨by rw [writeSlice_len (by simp [pr, hL1]; omega), hL1],
    by rw [writeSlice_take_before (by omega) (by omega), writeSlice_take_before (by omega) (by omega), hPre], ?_,
    by rw [hSplit, asc_ge1e4 hv, List.append_assoc, List.append_assoc]⟩
  simpa [List.append_assoc] using writeSlice_drop_take_prepend (bs := buf1) (src := pr (r / 100)) (suf := pr (r % 100) ++ suf) (off := base + off) (by simp [pr, hL1]; omega) (by simpa [pr, buf1] using hS1)

theorem take_combine_prefix {buf' pre body : List (BitVec 8)} {base : Nat} (hPre : buf'.take base = pre) (hDrop : (buf'.drop base).take body.length = body) :
    buf'.take (base + body.length) = pre ++ body := by
  rw [← List.take_append_drop base (buf'.take (base + body.length)), List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), hPre, List.drop_take, Nat.add_sub_cancel_left, hDrop]

theorem writeSlice_exp_take {buf pre body : List (BitVec 8)} {base : Nat} {e : Int} {tail : List (BitVec 8)}
    (hBnd : base + (decide (e < 0)).toNat + tail.length ≤ buf.length)
    (hPre : buf.take (base + (decide (e < 0)).toNat) = pre ++ body ++ ascii!"e" ++ (if e < 0 then [asciic!"-"] else []))
    (hExp : expBytes e = (if e < 0 then [asciic!"-"] else []) ++ tail) :
    (writeSlice buf (base + (decide (e < 0)).toNat) tail).take (base + (decide (e < 0)).toNat + tail.length) = pre ++ (body ++ ascii!"e" ++ expBytes e) := by
  rw [take_write buf tail (base + (decide (e < 0)).toNat) hBnd, hPre, hExp]; simp [List.append_assoc]

theorem pow10k_div_lt {f v : Nat} (h : v < 10000 ^ (f + 2)) : v / 10000 < 10000 ^ (f + 1) := by rw [Nat.pow_succ, Nat.mul_comm] at h; omega
theorem bv32_ule_9 {v : Nat} (hv : v < 100) : (BitVec.truncate 32 (BitVec.ofNat 64 v)).ule 9#32 = true ↔ v < 10 := by rw [bv32_ule_ofNat (c := 9) (by omega) (by decide)]; omega
theorem bv32_ule_99 {v : Nat} (hv : v < 10000) : (BitVec.truncate 32 (BitVec.ofNat 64 v)).ule 99#32 = true ↔ v < 100 := by rw [bv32_ule_ofNat (c := 99) (by omega) (by decide)]; omega
theorem bv32_ult_10k {v : Nat} (hv : v < 10 ^ 9) : (BitVec.truncate 32 (BitVec.ofNat 64 v)).ult 10000#32 = true ↔ v < 10000 := bv32_ult_ofNat (c := 10000) (by omega) (by decide)
theorem bv32_ugt_1e8m1 {v : Nat} (hv : v < 10 ^ 9) : (99999999#32 : BitVec 32).ult (BitVec.truncate 32 (BitVec.ofNat 64 v)) = true ↔ 100000000 ≤ v := by rw [bv32_ult_c (c := 99999999) (by decide) (by omega)]; omega

end

end CaseStudies.Ryu.X86.Format32
