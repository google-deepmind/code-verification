/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow -- proof-setup: allow-public-import
import GeneratedLean.VDec.Field51Pow2kDecomp
import GeneratedLean.VDec.Field51Pow22501Decomp
import ProofLib.VDec.Extract.StateBridge
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge

/-!
# Verification of `FieldElement51::{pow2k, pow22501}` (`Field51Pow`)

Proves `0-sorry` `AbiCallOk` contracts for iterated field squaring and exponentiation by
$2^{250} - 1$ in `curve25519-dalek` (`LibsignalBinary`):
1. `FieldElement51::pow2k` (`fe51_pow2k_atom_ok`, `fe51_pow2k_sym_ok`), and
2. `FieldElement51::pow22501` (`fe51_pow22501_atom_ok`, `fe51_pow22501_sym_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Field51Pow

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac AbiCallOk ptsTo ptsToUninit ptsToU64 ptsToU128 emp sepExists
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (
  p25519 fpMul fpSq fpPow
)
open LibsignalBinary.Generated.Crypto (
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51Bytes length_fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51ToFp fe51ToFp_mod_p
  Fe51Tight Fe51Wide fe51MulSym fe51Pow2kSym pow22501CallOffsets
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51MulPow (
  iterFpSq fpPow_eq_pow_mod iterFpSq_fpPow fpMul_fpPow_add
  pair128 mul19_toNat pair128_adds_cinc_decide extr51_toNat and51_pair128
  mulCol0 mulCol1 mulCol2 mulCol3 mulCol4 mulCols_mod_p25519 radix51_carry_chain
  fe51Bytes_ptsToU128_eq sqCol_sum ptsTo_pair64_split
  fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec fe51_mul_atom_ok
)

/-! ## 1. `FieldElement51::pow2k` (`fe51_pow2k_atom_ok`) -/

private abbrev umh (x y : BitVec 64) : BitVec 64 :=
  ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64

private def sqCol (xd yd xp yp xq yq : BitVec 64) : BitVec 64 × BitVec 64 :=
  let pqlo := xp * yp + xq * yq
  let pqhi := Carbon.adcVal (umh xp yp) (umh xq yq) (Carbon.addPState (xp * yp) (xq * yq)).c
  let pqhi2 := ((pqhi ++ pqlo) >>> 63).truncate 64
  let pqlo2 := pqlo <<< 1
  (Carbon.adcVal pqhi2 (umh xd yd) (Carbon.addPState (xd * yd) pqlo2).c, xd * yd + pqlo2)

private def colStep (hi lo c : BitVec 64) : BitVec 64 × BitVec 64 :=
  let t := lo + c
  ((((if Arm64.ConditionHolds .CC (Carbon.addPState lo c) then hi else hi + 1#64) ++ t) >>> 51).truncate 64, t)

private def fe51SqStep (cur : Fe51) : Fe51 :=
  let l3_19 := cur.l3 * 19#64; let l4_19 := cur.l4 * 19#64
  let s0 := sqCol cur.l0 cur.l0 cur.l1 l4_19 cur.l2 l3_19
  let s1 := sqCol l3_19 cur.l3 cur.l0 cur.l1 cur.l2 l4_19
  let s2 := sqCol cur.l1 cur.l1 cur.l0 cur.l2 l3_19 cur.l4
  let s3 := sqCol l4_19 cur.l4 cur.l0 cur.l3 cur.l1 cur.l2
  let s4 := sqCol cur.l2 cur.l2 cur.l0 cur.l4 cur.l1 cur.l3
  let p1 := colStep s1.1 s1.2 (((s0.1 ++ s0.2) >>> 51).truncate 64)
  let p2 := colStep s2.1 s2.2 p1.1
  let p3 := colStep s3.1 s3.2 p2.1
  let p4 := colStep s4.1 s4.2 p3.1
  let w := (s0.2 &&& 0x7ffffffffffff#64) + p4.1 * 19#64
  ⟨w &&& 0x7ffffffffffff#64, (p1.2 &&& 0x7ffffffffffff#64) + (w >>> 51),
   p2.2 &&& 0x7ffffffffffff#64, p3.2 &&& 0x7ffffffffffff#64, p4.2 &&& 0x7ffffffffffff#64⟩

private def iterFe51Sq : Nat → Fe51 → Fe51
  | 0, cur => cur
  | k + 1, cur => iterFe51Sq k (fe51SqStep cur)

private theorem pair128_sqCol {xd yd xp yp xq yq : BitVec 64}
    (hpq : xp.toNat * yp.toNat + xq.toNat * yq.toNat < 2 ^ 127)
    (hb : xd.toNat * yd.toNat + 2 * (xp.toNat * yp.toNat + xq.toNat * yq.toNat) < 2 ^ 128) :
    pair128 (sqCol xd yd xp yp xq yq).1 (sqCol xd yd xp yp xq yq).2 =
      xd.toNat * yd.toNat + 2 * (xp.toNat * yp.toNat + xq.toNat * yq.toNat) := by
  have h := sqCol_sum hpq hb
  change pair128 (Arm64.AddWithCarry64 _ _ _).1 _ = _ at h
  simp only [Carbon.AddWithCarry64_eq] at h
  exact h

private theorem colStep_props {hi lo c : BitVec 64} {S C : Nat}
    (hS : pair128 hi lo = S) (hC : c.toNat = C) (hb : S + C < 2 ^ 115) :
    (colStep hi lo c).1.toNat = (S + C) / 2 ^ 51 ∧
    ((colStep hi lo c).2 &&& 0x7ffffffffffff#64).toNat = (S + C) % 2 ^ 51 := by
  have hp : pair128 (if Arm64.ConditionHolds .CC (Carbon.addPState lo c) then hi else hi + 1#64)
      (lo + c) = S + C := by
    rw [Field51MulPow.pair128_adds_cinc hi lo c (by rw [hS, hC]; exact Nat.lt_trans hb (by decide)), hS, hC]
  exact ⟨by dsimp only [colStep]; rw [extr51_toNat _ _ (by rw [hp]; exact hb), hp],
    by dsimp only [colStep]; rw [and51_pair128 (if Arm64.ConditionHolds .CC (Carbon.addPState lo c) then hi else hi + 1#64), hp]⟩

private theorem fe51SqStep_sound {cur : Fe51} (hwide : Fe51Wide cur) :
    Fe51Tight (fe51SqStep cur) ∧ fe51ToFp (fe51SqStep cur) = fpSq (fe51ToFp cur) := by
  rcases hwide with ⟨hc0, hc1, hc2, hc3, hc4⟩
  have hm3 := mul19_toNat hc3; have hm4 := mul19_toNat hc4
  have h108 : (2 ^ 108 : Nat) = 324518553658426726783156020576256 := by decide
  have h115 : (2 ^ 115 : Nat) = 41538374868278621028243970633760768 := by decide
  have h127 : (2 ^ 127 : Nat) = 170141183460469231731687303715884105728 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  have hml : ∀ {u v : Nat}, u < 2 ^ 54 → v < 2 ^ 54 → u * v < 2 ^ 108 := fun {_ _} hu hv => by
    simpa [← Nat.pow_add] using Nat.mul_lt_mul'' hu hv
  have hm19 : ∀ {u v : Nat}, u < 2 ^ 54 → v < 2 ^ 54 → u * (19 * v) < 19 * 2 ^ 108 :=
    fun {u _} hu hv => by have h := hml hu hv; rw [← Nat.mul_assoc, Nat.mul_comm u 19, Nat.mul_assoc]; omega
  have hm19c : ∀ x y : Nat, x * (19 * y) = y * (19 * x) := fun x y => by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm x 19, Nat.mul_comm y 19,
        Nat.mul_assoc 19, Nat.mul_comm x y, ← Nat.mul_assoc]
  have b00 := hml hc0 hc0; have b14 := hm19 hc1 hc4; have b23 := hm19 hc2 hc3
  have b33 := hm19 hc3 hc3; have b01 := hml hc0 hc1; have b24 := hm19 hc2 hc4
  have b11 := hml hc1 hc1; have b02 := hml hc0 hc2; have b34 := hm19 hc3 hc4
  have b44 := hm19 hc4 hc4; have b03 := hml hc0 hc3; have b12 := hml hc1 hc2
  have b22 := hml hc2 hc2; have b04 := hml hc0 hc4; have b13 := hml hc1 hc3
  have hS0 : mulCol0 cur cur < 77 * 2 ^ 108 := by
    unfold mulCol0; rw [hm19c cur.l4.toNat, hm19c cur.l3.toNat]; omega
  have hS1 : mulCol1 cur cur < 59 * 2 ^ 108 := by
    unfold mulCol1; rw [hm19c cur.l4.toNat, Nat.mul_comm cur.l1.toNat]; omega
  have hS2 : mulCol2 cur cur < 41 * 2 ^ 108 := by
    unfold mulCol2; rw [hm19c cur.l4.toNat, Nat.mul_comm cur.l2.toNat]; omega
  have hS3 : mulCol3 cur cur < 23 * 2 ^ 108 := by
    unfold mulCol3; rw [Nat.mul_comm cur.l3.toNat, Nat.mul_comm cur.l2.toNat]; omega
  have hS4 : mulCol4 cur cur < 5 * 2 ^ 108 := by
    unfold mulCol4; rw [Nat.mul_comm cur.l4.toNat, Nat.mul_comm cur.l3.toNat]; omega
  have hs0 : pair128 (sqCol cur.l0 cur.l0 cur.l1 (cur.l4 * 19#64) cur.l2 (cur.l3 * 19#64)).1
      (sqCol cur.l0 cur.l0 cur.l1 (cur.l4 * 19#64) cur.l2 (cur.l3 * 19#64)).2 = mulCol0 cur cur := by
    rw [pair128_sqCol (by rw [hm4, hm3]; omega) (by rw [hm4, hm3]; omega), hm4, hm3]
    unfold mulCol0; rw [hm19c cur.l4.toNat, hm19c cur.l3.toNat]; omega
  have hq0 : ((((sqCol cur.l0 cur.l0 cur.l1 (cur.l4 * 19#64) cur.l2 (cur.l3 * 19#64)).1 ++
      (sqCol cur.l0 cur.l0 cur.l1 (cur.l4 * 19#64) cur.l2 (cur.l3 * 19#64)).2) >>> 51).truncate 64).toNat =
      mulCol0 cur cur / 2 ^ 51 := by rw [extr51_toNat _ _ (by rw [hs0]; omega), hs0]
  have hr0 : ((sqCol cur.l0 cur.l0 cur.l1 (cur.l4 * 19#64) cur.l2 (cur.l3 * 19#64)).2 &&& 0x7ffffffffffff#64).toNat =
      mulCol0 cur cur % 2 ^ 51 := by rw [and51_pair128 (sqCol ..).1, hs0]
  have hs1 : pair128 (sqCol (cur.l3 * 19#64) cur.l3 cur.l0 cur.l1 cur.l2 (cur.l4 * 19#64)).1
      (sqCol (cur.l3 * 19#64) cur.l3 cur.l0 cur.l1 cur.l2 (cur.l4 * 19#64)).2 = mulCol1 cur cur := by
    rw [pair128_sqCol (by rw [hm4]; omega) (by rw [hm3, hm4, Nat.mul_comm (19 * _)]; omega), hm3, hm4]
    unfold mulCol1; rw [Nat.mul_comm (19 * _), hm19c cur.l4.toNat, Nat.mul_comm cur.l1.toNat]; omega
  have ⟨hq1, hr1⟩ := colStep_props hs1 hq0 (by omega)
  have hs2 : pair128 (sqCol cur.l1 cur.l1 cur.l0 cur.l2 (cur.l3 * 19#64) cur.l4).1
      (sqCol cur.l1 cur.l1 cur.l0 cur.l2 (cur.l3 * 19#64) cur.l4).2 = mulCol2 cur cur := by
    have h34 : (19 * cur.l3.toNat) * cur.l4.toNat = cur.l3.toNat * (19 * cur.l4.toNat) := by
      rw [Nat.mul_comm 19, Nat.mul_assoc]
    rw [pair128_sqCol (by rw [hm3, h34]; omega) (by rw [hm3, h34]; omega), hm3, h34]
    unfold mulCol2; rw [hm19c cur.l4.toNat, Nat.mul_comm cur.l2.toNat]; omega
  have ⟨hq2, hl2⟩ := colStep_props hs2 hq1 (by omega)
  have hs3 : pair128 (sqCol (cur.l4 * 19#64) cur.l4 cur.l0 cur.l3 cur.l1 cur.l2).1
      (sqCol (cur.l4 * 19#64) cur.l4 cur.l0 cur.l3 cur.l1 cur.l2).2 = mulCol3 cur cur := by
    rw [pair128_sqCol (by omega) (by rw [hm4, Nat.mul_comm (19 * _)]; omega), hm4]
    unfold mulCol3; rw [Nat.mul_comm (19 * _), Nat.mul_comm cur.l3.toNat, Nat.mul_comm cur.l2.toNat]; omega
  have ⟨hq3, hl3⟩ := colStep_props hs3 hq2 (by omega)
  have hs4 : pair128 (sqCol cur.l2 cur.l2 cur.l0 cur.l4 cur.l1 cur.l3).1
      (sqCol cur.l2 cur.l2 cur.l0 cur.l4 cur.l1 cur.l3).2 = mulCol4 cur cur := by
    rw [pair128_sqCol (by omega) (by omega)]
    unfold mulCol4; rw [Nat.mul_comm cur.l4.toNat, Nat.mul_comm cur.l3.toNat]; omega
  have ⟨hq4, hl4⟩ := colStep_props hs4 hq3 (by omega)
  have hcc := radix51_carry_chain (out := fe51SqStep cur) (by omega) (by omega) (by omega) (by omega) (by omega)
    hr0 hr1 hl2 hl3 hl4 hq4 rfl rfl
  exact ⟨hcc.1, by rw [hcc.2, mulCols_mod_p25519]; rfl⟩

private theorem iterFe51Sq_sound {k : Nat} (hk : 0 < k) {fe : Fe51} (hw : Fe51Wide fe) :
    Fe51Tight (iterFe51Sq k fe) ∧ fe51ToFp (iterFe51Sq k fe) = iterFpSq k (fe51ToFp fe) := by
  induction k generalizing fe with
  | zero => omega
  | succ m ih =>
    have h1 := fe51SqStep_sound hw
    cases m with
    | zero =>
      rw [iterFe51Sq.eq_2, iterFe51Sq.eq_1, iterFpSq.eq_2, iterFpSq.eq_1]
      refine ⟨h1.1, ?_⟩
      rw [h1.2]; unfold fpSq fpMul
      exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by unfold p25519; decide))).symm
    | succ m' =>
      have h2 := ih (Nat.succ_pos m') h1.1.toWide
      rw [iterFe51Sq.eq_2, iterFpSq.eq_2]
      exact ⟨h2.1, by rw [h2.2, h1.2]⟩

private theorem bv64_add_sub_cancel_left (a b : BitVec 64) : a + b - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem pow2k_blk2_eval (ro : List VDec.Extract.ReadRegion) (outPtr : BitVec 64) (fe : Fe51) :
    GeneratedLean.VDec.Field51Pow2kDecomp.field51Pow2kPureFuelBlk2 ro 1
      outPtr fe.l0 fe.l1 fe.l2 fe.l3 fe.l4 [VDec.Extract.RWRegion.uninit outPtr 40] =
      some [VDec.Extract.RWRegion.init outPtr (fe51Bytes fe)] := by
  simp [GeneratedLean.VDec.Field51Pow2kDecomp.field51Pow2kPureFuelBlk2,
    VDec.Extract.writeRWRegions, VDec.Extract.RWRegion.uninit, VDec.Extract.RWRegion.init,
    VDec.Extract.writeOptSlice, BitVec.sub_self, bv64_add_sub_cancel_left, fe51Bytes, Arm64.leBytes64]

private theorem pow2k_blk1_eval (ro : List VDec.Extract.ReadRegion) (outPtr : BitVec 64) :
    ∀ (rem : Nat) (cur : Fe51) (k64 : BitVec 64),
      rem + 1 < 2 ^ 32 → k64.truncate 32 = BitVec.ofNat 32 (rem + 1) →
      GeneratedLean.VDec.Field51Pow2kDecomp.field51Pow2kPureFuelBlk1 ro (rem + 2)
        cur.l3 19#64 cur.l4 cur.l0 cur.l2 cur.l1 k64 outPtr [VDec.Extract.RWRegion.uninit outPtr 40] =
        some [VDec.Extract.RWRegion.init outPtr (fe51Bytes (iterFe51Sq (rem + 1) cur))] := by
  intro rem; induction rem with
  | zero =>
    intro cur k64 _ hk
    rw [GeneratedLean.VDec.Field51Pow2kDecomp.field51Pow2kPureFuelBlk1.eq_2]
    have hne : Arm64.ConditionHolds .NE (Carbon.subPState (k64.truncate 32) 1#32) = false := by
      rw [hk]; rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact pow2k_blk2_eval ro outPtr (fe51SqStep cur)
  | succ m ih =>
    intro cur k64 hlt hk
    rw [GeneratedLean.VDec.Field51Pow2kDecomp.field51Pow2kPureFuelBlk1.eq_2]
    have hne : Arm64.ConditionHolds .NE (Carbon.subPState (k64.truncate 32) 1#32) = true := by
      rw [hk, Carbon.conditionHolds_NE_subPState, bne_iff_ne]
      intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by decide)] at ht
      omega
    simp only [hne, ↓reduceIte]
    have hk' : ((k64.truncate 32 - 1#32).zeroExtend 64).truncate 32 = BitVec.ofNat 32 (m + 1) := by
      rw [hk, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
          BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq,
          show m + 2 = (m + 1) + 1 from rfl, BitVec.ofNat_add, BitVec.add_sub_cancel]
    exact ih (fe51SqStep cur) _ (by omega) hk'

private theorem pow2k_eval (outPtr inPtr k64 : BitVec 64) (fe : Fe51) (k : Nat)
    (hk_pos : 0 < k) (hk_lt : k < 2 ^ 32) (hk32 : k64.truncate 32 = BitVec.ofNat 32 k)
    (hno : ∀ off w, 0 < w → off + w ≤ 40 → ¬ ((inPtr + BitVec.ofNat 64 off - outPtr).toNat + w ≤ 40)) :
    GeneratedLean.VDec.Field51Pow2kDecomp.field51Pow2kPureFuel
      [(inPtr, fe51Bytes fe)] (k + 2) outPtr inPtr k64 [VDec.Extract.RWRegion.uninit outPtr 40] =
      some [VDec.Extract.RWRegion.init outPtr (fe51Bytes (iterFe51Sq k fe))] := by
  have hlen : (fe51Bytes fe).length = 40 := by simp [fe51Bytes, Arm64.leBytes64]
  have hr0 : VDec.Extract.readStateMem16 [(inPtr, fe51Bytes fe)] [VDec.Extract.RWRegion.uninit outPtr 40] inPtr =
      some (Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1) := by
    have h0 := hno 0 16 (by decide) (by decide); simp only [BitVec.add_zero] at h0
    simp only [VDec.Extract.readStateMem16, VDec.Extract.readRWRegions16, VDec.Extract.RWRegion.uninit,
      List.length_replicate, h0, decide_false, Bool.false_eq_true, ↓reduceIte,
      VDec.Extract.readMemRegions16, hlen, BitVec.sub_self,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_add, show 16 ≤ 40 by decide, decide_true]
    simp [fe51Bytes, Carbon.Pure.readSlice, Arm64.leBytes64]
  have hr16 : VDec.Extract.readStateMem16 [(inPtr, fe51Bytes fe)] [VDec.Extract.RWRegion.uninit outPtr 40] (inPtr + 0x10#64) =
      some (Arm64.leBytes64 fe.l2 ++ Arm64.leBytes64 fe.l3) := by
    have h0 := hno 16 16 (by decide) (by decide)
    simp only [VDec.Extract.readStateMem16, VDec.Extract.readRWRegions16, VDec.Extract.RWRegion.uninit,
      List.length_replicate, h0, decide_false, Bool.false_eq_true, ↓reduceIte,
      VDec.Extract.readMemRegions16, hlen, bv64_add_sub_cancel_left,
      show (0x10#64 : BitVec 64).toNat = 16 from rfl, show 16 + 16 ≤ 40 by decide, decide_true]
    simp [fe51Bytes, Carbon.Pure.readSlice, Arm64.leBytes64]
  have hr32 : VDec.Extract.readStateMem [(inPtr, fe51Bytes fe)] [VDec.Extract.RWRegion.uninit outPtr 40] (inPtr + 0x20#64) .X64 =
      some (Arm64.leBytes64 fe.l4) := by
    have h0 := hno 32 8 (by decide) (by decide)
    simp only [VDec.Extract.readStateMem, VDec.Extract.readRWRegions, VDec.Extract.RWRegion.uninit,
      Arm64.MemWidth.bytes, List.length_replicate, h0, decide_false, Bool.false_eq_true, ↓reduceIte,
      VDec.Extract.readMemRegions, hlen, bv64_add_sub_cancel_left,
      show (0x20#64 : BitVec 64).toNat = 32 from rfl, show 32 + 8 ≤ 40 by decide, decide_true]
    simp [fe51Bytes, Carbon.Pure.readSlice, Arm64.leBytes64]
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
  rw [hk_eq] at hk_lt hk32 ⊢
  unfold GeneratedLean.VDec.Field51Pow2kDecomp.field51Pow2kPureFuel
  rw [GeneratedLean.VDec.Field51Pow2kDecomp.field51Pow2kPureFuelBlk0.eq_2]
  simp only [hr0, hr16, hr32, bind, Option.bind,
    show (0x13#32 : BitVec 32).zeroExtend 64 = 19#64 from rfl,
    show ∀ u v : BitVec 64, (Arm64.leBytes64 u ++ Arm64.leBytes64 v).take 8 = Arm64.leBytes64 u by
      intro u v; simp [Arm64.leBytes64],
    show ∀ u v : BitVec 64, (Arm64.leBytes64 u ++ Arm64.leBytes64 v).drop 8 = Arm64.leBytes64 v by
      intro u v; simp [Arm64.leBytes64],
    Carbon.Pure.word64OfBytesLE_leBytes64]
  exact pow2k_blk1_eval [(inPtr, fe51Bytes fe)] outPtr (k - 1) fe k64 hk_lt hk32

theorem fe51_pow2k_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom.id)
      (CodeAtomLoaded
        rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
        pl)
      (fe51Pow2kSpec outPtr inPtr dqIn fe k) := by
  by_cases hvalid : 0 < k ∧ k < 2 ^ 32 ∧ Fe51Wide fe
  · rcases hvalid with ⟨hk_pos, hk_lt, hwide⟩
    have hst := VDec.Extract.liftFnAtom_state_sret_void_sound
      (onExit := onExit) (pl := pl)
      rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
      GeneratedLean.VDec.Field51Pow2kDecomp.field51Pow2kMachCFG
      GeneratedLean.VDec.Field51Pow2kDecomp.field51Pow2kHints
      GeneratedLean.VDec.Field51Pow2kDecomp.field51Pow2kIR
      2
      (fun rb => rb.x8 = outPtr ∧ rb.x0 = inPtr ∧ rb.x1.truncate 32 = BitVec.ofNat 32 k ∧
        ∀ off w, 0 < w → off + w ≤ 40 → ¬ ((inPtr + BitVec.ofNat 64 off - outPtr).toNat + w ≤ 40))
      (fun _ => [(inPtr, dqIn, fe51Bytes fe)])
      (fun _ => [VDec.Extract.RWRegion.uninit outPtr 40])
      (fun _ => [VDec.Extract.RWRegion.init outPtr (fe51Bytes (iterFe51Sq k fe))])
      (fun _ => k + 2)
      Carbon.Entails.rfl
      GeneratedLean.VDec.Field51Pow2kDecomp.field51Pow2k_decompiled
      GeneratedLean.VDec.Field51Pow2kDecomp.field51Pow2k_all64
      rfl rfl rfl {}
      (fun rb ⟨hx8, hx0, hx1, hno⟩ => by
        rw [show VDec.Lift.readCallArgValsSret rb 2 = [.i64 rb.x8, .i64 rb.x0, .i64 rb.x1] from rfl,
            hx8, hx0]
        exact GeneratedLean.VDec.Field51Pow2kDecomp.field51Pow2kPureFuel_eq_some _ _ _ _ _ _ _
          (pow2k_eval outPtr inPtr rb.x1 fe k hk_pos hk_lt hx1 hno))
    refine VDec.Extract.abiCallOk_of_stateVoid_spec_conseq (by dsimp only [fe51Pow2kSpec]; decide) ?_ ?_ hst
    · intro rb; dsimp only [fe51Pow2kSpec]
      apply Carbon.pure_sepConj_elim_left; rintro ⟨hx8, hx0, hx1, _, _, _, _, _⟩
      have hlen : (fe51Bytes fe).length = 40 := by simp [fe51Bytes, Arm64.leBytes64]
      refine Carbon.Entails.trans (Carbon.sepConj_mono_left _ (VDec.Extract.ptsToUninit_to_rwBytesOwn outPtr 40)) ?_
      refine Carbon.Entails.trans (Carbon.sepAnd_intro
        (VDec.Extract.rwBytesOwn_ptsTo_noOverlap outPtr (List.replicate 40 none) inPtr dqIn (fe51Bytes fe))
        Carbon.Entails.rfl) ?_
      rw [Carbon.pers_and_eq_sepConj]; apply Carbon.pure_sepConj_elim_left; intro hno
      refine Carbon.pure_sepConj_intro_left ⟨hx8, hx0, hx1,
        fun off w hw hle => by simpa [hlen] using hno off w hw (by omega)⟩ ?_
      dsimp only [VDec.Extract.rwRegionsOwn, VDec.Extract.regionsOwn, VDec.Extract.RWRegion.uninit]
      sep_perm
    · intro _ _
      dsimp only [fe51Pow2kSpec, VDec.Extract.rwRegionsOwn, VDec.Extract.regionsOwn, VDec.Extract.RWRegion.init]
      have hpt := VDec.Extract.rwBytesOwn_to_ptsTo outPtr (fe51Bytes (iterFe51Sq k fe))
      have hex : ptsTo outPtr .full (fe51Bytes (iterFe51Sq k fe)) ⊢
          sepExists fun out : Fe51 =>
            ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)⌝ ∗
            ptsTo outPtr .full (fe51Bytes out) :=
        Carbon.Entails.trans (Carbon.pure_sepConj_intro_left (iterFe51Sq_sound hk_pos hwide) Carbon.Entails.rfl)
          (Carbon.sepExists_intro
            (fun out : Fe51 =>
              ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)⌝ ∗
              ptsTo outPtr .full (fe51Bytes out))
            (iterFe51Sq k fe))
      refine Carbon.Entails.trans (Carbon.sepConj_mono_left _ (Carbon.sepConj_mono_left _ (Carbon.Entails.trans hpt hex))) ?_
      sep_perm
  · apply AbiCallOk.of_exact_stack; intro rb _
    dsimp only [fe51Pow2kSpec]; sym_open_inv as ⟨_, _, _, hk1, hk2, hw, _, _⟩
    exact False.elim (hvalid ⟨hk1, hk2, hw⟩)

#derive_fn_specs sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2k"
  from fe51_pow2k_atom_ok as fe51_pow2k_sym_ok

/-! ## 2. `FieldElement51::pow22501` (`fe51_pow22501_atom_ok`) -/

private theorem fpPow_one_fe51 (fe : Fe51) : fe51ToFp fe = fpPow (fe51ToFp fe) 1 := by
  rw [fpPow_eq_pow_mod _ 1 (by decide), Nat.pow_one, fe51ToFp_mod_p]

private theorem ab_slot_bnd {base : BitVec 64} (hb : base.toNat + 760 ≤ 2 ^ 48)
    {off : Nat} (ho : off + 40 ≤ 760 := by decide) :
    (base + BitVec.ofNat 64 off).toNat + 40 ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem uninit760_split (p : BitVec 64) :
    ptsToUninit p 760 =
      (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 40 ∗ ptsToUninit (p + 80#64) 40 ∗
       ptsToUninit (p + 120#64) 40 ∗ ptsToUninit (p + 160#64) 40 ∗ ptsToUninit (p + 200#64) 40 ∗
       ptsToUninit (p + 240#64) 40 ∗ ptsToUninit (p + 280#64) 40 ∗ ptsToUninit (p + 320#64) 40 ∗
       ptsToUninit (p + 360#64) 40 ∗ ptsToUninit (p + 400#64) 40 ∗ ptsToUninit (p + 440#64) 40 ∗
       ptsToUninit (p + 480#64) 40 ∗ ptsToUninit (p + 520#64) 40 ∗ ptsToUninit (p + 560#64) 40 ∗
       ptsToUninit (p + 600#64) 40 ∗ ptsToUninit (p + 640#64) 40 ∗ ptsToUninit (p + 680#64) 40 ∗
       ptsToUninit (p + 720#64) 40) := by
  rw [show (760 : Nat) = 40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 +
    (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + 40))))))))))))))))) from rfl]
  iterate 18 (rw [Carbon.ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit80_split (p : BitVec 64) :
    ptsToUninit p 80 =
      (ptsToUninit p 40 ∗ ptsToUninit (p + 40#64) 16 ∗ ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 8) := by
  rw [show (80 : Nat) = 40 + (16 + (16 + 8)) from rfl]
  iterate 3 (rw [Carbon.ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem bupd_fe51_uninit (p : BitVec 64) (t : Fe51) :
    ptsTo p .full (fe51Bytes t) ⊢ |==> ptsToUninit p 40 := by
  have h := Carbon.ptsTo_uninit_of_full p (fe51Bytes t); rwa [length_fe51Bytes] at h

private theorem bupd_fe51_uninit_cons {p : BitVec 64} {t : Fe51} {P Q : SepProp}
    (hQ : P ⊢ |==> Q) : ptsTo p .full (fe51Bytes t) ∗ P ⊢ |==> (ptsToUninit p 40 ∗ Q) :=
  Carbon.Entails.trans (Carbon.sepConj_mono (bupd_fe51_uninit p t) hQ) (Carbon.bupd_sepConj _ _)

private def pow22501Callees (pl : LinkPlacement) : VDec.IR.CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl
    GeneratedLean.VDec.Field51Pow22501Decomp.field51Pow22501MachCFG.symSigs
    [fun s => ∃ outPtr inPtr dqIn fe k, s = VDec.Lift.abiCallSpecSret 2 0 (fe51Pow2kSpec outPtr inPtr dqIn fe k),
     fun s => ∃ outPtr ptrA ptrB dqA dqB a b, s = VDec.Lift.abiCallSpecSret 2 0 (fe51MulSpec outPtr ptrA ptrB dqA dqB a b)]

private theorem wpOps_loadPairQ_u128 {callees ab aIdx rest env P R addr dq v1 v2 k}
    (haddr : (VDec.IR.envGet env aIdx).as64 = addr)
    (hent : P ⊢ ptsToU128 addr dq v1 ∗ ptsToU128 (addr + 16#64) dq v2 ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest (.v128 v2 :: .v128 v1 :: env)
      (ptsToU128 addr dq v1 ∗ ptsToU128 (addr + 16#64) dq v2 ∗ R) k) :
    VDec.IR.wpOps callees ab (.loadPairQ aIdx :: rest) env P k := by
  refine VDec.IR.wpOps_step ⟨dq, Arm64.leBytes128 v1, Arm64.leBytes128 v2, R,
    Carbon.Pure.leBytes128_length v1, Carbon.Pure.leBytes128_length v2,
    by rw [haddr]; exact hent, ?_⟩
  rw [haddr, Carbon.Pure.word128OfBytesLE_leBytes128, Carbon.Pure.word128OfBytesLE_leBytes128]
  exact hnext

private theorem wpOps_reclaim_fe51 {callees ab ops env P R p t k}
    (hent : P ⊢ ptsTo p .full (fe51Bytes t) ∗ R)
    (hnext : VDec.IR.wpOps callees ab ops env (ptsToUninit p 40 ∗ R) k) :
    VDec.IR.wpOps callees ab ops env P k :=
  VDec.IR.wpOps_bupd (Carbon.Entails.trans hent
    (Carbon.Entails.trans (Carbon.sepConj_mono_left _ (bupd_fe51_uninit p t)) (Carbon.bupd_frame_r _ _))) hnext

private theorem wpOps_call_pow2k {pl ab argIdxs rest env P R dst src fe a k e kCont}
    (ha : Fe51Wide a) (hdst : dst.toNat + 40 ≤ 2 ^ 64) (hsrc : src.toNat + 40 ≤ 2 ^ 64)
    (he : fe51ToFp a = fpPow (fe51ToFp fe) e) (dq : Dfrac := .full)
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 dst, .i64 src, .i64 (BitVec.ofNat 64 k)] := by
      simp [VDec.IR.envGetList, VDec.IR.envGet, BitVec.zero_or, BitVec.add_zero])
    (hk_pos : 0 < k := by decide) (hk_lt : k < 2 ^ 32 := by decide)
    (hbnd : e * 2 ^ k < 2 ^ 256 := by decide)
    (hent : P ⊢ ptsToUninit dst 40 ∗ ptsTo src dq (fe51Bytes a) ∗ R)
    (hnext : ∀ t : Fe51, Fe51Tight t → fe51ToFp t = fpPow (fe51ToFp fe) (e * 2 ^ k) →
      VDec.IR.wpOps (pow22501Callees pl) ab rest env
        (ptsTo dst .full (fe51Bytes t) ∗ ptsTo src dq (fe51Bytes a) ∗ R) kCont) :
    VDec.IR.wpOps (pow22501Callees pl) ab (.call 0 argIdxs 0 :: rest) env P kCont := by
  refine VDec.IR.wpOps_call0 (spec := VDec.Lift.abiCallSpecSret 2 0 (fe51Pow2kSpec dst src dq a k)) (R := R)
    ⟨dst, src, dq, a, k, rfl⟩ ?_ ?_
  · rw [hargs]; ir_abi_simp; dsimp only [fe51Pow2kSpec]
    have htr : (BitVec.ofNat 64 k).truncate 32 = BitVec.ofNat 32 k := by apply BitVec.eq_of_toNat_eq; simp
    have hp : dst = dst ∧ src = src ∧ (BitVec.ofNat 64 k).truncate 32 = BitVec.ofNat 32 k ∧
        0 < k ∧ k < 2 ^ 32 ∧ Fe51Wide a ∧ dst.toNat + 40 ≤ 2 ^ 64 ∧ src.toNat + 40 ≤ 2 ^ 64 :=
      ⟨rfl, rfl, htr, hk_pos, hk_lt, ha, hdst, hsrc⟩
    exact Carbon.Entails.trans (Carbon.pure_sepConj_intro_left hp hent) (by sep_perm)
  · rw [hargs]; ir_abi_simp; dsimp only [fe51Pow2kSpec]
    refine VDec.IR.wpOps.conseq (by sep_perm) ?_
    rw [Carbon.sepExists_sepConj_left]; apply VDec.IR.wpOps_exists_left; intro t
    rw [Carbon.sepConj_assoc]; apply VDec.IR.wpOps_pure_left; rintro ⟨ht_t, ht_fp⟩
    have ht_pow : fe51ToFp t = fpPow (fe51ToFp fe) (e * 2 ^ k) := by rw [ht_fp, he, iterFpSq_fpPow hbnd]
    exact VDec.IR.wpOps.conseq (by sep_perm) (hnext t ht_t ht_pow)

private theorem wpOps_call_mul {pl ab argIdxs rest env P R dst pA pB fe a b e1 e2 kCont}
    (ha : Fe51Wide a) (hb : Fe51Wide b)
    (hdst : dst.toNat + 40 ≤ 2 ^ 64) (hpA : pA.toNat + 40 ≤ 2 ^ 64) (hpB : pB.toNat + 40 ≤ 2 ^ 64)
    (he1 : fe51ToFp a = fpPow (fe51ToFp fe) e1) (he2 : fe51ToFp b = fpPow (fe51ToFp fe) e2)
    (dqA : Dfrac := .full) (dqB : Dfrac := .full)
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 dst, .i64 pA, .i64 pB] := by
      simp [VDec.IR.envGetList, VDec.IR.envGet, BitVec.zero_or, BitVec.add_zero])
    (hbnd : e1 + e2 < 2 ^ 256 := by decide)
    (hent : P ⊢ ptsToUninit dst 40 ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b) ∗ R)
    (hnext : ∀ t : Fe51, Fe51Tight t → fe51ToFp t = fpPow (fe51ToFp fe) (e1 + e2) →
      VDec.IR.wpOps (pow22501Callees pl) ab rest env
        (ptsTo dst .full (fe51Bytes t) ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b) ∗ R) kCont) :
    VDec.IR.wpOps (pow22501Callees pl) ab (.call 1 argIdxs 0 :: rest) env P kCont := by
  refine VDec.IR.wpOps_call0 (spec := VDec.Lift.abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dqA dqB a b)) (R := R)
    ⟨dst, pA, pB, dqA, dqB, a, b, rfl⟩ ?_ ?_
  · rw [hargs]; ir_abi_simp; dsimp only [fe51MulSpec]
    have hp : dst = dst ∧ pA = pA ∧ pB = pB ∧ Fe51Wide a ∧ Fe51Wide b ∧
        dst.toNat + 40 ≤ 2 ^ 64 ∧ pA.toNat + 40 ≤ 2 ^ 64 ∧ pB.toNat + 40 ≤ 2 ^ 64 :=
      ⟨rfl, rfl, rfl, ha, hb, hdst, hpA, hpB⟩
    exact Carbon.Entails.trans (Carbon.pure_sepConj_intro_left hp hent) (by sep_perm)
  · rw [hargs]; ir_abi_simp; dsimp only [fe51MulSpec]
    refine VDec.IR.wpOps.conseq (by sep_perm) ?_
    rw [Carbon.sepExists_sepConj_left]; apply VDec.IR.wpOps_exists_left; intro t
    rw [Carbon.sepConj_assoc]; apply VDec.IR.wpOps_pure_left; rintro ⟨ht_t, ht_fp⟩
    have ht_pow : fe51ToFp t = fpPow (fe51ToFp fe) (e1 + e2) := by rw [ht_fp, he1, he2, fpMul_fpPow_add hbnd]
    exact VDec.IR.wpOps.conseq (by sep_perm) (hnext t ht_t ht_pow)

theorem fe51_pow22501_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51)
    (hven : ∀ off ∈ pow22501CallOffsets, pl.veneerAt
      rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id off = none)
    (hsym_mul : pl.symAddr fe51MulSym = pl.atomAddr
      rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom.id)
    (hsym_pow2k : pl.symAddr fe51Pow2kSym = pl.atomAddr
      rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom.id) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
      (CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
        CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
        CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl)
      (fe51Pow22501Spec outPtr inPtr dqIn fe) := by
  let ctx := CodeAtomLoaded rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom pl ∗
    CodeAtomLoaded rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom pl ∗
    CodeAtomLoaded rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom pl
  have hrel_offs : ∀ r ∈
      rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.relocs,
      r.offset ∈ pow22501CallOffsets := by decide
  have hcallees : VDec.Lift.CalleeAbiEnv onExit
      rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
      pl ctx 224
      GeneratedLean.VDec.Field51Pow22501Decomp.field51Pow22501MachCFG.symSigs
      (pow22501Callees pl)
      GeneratedLean.VDec.Field51Pow22501Decomp.field51Pow22501MachCFG.sretSyms :=
    VDec.Lift.calleeAbiEnv_2
      (VDec.Lift.calleeEntryOk_abi_sret rfl
        (fun r hr _ _ => hven r.offset (hrel_offs r hr))
        (fun _ ⟨o, i, dq, f, k, hs⟩ => ⟨_, hs, {}, by dsimp [fe51Pow2kSpec]; decide, by
          have hs' : pl.symAddr "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2k" = _ := hsym_pow2k
          rw [hs']; exact AbiCallOk.mono_ctx (by dsimp only [ctx]; sep_cancel) (fe51_pow2k_atom_ok onExit pl o i dq f k)⟩))
      (VDec.Lift.calleeEntryOk_abi_sret rfl
        (fun r hr _ _ => hven r.offset (hrel_offs r hr))
        (fun _ ⟨o, pA, pB, dqA, dqB, a, b, hs⟩ => ⟨_, hs, {}, by dsimp [fe51MulSpec]; decide, by
          have hs' : pl.symAddr "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" = _ := hsym_mul
          rw [hs']; exact AbiCallOk.mono_ctx (by dsimp only [ctx]; sep_cancel) (fe51_mul_atom_ok onExit pl o pA pB dqA dqB a b)⟩))
  refine VDec.Lift.liftFnAtom_abi_sound_withMaxCalleeStack
    rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
    GeneratedLean.VDec.Field51Pow22501Decomp.field51Pow22501MachCFG
    GeneratedLean.VDec.Field51Pow22501Decomp.field51Pow22501Hints
    GeneratedLean.VDec.Field51Pow22501Decomp.field51Pow22501IR
    (pow22501Callees pl) (fe51Pow22501Spec outPtr inPtr dqIn fe) 2 0 224 (by sep_cancel)
    GeneratedLean.VDec.Field51Pow22501Decomp.field51Pow22501_decompiled
    GeneratedLean.VDec.Field51Pow22501Decomp.field51Pow22501_all64 rfl rfl rfl rfl {} hcallees ?_
  apply VDec.Lift.irFnOk_abi2; intro ab a0 a1
  have halloc : VDec.IR.allocasUninit ab GeneratedLean.VDec.Field51Pow22501Decomp.field51Pow22501IR.allocas 0 =
      ptsToUninit (ab 0) 760 ∗ emp := rfl
  dsimp only [fe51Pow22501Spec]; rw [halloc, Carbon.sepConj_assoc]
  apply VDec.IR.IRReaches.pure_left; rintro ⟨rfl, rfl, hwide, hout_bnd, hin_bnd⟩
  refine VDec.IR.IRReaches.conseq (P' := ptsToUninit (ab 0) 760 ∗ ptsToUninit a0 80 ∗ ptsTo a1 dqIn (fe51Bytes fe))
    (by sep_perm) (VDec.IR.IRReaches.ptsToUninit_va_bound (len := 760) (by decide) fun hbnd_ab => ?_)
  have hbnd64 : (ab 0).toNat + 760 ≤ 2 ^ 64 := Nat.le_trans hbnd_ab (by decide)
  have b0 : (ab 0).toNat + 40 ≤ 2 ^ 64 := by omega
  have b40 := ab_slot_bnd hbnd_ab (off := 40); have b80 := ab_slot_bnd hbnd_ab (off := 80)
  have b120 := ab_slot_bnd hbnd_ab (off := 120); have b160 := ab_slot_bnd hbnd_ab (off := 160)
  have b200 := ab_slot_bnd hbnd_ab (off := 200); have b240 := ab_slot_bnd hbnd_ab (off := 240)
  have b280 := ab_slot_bnd hbnd_ab (off := 280); have b320 := ab_slot_bnd hbnd_ab (off := 320)
  have b360 := ab_slot_bnd hbnd_ab (off := 360); have b400 := ab_slot_bnd hbnd_ab (off := 400)
  have b440 := ab_slot_bnd hbnd_ab (off := 440); have b480 := ab_slot_bnd hbnd_ab (off := 480)
  have b520 := ab_slot_bnd hbnd_ab (off := 520); have b560 := ab_slot_bnd hbnd_ab (off := 560)
  have b600 := ab_slot_bnd hbnd_ab (off := 600); have b640 := ab_slot_bnd hbnd_ab (off := 640)
  have b680 := ab_slot_bnd hbnd_ab (off := 680); have b720 := ab_slot_bnd hbnd_ab (off := 720)
  have hout40 : a0.toNat + 40 ≤ 2 ^ 64 := by omega
  rw [uninit760_split (ab 0), uninit80_split a0]
  ir_enter
  apply wpOps_call_pow2k (fe := fe) (k := 1) (dq := dqIn) hwide b0 hin_bnd (fpPow_one_fe51 fe) (hent := by sep_frame; exact Carbon.Entails.rfl); intro t0 ht0 e0; ir_pure
  apply wpOps_call_pow2k (fe := fe) (k := 1) ht0.toWide b720 b0 e0 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t1 ht1 e1; ir_pure
  apply wpOps_call_pow2k (fe := fe) (k := 1) ht1.toWide b40 b720 e1 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t1s ht1s e1s; ir_pure
  apply wpOps_call_mul (fe := fe) (dqA := dqIn) hwide ht1s.toWide b80 hin_bnd b40 (fpPow_one_fe51 fe) e1s (hent := by sep_frame; exact Carbon.Entails.rfl); intro t2 ht2 e2; ir_pure
  apply wpOps_call_mul (fe := fe) ht0.toWide ht2.toWide b120 b0 b80 e0 e2 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t3 ht3 e3; ir_pure
  apply wpOps_call_pow2k (fe := fe) (k := 1) ht3.toWide b160 b120 e3 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t4 ht4 e4; ir_pure
  apply wpOps_call_mul (fe := fe) ht2.toWide ht4.toWide b200 b80 b160 e2 e4 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t5 ht5 e5; ir_pure
  apply wpOps_call_pow2k (fe := fe) (k := 5) ht5.toWide b240 b200 e5 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t6 ht6 e6; ir_pure
  apply wpOps_call_mul (fe := fe) ht6.toWide ht5.toWide b280 b240 b200 e6 e5 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t7 ht7 e7; ir_pure
  apply wpOps_call_pow2k (fe := fe) (k := 10) ht7.toWide b320 b280 e7 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t8 ht8 e8; ir_pure
  apply wpOps_call_mul (fe := fe) ht8.toWide ht7.toWide b360 b320 b280 e8 e7 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t9 ht9 e9; ir_pure
  apply wpOps_call_pow2k (fe := fe) (k := 20) ht9.toWide b400 b360 e9 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t10 ht10 e10; ir_pure
  apply wpOps_call_mul (fe := fe) ht10.toWide ht9.toWide b440 b400 b360 e10 e9 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t11 ht11 e11; ir_pure
  apply wpOps_call_pow2k (fe := fe) (k := 10) ht11.toWide b480 b440 e11 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t12 ht12 e12; ir_pure
  apply wpOps_call_mul (fe := fe) ht12.toWide ht7.toWide b520 b480 b280 e12 e7 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t13 ht13 e13; ir_pure
  apply wpOps_call_pow2k (fe := fe) (k := 50) ht13.toWide b560 b520 e13 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t14 ht14 e14; ir_pure
  apply wpOps_call_mul (fe := fe) ht14.toWide ht13.toWide b600 b560 b520 e14 e13 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t15 ht15 e15; ir_pure
  apply wpOps_call_pow2k (fe := fe) (k := 100) ht15.toWide b640 b600 e15 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t16 ht16 e16; ir_pure
  apply wpOps_call_mul (fe := fe) ht16.toWide ht15.toWide b680 b640 b600 e16 e15 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t17 ht17 e17; ir_pure
  apply wpOps_reclaim_fe51 (p := ab 0 + 720#64) (t := t1) (by sep_frame; exact Carbon.Entails.rfl)
  apply wpOps_call_pow2k (fe := fe) (k := 50) ht17.toWide b720 b680 e17 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t18 ht18 e18; ir_pure
  apply wpOps_call_mul (fe := fe) ht18.toWide ht13.toWide hout40 b720 b520 e18 e13 (hent := by sep_frame; exact Carbon.Entails.rfl); intro t19 ht19 e19; ir_pure
  conv => arg 5; rw [fe51Bytes_ptsToU128_eq (ab 0 + 120#64) .full t3]
  apply wpOps_loadPairQ_u128 (addr := ab 0 + 120#64) (dq := .full) (v1 := t3.l1 ++ t3.l0) (v2 := t3.l3 ++ t3.l2) rfl (by sep_frame; exact Carbon.Entails.rfl); ir_pure
  apply VDec.IR.wpOps_load64_at (addr := ab 0 + 120#64 + 32#64) (v := t3.l4) (by simp [VDec.IR.envGet, BitVec.add_assoc]) (by sep_frame; exact Carbon.Entails.rfl); ir_pure
  apply VDec.IR.wpOps_store64_uninit (hent := by simp [VDec.IR.envGet]; sep_frame; exact Carbon.Entails.rfl); ir_pure
  apply VDec.IR.wpOps_storeQ_uninit_at (addr := a0 + 40#64) (newV := t3.l1 ++ t3.l0)
    (by simp [VDec.IR.envGet]) rfl (by sep_frame; exact Carbon.Entails.rfl); ir_pure
  apply VDec.IR.wpOps_storeQ_uninit_at (addr := a0 + 56#64) (newV := t3.l3 ++ t3.l2)
    (by simp [VDec.IR.envGet]) rfl (by sep_frame; exact Carbon.Entails.rfl)
  apply VDec.IR.wpOps_bupd (Q := ptsToUninit (ab 0) 760 ∗ ptsTo a0 .full (fe51Bytes t19) ∗
    ptsTo (a0 + 40#64) .full (fe51Bytes t3) ∗ ptsTo a1 dqIn (fe51Bytes fe))
  · have hdst3 : ptsTo (a0 + 40#64) .full (fe51Bytes t3) =
        (ptsTo (a0 + 40#64) .full (Arm64.leBytes128 (t3.l1 ++ t3.l0)) ∗
         ptsTo (a0 + 56#64) .full (Arm64.leBytes128 (t3.l3 ++ t3.l2)) ∗
         ptsToU64 (a0 + 72#64) .full t3.l4) := by
      rw [fe51Bytes_ptsToU128_eq (a0 + 40#64) .full t3]
      simp only [ptsToU128, BitVec.add_assoc, BitVec.reduceAdd]
    have hsrc3 : ptsTo (ab 0 + 120#64) .full (fe51Bytes t3) =
        (ptsToU128 (ab 0 + 120#64) .full (t3.l1 ++ t3.l0) ∗
         ptsToU128 (ab 0 + 120#64 + 16#64) .full (t3.l3 ++ t3.l2) ∗
         ptsToU64 (ab 0 + 120#64 + 32#64) .full t3.l4) :=
      fe51Bytes_ptsToU128_eq (ab 0 + 120#64) .full t3
    have hbupd760 :
        (ptsTo (ab 0) .full (fe51Bytes t0) ∗ ptsTo (ab 0 + 40#64) .full (fe51Bytes t1s) ∗
         ptsTo (ab 0 + 80#64) .full (fe51Bytes t2) ∗ ptsTo (ab 0 + 120#64) .full (fe51Bytes t3) ∗
         ptsTo (ab 0 + 160#64) .full (fe51Bytes t4) ∗ ptsTo (ab 0 + 200#64) .full (fe51Bytes t5) ∗
         ptsTo (ab 0 + 240#64) .full (fe51Bytes t6) ∗ ptsTo (ab 0 + 280#64) .full (fe51Bytes t7) ∗
         ptsTo (ab 0 + 320#64) .full (fe51Bytes t8) ∗ ptsTo (ab 0 + 360#64) .full (fe51Bytes t9) ∗
         ptsTo (ab 0 + 400#64) .full (fe51Bytes t10) ∗ ptsTo (ab 0 + 440#64) .full (fe51Bytes t11) ∗
         ptsTo (ab 0 + 480#64) .full (fe51Bytes t12) ∗ ptsTo (ab 0 + 520#64) .full (fe51Bytes t13) ∗
         ptsTo (ab 0 + 560#64) .full (fe51Bytes t14) ∗ ptsTo (ab 0 + 600#64) .full (fe51Bytes t15) ∗
         ptsTo (ab 0 + 640#64) .full (fe51Bytes t16) ∗ ptsTo (ab 0 + 680#64) .full (fe51Bytes t17) ∗
         ptsTo (ab 0 + 720#64) .full (fe51Bytes t18)) ⊢ |==> ptsToUninit (ab 0) 760 := by
      rw [uninit760_split (ab 0)]
      iterate 18 (apply bupd_fe51_uninit_cons)
      exact bupd_fe51_uninit (ab 0 + 720#64) t18
    refine Carbon.Entails.trans ?_ (Carbon.Entails.trans (Carbon.sepConj_mono_left _ hbupd760) (Carbon.bupd_frame_r _ _))
    rw [hdst3, hsrc3]; sep_perm
  · apply VDec.IR.wpOps_nil_ret_intro; dsimp only [VDec.IR.envGetList]; ir_abi_simp
    have hp : Fe51Tight t19 ∧ Fe51Tight t3 ∧ fe51ToFp t19 = fpPow (fe51ToFp fe) (2 ^ 250 - 1) ∧
        fe51ToFp t3 = fpPow (fe51ToFp fe) 11 := ⟨ht19, ht3, e19, e3⟩
    have hex : ptsTo a0 .full (fe51Bytes t19) ∗ ptsTo (a0 + 40#64) .full (fe51Bytes t3) ⊢
        sepExists fun y19 : Fe51 => sepExists fun y3 : Fe51 =>
          ⌜Fe51Tight y19 ∧ Fe51Tight y3 ∧ fe51ToFp y19 = fpPow (fe51ToFp fe) (2 ^ 250 - 1) ∧
            fe51ToFp y3 = fpPow (fe51ToFp fe) 11⌝ ∗
          ptsTo a0 .full (fe51Bytes y19) ∗ ptsTo (a0 + 40#64) .full (fe51Bytes y3) :=
      Carbon.Entails.trans
        (Carbon.Entails.trans (Carbon.pure_sepConj_intro_left hp Carbon.Entails.rfl)
          (Carbon.sepExists_intro (fun y3 =>
            ⌜Fe51Tight t19 ∧ Fe51Tight y3 ∧ fe51ToFp t19 = fpPow (fe51ToFp fe) (2 ^ 250 - 1) ∧
              fe51ToFp y3 = fpPow (fe51ToFp fe) 11⌝ ∗
            ptsTo a0 .full (fe51Bytes t19) ∗ ptsTo (a0 + 40#64) .full (fe51Bytes y3)) t3))
        (Carbon.sepExists_intro (fun y19 => sepExists fun y3 =>
          ⌜Fe51Tight y19 ∧ Fe51Tight y3 ∧ fe51ToFp y19 = fpPow (fe51ToFp fe) (2 ^ 250 - 1) ∧
            fe51ToFp y3 = fpPow (fe51ToFp fe) 11⌝ ∗
          ptsTo a0 .full (fe51Bytes y19) ∗ ptsTo (a0 + 40#64) .full (fe51Bytes y3)) t19)
    rw [← uninit760_split (ab 0)]
    refine Carbon.Entails.trans (by sep_perm) (Carbon.Entails.trans (Carbon.sepConj_mono_left _ hex) (by sep_perm))

#derive_fn_specs sym "_RNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501"
  from fe51_pow22501_atom_ok as fe51_pow22501_sym_ok

end LibsignalBinary.Proofs.Crypto.Curve25519.Field51Pow
