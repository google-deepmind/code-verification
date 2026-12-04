/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
public import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarUnpack

/-!
# Stage 1 (`0x01c -> 0x2f8`) of `Scalar::reduce` (`ScalarReduceStage1`)

Proves Stage-1 chunks `0a, 0b, 1a, 1b` (`S1..S16`) of
`curve25519_dalek::scalar::Scalar::reduce` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduceStage1

open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Dfrac MachineRegs Reaches ReachesAt regsOwn ptsTo ptsToUninit ptsToU64 sepExists)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 Scalar52Limbs52 Scalar52Bounded pair128 bv64_and_mask52_toNat
  pair128_mul_umulh pair128_adds_adc pair128_adds_cinc extr52_toNat_of_lt montgomery_limb_zero_mod52)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (
  limbsFromBytes32 limbsFromBytes32_bounded lsl52_sub_eq_mul_mask52 lsl44_sub_eq_mul_mask44)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarUnpack (
  zext128_ofNatLT zext128_ofFin w_14def9_from_def9
  zext128_R0 zext128_R1 zext128_R2 zext128_R3 zext128_R4 zext128_L0 zext128_L1 zext128_L2
  hwUnpack_l0 hwUnpack_l1 hwUnpack_l2 hwUnpack_l3 hwUnpack_l4)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom)

theorem evalAddSub_w64_add_some (x y : BitVec 64) (c : Bool) :
    Arm64.evalAddSub Arm64.RegWidth.W64 Arm64.AddSubOp.ADD x y (some c) = ((Arm64.AddWithCarry64 x y c).1, none) := id rfl
private theorem cinc_step2 {hi lo1 c hi' : BitVec 64} {A B : Nat}
    (h1 : pair128 hi lo1 = A) (hc : c.toNat = B) (hb_ovf : A + B < 2 ^ 128)
    (hs : (if decide (lo1.toNat + c.toNat < 2 ^ 64) = true then hi else hi + 1#64) = hi') :
    pair128 hi' (lo1 + c) = A + B := by
  rw [← hs, ← Carbon.conditionHolds_CC_addPState, pair128_adds_cinc hi lo1 c (by rw [h1, hc]; exact hb_ovf), h1, hc]
theorem w_def9_norm : BitVec.zeroExtend 64 (BitVec.truncate 32 57081#64) = 57081#64 := by decide
theorem w_14def9_norm : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 57081#64) &&&
    18446744069414649855#64 ||| 1310720#64)) = 0x14def9#64 := by decide
theorem pair128_mul_const (x c64 : BitVec 64) (c128 : BitVec 128) (cNat : Nat)
    (h128 : c64.zeroExtend 128 = c128 := by decide) (hNat : c64.toNat = cNat := by decide) :
    pair128 (((x.zeroExtend 128 * c128) >>> 64).truncate 64) (x * c64) = x.toNat * cNat := by
  rw [← h128, ← hNat]; exact pair128_mul_umulh x c64
theorem adc_step {hi lo hi1 lo1 hi2 lo2 : BitVec 64} {A B : Nat}
    (h1 : pair128 hi1 lo1 = A) (h2 : pair128 hi2 lo2 = B) (hb : A + B < 2 ^ 128)
    (hs : (Arm64.AddWithCarry64 hi1 hi2 (Carbon.addPState lo1 lo2).c).1 = hi)
    (hl : lo1 + lo2 = lo := by rfl) : pair128 hi lo = A + B := by
  rw [← hs, ← hl, pair128_adds_adc _ _ _ _ (by rw [h1, h2]; exact hb), h1, h2]
theorem apply_chunk {onExit : ProcessOutcome → Prop} {pc midPc : BitVec 64}
    {P Q F Cur : SepProp} {post : BitVec 64 → SepProp} (hchunk : ReachesAt onExit pc midPc P Q)
    (hsplit : Cur ⊢ P ∗ F) (hcont : Reaches onExit midPc (Q ∗ F) post) : Reaches onExit pc Cur post :=
  ReachesAt.to_reaches (ReachesAt.conseq hsplit Carbon.Entails.rfl (ReachesAt.frame F hchunk)) hcont
theorem close_chunk {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {R : MachineRegs → SepProp} (hR : (ctx ∗ regsOwn rb ∗ rest) ⊢ R rb) :
    ReachesAt onExit pc pc (ctx ∗ regsOwn rb ∗ rest) (sepExists R) :=
  Reaches.mono_post
    (fun _ => Carbon.sepConj_mono_right _ (Carbon.Entails.trans hR (Carbon.sepExists_intro R rb)))
    (Reaches.refl onExit pc (ctx ∗ regsOwn rb ∗ rest))
theorem ex_intro {α : Type} {P : SepProp} {Φ : α → SepProp} (x : α) (h : P ⊢ Φ x) :
    P ⊢ sepExists Φ := Carbon.Entails.trans h (Carbon.sepExists_intro Φ x)
theorem ptsTo_pair64_split (p : BitVec 64) (dq : Dfrac) (x y : BitVec 64) :
    ptsTo p dq (Arm64.leBytes64 x ++ Arm64.leBytes64 y) = (ptsToU64 p dq x ∗ ptsToU64 (p + 8#64) dq y) := by
  rw [Carbon.ptsTo_append (by simp [Arm64.leBytes64]), show (Arm64.leBytes64 x).length = 8 by simp [Arm64.leBytes64]]; rfl
private theorem word32_4 (a b c d : BitVec 8) : Arm64.word32OfBytesLE [a, b, c, d] 0 = d ++ c ++ b ++ a := rfl
private theorem word32_8_0 (a b c d e f g h : BitVec 8) : Arm64.word32OfBytesLE [a, b, c, d, e, f, g, h] 0 = d ++ c ++ b ++ a := rfl
private theorem word32_8_4 (a b c d e f g h : BitVec 8) : Arm64.word32OfBytesLE [a, b, c, d, e, f, g, h] 4 = h ++ g ++ f ++ e := rfl
private theorem word16_2 (a b : BitVec 8) : Arm64.word16OfBytesLE [a, b] 0 = b ++ a := rfl
theorem mont_div52_exact {hi0 lo0 hiS loS : BitVec 64}
    (heq : pair128 hiS loS =
      (((lo0 * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed) + pair128 hi0 lo0) :
    (pair128 hiS loS / 2 ^ 52) * 2 ^ 52 =
      pair128 hi0 lo0 + (((lo0 * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed) := by
  have hz := montgomery_limb_zero_mod52 hi0 lo0; have hcomm : pair128 hiS loS = pair128 hi0 lo0 +
      (((lo0 * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed) := by omega
  have hdvd := Nat.div_add_mod (pair128 hiS loS) (2 ^ 52)
  rw [hcomm] at hdvd ⊢; rw [hz, Nat.add_zero, Nat.mul_comm] at hdvd; exact hdvd
theorem mask52_lt (w : BitVec 64) : (w &&& 0x000f_ffff_ffff_ffff#64).toNat < 2 ^ 52 := by
  rw [bv64_and_mask52_toNat]; exact Nat.mod_lt _ (by decide)

theorem bv64_ofFin_eq_ofNat (n : Nat) (h : n < 2 ^ 64) :
    (BitVec.ofFin ⟨n, h⟩ : BitVec 64) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofFin, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
theorem bv128_ofFin_eq_ofNat (n : Nat) (h : n < 2 ^ 128) :
    (BitVec.ofFin ⟨n, h⟩ : BitVec 128) = BitVec.ofNat 128 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofFin, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

class LimbLt52 (x : Nat) : Prop where lt : x < 2 ^ 52
class ConstLe52 (c : Nat) : Prop where le : c ≤ 2 ^ 52
class SumLt104 (e : Nat) (k : outParam Nat) : Prop where lt : e < k * 2 ^ 104

instance limbLt52_mask (w : BitVec 64) : LimbLt52 (w &&& 0x000f_ffff_ffff_ffff#64).toNat := ⟨mask52_lt w⟩
instance : ConstLe52 0xf48bd6721e6ed := ⟨by decide⟩
instance : ConstLe52 0x3bab5ac67e45a := ⟨by decide⟩
instance : ConstLe52 0xfffffeb35e51b := ⟨by decide⟩
instance : ConstLe52 0xfffffffffffff := ⟨by decide⟩
instance : ConstLe52 0xfffffffffff := ⟨by decide⟩
instance : ConstLe52 0x2631a5cf5d3ed := ⟨by decide⟩
instance : ConstLe52 0xdea2f79cd6581 := ⟨by decide⟩
instance : ConstLe52 0x14def9 := ⟨by decide⟩
instance : ConstLe52 0x100000000000 := ⟨by decide⟩

instance (priority := 100) sumLt104_add {a b ka kb : Nat}
    [ha : SumLt104 a ka] [hb : SumLt104 b kb] : SumLt104 (a + b) (ka + kb) where
  lt := by rw [Nat.add_mul]; exact Nat.add_lt_add ha.lt hb.lt
instance (priority := 90) sumLt104_mul {x c : Nat}
    [hx : LimbLt52 x] [hc : ConstLe52 c] : SumLt104 (x * c) 1 where
  lt := by
    have h1 : x * c ≤ (2 ^ 52 - 1) * c := Nat.mul_le_mul_right c (Nat.le_sub_one_of_lt hx.lt)
    have h2 : (2 ^ 52 - 1) * c ≤ (2 ^ 52 - 1) * 2 ^ 52 := Nat.mul_le_mul_left _ hc.le
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (by decide)

theorem scalar52_limbs_lt52 {a : Scalar52} (ha : Scalar52Limbs52 a) :
    LimbLt52 a.l0.toNat ∧ LimbLt52 a.l1.toNat ∧ LimbLt52 a.l2.toNat ∧
    LimbLt52 a.l3.toNat ∧ LimbLt52 a.l4.toNat :=
  ⟨⟨ha.1⟩, ⟨ha.2.1⟩, ⟨ha.2.2.1⟩, ⟨ha.2.2.2.1⟩, ⟨ha.2.2.2.2⟩⟩
theorem sumLt104_of_lt {q B : Nat} (hq : q < B) (hB : B ≤ 1 * 2 ^ 104 := by decide) :
    SumLt104 q 1 := ⟨Nat.lt_of_lt_of_le hq hB⟩
theorem ub_lt {e k : Nat} (U : Nat) [h : SumLt104 e k] (hk : k * 2 ^ 104 ≤ U := by decide) : e < U :=
  Nat.lt_of_lt_of_le h.lt hk
theorem adc_step104 {hi lo hi1 lo1 hi2 lo2 : BitVec 64} {A B k : Nat}
    (h1 : pair128 hi1 lo1 = A) (h2 : pair128 hi2 lo2 = B) [h : SumLt104 (A + B) k]
    (hs : (Arm64.AddWithCarry64 hi1 hi2 (Carbon.addPState lo1 lo2).c).1 = hi)
    (hk : k * 2 ^ 104 ≤ 2 ^ 128 := by decide)
    (hl : lo1 + lo2 = lo := by rfl) : pair128 hi lo = A + B :=
  adc_step h1 h2 (Nat.lt_of_lt_of_le h.lt hk) hs hl
theorem carry_lt_of_eq {q rhs k bnd : Nat} (heq : q * 2 ^ 52 = rhs)
    [hrhs : SumLt104 rhs k] (hk : k * 2 ^ 104 ≤ bnd * 2 ^ 52 := by decide) : q < bnd := by
  have hlt : rhs < bnd * 2 ^ 52 := Nat.lt_of_lt_of_le hrhs.lt hk
  rw [← heq] at hlt; exact Nat.lt_of_mul_lt_mul_right hlt
theorem carry_lt_of_add_eq {rem q rhs k bnd : Nat} (heq : rem + q * 2 ^ 52 = rhs)
    [hrhs : SumLt104 rhs k] (hk : k * 2 ^ 104 ≤ bnd * 2 ^ 52 := by decide) : q < bnd := by
  have hlt : rhs < bnd * 2 ^ 52 := Nat.lt_of_lt_of_le hrhs.lt hk
  rw [← heq] at hlt
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt)

/-! ## Stage-1 Chunks of `Scalar::reduce` (`0x01c -> 0x2f8`) -/

set_option maxHeartbeats 400000 in
private theorem reduce_chunk1b2_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (a : Scalar52) (ha : Scalar52Bounded a)
    (_hsp : sp.toNat % 16 = 0) (_hsp_bound : 176 ≤ sp.toNat)
    {q0 : Nat} {c0_lo s1_hi s1_lo s2_hi s2_lo : BitVec 64}
    (hr_sp : rb.sp = sp - 176#64) (hr_x29 : rb.x29 = sp - 176#64 + 80#64)
    (hr0 : rb.x0 = a.l2) (hr3 : rb.x3 = 0xfffffeb35e51b#64)
    (hr4 : rb.x4 = ((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64)
    (hr7 : rb.x7 = s1_hi)
    (hr8 : rb.x8 = (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64)
    (hr9 : rb.x9 = c0_lo)
    (hr16 : rb.x16 = ((((((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).zeroExtend 128 * 0xdea2f79cd6581#128) >>> 64).truncate 64))
    (hr19 : rb.x19 = 0xdea2f79cd6581#64) (hr20 : rb.x20 = 0x2631a5cf5d3ed#64)
    (hr22 : rb.x22 = s1_lo) (hr23 : rb.x23 = 0x6721e6ed#64)
    (hr26 : rb.x26 = 0x12547e1b#64) (hr27 : rb.x27 = s2_hi)
    (hq0_lt : q0 < 2 ^ 54) (hc0_nat : c0_lo.toNat = q0)
    (eq1 : pair128 s1_hi s1_lo = a.l1.toNat * 0xf48bd6721e6ed + a.l0.toNat * 0x3bab5ac67e45a)
    (eq2 : pair128 s2_hi s2_lo = a.l1.toNat * 0x3bab5ac67e45a + a.l0.toNat * 0xfffffeb35e51b) :
    ReachesAt onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x294#64)
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x2f8#64)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb ∗ ptsToU64 (sp - 176#64) .full s2_lo)
      (sepExists fun rb' => sepExists fun q1 : Nat =>
        ⌜rb'.sp = sp - 176#64 ∧ rb'.x29 = sp - 176#64 + 80#64 ∧ rb'.simd = rb.simd ∧
          rb'.x0 = a.l2 ∧ rb'.x3 = 0xfffffeb35e51b#64 ∧ rb'.x4 = a.l2 * 0xf48bd6721e6ed#64 ∧
          rb'.x5 = rb'.x16 &&& 0x000f_ffff_ffff_ffff#64 ∧ rb'.x6 = rb.x6 ∧
          rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧
          rb'.x13 = (((a.l2.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64) ∧
          rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧ rb'.x17 = a.l2 * 0xfffffeb35e51b#64 ∧
          rb'.x18 = rb.x18 ∧ rb'.x19 = 0xdea2f79cd6581#64 ∧ rb'.x20 = 0x2631a5cf5d3ed#64 ∧
          rb'.x22 = 0x14def9#64 ∧ rb'.x23 = 0xf48bd6721e6ed#64 ∧ rb'.x24 = rb.x24 ∧
          rb'.x25 = rb.x25 ∧ rb'.x26 = 0x51da312547e1b#64 ∧
          rb'.x28 = (rb'.x16 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 ∧
          rb'.x30 = rb.x30 ∧
          q1 < 2 ^ 55 ∧
          pair128 rb'.x1 rb'.x21 / 2 ^ 52 = q1 ∧
          pair128 rb'.x10 rb'.x2 = a.l1.toNat * 0x3bab5ac67e45a + a.l0.toNat * 0xfffffeb35e51b +
            (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 ∧
          q1 * 2 ^ 52 = a.l1.toNat * 0xf48bd6721e6ed + a.l0.toNat * 0x3bab5ac67e45a +
            (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q0 +
            (rb'.x16 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed⌝ ∗
        CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb' ∗ ptsToU64 (sp - 176#64) .full s2_lo) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27, rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *; subst rsp rx29 rx0 rx3 rx4 rx7 rx8 rx9 rx16 rx19 rx20 rx22 rx23 rx26 rx27
  sym_block to 0x2b8; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, w_14def9_norm, w_14def9_from_def9, w_def9_norm, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs13_hi : (Arm64.AddWithCarry64 _ _ _).fst = s13_hi
  sym_block to 0x2c4; (conv in (regsOwn _) => simp only [bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs14_hi : (if (_ : Bool) = true then s13_hi else s13_hi + 1#64) = s14_hi
  generalize hw1 : (s1_lo + (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c0_lo) * 0x51da312547e1b#64 = w1
  sym_block to 0x2ec; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_L2, zext128_L0, zext128_R0, zext128_ofNatLT, zext128_ofFin]); generalize hs15_hi : (Arm64.AddWithCarry64 _ _ _).fst = s15_hi
  sym_block to 0x2f8; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs16_hi : (Arm64.AddWithCarry64 _ _ _).fst = s16_hi
  rcases scalar52_limbs_lt52 ha.toLimbs52 with ⟨_, _, _, _, _⟩
  have _ := sumLt104_of_lt hq0_lt
  have hm_n0_L1 := pair128_mul_const (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64) 0xdea2f79cd6581#64 0xdea2f79cd6581#128 0xdea2f79cd6581 zext128_L1 (by decide)
  have hm_n0_L2 := pair128_mul_const (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64) 0x14def9#64 0x14def9#128 0x14def9 zext128_L2 (by decide)
  have hm_n1_L0 := pair128_mul_const (w1 &&& 0x000f_ffff_ffff_ffff#64) 0x2631a5cf5d3ed#64 0x2631a5cf5d3ed#128 0x2631a5cf5d3ed zext128_L0 (by decide)
  have eq13 := adc_step104 eq1 hm_n0_L1 hs13_hi
  have eq14 := cinc_step2 eq13 hc0_nat (ub_lt _) hs14_hi
  let s14_lo := s1_lo + (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c0_lo
  have eq15 := adc_step104 hm_n1_L0 eq14 hs15_hi
  have eq16 := adc_step104 eq2 hm_n0_L2 hs16_hi
  generalize hq1 : pair128 s15_hi ((w1 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s14_lo) / 2 ^ 52 = q1
  have he1 : q1 * 2 ^ 52 = a.l1.toNat * 0xf48bd6721e6ed + a.l0.toNat * 0x3bab5ac67e45a +
      (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q0 +
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed := by
    rw [← hq1]
    have eq15_raw : pair128 s15_hi (((s14_lo * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s14_lo) =
        (((s14_lo * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed) + pair128 s14_hi s14_lo := by
      rw [hw1, eq15, ← eq14]
    have hd := mont_div52_exact eq15_raw; rw [hw1, eq14] at hd; exact hd
  have hq1_lt : q1 < 2 ^ 55 := carry_lt_of_eq he1
  subst hw1
  refine close_chunk ?_
  refine ex_intro q1 ?_
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hq1_lt, hq1, eq16, he1⟩

set_option maxHeartbeats 400000 in
private theorem reduce_chunk0a_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp outPtr inPtr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (_hsp : sp.toNat % 16 = 0) (_hsp_bound : 176 ≤ sp.toNat)
    (_hin_bnd : inPtr.toNat + 32 ≤ 2 ^ 64)
    (hr_sp : rb.sp = sp - 176#64) (hr0 : rb.x0 = outPtr) (hr1 : rb.x1 = inPtr) :
    let a := limbsFromBytes32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                              b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    let raw0 := (b3 ++ b2 ++ b1 ++ b0).zeroExtend 64
    let raw4 := (b29 ++ b28 ++ b27 ++ b26).zeroExtend 64
    ReachesAt onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x01c#64)
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x0e8#64)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb ∗
        ptsToUninit (sp - 176#64 + 8#64) 16 ∗ ptsToUninit (sp - 176#64 + 24#64) 8 ∗
        ptsToUninit (sp - 176#64 + 32#64) 16 ∗ ptsToUninit (sp - 176#64 + 48#64) 16 ∗
        ptsToUninit (sp - 176#64 + 64#64) 16 ∗
        ptsTo inPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
      (sepExists fun rbM =>
        ⌜rbM.sp = sp - 176#64 ∧ rbM.x29 = sp - 176#64 + 80#64 ∧ rbM.simd = rb.simd ∧
          rbM.x1 = inPtr ∧ rbM.x2 = a.l1 ∧ rbM.x3 = 0xfffffeb35e51b#64 ∧ rbM.x6 = raw0 ∧
          rbM.x8 = b13.zeroExtend 64 <<< 40 ∧ rbM.x12 = 0xf48bd6721e6ed#64 ∧
          rbM.x13 = 0x3bab5ac67e45a#64 ∧ rbM.x17 = raw4 ∧ rbM.x18 = a.l0 ∧
          rbM.x19 = 0xfffffffffffff#64 ∧ rbM.x21 = a.l1 * 0xfffffeb35e51b#64 ∧
          rbM.x24 = a.l1 * 0x3bab5ac67e45a#64 ∧
          rbM.x25 = (((a.l0.zeroExtend 128 * 0xfffffffffffff#128) >>> 64).truncate 64) ∧
          rbM.x28 = (((a.l1.zeroExtend 128 * 0xfffffeb35e51b#128) >>> 64).truncate 64) ∧
          pair128 rbM.x7 rbM.x22 = a.l1.toNat * 0xf48bd6721e6ed + a.l0.toNat * 0x3bab5ac67e45a⌝ ∗
        CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rbM ∗
        ptsToU64 (sp - 176#64 + 8#64) .full (((a.l1.zeroExtend 128 * 0x3bab5ac67e45a#128) >>> 64).truncate 64) ∗
        ptsToU64 (sp - 176#64 + 16#64) .full (a.l0 * 0xfffffeb35e51b#64) ∗
        ptsToU64 (sp - 176#64 + 24#64) .full (a.l0 * 0xf48bd6721e6ed#64) ∗
        ptsToU64 (sp - 176#64 + 32#64) .full (((a.l1.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64) ∗
        ptsToU64 (sp - 176#64 + 40#64) .full (((a.l0.zeroExtend 128 * 0xfffffeb35e51b#128) >>> 64).truncate 64) ∗
        ptsToU64 (sp - 176#64 + 48#64) .full (((a.l0.zeroExtend 128 * 0x3bab5ac67e45a#128) >>> 64).truncate 64) ∗
        ptsToU64 (sp - 176#64 + 56#64) .full (((a.l0.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64) ∗
        ptsToU64 (sp - 176#64 + 64#64) .full raw4 ∗
        ptsToU64 (sp - 176#64 + 72#64) .full outPtr ∗
        ptsTo inPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) := by
  intro a raw0 raw4; dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27, rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *; subst rsp rx0 rx1
  have hl0 := (hwUnpack_l0 b0 b1 b2 b3 b4 b5 b6).1
  have hl1 := (hwUnpack_l1 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12).1
  sym_block to 0x080
  (conv in (regsOwn _) => dsimp only [Carbon.Pure.readSlice, List.drop, List.take, List.getD]; simp only [word32_4]; rw [show _ &&& 4503599627370495#64 = a.l0 from hl0])
  sym_block to 0x0b0
  (conv in (regsOwn _) =>
    dsimp only [Carbon.Pure.readSlice, List.drop, List.take, List.getD]
    simp only [word32_4, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_R0, zext128_R1, zext128_R2, zext128_R3, zext128_ofNatLT, zext128_ofFin]
    rw [show BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = a.l1 from hl1])
  sym_block to 0x0e0; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some])
  sym_block to 0x0e8
  (conv in (regsOwn _) =>
    dsimp only [Carbon.Pure.readSlice, List.drop, List.take, List.getD]
    simp only [word32_4, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_R0, zext128_R1, zext128_R2, zext128_R3, zext128_ofNatLT, zext128_ofFin])
  generalize hs1_hi : (Arm64.AddWithCarry64 _ _ _).fst = s1_hi
  have ha_bnd := limbsFromBytes32_bounded b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                                          b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
  rcases scalar52_limbs_lt52 ha_bnd.toLimbs52 with ⟨_, _, _, _, _⟩
  have m10 := pair128_mul_const a.l1 0xf48bd6721e6ed#64 0xf48bd6721e6ed#128 0xf48bd6721e6ed zext128_R0 (by decide)
  have m01 := pair128_mul_const a.l0 0x3bab5ac67e45a#64 0x3bab5ac67e45a#128 0x3bab5ac67e45a zext128_R1 (by decide)
  have eq1 := adc_step104 m10 m01 hs1_hi
  dsimp only [Carbon.Pure.readSlice, List.drop, List.take, List.getD]
  (try set_option linter.unusedSimpArgs false in
    simp only [ptsTo_pair64_split, BitVec.add_assoc, word32_4, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_R0, zext128_R1, zext128_R2, zext128_ofNatLT, zext128_ofFin])
  refine close_chunk ?_
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, eq1⟩

set_option maxHeartbeats 400000 in
private theorem reduce_chunk0b_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp inPtr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (_hsp : sp.toNat % 16 = 0) (_hsp_bound : 176 ≤ sp.toNat)
    (_hin_bnd : inPtr.toNat + 32 ≤ 2 ^ 64)
    (a : Scalar52) (ha_eq : a = limbsFromBytes32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                                                 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31)
    {raw0 raw4 : BitVec 64}
    (hraw0 : raw0 = (b3 ++ b2 ++ b1 ++ b0).zeroExtend 64)
    (hraw4 : raw4 = (b29 ++ b28 ++ b27 ++ b26).zeroExtend 64)
    (hr_sp : rb.sp = sp - 176#64) (hr_x29 : rb.x29 = sp - 176#64 + 80#64)
    (hr1 : rb.x1 = inPtr) (hr2 : rb.x2 = a.l1) (hr3 : rb.x3 = 0xfffffeb35e51b#64)
    (hr6 : rb.x6 = raw0) (hr8 : rb.x8 = b13.zeroExtend 64 <<< 40)
    (hr12 : rb.x12 = 0xf48bd6721e6ed#64) (hr13 : rb.x13 = 0x3bab5ac67e45a#64)
    (hr17 : rb.x17 = raw4) (hr18 : rb.x18 = a.l0) (hr19 : rb.x19 = 0xfffffffffffff#64)
    (hr24 : rb.x24 = a.l1 * 0x3bab5ac67e45a#64) :
    let raw2 := ((((b19 ++ b18 ++ b17 ++ b16).zeroExtend 64) ++
      (((b13.zeroExtend 64 <<< 40) ||| (b14.zeroExtend 64 <<< 48)) ||| (b15.zeroExtend 64 <<< 56)) : BitVec 128) >>> 40).truncate 64
    ReachesAt onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x0e8#64)
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x168#64)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb ∗
        ptsToUninit (sp - 176#64) 8 ∗
        ptsToU64 (sp - 176#64 + 8#64) .full (((a.l1.zeroExtend 128 * 0x3bab5ac67e45a#128) >>> 64).truncate 64) ∗
        ptsToU64 (sp - 176#64 + 16#64) .full (a.l0 * 0xfffffeb35e51b#64) ∗
        ptsToU64 (sp - 176#64 + 40#64) .full (((a.l0.zeroExtend 128 * 0xfffffeb35e51b#128) >>> 64).truncate 64) ∗
        ptsTo inPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
      (sepExists fun rb' => sepExists fun s2_lo : BitVec 64 =>
        ⌜rb'.sp = sp - 176#64 ∧ rb'.x29 = sp - 176#64 + 80#64 ∧ rb'.simd = rb.simd ∧
          rb'.x0 = a.l2 ∧ rb'.x2 = a.l1 ∧ rb'.x3 = 0xfffffeb35e51b#64 ∧
          rb'.x4 = raw2 ∧ rb'.x6 = raw0 <<< 44 ∧ rb'.x7 = rb.x7 ∧
          rb'.x8 = a.l0 * 0xfffffffffffff#64 ∧ rb'.x9 = a.l3 * 0xf48bd6721e6ed#64 ∧
          rb'.x10 = a.l2 * 0x3bab5ac67e45a#64 ∧
          rb'.x11 = (((a.l0.zeroExtend 128 * 0xfffffffffff#128) >>> 64).truncate 64) ∧
          rb'.x12 = a.l4 ∧
          rb'.x13 = (((a.l1.zeroExtend 128 * 0xfffffffffff#128) >>> 64).truncate 64) ∧
          rb'.x14 = a.l3 ∧ rb'.x17 = raw4 ∧ rb'.x18 = a.l0 ∧ rb'.x19 = 0xfffffffffffff#64 ∧
          rb'.x20 = (((a.l2.zeroExtend 128 * 0x3bab5ac67e45a#128) >>> 64).truncate 64) ∧
          rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x24 = 0xfffffffffff#64 ∧
          rb'.x25 = rb.x25 ∧
          rb'.x26 = (((a.l3.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64) ∧
          rb'.x28 = rb.x28 ∧
          rb'.x30 = (((a.l1.zeroExtend 128 * 0xfffffffffffff#128) >>> 64).truncate 64) ∧
          pair128 rb'.x27 s2_lo = a.l1.toNat * 0x3bab5ac67e45a + a.l0.toNat * 0xfffffeb35e51b⌝ ∗
        CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb' ∗
        ptsToU64 (sp - 176#64) .full s2_lo ∗
        ptsToU64 (sp - 176#64 + 8#64) .full (((a.l1.zeroExtend 128 * 0x3bab5ac67e45a#128) >>> 64).truncate 64) ∗
        ptsToU64 (sp - 176#64 + 16#64) .full (a.l0 * 0xfffffeb35e51b#64) ∗
        ptsToU64 (sp - 176#64 + 40#64) .full (((a.l0.zeroExtend 128 * 0xfffffeb35e51b#128) >>> 64).truncate 64) ∗
        ptsTo inPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) := by
  intro raw2; dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27, rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *; subst rsp rx29 rx1 rx2 rx3 rx6 rx8 rx12 rx13 rx17 rx18 rx19 rx24
  have hl2 : raw2 &&& 0x000f_ffff_ffff_ffff#64 = a.l2 := by subst ha_eq; exact (hwUnpack_l2 b13 b14 b15 b16 b17 b18 b19).1
  have hl3 : ((((b25 ++ b24).zeroExtend 64) ++ (((b19 ++ b18 ++ b17 ++ b16).zeroExtend 64) ||| (((b23 ++ b22 ++ b21 ++ b20).zeroExtend 64) <<< 32)) : BitVec 128) >>> 28).truncate 64 = a.l3 := by
    subst ha_eq; exact (hwUnpack_l3 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25).1
  have hl4 : ((raw4 ||| (b30.zeroExtend 64 <<< 32)) ||| (b31.zeroExtend 64 <<< 40)) = a.l4 := by
    subst ha_eq hraw4; exact (hwUnpack_l4 b26 b27 b28 b29 b30 b31).1
  have hsub0 : (raw0 <<< 52) - a.l0 = a.l0 * 0xfffffffffffff#64 := by
    apply lsl52_sub_eq_mul_mask52; subst ha_eq hraw0; exact (hwUnpack_l0 b0 b1 b2 b3 b4 b5 b6).2.1
  sym_block to 0x114
  (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_R3, zext128_ofNatLT, zext128_ofFin])
  generalize hs2_hi : (Arm64.AddWithCarry64 _ _ _).fst = s2_hi
  sym_block to 0x138
  (conv in (regsOwn _) =>
    dsimp only [Carbon.Pure.readSlice, List.drop, List.take, List.getD]
    simp only [word32_4, word32_8_0, word32_8_4, word16_2, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]
    rw [show BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 40) &&& 4503599627370495#64 = a.l2 from hl2,
        show BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 28) = a.l3 from hl3])
  sym_block to 0x14c
  (conv in (regsOwn _) =>
    dsimp only [Carbon.Pure.readSlice, List.drop, List.take, List.getD]; simp only [word32_4, word32_8_0, word32_8_4, word16_2, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_R0, zext128_R1, zext128_ofNatLT, zext128_ofFin]; rw [hl4])
  sym_block to 0x168
  (conv in (regsOwn _) =>
    simp only [bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_R4, zext128_ofNatLT, zext128_ofFin]; rw [hsub0])
  have ha_bnd : Scalar52Bounded a := by subst ha_eq; exact limbsFromBytes32_bounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rcases scalar52_limbs_lt52 ha_bnd.toLimbs52 with ⟨_, _, _, _, _⟩
  have m11 := pair128_mul_const a.l1 0x3bab5ac67e45a#64 0x3bab5ac67e45a#128 0x3bab5ac67e45a
  have m02 := pair128_mul_const a.l0 0xfffffeb35e51b#64 0xfffffeb35e51b#128 0xfffffeb35e51b
  have eq2 := adc_step104 m11 m02 hs2_hi
  refine close_chunk ?_
  refine Carbon.Entails.trans ?_ (Carbon.sepExists_intro _ (a.l1 * 0x3bab5ac67e45a#64 + a.l0 * 0xfffffeb35e51b#64))
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, eq2⟩

theorem reduce_chunk0_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp outPtr inPtr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (hsp : sp.toNat % 16 = 0) (hsp_bound : 176 ≤ sp.toNat)
    (hin_bnd : inPtr.toNat + 32 ≤ 2 ^ 64)
    (hr_sp : rb.sp = sp - 176#64) (hr0 : rb.x0 = outPtr) (hr1 : rb.x1 = inPtr) :
    let a := limbsFromBytes32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                              b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    ReachesAt onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x01c#64)
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x168#64)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb ∗
        ptsToUninit (sp - 176#64) 8 ∗ ptsToUninit (sp - 176#64 + 8#64) 16 ∗
        ptsToUninit (sp - 176#64 + 24#64) 8 ∗ ptsToUninit (sp - 176#64 + 32#64) 16 ∗
        ptsToUninit (sp - 176#64 + 48#64) 16 ∗ ptsToUninit (sp - 176#64 + 64#64) 16 ∗
        ptsTo inPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
      (sepExists fun rb' =>
        sepExists fun raw0 : BitVec 64 => sepExists fun raw2 : BitVec 64 => sepExists fun raw4 : BitVec 64 =>
        sepExists fun s2_lo : BitVec 64 => sepExists fun st8 : BitVec 64 => sepExists fun st16 : BitVec 64 =>
        sepExists fun st32 : BitVec 64 => sepExists fun st40 : BitVec 64 => sepExists fun st48 : BitVec 64 =>
          ⌜rb'.sp = sp - 176#64 ∧ rb'.x29 = sp - 176#64 + 80#64 ∧ rb'.simd = rb.simd ∧
            raw0.truncate 20 = a.l0.truncate 20 ∧
            raw2.truncate 12 = a.l2.truncate 12 ∧ raw2.truncate 20 = a.l2.truncate 20 ∧
            raw4.truncate 12 = a.l4.truncate 12 ∧ raw4.truncate 20 = a.l4.truncate 20 ∧
            rb'.x0 = a.l2 ∧ rb'.x2 = a.l1 ∧ rb'.x3 = 0xfffffeb35e51b#64 ∧
            rb'.x4 = raw2 ∧ rb'.x6 = raw0 <<< 44 ∧
            rb'.x8 = a.l0 * 0xfffffffffffff#64 ∧ rb'.x9 = a.l3 * 0xf48bd6721e6ed#64 ∧
            rb'.x10 = a.l2 * 0x3bab5ac67e45a#64 ∧
            rb'.x11 = (((a.l0.zeroExtend 128 * 0xfffffffffff#128) >>> 64).truncate 64) ∧
            rb'.x12 = a.l4 ∧
            rb'.x13 = (((a.l1.zeroExtend 128 * 0xfffffffffff#128) >>> 64).truncate 64) ∧
            rb'.x14 = a.l3 ∧ rb'.x17 = raw4 ∧ rb'.x18 = a.l0 ∧ rb'.x19 = 0xfffffffffffff#64 ∧
            rb'.x20 = (((a.l2.zeroExtend 128 * 0x3bab5ac67e45a#128) >>> 64).truncate 64) ∧
            rb'.x21 = a.l1 * 0xfffffeb35e51b#64 ∧ rb'.x24 = 0xfffffffffff#64 ∧
            rb'.x25 = (((a.l0.zeroExtend 128 * 0xfffffffffffff#128) >>> 64).truncate 64) ∧
            rb'.x26 = (((a.l3.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64) ∧
            rb'.x28 = (((a.l1.zeroExtend 128 * 0xfffffeb35e51b#128) >>> 64).truncate 64) ∧
            rb'.x30 = (((a.l1.zeroExtend 128 * 0xfffffffffffff#128) >>> 64).truncate 64) ∧
            pair128 rb'.x7 rb'.x22 = a.l1.toNat * 0xf48bd6721e6ed + a.l0.toNat * 0x3bab5ac67e45a ∧
            pair128 rb'.x27 s2_lo = a.l1.toNat * 0x3bab5ac67e45a + a.l0.toNat * 0xfffffeb35e51b⌝ ∗
          CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
          regsOwn rb' ∗
          ptsToU64 (sp - 176#64) .full s2_lo ∗ ptsToU64 (sp - 176#64 + 8#64) .full st8 ∗
          ptsToU64 (sp - 176#64 + 16#64) .full st16 ∗
          ptsToU64 (sp - 176#64 + 24#64) .full (a.l0 * 0xf48bd6721e6ed#64) ∗
          ptsToU64 (sp - 176#64 + 32#64) .full st32 ∗ ptsToU64 (sp - 176#64 + 40#64) .full st40 ∗
          ptsToU64 (sp - 176#64 + 48#64) .full st48 ∗
          ptsToU64 (sp - 176#64 + 56#64) .full (((a.l0.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64) ∗
          ptsToU64 (sp - 176#64 + 64#64) .full raw4 ∗
          ptsToU64 (sp - 176#64 + 72#64) .full outPtr ∗
          ptsTo inPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                          b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) := by
  intro a; dsimp only [ReachesAt]
  refine apply_chunk (reduce_chunk0a_reaches onExit pl rb sp outPtr inPtr dq
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    hsp hsp_bound hin_bnd hr_sp hr0 hr1)
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  sym_open_inv as ⟨rbM, hm_sp, hm_x29, hm_simd, hm1, hm2, hm3, hm6, hm8, hm12, hm13, hm17, hm18,
    hm19, hm21, hm24, hm25, hm28, eq1⟩
  refine apply_chunk (reduce_chunk0b_reaches onExit pl rbM sp inPtr dq
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    hsp hsp_bound hin_bnd a rfl rfl rfl hm_sp hm_x29 hm1 hm2 hm3 hm6 hm8 hm12 hm13 hm17 hm18 hm19 hm24)
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  sym_open_inv as ⟨rb', s2_lo, hb_sp, hb_x29, hb_simd, hb0, hb2, hb3, hb4, hb6, hb7, hb8, hb9,
    hb10, hb11, hb12, hb13, hb14, hb17, hb18, hb19, hb20, hb21, hb22, hb24, hb25, hb26, hb28, hb30, eq2⟩
  have htr0 := (hwUnpack_l0 b0 b1 b2 b3 b4 b5 b6).2.2
  have htr2 := (hwUnpack_l2 b13 b14 b15 b16 b17 b18 b19).2
  have htr4 := (hwUnpack_l4 b26 b27 b28 b29 b30 b31).2
  refine Carbon.Reaches.mono_post (fun _ => Carbon.sepConj_mono_right _ ?_) (Carbon.Reaches.refl _ _ _)
  refine ex_intro rb' ?_; refine ex_intro ((b3 ++ b2 ++ b1 ++ b0).zeroExtend 64) ?_
  refine ex_intro (((((b19 ++ b18 ++ b17 ++ b16).zeroExtend 64) ++ (((b13.zeroExtend 64 <<< 40) ||| (b14.zeroExtend 64 <<< 48)) ||| (b15.zeroExtend 64 <<< 56)) : BitVec 128) >>> 40).truncate 64) ?_
  refine ex_intro ((b29 ++ b28 ++ b27 ++ b26).zeroExtend 64) ?_; refine ex_intro s2_lo ?_
  refine ex_intro (((a.l1.zeroExtend 128 * 0x3bab5ac67e45a#128) >>> 64).truncate 64) ?_
  refine ex_intro (a.l0 * 0xfffffeb35e51b#64) ?_; refine ex_intro (((a.l1.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64) ?_
  refine ex_intro (((a.l0.zeroExtend 128 * 0xfffffeb35e51b#128) >>> 64).truncate 64) ?_; refine ex_intro (((a.l0.zeroExtend 128 * 0x3bab5ac67e45a#128) >>> 64).truncate 64) ?_
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  rw [hb7, hb22]; exact ⟨hb_sp, hb_x29, hb_simd.trans hm_simd, htr0, htr2.1, htr2.2, htr4.1, htr4.2,
    hb0, hb2, hb3, hb4, hb6, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb17, hb18, hb19, hb20,
    hb21.trans hm21, hb24, hb25.trans hm25, hb26, hb28.trans hm28, hb30, eq1, eq2⟩

/-! ### Chunk 1a (`0x168 -> 0x244`, 55 insns): `S3..S9` -/
set_option maxHeartbeats 400000 in
theorem reduce_chunk1a_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (a : Scalar52) (ha : Scalar52Bounded a)
    (_hsp : sp.toNat % 16 = 0) (_hsp_bound : 176 ≤ sp.toNat)
    {raw0 raw2 raw4 st8 st16 st40 : BitVec 64}
    (htr0_20 : raw0.truncate 20 = a.l0.truncate 20)
    (htr2_12 : raw2.truncate 12 = a.l2.truncate 12) (htr2_20 : raw2.truncate 20 = a.l2.truncate 20)
    (hr_sp : rb.sp = sp - 176#64) (hr_x29 : rb.x29 = sp - 176#64 + 80#64)
    (hr0 : rb.x0 = a.l2) (hr2 : rb.x2 = a.l1) (hr3 : rb.x3 = 0xfffffeb35e51b#64)
    (hr4 : rb.x4 = raw2) (hr6 : rb.x6 = raw0 <<< 44)
    (hr8 : rb.x8 = a.l0 * 0xfffffffffffff#64) (hr9 : rb.x9 = a.l3 * 0xf48bd6721e6ed#64)
    (hr10 : rb.x10 = a.l2 * 0x3bab5ac67e45a#64)
    (hr11 : rb.x11 = (((a.l0.zeroExtend 128 * 0xfffffffffff#128) >>> 64).truncate 64))
    (hr12 : rb.x12 = a.l4)
    (hr13 : rb.x13 = (((a.l1.zeroExtend 128 * 0xfffffffffff#128) >>> 64).truncate 64))
    (hr14 : rb.x14 = a.l3) (hr17 : rb.x17 = raw4) (hr18 : rb.x18 = a.l0)
    (hr19 : rb.x19 = 0xfffffffffffff#64)
    (hr20 : rb.x20 = (((a.l2.zeroExtend 128 * 0x3bab5ac67e45a#128) >>> 64).truncate 64))
    (hr21 : rb.x21 = a.l1 * 0xfffffeb35e51b#64) (hr24 : rb.x24 = 0xfffffffffff#64)
    (hr25 : rb.x25 = (((a.l0.zeroExtend 128 * 0xfffffffffffff#128) >>> 64).truncate 64))
    (hr26 : rb.x26 = (((a.l3.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64))
    (hr28 : rb.x28 = (((a.l1.zeroExtend 128 * 0xfffffeb35e51b#128) >>> 64).truncate 64))
    (hr30 : rb.x30 = (((a.l1.zeroExtend 128 * 0xfffffffffffff#128) >>> 64).truncate 64)) :
    ReachesAt onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x168#64)
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x244#64)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb ∗
        ptsToU64 (sp - 176#64 + 8#64) .full st8 ∗ ptsToU64 (sp - 176#64 + 16#64) .full st16 ∗
        ptsToU64 (sp - 176#64 + 24#64) .full (a.l0 * 0xf48bd6721e6ed#64) ∗
        ptsToU64 (sp - 176#64 + 40#64) .full st40)
      (sepExists fun rb' =>
        sepExists fun s5_lo : BitVec 64 => sepExists fun s6_lo : BitVec 64 => sepExists fun s8_lo : BitVec 64 =>
          ⌜rb'.sp = sp - 176#64 ∧ rb'.x29 = sp - 176#64 + 80#64 ∧ rb'.simd = rb.simd ∧
            rb'.x0 = a.l2 ∧
            rb'.x1 = (((a.l4.zeroExtend 128 * 0xfffffffffffff#128) >>> 64).truncate 64) ∧
            rb'.x2 = (((a.l3.zeroExtend 128 * 0xfffffffffff#128) >>> 64).truncate 64) ∧
            rb'.x3 = 0xfffffeb35e51b#64 ∧
            rb'.x4 = ((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64 ∧
            rb'.x6 = (a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64 ∧
            rb'.x7 = rb.x7 ∧ rb'.x10 = a.l0 * 0xf48bd6721e6ed#64 ∧ rb'.x12 = a.l4 ∧
            rb'.x13 = (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 ∧
            rb'.x14 = a.l3 ∧ rb'.x15 = a.l3 <<< 44 ∧ rb'.x18 = raw4 <<< 52 ∧
            rb'.x19 = 0xea2f79cd6581#64 ∧ rb'.x20 = 0x2631a5cf5d3ed#64 ∧
            rb'.x22 = rb.x22 ∧ rb'.x24 = 0xfffffffffff#64 ∧
            rb'.x26 = a.l4 * 0xfffffeb35e51b#64 ∧ rb'.x27 = rb.x27 ∧
            rb'.x28 = (((a.l4.zeroExtend 128 * 0xfffffeb35e51b#128) >>> 64).truncate 64) ∧
            pair128 rb'.x25 s5_lo = a.l2.toNat * 0x3bab5ac67e45a + a.l1.toNat * 0xfffffeb35e51b +
              a.l0.toNat * 0xfffffffffffff + a.l3.toNat * 0xf48bd6721e6ed ∧
            pair128 rb'.x30 s6_lo = a.l1.toNat * 0xfffffffffffff + a.l0.toNat * 0xfffffffffff ∧
            pair128 rb'.x8 s8_lo = a.l2.toNat * 0xfffffffffffff + a.l1.toNat * 0xfffffffffff +
              a.l3.toNat * 0xfffffeb35e51b ∧
            pair128 rb'.x21 rb'.x11 = a.l3.toNat * 0xfffffffffffff + a.l2.toNat * 0xfffffffffff⌝ ∗
          CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
          regsOwn rb' ∗
          ptsToU64 (sp - 176#64 + 8#64) .full s5_lo ∗ ptsToU64 (sp - 176#64 + 16#64) .full s6_lo ∗
          ptsToU64 (sp - 176#64 + 24#64) .full (a.l0 * 0xf48bd6721e6ed#64) ∗
          ptsToU64 (sp - 176#64 + 40#64) .full s8_lo) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27, rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *; subst rsp rx29 rx0 rx2 rx3 rx4 rx6 rx8 rx9 rx10 rx11 rx12 rx13 rx14 rx17 rx18 rx19 rx20 rx21 rx24 rx25 rx26 rx28 rx30
  have hsub0_44 := lsl44_sub_eq_mul_mask44 raw0 a.l0 htr0_20
  have hsub1_52 := lsl52_sub_eq_mul_mask52 a.l1 a.l1 rfl
  have hsub1_44 := lsl44_sub_eq_mul_mask44 a.l1 a.l1 rfl
  have hsub2_52 := lsl52_sub_eq_mul_mask52 raw2 a.l2 htr2_12
  have hsub2_44 := lsl44_sub_eq_mul_mask44 raw2 a.l2 htr2_20
  have hsub3_52 := lsl52_sub_eq_mul_mask52 a.l3 a.l3 rfl
  sym_block to 0x184; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_R3, zext128_R4, zext128_ofNatLT, zext128_ofFin]); generalize hs3_hi : (Arm64.AddWithCarry64 _ _ _).fst = s3_hi
  sym_block to 0x198; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs4_hi : (Arm64.AddWithCarry64 _ _ _).fst = s4_hi
  sym_block to 0x1c8; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]; rw [hsub0_44, hsub1_52]); generalize hs5_hi : (Arm64.AddWithCarry64 _ _ _).fst = s5_hi
  sym_block to 0x1d8; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some]); generalize hs6_hi : (Arm64.AddWithCarry64 _ _ _).fst = s6_hi
  sym_block to 0x1e8; (conv in (regsOwn _) => simp only [bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_R2, zext128_ofNatLT, zext128_ofFin]; rw [hsub1_44, hsub2_52])
  sym_block to 0x20c; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_R2, zext128_ofNatLT, zext128_ofFin]); generalize hs7_hi : (Arm64.AddWithCarry64 _ _ _).fst = s7_hi
  sym_block to 0x224; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_R4, zext128_ofNatLT, zext128_ofFin]; rw [hsub2_44, hsub3_52]); generalize hs8_hi : (Arm64.AddWithCarry64 _ _ _).fst = s8_hi
  sym_block to 0x244; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs9_hi : (Arm64.AddWithCarry64 _ _ _).fst = s9_hi
  rcases scalar52_limbs_lt52 ha.toLimbs52 with ⟨_, _, _, _, _⟩
  have m12 := pair128_mul_const a.l1 0xfffffeb35e51b#64 0xfffffeb35e51b#128 0xfffffeb35e51b
  have m03 := pair128_mul_const a.l0 0xfffffffffffff#64 0xfffffffffffff#128 0xfffffffffffff
  have m21 := pair128_mul_const a.l2 0x3bab5ac67e45a#64 0x3bab5ac67e45a#128 0x3bab5ac67e45a
  have m30 := pair128_mul_const a.l3 0xf48bd6721e6ed#64 0xf48bd6721e6ed#128 0xf48bd6721e6ed
  have m13 := pair128_mul_const a.l1 0xfffffffffffff#64 0xfffffffffffff#128 0xfffffffffffff
  have m04 := pair128_mul_const a.l0 0xfffffffffff#64 0xfffffffffff#128 0xfffffffffff
  have m23 := pair128_mul_const a.l2 0xfffffffffffff#64 0xfffffffffffff#128 0xfffffffffffff
  have m14 := pair128_mul_const a.l1 0xfffffffffff#64 0xfffffffffff#128 0xfffffffffff
  have m32 := pair128_mul_const a.l3 0xfffffeb35e51b#64 0xfffffeb35e51b#128 0xfffffeb35e51b
  have m33 := pair128_mul_const a.l3 0xfffffffffffff#64 0xfffffffffffff#128 0xfffffffffffff
  have m24 := pair128_mul_const a.l2 0xfffffffffff#64 0xfffffffffff#128 0xfffffffffff
  have eq3 := adc_step104 m12 m03 hs3_hi
  have eq4 := adc_step104 eq3 m21 hs4_hi
  have eq5_raw := adc_step104 eq4 m30 hs5_hi
  have eq5 : pair128 s5_hi (a.l1 * 0xfffffeb35e51b#64 + a.l0 * 0xfffffffffffff#64 +
      a.l2 * 0x3bab5ac67e45a#64 + a.l3 * 0xf48bd6721e6ed#64) =
      a.l2.toNat * 0x3bab5ac67e45a + a.l1.toNat * 0xfffffeb35e51b +
      a.l0.toNat * 0xfffffffffffff + a.l3.toNat * 0xf48bd6721e6ed := by rw [eq5_raw]; omega
  have eq6 := adc_step104 m13 m04 hs6_hi
  have eq7 := adc_step104 m23 m14 hs7_hi
  have eq8 := adc_step104 eq7 m32 hs8_hi
  have eq9 := adc_step104 m33 m24 hs9_hi
  refine close_chunk ?_
  refine ex_intro (a.l1 * 0xfffffeb35e51b#64 + a.l0 * 0xfffffffffffff#64 + a.l2 * 0x3bab5ac67e45a#64 + a.l3 * 0xf48bd6721e6ed#64) ?_
  refine ex_intro (a.l1 * 0xfffffffffffff#64 + a.l0 * 0xfffffffffff#64) ?_; refine ex_intro (a.l2 * 0xfffffffffffff#64 + a.l1 * 0xfffffffffff#64 + a.l3 * 0xfffffeb35e51b#64) ?_
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, eq5, eq6, eq8, eq9⟩

/-! ### Chunk 1b (`0x244 -> 0x2f8`, 45 insns, split `0x244 -> 0x294 -> 0x2f8`): `S10..S16` -/
set_option maxHeartbeats 400000 in
private theorem reduce_chunk1b1_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (a : Scalar52) (ha : Scalar52Bounded a)
    (_hsp : sp.toNat % 16 = 0) (_hsp_bound : 176 ≤ sp.toNat)
    {raw4 s8_hi s9_hi s9_lo st32 st48 : BitVec 64}
    (htr4_12 : raw4.truncate 12 = a.l4.truncate 12)
    (hr_sp : rb.sp = sp - 176#64) (hr_x29 : rb.x29 = sp - 176#64 + 80#64)
    (hr1 : rb.x1 = (((a.l4.zeroExtend 128 * 0xfffffffffffff#128) >>> 64).truncate 64))
    (hr2 : rb.x2 = (((a.l3.zeroExtend 128 * 0xfffffffffff#128) >>> 64).truncate 64))
    (hr4 : rb.x4 = ((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64)
    (hr8 : rb.x8 = s8_hi)
    (hr10 : rb.x10 = a.l0 * 0xf48bd6721e6ed#64) (hr11 : rb.x11 = s9_lo) (hr12 : rb.x12 = a.l4)
    (hr13 : rb.x13 = (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64)
    (hr14 : rb.x14 = a.l3) (hr15 : rb.x15 = a.l3 <<< 44) (hr18 : rb.x18 = raw4 <<< 52)
    (hr19 : rb.x19 = 0xea2f79cd6581#64) (hr20 : rb.x20 = 0x2631a5cf5d3ed#64)
    (hr21 : rb.x21 = s9_hi)
    (hr26 : rb.x26 = a.l4 * 0xfffffeb35e51b#64)
    (hr28 : rb.x28 = (((a.l4.zeroExtend 128 * 0xfffffeb35e51b#128) >>> 64).truncate 64))
    (eq9 : pair128 s9_hi s9_lo = a.l3.toNat * 0xfffffffffffff + a.l2.toNat * 0xfffffffffff) :
    ReachesAt onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x244#64)
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x294#64)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb ∗
        ptsToU64 (sp - 176#64 + 32#64) .full st32 ∗
        ptsToU64 (sp - 176#64 + 48#64) .full st48 ∗
        ptsToU64 (sp - 176#64 + 56#64) .full (((a.l0.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64))
      (sepExists fun rb' => sepExists fun q0 : Nat => sepExists fun s10_lo : BitVec 64 =>
        ⌜rb'.sp = sp - 176#64 ∧ rb'.x29 = sp - 176#64 + 80#64 ∧ rb'.simd = rb.simd ∧
          rb'.x0 = rb.x0 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧
          rb'.x8 = (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 ∧
          rb'.x9.toNat = q0 ∧ rb'.x12 = a.l4 ∧ rb'.x14 = a.l3 ∧
          rb'.x16 = ((((((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).zeroExtend 128 * 0xdea2f79cd6581#128) >>> 64).truncate 64) ∧
          rb'.x19 = 0xdea2f79cd6581#64 ∧ rb'.x20 = 0x2631a5cf5d3ed#64 ∧
          rb'.x22 = rb.x22 ∧ rb'.x23 = 0x6721e6ed#64 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧
          rb'.x26 = 0x12547e1b#64 ∧ rb'.x27 = rb.x27 ∧ rb'.x30 = rb.x30 ∧
          q0 < 2 ^ 54 ∧
          pair128 rb'.x15 s10_lo = a.l3.toNat * 0xfffffffffffff + a.l2.toNat * 0xfffffffffff +
            a.l4.toNat * 0xfffffeb35e51b ∧
          pair128 rb'.x11 rb'.x18 = a.l4.toNat * 0xfffffffffffff + a.l3.toNat * 0xfffffffffff ∧
          q0 * 2 ^ 52 = a.l0.toNat * 0xf48bd6721e6ed +
            (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed⌝ ∗
        CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb' ∗
        ptsToU64 (sp - 176#64 + 32#64) .full s8_hi ∗
        ptsToU64 (sp - 176#64 + 48#64) .full s10_lo ∗
        ptsToU64 (sp - 176#64 + 56#64) .full (((a.l0.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64)) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27, rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *; subst rsp rx29 rx1 rx2 rx4 rx8 rx10 rx11 rx12 rx13 rx14 rx15 rx18 rx19 rx20 rx21 rx26 rx28
  have hsub3_44 := lsl44_sub_eq_mul_mask44 a.l3 a.l3 rfl
  have hsub4_52 := lsl52_sub_eq_mul_mask52 raw4 a.l4 htr4_12
  sym_block to 0x268; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_L0, zext128_ofNatLT, zext128_ofFin]; rw [hsub3_44, hsub4_52]); generalize hs10_hi : (Arm64.AddWithCarry64 _ _ _).fst = s10_hi
  sym_block to 0x270; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs11_hi : (Arm64.AddWithCarry64 _ _ _).fst = s11_hi
  sym_block to 0x288; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_L1, zext128_ofNatLT, zext128_ofFin]); generalize hs12_hi : (Arm64.AddWithCarry64 _ _ _).fst = s12_hi
  sym_block to 0x294; (conv in (regsOwn _) => simp only [bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hc0_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c0_lo
  rcases scalar52_limbs_lt52 ha.toLimbs52 with ⟨_, _, _, _, _⟩
  have hb_12 : (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed +
      a.l0.toNat * 0xf48bd6721e6ed < 2 ^ 116 := ub_lt _
  have m42 := pair128_mul_const a.l4 0xfffffeb35e51b#64 0xfffffeb35e51b#128 0xfffffeb35e51b zext128_R2 (by decide)
  have m43 := pair128_mul_const a.l4 0xfffffffffffff#64 0xfffffffffffff#128 0xfffffffffffff zext128_R3 (by decide)
  have m34 := pair128_mul_const a.l3 0xfffffffffff#64 0xfffffffffff#128 0xfffffffffff zext128_R4 (by decide)
  have m00 := pair128_mul_const a.l0 0xf48bd6721e6ed#64 0xf48bd6721e6ed#128 0xf48bd6721e6ed zext128_R0 (by decide)
  have hm_n0_L0 := pair128_mul_const (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64) 0x2631a5cf5d3ed#64 0x2631a5cf5d3ed#128 0x2631a5cf5d3ed zext128_L0 (by decide)
  have eq10 := adc_step104 eq9 m42 hs10_hi
  have eq11 := adc_step104 m43 m34 hs11_hi
  have eq12 := adc_step104 hm_n0_L0 m00 hs12_hi
  have eq12_raw : pair128 s12_hi ((((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + a.l0 * 0xf48bd6721e6ed#64) =
      (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed +
      pair128 (((a.l0.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64) (a.l0 * 0xf48bd6721e6ed#64) := by
    rw [eq12, ← m00]
  generalize hq0 : pair128 s12_hi ((((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + a.l0 * 0xf48bd6721e6ed#64) / 2 ^ 52 = q0
  have he0 : q0 * 2 ^ 52 = a.l0.toNat * 0xf48bd6721e6ed + (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed := by
    rw [← hq0]; have hd := mont_div52_exact eq12_raw; rw [m00] at hd; exact hd
  have hq0_lt : q0 < 2 ^ 54 := carry_lt_of_eq he0
  have hc0_nat : c0_lo.toNat = q0 := by
    rw [← hq0, ← hc0_lo]; exact extr52_toNat_of_lt _ _ (by rw [eq12]; exact hb_12)
  refine close_chunk ?_
  refine ex_intro q0 ?_; refine ex_intro (s9_lo + a.l4 * 0xfffffeb35e51b#64) ?_
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc0_nat, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hq0_lt, eq10, eq11, he0⟩

set_option maxHeartbeats 400000 in
theorem reduce_chunk1b_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (a : Scalar52) (ha : Scalar52Bounded a)
    (hsp : sp.toNat % 16 = 0) (hsp_bound : 176 ≤ sp.toNat)
    {raw4 s1_hi s1_lo s2_hi s2_lo s8_hi s9_hi s9_lo st32 st48 : BitVec 64}
    (htr4_12 : raw4.truncate 12 = a.l4.truncate 12)
    (hr_sp : rb.sp = sp - 176#64) (hr_x29 : rb.x29 = sp - 176#64 + 80#64)
    (hr0 : rb.x0 = a.l2)
    (hr1 : rb.x1 = (((a.l4.zeroExtend 128 * 0xfffffffffffff#128) >>> 64).truncate 64))
    (hr2 : rb.x2 = (((a.l3.zeroExtend 128 * 0xfffffffffff#128) >>> 64).truncate 64))
    (hr3 : rb.x3 = 0xfffffeb35e51b#64)
    (hr4 : rb.x4 = ((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64)
    (hr6 : rb.x6 = (a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64)
    (hr7 : rb.x7 = s1_hi) (hr8 : rb.x8 = s8_hi)
    (hr10 : rb.x10 = a.l0 * 0xf48bd6721e6ed#64) (hr11 : rb.x11 = s9_lo) (hr12 : rb.x12 = a.l4)
    (hr13 : rb.x13 = (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64)
    (hr14 : rb.x14 = a.l3) (hr15 : rb.x15 = a.l3 <<< 44) (hr18 : rb.x18 = raw4 <<< 52)
    (hr19 : rb.x19 = 0xea2f79cd6581#64) (hr20 : rb.x20 = 0x2631a5cf5d3ed#64)
    (hr21 : rb.x21 = s9_hi) (hr22 : rb.x22 = s1_lo) (hr24 : rb.x24 = 0xfffffffffff#64)
    (hr26 : rb.x26 = a.l4 * 0xfffffeb35e51b#64) (hr27 : rb.x27 = s2_hi)
    (hr28 : rb.x28 = (((a.l4.zeroExtend 128 * 0xfffffeb35e51b#128) >>> 64).truncate 64))
    (eq1 : pair128 s1_hi s1_lo = a.l1.toNat * 0xf48bd6721e6ed + a.l0.toNat * 0x3bab5ac67e45a)
    (eq2 : pair128 s2_hi s2_lo = a.l1.toNat * 0x3bab5ac67e45a + a.l0.toNat * 0xfffffeb35e51b)
    (eq9 : pair128 s9_hi s9_lo = a.l3.toNat * 0xfffffffffffff + a.l2.toNat * 0xfffffffffff) :
    ReachesAt onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x244#64)
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x2f8#64)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb ∗
        ptsToU64 (sp - 176#64) .full s2_lo ∗ ptsToU64 (sp - 176#64 + 32#64) .full st32 ∗
        ptsToU64 (sp - 176#64 + 48#64) .full st48 ∗
        ptsToU64 (sp - 176#64 + 56#64) .full (((a.l0.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64))
      (sepExists fun rb' => sepExists fun q0 : Nat => sepExists fun q1 : Nat => sepExists fun s10_lo : BitVec 64 =>
        ⌜rb'.sp = sp - 176#64 ∧ rb'.x29 = sp - 176#64 + 80#64 ∧ rb'.simd = rb.simd ∧
          rb'.x0 = a.l2 ∧ rb'.x3 = 0xfffffeb35e51b#64 ∧ rb'.x4 = a.l2 * 0xf48bd6721e6ed#64 ∧
          rb'.x5 = rb'.x16 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb'.x6 = (a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64 ∧
          rb'.x12 = a.l4 ∧
          rb'.x13 = (((a.l2.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64) ∧
          rb'.x14 = a.l3 ∧ rb'.x17 = a.l2 * 0xfffffeb35e51b#64 ∧
          rb'.x19 = 0xdea2f79cd6581#64 ∧ rb'.x20 = 0x2631a5cf5d3ed#64 ∧
          rb'.x22 = 0x14def9#64 ∧ rb'.x23 = 0xf48bd6721e6ed#64 ∧ rb'.x24 = 0xfffffffffff#64 ∧
          rb'.x25 = rb.x25 ∧ rb'.x26 = 0x51da312547e1b#64 ∧
          rb'.x28 = (rb'.x16 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 ∧
          rb'.x30 = rb.x30 ∧
          q0 < 2 ^ 54 ∧ q1 < 2 ^ 55 ∧
          pair128 rb'.x1 rb'.x21 / 2 ^ 52 = q1 ∧
          pair128 rb'.x15 s10_lo = a.l3.toNat * 0xfffffffffffff + a.l2.toNat * 0xfffffffffff +
            a.l4.toNat * 0xfffffeb35e51b ∧
          pair128 rb'.x11 rb'.x18 = a.l4.toNat * 0xfffffffffffff + a.l3.toNat * 0xfffffffffff ∧
          pair128 rb'.x10 rb'.x2 = a.l1.toNat * 0x3bab5ac67e45a + a.l0.toNat * 0xfffffeb35e51b +
            (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 ∧
          q0 * 2 ^ 52 = a.l0.toNat * 0xf48bd6721e6ed +
            (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed ∧
          q1 * 2 ^ 52 = a.l1.toNat * 0xf48bd6721e6ed + a.l0.toNat * 0x3bab5ac67e45a +
            (((a.l0 * 0xf48bd6721e6ed#64) * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q0 +
            (rb'.x16 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed⌝ ∗
        CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb' ∗
        ptsToU64 (sp - 176#64) .full s2_lo ∗ ptsToU64 (sp - 176#64 + 32#64) .full s8_hi ∗
        ptsToU64 (sp - 176#64 + 48#64) .full s10_lo ∗
        ptsToU64 (sp - 176#64 + 56#64) .full (((a.l0.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64)) := by
  dsimp only [ReachesAt]
  refine apply_chunk (reduce_chunk1b1_reaches onExit pl rb sp a ha hsp hsp_bound
    htr4_12 hr_sp hr_x29 hr1 hr2 hr4 hr8 hr10 hr11 hr12 hr13 hr14 hr15 hr18 hr19 hr20 hr21 hr26 hr28 eq9)
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  sym_open_inv as ⟨rbM, q0, s10_lo,
    hM_sp, hM_29, hM_simd, hM_0, hM_3, hM_4, hM_6, hM_7, hM_8, hc0_nat, hM_12, hM_14,
    hM_16, hM_19, hM_20, hM_22, hM_23, hM_24, hM_25, hM_26, hM_27, hM_30,
    hq0_lt, eq10, eq11, he0⟩
  refine apply_chunk (reduce_chunk1b2_reaches onExit pl rbM sp a ha hsp hsp_bound
    hM_sp hM_29 (hM_0.trans hr0) (hM_3.trans hr3) (hM_4.trans hr4) (hM_7.trans hr7)
    hM_8 rfl hM_16 hM_19 hM_20 (hM_22.trans hr22) hM_23 hM_26 (hM_27.trans hr27)
    hq0_lt hc0_nat eq1 eq2)
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  sym_open_inv as ⟨rb', q1,
    h_sp, h_29, h_simd, h_0, h_3, h_4, h_5, h_6, h_11, h_12, h_13, h_14, h_15, h_17, h_18,
    h_19, h_20, h_22, h_23, h_24, h_25, h_26, h_28, h_30, hq1_lt, hq1, eq16, he1⟩
  refine Carbon.Reaches.mono_post (fun _ => Carbon.sepConj_mono_right _ ?_) (Carbon.Reaches.refl _ _ _)
  refine ex_intro rb' ?_; refine ex_intro q0 ?_; refine ex_intro q1 ?_; refine ex_intro s10_lo ?_
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  have eq10' : pair128 rb'.x15 s10_lo = a.l3.toNat * 0xfffffffffffff + a.l2.toNat * 0xfffffffffff +
      a.l4.toNat * 0xfffffeb35e51b := by rw [h_15]; exact eq10
  have eq11' : pair128 rb'.x11 rb'.x18 = a.l4.toNat * 0xfffffffffffff + a.l3.toNat * 0xfffffffffff := by
    rw [h_11, h_18]; exact eq11
  exact ⟨h_sp, h_29, h_simd.trans hM_simd, h_0, h_3, h_4, h_5,
    h_6.trans (hM_6.trans hr6), h_12.trans hM_12, h_13, h_14.trans hM_14, h_17,
    h_19, h_20, h_22, h_23, h_24.trans (hM_24.trans hr24), h_25.trans hM_25,
    h_26, h_28, h_30.trans hM_30, hq0_lt, hq1_lt, hq1, eq10', eq11', eq16, he0, he1⟩

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduceStage1
