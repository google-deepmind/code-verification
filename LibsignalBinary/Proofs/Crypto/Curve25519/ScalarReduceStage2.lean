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
import LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduceStage1

/-!
# Stage 2 (`0x2f8 -> 0x554`) & Full Pre-`black_box` Assembly of `Scalar::reduce` (`ScalarReduceStage2`)

Proves Stage-2 chunks `2a` (`0x2f8 -> 0x3b4`, `S17..S24`), `2b` (`0x3b4 -> 0x434`, `S25..S32`),
`3a` (`0x434 -> 0x4bc`, `S33..S41`), and `3b` (`0x4bc -> 0x554`, `S42..S44`, CIOS modular reduction
against `scalar52RModL`, and `u - edOrderL` limb chain), and composes Stages 1 + 2 (`0x01c -> 0x554`)
for `curve25519_dalek::scalar::Scalar::reduce` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduceStage2

open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Dfrac MachineRegs Reaches ReachesAt regsOwn ptsTo ptsToUninit ptsToU64 sepExists)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (edOrderL)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 pow2_260 scalar52Val Scalar52Bounded Scalar52Canonical
  scalar52RModL scalar52RModL_canonical rInvModL rInvModL_spec pow2_260_mod_L
  mul_lt_pow2_260_edOrderL_of_canonical_right
  pair128 pair128_adds_adc_cross pair128_ubfx20_lsl44
  pair128_extr52_lsr52 extr52_toNat_of_lt pair128_eq_mod52_add_div52
  cios_montgomery_mod_spec montgomery_out_eq_mod d2_sub_norm)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarPackBase (
  limbsFromBytes32 limbsFromBytes32_bounded lsl44_sub_eq_mul_mask44)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarUnpack (
  zext128_ofNatLT zext128_ofFin zext128_R0 zext128_R1 zext128_R2 zext128_R4
  zext128_L0 zext128_L1 zext128_L2)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduceStage1 (
  evalAddSub_w64_add_some pair128_mul_const apply_chunk close_chunk ex_intro
  mont_div52_exact mask52_lt bv64_ofFin_eq_ofNat bv128_ofFin_eq_ofNat
  SumLt104 scalar52_limbs_lt52 sumLt104_of_lt ub_lt adc_step104
  carry_lt_of_eq carry_lt_of_add_eq
  reduce_chunk0_reaches reduce_chunk1a_reaches reduce_chunk1b_reaches)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom)

private theorem adc_step104_cross {hi lo hi1 lo1 hi2 lo2 : BitVec 64} {A B k : Nat}
    (h1 : pair128 hi2 lo1 = A) (h2 : pair128 hi1 lo2 = B) [h : SumLt104 (A + B) k]
    (hs : (Arm64.AddWithCarry64 hi1 hi2 (Carbon.addPState lo1 lo2).c).1 = hi)
    (hk : k * 2 ^ 104 ≤ 2 ^ 128 := by decide)
    (hl : lo1 + lo2 = lo := by rfl) : pair128 hi lo = A + B := by
  rw [← hs, ← hl, pair128_adds_adc_cross _ _ _ _ (by rw [h1, h2]; exact Nat.lt_of_lt_of_le h.lt hk), h1, h2]

theorem reduce_out_eq_mod {a out : Scalar52}
    (hcan : Scalar52Canonical out)
    (hmod : (scalar52Val out * pow2_260) % edOrderL =
      (scalar52Val a * scalar52Val scalar52RModL) % edOrderL) :
    scalar52Val out = scalar52Val a % edOrderL := by
  have hmod' : (scalar52Val out * pow2_260) % edOrderL = (scalar52Val a * pow2_260) % edOrderL := by
    rw [hmod, ← pow2_260_mod_L, Nat.mul_mod_mod]
  obtain ⟨hrinv, _⟩ := montgomery_out_eq_mod hcan hmod'
  calc scalar52Val out
      = (scalar52Val a * pow2_260 * rInvModL) % edOrderL := hrinv
    _ = (scalar52Val a * (pow2_260 * rInvModL)) % edOrderL := by rw [Nat.mul_assoc]
    _ = (scalar52Val a * ((pow2_260 * rInvModL) % edOrderL)) % edOrderL := by rw [Nat.mul_mod_mod]
    _ = (scalar52Val a * 1) % edOrderL := by rw [rInvModL_spec]
    _ = scalar52Val a % edOrderL := by rw [Nat.mul_one]

/-! ### Chunk 2a (`0x2f8 -> 0x3b4`, 47 insns): `S17..S24` -/
set_option maxHeartbeats 400000 in
theorem reduce_chunk2a_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (a : Scalar52) (ha : Scalar52Bounded a)
    (_hsp : sp.toNat % 16 = 0) (_hsp_bound : 176 ≤ sp.toNat)
    {q1 : Nat} {w0 w1 s5_hi s5_lo s15_hi s15_lo s16_hi s16_lo : BitVec 64}
    (hr_sp : rb.sp = sp - 176#64) (hr_x29 : rb.x29 = sp - 176#64 + 80#64)
    (hr0 : rb.x0 = a.l2) (hr1 : rb.x1 = s15_hi) (hr2 : rb.x2 = s16_lo)
    (hr3 : rb.x3 = 0xfffffeb35e51b#64) (hr4 : rb.x4 = a.l2 * 0xf48bd6721e6ed#64)
    (hr5 : rb.x5 = w1 &&& 0x000f_ffff_ffff_ffff#64) (hr6 : rb.x6 = w0)
    (hr10 : rb.x10 = s16_hi) (hr12 : rb.x12 = a.l4)
    (hr13 : rb.x13 = (((a.l2.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64))
    (hr14 : rb.x14 = a.l3) (hr16 : rb.x16 = w1) (hr17 : rb.x17 = a.l2 * 0xfffffeb35e51b#64)
    (hr19 : rb.x19 = 0xdea2f79cd6581#64) (hr20 : rb.x20 = 0x2631a5cf5d3ed#64)
    (hr21 : rb.x21 = s15_lo) (hr22 : rb.x22 = 0x14def9#64)
    (hr23 : rb.x23 = 0xf48bd6721e6ed#64) (hr24 : rb.x24 = 0xfffffffffff#64)
    (hr25 : rb.x25 = s5_hi) (hr26 : rb.x26 = 0x51da312547e1b#64)
    (hr28 : rb.x28 = (w1 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64)
    (hq1_lt : q1 < 2 ^ 55) (hq1_def : pair128 s15_hi s15_lo / 2 ^ 52 = q1)
    (eq5 : pair128 s5_hi s5_lo = a.l2.toNat * 0x3bab5ac67e45a + a.l1.toNat * 0xfffffeb35e51b +
      a.l0.toNat * 0xfffffffffffff + a.l3.toNat * 0xf48bd6721e6ed)
    (eq16 : pair128 s16_hi s16_lo = a.l1.toNat * 0x3bab5ac67e45a + a.l0.toNat * 0xfffffeb35e51b +
      (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9) :
    ReachesAt onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x2f8#64)
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x3b4#64)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb ∗ ptsToU64 (sp - 176#64 + 8#64) .full s5_lo)
      (sepExists fun rb' => sepExists fun q2 : Nat => sepExists fun q3 : Nat =>
        ⌜rb'.sp = sp - 176#64 ∧ rb'.x29 = sp - 176#64 + 80#64 ∧ rb'.simd = rb.simd ∧
          rb'.x0 = (rb'.x13 &&& 0x000f_ffff_ffff_ffff#64) * 0x14def9#64 ∧
          rb'.x1 = (((a.l3.zeroExtend 128 * 0x3bab5ac67e45a#128) >>> 64).truncate 64) ∧
          rb'.x2 = (((a.l4.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64) ∧
          rb'.x3 = 0x3bab5ac67e45a#64 ∧
          rb'.x5 = a.l3 * 0x3bab5ac67e45a#64 ∧ rb'.x6 = w0 ∧
          rb'.x7 = a.l4 * 0xf48bd6721e6ed#64 ∧
          rb'.x8 = (((a.l2.zeroExtend 128 * 0xfffffeb35e51b#128) >>> 64).truncate 64) ∧
          rb'.x11 = rb.x11 ∧ rb'.x12 = a.l4 ∧ rb'.x15 = rb.x15 ∧ rb'.x16 = w1 ∧
          rb'.x17 = a.l2 * 0xfffffeb35e51b#64 ∧ rb'.x18 = rb.x18 ∧
          rb'.x19 = 0xdea2f79cd6581#64 ∧ rb'.x20 = 0x2631a5cf5d3ed#64 ∧
          rb'.x21 = rb'.x14 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb'.x22 = 0x14def9#64 ∧ rb'.x24 = 0xfffffffffff#64 ∧
          rb'.x25 = (rb'.x14 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 ∧
          rb'.x27 = (((rb'.x13 &&& 0x000f_ffff_ffff_ffff#64).zeroExtend 128 * 0x14def9#128) >>> 64).truncate 64 ∧
          rb'.x28 = 0x51da312547e1b#64 ∧ rb'.x30 = rb.x30 ∧
          q2 < 2 ^ 56 ∧ q3 < 2 ^ 56 ∧
          pair128 rb'.x4 rb'.x10 / 2 ^ 52 = q3 ∧
          q2 * 2 ^ 52 = a.l0.toNat * 0xfffffeb35e51b + a.l1.toNat * 0x3bab5ac67e45a +
            a.l2.toNat * 0xf48bd6721e6ed + (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 +
            (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q1 +
            (rb'.x13 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed ∧
          q3 * 2 ^ 52 = a.l2.toNat * 0x3bab5ac67e45a + a.l1.toNat * 0xfffffeb35e51b +
            a.l0.toNat * 0xfffffffffffff + a.l3.toNat * 0xf48bd6721e6ed +
            (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 +
            (rb'.x13 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q2 +
            (rb'.x14 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed⌝ ∗
        CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb' ∗ ptsToU64 (sp - 176#64 + 8#64) .full s5_lo) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27, rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *; subst rsp rx29 rx0 rx1 rx2 rx3 rx4 rx5 rx6 rx10 rx12 rx13 rx14 rx16 rx17 rx19 rx20 rx21 rx22 rx23 rx24 rx25 rx26 rx28
  sym_block to 0x30c; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_L1, zext128_ofNatLT, zext128_ofFin])
  generalize hs17_hi : (Arm64.AddWithCarry64 _ _ _).fst = s17_hi
  generalize hc1_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c1_lo
  sym_block to 0x32c; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_R2, zext128_L2, zext128_ofNatLT, zext128_ofFin]); generalize hs18_hi : (Arm64.AddWithCarry64 _ _ _).fst = s18_hi
  sym_block to 0x33c; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat])
  generalize hs19_hi : (Arm64.AddWithCarry64 _ _ _).fst = s19_hi
  generalize hw2 : (s16_lo + a.l2 * 0xf48bd6721e6ed#64 + (w1 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c1_lo) * 0x51da312547e1b#64 = w2
  sym_block to 0x360; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_R1, zext128_L0, zext128_L1, zext128_ofNatLT, zext128_ofFin]); generalize hs20_hi : (Arm64.AddWithCarry64 _ _ _).fst = s20_hi
  sym_block to 0x378; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_L2, zext128_ofNatLT, zext128_ofFin])
  generalize hs21_hi : (Arm64.AddWithCarry64 _ _ _).fst = s21_hi
  generalize hc2_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c2_lo
  sym_block to 0x384; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs22_hi : (Arm64.AddWithCarry64 _ _ _).fst = s22_hi
  sym_block to 0x390; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat])
  generalize hs23_hi : (Arm64.AddWithCarry64 _ _ _).fst = s23_hi
  generalize hw3 : (s5_lo + (w1 &&& 0x000f_ffff_ffff_ffff#64) * 0x14def9#64 + (w2 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c2_lo) * 0x51da312547e1b#64 = w3
  sym_block to 0x3b4; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_L0, zext128_R0, zext128_ofNatLT, zext128_ofFin]); generalize hs24_hi : (Arm64.AddWithCarry64 _ _ _).fst = s24_hi
  rcases scalar52_limbs_lt52 ha.toLimbs52 with ⟨_, _, _, _, _⟩
  have _ := sumLt104_of_lt hq1_lt
  have m20 := pair128_mul_const a.l2 0xf48bd6721e6ed#64 0xf48bd6721e6ed#128 0xf48bd6721e6ed zext128_R0 (by decide)
  have hm_n1_L1 := pair128_mul_const (w1 &&& 0x000f_ffff_ffff_ffff#64) 0xdea2f79cd6581#64 0xdea2f79cd6581#128 0xdea2f79cd6581 zext128_L1 (by decide)
  have hm_n1_L2 := pair128_mul_const (w1 &&& 0x000f_ffff_ffff_ffff#64) 0x14def9#64 0x14def9#128 0x14def9 zext128_L2 (by decide)
  have hm_n2_L0 := pair128_mul_const (w2 &&& 0x000f_ffff_ffff_ffff#64) 0x2631a5cf5d3ed#64 0x2631a5cf5d3ed#128 0x2631a5cf5d3ed zext128_L0 (by decide)
  have hm_n2_L1 := pair128_mul_const (w2 &&& 0x000f_ffff_ffff_ffff#64) 0xdea2f79cd6581#64 0xdea2f79cd6581#128 0xdea2f79cd6581 zext128_L1 (by decide)
  have hm_n3_L0 := pair128_mul_const (w3 &&& 0x000f_ffff_ffff_ffff#64) 0x2631a5cf5d3ed#64 0x2631a5cf5d3ed#128 0x2631a5cf5d3ed zext128_L0 (by decide)
  have hc1 : pair128 (s15_hi >>> 52) c1_lo = q1 := by rw [← hc1_lo, pair128_extr52_lsr52, hq1_def]
  have eq17 := adc_step104 eq16 m20 hs17_hi
  have eq18 := adc_step104 eq17 hm_n1_L1 hs18_hi
  have eq19_raw := adc_step104 eq18 hc1 hs19_hi
  have eq19 : pair128 s19_hi (s16_lo + a.l2 * 0xf48bd6721e6ed#64 +
      (w1 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c1_lo) =
      a.l0.toNat * 0xfffffeb35e51b + a.l1.toNat * 0x3bab5ac67e45a + a.l2.toNat * 0xf48bd6721e6ed +
      (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 +
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q1 := by rw [eq19_raw]; omega
  let s19_lo := s16_lo + a.l2 * 0xf48bd6721e6ed#64 + (w1 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c1_lo
  have eq20 := adc_step104 hm_n2_L0 eq19 hs20_hi
  generalize hq2 : pair128 s20_hi ((w2 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s19_lo) / 2 ^ 52 = q2
  have he2 : q2 * 2 ^ 52 = a.l0.toNat * 0xfffffeb35e51b + a.l1.toNat * 0x3bab5ac67e45a +
      a.l2.toNat * 0xf48bd6721e6ed + (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 +
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q1 +
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed := by
    rw [← hq2]
    have eq20_raw : pair128 s20_hi (((s19_lo * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s19_lo) =
        (((s19_lo * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed) + pair128 s19_hi s19_lo := by
      rw [hw2, eq20, ← eq19]
    have hd := mont_div52_exact eq20_raw; rw [hw2, eq19] at hd; exact hd
  have hq2_lt : q2 < 2 ^ 56 := carry_lt_of_eq he2
  have _ := sumLt104_of_lt hq2_lt
  have hc2 : pair128 (s20_hi >>> 52) c2_lo = q2 := by rw [← hq2, ← hc2_lo, pair128_extr52_lsr52]
  have eq21 := adc_step104 eq5 hm_n1_L2 hs21_hi
  have eq22 := adc_step104 eq21 hm_n2_L1 hs22_hi
  have eq23 := adc_step104 eq22 hc2 hs23_hi
  let s23_lo := s5_lo + (w1 &&& 0x000f_ffff_ffff_ffff#64) * 0x14def9#64 + (w2 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c2_lo
  have eq24 := adc_step104 hm_n3_L0 eq23 hs24_hi
  generalize hq3 : pair128 s24_hi ((w3 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s23_lo) / 2 ^ 52 = q3
  have he3 : q3 * 2 ^ 52 = a.l2.toNat * 0x3bab5ac67e45a + a.l1.toNat * 0xfffffeb35e51b +
      a.l0.toNat * 0xfffffffffffff + a.l3.toNat * 0xf48bd6721e6ed +
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 +
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q2 +
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed := by
    rw [← hq3]
    have eq24_raw : pair128 s24_hi (((s23_lo * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s23_lo) =
        (((s23_lo * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed) + pair128 s23_hi s23_lo := by
      rw [hw3, eq24, ← eq23]
    have hd := mont_div52_exact eq24_raw; rw [hw3, eq23] at hd; exact hd
  have hq3_lt : q3 < 2 ^ 56 := carry_lt_of_eq he3
  subst hw2 hw3
  refine close_chunk ?_
  refine Carbon.Entails.trans ?_ (Carbon.sepExists_intro _ q2)
  refine Carbon.Entails.trans ?_ (Carbon.sepExists_intro _ q3)
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hq2_lt, hq3_lt, hq3, he2, he3⟩

/-! ### Chunk 2b (`0x3b4 -> 0x434`, 32 insns): `S25..S32` -/
set_option maxHeartbeats 400000 in
theorem reduce_chunk2b_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (a : Scalar52) (ha : Scalar52Bounded a)
    (_hsp : sp.toNat % 16 = 0) (_hsp_bound : 176 ≤ sp.toNat)
    {q3 : Nat} {w0 w2 w3 s6_hi s6_lo s8_lo s24_hi s24_lo : BitVec 64}
    (hr_sp : rb.sp = sp - 176#64) (hr_x29 : rb.x29 = sp - 176#64 + 80#64)
    (hr0 : rb.x0 = (w2 &&& 0x000f_ffff_ffff_ffff#64) * 0x14def9#64)
    (hr1 : rb.x1 = (((a.l3.zeroExtend 128 * 0x3bab5ac67e45a#128) >>> 64).truncate 64))
    (hr2 : rb.x2 = (((a.l4.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64))
    (hr3 : rb.x3 = 0x3bab5ac67e45a#64) (hr4 : rb.x4 = s24_hi)
    (hr5 : rb.x5 = a.l3 * 0x3bab5ac67e45a#64) (hr6 : rb.x6 = w0)
    (hr7 : rb.x7 = a.l4 * 0xf48bd6721e6ed#64)
    (hr8 : rb.x8 = (((a.l2.zeroExtend 128 * 0xfffffeb35e51b#128) >>> 64).truncate 64))
    (hr10 : rb.x10 = s24_lo) (hr12 : rb.x12 = a.l4) (hr13 : rb.x13 = w2) (hr14 : rb.x14 = w3)
    (hr17 : rb.x17 = a.l2 * 0xfffffeb35e51b#64)
    (hr19 : rb.x19 = 0xdea2f79cd6581#64) (hr20 : rb.x20 = 0x2631a5cf5d3ed#64)
    (hr21 : rb.x21 = w3 &&& 0x000f_ffff_ffff_ffff#64) (hr22 : rb.x22 = 0x14def9#64)
    (hr24 : rb.x24 = 0xfffffffffff#64)
    (hr25 : rb.x25 = (w3 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64)
    (hr27 : rb.x27 = (((w2 &&& 0x000f_ffff_ffff_ffff#64).zeroExtend 128 * 0x14def9#128) >>> 64).truncate 64)
    (hr28 : rb.x28 = 0x51da312547e1b#64) (hr30 : rb.x30 = s6_hi)
    (hq3_lt : q3 < 2 ^ 56) (hq3_def : pair128 s24_hi s24_lo / 2 ^ 52 = q3)
    (eq6 : pair128 s6_hi s6_lo = a.l1.toNat * 0xfffffffffffff + a.l0.toNat * 0xfffffffffff) :
    ReachesAt onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x3b4#64)
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x434#64)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb ∗
        ptsToU64 (sp - 176#64 + 16#64) .full s6_lo ∗ ptsToU64 (sp - 176#64 + 40#64) .full s8_lo)
      (sepExists fun rb' => sepExists fun q4 : Nat =>
        ⌜rb'.sp = sp - 176#64 ∧ rb'.x29 = sp - 176#64 + 80#64 ∧ rb'.simd = rb.simd ∧
          rb'.x0 = a.l4 * 0x3bab5ac67e45a#64 ∧
          rb'.x1 = rb'.x9 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb'.x3 = s8_lo ∧
          rb'.x4 = (rb'.x9 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 ∧
          rb'.x5 = (((rb'.x9 &&& 0x000f_ffff_ffff_ffff#64).zeroExtend 128 * 0xdea2f79cd6581#128) >>> 64).truncate 64 ∧
          rb'.x6 = (((w3 &&& 0x000f_ffff_ffff_ffff#64).zeroExtend 128 * 0x14def9#128) >>> 64).truncate 64 ∧
          rb'.x7 = (w3 &&& 0x000f_ffff_ffff_ffff#64) * 0x14def9#64 ∧
          rb'.x11 = rb.x11 ∧ rb'.x12 = a.l4 ∧ rb'.x13 = w2 ∧ rb'.x14 = w3 ∧
          rb'.x15 = rb.x15 ∧ rb'.x16 = rb.x16 ∧
          rb'.x17 = (((a.l4.zeroExtend 128 * 0x3bab5ac67e45a#128) >>> 64).truncate 64) ∧
          rb'.x18 = rb.x18 ∧ rb'.x19 = 0xdea2f79cd6581#64 ∧ rb'.x20 = 0x2631a5cf5d3ed#64 ∧
          rb'.x22 = 0x14def9#64 ∧ rb'.x24 = 0xfffffffffff#64 ∧
          q4 < 2 ^ 56 ∧
          pair128 rb'.x8 rb'.x10 / 2 ^ 52 = q4 ∧
          q4 * 2 ^ 52 = a.l1.toNat * 0xfffffffffffff + a.l2.toNat * 0xfffffeb35e51b +
            (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
            a.l3.toNat * 0x3bab5ac67e45a + a.l0.toNat * 0xfffffffffff + a.l4.toNat * 0xf48bd6721e6ed +
            (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 +
            (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q3 +
            (rb'.x9 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed⌝ ∗
        CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb' ∗
        ptsToU64 (sp - 176#64 + 16#64) .full s6_lo ∗ ptsToU64 (sp - 176#64 + 40#64) .full s8_lo) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27, rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *; subst rsp rx29 rx0 rx1 rx2 rx3 rx4 rx5 rx6 rx7 rx8 rx10 rx12 rx13 rx14 rx17 rx19 rx20 rx21 rx22 rx24 rx25 rx27 rx28 rx30
  sym_block to 0x3cc; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat])
  generalize hs25_hi : (Arm64.AddWithCarry64 _ _ _).fst = s25_hi
  generalize hc3_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c3_lo
  sym_block to 0x3d8; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_L1, zext128_ofNatLT, zext128_ofFin]); generalize hs26_hi : (Arm64.AddWithCarry64 _ _ _).fst = s26_hi
  sym_block to 0x3e0; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs27_hi : (Arm64.AddWithCarry64 _ _ _).fst = s27_hi
  sym_block to 0x3ec; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs28_hi : (Arm64.AddWithCarry64 _ _ _).fst = s28_hi
  sym_block to 0x3f4; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs29_hi : (Arm64.AddWithCarry64 _ _ _).fst = s29_hi
  sym_block to 0x400; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs30_hi : (Arm64.AddWithCarry64 _ _ _).fst = s30_hi
  sym_block to 0x40c; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat])
  generalize hs31_hi : (Arm64.AddWithCarry64 _ _ _).fst = s31_hi
  generalize hw4 : (s6_lo + (w0 <<< 44) + a.l2 * 0xfffffeb35e51b#64 + a.l3 * 0x3bab5ac67e45a#64 +
    a.l4 * 0xf48bd6721e6ed#64 + (w2 &&& 0x000f_ffff_ffff_ffff#64) * 0x14def9#64 +
    (w3 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c3_lo) * 0x51da312547e1b#64 = w4
  sym_block to 0x434; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_R1, zext128_L2, zext128_L0, zext128_L1, zext128_ofNatLT, zext128_ofFin]); generalize hs32_hi : (Arm64.AddWithCarry64 _ _ _).fst = s32_hi
  rcases scalar52_limbs_lt52 ha.toLimbs52 with ⟨_, _, _, _, _⟩
  have _ := sumLt104_of_lt hq3_lt
  have h44 : (2 ^ 44 : Nat) = 0x100000000000 := by decide
  have hubfx0 := pair128_ubfx20_lsl44 w0; rw [h44] at hubfx0
  have m22 := pair128_mul_const a.l2 0xfffffeb35e51b#64 0xfffffeb35e51b#128 0xfffffeb35e51b zext128_R2 (by decide)
  have m31 := pair128_mul_const a.l3 0x3bab5ac67e45a#64 0x3bab5ac67e45a#128 0x3bab5ac67e45a zext128_R1 (by decide)
  have m40 := pair128_mul_const a.l4 0xf48bd6721e6ed#64 0xf48bd6721e6ed#128 0xf48bd6721e6ed zext128_R0 (by decide)
  have hm_n2_L2 := pair128_mul_const (w2 &&& 0x000f_ffff_ffff_ffff#64) 0x14def9#64 0x14def9#128 0x14def9 zext128_L2 (by decide)
  have hm_n3_L1 := pair128_mul_const (w3 &&& 0x000f_ffff_ffff_ffff#64) 0xdea2f79cd6581#64 0xdea2f79cd6581#128 0xdea2f79cd6581 zext128_L1 (by decide)
  have hm_n4_L0 := pair128_mul_const (w4 &&& 0x000f_ffff_ffff_ffff#64) 0x2631a5cf5d3ed#64 0x2631a5cf5d3ed#128 0x2631a5cf5d3ed zext128_L0 (by decide)
  have hc3 : pair128 (s24_hi >>> 52) c3_lo = q3 := by rw [← hc3_lo, pair128_extr52_lsr52, hq3_def]
  have eq25 := adc_step104 eq6 hubfx0 hs25_hi
  have eq26 := adc_step104 eq25 m22 hs26_hi
  have eq27 := adc_step104 eq26 m31 hs27_hi
  have eq28 := adc_step104 eq27 m40 hs28_hi
  have eq29 := adc_step104 eq28 hm_n2_L2 hs29_hi
  have eq30 := adc_step104 eq29 hm_n3_L1 hs30_hi
  have eq31_raw := adc_step104 eq30 hc3 hs31_hi
  have eq31 : pair128 s31_hi (s6_lo + (w0 <<< 44) + a.l2 * 0xfffffeb35e51b#64 +
      a.l3 * 0x3bab5ac67e45a#64 + a.l4 * 0xf48bd6721e6ed#64 +
      (w2 &&& 0x000f_ffff_ffff_ffff#64) * 0x14def9#64 +
      (w3 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c3_lo) =
      a.l1.toNat * 0xfffffffffffff + a.l2.toNat * 0xfffffeb35e51b +
      (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
      a.l3.toNat * 0x3bab5ac67e45a + a.l0.toNat * 0xfffffffffff + a.l4.toNat * 0xf48bd6721e6ed +
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 +
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q3 := by rw [eq31_raw]; omega
  let s31_lo := s6_lo + (w0 <<< 44) + a.l2 * 0xfffffeb35e51b#64 + a.l3 * 0x3bab5ac67e45a#64 +
    a.l4 * 0xf48bd6721e6ed#64 + (w2 &&& 0x000f_ffff_ffff_ffff#64) * 0x14def9#64 +
    (w3 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c3_lo
  have eq32 := adc_step104 hm_n4_L0 eq31 hs32_hi
  generalize hq4 : pair128 s32_hi ((w4 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s31_lo) / 2 ^ 52 = q4
  have he4 : q4 * 2 ^ 52 = a.l1.toNat * 0xfffffffffffff + a.l2.toNat * 0xfffffeb35e51b +
      (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
      a.l3.toNat * 0x3bab5ac67e45a + a.l0.toNat * 0xfffffffffff + a.l4.toNat * 0xf48bd6721e6ed +
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 +
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q3 +
      (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed := by
    rw [← hq4]
    have eq32_raw : pair128 s32_hi (((s31_lo * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s31_lo) =
        (((s31_lo * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed) + pair128 s31_hi s31_lo := by
      rw [hw4, eq32, ← eq31]
    have hd := mont_div52_exact eq32_raw; rw [hw4, eq31] at hd; exact hd
  have hq4_lt : q4 < 2 ^ 56 := carry_lt_of_eq he4
  subst hw4
  refine close_chunk ?_
  refine Carbon.Entails.trans ?_ (Carbon.sepExists_intro _ q4)
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, hq4_lt, hq4, he4⟩

/-! ### Chunk 3a (`0x434 -> 0x4bc`, 34 insns): `S33..S41` -/
set_option maxHeartbeats 400000 in
theorem reduce_chunk3a_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (a : Scalar52) (ha : Scalar52Bounded a)
    (_hsp : sp.toNat % 16 = 0) (_hsp_bound : 176 ≤ sp.toNat)
    {q4 : Nat} {w1 w2 w3 w4 s8_hi s8_lo s10_hi s10_lo s11_hi s11_lo s32_hi s32_lo : BitVec 64}
    (hr_sp : rb.sp = sp - 176#64) (hr_x29 : rb.x29 = sp - 176#64 + 80#64)
    (hr0 : rb.x0 = a.l4 * 0x3bab5ac67e45a#64)
    (hr1 : rb.x1 = w4 &&& 0x000f_ffff_ffff_ffff#64)
    (hr3 : rb.x3 = s8_lo)
    (hr4 : rb.x4 = (w4 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64)
    (hr5 : rb.x5 = (((w4 &&& 0x000f_ffff_ffff_ffff#64).zeroExtend 128 * 0xdea2f79cd6581#128) >>> 64).truncate 64)
    (hr6 : rb.x6 = (((w3 &&& 0x000f_ffff_ffff_ffff#64).zeroExtend 128 * 0x14def9#128) >>> 64).truncate 64)
    (hr7 : rb.x7 = (w3 &&& 0x000f_ffff_ffff_ffff#64) * 0x14def9#64)
    (hr8 : rb.x8 = s32_hi) (hr9 : rb.x9 = w4) (hr10 : rb.x10 = s32_lo)
    (hr11 : rb.x11 = s11_hi) (hr12 : rb.x12 = a.l4) (hr13 : rb.x13 = w2) (hr14 : rb.x14 = w3)
    (hr15 : rb.x15 = s10_hi) (hr16 : rb.x16 = w1)
    (hr17 : rb.x17 = (((a.l4.zeroExtend 128 * 0x3bab5ac67e45a#128) >>> 64).truncate 64))
    (hr18 : rb.x18 = s11_lo)
    (hr19 : rb.x19 = 0xdea2f79cd6581#64) (hr20 : rb.x20 = 0x2631a5cf5d3ed#64)
    (hr22 : rb.x22 = 0x14def9#64) (hr24 : rb.x24 = 0xfffffffffff#64)
    (hq4_lt : q4 < 2 ^ 56) (hq4_def : pair128 s32_hi s32_lo / 2 ^ 52 = q4)
    (eq8 : pair128 s8_hi s8_lo = a.l2.toNat * 0xfffffffffffff + a.l1.toNat * 0xfffffffffff +
      a.l3.toNat * 0xfffffeb35e51b)
    (eq10 : pair128 s10_hi s10_lo = a.l3.toNat * 0xfffffffffffff + a.l2.toNat * 0xfffffffffff +
      a.l4.toNat * 0xfffffeb35e51b)
    (eq11 : pair128 s11_hi s11_lo = a.l4.toNat * 0xfffffffffffff + a.l3.toNat * 0xfffffffffff) :
    ReachesAt onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x434#64)
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x4bc#64)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb ∗
        ptsToU64 (sp - 176#64 + 32#64) .full s8_hi ∗ ptsToU64 (sp - 176#64 + 48#64) .full s10_lo)
      (sepExists fun rb' => sepExists fun q5 : Nat => sepExists fun q6 : Nat =>
        ⌜rb'.sp = sp - 176#64 ∧ rb'.x29 = sp - 176#64 + 80#64 ∧ rb'.simd = rb.simd ∧
          rb'.x9 = w4 ∧ rb'.x12 = a.l4 ∧
          rb'.x16 = 0xfffd9ce5a30a2c13#64 ∧
          rb'.x19 = 0xdea2f79cd6581#64 ∧ rb'.x20 = 0x2631a5cf5d3ed#64 ∧
          rb'.x22 = 0x14def9#64 ∧ rb'.x24 = 0xfffffffffff#64 ∧
          rb'.x10.toNat < 2 ^ 52 ∧ (rb'.x13 &&& 0x000f_ffff_ffff_ffff#64).toNat < 2 ^ 52 ∧
          q5 < 2 ^ 56 ∧ q6 < 2 ^ 55 ∧
          pair128 rb'.x8 rb'.x13 / 2 ^ 52 = q6 ∧
          pair128 rb'.x11 rb'.x14 = a.l4.toNat * 0xfffffffffffff + a.l3.toNat * 0xfffffffffff +
            (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 ∧
          rb'.x10.toNat + q5 * 2 ^ 52 =
            a.l3.toNat * 0xfffffeb35e51b + a.l2.toNat * 0xfffffffffffff +
            a.l1.toNat * 0xfffffffffff + a.l4.toNat * 0x3bab5ac67e45a +
            (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
            (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 +
            (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q4 ∧
          (rb'.x13 &&& 0x000f_ffff_ffff_ffff#64).toNat + q6 * 2 ^ 52 =
            a.l2.toNat * 0xfffffffffff + a.l3.toNat * 0xfffffffffffff +
            a.l4.toNat * 0xfffffeb35e51b +
            (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
            (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 + q5⌝ ∗
        CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb' ∗
        ptsToU64 (sp - 176#64 + 32#64) .full s8_hi ∗ ptsToU64 (sp - 176#64 + 48#64) .full s10_lo) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27, rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *; subst rsp rx29 rx0 rx1 rx3 rx4 rx5 rx6 rx7 rx8 rx9 rx10 rx11 rx12 rx13 rx14 rx15 rx16 rx17 rx18 rx19 rx20 rx22 rx24
  sym_block to 0x44c; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat])
  generalize hs33_hi : (Arm64.AddWithCarry64 _ _ _).fst = s33_hi
  generalize hc4_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c4_lo
  sym_block to 0x458; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs34_hi : (Arm64.AddWithCarry64 _ _ _).fst = s34_hi
  sym_block to 0x460; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs35_hi : (Arm64.AddWithCarry64 _ _ _).fst = s35_hi
  sym_block to 0x46c; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_L2, zext128_ofNatLT, zext128_ofFin]); generalize hs36_hi : (Arm64.AddWithCarry64 _ _ _).fst = s36_hi
  sym_block to 0x478; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs37_hi : (Arm64.AddWithCarry64 _ _ _).fst = s37_hi
  sym_block to 0x48c; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat])
  generalize hs38_hi : (Arm64.AddWithCarry64 _ _ _).fst = s38_hi
  generalize hc5_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c5_lo
  sym_block to 0x4a0; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs39_hi : (Arm64.AddWithCarry64 _ _ _).fst = s39_hi
  sym_block to 0x4ac; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs40_hi : (Arm64.AddWithCarry64 _ _ _).fst = s40_hi
  sym_block to 0x4bc; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs41_hi : (Arm64.AddWithCarry64 _ _ _).fst = s41_hi
  rcases scalar52_limbs_lt52 ha.toLimbs52 with ⟨_, _, _, _, _⟩
  have _ := sumLt104_of_lt hq4_lt
  have h44 : (2 ^ 44 : Nat) = 0x100000000000 := by decide
  have hubfx1 := pair128_ubfx20_lsl44 w1; rw [h44] at hubfx1
  have hubfx2 := pair128_ubfx20_lsl44 w2; rw [h44] at hubfx2
  have hubfx3 := pair128_ubfx20_lsl44 w3; rw [h44] at hubfx3
  have m41 := pair128_mul_const a.l4 0x3bab5ac67e45a#64 0x3bab5ac67e45a#128 0x3bab5ac67e45a zext128_R1 (by decide)
  have hm_n3_L2 := pair128_mul_const (w3 &&& 0x000f_ffff_ffff_ffff#64) 0x14def9#64 0x14def9#128 0x14def9 zext128_L2 (by decide)
  have hm_n4_L1 := pair128_mul_const (w4 &&& 0x000f_ffff_ffff_ffff#64) 0xdea2f79cd6581#64 0xdea2f79cd6581#128 0xdea2f79cd6581 zext128_L1 (by decide)
  have hm_n4_L2 := pair128_mul_const (w4 &&& 0x000f_ffff_ffff_ffff#64) 0x14def9#64 0x14def9#128 0x14def9 zext128_L2 (by decide)
  have hc4 : pair128 (s32_hi >>> 52) c4_lo = q4 := by rw [← hc4_lo, pair128_extr52_lsr52, hq4_def]
  have eq33 := adc_step104 eq8 hubfx1 hs33_hi
  have eq34 := adc_step104 eq33 m41 hs34_hi
  have eq35 := adc_step104 eq34 hm_n3_L2 hs35_hi
  have eq36 := adc_step104 eq35 hm_n4_L1 hs36_hi
  have eq37 := adc_step104 eq36 hc4 hs37_hi
  let s37_lo := s8_lo + (w1 <<< 44) + a.l4 * 0x3bab5ac67e45a#64 +
    (w3 &&& 0x000f_ffff_ffff_ffff#64) * 0x14def9#64 +
    (w4 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c4_lo
  generalize hq5 : pair128 s37_hi s37_lo / 2 ^ 52 = q5
  have he5_raw : (s37_lo &&& 0x000f_ffff_ffff_ffff#64).toNat + q5 * 2 ^ 52 =
      a.l2.toNat * 0xfffffffffffff + a.l1.toNat * 0xfffffffffff + a.l3.toNat * 0xfffffeb35e51b +
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 + a.l4.toNat * 0x3bab5ac67e45a +
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 +
      (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q4 := by
    rw [← hq5]; exact (pair128_eq_mod52_add_div52 s37_hi s37_lo).symm.trans eq37
  have hq5_lt : q5 < 2 ^ 56 := carry_lt_of_add_eq he5_raw
  have he5 : (s37_lo &&& 0x000f_ffff_ffff_ffff#64).toNat + q5 * 2 ^ 52 =
      a.l3.toNat * 0xfffffeb35e51b + a.l2.toNat * 0xfffffffffffff +
      a.l1.toNat * 0xfffffffffff + a.l4.toNat * 0x3bab5ac67e45a +
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 +
      (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q4 := by
    rw [he5_raw]; omega
  have _ := sumLt104_of_lt hq5_lt
  have hc5 : pair128 (s37_hi >>> 52) c5_lo = q5 := by rw [← hq5, ← hc5_lo, pair128_extr52_lsr52]
  have eq38 := adc_step104 eq10 hubfx2 hs38_hi
  have eq39 := adc_step104 eq38 hm_n4_L2 hs39_hi
  have eq40 := adc_step104 eq39 hc5 hs40_hi
  let s40_lo := s10_lo + (w2 <<< 44) + (w4 &&& 0x000f_ffff_ffff_ffff#64) * 0x14def9#64 + c5_lo
  generalize hq6 : pair128 s40_hi s40_lo / 2 ^ 52 = q6
  have he6_raw : (s40_lo &&& 0x000f_ffff_ffff_ffff#64).toNat + q6 * 2 ^ 52 =
      a.l3.toNat * 0xfffffffffffff + a.l2.toNat * 0xfffffffffff + a.l4.toNat * 0xfffffeb35e51b +
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
      (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 + q5 := by
    rw [← hq6]; exact (pair128_eq_mod52_add_div52 s40_hi s40_lo).symm.trans eq40
  have hq6_lt : q6 < 2 ^ 55 := carry_lt_of_add_eq he6_raw
  have he6 : (s40_lo &&& 0x000f_ffff_ffff_ffff#64).toNat + q6 * 2 ^ 52 =
      a.l2.toNat * 0xfffffffffff + a.l3.toNat * 0xfffffffffffff + a.l4.toNat * 0xfffffeb35e51b +
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
      (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 + q5 := by
    rw [he6_raw]; omega
  have eq41 := adc_step104 eq11 hubfx3 hs41_hi
  refine close_chunk ?_
  refine ex_intro q5 ?_; refine ex_intro q6 ?_
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    mask52_lt _, mask52_lt _, hq5_lt, hq6_lt, hq6, eq41, he5, he6⟩

/-! ### Chunk 3b (`0x4bc -> 0x554`, 38 insns): `S42..S44`, CIOS Reduction, & `u - L` -/
set_option maxHeartbeats 400000 in
theorem reduce_chunk3b_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (a : Scalar52) (ha : Scalar52Bounded a)
    (_hsp : sp.toNat % 16 = 0) (_hsp_bound : 176 ≤ sp.toNat)
    {q0 q1 q2 q3 q4 q5 q6 : Nat}
    {raw4 w0 w1 w2 w3 w4 u0 s40_hi s40_lo s41_hi s41_lo : BitVec 64}
    (htr4_20 : raw4.truncate 20 = a.l4.truncate 20)
    (hr_sp : rb.sp = sp - 176#64) (hr_x29 : rb.x29 = sp - 176#64 + 80#64)
    (hr8 : rb.x8 = s40_hi) (hr9 : rb.x9 = w4) (hr10 : rb.x10 = u0)
    (hr11 : rb.x11 = s41_hi) (hr12 : rb.x12 = a.l4) (hr13 : rb.x13 = s40_lo)
    (hr14 : rb.x14 = s41_lo) (hr16 : rb.x16 = 0xfffd9ce5a30a2c13#64)
    (hr19 : rb.x19 = 0xdea2f79cd6581#64) (hr20 : rb.x20 = 0x2631a5cf5d3ed#64)
    (hr22 : rb.x22 = 0x14def9#64) (hr24 : rb.x24 = 0xfffffffffff#64)
    (hu0_lt : u0.toNat < 2 ^ 52)
    (hu1_lt : (s40_lo &&& 0x000f_ffff_ffff_ffff#64).toNat < 2 ^ 52)
    (hq6_lt : q6 < 2 ^ 55) (hq6_def : pair128 s40_hi s40_lo / 2 ^ 52 = q6)
    (eq41 : pair128 s41_hi s41_lo = a.l4.toNat * 0xfffffffffffff + a.l3.toNat * 0xfffffffffff +
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000)
    (he0 : q0 * 2 ^ 52 = a.l0.toNat * 0xf48bd6721e6ed +
      (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed)
    (he1 : q1 * 2 ^ 52 = a.l1.toNat * 0xf48bd6721e6ed + a.l0.toNat * 0x3bab5ac67e45a +
      (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q0 +
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed)
    (he2 : q2 * 2 ^ 52 = a.l0.toNat * 0xfffffeb35e51b + a.l1.toNat * 0x3bab5ac67e45a +
      a.l2.toNat * 0xf48bd6721e6ed +
      (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 +
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q1 +
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed)
    (he3 : q3 * 2 ^ 52 = a.l2.toNat * 0x3bab5ac67e45a + a.l1.toNat * 0xfffffeb35e51b +
      a.l0.toNat * 0xfffffffffffff + a.l3.toNat * 0xf48bd6721e6ed +
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 +
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q2 +
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed)
    (he4 : q4 * 2 ^ 52 = a.l1.toNat * 0xfffffffffffff + a.l2.toNat * 0xfffffeb35e51b +
      (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
      a.l3.toNat * 0x3bab5ac67e45a + a.l0.toNat * 0xfffffffffff + a.l4.toNat * 0xf48bd6721e6ed +
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 +
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q3 +
      (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed)
    (he5 : u0.toNat + q5 * 2 ^ 52 = a.l3.toNat * 0xfffffeb35e51b + a.l2.toNat * 0xfffffffffffff +
      a.l1.toNat * 0xfffffffffff + a.l4.toNat * 0x3bab5ac67e45a +
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 +
      (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q4)
    (he6 : (s40_lo &&& 0x000f_ffff_ffff_ffff#64).toNat + q6 * 2 ^ 52 =
      a.l2.toNat * 0xfffffffffff + a.l3.toNat * 0xfffffffffffff + a.l4.toNat * 0xfffffeb35e51b +
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
      (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x14def9 + q5) :
    ReachesAt onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x4bc#64)
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x554#64)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb ∗ ptsToU64 (sp - 176#64 + 64#64) .full raw4)
      (sepExists fun rb' => sepExists fun u : Scalar52 => sepExists fun d : Scalar52 =>
        ⌜rb'.sp = sp - 176#64 ∧ rb'.x29 = sp - 176#64 + 80#64 ∧ rb'.simd = rb.simd ∧
          rb'.x0 = d.l4 >>> 63 ∧
          rb'.x19 = 0xdea2f79cd6581#64 ∧ rb'.x20 = 0x2631a5cf5d3ed#64 ∧
          rb'.x21 = d.l0 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb'.x22 = 0x14def9#64 ∧ rb'.x23 = d.l4 ∧
          rb'.x24 = d.l3 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb'.x25 = d.l1 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb'.x26 = d.l2 &&& 0x000f_ffff_ffff_ffff#64 ∧
          u.l0.toNat < 2 ^ 52 ∧ u.l1.toNat < 2 ^ 52 ∧ u.l2.toNat < 2 ^ 52 ∧
          u.l3.toNat < 2 ^ 52 ∧ u.l4.toNat < 2 ^ 46 ∧ scalar52Val u < 2 * edOrderL ∧
          (scalar52Val u * pow2_260) % edOrderL =
            (scalar52Val a * scalar52Val scalar52RModL) % edOrderL ∧
          d.l0 = u.l0 + 0xfffd9ce5a30a2c13#64 ∧
          d.l1 = (u.l1 + d.l0.sshiftRight 63) + 0xfff215d086329a7f#64 ∧
          d.l2 = (u.l2 + d.l1.sshiftRight 63) + 0xffffffffffeb2107#64 ∧
          d.l3 = u.l3 + d.l2.sshiftRight 63 ∧
          d.l4 = (u.l4 + d.l3.sshiftRight 63) + 0xfffff00000000000#64⌝ ∗
        CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb' ∗ ptsToU64 (sp - 176#64 + 64#64) .full raw4) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27, rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *; subst rsp rx29 rx8 rx9 rx10 rx11 rx12 rx13 rx14 rx16 rx19 rx20 rx22 rx24
  have hsub4_44 := lsl44_sub_eq_mul_mask44 raw4 a.l4 htr4_20
  sym_block to 0x4e0; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat, zext128_R4, zext128_ofNatLT, zext128_ofFin])
  generalize hc6_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c6_lo
  generalize hs42_hi : (Arm64.AddWithCarry64 _ _ _).fst = s42_hi
  sym_block to 0x4fc; (conv in (regsOwn _) => simp only [bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]; rw [hsub4_44])
  sym_block to 0x51c; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat])
  generalize hs43_hi : (Arm64.AddWithCarry64 _ _ _).fst = s43_hi
  generalize hc7_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c7_lo
  sym_block to 0x52c; (conv in (regsOwn _) => simp only [evalAddSub_w64_add_some, bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat]); generalize hs44_hi : (Arm64.AddWithCarry64 _ _ _).fst = s44_hi
  sym_block to 0x554; (conv in (regsOwn _) => simp only [bv64_ofFin_eq_ofNat, bv128_ofFin_eq_ofNat])
  rcases scalar52_limbs_lt52 ha.toLimbs52 with ⟨_, _, _, _, _⟩
  have _ := sumLt104_of_lt hq6_lt
  have h44 : (2 ^ 44 : Nat) = 0x100000000000 := by decide
  have hubfx4 := pair128_ubfx20_lsl44 w4; rw [h44] at hubfx4
  have m44 := pair128_mul_const a.l4 0xfffffffffff#64 0xfffffffffff#128 0xfffffffffff zext128_R4 (by decide)
  have hc6 : pair128 (s40_hi >>> 52) c6_lo = q6 := by rw [← hc6_lo, pair128_extr52_lsr52, hq6_def]
  have eq42 := adc_step104 eq41 hc6 hs42_hi
  let s42_lo := s41_lo + c6_lo
  let u1 := s40_lo &&& 0x000f_ffff_ffff_ffff#64
  let u2 := s42_lo &&& 0x000f_ffff_ffff_ffff#64
  generalize hq7 : pair128 s42_hi s42_lo / 2 ^ 52 = q7
  have he7 : u2.toNat + q7 * 2 ^ 52 =
      a.l4.toNat * 0xfffffffffffff + a.l3.toNat * 0xfffffffffff +
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 + q6 := by
    rw [← hq7]; exact (pair128_eq_mod52_add_div52 s42_hi s42_lo).symm.trans eq42
  have hq7_lt : q7 < 2 ^ 55 := carry_lt_of_add_eq he7
  have _ := sumLt104_of_lt hq7_lt
  have hc7 : pair128 (s42_hi >>> 52) c7_lo = q7 := by rw [← hq7, ← hc7_lo, pair128_extr52_lsr52]
  have eq43 := adc_step104_cross m44 hubfx4 hs43_hi
  have eq44 := adc_step104 eq43 hc7 hs44_hi
  let s44_lo := a.l4 * 0xfffffffffff#64 + (w4 <<< 44) + c7_lo
  let u3 := s44_lo &&& 0x000f_ffff_ffff_ffff#64
  let u4 := (((s44_hi ++ s44_lo : BitVec 128) >>> 52).truncate 64)
  have hb_44 : a.l4.toNat * 0xfffffffffff + (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 + q7 < 2 ^ 116 :=
    ub_lt _
  have hu4_nat : u4.toNat = pair128 s44_hi s44_lo / 2 ^ 52 :=
    extr52_toNat_of_lt s44_hi s44_lo (by rw [eq44]; exact hb_44)
  have he8 : u3.toNat + u4.toNat * 2 ^ 52 =
      a.l4.toNat * 0xfffffffffff +
      (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 + q7 := by
    rw [hu4_nat, ← pair128_eq_mod52_add_div52 s44_hi s44_lo, eq44]
  have hab_lt := mul_lt_pow2_260_edOrderL_of_canonical_right ha.toLimbs52 scalar52RModL_canonical
  obtain ⟨hu4_lt, hU_lt, hmod⟩ :=
    cios_montgomery_mod_spec (a := a) (b := scalar52RModL)
      (mask52_lt w0) (mask52_lt w1) (mask52_lt w2) (mask52_lt w3) (mask52_lt w4)
      hab_lt he0 he1 he2 he3 he4 he5 he6 he7 he8
  let d0 := u0 + 0xfffd9ce5a30a2c13#64
  let d1 := (u1 + d0.sshiftRight 63) + 0xfff215d086329a7f#64
  let d2_raw := ((u2 + d1.sshiftRight 63) - 0x14d000#64) - 0xef9#64
  let d3 := u3 + d2_raw.sshiftRight 63
  let d4 := (u4 + d3.sshiftRight 63) + 0xfffff00000000000#64
  let u : Scalar52 := ⟨u0, u1, u2, u3, u4⟩
  let d : Scalar52 := ⟨d0, d1, d2_raw, d3, d4⟩
  refine close_chunk ?_
  refine ex_intro u ?_; refine ex_intro d ?_
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hu0_lt, hu1_lt, mask52_lt _, mask52_lt _, hu4_lt, hU_lt, hmod, rfl, rfl, d2_sub_norm _, rfl, rfl⟩

/-! ### Assembled Stages 1 + 2 (`0x01c -> 0x554`): Unpack + CIOS + `u - L` up to `black_box` -/
set_option maxHeartbeats 400000 in
theorem reduce_to_black_box_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp outPtr inPtr : BitVec 64) (dq : Dfrac)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
     b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (hsp : sp.toNat % 16 = 0) (hsp_bound : 176 ≤ sp.toNat) (hin_bnd : inPtr.toNat + 32 ≤ 2 ^ 64)
    (hr_sp : rb.sp = sp - 176#64) (hr0 : rb.x0 = outPtr) (hr1 : rb.x1 = inPtr) :
    let a := limbsFromBytes32 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                              b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    ReachesAt onExit
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x01c#64)
      (pl.atomAddr rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom.id + 0x554#64)
      (CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
        regsOwn rb ∗
        ptsToUninit (sp - 176#64) 8 ∗ ptsToUninit (sp - 176#64 + 8#64) 16 ∗
        ptsToUninit (sp - 176#64 + 24#64) 8 ∗ ptsToUninit (sp - 176#64 + 32#64) 16 ∗
        ptsToUninit (sp - 176#64 + 48#64) 16 ∗ ptsToUninit (sp - 176#64 + 64#64) 16 ∗
        ptsTo inPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                        b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31])
      (sepExists fun rb' => sepExists fun u : Scalar52 => sepExists fun d : Scalar52 =>
        sepExists fun st0 : BitVec 64 => sepExists fun st8 : BitVec 64 => sepExists fun st16 : BitVec 64 =>
        sepExists fun st24 : BitVec 64 => sepExists fun st32 : BitVec 64 => sepExists fun st40 : BitVec 64 =>
        sepExists fun st48 : BitVec 64 => sepExists fun st56 : BitVec 64 => sepExists fun st64 : BitVec 64 =>
          ⌜rb'.sp = sp - 176#64 ∧ rb'.x29 = sp - 176#64 + 80#64 ∧ rb'.simd = rb.simd ∧
            rb'.x0 = d.l4 >>> 63 ∧
            rb'.x19 = 0xdea2f79cd6581#64 ∧ rb'.x20 = 0x2631a5cf5d3ed#64 ∧
            rb'.x21 = d.l0 &&& 0x000f_ffff_ffff_ffff#64 ∧
            rb'.x22 = 0x14def9#64 ∧ rb'.x23 = d.l4 ∧
            rb'.x24 = d.l3 &&& 0x000f_ffff_ffff_ffff#64 ∧
            rb'.x25 = d.l1 &&& 0x000f_ffff_ffff_ffff#64 ∧
            rb'.x26 = d.l2 &&& 0x000f_ffff_ffff_ffff#64 ∧
            u.l0.toNat < 2 ^ 52 ∧ u.l1.toNat < 2 ^ 52 ∧ u.l2.toNat < 2 ^ 52 ∧
            u.l3.toNat < 2 ^ 52 ∧ u.l4.toNat < 2 ^ 46 ∧ scalar52Val u < 2 * edOrderL ∧
            (scalar52Val u * pow2_260) % edOrderL =
              (scalar52Val a * scalar52Val scalar52RModL) % edOrderL ∧
            d.l0 = u.l0 + 0xfffd9ce5a30a2c13#64 ∧
            d.l1 = (u.l1 + d.l0.sshiftRight 63) + 0xfff215d086329a7f#64 ∧
            d.l2 = (u.l2 + d.l1.sshiftRight 63) + 0xffffffffffeb2107#64 ∧
            d.l3 = u.l3 + d.l2.sshiftRight 63 ∧
            d.l4 = (u.l4 + d.l3.sshiftRight 63) + 0xfffff00000000000#64⌝ ∗
          CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar6reduceAtom pl ∗
          regsOwn rb' ∗
          ptsToU64 (sp - 176#64) .full st0 ∗ ptsToU64 (sp - 176#64 + 8#64) .full st8 ∗
          ptsToU64 (sp - 176#64 + 16#64) .full st16 ∗ ptsToU64 (sp - 176#64 + 24#64) .full st24 ∗
          ptsToU64 (sp - 176#64 + 32#64) .full st32 ∗ ptsToU64 (sp - 176#64 + 40#64) .full st40 ∗
          ptsToU64 (sp - 176#64 + 48#64) .full st48 ∗ ptsToU64 (sp - 176#64 + 56#64) .full st56 ∗
          ptsToU64 (sp - 176#64 + 64#64) .full st64 ∗ ptsToU64 (sp - 176#64 + 72#64) .full outPtr ∗
          ptsTo inPtr dq [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
                          b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) := by
  intro a; dsimp only [ReachesAt]
  have ha := limbsFromBytes32_bounded b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
                                      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
  refine apply_chunk (reduce_chunk0_reaches onExit pl rb sp outPtr inPtr dq
    b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31
    hsp hsp_bound hin_bnd hr_sp hr0 hr1)
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  sym_open_inv as ⟨rb0, raw0, raw2, raw4, s2_lo, st8_0, st16_0, st32_0, st40_0, st48_0,
    h0_sp, h0_29, h0_simd, htr0_20, htr2_12, htr2_20, htr4_12, htr4_20,
    h0_0, h0_2, h0_3, h0_4, h0_6, h0_8, h0_9, h0_10, h0_11, h0_12, h0_13, h0_14, h0_17, h0_18,
    h0_19, h0_20, h0_21, h0_24, h0_25, h0_26, h0_28, h0_30, eq1, eq2⟩
  refine apply_chunk (reduce_chunk1a_reaches onExit pl rb0 sp a ha hsp hsp_bound
    htr0_20 htr2_12 htr2_20 h0_sp h0_29 h0_0 h0_2 h0_3 h0_4 h0_6 h0_8 h0_9 h0_10 h0_11
    h0_12 h0_13 h0_14 h0_17 h0_18 h0_19 h0_20 h0_21 h0_24 h0_25 h0_26 h0_28 h0_30)
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  sym_open_inv as ⟨rb1a, s5_lo, s6_lo, s8_lo,
    h1a_sp, h1a_29, h1a_simd, h1a_0, h1a_1, h1a_2, h1a_3, h1a_4, h1a_6, h1a_7, h1a_10, h1a_12,
    h1a_13, h1a_14, h1a_15, h1a_18, h1a_19, h1a_20, h1a_22, h1a_24, h1a_26, h1a_27, h1a_28,
    eq5, eq6, eq8, eq9⟩
  have eq1' : pair128 rb1a.x7 rb1a.x22 = a.l1.toNat * 0xf48bd6721e6ed + a.l0.toNat * 0x3bab5ac67e45a := by
    rw [h1a_7, h1a_22]; exact eq1
  have eq2' : pair128 rb1a.x27 s2_lo = a.l1.toNat * 0x3bab5ac67e45a + a.l0.toNat * 0xfffffeb35e51b := by
    rw [h1a_27]; exact eq2
  refine apply_chunk (reduce_chunk1b_reaches onExit pl rb1a sp a ha hsp hsp_bound
    htr4_12 h1a_sp h1a_29 h1a_0 h1a_1 h1a_2 h1a_3 h1a_4 h1a_6 rfl rfl h1a_10 rfl h1a_12 h1a_13
    h1a_14 h1a_15 h1a_18 h1a_19 h1a_20 rfl rfl h1a_24 h1a_26 rfl h1a_28 eq1' eq2' eq9)
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  sym_open_inv as ⟨rb1b, q0, q1, s10_lo,
    h1b_sp, h1b_29, h1b_simd, h1b_0, h1b_3, h1b_4, h1b_5, h1b_6, h1b_12, h1b_13, h1b_14, h1b_17,
    h1b_19, h1b_20, h1b_22, h1b_23, h1b_24, h1b_25, h1b_26, h1b_28, h1b_30,
    hq0_lt, hq1_lt, hq1, eq10, eq11, eq16, he0, he1⟩
  have eq5' : pair128 rb1b.x25 s5_lo = a.l2.toNat * 0x3bab5ac67e45a + a.l1.toNat * 0xfffffeb35e51b +
      a.l0.toNat * 0xfffffffffffff + a.l3.toNat * 0xf48bd6721e6ed := by rw [h1b_25]; exact eq5
  have eq6' : pair128 rb1b.x30 s6_lo = a.l1.toNat * 0xfffffffffffff + a.l0.toNat * 0xfffffffffff := by
    rw [h1b_30]; exact eq6
  refine apply_chunk (reduce_chunk2a_reaches onExit pl rb1b sp a ha hsp hsp_bound
    h1b_sp h1b_29 h1b_0 rfl rfl h1b_3 h1b_4 h1b_5 h1b_6 rfl h1b_12 h1b_13 h1b_14 rfl h1b_17
    h1b_19 h1b_20 rfl h1b_22 h1b_23 h1b_24 rfl h1b_26 h1b_28 hq1_lt hq1 eq5' eq16)
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  sym_open_inv as ⟨rb2a, q2, q3,
    h2a_sp, h2a_29, h2a_simd, h2a_0, h2a_1, h2a_2, h2a_3, h2a_5, h2a_6, h2a_7, h2a_8,
    h2a_11, h2a_12, h2a_15, h2a_16, h2a_17, h2a_18, h2a_19, h2a_20, h2a_21, h2a_22, h2a_24,
    h2a_25, h2a_27, h2a_28, h2a_30, hq2_lt, hq3_lt, hq3, he2, he3⟩
  have eq6'' : pair128 rb2a.x30 s6_lo = a.l1.toNat * 0xfffffffffffff + a.l0.toNat * 0xfffffffffff := by
    rw [h2a_30]; exact eq6'
  refine apply_chunk (reduce_chunk2b_reaches onExit pl rb2a sp a ha hsp hsp_bound
    h2a_sp h2a_29 h2a_0 h2a_1 h2a_2 h2a_3 rfl h2a_5 h2a_6 h2a_7 h2a_8 rfl h2a_12 rfl rfl h2a_17
    h2a_19 h2a_20 h2a_21 h2a_22 h2a_24 h2a_25 h2a_27 h2a_28 rfl hq3_lt hq3 eq6'')
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  sym_open_inv as ⟨rb2b, q4,
    h2b_sp, h2b_29, h2b_simd, h2b_0, h2b_1, h2b_3, h2b_4, h2b_5, h2b_6, h2b_7,
    h2b_11, h2b_12, h2b_13, h2b_14, h2b_15, h2b_16, h2b_17, h2b_18, h2b_19, h2b_20, h2b_22, h2b_24,
    hq4_lt, hq4, he4⟩
  have eq10' : pair128 rb2b.x15 s10_lo = a.l3.toNat * 0xfffffffffffff + a.l2.toNat * 0xfffffffffff +
      a.l4.toNat * 0xfffffeb35e51b := by rw [h2b_15, h2a_15]; exact eq10
  have eq11' : pair128 rb2b.x11 rb2b.x18 = a.l4.toNat * 0xfffffffffffff + a.l3.toNat * 0xfffffffffff := by
    rw [h2b_11, h2a_11, h2b_18, h2a_18]; exact eq11
  refine apply_chunk (reduce_chunk3a_reaches onExit pl rb2b sp a ha hsp hsp_bound
    h2b_sp h2b_29 h2b_0 h2b_1 h2b_3 h2b_4 h2b_5 h2b_6 h2b_7 rfl rfl rfl
    rfl h2b_12 h2b_13 h2b_14 rfl (h2b_16.trans h2a_16) h2b_17 rfl h2b_19 h2b_20 h2b_22 h2b_24
    hq4_lt hq4 eq8 eq10' eq11')
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  sym_open_inv as ⟨rb3a, q5, q6,
    h3a_sp, h3a_29, h3a_simd, h3a_9, h3a_12, h3a_16, h3a_19, h3a_20, h3a_22, h3a_24,
    hu0_lt, hu1_lt, hq5_lt, hq6_lt, hq6, eq41, he5, he6⟩
  refine apply_chunk (reduce_chunk3b_reaches onExit pl rb3a sp a ha hsp hsp_bound
    htr4_20 h3a_sp h3a_29 rfl h3a_9 rfl rfl h3a_12 rfl rfl h3a_16 h3a_19 h3a_20 h3a_22 h3a_24
    hu0_lt hu1_lt hq6_lt hq6 eq41 he0 he1 he2 he3 he4 he5 he6)
    (by sep_cancel; exact Carbon.Entails.rfl) ?_
  sym_open_inv as ⟨rb3b, u, d,
    h3b_sp, h3b_29, h3b_simd, h3b_0, h3b_19, h3b_20, h3b_21, h3b_22, h3b_23, h3b_24, h3b_25, h3b_26,
    hu0, hu1, hu2, hu3, hu4, hU, hmod, hd0, hd1, hd2, hd3, hd4⟩
  refine Carbon.Reaches.mono_post (fun _ => Carbon.sepConj_mono_right _ ?_) (Carbon.Reaches.refl _ _ _)
  refine ex_intro rb3b ?_; refine ex_intro u ?_; refine ex_intro d ?_
  refine ex_intro s2_lo ?_; refine ex_intro s5_lo ?_; refine ex_intro s6_lo ?_
  refine ex_intro (a.l0 * 0xf48bd6721e6ed#64) ?_
  refine ex_intro rb1a.x8 ?_; refine ex_intro s8_lo ?_; refine ex_intro s10_lo ?_
  refine ex_intro (((a.l0.zeroExtend 128 * 0xf48bd6721e6ed#128) >>> 64).truncate 64) ?_
  refine ex_intro raw4 ?_
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  have hsimd : rb3b.simd = rb.simd := by
    rw [h3b_simd, h3a_simd, h2b_simd, h2a_simd, h1b_simd, h1a_simd, h0_simd]
  exact ⟨h3b_sp, h3b_29, hsimd, h3b_0, h3b_19, h3b_20, h3b_21, h3b_22, h3b_23, h3b_24, h3b_25, h3b_26,
    hu0, hu1, hu2, hu3, hu4, hU, hmod, hd0, hd1, hd2, hd3, hd4⟩

end LibsignalBinary.Proofs.Crypto.Curve25519.ScalarReduceStage2
