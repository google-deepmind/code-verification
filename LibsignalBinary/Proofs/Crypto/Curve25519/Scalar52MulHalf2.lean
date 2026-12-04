/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase -- proof-setup: allow-public-import
import ProofLib
import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq

/-!
# `Scalar52::mul` Second Half (`Scalar52MulHalf2`)

Proves `scalar52_mul_half2_ok : Scalar52MulHalf2Spec` (`+0x0494 .. ret`, `369` instructions) for
`curve25519_dalek::backend::serial::u64::scalar::Scalar52::mul`:
- Splits `+0x0494 .. ret` into 6 straight-line `ReachesAt` chunks before the second
  `subtle::black_box::<u8>` call at `+0x09dc`, plus a post-`black_box` epilogue chunk.
- Chunk 0 completes the first conditional subtraction via `condSubL_spec`, materializes
  `scalar52RR`, and computes the initial schoolbook products.
- Chunks 1–5 execute the 9-column CIOS Montgomery multiply by `scalar52RR` (`S1..S44`), close
  the modular equation via `cios_montgomery_mod_spec`, and compute the second `u - L`.
- The epilogue discharges the second `condSubL_spec`, cancels `R = 2^260` via `pow2_520_mod_L`
  and `rInvModL_spec`, stores the canonical limbs at `outPtr`, restores callee-saved registers,
  and frees the `0x110`-byte stack frame.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulHalf2

open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac Entails MachineRegs Reaches ReachesAt SepProp StackBelow
  ptsTo ptsToU64 ptsToUninit regsOwn sepExists
)
open Carbon.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Common (edOrderL)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  subtleBlackBoxU8Spec
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 pow2_260 scalar52Val scalar52Bytes scalar52PtsTo ptsTo_scalar52Bytes_eq
  Scalar52Limbs52 Scalar52Canonical scalar52RR scalar52RR_canonical
  rInvModL rInvModL_spec pow2_520_mod_L
  mul_lt_pow2_260_edOrderL_of_canonical_right
  pair128 bv64_and_mask52_toNat uxtb_uxtb_eq
  pair128_mul_umulh pair128_adds_adc pair128_adds_adc_cross pair128_adds_cinc
  pair128_ubfx20_lsl44 pair128_extr52_lsr52 extr52_toNat_of_lt pair128_eq_mod52_add_div52
  montgomery_limb_zero_mod52 cios_montgomery_mod_spec condSubL_spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase (
  scalar52MulAtom subtleBlackBoxAtom Scalar52MulPlacement Scalar52MulLoadedCtx
  scalar52MulSpec scalar52MulMidOff Scalar52MulMidState scalar52MulMidMem
  Scalar52MulHalf2Spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)

attribute [local simp] subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

private def L0_nat : Nat := 0x2631a5cf5d3ed
private def L1_nat : Nat := 0xdea2f79cd6581
private def L2_nat : Nat := 1367801
private def L4_nat : Nat := 0x100000000000
private abbrev L2_bv : BitVec 64 := 1367801#64
private abbrev L2_128 : BitVec 128 := 1367801#128

private theorem hL0_lt : L0_nat < 2 ^ 52 := by decide
private theorem hL1_lt : L1_nat < 2 ^ 52 := by decide
private theorem hL2_lt : L2_nat < 2 ^ 52 := by decide
private theorem hL4_lt : L4_nat < 2 ^ 52 := by decide
private theorem h44_eq : (2 ^ 44 : Nat) = L4_nat := by decide

private def RR0_nat : Nat := scalar52RR.l0.toNat
private def RR1_nat : Nat := scalar52RR.l1.toNat
private def RR2_nat : Nat := scalar52RR.l2.toNat
private def RR3_nat : Nat := scalar52RR.l3.toNat
private def RR4_nat : Nat := scalar52RR.l4.toNat

private theorem hRR0_lt : RR0_nat < 2 ^ 52 := by decide
private theorem hRR1_lt : RR1_nat < 2 ^ 52 := by decide
private theorem hRR2_lt : RR2_nat < 2 ^ 52 := by decide
private theorem hRR3_lt : RR3_nat < 2 ^ 52 := by decide
private theorem hRR4_lt : RR4_nat < 2 ^ 52 := by decide

private abbrev RR0_bv : BitVec 64 := 0x9d265e952d13b#64
private abbrev RR1_bv : BitVec 64 := 0xd63c715bea69f#64
private abbrev RR2_bv : BitVec 64 := 0x5be65cb687604#64
private abbrev RR3_bv : BitVec 64 := 0x3dceec73d217f#64
private abbrev RR4_bv : BitVec 64 := 0x009411b7c309a#64

private abbrev RR0_128 : BitVec 128 := 0x9d265e952d13b#128
private abbrev RR1_128 : BitVec 128 := 0xd63c715bea69f#128
private abbrev RR2_128 : BitVec 128 := 0x5be65cb687604#128
private abbrev RR3_128 : BitVec 128 := 0x3dceec73d217f#128
private abbrev RR4_128 : BitVec 128 := 0x009411b7c309a#128

private theorem ptsTo_pair64_split (p : BitVec 64) (dq : Dfrac) (x y : BitVec 64) :
    ptsTo p dq (Arm64.leBytes64 x ++ Arm64.leBytes64 y) =
      (ptsToU64 p dq x ∗ ptsToU64 (p + 8#64) dq y) := by
  have hlen : (Arm64.leBytes64 x).length = 8 := by simp [Arm64.leBytes64]
  rw [Carbon.ptsTo_append (by simp [Arm64.leBytes64]), hlen]; rfl

-- Non-`rfl` proof so `simp` emits an explicit rewrite rather than forcing kernel `whnf` on `evalAddSub`.
private theorem evalAddSub_w64_add_some (x y : BitVec 64) (c : Bool) :
    Arm64.evalAddSub Arm64.RegWidth.W64 Arm64.AddSubOp.ADD x y (some c) =
      ((Arm64.AddWithCarry64 x y c).1, none) := by
  cases c <;> rfl

private theorem w_L2_norm :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 57081#64) &&&
      0xffff_ffff_0000_ffff#64 ||| 1310720#64)) = L2_bv := by decide

private theorem pair128_mul_const (x c64 : BitVec 64) (c128 : BitVec 128) (cNat : Nat)
    (h128 : c64.zeroExtend 128 = c128 := by decide) (hNat : c64.toNat = cNat := by decide) :
    pair128 (((x.zeroExtend 128 * c128) >>> 64).truncate 64) (x * c64) = x.toNat * cNat := by
  rw [← h128, ← hNat]; exact pair128_mul_umulh x c64

private theorem adc_step {hi lo hi1 lo1 hi2 lo2 : BitVec 64} {A B : Nat}
    (h1 : pair128 hi1 lo1 = A) (h2 : pair128 hi2 lo2 = B) (hb : A + B < 2 ^ 128)
    (hs : (Arm64.AddWithCarry64 hi1 hi2 (Carbon.addPState lo1 lo2).c).1 = hi)
    (hl : lo1 + lo2 = lo := by rfl) : pair128 hi lo = A + B := by
  rw [← hs, ← hl, pair128_adds_adc _ _ _ _ (by rw [h1, h2]; exact hb), h1, h2]

private theorem adc_step_cross {hi lo hi1 lo1 hi2 lo2 : BitVec 64} {A B : Nat}
    (h1 : pair128 hi2 lo1 = A) (h2 : pair128 hi1 lo2 = B) (hb : A + B < 2 ^ 128)
    (hs : (Arm64.AddWithCarry64 hi1 hi2 (Carbon.addPState lo1 lo2).c).1 = hi)
    (hl : lo1 + lo2 = lo := by rfl) : pair128 hi lo = A + B := by
  rw [← hs, ← hl, pair128_adds_adc_cross _ _ _ _ (by rw [h1, h2]; exact hb), h1, h2]

private theorem cinc_step_decide {hi lo hi1 lo1 c : BitVec 64} {A C : Nat}
    (h1 : pair128 hi1 lo1 = A) (hc : c.toNat = C) (hb : A + C < 2 ^ 128)
    (hs : (if decide (lo1.toNat + c.toNat < 18446744073709551616) = true then hi1 else hi1 + 1#64) = hi)
    (hl : lo1 + c = lo := by rfl) : pair128 hi lo = A + C := by
  have hcc : decide (lo1.toNat + c.toNat < 18446744073709551616) =
      Arm64.ConditionHolds .CC (Carbon.addPState lo1 c) := by
    rw [Carbon.conditionHolds_CC_addPState]
  rw [← hs, ← hl, hcc, pair128_adds_cinc _ _ _ (by rw [h1, hc]; exact hb), h1, hc]

private theorem sp_ge_272_of_va_bound {sp : BitVec 64}
    (hva : (sp - 0x110#64).toNat + 0xa0 ≤ Arm64.USER_VA_LIMIT) : 0x110 ≤ sp.toNat := by
  have hsp := sp.isLt
  have hlim : Arm64.USER_VA_LIMIT = 2 ^ 48 := rfl
  rw [BitVec.toNat_sub, hlim] at hva
  have h110 : (0x110#64 : BitVec 64).toNat = 0x110 := by decide
  have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h48 : (2 ^ 48 : Nat) = 281474976710656 := by decide
  rw [h110, h64, h48] at hva
  omega

private theorem mul_RR_cancel_spec {a b m out : Scalar52}
    (hcan : Scalar52Canonical out)
    (hm_mod : (scalar52Val m * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL)
    (hmod2 : (scalar52Val out * pow2_260) % edOrderL =
      (scalar52Val m * scalar52Val scalar52RR) % edOrderL) :
    scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL := by
  have hout_R : (scalar52Val out * pow2_260) % edOrderL =
      ((scalar52Val a * scalar52Val b) * pow2_260) % edOrderL := by
    calc (scalar52Val out * pow2_260) % edOrderL
        = (scalar52Val m * scalar52Val scalar52RR) % edOrderL := hmod2
      _ = (scalar52Val m * ((pow2_260 * pow2_260) % edOrderL)) % edOrderL := by rw [← pow2_520_mod_L]
      _ = (scalar52Val m * (pow2_260 * pow2_260)) % edOrderL := by rw [Nat.mul_mod_mod]
      _ = ((scalar52Val m * pow2_260) * pow2_260) % edOrderL := by rw [Nat.mul_assoc]
      _ = (((scalar52Val m * pow2_260) % edOrderL) * pow2_260) % edOrderL := by rw [Nat.mod_mul_mod]
      _ = (((scalar52Val a * scalar52Val b) % edOrderL) * pow2_260) % edOrderL := by rw [hm_mod]
      _ = ((scalar52Val a * scalar52Val b) * pow2_260) % edOrderL := by rw [Nat.mod_mul_mod]
  calc scalar52Val out
      = scalar52Val out % edOrderL := (Nat.mod_eq_of_lt hcan.2).symm
    _ = (scalar52Val out * 1) % edOrderL := by rw [Nat.mul_one]
    _ = (scalar52Val out * ((pow2_260 * rInvModL) % edOrderL)) % edOrderL := by rw [rInvModL_spec]
    _ = (scalar52Val out * (pow2_260 * rInvModL)) % edOrderL := by rw [Nat.mul_mod_mod]
    _ = ((scalar52Val out * pow2_260) * rInvModL) % edOrderL := by rw [Nat.mul_assoc]
    _ = (((scalar52Val out * pow2_260) % edOrderL) * rInvModL) % edOrderL := by rw [Nat.mod_mul_mod]
    _ = ((((scalar52Val a * scalar52Val b) * pow2_260) % edOrderL) * rInvModL) % edOrderL := by rw [hout_R]
    _ = (((scalar52Val a * scalar52Val b) * pow2_260) * rInvModL) % edOrderL := by rw [Nat.mod_mul_mod]
    _ = ((scalar52Val a * scalar52Val b) * (pow2_260 * rInvModL)) % edOrderL := by rw [Nat.mul_assoc]
    _ = ((scalar52Val a * scalar52Val b) * ((pow2_260 * rInvModL) % edOrderL)) % edOrderL := by rw [Nat.mul_mod_mod]
    _ = ((scalar52Val a * scalar52Val b) * 1) % edOrderL := by rw [rInvModL_spec]
    _ = (scalar52Val a * scalar52Val b) % edOrderL := by rw [Nat.mul_one]

private theorem apply_chunk {onExit : ProcessOutcome → Prop} {pc midPc : BitVec 64}
    {P Q F Cur : SepProp} {post : BitVec 64 → SepProp}
    (hchunk : ReachesAt onExit pc midPc P Q) (hsplit : Cur ⊢ P ∗ F)
    (hcont : Reaches onExit midPc (Q ∗ F) post) : Reaches onExit pc Cur post :=
  ReachesAt.to_reaches (ReachesAt.conseq hsplit Entails.rfl (ReachesAt.frame F hchunk)) hcont

private theorem close_chunk {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {R : MachineRegs → SepProp}
    (hR : (ctx ∗ regsOwn rb ∗ rest) ⊢ R rb) :
    ReachesAt onExit pc pc (ctx ∗ regsOwn rb ∗ rest) (sepExists R) :=
  Reaches.mono_post
    (fun _ => Carbon.sepConj_mono_right _ (Entails.trans hR (Carbon.sepExists_intro R rb)))
    (Reaches.refl onExit pc (ctx ∗ regsOwn rb ∗ rest))

private theorem mont_div52_exact {hi0 lo0 hiS loS : BitVec 64}
    (heq : pair128 hiS loS =
      (((lo0 * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat) + pair128 hi0 lo0) :
    (pair128 hiS loS / 2 ^ 52) * 2 ^ 52 =
      pair128 hi0 lo0 + (((lo0 * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat) := by
  have hz : (pair128 hi0 lo0 +
      (((lo0 * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat)) % 2 ^ 52 = 0 :=
    montgomery_limb_zero_mod52 hi0 lo0
  have hcomm : pair128 hiS loS = pair128 hi0 lo0 +
      (((lo0 * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat) := by omega
  have hdvd := Nat.div_add_mod (pair128 hiS loS) (2 ^ 52)
  rw [hcomm] at hdvd ⊢; rw [hz, Nat.add_zero, Nat.mul_comm] at hdvd; exact hdvd

private theorem mul52_lt {x y : Nat} (hx : x < 2 ^ 52) (hy : y < 2 ^ 52) : x * y < 2 ^ 104 := by
  simpa [← Nat.pow_add] using Nat.mul_lt_mul'' hx hy

private theorem mask52_lt (w : BitVec 64) : (w &&& 0x000f_ffff_ffff_ffff#64).toNat < 2 ^ 52 := by
  rw [bv64_and_mask52_toNat]; exact Nat.mod_lt _ (by decide)

private theorem reorder_col2 {a b c d e f g : Nat} :
    (((((a + b) + c) + d) + e) + f) + g = b + a + d + c + e + f + g := by omega

private theorem reorder_col3 {a b c d e f g h : Nat} :
    ((((a + b + c + d) + e) + f) + g) + h = c + a + b + d + e + f + g + h := by omega

private theorem reorder_col4 {a b c d e f g h i j : Nat} :
    ((((((((a + b) + c) + d) + e) + f) + g) + h) + i) + j =
      a + d + c + e + b + f + g + h + i + j := by omega

private theorem reorder_col5 {a b c d e f g h : Nat} :
    ((((a + b + c + d) + e) + f) + g) + h = c + a + b + d + e + f + g + h := by omega

private theorem reorder_col6 {a b c d e f : Nat} :
    (((a + b + c) + d) + e) + f = b + a + c + d + e + f := by omega

private theorem calleeSaved_simd_eq {a b : MachineRegs} (h : Carbon.CalleeSavedPreserved a b) :
    b.simd.v8.truncate 64 = a.simd.v8.truncate 64 ∧
    b.simd.v9.truncate 64 = a.simd.v9.truncate 64 ∧
    b.simd.v10.truncate 64 = a.simd.v10.truncate 64 ∧
    b.simd.v11.truncate 64 = a.simd.v11.truncate 64 ∧
    b.simd.v12.truncate 64 = a.simd.v12.truncate 64 ∧
    b.simd.v13.truncate 64 = a.simd.v13.truncate 64 ∧
    b.simd.v14.truncate 64 = a.simd.v14.truncate 64 ∧
    b.simd.v15.truncate 64 = a.simd.v15.truncate 64 :=
  ⟨h.d8_eq, h.d9_eq, h.d10_eq, h.d11_eq, h.d12_eq, h.d13_eq, h.d14_eq, h.d15_eq⟩

private structure Mul2C0Vals where
  p00_hi : BitVec 64
  p10_lo : BitVec 64
  p02_lo : BitVec 64
  p02_hi : BitVec 64
  p11_lo : BitVec 64
  p11_hi : BitVec 64
  p03_lo : BitVec 64
  p03_hi : BitVec 64
  p12_hi : BitVec 64
  p04_lo : BitVec 64
  p04_hi : BitVec 64
  p13_lo : BitVec 64
  p13_hi : BitVec 64
  p14_lo : BitVec 64
  p14_hi : BitVec 64
  p23_lo : BitVec 64
  p23_hi : BitVec 64

/-! ### Chunk 0 (`+0x0494 -> +0x05d8`, 81 insns): 1st `condSubL`, `RR` Materialization, & Products -/

set_option maxHeartbeats 400000 in
private theorem mul2_chunk0_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (a b u d : Scalar52)
    (hsp : sp.toNat % 16 = 0)
    (hr_sp : rb.sp = sp - 0x110#64) (hr_x29 : rb.x29 = sp - 0x60#64)
    (hr0 : rb.x0 = d.l4 >>> 63)
    (hr19 : rb.x19 = d.l2 &&& 0x000f_ffff_ffff_ffff#64)
    (hr20 : rb.x20 = d.l0 &&& 0x000f_ffff_ffff_ffff#64)
    (hr21 : rb.x21 = d.l1 &&& 0x000f_ffff_ffff_ffff#64)
    (hr22 : rb.x22 = 0x2631a5cf5d3ed#64)
    (hr23 : rb.x23 = d.l3 &&& 0x000f_ffff_ffff_ffff#64)
    (hr24 : rb.x24 = d.l4)
    (hr25 : rb.x25 = 0xdea2f79cd6581#64)
    (hr28 : rb.x28 = L2_bv)
    (hu0 : u.l0.toNat < 2 ^ 52) (hu1 : u.l1.toNat < 2 ^ 52) (hu2 : u.l2.toNat < 2 ^ 52)
    (hu3 : u.l3.toNat < 2 ^ 52) (hu4 : u.l4.toNat < 2 ^ 46)
    (hU : scalar52Val u < 2 * edOrderL)
    (hmod : (scalar52Val u * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL)
    (hd0 : d.l0 = u.l0 + 0xfffd9ce5a30a2c13#64)
    (hd1 : d.l1 = (u.l1 + d.l0.sshiftRight 63) + 0xfff215d086329a7f#64)
    (hd2 : d.l2 = (u.l2 + d.l1.sshiftRight 63) + 0xffffffffffeb2107#64)
    (hd3 : d.l3 = u.l3 + d.l2.sshiftRight 63)
    (hd4 : d.l4 = (u.l4 + d.l3.sshiftRight 63) + 0xfffff00000000000#64) :
    ReachesAt onExit
      (pl.atomAddr scalar52MulAtom.id + 0x0494#64)
      (pl.atomAddr scalar52MulAtom.id + 0x05d8#64)
      (CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb ∗
        ptsToUninit (sp - 0x110#64 + 0x10#64) 16 ∗
        ptsToUninit (sp - 0x110#64 + 0x20#64) 16 ∗
        ptsToUninit (sp - 0x110#64 + 0x30#64) 16 ∗
        ptsToUninit (sp - 0x110#64 + 0x40#64) 16 ∗
        ptsToUninit (sp - 0x110#64 + 0x50#64) 16 ∗
        ptsToUninit (sp - 0x110#64 + 0x60#64) 16 ∗
        ptsToUninit (sp - 0x110#64 + 0x70#64) 8 ∗
        ptsToUninit (sp - 0x110#64 + 0x78#64) 16 ∗
        ptsToUninit (sp - 0x110#64 + 0x88#64) 8 ∗
        ptsToUninit (sp - 0x110#64 + 0x90#64) 16)
      (sepExists fun rb' => sepExists fun m : Scalar52 => sepExists fun v : Mul2C0Vals =>
        ⌜rb'.sp = sp - 0x110#64 ∧ rb'.x29 = sp - 0x60#64 ∧ rb'.simd = rb.simd ∧
          Scalar52Canonical m ∧
          (scalar52Val m * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL ∧
          rb'.x3 = RR3_bv ∧ rb'.x4 = m.l2 ∧ rb'.x8 = 0x51da312547e1b#64 ∧
          rb'.x11 = m.l4 ∧ rb'.x13 = RR4_bv ∧ rb'.x17 = m.l3 ∧
          rb'.x22 = RR2_bv ∧ rb'.x27 = RR1_bv ∧
          pair128 v.p00_hi rb'.x16 = m.l0.toNat * RR0_nat ∧
          pair128 rb'.x21 v.p10_lo = m.l1.toNat * RR0_nat ∧
          pair128 rb'.x1 rb'.x7 = m.l0.toNat * RR1_nat ∧
          pair128 v.p02_hi v.p02_lo = m.l0.toNat * RR2_nat ∧
          pair128 v.p11_hi v.p11_lo = m.l1.toNat * RR1_nat ∧
          pair128 v.p03_hi v.p03_lo = m.l0.toNat * RR3_nat ∧
          pair128 v.p12_hi rb'.x30 = m.l1.toNat * RR2_nat ∧
          pair128 rb'.x14 rb'.x10 = m.l2.toNat * RR1_nat ∧
          pair128 rb'.x15 rb'.x12 = m.l3.toNat * RR0_nat ∧
          pair128 v.p04_hi v.p04_lo = m.l0.toNat * RR4_nat ∧
          pair128 v.p13_hi v.p13_lo = m.l1.toNat * RR3_nat ∧
          pair128 v.p14_hi v.p14_lo = m.l1.toNat * RR4_nat ∧
          pair128 v.p23_hi v.p23_lo = m.l2.toNat * RR3_nat ∧
          pair128 rb'.x5 rb'.x18 = m.l3.toNat * RR2_nat⌝ ∗
        CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb' ∗
        ptsToU64 (sp - 0x110#64 + 0x10#64) .full v.p23_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x18#64) .full v.p23_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x20#64) .full v.p14_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x28#64) .full v.p14_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x30#64) .full v.p13_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x38#64) .full v.p13_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x40#64) .full v.p04_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x48#64) .full v.p04_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x50#64) .full v.p12_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x58#64) .full v.p03_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x60#64) .full v.p03_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x68#64) .full v.p11_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x70#64) .full v.p02_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x78#64) .full v.p11_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x80#64) .full v.p02_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x88#64) .full v.p00_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x90#64) .full v.p10_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x98#64) .full 0#64) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27,
    rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *
  subst rsp rx29 rx0 rx19 rx20 rx21 rx22 rx23 rx24 rx25 rx28
  sym_block to 0x04d4
  generalize hm0 : (((d.l0 &&& 0x000f_ffff_ffff_ffff#64) + _) &&& 0x000f_ffff_ffff_ffff#64) = m0
  sym_block to 0x04f8
  generalize hm1 : ((_ + (d.l1 &&& 0x000f_ffff_ffff_ffff#64)) &&& 0x000f_ffff_ffff_ffff#64) = m1
  sym_block to 0x0558
  sym_block to 0x0590
  generalize hm2 : ((((d.l2 &&& 0x000f_ffff_ffff_ffff#64) + _) + _) &&& 0x000f_ffff_ffff_ffff#64) = m2
  sym_block to 0x0598
  generalize hm3 : (((d.l3 &&& 0x000f_ffff_ffff_ffff#64) + _) &&& 0x000f_ffff_ffff_ffff#64) = m3
  sym_block to 0x05c0
  generalize hm4 : (((d.l4 + _) + _) &&& 0x000f_ffff_ffff_ffff#64) = m4
  sym_block to 0x05d8
  simp only [ptsTo_pair64_split, BitVec.add_assoc]
  let mask := 0#64 - (((d.l4 >>> 63).truncate 8).zeroExtend 64)
  let s0 := (d.l0 &&& 0x000f_ffff_ffff_ffff#64) + (mask &&& 0x2631a5cf5d3ed#64)
  let s1 := (mask &&& 0xdea2f79cd6581#64) + (s0 >>> 52) + (d.l1 &&& 0x000f_ffff_ffff_ffff#64)
  let s2 := ((d.l2 &&& 0x000f_ffff_ffff_ffff#64) + (mask &&& L2_bv)) + (s1 >>> 52)
  let s3 := (d.l3 &&& 0x000f_ffff_ffff_ffff#64) + (s2 >>> 52)
  let s4 := (d.l4 + (mask &&& 0x100000000000#64)) + (s3 >>> 52)
  let m : Scalar52 := ⟨m0, m1, m2, m3, m4⟩
  have hm_def : m = {
      l0 := s0 &&& 0x000f_ffff_ffff_ffff#64, l1 := s1 &&& 0x000f_ffff_ffff_ffff#64,
      l2 := s2 &&& 0x000f_ffff_ffff_ffff#64, l3 := s3 &&& 0x000f_ffff_ffff_ffff#64,
      l4 := s4 &&& 0x000f_ffff_ffff_ffff#64 } := by
    subst hm0 hm1 hm2 hm3 hm4; rfl
  obtain ⟨hm_can, hm_eq, _, _, _, _, _⟩ :=
    condSubL_spec hu0 hu1 hu2 hu3 hu4 hU hd0 hd1 hd2 hd3 hd4
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (out := m) hm_def
  have hm_mod : (scalar52Val m * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL := by
    rw [hm_eq, Nat.mod_mul_mod, hmod]
  let vals : Mul2C0Vals := {
    p00_hi := (((m0.zeroExtend 128 * RR0_128) >>> 64).truncate 64)
    p10_lo := m1 * RR0_bv
    p02_lo := m0 * RR2_bv
    p02_hi := (((m0.zeroExtend 128 * RR2_128) >>> 64).truncate 64)
    p11_lo := m1 * RR1_bv
    p11_hi := (((m1.zeroExtend 128 * RR1_128) >>> 64).truncate 64)
    p03_lo := m0 * RR3_bv
    p03_hi := (((m0.zeroExtend 128 * RR3_128) >>> 64).truncate 64)
    p12_hi := (((m1.zeroExtend 128 * RR2_128) >>> 64).truncate 64)
    p04_lo := m0 * RR4_bv
    p04_hi := (((m0.zeroExtend 128 * RR4_128) >>> 64).truncate 64)
    p13_lo := m1 * RR3_bv
    p13_hi := (((m1.zeroExtend 128 * RR3_128) >>> 64).truncate 64)
    p14_lo := m1 * RR4_bv
    p14_hi := (((m1.zeroExtend 128 * RR4_128) >>> 64).truncate 64)
    p23_lo := m2 * RR3_bv
    p23_hi := (((m2.zeroExtend 128 * RR3_128) >>> 64).truncate 64)
  }
  refine close_chunk ?_
  refine Entails.trans ?_ (Carbon.sepExists_intro _ m)
  refine Entails.trans ?_ (Carbon.sepExists_intro _ vals)
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, hm_can, hm_mod, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    pair128_mul_const m0 RR0_bv RR0_128 RR0_nat,
    pair128_mul_const m1 RR0_bv RR0_128 RR0_nat,
    pair128_mul_const m0 RR1_bv RR1_128 RR1_nat,
    pair128_mul_const m0 RR2_bv RR2_128 RR2_nat,
    pair128_mul_const m1 RR1_bv RR1_128 RR1_nat,
    pair128_mul_const m0 RR3_bv RR3_128 RR3_nat,
    pair128_mul_const m1 RR2_bv RR2_128 RR2_nat,
    pair128_mul_const m2 RR1_bv RR1_128 RR1_nat,
    pair128_mul_const m3 RR0_bv RR0_128 RR0_nat,
    pair128_mul_const m0 RR4_bv RR4_128 RR4_nat,
    pair128_mul_const m1 RR3_bv RR3_128 RR3_nat,
    pair128_mul_const m1 RR4_bv RR4_128 RR4_nat,
    pair128_mul_const m2 RR3_bv RR3_128 RR3_nat,
    pair128_mul_const m3 RR2_bv RR2_128 RR2_nat⟩

private structure Mul2C1Vals where
  s2_hi : BitVec 64
  s2_lo : BitVec 64
  s5_hi : BitVec 64
  s5_lo : BitVec 64
  s6_hi : BitVec 64
  s6_lo : BitVec 64

/-! ### Chunk 1 (`+0x05d8 -> +0x06c0`, 58 insns): `w0`, `n0`, & Pre-Sums `S1..S9` -/

set_option maxHeartbeats 400000 in
private theorem mul2_chunk1_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (m : Scalar52) (hm : Scalar52Limbs52 m)
    (hsp : sp.toNat % 16 = 0)
    {p00_lo p10_hi p10_lo p01_hi p01_lo p02_hi p02_lo p11_hi p11_lo
     p03_hi p03_lo p12_hi p12_lo p21_hi p21_lo p30_hi p30_lo
     p04_hi p04_lo p13_hi p13_lo p14_hi p14_lo p23_hi p23_lo p32_hi p32_lo : BitVec 64}
    (hr_sp : rb.sp = sp - 0x110#64) (hr_x29 : rb.x29 = sp - 0x60#64)
    (hr1 : rb.x1 = p01_hi) (hr3 : rb.x3 = RR3_bv) (hr4 : rb.x4 = m.l2)
    (hr5 : rb.x5 = p32_hi) (hr7 : rb.x7 = p01_lo) (hr8 : rb.x8 = 0x51da312547e1b#64)
    (hr10 : rb.x10 = p21_lo) (hr11 : rb.x11 = m.l4) (hr12 : rb.x12 = p30_lo)
    (hr13 : rb.x13 = RR4_bv) (hr14 : rb.x14 = p21_hi) (hr15 : rb.x15 = p30_hi)
    (hr16 : rb.x16 = p00_lo) (hr17 : rb.x17 = m.l3) (hr18 : rb.x18 = p32_lo)
    (hr21 : rb.x21 = p10_hi) (hr22 : rb.x22 = RR2_bv) (hr27 : rb.x27 = RR1_bv)
    (hr30 : rb.x30 = p12_lo)
    (hp10 : pair128 p10_hi p10_lo = m.l1.toNat * RR0_nat)
    (hp01 : pair128 p01_hi p01_lo = m.l0.toNat * RR1_nat)
    (hp02 : pair128 p02_hi p02_lo = m.l0.toNat * RR2_nat)
    (hp11 : pair128 p11_hi p11_lo = m.l1.toNat * RR1_nat)
    (hp03 : pair128 p03_hi p03_lo = m.l0.toNat * RR3_nat)
    (hp12 : pair128 p12_hi p12_lo = m.l1.toNat * RR2_nat)
    (hp21 : pair128 p21_hi p21_lo = m.l2.toNat * RR1_nat)
    (hp30 : pair128 p30_hi p30_lo = m.l3.toNat * RR0_nat)
    (hp04 : pair128 p04_hi p04_lo = m.l0.toNat * RR4_nat)
    (hp13 : pair128 p13_hi p13_lo = m.l1.toNat * RR3_nat)
    (hp14 : pair128 p14_hi p14_lo = m.l1.toNat * RR4_nat)
    (hp23 : pair128 p23_hi p23_lo = m.l2.toNat * RR3_nat)
    (hp32 : pair128 p32_hi p32_lo = m.l3.toNat * RR2_nat) :
    ReachesAt onExit
      (pl.atomAddr scalar52MulAtom.id + 0x05d8#64)
      (pl.atomAddr scalar52MulAtom.id + 0x06c0#64)
      (CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb ∗
        ptsToUninit (sp - 0x110#64) 8 ∗
        ptsToUninit (sp - 0x110#64 + 0x08#64) 8 ∗
        ptsToU64 (sp - 0x110#64 + 0x10#64) .full p23_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x18#64) .full p23_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x20#64) .full p14_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x28#64) .full p14_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x30#64) .full p13_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x38#64) .full p13_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x40#64) .full p04_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x48#64) .full p04_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x50#64) .full p12_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x58#64) .full p03_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x60#64) .full p03_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x68#64) .full p11_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x70#64) .full p02_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x78#64) .full p11_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x80#64) .full p02_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x90#64) .full p10_lo)
      (sepExists fun rb' => sepExists fun c1 : Mul2C1Vals =>
        ⌜rb'.sp = sp - 0x110#64 ∧ rb'.x29 = sp - 0x60#64 ∧ rb'.simd = rb.simd ∧
          rb'.x4 = m.l2 ∧ rb'.x9 = 0x2631a5cf5d3ed#64 ∧
          rb'.x10 = rb'.x12 * 0x2631a5cf5d3ed#64 ∧ rb'.x11 = m.l4 ∧
          rb'.x12 = rb'.x25 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb'.x16 = p00_lo ∧ rb'.x17 = m.l3 ∧ rb'.x22 = RR2_bv ∧
          rb'.x25 = p00_lo * 0x51da312547e1b#64 ∧ rb'.x27 = RR1_bv ∧
          rb'.x30 = 0x2631a5cf5d3ed#64 ∧
          pair128 rb'.x21 rb'.x7 = m.l1.toNat * RR0_nat + m.l0.toNat * RR1_nat ∧
          pair128 c1.s2_hi c1.s2_lo = m.l1.toNat * RR1_nat + m.l0.toNat * RR2_nat ∧
          pair128 c1.s5_hi c1.s5_lo = m.l1.toNat * RR2_nat + m.l0.toNat * RR3_nat +
            m.l2.toNat * RR1_nat + m.l3.toNat * RR0_nat ∧
          pair128 c1.s6_hi c1.s6_lo = m.l1.toNat * RR3_nat + m.l0.toNat * RR4_nat ∧
          pair128 rb'.x2 rb'.x18 = m.l2.toNat * RR3_nat + m.l1.toNat * RR4_nat +
            m.l3.toNat * RR2_nat + m.l4.toNat * RR1_nat ∧
          pair128 rb'.x28 rb'.x23 = m.l3.toNat * RR3_nat ∧
          pair128 rb'.x20 rb'.x0 = m.l2.toNat * RR4_nat ∧
          pair128 rb'.x19 rb'.x6 = m.l4.toNat * RR2_nat ∧
          pair128 rb'.x26 rb'.x24 = m.l4.toNat * RR3_nat ∧
          pair128 rb'.x1 rb'.x13 = m.l3.toNat * RR4_nat⌝ ∗
        CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb' ∗
        ptsToU64 (sp - 0x110#64) .full c1.s2_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x08#64) .full c1.s2_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x10#64) .full p23_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x18#64) .full p23_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x20#64) .full p14_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x28#64) .full p14_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x30#64) .full p13_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x38#64) .full p13_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x40#64) .full p04_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x48#64) .full p04_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x50#64) .full p12_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x58#64) .full p03_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x60#64) .full c1.s5_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x68#64) .full c1.s5_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x70#64) .full c1.s6_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x78#64) .full c1.s6_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x80#64) .full p02_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x90#64) .full p10_lo) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27,
    rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *
  subst rsp rx29 rx1 rx3 rx4 rx5 rx7 rx8 rx10 rx11 rx12 rx13 rx14 rx15 rx16 rx17 rx18
    rx21 rx22 rx27 rx30
  sym_block to 0x05ec; simp only [evalAddSub_w64_add_some]; generalize hs1_hi : (Arm64.AddWithCarry64 _ _ _).fst = s1_hi
  sym_block to 0x0608; simp only [evalAddSub_w64_add_some]; generalize hs2_hi : (Arm64.AddWithCarry64 _ _ _).fst = s2_hi
  sym_block to 0x062c; simp only [evalAddSub_w64_add_some]; generalize hs3_hi : (Arm64.AddWithCarry64 _ _ _).fst = s3_hi
  sym_block to 0x0638; simp only [evalAddSub_w64_add_some]; generalize hs4_hi : (Arm64.AddWithCarry64 _ _ _).fst = s4_hi
  sym_block to 0x0648; simp only [evalAddSub_w64_add_some]; generalize hs5_hi : (Arm64.AddWithCarry64 _ _ _).fst = s5_hi
  sym_block to 0x0680; simp only [evalAddSub_w64_add_some]; generalize hs6_hi : (Arm64.AddWithCarry64 _ _ _).fst = s6_hi
  sym_block to 0x06a8; simp only [evalAddSub_w64_add_some]; generalize hs7_hi : (Arm64.AddWithCarry64 _ _ _).fst = s7_hi
  sym_block to 0x06b4; simp only [evalAddSub_w64_add_some]; generalize hs8_hi : (Arm64.AddWithCarry64 _ _ _).fst = s8_hi
  sym_block to 0x06c0; simp only [evalAddSub_w64_add_some]; generalize hs9_hi : (Arm64.AddWithCarry64 _ _ _).fst = s9_hi
  rcases hm with ⟨hm0, hm1, hm2, hm3, hm4⟩
  have h104 : (2 ^ 104 : Nat) = 20282409603651670423947251286016 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  have h52 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have b10 := mul52_lt hm1 hRR0_lt
  have b01 := mul52_lt hm0 hRR1_lt
  have b11 := mul52_lt hm1 hRR1_lt
  have b02 := mul52_lt hm0 hRR2_lt
  have b12 := mul52_lt hm1 hRR2_lt
  have b03 := mul52_lt hm0 hRR3_lt
  have b21 := mul52_lt hm2 hRR1_lt
  have b30 := mul52_lt hm3 hRR0_lt
  have b13 := mul52_lt hm1 hRR3_lt
  have b04 := mul52_lt hm0 hRR4_lt
  have b23 := mul52_lt hm2 hRR3_lt
  have b14 := mul52_lt hm1 hRR4_lt
  have b32 := mul52_lt hm3 hRR2_lt
  have b41 := mul52_lt hm4 hRR1_lt
  have eq1 := adc_step hp10 hp01 (by omega) hs1_hi
  have eq2 := adc_step hp11 hp02 (by omega) hs2_hi
  have eq3 := adc_step hp12 hp03 (by omega) hs3_hi
  have eq4 := adc_step eq3 hp21 (by omega) hs4_hi
  have eq5 := adc_step eq4 hp30 (by omega) hs5_hi
  have eq6 := adc_step hp13 hp04 (by omega) hs6_hi
  have eq7 := adc_step hp23 hp14 (by omega) hs7_hi
  have eq8 := adc_step eq7 hp32 (by omega) hs8_hi
  have hm_41 := pair128_mul_const m.l4 RR1_bv RR1_128 RR1_nat
  have eq9 := adc_step eq8 hm_41 (by omega) hs9_hi
  let c1 : Mul2C1Vals := {
    s2_hi := s2_hi, s2_lo := p11_lo + p02_lo
    s5_hi := s5_hi, s5_lo := p12_lo + p03_lo + p21_lo + p30_lo
    s6_hi := s6_hi, s6_lo := p13_lo + p04_lo
  }
  refine close_chunk ?_
  refine Entails.trans ?_ (Carbon.sepExists_intro _ c1)
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    eq1, eq2, eq5, eq6, eq9,
    pair128_mul_const m.l3 RR3_bv RR3_128 RR3_nat,
    pair128_mul_const m.l2 RR4_bv RR4_128 RR4_nat,
    pair128_mul_const m.l4 RR2_bv RR2_128 RR2_nat,
    pair128_mul_const m.l4 RR3_bv RR3_128 RR3_nat,
    pair128_mul_const m.l3 RR4_bv RR4_128 RR4_nat⟩

/-! ### Chunk 2 (`+0x06c0 -> +0x0788`, 50 insns): Pre-Sums `S10..S12` & CIOS Cols 0..1 (`S13..S16`) -/

set_option maxHeartbeats 400000 in
private theorem mul2_chunk2_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (m : Scalar52) (hm : Scalar52Limbs52 m)
    {p00_hi p00_lo s1_hi s1_lo p33_hi p33_lo p24_hi p24_lo p42_hi p42_lo
     p43_hi p43_lo p34_hi p34_lo w0 st80 st90 : BitVec 64}
    (hr_sp : rb.sp = sp - 0x110#64) (hr_x29 : rb.x29 = sp - 0x60#64)
    (hr0 : rb.x0 = p24_lo) (hr1 : rb.x1 = p34_hi) (hr4 : rb.x4 = m.l2)
    (hr6 : rb.x6 = p42_lo) (hr7 : rb.x7 = s1_lo) (hr9 : rb.x9 = 0x2631a5cf5d3ed#64)
    (hr10 : rb.x10 = (w0 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64)
    (hr11 : rb.x11 = m.l4) (hr12 : rb.x12 = w0 &&& 0x000f_ffff_ffff_ffff#64)
    (hr13 : rb.x13 = p34_lo) (hr16 : rb.x16 = p00_lo) (hr17 : rb.x17 = m.l3)
    (hr19 : rb.x19 = p42_hi) (hr20 : rb.x20 = p24_hi) (hr21 : rb.x21 = s1_hi)
    (hr22 : rb.x22 = RR2_bv) (hr23 : rb.x23 = p33_lo) (hr24 : rb.x24 = p43_lo)
    (hr25 : rb.x25 = w0) (hr26 : rb.x26 = p43_hi) (hr27 : rb.x27 = RR1_bv)
    (hr28 : rb.x28 = p33_hi) (hr30 : rb.x30 = 0x2631a5cf5d3ed#64)
    (hw0 : w0 = p00_lo * 0x51da312547e1b#64)
    (hp00 : pair128 p00_hi p00_lo = m.l0.toNat * RR0_nat)
    (eq1 : pair128 s1_hi s1_lo = m.l1.toNat * RR0_nat + m.l0.toNat * RR1_nat)
    (hp33 : pair128 p33_hi p33_lo = m.l3.toNat * RR3_nat)
    (hp24 : pair128 p24_hi p24_lo = m.l2.toNat * RR4_nat)
    (hp42 : pair128 p42_hi p42_lo = m.l4.toNat * RR2_nat)
    (hp43 : pair128 p43_hi p43_lo = m.l4.toNat * RR3_nat)
    (hp34 : pair128 p34_hi p34_lo = m.l3.toNat * RR4_nat) :
    ReachesAt onExit
      (pl.atomAddr scalar52MulAtom.id + 0x06c0#64)
      (pl.atomAddr scalar52MulAtom.id + 0x0788#64)
      (CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb ∗
        ptsToU64 (sp - 0x110#64 + 0x80#64) .full st80 ∗
        ptsToU64 (sp - 0x110#64 + 0x88#64) .full p00_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x90#64) .full st90)
      (sepExists fun rb' => sepExists fun q0 : Nat => sepExists fun q1 : Nat =>
        sepExists fun s11_lo : BitVec 64 => sepExists fun s12_lo : BitVec 64 =>
        ⌜rb'.sp = sp - 0x110#64 ∧ rb'.x29 = sp - 0x60#64 ∧ rb'.simd = rb.simd ∧
          rb'.x2 = rb.x2 ∧ rb'.x4 = m.l2 ∧
          rb'.x5 = rb'.x15 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb'.x11 = m.l4 ∧ rb'.x16 = RR0_bv ∧ rb'.x17 = m.l3 ∧
          rb'.x18 = rb.x18 ∧ rb'.x22 = RR2_bv ∧ rb'.x23 = 0x51da312547e1b#64 ∧
          rb'.x24 = 0x2631a5cf5d3ed#64 ∧ rb'.x25 = w0 ∧
          rb'.x26 = 0xdea2f79cd6581#64 ∧ rb'.x27 = RR1_bv ∧
          rb'.x28 = L2_bv ∧ rb'.x30 = 0x2631a5cf5d3ed#64 ∧
          q0 < 2 ^ 54 ∧ q1 < 2 ^ 55 ∧ q1 = pair128 rb'.x8 rb'.x9 / 2 ^ 52 ∧
          q0 * 2 ^ 52 = m.l0.toNat * RR0_nat + (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat ∧
          q1 * 2 ^ 52 = m.l1.toNat * RR0_nat + m.l0.toNat * RR1_nat +
            (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * L1_nat + q0 +
            (rb'.x15 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat ∧
          pair128 rb'.x0 s11_lo = m.l3.toNat * RR3_nat + m.l2.toNat * RR4_nat + m.l4.toNat * RR2_nat ∧
          pair128 rb'.x1 s12_lo = m.l4.toNat * RR3_nat + m.l3.toNat * RR4_nat ∧
          pair128 rb'.x10 rb'.x12 = (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat ∧
          pair128 rb'.x14 rb'.x3 = m.l2.toNat * RR0_nat ∧
          pair128 rb'.x21 rb'.x19 = (rb'.x15 &&& 0x000f_ffff_ffff_ffff#64).toNat * L1_nat⌝ ∗
        CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb' ∗
        ptsToU64 (sp - 0x110#64 + 0x80#64) .full s12_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x88#64) .full p00_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x90#64) .full s11_lo) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27,
    rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *
  subst rsp rx29 rx0 rx1 rx4 rx6 rx7 rx9 rx10 rx11 rx12 rx13 rx16 rx17 rx19 rx20 rx21
    rx22 rx23 rx24 rx25 rx26 rx27 rx28 rx30
  sym_block to 0x06d4; simp only [evalAddSub_w64_add_some]; generalize hs10_hi : (Arm64.AddWithCarry64 _ _ _).fst = s10_hi
  sym_block to 0x06ec; simp only [evalAddSub_w64_add_some]; generalize hs11_hi : (Arm64.AddWithCarry64 _ _ _).fst = s11_hi
  sym_block to 0x0700; simp only [evalAddSub_w64_add_some]; generalize hs12_hi : (Arm64.AddWithCarry64 _ _ _).fst = s12_hi
  sym_block to 0x0720; simp only [evalAddSub_w64_add_some, w_L2_norm]; generalize hs13_hi : (Arm64.AddWithCarry64 _ _ _).fst = s13_hi
  sym_block to 0x072c; generalize hc0_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c0_lo
  sym_block to 0x0744; simp only [evalAddSub_w64_add_some]; generalize hs14_hi : (Arm64.AddWithCarry64 _ _ _).fst = s14_hi
  sym_block to 0x0758; simp only [w_L2_norm]
  generalize hs15_hi : (if decide (_ + _ < 18446744073709551616) = true then _ else _ + 1#64) = s15_hi
  sym_block to 0x0788; simp only [evalAddSub_w64_add_some]; generalize hs16_hi : (Arm64.AddWithCarry64 _ _ _).fst = s16_hi
  rcases hm with ⟨hm0, hm1, hm2, hm3, hm4⟩
  have h104 : (2 ^ 104 : Nat) = 20282409603651670423947251286016 := by decide
  have h116 : (2 ^ 116 : Nat) = 83076749736557242056487941267521536 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  have h52 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h54 : (2 ^ 54 : Nat) = 18014398509481984 := by decide
  have h55 : (2 ^ 55 : Nat) = 36028797018963968 := by decide
  have b00 := mul52_lt hm0 hRR0_lt
  have b10 := mul52_lt hm1 hRR0_lt
  have b01 := mul52_lt hm0 hRR1_lt
  have b33 := mul52_lt hm3 hRR3_lt
  have b24 := mul52_lt hm2 hRR4_lt
  have b42 := mul52_lt hm4 hRR2_lt
  have b43 := mul52_lt hm4 hRR3_lt
  have b34 := mul52_lt hm3 hRR4_lt
  have hn0 := mask52_lt w0
  have bn0_0 := mul52_lt hn0 hL0_lt
  have bn0_1 := mul52_lt hn0 hL1_lt
  have eq10 := adc_step hp33 hp24 (by omega) hs10_hi
  have eq11 := adc_step eq10 hp42 (by omega) hs11_hi
  have eq12 := adc_step hp43 hp34 (by omega) hs12_hi
  have hm_n0_L0 := pair128_mul_const (w0 &&& 0x000f_ffff_ffff_ffff#64) 0x2631a5cf5d3ed#64 0x2631a5cf5d3ed#128 L0_nat
  have hm_n0_L1 := pair128_mul_const (w0 &&& 0x000f_ffff_ffff_ffff#64) 0xdea2f79cd6581#64 0xdea2f79cd6581#128 L1_nat
  have hm_n0_L2 := pair128_mul_const (w0 &&& 0x000f_ffff_ffff_ffff#64) L2_bv L2_128 L2_nat
  have eq13 : pair128 s13_hi ((w0 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + p00_lo) =
      (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat + pair128 p00_hi p00_lo := by
    rw [← hs13_hi, pair128_adds_adc _ _ _ _ (by rw [hm_n0_L0, hp00]; omega), hm_n0_L0]
  let q0 := pair128 s13_hi ((w0 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + p00_lo) / 2 ^ 52
  have he0 : q0 * 2 ^ 52 = m.l0.toNat * RR0_nat + (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat := by
    have eq13' : pair128 s13_hi ((w0 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + p00_lo) =
        (((p00_lo * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat) +
        pair128 p00_hi p00_lo := by rw [← hw0]; exact eq13
    have hd := mont_div52_exact eq13'; rw [← hw0, hp00] at hd; exact hd
  have hc0_nat : c0_lo.toNat = q0 := by
    rw [← hc0_lo]; exact extr52_toNat_of_lt _ _ (by rw [eq13, hp00]; omega)
  have eq14 := adc_step eq1 hm_n0_L1 (by omega) hs14_hi
  have eq15 := cinc_step_decide eq14 hc0_nat (by omega) hs15_hi
  let s15_lo := s1_lo + (w0 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c0_lo
  let w1 := s15_lo * 0x51da312547e1b#64
  have hn1 := mask52_lt w1
  have bn1_0 := mul52_lt hn1 hL0_lt
  have hm_n1_L0 := pair128_mul_const (w1 &&& 0x000f_ffff_ffff_ffff#64) 0x2631a5cf5d3ed#64 0x2631a5cf5d3ed#128 L0_nat
  have hm_n1_L1 := pair128_mul_const (w1 &&& 0x000f_ffff_ffff_ffff#64) 0xdea2f79cd6581#64 0xdea2f79cd6581#128 L1_nat
  have eq16 : pair128 s16_hi ((w1 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s15_lo) =
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat + pair128 s15_hi s15_lo := by
    rw [← hs16_hi, pair128_adds_adc _ _ _ _ (by rw [hm_n1_L0, eq15]; omega), hm_n1_L0]
  let q1 := pair128 s16_hi ((w1 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s15_lo) / 2 ^ 52
  have he1 : q1 * 2 ^ 52 = m.l1.toNat * RR0_nat + m.l0.toNat * RR1_nat +
      (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * L1_nat + q0 +
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat := by
    have hd := mont_div52_exact eq16; rw [eq15] at hd; exact hd
  refine close_chunk ?_
  refine Entails.trans ?_ (Carbon.sepExists_intro _ q0)
  refine Entails.trans ?_ (Carbon.sepExists_intro _ q1)
  refine Entails.trans ?_ (Carbon.sepExists_intro _ (p33_lo + p24_lo + p42_lo))
  refine Entails.trans ?_ (Carbon.sepExists_intro _ (p43_lo + p34_lo))
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by omega, by omega, rfl, he0, he1, eq11, eq12, hm_n0_L2,
    pair128_mul_const m.l2 RR0_bv RR0_128 RR0_nat, hm_n1_L1⟩

/-! ### Chunk 3 (`+0x0788 -> +0x0848`, 48 insns): CIOS Cols 2..3 (`S17..S25`) -/

set_option maxHeartbeats 400000 in
private theorem mul2_chunk3_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (m : Scalar52) (hm : Scalar52Limbs52 m)
    (hsp : sp.toNat % 16 = 0)
    {q1 : Nat} {w0 w1 s2_hi s2_lo s5_hi s5_lo s6_lo s16_hi s16_lo
     n0L2_hi n0L2_lo p20_hi p20_lo n1L1_hi n1L1_lo : BitVec 64}
    (hr_sp : rb.sp = sp - 0x110#64) (hr_x29 : rb.x29 = sp - 0x60#64)
    (hr3 : rb.x3 = p20_lo) (hr4 : rb.x4 = m.l2)
    (hr5 : rb.x5 = w1 &&& 0x000f_ffff_ffff_ffff#64)
    (hr8 : rb.x8 = s16_hi) (hr9 : rb.x9 = s16_lo)
    (hr10 : rb.x10 = n0L2_hi) (hr11 : rb.x11 = m.l4) (hr12 : rb.x12 = n0L2_lo)
    (hr14 : rb.x14 = p20_hi) (hr15 : rb.x15 = w1) (hr16 : rb.x16 = RR0_bv)
    (hr17 : rb.x17 = m.l3) (hr19 : rb.x19 = n1L1_lo) (hr21 : rb.x21 = n1L1_hi)
    (hr22 : rb.x22 = RR2_bv) (hr23 : rb.x23 = 0x51da312547e1b#64)
    (hr24 : rb.x24 = 0x2631a5cf5d3ed#64) (hr25 : rb.x25 = w0)
    (hr26 : rb.x26 = 0xdea2f79cd6581#64) (hr27 : rb.x27 = RR1_bv)
    (hr28 : rb.x28 = L2_bv) (hr30 : rb.x30 = 0x2631a5cf5d3ed#64)
    (hq1_lt : q1 < 2 ^ 55) (hq1_eq : q1 = pair128 s16_hi s16_lo / 2 ^ 52)
    (eq2 : pair128 s2_hi s2_lo = m.l1.toNat * RR1_nat + m.l0.toNat * RR2_nat)
    (eq5 : pair128 s5_hi s5_lo = m.l1.toNat * RR2_nat + m.l0.toNat * RR3_nat +
      m.l2.toNat * RR1_nat + m.l3.toNat * RR0_nat)
    (hm_n0_L2 : pair128 n0L2_hi n0L2_lo = (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat)
    (hm_20 : pair128 p20_hi p20_lo = m.l2.toNat * RR0_nat)
    (hm_n1_L1 : pair128 n1L1_hi n1L1_lo = (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * L1_nat) :
    ReachesAt onExit
      (pl.atomAddr scalar52MulAtom.id + 0x0788#64)
      (pl.atomAddr scalar52MulAtom.id + 0x0848#64)
      (CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb ∗
        ptsToU64 (sp - 0x110#64) .full s2_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x08#64) .full s2_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x60#64) .full s5_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x68#64) .full s5_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x78#64) .full s6_lo)
      (sepExists fun rb' => sepExists fun q2 : Nat => sepExists fun q3 : Nat =>
        ⌜rb'.sp = sp - 0x110#64 ∧ rb'.x29 = sp - 0x60#64 ∧ rb'.simd = rb.simd ∧
          rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧
          rb'.x11 = m.l4 ∧ rb'.x15 = w1 ∧ rb'.x16 = s6_lo ∧ rb'.x18 = rb.x18 ∧
          rb'.x19 = rb'.x10 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb'.x22 = 0x51da312547e1b#64 ∧ rb'.x24 = 0x2631a5cf5d3ed#64 ∧
          rb'.x25 = w0 ∧ rb'.x26 = 0xdea2f79cd6581#64 ∧
          rb'.x28 = L2_bv ∧ rb'.x30 = 0x2631a5cf5d3ed#64 ∧
          q2 < 2 ^ 56 ∧ q3 < 2 ^ 56 ∧ q3 = pair128 rb'.x6 rb'.x9 / 2 ^ 52 ∧
          q2 * 2 ^ 52 = m.l0.toNat * RR2_nat + m.l1.toNat * RR1_nat + m.l2.toNat * RR0_nat +
            (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat +
            (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * L1_nat + q1 +
            (rb'.x14 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat ∧
          q3 * 2 ^ 52 = m.l2.toNat * RR1_nat + m.l1.toNat * RR2_nat +
            m.l0.toNat * RR3_nat + m.l3.toNat * RR0_nat +
            (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat +
            (rb'.x14 &&& 0x000f_ffff_ffff_ffff#64).toNat * L1_nat + q2 +
            (rb'.x10 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat ∧
          pair128 rb'.x12 rb'.x4 = m.l2.toNat * RR2_nat ∧
          pair128 rb'.x7 rb'.x13 = m.l3.toNat * RR1_nat ∧
          pair128 rb'.x3 rb'.x5 = m.l4.toNat * RR0_nat ∧
          pair128 rb'.x23 rb'.x17 = (rb'.x14 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat⌝ ∗
        CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb' ∗
        ptsToU64 (sp - 0x110#64) .full s2_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x08#64) .full s2_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x60#64) .full s5_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x68#64) .full s5_hi ∗
        ptsToU64 (sp - 0x110#64 + 0x78#64) .full s6_lo) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27,
    rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *
  subst rsp rx29 rx3 rx4 rx5 rx8 rx9 rx10 rx11 rx12 rx14 rx15 rx16 rx17 rx19 rx21
    rx22 rx23 rx24 rx25 rx26 rx27 rx28 rx30
  sym_block to 0x0794; generalize hc1_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c1_lo
  sym_block to 0x07a4; simp only [evalAddSub_w64_add_some]; generalize hs17_hi : (Arm64.AddWithCarry64 _ _ _).fst = s17_hi
  sym_block to 0x07b0; simp only [evalAddSub_w64_add_some]; generalize hs18_hi : (Arm64.AddWithCarry64 _ _ _).fst = s18_hi
  sym_block to 0x07b8; simp only [evalAddSub_w64_add_some]; generalize hs19_hi : (Arm64.AddWithCarry64 _ _ _).fst = s19_hi
  sym_block to 0x07c4; simp only [evalAddSub_w64_add_some]; generalize hs20_hi : (Arm64.AddWithCarry64 _ _ _).fst = s20_hi
  sym_block to 0x07f4; simp only [evalAddSub_w64_add_some]; generalize hs21_hi : (Arm64.AddWithCarry64 _ _ _).fst = s21_hi
  sym_block to 0x080c; simp only [evalAddSub_w64_add_some]
  generalize hs22_hi : (Arm64.AddWithCarry64 _ _ _).fst = s22_hi
  generalize hc2_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c2_lo
  sym_block to 0x0818; simp only [evalAddSub_w64_add_some]; generalize hs23_hi : (Arm64.AddWithCarry64 _ _ _).fst = s23_hi
  sym_block to 0x0824; simp only [evalAddSub_w64_add_some]; generalize hs24_hi : (Arm64.AddWithCarry64 _ _ _).fst = s24_hi
  sym_block to 0x0848; simp only [evalAddSub_w64_add_some]; generalize hs25_hi : (Arm64.AddWithCarry64 _ _ _).fst = s25_hi
  rcases hm with ⟨hm0, hm1, hm2, hm3, hm4⟩
  have h104 : (2 ^ 104 : Nat) = 20282409603651670423947251286016 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  have h52 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h55 : (2 ^ 55 : Nat) = 36028797018963968 := by decide
  have h56 : (2 ^ 56 : Nat) = 72057594037927936 := by decide
  have b11 := mul52_lt hm1 hRR1_lt
  have b02 := mul52_lt hm0 hRR2_lt
  have b20 := mul52_lt hm2 hRR0_lt
  have b12 := mul52_lt hm1 hRR2_lt
  have b03 := mul52_lt hm0 hRR3_lt
  have b21 := mul52_lt hm2 hRR1_lt
  have b30 := mul52_lt hm3 hRR0_lt
  have hn0 := mask52_lt w0; have hn1 := mask52_lt w1
  have bn0_2 := mul52_lt hn0 hL2_lt
  have bn1_1 := mul52_lt hn1 hL1_lt
  have bn1_2 := mul52_lt hn1 hL2_lt
  have hc1 : pair128 (s16_hi >>> 52) c1_lo = q1 := by
    rw [← hc1_lo, hq1_eq, pair128_extr52_lsr52]
  have eq17 := adc_step eq2 hm_n0_L2 (by omega) hs17_hi
  have eq18 := adc_step eq17 hm_20 (by omega) hs18_hi
  have eq19 := adc_step eq18 hm_n1_L1 (by omega) hs19_hi
  have eq20 := adc_step eq19 hc1 (by omega) hs20_hi
  let s20_lo := s2_lo + n0L2_lo + p20_lo + n1L1_lo + c1_lo
  let w2 := s20_lo * 0x51da312547e1b#64
  have hn2 := mask52_lt w2
  have bn2_0 := mul52_lt hn2 hL0_lt
  have bn2_1 := mul52_lt hn2 hL1_lt
  have hm_n1_L2 := pair128_mul_const (w1 &&& 0x000f_ffff_ffff_ffff#64) L2_bv L2_128 L2_nat
  have hm_n2_L0 := pair128_mul_const (w2 &&& 0x000f_ffff_ffff_ffff#64) 0x2631a5cf5d3ed#64 0x2631a5cf5d3ed#128 L0_nat
  have hm_n2_L1 := pair128_mul_const (w2 &&& 0x000f_ffff_ffff_ffff#64) 0xdea2f79cd6581#64 0xdea2f79cd6581#128 L1_nat
  have hm_n2_L2 := pair128_mul_const (w2 &&& 0x000f_ffff_ffff_ffff#64) L2_bv L2_128 L2_nat
  have eq21 : pair128 s21_hi ((w2 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s20_lo) =
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat + pair128 s20_hi s20_lo := by
    rw [← hs21_hi, pair128_adds_adc _ _ _ _ (by rw [hm_n2_L0, eq20]; omega), hm_n2_L0]
  let q2 := pair128 s21_hi ((w2 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s20_lo) / 2 ^ 52
  have he2 : q2 * 2 ^ 52 = m.l0.toNat * RR2_nat + m.l1.toNat * RR1_nat + m.l2.toNat * RR0_nat +
      (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat +
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * L1_nat + q1 +
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat := by
    have hd := mont_div52_exact eq21; rw [eq20] at hd; exact hd.trans reorder_col2
  have hc2 : pair128 (s21_hi >>> 52) c2_lo = q2 := by rw [← hc2_lo, pair128_extr52_lsr52]
  have eq22 := adc_step eq5 hm_n1_L2 (by omega) hs22_hi
  have eq23 := adc_step eq22 hm_n2_L1 (by omega) hs23_hi
  have eq24 := adc_step eq23 hc2 (by omega) hs24_hi
  let s24_lo := s5_lo + (w1 &&& 0x000f_ffff_ffff_ffff#64) * L2_bv +
    (w2 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c2_lo
  let w3 := s24_lo * 0x51da312547e1b#64
  have hn3 := mask52_lt w3
  have bn3_0 := mul52_lt hn3 hL0_lt
  have hm_n3_L0 := pair128_mul_const (w3 &&& 0x000f_ffff_ffff_ffff#64) 0x2631a5cf5d3ed#64 0x2631a5cf5d3ed#128 L0_nat
  have eq25 : pair128 s25_hi ((w3 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s24_lo) =
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat + pair128 s24_hi s24_lo := by
    rw [← hs25_hi, pair128_adds_adc _ _ _ _ (by rw [hm_n3_L0, eq24]; omega), hm_n3_L0]
  let q3 := pair128 s25_hi ((w3 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s24_lo) / 2 ^ 52
  have he3 : q3 * 2 ^ 52 = m.l2.toNat * RR1_nat + m.l1.toNat * RR2_nat +
      m.l0.toNat * RR3_nat + m.l3.toNat * RR0_nat +
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat +
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * L1_nat + q2 +
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat := by
    have hd := mont_div52_exact eq25; rw [eq24] at hd; exact hd.trans reorder_col3
  refine close_chunk ?_
  refine Entails.trans ?_ (Carbon.sepExists_intro _ q2)
  refine Entails.trans ?_ (Carbon.sepExists_intro _ q3)
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by omega, by omega, rfl, he2, he3,
    pair128_mul_const m.l2 RR2_bv RR2_128 RR2_nat,
    pair128_mul_const m.l3 RR1_bv RR1_128 RR1_nat,
    pair128_mul_const m.l4 RR0_bv RR0_128 RR0_nat, hm_n2_L2⟩

/-! ### Chunk 4 (`+0x0848 -> +0x08f8`, 44 insns): CIOS Cols 4..5 (`S26..S37`) -/

set_option maxHeartbeats 400000 in
private theorem mul2_chunk4_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (m : Scalar52) (hm : Scalar52Limbs52 m)
    {q3 : Nat} {w0 w1 w2 w3 s6_hi s6_lo s9_hi s9_lo s25_hi s25_lo
     p22_hi p22_lo p31_hi p31_lo p40_hi p40_lo n2L2_hi n2L2_lo : BitVec 64}
    (hr_sp : rb.sp = sp - 0x110#64) (hr_x29 : rb.x29 = sp - 0x60#64)
    (hr2 : rb.x2 = s9_hi) (hr3 : rb.x3 = p40_hi) (hr4 : rb.x4 = p22_lo) (hr5 : rb.x5 = p40_lo)
    (hr6 : rb.x6 = s25_hi) (hr7 : rb.x7 = p31_hi) (hr9 : rb.x9 = s25_lo)
    (hr10 : rb.x10 = w3) (hr11 : rb.x11 = m.l4) (hr12 : rb.x12 = p22_hi) (hr13 : rb.x13 = p31_lo)
    (hr14 : rb.x14 = w2) (hr15 : rb.x15 = w1) (hr16 : rb.x16 = s6_lo)
    (hr17 : rb.x17 = n2L2_lo) (hr18 : rb.x18 = s9_lo)
    (hr19 : rb.x19 = w3 &&& 0x000f_ffff_ffff_ffff#64)
    (hr22 : rb.x22 = 0x51da312547e1b#64) (hr23 : rb.x23 = n2L2_hi)
    (hr24 : rb.x24 = 0x2631a5cf5d3ed#64) (hr25 : rb.x25 = w0)
    (hr26 : rb.x26 = 0xdea2f79cd6581#64) (hr28 : rb.x28 = L2_bv)
    (hr30 : rb.x30 = 0x2631a5cf5d3ed#64)
    (hq3_lt : q3 < 2 ^ 56) (hq3_eq : q3 = pair128 s25_hi s25_lo / 2 ^ 52)
    (eq6 : pair128 s6_hi s6_lo = m.l1.toNat * RR3_nat + m.l0.toNat * RR4_nat)
    (eq9 : pair128 s9_hi s9_lo = m.l2.toNat * RR3_nat + m.l1.toNat * RR4_nat +
      m.l3.toNat * RR2_nat + m.l4.toNat * RR1_nat)
    (hm_22 : pair128 p22_hi p22_lo = m.l2.toNat * RR2_nat)
    (hm_31 : pair128 p31_hi p31_lo = m.l3.toNat * RR1_nat)
    (hm_40 : pair128 p40_hi p40_lo = m.l4.toNat * RR0_nat)
    (hm_n2_L2 : pair128 n2L2_hi n2L2_lo = (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat) :
    ReachesAt onExit
      (pl.atomAddr scalar52MulAtom.id + 0x0848#64)
      (pl.atomAddr scalar52MulAtom.id + 0x08f8#64)
      (CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb ∗
        ptsToU64 (sp - 0x110#64 + 0x70#64) .full s6_hi)
      (sepExists fun rb' => sepExists fun q4 : Nat => sepExists fun q5 : Nat =>
        ⌜rb'.sp = sp - 0x110#64 ∧ rb'.x29 = sp - 0x60#64 ∧ rb'.simd = rb.simd ∧
          rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x10 = w3 ∧ rb'.x11 = m.l4 ∧
          rb'.x14 = w2 ∧ rb'.x15 = (w2 >>> 20) &&& 0xffff_ffff#64 ∧
          rb'.x24 = 0x2631a5cf5d3ed#64 ∧ rb'.x26 = 0xdea2f79cd6581#64 ∧
          rb'.x28 = L2_bv ∧
          q4 < 2 ^ 56 ∧ q5 < 2 ^ 56 ∧ q5 = pair128 rb'.x13 rb'.x9 / 2 ^ 52 ∧
          q4 * 2 ^ 52 = m.l1.toNat * RR3_nat + m.l2.toNat * RR2_nat +
            (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * L4_nat +
            m.l3.toNat * RR1_nat + m.l0.toNat * RR4_nat + m.l4.toNat * RR0_nat +
            (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat +
            (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * L1_nat + q3 +
            (rb'.x8 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat ∧
          (rb'.x9 &&& 0x000f_ffff_ffff_ffff#64).toNat + q5 * 2 ^ 52 =
            m.l3.toNat * RR2_nat + m.l2.toNat * RR3_nat + m.l1.toNat * RR4_nat +
            m.l4.toNat * RR1_nat + (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * L4_nat +
            (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat +
            (rb'.x8 &&& 0x000f_ffff_ffff_ffff#64).toNat * L1_nat + q4 ∧
          pair128 rb'.x12 rb'.x2 = (rb'.x8 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat⌝ ∗
        CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb' ∗
        ptsToU64 (sp - 0x110#64 + 0x70#64) .full s6_hi) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27,
    rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *
  subst rsp rx29 rx2 rx3 rx4 rx5 rx6 rx7 rx9 rx10 rx11 rx12 rx13 rx14 rx15 rx16 rx17 rx18
    rx19 rx22 rx23 rx24 rx25 rx26 rx28 rx30
  sym_block to 0x0860; simp only [evalAddSub_w64_add_some]
  generalize hs26_hi : (Arm64.AddWithCarry64 _ _ _).fst = s26_hi
  generalize hc3_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c3_lo
  sym_block to 0x086c; simp only [evalAddSub_w64_add_some]; generalize hs27_hi : (Arm64.AddWithCarry64 _ _ _).fst = s27_hi
  sym_block to 0x0874; simp only [evalAddSub_w64_add_some]; generalize hs28_hi : (Arm64.AddWithCarry64 _ _ _).fst = s28_hi
  sym_block to 0x0880; simp only [evalAddSub_w64_add_some]; generalize hs29_hi : (Arm64.AddWithCarry64 _ _ _).fst = s29_hi
  sym_block to 0x088c; simp only [evalAddSub_w64_add_some]; generalize hs30_hi : (Arm64.AddWithCarry64 _ _ _).fst = s30_hi
  sym_block to 0x0894; simp only [evalAddSub_w64_add_some]; generalize hs31_hi : (Arm64.AddWithCarry64 _ _ _).fst = s31_hi
  sym_block to 0x08a0; simp only [evalAddSub_w64_add_some]; generalize hs32_hi : (Arm64.AddWithCarry64 _ _ _).fst = s32_hi
  sym_block to 0x08c0; simp only [evalAddSub_w64_add_some]; generalize hs33_hi : (Arm64.AddWithCarry64 _ _ _).fst = s33_hi
  sym_block to 0x08d4; simp only [evalAddSub_w64_add_some]
  generalize hs34_hi : (Arm64.AddWithCarry64 _ _ _).fst = s34_hi
  generalize hc4_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c4_lo
  sym_block to 0x08e0; simp only [evalAddSub_w64_add_some]; generalize hs35_hi : (Arm64.AddWithCarry64 _ _ _).fst = s35_hi
  sym_block to 0x08ec; simp only [evalAddSub_w64_add_some]; generalize hs36_hi : (Arm64.AddWithCarry64 _ _ _).fst = s36_hi
  sym_block to 0x08f8; simp only [evalAddSub_w64_add_some]; generalize hs37_hi : (Arm64.AddWithCarry64 _ _ _).fst = s37_hi
  rcases hm with ⟨hm0, hm1, hm2, hm3, hm4⟩
  have h104 : (2 ^ 104 : Nat) = 20282409603651670423947251286016 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  have h52 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h56 : (2 ^ 56 : Nat) = 72057594037927936 := by decide
  have b13 := mul52_lt hm1 hRR3_lt; have b04 := mul52_lt hm0 hRR4_lt
  have b22 := mul52_lt hm2 hRR2_lt; have b31 := mul52_lt hm3 hRR1_lt; have b40 := mul52_lt hm4 hRR0_lt
  have b23 := mul52_lt hm2 hRR3_lt; have b14 := mul52_lt hm1 hRR4_lt
  have b32 := mul52_lt hm3 hRR2_lt; have b41 := mul52_lt hm4 hRR1_lt
  have hn0 := mask52_lt w0; have hn1 := mask52_lt w1; have hn2 := mask52_lt w2; have hn3 := mask52_lt w3
  have bn0_44 := mul52_lt hn0 hL4_lt; have bn1_44 := mul52_lt hn1 hL4_lt
  have bn2_2 := mul52_lt hn2 hL2_lt; have bn3_1 := mul52_lt hn3 hL1_lt; have bn3_2 := mul52_lt hn3 hL2_lt
  have hubfx0 := pair128_ubfx20_lsl44 w0; rw [h44_eq] at hubfx0
  have hubfx1 := pair128_ubfx20_lsl44 w1; rw [h44_eq] at hubfx1
  have hm_n3_L1 := pair128_mul_const (w3 &&& 0x000f_ffff_ffff_ffff#64) 0xdea2f79cd6581#64 0xdea2f79cd6581#128 L1_nat
  have hm_n3_L2 := pair128_mul_const (w3 &&& 0x000f_ffff_ffff_ffff#64) L2_bv L2_128 L2_nat
  have hc3 : pair128 (s25_hi >>> 52) c3_lo = q3 := by
    rw [← hc3_lo, hq3_eq, pair128_extr52_lsr52]
  have eq26 := adc_step eq6 hubfx0 (by omega) hs26_hi
  have eq27 := adc_step eq26 hm_22 (by omega) hs27_hi
  have eq28 := adc_step eq27 hm_31 (by omega) hs28_hi
  have eq29 := adc_step eq28 hm_40 (by omega) hs29_hi
  have eq30 := adc_step eq29 hm_n2_L2 (by omega) hs30_hi
  have eq31 := adc_step eq30 hm_n3_L1 (by omega) hs31_hi
  have eq32 := adc_step eq31 hc3 (by omega) hs32_hi
  let s32_lo := s6_lo + (w0 <<< 44) + p22_lo + p31_lo + p40_lo + n2L2_lo +
    (w3 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c3_lo
  let w4 := s32_lo * 0x51da312547e1b#64
  have hn4 := mask52_lt w4
  have bn4_0 := mul52_lt hn4 hL0_lt; have bn4_1 := mul52_lt hn4 hL1_lt
  have hm_n4_L0 := pair128_mul_const (w4 &&& 0x000f_ffff_ffff_ffff#64) 0x2631a5cf5d3ed#64 0x2631a5cf5d3ed#128 L0_nat
  have hm_n4_L1 := pair128_mul_const (w4 &&& 0x000f_ffff_ffff_ffff#64) 0xdea2f79cd6581#64 0xdea2f79cd6581#128 L1_nat
  have hm_n4_L2 := pair128_mul_const (w4 &&& 0x000f_ffff_ffff_ffff#64) L2_bv L2_128 L2_nat
  have eq33 : pair128 s33_hi ((w4 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s32_lo) =
      (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat + pair128 s32_hi s32_lo := by
    rw [← hs33_hi, pair128_adds_adc _ _ _ _ (by rw [hm_n4_L0, eq32]; omega), hm_n4_L0]
  let q4 := pair128 s33_hi ((w4 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s32_lo) / 2 ^ 52
  have he4 : q4 * 2 ^ 52 = m.l1.toNat * RR3_nat + m.l2.toNat * RR2_nat +
      (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * L4_nat +
      m.l3.toNat * RR1_nat + m.l0.toNat * RR4_nat + m.l4.toNat * RR0_nat +
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat +
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * L1_nat + q3 +
      (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat := by
    have hd := mont_div52_exact eq33; rw [eq32] at hd; exact hd.trans reorder_col4
  have hc4 : pair128 (s33_hi >>> 52) c4_lo = q4 := by rw [← hc4_lo, pair128_extr52_lsr52]
  have eq34 := adc_step eq9 hubfx1 (by omega) hs34_hi
  have eq35 := adc_step eq34 hm_n3_L2 (by omega) hs35_hi
  have eq36 := adc_step eq35 hm_n4_L1 (by omega) hs36_hi
  have eq37 := adc_step eq36 hc4 (by omega) hs37_hi
  let s37_lo := s9_lo + (w1 <<< 44) + (w3 &&& 0x000f_ffff_ffff_ffff#64) * L2_bv +
    (w4 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c4_lo
  let q5 := pair128 s37_hi s37_lo / 2 ^ 52
  have he5 : (s37_lo &&& 0x000f_ffff_ffff_ffff#64).toNat + q5 * 2 ^ 52 =
      m.l3.toNat * RR2_nat + m.l2.toNat * RR3_nat + m.l1.toNat * RR4_nat +
      m.l4.toNat * RR1_nat + (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * L4_nat +
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat +
      (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * L1_nat + q4 :=
    ((pair128_eq_mod52_add_div52 s37_hi s37_lo).symm.trans eq37).trans reorder_col5
  refine close_chunk ?_
  refine Entails.trans ?_ (Carbon.sepExists_intro _ q4)
  refine Entails.trans ?_ (Carbon.sepExists_intro _ q5)
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by omega, by omega, rfl, he4, he5, hm_n4_L2⟩

/-! ### Chunk 5 (`+0x08f8 -> +0x09dc`, 57 insns): CIOS Cols 6..8, Reduction, & `u2 - L` -/

set_option maxHeartbeats 400000 in
private theorem mul2_chunk5_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (m : Scalar52) (hm_can : Scalar52Canonical m)
    {q0 q1 q2 q3 q4 q5 : Nat}
    {w0 w1 w2 w3 w4 s11_hi s11_lo s12_hi s12_lo s37_hi s37_lo n4L2_hi n4L2_lo : BitVec 64}
    (hr_sp : rb.sp = sp - 0x110#64) (hr_x29 : rb.x29 = sp - 0x60#64)
    (hr0 : rb.x0 = s11_hi) (hr1 : rb.x1 = s12_hi)
    (hr2 : rb.x2 = n4L2_lo) (hr8 : rb.x8 = w4) (hr9 : rb.x9 = s37_lo)
    (hr10 : rb.x10 = w3) (hr11 : rb.x11 = m.l4) (hr12 : rb.x12 = n4L2_hi)
    (hr13 : rb.x13 = s37_hi) (hr14 : rb.x14 = w2)
    (hr15 : rb.x15 = (w2 >>> 20) &&& 0xffff_ffff#64)
    (hr24 : rb.x24 = 0x2631a5cf5d3ed#64) (hr26 : rb.x26 = 0xdea2f79cd6581#64)
    (hr28 : rb.x28 = L2_bv)
    (hq5_lt : q5 < 2 ^ 56) (hq5_eq : q5 = pair128 s37_hi s37_lo / 2 ^ 52)
    (eq11 : pair128 s11_hi s11_lo = m.l3.toNat * RR3_nat + m.l2.toNat * RR4_nat + m.l4.toNat * RR2_nat)
    (eq12 : pair128 s12_hi s12_lo = m.l4.toNat * RR3_nat + m.l3.toNat * RR4_nat)
    (hm_n4_L2 : pair128 n4L2_hi n4L2_lo = (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat)
    (he0 : q0 * 2 ^ 52 = m.l0.toNat * RR0_nat + (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat)
    (he1 : q1 * 2 ^ 52 = m.l1.toNat * RR0_nat + m.l0.toNat * RR1_nat +
      (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * L1_nat + q0 +
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat)
    (he2 : q2 * 2 ^ 52 = m.l0.toNat * RR2_nat + m.l1.toNat * RR1_nat + m.l2.toNat * RR0_nat +
      (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat +
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * L1_nat + q1 +
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat)
    (he3 : q3 * 2 ^ 52 = m.l2.toNat * RR1_nat + m.l1.toNat * RR2_nat +
      m.l0.toNat * RR3_nat + m.l3.toNat * RR0_nat +
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat +
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * L1_nat + q2 +
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat)
    (he4 : q4 * 2 ^ 52 = m.l1.toNat * RR3_nat + m.l2.toNat * RR2_nat +
      (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * L4_nat +
      m.l3.toNat * RR1_nat + m.l0.toNat * RR4_nat + m.l4.toNat * RR0_nat +
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat +
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * L1_nat + q3 +
      (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * L0_nat)
    (he5 : (s37_lo &&& 0x000f_ffff_ffff_ffff#64).toNat + q5 * 2 ^ 52 =
      m.l3.toNat * RR2_nat + m.l2.toNat * RR3_nat + m.l1.toNat * RR4_nat +
      m.l4.toNat * RR1_nat + (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * L4_nat +
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat +
      (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * L1_nat + q4) :
    ReachesAt onExit
      (pl.atomAddr scalar52MulAtom.id + 0x08f8#64)
      (pl.atomAddr scalar52MulAtom.id + 0x09dc#64)
      (CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb ∗
        ptsToU64 (sp - 0x110#64 + 0x80#64) .full s12_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x90#64) .full s11_lo)
      (sepExists fun rb' => sepExists fun u2 : Scalar52 => sepExists fun d2 : Scalar52 =>
        ⌜rb'.sp = sp - 0x110#64 ∧ rb'.x29 = sp - 0x60#64 ∧ rb'.simd = rb.simd ∧
          rb'.x0 = d2.l4 >>> 63 ∧ rb'.x19 = d2.l4 ∧
          rb'.x20 = d2.l0 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb'.x21 = d2.l1 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb'.x22 = d2.l2 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb'.x23 = d2.l3 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb'.x24 = 0x2631a5cf5d3ed#64 ∧ rb'.x26 = 0xdea2f79cd6581#64 ∧
          rb'.x28 = L2_bv ∧
          u2.l0.toNat < 2 ^ 52 ∧ u2.l1.toNat < 2 ^ 52 ∧ u2.l2.toNat < 2 ^ 52 ∧
          u2.l3.toNat < 2 ^ 52 ∧ u2.l4.toNat < 2 ^ 46 ∧ scalar52Val u2 < 2 * edOrderL ∧
          (scalar52Val u2 * pow2_260) % edOrderL =
            (scalar52Val m * scalar52Val scalar52RR) % edOrderL ∧
          d2.l0 = u2.l0 + 0xfffd9ce5a30a2c13#64 ∧
          d2.l1 = (u2.l1 + d2.l0.sshiftRight 63) + 0xfff215d086329a7f#64 ∧
          d2.l2 = (u2.l2 + d2.l1.sshiftRight 63) + 0xffffffffffeb2107#64 ∧
          d2.l3 = u2.l3 + d2.l2.sshiftRight 63 ∧
          d2.l4 = (u2.l4 + d2.l3.sshiftRight 63) + 0xfffff00000000000#64⌝ ∗
        CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb' ∗
        ptsToU64 (sp - 0x110#64 + 0x80#64) .full s12_lo ∗
        ptsToU64 (sp - 0x110#64 + 0x90#64) .full s11_lo) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27,
    rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *
  subst rsp rx29 rx0 rx1 rx2 rx8 rx9 rx10 rx11 rx12 rx13 rx14 rx15 rx24 rx26 rx28
  sym_block to 0x090c; simp only [evalAddSub_w64_add_some]
  generalize hs38_hi : (Arm64.AddWithCarry64 _ _ _).fst = s38_hi
  generalize hc5_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c5_lo
  sym_block to 0x0918; simp only [evalAddSub_w64_add_some]; generalize hs39_hi : (Arm64.AddWithCarry64 _ _ _).fst = s39_hi
  sym_block to 0x0924; simp only [evalAddSub_w64_add_some]; generalize hs40_hi : (Arm64.AddWithCarry64 _ _ _).fst = s40_hi
  sym_block to 0x093c; simp only [evalAddSub_w64_add_some]
  generalize hs41_hi : (Arm64.AddWithCarry64 _ _ _).fst = s41_hi
  generalize hc6_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c6_lo
  sym_block to 0x095c; simp only [evalAddSub_w64_add_some]; generalize hs42_hi : (Arm64.AddWithCarry64 _ _ _).fst = s42_hi
  sym_block to 0x099c; simp only [evalAddSub_w64_add_some]
  generalize hs43_hi : (Arm64.AddWithCarry64 _ _ _).fst = s43_hi
  generalize hc7_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c7_lo
  sym_block to 0x09b0
  generalize hs44_hi : (if decide (_ + _ < 18446744073709551616) = true then _ else _ + 1#64) = s44_hi
  sym_block to 0x09dc
  have hm := hm_can.1.toLimbs52
  rcases hm with ⟨hm0, hm1, hm2, hm3, hm4⟩
  have h104 : (2 ^ 104 : Nat) = 20282409603651670423947251286016 := by decide
  have h116 : (2 ^ 116 : Nat) = 83076749736557242056487941267521536 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  have h52 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h55 : (2 ^ 55 : Nat) = 36028797018963968 := by decide
  have h56 : (2 ^ 56 : Nat) = 72057594037927936 := by decide
  have b33 := mul52_lt hm3 hRR3_lt; have b24 := mul52_lt hm2 hRR4_lt; have b42 := mul52_lt hm4 hRR2_lt
  have b43 := mul52_lt hm4 hRR3_lt; have b34 := mul52_lt hm3 hRR4_lt; have b44 := mul52_lt hm4 hRR4_lt
  have hn0 := mask52_lt w0; have hn1 := mask52_lt w1; have hn2 := mask52_lt w2
  have hn3 := mask52_lt w3; have hn4 := mask52_lt w4
  have bn2_44 := mul52_lt hn2 hL4_lt; have bn3_44 := mul52_lt hn3 hL4_lt
  have bn4_44 := mul52_lt hn4 hL4_lt; have bn4_2 := mul52_lt hn4 hL2_lt
  have hubfx2 := pair128_ubfx20_lsl44 w2; rw [h44_eq] at hubfx2
  have hubfx3 := pair128_ubfx20_lsl44 w3; rw [h44_eq] at hubfx3
  have hubfx4 := pair128_ubfx20_lsl44 w4; rw [h44_eq] at hubfx4
  have hm_44 := pair128_mul_const m.l4 RR4_bv RR4_128 RR4_nat
  have hc5 : pair128 (s37_hi >>> 52) c5_lo = q5 := by
    rw [← hc5_lo, hq5_eq, pair128_extr52_lsr52]
  have eq38 := adc_step eq11 hubfx2 (by omega) hs38_hi
  have eq39 := adc_step eq38 hm_n4_L2 (by omega) hs39_hi
  have eq40 := adc_step eq39 hc5 (by omega) hs40_hi
  let s40_lo := s11_lo + (w2 <<< 44) + n4L2_lo + c5_lo
  let q6 := pair128 s40_hi s40_lo / 2 ^ 52
  let u0 := s37_lo &&& 0x000f_ffff_ffff_ffff#64
  let u1 := s40_lo &&& 0x000f_ffff_ffff_ffff#64
  have he6 : u1.toNat + q6 * 2 ^ 52 = m.l2.toNat * RR4_nat + m.l3.toNat * RR3_nat +
      m.l4.toNat * RR2_nat + (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * L4_nat +
      (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * L2_nat + q5 := by
    have hd := (pair128_eq_mod52_add_div52 s40_hi s40_lo).symm.trans eq40
    exact hd.trans reorder_col6
  have hc6 : pair128 (s40_hi >>> 52) c6_lo = q6 := by rw [← hc6_lo, pair128_extr52_lsr52]
  have eq41 := adc_step eq12 hubfx3 (by omega) hs41_hi
  have eq42 := adc_step eq41 hc6 (by omega) hs42_hi
  let s42_lo := s12_lo + (w3 <<< 44) + c6_lo
  let q7 := pair128 s42_hi s42_lo / 2 ^ 52
  let u2 := s42_lo &&& 0x000f_ffff_ffff_ffff#64
  have he7 : u2.toNat + q7 * 2 ^ 52 = m.l4.toNat * RR3_nat + m.l3.toNat * RR4_nat +
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * L4_nat + q6 := by
    have hd := (pair128_eq_mod52_add_div52 s42_hi s42_lo).symm.trans eq42; omega
  have hc7_nat : c7_lo.toNat = q7 := by
    rw [← hc7_lo]; exact extr52_toNat_of_lt _ _ (by rw [eq42]; omega)
  have eq43 := adc_step_cross hm_44 hubfx4 (by omega) hs43_hi
  have eq44 := cinc_step_decide eq43 hc7_nat (by omega) hs44_hi
  let s44_lo := m.l4 * RR4_bv + (w4 <<< 44) + c7_lo
  let u3 := s44_lo &&& 0x000f_ffff_ffff_ffff#64
  let u4 := (((s44_hi ++ s44_lo : BitVec 128) >>> 52).truncate 64)
  have hu4_nat : u4.toNat = pair128 s44_hi s44_lo / 2 ^ 52 :=
    extr52_toNat_of_lt s44_hi s44_lo (by rw [eq44]; omega)
  have he8 : u3.toNat + u4.toNat * 2 ^ 52 =
      m.l4.toNat * RR4_nat + (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * L4_nat + q7 := by
    rw [hu4_nat, ← pair128_eq_mod52_add_div52 s44_hi s44_lo, eq44]
  have hm_RR_lt : scalar52Val m * scalar52Val scalar52RR < pow2_260 * edOrderL :=
    mul_lt_pow2_260_edOrderL_of_canonical_right hm_can.1.toLimbs52 scalar52RR_canonical
  obtain ⟨hu4_lt, hU2_lt, hmod2⟩ :=
    cios_montgomery_mod_spec (a := m) (b := scalar52RR) hn0 hn1 hn2 hn3 hn4 hm_RR_lt
      he0 he1 he2 he3 he4 he5 he6 he7 he8
  let d0 := u0 + 0xfffd9ce5a30a2c13#64
  let d1 := (u1 + d0.sshiftRight 63) + 0xfff215d086329a7f#64
  let d2 := (u2 + d1.sshiftRight 63) + 0xffffffffffeb2107#64
  let d3 := u3 + d2.sshiftRight 63
  let d4 := (u4 + d3.sshiftRight 63) + 0xfffff00000000000#64
  let uS : Scalar52 := ⟨u0, u1, u2, u3, u4⟩
  let dS : Scalar52 := ⟨d0, d1, d2, d3, d4⟩
  refine close_chunk ?_
  refine Entails.trans ?_ (Carbon.sepExists_intro _ uS)
  refine Entails.trans ?_ (Carbon.sepExists_intro _ dS)
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    mask52_lt _, mask52_lt _, mask52_lt _, mask52_lt _, hu4_lt, hU2_lt, hmod2,
    rfl, rfl, rfl, rfl, rfl⟩

/-! ### Post-`black_box` Epilogue (`+0x09e0 -> +0x0a54`, 29 insns) -/

set_option maxHeartbeats 400000 in
private theorem mul2_epilogue_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp outPtr : BitVec 64) (a b m u2 d2 : Scalar52)
    (hsp : sp.toNat % 16 = 0)
    {x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64}
    (hr_sp : rb.sp = sp - 0x110#64) (hr_x29 : rb.x29 = sp - 0x60#64)
    (hr0 : rb.x0 = ((d2.l4 >>> 63).truncate 8).zeroExtend 64)
    (hr19 : rb.x19 = d2.l4)
    (hr20 : rb.x20 = d2.l0 &&& 0x000f_ffff_ffff_ffff#64)
    (hr21 : rb.x21 = d2.l1 &&& 0x000f_ffff_ffff_ffff#64)
    (hr22 : rb.x22 = d2.l2 &&& 0x000f_ffff_ffff_ffff#64)
    (hr23 : rb.x23 = d2.l3 &&& 0x000f_ffff_ffff_ffff#64)
    (hr24 : rb.x24 = 0x2631a5cf5d3ed#64)
    (hr26 : rb.x26 = 0xdea2f79cd6581#64)
    (hr28 : rb.x28 = L2_bv)
    (hm_mod : (scalar52Val m * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL)
    (hu0 : u2.l0.toNat < 2 ^ 52) (hu1 : u2.l1.toNat < 2 ^ 52) (hu2 : u2.l2.toNat < 2 ^ 52)
    (hu3 : u2.l3.toNat < 2 ^ 52) (hu4 : u2.l4.toNat < 2 ^ 46)
    (hU2 : scalar52Val u2 < 2 * edOrderL)
    (hmod2 : (scalar52Val u2 * pow2_260) % edOrderL =
      (scalar52Val m * scalar52Val scalar52RR) % edOrderL)
    (hd0 : d2.l0 = u2.l0 + 0xfffd9ce5a30a2c13#64)
    (hd1 : d2.l1 = (u2.l1 + d2.l0.sshiftRight 63) + 0xfff215d086329a7f#64)
    (hd2 : d2.l2 = (u2.l2 + d2.l1.sshiftRight 63) + 0xffffffffffeb2107#64)
    (hd3 : d2.l3 = u2.l3 + d2.l2.sshiftRight 63)
    (hd4 : d2.l4 = (u2.l4 + d2.l3.sshiftRight 63) + 0xfffff00000000000#64) :
    ReachesAt onExit
      (pl.atomAddr scalar52MulAtom.id + 0x09e0#64)
      (pl.atomAddr scalar52MulAtom.id + 0x0a54#64)
      (CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb ∗
        ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 16#64) 16 ∗ ptsToUninit (outPtr + 32#64) 8 ∗
        ptsToU64 (sp - 0x110#64 + 0x98#64) .full 0#64 ∗
        ptsToU64 (sp - 0x70#64) .full outPtr ∗
        ptsToU64 (sp - 0x60#64) .full x29 ∗ ptsToU64 (sp - 0x58#64) .full x30 ∗
        ptsToU64 (sp - 0x50#64) .full x28 ∗ ptsToU64 (sp - 0x48#64) .full x27 ∗
        ptsToU64 (sp - 0x40#64) .full x26 ∗ ptsToU64 (sp - 0x38#64) .full x25 ∗
        ptsToU64 (sp - 0x30#64) .full x24 ∗ ptsToU64 (sp - 0x28#64) .full x23 ∗
        ptsToU64 (sp - 0x20#64) .full x22 ∗ ptsToU64 (sp - 0x18#64) .full x21 ∗
        ptsToU64 (sp - 0x10#64) .full x20 ∗ ptsToU64 (sp - 0x08#64) .full x19)
      (sepExists fun rb' => sepExists fun out : Scalar52 =>
        ⌜rb'.sp = sp ∧ rb'.x29 = x29 ∧ rb'.x30 = x30 ∧ rb'.simd = rb.simd ∧
          rb'.x19 = x19 ∧ rb'.x20 = x20 ∧ rb'.x21 = x21 ∧ rb'.x22 = x22 ∧ rb'.x23 = x23 ∧
          rb'.x24 = x24 ∧ rb'.x25 = x25 ∧ rb'.x26 = x26 ∧ rb'.x27 = x27 ∧ rb'.x28 = x28 ∧
          Scalar52Canonical out ∧
          scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL⌝ ∗
        CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb' ∗
        ptsTo outPtr .full (scalar52Bytes out) ∗
        ptsToU64 (sp - 0x110#64 + 0x98#64) .full 0#64 ∗
        ptsToU64 (sp - 0x70#64) .full outPtr ∗
        ptsToU64 (sp - 0x60#64) .full x29 ∗ ptsToU64 (sp - 0x58#64) .full x30 ∗
        ptsToU64 (sp - 0x50#64) .full x28 ∗ ptsToU64 (sp - 0x48#64) .full x27 ∗
        ptsToU64 (sp - 0x40#64) .full x26 ∗ ptsToU64 (sp - 0x38#64) .full x25 ∗
        ptsToU64 (sp - 0x30#64) .full x24 ∗ ptsToU64 (sp - 0x28#64) .full x23 ∗
        ptsToU64 (sp - 0x20#64) .full x22 ∗ ptsToU64 (sp - 0x18#64) .full x21 ∗
        ptsToU64 (sp - 0x10#64) .full x20 ∗ ptsToU64 (sp - 0x08#64) .full x19) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27,
    rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *
  subst rsp rx29 rx0 rx19 rx20 rx21 rx22 rx23 rx24 rx26 rx28
  sym_block to 0x09e8; simp only [uxtb_uxtb_eq]
  sym_block to 0x0a0c
  generalize ht0 : (((d2.l0 &&& 0x000f_ffff_ffff_ffff#64) + _) &&& 0x000f_ffff_ffff_ffff#64) = t0
  sym_block to 0x0a18
  generalize ht1 : ((_ + (d2.l1 &&& 0x000f_ffff_ffff_ffff#64)) &&& 0x000f_ffff_ffff_ffff#64) = t1
  sym_block to 0x0a24
  generalize ht2 : ((((d2.l2 &&& 0x000f_ffff_ffff_ffff#64) + _) + _) &&& 0x000f_ffff_ffff_ffff#64) = t2
  sym_block to 0x0a2c
  generalize ht3 : (((d2.l3 &&& 0x000f_ffff_ffff_ffff#64) + _) &&& 0x000f_ffff_ffff_ffff#64) = t3
  sym_block to 0x0a34
  generalize ht4 : (((d2.l4 + _) + _) &&& 0x000f_ffff_ffff_ffff#64) = t4
  sym_block to 0x0a54
  simp only [ptsTo_pair64_split, BitVec.add_assoc]
  let mask := 0#64 - (((d2.l4 >>> 63).truncate 8).zeroExtend 64)
  let s0 := (d2.l0 &&& 0x000f_ffff_ffff_ffff#64) + (mask &&& 0x2631a5cf5d3ed#64)
  let s1 := (mask &&& 0xdea2f79cd6581#64) + (s0 >>> 52) + (d2.l1 &&& 0x000f_ffff_ffff_ffff#64)
  let s2 := ((d2.l2 &&& 0x000f_ffff_ffff_ffff#64) + (mask &&& L2_bv)) + (s1 >>> 52)
  let s3 := (d2.l3 &&& 0x000f_ffff_ffff_ffff#64) + (s2 >>> 52)
  let s4 := (d2.l4 + (mask &&& 0x100000000000#64)) + (s3 >>> 52)
  let out : Scalar52 := ⟨t0, t1, t2, t3, t4⟩
  have hout_def : out = {
      l0 := s0 &&& 0x000f_ffff_ffff_ffff#64, l1 := s1 &&& 0x000f_ffff_ffff_ffff#64,
      l2 := s2 &&& 0x000f_ffff_ffff_ffff#64, l3 := s3 &&& 0x000f_ffff_ffff_ffff#64,
      l4 := s4 &&& 0x000f_ffff_ffff_ffff#64 } := by
    subst ht0 ht1 ht2 ht3 ht4; rfl
  obtain ⟨hcan, hout_eq, _, _, _, _, _⟩ :=
    condSubL_spec hu0 hu1 hu2 hu3 hu4 hU2 hd0 hd1 hd2 hd3 hd4
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (out := out) hout_def
  have hout_mod2 : (scalar52Val out * pow2_260) % edOrderL =
      (scalar52Val m * scalar52Val scalar52RR) % edOrderL := by
    rw [hout_eq, Nat.mod_mul_mod, hmod2]
  have hout_ab : scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL :=
    mul_RR_cancel_spec hcan hm_mod hout_mod2
  refine close_chunk ?_
  refine Entails.trans ?_ (Carbon.sepExists_intro _ out)
  rw [ptsTo_scalar52Bytes_eq outPtr]; dsimp only [scalar52PtsTo]
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcan, hout_ab⟩

/-! ### Top-Level `Scalar52MulHalf2Spec` Composition -/

set_option maxHeartbeats 400000 in
/-- Discharges `Scalar52MulHalf2Spec` (`+0x0494 → ret`) by composing Chunks 0–5,
`subtle::black_box::<u8>` at `+0x09dc`, and the post-`black_box` epilogue. -/
theorem scalar52_mul_half2_ok : Scalar52MulHalf2Spec where
  run := by
    intro onExit pl hpl outPtr aPtr bPtr dqA dqB a b rb0 rbM R hsp hmid
    have hbb : AbiCallOk onExit
        (pl.callTarget scalar52MulAtom.id 0x09dc
          (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
        (CodeAtomLoaded subtleBlackBoxAtom pl) subtleBlackBoxU8Spec := by
      have hven := hpl.ven_mul_9dc
      have hsym : pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" =
          pl.atomAddr subtleBlackBoxAtom.id := hpl.sym_black_box
      simpa [LinkPlacement.callTarget, hven, LinkPlacement.targetBase, hsym] using
        subtle_black_box_u8_atom_ok onExit pl
    dsimp only [Scalar52MulLoadedCtx, scalar52MulMidOff, scalar52MulMidMem]
    refine Reaches.mono_pre
      (P' := ptsToUninit (rb0.sp - 0x110#64) 0xa0 ∗
        (CodeAtomLoaded scalar52MulAtom pl ∗ CodeAtomLoaded subtleBlackBoxAtom pl ∗
          regsOwn rbM ∗ StackBelow (rb0.sp - 0x110#64) 16 ∗
          ptsToU64 (rb0.sp - 0x70#64) .full outPtr ∗ ptsToUninit (rb0.sp - 0x68#64) 0x08 ∗
          ptsToU64 (rb0.sp - 0x60#64) .full rb0.x29 ∗ ptsToU64 (rb0.sp - 0x58#64) .full rb0.x30 ∗
          ptsToU64 (rb0.sp - 0x50#64) .full rb0.x28 ∗ ptsToU64 (rb0.sp - 0x48#64) .full rb0.x27 ∗
          ptsToU64 (rb0.sp - 0x40#64) .full rb0.x26 ∗ ptsToU64 (rb0.sp - 0x38#64) .full rb0.x25 ∗
          ptsToU64 (rb0.sp - 0x30#64) .full rb0.x24 ∗ ptsToU64 (rb0.sp - 0x28#64) .full rb0.x23 ∗
          ptsToU64 (rb0.sp - 0x20#64) .full rb0.x22 ∗ ptsToU64 (rb0.sp - 0x18#64) .full rb0.x21 ∗
          ptsToU64 (rb0.sp - 0x10#64) .full rb0.x20 ∗ ptsToU64 (rb0.sp - 0x08#64) .full rb0.x19 ∗
          ptsToUninit outPtr 40 ∗
          ptsTo aPtr dqA (scalar52Bytes a) ∗ ptsTo bPtr dqB (scalar52Bytes b) ∗ R))
      (by sep_perm) ?_
    refine Carbon.Reaches_ptsToUninit_va_bound (by decide) fun hva => ?_
    have hsp_bound : 0x110 ≤ rb0.sp.toNat := sp_ge_272_of_va_bound hva
    obtain ⟨u, d, hu0, hu1, hu2, hu3, hu4, hU, hmod, hd0, hd1, hd2, hd3, hd4,
      hx20, hx21, hx19, hx23, hx24, hx0⟩ := hmid.mid_cond_sub
    stack_frame split (rb0.sp - 0x110#64) [8, 8, 16, 16, 16, 16, 16, 16, 8, 16, 8, 16]
    stack_frame split outPtr [16, 16, 8]
    refine apply_chunk (mul2_chunk0_reaches onExit pl rbM rb0.sp a b u d hsp
      hmid.sp_eq hmid.fp_eq hx0 hx19 hx20 hx21 hmid.x22_eq hx23 hx24 hmid.x25_eq hmid.x28_eq
      hu0 hu1 hu2 hu3 hu4 hU hmod hd0 hd1 hd2 hd3 hd4)
      (by sep_cancel; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb1, m, v, h1_sp, h1_29, h1_simd, hm_can, hm_mod,
      h1_3, h1_4, h1_8, h1_11, h1_13, h1_17, h1_22, h1_27,
      hp00, hp10, hp01, hp02, hp11, hp03, hp12, hp21, hp30, hp04, hp13, hp14, hp23, hp32⟩
    refine apply_chunk (mul2_chunk1_reaches onExit pl rb1 rb0.sp m hm_can.1.toLimbs52 hsp
      h1_sp h1_29 rfl h1_3 h1_4 rfl rfl h1_8 rfl h1_11 rfl h1_13 rfl rfl rfl h1_17 rfl rfl
      h1_22 h1_27 rfl hp10 hp01 hp02 hp11 hp03 hp12 hp21 hp30 hp04 hp13 hp14 hp23 hp32)
      (by sep_cancel; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb2, c1, h2_sp, h2_29, h2_simd,
      h2_4, h2_9, h2_10, h2_11, h2_12, h2_16, h2_17, h2_22, h2_25, h2_27, h2_30,
      eq1, eq2, eq5, eq6, eq9, hp33, hp24, hp42, hp43, hp34⟩
    have h2_10' : rb2.x10 = (rb2.x25 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 := by
      rw [h2_10, h2_12]
    refine apply_chunk (mul2_chunk2_reaches onExit pl rb2 rb0.sp m hm_can.1.toLimbs52
      h2_sp h2_29 rfl rfl h2_4 rfl rfl h2_9 h2_10' h2_11 h2_12 rfl h2_16 h2_17 rfl rfl rfl
      h2_22 rfl rfl rfl rfl h2_27 rfl h2_30 h2_25 hp00 eq1 hp33 hp24 hp42 hp43 hp34)
      (by sep_cancel; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb3, q0, q1, s11_lo, s12_lo, h3_sp, h3_29, h3_simd,
      h3_2, h3_4, h3_5, h3_11, h3_16, h3_17, h3_18, h3_22, h3_23, h3_24, h3_25, h3_26, h3_27, h3_28, h3_30,
      hq0_lt, hq1_lt, hq1_eq, he0, he1, eq11, eq12, hm_n0_L2, hm_20, hm_n1_L1⟩
    refine apply_chunk (mul2_chunk3_reaches onExit pl rb3 rb0.sp m hm_can.1.toLimbs52 hsp
      h3_sp h3_29 rfl h3_4 h3_5 rfl rfl rfl h3_11 rfl rfl rfl h3_16 h3_17 rfl rfl
      h3_22 h3_23 h3_24 h3_25 h3_26 h3_27 h3_28 h3_30 hq1_lt hq1_eq eq2 eq5 hm_n0_L2 hm_20 hm_n1_L1)
      (by sep_cancel; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb4, q2, q3, h4_sp, h4_29, h4_simd,
      h4_0, h4_1, h4_2, h4_11, h4_15, h4_16, h4_18, h4_19, h4_22, h4_24, h4_25, h4_26, h4_28, h4_30,
      hq2_lt, hq3_lt, hq3_eq, he2, he3, hm_22, hm_31, hm_40, hm_n2_L2⟩
    have eq9' : pair128 rb4.x2 rb4.x18 = m.l2.toNat * RR3_nat + m.l1.toNat * RR4_nat +
        m.l3.toNat * RR2_nat + m.l4.toNat * RR1_nat := by
      rw [h4_2, h3_2, h4_18, h3_18]; exact eq9
    refine apply_chunk (mul2_chunk4_reaches onExit pl rb4 rb0.sp m hm_can.1.toLimbs52
      h4_sp h4_29 rfl rfl rfl rfl rfl rfl rfl rfl h4_11 rfl rfl rfl h4_15 h4_16 rfl rfl h4_19
      h4_22 rfl h4_24 h4_25 h4_26 h4_28 h4_30 hq3_lt hq3_eq eq6 eq9' hm_22 hm_31 hm_40 hm_n2_L2)
      (by sep_cancel; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb5, q4, q5, h5_sp, h5_29, h5_simd,
      h5_0, h5_1, h5_10, h5_11, h5_14, h5_15, h5_24, h5_26, h5_28,
      hq4_lt, hq5_lt, hq5_eq, he4, he5, hm_n4_L2⟩
    have eq11' : pair128 rb5.x0 s11_lo =
        m.l3.toNat * RR3_nat + m.l2.toNat * RR4_nat + m.l4.toNat * RR2_nat := by
      rw [h5_0, h4_0]; exact eq11
    have eq12' : pair128 rb5.x1 s12_lo = m.l4.toNat * RR3_nat + m.l3.toNat * RR4_nat := by
      rw [h5_1, h4_1]; exact eq12
    refine apply_chunk (mul2_chunk5_reaches onExit pl rb5 rb0.sp m hm_can
      h5_sp h5_29 rfl rfl rfl rfl rfl h5_10 h5_11 rfl rfl h5_14 h5_15 h5_24 h5_26 h5_28
      hq5_lt hq5_eq eq11' eq12' hm_n4_L2 he0 he1 he2 he3 he4 he5)
      (by sep_cancel; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb6, u2, d2, h6_sp, h6_29, h6_simd,
      h6_0, h6_19, h6_20, h6_21, h6_22, h6_23, h6_24, h6_26, h6_28,
      hu2_0, hu2_1, hu2_2, hu2_3, hu2_4, hU2, hmod2, hd2_0, hd2_1, hd2_2, hd2_3, hd2_4⟩
    have h6_simd_M : rb6.simd = rbM.simd := by
      rw [h6_simd, h5_simd, h4_simd, h3_simd, h2_simd, h1_simd]
    rcases rb6 with ⟨bx0, bx1, bx2, bx3, bx4, bx5, bx6, bx7, bx8, bx9, bx10, bx11, bx12, bx13,
      bx14, bx15, bx16, bx17, bx18, bx19, bx20, bx21, bx22, bx23, bx24, bx25, bx26, bx27,
      bx28, bx29, bx30, bsp, bpstate, bfpsr, bsimd⟩
    dsimp only at h6_sp h6_29 h6_simd_M h6_0 h6_19 h6_20 h6_21 h6_22 h6_23 h6_24 h6_26 h6_28
    subst bsp bx29 bx0 bx19 bx20 bx21 bx22 bx23 bx24 bx26 bx28 bsimd
    sym_call hbb
    obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ :=
      calleeSaved_simd_eq (by assumption)
    sym_open_inv as ⟨hx0_bb⟩
    rw [hx0_bb]
    generalize hrb_bb : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_bb
    have hbb_d8 : rb_bb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 := by
      rw [← hrb_bb]; exact hd8.trans hmid.d8_eq
    have hbb_d9 : rb_bb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 := by
      rw [← hrb_bb]; exact hd9.trans hmid.d9_eq
    have hbb_d10 : rb_bb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 := by
      rw [← hrb_bb]; exact hd10.trans hmid.d10_eq
    have hbb_d11 : rb_bb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 := by
      rw [← hrb_bb]; exact hd11.trans hmid.d11_eq
    have hbb_d12 : rb_bb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 := by
      rw [← hrb_bb]; exact hd12.trans hmid.d12_eq
    have hbb_d13 : rb_bb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 := by
      rw [← hrb_bb]; exact hd13.trans hmid.d13_eq
    have hbb_d14 : rb_bb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 := by
      rw [← hrb_bb]; exact hd14.trans hmid.d14_eq
    have hbb_d15 : rb_bb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 := by
      rw [← hrb_bb]; exact hd15.trans hmid.d15_eq
    refine apply_chunk (mul2_epilogue_reaches onExit pl rb_bb rb0.sp outPtr a b m u2 d2 hsp
      (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb])
      (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb])
      (by rw [← hrb_bb]) (by rw [← hrb_bb]) (by rw [← hrb_bb])
      hm_mod hu2_0 hu2_1 hu2_2 hu2_3 hu2_4 hU2 hmod2 hd2_0 hd2_1 hd2_2 hd2_3 hd2_4)
      (by sep_cancel; exact Entails.rfl) ?_
    sym_open_inv as ⟨rb_end, out, hend_sp, hend_29, hend_30, hend_simd,
      hend_19, hend_20, hend_21, hend_22, hend_23, hend_24, hend_25, hend_26, hend_27, hend_28,
      hcan, hout_ab⟩
    rcases rb_end with ⟨ex0, ex1, ex2, ex3, ex4, ex5, ex6, ex7, ex8, ex9, ex10, ex11, ex12, ex13,
      ex14, ex15, ex16, ex17, ex18, ex19, ex20, ex21, ex22, ex23, ex24, ex25, ex26, ex27,
      ex28, ex29, ex30, esp, epstate, efpsr, esimd⟩
    dsimp only at hend_sp hend_29 hend_30 hend_simd hend_19 hend_20 hend_21 hend_22 hend_23 hend_24 hend_25 hend_26 hend_27 hend_28
    subst esp ex29 ex30 esimd ex19 ex20 ex21 ex22 ex23 ex24 ex25 ex26 ex27 ex28
    let rb_out : MachineRegs :=
      { x0 := ex0, x1 := ex1, x2 := ex2, x3 := ex3, x4 := ex4, x5 := ex5, x6 := ex6, x7 := ex7,
        x8 := ex8, x9 := ex9, x10 := ex10, x11 := ex11, x12 := ex12, x13 := ex13, x14 := ex14,
        x15 := ex15, x16 := ex16, x17 := ex17, x18 := ex18, x19 := rb0.x19, x20 := rb0.x20,
        x21 := rb0.x21, x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25,
        x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, x30 := rb0.x30,
        sp := rb0.sp, pstate := epstate, fpsr := efpsr, simd := rb_bb.simd }
    have hcs_final : Carbon.CalleeSavedPreserved rb0 rb_out :=
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hbb_d8, d9_eq := hbb_d9, d10_eq := hbb_d10, d11_eq := hbb_d11,
        d12_eq := hbb_d12, d13_eq := hbb_d13, d14_eq := hbb_d14, d15_eq := hbb_d15 }
    sym_stack_free
    sym_step
    refine Reaches.mono_post ?_ (Reaches.refl onExit rb0.x30 _)
    intro pc'
    refine Carbon.sepConj_mono_right _ ?_
    refine Entails.trans ?_ (Carbon.sepExists_intro _ rb_out)
    refine Carbon.pure_sepConj_intro_left hcs_final ?_
    dsimp only [Scalar52MulLoadedCtx, scalar52MulSpec]
    refine Entails.trans (Q :=
      (CodeAtomLoaded scalar52MulAtom pl ∗ CodeAtomLoaded subtleBlackBoxAtom pl) ∗
      regsOwn rb_out ∗ StackBelow rb0.sp 288 ∗
      ((ptsTo outPtr .full (scalar52Bytes out)) ∗
       ptsTo aPtr dqA (scalar52Bytes a) ∗ ptsTo bPtr dqB (scalar52Bytes b)) ∗ R) ?hsep ?_
    case hsep => sep_cancel
    refine Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ ?_))
    refine Carbon.sepConj_mono_left _ (Carbon.sepConj_mono_left _ ?_)
    refine Entails.trans ?_ (Carbon.sepExists_intro _ out)
    exact Carbon.pure_sepConj_intro_left ⟨hcan, hout_ab⟩ Entails.rfl

end LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulHalf2
