/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase -- proof-setup: allow-public-import
import ProofLib
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq

/-!
# `Scalar52::mul` First Half (`Scalar52MulHalf1`)

Proves `Scalar52MulHalf1Spec` (`+0x0000 .. +0x0494` of `Scalar52::mul`): prologue, 5×5 schoolbook
multiplication, first CIOS Montgomery reduction mod `edOrderL`, conditional subtraction setup
`u - L`, and first `subtle::black_box::<u8>` call.

- Mirrors `Scalar52Mont.lean`: allocates the `0x110`-byte stack frame, runs the 15-instruction
  prologue (`+0x0000 → +0x003c`), and composes 6 straight-line `ReachesAt` chunks (`32–56` insns
  each) with zero live carry flags across cut boundaries.
- Discharges the 9-column CIOS polynomial and mod-`L` bound via `Scalar52Base.cios_montgomery_mod_spec`.
- Steps `+0x0490` via `subtle_black_box_u8_atom_ok`, collapses the `0xa0`-byte scratch frame back to
  `ptsToUninit` via `ptsTo_uninit_of_full`, and invokes the midpoint continuation.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulHalf1

open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk Dfrac Entails MachineRegs Reaches ReachesAt SepProp StackBelow
  ptsTo ptsToU64 ptsToUninit regsOwn sepExists
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (edOrderL)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  subtleBlackBoxU8Sym subtleBlackBoxU8Spec
  subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 pow2_260 scalar52Val scalar52Bytes scalar52PtsTo ptsTo_scalar52Bytes_eq
  Scalar52Limbs52 pair128 bv64_and_mask52_toNat
  pair128_mul_umulh pair128_adds_adc pair128_adds_adc_cross pair128_ubfx20_lsl44
  pair128_extr52_lsr52 extr52_toNat_of_lt pair128_eq_mod52_add_div52
  montgomery_limb_zero_mod52 cios_montgomery_mod_spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase (
  scalar52MulAtom subtleBlackBoxAtom Scalar52MulPlacement Scalar52MulLoadedCtx
  scalar52MulMidOff Scalar52MulMidState scalar52MulMidMem Scalar52MulHalf1Spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (subtle_black_box_u8_atom_ok)

attribute [local simp] subtleBlackBoxU8Spec_frameX16 subtleBlackBoxU8Spec_frameX30

private theorem ptsTo_pair64_split (p : BitVec 64) (dq : Dfrac) (x y : BitVec 64) :
    ptsTo p dq (Arm64.leBytes64 x ++ Arm64.leBytes64 y) =
      (ptsToU64 p dq x ∗ ptsToU64 (p + 8#64) dq y) := by
  have hlen : (Arm64.leBytes64 x).length = 8 := by simp [Arm64.leBytes64]
  rw [Carbon.ptsTo_append (by simp [Arm64.leBytes64]), hlen]; rfl

private theorem ptsTo_pair64_split_off (base off off8 : BitVec 64) (dq : Dfrac) (x y : BitVec 64)
    (h : off + 8#64 = off8 := by decide) :
    ptsTo (base + off) dq (Arm64.leBytes64 x ++ Arm64.leBytes64 y) =
      (ptsToU64 (base + off) dq x ∗ ptsToU64 (base + off8) dq y) := by
  rw [ptsTo_pair64_split, BitVec.add_assoc, h]

private theorem evalAddSub_w64_add_some (x y : BitVec 64) (c : Bool) :
    Arm64.evalAddSub Arm64.RegWidth.W64 Arm64.AddSubOp.ADD x y (some c) =
      ((Arm64.AddWithCarry64 x y c).1, none) := rfl

private theorem w_L2_norm :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 57081#64) &&&
        0xffff_ffff_0000_ffff#64 ||| 1310720#64)) = 1367801#64 := by decide

private theorem sub272_add (sp a b : BitVec 64) (h : (-272#64) + a = -b := by decide) :
    sp - 272#64 + a = sp - b := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, h]

private theorem ushr63_trunc8_zext64 (x : BitVec 64) :
    ((x >>> 63).truncate 8).zeroExtend 64 = x >>> 63 := by
  apply BitVec.eq_of_toNat_eq
  have h : (x >>> 63).toNat < 2 := by
    simp only [BitVec.toNat_ushiftRight]
    have hx := x.isLt
    omega
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
  omega

private theorem pair128_mul_const (x c64 : BitVec 64) (c128 : BitVec 128) (cNat : Nat)
    (h128 : c64.zeroExtend 128 = c128 := by decide) (hNat : c64.toNat = cNat := by decide) :
    pair128 (((x.zeroExtend 128 * c128) >>> 64).truncate 64) (x * c64) = x.toNat * cNat := by
  rw [← h128, ← hNat]; exact pair128_mul_umulh x c64

private theorem pair128_mul_comm (x y : BitVec 64) :
    pair128 (((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64) (x * y) =
      y.toNat * x.toNat := by
  rw [pair128_mul_umulh, Nat.mul_comm]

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

private theorem close_chunk0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {R : MachineRegs → SepProp}
    (hR : (ctx ∗ regsOwn rb) ⊢ R rb) :
    ReachesAt onExit pc pc (ctx ∗ regsOwn rb) (sepExists R) :=
  Reaches.mono_post
    (fun _ => Carbon.sepConj_mono_right _ (Entails.trans hR (Carbon.sepExists_intro R rb)))
    (Reaches.refl onExit pc (ctx ∗ regsOwn rb))

private theorem mont_div52_exact {hi0 lo0 hiS loS : BitVec 64}
    (heq : pair128 hiS loS =
      (((lo0 * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed) +
        pair128 hi0 lo0) :
    (pair128 hiS loS / 2 ^ 52) * 2 ^ 52 =
      pair128 hi0 lo0 +
        (((lo0 * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed) := by
  have hz := montgomery_limb_zero_mod52 hi0 lo0
  have hcomm : pair128 hiS loS = pair128 hi0 lo0 +
      (((lo0 * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed) := by
    omega
  have hdvd := Nat.div_add_mod (pair128 hiS loS) (2 ^ 52)
  rw [hcomm] at hdvd ⊢
  rw [hz, Nat.add_zero, Nat.mul_comm] at hdvd
  exact hdvd

private theorem mul52_lt {x y : Nat} (hx : x < 2 ^ 52) (hy : y < 2 ^ 52) : x * y < 2 ^ 104 := by
  simpa [← Nat.pow_add] using Nat.mul_lt_mul'' hx hy

private theorem mask52_lt (w : BitVec 64) : (w &&& 0x000f_ffff_ffff_ffff#64).toNat < 2 ^ 52 := by
  rw [bv64_and_mask52_toNat]; exact Nat.mod_lt _ (by decide)

/-! ### Chunk 1 (`0x03c -> 0x0dc`, 40 insns): Initial Products & `S1..S3` -/
set_option maxHeartbeats 400000 in
private theorem mul_h1_chunk1_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (a b : Scalar52)
    (ha : Scalar52Limbs52 a) (hb : Scalar52Limbs52 b)
    (hsp : sp.toNat % 16 = 0) (_hsp_bound : 272 ≤ sp.toNat)
    (hr_sp : rb.sp = sp - 272#64) (hr_x29 : rb.x29 = sp - 272#64 + 176#64)
    (hr2 : rb.x2 = a.l4) (hr6 : rb.x6 = b.l4) (hr9 : rb.x9 = a.l0)
    (hr11 : rb.x11 = b.l2) (hr12 : rb.x12 = a.l1) (hr13 : rb.x13 = a.l2)
    (hr14 : rb.x14 = a.l3) (hr16 : rb.x16 = b.l0) (hr17 : rb.x17 = b.l1)
    (hr20 : rb.x20 = b.l3) :
    ReachesAt onExit
      (pl.atomAddr scalar52MulAtom.id + 0x03c#64)
      (pl.atomAddr scalar52MulAtom.id + 0x0dc#64)
      (CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb ∗
        ptsToUninit (sp - 272#64 + 40#64) 8 ∗
        ptsToUninit (sp - 272#64 + 64#64) 8 ∗
        ptsToUninit (sp - 272#64 + 80#64) 16 ∗
        ptsToUninit (sp - 272#64 + 96#64) 16 ∗
        ptsToUninit (sp - 272#64 + 112#64) 16 ∗
        ptsToUninit (sp - 272#64 + 128#64) 16)
      (sepExists fun rb' =>
        sepExists fun st28 : BitVec 64 => sepExists fun p00_hi : BitVec 64 =>
        sepExists fun p03_lo : BitVec 64 => sepExists fun p03_hi : BitVec 64 =>
        sepExists fun p13_lo : BitVec 64 => sepExists fun p13_hi : BitVec 64 =>
        sepExists fun p04_lo : BitVec 64 => sepExists fun p04_hi : BitVec 64 =>
        sepExists fun st80 : BitVec 64 => sepExists fun st88 : BitVec 64 =>
          ⌜rb'.sp = sp - 272#64 ∧ rb'.x29 = sp - 272#64 + 176#64 ∧ rb'.simd = rb.simd ∧
            rb'.x2 = a.l4 ∧ rb'.x6 = b.l4 ∧ rb'.x11 = b.l2 ∧ rb'.x12 = a.l1 ∧
            rb'.x13 = a.l2 ∧ rb'.x14 = a.l3 ∧ rb'.x16 = b.l0 ∧ rb'.x17 = b.l1 ∧
            rb'.x20 = b.l3 ∧ rb'.x21 = a.l3 * b.l3 ∧ rb'.x24 = b.l0 * a.l0 ∧
            rb'.x25 = 0xdea2f79cd6581#64 ∧
            pair128 p00_hi (b.l0 * a.l0) = a.l0.toNat * b.l0.toNat ∧
            pair128 p03_hi p03_lo = a.l0.toNat * b.l3.toNat ∧
            pair128 p13_hi p13_lo = a.l1.toNat * b.l3.toNat ∧
            pair128 p04_hi p04_lo = a.l0.toNat * b.l4.toNat ∧
            pair128 rb'.x9 rb'.x8 = a.l2.toNat * b.l3.toNat ∧
            pair128 rb'.x1 rb'.x30 = a.l1.toNat * b.l0.toNat + a.l0.toNat * b.l1.toNat ∧
            pair128 rb'.x23 rb'.x27 =
              a.l0.toNat * b.l2.toNat + a.l1.toNat * b.l1.toNat + a.l2.toNat * b.l0.toNat⌝ ∗
          CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb' ∗
          ptsToU64 (sp - 272#64 + 40#64) .full st28 ∗
          ptsToU64 (sp - 272#64 + 64#64) .full p00_hi ∗
          ptsToU64 (sp - 272#64 + 80#64) .full p03_lo ∗
          ptsToU64 (sp - 272#64 + 88#64) .full p03_hi ∗
          ptsTo (sp - 272#64 + 96#64) .full (Arm64.leBytes64 p13_lo ++ Arm64.leBytes64 p13_hi) ∗
          ptsToU64 (sp - 272#64 + 112#64) .full p04_lo ∗
          ptsToU64 (sp - 272#64 + 120#64) .full p04_hi ∗
          ptsToU64 (sp - 272#64 + 128#64) .full st80 ∗
          ptsToU64 (sp - 272#64 + 136#64) .full st88) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27,
    rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *; subst rsp rx29 rx2 rx6 rx9 rx11 rx12 rx13 rx14 rx16 rx17 rx20
  sym_block to 0x060; simp only [ptsTo_pair64_split_off (sp - 272#64) 128#64 136#64]
  sym_block to 0x08c; simp only [evalAddSub_w64_add_some]
  generalize hs1_hi : (Arm64.AddWithCarry64 _ _ _).fst = s1_hi
  sym_block to 0x0a0; simp only [evalAddSub_w64_add_some]
  generalize hs2_hi : (Arm64.AddWithCarry64 _ _ _).fst = s2_hi
  sym_block to 0x0dc; simp only [evalAddSub_w64_add_some]
  generalize hs3_hi : (Arm64.AddWithCarry64 _ _ _).fst = s3_hi
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have h104 : (2 ^ 104 : Nat) = 20282409603651670423947251286016 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  have b10 := mul52_lt ha1 hb0; have b01 := mul52_lt ha0 hb1
  have b02 := mul52_lt ha0 hb2; have b11 := mul52_lt ha1 hb1; have b20 := mul52_lt ha2 hb0
  have eq1 := adc_step (pair128_mul_umulh a.l1 b.l0) (pair128_mul_comm b.l1 a.l0) (by omega) hs1_hi
  have eq2 := adc_step (pair128_mul_comm b.l2 a.l0) (pair128_mul_umulh a.l1 b.l1) (by omega) hs2_hi
  have eq3 := adc_step eq2 (pair128_mul_umulh a.l2 b.l0) (by omega) hs3_hi
  refine close_chunk ?_
  refine Entails.trans ?_ (Carbon.sepExists_intro _ (((b.l2.zeroExtend 128 * a.l0.zeroExtend 128) >>> 64).truncate 64))
  refine Entails.trans ?_ (Carbon.sepExists_intro _ (((b.l0.zeroExtend 128 * a.l0.zeroExtend 128) >>> 64).truncate 64))
  refine Entails.trans ?_ (Carbon.sepExists_intro _ (b.l3 * a.l0))
  refine Entails.trans ?_ (Carbon.sepExists_intro _ (((b.l3.zeroExtend 128 * a.l0.zeroExtend 128) >>> 64).truncate 64))
  refine Entails.trans ?_ (Carbon.sepExists_intro _ (b.l3 * a.l1))
  refine Entails.trans ?_ (Carbon.sepExists_intro _ (((b.l3.zeroExtend 128 * a.l1.zeroExtend 128) >>> 64).truncate 64))
  refine Entails.trans ?_ (Carbon.sepExists_intro _ (b.l4 * a.l0))
  refine Entails.trans ?_ (Carbon.sepExists_intro _ (((b.l4.zeroExtend 128 * a.l0.zeroExtend 128) >>> 64).truncate 64))
  refine Entails.trans ?_ (Carbon.sepExists_intro _ (((a.l1.zeroExtend 128 * b.l0.zeroExtend 128) >>> 64).truncate 64))
  refine Entails.trans ?_ (Carbon.sepExists_intro _ (b.l1 * a.l0))
  refine Carbon.pure_sepConj_intro_left ?_ (by
    rw [ptsTo_pair64_split_off (sp - 272#64) 80#64 88#64,
        ptsTo_pair64_split_off (sp - 272#64) 112#64 120#64]
    sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    pair128_mul_comm b.l0 a.l0, pair128_mul_comm b.l3 a.l0, pair128_mul_comm b.l3 a.l1,
    pair128_mul_comm b.l4 a.l0, pair128_mul_comm b.l3 a.l2, eq1, eq3⟩

/-! ### Chunk 2 (`0x0dc -> 0x1bc`, 56 insns): `S4..S9`, `q0`, `w0`, `w1` -/
set_option maxHeartbeats 400000 in
private theorem mul_h1_chunk2_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (a b : Scalar52)
    (ha : Scalar52Limbs52 a) (hb : Scalar52Limbs52 b)
    (hsp : sp.toNat % 16 = 0) (_hsp_bound : 272 ≤ sp.toNat)
    {p00_hi s1_hi s1_lo s3_hi s3_lo p23_hi p23_lo st80 st88 : BitVec 64}
    (hr_sp : rb.sp = sp - 272#64) (hr_x29 : rb.x29 = sp - 272#64 + 176#64)
    (hr1 : rb.x1 = s1_hi) (hr2 : rb.x2 = a.l4) (hr6 : rb.x6 = b.l4)
    (hr8 : rb.x8 = p23_lo) (hr9 : rb.x9 = p23_hi) (hr11 : rb.x11 = b.l2)
    (hr12 : rb.x12 = a.l1) (hr13 : rb.x13 = a.l2) (hr14 : rb.x14 = a.l3)
    (hr16 : rb.x16 = b.l0) (hr17 : rb.x17 = b.l1) (hr20 : rb.x20 = b.l3)
    (hr21 : rb.x21 = a.l3 * b.l3) (hr23 : rb.x23 = s3_hi)
    (hr24 : rb.x24 = b.l0 * a.l0) (hr25 : rb.x25 = 0xdea2f79cd6581#64)
    (hr27 : rb.x27 = s3_lo) (hr30 : rb.x30 = s1_lo)
    (hp00 : pair128 p00_hi (b.l0 * a.l0) = a.l0.toNat * b.l0.toNat)
    (eq1 : pair128 s1_hi s1_lo = a.l1.toNat * b.l0.toNat + a.l0.toNat * b.l1.toNat) :
    ReachesAt onExit
      (pl.atomAddr scalar52MulAtom.id + 0x0dc#64)
      (pl.atomAddr scalar52MulAtom.id + 0x1bc#64)
      (CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb ∗
        ptsToUninit (sp - 272#64 + 48#64) 16 ∗
        ptsToU64 (sp - 272#64 + 64#64) .full p00_hi ∗
        ptsToUninit (sp - 272#64 + 72#64) 8 ∗
        ptsToU64 (sp - 272#64 + 128#64) .full st80 ∗
        ptsToU64 (sp - 272#64 + 136#64) .full st88 ∗
        ptsToUninit (sp - 272#64 + 144#64) 16)
      (sepExists fun rb' =>
        sepExists fun q0 : Nat =>
        sepExists fun p21_lo : BitVec 64 => sepExists fun p21_hi : BitVec 64 =>
        sepExists fun w0 : BitVec 64 =>
        sepExists fun s6_lo : BitVec 64 => sepExists fun s6_hi : BitVec 64 =>
          ⌜rb'.sp = sp - 272#64 ∧ rb'.x29 = sp - 272#64 + 176#64 ∧ rb'.simd = rb.simd ∧
            rb'.x2 = a.l4 ∧ rb'.x6 = b.l4 ∧ rb'.x7 = rb'.x18 * 0x51da312547e1b#64 ∧
            rb'.x9 = 1367801#64 ∧ rb'.x10 = 0x2631a5cf5d3ed#64 ∧
            rb'.x11 = b.l2 ∧ rb'.x12 = a.l1 ∧ rb'.x13 = a.l2 ∧ rb'.x14 = a.l3 ∧
            rb'.x16 = b.l0 ∧ rb'.x17 = b.l1 ∧ rb'.x20 = 0x2631a5cf5d3ed#64 ∧
            rb'.x21 = ((a.l2.zeroExtend 128 * b.l2.zeroExtend 128) >>> 64).truncate 64 ∧
            rb'.x22 = 0x51da312547e1b#64 ∧ rb'.x23 = s3_hi ∧
            rb'.x25 = 0xdea2f79cd6581#64 ∧ rb'.x27 = s3_lo ∧
            q0 < 2 ^ 54 ∧
            q0 * 2 ^ 52 =
              a.l0.toNat * b.l0.toNat +
                (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed ∧
            pair128 rb'.x4 rb'.x8 =
              (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801 ∧
            pair128 rb'.x15 rb'.x18 =
              a.l1.toNat * b.l0.toNat + a.l0.toNat * b.l1.toNat +
                (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q0 ∧
            pair128 rb'.x0 rb'.x3 =
              a.l2.toNat * b.l4.toNat + a.l3.toNat * b.l3.toNat + a.l4.toNat * b.l2.toNat ∧
            pair128 s6_hi s6_lo = a.l4.toNat * b.l3.toNat + a.l3.toNat * b.l4.toNat ∧
            pair128 p21_hi p21_lo = a.l2.toNat * b.l1.toNat⌝ ∗
          CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb' ∗
          ptsTo (sp - 272#64 + 48#64) .full (Arm64.leBytes64 p21_lo ++ Arm64.leBytes64 p21_hi) ∗
          ptsToU64 (sp - 272#64 + 64#64) .full p00_hi ∗
          ptsToU64 (sp - 272#64 + 72#64) .full w0 ∗
          ptsTo (sp - 272#64 + 128#64) .full (Arm64.leBytes64 s6_lo ++ Arm64.leBytes64 s6_hi) ∗
          ptsToU64 (sp - 272#64 + 144#64) .full p23_lo ∗
          ptsToU64 (sp - 272#64 + 152#64) .full p23_hi) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27,
    rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *; subst rsp rx29 rx1 rx2 rx6 rx8 rx9 rx11 rx12 rx13 rx14 rx16 rx17 rx20
    rx21 rx23 rx24 rx25 rx27 rx30
  sym_block to 0x130; simp only [evalAddSub_w64_add_some]
  generalize hs4_hi : (Arm64.AddWithCarry64 _ _ _).fst = s4_hi
  sym_block to 0x160; simp only [evalAddSub_w64_add_some]
  generalize hs5_hi : (Arm64.AddWithCarry64 _ _ _).fst = s5_hi
  sym_block to 0x174; simp only [evalAddSub_w64_add_some]
  generalize hs6_hi : (Arm64.AddWithCarry64 _ _ _).fst = s6_hi
  sym_block to 0x18c; simp only [evalAddSub_w64_add_some]
  generalize hs7_hi : (Arm64.AddWithCarry64 _ _ _).fst = s7_hi
  sym_block to 0x19c; simp only [w_L2_norm]
  generalize hc0_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c0_lo
  sym_block to 0x1a8; simp only [evalAddSub_w64_add_some]
  generalize hs8_hi : (Arm64.AddWithCarry64 _ _ _).fst = s8_hi
  sym_block to 0x1bc; simp only [evalAddSub_w64_add_some]
  generalize hs9_hi : (Arm64.AddWithCarry64 _ _ _).fst = s9_hi
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have h104 : (2 ^ 104 : Nat) = 20282409603651670423947251286016 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  have h52 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h54 : (2 ^ 54 : Nat) = 18014398509481984 := by decide
  have b00 := mul52_lt ha0 hb0; have b10 := mul52_lt ha1 hb0; have b01 := mul52_lt ha0 hb1
  have b24 := mul52_lt ha2 hb4; have b33 := mul52_lt ha3 hb3; have b42 := mul52_lt ha4 hb2
  have b43 := mul52_lt ha4 hb3; have b34 := mul52_lt ha3 hb4
  let w0 := b.l0 * a.l0 * 0x51da312547e1b#64; have hn0 := mask52_lt w0
  have eq4 := adc_step (pair128_mul_comm b.l4 a.l2) (pair128_mul_umulh a.l3 b.l3) (by omega) hs4_hi
  have eq5 := adc_step eq4 (pair128_mul_umulh a.l4 b.l2) (by omega) hs5_hi
  have eq6 := adc_step (pair128_mul_umulh a.l4 b.l3) (pair128_mul_comm b.l4 a.l3) (by omega) hs6_hi
  have hm_n0_L0 := pair128_mul_const (w0 &&& 0x000f_ffff_ffff_ffff#64) 0x2631a5cf5d3ed#64 0x2631a5cf5d3ed#128 0x2631a5cf5d3ed
  have hm_n0_L1 := pair128_mul_const (w0 &&& 0x000f_ffff_ffff_ffff#64) 0xdea2f79cd6581#64 0xdea2f79cd6581#128 0xdea2f79cd6581
  have hm_n0_L2 := pair128_mul_const (w0 &&& 0x000f_ffff_ffff_ffff#64) 1367801#64 1367801#128 1367801
  have eq7 : pair128 s7_hi ((w0 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + b.l0 * a.l0) =
      (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed + pair128 p00_hi (b.l0 * a.l0) := by
    rw [← hs7_hi, pair128_adds_adc _ _ _ _ (by rw [hm_n0_L0, hp00]; omega), hm_n0_L0]
  let q0 := pair128 s7_hi ((w0 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + b.l0 * a.l0) / 2 ^ 52
  have he0 : q0 * 2 ^ 52 = a.l0.toNat * b.l0.toNat + (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed := by
    have hd := mont_div52_exact eq7; rw [hp00] at hd; exact hd
  have hc0 : pair128 (s7_hi >>> 52) c0_lo = q0 := by rw [← hc0_lo, pair128_extr52_lsr52]
  have eq8 := adc_step eq1 hm_n0_L1 (by omega) hs8_hi
  have eq9 := adc_step eq8 hc0 (by omega) hs9_hi
  refine close_chunk ?_
  refine Entails.trans ?_ (Carbon.sepExists_intro _ q0)
  refine Entails.trans ?_ (Carbon.sepExists_intro _ (a.l2 * b.l1))
  refine Entails.trans ?_ (Carbon.sepExists_intro _ (((a.l2.zeroExtend 128 * b.l1.zeroExtend 128) >>> 64).truncate 64))
  refine Entails.trans ?_ (Carbon.sepExists_intro _ w0)
  refine Entails.trans ?_ (Carbon.sepExists_intro _ (a.l4 * b.l3 + b.l4 * a.l3))
  refine Entails.trans ?_ (Carbon.sepExists_intro _ s6_hi)
  refine Carbon.pure_sepConj_intro_left ?_ (by
    rw [ptsTo_pair64_split_off (sp - 272#64) 144#64 152#64,
        ptsTo_pair64_split_off (sp - 272#64) 128#64 136#64]
    sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by omega, he0, hm_n0_L2, eq9, eq5, eq6, pair128_mul_umulh a.l2 b.l1⟩

/-! ### Chunk 3 (`0x1bc -> 0x294`, 54 insns): `S10..S20`, `q1`, `q2`, `w2`, `w3` -/
set_option maxHeartbeats 400000 in
private theorem mul_h1_chunk3_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (a b : Scalar52)
    (ha : Scalar52Limbs52 a) (hb : Scalar52Limbs52 b)
    (hsp : sp.toNat % 16 = 0) (_hsp_bound : 272 ≤ sp.toNat)
    {q0 : Nat} {w0 w1 n0L2_hi n0L2_lo s3_hi s3_lo s9_hi s9_lo p21_lo p21_hi p03_lo p03_hi : BitVec 64}
    (hr_sp : rb.sp = sp - 272#64) (hr_x29 : rb.x29 = sp - 272#64 + 176#64)
    (hr2 : rb.x2 = a.l4) (hr4 : rb.x4 = n0L2_hi) (hr7 : rb.x7 = w1) (hr8 : rb.x8 = n0L2_lo)
    (hr9 : rb.x9 = 1367801#64) (hr11 : rb.x11 = b.l2) (hr12 : rb.x12 = a.l1)
    (hr13 : rb.x13 = a.l2) (hr14 : rb.x14 = a.l3) (hr15 : rb.x15 = s9_hi)
    (hr16 : rb.x16 = b.l0) (hr18 : rb.x18 = s9_lo) (hr20 : rb.x20 = 0x2631a5cf5d3ed#64)
    (hr22 : rb.x22 = 0x51da312547e1b#64) (hr23 : rb.x23 = s3_hi)
    (hr25 : rb.x25 = 0xdea2f79cd6581#64) (hr27 : rb.x27 = s3_lo)
    (hw1 : w1 = s9_lo * 0x51da312547e1b#64) (hq0_lt : q0 < 2 ^ 54)
    (hm_n0_L2 : pair128 n0L2_hi n0L2_lo = (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801)
    (eq9 : pair128 s9_hi s9_lo =
      a.l1.toNat * b.l0.toNat + a.l0.toNat * b.l1.toNat +
        (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q0)
    (eq3 : pair128 s3_hi s3_lo =
      a.l0.toNat * b.l2.toNat + a.l1.toNat * b.l1.toNat + a.l2.toNat * b.l0.toNat)
    (hp21 : pair128 p21_hi p21_lo = a.l2.toNat * b.l1.toNat)
    (hp03 : pair128 p03_hi p03_lo = a.l0.toNat * b.l3.toNat) :
    ReachesAt onExit
      (pl.atomAddr scalar52MulAtom.id + 0x1bc#64)
      (pl.atomAddr scalar52MulAtom.id + 0x294#64)
      (CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb ∗
        ptsTo (sp - 272#64 + 48#64) .full (Arm64.leBytes64 p21_lo ++ Arm64.leBytes64 p21_hi) ∗
        ptsToU64 (sp - 272#64 + 80#64) .full p03_lo ∗
        ptsToU64 (sp - 272#64 + 88#64) .full p03_hi)
      (sepExists fun rb' =>
        sepExists fun q1 : Nat => sepExists fun q2 : Nat =>
          ⌜rb'.sp = sp - 272#64 ∧ rb'.x29 = sp - 272#64 + 176#64 ∧ rb'.simd = rb.simd ∧
            rb'.x0 = rb.x0 ∧ rb'.x2 = a.l4 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = 1367801#64 ∧
            rb'.x6 = rb.x6 ∧ rb'.x7 = w1 ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = b.l2 ∧
            rb'.x12 = a.l1 ∧ rb'.x13 = a.l2 * b.l2 ∧ rb'.x14 = a.l3 ∧
            rb'.x16 = rb'.x8 * 0x51da312547e1b#64 ∧ rb'.x17 = rb.x17 ∧
            rb'.x21 = rb.x21 ∧ rb'.x22 = 0x51da312547e1b#64 ∧
            rb'.x23 = rb'.x26 &&& 0x000f_ffff_ffff_ffff#64 ∧
            rb'.x25 = 0xdea2f79cd6581#64 ∧ rb'.x28 = 1367801#64 ∧
            q1 < 2 ^ 55 ∧ q2 < 2 ^ 56 ∧
            q1 * 2 ^ 52 =
              a.l1.toNat * b.l0.toNat + a.l0.toNat * b.l1.toNat +
                (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q0 +
                (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed ∧
            q2 * 2 ^ 52 =
              a.l0.toNat * b.l2.toNat + a.l1.toNat * b.l1.toNat + a.l2.toNat * b.l0.toNat +
                (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801 +
                (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q1 +
                (rb'.x26 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed ∧
            pair128 rb'.x15 rb'.x8 =
              a.l2.toNat * b.l1.toNat + a.l1.toNat * b.l2.toNat +
                a.l0.toNat * b.l3.toNat + a.l3.toNat * b.l0.toNat +
                (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801 +
                (rb'.x26 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q2 ∧
            pair128 rb'.x20 rb'.x18 = a.l4.toNat * b.l0.toNat⌝ ∗
          CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb' ∗
          ptsTo (sp - 272#64 + 48#64) .full (Arm64.leBytes64 p21_lo ++ Arm64.leBytes64 p21_hi) ∗
          ptsToU64 (sp - 272#64 + 80#64) .full p03_lo ∗
          ptsToU64 (sp - 272#64 + 88#64) .full p03_hi) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27,
    rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *; subst rsp rx29 rx2 rx4 rx7 rx8 rx9 rx11 rx12 rx13 rx14 rx15 rx16 rx18
    rx20 rx22 rx23 rx25 rx27
  sym_block to 0x1dc; simp only [evalAddSub_w64_add_some]
  generalize hs10_hi : (Arm64.AddWithCarry64 _ _ _).fst = s10_hi
  sym_block to 0x1e8; simp only [evalAddSub_w64_add_some]
  generalize hs11_hi : (Arm64.AddWithCarry64 _ _ _).fst = s11_hi
  generalize hc1_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c1_lo
  sym_block to 0x1f8; simp only [evalAddSub_w64_add_some]
  generalize hs12_hi : (Arm64.AddWithCarry64 _ _ _).fst = s12_hi
  sym_block to 0x204; simp only [evalAddSub_w64_add_some]
  generalize hs13_hi : (Arm64.AddWithCarry64 _ _ _).fst = s13_hi
  sym_block to 0x230; simp only [evalAddSub_w64_add_some]
  generalize hs14_hi : (Arm64.AddWithCarry64 _ _ _).fst = s14_hi
  sym_block to 0x238; simp only [evalAddSub_w64_add_some]
  generalize hs15_hi : (Arm64.AddWithCarry64 _ _ _).fst = s15_hi
  sym_block to 0x248
  generalize hc2_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c2_lo
  sym_block to 0x258; simp only [evalAddSub_w64_add_some]
  generalize hs16_hi : (Arm64.AddWithCarry64 _ _ _).fst = s16_hi
  sym_block to 0x264; simp only [evalAddSub_w64_add_some]
  generalize hs17_hi : (Arm64.AddWithCarry64 _ _ _).fst = s17_hi
  sym_block to 0x270; simp only [evalAddSub_w64_add_some]
  generalize hs18_hi : (Arm64.AddWithCarry64 _ _ _).fst = s18_hi
  sym_block to 0x27c; simp only [evalAddSub_w64_add_some]
  generalize hs19_hi : (Arm64.AddWithCarry64 _ _ _).fst = s19_hi
  sym_block to 0x294; simp only [evalAddSub_w64_add_some]
  generalize hs20_hi : (Arm64.AddWithCarry64 _ _ _).fst = s20_hi
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have h104 : (2 ^ 104 : Nat) = 20282409603651670423947251286016 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  have h52 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h54 : (2 ^ 54 : Nat) = 18014398509481984 := by decide
  have h55 : (2 ^ 55 : Nat) = 36028797018963968 := by decide
  have h56 : (2 ^ 56 : Nat) = 72057594037927936 := by decide
  have b10 := mul52_lt ha1 hb0; have b01 := mul52_lt ha0 hb1
  have b02 := mul52_lt ha0 hb2; have b11 := mul52_lt ha1 hb1; have b20 := mul52_lt ha2 hb0
  have b21 := mul52_lt ha2 hb1; have b12 := mul52_lt ha1 hb2; have b03 := mul52_lt ha0 hb3
  have b30 := mul52_lt ha3 hb0; have hn0 := mask52_lt w0; have hn1 := mask52_lt w1
  have hm_n1_L0 := pair128_mul_const (w1 &&& 0x000f_ffff_ffff_ffff#64) 0x2631a5cf5d3ed#64 0x2631a5cf5d3ed#128 0x2631a5cf5d3ed
  have hm_n1_L1 := pair128_mul_const (w1 &&& 0x000f_ffff_ffff_ffff#64) 0xdea2f79cd6581#64 0xdea2f79cd6581#128 0xdea2f79cd6581
  have hm_n1_L2 := pair128_mul_const (w1 &&& 0x000f_ffff_ffff_ffff#64) 1367801#64 1367801#128 1367801
  have eq10 : pair128 s10_hi ((w1 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s9_lo) =
      (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed + pair128 s9_hi s9_lo := by
    rw [← hs10_hi, pair128_adds_adc _ _ _ _ (by rw [hm_n1_L0, eq9]; omega), hm_n1_L0]
  let q1 := pair128 s10_hi ((w1 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s9_lo) / 2 ^ 52
  have he1 : q1 * 2 ^ 52 =
      a.l1.toNat * b.l0.toNat + a.l0.toNat * b.l1.toNat +
        (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q0 +
        (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed := by
    have eq10' : pair128 s10_hi ((w1 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s9_lo) =
        (((s9_lo * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed) +
        pair128 s9_hi s9_lo := by rw [← hw1]; exact eq10
    have hd := mont_div52_exact eq10'; rw [← hw1, eq9] at hd; exact hd
  have hc1 : pair128 (s10_hi >>> 52) c1_lo = q1 := by rw [← hc1_lo, pair128_extr52_lsr52]
  have eq11 := adc_step eq3 hm_n0_L2 (by omega) hs11_hi
  have eq12 := adc_step eq11 hm_n1_L1 (by omega) hs12_hi
  have eq13 := adc_step eq12 hc1 (by omega) hs13_hi
  let s13_lo := s3_lo + n0L2_lo + (w1 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c1_lo
  let w2 := s13_lo * 0x51da312547e1b#64; have hn2 := mask52_lt w2
  have hm_n2_L0 := pair128_mul_const (w2 &&& 0x000f_ffff_ffff_ffff#64) 0x2631a5cf5d3ed#64 0x2631a5cf5d3ed#128 0x2631a5cf5d3ed
  have hm_n2_L1 := pair128_mul_const (w2 &&& 0x000f_ffff_ffff_ffff#64) 0xdea2f79cd6581#64 0xdea2f79cd6581#128 0xdea2f79cd6581
  have eq14 : pair128 s14_hi ((w2 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s13_lo) =
      (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed + pair128 s13_hi s13_lo := by
    rw [← hs14_hi, pair128_adds_adc _ _ _ _ (by rw [hm_n2_L0, eq13]; omega), hm_n2_L0]
  let q2 := pair128 s14_hi ((w2 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s13_lo) / 2 ^ 52
  have he2 : q2 * 2 ^ 52 =
      a.l0.toNat * b.l2.toNat + a.l1.toNat * b.l1.toNat + a.l2.toNat * b.l0.toNat +
        (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801 +
        (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q1 +
        (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed := by
    have hd := mont_div52_exact eq14; rw [eq13] at hd; exact hd
  have hc2 : pair128 (s14_hi >>> 52) c2_lo = q2 := by rw [← hc2_lo, pair128_extr52_lsr52]
  have eq15 := adc_step hp21 (pair128_mul_comm b.l2 a.l1) (by omega) hs15_hi
  have eq16 := adc_step eq15 hp03 (by omega) hs16_hi
  have eq17 := adc_step eq16 (pair128_mul_umulh a.l3 b.l0) (by omega) hs17_hi
  have eq18 := adc_step eq17 hm_n1_L2 (by omega) hs18_hi
  have eq19 := adc_step eq18 hm_n2_L1 (by omega) hs19_hi
  have eq20 := adc_step eq19 hc2 (by omega) hs20_hi
  refine close_chunk ?_
  refine Entails.trans ?_ (Carbon.sepExists_intro _ q1)
  refine Entails.trans ?_ (Carbon.sepExists_intro _ q2)
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, w_L2_norm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, w_L2_norm, by omega, by omega, he1, he2, eq20, pair128_mul_umulh a.l4 b.l0⟩

/-! ### Chunk 4 (`0x294 -> 0x370`, 55 insns): `S21..S31`, `q3`, `q4`, `w4` -/
set_option maxHeartbeats 400000 in
private theorem mul_h1_chunk4_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (a b : Scalar52)
    (ha : Scalar52Limbs52 a) (hb : Scalar52Limbs52 b)
    (hsp : sp.toNat % 16 = 0) (_hsp_bound : 272 ≤ sp.toNat)
    {q2 : Nat} {w0 w1 w2 w3 s20_hi s20_lo p22_hi p22_lo p40_hi p40_lo
      p13_lo p13_hi p04_lo p04_hi p23_lo p23_hi : BitVec 64}
    (hr_sp : rb.sp = sp - 272#64) (hr_x29 : rb.x29 = sp - 272#64 + 176#64)
    (hr2 : rb.x2 = a.l4) (hr4 : rb.x4 = 1367801#64) (hr6 : rb.x6 = b.l4)
    (hr8 : rb.x8 = s20_lo) (hr10 : rb.x10 = 0x2631a5cf5d3ed#64)
    (hr11 : rb.x11 = b.l2) (hr12 : rb.x12 = a.l1) (hr13 : rb.x13 = p22_lo)
    (hr14 : rb.x14 = a.l3) (hr15 : rb.x15 = s20_hi) (hr16 : rb.x16 = w3)
    (hr17 : rb.x17 = b.l1) (hr18 : rb.x18 = p40_lo) (hr20 : rb.x20 = p40_hi)
    (hr21 : rb.x21 = p22_hi) (hr22 : rb.x22 = 0x51da312547e1b#64)
    (hr23 : rb.x23 = w2 &&& 0x000f_ffff_ffff_ffff#64)
    (hr25 : rb.x25 = 0xdea2f79cd6581#64) (hr28 : rb.x28 = 1367801#64)
    (hw3 : w3 = s20_lo * 0x51da312547e1b#64) (hq2_lt : q2 < 2 ^ 56)
    (eq20 : pair128 s20_hi s20_lo =
      a.l2.toNat * b.l1.toNat + a.l1.toNat * b.l2.toNat +
        a.l0.toNat * b.l3.toNat + a.l3.toNat * b.l0.toNat +
        (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801 +
        (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q2)
    (hp22 : pair128 p22_hi p22_lo = a.l2.toNat * b.l2.toNat)
    (hp40 : pair128 p40_hi p40_lo = a.l4.toNat * b.l0.toNat)
    (hp13 : pair128 p13_hi p13_lo = a.l1.toNat * b.l3.toNat)
    (hp04 : pair128 p04_hi p04_lo = a.l0.toNat * b.l4.toNat)
    (hp23 : pair128 p23_hi p23_lo = a.l2.toNat * b.l3.toNat) :
    ReachesAt onExit
      (pl.atomAddr scalar52MulAtom.id + 0x294#64)
      (pl.atomAddr scalar52MulAtom.id + 0x370#64)
      (CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb ∗
        ptsToU64 (sp - 272#64 + 72#64) .full w0 ∗
        ptsTo (sp - 272#64 + 96#64) .full (Arm64.leBytes64 p13_lo ++ Arm64.leBytes64 p13_hi) ∗
        ptsToU64 (sp - 272#64 + 112#64) .full p04_lo ∗
        ptsToU64 (sp - 272#64 + 120#64) .full p04_hi ∗
        ptsToU64 (sp - 272#64 + 144#64) .full p23_lo ∗
        ptsToU64 (sp - 272#64 + 152#64) .full p23_hi)
      (sepExists fun rb' =>
        sepExists fun q3 : Nat => sepExists fun q4 : Nat =>
          ⌜rb'.sp = sp - 272#64 ∧ rb'.x29 = sp - 272#64 + 176#64 ∧ rb'.simd = rb.simd ∧
            rb'.x0 = rb.x0 ∧ rb'.x2 = a.l4 ∧ rb'.x3 = rb.x3 ∧ rb'.x6 = b.l4 ∧
            rb'.x7 = rb.x7 ∧ rb'.x14 = rb'.x12 &&& 0x000f_ffff_ffff_ffff#64 ∧
            rb'.x16 = w3 ∧ rb'.x22 = 0x2631a5cf5d3ed#64 ∧
            rb'.x25 = 0xdea2f79cd6581#64 ∧ rb'.x26 = rb.x26 ∧ rb'.x28 = 1367801#64 ∧
            q3 < 2 ^ 56 ∧ q4 < 2 ^ 56 ∧
            q3 * 2 ^ 52 =
              a.l2.toNat * b.l1.toNat + a.l1.toNat * b.l2.toNat +
                a.l0.toNat * b.l3.toNat + a.l3.toNat * b.l0.toNat +
                (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801 +
                (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q2 +
                (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed ∧
            q4 * 2 ^ 52 =
              a.l1.toNat * b.l3.toNat + a.l2.toNat * b.l2.toNat +
                (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
                a.l3.toNat * b.l1.toNat + a.l0.toNat * b.l4.toNat + a.l4.toNat * b.l0.toNat +
                (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801 +
                (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q3 +
                (rb'.x12 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed ∧
            pair128 rb'.x9 rb'.x8 = q4 ∧
            pair128 rb'.x4 rb'.x11 = a.l3.toNat * b.l2.toNat + a.l2.toNat * b.l3.toNat ∧
            pair128 rb'.x1 rb'.x18 = a.l1.toNat * b.l4.toNat ∧
            pair128 rb'.x13 rb'.x17 = a.l4.toNat * b.l1.toNat ∧
            pair128 rb'.x21 rb'.x15 = (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801⌝ ∗
          CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb' ∗
          ptsToU64 (sp - 272#64 + 72#64) .full w0 ∗
          ptsTo (sp - 272#64 + 96#64) .full (Arm64.leBytes64 p13_lo ++ Arm64.leBytes64 p13_hi) ∗
          ptsToU64 (sp - 272#64 + 112#64) .full p04_lo ∗
          ptsToU64 (sp - 272#64 + 120#64) .full p04_hi ∗
          ptsToU64 (sp - 272#64 + 144#64) .full p23_lo ∗
          ptsToU64 (sp - 272#64 + 152#64) .full p23_hi) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27,
    rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *; subst rsp rx29 rx2 rx4 rx6 rx8 rx10 rx11 rx12 rx13 rx14 rx15 rx16 rx17
    rx18 rx20 rx21 rx22 rx23 rx25 rx28
  sym_block to 0x2b8; simp only [evalAddSub_w64_add_some]
  generalize hs21_hi : (Arm64.AddWithCarry64 _ _ _).fst = s21_hi
  sym_block to 0x2c8
  generalize hc3_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c3_lo
  sym_block to 0x2d4; simp only [evalAddSub_w64_add_some]
  generalize hs22_hi : (Arm64.AddWithCarry64 _ _ _).fst = s22_hi
  sym_block to 0x2e4; simp only [evalAddSub_w64_add_some]
  generalize hs23_hi : (Arm64.AddWithCarry64 _ _ _).fst = s23_hi
  sym_block to 0x2f0; simp only [evalAddSub_w64_add_some]
  generalize hs24_hi : (Arm64.AddWithCarry64 _ _ _).fst = s24_hi
  sym_block to 0x300; simp only [evalAddSub_w64_add_some]
  generalize hs25_hi : (Arm64.AddWithCarry64 _ _ _).fst = s25_hi
  sym_block to 0x30c; simp only [evalAddSub_w64_add_some]
  generalize hs26_hi : (Arm64.AddWithCarry64 _ _ _).fst = s26_hi
  sym_block to 0x314; simp only [evalAddSub_w64_add_some]
  generalize hs27_hi : (Arm64.AddWithCarry64 _ _ _).fst = s27_hi
  sym_block to 0x320; simp only [evalAddSub_w64_add_some]
  generalize hs28_hi : (Arm64.AddWithCarry64 _ _ _).fst = s28_hi
  sym_block to 0x330; simp only [evalAddSub_w64_add_some]
  generalize hs29_hi : (Arm64.AddWithCarry64 _ _ _).fst = s29_hi
  sym_block to 0x358; simp only [evalAddSub_w64_add_some]
  generalize hs30_hi : (Arm64.AddWithCarry64 _ _ _).fst = s30_hi
  sym_block to 0x370; simp only [evalAddSub_w64_add_some]
  generalize hs31_hi : (Arm64.AddWithCarry64 _ _ _).fst = s31_hi
  generalize hc4_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c4_lo
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have h104 : (2 ^ 104 : Nat) = 20282409603651670423947251286016 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  have h52 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h56 : (2 ^ 56 : Nat) = 72057594037927936 := by decide
  have h44 : (2 ^ 44 : Nat) = 0x100000000000 := by decide
  have b21 := mul52_lt ha2 hb1; have b12 := mul52_lt ha1 hb2; have b03 := mul52_lt ha0 hb3
  have b30 := mul52_lt ha3 hb0; have b13 := mul52_lt ha1 hb3; have b22 := mul52_lt ha2 hb2
  have b31 := mul52_lt ha3 hb1; have b04 := mul52_lt ha0 hb4; have b40 := mul52_lt ha4 hb0
  have b32 := mul52_lt ha3 hb2; have b23 := mul52_lt ha2 hb3
  have hn0 := mask52_lt w0; have hn1 := mask52_lt w1; have hn2 := mask52_lt w2; have hn3 := mask52_lt w3
  have hm_n2_L2 := pair128_mul_const (w2 &&& 0x000f_ffff_ffff_ffff#64) 1367801#64 1367801#128 1367801
  have hm_n3_L0 := pair128_mul_const (w3 &&& 0x000f_ffff_ffff_ffff#64) 0x2631a5cf5d3ed#64 0x2631a5cf5d3ed#128 0x2631a5cf5d3ed
  have hm_n3_L1 := pair128_mul_const (w3 &&& 0x000f_ffff_ffff_ffff#64) 0xdea2f79cd6581#64 0xdea2f79cd6581#128 0xdea2f79cd6581
  have hm_n3_L2 := pair128_mul_const (w3 &&& 0x000f_ffff_ffff_ffff#64) 1367801#64 1367801#128 1367801
  have hubfx0 := pair128_ubfx20_lsl44 w0; rw [h44] at hubfx0
  have eq21 : pair128 s21_hi ((w3 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s20_lo) =
      (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed + pair128 s20_hi s20_lo := by
    rw [← hs21_hi, pair128_adds_adc _ _ _ _ (by rw [hm_n3_L0, eq20]; omega), hm_n3_L0]
  let q3 := pair128 s21_hi ((w3 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s20_lo) / 2 ^ 52
  have he3 : q3 * 2 ^ 52 =
      a.l2.toNat * b.l1.toNat + a.l1.toNat * b.l2.toNat +
        a.l0.toNat * b.l3.toNat + a.l3.toNat * b.l0.toNat +
        (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801 +
        (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q2 +
        (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed := by
    have eq21' : pair128 s21_hi ((w3 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s20_lo) =
        (((s20_lo * 0x51da312547e1b#64) &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed) +
        pair128 s20_hi s20_lo := by rw [← hw3]; exact eq21
    have hd := mont_div52_exact eq21'; rw [← hw3, eq20] at hd; exact hd
  have hc3 : pair128 (s21_hi >>> 52) c3_lo = q3 := by rw [← hc3_lo, pair128_extr52_lsr52]
  have eq22 := adc_step hp13 hp22 (by omega) hs22_hi
  have eq23 := adc_step eq22 hubfx0 (by omega) hs23_hi
  have eq24 := adc_step eq23 (pair128_mul_umulh a.l3 b.l1) (by omega) hs24_hi
  have eq25 := adc_step eq24 hp04 (by omega) hs25_hi
  have eq26 := adc_step eq25 hp40 (by omega) hs26_hi
  have eq27 := adc_step eq26 hm_n2_L2 (by omega) hs27_hi
  have eq28 := adc_step eq27 hm_n3_L1 (by omega) hs28_hi
  have eq29 := adc_step eq28 hc3 (by omega) hs29_hi
  let s29_lo := p13_lo + p22_lo + (w0 <<< 44) + a.l3 * b.l1 + p04_lo + p40_lo +
    (w2 &&& 0x000f_ffff_ffff_ffff#64) * 1367801#64 +
    (w3 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c3_lo
  let w4 := s29_lo * 0x51da312547e1b#64; have hn4 := mask52_lt w4
  have hm_n4_L0 := pair128_mul_const (w4 &&& 0x000f_ffff_ffff_ffff#64) 0x2631a5cf5d3ed#64 0x2631a5cf5d3ed#128 0x2631a5cf5d3ed
  have eq30 : pair128 s30_hi ((w4 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s29_lo) =
      (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed + pair128 s29_hi s29_lo := by
    rw [← hs30_hi, pair128_adds_adc _ _ _ _ (by rw [hm_n4_L0, eq29]; omega), hm_n4_L0]
  let q4 := pair128 s30_hi ((w4 &&& 0x000f_ffff_ffff_ffff#64) * 0x2631a5cf5d3ed#64 + s29_lo) / 2 ^ 52
  have he4 : q4 * 2 ^ 52 =
      a.l1.toNat * b.l3.toNat + a.l2.toNat * b.l2.toNat +
        (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
        a.l3.toNat * b.l1.toNat + a.l0.toNat * b.l4.toNat + a.l4.toNat * b.l0.toNat +
        (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801 +
        (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q3 +
        (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed := by
    have hd := mont_div52_exact eq30; rw [eq29] at hd; exact hd
  have hc4 : pair128 (s30_hi >>> 52) c4_lo = q4 := by rw [← hc4_lo, pair128_extr52_lsr52]
  have eq31 := adc_step (pair128_mul_umulh a.l3 b.l2) hp23 (by omega) hs31_hi
  refine close_chunk ?_
  refine Entails.trans ?_ (Carbon.sepExists_intro _ q3)
  refine Entails.trans ?_ (Carbon.sepExists_intro _ q4)
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by omega, by omega, he3, he4, hc4, eq31,
    pair128_mul_comm b.l4 a.l1, pair128_mul_umulh a.l4 b.l1, hm_n3_L2⟩

/-! ### Chunk 5 (`0x370 -> 0x3f0`, 32 insns): `S32..S40`, `q5`, `q6`, `u0`, `u1` -/
set_option maxHeartbeats 400000 in
private theorem mul_h1_chunk5_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (a b : Scalar52)
    (ha : Scalar52Limbs52 a) (hb : Scalar52Limbs52 b)
    {q4 : Nat}
    {w1 w2 w3 w4 c4_hi c4_lo s5_hi s5_lo s6_hi s6_lo s31_hi s31_lo
      p14_hi p14_lo p41_hi p41_lo n3L2_hi n3L2_lo : BitVec 64}
    (hr_sp : rb.sp = sp - 272#64) (hr_x29 : rb.x29 = sp - 272#64 + 176#64)
    (hr0 : rb.x0 = s5_hi) (hr1 : rb.x1 = p14_hi) (hr3 : rb.x3 = s5_lo)
    (hr4 : rb.x4 = s31_hi) (hr7 : rb.x7 = w1) (hr8 : rb.x8 = c4_lo) (hr9 : rb.x9 = c4_hi)
    (hr11 : rb.x11 = s31_lo) (hr12 : rb.x12 = w4) (hr13 : rb.x13 = p41_hi)
    (hr14 : rb.x14 = w4 &&& 0x000f_ffff_ffff_ffff#64) (hr15 : rb.x15 = n3L2_lo)
    (hr16 : rb.x16 = w3) (hr17 : rb.x17 = p41_lo) (hr18 : rb.x18 = p14_lo)
    (hr21 : rb.x21 = n3L2_hi) (hr25 : rb.x25 = 0xdea2f79cd6581#64)
    (hr26 : rb.x26 = w2) (hr28 : rb.x28 = 1367801#64)
    (hq4_lt : q4 < 2 ^ 56) (hc4 : pair128 c4_hi c4_lo = q4)
    (eq31 : pair128 s31_hi s31_lo = a.l3.toNat * b.l2.toNat + a.l2.toNat * b.l3.toNat)
    (hp14 : pair128 p14_hi p14_lo = a.l1.toNat * b.l4.toNat)
    (hp41 : pair128 p41_hi p41_lo = a.l4.toNat * b.l1.toNat)
    (hm_n3_L2 : pair128 n3L2_hi n3L2_lo = (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801)
    (eq5 : pair128 s5_hi s5_lo =
      a.l2.toNat * b.l4.toNat + a.l3.toNat * b.l3.toNat + a.l4.toNat * b.l2.toNat) :
    ReachesAt onExit
      (pl.atomAddr scalar52MulAtom.id + 0x370#64)
      (pl.atomAddr scalar52MulAtom.id + 0x3f0#64)
      (CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb ∗
        ptsTo (sp - 272#64 + 128#64) .full (Arm64.leBytes64 s6_lo ++ Arm64.leBytes64 s6_hi))
      (sepExists fun rb' =>
        sepExists fun q5 : Nat => sepExists fun q6 : Nat =>
          ⌜rb'.sp = sp - 272#64 ∧ rb'.x29 = sp - 272#64 + 176#64 ∧ rb'.simd = rb.simd ∧
            rb'.x2 = rb.x2 ∧ rb'.x6 = rb.x6 ∧
            rb'.x11 = (w3 >>> 20) &&& 0xffffffff#64 ∧ rb'.x12 = w4 ∧
            rb'.x13 = s6_lo ∧ rb'.x15 = s6_hi ∧ rb'.x16 = w3 ∧
            rb'.x22 = rb.x22 ∧ rb'.x25 = 0xdea2f79cd6581#64 ∧ rb'.x28 = 1367801#64 ∧
            rb'.x8.toNat < 2 ^ 52 ∧ rb'.x10.toNat < 2 ^ 52 ∧
            q6 < 2 ^ 55 ∧ pair128 rb'.x9 rb'.x14 = q6 ∧
            rb'.x8.toNat + q5 * 2 ^ 52 =
              a.l3.toNat * b.l2.toNat + a.l2.toNat * b.l3.toNat +
                a.l1.toNat * b.l4.toNat + a.l4.toNat * b.l1.toNat +
                (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
                (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801 +
                (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q4 ∧
            rb'.x10.toNat + q6 * 2 ^ 52 =
              a.l2.toNat * b.l4.toNat + a.l3.toNat * b.l3.toNat + a.l4.toNat * b.l2.toNat +
                (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
                (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801 + q5⌝ ∗
          CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb' ∗
          ptsTo (sp - 272#64 + 128#64) .full (Arm64.leBytes64 s6_lo ++ Arm64.leBytes64 s6_hi)) := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27,
    rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *; subst rsp rx29 rx0 rx1 rx3 rx4 rx7 rx8 rx9 rx11 rx12 rx13 rx14 rx15
    rx16 rx17 rx18 rx21 rx25 rx26 rx28
  sym_block to 0x378; simp only [evalAddSub_w64_add_some]
  generalize hs32_hi : (Arm64.AddWithCarry64 _ _ _).fst = s32_hi
  sym_block to 0x384; simp only [evalAddSub_w64_add_some]
  generalize hs33_hi : (Arm64.AddWithCarry64 _ _ _).fst = s33_hi
  sym_block to 0x394; simp only [evalAddSub_w64_add_some]
  generalize hs34_hi : (Arm64.AddWithCarry64 _ _ _).fst = s34_hi
  sym_block to 0x3a0; simp only [evalAddSub_w64_add_some]
  generalize hs35_hi : (Arm64.AddWithCarry64 _ _ _).fst = s35_hi
  sym_block to 0x3ac; simp only [evalAddSub_w64_add_some]
  generalize hs36_hi : (Arm64.AddWithCarry64 _ _ _).fst = s36_hi
  sym_block to 0x3b8; simp only [evalAddSub_w64_add_some]
  generalize hs37_hi : (Arm64.AddWithCarry64 _ _ _).fst = s37_hi
  sym_block to 0x3c8; simp only [evalAddSub_w64_add_some]
  generalize hs38_hi : (Arm64.AddWithCarry64 _ _ _).fst = s38_hi
  generalize hc5_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c5_lo
  sym_block to 0x3d4; simp only [evalAddSub_w64_add_some]
  generalize hs39_hi : (Arm64.AddWithCarry64 _ _ _).fst = s39_hi
  sym_block to 0x3e0; simp only [evalAddSub_w64_add_some]
  generalize hs40_hi : (Arm64.AddWithCarry64 _ _ _).fst = s40_hi
  sym_block to 0x3f0
  generalize hc6_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c6_lo
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have h104 : (2 ^ 104 : Nat) = 20282409603651670423947251286016 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  have h52 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h55 : (2 ^ 55 : Nat) = 36028797018963968 := by decide
  have h56 : (2 ^ 56 : Nat) = 72057594037927936 := by decide
  have h44 : (2 ^ 44 : Nat) = 0x100000000000 := by decide
  have b32 := mul52_lt ha3 hb2; have b23 := mul52_lt ha2 hb3; have b14 := mul52_lt ha1 hb4
  have b41 := mul52_lt ha4 hb1; have b24 := mul52_lt ha2 hb4; have b33 := mul52_lt ha3 hb3
  have b42 := mul52_lt ha4 hb2
  have hn1 := mask52_lt w1; have hn2 := mask52_lt w2; have hn3 := mask52_lt w3; have hn4 := mask52_lt w4
  have hm_n4_L1 := pair128_mul_const (w4 &&& 0x000f_ffff_ffff_ffff#64) 0xdea2f79cd6581#64 0xdea2f79cd6581#128 0xdea2f79cd6581
  have hm_n4_L2 := pair128_mul_const (w4 &&& 0x000f_ffff_ffff_ffff#64) 1367801#64 1367801#128 1367801
  have hubfx1 := pair128_ubfx20_lsl44 w1; rw [h44] at hubfx1
  have hubfx2 := pair128_ubfx20_lsl44 w2; rw [h44] at hubfx2
  have eq32 := adc_step eq31 hp14 (by omega) hs32_hi
  have eq33 := adc_step eq32 hp41 (by omega) hs33_hi
  have eq34 := adc_step eq33 hubfx1 (by omega) hs34_hi
  have eq35 := adc_step eq34 hm_n3_L2 (by omega) hs35_hi
  have eq36 := adc_step eq35 hm_n4_L1 (by omega) hs36_hi
  have eq37 := adc_step eq36 hc4 (by omega) hs37_hi
  let s37_lo := s31_lo + p14_lo + p41_lo + (w1 <<< 44) + n3L2_lo +
    (w4 &&& 0x000f_ffff_ffff_ffff#64) * 0xdea2f79cd6581#64 + c4_lo
  let q5 := pair128 s37_hi s37_lo / 2 ^ 52
  have he5 := (pair128_eq_mod52_add_div52 s37_hi s37_lo).symm.trans eq37
  have hc5 : pair128 (s37_hi >>> 52) c5_lo = q5 := by rw [← hc5_lo, pair128_extr52_lsr52]
  have eq38 := adc_step eq5 hubfx2 (by omega) hs38_hi
  have eq39 := adc_step eq38 hm_n4_L2 (by omega) hs39_hi
  have eq40 := adc_step eq39 hc5 (by omega) hs40_hi
  let s40_lo := s5_lo + (w2 <<< 44) + (w4 &&& 0x000f_ffff_ffff_ffff#64) * 1367801#64 + c5_lo
  let q6 := pair128 s40_hi s40_lo / 2 ^ 52
  have he6 := (pair128_eq_mod52_add_div52 s40_hi s40_lo).symm.trans eq40
  have hc6 : pair128 (s40_hi >>> 52) c6_lo = q6 := by rw [← hc6_lo, pair128_extr52_lsr52]
  refine close_chunk ?_
  refine Entails.trans ?_ (Carbon.sepExists_intro _ q5)
  refine Entails.trans ?_ (Carbon.sepExists_intro _ q6)
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    mask52_lt _, mask52_lt _, by omega, hc6, he5, he6⟩

/-! ### Chunk 6 (`0x3f0 -> 0x490`, 40 insns, 0 stack slots): `S41..S44`, CIOS Mod, & `u - L` -/
set_option maxHeartbeats 400000 in
private theorem mul_h1_chunk6_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (sp : BitVec 64) (a b : Scalar52)
    (ha : Scalar52Limbs52 a) (hb : Scalar52Limbs52 b)
    (hab_lt : scalar52Val a * scalar52Val b < pow2_260 * edOrderL)
    {q0 q1 q2 q3 q4 q5 q6 : Nat}
    {w0 w1 w2 w3 w4 u0 u1 c6_hi c6_lo s6_hi s6_lo : BitVec 64}
    (hr_sp : rb.sp = sp - 272#64) (hr_x29 : rb.x29 = sp - 272#64 + 176#64)
    (hr2 : rb.x2 = a.l4) (hr6 : rb.x6 = b.l4) (hr8 : rb.x8 = u0) (hr9 : rb.x9 = c6_hi)
    (hr10 : rb.x10 = u1) (hr11 : rb.x11 = (w3 >>> 20) &&& 0xffffffff#64)
    (hr12 : rb.x12 = w4) (hr13 : rb.x13 = s6_lo) (hr14 : rb.x14 = c6_lo)
    (hr15 : rb.x15 = s6_hi) (hr16 : rb.x16 = w3)
    (hr22 : rb.x22 = 0x2631a5cf5d3ed#64) (hr25 : rb.x25 = 0xdea2f79cd6581#64)
    (hr28 : rb.x28 = 1367801#64)
    (hu0_lt : u0.toNat < 2 ^ 52) (hu1_lt : u1.toNat < 2 ^ 52)
    (hq6_lt : q6 < 2 ^ 55) (hc6 : pair128 c6_hi c6_lo = q6)
    (eq6 : pair128 s6_hi s6_lo = a.l4.toNat * b.l3.toNat + a.l3.toNat * b.l4.toNat)
    (he0 : q0 * 2 ^ 52 =
      a.l0.toNat * b.l0.toNat +
        (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed)
    (he1 : q1 * 2 ^ 52 =
      a.l1.toNat * b.l0.toNat + a.l0.toNat * b.l1.toNat +
        (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q0 +
        (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed)
    (he2 : q2 * 2 ^ 52 =
      a.l0.toNat * b.l2.toNat + a.l1.toNat * b.l1.toNat + a.l2.toNat * b.l0.toNat +
        (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801 +
        (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q1 +
        (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed)
    (he3 : q3 * 2 ^ 52 =
      a.l2.toNat * b.l1.toNat + a.l1.toNat * b.l2.toNat + a.l0.toNat * b.l3.toNat +
        a.l3.toNat * b.l0.toNat +
        (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801 +
        (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q2 +
        (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed)
    (he4 : q4 * 2 ^ 52 =
      a.l1.toNat * b.l3.toNat + a.l2.toNat * b.l2.toNat +
        (w0 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
        a.l3.toNat * b.l1.toNat + a.l0.toNat * b.l4.toNat + a.l4.toNat * b.l0.toNat +
        (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801 +
        (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q3 +
        (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x2631a5cf5d3ed)
    (he5 : u0.toNat + q5 * 2 ^ 52 =
      a.l3.toNat * b.l2.toNat + a.l2.toNat * b.l3.toNat +
        a.l1.toNat * b.l4.toNat + a.l4.toNat * b.l1.toNat +
        (w1 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
        (w3 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801 +
        (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0xdea2f79cd6581 + q4)
    (he6 : u1.toNat + q6 * 2 ^ 52 =
      a.l2.toNat * b.l4.toNat + a.l3.toNat * b.l3.toNat + a.l4.toNat * b.l2.toNat +
        (w2 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 +
        (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 1367801 + q5) :
    ReachesAt onExit
      (pl.atomAddr scalar52MulAtom.id + 0x3f0#64)
      (pl.atomAddr scalar52MulAtom.id + 0x490#64)
      (CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb)
      (sepExists fun rb' => sepExists fun u : Scalar52 => sepExists fun d : Scalar52 =>
        ⌜rb'.sp = sp - 272#64 ∧ rb'.x29 = sp - 272#64 + 176#64 ∧ rb'.simd = rb.simd ∧
          rb'.x0 = d.l4 >>> 63 ∧
          rb'.x19 = d.l2 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb'.x20 = d.l0 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb'.x21 = d.l1 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb'.x22 = 0x2631a5cf5d3ed#64 ∧
          rb'.x23 = d.l3 &&& 0x000f_ffff_ffff_ffff#64 ∧
          rb'.x24 = d.l4 ∧
          rb'.x25 = 0xdea2f79cd6581#64 ∧
          rb'.x28 = 1367801#64 ∧
          u.l0.toNat < 2 ^ 52 ∧ u.l1.toNat < 2 ^ 52 ∧ u.l2.toNat < 2 ^ 52 ∧
          u.l3.toNat < 2 ^ 52 ∧ u.l4.toNat < 2 ^ 46 ∧
          scalar52Val u < 2 * edOrderL ∧
          (scalar52Val u * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL ∧
          d.l0 = u.l0 + 0xfffd9ce5a30a2c13#64 ∧
          d.l1 = (u.l1 + d.l0.sshiftRight 63) + 0xfff215d086329a7f#64 ∧
          d.l2 = (u.l2 + d.l1.sshiftRight 63) + 0xffffffffffeb2107#64 ∧
          d.l3 = u.l3 + d.l2.sshiftRight 63 ∧
          d.l4 = (u.l4 + d.l3.sshiftRight 63) + 0xfffff00000000000#64⌝ ∗
        CodeAtomLoaded scalar52MulAtom pl ∗ regsOwn rb') := by
  dsimp only [ReachesAt]
  rcases rb with ⟨rx0, rx1, rx2, rx3, rx4, rx5, rx6, rx7, rx8, rx9, rx10, rx11, rx12, rx13,
    rx14, rx15, rx16, rx17, rx18, rx19, rx20, rx21, rx22, rx23, rx24, rx25, rx26, rx27,
    rx28, rx29, rx30, rsp, pstate, fpsr, simd⟩
  dsimp only at *; subst rsp rx29 rx2 rx6 rx8 rx9 rx10 rx11 rx12 rx13 rx14 rx15 rx16
    rx22 rx25 rx28
  sym_block to 0x3fc; simp only [evalAddSub_w64_add_some]
  generalize hs41_hi : (Arm64.AddWithCarry64 _ _ _).fst = s41_hi
  sym_block to 0x418; simp only [evalAddSub_w64_add_some]
  generalize hs42_hi : (Arm64.AddWithCarry64 _ _ _).fst = s42_hi
  sym_block to 0x430
  generalize hc7_lo : BitVec.truncate 64 (((_ : BitVec 64) ++ (_ : BitVec 64)) >>> 52) = c7_lo
  sym_block to 0x458; simp only [evalAddSub_w64_add_some]
  generalize hs43_hi : (Arm64.AddWithCarry64 _ _ _).fst = s43_hi
  sym_block to 0x468; simp only [evalAddSub_w64_add_some]
  generalize hs44_hi : (Arm64.AddWithCarry64 _ _ _).fst = s44_hi
  sym_block to 0x490
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have h104 : (2 ^ 104 : Nat) = 20282409603651670423947251286016 := by decide
  have h116 : (2 ^ 116 : Nat) = 83076749736557242056487941267521536 := by decide
  have h128 : (2 ^ 128 : Nat) = 340282366920938463463374607431768211456 := by decide
  have h52 : (2 ^ 52 : Nat) = 4503599627370496 := by decide
  have h55 : (2 ^ 55 : Nat) = 36028797018963968 := by decide
  have h44 : (2 ^ 44 : Nat) = 0x100000000000 := by decide
  have b43 := mul52_lt ha4 hb3; have b34 := mul52_lt ha3 hb4; have b44 := mul52_lt ha4 hb4
  have hn0 := mask52_lt w0; have hn1 := mask52_lt w1; have hn2 := mask52_lt w2
  have hn3 := mask52_lt w3; have hn4 := mask52_lt w4
  have hm_44 := pair128_mul_umulh a.l4 b.l4
  have hubfx3 := pair128_ubfx20_lsl44 w3; rw [h44] at hubfx3
  have hubfx4 := pair128_ubfx20_lsl44 w4; rw [h44] at hubfx4
  have eq41 := adc_step eq6 hubfx3 (by omega) hs41_hi
  have eq42 := adc_step eq41 hc6 (by omega) hs42_hi
  let s42_lo := s6_lo + (w3 <<< 44) + c6_lo
  let q7 := pair128 s42_hi s42_lo / 2 ^ 52
  let u2 := s42_lo &&& 0x000f_ffff_ffff_ffff#64
  have he7 := (pair128_eq_mod52_add_div52 s42_hi s42_lo).symm.trans eq42
  have hc7 : pair128 (s42_hi >>> 52) c7_lo = q7 := by rw [← hc7_lo, pair128_extr52_lsr52]
  have eq43 := adc_step_cross hm_44 hubfx4 (by omega) hs43_hi
  have eq44 := adc_step eq43 hc7 (by omega) hs44_hi
  let s44_lo := a.l4 * b.l4 + (w4 <<< 44) + c7_lo
  let u3 := s44_lo &&& 0x000f_ffff_ffff_ffff#64
  let u4 := (((s44_hi ++ s44_lo : BitVec 128) >>> 52).truncate 64)
  have hu4_nat : u4.toNat = pair128 s44_hi s44_lo / 2 ^ 52 :=
    extr52_toNat_of_lt s44_hi s44_lo (by rw [eq44]; omega)
  have he8 : u3.toNat + u4.toNat * 2 ^ 52 =
      a.l4.toNat * b.l4.toNat + (w4 &&& 0x000f_ffff_ffff_ffff#64).toNat * 0x100000000000 + q7 := by
    rw [hu4_nat, ← pair128_eq_mod52_add_div52 s44_hi s44_lo, eq44]
  obtain ⟨hu4_lt, hU_lt, hmod⟩ :=
    cios_montgomery_mod_spec hn0 hn1 hn2 hn3 hn4 hab_lt he0 he1 he2 he3 he4 he5 he6 he7 he8
  let d0 := u0 + 0xfffd9ce5a30a2c13#64
  let d1 := (u1 + d0.sshiftRight 63) + 0xfff215d086329a7f#64
  let d2 := (u2 + d1.sshiftRight 63) + 0xffffffffffeb2107#64
  let d3 := u3 + d2.sshiftRight 63
  let d4 := (u4 + d3.sshiftRight 63) + 0xfffff00000000000#64
  let u : Scalar52 := ⟨u0, u1, u2, u3, u4⟩
  let d : Scalar52 := ⟨d0, d1, d2, d3, d4⟩
  refine close_chunk0 ?_
  refine Entails.trans ?_ (Carbon.sepExists_intro _ u)
  refine Entails.trans ?_ (Carbon.sepExists_intro _ d)
  refine Carbon.pure_sepConj_intro_left ?_ (by sep_cancel)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hu0_lt, hu1_lt, mask52_lt _, mask52_lt _, hu4_lt, hU_lt, hmod, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Scratch Collapse & Top-Level `Scalar52MulHalf1Spec` (`+0x0000 → +0x0494`) -/

private theorem ptsToU64_bupd_uninit (p v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  simpa [ptsToU64, Arm64.leBytes64] using Carbon.ptsTo_uninit_of_full p (Arm64.leBytes64 v)

private theorem ptsToPair64_bupd_uninit (p x y : BitVec 64) :
    ptsTo p .full (Arm64.leBytes64 x ++ Arm64.leBytes64 y) ⊢ |==> ptsToUninit p 16 := by
  simpa [Arm64.leBytes64] using Carbon.ptsTo_uninit_of_full p (Arm64.leBytes64 x ++ Arm64.leBytes64 y)

private theorem bupd_uninit_join {p : BitVec 64} {m n : Nat} {P Q : SepProp}
    (h1 : P ⊢ |==> ptsToUninit p m)
    (h2 : Q ⊢ |==> ptsToUninit (p + BitVec.ofNat 64 m) n)
    (hmn : m + n ≤ 2 ^ 64 := by decide) :
    (P ∗ Q) ⊢ |==> ptsToUninit p (m + n) := by
  rw [Carbon.ptsToUninit_add hmn]
  exact Entails.trans (Carbon.sepConj_mono h1 h2) (Carbon.bupd_sepConj _ _)

private theorem scratch_to_uninit (base : BitVec 64)
    (st28 p21_lo p21_hi p00_hi w0 p03_lo p03_hi p13_lo p13_hi
      p04_lo p04_hi s6_lo s6_hi p23_lo p23_hi : BitVec 64) :
    (ptsToUninit base 40 ∗
      ptsToU64 (base + 40#64) .full st28 ∗
      ptsTo (base + 48#64) .full (Arm64.leBytes64 p21_lo ++ Arm64.leBytes64 p21_hi) ∗
      ptsToU64 (base + 64#64) .full p00_hi ∗
      ptsToU64 (base + 72#64) .full w0 ∗
      ptsToU64 (base + 80#64) .full p03_lo ∗
      ptsToU64 (base + 88#64) .full p03_hi ∗
      ptsTo (base + 96#64) .full (Arm64.leBytes64 p13_lo ++ Arm64.leBytes64 p13_hi) ∗
      ptsToU64 (base + 112#64) .full p04_lo ∗
      ptsToU64 (base + 120#64) .full p04_hi ∗
      ptsTo (base + 128#64) .full (Arm64.leBytes64 s6_lo ++ Arm64.leBytes64 s6_hi) ∗
      ptsToU64 (base + 144#64) .full p23_lo ∗
      ptsToU64 (base + 152#64) .full p23_hi) ⊢ |==> ptsToUninit base 0xa0 := by
  have h1 := bupd_uninit_join (Carbon.bupd_intro (ptsToUninit base 40)) (ptsToU64_bupd_uninit _ st28)
  have h2 := bupd_uninit_join h1 (ptsToPair64_bupd_uninit _ p21_lo p21_hi)
  have h3 := bupd_uninit_join h2 (ptsToU64_bupd_uninit _ p00_hi)
  have h4 := bupd_uninit_join h3 (ptsToU64_bupd_uninit _ w0)
  have h5 := bupd_uninit_join h4 (ptsToU64_bupd_uninit _ p03_lo)
  have h6 := bupd_uninit_join h5 (ptsToU64_bupd_uninit _ p03_hi)
  have h7 := bupd_uninit_join h6 (ptsToPair64_bupd_uninit _ p13_lo p13_hi)
  have h8 := bupd_uninit_join h7 (ptsToU64_bupd_uninit _ p04_lo)
  have h9 := bupd_uninit_join h8 (ptsToU64_bupd_uninit _ p04_hi)
  have h10 := bupd_uninit_join h9 (ptsToPair64_bupd_uninit _ s6_lo s6_hi)
  have h11 := bupd_uninit_join h10 (ptsToU64_bupd_uninit _ p23_lo)
  have h12 := bupd_uninit_join h11 (ptsToU64_bupd_uninit _ p23_hi)
  exact Entails.trans (by sep_cancel) h12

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

set_option maxHeartbeats 400000 in
/-- Discharges `Scalar52MulHalf1Spec` (`+0x0000 → +0x0494`). -/
theorem scalar52_mul_half1_ok : Scalar52MulHalf1Spec := by
  constructor
  intro onExit pl hpl outPtr aPtr bPtr dqA dqB a b rb0 R post hsp hx0 hx1 hx2 ha hb hprod hcont
  have hven : pl.veneerAt scalar52MulAtom.id 0x0490 = none := hpl.ven_mul_490
  have hbb : AbiCallOk onExit
      (pl.callTarget scalar52MulAtom.id 0x0490
        (.sym "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" false))
      (CodeAtomLoaded subtleBlackBoxAtom pl)
      subtleBlackBoxU8Spec := by
    have hsym' : pl.symAddr "_RINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalek" =
        pl.atomAddr subtleBlackBoxAtom.id := hpl.sym_black_box
    simpa [LinkPlacement.callTarget, hven, LinkPlacement.targetBase, hsym'] using
      subtle_black_box_u8_atom_ok onExit pl
  rcases rb0 with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx0 hx1 hx2 hsp; subst x0 x1 x2
  dsimp only [Scalar52MulLoadedCtx]
  rw [ptsTo_scalar52Bytes_eq aPtr, ptsTo_scalar52Bytes_eq bPtr]; dsimp only [scalar52PtsTo]
  sym_stack_alloc 272
  stack_frame split (sp - 272#64) [40, 8, 16, 8, 8, 16, 16, 16, 16, 16, 8, 8, 16, 16, 16, 16, 16, 16]
  sym_block to 0x03c
  generalize hrb_p : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rb_p
  refine apply_chunk (mul_h1_chunk1_reaches onExit pl rb_p sp a b ha hb hsp hsp_bound
    (by rw [← hrb_p]) (by rw [← hrb_p]) (by rw [← hrb_p]) (by rw [← hrb_p]) (by rw [← hrb_p])
    (by rw [← hrb_p]) (by rw [← hrb_p]) (by rw [← hrb_p]) (by rw [← hrb_p]) (by rw [← hrb_p])
    (by rw [← hrb_p]) (by rw [← hrb_p]))
    (by sep_cancel; exact Entails.rfl) ?_
  have hrb_p_simd : rb_p.simd = simd := by rw [← hrb_p]
  clear hrb_p
  sym_open_inv as ⟨rb1, st28, p00_hi, p03_lo, p03_hi, p13_lo, p13_hi, p04_lo, p04_hi, st80, st88,
    h1_sp, h1_29, h1_simd, h1_2, h1_6, h1_11, h1_12, h1_13, h1_14, h1_16, h1_17, h1_20, h1_21,
    h1_24, h1_25, hp00, hp03, hp13, hp04, hp23, eq1, eq3⟩
  refine apply_chunk (mul_h1_chunk2_reaches onExit pl rb1 sp a b ha hb hsp hsp_bound
    h1_sp h1_29 rfl h1_2 h1_6 rfl rfl h1_11 h1_12 h1_13 h1_14 h1_16 h1_17 h1_20 h1_21 rfl
    h1_24 h1_25 rfl rfl hp00 eq1)
    (by sep_cancel; exact Entails.rfl) ?_
  sym_open_inv as ⟨rb2, q0, p21_lo, p21_hi, w0, s6_lo, s6_hi,
    h2_sp, h2_29, h2_simd, h2_2, h2_6, h2_7, h2_9, h2_10, h2_11, h2_12, h2_13, h2_14,
    h2_16, h2_17, h2_20, h2_21, h2_22, h2_23, h2_25, h2_27,
    hq0_lt, he0, hm_n0_L2, eq9, eq5, eq6, hp21⟩
  refine apply_chunk (mul_h1_chunk3_reaches onExit pl rb2 sp a b ha hb hsp hsp_bound
    h2_sp h2_29 h2_2 rfl rfl rfl h2_9 h2_11 h2_12 h2_13 h2_14 rfl h2_16 rfl h2_20 h2_22
    h2_23 h2_25 h2_27 h2_7 hq0_lt hm_n0_L2 eq9 eq3 hp21 hp03)
    (by sep_cancel; exact Entails.rfl) ?_
  sym_open_inv as ⟨rb3, q1, q2,
    h3_sp, h3_29, h3_simd, h3_0, h3_2, h3_3, h3_4, h3_6, h3_7, h3_10, h3_11, h3_12, h3_13,
    h3_14, h3_16, h3_17, h3_21, h3_22, h3_23, h3_25, h3_28,
    hq1_lt, hq2_lt, he1, he2, eq20, hp40⟩
  have h3_6' : rb3.x6 = b.l4 := by rw [h3_6, h2_6]
  have h3_10' : rb3.x10 = 0x2631a5cf5d3ed#64 := by rw [h3_10, h2_10]
  have h3_17' : rb3.x17 = b.l1 := by rw [h3_17, h2_17]
  have hp22 : pair128 rb3.x21 rb3.x13 = a.l2.toNat * b.l2.toNat := by
    rw [h3_21, h2_21, h3_13]; exact pair128_mul_umulh a.l2 b.l2
  refine apply_chunk (mul_h1_chunk4_reaches onExit pl rb3 sp a b ha hb hsp hsp_bound
    h3_sp h3_29 h3_2 h3_4 h3_6' rfl h3_10' h3_11 h3_12 rfl h3_14 rfl rfl h3_17' rfl rfl rfl
    h3_22 h3_23 h3_25 h3_28 h3_16 hq2_lt eq20 hp22 hp40 hp13 hp04 hp23)
    (by sep_cancel; exact Entails.rfl) ?_
  sym_open_inv as ⟨rb4, q3, q4,
    h4_sp, h4_29, h4_simd, h4_0, h4_2, h4_3, h4_6, h4_7, h4_14, h4_16, h4_22, h4_25, h4_26, h4_28,
    hq3_lt, hq4_lt, he3, he4, hc4, eq31, hp14, hp41, hm_n3_L2⟩
  have eq5' : pair128 rb4.x0 rb4.x3 =
      a.l2.toNat * b.l4.toNat + a.l3.toNat * b.l3.toNat + a.l4.toNat * b.l2.toNat := by
    rw [h4_0, h3_0, h4_3, h3_3]; exact eq5
  refine apply_chunk (mul_h1_chunk5_reaches onExit pl rb4 sp a b ha hb
    h4_sp h4_29 rfl rfl rfl rfl (h4_7.trans h3_7) rfl rfl rfl rfl rfl h4_14 rfl h4_16 rfl rfl rfl
    h4_25 h4_26 h4_28 hq4_lt hc4 eq31 hp14 hp41 hm_n3_L2 eq5')
    (by sep_cancel; exact Entails.rfl) ?_
  sym_open_inv as ⟨rb5, q5, q6,
    h5_sp, h5_29, h5_simd, h5_2, h5_6, h5_11, h5_12, h5_13, h5_15, h5_16, h5_22, h5_25, h5_28,
    hu0_lt, hu1_lt, hq6_lt, hc6, he5, he6⟩
  have h5_2' : rb5.x2 = a.l4 := by rw [h5_2, h4_2]
  have h5_6' : rb5.x6 = b.l4 := by rw [h5_6, h4_6]
  have h5_22' : rb5.x22 = 0x2631a5cf5d3ed#64 := by rw [h5_22, h4_22]
  refine apply_chunk (mul_h1_chunk6_reaches onExit pl rb5 sp a b ha hb hprod
    h5_sp h5_29 h5_2' h5_6' rfl rfl rfl h5_11 h5_12 h5_13 rfl h5_15 h5_16 h5_22' h5_25 h5_28
    hu0_lt hu1_lt hq6_lt hc6 eq6 he0 he1 he2 he3 he4 he5 he6)
    (by sep_cancel; exact Entails.rfl) ?_
  sym_open_inv as ⟨rb6, u, d,
    h6_sp, h6_29, h6_simd, h6_0, h6_19, h6_20, h6_21, h6_22, h6_23, h6_24, h6_25, h6_28,
    hu0, hu1, hu2, hu3, hu4, hU, hmod, hd0, hd1, hd2, hd3, hd4⟩
  rcases rb6 with ⟨bx0, bx1, bx2, bx3, bx4, bx5, bx6, bx7, bx8, bx9, bx10, bx11, bx12, bx13,
    bx14, bx15, bx16, bx17, bx18, bx19, bx20, bx21, bx22, bx23, bx24, bx25, bx26, bx27,
    bx28, bx29, bx30, bsp, bpstate, bfpsr, bsimd⟩
  dsimp only at h6_sp h6_29 h6_simd h6_0 h6_19 h6_20 h6_21 h6_22 h6_23 h6_24 h6_25 h6_28
  have hsimd_eq : bsimd = simd := by
    rw [h6_simd, h5_simd, h4_simd, h3_simd, h2_simd, h1_simd, hrb_p_simd]
  subst bsp bx29 bx0 bx19 bx20 bx21 bx22 bx23 bx24 bx25 bx28 bsimd
  rw [hsimd_eq] at *
  sym_call hbb
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ :=
    calleeSaved_simd_eq (by assumption)
  sym_open_inv as ⟨hx0_bb⟩
  rw [hx0_bb, ushr63_trunc8_zext64]
  generalize hrbM : (MachineRegs.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = rbM
  refine Carbon.Reaches.bupd_in_pre
    (A := ptsToUninit (sp - 272#64) 40 ∗
      ptsToU64 (sp - 272#64 + 40#64) .full st28 ∗
      ptsTo (sp - 272#64 + 48#64) .full (Arm64.leBytes64 p21_lo ++ Arm64.leBytes64 p21_hi) ∗
      ptsToU64 (sp - 272#64 + 64#64) .full p00_hi ∗
      ptsToU64 (sp - 272#64 + 72#64) .full w0 ∗
      ptsToU64 (sp - 272#64 + 80#64) .full p03_lo ∗
      ptsToU64 (sp - 272#64 + 88#64) .full p03_hi ∗
      ptsTo (sp - 272#64 + 96#64) .full (Arm64.leBytes64 p13_lo ++ Arm64.leBytes64 p13_hi) ∗
      ptsToU64 (sp - 272#64 + 112#64) .full p04_lo ∗
      ptsToU64 (sp - 272#64 + 120#64) .full p04_hi ∗
      ptsTo (sp - 272#64 + 128#64) .full (Arm64.leBytes64 s6_lo ++ Arm64.leBytes64 s6_hi) ∗
      ptsToU64 (sp - 272#64 + 144#64) .full rb1.x8 ∗
      ptsToU64 (sp - 272#64 + 152#64) .full rb1.x9)
    (B := ptsToUninit (sp - 272#64) 0xa0)
    (by sep_cancel; exact Entails.rfl)
    (scratch_to_uninit (sp - 272#64) st28 p21_lo p21_hi p00_hi w0 p03_lo p03_hi p13_lo p13_hi
      p04_lo p04_hi s6_lo s6_hi rb1.x8 rb1.x9) ?_
  have hmid : Scalar52MulMidState a b
      { x0 := outPtr, x1 := aPtr, x2 := bPtr, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
        x8 := x8, x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14, x15 := x15,
        x16 := x16, x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21, x22 := x22,
        x23 := x23, x24 := x24, x25 := x25, x26 := x26, x27 := x27, x28 := x28, x29 := x29,
        x30 := x30, sp := sp, pstate := pstate, fpsr := fpsr, simd := simd } rbM outPtr := by
    refine
      { sp_eq := by rw [← hrbM]
        fp_eq := by rw [← hrbM]; exact sub272_add sp 176#64 0x60#64
        x22_eq := by rw [← hrbM]
        x25_eq := by rw [← hrbM]
        x28_eq := by rw [← hrbM]
        d8_eq := by rw [← hrbM]; exact hd8
        d9_eq := by rw [← hrbM]; exact hd9
        d10_eq := by rw [← hrbM]; exact hd10
        d11_eq := by rw [← hrbM]; exact hd11
        d12_eq := by rw [← hrbM]; exact hd12
        d13_eq := by rw [← hrbM]; exact hd13
        d14_eq := by rw [← hrbM]; exact hd14
        d15_eq := by rw [← hrbM]; exact hd15
        mid_cond_sub := ⟨u, d, hu0, hu1, hu2, hu3, hu4, hU, hmod, hd0, hd1, hd2, hd3, hd4,
          by rw [← hrbM], by rw [← hrbM], by rw [← hrbM], by rw [← hrbM], by rw [← hrbM],
          by rw [← hrbM]⟩ }
  refine Reaches.mono_pre ?_ (hcont rbM hmid)
  dsimp only [Scalar52MulLoadedCtx, scalar52MulMidMem]
  rw [ptsTo_scalar52Bytes_eq aPtr, ptsTo_scalar52Bytes_eq bPtr]; dsimp only [scalar52PtsTo]
  rw [ptsTo_pair64_split_off (sp - 272#64) 176#64 184#64,
      ptsTo_pair64_split_off (sp - 272#64) 192#64 200#64,
      ptsTo_pair64_split_off (sp - 272#64) 208#64 216#64,
      ptsTo_pair64_split_off (sp - 272#64) 224#64 232#64,
      ptsTo_pair64_split_off (sp - 272#64) 240#64 248#64,
      ptsTo_pair64_split_off (sp - 272#64) 256#64 264#64,
      sub272_add sp 160#64 0x70#64, sub272_add sp 168#64 0x68#64,
      sub272_add sp 176#64 0x60#64, sub272_add sp 184#64 0x58#64,
      sub272_add sp 192#64 0x50#64, sub272_add sp 200#64 0x48#64,
      sub272_add sp 208#64 0x40#64, sub272_add sp 216#64 0x38#64,
      sub272_add sp 224#64 0x30#64, sub272_add sp 232#64 0x28#64,
      sub272_add sp 240#64 0x20#64, sub272_add sp 248#64 0x18#64,
      sub272_add sp 256#64 0x10#64, sub272_add sp 264#64 0x08#64]
  sep_cancel

end LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulHalf1
