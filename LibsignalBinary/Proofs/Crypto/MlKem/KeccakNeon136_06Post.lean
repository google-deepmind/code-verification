/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad2 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Post
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_06Loop
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute136_06L2
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute136_06U2
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase

/-!
# Final-Block XOR, `Keccak-f[1600]`, & `SHA3-256` Squeeze (`KeccakNeon136_06Post`)

Proves the `+0x04bc .. +0x0908` post-padding phase (`keccak2_136_06_post_pad`) of
`keccak2_136_06Atom` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_06Post

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Reaches MachineRegs
  regsOwn ptsTo ptsToUninit ptsToUninit_merge_step
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj88_Kh6_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState unpackLane64 keccakExtractRate keccakF1600 keccakAbsorb sha3_256List
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccak2_136_06Atom keccakRcAtom
  keccakXorBlock dualLane packDualState
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  keccakLastBlock keccakLastBlock_length
  keccakAbsorbPrefix keccakAbsorb_eq_final sha3_256List_eq_extract4
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  dualLane_keccakXorBlock_ge
  xor_zip1_lo_dualLane xor_zip2_lo_dualLane xor_zip1_hi_dualLane xor_zip2_hi_dualLane
  xor_ld1_slice8_dualLane squeeze32_s0_eq squeeze32_s1_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad2 (
  padPreLast blk136_slots pad1_split136 pad1_merge_last8
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Post (
  truncate8_orr64_0x80 readSlice_readSlice_zero readSlice_keccakLastBlock_length
  ptsTo16_merge32 ptsTo32_split16 ptsTo_to_uninit_len len_leBytes128_pair
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_06Loop (
  dualEvenSlots ptsTo_packDualState_eq_dualEvenSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute136_06L2 (
  permute136_06_L2Simd permute136_06_L2Regs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute136_06U2 (
  permute136_06_L2UninitStack permute136_06_L2_full_uninit
)

/-! ## 1. `80`-Byte Tail Re-Grouping, `SHA3-256` Squeeze Bridge, & `ptsToUninit` Merges -/

theorem ptsTo80_even_to_odd (base : BitVec 64) (a b c d e : BitVec 128) :
    (ptsTo base .full (leBytes128 a ++ leBytes128 b) ∗
      ptsTo (base + 0x20#64) .full (leBytes128 c ++ leBytes128 d) ∗
      ptsTo (base + 0x40#64) .full (leBytes128 e)) =
    (ptsTo base .full (leBytes128 a) ∗
      ptsTo (base + 0x10#64) .full (leBytes128 b ++ leBytes128 c) ∗
      ptsTo (base + 0x30#64) .full (leBytes128 d ++ leBytes128 e)) := by
  rw [ptsTo32_split16 base a b, ptsTo32_split16 (base + 0x20#64) c d]
  rw [ptsTo32_split16 (base + 0x10#64) b c, ptsTo32_split16 (base + 0x30#64) d e]
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd, Carbon.sepConj_assoc]

/-- Exact pre-Loop-2 stack layout read by `+0x04bc .. +0x05e0` of `keccak2_136_06Atom`. -/
def dualMixedSlots06 (base : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo base .full (leBytes128 (dualLane s0 s1 0) ++ leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (base + 0x20#64) .full (leBytes128 (dualLane s0 s1 2) ++ leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (base + 0x40#64) .full (leBytes128 (dualLane s0 s1 4) ++ leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (base + 0x60#64) .full (leBytes128 (dualLane s0 s1 6) ++ leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (base + 0x80#64) .full (leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (base + 0xa0#64) .full (leBytes128 (dualLane s0 s1 10) ++ leBytes128 (dualLane s0 s1 11)) ∗
  ptsTo (base + 0xc0#64) .full (leBytes128 (dualLane s0 s1 12) ++ leBytes128 (dualLane s0 s1 13)) ∗
  ptsTo (base + 0xe0#64) .full (leBytes128 (dualLane s0 s1 14) ++ leBytes128 (dualLane s0 s1 15)) ∗
  ptsTo (base + 0x100#64) .full (leBytes128 (dualLane s0 s1 16) ++ leBytes128 (dualLane s0 s1 17)) ∗
  ptsTo (base + 0x120#64) .full (leBytes128 (dualLane s0 s1 18) ++ leBytes128 (dualLane s0 s1 19)) ∗
  ptsTo (base + 0x140#64) .full (leBytes128 (dualLane s0 s1 20)) ∗
  ptsTo (base + 0x150#64) .full (leBytes128 (dualLane s0 s1 21) ++ leBytes128 (dualLane s0 s1 22)) ∗
  ptsTo (base + 0x170#64) .full (leBytes128 (dualLane s0 s1 23) ++ leBytes128 (dualLane s0 s1 24))

theorem ptsTo_packDualState_eq_dualMixedSlots06 (base : BitVec 64) (s0 s1 : KeccakState) :
    ptsTo base .full (packDualState s0 s1) = dualMixedSlots06 base s0 s1 := by
  rw [ptsTo_packDualState_eq_dualEvenSlots]
  unfold dualEvenSlots dualMixedSlots06
  have h80 := ptsTo80_even_to_odd (base + 0x140#64)
    (dualLane s0 s1 20) (dualLane s0 s1 21) (dualLane s0 s1 22) (dualLane s0 s1 23) (dualLane s0 s1 24)
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd] at h80
  rw [h80]

theorem uninit_merge_136 (base : BitVec 64) :
    (ptsToUninit base 32 ∗
      ptsToUninit (base + 0x20#64) 32 ∗
      ptsToUninit (base + 0x40#64) 32 ∗
      ptsToUninit (base + 0x60#64) 32 ∗
      ptsToUninit (base + 0x80#64) 8) =
    ptsToUninit base 136 := by
  rw [← Carbon.sepConj_assoc, ptsToUninit_merge_step (m := 32) (n := 32) (by decide),
    ← Carbon.sepConj_assoc, ptsToUninit_merge_step (m := 64) (n := 32) (by decide),
    ← Carbon.sepConj_assoc, ptsToUninit_merge_step (m := 96) (n := 32) (by decide),
    ptsToUninit_merge_step (m := 128) (n := 8) (by decide)]

private theorem uninit_merge_state400_06 (sp0 : BitVec 64) :
    (ptsToUninit (sp0 + 0xb0#64) 32 ∗
      ptsToUninit (sp0 + 0xd0#64) 32 ∗
      ptsToUninit (sp0 + 0xf0#64) 32 ∗
      ptsToUninit (sp0 + 0x110#64) 16 ∗
      ptsToUninit (sp0 + 0x120#64) 16 ∗
      ptsToUninit (sp0 + 0x130#64) 32 ∗
      ptsToUninit (sp0 + 0x150#64) 32 ∗
      ptsToUninit (sp0 + 0x170#64) 32 ∗
      ptsToUninit (sp0 + 0x190#64) 32 ∗
      ptsToUninit (sp0 + 0x1b0#64) 32 ∗
      ptsToUninit (sp0 + 0x1d0#64) 32 ∗
      ptsToUninit (sp0 + 0x1f0#64) 16 ∗
      ptsToUninit (sp0 + 0x200#64) 32 ∗
      ptsToUninit (sp0 + 0x220#64) 32) =
    ptsToUninit (sp0 + 0xb0#64) 400 := by
  have hsub : ∀ (off m n : Nat), off + m + n ≤ 576 →
      (ptsToUninit (sp0 + BitVec.ofNat 64 off) m ∗
        ptsToUninit (sp0 + BitVec.ofNat 64 (off + m)) n) =
      ptsToUninit (sp0 + BitVec.ofNat 64 off) (m + n) := by
    intro off m n h
    rw [← Carbon.bv64_add_ofNat_add sp0 off m]
    exact ptsToUninit_merge_step (by omega)
  rw [← Carbon.sepConj_assoc, hsub 176 32 32 (by decide),
    ← Carbon.sepConj_assoc, hsub 176 64 32 (by decide),
    ← Carbon.sepConj_assoc, hsub 176 96 16 (by decide),
    ← Carbon.sepConj_assoc, hsub 176 112 16 (by decide),
    ← Carbon.sepConj_assoc, hsub 176 128 32 (by decide),
    ← Carbon.sepConj_assoc, hsub 176 160 32 (by decide),
    ← Carbon.sepConj_assoc, hsub 176 192 32 (by decide),
    ← Carbon.sepConj_assoc, hsub 176 224 32 (by decide),
    ← Carbon.sepConj_assoc, hsub 176 256 32 (by decide),
    ← Carbon.sepConj_assoc, hsub 176 288 32 (by decide),
    ← Carbon.sepConj_assoc, hsub 176 320 16 (by decide),
    ← Carbon.sepConj_assoc, hsub 176 336 32 (by decide),
    hsub 176 368 32 (by decide)]

private theorem uninit_merge_epilogue_06 (sp0 : BitVec 64) :
    (ptsToUninit sp0 96 ∗
      ptsToUninit (sp0 + 0x60#64) 16 ∗
      ptsToUninit (sp0 + 0x70#64) 16 ∗
      ptsToUninit (sp0 + 0x80#64) 32 ∗
      ptsToUninit (sp0 + 0xa0#64) 16 ∗
      ptsToUninit (sp0 + 0xb0#64) 32 ∗
      ptsToUninit (sp0 + 0xd0#64) 32 ∗
      ptsToUninit (sp0 + 0xf0#64) 32 ∗
      ptsToUninit (sp0 + 0x110#64) 16 ∗
      ptsToUninit (sp0 + 0x120#64) 208 ∗
      ptsToUninit (sp0 + 0x1f0#64) 32 ∗
      ptsToUninit (sp0 + 0x210#64) 32 ∗
      ptsToUninit (sp0 + 0x230#64) 16) =
    (ptsToUninit sp0 128 ∗
      ptsToUninit (sp0 + 0x80#64) 48 ∗
      ptsToUninit (sp0 + 0xb0#64) 400) := by
  have hm : ∀ (a : BitVec 64) (m n : Nat), m + n ≤ 576 →
      (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) = ptsToUninit a (m + n) :=
    fun a m n h => ptsToUninit_merge_step (by omega)
  rw [← Carbon.sepConj_assoc, hm sp0 96 16 (by decide),
    ← Carbon.sepConj_assoc, hm sp0 112 16 (by decide)]
  apply congrArg (ptsToUninit sp0 128 ∗ ·)
  have hm80 :
      (ptsToUninit (sp0 + 0x80#64) 32 ∗ ptsToUninit (sp0 + 0xa0#64) 16) =
        ptsToUninit (sp0 + 0x80#64) 48 := by
    have h := ptsToUninit_merge_step (base := sp0 + 0x80#64) (m := 32) (n := 16) (by decide)
    rw [show (sp0 + 0x80#64) + 32#64 = sp0 + 0xa0#64 by rw [BitVec.add_assoc]; rfl] at h
    exact h
  rw [← Carbon.sepConj_assoc, hm80]
  apply congrArg (ptsToUninit (sp0 + 0x80#64) 48 ∗ ·)
  have hsub : ∀ (off m n : Nat), off + m + n ≤ 576 →
      (ptsToUninit (sp0 + BitVec.ofNat 64 off) m ∗
        ptsToUninit (sp0 + BitVec.ofNat 64 (off + m)) n) =
      ptsToUninit (sp0 + BitVec.ofNat 64 off) (m + n) := by
    intro off m n h
    rw [← Carbon.bv64_add_ofNat_add sp0 off m]
    exact ptsToUninit_merge_step (by omega)
  rw [← Carbon.sepConj_assoc, hsub 176 32 32 (by decide),
    ← Carbon.sepConj_assoc, hsub 176 64 32 (by decide),
    ← Carbon.sepConj_assoc, hsub 176 96 16 (by decide),
    ← Carbon.sepConj_assoc, hsub 176 112 208 (by decide),
    ← Carbon.sepConj_assoc, hsub 176 320 32 (by decide),
    ← Carbon.sepConj_assoc, hsub 176 352 32 (by decide),
    hsub 176 384 16 (by decide)]

private theorem extractRate17_take32_eq_extract4 (s : KeccakState) :
    (keccakExtractRate 17 s).take 32 =
      ((List.range 4).map fun idx => unpackLane64 (s.getD idx 0#64)).flatten := by
  unfold keccakExtractRate
  rw [show List.range 17 = 0 :: 1 :: 2 :: 3 :: (List.range 13).map (4 + ·) from rfl,
    show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map, List.flatten_cons, List.flatten_nil, List.append_nil]
  set pfx := unpackLane64 (s.getD 0 0#64) ++ (unpackLane64 (s.getD 1 0#64) ++
    (unpackLane64 (s.getD 2 0#64) ++ unpackLane64 (s.getD 3 0#64)))
  have hpfx : pfx.length = 32 := by simp [pfx, unpackLane64]
  have hrhs : (unpackLane64 (s.getD 0 0#64) ++ (unpackLane64 (s.getD 1 0#64) ++
      (unpackLane64 (s.getD 2 0#64) ++ (unpackLane64 (s.getD 3 0#64) ++
      ((List.range 13).map (4 + ·) |>.map fun idx => unpackLane64 (s.getD idx 0#64)).flatten)))) =
      pfx ++ ((List.range 13).map (4 + ·) |>.map fun idx => unpackLane64 (s.getD idx 0#64)).flatten := by
    simp [pfx, List.append_assoc]
  rw [hrhs, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem squeeze32_s0_sha3_256 (s1 : KeccakState) (msg0 : List (BitVec 8)) :
    leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3
        (dualLane (keccakAbsorb 17 0x06#8 msg0) s1 0) (dualLane (keccakAbsorb 17 0x06#8 msg0) s1 1)) ++
      leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 0
        (dualLane (keccakAbsorb 17 0x06#8 msg0) s1 2) (dualLane (keccakAbsorb 17 0x06#8 msg0) s1 3) 0#128 0#128) =
    sha3_256List msg0 := by
  rw [squeeze32_s0_eq, extractRate17_take32_eq_extract4, ← sha3_256List_eq_extract4]

private theorem squeeze32_s1_sha3_256 (s0 : KeccakState) (msg1 : List (BitVec 8)) :
    leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3
        (dualLane s0 (keccakAbsorb 17 0x06#8 msg1) 0) (dualLane s0 (keccakAbsorb 17 0x06#8 msg1) 1)) ++
      leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 1
        (dualLane s0 (keccakAbsorb 17 0x06#8 msg1) 2) (dualLane s0 (keccakAbsorb 17 0x06#8 msg1) 3) 0#128 0#128) =
    sha3_256List msg1 := by
  rw [squeeze32_s1_eq, extractRate17_take32_eq_extract4, ← sha3_256List_eq_extract4]

/-! ## 2. `SHA3-256` Epilogue Squeeze (`+0x08d0 .. +0x0908`) & Loop 2 Tail (`+0x05e4 .. +0x0908`) -/

set_option maxHeartbeats 400000 in
private theorem keccak2_136_06_epilogue {pl : LinkPlacement}
    (onExit : ProcessOutcome → Prop) (sp0 out0 out1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) (r_cur : MachineRegs) (x10' : BitVec 64) (pst' : Arm64.PState)
    (d0' d1' d2' d5' d10' d11' d13' d14' d16' d19' d24' d30' : BitVec 128)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0_align : sp0.toNat % 16 = 0)
    (hrsp : r_cur.sp = sp0)
    (hx9 : r_cur.x9 = sp0 + 0xd0#64)
    (hx20 : r_cur.x20 = out0)
    (hx19 : r_cur.x19 = out1)
    (hcont : ∀ r_ep : MachineRegs, r_ep.sp = sp0 →
      Reaches onExit (pl.atomAddr keccak2_136_06Atom.id + 0x908#64)
        (CodeAtomLoaded keccak2_136_06Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_ep ∗
          ptsTo out0 .full (sha3_256List msg0) ∗
          ptsTo out1 .full (sha3_256List msg1) ∗
          ptsToUninit sp0 128 ∗
          ptsToUninit (sp0 + 0x80#64) 48 ∗
          ptsToUninit (sp0 + 0xb0#64) 400 ∗
          ptsToUninit (sp0 + 0x240#64) 136 ∗
          ptsToUninit (sp0 + 0x2d0#64) 136 ∗ R)
        post) :
    Reaches onExit (pl.atomAddr keccak2_136_06Atom.id + 0x8d0#64)
      (CodeAtomLoaded keccak2_136_06Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn (permute136_06_L2Regs pl r_cur 24 x10' pst'
          (keccakAbsorb 17 0x06#8 msg0) (keccakAbsorb 17 0x06#8 msg1)
          d0' d1' d2' d5' d10' d11' d13' d14' d16' d19' d24' d30') ∗
        permute136_06_L2UninitStack sp0
          (keccakAbsorb 17 0x06#8 msg0) (keccakAbsorb 17 0x06#8 msg1) ∗
        ptsToUninit (sp0 + 0xb0#64) 400 ∗
        ptsToUninit (sp0 + 0x240#64) 136 ∗
        ptsToUninit (sp0 + 0x2d0#64) 136 ∗
        ptsToUninit out0 32 ∗
        ptsToUninit out1 32 ∗ R)
      post := by
  have _ := hsp0_align
  cases r_cur with
  | mk _ _ _ _ _ _ _ _ _ r_x9 _ _ _ _ _ _ _ _ _ r_x19 r_x20 _ _ _ _ _ _ _ _ _ _ r_sp _ _ _ =>
  dsimp only at hrsp hx9 hx20 hx19
  subst r_sp r_x9 r_x20 r_x19
  generalize hsf0 : keccakAbsorb 17 0x06#8 msg0 = sf0
  generalize hsf1 : keccakAbsorb 17 0x06#8 msg1 = sf1
  unfold permute136_06_L2Regs permute136_06_L2Simd permute136_06_L2UninitStack
  generalize hfl0 : dualLane sf0 sf1 0 = fl0
  generalize hfl1 : dualLane sf0 sf1 1 = fl1
  generalize hfl2 : dualLane sf0 sf1 2 = fl2
  generalize hfl3 : dualLane sf0 sf1 3 = fl3
  generalize hfl4 : dualLane sf0 sf1 4 = fl4
  generalize hfl5 : dualLane sf0 sf1 5 = fl5
  generalize hfl6 : dualLane sf0 sf1 6 = fl6
  generalize hfl7 : dualLane sf0 sf1 7 = fl7
  generalize hfl8 : dualLane sf0 sf1 8 = fl8
  generalize hfl9 : dualLane sf0 sf1 9 = fl9
  generalize hfl20 : dualLane sf0 sf1 20 = fl20
  generalize hfl21 : dualLane sf0 sf1 21 = fl21
  generalize hfl22 : dualLane sf0 sf1 22 = fl22
  generalize hfl23 : dualLane sf0 sf1 23 = fl23
  generalize hfl24 : dualLane sf0 sf1 24 = fl24
  sep_rw [ptsTo32_split16 (sp0 + 0x60#64) fl7 fl6]
  stack_frame split (sp0 + 0xb0#64) [32, 32, 32, 16, 208, 32, 32, 16]
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
  mlkem_chunk_steps (latch := false) to 0x908
  have hsq0 :
      leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 fl0 fl1) ++
        leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 0 fl2 fl3 0#128 0#128) =
      sha3_256List msg0 := by
    subst hfl0 hfl1 hfl2 hfl3 hsf0 hsf1
    exact squeeze32_s0_sha3_256 (keccakAbsorb 17 0x06#8 msg1) msg0
  have hsq1 :
      leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 fl0 fl1) ++
        leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 1 fl2 fl3 0#128 0#128) =
      sha3_256List msg1 := by
    subst hfl0 hfl1 hfl2 hfl3 hsf0 hsf1
    exact squeeze32_s1_sha3_256 (keccakAbsorb 17 0x06#8 msg0) msg1
  rw [hsq0, hsq1]
  sep_rw [
    ptsTo_to_uninit_len (sp0 + 0x60#64) (Carbon.length_leBytes128 fl7),
    ptsTo_to_uninit_len (sp0 + 0x70#64) (Carbon.length_leBytes128 fl6),
    ptsTo_to_uninit_len (sp0 + 0x80#64) (len_leBytes128_pair fl9 fl8),
    ptsTo_to_uninit_len (sp0 + 0xa0#64) (Carbon.length_leBytes128 fl4),
    ptsTo_to_uninit_len (sp0 + 0xb0#64) (len_leBytes128_pair fl0 fl1),
    ptsTo_to_uninit_len (sp0 + 0xd0#64) (len_leBytes128_pair fl2 fl3),
    ptsTo_to_uninit_len (sp0 + 0xf0#64) (len_leBytes128_pair fl4 fl5),
    ptsTo_to_uninit_len (sp0 + 0x110#64) (Carbon.length_leBytes128 fl6),
    ptsTo_to_uninit_len (sp0 + 0x1f0#64) (len_leBytes128_pair fl20 fl21),
    ptsTo_to_uninit_len (sp0 + 0x210#64) (len_leBytes128_pair fl22 fl23),
    ptsTo_to_uninit_len (sp0 + 0x230#64) (Carbon.length_leBytes128 fl24)]
  sep_rw [uninit_merge_epilogue_06 sp0]
  have hfront_ep : ∀ (r_ep : MachineRegs),
      (CodeAtomLoaded keccak2_136_06Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_ep ∗
        ptsTo out0 .full (sha3_256List msg0) ∗
        ptsTo out1 .full (sha3_256List msg1) ∗
        ptsToUninit sp0 128 ∗
        ptsToUninit (sp0 + 0x80#64) 48 ∗
        ptsToUninit (sp0 + 0xb0#64) 400 ∗
        ptsToUninit (sp0 + 0x240#64) 136 ∗
        ptsToUninit (sp0 + 0x2d0#64) 136) =
      (CodeAtomLoaded keccak2_136_06Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_ep ∗
        ptsTo out0 .full (sha3_256List msg0) ∗
        ptsTo out1 .full (sha3_256List msg1) ∗
        ptsToUninit sp0 128 ∗
        ptsToUninit (sp0 + 0x80#64) 48 ∗
        ptsToUninit (sp0 + 0xb0#64) 400 ∗
        ptsToUninit (sp0 + 0x240#64) 136 ∗
        ptsToUninit (sp0 + 0x2d0#64) 136) := fun _ => rfl
  sep_rw [hfront_ep]
  exact hcont _ rfl

set_option maxHeartbeats 400000 in
private theorem keccak2_136_06_l2_tail {pl : LinkPlacement}
    (onExit : ProcessOutcome → Prop) (sp0 out0 out1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) (r_cur : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0_align : sp0.toNat % 16 = 0)
    (hrsp : r_cur.sp = sp0)
    (hx8 : r_cur.x8 = 0#64)
    (hx25' : r_cur.x25 = pl.atomAddr keccakRcAtom.id)
    (hx9 : r_cur.x9 = sp0 + 0xd0#64)
    (hx20 : r_cur.x20 = out0)
    (hx19 : r_cur.x19 = out1)
    (hv31 : r_cur.simd.v31 = dualLane
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x06#8 msg0))
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x06#8 msg1)) 0)
    (hv6 : r_cur.simd.v6 = dualLane
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x06#8 msg0))
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x06#8 msg1)) 1)
    (hv18 : r_cur.simd.v18 = dualLane
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x06#8 msg0))
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x06#8 msg1)) 2)
    (hv17 : r_cur.simd.v17 = dualLane
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x06#8 msg0))
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x06#8 msg1)) 3)
    (hv28 : r_cur.simd.v28 = dualLane
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x06#8 msg0))
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x06#8 msg1)) 5)
    (hv26 : r_cur.simd.v26 = dualLane
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x06#8 msg0))
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x06#8 msg1)) 10)
    (hv23 : r_cur.simd.v23 = dualLane
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x06#8 msg0))
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x06#8 msg1)) 11)
    (hv22 : r_cur.simd.v22 = dualLane
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x06#8 msg0))
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x06#8 msg1)) 12)
    (hv20 : r_cur.simd.v20 = dualLane
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x06#8 msg0))
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x06#8 msg1)) 13)
    (hv15 : r_cur.simd.v15 = dualLane
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x06#8 msg0))
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x06#8 msg1)) 14)
    (hv9 : r_cur.simd.v9 = dualLane
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x06#8 msg0))
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x06#8 msg1)) 15)
    (hv29 : r_cur.simd.v29 = dualLane
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x06#8 msg0))
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x06#8 msg1)) 16)
    (hv25 : r_cur.simd.v25 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 17)
    (hv12 : r_cur.simd.v12 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 18)
    (hv7 : r_cur.simd.v7 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 19)
    (hv8 : r_cur.simd.v8 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 20)
    (hv27 : r_cur.simd.v27 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 21)
    (hv21 : r_cur.simd.v21 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 22)
    (hv3 : r_cur.simd.v3 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 23)
    (hv4 : r_cur.simd.v4 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 24)
    (hcont : ∀ r_ep : MachineRegs, r_ep.sp = sp0 →
      Reaches onExit (pl.atomAddr keccak2_136_06Atom.id + 0x908#64)
        (CodeAtomLoaded keccak2_136_06Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_ep ∗
          ptsTo out0 .full (sha3_256List msg0) ∗
          ptsTo out1 .full (sha3_256List msg1) ∗
          ptsToUninit sp0 128 ∗
          ptsToUninit (sp0 + 0x80#64) 48 ∗
          ptsToUninit (sp0 + 0xb0#64) 400 ∗
          ptsToUninit (sp0 + 0x240#64) 136 ∗
          ptsToUninit (sp0 + 0x2d0#64) 136 ∗ R)
        post) :
    Reaches onExit (pl.atomAddr keccak2_136_06Atom.id + 0x5e4#64)
      (CodeAtomLoaded keccak2_136_06Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_cur ∗
        permute136_06_L2UninitStack sp0
          (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x06#8 msg0))
          (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x06#8 msg1)) ∗
        ptsToUninit (sp0 + 0xb0#64) 400 ∗
        ptsToUninit (sp0 + 0x240#64) 136 ∗
        ptsToUninit (sp0 + 0x2d0#64) 136 ∗
        ptsToUninit out0 32 ∗
        ptsToUninit out1 32 ∗ R)
      post := by
  set s0 := keccakAbsorbPrefix 17 msg0 (msg0.length / 136)
  set s1 := keccakAbsorbPrefix 17 msg1 (msg1.length / 136)
  set blk0 := keccakLastBlock 136 0x06#8 msg0
  set blk1 := keccakLastBlock 136 0x06#8 msg1
  set sx0 := keccakXorBlock 17 s0 blk0
  set sx1 := keccakXorBlock 17 s1 blk1
  have hr : r_cur = permute136_06_L2Regs pl r_cur 0 r_cur.x10 r_cur.pstate sx0 sx1
      r_cur.simd.v0 r_cur.simd.v1 r_cur.simd.v2 r_cur.simd.v5 r_cur.simd.v10 r_cur.simd.v11
      r_cur.simd.v13 r_cur.simd.v14 r_cur.simd.v16 r_cur.simd.v19 r_cur.simd.v24 r_cur.simd.v30 := by
    cases r_cur with | mk _ _ _ _ _ _ _ _ r_x8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r_x25 _ _ _ _ _ r_sp _ _ r_simd =>
    cases r_simd
    dsimp only [permute136_06_L2Regs, permute136_06_L2Simd, sx0, sx1] at *
    subst hx8 hx25' hrsp hv31 hv6 hv18 hv17 hv28 hv26 hv23 hv22 hv20 hv15 hv9 hv29 hv25 hv12 hv7 hv8 hv27 hv21 hv3 hv4
    simp only [Nat.mul_zero,
      ← dualLane_keccakXorBlock_ge (rateLanes := 17) s0 s1 blk0 blk1 (idx := 17) (by decide) (by decide),
      ← dualLane_keccakXorBlock_ge (rateLanes := 17) s0 s1 blk0 blk1 (idx := 18) (by decide) (by decide),
      ← dualLane_keccakXorBlock_ge (rateLanes := 17) s0 s1 blk0 blk1 (idx := 19) (by decide) (by decide),
      ← dualLane_keccakXorBlock_ge (rateLanes := 17) s0 s1 blk0 blk1 (idx := 20) (by decide) (by decide),
      ← dualLane_keccakXorBlock_ge (rateLanes := 17) s0 s1 blk0 blk1 (idx := 21) (by decide) (by decide),
      ← dualLane_keccakXorBlock_ge (rateLanes := 17) s0 s1 blk0 blk1 (idx := 22) (by decide) (by decide),
      ← dualLane_keccakXorBlock_ge (rateLanes := 17) s0 s1 blk0 blk1 (idx := 23) (by decide) (by decide),
      ← dualLane_keccakXorBlock_ge (rateLanes := 17) s0 s1 blk0 blk1 (idx := 24) (by decide) (by decide)]
  rw [← hrsp]
  conv => arg 3; arg 2; arg 2; arg 1; rw [hr]
  refine permute136_06_L2_full_uninit r_cur r_cur.x10 r_cur.pstate sx0 sx1
    r_cur.simd.v0 r_cur.simd.v1 r_cur.simd.v2 r_cur.simd.v5 r_cur.simd.v10 r_cur.simd.v11
    r_cur.simd.v13 r_cur.simd.v14 r_cur.simd.v16 r_cur.simd.v19 r_cur.simd.v24 r_cur.simd.v30
    _ (hrsp ▸ hsp0_align) ?_
  intro x10' pst' d0' d1' d2' d5' d10' d11' d13' d14' d16' d19' d24' d30'
  rw [hrsp]
  have habs0 : keccakF1600 sx0 = keccakAbsorb 17 0x06#8 msg0 :=
    (keccakAbsorb_eq_final (by decide : 0 < 17) 0x06#8 msg0).symm
  have habs1 : keccakF1600 sx1 = keccakAbsorb 17 0x06#8 msg1 :=
    (keccakAbsorb_eq_final (by decide : 0 < 17) 0x06#8 msg1).symm
  rw [habs0, habs1]
  exact keccak2_136_06_epilogue onExit sp0 out0 out1 msg0 msg1 r_cur x10' pst'
    d0' d1' d2' d5' d10' d11' d13' d14' d16' d19' d24' d30' R post
    hsp0_align hrsp hx9 hx20 hx19 hcont

/-! ## 3. Post-Padding XOR (`+0x04bc .. +0x05e4`) & Combined `keccak2_136_06_post_pad` -/

private def segXor06 : Carbon.ObjLink.CodeAtom :=
  subAtom 100 (slice_atom_bytes%
    rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj88_Kh6_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom
    0x04bc 0x0128)

set_option maxRecDepth 16384 in
private theorem keccak2_136_06_bytes_len : keccak2_136_06Atom.bytes.length = 2380 := rfl

set_option maxRecDepth 16384 in
private theorem subslice_xor06 (pl : LinkPlacement) :
    CodeAtomLoaded keccak2_136_06Atom pl ⊢
      CodeAtomLoaded segXor06 (shiftPl pl (pl.atomAddr keccak2_136_06Atom.id + 0x04bc#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x04bc) (len := 0x0128) rfl
    (hbnd := by rw [keccak2_136_06_bytes_len]; decide)

private theorem enter_xor06 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {Rest : SepProp} {post : BitVec 64 → SepProp}
    (hstep : Reaches onExit
      ((shiftPl pl (pl.atomAddr keccak2_136_06Atom.id + 0x04bc#64)).atomAddr segXor06.id + 0#64)
      (CodeAtomLoaded segXor06 (shiftPl pl (pl.atomAddr keccak2_136_06Atom.id + 0x04bc#64)) ∗
        CodeAtomLoaded keccak2_136_06Atom pl ∗ Rest)
      post) :
    Reaches onExit (pl.atomAddr keccak2_136_06Atom.id + 0x4bc#64)
      (CodeAtomLoaded keccak2_136_06Atom pl ∗ Rest) post := by
  have hdup : CodeAtomLoaded keccak2_136_06Atom pl ⊢
      CodeAtomLoaded segXor06 (shiftPl pl (pl.atomAddr keccak2_136_06Atom.id + 0x04bc#64)) ∗
        CodeAtomLoaded keccak2_136_06Atom pl :=
    Carbon.Entails.trans (Carbon.Entails.of_eq (Carbon.pers_dup _))
      (Carbon.sepConj_mono_left _ (subslice_xor06 pl))
  have hpc : (shiftPl pl (pl.atomAddr keccak2_136_06Atom.id + 0x04bc#64)).atomAddr segXor06.id + 0#64 =
      pl.atomAddr keccak2_136_06Atom.id + 0x4bc#64 := by
    dsimp [shiftPl]; exact BitVec.add_zero _
  rw [← hpc]
  exact Reaches.mono_pre (Carbon.Entails.trans (Carbon.sepConj_mono_left Rest hdup)
    (Carbon.Entails.of_eq (Carbon.sepConj_assoc _ _ _))) hstep

private theorem exit_xor06 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (hnext : Reaches onExit (pl.atomAddr keccak2_136_06Atom.id + 0x5e4#64) P post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr keccak2_136_06Atom.id + 0x04bc#64)).atomAddr segXor06.id + 0x128#64)
      (CodeAtomLoaded segXor06 (shiftPl pl (pl.atomAddr keccak2_136_06Atom.id + 0x04bc#64)) ∗ P)
      post := by
  have hpc : (shiftPl pl (pl.atomAddr keccak2_136_06Atom.id + 0x04bc#64)).atomAddr segXor06.id + 0x128#64 =
      pl.atomAddr keccak2_136_06Atom.id + 0x5e4#64 := by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl
  rw [hpc]
  exact Reaches.mono_pre (by sep_cancel) hnext

private def xorMidStack06 (sp0 out0 out1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) : SepProp :=
  let s0 := keccakAbsorbPrefix 17 msg0 (msg0.length / 136)
  let s1 := keccakAbsorbPrefix 17 msg1 (msg1.length / 136)
  let blk0 := keccakLastBlock 136 0x06#8 msg0
  let blk1 := keccakLastBlock 136 0x06#8 msg1
  let sx0 := keccakXorBlock 17 s0 blk0
  let sx1 := keccakXorBlock 17 s1 blk1
  ptsToUninit sp0 96 ∗ ptsToUninit (sp0 + 0x60#64) 32 ∗
  ptsToUninit (sp0 + 0x80#64) 32 ∗ ptsToUninit (sp0 + 0xa0#64) 16 ∗
  ptsTo (sp0 + 0xb0#64) .full (leBytes128 (dualLane sx0 sx1 0) ++ leBytes128 (dualLane sx0 sx1 1)) ∗
  ptsToUninit (sp0 + 0xd0#64) 32 ∗
  ptsTo (sp0 + 0xf0#64) .full (leBytes128 (dualLane sx0 sx1 4) ++ leBytes128 (dualLane sx0 sx1 5)) ∗
  ptsToUninit (sp0 + 0x110#64) 16 ∗ ptsToUninit (sp0 + 0x120#64) 16 ∗
  ptsTo (sp0 + 0x130#64) .full (leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp0 + 0x150#64) .full (leBytes128 (dualLane s0 s1 10) ++ leBytes128 (dualLane s0 s1 11)) ∗
  ptsTo (sp0 + 0x170#64) .full (leBytes128 (dualLane s0 s1 12) ++ leBytes128 (dualLane s0 s1 13)) ∗
  ptsTo (sp0 + 0x190#64) .full (leBytes128 (dualLane s0 s1 14) ++ leBytes128 (dualLane s0 s1 15)) ∗
  ptsTo (sp0 + 0x1b0#64) .full (leBytes128 (dualLane s0 s1 16) ++ leBytes128 (dualLane s0 s1 17)) ∗
  ptsTo (sp0 + 0x1d0#64) .full (leBytes128 (dualLane s0 s1 18) ++ leBytes128 (dualLane s0 s1 19)) ∗
  ptsToUninit (sp0 + 0x1f0#64) 16 ∗ ptsToUninit (sp0 + 0x200#64) 32 ∗
  ptsTo (sp0 + 0x220#64) .full (leBytes128 (dualLane s0 s1 23) ++ leBytes128 (dualLane s0 s1 24)) ∗
  ptsToUninit (sp0 + 0x240#64) 32 ∗ ptsToUninit (sp0 + 0x260#64) 32 ∗
  ptsTo (sp0 + 0x280#64) .full (Carbon.Pure.readSlice blk0 64 32) ∗
  ptsTo (sp0 + 0x2a0#64) .full (Carbon.Pure.readSlice blk0 96 32) ∗
  ptsTo (sp0 + 0x2c0#64) .full (Carbon.Pure.readSlice blk0 128 8) ∗
  ptsToUninit (sp0 + 0x2d0#64) 32 ∗ ptsToUninit (sp0 + 0x2f0#64) 32 ∗ ptsToUninit (sp0 + 0x310#64) 32 ∗
  ptsTo (sp0 + 0x330#64) .full (Carbon.Pure.readSlice blk1 96 32) ∗
  ptsTo (sp0 + 0x350#64) .full (Carbon.Pure.readSlice blk1 128 8) ∗
  ptsToUninit out0 32 ∗ ptsToUninit out1 32

set_option maxHeartbeats 400000 in
private theorem keccak2_136_06_xor_tail {pl : LinkPlacement}
    (onExit : ProcessOutcome → Prop) (sp0 out0 out1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) (r_cur : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0_align : sp0.toNat % 16 = 0)
    (hsp : r_cur.sp = sp0) (hx8 : r_cur.x8 = 0#64) (hx9 : r_cur.x9 = sp0 + 0xd0#64)
    (hx10 : r_cur.x10 = sp0 + 0x350#64) (hx19 : r_cur.x19 = out1) (hx20 : r_cur.x20 = out0)
    (hx25 : r_cur.x25 = pl.atomAddr keccakRcAtom.id) (hx29 : r_cur.x29 = sp0 + 0x3a0#64)
    (hv1 : r_cur.simd.v1 = dualLane
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x06#8 msg0))
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x06#8 msg1)) 6)
    (hv2 : r_cur.simd.v2 = Carbon.evalSimdPermuteVal true 3#2 7#3
      (Arm64.word128OfBytesLE (Carbon.Pure.readSlice (keccakLastBlock 136 0x06#8 msg0) 32 32) 16)
      (Arm64.word128OfBytesLE (Carbon.Pure.readSlice (keccakLastBlock 136 0x06#8 msg1) 32 32) 16))
    (hv4 : r_cur.simd.v4 = Arm64.word128OfBytesLE (Carbon.Pure.readSlice (keccakLastBlock 136 0x06#8 msg1) 64 32) 0)
    (hv6 : r_cur.simd.v6 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 7)
    (hv7 : r_cur.simd.v7 = Arm64.word128OfBytesLE (Carbon.Pure.readSlice (keccakLastBlock 136 0x06#8 msg1) 64 32) 16)
    (hv8 : r_cur.simd.v8 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 20)
    (hv17 : r_cur.simd.v17 = dualLane
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x06#8 msg0))
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x06#8 msg1)) 3)
    (hv18 : r_cur.simd.v18 = dualLane
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x06#8 msg0))
      (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x06#8 msg1)) 2)
    (hv21 : r_cur.simd.v21 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 22)
    (hv27 : r_cur.simd.v27 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 21)
    (hcont : ∀ r_ep : MachineRegs, r_ep.sp = sp0 →
      Reaches onExit (pl.atomAddr keccak2_136_06Atom.id + 0x908#64)
        (CodeAtomLoaded keccak2_136_06Atom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_ep ∗
          ptsTo out0 .full (sha3_256List msg0) ∗ ptsTo out1 .full (sha3_256List msg1) ∗
          ptsToUninit sp0 128 ∗ ptsToUninit (sp0 + 0x80#64) 48 ∗ ptsToUninit (sp0 + 0xb0#64) 400 ∗
          ptsToUninit (sp0 + 0x240#64) 136 ∗ ptsToUninit (sp0 + 0x2d0#64) 136 ∗ R) post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr keccak2_136_06Atom.id + 0x04bc#64)).atomAddr segXor06.id + 0x94#64)
      (CodeAtomLoaded segXor06 (shiftPl pl (pl.atomAddr keccak2_136_06Atom.id + 0x04bc#64)) ∗
        CodeAtomLoaded keccak2_136_06Atom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_cur ∗
        xorMidStack06 sp0 out0 out1 msg0 msg1 ∗ R) post := by
  have _ := hsp0_align
  dsimp only [xorMidStack06]
  cases r_cur with
  | mk _ _ _ _ _ _ _ _ r_x8 r_x9 r_x10 _ _ _ _ _ _ _ _ r_x19 r_x20 _ _ _ _ r_x25 _ _ _ r_x29 _ r_sp _ _ r_simd =>
  cases r_simd with
  | mk _ r_v1 r_v2 _ r_v4 _ r_v6 r_v7 r_v8 _ _ _ _ _ _ _ _ r_v17 r_v18 _ _ r_v21 _ _ _ _ _ r_v27 _ _ _ _ =>
  dsimp only at hsp hx8 hx9 hx10 hx19 hx20 hx25 hx29 hv1 hv2 hv4 hv6 hv7 hv8 hv17 hv18 hv21 hv27
  subst r_sp r_x8 r_x9 r_x10 r_x19 r_x20 r_x25 r_x29 r_v1 r_v2 r_v4 r_v6 r_v7 r_v8 r_v17 r_v18 r_v21 r_v27
  set s0 := keccakAbsorbPrefix 17 msg0 (msg0.length / 136)
  set s1 := keccakAbsorbPrefix 17 msg1 (msg1.length / 136)
  generalize hxl0 : dualLane (keccakXorBlock 17 s0 (keccakLastBlock 136 0x06#8 msg0)) (keccakXorBlock 17 s1 (keccakLastBlock 136 0x06#8 msg1)) 0 = xl0
  generalize hxl1 : dualLane (keccakXorBlock 17 s0 (keccakLastBlock 136 0x06#8 msg0)) (keccakXorBlock 17 s1 (keccakLastBlock 136 0x06#8 msg1)) 1 = xl1
  generalize hxl2 : dualLane (keccakXorBlock 17 s0 (keccakLastBlock 136 0x06#8 msg0)) (keccakXorBlock 17 s1 (keccakLastBlock 136 0x06#8 msg1)) 2 = xl2
  generalize hxl3 : dualLane (keccakXorBlock 17 s0 (keccakLastBlock 136 0x06#8 msg0)) (keccakXorBlock 17 s1 (keccakLastBlock 136 0x06#8 msg1)) 3 = xl3
  generalize hxl4 : dualLane (keccakXorBlock 17 s0 (keccakLastBlock 136 0x06#8 msg0)) (keccakXorBlock 17 s1 (keccakLastBlock 136 0x06#8 msg1)) 4 = xl4
  generalize hxl5 : dualLane (keccakXorBlock 17 s0 (keccakLastBlock 136 0x06#8 msg0)) (keccakXorBlock 17 s1 (keccakLastBlock 136 0x06#8 msg1)) 5 = xl5
  generalize hxl6 : dualLane (keccakXorBlock 17 s0 (keccakLastBlock 136 0x06#8 msg0)) (keccakXorBlock 17 s1 (keccakLastBlock 136 0x06#8 msg1)) 6 = xl6
  generalize hsl7 : dualLane s0 s1 7 = sl7; generalize hsl8 : dualLane s0 s1 8 = sl8
  generalize hsl9 : dualLane s0 s1 9 = sl9; generalize hsl10 : dualLane s0 s1 10 = sl10
  generalize hsl11 : dualLane s0 s1 11 = sl11; generalize hsl12 : dualLane s0 s1 12 = sl12
  generalize hsl13 : dualLane s0 s1 13 = sl13; generalize hsl14 : dualLane s0 s1 14 = sl14
  generalize hsl15 : dualLane s0 s1 15 = sl15; generalize hsl16 : dualLane s0 s1 16 = sl16
  generalize hsl17 : dualLane s0 s1 17 = sl17; generalize hsl18 : dualLane s0 s1 18 = sl18
  generalize hsl19 : dualLane s0 s1 19 = sl19; generalize hsl20 : dualLane s0 s1 20 = sl20
  generalize hsl21 : dualLane s0 s1 21 = sl21; generalize hsl22 : dualLane s0 s1 22 = sl22
  generalize hsl23 : dualLane s0 s1 23 = sl23; generalize hsl24 : dualLane s0 s1 24 = sl24
  mlkem_chunk_steps (latch := false) to 0x128
  try simp only [readSlice_readSlice_zero]
  set blk0 := keccakLastBlock 136 0x06#8 msg0
  set blk1 := keccakLastBlock 136 0x06#8 msg1
  set sx0 := keccakXorBlock 17 s0 blk0
  set sx1 := keccakXorBlock 17 s1 blk1
  sep_rw [
    ptsTo_to_uninit_len (sp0 + 0xb0#64) (len_leBytes128_pair xl0 xl1),
    ptsTo_to_uninit_len (sp0 + 0xf0#64) (len_leBytes128_pair xl4 xl5),
    ptsTo_to_uninit_len (sp0 + 0x110#64) (Carbon.length_leBytes128 xl6),
    ptsTo_to_uninit_len (sp0 + 0x130#64) (len_leBytes128_pair sl8 sl9),
    ptsTo_to_uninit_len (sp0 + 0x150#64) (len_leBytes128_pair sl10 sl11),
    ptsTo_to_uninit_len (sp0 + 0x170#64) (len_leBytes128_pair sl12 sl13),
    ptsTo_to_uninit_len (sp0 + 0x190#64) (len_leBytes128_pair sl14 sl15),
    ptsTo_to_uninit_len (sp0 + 0x1b0#64) (len_leBytes128_pair sl16 sl17),
    ptsTo_to_uninit_len (sp0 + 0x1d0#64) (len_leBytes128_pair sl18 sl19),
    ptsTo_to_uninit_len (sp0 + 0x220#64) (len_leBytes128_pair sl23 sl24),
    ptsTo_to_uninit_len (sp0 + 0x280#64) (bs := Carbon.Pure.readSlice blk0 64 32) (n := 32) (by simp [blk0]),
    ptsTo_to_uninit_len (sp0 + 0x2a0#64) (bs := Carbon.Pure.readSlice blk0 96 32) (n := 32) (by simp [blk0]),
    ptsTo_to_uninit_len (sp0 + 0x2c0#64) (bs := Carbon.Pure.readSlice blk0 128 8) (n := 8) (by simp [blk0]),
    ptsTo_to_uninit_len (sp0 + 0x330#64) (bs := Carbon.Pure.readSlice blk1 96 32) (n := 32) (by simp [blk1]),
    ptsTo_to_uninit_len (sp0 + 0x350#64) (bs := Carbon.Pure.readSlice blk1 128 8) (n := 8) (by simp [blk1])]
  sep_rw [uninit_merge_state400_06 sp0, uninit_merge_136 (sp0 + 0x240#64), uninit_merge_136 (sp0 + 0x2d0#64)]
  subst hxl0 hxl1 hxl2 hxl3 hxl4 hxl5 hxl6
    hsl7 hsl8 hsl9 hsl10 hsl11 hsl12 hsl13 hsl14 hsl15 hsl16 hsl17 hsl18 hsl19 hsl20 hsl21 hsl22 hsl23 hsl24
  simp only [
    xor_zip2_hi_dualLane (by decide : 17 ≤ 25) s0 s1 blk0 blk1 32 7 rfl (by decide),
    xor_zip1_lo_dualLane (by decide : 17 ≤ 25) s0 s1 blk0 blk1 64 8 rfl (by decide),
    xor_zip2_lo_dualLane (by decide : 17 ≤ 25) s0 s1 blk0 blk1 64 9 rfl (by decide),
    xor_zip1_hi_dualLane (by decide : 17 ≤ 25) s0 s1 blk0 blk1 64 10 rfl (by decide),
    xor_zip2_hi_dualLane (by decide : 17 ≤ 25) s0 s1 blk0 blk1 64 11 rfl (by decide),
    xor_zip1_lo_dualLane (by decide : 17 ≤ 25) s0 s1 blk0 blk1 96 12 rfl (by decide),
    xor_zip2_lo_dualLane (by decide : 17 ≤ 25) s0 s1 blk0 blk1 96 13 rfl (by decide),
    xor_zip1_hi_dualLane (by decide : 17 ≤ 25) s0 s1 blk0 blk1 96 14 rfl (by decide),
    xor_zip2_hi_dualLane (by decide : 17 ≤ 25) s0 s1 blk0 blk1 96 15 rfl (by decide),
    xor_ld1_slice8_dualLane (by decide : 17 ≤ 25) s0 s1 blk0 blk1 128 16 rfl (by decide)]
  have hfold_ust :
      (ptsToUninit sp0 96 ∗
        ptsTo (sp0 + 0x60#64) .full (leBytes128 (dualLane sx0 sx1 7) ++ leBytes128 (dualLane sx0 sx1 6)) ∗
        ptsTo (sp0 + 0x80#64) .full (leBytes128 (dualLane sx0 sx1 9) ++ leBytes128 (dualLane sx0 sx1 8)) ∗
        ptsTo (sp0 + 0xa0#64) .full (leBytes128 (dualLane sx0 sx1 4))) =
      permute136_06_L2UninitStack sp0 sx0 sx1 := rfl
  sep_rw [hfold_ust]
  let plSeg := shiftPl pl (pl.atomAddr keccak2_136_06Atom.id + 0x04bc#64)
  have hfront_tail : ∀ (r_cur : MachineRegs),
      (CodeAtomLoaded segXor06 plSeg ∗ CodeAtomLoaded keccak2_136_06Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_cur ∗ permute136_06_L2UninitStack sp0 sx0 sx1 ∗
        ptsToUninit (sp0 + 0xb0#64) 400 ∗ ptsToUninit (sp0 + 0x240#64) 136 ∗
        ptsToUninit (sp0 + 0x2d0#64) 136 ∗ ptsToUninit out0 32 ∗ ptsToUninit out1 32) =
      (CodeAtomLoaded segXor06 plSeg ∗ CodeAtomLoaded keccak2_136_06Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_cur ∗ permute136_06_L2UninitStack sp0 sx0 sx1 ∗
        ptsToUninit (sp0 + 0xb0#64) 400 ∗ ptsToUninit (sp0 + 0x240#64) 136 ∗
        ptsToUninit (sp0 + 0x2d0#64) 136 ∗ ptsToUninit out0 32 ∗ ptsToUninit out1 32) := fun _ => rfl
  sep_rw [hfront_tail]
  try simp only [Carbon.sepConj_assoc]
  refine exit_xor06 ?_
  exact keccak2_136_06_l2_tail onExit sp0 out0 out1 msg0 msg1 _ R post hsp0_align
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl hcont

set_option maxHeartbeats 400000 in
theorem keccak2_136_06_post_pad {pl : LinkPlacement}
    (onExit : ProcessOutcome → Prop) (sp0 out0 out1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) (r_mid : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0_align : sp0.toNat % 16 = 0)
    (hpad1_bnd : (sp0 + 0x2d0#64).toNat + 136 ≤ 2 ^ 64)
    (hsp : r_mid.sp = sp0) (hx29 : r_mid.x29 = sp0 + 0x3a0#64)
    (hx25 : r_mid.x25 = pl.atomAddr keccakRcAtom.id) (hx21 : r_mid.x21 = sp0 + 0x2d0#64)
    (hx20 : r_mid.x20 = out0) (hx19 : r_mid.x19 = out1)
    (hcont : ∀ r_ep : MachineRegs, r_ep.sp = sp0 →
      Reaches onExit (pl.atomAddr keccak2_136_06Atom.id + 0x908#64)
        (CodeAtomLoaded keccak2_136_06Atom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_ep ∗
          ptsTo out0 .full (sha3_256List msg0) ∗ ptsTo out1 .full (sha3_256List msg1) ∗
          ptsToUninit sp0 128 ∗ ptsToUninit (sp0 + 0x80#64) 48 ∗ ptsToUninit (sp0 + 0xb0#64) 400 ∗
          ptsToUninit (sp0 + 0x240#64) 136 ∗ ptsToUninit (sp0 + 0x2d0#64) 136 ∗ R) post) :
    Reaches onExit (pl.atomAddr keccak2_136_06Atom.id + 0x4bc#64)
      (CodeAtomLoaded keccak2_136_06Atom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_mid ∗
        ptsToUninit sp0 128 ∗ ptsToUninit (sp0 + 0x80#64) 48 ∗
        ptsTo (sp0 + 0xb0#64) .full
          (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
            (keccakAbsorbPrefix 17 msg1 (msg1.length / 136))) ∗
        ptsTo (sp0 + 0x240#64) .full (keccakLastBlock 136 0x06#8 msg0) ∗
        ptsTo (sp0 + 0x2d0#64) .full
          (padPreLast 136 0x06#8 (msg1.drop ((msg1.length / 136) * 136))) ∗
        ptsToUninit out0 32 ∗ ptsToUninit out1 32 ∗ R) post := by
  refine enter_xor06 ?_
  cases r_mid with
  | mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 r_x19 r_x20 r_x21 x22 x23 x24 r_x25 x26 x27 x28 r_x29 x30 r_sp pst fpsr simd =>
  dsimp only at hsp hx29 hx25 hx21 hx20 hx19
  subst r_sp r_x29 r_x25 r_x21 r_x20 r_x19
  set s0 := keccakAbsorbPrefix 17 msg0 (msg0.length / 136)
  set s1 := keccakAbsorbPrefix 17 msg1 (msg1.length / 136)
  sep_rw [ptsTo_packDualState_eq_dualMixedSlots06 (sp0 + 0xb0#64) s0 s1,
    blk136_slots (sp0 + 0x240#64) (keccakLastBlock 136 0x06#8 msg0) (keccakLastBlock_length 136 0x06#8 msg0),
    pad1_split136 (sp0 + 0x2d0#64) (by decide : (0x06#8 : BitVec 8) &&& 0x80#8 = 0#8) msg1 hpad1_bnd]
  unfold dualMixedSlots06
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
  generalize hsl0 : dualLane s0 s1 0 = sl0; generalize hsl1 : dualLane s0 s1 1 = sl1
  generalize hsl2 : dualLane s0 s1 2 = sl2; generalize hsl3 : dualLane s0 s1 3 = sl3
  generalize hsl4 : dualLane s0 s1 4 = sl4; generalize hsl5 : dualLane s0 s1 5 = sl5
  generalize hsl6 : dualLane s0 s1 6 = sl6; generalize hsl7 : dualLane s0 s1 7 = sl7
  generalize hsl8 : dualLane s0 s1 8 = sl8; generalize hsl9 : dualLane s0 s1 9 = sl9
  generalize hsl10 : dualLane s0 s1 10 = sl10; generalize hsl11 : dualLane s0 s1 11 = sl11
  generalize hsl12 : dualLane s0 s1 12 = sl12; generalize hsl13 : dualLane s0 s1 13 = sl13
  generalize hsl14 : dualLane s0 s1 14 = sl14; generalize hsl15 : dualLane s0 s1 15 = sl15
  generalize hsl16 : dualLane s0 s1 16 = sl16; generalize hsl17 : dualLane s0 s1 17 = sl17
  generalize hsl18 : dualLane s0 s1 18 = sl18; generalize hsl19 : dualLane s0 s1 19 = sl19
  generalize hsl20 : dualLane s0 s1 20 = sl20; generalize hsl21 : dualLane s0 s1 21 = sl21
  generalize hsl22 : dualLane s0 s1 22 = sl22; generalize hsl23 : dualLane s0 s1 23 = sl23
  generalize hsl24 : dualLane s0 s1 24 = sl24
  stack_frame split sp0 [96, 32]
  stack_frame split (sp0 + 0x80#64) [32, 16]
  mlkem_chunk_steps (latch := false) to 0x3c
  simp only [truncate8_orr64_0x80]
  have hpad1_m8 := pad1_merge_last8 (sp0 + 0x2d0#64) (by decide : 8 ≤ 136)
    (by decide : (0x06#8 : BitVec 8) &&& 0x80#8 = 0#8) msg1 hpad1_bnd
  simp only [Nat.reduceSub, Carbon.atomAddr_add_off_add, Nat.reduceAdd] at hpad1_m8
  sep_rw [hpad1_m8]
  mlkem_chunk_steps (latch := false) to 0x94
  try simp only [readSlice_readSlice_zero]
  subst hsl0 hsl1 hsl2 hsl3 hsl4 hsl5 hsl6
  simp only [
    xor_zip1_lo_dualLane (by decide : 17 ≤ 25) s0 s1 (keccakLastBlock 136 0x06#8 msg0) (keccakLastBlock 136 0x06#8 msg1) 0 0 rfl (by decide),
    xor_zip2_lo_dualLane (by decide : 17 ≤ 25) s0 s1 (keccakLastBlock 136 0x06#8 msg0) (keccakLastBlock 136 0x06#8 msg1) 0 1 rfl (by decide),
    xor_zip1_hi_dualLane (by decide : 17 ≤ 25) s0 s1 (keccakLastBlock 136 0x06#8 msg0) (keccakLastBlock 136 0x06#8 msg1) 0 2 rfl (by decide),
    xor_zip2_hi_dualLane (by decide : 17 ≤ 25) s0 s1 (keccakLastBlock 136 0x06#8 msg0) (keccakLastBlock 136 0x06#8 msg1) 0 3 rfl (by decide),
    xor_zip1_lo_dualLane (by decide : 17 ≤ 25) s0 s1 (keccakLastBlock 136 0x06#8 msg0) (keccakLastBlock 136 0x06#8 msg1) 32 4 rfl (by decide),
    xor_zip2_lo_dualLane (by decide : 17 ≤ 25) s0 s1 (keccakLastBlock 136 0x06#8 msg0) (keccakLastBlock 136 0x06#8 msg1) 32 5 rfl (by decide),
    xor_zip1_hi_dualLane (by decide : 17 ≤ 25) s0 s1 (keccakLastBlock 136 0x06#8 msg0) (keccakLastBlock 136 0x06#8 msg1) 32 6 rfl (by decide)]
  sep_rw [ptsTo32_split16 (sp0 + 0x110#64) (dualLane s0 s1 6) sl7]
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
  set blk0 := keccakLastBlock 136 0x06#8 msg0
  set blk1 := keccakLastBlock 136 0x06#8 msg1
  set sx0 := keccakXorBlock 17 s0 blk0
  set sx1 := keccakXorBlock 17 s1 blk1
  sep_rw [
    ptsTo_to_uninit_len (sp0 + 0xd0#64) (len_leBytes128_pair (dualLane sx0 sx1 2) (dualLane sx0 sx1 3)),
    ptsTo_to_uninit_len (sp0 + 0x110#64) (Carbon.length_leBytes128 (dualLane s0 s1 6)),
    ptsTo_to_uninit_len (sp0 + 0x120#64) (Carbon.length_leBytes128 sl7),
    ptsTo_to_uninit_len (sp0 + 0x1f0#64) (Carbon.length_leBytes128 sl20),
    ptsTo_to_uninit_len (sp0 + 0x200#64) (len_leBytes128_pair sl21 sl22),
    ptsTo_to_uninit_len (sp0 + 0x240#64) (bs := Carbon.Pure.readSlice blk0 0 32) (n := 32) (by simp [blk0]),
    ptsTo_to_uninit_len (sp0 + 0x260#64) (bs := Carbon.Pure.readSlice blk0 32 32) (n := 32) (by simp [blk0]),
    ptsTo_to_uninit_len (sp0 + 0x2d0#64) (bs := Carbon.Pure.readSlice blk1 0 32) (n := 32) (by simp [blk1]),
    ptsTo_to_uninit_len (sp0 + 0x2f0#64) (bs := Carbon.Pure.readSlice blk1 32 32) (n := 32) (by simp [blk1]),
    ptsTo_to_uninit_len (sp0 + 0x310#64) (bs := Carbon.Pure.readSlice blk1 64 32) (n := 32) (by simp [blk1])]
  subst hsl7 hsl8 hsl9 hsl10 hsl11 hsl12 hsl13 hsl14 hsl15 hsl16 hsl17 hsl18 hsl19 hsl20 hsl21 hsl22 hsl23 hsl24
  have hfold_mid :
      (ptsToUninit sp0 96 ∗ ptsToUninit (sp0 + 0x60#64) 32 ∗
        ptsToUninit (sp0 + 0x80#64) 32 ∗ ptsToUninit (sp0 + 0xa0#64) 16 ∗
        ptsTo (sp0 + 0xb0#64) .full (leBytes128 (dualLane sx0 sx1 0) ++ leBytes128 (dualLane sx0 sx1 1)) ∗
        ptsToUninit (sp0 + 0xd0#64) 32 ∗
        ptsTo (sp0 + 0xf0#64) .full (leBytes128 (dualLane sx0 sx1 4) ++ leBytes128 (dualLane sx0 sx1 5)) ∗
        ptsToUninit (sp0 + 0x110#64) 16 ∗ ptsToUninit (sp0 + 0x120#64) 16 ∗
        ptsTo (sp0 + 0x130#64) .full (leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ∗
        ptsTo (sp0 + 0x150#64) .full (leBytes128 (dualLane s0 s1 10) ++ leBytes128 (dualLane s0 s1 11)) ∗
        ptsTo (sp0 + 0x170#64) .full (leBytes128 (dualLane s0 s1 12) ++ leBytes128 (dualLane s0 s1 13)) ∗
        ptsTo (sp0 + 0x190#64) .full (leBytes128 (dualLane s0 s1 14) ++ leBytes128 (dualLane s0 s1 15)) ∗
        ptsTo (sp0 + 0x1b0#64) .full (leBytes128 (dualLane s0 s1 16) ++ leBytes128 (dualLane s0 s1 17)) ∗
        ptsTo (sp0 + 0x1d0#64) .full (leBytes128 (dualLane s0 s1 18) ++ leBytes128 (dualLane s0 s1 19)) ∗
        ptsToUninit (sp0 + 0x1f0#64) 16 ∗ ptsToUninit (sp0 + 0x200#64) 32 ∗
        ptsTo (sp0 + 0x220#64) .full (leBytes128 (dualLane s0 s1 23) ++ leBytes128 (dualLane s0 s1 24)) ∗
        ptsToUninit (sp0 + 0x240#64) 32 ∗ ptsToUninit (sp0 + 0x260#64) 32 ∗
        ptsTo (sp0 + 0x280#64) .full (Carbon.Pure.readSlice blk0 64 32) ∗
        ptsTo (sp0 + 0x2a0#64) .full (Carbon.Pure.readSlice blk0 96 32) ∗
        ptsTo (sp0 + 0x2c0#64) .full (Carbon.Pure.readSlice blk0 128 8) ∗
        ptsToUninit (sp0 + 0x2d0#64) 32 ∗ ptsToUninit (sp0 + 0x2f0#64) 32 ∗ ptsToUninit (sp0 + 0x310#64) 32 ∗
        ptsTo (sp0 + 0x330#64) .full (Carbon.Pure.readSlice blk1 96 32) ∗
        ptsTo (sp0 + 0x350#64) .full (Carbon.Pure.readSlice blk1 128 8) ∗
        ptsToUninit out0 32 ∗ ptsToUninit out1 32) =
      xorMidStack06 sp0 out0 out1 msg0 msg1 := rfl
  sep_rw [hfold_mid]
  let plSeg := shiftPl pl (pl.atomAddr keccak2_136_06Atom.id + 0x04bc#64)
  have hfront_mid : ∀ (r_cur : MachineRegs),
      (CodeAtomLoaded segXor06 plSeg ∗ CodeAtomLoaded keccak2_136_06Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_cur ∗ xorMidStack06 sp0 out0 out1 msg0 msg1) =
      (CodeAtomLoaded segXor06 plSeg ∗ CodeAtomLoaded keccak2_136_06Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_cur ∗ xorMidStack06 sp0 out0 out1 msg0 msg1) := fun _ => rfl
  sep_rw [hfront_mid]
  try simp only [Carbon.sepConj_assoc]
  exact keccak2_136_06_xor_tail onExit sp0 out0 out1 msg0 msg1 _ R post hsp0_align
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcont

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_06Post
