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
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonLoadSqueeze
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Post
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_1fLoop
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute136_1fL2
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute136_1fU2
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase

/-!
# Final-Block XOR, `Keccak-f[1600]`, & `SHAKE-256` Squeeze (`KeccakNeon136_1fPost`)

Proves the `+0x04c4 .. +0x0920` post-padding phase (`keccak2_136_1f_post_pad`) of
`keccak2_136_1fAtom`, including the `squeeze2<136>` call for `outLen ∈ {32, 128}`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_1fPost

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Reaches MachineRegs
  regsOwn StackBelow ptsTo ptsToUninit ptsTo_append ptsToUninit_merge_step
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj88_Kh1f_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakF1600 keccakAbsorb shake256List
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  squeeze2_136Atom keccak2_136_1fAtom keccakRcAtom KeccakNeonPlacement
  keccakXorBlock dualLane packDualState packDualState_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  keccakLastBlock keccakLastBlock_length
  keccakAbsorbPrefix keccakAbsorb_eq_final
  shake256List_32_eq_extract4 shake256List_128_eq_extract16
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonLoadSqueeze (
  keccakExtractPrefix
  squeeze2_136_32Spec squeeze2_136_128Spec
  squeeze2_136_32_atom_ok squeeze2_136_128_atom_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  dualLane_keccakXorBlock_ge
  xor_zip1_lo_dualLane xor_zip2_lo_dualLane xor_zip1_hi_dualLane xor_zip2_hi_dualLane
  xor_ld1_slice8_dualLane
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad2 (
  padPreLast blk136_slots pad1_split136 pad1_merge_last8
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Post (
  truncate8_orr64_0x80 readSlice_readSlice_zero readSlice_keccakLastBlock_length
  ptsTo16_merge32 ptsTo32_split16 ptsTo_to_uninit_len len_leBytes128_pair
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_1fLoop (
  dualEvenSlots ptsTo_packDualState_eq_dualEvenSlots ptsTo48_16_32_eq_32_16
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute136_1fL2 (
  permute136_1f_L2Simd permute136_1f_L2Regs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute136_1fU2 (
  permute136_1f_L2UninitStack permute136_1f_L2_full_uninit
)

/-! ## 1. `dualMixedSlots1f` (`5 × 32 + 16 + 7 × 32 = 400` B) & `ptsToUninit` Merges -/

/-- Exact pre-Loop-2 stack layout read by `+0x04d0 .. +0x05dc` of `keccak2_136_1fAtom`. -/
def dualMixedSlots1f (base : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo base .full (leBytes128 (dualLane s0 s1 0) ++ leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (base + 0x20#64) .full (leBytes128 (dualLane s0 s1 2) ++ leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (base + 0x40#64) .full (leBytes128 (dualLane s0 s1 4) ++ leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (base + 0x60#64) .full (leBytes128 (dualLane s0 s1 6) ++ leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (base + 0x80#64) .full (leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (base + 0xa0#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (base + 0xb0#64) .full (leBytes128 (dualLane s0 s1 11) ++ leBytes128 (dualLane s0 s1 12)) ∗
  ptsTo (base + 0xd0#64) .full (leBytes128 (dualLane s0 s1 13) ++ leBytes128 (dualLane s0 s1 14)) ∗
  ptsTo (base + 0xf0#64) .full (leBytes128 (dualLane s0 s1 15) ++ leBytes128 (dualLane s0 s1 16)) ∗
  ptsTo (base + 0x110#64) .full (leBytes128 (dualLane s0 s1 17) ++ leBytes128 (dualLane s0 s1 18)) ∗
  ptsTo (base + 0x130#64) .full (leBytes128 (dualLane s0 s1 19) ++ leBytes128 (dualLane s0 s1 20)) ∗
  ptsTo (base + 0x150#64) .full (leBytes128 (dualLane s0 s1 21) ++ leBytes128 (dualLane s0 s1 22)) ∗
  ptsTo (base + 0x170#64) .full (leBytes128 (dualLane s0 s1 23) ++ leBytes128 (dualLane s0 s1 24))
private theorem ptsTo_split_at (base : BitVec 64) (xs ys : List (BitVec 8))
    (off : Nat) (hxs : xs.length = off) (hbnd : off + ys.length ≤ 2 ^ 64) :
    ptsTo base .full (xs ++ ys) = (ptsTo base .full xs ∗ ptsTo (base + BitVec.ofNat 64 off) .full ys) := by
  rw [ptsTo_append (by omega), hxs]
theorem ptsTo_packDualState_eq_dualMixedSlots1f (base : BitVec 64) (s0 s1 : KeccakState) :
    ptsTo base .full (packDualState s0 s1) = dualMixedSlots1f base s0 s1 := by
  have h16 : ∀ x : BitVec 128, (leBytes128 x).length = 16 := Carbon.length_leBytes128
  have h32 : ∀ a b : BitVec 128, (leBytes128 a ++ leBytes128 b).length = 32 := fun a b => by simp [h16]
  have hexpand :
      packDualState s0 s1 =
        (leBytes128 (dualLane s0 s1 0) ++ leBytes128 (dualLane s0 s1 1)) ++
        ((leBytes128 (dualLane s0 s1 2) ++ leBytes128 (dualLane s0 s1 3)) ++
        ((leBytes128 (dualLane s0 s1 4) ++ leBytes128 (dualLane s0 s1 5)) ++
        ((leBytes128 (dualLane s0 s1 6) ++ leBytes128 (dualLane s0 s1 7)) ++
        ((leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ++
        (leBytes128 (dualLane s0 s1 10) ++
        ((leBytes128 (dualLane s0 s1 11) ++ leBytes128 (dualLane s0 s1 12)) ++
        ((leBytes128 (dualLane s0 s1 13) ++ leBytes128 (dualLane s0 s1 14)) ++
        ((leBytes128 (dualLane s0 s1 15) ++ leBytes128 (dualLane s0 s1 16)) ++
        ((leBytes128 (dualLane s0 s1 17) ++ leBytes128 (dualLane s0 s1 18)) ++
        ((leBytes128 (dualLane s0 s1 19) ++ leBytes128 (dualLane s0 s1 20)) ++
        ((leBytes128 (dualLane s0 s1 21) ++ leBytes128 (dualLane s0 s1 22)) ++
         (leBytes128 (dualLane s0 s1 23) ++ leBytes128 (dualLane s0 s1 24))))))))))))) := by
    unfold packDualState
    rw [show List.range 25 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
        13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] from rfl]
    simp only [List.map, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hexpand]
  unfold dualMixedSlots1f
  rw [ptsTo_split_at base _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    ptsTo_split_at (base + 0x20#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0x20#64) + 32#64 = base + 0x40#64 by rw [BitVec.add_assoc]; rfl,
    ptsTo_split_at (base + 0x40#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0x40#64) + 32#64 = base + 0x60#64 by rw [BitVec.add_assoc]; rfl,
    ptsTo_split_at (base + 0x60#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0x60#64) + 32#64 = base + 0x80#64 by rw [BitVec.add_assoc]; rfl,
    ptsTo_split_at (base + 0x80#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0x80#64) + 32#64 = base + 0xa0#64 by rw [BitVec.add_assoc]; rfl,
    ptsTo_split_at (base + 0xa0#64) _ _ 16 (h16 _) (by simp only [List.length_append, h16]; decide),
    show (base + 0xa0#64) + 16#64 = base + 0xb0#64 by rw [BitVec.add_assoc]; rfl,
    ptsTo_split_at (base + 0xb0#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0xb0#64) + 32#64 = base + 0xd0#64 by rw [BitVec.add_assoc]; rfl,
    ptsTo_split_at (base + 0xd0#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0xd0#64) + 32#64 = base + 0xf0#64 by rw [BitVec.add_assoc]; rfl,
    ptsTo_split_at (base + 0xf0#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0xf0#64) + 32#64 = base + 0x110#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0x110#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0x110#64) + 32#64 = base + 0x130#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0x130#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0x130#64) + 32#64 = base + 0x150#64 by rw [BitVec.add_assoc]; rfl]
  rw [ptsTo_split_at (base + 0x150#64) _ _ 32 (h32 _ _) (by simp only [List.length_append, h16]; decide),
    show (base + 0x150#64) + 32#64 = base + 0x170#64 by rw [BitVec.add_assoc]; rfl]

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

private theorem uninit_merge_state400 (sp0 : BitVec 64) :
    (ptsToUninit (sp0 + 0xc0#64) 32 ∗ ptsToUninit (sp0 + 0xe0#64) 32 ∗
      ptsToUninit (sp0 + 0x100#64) 32 ∗ ptsToUninit (sp0 + 0x120#64) 16 ∗
      ptsToUninit (sp0 + 0x130#64) 16 ∗ ptsToUninit (sp0 + 0x140#64) 32 ∗
      ptsToUninit (sp0 + 0x160#64) 16 ∗ ptsToUninit (sp0 + 0x170#64) 32 ∗
      ptsToUninit (sp0 + 0x190#64) 32 ∗ ptsToUninit (sp0 + 0x1b0#64) 32 ∗
      ptsToUninit (sp0 + 0x1d0#64) 32 ∗ ptsToUninit (sp0 + 0x1f0#64) 32 ∗
      ptsToUninit (sp0 + 0x210#64) 32 ∗ ptsToUninit (sp0 + 0x230#64) 32) =
    ptsToUninit (sp0 + 0xc0#64) 400 := by
  have hsub : ∀ (off m n : Nat), off + m + n ≤ 600 →
      (ptsToUninit (sp0 + BitVec.ofNat 64 off) m ∗ ptsToUninit (sp0 + BitVec.ofNat 64 (off + m)) n) =
      ptsToUninit (sp0 + BitVec.ofNat 64 off) (m + n) := fun off m n h => by
    rw [← Carbon.bv64_add_ofNat_add sp0 off m]; exact ptsToUninit_merge_step (by omega)
  rw [← Carbon.sepConj_assoc, hsub 192 32 32 (by decide), ← Carbon.sepConj_assoc, hsub 192 64 32 (by decide),
    ← Carbon.sepConj_assoc, hsub 192 96 16 (by decide), ← Carbon.sepConj_assoc, hsub 192 112 16 (by decide),
    ← Carbon.sepConj_assoc, hsub 192 128 32 (by decide), ← Carbon.sepConj_assoc, hsub 192 160 16 (by decide),
    ← Carbon.sepConj_assoc, hsub 192 176 32 (by decide), ← Carbon.sepConj_assoc, hsub 192 208 32 (by decide),
    ← Carbon.sepConj_assoc, hsub 192 240 32 (by decide), ← Carbon.sepConj_assoc, hsub 192 272 32 (by decide),
    ← Carbon.sepConj_assoc, hsub 192 304 32 (by decide), ← Carbon.sepConj_assoc, hsub 192 336 32 (by decide),
    hsub 192 368 32 (by decide)]

private theorem uninit_merge_scratch176 (sp0 : BitVec 64) :
    (ptsToUninit (sp0 + 0x10#64) 112 ∗ ptsToUninit (sp0 + 0x80#64) 32 ∗ ptsToUninit (sp0 + 0xa0#64) 32) =
    (ptsToUninit (sp0 + 0x10#64) 128 ∗ ptsToUninit (sp0 + 0x90#64) 48) := by
  have hsplit32 : ptsToUninit (sp0 + 0x80#64) 32 = (ptsToUninit (sp0 + 0x80#64) 16 ∗ ptsToUninit (sp0 + 0x90#64) 16) := by
    have hm := ptsToUninit_merge_step (base := sp0 + 0x80#64) (m := 16) (n := 16) (by decide)
    rw [show (sp0 + 0x80#64) + 16#64 = sp0 + 0x90#64 by rw [BitVec.add_assoc]; rfl] at hm; exact hm.symm
  have hm128 : (ptsToUninit (sp0 + 0x10#64) 112 ∗ ptsToUninit (sp0 + 0x80#64) 16) = ptsToUninit (sp0 + 0x10#64) 128 := by
    have hm := ptsToUninit_merge_step (base := sp0 + 0x10#64) (m := 112) (n := 16) (by decide)
    rw [show (sp0 + 0x10#64) + 112#64 = sp0 + 0x80#64 by rw [BitVec.add_assoc]; rfl] at hm; exact hm
  have hm48 : (ptsToUninit (sp0 + 0x90#64) 16 ∗ ptsToUninit (sp0 + 0xa0#64) 32) = ptsToUninit (sp0 + 0x90#64) 48 := by
    have hm := ptsToUninit_merge_step (base := sp0 + 0x90#64) (m := 16) (n := 32) (by decide)
    rw [show (sp0 + 0x90#64) + 16#64 = sp0 + 0xa0#64 by rw [BitVec.add_assoc]; rfl] at hm; exact hm
  rw [hsplit32, ← Carbon.sepConj_assoc, ← Carbon.sepConj_assoc, hm128, Carbon.sepConj_assoc, hm48]

private theorem extract4_eq_shake256_32 (msg : List (BitVec 8)) :
    keccakExtractPrefix 4 (keccakAbsorb 17 0x1f#8 msg) = shake256List 32 msg := (shake256List_32_eq_extract4 msg).symm
private theorem extract16_eq_shake256_128 (msg : List (BitVec 8)) :
    keccakExtractPrefix 16 (keccakAbsorb 17 0x1f#8 msg) = shake256List 128 msg := (shake256List_128_eq_extract16 msg).symm

/-! ## 2. Post-Loop-2 Store & `squeeze2<136>` Call (`+0x08c8 .. +0x0920`) -/

set_option maxHeartbeats 400000 in
private theorem keccak2_136_1f_squeeze {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (sp0 out0 out1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) (r_cur : MachineRegs) (x9' : BitVec 64) (pst' : Arm64.PState)
    (d0' d4' d5' d6' d7' d10' d13' d16' d19' d22' d31' : BitVec 128)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hout : outLen = 32 ∨ outLen = 128) (hsp0_align : sp0.toNat % 16 = 0) (hsp : r_cur.sp = sp0)
    (hx22 : r_cur.x22 = out0) (hx21 : r_cur.x21 = out1) (hx20 : r_cur.x20 = BitVec.ofNat 64 outLen)
    (hcont : ∀ r_ep : MachineRegs, r_ep.sp = sp0 →
      Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0x920#64)
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗ CodeAtomLoaded squeeze2_136Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_ep ∗ StackBelow sp0 96 ∗
          ptsTo out0 .full (shake256List outLen msg0) ∗ ptsTo out1 .full (shake256List outLen msg1) ∗
          ptsToUninit (sp0 + 0x8#64) 8 ∗ ptsToUninit (sp0 + 0x10#64) 128 ∗ ptsToUninit (sp0 + 0x90#64) 48 ∗
          ptsToUninit (sp0 + 0xc0#64) 400 ∗ ptsToUninit (sp0 + 0x250#64) 136 ∗ ptsToUninit (sp0 + 0x2e0#64) 136 ∗ R) post) :
    Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0x8c8#64)
      (CodeAtomLoaded keccak2_136_1fAtom pl ∗ CodeAtomLoaded squeeze2_136Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn (permute136_1f_L2Regs pl r_cur 24 x9' pst'
          (keccakAbsorb 17 0x1f#8 msg0) (keccakAbsorb 17 0x1f#8 msg1)
          d0' d4' d5' d6' d7' d10' d13' d16' d19' d22' d31') ∗
        StackBelow sp0 96 ∗ ptsTo (sp0 + 0x8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
        permute136_1f_L2UninitStack sp0 (keccakAbsorb 17 0x1f#8 msg0) (keccakAbsorb 17 0x1f#8 msg1) ∗
        ptsToUninit (sp0 + 0xc0#64) 400 ∗ ptsToUninit (sp0 + 0x250#64) 136 ∗
        ptsToUninit (sp0 + 0x2e0#64) 136 ∗ ptsToUninit out0 outLen ∗ ptsToUninit out1 outLen ∗ R) post := by
  have hven_sqz := hpl.ven_k88_1f_sqz
  have _ := hsp0_align
  cases r_cur with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r_x20 r_x21 r_x22 _ _ _ _ _ _ _ _ r_sp _ _ _ =>
  dsimp only at hsp hx22 hx21 hx20
  subst r_sp r_x22 r_x21 r_x20
  generalize hsf0 : keccakAbsorb 17 0x1f#8 msg0 = sf0
  generalize hsf1 : keccakAbsorb 17 0x1f#8 msg1 = sf1
  unfold permute136_1f_L2Regs permute136_1f_L2Simd permute136_1f_L2UninitStack
  generalize hfl0 : dualLane sf0 sf1 0 = fl0; generalize hfl1 : dualLane sf0 sf1 1 = fl1
  generalize hfl2 : dualLane sf0 sf1 2 = fl2; generalize hfl3 : dualLane sf0 sf1 3 = fl3
  generalize hfl4 : dualLane sf0 sf1 4 = fl4; generalize hfl5 : dualLane sf0 sf1 5 = fl5
  generalize hfl6 : dualLane sf0 sf1 6 = fl6; generalize hfl7 : dualLane sf0 sf1 7 = fl7
  generalize hfl8 : dualLane sf0 sf1 8 = fl8; generalize hfl9 : dualLane sf0 sf1 9 = fl9
  generalize hfl10 : dualLane sf0 sf1 10 = fl10; generalize hfl11 : dualLane sf0 sf1 11 = fl11
  generalize hfl12 : dualLane sf0 sf1 12 = fl12; generalize hfl13 : dualLane sf0 sf1 13 = fl13
  generalize hfl14 : dualLane sf0 sf1 14 = fl14; generalize hfl15 : dualLane sf0 sf1 15 = fl15
  generalize hfl16 : dualLane sf0 sf1 16 = fl16; generalize hfl17 : dualLane sf0 sf1 17 = fl17
  generalize hfl18 : dualLane sf0 sf1 18 = fl18; generalize hfl19 : dualLane sf0 sf1 19 = fl19
  generalize hfl20 : dualLane sf0 sf1 20 = fl20; generalize hfl21 : dualLane sf0 sf1 21 = fl21
  generalize hfl22 : dualLane sf0 sf1 22 = fl22; generalize hfl23 : dualLane sf0 sf1 23 = fl23
  generalize hfl24 : dualLane sf0 sf1 24 = fl24
  sep_rw [ptsTo48_16_32_eq_32_16 (sp0 + 0x80#64) fl2 fl3 fl6]
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
  sep_rw [ptsTo16_merge32 (sp0 + 0xa0#64) fl6 fl4]
  stack_frame split (sp0 + 0xc0#64) [32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 16]
  mlkem_chunk_steps (latch := false) to 0x91c
  have hfold_st :
      (ptsTo (sp0 + 0xc0#64) .full (leBytes128 fl0 ++ leBytes128 fl1) ∗
        ptsTo (sp0 + 0xe0#64) .full (leBytes128 fl2 ++ leBytes128 fl3) ∗
        ptsTo (sp0 + 0x100#64) .full (leBytes128 fl4 ++ leBytes128 fl5) ∗
        ptsTo (sp0 + 0x120#64) .full (leBytes128 fl6 ++ leBytes128 fl7) ∗
        ptsTo (sp0 + 0x140#64) .full (leBytes128 fl8 ++ leBytes128 fl9) ∗
        ptsTo (sp0 + 0x160#64) .full (leBytes128 fl10 ++ leBytes128 fl11) ∗
        ptsTo (sp0 + 0x180#64) .full (leBytes128 fl12 ++ leBytes128 fl13) ∗
        ptsTo (sp0 + 0x1a0#64) .full (leBytes128 fl14 ++ leBytes128 fl15) ∗
        ptsTo (sp0 + 0x1c0#64) .full (leBytes128 fl16 ++ leBytes128 fl17) ∗
        ptsTo (sp0 + 0x1e0#64) .full (leBytes128 fl18 ++ leBytes128 fl19) ∗
        ptsTo (sp0 + 0x200#64) .full (leBytes128 fl20 ++ leBytes128 fl21) ∗
        ptsTo (sp0 + 0x220#64) .full (leBytes128 fl22 ++ leBytes128 fl23) ∗
        ptsTo (sp0 + 0x240#64) .full (leBytes128 fl24)) =
      ptsTo (sp0 + 0xc0#64) .full (packDualState sf0 sf1) := by
    subst hfl0 hfl1 hfl2 hfl3 hfl4 hfl5 hfl6 hfl7 hfl8 hfl9 hfl10 hfl11 hfl12
      hfl13 hfl14 hfl15 hfl16 hfl17 hfl18 hfl19 hfl20 hfl21 hfl22 hfl23 hfl24
    rw [ptsTo_packDualState_eq_dualEvenSlots (sp0 + 0xc0#64)]
    unfold dualEvenSlots
    simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
  sep_rw [hfold_st]
  rcases hout with rfl | rfl
  · -- `outLen = 32`
    have hcall32 : Carbon.AbiCallOk onExit (pl.atomAddr squeeze2_136Atom.id)
        (CodeAtomLoaded squeeze2_136Atom pl) (squeeze2_136_32Spec .full sf0 sf1) :=
      squeeze2_136_32_atom_ok onExit pl .full sf0 sf1
    sym_call hcall32
    have hsq0 : keccakExtractPrefix 4 sf0 = shake256List 32 msg0 := by
      subst hsf0; exact extract4_eq_shake256_32 msg0
    have hsq1 : keccakExtractPrefix 4 sf1 = shake256List 32 msg1 := by
      subst hsf1; exact extract4_eq_shake256_32 msg1
    rw [hsq0, hsq1]
    sep_rw [
      ptsTo_to_uninit_len (sp0 + 0x8#64) (Carbon.length_leBytes64 32#64),
      ptsTo_to_uninit_len (sp0 + 0x80#64) (len_leBytes128_pair fl2 fl3),
      ptsTo_to_uninit_len (sp0 + 0xa0#64) (len_leBytes128_pair fl6 fl4),
      ptsTo_to_uninit_len (sp0 + 0xc0#64) (packDualState_length sf0 sf1)]
    sep_rw [uninit_merge_scratch176 sp0]
    have hfront_ep : ∀ (r_ep : MachineRegs),
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗ CodeAtomLoaded squeeze2_136Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_ep ∗ StackBelow sp0 96 ∗
          ptsTo out0 .full (shake256List 32 msg0) ∗ ptsTo out1 .full (shake256List 32 msg1) ∗
          ptsToUninit (sp0 + 0x8#64) 8 ∗ ptsToUninit (sp0 + 0x10#64) 128 ∗
          ptsToUninit (sp0 + 0x90#64) 48 ∗ ptsToUninit (sp0 + 0xc0#64) 400 ∗
          ptsToUninit (sp0 + 0x250#64) 136 ∗ ptsToUninit (sp0 + 0x2e0#64) 136) =
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗ CodeAtomLoaded squeeze2_136Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_ep ∗ StackBelow sp0 96 ∗
          ptsTo out0 .full (shake256List 32 msg0) ∗ ptsTo out1 .full (shake256List 32 msg1) ∗
          ptsToUninit (sp0 + 0x8#64) 8 ∗ ptsToUninit (sp0 + 0x10#64) 128 ∗
          ptsToUninit (sp0 + 0x90#64) 48 ∗ ptsToUninit (sp0 + 0xc0#64) 400 ∗
          ptsToUninit (sp0 + 0x250#64) 136 ∗ ptsToUninit (sp0 + 0x2e0#64) 136) := fun _ => rfl
    sep_rw [hfront_ep]
    exact hcont _ rfl
  · -- `outLen = 128`
    have hcall128 : Carbon.AbiCallOk onExit (pl.atomAddr squeeze2_136Atom.id)
        (CodeAtomLoaded squeeze2_136Atom pl) (squeeze2_136_128Spec .full sf0 sf1) :=
      squeeze2_136_128_atom_ok onExit pl .full sf0 sf1
    sym_call hcall128
    have hsq0 : keccakExtractPrefix 16 sf0 = shake256List 128 msg0 := by
      subst hsf0; exact extract16_eq_shake256_128 msg0
    have hsq1 : keccakExtractPrefix 16 sf1 = shake256List 128 msg1 := by
      subst hsf1; exact extract16_eq_shake256_128 msg1
    rw [hsq0, hsq1]
    sep_rw [
      ptsTo_to_uninit_len (sp0 + 0x8#64) (Carbon.length_leBytes64 128#64),
      ptsTo_to_uninit_len (sp0 + 0x80#64) (len_leBytes128_pair fl2 fl3),
      ptsTo_to_uninit_len (sp0 + 0xa0#64) (len_leBytes128_pair fl6 fl4),
      ptsTo_to_uninit_len (sp0 + 0xc0#64) (packDualState_length sf0 sf1)]
    sep_rw [uninit_merge_scratch176 sp0]
    have hfront_ep : ∀ (r_ep : MachineRegs),
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗ CodeAtomLoaded squeeze2_136Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_ep ∗ StackBelow sp0 96 ∗
          ptsTo out0 .full (shake256List 128 msg0) ∗ ptsTo out1 .full (shake256List 128 msg1) ∗
          ptsToUninit (sp0 + 0x8#64) 8 ∗ ptsToUninit (sp0 + 0x10#64) 128 ∗
          ptsToUninit (sp0 + 0x90#64) 48 ∗ ptsToUninit (sp0 + 0xc0#64) 400 ∗
          ptsToUninit (sp0 + 0x250#64) 136 ∗ ptsToUninit (sp0 + 0x2e0#64) 136) =
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗ CodeAtomLoaded squeeze2_136Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_ep ∗ StackBelow sp0 96 ∗
          ptsTo out0 .full (shake256List 128 msg0) ∗ ptsTo out1 .full (shake256List 128 msg1) ∗
          ptsToUninit (sp0 + 0x8#64) 8 ∗ ptsToUninit (sp0 + 0x10#64) 128 ∗
          ptsToUninit (sp0 + 0x90#64) 48 ∗ ptsToUninit (sp0 + 0xc0#64) 400 ∗
          ptsToUninit (sp0 + 0x250#64) 136 ∗ ptsToUninit (sp0 + 0x2e0#64) 136) := fun _ => rfl
    sep_rw [hfront_ep]
    exact hcont _ rfl

/-! ## 3. `Keccak-f[1600]` Loop 2 & Squeeze Tail (`+0x05e4 .. +0x0920`) -/

set_option maxHeartbeats 400000 in
private theorem keccak2_136_1f_l2_tail {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (sp0 out0 out1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) (r_cur : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hout : outLen = 32 ∨ outLen = 128) (hsp0_align : sp0.toNat % 16 = 0)
    (hrsp : r_cur.sp = sp0) (hx8 : r_cur.x8 = 0#64) (hx27' : r_cur.x27 = pl.atomAddr keccakRcAtom.id)
    (hx22 : r_cur.x22 = out0) (hx21 : r_cur.x21 = out1) (hx20 : r_cur.x20 = BitVec.ofNat 64 outLen)
    (hv9 : r_cur.simd.v9 = dualLane (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x1f#8 msg1)) 0)
    (hv18 : r_cur.simd.v18 = dualLane (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x1f#8 msg1)) 1)
    (hv30 : r_cur.simd.v30 = dualLane (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x1f#8 msg1)) 5)
    (hv11 : r_cur.simd.v11 = dualLane (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x1f#8 msg1)) 7)
    (hv24 : r_cur.simd.v24 = dualLane (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x1f#8 msg1)) 8)
    (hv14 : r_cur.simd.v14 = dualLane (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x1f#8 msg1)) 9)
    (hv25 : r_cur.simd.v25 = dualLane (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x1f#8 msg1)) 10)
    (hv21 : r_cur.simd.v21 = dualLane (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x1f#8 msg1)) 11)
    (hv20 : r_cur.simd.v20 = dualLane (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x1f#8 msg1)) 12)
    (hv17 : r_cur.simd.v17 = dualLane (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x1f#8 msg1)) 13)
    (hv15 : r_cur.simd.v15 = dualLane (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x1f#8 msg1)) 14)
    (hv28 : r_cur.simd.v28 = dualLane (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x1f#8 msg1)) 15)
    (hv27 : r_cur.simd.v27 = dualLane (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x1f#8 msg1)) 16)
    (hv23 : r_cur.simd.v23 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 17)
    (hv12 : r_cur.simd.v12 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 18)
    (hv2 : r_cur.simd.v2 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 19)
    (hv8 : r_cur.simd.v8 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 20)
    (hv29 : r_cur.simd.v29 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 21)
    (hv26 : r_cur.simd.v26 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 22)
    (hv3 : r_cur.simd.v3 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 23)
    (hv1 : r_cur.simd.v1 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 24)
    (hcont : ∀ r_ep : MachineRegs, r_ep.sp = sp0 →
      Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0x920#64)
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗ CodeAtomLoaded squeeze2_136Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_ep ∗ StackBelow sp0 96 ∗
          ptsTo out0 .full (shake256List outLen msg0) ∗ ptsTo out1 .full (shake256List outLen msg1) ∗
          ptsToUninit (sp0 + 0x8#64) 8 ∗ ptsToUninit (sp0 + 0x10#64) 128 ∗ ptsToUninit (sp0 + 0x90#64) 48 ∗
          ptsToUninit (sp0 + 0xc0#64) 400 ∗ ptsToUninit (sp0 + 0x250#64) 136 ∗ ptsToUninit (sp0 + 0x2e0#64) 136 ∗ R) post) :
    Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0x5e4#64)
      (CodeAtomLoaded keccak2_136_1fAtom pl ∗ CodeAtomLoaded squeeze2_136Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_cur ∗ StackBelow sp0 96 ∗
        ptsTo (sp0 + 0x8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
        permute136_1f_L2UninitStack sp0
          (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x1f#8 msg0))
          (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x1f#8 msg1)) ∗
        ptsToUninit (sp0 + 0xc0#64) 400 ∗ ptsToUninit (sp0 + 0x250#64) 136 ∗
        ptsToUninit (sp0 + 0x2e0#64) 136 ∗ ptsToUninit out0 outLen ∗ ptsToUninit out1 outLen ∗ R) post := by
  set s0 := keccakAbsorbPrefix 17 msg0 (msg0.length / 136)
  set s1 := keccakAbsorbPrefix 17 msg1 (msg1.length / 136)
  set blk0 := keccakLastBlock 136 0x1f#8 msg0
  set blk1 := keccakLastBlock 136 0x1f#8 msg1
  set sx0 := keccakXorBlock 17 s0 blk0
  set sx1 := keccakXorBlock 17 s1 blk1
  have hfront_perm :
      (CodeAtomLoaded keccak2_136_1fAtom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_cur ∗ permute136_1f_L2UninitStack sp0 sx0 sx1) =
      (CodeAtomLoaded keccak2_136_1fAtom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_cur ∗ permute136_1f_L2UninitStack sp0 sx0 sx1) := rfl
  sep_rw [hfront_perm]
  have hr : r_cur = permute136_1f_L2Regs pl r_cur 0 r_cur.x9 r_cur.pstate sx0 sx1
      r_cur.simd.v0 r_cur.simd.v4 r_cur.simd.v5 r_cur.simd.v6 r_cur.simd.v7 r_cur.simd.v10
      r_cur.simd.v13 r_cur.simd.v16 r_cur.simd.v19 r_cur.simd.v22 r_cur.simd.v31 := by
    cases r_cur with | mk _ _ _ _ _ _ _ _ r_x8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r_x27 _ _ _ r_sp _ _ r_simd =>
    cases r_simd
    dsimp only [permute136_1f_L2Regs, permute136_1f_L2Simd, sx0, sx1] at *
    subst hx8 hx27' hrsp hv9 hv18 hv30 hv11 hv24 hv14 hv25 hv21 hv20 hv17 hv15 hv28 hv27 hv23 hv12 hv2 hv8 hv29 hv26 hv3 hv1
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
  refine permute136_1f_L2_full_uninit r_cur r_cur.x9 r_cur.pstate sx0 sx1
    r_cur.simd.v0 r_cur.simd.v4 r_cur.simd.v5 r_cur.simd.v6 r_cur.simd.v7 r_cur.simd.v10
    r_cur.simd.v13 r_cur.simd.v16 r_cur.simd.v19 r_cur.simd.v22 r_cur.simd.v31
    _ (hrsp ▸ hsp0_align) ?_
  intro x9' pst' d0' d4' d5' d6' d7' d10' d13' d16' d19' d22' d31'
  rw [hrsp]
  have habs0 : keccakF1600 sx0 = keccakAbsorb 17 0x1f#8 msg0 :=
    (keccakAbsorb_eq_final (by decide : 0 < 17) 0x1f#8 msg0).symm
  have habs1 : keccakF1600 sx1 = keccakAbsorb 17 0x1f#8 msg1 :=
    (keccakAbsorb_eq_final (by decide : 0 < 17) 0x1f#8 msg1).symm
  rw [habs0, habs1]
  refine Reaches.mono_pre ?_
    (keccak2_136_1f_squeeze hpl onExit outLen sp0 out0 out1 msg0 msg1 r_cur x9' pst'
      d0' d4' d5' d6' d7' d10' d13' d16' d19' d22' d31' R post hout hsp0_align hrsp hx22 hx21 hx20 hcont)
  sep_frame

/-! ## 4. Post-Padding XOR (`+0x04c4 .. +0x05e4`) & Combined `keccak2_136_1f_post_pad` -/

private def segXor1f : Carbon.ObjLink.CodeAtom :=
  subAtom 101 (slice_atom_bytes%
    rINvNtNtCs47GgYOf4TGr_12libcrux_sha314generic_keccak7simd1287keccak2Kj88_Kh1f_ECsfhQiQHXAZCx_14libcrux_ml_kemAtom
    0x04c4 0x0120)

set_option maxRecDepth 16384 in
private theorem keccak2_136_1f_bytes_len : keccak2_136_1fAtom.bytes.length = 2404 := rfl

set_option maxRecDepth 16384 in
private theorem subslice_xor1f (pl : LinkPlacement) :
    CodeAtomLoaded keccak2_136_1fAtom pl ⊢
      CodeAtomLoaded segXor1f (shiftPl pl (pl.atomAddr keccak2_136_1fAtom.id + 0x04c4#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x04c4) (len := 0x0120) rfl
    (hbnd := by rw [keccak2_136_1f_bytes_len]; decide)

private theorem enter_xor1f {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {Rest : SepProp} {post : BitVec 64 → SepProp}
    (hstep : Reaches onExit
      ((shiftPl pl (pl.atomAddr keccak2_136_1fAtom.id + 0x04c4#64)).atomAddr segXor1f.id + 0#64)
      (CodeAtomLoaded segXor1f (shiftPl pl (pl.atomAddr keccak2_136_1fAtom.id + 0x04c4#64)) ∗
        CodeAtomLoaded keccak2_136_1fAtom pl ∗ Rest)
      post) :
    Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0x4c4#64)
      (CodeAtomLoaded keccak2_136_1fAtom pl ∗ Rest) post := by
  have hdup : CodeAtomLoaded keccak2_136_1fAtom pl ⊢
      CodeAtomLoaded segXor1f (shiftPl pl (pl.atomAddr keccak2_136_1fAtom.id + 0x04c4#64)) ∗
        CodeAtomLoaded keccak2_136_1fAtom pl :=
    Carbon.Entails.trans (Carbon.Entails.of_eq (Carbon.pers_dup _))
      (Carbon.sepConj_mono_left _ (subslice_xor1f pl))
  have hpc : (shiftPl pl (pl.atomAddr keccak2_136_1fAtom.id + 0x04c4#64)).atomAddr segXor1f.id + 0#64 =
      pl.atomAddr keccak2_136_1fAtom.id + 0x4c4#64 := by
    dsimp [shiftPl]; exact BitVec.add_zero _
  rw [← hpc]
  exact Reaches.mono_pre (Carbon.Entails.trans (Carbon.sepConj_mono_left Rest hdup)
    (Carbon.Entails.of_eq (Carbon.sepConj_assoc _ _ _))) hstep

private theorem exit_xor1f {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (hnext : Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0x5e4#64) P post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr keccak2_136_1fAtom.id + 0x04c4#64)).atomAddr segXor1f.id + 0x120#64)
      (CodeAtomLoaded segXor1f (shiftPl pl (pl.atomAddr keccak2_136_1fAtom.id + 0x04c4#64)) ∗ P)
      post := by
  have hpc : (shiftPl pl (pl.atomAddr keccak2_136_1fAtom.id + 0x04c4#64)).atomAddr segXor1f.id + 0x120#64 =
      pl.atomAddr keccak2_136_1fAtom.id + 0x5e4#64 := by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl
  rw [hpc]
  exact Reaches.mono_pre (by sep_cancel) hnext

private def xorMidStack1f (outLen : Nat) (sp0 out0 out1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) : SepProp :=
  let s0 := keccakAbsorbPrefix 17 msg0 (msg0.length / 136)
  let s1 := keccakAbsorbPrefix 17 msg1 (msg1.length / 136)
  let blk0 := keccakLastBlock 136 0x1f#8 msg0
  let blk1 := keccakLastBlock 136 0x1f#8 msg1
  let sx0 := keccakXorBlock 17 s0 blk0
  let sx1 := keccakXorBlock 17 s1 blk1
  StackBelow sp0 96 ∗ ptsTo (sp0 + 0x8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
  ptsToUninit (sp0 + 0x10#64) 112 ∗ ptsToUninit (sp0 + 0x80#64) 32 ∗
  ptsToUninit (sp0 + 0xa0#64) 16 ∗ ptsToUninit (sp0 + 0xb0#64) 16 ∗ ptsToUninit (sp0 + 0xc0#64) 32 ∗
  ptsTo (sp0 + 0xe0#64) .full (leBytes128 (dualLane sx0 sx1 2) ++ leBytes128 (dualLane sx0 sx1 3)) ∗
  ptsTo (sp0 + 0x100#64) .full (leBytes128 (dualLane sx0 sx1 4) ++ leBytes128 (dualLane sx0 sx1 5)) ∗
  ptsToUninit (sp0 + 0x120#64) 16 ∗ ptsToUninit (sp0 + 0x130#64) 16 ∗
  ptsTo (sp0 + 0x140#64) .full (leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp0 + 0x160#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp0 + 0x170#64) .full (leBytes128 (dualLane s0 s1 11) ++ leBytes128 (dualLane s0 s1 12)) ∗
  ptsTo (sp0 + 0x190#64) .full (leBytes128 (dualLane s0 s1 13) ++ leBytes128 (dualLane s0 s1 14)) ∗
  ptsTo (sp0 + 0x1b0#64) .full (leBytes128 (dualLane s0 s1 15) ++ leBytes128 (dualLane s0 s1 16)) ∗
  ptsToUninit (sp0 + 0x1d0#64) 32 ∗
  ptsTo (sp0 + 0x1f0#64) .full (leBytes128 (dualLane s0 s1 19) ++ leBytes128 (dualLane s0 s1 20)) ∗
  ptsToUninit (sp0 + 0x210#64) 32 ∗
  ptsTo (sp0 + 0x230#64) .full (leBytes128 (dualLane s0 s1 23) ++ leBytes128 (dualLane s0 s1 24)) ∗
  ptsToUninit (sp0 + 0x250#64) 32 ∗ ptsToUninit (sp0 + 0x270#64) 32 ∗ ptsToUninit (sp0 + 0x290#64) 32 ∗
  ptsTo (sp0 + 0x2b0#64) .full (Carbon.Pure.readSlice blk0 96 32) ∗
  ptsTo (sp0 + 0x2d0#64) .full (Carbon.Pure.readSlice blk0 128 8) ∗
  ptsToUninit (sp0 + 0x2e0#64) 32 ∗ ptsToUninit (sp0 + 0x300#64) 32 ∗ ptsToUninit (sp0 + 0x320#64) 32 ∗
  ptsTo (sp0 + 0x340#64) .full (Carbon.Pure.readSlice blk1 96 32) ∗
  ptsTo (sp0 + 0x360#64) .full (Carbon.Pure.readSlice blk1 128 8) ∗
  ptsToUninit out0 outLen ∗ ptsToUninit out1 outLen

set_option maxHeartbeats 400000 in
private theorem keccak2_136_1f_xor_tail {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (sp0 out0 out1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) (r_cur : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hout : outLen = 32 ∨ outLen = 128) (hsp0_align : sp0.toNat % 16 = 0)
    (hsp : r_cur.sp = sp0) (hx8 : r_cur.x8 = sp0 + 0x360#64)
    (hx20 : r_cur.x20 = BitVec.ofNat 64 outLen) (hx21 : r_cur.x21 = out1) (hx22 : r_cur.x22 = out0)
    (hx27 : r_cur.x27 = pl.atomAddr keccakRcAtom.id) (hx29 : r_cur.x29 = sp0 + 0x3b0#64)
    (hv0 : r_cur.simd.v0 = Carbon.evalSimdPermuteVal true 3#2 7#3
      (Arm64.word128OfBytesLE (Carbon.Pure.readSlice (keccakLastBlock 136 0x1f#8 msg0) 64 32) 0)
      (Arm64.word128OfBytesLE (Carbon.Pure.readSlice (keccakLastBlock 136 0x1f#8 msg1) 64 32) 0))
    (hv2 : r_cur.simd.v2 = dualLane (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x1f#8 msg1)) 6)
    (hv3 : r_cur.simd.v3 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 7)
    (hv5 : r_cur.simd.v5 = Carbon.evalSimdPermuteVal true 3#2 7#3
      (Arm64.word128OfBytesLE (Carbon.Pure.readSlice (keccakLastBlock 136 0x1f#8 msg0) 32 32) 16)
      (Arm64.word128OfBytesLE (Carbon.Pure.readSlice (keccakLastBlock 136 0x1f#8 msg1) 32 32) 16))
    (hv7 : r_cur.simd.v7 = Arm64.word128OfBytesLE (Carbon.Pure.readSlice (keccakLastBlock 136 0x1f#8 msg0) 64 32) 16)
    (hv9 : r_cur.simd.v9 = dualLane (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x1f#8 msg1)) 0)
    (hv12 : r_cur.simd.v12 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 18)
    (hv16 : r_cur.simd.v16 = Arm64.word128OfBytesLE (Carbon.Pure.readSlice (keccakLastBlock 136 0x1f#8 msg1) 64 32) 16)
    (hv17 : r_cur.simd.v17 = Carbon.evalSimdPermuteVal true 3#2 3#3
      (Arm64.word128OfBytesLE (Carbon.Pure.readSlice (keccakLastBlock 136 0x1f#8 msg0) 64 32) 0)
      (Arm64.word128OfBytesLE (Carbon.Pure.readSlice (keccakLastBlock 136 0x1f#8 msg1) 64 32) 0))
    (hv18 : r_cur.simd.v18 = dualLane (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) (keccakLastBlock 136 0x1f#8 msg1)) 1)
    (hv23 : r_cur.simd.v23 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 17)
    (hv26 : r_cur.simd.v26 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 22)
    (hv29 : r_cur.simd.v29 = dualLane (keccakAbsorbPrefix 17 msg0 (msg0.length / 136)) (keccakAbsorbPrefix 17 msg1 (msg1.length / 136)) 21)
    (hcont : ∀ r_ep : MachineRegs, r_ep.sp = sp0 →
      Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0x920#64)
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗ CodeAtomLoaded squeeze2_136Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_ep ∗ StackBelow sp0 96 ∗
          ptsTo out0 .full (shake256List outLen msg0) ∗ ptsTo out1 .full (shake256List outLen msg1) ∗
          ptsToUninit (sp0 + 0x8#64) 8 ∗ ptsToUninit (sp0 + 0x10#64) 128 ∗ ptsToUninit (sp0 + 0x90#64) 48 ∗
          ptsToUninit (sp0 + 0xc0#64) 400 ∗ ptsToUninit (sp0 + 0x250#64) 136 ∗ ptsToUninit (sp0 + 0x2e0#64) 136 ∗ R) post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr keccak2_136_1fAtom.id + 0x04c4#64)).atomAddr segXor1f.id + 0x94#64)
      (CodeAtomLoaded segXor1f (shiftPl pl (pl.atomAddr keccak2_136_1fAtom.id + 0x04c4#64)) ∗
        CodeAtomLoaded keccak2_136_1fAtom pl ∗ CodeAtomLoaded squeeze2_136Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_cur ∗
        xorMidStack1f outLen sp0 out0 out1 msg0 msg1 ∗ R) post := by
  have _ := hsp0_align
  dsimp only [xorMidStack1f]
  cases r_cur with
  | mk _ _ _ _ _ _ _ _ r_x8 _ _ _ _ _ _ _ _ _ _ _ r_x20 r_x21 r_x22 _ _ _ _ r_x27 _ r_x29 _ r_sp _ _ r_simd =>
  cases r_simd with
  | mk r_v0 _ r_v2 r_v3 _ r_v5 _ r_v7 _ r_v9 _ _ r_v12 _ _ _ r_v16 r_v17 r_v18 _ _ _ _ r_v23 _ _ r_v26 _ _ r_v29 _ _ =>
  dsimp only at hsp hx8 hx20 hx21 hx22 hx27 hx29 hv0 hv2 hv3 hv5 hv7 hv9 hv12 hv16 hv17 hv18 hv23 hv26 hv29
  subst r_sp r_x8 r_x20 r_x21 r_x22 r_x27 r_x29 r_v0 r_v2 r_v3 r_v5 r_v7 r_v9 r_v12 r_v16 r_v17 r_v18 r_v23 r_v26 r_v29
  set s0 := keccakAbsorbPrefix 17 msg0 (msg0.length / 136)
  set s1 := keccakAbsorbPrefix 17 msg1 (msg1.length / 136)
  generalize hxl0 : dualLane (keccakXorBlock 17 s0 (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 s1 (keccakLastBlock 136 0x1f#8 msg1)) 0 = xl0
  generalize hxl1 : dualLane (keccakXorBlock 17 s0 (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 s1 (keccakLastBlock 136 0x1f#8 msg1)) 1 = xl1
  generalize hxl2 : dualLane (keccakXorBlock 17 s0 (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 s1 (keccakLastBlock 136 0x1f#8 msg1)) 2 = xl2
  generalize hxl3 : dualLane (keccakXorBlock 17 s0 (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 s1 (keccakLastBlock 136 0x1f#8 msg1)) 3 = xl3
  generalize hxl4 : dualLane (keccakXorBlock 17 s0 (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 s1 (keccakLastBlock 136 0x1f#8 msg1)) 4 = xl4
  generalize hxl5 : dualLane (keccakXorBlock 17 s0 (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 s1 (keccakLastBlock 136 0x1f#8 msg1)) 5 = xl5
  generalize hxl6 : dualLane (keccakXorBlock 17 s0 (keccakLastBlock 136 0x1f#8 msg0)) (keccakXorBlock 17 s1 (keccakLastBlock 136 0x1f#8 msg1)) 6 = xl6
  generalize hsl7 : dualLane s0 s1 7 = sl7; generalize hsl8 : dualLane s0 s1 8 = sl8
  generalize hsl9 : dualLane s0 s1 9 = sl9; generalize hsl10 : dualLane s0 s1 10 = sl10
  generalize hsl11 : dualLane s0 s1 11 = sl11; generalize hsl12 : dualLane s0 s1 12 = sl12
  generalize hsl13 : dualLane s0 s1 13 = sl13; generalize hsl14 : dualLane s0 s1 14 = sl14
  generalize hsl15 : dualLane s0 s1 15 = sl15; generalize hsl16 : dualLane s0 s1 16 = sl16
  generalize hsl17 : dualLane s0 s1 17 = sl17; generalize hsl18 : dualLane s0 s1 18 = sl18
  generalize hsl19 : dualLane s0 s1 19 = sl19; generalize hsl20 : dualLane s0 s1 20 = sl20
  generalize hsl21 : dualLane s0 s1 21 = sl21; generalize hsl22 : dualLane s0 s1 22 = sl22
  generalize hsl23 : dualLane s0 s1 23 = sl23; generalize hsl24 : dualLane s0 s1 24 = sl24
  let deadSpec : SepProp :=
    CodeAtomLoaded keccak2_136_1fAtom pl ∗ CodeAtomLoaded squeeze2_136Atom pl ∗
    RODataAtomLoaded keccakRcAtom pl ∗ StackBelow sp0 96 ∗
    ptsTo (sp0 + 0x8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
    ptsToUninit (sp0 + 0x10#64) 112 ∗ ptsToUninit (sp0 + 0xc0#64) 32 ∗
    ptsToUninit (sp0 + 0x130#64) 16 ∗ ptsToUninit (sp0 + 0x1d0#64) 32 ∗
    ptsToUninit (sp0 + 0x210#64) 32 ∗ ptsToUninit (sp0 + 0x250#64) 32 ∗
    ptsToUninit (sp0 + 0x270#64) 32 ∗ ptsToUninit (sp0 + 0x290#64) 32 ∗
    ptsToUninit (sp0 + 0x2e0#64) 32 ∗ ptsToUninit (sp0 + 0x300#64) 32 ∗
    ptsToUninit (sp0 + 0x320#64) 32 ∗ ptsToUninit out0 outLen ∗ ptsToUninit out1 outLen
  have hgrp :
      (CodeAtomLoaded keccak2_136_1fAtom pl ∗ CodeAtomLoaded squeeze2_136Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗ StackBelow sp0 96 ∗
        ptsTo (sp0 + 0x8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
        ptsToUninit (sp0 + 0x10#64) 112 ∗ ptsToUninit (sp0 + 0xc0#64) 32 ∗
        ptsToUninit (sp0 + 0x130#64) 16 ∗ ptsToUninit (sp0 + 0x1d0#64) 32 ∗
        ptsToUninit (sp0 + 0x210#64) 32 ∗ ptsToUninit (sp0 + 0x250#64) 32 ∗
        ptsToUninit (sp0 + 0x270#64) 32 ∗ ptsToUninit (sp0 + 0x290#64) 32 ∗
        ptsToUninit (sp0 + 0x2e0#64) 32 ∗ ptsToUninit (sp0 + 0x300#64) 32 ∗
        ptsToUninit (sp0 + 0x320#64) 32 ∗ ptsToUninit out0 outLen ∗ ptsToUninit out1 outLen) =
      deadSpec := rfl
  sep_rw [hgrp]
  generalize hDead : deadSpec = deadFrame
  mlkem_chunk_steps (latch := false) to 0x120
  subst hDead
  dsimp only [deadSpec]
  try simp only [readSlice_readSlice_zero]
  set blk0 := keccakLastBlock 136 0x1f#8 msg0
  set blk1 := keccakLastBlock 136 0x1f#8 msg1
  set sx0 := keccakXorBlock 17 s0 blk0
  set sx1 := keccakXorBlock 17 s1 blk1
  sep_rw [
    ptsTo_to_uninit_len (sp0 + 0xe0#64) (len_leBytes128_pair xl2 xl3),
    ptsTo_to_uninit_len (sp0 + 0x100#64) (len_leBytes128_pair xl4 xl5),
    ptsTo_to_uninit_len (sp0 + 0x120#64) (Carbon.length_leBytes128 xl6),
    ptsTo_to_uninit_len (sp0 + 0x140#64) (len_leBytes128_pair sl8 sl9),
    ptsTo_to_uninit_len (sp0 + 0x160#64) (Carbon.length_leBytes128 sl10),
    ptsTo_to_uninit_len (sp0 + 0x170#64) (len_leBytes128_pair sl11 sl12),
    ptsTo_to_uninit_len (sp0 + 0x190#64) (len_leBytes128_pair sl13 sl14),
    ptsTo_to_uninit_len (sp0 + 0x1b0#64) (len_leBytes128_pair sl15 sl16),
    ptsTo_to_uninit_len (sp0 + 0x1f0#64) (len_leBytes128_pair sl19 sl20),
    ptsTo_to_uninit_len (sp0 + 0x230#64) (len_leBytes128_pair sl23 sl24),
    ptsTo_to_uninit_len (sp0 + 0x2b0#64) (bs := Carbon.Pure.readSlice blk0 96 32) (n := 32) (by simp [blk0]),
    ptsTo_to_uninit_len (sp0 + 0x2d0#64) (bs := Carbon.Pure.readSlice blk0 128 8) (n := 8) (by simp [blk0]),
    ptsTo_to_uninit_len (sp0 + 0x340#64) (bs := Carbon.Pure.readSlice blk1 96 32) (n := 32) (by simp [blk1]),
    ptsTo_to_uninit_len (sp0 + 0x360#64) (bs := Carbon.Pure.readSlice blk1 128 8) (n := 8) (by simp [blk1])]
  sep_rw [uninit_merge_state400 sp0, uninit_merge_136 (sp0 + 0x250#64), uninit_merge_136 (sp0 + 0x2e0#64)]
  sep_rw [← ptsTo48_16_32_eq_32_16 (sp0 + 0x80#64) xl2 xl3 xl6]
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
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
      (ptsToUninit (sp0 + 0x10#64) 112 ∗
        ptsTo (sp0 + 0x80#64) .full (leBytes128 (dualLane sx0 sx1 2)) ∗
        ptsTo (sp0 + 0x90#64) .full (leBytes128 (dualLane sx0 sx1 3) ++ leBytes128 (dualLane sx0 sx1 6)) ∗
        ptsTo (sp0 + 0xb0#64) .full (leBytes128 (dualLane sx0 sx1 4))) =
      permute136_1f_L2UninitStack sp0 sx0 sx1 := rfl
  sep_rw [hfold_ust]
  let plSeg := shiftPl pl (pl.atomAddr keccak2_136_1fAtom.id + 0x04c4#64)
  have hfront_tail : ∀ (r_cur : MachineRegs),
      (CodeAtomLoaded segXor1f plSeg ∗ CodeAtomLoaded keccak2_136_1fAtom pl ∗
        CodeAtomLoaded squeeze2_136Atom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_cur ∗
        StackBelow sp0 96 ∗ ptsTo (sp0 + 0x8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
        permute136_1f_L2UninitStack sp0 sx0 sx1 ∗ ptsToUninit (sp0 + 0xc0#64) 400 ∗
        ptsToUninit (sp0 + 0x250#64) 136 ∗ ptsToUninit (sp0 + 0x2e0#64) 136 ∗
        ptsToUninit out0 outLen ∗ ptsToUninit out1 outLen) =
      (CodeAtomLoaded segXor1f plSeg ∗ CodeAtomLoaded keccak2_136_1fAtom pl ∗
        CodeAtomLoaded squeeze2_136Atom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_cur ∗
        StackBelow sp0 96 ∗ ptsTo (sp0 + 0x8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
        permute136_1f_L2UninitStack sp0 sx0 sx1 ∗ ptsToUninit (sp0 + 0xc0#64) 400 ∗
        ptsToUninit (sp0 + 0x250#64) 136 ∗ ptsToUninit (sp0 + 0x2e0#64) 136 ∗
        ptsToUninit out0 outLen ∗ ptsToUninit out1 outLen) := fun _ => rfl
  sep_rw [hfront_tail]
  try simp only [Carbon.sepConj_assoc]
  refine exit_xor1f ?_
  exact keccak2_136_1f_l2_tail hpl onExit outLen sp0 out0 out1 msg0 msg1 _ R post hout hsp0_align
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl hcont

set_option maxHeartbeats 400000 in
theorem keccak2_136_1f_post_pad {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (outLen : Nat) (sp0 out0 out1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) (r_mid : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hout : outLen = 32 ∨ outLen = 128) (hsp0_align : sp0.toNat % 16 = 0)
    (hpad1_bnd : (sp0 + 0x2e0#64).toNat + 136 ≤ 2 ^ 64)
    (hsp : r_mid.sp = sp0) (hx29 : r_mid.x29 = sp0 + 0x3b0#64)
    (hx27 : r_mid.x27 = pl.atomAddr keccakRcAtom.id) (hx23 : r_mid.x23 = sp0 + 0x2e0#64)
    (hx22 : r_mid.x22 = out0) (hx21 : r_mid.x21 = out1) (hx20 : r_mid.x20 = BitVec.ofNat 64 outLen)
    (hcont : ∀ r_ep : MachineRegs, r_ep.sp = sp0 →
      Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0x920#64)
        (CodeAtomLoaded keccak2_136_1fAtom pl ∗ CodeAtomLoaded squeeze2_136Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_ep ∗ StackBelow sp0 96 ∗
          ptsTo out0 .full (shake256List outLen msg0) ∗ ptsTo out1 .full (shake256List outLen msg1) ∗
          ptsToUninit (sp0 + 0x8#64) 8 ∗ ptsToUninit (sp0 + 0x10#64) 128 ∗ ptsToUninit (sp0 + 0x90#64) 48 ∗
          ptsToUninit (sp0 + 0xc0#64) 400 ∗ ptsToUninit (sp0 + 0x250#64) 136 ∗ ptsToUninit (sp0 + 0x2e0#64) 136 ∗ R) post) :
    Reaches onExit (pl.atomAddr keccak2_136_1fAtom.id + 0x4c4#64)
      (CodeAtomLoaded keccak2_136_1fAtom pl ∗ CodeAtomLoaded squeeze2_136Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗ regsOwn r_mid ∗ StackBelow sp0 96 ∗
        ptsTo (sp0 + 0x8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
        ptsToUninit (sp0 + 0x10#64) 128 ∗ ptsToUninit (sp0 + 0x90#64) 48 ∗
        ptsTo (sp0 + 0xc0#64) .full
          (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
            (keccakAbsorbPrefix 17 msg1 (msg1.length / 136))) ∗
        ptsTo (sp0 + 0x250#64) .full (keccakLastBlock 136 0x1f#8 msg0) ∗
        ptsTo (sp0 + 0x2e0#64) .full
          (padPreLast 136 0x1f#8 (msg1.drop ((msg1.length / 136) * 136))) ∗
        ptsToUninit out0 outLen ∗ ptsToUninit out1 outLen ∗ R) post := by
  refine enter_xor1f ?_
  cases r_mid with
  | mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 r_x20 r_x21 r_x22 r_x23 x24 x25 x26 r_x27 x28 r_x29 x30 r_sp pst fpsr simd =>
  dsimp only at hsp hx29 hx27 hx23 hx22 hx21 hx20
  subst r_sp r_x29 r_x27 r_x23 r_x22 r_x21 r_x20
  set s0 := keccakAbsorbPrefix 17 msg0 (msg0.length / 136)
  set s1 := keccakAbsorbPrefix 17 msg1 (msg1.length / 136)
  sep_rw [ptsTo_packDualState_eq_dualMixedSlots1f (sp0 + 0xc0#64) s0 s1,
    blk136_slots (sp0 + 0x250#64) (keccakLastBlock 136 0x1f#8 msg0) (keccakLastBlock_length 136 0x1f#8 msg0),
    pad1_split136 (sp0 + 0x2e0#64) (by decide : (0x1f#8 : BitVec 8) &&& 0x80#8 = 0#8) msg1 hpad1_bnd]
  unfold dualMixedSlots1f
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
  let deadSpec1 : SepProp :=
    CodeAtomLoaded keccak2_136_1fAtom pl ∗ CodeAtomLoaded squeeze2_136Atom pl ∗
    RODataAtomLoaded keccakRcAtom pl ∗ StackBelow sp0 96 ∗
    ptsTo (sp0 + 0x8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
    ptsToUninit (sp0 + 0x10#64) 128 ∗ ptsToUninit (sp0 + 0x90#64) 48 ∗
    ptsTo (sp0 + 0x140#64) .full (leBytes128 sl8 ++ leBytes128 sl9) ∗ ptsTo (sp0 + 0x160#64) .full (leBytes128 sl10) ∗
    ptsTo (sp0 + 0x170#64) .full (leBytes128 sl11 ++ leBytes128 sl12) ∗ ptsTo (sp0 + 0x190#64) .full (leBytes128 sl13 ++ leBytes128 sl14) ∗
    ptsTo (sp0 + 0x1b0#64) .full (leBytes128 sl15 ++ leBytes128 sl16) ∗ ptsTo (sp0 + 0x1f0#64) .full (leBytes128 sl19 ++ leBytes128 sl20) ∗
    ptsTo (sp0 + 0x230#64) .full (leBytes128 sl23 ++ leBytes128 sl24) ∗
    ptsTo (sp0 + 0x2b0#64) .full (Carbon.Pure.readSlice (keccakLastBlock 136 0x1f#8 msg0) 96 32) ∗
    ptsTo (sp0 + 0x2d0#64) .full (Carbon.Pure.readSlice (keccakLastBlock 136 0x1f#8 msg0) 128 8) ∗
    ptsToUninit out0 outLen ∗ ptsToUninit out1 outLen
  have hgrp1 :
      (CodeAtomLoaded keccak2_136_1fAtom pl ∗ CodeAtomLoaded squeeze2_136Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗ StackBelow sp0 96 ∗
        ptsTo (sp0 + 0x8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
        ptsToUninit (sp0 + 0x10#64) 128 ∗ ptsToUninit (sp0 + 0x90#64) 48 ∗
        ptsTo (sp0 + 0x140#64) .full (leBytes128 sl8 ++ leBytes128 sl9) ∗ ptsTo (sp0 + 0x160#64) .full (leBytes128 sl10) ∗
        ptsTo (sp0 + 0x170#64) .full (leBytes128 sl11 ++ leBytes128 sl12) ∗ ptsTo (sp0 + 0x190#64) .full (leBytes128 sl13 ++ leBytes128 sl14) ∗
        ptsTo (sp0 + 0x1b0#64) .full (leBytes128 sl15 ++ leBytes128 sl16) ∗ ptsTo (sp0 + 0x1f0#64) .full (leBytes128 sl19 ++ leBytes128 sl20) ∗
        ptsTo (sp0 + 0x230#64) .full (leBytes128 sl23 ++ leBytes128 sl24) ∗
        ptsTo (sp0 + 0x2b0#64) .full (Carbon.Pure.readSlice (keccakLastBlock 136 0x1f#8 msg0) 96 32) ∗
        ptsTo (sp0 + 0x2d0#64) .full (Carbon.Pure.readSlice (keccakLastBlock 136 0x1f#8 msg0) 128 8) ∗
        ptsToUninit out0 outLen ∗ ptsToUninit out1 outLen) = deadSpec1 := rfl
  sep_rw [hgrp1]
  generalize hDead1 : deadSpec1 = deadFrame1
  mlkem_chunk_steps (latch := false) to 0x34
  simp only [truncate8_orr64_0x80]
  have hpad1_m8 := pad1_merge_last8 (sp0 + 0x2e0#64) (by decide : 8 ≤ 136)
    (by decide : (0x1f#8 : BitVec 8) &&& 0x80#8 = 0#8) msg1 hpad1_bnd
  simp only [Nat.reduceSub, Carbon.atomAddr_add_off_add, Nat.reduceAdd] at hpad1_m8
  sep_rw [hpad1_m8]
  mlkem_chunk_steps (latch := false) to 0x94
  subst hDead1
  dsimp only [deadSpec1]
  try simp only [readSlice_readSlice_zero]
  stack_frame split (sp0 + 0x10#64) [112, 16]
  stack_frame split (sp0 + 0x90#64) [16, 16, 16]
  have hm_80_90 : (ptsToUninit (sp0 + 0x80#64) 16 ∗ ptsToUninit (sp0 + 0x90#64) 16) = ptsToUninit (sp0 + 0x80#64) 32 := by
    have hm := ptsToUninit_merge_step (base := sp0 + 0x80#64) (m := 16) (n := 16) (by decide)
    rw [show (sp0 + 0x80#64) + 16#64 = sp0 + 0x90#64 by rw [BitVec.add_assoc]; rfl] at hm; exact hm
  sep_rw [hm_80_90]
  subst hsl0 hsl1 hsl2 hsl3 hsl4 hsl5 hsl6
  simp only [
    xor_zip1_lo_dualLane (by decide : 17 ≤ 25) s0 s1 (keccakLastBlock 136 0x1f#8 msg0) (keccakLastBlock 136 0x1f#8 msg1) 0 0 rfl (by decide),
    xor_zip2_lo_dualLane (by decide : 17 ≤ 25) s0 s1 (keccakLastBlock 136 0x1f#8 msg0) (keccakLastBlock 136 0x1f#8 msg1) 0 1 rfl (by decide),
    xor_zip1_hi_dualLane (by decide : 17 ≤ 25) s0 s1 (keccakLastBlock 136 0x1f#8 msg0) (keccakLastBlock 136 0x1f#8 msg1) 0 2 rfl (by decide),
    xor_zip2_hi_dualLane (by decide : 17 ≤ 25) s0 s1 (keccakLastBlock 136 0x1f#8 msg0) (keccakLastBlock 136 0x1f#8 msg1) 0 3 rfl (by decide),
    xor_zip1_lo_dualLane (by decide : 17 ≤ 25) s0 s1 (keccakLastBlock 136 0x1f#8 msg0) (keccakLastBlock 136 0x1f#8 msg1) 32 4 rfl (by decide),
    xor_zip2_lo_dualLane (by decide : 17 ≤ 25) s0 s1 (keccakLastBlock 136 0x1f#8 msg0) (keccakLastBlock 136 0x1f#8 msg1) 32 5 rfl (by decide),
    xor_zip1_hi_dualLane (by decide : 17 ≤ 25) s0 s1 (keccakLastBlock 136 0x1f#8 msg0) (keccakLastBlock 136 0x1f#8 msg1) 32 6 rfl (by decide)]
  sep_rw [ptsTo32_split16 (sp0 + 0x120#64) (dualLane s0 s1 6) sl7]
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
  set blk0 := keccakLastBlock 136 0x1f#8 msg0
  set blk1 := keccakLastBlock 136 0x1f#8 msg1
  set sx0 := keccakXorBlock 17 s0 blk0
  set sx1 := keccakXorBlock 17 s1 blk1
  sep_rw [
    ptsTo_to_uninit_len (sp0 + 0xc0#64) (len_leBytes128_pair (dualLane sx0 sx1 0) (dualLane sx0 sx1 1)),
    ptsTo_to_uninit_len (sp0 + 0x120#64) (Carbon.length_leBytes128 (dualLane s0 s1 6)),
    ptsTo_to_uninit_len (sp0 + 0x130#64) (Carbon.length_leBytes128 sl7),
    ptsTo_to_uninit_len (sp0 + 0x1d0#64) (len_leBytes128_pair sl17 sl18),
    ptsTo_to_uninit_len (sp0 + 0x210#64) (len_leBytes128_pair sl21 sl22),
    ptsTo_to_uninit_len (sp0 + 0x250#64) (bs := Carbon.Pure.readSlice blk0 0 32) (n := 32) (by simp [blk0]),
    ptsTo_to_uninit_len (sp0 + 0x270#64) (bs := Carbon.Pure.readSlice blk0 32 32) (n := 32) (by simp [blk0]),
    ptsTo_to_uninit_len (sp0 + 0x290#64) (bs := Carbon.Pure.readSlice blk0 64 32) (n := 32) (by simp [blk0]),
    ptsTo_to_uninit_len (sp0 + 0x2e0#64) (bs := Carbon.Pure.readSlice blk1 0 32) (n := 32) (by simp [blk1]),
    ptsTo_to_uninit_len (sp0 + 0x300#64) (bs := Carbon.Pure.readSlice blk1 32 32) (n := 32) (by simp [blk1]),
    ptsTo_to_uninit_len (sp0 + 0x320#64) (bs := Carbon.Pure.readSlice blk1 64 32) (n := 32) (by simp [blk1])]
  subst hsl7 hsl8 hsl9 hsl10 hsl11 hsl12 hsl13 hsl14 hsl15 hsl16 hsl17 hsl18 hsl19 hsl20 hsl21 hsl22 hsl23 hsl24
  have hfold_mid :
      (StackBelow sp0 96 ∗ ptsTo (sp0 + 0x8#64) .full (leBytes64 (BitVec.ofNat 64 outLen)) ∗
        ptsToUninit (sp0 + 0x10#64) 112 ∗ ptsToUninit (sp0 + 0x80#64) 32 ∗
        ptsToUninit (sp0 + 0xa0#64) 16 ∗ ptsToUninit (sp0 + 0xb0#64) 16 ∗ ptsToUninit (sp0 + 0xc0#64) 32 ∗
        ptsTo (sp0 + 0xe0#64) .full (leBytes128 (dualLane sx0 sx1 2) ++ leBytes128 (dualLane sx0 sx1 3)) ∗
        ptsTo (sp0 + 0x100#64) .full (leBytes128 (dualLane sx0 sx1 4) ++ leBytes128 (dualLane sx0 sx1 5)) ∗
        ptsToUninit (sp0 + 0x120#64) 16 ∗ ptsToUninit (sp0 + 0x130#64) 16 ∗
        ptsTo (sp0 + 0x140#64) .full (leBytes128 (dualLane s0 s1 8) ++ leBytes128 (dualLane s0 s1 9)) ∗
        ptsTo (sp0 + 0x160#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
        ptsTo (sp0 + 0x170#64) .full (leBytes128 (dualLane s0 s1 11) ++ leBytes128 (dualLane s0 s1 12)) ∗
        ptsTo (sp0 + 0x190#64) .full (leBytes128 (dualLane s0 s1 13) ++ leBytes128 (dualLane s0 s1 14)) ∗
        ptsTo (sp0 + 0x1b0#64) .full (leBytes128 (dualLane s0 s1 15) ++ leBytes128 (dualLane s0 s1 16)) ∗
        ptsToUninit (sp0 + 0x1d0#64) 32 ∗
        ptsTo (sp0 + 0x1f0#64) .full (leBytes128 (dualLane s0 s1 19) ++ leBytes128 (dualLane s0 s1 20)) ∗
        ptsToUninit (sp0 + 0x210#64) 32 ∗
        ptsTo (sp0 + 0x230#64) .full (leBytes128 (dualLane s0 s1 23) ++ leBytes128 (dualLane s0 s1 24)) ∗
        ptsToUninit (sp0 + 0x250#64) 32 ∗ ptsToUninit (sp0 + 0x270#64) 32 ∗ ptsToUninit (sp0 + 0x290#64) 32 ∗
        ptsTo (sp0 + 0x2b0#64) .full (Carbon.Pure.readSlice blk0 96 32) ∗
        ptsTo (sp0 + 0x2d0#64) .full (Carbon.Pure.readSlice blk0 128 8) ∗
        ptsToUninit (sp0 + 0x2e0#64) 32 ∗ ptsToUninit (sp0 + 0x300#64) 32 ∗ ptsToUninit (sp0 + 0x320#64) 32 ∗
        ptsTo (sp0 + 0x340#64) .full (Carbon.Pure.readSlice blk1 96 32) ∗
        ptsTo (sp0 + 0x360#64) .full (Carbon.Pure.readSlice blk1 128 8) ∗
        ptsToUninit out0 outLen ∗ ptsToUninit out1 outLen) =
      xorMidStack1f outLen sp0 out0 out1 msg0 msg1 := rfl
  sep_rw [hfold_mid]
  let plSeg := shiftPl pl (pl.atomAddr keccak2_136_1fAtom.id + 0x04c4#64)
  have hfront_mid : ∀ (r_cur : MachineRegs),
      (CodeAtomLoaded segXor1f plSeg ∗ CodeAtomLoaded keccak2_136_1fAtom pl ∗
        CodeAtomLoaded squeeze2_136Atom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_cur ∗ xorMidStack1f outLen sp0 out0 out1 msg0 msg1) =
      (CodeAtomLoaded segXor1f plSeg ∗ CodeAtomLoaded keccak2_136_1fAtom pl ∗
        CodeAtomLoaded squeeze2_136Atom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_cur ∗ xorMidStack1f outLen sp0 out0 out1 msg0 msg1) := fun _ => rfl
  sep_rw [hfront_mid]
  try simp only [Carbon.sepConj_assoc]
  exact keccak2_136_1f_xor_tail hpl onExit outLen sp0 out0 out1 msg0 msg1 _ R post hout hsp0_align
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcont

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_1fPost
