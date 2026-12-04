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
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute72

/-!
# Post-Padding XOR, `Keccak-f[1600]`, & 64-Byte Squeeze for `keccak2<72, 0x06>` (`KeccakNeon72Post`)

Proves the `+0x0604 .. +0x0a30` post-padding phase (`keccak2_72_06_post_pad`) of `keccak2_72_06Atom`
together with shared stack-slot arithmetic and `ptsToUninit` helpers reused across the outer sponge
proofs (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Post

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Reaches MachineRegs
  regsOwn ptsTo ptsToUninit ptsTo_append ptsTo_uninit_of_full
  ptsToUninit_merge_step
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakZeroState unpackLane64 keccakF1600 keccakAbsorb sha3_512List
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64 pack2x64 lane64_pack2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (ext_lane64)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccak2_72_06Atom keccakRcAtom
  keccakXorBlock dualLane lane64_dualLane dualLane_zero leBytes128_pack2x64
  zip1_2d_pack zip2_2d_pack
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  keccakLastBlock keccakLastBlock_length
  keccakAbsorbPrefix_zero keccakAbsorb_eq_final sha3_512List_eq_extract8
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  dualLane_keccakXorBlock_ge
  xor_zip1_lo_dualLane xor_zip2_lo_dualLane xor_zip1_hi_dualLane xor_zip2_hi_dualLane
  xor_ld1_slice8_dualLane
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad2 (
  padPreLast pad_pre_strb pad_after_strb_merge
  blk72_slots pad1_split72 pad1_merge_last8
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute72 (
  permute72Simd permute72Regs permute72Stack permute72_full
)

/-! ## 1. Reusable Stack-Slot Arithmetic, Padding Offset, & `ptsToUninit` Helpers -/

theorem sp_slot_bound {sp : BitVec 64} {frame off len : Nat}
    (hframe : frame ≤ sp.toNat) (hsmall : frame < 2 ^ 64) (hoff : off + len ≤ frame) :
    ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hsp_lt := sp.isLt
  have hsub : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
    rw [BitVec.toNat_sub_of_le]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall]
    · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall]
      exact hframe
  have hadd : ((sp - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat =
      sp.toNat - frame + off := by
    rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem pad_pre_strb_off (sp0 : BitVec 64) (off : Nat) {rateBytes remLen : Nat}
    (hlt : remLen < rateBytes) (hbnd : (sp0 + BitVec.ofNat 64 off).toNat + rateBytes ≤ 2 ^ 64) :
    ptsTo ((sp0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 remLen) .full (List.replicate (rateBytes - remLen) 0#8) =
      (ptsTo (sp0 + BitVec.ofNat 64 (off + remLen)) .full [0#8] ∗
        ptsTo ((sp0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 (remLen + 1)) .full
          (List.replicate (rateBytes - 1 - remLen) 0#8)) := by
  rw [pad_pre_strb (sp0 + BitVec.ofNat 64 off) hlt hbnd,
    ← Carbon.bv64_add_ofNat_add sp0 off remLen]

theorem pad_after_strb_merge_off (sp0 : BitVec 64) (off : Nat) {rateBytes : Nat}
    (ds : BitVec 8) (rem : List (BitVec 8)) (hlt : rem.length < rateBytes)
    (hbnd : (sp0 + BitVec.ofNat 64 off).toNat + rateBytes ≤ 2 ^ 64) :
    (ptsTo (sp0 + BitVec.ofNat 64 off) .full rem ∗
      ptsTo (sp0 + BitVec.ofNat 64 (off + rem.length)) .full [ds] ∗
      ptsTo ((sp0 + BitVec.ofNat 64 off) + BitVec.ofNat 64 (rem.length + 1)) .full
        (List.replicate (rateBytes - 1 - rem.length) 0#8)) =
    ptsTo (sp0 + BitVec.ofNat 64 off) .full (padPreLast rateBytes ds rem) := by
  rw [← Carbon.bv64_add_ofNat_add sp0 off rem.length]
  exact pad_after_strb_merge (sp0 + BitVec.ofNat 64 off) ds rem hlt hbnd

theorem drop_lt72_eq {msg : List (BitVec 8)} (hlt : msg.length < 72) :
    msg.drop ((msg.length / 72) * 72) = msg := by
  rw [Nat.div_eq_of_lt hlt, Nat.zero_mul, List.drop_zero]

private theorem absorb9_of_lt72 {msg : List (BitVec 8)} (hlt : msg.length < 72) :
    keccakF1600 (keccakXorBlock 9 keccakZeroState (keccakLastBlock 72 0x06#8 msg)) =
      keccakAbsorb 9 0x06#8 msg := by
  rw [keccakAbsorb_eq_final (by decide : 0 < 9) 0x06#8 msg,
    show 8 * 9 = 72 from rfl, Nat.div_eq_of_lt hlt, keccakAbsorbPrefix_zero]

@[simp] theorem truncate8_orr64_0x80 (b : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b ||| 0x8000000080#64))).truncate 8 =
      b ||| 0x80#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

@[simp] theorem readSlice_readSlice_zero (bs : List (BitVec 8)) (off len : Nat) :
    Carbon.Pure.readSlice (Carbon.Pure.readSlice bs off len) 0 len =
      Carbon.Pure.readSlice bs off len := by
  simp [Carbon.Pure.readSlice]

@[simp] theorem readSlice_keccakLastBlock_length (r : Nat) (ds : BitVec 8)
    (msg : List (BitVec 8)) (off len : Nat) :
    (Carbon.Pure.readSlice (keccakLastBlock r ds msg) off len).length = min len (r - off) := by
  simp [Carbon.Pure.readSlice]

theorem ptsTo16_merge32 (base : BitVec 64) (a b : BitVec 128) :
    (ptsTo base .full (leBytes128 a) ∗ ptsTo (base + 16#64) .full (leBytes128 b)) =
      ptsTo base .full (leBytes128 a ++ leBytes128 b) := by
  rw [ptsTo_append (by simp), Carbon.length_leBytes128]

theorem ptsTo32_split16 (base : BitVec 64) (a b : BitVec 128) :
    ptsTo base .full (leBytes128 a ++ leBytes128 b) =
      (ptsTo base .full (leBytes128 a) ∗ ptsTo (base + 16#64) .full (leBytes128 b)) :=
  (ptsTo16_merge32 base a b).symm

theorem zero32_split16 (base : BitVec 64) :
    ptsTo base .full (leBytes128 0#128 ++ leBytes128 0#128) =
      (ptsTo base .full (leBytes128 0#128) ∗ ptsTo (base + 16#64) .full (leBytes128 0#128)) :=
  (ptsTo16_merge32 base 0#128 0#128).symm

theorem ptsTo_to_uninit_len (addr : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) :
    ptsTo addr .full bs ⊢ (|==> ptsToUninit addr n) := by
  subst hlen
  exact ptsTo_uninit_of_full addr bs

theorem len_leBytes128_pair (a b : BitVec 128) :
    (leBytes128 a ++ leBytes128 b).length = 32 := by simp

/-! ## 2. `keccak2<72, 0x06>` Zero-Scratch Layout & Post-Padding Execution -/

private theorem zero48_32_16_eq_16_32 (base : BitVec 64) :
    (ptsTo base .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0x20#64) .full (leBytes128 0#128)) =
    (ptsTo base .full (leBytes128 0#128) ∗
      ptsTo (base + 0x10#64) .full (leBytes128 0#128 ++ leBytes128 0#128)) := by
  rw [zero32_split16 base, Carbon.sepConj_assoc,
    show base + 0x20#64 = (base + 16#64) + 16#64 by simp [Carbon.atomAddr_add_off_add],
    ptsTo16_merge32 (base + 16#64) 0#128 0#128]

private theorem zero160_write_eq_read (base : BitVec 64) :
    (ptsTo base .full (leBytes128 0#128) ∗
      ptsTo (base + 0x10#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0x30#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0x50#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0x70#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0x90#64) .full (leBytes128 0#128)) =
    (ptsTo base .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0x20#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0x40#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0x60#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      ptsTo (base + 0x80#64) .full (leBytes128 0#128 ++ leBytes128 0#128)) := by
  rw [zero32_split16 (base + 0x10#64), zero32_split16 (base + 0x30#64),
    zero32_split16 (base + 0x50#64), zero32_split16 (base + 0x70#64)]
  rw [zero32_split16 base, zero32_split16 (base + 0x20#64),
    zero32_split16 (base + 0x40#64), zero32_split16 (base + 0x60#64),
    zero32_split16 (base + 0x80#64)]
  simp only [Carbon.atomAddr_add_off_add, Carbon.sepConj_assoc]

private theorem zip1_dualLanes_eq (s0 s1 : KeccakState) (i j : Nat) :
    leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 i) (dualLane s0 s1 j)) =
      unpackLane64 (s0.getD i 0#64) ++ unpackLane64 (s0.getD j 0#64) := by
  rw [zip1_2d_pack]
  have h : (pack2x64 fun l => if l.val = 0 then lane64 (dualLane s0 s1 i) ⟨0, by decide⟩
      else lane64 (dualLane s0 s1 j) ⟨0, by decide⟩) =
    (pack2x64 fun l => if l.val = 0 then s0.getD i 0#64 else s0.getD j 0#64) := by
    apply ext_lane64 <;> simp [lane64_pack2x64, lane64_dualLane]
  rw [h, leBytes128_pack2x64]

private theorem zip2_dualLanes_eq (s0 s1 : KeccakState) (i j : Nat) :
    leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 i) (dualLane s0 s1 j)) =
      unpackLane64 (s1.getD i 0#64) ++ unpackLane64 (s1.getD j 0#64) := by
  rw [zip2_2d_pack]
  have h : (pack2x64 fun l => if l.val = 0 then lane64 (dualLane s0 s1 i) ⟨1, by decide⟩
      else lane64 (dualLane s0 s1 j) ⟨1, by decide⟩) =
    (pack2x64 fun l => if l.val = 0 then s1.getD i 0#64 else s1.getD j 0#64) := by
    apply ext_lane64 <;> simp [lane64_pack2x64, lane64_dualLane]
  rw [h, leBytes128_pack2x64]

private theorem squeeze64_s0_sha3_512 (out0 : BitVec 64) (s1 : KeccakState) (msg0 : List (BitVec 8)) :
    (ptsTo out0 .full
        (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3
            (dualLane (keccakAbsorb 9 0x06#8 msg0) s1 0) (dualLane (keccakAbsorb 9 0x06#8 msg0) s1 1)) ++
          leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3
            (dualLane (keccakAbsorb 9 0x06#8 msg0) s1 2) (dualLane (keccakAbsorb 9 0x06#8 msg0) s1 3))) ∗
      ptsTo (out0 + 32#64) .full
        (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3
            (dualLane (keccakAbsorb 9 0x06#8 msg0) s1 4) (dualLane (keccakAbsorb 9 0x06#8 msg0) s1 5)) ++
          leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3
            (dualLane (keccakAbsorb 9 0x06#8 msg0) s1 6) (dualLane (keccakAbsorb 9 0x06#8 msg0) s1 7)))) =
    ptsTo out0 .full (sha3_512List msg0) := by
  set s0 := keccakAbsorb 9 0x06#8 msg0
  have hlen32 : ∀ a b : BitVec 128, (leBytes128 a ++ leBytes128 b).length = 32 := by intro a b; simp
  have ha : out0 + 32#64 =
      out0 + BitVec.ofNat 64
        (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 0) (dualLane s0 s1 1)) ++
          leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 2) (dualLane s0 s1 3))).length := by
    rw [hlen32]
  rw [ha, ← ptsTo_append (by rw [hlen32, hlen32]; omega), sha3_512List_eq_extract8 msg0]
  congr 1
  rw [zip1_dualLanes_eq, zip1_dualLanes_eq, zip1_dualLanes_eq, zip1_dualLanes_eq,
    show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp [s0, List.append_assoc]

private theorem squeeze64_s1_sha3_512 (out1 : BitVec 64) (s0 : KeccakState) (msg1 : List (BitVec 8)) :
    (ptsTo out1 .full
        (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3
            (dualLane s0 (keccakAbsorb 9 0x06#8 msg1) 0) (dualLane s0 (keccakAbsorb 9 0x06#8 msg1) 1)) ++
          leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3
            (dualLane s0 (keccakAbsorb 9 0x06#8 msg1) 2) (dualLane s0 (keccakAbsorb 9 0x06#8 msg1) 3))) ∗
      ptsTo (out1 + 32#64) .full
        (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3
            (dualLane s0 (keccakAbsorb 9 0x06#8 msg1) 4) (dualLane s0 (keccakAbsorb 9 0x06#8 msg1) 5)) ++
          leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3
            (dualLane s0 (keccakAbsorb 9 0x06#8 msg1) 6) (dualLane s0 (keccakAbsorb 9 0x06#8 msg1) 7)))) =
    ptsTo out1 .full (sha3_512List msg1) := by
  set s1 := keccakAbsorb 9 0x06#8 msg1
  have hlen32 : ∀ a b : BitVec 128, (leBytes128 a ++ leBytes128 b).length = 32 := by intro a b; simp
  have ha : out1 + 32#64 =
      out1 + BitVec.ofNat 64
        (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 0) (dualLane s0 s1 1)) ++
          leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 2) (dualLane s0 s1 3))).length := by
    rw [hlen32]
  rw [ha, ← ptsTo_append (by rw [hlen32, hlen32]; omega), sha3_512List_eq_extract8 msg1]
  congr 1
  rw [zip2_dualLanes_eq, zip2_dualLanes_eq, zip2_dualLanes_eq, zip2_dualLanes_eq,
    show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp [s1, List.append_assoc]

private theorem xor_zero_right_eq_dualLane9 (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off) (hidx : idx < 9) :
    Carbon.evalSimdPermuteVal true 3#2 3#3
        (Arm64.word128OfBytesLE (Carbon.Pure.readSlice blk0 off 32) 0)
        (Arm64.word128OfBytesLE (Carbon.Pure.readSlice blk1 off 32) 0) ^^^ 0#128 =
      dualLane (keccakXorBlock 9 keccakZeroState blk0) (keccakXorBlock 9 keccakZeroState blk1) idx := by
  rw [← dualLane_zero idx]
  exact xor_zip1_lo_dualLane (by decide) keccakZeroState keccakZeroState blk0 blk1 off idx hoff hidx

private theorem xor_zero_left_eq_dualLane9 (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off + 8) (hidx : idx < 9) :
    (0#128 : BitVec 128) ^^^
      Carbon.evalSimdPermuteVal true 3#2 7#3
        (Arm64.word128OfBytesLE (Carbon.Pure.readSlice blk0 off 32) 0)
        (Arm64.word128OfBytesLE (Carbon.Pure.readSlice blk1 off 32) 0) =
      dualLane (keccakXorBlock 9 keccakZeroState blk0) (keccakXorBlock 9 keccakZeroState blk1) idx := by
  rw [← dualLane_zero idx]
  exact xor_zip2_lo_dualLane (by decide) keccakZeroState keccakZeroState blk0 blk1 off idx hoff hidx

private theorem xor_zero_hi_right_eq_dualLane9 (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off + 16) (hidx : idx < 9) :
    Carbon.evalSimdPermuteVal true 3#2 3#3
        (Arm64.word128OfBytesLE (Carbon.Pure.readSlice blk0 off 32) 16)
        (Arm64.word128OfBytesLE (Carbon.Pure.readSlice blk1 off 32) 16) ^^^ 0#128 =
      dualLane (keccakXorBlock 9 keccakZeroState blk0) (keccakXorBlock 9 keccakZeroState blk1) idx := by
  rw [← dualLane_zero idx]
  exact xor_zip1_hi_dualLane (by decide) keccakZeroState keccakZeroState blk0 blk1 off idx hoff hidx

private theorem xor_zero_hi_left_eq_dualLane9 (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off + 24) (hidx : idx < 9) :
    (0#128 : BitVec 128) ^^^
      Carbon.evalSimdPermuteVal true 3#2 7#3
        (Arm64.word128OfBytesLE (Carbon.Pure.readSlice blk0 off 32) 16)
        (Arm64.word128OfBytesLE (Carbon.Pure.readSlice blk1 off 32) 16) =
      dualLane (keccakXorBlock 9 keccakZeroState blk0) (keccakXorBlock 9 keccakZeroState blk1) idx := by
  rw [← dualLane_zero idx]
  exact xor_zip2_hi_dualLane (by decide) keccakZeroState keccakZeroState blk0 blk1 off idx hoff hidx

private theorem xor_zero_ld1_eq_dualLane9 (blk0 blk1 : List (BitVec 8)) :
    Arm64.setSimdLane ((Arm64.word64OfBytesLE (Carbon.Pure.readSlice blk0 64 8) 0).zeroExtend 128) 64 1
        ((Arm64.word64OfBytesLE (Carbon.Pure.readSlice blk1 64 8) 0).zeroExtend 128) ^^^ 0#128 =
      dualLane (keccakXorBlock 9 keccakZeroState blk0) (keccakXorBlock 9 keccakZeroState blk1) 8 := by
  rw [← dualLane_zero 8]
  exact xor_ld1_slice8_dualLane (by decide) keccakZeroState keccakZeroState blk0 blk1 64 8 (by decide) (by decide)

private theorem zero_eq_cap_dualLane9 (blk0 blk1 : List (BitVec 8)) {idx : Nat}
    (hge : 9 ≤ idx) (h25 : idx < 25) :
    (0#128 : BitVec 128) =
      dualLane (keccakXorBlock 9 keccakZeroState blk0) (keccakXorBlock 9 keccakZeroState blk1) idx := by
  rw [← dualLane_zero idx]
  exact dualLane_keccakXorBlock_ge keccakZeroState keccakZeroState blk0 blk1 hge h25

@[expose] def zeroScratch72 (sp0 : BitVec 64) : SepProp :=
  ptsTo sp0 .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
  ptsTo (sp0 + 0x20#64) .full (leBytes128 0#128) ∗
  ptsTo (sp0 + 0x30#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
  ptsTo (sp0 + 0x50#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
  ptsTo (sp0 + 0x70#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
  ptsTo (sp0 + 0x90#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
  ptsTo (sp0 + 0xb0#64) .full (leBytes128 0#128) ∗
  ptsTo (sp0 + 0xc0#64) .full (leBytes128 0#128) ∗
  ptsTo (sp0 + 0xd0#64) .full (leBytes128 0#128) ∗
  ptsTo (sp0 + 0xe0#64) .full (leBytes128 0#128) ∗
  ptsTo (sp0 + 0xf0#64) .full (leBytes128 0#128) ∗
  ptsTo (sp0 + 0x100#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
  ptsTo (sp0 + 0x120#64) .full (leBytes128 0#128) ∗
  ptsTo (sp0 + 0x130#64) .full (leBytes128 0#128) ∗
  ptsTo (sp0 + 0x140#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
  ptsTo (sp0 + 0x160#64) .full (leBytes128 0#128) ∗
  ptsTo (sp0 + 0x170#64) .full (leBytes128 0#128) ∗
  ptsTo (sp0 + 0x180#64) .full (leBytes128 0#128)

private theorem uninit_merge_400 (sp0 : BitVec 64) :
    (ptsToUninit sp0 32 ∗
      ptsToUninit (sp0 + 0x20#64) 32 ∗
      ptsToUninit (sp0 + 0x40#64) 32 ∗
      ptsToUninit (sp0 + 0x60#64) 32 ∗
      ptsToUninit (sp0 + 0x80#64) 32 ∗
      ptsToUninit (sp0 + 0xa0#64) 16 ∗
      ptsToUninit (sp0 + 0xb0#64) 16 ∗
      ptsToUninit (sp0 + 0xc0#64) 16 ∗
      ptsToUninit (sp0 + 0xd0#64) 16 ∗
      ptsToUninit (sp0 + 0xe0#64) 16 ∗
      ptsToUninit (sp0 + 0xf0#64) 16 ∗
      ptsToUninit (sp0 + 0x100#64) 32 ∗
      ptsToUninit (sp0 + 0x120#64) 16 ∗
      ptsToUninit (sp0 + 0x130#64) 16 ∗
      ptsToUninit (sp0 + 0x140#64) 32 ∗
      ptsToUninit (sp0 + 0x160#64) 16 ∗
      ptsToUninit (sp0 + 0x170#64) 16 ∗
      ptsToUninit (sp0 + 0x180#64) 16) =
    ptsToUninit sp0 400 := by
  have hm : ∀ (a : BitVec 64) (m n : Nat), m + n ≤ 400 →
      (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) = ptsToUninit a (m + n) :=
    fun a m n h => ptsToUninit_merge_step (by omega)
  rw [← Carbon.sepConj_assoc, hm sp0 32 32 (by decide),
    ← Carbon.sepConj_assoc, hm sp0 64 32 (by decide),
    ← Carbon.sepConj_assoc, hm sp0 96 32 (by decide),
    ← Carbon.sepConj_assoc, hm sp0 128 32 (by decide),
    ← Carbon.sepConj_assoc, hm sp0 160 16 (by decide),
    ← Carbon.sepConj_assoc, hm sp0 176 16 (by decide),
    ← Carbon.sepConj_assoc, hm sp0 192 16 (by decide),
    ← Carbon.sepConj_assoc, hm sp0 208 16 (by decide),
    ← Carbon.sepConj_assoc, hm sp0 224 16 (by decide),
    ← Carbon.sepConj_assoc, hm sp0 240 16 (by decide),
    ← Carbon.sepConj_assoc, hm sp0 256 32 (by decide),
    ← Carbon.sepConj_assoc, hm sp0 288 16 (by decide),
    ← Carbon.sepConj_assoc, hm sp0 304 16 (by decide),
    ← Carbon.sepConj_assoc, hm sp0 320 32 (by decide),
    ← Carbon.sepConj_assoc, hm sp0 352 16 (by decide),
    ← Carbon.sepConj_assoc, hm sp0 368 16 (by decide),
    hm sp0 384 16 (by decide)]

theorem uninit_merge_72 (base : BitVec 64) :
    (ptsToUninit base 32 ∗ ptsToUninit (base + 32#64) 32 ∗ ptsToUninit (base + 64#64) 8) =
      ptsToUninit base 72 := by
  rw [← Carbon.sepConj_assoc, ptsToUninit_merge_step (m := 32) (n := 32) (by decide),
    ptsToUninit_merge_step (m := 64) (n := 8) (by decide)]

set_option maxHeartbeats 400000 in
private theorem keccak2_72_06_epilogue_squeeze {pl : LinkPlacement}
    (onExit : ProcessOutcome → Prop) (sp0 out0 out1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8))
    (wB0' wF0' w100' w110' w120' w140' w150' w160' w170' : BitVec 128)
    (r_sq : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0_align : sp0.toNat % 16 = 0)
    (hsp : r_sq.sp = sp0)
    (hx29 : r_sq.x29 = sp0 + 0x270#64)
    (hx20 : r_sq.x20 = out0)
    (hx19 : r_sq.x19 = out1)
    (hv18 : r_sq.simd.v18 = dualLane (keccakAbsorb 9 0x06#8 msg0) (keccakAbsorb 9 0x06#8 msg1) 0)
    (hv29 : r_sq.simd.v29 = dualLane (keccakAbsorb 9 0x06#8 msg0) (keccakAbsorb 9 0x06#8 msg1) 5)
    (hv20 : r_sq.simd.v20 = dualLane (keccakAbsorb 9 0x06#8 msg0) (keccakAbsorb 9 0x06#8 msg1) 7)
    (hcont : ∀ r_ep : MachineRegs, r_ep.sp = sp0 →
      Reaches onExit (pl.atomAddr keccak2_72_06Atom.id + 0xa30#64)
        (CodeAtomLoaded keccak2_72_06Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_ep ∗
          ptsTo out0 .full (sha3_512List msg0) ∗
          ptsTo out1 .full (sha3_512List msg1) ∗
          ptsToUninit sp0 400 ∗
          ptsToUninit (sp0 + 0x190#64) 72 ∗
          ptsToUninit (sp0 + 0x1e0#64) 72 ∗ R)
        post) :
    Reaches onExit (pl.atomAddr keccak2_72_06Atom.id + 0x9ec#64)
      (CodeAtomLoaded keccak2_72_06Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_sq ∗
        permute72Stack sp0 (keccakAbsorb 9 0x06#8 msg0) (keccakAbsorb 9 0x06#8 msg1)
          wB0' wF0' w100' w110' w120' w140' w150' w160' w170' ∗
        ptsTo sp0 .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x20#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x40#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x60#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x80#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0xa0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp0 + 0x190#64) .full (Carbon.Pure.readSlice (keccakLastBlock 72 0x06#8 msg0) 0 32) ∗
        ptsTo (sp0 + 0x1b0#64) .full (Carbon.Pure.readSlice (keccakLastBlock 72 0x06#8 msg0) 32 32) ∗
        ptsTo (sp0 + 0x1d0#64) .full (Carbon.Pure.readSlice (keccakLastBlock 72 0x06#8 msg0) 64 8) ∗
        ptsTo (sp0 + 0x1e0#64) .full (Carbon.Pure.readSlice (keccakLastBlock 72 0x06#8 msg1) 0 32) ∗
        ptsTo (sp0 + 0x200#64) .full (Carbon.Pure.readSlice (keccakLastBlock 72 0x06#8 msg1) 32 32) ∗
        ptsTo (sp0 + 0x220#64) .full (Carbon.Pure.readSlice (keccakLastBlock 72 0x06#8 msg1) 64 8) ∗
        ptsToUninit out0 64 ∗
        ptsToUninit out1 64 ∗ R)
      post := by
  generalize hsf0 : keccakAbsorb 9 0x06#8 msg0 = sf0 at hv18 hv29 hv20 ⊢
  generalize hsf1 : keccakAbsorb 9 0x06#8 msg1 = sf1 at hv18 hv29 hv20 ⊢
  unfold permute72Stack
  generalize hl0 : dualLane sf0 sf1 0 = vl0 at hv18 ⊢
  generalize hl1 : dualLane sf0 sf1 1 = vl1
  generalize hl2 : dualLane sf0 sf1 2 = vl2
  generalize hl3 : dualLane sf0 sf1 3 = vl3
  generalize hl4 : dualLane sf0 sf1 4 = vl4
  generalize hl5 : dualLane sf0 sf1 5 = vl5 at hv29 ⊢
  generalize hl6 : dualLane sf0 sf1 6 = vl6
  generalize hl7 : dualLane sf0 sf1 7 = vl7 at hv20 ⊢
  cases r_sq with
  | mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 r_x19 r_x20 x21 x22 x23 x24 x25 x26 x27 x28 r_x29 x30 r_sp pst fpsr r_simd =>
  cases r_simd with
  | mk v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 r_v18 v19 r_v20 v21 v22 v23 v24 v25 v26 v27 v28 r_v29 v30 v31 =>
  dsimp only at hsp hx29 hx20 hx19 hv18 hv29 hv20
  subst r_sp r_x29 r_x20 r_x19 r_v18 r_v29 r_v20
  set blk0 := keccakLastBlock 72 0x06#8 msg0
  set blk1 := keccakLastBlock 72 0x06#8 msg1
  sep_rw [ptsTo32_split16 (sp0 + 0xc0#64) vl1 vl6,
    ptsTo32_split16 (sp0 + 0x170#64) w170' vl4]
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
  stack_frame split out0 [32, 32]
  stack_frame split out1 [32, 32]
  mlkem_chunk_steps (latch := false) to 0xa30
  have hsq0 :
      (ptsTo out0 .full
          (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 vl0 vl1) ++
            leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 vl2 vl3)) ∗
        ptsTo (out0 + 32#64) .full
          (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 vl4 vl5) ++
            leBytes128 (Carbon.evalSimdPermuteVal true 3#2 3#3 vl6 vl7))) =
      ptsTo out0 .full (sha3_512List msg0) := by
    subst hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hsf0 hsf1
    exact squeeze64_s0_sha3_512 out0 (keccakAbsorb 9 0x06#8 msg1) msg0
  have hsq1 :
      (ptsTo out1 .full
          (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 vl0 vl1) ++
            leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 vl2 vl3)) ∗
        ptsTo (out1 + 32#64) .full
          (leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 vl4 vl5) ++
            leBytes128 (Carbon.evalSimdPermuteVal true 3#2 7#3 vl6 vl7))) =
      ptsTo out1 .full (sha3_512List msg1) := by
    subst hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hsf0 hsf1
    exact squeeze64_s1_sha3_512 out1 (keccakAbsorb 9 0x06#8 msg0) msg1
  sep_rw [hsq0, hsq1,
    ptsTo_to_uninit_len sp0 (len_leBytes128_pair 0#128 0#128),
    ptsTo_to_uninit_len (sp0 + 0x20#64) (len_leBytes128_pair 0#128 0#128),
    ptsTo_to_uninit_len (sp0 + 0x40#64) (len_leBytes128_pair 0#128 0#128),
    ptsTo_to_uninit_len (sp0 + 0x60#64) (len_leBytes128_pair 0#128 0#128),
    ptsTo_to_uninit_len (sp0 + 0x80#64) (len_leBytes128_pair 0#128 0#128),
    ptsTo_to_uninit_len (sp0 + 0xa0#64) (Carbon.length_leBytes128 0#128),
    ptsTo_to_uninit_len (sp0 + 0xb0#64) (Carbon.length_leBytes128 wB0'),
    ptsTo_to_uninit_len (sp0 + 0xc0#64) (Carbon.length_leBytes128 vl1),
    ptsTo_to_uninit_len (sp0 + 0xd0#64) (Carbon.length_leBytes128 vl6),
    ptsTo_to_uninit_len (sp0 + 0xe0#64) (Carbon.length_leBytes128 vl2),
    ptsTo_to_uninit_len (sp0 + 0xf0#64) (Carbon.length_leBytes128 wF0'),
    ptsTo_to_uninit_len (sp0 + 0x100#64) (len_leBytes128_pair w100' w110'),
    ptsTo_to_uninit_len (sp0 + 0x120#64) (Carbon.length_leBytes128 w120'),
    ptsTo_to_uninit_len (sp0 + 0x130#64) (Carbon.length_leBytes128 vl3),
    ptsTo_to_uninit_len (sp0 + 0x140#64) (len_leBytes128_pair w140' w150'),
    ptsTo_to_uninit_len (sp0 + 0x160#64) (Carbon.length_leBytes128 w160'),
    ptsTo_to_uninit_len (sp0 + 0x170#64) (Carbon.length_leBytes128 w170'),
    ptsTo_to_uninit_len (sp0 + 0x180#64) (Carbon.length_leBytes128 vl4),
    ptsTo_to_uninit_len (sp0 + 0x190#64) (bs := Carbon.Pure.readSlice blk0 0 32) (n := 32) (by simp [blk0]),
    ptsTo_to_uninit_len (sp0 + 0x1b0#64) (bs := Carbon.Pure.readSlice blk0 32 32) (n := 32) (by simp [blk0]),
    ptsTo_to_uninit_len (sp0 + 0x1d0#64) (bs := Carbon.Pure.readSlice blk0 64 8) (n := 8) (by simp [blk0]),
    ptsTo_to_uninit_len (sp0 + 0x1e0#64) (bs := Carbon.Pure.readSlice blk1 0 32) (n := 32) (by simp [blk1]),
    ptsTo_to_uninit_len (sp0 + 0x200#64) (bs := Carbon.Pure.readSlice blk1 32 32) (n := 32) (by simp [blk1]),
    ptsTo_to_uninit_len (sp0 + 0x220#64) (bs := Carbon.Pure.readSlice blk1 64 8) (n := 8) (by simp [blk1])]
  sep_rw [uninit_merge_400 sp0, uninit_merge_72 (sp0 + 0x190#64), uninit_merge_72 (sp0 + 0x1e0#64)]
  have hfront_ep : ∀ (r_cur : MachineRegs),
      (CodeAtomLoaded keccak2_72_06Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_cur ∗
        ptsTo out0 .full (sha3_512List msg0) ∗
        ptsTo out1 .full (sha3_512List msg1) ∗
        ptsToUninit sp0 400 ∗
        ptsToUninit (sp0 + 0x190#64) 72 ∗
        ptsToUninit (sp0 + 0x1e0#64) 72) =
      (CodeAtomLoaded keccak2_72_06Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_cur ∗
        ptsTo out0 .full (sha3_512List msg0) ∗
        ptsTo out1 .full (sha3_512List msg1) ∗
        ptsToUninit sp0 400 ∗
        ptsToUninit (sp0 + 0x190#64) 72 ∗
        ptsToUninit (sp0 + 0x1e0#64) 72) := fun _ => rfl
  sep_rw [hfront_ep]
  exact hcont _ rfl

set_option maxHeartbeats 400000 in
theorem keccak2_72_06_post_pad {pl : LinkPlacement}
    (onExit : ProcessOutcome → Prop) (sp0 out0 out1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) (r_mid : MachineRegs)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0_align : sp0.toNat % 16 = 0)
    (hlt72 : msg0.length < 72) (hlt72_1 : msg1.length < 72)
    (hpad1_bnd : (sp0 + 0x1e0#64).toNat + 72 ≤ 2 ^ 64)
    (hsp : r_mid.sp = sp0)
    (hx29 : r_mid.x29 = sp0 + 0x270#64)
    (hx25 : r_mid.x25 = pl.atomAddr keccakRcAtom.id)
    (hx21 : r_mid.x21 = sp0 + 0x1e0#64)
    (hx20 : r_mid.x20 = out0)
    (hx19 : r_mid.x19 = out1)
    (hcont : ∀ r_ep : MachineRegs, r_ep.sp = sp0 →
      Reaches onExit (pl.atomAddr keccak2_72_06Atom.id + 0xa30#64)
        (CodeAtomLoaded keccak2_72_06Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_ep ∗
          ptsTo out0 .full (sha3_512List msg0) ∗
          ptsTo out1 .full (sha3_512List msg1) ∗
          ptsToUninit sp0 400 ∗
          ptsToUninit (sp0 + 0x190#64) 72 ∗
          ptsToUninit (sp0 + 0x1e0#64) 72 ∗ R)
        post) :
    Reaches onExit (pl.atomAddr keccak2_72_06Atom.id + 0x604#64)
      (CodeAtomLoaded keccak2_72_06Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_mid ∗
        zeroScratch72 sp0 ∗
        ptsTo (sp0 + 0x190#64) .full (keccakLastBlock 72 0x06#8 msg0) ∗
        ptsTo (sp0 + 0x1e0#64) .full (padPreLast 72 0x06#8 msg1) ∗
        ptsToUninit out0 64 ∗
        ptsToUninit out1 64 ∗ R)
      post := by
  cases r_mid with
  | mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 r_x19 r_x20 r_x21 x22 x23 x24 r_x25 x26 x27 x28 r_x29 x30 r_sp pst fpsr simd =>
  dsimp only at hsp hx29 hx25 hx21 hx20 hx19
  subst r_sp r_x29 r_x25 r_x21 r_x20 r_x19
  unfold zeroScratch72
  have hpad1_sp := pad1_split72 (sp0 + 0x1e0#64) (by decide : (0x06#8 : BitVec 8) &&& 0x80#8 = 0#8) msg1 hpad1_bnd
  rw [drop_lt72_eq hlt72_1] at hpad1_sp
  sep_rw [blk72_slots (sp0 + 0x190#64) (keccakLastBlock 72 0x06#8 msg0) (keccakLastBlock_length 72 0x06#8 msg0),
    hpad1_sp,
    zero160_write_eq_read (sp0 + 0x20#64),
    ptsTo16_merge32 (sp0 + 0xe0#64) 0#128 0#128,
    zero48_32_16_eq_16_32 (sp0 + 0x140#64)]
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
  mlkem_chunk_steps (latch := false) to 0x63c
  simp only [truncate8_orr64_0x80, readSlice_readSlice_zero]
  have hpad1_m8 := pad1_merge_last8 (sp0 + 0x1e0#64) (by decide : 8 ≤ 72)
    (by decide : (0x06#8 : BitVec 8) &&& 0x80#8 = 0#8) msg1 hpad1_bnd
  rw [drop_lt72_eq hlt72_1] at hpad1_m8
  simp only [Nat.reduceSub, Carbon.atomAddr_add_off_add, Nat.reduceAdd] at hpad1_m8
  sep_rw [hpad1_m8]
  mlkem_chunk_steps (latch := false) to 0x6c8
  try simp only [readSlice_readSlice_zero]
  set blk0 := keccakLastBlock 72 0x06#8 msg0
  set blk1 := keccakLastBlock 72 0x06#8 msg1
  simp only [
    xor_zero_right_eq_dualLane9 blk0 blk1 0 0 rfl (by decide),
    xor_zero_left_eq_dualLane9 blk0 blk1 0 1 rfl (by decide),
    xor_zero_hi_right_eq_dualLane9 blk0 blk1 0 2 rfl (by decide),
    xor_zero_hi_left_eq_dualLane9 blk0 blk1 0 3 rfl (by decide),
    xor_zero_right_eq_dualLane9 blk0 blk1 32 4 rfl (by decide),
    xor_zero_left_eq_dualLane9 blk0 blk1 32 5 rfl (by decide),
    xor_zero_hi_right_eq_dualLane9 blk0 blk1 32 6 rfl (by decide),
    xor_zero_hi_left_eq_dualLane9 blk0 blk1 32 7 rfl (by decide),
    xor_zero_ld1_eq_dualLane9 blk0 blk1]
  set sx0 := keccakXorBlock 9 keccakZeroState blk0
  set sx1 := keccakXorBlock 9 keccakZeroState blk1
  sep_rw [zero32_split16 (sp0 + 0xa0#64),
    ptsTo16_merge32 (sp0 + 0xc0#64) (dualLane sx0 sx1 1) (dualLane sx0 sx1 6),
    ptsTo32_split16 (sp0 + 0xe0#64) (dualLane sx0 sx1 2) 0#128,
    ← zero48_32_16_eq_16_32 (sp0 + 0x140#64),
    ptsTo16_merge32 (sp0 + 0x170#64) 0#128 (dualLane sx0 sx1 4)]
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
  have hfold_st :
      (ptsTo (sp0 + 0xb0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp0 + 0xc0#64) .full (leBytes128 (dualLane sx0 sx1 1) ++ leBytes128 (dualLane sx0 sx1 6)) ∗
        ptsTo (sp0 + 0xe0#64) .full (leBytes128 (dualLane sx0 sx1 2)) ∗
        ptsTo (sp0 + 0xf0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp0 + 0x100#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x120#64) .full (leBytes128 0#128) ∗
        ptsTo (sp0 + 0x130#64) .full (leBytes128 (dualLane sx0 sx1 3)) ∗
        ptsTo (sp0 + 0x140#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x160#64) .full (leBytes128 0#128) ∗
        ptsTo (sp0 + 0x170#64) .full (leBytes128 0#128 ++ leBytes128 (dualLane sx0 sx1 4))) =
      permute72Stack sp0 sx0 sx1 0#128 0#128 0#128 0#128 0#128 0#128 0#128 0#128 0#128 := rfl
  have hfront_st : ∀ (r_cur : MachineRegs),
      (CodeAtomLoaded keccak2_72_06Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_cur ∗
        permute72Stack sp0 sx0 sx1 0#128 0#128 0#128 0#128 0#128 0#128 0#128 0#128 0#128 ∗
        ptsTo sp0 .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x20#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x40#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x60#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x80#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0xa0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp0 + 0x190#64) .full (Carbon.Pure.readSlice blk0 0 32) ∗
        ptsTo (sp0 + 0x1b0#64) .full (Carbon.Pure.readSlice blk0 32 32) ∗
        ptsTo (sp0 + 0x1d0#64) .full (Carbon.Pure.readSlice blk0 64 8) ∗
        ptsTo (sp0 + 0x1e0#64) .full (Carbon.Pure.readSlice blk1 0 32) ∗
        ptsTo (sp0 + 0x200#64) .full (Carbon.Pure.readSlice blk1 32 32) ∗
        ptsTo (sp0 + 0x220#64) .full (Carbon.Pure.readSlice blk1 64 8) ∗
        ptsToUninit out0 64 ∗
        ptsToUninit out1 64) =
      (CodeAtomLoaded keccak2_72_06Atom pl ∗
        RODataAtomLoaded keccakRcAtom pl ∗
        regsOwn r_cur ∗
        permute72Stack sp0 sx0 sx1 0#128 0#128 0#128 0#128 0#128 0#128 0#128 0#128 0#128 ∗
        ptsTo sp0 .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x20#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x40#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x60#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0x80#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
        ptsTo (sp0 + 0xa0#64) .full (leBytes128 0#128) ∗
        ptsTo (sp0 + 0x190#64) .full (Carbon.Pure.readSlice blk0 0 32) ∗
        ptsTo (sp0 + 0x1b0#64) .full (Carbon.Pure.readSlice blk0 32 32) ∗
        ptsTo (sp0 + 0x1d0#64) .full (Carbon.Pure.readSlice blk0 64 8) ∗
        ptsTo (sp0 + 0x1e0#64) .full (Carbon.Pure.readSlice blk1 0 32) ∗
        ptsTo (sp0 + 0x200#64) .full (Carbon.Pure.readSlice blk1 32 32) ∗
        ptsTo (sp0 + 0x220#64) .full (Carbon.Pure.readSlice blk1 64 8) ∗
        ptsToUninit out0 64 ∗
        ptsToUninit out1 64) :=
    fun _ => rfl
  sep_rw [hfold_st, hfront_st]
  have hrun_perm : ∀ (r_cur : MachineRegs) (R_perm : SepProp),
      r_cur.sp = sp0 → r_cur.x8 = 0#64 → r_cur.x25 = pl.atomAddr keccakRcAtom.id →
      r_cur.x29 = sp0 + 0x270#64 →
      r_cur.x20 = out0 → r_cur.x19 = out1 →
      r_cur.simd.v0 = 0#128 → r_cur.simd.v1 = 0#128 → r_cur.simd.v5 = 0#128 →
      r_cur.simd.v6 = 0#128 → r_cur.simd.v7 = 0#128 → r_cur.simd.v8 = 0#128 →
      r_cur.simd.v10 = dualLane sx0 sx1 8 →
      r_cur.simd.v11 = 0#128 → r_cur.simd.v12 = 0#128 → r_cur.simd.v13 = 0#128 →
      r_cur.simd.v14 = 0#128 → r_cur.simd.v15 = 0#128 →
      r_cur.simd.v18 = dualLane sx0 sx1 0 →
      r_cur.simd.v20 = dualLane sx0 sx1 7 →
      r_cur.simd.v25 = 0#128 → r_cur.simd.v26 = 0#128 → r_cur.simd.v27 = 0#128 →
      r_cur.simd.v28 = 0#128 →
      r_cur.simd.v29 = dualLane sx0 sx1 5 →
      r_cur.simd.v30 = 0#128 →
      (∀ (x9' : BitVec 64) (pst' : Arm64.PState)
         (d2' d3' d4' d9' d16' d17' d19' d21' d22' d23' d24' d31' : BitVec 128)
         (wB0' wF0' w100' w110' w120' w140' w150' w160' w170' : BitVec 128),
        Reaches onExit (pl.atomAddr keccak2_72_06Atom.id + 0x9ec#64)
          (CodeAtomLoaded keccak2_72_06Atom pl ∗
            RODataAtomLoaded keccakRcAtom pl ∗
            regsOwn (permute72Regs pl r_cur 24 x9' pst' (keccakF1600 sx0) (keccakF1600 sx1)
              d2' d3' d4' d9' d16' d17' d19' d21' d22' d23' d24' d31') ∗
            permute72Stack r_cur.sp (keccakF1600 sx0) (keccakF1600 sx1)
              wB0' wF0' w100' w110' w120' w140' w150' w160' w170' ∗ R_perm)
          post) →
      Reaches onExit (pl.atomAddr keccak2_72_06Atom.id + 0x6c8#64)
        (CodeAtomLoaded keccak2_72_06Atom pl ∗
          RODataAtomLoaded keccakRcAtom pl ∗
          regsOwn r_cur ∗
          permute72Stack sp0 sx0 sx1 0#128 0#128 0#128 0#128 0#128 0#128 0#128 0#128 0#128 ∗ R_perm)
        post := by
    intro r R_perm hrsp hx8 hx25' hx29' _hx20 _hx19 hv0 hv1 hv5 hv6 hv7 hv8 hv10 hv11 hv12 hv13 hv14 hv15 hv18 hv20 hv25 hv26 hv27 hv28 hv29 hv30 hk
    have hr : r = permute72Regs pl r 0 r.x9 r.pstate sx0 sx1
        r.simd.v2 r.simd.v3 r.simd.v4 r.simd.v9
        r.simd.v16 r.simd.v17 r.simd.v19 r.simd.v21
        r.simd.v22 r.simd.v23 r.simd.v24 r.simd.v31 := by
      cases r with | mk _ _ _ _ _ _ _ _ r_x8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r_x25 _ _ _ r_x29 _ r_sp _ _ r_simd =>
      cases r_simd
      dsimp only [permute72Regs, permute72Simd, sx0, sx1] at *
      subst hx8 hx25' hx29' hrsp hv0 hv1 hv5 hv6 hv7 hv8 hv10 hv11 hv12 hv13 hv14 hv15 hv18 hv20 hv25 hv26 hv27 hv28 hv29 hv30
      simp only [Nat.mul_zero,
        ← zero_eq_cap_dualLane9 blk0 blk1 (idx := 9) (by decide) (by decide),
        ← zero_eq_cap_dualLane9 blk0 blk1 (idx := 10) (by decide) (by decide),
        ← zero_eq_cap_dualLane9 blk0 blk1 (idx := 11) (by decide) (by decide),
        ← zero_eq_cap_dualLane9 blk0 blk1 (idx := 12) (by decide) (by decide),
        ← zero_eq_cap_dualLane9 blk0 blk1 (idx := 13) (by decide) (by decide),
        ← zero_eq_cap_dualLane9 blk0 blk1 (idx := 14) (by decide) (by decide),
        ← zero_eq_cap_dualLane9 blk0 blk1 (idx := 15) (by decide) (by decide),
        ← zero_eq_cap_dualLane9 blk0 blk1 (idx := 16) (by decide) (by decide),
        ← zero_eq_cap_dualLane9 blk0 blk1 (idx := 17) (by decide) (by decide),
        ← zero_eq_cap_dualLane9 blk0 blk1 (idx := 18) (by decide) (by decide),
        ← zero_eq_cap_dualLane9 blk0 blk1 (idx := 19) (by decide) (by decide),
        ← zero_eq_cap_dualLane9 blk0 blk1 (idx := 20) (by decide) (by decide),
        ← zero_eq_cap_dualLane9 blk0 blk1 (idx := 21) (by decide) (by decide),
        ← zero_eq_cap_dualLane9 blk0 blk1 (idx := 22) (by decide) (by decide),
        ← zero_eq_cap_dualLane9 blk0 blk1 (idx := 23) (by decide) (by decide),
        ← zero_eq_cap_dualLane9 blk0 blk1 (idx := 24) (by decide) (by decide)]
    rw [← hrsp]
    conv => arg 3; arg 2; arg 2; arg 1; rw [hr]
    exact permute72_full r r.x9 r.pstate sx0 sx1
      r.simd.v2 r.simd.v3 r.simd.v4 r.simd.v9
      r.simd.v16 r.simd.v17 r.simd.v19 r.simd.v21
      r.simd.v22 r.simd.v23 r.simd.v24 r.simd.v31
      0#128 0#128 0#128 0#128 0#128 0#128 0#128 0#128 0#128 R_perm (hrsp ▸ hsp0_align) hk
  (apply hrun_perm; all_goals try rfl)
  intro x9' pst' d2' d3' d4' d9' d16' d17' d19' d21' d22' d23' d24' d31'
    wB0' wF0' w100' w110' w120' w140' w150' w160' w170'
  rw [absorb9_of_lt72 hlt72, absorb9_of_lt72 hlt72_1]
  (apply keccak2_72_06_epilogue_squeeze onExit sp0 out0 out1 msg0 msg1
    wB0' wF0' w100' w110' w120' w140' w150' w160' w170'; all_goals try rfl)
  · exact hsp0_align
  · exact hcont

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Post
