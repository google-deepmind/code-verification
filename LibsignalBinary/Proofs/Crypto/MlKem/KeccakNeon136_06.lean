/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
import ProofLib.ABI.V2
import ProofLib.VDec.V2
import ProofLib.IPM
import VerifiedLibraries.MuslRust
import GeneratedLean.VDec.MlkemKeccak2_136_06Decomp
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad

/-!
# Dual-Lane NEON `keccak2<136, 0x06>` (`SHA3-256`) ProofLib V2 Proof (`KeccakNeon136_06`)

Proves `0-sorry` AAPCS64 `AbiCallOk` contracts (`keccak2_136_06_atom_ok` and
`keccak2_136_06_single_atom_ok`) for `keccak2_136_06Atom` (`LibsignalBinary`) via ProofLib V2
over `MlkemKeccak2_136_06Decomp`, using pure computational reflection (`KeccakNeonPermute`) for
both `24`-round `Keccak-f[1600]` loops (`B3→B4` and `B7→B8`) and native V2 `.loadVecN true 2`
(`ld2`) in the `32`-byte squeeze epilogue (`B8`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_06

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac AbiCallOk SepProp SepPersistent Entails emp ptsTo ptsToUninit ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec)
open VDec.IR (AllocaId Val)
open VDec.V2 (CallCfg checkFnCallSpecShape wpBlock wpOps)
open VerifiedLibraries.MuslRust (memcpyAtom memcpy_sym_ok)
open GeneratedLean.VDec.MlkemKeccak2_136_06Decomp (
  mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints mlkemKeccak2_136_06IR
  mlkemKeccak2_136_06_decompiled
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakZeroState keccakF1600 keccakAbsorb keccakExtractRate sha3_256List
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs (
  FnV2OkUpper liftFn_sound_liveVen_noNonNull noLiveVen_of_offsets
  memcpyFullCallSpec fnSpecAt_memcpy_full
  ptsTo_to_uninit_exact ptsToU128_to_uninit
  word128OfBytesLE_leBytes128_append_0 word128OfBytesLE_leBytes128_append_16
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  loadBlock136Atom keccak2_136_06Atom keccakRcAtom KeccakNeonPlacement KeccakNeonLoadedCtx
  keccakXorBlock dualLane packDualState
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes keccak2_136_06Spec keccak2_136_06SingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  add_lsl4_lsl3_eq_mul136 keccakLastBlock keccakLastBlock_length
  keccakAbsorbPrefix keccakAbsorbPrefix_zero keccakAbsorbPrefix_succ
  keccakAbsorb_eq_final sha3_256List_eq_extract4
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (
  KeccakLoopSpec evalLoopParams evalLoopExitArgs scratchSlot128
  ptsTo_to_scratchSlot128 scratchSlot128_bupd_uninit loopSlotsProp
  checkKeccakLoop wpBlock_keccak24_of_check
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  ptsTo_keccakSlicePairBytes padPreLast
  replicate_split_at pad_pre_strb pad_after_strb_merge pad0_split_last pad0_merge_last
  truncate8_or32_0x80 leBytes64_zero_eq wpOps_storeZeroPairQ_uninit
  dualLane_keccakXorBlock_ge xor_zip1_dualLane xor_zip2_dualLane xor_ld1_dualLane
  squeeze32_s0_merge_v2 squeeze32_s1_merge_v2 single_of_dual_136_06
  dualSlots25 ptsTo_packDualState_eq_dualSlots25 merge_zero_state400_16s
  split_uninit_state400 split_uninit_864 split_uninit_136_128_8 split_uninit_128_4x32
  merge_zero_136_32s split_uninit_48_3x16 split_uninit_128_8x16
  ptsTo_split_drop ptsTo_split_block136 blk136Slots ptsTo_blk136_eq_slots blk136Slots_bupd_uninit
  pad136_prelast_split_slots pad136_merge_tail8
  umulh_lsr7_magic_eq_div136 condHolds_CC_lt136_iff condHolds_HI_self_false
  condHolds_NE_sub_eq_decide bv64_sub_of_le_nat rem136_src_bound
  loadBlock136CallSpec fnSpecAt_loadBlock136
  scratchSlot128_eq scratchSlots11 uninit16_elim_scratch uninit176_elim_scratch11
  wpOps_loadPairQ_off_k wpOps_storePairQ_off_k wpOps_storePairQ_uninit32 wpOps_append
)

local macro "step_lpq" off:term:max h1:ident h2:ident : tactic =>
  `(tactic| (
    iDestruct (wpOps_loadPairQ_off_k $off) with [$h1:ident $h2:ident] as __pair_step
    iApply __pair_step
    iIntros [$h1:ident $h2:ident]))

local macro "step_spq" off:term:max h1:ident h2:ident : tactic =>
  `(tactic| (
    iDestruct (wpOps_storePairQ_off_k $off) with [$h1:ident $h2:ident] as __pair_step
    iApply __pair_step
    iIntros [$h1:ident $h2:ident]
    dsimp only [VDec.IR.envGet, VDec.IR.Val.as128]))

/-! ## 1. Loop Reflection Specs, Shape Check, & Scratch-Slot Utilities -/

private def spec136_06_L1 : KeccakLoopSpec := {
  params := [.lane 11, .lane 23, .lane 16, .lane 9, .lane 19, .lane 18, .lane 4, .lane 12,
             .lane 17, .lane 6, .lane 1, .lane 24, .lane 13, .lane 2, .rcBase, .rcOff,
             .lane 5, .lane 0, .lane 3, .lane 21, .lane 22, .lane 10, .lane 15, .lane 20,
             .pass 0, .pass 1, .pass 2, .pass 3, .pass 4, .pass 5]
  slots := [(0#64, none), (16#64, none), (32#64, none), (48#64, none),
            (64#64, none), (80#64, none), (96#64, none), (112#64, none),
            (128#64, some 7), (144#64, some 8), (160#64, some 14)]
  exitArgs := [.pass 0, .pass 1, .lane 0, .lane 1, .lane 2, .lane 3, .lane 4, .lane 5,
               .lane 24, .lane 6, .lane 9, .lane 10, .lane 11, .lane 12, .lane 13, .lane 15,
               .lane 16, .lane 17, .lane 18, .lane 19, .lane 20, .lane 21, .lane 22, .lane 23,
               .pass 2, .pass 3, .rcBase, .pass 4, .pass 5]
}

private def spec136_06_L2 : KeccakLoopSpec := {
  params := [.lane 12, .lane 18, .lane 11, .lane 16, .lane 14, .lane 19, .lane 24, .lane 23,
             .lane 1, .lane 2, .lane 17, .lane 13, .lane 5, .lane 0, .lane 3, .rcBase, .rcOff,
             .lane 21, .lane 22, .lane 10, .lane 15, .lane 20, .pass 0, .pass 1, .pass 2]
  slots := [(0#64, none), (16#64, none), (32#64, none), (48#64, none),
            (64#64, none), (80#64, none), (96#64, some 7), (112#64, some 6),
            (128#64, some 9), (144#64, some 8), (160#64, some 4)]
  exitArgs := [.lane 0, .lane 1, .lane 24, .lane 2, .lane 3, .lane 5, .lane 20, .lane 21,
               .lane 22, .lane 23, .pass 0, .pass 1, .pass 2]
}

private theorem spec136_06_L1_check :
    checkKeccakLoop mlkemKeccak2_136_06IR 3 4 spec136_06_L1 = true := by
  decide +kernel

private theorem spec136_06_L2_check :
    checkKeccakLoop mlkemKeccak2_136_06IR 7 8 spec136_06_L2 = true := by
  decide +kernel

private theorem keccak136_06_chkShape :
    checkFnCallSpecShape mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints mlkemKeccak2_136_06IR
      (CallSig.c 3 1 1040).argLocs (CallSig.c 3 1 1040).retLocs = true := by
  decide +kernel

private def scratchState12 (ab0 : BitVec 64) : SepProp :=
  scratchSlot128 (ab0 + 176#64) ∗ scratchSlot128 (ab0 + 192#64) ∗
  scratchSlot128 (ab0 + 208#64) ∗ scratchSlot128 (ab0 + 224#64) ∗
  scratchSlot128 (ab0 + 240#64) ∗ scratchSlot128 (ab0 + 256#64) ∗
  scratchSlot128 (ab0 + 272#64) ∗ scratchSlot128 (ab0 + 496#64) ∗
  scratchSlot128 (ab0 + 512#64) ∗ scratchSlot128 (ab0 + 528#64) ∗
  scratchSlot128 (ab0 + 544#64) ∗ scratchSlot128 (ab0 + 560#64)

private theorem loopSlots_L2_bupd_uninit176 (ab0 : BitVec 64) (s0 s1 : KeccakState) :
    loopSlotsProp ab0 s0 s1 spec136_06_L2.slots ⊢
      |==> (ptsToUninit ab0 128 ∗ ptsToUninit (ab0 + 128#64) 48) := by
  dsimp only [spec136_06_L2, loopSlotsProp]
  iStart as [s0' s1' s2' s3' s4' s5' l7 l6 l9 l8 l4 _hemp]
  iMod (scratchSlot128_bupd_uninit _) with [s0'] as u0
  iMod (scratchSlot128_bupd_uninit _) with [s1'] as u1
  iMod (scratchSlot128_bupd_uninit _) with [s2'] as u2
  iMod (scratchSlot128_bupd_uninit _) with [s3'] as u3
  iMod (scratchSlot128_bupd_uninit _) with [s4'] as u4
  iMod (scratchSlot128_bupd_uninit _) with [s5'] as u5
  iMod (ptsToU128_to_uninit _ _) with [l7] as u6
  iMod (ptsToU128_to_uninit _ _) with [l6] as u7
  iMod (ptsToU128_to_uninit _ _) with [l9] as u8
  iMod (ptsToU128_to_uninit _ _) with [l8] as u9
  iMod (ptsToU128_to_uninit _ _) with [l4] as u10
  iModIntro
  have hsp48 := split_uninit_48_3x16 (ab0 + 128#64)
  simp only [AtomSep.atomAddr_add_off_add] at hsp48
  rw [split_uninit_128_8x16 ab0, hsp48]
  iFrame

private theorem state12_and_mid208_bupd_uninit400 (ab0 : BitVec 64) :
    (scratchState12 ab0 ∗ ptsToUninit (ab0 + 288#64) 208) ⊢ |==> ptsToUninit (ab0 + 176#64) 400 := by
  unfold scratchState12
  iStart as [[s0 s1 s2 s3 s4 s5 s6 s20 s21 s22 s23 s24] umid]
  iMod (scratchSlot128_bupd_uninit _) with [s0] as u0
  iMod (scratchSlot128_bupd_uninit _) with [s1] as u1
  iMod (scratchSlot128_bupd_uninit _) with [s2] as u2
  iMod (scratchSlot128_bupd_uninit _) with [s3] as u3
  iMod (scratchSlot128_bupd_uninit _) with [s4] as u4
  iMod (scratchSlot128_bupd_uninit _) with [s5] as u5
  iMod (scratchSlot128_bupd_uninit _) with [s6] as u6
  iMod (scratchSlot128_bupd_uninit _) with [s20] as u20
  iMod (scratchSlot128_bupd_uninit _) with [s21] as u21
  iMod (scratchSlot128_bupd_uninit _) with [s22] as u22
  iMod (scratchSlot128_bupd_uninit _) with [s23] as u23
  iMod (scratchSlot128_bupd_uninit _) with [s24] as u24
  iModIntro
  have hm :
      ptsToUninit (ab0 + 176#64) 400 =
        (ptsToUninit (ab0 + 176#64) 16 ∗ ptsToUninit (ab0 + 192#64) 16 ∗
         ptsToUninit (ab0 + 208#64) 16 ∗ ptsToUninit (ab0 + 224#64) 16 ∗
         ptsToUninit (ab0 + 240#64) 16 ∗ ptsToUninit (ab0 + 256#64) 16 ∗
         ptsToUninit (ab0 + 272#64) 16 ∗ ptsToUninit (ab0 + 288#64) 208 ∗
         ptsToUninit (ab0 + 496#64) 16 ∗ ptsToUninit (ab0 + 512#64) 16 ∗
         ptsToUninit (ab0 + 528#64) 16 ∗ ptsToUninit (ab0 + 544#64) 16 ∗
         ptsToUninit (ab0 + 560#64) 16) := by
    rw [show (400 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + (208 + (16 + (16 + (16 + (16 + 16))))))))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [AtomSep.atomAddr_add_off_add]
  rw [hm]; iFrame

private theorem dualSlots25_any_bupd_scratch12_mid208 (ab0 : BitVec 64)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : BitVec 128) :
    (ptsTo (ab0 + 176#64) .full (leBytes128 v0) ∗ ptsTo (ab0 + 192#64) .full (leBytes128 v1) ∗
     ptsTo (ab0 + 208#64) .full (leBytes128 v2) ∗ ptsTo (ab0 + 224#64) .full (leBytes128 v3) ∗
     ptsTo (ab0 + 240#64) .full (leBytes128 v4) ∗ ptsTo (ab0 + 256#64) .full (leBytes128 v5) ∗
     ptsTo (ab0 + 272#64) .full (leBytes128 v6) ∗ ptsTo (ab0 + 288#64) .full (leBytes128 v7) ∗
     ptsTo (ab0 + 304#64) .full (leBytes128 v8) ∗ ptsTo (ab0 + 320#64) .full (leBytes128 v9) ∗
     ptsTo (ab0 + 336#64) .full (leBytes128 v10) ∗ ptsTo (ab0 + 352#64) .full (leBytes128 v11) ∗
     ptsTo (ab0 + 368#64) .full (leBytes128 v12) ∗ ptsTo (ab0 + 384#64) .full (leBytes128 v13) ∗
     ptsTo (ab0 + 400#64) .full (leBytes128 v14) ∗ ptsTo (ab0 + 416#64) .full (leBytes128 v15) ∗
     ptsTo (ab0 + 432#64) .full (leBytes128 v16) ∗ ptsTo (ab0 + 448#64) .full (leBytes128 v17) ∗
     ptsTo (ab0 + 464#64) .full (leBytes128 v18) ∗ ptsTo (ab0 + 480#64) .full (leBytes128 v19) ∗
     ptsTo (ab0 + 496#64) .full (leBytes128 v20) ∗ ptsTo (ab0 + 512#64) .full (leBytes128 v21) ∗
     ptsTo (ab0 + 528#64) .full (leBytes128 v22) ∗ ptsTo (ab0 + 544#64) .full (leBytes128 v23) ∗
     ptsTo (ab0 + 560#64) .full (leBytes128 v24)) ⊢
      |==> (scratchState12 ab0 ∗ ptsToUninit (ab0 + 288#64) 208) := by
  iStart as [l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24]
  iMod (ptsToU128_to_uninit _ _) with [l7] as u288
  iMod (ptsToU128_to_uninit _ _) with [l8] as u304
  iMod (ptsToU128_to_uninit _ _) with [l9] as u320
  iMod (ptsToU128_to_uninit _ _) with [l10] as u336
  iMod (ptsToU128_to_uninit _ _) with [l11] as u352
  iMod (ptsToU128_to_uninit _ _) with [l12] as u368
  iMod (ptsToU128_to_uninit _ _) with [l13] as u384
  iMod (ptsToU128_to_uninit _ _) with [l14] as u400
  iMod (ptsToU128_to_uninit _ _) with [l15] as u416
  iMod (ptsToU128_to_uninit _ _) with [l16] as u432
  iMod (ptsToU128_to_uninit _ _) with [l17] as u448
  iMod (ptsToU128_to_uninit _ _) with [l18] as u464
  iMod (ptsToU128_to_uninit _ _) with [l19] as u480
  iModIntro
  have hmid208 :
      ptsToUninit (ab0 + 288#64) 208 =
        (ptsToUninit (ab0 + 288#64) 16 ∗ ptsToUninit (ab0 + 304#64) 16 ∗
         ptsToUninit (ab0 + 320#64) 16 ∗ ptsToUninit (ab0 + 336#64) 16 ∗
         ptsToUninit (ab0 + 352#64) 16 ∗ ptsToUninit (ab0 + 368#64) 16 ∗
         ptsToUninit (ab0 + 384#64) 16 ∗ ptsToUninit (ab0 + 400#64) 16 ∗
         ptsToUninit (ab0 + 416#64) 16 ∗ ptsToUninit (ab0 + 432#64) 16 ∗
         ptsToUninit (ab0 + 448#64) 16 ∗ ptsToUninit (ab0 + 464#64) 16 ∗
         ptsToUninit (ab0 + 480#64) 16) := by
    rw [show (208 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16))))))))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [AtomSep.atomAddr_add_off_add]
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [l0] as ss0
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [l1] as ss1
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [l2] as ss2
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [l3] as ss3
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [l4] as ss4
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [l5] as ss5
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [l6] as ss6
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [l20] as ss20
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [l21] as ss21
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [l22] as ss22
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [l23] as ss23
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [l24] as ss24
  rw [hmid208]; unfold scratchState12; iFrame

private theorem extract_sha3_256_eq (msg : List (BitVec 8)) :
    (keccakExtractRate 17
      (keccakF1600 (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg (msg.length / 136))
        (keccakLastBlock 136 0x06#8 msg)))).take 32 = sha3_256List msg := by
  have habs :
      keccakF1600 (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg (msg.length / 136))
        (keccakLastBlock 136 0x06#8 msg)) = keccakAbsorb 17 0x06#8 msg :=
    (keccakAbsorb_eq_final (rateLanes := 17) (by decide) 0x06#8 msg).symm
  rw [habs, sha3_256List_eq_extract4]
  unfold keccakExtractRate
  rw [show List.range 17 = List.range 4 ++ (List.range 13).map (4 + ·) from by decide,
    List.map_append, List.flatten_append]
  set pfx := ((List.range 4).map fun idx =>
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.unpackLane64
      ((keccakAbsorb 17 0x06#8 msg).getD idx 0#64)).flatten
  have hpfx : pfx.length = 32 := by
    unfold pfx
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.unpackLane64]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-! ## 2. Staged Block Proofs (`B0`, `B2→B3→B4` Loop, `B5`, `B6`, `B8` with `.loadVecN true 2`) -/

private theorem keccak136_06_b0_zero {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {dqDesc : Dfrac} {desc out0 out1 : BitVec 64} {len : Nat}
    {post tailPost : List Val → SepProp}
    (hlt32 : len < 2 ^ 32) :
    (ptsTo (desc + 8#64) dqDesc (leBytes64 (BitVec.ofNat 64 len)) ∗
     ptsToUninit (ab 0 + 176#64) 400 ∗
     ((ptsTo (desc + 8#64) dqDesc (leBytes64 (BitVec.ofNat 64 len)) ∗
       ptsTo (ab 0 + 176#64) .full (packDualState keccakZeroState keccakZeroState)) -∗
      (if len < 136 then
        wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints 16 .sysv)
          mlkemKeccak2_136_06IR ab post 5
          [.i64 (BitVec.ofNat 64 (len / 136)), .i64 desc, .i64 (BitVec.ofNat 64 len),
           .i64 (pl.atomAddr keccakRcAtom.id), .i64 out0, .i64 out1] tailPost
       else
        wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints 16 .sysv)
          mlkemKeccak2_136_06IR ab post 1
          [.i64 desc, .i64 (pl.atomAddr keccakRcAtom.id), .i64 (BitVec.ofNat 64 (len / 136)),
           .i64 (BitVec.ofNat 64 len), .i64 out0, .i64 out1] tailPost))) ⊢
    wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints 16 .sysv)
      mlkemKeccak2_136_06IR ab post 0 [.i64 desc, .i64 out0, .i64 out1] tailPost := by
  iStart as [hd1 hu400 hcont]
  have hsp400 := split_uninit_state400 (ab 0 + 176#64)
  simp only [AtomSep.atomAddr_add_off_add] at hsp400
  iDestruct (Entails.of_eq hsp400) with [hu400] as
    [u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12]
  wp_steps
  have hrcId : Generated.Crypto.lanon_20fd3809e27370e8d94213001821c248_29AtomId = keccakRcAtom.id := rfl
  wp_branch hbr0
  · rw [condHolds_CC_lt136_iff hlt32, decide_eq_true_eq] at hbr0
    simp only [hbr0, ↓reduceIte]
    rw [umulh_lsr7_magic_eq_div136 hlt32]
    simp only [mlkemKeccak2_136_06MachCFG, List.getElem?_cons_succ, List.getElem?_cons_zero, BitVec.add_zero, hrcId]
    iApply hcont
    rw [← merge_zero_state400_16s (ab 0 + 176#64)]
    simp only [AtomSep.atomAddr_add_off_add]
    iFrame
  · rw [condHolds_CC_lt136_iff hlt32, decide_eq_false_iff_not] at hbr0
    simp only [hbr0, ↓reduceIte]
    rw [umulh_lsr7_magic_eq_div136 hlt32]
    simp only [mlkemKeccak2_136_06MachCFG, List.getElem?_cons_succ, List.getElem?_cons_zero, BitVec.add_zero, hrcId]
    iApply hcont
    rw [← merge_zero_state400_16s (ab 0 + 176#64)]
    simp only [AtomSep.atomAddr_add_off_add]
    iFrame

private theorem keccak136_06_b2_load_lanes {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {k q desc len rcBase out0 out1 : BitVec 64}
    {s0 s1 : KeccakState} {post tailPost : List Val → SepProp} :
    (ptsTo (ab 0 + 176#64) .full (packDualState s0 s1) ∗
     scratchSlots11 (ab 0) ∗
     ((ptsTo (ab 0 + 176#64) .full (packDualState s0 s1) ∗
       loopSlotsProp (ab 0) s0 s1 spec136_06_L1.slots) -∗
      wpBlock onExit cfg mlkemKeccak2_136_06IR ab post 3
        (evalLoopParams s0 s1 rcBase 0#64 [.i64 k, .i64 q, .i64 desc, .i64 len, .i64 out0, .i64 out1]
          spec136_06_L1.params) tailPost)) ⊢
    wpOps onExit cfg ab
      (GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_2.ops.drop 7)
      [.i64 (ab 0 + 176#64), .i64 ((k + (k <<< 4)) <<< 3), .i64 desc, .i64 0#64,
       .i64 (k + (k <<< 4)), .i64 (k <<< 4),
       .i64 out1, .i64 out0, .i64 len, .i64 q, .i64 rcBase, .i64 desc, .i64 k]
      (fun env => VDec.V2.wpTerm onExit cfg
        (fun bid args => wpBlock onExit cfg mlkemKeccak2_136_06IR ab post bid args tailPost) post
        GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_2.term env
        mlkemKeccak2_136_06IR.allocas ab tailPost) := by
  iStart as [hst hscr hcont]
  unfold scratchSlots11
  iDestruct hscr as [sc0 sc1 sc2 sc3 sc4 sc5 sc6 sc7 sc8 sc9 sc10]
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [sc8] as ⟨v8, hs128⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [sc9] as ⟨v9, hs144⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [sc10] as ⟨v10, hs160⟩
  have hst_eq := ptsTo_packDualState_eq_dualSlots25 (ab 0 + 176#64) s0 s1
  unfold dualSlots25 at hst_eq
  simp only [AtomSep.atomAddr_add_off_add] at hst_eq
  iDestruct (Entails.of_eq hst_eq) with [hst] as
    [l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24]
  dsimp only [GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_2, List.drop]
  wp_steps; step_lpq 0x190 l14 l15
  wp_steps; step_lpq 0x130 l8 l9
  wp_steps; step_lpq 0x150 l10 l11
  wp_steps; step_lpq 0x1f0 l20 l21
  wp_steps; step_lpq 0x1b0 l16 l17
  wp_steps; step_spq 0x90 hs144 hs160
  wp_steps; step_lpq 0x170 l12 l13
  wp_steps; step_lpq 0x210 l22 l23
  wp_steps; step_lpq 0x1d0 l18 l19
  wp_steps; step_lpq 0xb0 l0 l1
  wp_steps; step_lpq 0x110 l6 l7
  wp_steps; step_lpq 0xd0 l2 l3
  wp_steps; step_lpq 0xf0 l4 l5
  wp_steps
  wp_jump
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  have hargs_eq :
      [.v128 (dualLane s0 s1 11), .v128 (dualLane s0 s1 23), .v128 (dualLane s0 s1 16),
       .v128 (dualLane s0 s1 9), .v128 (dualLane s0 s1 19), .v128 (dualLane s0 s1 18),
       .v128 (dualLane s0 s1 4), .v128 (dualLane s0 s1 12), .v128 (dualLane s0 s1 17),
       .v128 (dualLane s0 s1 6), .v128 (dualLane s0 s1 1), .v128 (dualLane s0 s1 24),
       .v128 (dualLane s0 s1 13), .v128 (dualLane s0 s1 2), .i64 rcBase, .i64 0#64,
       .v128 (dualLane s0 s1 5), .v128 (dualLane s0 s1 0), .v128 (dualLane s0 s1 3),
       .v128 (dualLane s0 s1 21), .v128 (dualLane s0 s1 22), .v128 (dualLane s0 s1 10),
       .v128 (dualLane s0 s1 15), .v128 (dualLane s0 s1 20),
       .i64 k, .i64 q, .i64 desc, .i64 len, .i64 out0, .i64 out1] =
      evalLoopParams s0 s1 rcBase 0#64 [.i64 k, .i64 q, .i64 desc, .i64 len, .i64 out0, .i64 out1]
        spec136_06_L1.params := by
    simp only [spec136_06_L1, evalLoopParams, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [hargs_eq]
  iApply hcont
  rw [hst_eq]
  dsimp only [spec136_06_L1, loopSlotsProp]
  simp only [BitVec.add_zero]
  iFrame

private theorem keccak136_06_b4_store_lanes {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {k q : Nat} {desc len rcBase out0 out1 : BitVec 64}
    {old0 old1 s0 s1 : KeccakState} {post tailPost : List Val → SepProp}
    (hk_lt : k + 1 < 2 ^ 64) (hq_lt : q < 2 ^ 64) :
    (ptsTo (ab 0 + 176#64) .full (packDualState old0 old1) ∗
     loopSlotsProp (ab 0) s0 s1 spec136_06_L1.slots ∗
     ((ptsTo (ab 0 + 176#64) .full (packDualState s0 s1) ∗ scratchSlots11 (ab 0)) -∗
      (if k + 1 ≠ q then
        wpBlock onExit cfg mlkemKeccak2_136_06IR ab post 2
          [.i64 (BitVec.ofNat 64 (k + 1)), .i64 desc, .i64 rcBase,
           .i64 (BitVec.ofNat 64 q), .i64 len, .i64 out0, .i64 out1] tailPost
       else
        wpBlock onExit cfg mlkemKeccak2_136_06IR ab post 5
          [.i64 (BitVec.ofNat 64 q), .i64 desc, .i64 len,
           .i64 rcBase, .i64 out0, .i64 out1] tailPost))) ⊢
    wpBlock onExit cfg mlkemKeccak2_136_06IR ab post 4
      (evalLoopExitArgs s0 s1 rcBase
        [.i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 q), .i64 desc, .i64 len, .i64 out0, .i64 out1]
        spec136_06_L1.exitArgs) tailPost := by
  iStart as [hst hslots hcont]
  simp only [spec136_06_L1, evalLoopExitArgs, loopSlotsProp, BitVec.add_zero,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  iDestruct hslots as [sc0 sc1 sc2 sc3 sc4 sc5 sc6 sc7 hs128 hs144 hs160 _hemp]
  have hst_old := ptsTo_packDualState_eq_dualSlots25 (ab 0 + 176#64) old0 old1
  unfold dualSlots25 at hst_old
  simp only [AtomSep.atomAddr_add_off_add] at hst_old
  iDestruct (Entails.of_eq hst_old) with [hst] as
    [l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24]
  iApply (VDec.V2.wpBlock_step (by rfl))
  wp_steps; step_lpq 0x80 hs128 hs144
  wp_steps; step_spq 0xb0 l0 l1
  wp_steps; step_spq 0xd0 l2 l3
  wp_steps; step_spq 0xf0 l4 l5
  wp_steps; step_spq 0x110 l6 l7
  wp_steps; step_spq 0x130 l8 l9
  wp_steps; step_spq 0x150 l10 l11
  wp_steps; step_spq 0x170 l12 l13
  wp_steps; step_spq 0x190 l14 l15
  wp_steps; step_spq 0x1b0 l16 l17
  wp_steps; step_spq 0x1d0 l18 l19
  wp_steps; step_spq 0x1f0 l20 l21
  wp_steps; step_spq 0x210 l22 l23
  wp_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128,
    show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) by simp [BitVec.ofNat_add]]
  have hst_new := ptsTo_packDualState_eq_dualSlots25 (ab 0 + 176#64) s0 s1
  unfold dualSlots25 at hst_new
  simp only [AtomSep.atomAddr_add_off_add] at hst_new
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [hs128] as sc8
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [hs144] as sc9
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [hs160] as sc10
  wp_branch hbr4
  · rw [condHolds_NE_sub_eq_decide hk_lt hq_lt, decide_eq_true_eq] at hbr4
    split_ifs
    iApply hcont; rw [hst_new]; unfold scratchSlots11; iFrame
  · rw [condHolds_NE_sub_eq_decide hk_lt hq_lt, decide_eq_false_iff_not] at hbr4
    split_ifs
    iApply hcont; rw [hst_new]; unfold scratchSlots11; iFrame

private theorem keccak136_06_block_loop {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {dqDesc dq0 dq1 : Dfrac}
    {desc p0 p1 out0 out1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp}
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64) (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hge136 : 136 ≤ msg0.length) :
    (CodeAtomLoaded loadBlock136Atom pl ∗
     RODataAtomLoaded keccakRcAtom pl ∗
     ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
     ptsTo p0 dq0 msg0 ∗
     ptsTo p1 dq1 msg1 ∗
     ptsTo (ab 0 + 176#64) .full (packDualState keccakZeroState keccakZeroState) ∗
     scratchSlots11 (ab 0) ∗
     ((ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
       ptsTo p0 dq0 msg0 ∗
       ptsTo p1 dq1 msg1 ∗
       ptsTo (ab 0 + 176#64) .full
         (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
           (keccakAbsorbPrefix 17 msg1 (msg0.length / 136))) ∗
       scratchSlots11 (ab 0)) -∗
      wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints 16 .sysv)
        mlkemKeccak2_136_06IR ab post 5
        [.i64 (BitVec.ofNat 64 (msg0.length / 136)), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length),
         .i64 (pl.atomAddr keccakRcAtom.id), .i64 out0, .i64 out1] tailPost)) ⊢
    wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints 16 .sysv)
      mlkemKeccak2_136_06IR ab post 1
      [.i64 desc, .i64 (pl.atomAddr keccakRcAtom.id), .i64 (BitVec.ofNat 64 (msg0.length / 136)),
       .i64 (BitVec.ofNat 64 msg0.length), .i64 out0, .i64 out1] tailPost := by
  set cfg := CallCfg.ofFn pl mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints 16 .sysv
  set q := msg0.length / 136
  have hq_pos : 0 < q := Nat.div_pos hge136 (by decide)
  have hq_lt : q < 2 ^ 64 := by omega
  have hdiv0 := Nat.div_add_mod msg0.length 136
  let Inv : Nat → VDec.IR.BlockId → List Val → SepProp := fun rem bid args =>
    ∃ₛ k : Nat,
      ⌜bid = 2 ∧ k < q ∧ rem = q - k ∧
        args = [.i64 (BitVec.ofNat 64 k), .i64 desc, .i64 (pl.atomAddr keccakRcAtom.id),
                .i64 (BitVec.ofNat 64 q), .i64 (BitVec.ofNat 64 msg0.length), .i64 out0, .i64 out1]⌝ ∗
      CodeAtomLoaded loadBlock136Atom pl ∗
      RODataAtomLoaded keccakRcAtom pl ∗
      ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
      ptsTo p0 dq0 msg0 ∗
      ptsTo p1 dq1 msg1 ∗
      ptsTo (ab 0 + 176#64) .full
        (packDualState (keccakAbsorbPrefix 17 msg0 k) (keccakAbsorbPrefix 17 msg1 k)) ∗
      scratchSlots11 (ab 0) ∗
      ((ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
        ptsTo p0 dq0 msg0 ∗
        ptsTo p1 dq1 msg1 ∗
        ptsTo (ab 0 + 176#64) .full
          (packDualState (keccakAbsorbPrefix 17 msg0 q) (keccakAbsorbPrefix 17 msg1 q)) ∗
        scratchSlots11 (ab 0)) -∗
       wpBlock onExit cfg mlkemKeccak2_136_06IR ab post 5
         [.i64 (BitVec.ofNat 64 q), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length),
          .i64 (pl.atomAddr keccakRcAtom.id), .i64 out0, .i64 out1] tailPost)
  have hloop := VDec.V2.wpBlock_nat_loop (onExit := onExit) (cfg := cfg) (fn := mlkemKeccak2_136_06IR)
    (allocaBase := ab) (post := post) (tailPost := tailPost) Inv (by
      intro rem bid args ih
      dsimp only [Inv]
      iStart as ⟨k, %hp, #hlb, #hrc, hdesc, hm0, hm1, hst, hscr, hcont⟩
      rcases hp with ⟨rfl, hk_lt, hrem_eq, rfl⟩
      have hk1_le : (k + 1) * 136 ≤ msg0.length := by omega
      have hblk0_len : ((msg0.drop (k * 136)).take 136).length = 136 := by simp; omega
      have hblk1_len : ((msg1.drop (k * 136)).take 136).length = 136 := by simp; omega
      set blk0 := (msg0.drop (k * 136)).take 136
      set blk1 := (msg1.drop (k * 136)).take 136
      set s0 := keccakAbsorbPrefix 17 msg0 k
      set s1 := keccakAbsorbPrefix 17 msg1 k
      iApply (VDec.V2.wpBlock_step (by rfl))
      rw [← List.take_append_drop 7 GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_2.ops]
      dsimp only [GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_2, List.take,
        List.cons_append, List.nil_append]
      wp_steps
      -- Call load_block<136>(ab 0 + 176, desc, 136 * k)
      iDestruct (Entails.of_eq (ptsTo_split_block136 p0 dq0 msg0 k hk1_le (by omega)))
        with [hm0] as [hm0_pre hm0_blk hm0_post]
      iDestruct (Entails.of_eq (ptsTo_split_block136 p1 dq1 msg1 k (by omega) (by omega)))
        with [hm1] as [hm1_pre hm1_blk hm1_post]
      iDestruct (fnSpecAt_loadBlock136 (pl := pl) (onExit := onExit) (dqDesc := dqDesc)
        (dq0 := dq0) (dq1 := dq1) (p0 := p0) (len0 := msg0.length) (p1 := p1) (len1 := msg1.length)
        (off := 136 * k) (s0 := s0) (s1 := s1) (blk0 := blk0) (blk1 := blk1))
        with [#hlb] as #hlbFn
      wp_call (loadBlock136CallSpec dqDesc dq0 dq1 p0 msg0.length p1 msg1.length (136 * k) s0 s1 blk0 blk1)
      iSplitL []
      · have hlbId :
            Generated.Crypto.rINvXs_NtNtCs47GgYOf4TGr_12libcrux_sha34simd5arm64INtNtB9_14generic_keccak11KeccakStateKj2_NtNtNtNtCs2kXltWtc1W_4core9core_arch10arm_shared4neon10uint64x2_tEINtNtB9_6traits6AbsorbKB1o_E10load_blockKj88_ECsfhQiQHXAZCx_14libcrux_ml_kemAtomId =
            loadBlock136Atom.id := rfl
        rw [hlbId]; iExact hlbFn
      iSplitL [hst hdesc hm0_blk hm1_blk]
      · simp only [loadBlock136CallSpec, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]
        iSplitL []
        · iPureIntro
          exact ⟨add_lsl4_lsl3_eq_mul136 k, hblk0_len, hblk1_len, by omega, by omega,
            hlt32, by omega, by omega, by omega⟩
        · iFrame
      simp only [loadBlock136CallSpec, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AtomSep.ABI.V2.AbiVal.as64]
      iIntros [hst hdesc hm0_blk hm1_blk]
      iDestruct (Entails.of_eq (ptsTo_split_block136 p0 dq0 msg0 k hk1_le (by omega)).symm)
        with [hm0_pre hm0_blk hm0_post] as hm0
      iDestruct (Entails.of_eq (ptsTo_split_block136 p1 dq1 msg1 k (by omega) (by omega)).symm)
        with [hm1_pre hm1_blk hm1_post] as hm1
      -- Load all 25 lanes into registers & jump to B3
      iApply (keccak136_06_b2_load_lanes (k := BitVec.ofNat 64 k) (q := BitVec.ofNat 64 q)
        (desc := desc) (len := BitVec.ofNat 64 msg0.length)
        (rcBase := pl.atomAddr keccakRcAtom.id) (out0 := out0) (out1 := out1)
        (s0 := keccakXorBlock 17 s0 blk0) (s1 := keccakXorBlock 17 s1 blk1))
      iSplitL [hst]; · iExact hst
      iSplitL [hscr]; · iExact hscr
      iIntros [hst hslots]
      -- Block 3: 24-round Keccak-f[1600] via pure computational reflection!
      iApply (wpBlock_keccak24_of_check spec136_06_L1 spec136_06_L1_check
        (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1)
        [.i64 (BitVec.ofNat 64 k), .i64 (BitVec.ofNat 64 q), .i64 desc,
         .i64 (BitVec.ofNat 64 msg0.length), .i64 out0, .i64 out1])
      iSplitL []; · iExact hrc
      iSplitL [hslots]; · iExact hslots
      iIntros [_hrc hslots]
      -- Block 4: store 25 lanes back, increment k, branch back to B2 or exit to B5
      iApply (keccak136_06_b4_store_lanes (k := k) (q := q)
        (desc := desc) (len := BitVec.ofNat 64 msg0.length)
        (rcBase := pl.atomAddr keccakRcAtom.id) (out0 := out0) (out1 := out1)
        (old0 := keccakXorBlock 17 s0 blk0) (old1 := keccakXorBlock 17 s1 blk1)
        (s0 := keccakF1600 (keccakXorBlock 17 s0 blk0))
        (s1 := keccakF1600 (keccakXorBlock 17 s1 blk1)) (by omega) hq_lt)
      iSplitL [hst]; · iExact hst
      iSplitL [hslots]; · iExact hslots
      iIntros [hst hscr]
      have hsucc0 : keccakF1600 (keccakXorBlock 17 s0 blk0) = keccakAbsorbPrefix 17 msg0 (k + 1) :=
        (keccakAbsorbPrefix_succ 17 msg0 k).symm
      have hsucc1 : keccakF1600 (keccakXorBlock 17 s1 blk1) = keccakAbsorbPrefix 17 msg1 (k + 1) :=
        (keccakAbsorbPrefix_succ 17 msg1 k).symm
      rw [hsucc0, hsucc1]
      split_ifs with hne
      · iApply (ih (q - (k + 1)) (by omega) 2 _)
        dsimp only [Inv]
        iExists (k + 1)
        iSplitL []; · iPureIntro; exact ⟨rfl, by omega, rfl, rfl⟩
        iFrame
      · have heq : k + 1 = q := Classical.byContradiction hne
        rw [heq]
        iApply hcont; iFrame)
  iStart as [#hlb #hrc hdesc hm0 hm1 hst hscr hcont]
  -- Block 1 (3 ops: k = 0, jump to B2)
  wp_steps
  wp_jump
  rw [show packDualState keccakZeroState keccakZeroState =
      packDualState (keccakAbsorbPrefix 17 msg0 0) (keccakAbsorbPrefix 17 msg1 0) by
    rw [keccakAbsorbPrefix_zero, keccakAbsorbPrefix_zero]]
  iApply (hloop q 2 _)
  dsimp only [Inv]
  iExists 0
  iSplitL []; · iPureIntro; exact ⟨rfl, hq_pos, by omega, rfl⟩
  iFrame

private theorem keccak136_06_b5_pad {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {dqDesc dq0 : Dfrac} {desc p0 out0 out1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp}
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp0_bnd : p0.toNat + msg0.length ≤ 2 ^ 64)
    (hpad0_bnd : (ab 0 + 576#64).toNat + 136 ≤ 2 ^ 64) :
    (CodeAtomLoaded memcpyAtom pl ∗
     ptsTo desc dqDesc (leBytes64 p0) ∗
     ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
     ptsTo p0 dq0 msg0 ∗
     ptsToUninit (ab 0 + 576#64) 136 ∗
     ptsToUninit (ab 0 + 720#64) 136 ∗
     ((ptsTo desc dqDesc (leBytes64 p0) ∗
       ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
       ptsTo p0 dq0 msg0 ∗
       ptsTo (ab 0 + 576#64) .full (keccakLastBlock 136 0x06#8 msg0) ∗
       ptsTo (ab 0 + 720#64) .full (List.replicate 136 0#8)) -∗
      wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints 16 .sysv)
        mlkemKeccak2_136_06IR ab post 6
        [.i64 desc, .i64 (BitVec.ofNat 64 (msg0.length % 136)),
         .i64 (BitVec.ofNat 64 (136 * (msg0.length / 136))),
         .i64 6#64, .i64 (pl.atomAddr keccakRcAtom.id), .i64 out0, .i64 out1] tailPost)) ⊢
    wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints 16 .sysv)
      mlkemKeccak2_136_06IR ab post 5
      [.i64 (BitVec.ofNat 64 (msg0.length / 136)), .i64 desc, .i64 (BitVec.ofNat 64 msg0.length),
       .i64 (pl.atomAddr keccakRcAtom.id), .i64 out0, .i64 out1] tailPost := by
  set q := msg0.length / 136
  set remLen := msg0.length % 136
  set rem0 := msg0.drop (136 * q)
  have hdiv0 := Nat.div_add_mod msg0.length 136
  have hle0 : q * 136 ≤ msg0.length := by omega
  have hrem0_len : rem0.length = remLen := by simp [rem0, remLen]; omega
  have hrem0_lt : rem0.length < 136 := by rw [hrem0_len]; exact Nat.mod_lt _ (by decide)
  have hrem0_eq : rem0 = msg0.drop ((msg0.length / 136) * 136) := by simp [rem0, q, Nat.mul_comm]
  have hmul_q : ((BitVec.ofNat 64 q + (BitVec.ofNat 64 q <<< 4)) <<< 3) = BitVec.ofNat 64 (136 * q) :=
    add_lsl4_lsl3_eq_mul136 q
  have hsub_q : BitVec.ofNat 64 msg0.length - BitVec.ofNat 64 (136 * q) = BitVec.ofNat 64 remLen := by
    rw [bv64_sub_of_le_nat (by omega) (by omega)]
    congr 1; omega
  have hmc0_dst : (ab 0 + 576#64).toNat + remLen ≤ 2 ^ 64 := by omega
  have hmc0_src : (p0 + BitVec.ofNat 64 (136 * q)).toNat + remLen ≤ 2 ^ 64 := by
    have := rem136_src_bound (p := p0) (len := msg0.length) (q := q) hle0 hp0_bnd
    have hsub : msg0.length - q * 136 = remLen := by omega
    rwa [hsub] at this
  iStart as [#hmc hd0 hd3 hm0 hupad0 hupad1 hcont]
  have hsp0_128_8 := split_uninit_136_128_8 (ab 0 + 576#64)
  simp only [AtomSep.atomAddr_add_off_add] at hsp0_128_8
  iDestruct (Entails.of_eq hsp0_128_8) with [hupad0] as [up0_128 up0_8]
  -- Step up to the 4 storePairQ zeroing pad0 (stops because up0_128 has size 128)
  wp_steps
  have hsp0_4x32 := split_uninit_128_4x32 (ab 0 + 576#64)
  simp only [AtomSep.atomAddr_add_off_add] at hsp0_4x32
  iDestruct (Entails.of_eq hsp0_4x32) with [up0_128] as [up0_0 up0_32 up0_64 up0_96]
  iApply (wpOps_storeZeroPairQ_uninit)
  simp only [VDec.IR.Val.as64]; iSplitL [up0_0]; · iExact up0_0
  iIntros hp0_0; iterate 3 wp_step
  iApply (wpOps_storeZeroPairQ_uninit)
  simp only [VDec.IR.Val.as64]; iSplitL [up0_32]; · iExact up0_32
  iIntros hp0_32; iterate 4 wp_step
  iApply (wpOps_storeZeroPairQ_uninit)
  simp only [VDec.IR.Val.as64]; iSplitL [up0_64]; · iExact up0_64
  iIntros hp0_64; iterate 3 wp_step
  iApply (wpOps_storeZeroPairQ_uninit)
  simp only [VDec.IR.Val.as64]; iSplitL [up0_96]; · iExact up0_96
  iIntros hp0_96; wp_step
  rw [leBytes64_zero_eq]
  have hm0_z136 := merge_zero_136_32s (ab 0 + 576#64)
  simp only [AtomSep.atomAddr_add_off_add] at hm0_z136
  iDestruct (Entails.of_eq hm0_z136) with [hp0_0 hp0_32 hp0_64 hp0_96 up0_8] as hpad0
  -- Call memcpy(ab 0 + 576, p0 + 136 * q, remLen)
  rw [hmul_q, hsub_q]
  iDestruct (Entails.of_eq (replicate_split_at (ab 0 + 576#64) (rateBytes := 136)
    (remLen := remLen) (by omega) (by decide))) with [hpad0] as [hpad0_pre hpad0_tail]
  have hsp_msg0 := ptsTo_split_drop p0 dq0 msg0 (q * 136) hle0 (by omega)
  rw [Nat.mul_comm q 136] at hsp_msg0
  iDestruct (Entails.of_eq hsp_msg0) with [hm0] as [hm0_pre hm0_rem]
  iDestruct (fnSpecAt_memcpy_full (onExit := onExit) (entry := pl.symAddr "memcpy")
    (dq := dq0) (dstBs := List.replicate remLen 0#8) (srcBs := rem0)
    (n := remLen) (stackNeed := 0) (memcpy_sym_ok dq0 _ _ hpl.sym_memcpy))
    with [#hmc] as #hmc0
  wp_call (memcpyFullCallSpec dq0 (List.replicate remLen 0#8) rem0 remLen 0)
  iSplitL [hpad0_pre hm0_rem]
  · dsimp only [memcpyFullCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨by simp, hrem0_len, rfl, hmc0_dst, hmc0_src⟩
    iFrame
  dsimp only [memcpyFullCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iIntros %_mc0 [%_hmc0_ret hpad0_msg hm0_rem]
  iDestruct (Entails.of_eq hsp_msg0.symm) with [hm0_pre hm0_rem] as hm0
  -- Store 0x06 at ab 0 + 576 + remLen, load pad0[135], load len1, zero pad1, store pad0[135] |= 0x80
  have hsp0_strb := pad_pre_strb (ab 0 + 576#64) (rateBytes := 136) (remLen := remLen) (by omega) (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hsp0_strb
  iDestruct (Entails.of_eq hsp0_strb) with [hpad0_tail] as [hpad0_ds hpad0_rem]
  wp_steps
  have hm0_strb := pad_after_strb_merge (ab 0 + 576#64) (rateBytes := 136) 0x06#8 rem0 hrem0_lt (by decide)
  rw [hrem0_len] at hm0_strb
  simp only [AtomSep.atomAddr_add_off_add] at hm0_strb
  iDestruct (Entails.of_eq hm0_strb) with [hpad0_msg hpad0_ds hpad0_rem] as hpad0_prelast
  have hsp0_last := pad0_split_last (ab 0 + 576#64) (rateBytes := 136) (by decide) 0x06#8 rem0 hrem0_lt (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hsp0_last
  iDestruct (Entails.of_eq hsp0_last) with [hpad0_prelast] as [hpad0_135 hpad0_last]
  have hsp1_128_8 := split_uninit_136_128_8 (ab 0 + 720#64)
  simp only [AtomSep.atomAddr_add_off_add] at hsp1_128_8
  iDestruct (Entails.of_eq hsp1_128_8) with [hupad1] as [up1_128 up1_8]
  wp_steps
  have hsp1_4x32 := split_uninit_128_4x32 (ab 0 + 720#64)
  simp only [AtomSep.atomAddr_add_off_add] at hsp1_4x32
  iDestruct (Entails.of_eq hsp1_4x32) with [up1_128] as [up1_0 up1_32 up1_64 up1_96]
  iApply (wpOps_storeZeroPairQ_uninit)
  simp only [VDec.IR.Val.as64]; iSplitL [up1_0]; · iExact up1_0
  iIntros hp1_0; wp_step
  iApply (wpOps_storeZeroPairQ_uninit)
  simp only [VDec.IR.Val.as64]; iSplitL [up1_32]; · iExact up1_32
  iIntros hp1_32; wp_step
  iApply (wpOps_storeZeroPairQ_uninit)
  simp only [VDec.IR.Val.as64]; iSplitL [up1_64]; · iExact up1_64
  iIntros hp1_64; wp_step
  iApply (wpOps_storeZeroPairQ_uninit)
  simp only [VDec.IR.Val.as64]; iSplitL [up1_96]; · iExact up1_96
  iIntros hp1_96; wp_steps
  rw [truncate8_or32_0x80, leBytes64_zero_eq, hrem0_eq]
  have hm0_last := pad0_merge_last (ab 0 + 576#64) (rateBytes := 136) (by decide) (ds := 0x06#8)
    (by decide) msg0 (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hm0_last
  iDestruct (Entails.of_eq hm0_last) with [hpad0_135 hpad0_last] as hpad0
  have hm1_z136 := merge_zero_136_32s (ab 0 + 720#64)
  simp only [AtomSep.atomAddr_add_off_add] at hm1_z136
  iDestruct (Entails.of_eq hm1_z136) with [hp1_0 hp1_32 hp1_64 hp1_96 up1_8] as hpad1
  wp_branch hbr5
  · rw [hlen_eq, condHolds_HI_self_false] at hbr5; cases hbr5
  · rw [show BitVec.zeroExtend 64 (6#32) = 6#64 from rfl]
    iApply hcont; iFrame

private abbrev mkEnv96 (dead : Nat → Val)
    (v3 v4 v8 v9 v16 v20 v35 v36 v48 v62 v65 v81 v89 v90 v91 : Val) : List Val :=
  [dead 0, dead 1, dead 2, v3, v4, dead 5, dead 6, dead 7, v8, v9,
   dead 10, dead 11, dead 12, dead 13, dead 14, dead 15, v16, dead 17, dead 18, dead 19,
   v20, dead 21, dead 22, dead 23, dead 24, dead 25, dead 26, dead 27, dead 28, dead 29,
   dead 30, dead 31, dead 32, dead 33, dead 34, v35, v36, dead 37, dead 38, dead 39,
   dead 40, dead 41, dead 42, dead 43, dead 44, dead 45, dead 46, dead 47, v48, dead 49,
   dead 50, dead 51, dead 52, dead 53, dead 54, dead 55, dead 56, dead 57, dead 58, dead 59,
   dead 60, dead 61, v62, dead 63, dead 64, v65, dead 66, dead 67, dead 68, dead 69,
   dead 70, dead 71, dead 72, dead 73, dead 74, dead 75, dead 76, dead 77, dead 78, dead 79,
   dead 80, v81, dead 82, dead 83, dead 84, dead 85, dead 86, dead 87, dead 88, v89,
   v90, v91, dead 92, dead 93, dead 94, dead 95]

private theorem k_eq_mkEnv96 {K : List Val → SepProp} (E : List Val)
    (v3 v4 v8 v9 v16 v20 v35 v36 v48 v62 v65 v81 v89 v90 v91 : Val)
    (h : E = mkEnv96 (fun i => E.getD i (.i64 0#64)) v3 v4 v8 v9 v16 v20 v35 v36 v48 v62 v65 v81 v89 v90 v91) :
    K (mkEnv96 (fun i => E.getD i (.i64 0#64)) v3 v4 v8 v9 v16 v20 v35 v36 v48 v62 v65 v81 v89 v90 v91) ⊢ K E :=
  Entails.of_eq (congrArg K h.symm)

private theorem keccak136_06_b6_xor_part1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {rcBase out0 out1 desc p1 : BitVec 64}
    {remLen q : Nat} {s0 s1 : KeccakState} {msg0 msg1 : List (BitVec 8)}
    {K : List Val → SepProp} :
    let blk0 := keccakLastBlock 136 0x06#8 msg0
    let blk1 := keccakLastBlock 136 0x06#8 msg1
    let s0' := keccakXorBlock 17 s0 blk0
    let s1' := keccakXorBlock 17 s1 blk1
    let pad1Pre := padPreLast 136 0x06#8 (msg1.drop ((msg1.length / 136) * 136))
    (ptsTo (ab 0 + 176#64) .full (leBytes128 (dualLane s0 s1 0)) ∗
     ptsTo (ab 0 + 192#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
     ptsTo (ab 0 + 208#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
     ptsTo (ab 0 + 224#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
     ptsTo (ab 0 + 240#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
     ptsTo (ab 0 + 256#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
     ptsTo (ab 0 + 496#64) .full (leBytes128 (dualLane s0 s1 20)) ∗
     ptsTo (ab 0 + 512#64) .full (leBytes128 (dualLane s0 s1 21)) ∗
     ptsTo (ab 0 + 528#64) .full (leBytes128 (dualLane s0 s1 22)) ∗
     ptsTo (ab 0 + 576#64) .full (leBytes128 (word128OfBytesLE blk0 0)) ∗
     ptsTo (ab 0 + 592#64) .full (leBytes128 (word128OfBytesLE blk0 16)) ∗
     ptsTo (ab 0 + 608#64) .full (leBytes128 (word128OfBytesLE blk0 32)) ∗
     ptsTo (ab 0 + 624#64) .full (leBytes128 (word128OfBytesLE blk0 48)) ∗
     ptsTo (ab 0 + 720#64) .full (leBytes128 (word128OfBytesLE blk1 0)) ∗
     ptsTo (ab 0 + 736#64) .full (leBytes128 (word128OfBytesLE blk1 16)) ∗
     ptsTo (ab 0 + 752#64) .full (leBytes128 (word128OfBytesLE blk1 32)) ∗
     ptsTo (ab 0 + 768#64) .full (leBytes128 (word128OfBytesLE blk1 48)) ∗
     ptsTo (ab 0 + 784#64) .full (leBytes128 (word128OfBytesLE blk1 64)) ∗
     ptsTo (ab 0 + 800#64) .full (leBytes128 (word128OfBytesLE blk1 80)) ∗
     ptsTo (ab 0 + 848#64) .full ((pad1Pre.take 135).drop 128) ∗
     ptsTo (ab 0 + 855#64) .full [pad1Pre.getD 135 0#8] ∗
     (∀ₛ dead : Nat → Val,
       (ptsTo (ab 0 + 176#64) .full (leBytes128 (dualLane s0' s1' 0)) ∗
        ptsTo (ab 0 + 192#64) .full (leBytes128 (dualLane s0' s1' 1)) ∗
        ptsTo (ab 0 + 208#64) .full (leBytes128 (dualLane s0' s1' 2)) ∗
        ptsTo (ab 0 + 224#64) .full (leBytes128 (dualLane s0' s1' 3)) ∗
        ptsTo (ab 0 + 240#64) .full (leBytes128 (dualLane s0' s1' 4)) ∗
        ptsTo (ab 0 + 256#64) .full (leBytes128 (dualLane s0' s1' 5)) ∗
        ptsTo (ab 0 + 496#64) .full (leBytes128 (dualLane s0 s1 20)) ∗
        ptsTo (ab 0 + 512#64) .full (leBytes128 (dualLane s0 s1 21)) ∗
        ptsTo (ab 0 + 528#64) .full (leBytes128 (dualLane s0 s1 22)) ∗
        ptsTo (ab 0 + 576#64) .full (leBytes128 (word128OfBytesLE blk0 0)) ∗
        ptsTo (ab 0 + 592#64) .full (leBytes128 (word128OfBytesLE blk0 16)) ∗
        ptsTo (ab 0 + 608#64) .full (leBytes128 (word128OfBytesLE blk0 32)) ∗
        ptsTo (ab 0 + 624#64) .full (leBytes128 (word128OfBytesLE blk0 48)) ∗
        ptsTo (ab 0 + 720#64) .full (leBytes128 (word128OfBytesLE blk1 0)) ∗
        ptsTo (ab 0 + 736#64) .full (leBytes128 (word128OfBytesLE blk1 16)) ∗
        ptsTo (ab 0 + 752#64) .full (leBytes128 (word128OfBytesLE blk1 32)) ∗
        ptsTo (ab 0 + 768#64) .full (leBytes128 (word128OfBytesLE blk1 48)) ∗
        ptsTo (ab 0 + 784#64) .full (leBytes128 (word128OfBytesLE blk1 64)) ∗
        ptsTo (ab 0 + 800#64) .full (leBytes128 (word128OfBytesLE blk1 80)) ∗
        ptsTo (ab 0 + 848#64) .full (leBytes64 (word64OfBytesLE blk1 128))) -∗
       K (mkEnv96 dead
         (.v128 (dualLane s0' s1' 3)) (.v128 (dualLane s0' s1' 2))
         (.v128 (word128OfBytesLE blk1 80)) (.v128 (word128OfBytesLE blk1 64))
         (.v128 (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE blk0 48) (word128OfBytesLE blk1 48)))
         (.v128 (dualLane s0 s1 20)) (.v128 (dualLane s0 s1 22)) (.v128 (dualLane s0 s1 21))
         (.v128 (word128OfBytesLE blk1 48)) (.i64 0#64) (.v128 (word128OfBytesLE blk0 48))
         (.i64 (ab 0 + 720#64)) (.i64 out1) (.i64 out0) (.i64 rcBase)))) ⊢
    wpOps onExit cfg ab
      ((GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_6.ops.drop 12).take 72)
      [.i32 (BitVec.truncate 32 6#64), .i64 (ab 0 + BitVec.ofNat 64 (720 + remLen)),
       .i64 (ab 0 + 720#64), .i64 (ab 0 + 720#64), .i64 (ab 0 + 720#64),
       .i64 (p1 + BitVec.ofNat 64 (136 * q)), .i64 (BitVec.ofNat 64 remLen),
       .i64 0#64, .i64 p1, .i64 (desc + 16#64), .i64 16#64,
       .i64 out1, .i64 out0, .i64 rcBase, .i64 6#64,
       .i64 (BitVec.ofNat 64 (136 * q)), .i64 (BitVec.ofNat 64 remLen), .i64 desc]
      K := by
  dsimp only
  set blk0 := keccakLastBlock 136 0x06#8 msg0
  set blk1 := keccakLastBlock 136 0x06#8 msg1
  set s0' := keccakXorBlock 17 s0 blk0
  set s1' := keccakXorBlock 17 s1 blk1
  iStart as [l0 l1 l2 l3 l4 l5 l20 l21 l22 p0_0 p0_1 p0_2 p0_3 p1_0 p1_1 p1_2 p1_3 p1_4 p1_5 p1_tail7 hpad1B hcont]
  dsimp only [GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_6, List.drop, List.take]
  wp_steps; step_lpq 0x240 p0_0 p0_1
  wp_steps; step_lpq 720 p1_0 p1_1
  wp_steps; step_lpq 0x260 p0_2 p0_3
  wp_steps; step_lpq 0xb0 l0 l1
  wp_steps; step_lpq 752 p1_2 p1_3
  wp_steps; step_lpq 0xd0 l2 l3
  wp_steps
  rw [truncate8_or32_0x80]
  have hm_tail8 := pad136_merge_tail8 (ab 0 + 720#64) (ds := 0x06#8) (by decide) msg1
  simp only [AtomSep.atomAddr_add_off_add] at hm_tail8
  rw [← List.getD_eq_getElem?_getD]
  iDestruct (Entails.of_eq hm_tail8) with [p1_tail7 hpad1B] as p1_8
  step_lpq 0x200 l21 l22
  wp_steps; step_lpq 0xf0 l4 l5
  wp_steps; step_spq 0xb0 l0 l1
  wp_steps; step_spq 0xd0 l2 l3
  wp_steps; step_lpq 784 p1_4 p1_5
  wp_steps; step_lpq 0xd0 l2 l3
  wp_steps; step_spq 0xf0 l4 l5
  wp_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  have hL0 := xor_zip1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 0 0 rfl (by decide)
  have hL1 := xor_zip2_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 0 1 rfl (by decide)
  have hL2 := xor_zip1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 16 2 rfl (by decide)
  have hL3 := xor_zip2_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 16 3 rfl (by decide)
  have hL4 := xor_zip1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 32 4 rfl (by decide)
  have hL5 := xor_zip2_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 32 5 rfl (by decide)
  rw [hL0, hL1, hL2, hL3, hL4, hL5]
  iApply (k_eq_mkEnv96 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl)
  iApply hcont
  iFrame

private abbrev mkEnv143 (dead : Nat → Val)
    (v3 v4 v8 v9 v18 v19 v50 v51 v67 v82 v83 v109 v128 v136 v137 v138 : Val) : List Val :=
  [dead 0, dead 1, dead 2, v3, v4, dead 5, dead 6, dead 7, v8, v9,
   dead 10, dead 11, dead 12, dead 13, dead 14, dead 15, dead 16, dead 17, v18, v19,
   dead 20, dead 21, dead 22, dead 23, dead 24, dead 25, dead 26, dead 27, dead 28, dead 29,
   dead 30, dead 31, dead 32, dead 33, dead 34, dead 35, dead 36, dead 37, dead 38, dead 39,
   dead 40, dead 41, dead 42, dead 43, dead 44, dead 45, dead 46, dead 47, dead 48, dead 49,
   v50, v51, dead 52, dead 53, dead 54, dead 55, dead 56, dead 57, dead 58, dead 59,
   dead 60, dead 61, dead 62, dead 63, dead 64, dead 65, dead 66, v67, dead 68, dead 69,
   dead 70, dead 71, dead 72, dead 73, dead 74, dead 75, dead 76, dead 77, dead 78, dead 79,
   dead 80, dead 81, v82, v83, dead 84, dead 85, dead 86, dead 87, dead 88, dead 89,
   dead 90, dead 91, dead 92, dead 93, dead 94, dead 95, dead 96, dead 97, dead 98, dead 99,
   dead 100, dead 101, dead 102, dead 103, dead 104, dead 105, dead 106, dead 107, dead 108, v109,
   dead 110, dead 111, dead 112, dead 113, dead 114, dead 115, dead 116, dead 117, dead 118, dead 119,
   dead 120, dead 121, dead 122, dead 123, dead 124, dead 125, dead 126, dead 127, v128, dead 129,
   dead 130, dead 131, dead 132, dead 133, dead 134, dead 135, v136, v137, v138, dead 139,
   dead 140, dead 141, dead 142]

private theorem k_eq_mkEnv143 {K : List Val → SepProp} (E : List Val)
    (v3 v4 v8 v9 v18 v19 v50 v51 v67 v82 v83 v109 v128 v136 v137 v138 : Val)
    (h : E = mkEnv143 (fun i => E.getD i (.i64 0#64))
      v3 v4 v8 v9 v18 v19 v50 v51 v67 v82 v83 v109 v128 v136 v137 v138) :
    K (mkEnv143 (fun i => E.getD i (.i64 0#64))
      v3 v4 v8 v9 v18 v19 v50 v51 v67 v82 v83 v109 v128 v136 v137 v138) ⊢ K E :=
  Entails.of_eq (congrArg K h.symm)

private theorem keccak136_06_b6_xor_part2a {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {rcBase out0 out1 : BitVec 64}
    {s0 s1 : KeccakState} {msg0 msg1 : List (BitVec 8)}
    {dead : Nat → Val} {K : List Val → SepProp} :
    let blk0 := keccakLastBlock 136 0x06#8 msg0
    let blk1 := keccakLastBlock 136 0x06#8 msg1
    let s0' := keccakXorBlock 17 s0 blk0
    let s1' := keccakXorBlock 17 s1 blk1
    (ptsTo (ab 0 + 272#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
     ptsTo (ab 0 + 288#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
     ptsTo (ab 0 + 304#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
     ptsTo (ab 0 + 320#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
     ptsTo (ab 0 + 336#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
     ptsTo (ab 0 + 352#64) .full (leBytes128 (dualLane s0 s1 11)) ∗
     ptsTo (ab 0 + 640#64) .full (leBytes128 (word128OfBytesLE blk0 64)) ∗
     ptsTo (ab 0 + 656#64) .full (leBytes128 (word128OfBytesLE blk0 80)) ∗
     ptsTo (ab 0 + 672#64) .full (leBytes128 (word128OfBytesLE blk0 96)) ∗
     ptsTo (ab 0 + 688#64) .full (leBytes128 (word128OfBytesLE blk0 112)) ∗
     scratchSlot128 (ab 0 + 96#64) ∗
     scratchSlot128 (ab 0 + 112#64) ∗
     scratchSlot128 (ab 0 + 128#64) ∗
     scratchSlot128 (ab 0 + 144#64) ∗
     (∀ₛ dead2 : Nat → Val,
       (ptsTo (ab 0 + 272#64) .full (leBytes128 (dualLane s0' s1' 6)) ∗
        ptsTo (ab 0 + 288#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
        ptsTo (ab 0 + 304#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
        ptsTo (ab 0 + 320#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
        ptsTo (ab 0 + 336#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
        ptsTo (ab 0 + 352#64) .full (leBytes128 (dualLane s0 s1 11)) ∗
        ptsTo (ab 0 + 640#64) .full (leBytes128 (word128OfBytesLE blk0 64)) ∗
        ptsTo (ab 0 + 656#64) .full (leBytes128 (word128OfBytesLE blk0 80)) ∗
        ptsTo (ab 0 + 672#64) .full (leBytes128 (word128OfBytesLE blk0 96)) ∗
        ptsTo (ab 0 + 688#64) .full (leBytes128 (word128OfBytesLE blk0 112)) ∗
        ptsTo (ab 0 + 96#64) .full (leBytes128 (dualLane s0' s1' 7)) ∗
        ptsTo (ab 0 + 112#64) .full (leBytes128 (dualLane s0' s1' 6)) ∗
        ptsTo (ab 0 + 128#64) .full (leBytes128 (dualLane s0' s1' 9)) ∗
        ptsTo (ab 0 + 144#64) .full (leBytes128 (dualLane s0' s1' 8))) -∗
       K (mkEnv143 dead2
         (.v128 (dualLane s0 s1 11)) (.v128 (dualLane s0 s1 10))
         (.v128 (word128OfBytesLE blk0 112)) (.v128 (word128OfBytesLE blk0 96))
         (.v128 (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE blk0 80) (word128OfBytesLE blk1 80)))
         (.v128 (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE blk0 80) (word128OfBytesLE blk1 80)))
         (.v128 (dualLane s0' s1' 3)) (.v128 (dualLane s0' s1' 2))
         (.v128 (dualLane s0 s1 20)) (.v128 (dualLane s0 s1 22)) (.v128 (dualLane s0 s1 21))
         (.i64 0#64) (.i64 (ab 0 + 720#64)) (.i64 out1) (.i64 out0) (.i64 rcBase)))) ⊢
    wpOps onExit cfg ab
      (((GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_6.ops.drop 12).drop 72).take 45)
      (mkEnv96 dead
        (.v128 (dualLane s0' s1' 3)) (.v128 (dualLane s0' s1' 2))
        (.v128 (word128OfBytesLE blk1 80)) (.v128 (word128OfBytesLE blk1 64))
        (.v128 (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE blk0 48) (word128OfBytesLE blk1 48)))
        (.v128 (dualLane s0 s1 20)) (.v128 (dualLane s0 s1 22)) (.v128 (dualLane s0 s1 21))
        (.v128 (word128OfBytesLE blk1 48)) (.i64 0#64) (.v128 (word128OfBytesLE blk0 48))
        (.i64 (ab 0 + 720#64)) (.i64 out1) (.i64 out0) (.i64 rcBase))
      K := by
  dsimp only
  set blk0 := keccakLastBlock 136 0x06#8 msg0
  set blk1 := keccakLastBlock 136 0x06#8 msg1
  set s0' := keccakXorBlock 17 s0 blk0
  set s1' := keccakXorBlock 17 s1 blk1
  iStart as [l6 l7 l8 l9 l10 l11 p0_4 p0_5 p0_6 p0_7 sc6 sc7 sc8 sc9 hcont]
  dsimp only [GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_6, List.drop, List.take]
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [sc6] as ⟨v6, hs96⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [sc7] as ⟨v7, hs112⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [sc8] as ⟨v8, hs128⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [sc9] as ⟨v9, hs144⟩
  wp_steps; step_lpq 0x110 l6 l7
  wp_steps; step_lpq 0x280 p0_4 p0_5
  wp_steps; step_lpq 0x130 l8 l9
  wp_steps; step_spq 0x60 hs96 hs112
  wp_steps; step_lpq 0x2a0 p0_6 p0_7
  wp_steps; step_lpq 0x150 l10 l11
  wp_steps; step_spq 0x80 hs128 hs144
  wp_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  have hL6 := xor_zip1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 48 6 rfl (by decide)
  have hL7 := xor_zip2_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 48 7 rfl (by decide)
  have hL8 := xor_zip1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 64 8 rfl (by decide)
  have hL9 := xor_zip2_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 64 9 rfl (by decide)
  rw [hL6, hL7, hL8, hL9]
  iApply (k_eq_mkEnv143 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl)
  iApply hcont
  iFrame

private theorem keccak136_06_b6_xor_part2b {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {rcBase out0 out1 : BitVec 64}
    {s0 s1 : KeccakState} {msg0 msg1 : List (BitVec 8)}
    {dead2 : Nat → Val} {post tailPost : List Val → SepProp} :
    let blk0 := keccakLastBlock 136 0x06#8 msg0
    let blk1 := keccakLastBlock 136 0x06#8 msg1
    let s0' := keccakXorBlock 17 s0 blk0
    let s1' := keccakXorBlock 17 s1 blk1
    (ptsTo (ab 0 + 176#64) .full (leBytes128 (dualLane s0' s1' 0)) ∗
     ptsTo (ab 0 + 192#64) .full (leBytes128 (dualLane s0' s1' 1)) ∗
     ptsTo (ab 0 + 240#64) .full (leBytes128 (dualLane s0' s1' 4)) ∗
     ptsTo (ab 0 + 256#64) .full (leBytes128 (dualLane s0' s1' 5)) ∗
     ptsTo (ab 0 + 368#64) .full (leBytes128 (dualLane s0 s1 12)) ∗
     ptsTo (ab 0 + 384#64) .full (leBytes128 (dualLane s0 s1 13)) ∗
     ptsTo (ab 0 + 400#64) .full (leBytes128 (dualLane s0 s1 14)) ∗
     ptsTo (ab 0 + 416#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
     ptsTo (ab 0 + 432#64) .full (leBytes128 (dualLane s0 s1 16)) ∗
     ptsTo (ab 0 + 448#64) .full (leBytes128 (dualLane s0 s1 17)) ∗
     ptsTo (ab 0 + 464#64) .full (leBytes128 (dualLane s0 s1 18)) ∗
     ptsTo (ab 0 + 480#64) .full (leBytes128 (dualLane s0 s1 19)) ∗
     ptsTo (ab 0 + 544#64) .full (leBytes128 (dualLane s0 s1 23)) ∗
     ptsTo (ab 0 + 560#64) .full (leBytes128 (dualLane s0 s1 24)) ∗
     ptsTo (ab 0 + 704#64) .full (leBytes64 (word64OfBytesLE blk0 128)) ∗
     ptsTo (ab 0 + 816#64) .full (leBytes128 (word128OfBytesLE blk1 96)) ∗
     ptsTo (ab 0 + 832#64) .full (leBytes128 (word128OfBytesLE blk1 112)) ∗
     ptsTo (ab 0 + 848#64) .full (leBytes64 (word64OfBytesLE blk1 128)) ∗
     scratchSlot128 (ab 0 + 160#64) ∗
     ((ptsTo (ab 0 + 160#64) .full (leBytes128 (dualLane s0' s1' 4)) ∗
       ptsTo (ab 0 + 176#64) .full (leBytes128 (dualLane s0' s1' 0)) ∗
       ptsTo (ab 0 + 192#64) .full (leBytes128 (dualLane s0' s1' 1)) ∗
       ptsTo (ab 0 + 240#64) .full (leBytes128 (dualLane s0' s1' 4)) ∗
       ptsTo (ab 0 + 256#64) .full (leBytes128 (dualLane s0' s1' 5)) ∗
       ptsTo (ab 0 + 368#64) .full (leBytes128 (dualLane s0 s1 12)) ∗
       ptsTo (ab 0 + 384#64) .full (leBytes128 (dualLane s0 s1 13)) ∗
       ptsTo (ab 0 + 400#64) .full (leBytes128 (dualLane s0 s1 14)) ∗
       ptsTo (ab 0 + 416#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
       ptsTo (ab 0 + 432#64) .full (leBytes128 (dualLane s0 s1 16)) ∗
       ptsTo (ab 0 + 448#64) .full (leBytes128 (dualLane s0 s1 17)) ∗
       ptsTo (ab 0 + 464#64) .full (leBytes128 (dualLane s0 s1 18)) ∗
       ptsTo (ab 0 + 480#64) .full (leBytes128 (dualLane s0 s1 19)) ∗
       ptsTo (ab 0 + 544#64) .full (leBytes128 (dualLane s0 s1 23)) ∗
       ptsTo (ab 0 + 560#64) .full (leBytes128 (dualLane s0 s1 24)) ∗
       ptsTo (ab 0 + 704#64) .full (leBytes64 (word64OfBytesLE blk0 128)) ∗
       ptsTo (ab 0 + 816#64) .full (leBytes128 (word128OfBytesLE blk1 96)) ∗
       ptsTo (ab 0 + 832#64) .full (leBytes128 (word128OfBytesLE blk1 112)) ∗
       ptsTo (ab 0 + 848#64) .full (leBytes64 (word64OfBytesLE blk1 128))) -∗
      wpBlock onExit cfg mlkemKeccak2_136_06IR ab post 7
        (evalLoopParams s0' s1' rcBase 0#64 [.i64 out0, .i64 out1, .i64 (ab 0 + 720#64)]
          spec136_06_L2.params) tailPost)) ⊢
    wpOps onExit cfg ab
      (((GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_6.ops.drop 12).drop 72).drop 45)
      (mkEnv143 dead2
        (.v128 (dualLane s0 s1 11)) (.v128 (dualLane s0 s1 10))
        (.v128 (word128OfBytesLE blk0 112)) (.v128 (word128OfBytesLE blk0 96))
        (.v128 (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (word128OfBytesLE blk0 80) (word128OfBytesLE blk1 80)))
        (.v128 (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (word128OfBytesLE blk0 80) (word128OfBytesLE blk1 80)))
        (.v128 (dualLane s0' s1' 3)) (.v128 (dualLane s0' s1' 2))
        (.v128 (dualLane s0 s1 20)) (.v128 (dualLane s0 s1 22)) (.v128 (dualLane s0 s1 21))
        (.i64 0#64) (.i64 (ab 0 + 720#64)) (.i64 out1) (.i64 out0) (.i64 rcBase))
      (fun env => VDec.V2.wpTerm onExit cfg
        (fun bid args => wpBlock onExit cfg mlkemKeccak2_136_06IR ab post bid args tailPost) post
        GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_6.term env
        mlkemKeccak2_136_06IR.allocas ab tailPost) := by
  dsimp only
  set blk0 := keccakLastBlock 136 0x06#8 msg0
  set blk1 := keccakLastBlock 136 0x06#8 msg1
  set s0' := keccakXorBlock 17 s0 blk0
  set s1' := keccakXorBlock 17 s1 blk1
  iStart as [l0 l1 l4 l5 l12 l13 l14 l15 l16 l17 l18 l19 l23 l24 p0_8 p1_6 p1_7 p1_8 sc10 hcont]
  dsimp only [GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_6, List.drop]
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [sc10] as ⟨v10, hs160⟩
  wp_steps; step_lpq 816 p1_6 p1_7
  wp_steps; step_lpq 0x170 l12 l13
  wp_steps; step_lpq 0x190 l14 l15
  wp_steps; step_lpq 0x1b0 l16 l17
  wp_steps; step_lpq 0x1d0 l18 l19
  wp_steps; step_lpq 0x220 l23 l24
  wp_steps; step_lpq 0xb0 l0 l1
  wp_steps; step_lpq 0xf0 l4 l5
  wp_steps
  wp_jump
  dsimp only [VDec.IR.envGet, mkEnv143]
  have hL10 := xor_zip1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 80 10 rfl (by decide)
  have hL11 := xor_zip2_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 80 11 rfl (by decide)
  have hL12 := xor_zip1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 96 12 rfl (by decide)
  have hL13 := xor_zip2_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 96 13 rfl (by decide)
  have hL14 := xor_zip1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 112 14 rfl (by decide)
  have hL15 := xor_zip2_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 112 15 rfl (by decide)
  have hL16 := xor_ld1_dualLane (rateLanes := 17) (by decide) s0 s1 blk0 blk1 128 16 rfl (by decide)
  have hLge : ∀ idx, 17 ≤ idx → idx < 25 → dualLane s0 s1 idx = dualLane s0' s1' idx :=
    fun idx h1 h2 => dualLane_keccakXorBlock_ge s0 s1 blk0 blk1 h1 h2
  simp only [show (8 : Nat) * 8 = 64 from rfl]
  rw [hL10, hL11, hL12, hL13, hL14, hL15, hL16]
  have hargs_eq :
      [.v128 (dualLane s0' s1' 12), .v128 (dualLane s0 s1 18), .v128 (dualLane s0' s1' 11),
       .v128 (dualLane s0' s1' 16), .v128 (dualLane s0' s1' 14), .v128 (dualLane s0 s1 19),
       .v128 (dualLane s0 s1 24), .v128 (dualLane s0 s1 23), .v128 (dualLane s0' s1' 1),
       .v128 (dualLane s0' s1' 2), .v128 (dualLane s0 s1 17), .v128 (dualLane s0' s1' 13),
       .v128 (dualLane s0' s1' 5), .v128 (dualLane s0' s1' 0), .v128 (dualLane s0' s1' 3),
       .i64 rcBase, .i64 0#64, .v128 (dualLane s0 s1 21), .v128 (dualLane s0 s1 22),
       .v128 (dualLane s0' s1' 10), .v128 (dualLane s0' s1' 15), .v128 (dualLane s0 s1 20),
       .i64 out0, .i64 out1, .i64 (ab 0 + 720#64)] =
      evalLoopParams s0' s1' rcBase 0#64 [.i64 out0, .i64 out1, .i64 (ab 0 + 720#64)]
        spec136_06_L2.params := by
    rw [hLge 17 (by decide) (by decide), hLge 18 (by decide) (by decide),
      hLge 19 (by decide) (by decide), hLge 20 (by decide) (by decide),
      hLge 21 (by decide) (by decide), hLge 22 (by decide) (by decide),
      hLge 23 (by decide) (by decide), hLge 24 (by decide) (by decide)]
    simp only [spec136_06_L2, evalLoopParams, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [hargs_eq]
  iApply hcont
  iFrame

private theorem keccak136_06_b6_xor_state {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {rcBase out0 out1 desc p1 : BitVec 64}
    {remLen q : Nat} {s0 s1 : KeccakState} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp} :
    let blk0 := keccakLastBlock 136 0x06#8 msg0
    let blk1 := keccakLastBlock 136 0x06#8 msg1
    let s0' := keccakXorBlock 17 s0 blk0
    let s1' := keccakXorBlock 17 s1 blk1
    let pad1Pre := padPreLast 136 0x06#8 (msg1.drop ((msg1.length / 136) * 136))
    (ptsTo (ab 0 + 176#64) .full (packDualState s0 s1) ∗
     scratchSlots11 (ab 0) ∗
     ptsTo (ab 0 + 576#64) .full blk0 ∗
     ptsTo (ab 0 + 720#64) .full (pad1Pre.take 135) ∗
     ptsTo (ab 0 + 855#64) .full [pad1Pre.getD 135 0#8] ∗
     ((loopSlotsProp (ab 0) s0' s1' spec136_06_L2.slots ∗
       scratchState12 (ab 0) ∗
       ptsToUninit (ab 0 + 288#64) 208 ∗
       ptsToUninit (ab 0 + 576#64) 136 ∗
       ptsToUninit (ab 0 + 720#64) 136) -∗
      wpBlock onExit cfg mlkemKeccak2_136_06IR ab post 7
        (evalLoopParams s0' s1' rcBase 0#64 [.i64 out0, .i64 out1, .i64 (ab 0 + 720#64)]
          spec136_06_L2.params) tailPost)) ⊢
    wpOps onExit cfg ab
      (GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_6.ops.drop 12)
      [.i32 (BitVec.truncate 32 6#64), .i64 (ab 0 + BitVec.ofNat 64 (720 + remLen)),
       .i64 (ab 0 + 720#64), .i64 (ab 0 + 720#64), .i64 (ab 0 + 720#64),
       .i64 (p1 + BitVec.ofNat 64 (136 * q)), .i64 (BitVec.ofNat 64 remLen),
       .i64 0#64, .i64 p1, .i64 (desc + 16#64), .i64 16#64,
       .i64 out1, .i64 out0, .i64 rcBase, .i64 6#64,
       .i64 (BitVec.ofNat 64 (136 * q)), .i64 (BitVec.ofNat 64 remLen), .i64 desc]
      (fun env => VDec.V2.wpTerm onExit cfg
        (fun bid args => wpBlock onExit cfg mlkemKeccak2_136_06IR ab post bid args tailPost) post
        GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_6.term env
        mlkemKeccak2_136_06IR.allocas ab tailPost) := by
  dsimp only
  set blk0 := keccakLastBlock 136 0x06#8 msg0
  set blk1 := keccakLastBlock 136 0x06#8 msg1
  iStart as [hst hscr hpad0 hpad1T hpad1B hcont]
  have hst_eq := ptsTo_packDualState_eq_dualSlots25 (ab 0 + 176#64) s0 s1
  unfold dualSlots25 at hst_eq
  simp only [AtomSep.atomAddr_add_off_add] at hst_eq
  iDestruct (Entails.of_eq hst_eq) with [hst] as
    [l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24]
  have hp0_eq := ptsTo_blk136_eq_slots (ab 0 + 576#64) blk0 (keccakLastBlock_length 136 0x06#8 msg0)
  unfold blk136Slots at hp0_eq
  simp only [AtomSep.atomAddr_add_off_add] at hp0_eq
  iDestruct (Entails.of_eq hp0_eq) with [hpad0] as [p0_0 p0_1 p0_2 p0_3 p0_4 p0_5 p0_6 p0_7 p0_8]
  have hp1_eq := pad136_prelast_split_slots (ab 0 + 720#64) (ds := 0x06#8) (by decide) msg1
  simp only [AtomSep.atomAddr_add_off_add] at hp1_eq
  iDestruct (Entails.of_eq hp1_eq) with [hpad1T] as [p1_0 p1_1 p1_2 p1_3 p1_4 p1_5 p1_6 p1_7 p1_tail7]
  rw [← List.take_append_drop 72 (GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_6.ops.drop 12)]
  iApply (wpOps_append _ _ _ _)
  iApply (keccak136_06_b6_xor_part1 (rcBase := rcBase) (out0 := out0) (out1 := out1) (desc := desc)
    (p1 := p1) (remLen := remLen) (q := q) (s0 := s0) (s1 := s1) (msg0 := msg0) (msg1 := msg1))
  iFrame [l0 l1 l2 l3 l4 l5 l20 l21 l22 p0_0 p0_1 p0_2 p0_3 p1_0 p1_1 p1_2 p1_3 p1_4 p1_5 p1_tail7 hpad1B]
  iIntros dead [l0 l1 l2 l3 l4 l5 l20 l21 l22 p0_0 p0_1 p0_2 p0_3 p1_0 p1_1 p1_2 p1_3 p1_4 p1_5 p1_8]
  unfold scratchSlots11
  iDestruct hscr as [sc0 sc1 sc2 sc3 sc4 sc5 sc6 sc7 sc8 sc9 sc10]
  rw [← List.take_append_drop 45 ((GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_6.ops.drop 12).drop 72)]
  iApply (wpOps_append _ _ _ _)
  iApply (keccak136_06_b6_xor_part2a (rcBase := rcBase) (out0 := out0) (out1 := out1)
    (s0 := s0) (s1 := s1) (msg0 := msg0) (msg1 := msg1) (dead := dead))
  iFrame [l6 l7 l8 l9 l10 l11 p0_4 p0_5 p0_6 p0_7 sc6 sc7 sc8 sc9]
  iIntros dead2 [l6 l7 l8 l9 l10 l11 p0_4 p0_5 p0_6 p0_7 hs96 hs112 hs128 hs144]
  iApply (keccak136_06_b6_xor_part2b (rcBase := rcBase) (out0 := out0) (out1 := out1)
    (s0 := s0) (s1 := s1) (msg0 := msg0) (msg1 := msg1) (dead2 := dead2))
  iFrame [l0 l1 l4 l5 l12 l13 l14 l15 l16 l17 l18 l19 l23 l24 p0_8 p1_6 p1_7 p1_8 sc10]
  iIntros [hs160 l0 l1 l4 l5 l12 l13 l14 l15 l16 l17 l18 l19 l23 l24 p0_8 p1_6 p1_7 p1_8]
  iDestruct (Entails.of_eq hp0_eq.symm) with [p0_0 p0_1 p0_2 p0_3 p0_4 p0_5 p0_6 p0_7 p0_8] as hpad0_all
  iMod (ptsTo_to_uninit_exact (keccakLastBlock_length 136 0x06#8 msg0)) with [hpad0_all] as hu576
  have hp1_full := ptsTo_blk136_eq_slots (ab 0 + 720#64) blk1 (keccakLastBlock_length 136 0x06#8 msg1)
  unfold blk136Slots at hp1_full
  simp only [AtomSep.atomAddr_add_off_add] at hp1_full
  iDestruct (Entails.of_eq hp1_full.symm) with [p1_0 p1_1 p1_2 p1_3 p1_4 p1_5 p1_6 p1_7 p1_8] as hpad1_all
  iMod (ptsTo_to_uninit_exact (keccakLastBlock_length 136 0x06#8 msg1)) with [hpad1_all] as hu720
  iMod (dualSlots25_any_bupd_scratch12_mid208 (ab 0) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    with [l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24]
    as [hst12 humid208]
  iApply hcont
  dsimp only [spec136_06_L2, loopSlotsProp]
  simp only [BitVec.add_zero]
  iFrame

private theorem keccak136_06_b8_squeeze {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {rcBase out0 out1 : BitVec 64}
    {s0 s1 : KeccakState} {post tailPost : List Val → SepProp} :
    (loopSlotsProp (ab 0) s0 s1 spec136_06_L2.slots ∗
     scratchState12 (ab 0) ∗
     ptsToUninit (ab 0 + 288#64) 208 ∗
     ptsToUninit out0 32 ∗
     ptsToUninit out1 32 ∗
     ((ptsToUninit (ab 0) 128 ∗
       ptsToUninit (ab 0 + 128#64) 48 ∗
       ptsToUninit (ab 0 + 176#64) 400 ∗
       ptsTo out0 .full ((keccakExtractRate 17 s0).take 32) ∗
       ptsTo out1 .full ((keccakExtractRate 17 s1).take 32)) -∗
      post [.i64 (ab 0 + 720#64)])) ⊢
    wpBlock onExit cfg mlkemKeccak2_136_06IR ab post 8
      (evalLoopExitArgs s0 s1 rcBase [.i64 out0, .i64 out1, .i64 (ab 0 + 720#64)] spec136_06_L2.exitArgs)
      tailPost := by
  iStart as [hslots hst12 humid ho0 ho1 hpost]
  simp only [spec136_06_L2, evalLoopExitArgs, loopSlotsProp, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  iDestruct hslots as [sc0 sc1 sc2 sc3 sc4 sc5 l7 l6 l9 l8 l4 _hemp]
  unfold scratchState12
  iDestruct hst12 as [s0' s1' s2' s3' s4' s5' s6' s20' s21' s22' s23' s24']
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [s0'] as ⟨_, st0⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [s1'] as ⟨_, st1⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [s2'] as ⟨_, st2⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [s3'] as ⟨_, st3⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [s4'] as ⟨_, st4⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [s5'] as ⟨_, st5⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [s6'] as ⟨_, st6⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [s20'] as ⟨_, st20⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [s21'] as ⟨_, st21⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [s22'] as ⟨_, st22⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [s23'] as ⟨_, st23⟩
  iDestruct (Entails.of_eq (scratchSlot128_eq _)) with [s24'] as ⟨_, st24⟩
  -- Step ops 0..33 up to op 34 (`.loadVecN true 2 0` at `ab 0 + 208`)!
  wp_steps; step_spq 0xb0 st0 st1
  wp_steps; step_spq 0xd0 st2 st3
  wp_steps; step_spq 0xf0 st4 st5
  wp_steps; step_spq 0x1f0 st20 st21
  wp_steps
  -- Merge `st2` (`ab+208`) and `st3` (`ab+224`) into 32 B for native `.loadVecN true 2` (`ld2`)!
  have hmerge23 :
      (ptsTo (ab 0 + 208#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
       ptsTo (ab 0 + 224#64) .full (leBytes128 (dualLane s0 s1 3))) =
      ptsTo (ab 0 + 208#64) .full
        (leBytes128 (dualLane s0 s1 2) ++ leBytes128 (dualLane s0 s1 3)) := by
    rw [show ab 0 + 224#64 = (ab 0 + 208#64) + BitVec.ofNat 64 (leBytes128 (dualLane s0 s1 2)).length by
        rw [AtomSep.Pure.leBytes128_length, AtomSep.atomAddr_add_off_add],
      ← ptsTo_append (by simp [AtomSep.Pure.leBytes128_length])]
  iDestruct (Entails.of_eq hmerge23) with [st2 st3] as st2_3
  -- Native V2 `.loadVecN true 2` (`ld2`) step!
  wp_step
  rw [word128OfBytesLE_leBytes128_append_0, word128OfBytesLE_leBytes128_append_16]
  iDestruct (Entails.of_eq hmerge23.symm) with [st2_3] as [st2 st3]
  -- Finish ops 35..43 (`ST_PQ ab+528`, `ST_PQ out0`, `ST_PQ out1`)
  wp_steps; step_spq 0x210 st22 st23
  wp_steps
  -- Reclaim stack slots while goal is still `wpTerm` (which supports `|==>`)
  have hloop_eq :
      (scratchSlot128 (ab 0) ∗ scratchSlot128 (ab 0 + 16#64) ∗
       scratchSlot128 (ab 0 + 32#64) ∗ scratchSlot128 (ab 0 + 48#64) ∗
       scratchSlot128 (ab 0 + 64#64) ∗ scratchSlot128 (ab 0 + 80#64) ∗
       ptsTo (ab 0 + 96#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
       ptsTo (ab 0 + 112#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
       ptsTo (ab 0 + 128#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
       ptsTo (ab 0 + 144#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
       ptsTo (ab 0 + 160#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ emp) =
      loopSlotsProp (ab 0) s0 s1 spec136_06_L2.slots := by
    dsimp only [spec136_06_L2, loopSlotsProp]; simp only [BitVec.add_zero]
  iDestruct (Entails.of_eq hloop_eq) with [sc0 sc1 sc2 sc3 sc4 sc5 l7 l6 l9 l8 l4 _hemp] as hslots'
  iMod (loopSlots_L2_bupd_uninit176 (ab 0) s0 s1) with [hslots'] as [hu128 hu48]
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [st0] as s0''
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [st1] as s1''
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [st2] as s2''
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [st3] as s3''
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [st4] as s4''
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [st5] as s5''
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [st6] as s6''
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [st20] as s20''
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [st21] as s21''
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [st22] as s22''
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [st23] as s23''
  iDestruct (ptsTo_to_scratchSlot128 _ _) with [st24] as s24''
  have hst12_eq :
      (scratchSlot128 (ab 0 + 176#64) ∗ scratchSlot128 (ab 0 + 192#64) ∗
       scratchSlot128 (ab 0 + 208#64) ∗ scratchSlot128 (ab 0 + 224#64) ∗
       scratchSlot128 (ab 0 + 240#64) ∗ scratchSlot128 (ab 0 + 256#64) ∗
       scratchSlot128 (ab 0 + 272#64) ∗ scratchSlot128 (ab 0 + 496#64) ∗
       scratchSlot128 (ab 0 + 512#64) ∗ scratchSlot128 (ab 0 + 528#64) ∗
       scratchSlot128 (ab 0 + 544#64) ∗ scratchSlot128 (ab 0 + 560#64)) =
      scratchState12 (ab 0) := rfl
  iDestruct (Entails.of_eq hst12_eq) with
    [s0'' s1'' s2'' s3'' s4'' s5'' s6'' s20'' s21'' s22'' s23'' s24''] as hst12'
  iMod (state12_and_mid208_bupd_uninit400 (ab 0)) with [hst12' humid] as hu400
  wp_ret_raw
  iApply hpost
  simp only [Option.getD_some, List.getElem?_nil, Option.getD_none]
  rw [← squeeze32_s0_merge_v2 out0 s0 s1, ← squeeze32_s1_merge_v2 out1 s0 s1]
  iFrame

private theorem keccak136_06_b6_to_end {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {dqDesc dq1 : Dfrac} {desc p1 out0 out1 : BitVec 64} {msg0 msg1 : List (BitVec 8)}
    {post tailPost : List Val → SepProp}
    (hlen_eq : msg0.length = msg1.length) (hlt32 : msg0.length < 2 ^ 32)
    (hp1_bnd : p1.toNat + msg1.length ≤ 2 ^ 64)
    (hpad1_bnd : (ab 0 + 720#64).toNat + 136 ≤ 2 ^ 64) :
    (CodeAtomLoaded memcpyAtom pl ∗
     RODataAtomLoaded keccakRcAtom pl ∗
     ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗
     ptsTo p1 dq1 msg1 ∗
     ptsToUninit out0 32 ∗
     ptsToUninit out1 32 ∗
     ptsTo (ab 0 + 176#64) .full
       (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
         (keccakAbsorbPrefix 17 msg1 (msg0.length / 136))) ∗
     scratchSlots11 (ab 0) ∗
     ptsTo (ab 0 + 576#64) .full (keccakLastBlock 136 0x06#8 msg0) ∗
     ptsTo (ab 0 + 720#64) .full (List.replicate 136 0#8) ∗
     ((ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗
       ptsTo p1 dq1 msg1 ∗
       ptsTo out0 .full (sha3_256List msg0) ∗
       ptsTo out1 .full (sha3_256List msg1) ∗
       ptsToUninit (ab 0) 128 ∗
       ptsToUninit (ab 0 + 128#64) 48 ∗
       ptsToUninit (ab 0 + 176#64) 400 ∗
       ptsToUninit (ab 0 + 576#64) 136 ∗
       ptsToUninit (ab 0 + 720#64) 136) -∗
      post [.i64 (ab 0 + 720#64)])) ⊢
    wpBlock onExit (CallCfg.ofFn pl mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints 16 .sysv)
      mlkemKeccak2_136_06IR ab post 6
      [.i64 desc, .i64 (BitVec.ofNat 64 (msg0.length % 136)),
       .i64 (BitVec.ofNat 64 (136 * (msg0.length / 136))),
       .i64 6#64, .i64 (pl.atomAddr keccakRcAtom.id), .i64 out0, .i64 out1] tailPost := by
  set q := msg0.length / 136
  have hq_eq : msg1.length / 136 = q := by simp [q, hlen_eq]
  set remLen := msg0.length % 136
  set rem1 := msg1.drop (136 * q)
  have hdiv1 := Nat.div_add_mod msg1.length 136
  have hle1 : q * 136 ≤ msg1.length := by omega
  have hrem1_len : rem1.length = remLen := by simp [rem1, remLen]; omega
  have hrem1_lt : rem1.length < 136 := by rw [hrem1_len]; exact Nat.mod_lt _ (by decide)
  have hmc1_dst : (ab 0 + 720#64).toNat + remLen ≤ 2 ^ 64 := by omega
  have hmc1_src : (p1 + BitVec.ofNat 64 (136 * q)).toNat + remLen ≤ 2 ^ 64 := by
    have := rem136_src_bound (p := p1) (len := msg1.length) (q := q) hle1 hp1_bnd
    have hsub : msg1.length - q * 136 = remLen := by omega
    rwa [hsub] at this
  iStart as [#hmc #hrc hd2 hm1 ho0 ho1 hst hscr hpad0 hpad1 hcont]
  iApply (VDec.V2.wpBlock_step (by rfl))
  rw [← List.take_append_drop 12 GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_6.ops]
  dsimp only [GeneratedLean.VDec.MlkemKeccak2_136_06Decomp.mlkemKeccak2_136_06_ir_6, List.take,
    List.cons_append, List.nil_append]
  wp_steps
  -- memcpy(ab 0 + 720, p1 + 136 * q, remLen)
  iDestruct (Entails.of_eq (replicate_split_at (ab 0 + 720#64) (rateBytes := 136)
    (remLen := remLen) (by omega) (by decide))) with [hpad1] as [hpad1_pre hpad1_tail]
  have hsp_msg1 := ptsTo_split_drop p1 dq1 msg1 (q * 136) hle1 (by omega)
  rw [Nat.mul_comm q 136] at hsp_msg1
  iDestruct (Entails.of_eq hsp_msg1) with [hm1] as [hm1_pre hm1_rem]
  iDestruct (fnSpecAt_memcpy_full (onExit := onExit) (entry := pl.symAddr "memcpy")
    (dq := dq1) (dstBs := List.replicate remLen 0#8) (srcBs := rem1)
    (n := remLen) (stackNeed := 0) (memcpy_sym_ok dq1 _ _ hpl.sym_memcpy))
    with [#hmc] as #hmc1
  wp_call (memcpyFullCallSpec dq1 (List.replicate remLen 0#8) rem1 remLen 0)
  iSplitL [hpad1_pre hm1_rem]
  · dsimp only [memcpyFullCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []; · iPureIntro; exact ⟨by simp, hrem1_len, rfl, hmc1_dst, hmc1_src⟩
    iFrame
  dsimp only [memcpyFullCallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64]
  iIntros %_mc1 [%hmc1_ret hpad1_msg hm1_rem]
  iDestruct (Entails.of_eq hsp_msg1.symm) with [hm1_pre hm1_rem] as hm1
  -- store .B8 0x06 at ab 0 + 720 + remLen
  have hsp1_strb := pad_pre_strb (ab 0 + 720#64) (rateBytes := 136) (remLen := remLen) (by omega) (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hsp1_strb
  iDestruct (Entails.of_eq hsp1_strb) with [hpad1_tail] as [hpad1_ds hpad1_rem]
  iterate 4 wp_step
  have hm1_strb := pad_after_strb_merge (ab 0 + 720#64) (rateBytes := 136) 0x06#8 rem1 hrem1_lt (by decide)
  rw [hrem1_len] at hm1_strb
  simp only [AtomSep.atomAddr_add_off_add] at hm1_strb
  iDestruct (Entails.of_eq hm1_strb) with [hpad1_msg hpad1_ds hpad1_rem] as hpad1_prelast
  have hsp1_last := pad0_split_last (ab 0 + 720#64) (rateBytes := 136) (by decide) 0x06#8 rem1 hrem1_lt (by decide)
  simp only [AtomSep.atomAddr_add_off_add] at hsp1_last
  iDestruct (Entails.of_eq hsp1_last) with [hpad1_prelast] as [hpad1_135 hpad1_last]
  have hrem1_eq : rem1 = msg1.drop ((msg1.length / 136) * 136) := by simp [rem1, hq_eq, Nat.mul_comm]
  rw [hmc1_ret, hrem1_eq]
  -- B6 XOR body
  iApply (keccak136_06_b6_xor_state (rcBase := pl.atomAddr keccakRcAtom.id)
    (out0 := out0) (out1 := out1) (desc := desc) (p1 := p1) (remLen := remLen) (q := q)
    (s0 := keccakAbsorbPrefix 17 msg0 q) (s1 := keccakAbsorbPrefix 17 msg1 q)
    (msg0 := msg0) (msg1 := msg1))
  iSplitL [hst]; · iExact hst
  iSplitL [hscr]; · iExact hscr
  iSplitL [hpad0]; · iExact hpad0
  iSplitL [hpad1_135]; · iExact hpad1_135
  iSplitL [hpad1_last]; · iExact hpad1_last
  iIntros [hslots hst12 humid hu576 hu720]
  -- Block 7: 24-round Keccak-f[1600] via pure computational reflection!
  iApply (wpBlock_keccak24_of_check spec136_06_L2 spec136_06_L2_check
    (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg0 q) (keccakLastBlock 136 0x06#8 msg0))
    (keccakXorBlock 17 (keccakAbsorbPrefix 17 msg1 q) (keccakLastBlock 136 0x06#8 msg1))
    [.i64 out0, .i64 out1, .i64 (ab 0 + 720#64)])
  iSplitL []; · iExact hrc
  iSplitL [hslots]; · iExact hslots
  iIntros [_hrc hslots]
  -- Block 8: 32-byte squeeze with `.loadVecN true 2` (`ld2`) & stack reclamation!
  iApply (keccak136_06_b8_squeeze)
  iSplitL [hslots]; · iExact hslots
  iSplitL [hst12]; · iExact hst12
  iSplitL [humid]; · iExact humid
  iSplitL [ho0]; · iExact ho0
  iSplitL [ho1]; · iExact ho1
  iIntros [hu128 hu48 hu400 ho0 ho1]
  rw [extract_sha3_256_eq msg0, ← hq_eq, extract_sha3_256_eq msg1]
  iApply hcont; iFrame

/-! ## 3. Main V2 Proof & Exported AAPCS64 `AbiCallOk` Contracts -/

private def Keccak136_06Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded keccak2_136_06Atom pl ∗
  CodeAtomLoaded loadBlock136Atom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  RODataAtomLoaded keccakRcAtom pl

private instance instSepPersistentKeccak136_06Ctx (pl : LinkPlacement) :
    SepPersistent (Keccak136_06Ctx pl) := by
  unfold Keccak136_06Ctx; infer_instance

private def keccak2_136_06CallSpec (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64)
    (msg0 msg1 : List (BitVec 8)) : CallSpec :=
  .fn3 (stackNeed := 1040)
    (pre := fun desc out0 out1 =>
      ⌜msg0.length = msg1.length ∧ msg0.length < 2 ^ 32 ∧
        p0.toNat + msg0.length ≤ 2 ^ 64 ∧ p1.toNat + msg1.length ≤ 2 ^ 64⌝ ∗
      ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
      ptsTo p0 dq0 msg0 ∗
      ptsTo p1 dq1 msg1 ∗
      ptsToUninit out0 32 ∗
      ptsToUninit out1 32)
    (post := fun desc out0 out1 _ =>
      ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
      ptsTo p0 dq0 msg0 ∗
      ptsTo p1 dq1 msg1 ∗
      ptsTo out0 .full (sha3_256List msg0) ∗
      ptsTo out1 .full (sha3_256List msg1))

private theorem keccak2_136_06_v2_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    FnV2OkUpper onExit
      (CallCfg.ofFn pl mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints 16 .sysv)
      (Keccak136_06Ctx pl) mlkemKeccak2_136_06IR
      (keccak2_136_06CallSpec dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  intro ab args hbounds hargs
  have hg3 : AtomSep.ABI.V2.RegLoc.gprs 3 = [.x 0, .x 1, .x 2] := by
    simp [AtomSep.ABI.V2.RegLoc.gprs, List.finRange]
  simp only [VDec.V2.ArgsMatchSig, keccak2_136_06CallSpec, CallSpec.fn3, CallSig.c, hg3] at hargs
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩
  · exact False.elim hargs
  · exact False.elim hargs.2
  · exact False.elim hargs.2.2
  · cases a0 with | i32 _ | v128 _ | flags _ => exact False.elim hargs.1 | i64 desc =>
    cases a1 with | i32 _ | v128 _ | flags _ => exact False.elim hargs.2.1 | i64 out0 =>
    cases a2 with | i32 _ | v128 _ | flags _ => exact False.elim hargs.2.2.1 | i64 out1 =>
    have hab_bnd : (ab 0).toNat + 864 ≤ 2 ^ 64 := by
      have h := hbounds 0 864 rfl
      have hlim : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
      omega
    have hpad0_bnd : (ab 0 + 576#64).toNat + 136 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hpad1_bnd : (ab 0 + 720#64).toNat + 136 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    dsimp only [keccak2_136_06CallSpec, CallSpec.fn3, CallSpec.a64, CallSpec.listGetD,
      VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64,
      VDec.IR.allocasUninit, mlkemKeccak2_136_06IR]
    iStart as [#hctx hpre halloc]
    unfold Keccak136_06Ctx
    iDestruct hctx as [#hcode #hlb #hmc #hrc]
    iDestruct hpre as [%hp hdesc hm0 hm1 ho0 ho1]
    iDestruct halloc as [h864 _hemp]
    rcases hp with ⟨hlen_eq, hlt32, hp0_bnd, hp1_bnd⟩
    iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length))
      with [hdesc] as [hd0 hd1 hd2 hd3]
    iDestruct (Entails.of_eq (split_uninit_864 (ab 0))) with [h864] as
      [hu128 hu48 hu400 hupad0 hupad0_8 hupad1 hupad1_8]
    -- Convert 0..175 into 11 scratch slots once via `ElimUninit`
    iApply (uninit176_elim_scratch11 (ab 0))
    iSplitL [hu128]; · iExact hu128
    iSplitL [hu48]; · iExact hu48
    iIntros hscr
    -- Shared continuation from Block 5 (pad + final XOR + L2 + B8 squeeze)
    have hb5_to_end :
        (ptsTo desc dqDesc (leBytes64 p0) ∗
         ptsTo (desc + 8#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg0.length)) ∗
         ptsTo (desc + 16#64) dqDesc (leBytes64 p1) ∗
         ptsTo (desc + 24#64) dqDesc (leBytes64 (BitVec.ofNat 64 msg1.length)) ∗
         ptsTo p0 dq0 msg0 ∗
         ptsTo p1 dq1 msg1 ∗
         ptsToUninit out0 32 ∗
         ptsToUninit out1 32 ∗
         ptsTo (ab 0 + 176#64) .full
           (packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
             (keccakAbsorbPrefix 17 msg1 (msg0.length / 136))) ∗
         scratchSlots11 (ab 0) ∗
         ptsToUninit (ab 0 + 576#64) 136 ∗
         ptsToUninit (ab 0 + 712#64) 8 ∗
         ptsToUninit (ab 0 + 720#64) 136 ∗
         ptsToUninit (ab 0 + 856#64) 8 ∗
         CodeAtomLoaded memcpyAtom pl ∗
         RODataAtomLoaded keccakRcAtom pl) ⊢
        wpBlock onExit
          (CallCfg.ofFn pl mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints 16 .sysv)
          mlkemKeccak2_136_06IR ab
          (fun _ =>
            (ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
             ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
             ptsTo out0 .full (sha3_256List msg0) ∗ ptsTo out1 .full (sha3_256List msg1)) ∗
            ptsToUninit (ab 0) 864 ∗ emp)
          5 [.i64 (BitVec.ofNat 64 (msg0.length / 136)), .i64 desc,
             .i64 (BitVec.ofNat 64 msg0.length), .i64 (pl.atomAddr keccakRcAtom.id),
             .i64 out0, .i64 out1]
          (fun _ =>
            ptsTo desc dqDesc (keccakSlicePairBytes p0 msg0.length p1 msg1.length) ∗
            ptsTo p0 dq0 msg0 ∗ ptsTo p1 dq1 msg1 ∗
            ptsTo out0 .full (sha3_256List msg0) ∗ ptsTo out1 .full (sha3_256List msg1)) := by
      iStart as [hd0 hd1 hd2 hd3 hm0 hm1 ho0 ho1 hst hscr hupad0 hupad0_8 hupad1 hupad1_8 #hmc #hrc]
      iApply (keccak136_06_b5_pad (dqDesc := dqDesc) (dq0 := dq0) hpl hlen_eq hlt32 hp0_bnd hpad0_bnd)
      iSplitL []; · iExact hmc
      iSplitL [hd0]; · iExact hd0
      iSplitL [hd3]; · iExact hd3
      iSplitL [hm0]; · iExact hm0
      iSplitL [hupad0]; · iExact hupad0
      iSplitL [hupad1]; · iExact hupad1
      iIntros [hd0 hd3 hm0 hpad0 hpad1]
      iApply (keccak136_06_b6_to_end (dqDesc := dqDesc) (dq1 := dq1) hpl hlen_eq hlt32 hp1_bnd hpad1_bnd)
      iSplitL []; · iExact hmc
      iSplitL []; · iExact hrc
      iSplitL [hd2]; · iExact hd2
      iSplitL [hm1]; · iExact hm1
      iSplitL [ho0]; · iExact ho0
      iSplitL [ho1]; · iExact ho1
      iSplitL [hst]; · iExact hst
      iSplitL [hscr]; · iExact hscr
      iSplitL [hpad0]; · iExact hpad0
      iSplitL [hpad1]; · iExact hpad1
      iIntros [hd2 hm1 ho0 ho1 hu128 hu48 hu400 hu576 hu720]
      iDestruct (Entails.of_eq (split_uninit_864 (ab 0)).symm)
        with [hu128 hu48 hu400 hu576 hupad0_8 hu720 hupad1_8] as hu864
      iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length).symm)
        with [hd0 hd1 hd2 hd3] as hdesc
      iFrame
    -- Block 0: zero state, branch on msg0.length < 136
    iApply (keccak136_06_b0_zero (dqDesc := dqDesc) hlt32)
    iSplitL [hd1]; · iExact hd1
    iSplitL [hu400]; · iExact hu400
    iIntros [hd1 hst]
    by_cases hlt136 : msg0.length < 136
    · simp only [hlt136, ↓reduceIte]
      have hdiv_z : msg0.length / 136 = 0 := Nat.div_eq_of_lt hlt136
      rw [show packDualState keccakZeroState keccakZeroState =
          packDualState (keccakAbsorbPrefix 17 msg0 (msg0.length / 136))
            (keccakAbsorbPrefix 17 msg1 (msg0.length / 136)) by
        rw [hdiv_z, keccakAbsorbPrefix_zero, keccakAbsorbPrefix_zero]]
      iApply (hb5_to_end); iFrame
    · simp only [hlt136, ↓reduceIte]
      iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length).symm)
        with [hd0 hd1 hd2 hd3] as hdesc
      iApply (keccak136_06_block_loop (dqDesc := dqDesc) (dq0 := dq0) (dq1 := dq1) hlen_eq hlt32 hp0_bnd hp1_bnd (by omega))
      iSplitL []; · iExact hlb
      iSplitL []; · iExact hrc
      iSplitL [hdesc]; · iExact hdesc
      iSplitL [hm0]; · iExact hm0
      iSplitL [hm1]; · iExact hm1
      iSplitL [hst]; · iExact hst
      iSplitL [hscr]; · iExact hscr
      iIntros [hdesc hm0 hm1 hst hscr]
      iDestruct (Entails.of_eq (ptsTo_keccakSlicePairBytes desc dqDesc p0 msg0.length p1 msg1.length))
        with [hdesc] as [hd0 hd1 hd2 hd3]
      iApply (hb5_to_end); iFrame
  · exact False.elim hargs.2.2.2

private theorem keccak2_136_06_core {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac)
    (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (Keccak136_06Ctx pl)
      (keccak2_136_06Spec dqDesc dq0 dq1 p0 p1 msg0 msg1) := by
  have hven := noLiveVen_of_offsets (atom := keccak2_136_06Atom) (m := mlkemKeccak2_136_06MachCFG)
    (pl := pl) [0xac, 0x464, 0x4b4] (by
      intro off hoff
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl
      · exact hpl.ven_k88_06_load
      · exact hpl.ven_k88_06_mc0
      · exact hpl.ven_k88_06_mc1) (by decide +kernel)
  have hfn := liftFn_sound_liveVen_noNonNull (onExit := onExit) (pl := pl) (ctx := Keccak136_06Ctx pl)
    keccak2_136_06Atom mlkemKeccak2_136_06MachCFG mlkemKeccak2_136_06Hints mlkemKeccak2_136_06IR
    (keccak2_136_06CallSpec dqDesc dq0 dq1 p0 p1 msg0 msg1) 16
    (by unfold Keccak136_06Ctx; iStart as [hc _ _ _]; iExact hc)
    hven mlkemKeccak2_136_06_decompiled
    (keccak2_136_06_v2_ok hpl onExit dqDesc dq0 dq1 p0 p1 msg0 msg1)
    (hstack := by dsimp [keccak2_136_06CallSpec, CallSpec.fn3, CallSig.c, mlkemKeccak2_136_06Hints])
    (hchkShape := keccak136_06_chkShape)
  refine AtomSep.ABI.V2.abiCallOk_of_fnSpecAt_conseq (by rfl) ?_ ?_ hfn
  · intro rb
    dsimp only [keccak2_136_06Spec, keccak2_136_06CallSpec, CallSpec.fn3, CallSig.readArgs, CallSig.c]
    have hg3 : AtomSep.ABI.V2.RegLoc.gprs 3 = [.x 0, .x 1, .x 2] := by
      simp [AtomSep.ABI.V2.RegLoc.gprs, List.finRange]
    rw [hg3]
    dsimp only [CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64,
      List.map, AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8]
    exact Entails.rfl
  · intro rb rb' _
    dsimp only [keccak2_136_06Spec, keccak2_136_06CallSpec, CallSpec.fn3,
      CallSig.readArgs, CallSig.readRets, CallSig.c]
    have hg3 : AtomSep.ABI.V2.RegLoc.gprs 3 = [.x 0, .x 1, .x 2] := by
      simp [AtomSep.ABI.V2.RegLoc.gprs, List.finRange]
    rw [hg3]
    dsimp only [CallSpec.a64, CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64,
      List.map, AtomSep.ABI.V2.RegLoc.read, AtomSep.ABI.V2.readGpr8]
    exact Entails.rfl

/-- Dual-buffer `AbiCallOk` contract for `keccak2<136, 0x06>` (`SHA3-256`). -/
theorem keccak2_136_06_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq0 dq1 : Dfrac) (p0 p1 : BitVec 64) (msg0 msg1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_06Spec dqDesc dq0 dq1 p0 p1 msg0 msg1) :=
  AbiCallOk.mono_ctx (by unfold KeccakNeonLoadedCtx Keccak136_06Ctx; iStart as [h1 _ h2 _ _ h3 h4]; iFrame)
    (keccak2_136_06_core hpl onExit dqDesc dq0 dq1 p0 p1 msg0 msg1)

/-- Single-buffer (`p0 = p1`) `AbiCallOk` contract for `keccak2<136, 0x06>` (`SHA3-256`). -/
theorem keccak2_136_06_single_atom_ok {pl : LinkPlacement} (hpl : KeccakNeonPlacement pl)
    (onExit : ProcessOutcome → Prop) (dqDesc dq : Dfrac) (p : BitVec 64) (msg : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_06SingleSpec dqDesc dq p msg) :=
  single_of_dual_136_06 (keccak2_136_06_atom_ok hpl onExit dqDesc
    (KeccakNeonPermuteBase.dfracHalve dq) (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon136_06
