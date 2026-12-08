/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs
import LibsignalBinary.Proofs.Spqr.StatesFromPbOk
import LibsignalBinary.Proofs.Spqr.StatesFromPbPack
import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine
import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
import ProofLib.VDec.IR.SimdLib

/-!
# SPQR v1.6.0 `States::from_pb` V2 Group 4: Arm 1 (`KeysSampled`) & Arm 8 (`EkReceivedCt1Sampled`)

Native ProofLib V2 proofs (`VDec.V2` + `IPM`) for the two single-encoder `wp_ok_301` arms:
- **Arm 1 (`KeysSampled`, `B49`, 52 blocks)**: `wp_arm1_keysSampled`
- **Arm 8 (`EkReceivedCt1Sampled`, `B78`, 61 blocks)**: `wp_arm8_ekReceivedCt1Sampled`
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group4

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj sepConj_left_comm
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_trans bupd_frame_l bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open AtomSep.Pure (readSlice readSlice_length writeSlice)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSpec AbiVal)
open VDec.IR (AllocaBaseBoundsOk)
open VDec.V2 (wpBlock)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error PolyEncoder PolynomialEncoder ProtoAuthenticator Authenticator
  V1State States pbToProtoPolyEncoder spqrPolyApi spqrAuthApi
  DECAPSULATION_KEY_SIZE ENCAPSULATION_KEY_SIZE ENCAPSULATION_STATE_SIZE CIPHERTEXT1_SIZE
  encoderFromPbStateDecode StatesResult
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn PolyEncoderOwn ProtoPolyEncoderOwn
  ProtoAuthenticatorOwn SpqrErrorOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn polyEncoderFromPb_isOk
  ChunkedKeysSampledPBOwn OptUnchunkedHeaderSentPBOwn UnchunkedHeaderSentPBOwn
  ChunkedEkReceivedCt1SampledPBOwn OptUnchunkedCt1SentEkReceivedPBOwn UnchunkedCt1SentEkReceivedPBOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesResultOwn StatesOwn UnchunkedHeaderSentOwn UnchunkedCt1SentEkReceivedOwn
  ChunkedEkReceivedCt1SampledOwn PolyEncoderFromPbOutOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  SpqrStatesFromPbDeps OptAuthMaxOk V1StateAuthMaxOk
  optAllocPhysCost optAllocSlotsCost inlineAuthPhysCost inlineAuthSlotsCost req_le_max_of_phys_avail
  add_ofNat_bound ofNat64_ne_nicheMinus1 leBytes64_length ptsTo_leBytes64_pair pack_byteVec_hdr
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  statesFromPbPhysNeed statesFromPbSlotsNeed optEncPhys optEncSlots
  optInlineAuthPhys optInlineAuthSlots pack_spqrErr_3u64 spqrErrWitness_of_tag_stateDecode
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  PolyEncCoreHeap ProtoPolyEncHeap polyEncTag32 polyEncTag64 unpack_polyEncoderTag64
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes64_word64_readSlice8 readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (
  pack_polyEncoder_at_008 pack_tail_200 pack_tail_218 sretBytes010_190
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ClonedVecBuf clonedVecBuf_empty clonedVecBuf_nonempty pack_cloned_byteVec reclaim_clonedVecBuf
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reclaim_ite_buf)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine (
  IteBuf OptAuthHeap OptEncHeap VecProps byte_getD_readSlice1 enc392_sretBytes_eq
  leBytes32_zext32_getD0 leBytes32_zext8_slice1 merge_pts_off polyEncOut_err_to_uninit
  polyEncTag64_ne_two polyEncTag64_trunc32 repack_optPolyEnc_some unpack_optPolyEncPB
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs (
  OptAuthFlatSpec P0 SWP StatesV2Ctx U0 V2OkStageOwn V2SretWritten W0 addPState_eq_false_of_lt63
  alloca1_sub8_eq bfi_lsr8_reassemble_v2 bfi_zero_trunc8_v2 copy24_b1_q16_u8 dropPbCt1EkV2_fnSpecAt
  dropProtoPolyEncV2_fnSpecAt headD_readSlice1_eq_trunc8 iteBuf_close_ne iteBuf_open_ne
  iteBuf_to_uninit ite_emp_eq_zero ite_emp_ne_zero leBytes128_simdIns64_lo leBytes32_length
  leBytes64_word64_exact list_headD_eq_getD0 mkOk429Regs ofNat64_beq_zero_false
  ofNat64_beq_zero_true ofNat64_bne_zero_true pack_enc56_copy_v2 polyEncFromPbV2Spec
  polyEncFromPbV2_fnSpecAt ptsTo_bytes8_eq_u64 readSlice_append_left readSlice_append_right
  split_a0_240_stage subPState64_ne_true_of_ne uninit_off_merge2 v2_enc392_stage_finish_L
  v2_flatten_byteVec24 v2_flatten_optAuth48 v2_x28_eq_v1_x28 word64_readSlice_0_leBytes64
  word64_readSlice_16_leBytes64 word64_readSlice_append_left word64_readSlice_append_right
  word64_readSlice_leBytes64_exact wpOpsG_append wpOps_frame_opaque wp_err_443 wp_ok_301
  writeSlice_length_eq zext64_zext32_8
)
open GeneratedLean.VDec.SpqrStatesFromPbDecomp (
  spqrStatesFromPbIR
  spqrStatesFromPb_shard0_irs spqrStatesFromPb_shard1_irs spqrStatesFromPb_shard2_irs spqrStatesFromPb_shard3_irs
  spqrStatesFromPb_shard4_irs spqrStatesFromPb_shard5_irs spqrStatesFromPb_shard6_irs spqrStatesFromPb_shard7_irs
  spqrStatesFromPb_ir_375
  -- Arm 1 (52 blocks)
  spqrStatesFromPb_ir_49 spqrStatesFromPb_ir_50 spqrStatesFromPb_ir_51 spqrStatesFromPb_ir_52
  spqrStatesFromPb_ir_53 spqrStatesFromPb_ir_54 spqrStatesFromPb_ir_55
  spqrStatesFromPb_ir_136 spqrStatesFromPb_ir_137 spqrStatesFromPb_ir_138 spqrStatesFromPb_ir_139
  spqrStatesFromPb_ir_140 spqrStatesFromPb_ir_141 spqrStatesFromPb_ir_142 spqrStatesFromPb_ir_143
  spqrStatesFromPb_ir_144 spqrStatesFromPb_ir_145 spqrStatesFromPb_ir_146 spqrStatesFromPb_ir_147
  spqrStatesFromPb_ir_148 spqrStatesFromPb_ir_149 spqrStatesFromPb_ir_150 spqrStatesFromPb_ir_151
  spqrStatesFromPb_ir_152 spqrStatesFromPb_ir_153 spqrStatesFromPb_ir_154 spqrStatesFromPb_ir_158
  spqrStatesFromPb_ir_168 spqrStatesFromPb_ir_169 spqrStatesFromPb_ir_170 spqrStatesFromPb_ir_171
  spqrStatesFromPb_ir_266 spqrStatesFromPb_ir_267 spqrStatesFromPb_ir_268 spqrStatesFromPb_ir_269
  spqrStatesFromPb_ir_270 spqrStatesFromPb_ir_271 spqrStatesFromPb_ir_272 spqrStatesFromPb_ir_273
  spqrStatesFromPb_ir_274 spqrStatesFromPb_ir_275 spqrStatesFromPb_ir_276 spqrStatesFromPb_ir_300
  spqrStatesFromPb_ir_380 spqrStatesFromPb_ir_381 spqrStatesFromPb_ir_382 spqrStatesFromPb_ir_383
  spqrStatesFromPb_ir_414 spqrStatesFromPb_ir_415 spqrStatesFromPb_ir_416 spqrStatesFromPb_ir_417
  spqrStatesFromPb_ir_418
  -- Arm 8 (61 blocks)
  spqrStatesFromPb_ir_78 spqrStatesFromPb_ir_79 spqrStatesFromPb_ir_80 spqrStatesFromPb_ir_81
  spqrStatesFromPb_ir_82 spqrStatesFromPb_ir_83 spqrStatesFromPb_ir_84 spqrStatesFromPb_ir_85
  spqrStatesFromPb_ir_91 spqrStatesFromPb_ir_92 spqrStatesFromPb_ir_93 spqrStatesFromPb_ir_94
  spqrStatesFromPb_ir_95 spqrStatesFromPb_ir_96 spqrStatesFromPb_ir_97 spqrStatesFromPb_ir_98
  spqrStatesFromPb_ir_99 spqrStatesFromPb_ir_100 spqrStatesFromPb_ir_101 spqrStatesFromPb_ir_102
  spqrStatesFromPb_ir_103 spqrStatesFromPb_ir_159 spqrStatesFromPb_ir_160 spqrStatesFromPb_ir_161
  spqrStatesFromPb_ir_162 spqrStatesFromPb_ir_458
  spqrStatesFromPb_ir_469 spqrStatesFromPb_ir_470 spqrStatesFromPb_ir_471 spqrStatesFromPb_ir_472
  spqrStatesFromPb_ir_473 spqrStatesFromPb_ir_474 spqrStatesFromPb_ir_475 spqrStatesFromPb_ir_476
  spqrStatesFromPb_ir_477 spqrStatesFromPb_ir_478 spqrStatesFromPb_ir_479 spqrStatesFromPb_ir_480
  spqrStatesFromPb_ir_481 spqrStatesFromPb_ir_482 spqrStatesFromPb_ir_483 spqrStatesFromPb_ir_484
  spqrStatesFromPb_ir_485 spqrStatesFromPb_ir_486 spqrStatesFromPb_ir_487 spqrStatesFromPb_ir_488
  spqrStatesFromPb_ir_498 spqrStatesFromPb_ir_499 spqrStatesFromPb_ir_500 spqrStatesFromPb_ir_501
  spqrStatesFromPb_ir_502 spqrStatesFromPb_ir_503 spqrStatesFromPb_ir_504 spqrStatesFromPb_ir_505
  spqrStatesFromPb_ir_506 spqrStatesFromPb_ir_507 spqrStatesFromPb_ir_508 spqrStatesFromPb_ir_511
  spqrStatesFromPb_ir_512 spqrStatesFromPb_ir_513
)

/-! ## 0. Shared Group 4 Copy & Merge Helpers -/

private theorem merge_10x16_v2 (dst : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 160) :
    (ptsTo dst .full (leBytes128 (word128OfBytesLE (readSlice bs 0 16) 0)) ∗
      ptsTo (dst + 16#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 16 16) 0)) ∗
      ptsTo (dst + 32#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 32 16) 0)) ∗
      ptsTo (dst + 48#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 48 16) 0)) ∗
      ptsTo (dst + 64#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 64 16) 0)) ∗
      ptsTo (dst + 80#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 80 16) 0)) ∗
      ptsTo (dst + 96#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 96 16) 0)) ∗
      ptsTo (dst + 112#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 112 16) 0)) ∗
      ptsTo (dst + 128#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 128 16) 0)) ∗
      ptsTo (dst + 144#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 144 16) 0))) ⊢
      ptsTo dst .full bs := by
  have hr (o : Nat) (ho : o + 16 ≤ 160) :
      leBytes128 (word128OfBytesLE (readSlice bs o 16) 0) = readSlice bs o 16 := by
    have hl : (readSlice bs o 16).length = 16 := readSlice_length (by omega)
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have m1 (o n : Nat) (ho : o + 16 + n ≤ 160) :
      (ptsTo (dst + BitVec.ofNat 64 o) .full (readSlice bs o 16) ∗
       ptsTo (dst + BitVec.ofNat 64 (o + 16)) .full (readSlice bs (o + 16) n)) =
      ptsTo (dst + BitVec.ofNat 64 o) .full (readSlice bs o (16 + n)) := by
    rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) rfl (by omega),
      readSlice_adj_append bs o 16 n (by omega)]
  rw [hr 0 (by decide), hr 16 (by decide), hr 32 (by decide), hr 48 (by decide), hr 64 (by decide),
    hr 80 (by decide), hr 96 (by decide), hr 112 (by decide), hr 128 (by decide), hr 144 (by decide),
    m1 128 16 (by decide), m1 112 32 (by decide), m1 96 48 (by decide), m1 80 64 (by decide),
    m1 64 80 (by decide), m1 48 96 (by decide), m1 32 112 (by decide), m1 16 128 (by decide)]
  conv_lhs => arg 1; rw [show dst = dst + BitVec.ofNat 64 0 by simp]
  rw [m1 0 144 (by decide), BitVec.add_zero,
    show readSlice bs 0 160 = bs by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h)]]
  exact Entails.rfl

private theorem merge_11x16_8_v2 (dst : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 184) :
    (ptsTo dst .full (leBytes128 (word128OfBytesLE (readSlice bs 0 16) 0)) ∗
      ptsTo (dst + 16#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 16 16) 0)) ∗
      ptsTo (dst + 32#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 32 16) 0)) ∗
      ptsTo (dst + 48#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 48 16) 0)) ∗
      ptsTo (dst + 64#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 64 16) 0)) ∗
      ptsTo (dst + 80#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 80 16) 0)) ∗
      ptsTo (dst + 96#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 96 16) 0)) ∗
      ptsTo (dst + 112#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 112 16) 0)) ∗
      ptsTo (dst + 128#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 128 16) 0)) ∗
      ptsTo (dst + 144#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 144 16) 0)) ∗
      ptsTo (dst + 160#64) .full (leBytes128 (word128OfBytesLE (readSlice bs 160 16) 0)) ∗
      ptsTo (dst + 176#64) .full (leBytes64 (word64OfBytesLE (readSlice bs 176 8) 0))) ⊢
      ptsTo dst .full bs := by
  have hr (o : Nat) (ho : o + 16 ≤ 184) :
      leBytes128 (word128OfBytesLE (readSlice bs o 16) 0) = readSlice bs o 16 := by
    have hl : (readSlice bs o 16).length = 16 := readSlice_length (by omega)
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have h8 : leBytes64 (word64OfBytesLE (readSlice bs 176 8) 0) = readSlice bs 176 8 := by
    have hl : (readSlice bs 176 8).length = 8 := readSlice_length (by omega)
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have m1 (o n : Nat) (ho : o + 16 + n ≤ 184) :
      (ptsTo (dst + BitVec.ofNat 64 o) .full (readSlice bs o 16) ∗
       ptsTo (dst + BitVec.ofNat 64 (o + 16)) .full (readSlice bs (o + 16) n)) =
      ptsTo (dst + BitVec.ofNat 64 o) .full (readSlice bs o (16 + n)) := by
    rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) rfl (by omega),
      readSlice_adj_append bs o 16 n (by omega)]
  rw [hr 0 (by decide), hr 16 (by decide), hr 32 (by decide), hr 48 (by decide), hr 64 (by decide),
    hr 80 (by decide), hr 96 (by decide), hr 112 (by decide), hr 128 (by decide), hr 144 (by decide),
    hr 160 (by decide), h8, m1 160 8 (by decide), m1 144 24 (by decide), m1 128 40 (by decide),
    m1 112 56 (by decide), m1 96 72 (by decide), m1 80 88 (by decide), m1 64 104 (by decide),
    m1 48 120 (by decide), m1 32 136 (by decide), m1 16 152 (by decide)]
  conv_lhs => arg 1; rw [show dst = dst + BitVec.ofNat 64 0 by simp]
  rw [m1 0 168 (by decide), BitVec.add_zero,
    show readSlice bs 0 184 = bs by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h)]]
  exact Entails.rfl

private theorem pack_uc128_copy_v2 (dst : BitVec 64) (u128 u24 : List (BitVec 8))
    (h128 : u128.length = 128) (hu24 : u24.length = 24) :
    (ptsTo dst .full (leBytes64 (word64OfBytesLE (readSlice u128 0 8) 0)) ∗
      ptsTo (dst + 8#64) .full
        (writeSlice
          (writeSlice
            (writeSlice u24 0 [(readSlice (u128.drop 8) 0 1).headD 0#8])
            1 (leBytes128 (word128OfBytesLE (readSlice u128 9 16) 0)))
          16 (leBytes64 (word64OfBytesLE (readSlice u128 24 8) 0))) ∗
      ptsTo (dst + 32#64) .full (leBytes128 (word128OfBytesLE (readSlice u128 32 16) 0)) ∗
      ptsTo (dst + 48#64) .full (leBytes128 (word128OfBytesLE (readSlice u128 48 16) 0)) ∗
      ptsTo (dst + 64#64) .full (leBytes128 (word128OfBytesLE (readSlice u128 64 16) 0)) ∗
      ptsTo (dst + 80#64) .full (leBytes128 (word128OfBytesLE (readSlice u128 80 16) 0)) ∗
      ptsTo (dst + 96#64) .full (leBytes128 (word128OfBytesLE (readSlice u128 96 16) 0)) ∗
      ptsTo (dst + 112#64) .full (leBytes128 (word128OfBytesLE (readSlice u128 112 16) 0))) ⊢
      ptsTo dst .full u128 := by
  have hd8_len : (u128.drop 8).length = 120 := by simp [h128]
  have hs1 : readSlice u128 9 16 = readSlice (u128.drop 8) 1 16 := by unfold readSlice; rw [List.drop_drop]
  have hs16 : readSlice u128 24 8 = readSlice (u128.drop 8) 16 8 := by unfold readSlice; rw [List.drop_drop]
  have h24 : writeSlice
      (writeSlice
        (writeSlice u24 0 [(readSlice (u128.drop 8) 0 1).headD 0#8])
        1 (leBytes128 (word128OfBytesLE (readSlice u128 9 16) 0)))
      16 (leBytes64 (word64OfBytesLE (readSlice u128 24 8) 0)) = readSlice u128 8 24 := by
    rw [headD_readSlice1_eq_trunc8 (u128.drop 8) (by omega), hs1, hs16, copy24_b1_q16_u8 u24 (u128.drop 8) hu24 (by omega)]; rfl
  have h0 : leBytes64 (word64OfBytesLE (readSlice u128 0 8) 0) = readSlice u128 0 8 := by
    have hl : (readSlice u128 0 8).length = 8 := readSlice_length (by omega)
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have hr (o : Nat) (ho : o + 16 ≤ 128) :
      leBytes128 (word128OfBytesLE (readSlice u128 o 16) 0) = readSlice u128 o 16 := by
    have hl : (readSlice u128 o 16).length = 16 := readSlice_length (by omega)
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have m1 (o k n : Nat) (ho : o + k + n ≤ 128) :
      (ptsTo (dst + BitVec.ofNat 64 o) .full (readSlice u128 o k) ∗
       ptsTo (dst + BitVec.ofNat 64 (o + k)) .full (readSlice u128 (o + k) n)) =
      ptsTo (dst + BitVec.ofNat 64 o) .full (readSlice u128 o (k + n)) := by
    rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) rfl (by omega),
      readSlice_adj_append u128 o k n (by omega)]
  rw [h0, h24, hr 32 (by decide), hr 48 (by decide), hr 64 (by decide), hr 80 (by decide),
    hr 96 (by decide), hr 112 (by decide),
    m1 96 16 16 (by decide), m1 80 16 32 (by decide), m1 64 16 48 (by decide),
    m1 48 16 64 (by decide), m1 32 16 80 (by decide), m1 8 24 96 (by decide)]
  conv_lhs => arg 1; rw [show dst = dst + BitVec.ofNat 64 0 by simp]
  rw [m1 0 8 120 (by decide), BitVec.add_zero,
    show readSlice u128 0 128 = u128 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h128)]]
  exact Entails.rfl

private theorem v2_repack_optPolyEnc_direct {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dst : BitVec 64) (epb : PolynomialEncoder) (cap0 : Nat) (enc48 : List (BitVec 8))
    (hbnd : dst.toNat + 56 ≤ 2 ^ 64) (hc0 : cap0 < 2 ^ 63) (h48 : enc48.length = 48) :
    (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 cap0)) ∗ ptsTo (dst + 8#64) .full enc48 ∗
      StatesFromPbReloc.ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) cap0 (enc48.take 44)) ⊢
      ProtoPolyEncoderOwn m.Block dst .full (pbToProtoPolyEncoder epb) := by
  have hre := repack_optPolyEnc_some m.Block dst epb (BitVec.ofNat 64 cap0) enc48 hbnd h48
  dsimp only [ptsToU64, OptEncHeap] at hre
  iStart as [a [b hcore]]; iApply (hre); iFrame!; iExists cap0; iSplitL []; · iPureIntro; exact ⟨hc0, rfl⟩
  iExact hcore

/-! ## 1. Arm 1: `KeysSampled` (`B49`, 52 blocks) -/

section Arm1

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : @StatesV2Ctx F onExit pl ctx m)

omit [SepPersistent ctx] in
private theorem arm1_err_276 (x22 x8 x26 : BitVec 64) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa)
    (hx26 : x26.truncate 8 = 0#8) :
    (ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 276 [.i64 c.sretPtr, .i64 x22, .i64 x8, .i64 x26] := by
  v2_unfold; iStart as [hsretU hpb hheap ha0 ha1]
  v2_split_u hsretU, c.sretPtr, [8, 8, 16, 0x380] => [hs0 [hs8 [hs10 hsTail]]]
  wp_steps; dsimp only [spqrStatesFromPb_ir_276]; wp_jump
  wp_steps; dsimp only [spqrStatesFromPb_ir_375]; wp_jump
  simp only [Nat.reduceAdd]
  have hpack := pack_spqrErr_3u64 (c.sretPtr + 8#64) x26 x22 x8 .stateDecode (add_ofNat_bound c.hsret (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hpack
  iApply (wp_err_443 c.deps c.allocaBase c.pbPtr c.sretPtr c.pb .stateDecode c.physAvail c.slotsAvail pa sa c.hsret herr hpa hsa)
  iFrame!; iApply (hpack); iFrame!; iApply (spqrErrWitness_of_tag_stateDecode x26 x22 x8 hx26); iPureIntro

private theorem arm1_err_169 (optEnc : Option PolynomialEncoder) (encCap x22 x26 : BitVec 64)
    (enc48 : List (BitVec 8)) (pa sa : Nat) (h48 : enc48.length = 48)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa)
    (hx26 : x26.truncate 8 = 0#8) :
    (c.base pa sa ∗ ptsToUninit c.a0 1504 ∗ W0 c.a0 1504 encCap ∗ P0 c.a0 1512 enc48 ∗
      U0 c.a0 1560 752 ∗ ptsToUninit c.a1 8 ∗ OptEncHeap m.Block optEnc encCap enc48) ⊢
      c.wp 169 [.i64 c.sretPtr, .i64 x22, .i64 x26] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hg0 h1504 h1512 hg1560 ha1 hencH]
  have hab0 : c.a0.toNat + 2312 ≤ 2 ^ 64 := Nat.le_trans (c.hab 0 2312 (by decide)).2 (by unfold Arm64.USER_VA_LIMIT; decide)
  have h171 : ∀ (pa' : Nat), pa ≤ pa' →
      (ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa' sa ∗
        ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 171 [.i64 c.sretPtr, .i64 x22, .i64 x26] := by
    intro pa' hpa'; v2_unfold; iStart as [hsretU hpb hheap ha0 ha1]
    iMaterialize ha1 as ⟨%b8, %hb8, ha1⟩; rw [leBytes64_word64_exact b8 hb8]
    wp_steps; rw [alloca1_sub8_eq]; wp_steps; dsimp only [spqrStatesFromPb_ir_171]; wp_jump
    v2_forget64 ha1, c.a1 => ha1u
    iApply (arm1_err_276 c x22 _ x26 pa' sa herr (by omega) hsa hx26); v2_frame!
  wp_steps; dsimp only [spqrStatesFromPb_ir_169]
  cases optEnc with
  | none =>
    dsimp only [OptEncHeap]; iDestruct hencH as %hnone; rw [hnone]; wp_br_t
    v2_forget64 h1504, (c.a0 + 1504#64) => u1504; v2_forget h1512, (c.a0 + 1512#64), h48 => u1512
    v2_merge_u [hg0 u1504 u1512 hg1560], c.a0, [1504, 8, 48, 752] => ha0
    iApply (h171 pa (Nat.le_refl _)); v2_frame!
  | some epb =>
    dsimp only [OptEncHeap]; iDestruct hencH as ⟨%cap0, %hcP, hcore⟩; rcases hcP with ⟨hc0, rfl⟩
    wp_br_false (addPState_eq_false_of_lt63 hc0)
    have hr := v2_repack_optPolyEnc_direct m (c.a0 + 1504#64) epb cap0 enc48 (add_ofNat_bound hab0 (by decide)) hc0 h48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hr
    iDestruct (hr) with [h1504 h1512 hcore] as hproto
    wp_steps; v2_drop_glue hctx, dropProtoPolyEncV2_fnSpecAt c.deps (c.a0 + 1504#64) (pbToProtoPolyEncoder epb) pa sa, hproto, hheap, add_ofNat_bound hab0 (by decide)
    iIntros ⟨%pa', %hpa', h1504u, hheap⟩; wp_steps; dsimp only [spqrStatesFromPb_ir_170]; wp_jump
    v2_merge_u [hg0 h1504u hg1560], c.a0, [1504, 56, 752] => ha0
    iApply (h171 pa' hpa'); v2_frame!

private theorem arm1_err_141 (optEnc : Option PolynomialEncoder) (encCap : BitVec 64) (enc48 : List (BitVec 8))
    (cEk cDk : Nat) (bEk bDk : BitVec 64) (ekBs dkBs : List (BitVec 8))
    (vek : VecProps bEk ekBs cEk) (vdk : VecProps bDk dkBs cDk) (h48 : enc48.length = 48)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode)) :
    (c.base c.physAvail c.slotsAvail ∗ IteBuf m bEk ekBs cEk ∗ IteBuf m bDk dkBs cDk ∗
      ptsToUninit c.a0 224 ∗ W0 c.a0 224 bDk ∗ U0 c.a0 232 1272 ∗ W0 c.a0 1504 encCap ∗
      P0 c.a0 1512 enc48 ∗ U0 c.a0 1560 752 ∗ ptsToUninit c.a1 8 ∗ OptEncHeap m.Block optEnc encCap enc48) ⊢
      c.wp 141 [.i64 (BitVec.ofNat 64 cEk), .i64 (BitVec.ofNat 64 cDk), .i64 bEk, .i64 bDk,
        .i64 c.sretPtr, .i64 c.pbPtr] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hekB hdkB hg0 h224 hg232 h1504 h1512 hg1560 ha1 hencH]
  iCombine hsretU hpb hg0 hg232 h1504 h1512 hg1560 ha1 hencH as hK; v2_hide hK => K, hKeq
  have h168 : ∀ (x22' : BitVec 64), (ctx ∗ K ∗ m.Heap c.physAvail c.slotsAvail ∗ W0 c.a0 224 bDk) ⊢
      c.wp 168 [.i64 (BitVec.zeroExtend 64 (0#32 ||| 0#32)), .i64 (BitVec.ofNat 64 cEk), .i64 c.sretPtr, .i64 x22'] := by
    intro x22'; iStart as [#hctx hK hheap h224]; wp_steps; dsimp only [spqrStatesFromPb_ir_168]; wp_jump
    rw [hKeq]; iDestruct hK as [[[[[[[[hsretU hpb] hg0] hg232] h1504] h1512] hg1560] ha1] hencH]
    v2_forget64 h224, (c.a0 + 224#64) => u224
    v2_merge_u [hg0 u224 hg232], c.a0, [224, 8, 1272] => hg0_all
    iApply (arm1_err_169 c optEnc encCap x22' _ enc48 c.physAvail c.slotsAvail h48 herr (Nat.sub_le _ _) (Nat.sub_le _ _)
      (by simpa [BitVec.or_self] using bfi_zero_trunc8_v2 (BitVec.ofNat 64 cEk))); v2_frame!
  have h143 : (ctx ∗ K ∗ m.Heap c.physAvail c.slotsAvail ∗ IteBuf m bDk dkBs cDk ∗ W0 c.a0 224 bDk) ⊢
      c.wp 143 [.i64 (BitVec.ofNat 64 cDk), .i64 (BitVec.ofNat 64 cEk), .i64 bDk, .i64 c.sretPtr, .i64 bEk, .i64 c.pbPtr] := by
    iStart as [#hctx hK hheap hdkB h224]; iMod (iteBuf_to_uninit m bDk dkBs cDk vdk) with [hdkB] as hdkD
    wp_steps; dsimp only [spqrStatesFromPb_ir_143]
    by_cases hc : cDk = 0
    · iDestruct (ite_emp_eq_zero hc) with [hdkD] as _; wp_br_true (ofNat64_beq_zero_true hc)
      iApply (h168 _); iFrame [hK]; v2_frame!
    · iDestruct (ite_emp_ne_zero hc) with [hdkD] as [hu hblk]
      wp_br_false (ofNat64_beq_zero_false vdk.hc63 hc)
      wp_steps; dsimp only [spqrStatesFromPb_ir_144]; wp_jump
      wp_steps; v2_dealloc hctx, c.deps, bDk, cDk, c.physAvail, c.slotsAvail, hu, hblk, hheap, vdk.hne
      wp_steps; dsimp only [spqrStatesFromPb_ir_145]; wp_jump
      wp_steps; dsimp only [spqrStatesFromPb_ir_146]; wp_br_t
      iApply (h168 _); iFrame [hK]; v2_frame!
  wp_steps; dsimp only [spqrStatesFromPb_ir_141]
  v2_opt_dealloc_ite hctx, c.deps, m, bEk, ekBs, cEk, vek, c.physAvail, c.slotsAvail, hekB, hheap, spqrStatesFromPb_ir_142 =>
    (iApply (h143); iFrame [hK]; v2_frame!)

private theorem arm1_err_136 (optEnc : Option PolynomialEncoder) (encCap : BitVec 64) (enc48 : List (BitVec 8))
    (cEk cDk : Nat) (bEk bDk : BitVec 64) (ekBs dkBs : List (BitVec 8))
    (vek : VecProps bEk ekBs cEk) (vdk : VecProps bDk dkBs cDk)
    (optAuth : Option ProtoAuthenticator) (wRkCap wRkPtr wMkCap wMkPtr : BitVec 64) (authHeap : SepProp)
    (hauthSpec : match optAuth with
      | none => wRkCap = vecNoneNicheWord ∧ authHeap = emp
      | some a => ∃ (cRk cMk : Nat) (bRk bMk : BitVec 64),
          VecProps bRk a.rootKey cRk ∧ VecProps bMk a.macKey cMk ∧
          wRkCap = BitVec.ofNat 64 cRk ∧ wRkPtr = bRk ∧ wMkCap = BitVec.ofNat 64 cMk ∧ wMkPtr = bMk ∧
          authHeap = (IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk))
    (h48 : enc48.length = 48)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode)) :
    (c.base c.physAvail c.slotsAvail ∗ authHeap ∗ IteBuf m bEk ekBs cEk ∗ IteBuf m bDk dkBs cDk ∗
      ptsToUninit c.a0 224 ∗ W0 c.a0 224 bDk ∗ U0 c.a0 232 1272 ∗ W0 c.a0 1504 encCap ∗
      P0 c.a0 1512 enc48 ∗ U0 c.a0 1560 752 ∗ ptsToUninit c.a1 8 ∗ OptEncHeap m.Block optEnc encCap enc48) ⊢
      c.wp 136 [.i64 wRkCap, .i64 (BitVec.ofNat 64 cEk), .i64 (BitVec.ofNat 64 cDk), .i64 bEk,
        .i64 wMkCap, .i64 wRkPtr, .i64 bDk, .i64 wMkPtr, .i64 c.sretPtr, .i64 c.pbPtr] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hauthH hekB hdkB hg0 h224 hg232 h1504 h1512 hg1560 ha1 hencH]
  wp_steps; dsimp only [spqrStatesFromPb_ir_136]
  cases optAuth with
  | none =>
    rcases hauthSpec with ⟨rfl, rfl⟩; wp_br_t
    iApply (arm1_err_141 c optEnc encCap enc48 cEk cDk bEk bDk ekBs dkBs vek vdk h48 herr); v2_frame!
  | some a =>
    rcases hauthSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, rfl, rfl, rfl, rfl, rfl⟩
    wp_br_false (addPState_eq_false_of_lt63 vrk.hc63)
    iDestruct hauthH as [hrkB hmkB]
    iCombine hsretU hpb hekB hdkB hg0 hg232 h1504 h1512 hg1560 ha1 hencH as hK; v2_hide hK => K, hKeq
    have h139 : (ctx ∗ K ∗ m.Heap c.physAvail c.slotsAvail ∗ IteBuf m wMkPtr a.macKey cMk ∗ W0 c.a0 224 bDk) ⊢
        c.wp 139 [.i64 (BitVec.ofNat 64 cMk), .i64 (BitVec.ofNat 64 cEk), .i64 wMkPtr,
          .i64 (BitVec.ofNat 64 cDk), .i64 bEk, .i64 bDk, .i64 c.sretPtr, .i64 c.pbPtr] := by
      v2_unfold; iStart as [#hctx hK hheap hmkB h224]; wp_steps; dsimp only [spqrStatesFromPb_ir_139]
      v2_opt_dealloc_ite hctx, c.deps, m, wMkPtr, a.macKey, cMk, vmk, c.physAvail, c.slotsAvail, hmkB, hheap, spqrStatesFromPb_ir_140 =>
        (rw [hKeq]; iDestruct hK as [[[[[[[[[[hsretU hpb] hekB] hdkB] hg0] hg232] h1504] h1512] hg1560] ha1] hencH]
         iApply (arm1_err_141 c optEnc encCap enc48 cEk cDk bEk bDk ekBs dkBs vek vdk h48 herr); v2_frame!)
    wp_steps; dsimp only [spqrStatesFromPb_ir_137]
    v2_opt_dealloc_ite hctx, c.deps, m, wRkPtr, a.rootKey, cRk, vrk, c.physAvail, c.slotsAvail, hrkB, hheap, spqrStatesFromPb_ir_138 =>
      (iApply (h139); iFrame [hK]; v2_frame!)

private theorem arm1_err_272_273 (cDk : Nat) (bDk : BitVec 64) (dkBs : List (BitVec 8))
    (vdk : VecProps bDk dkBs cDk) (x22 : BitVec 64) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (∀ x8, (c.base pa sa ∗ IteBuf m bDk dkBs cDk ∗ ptsToUninit c.a0 224 ∗
        W0 c.a0 224 bDk ∗ U0 c.a0 232 2080 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 273 [.i64 (BitVec.ofNat 64 cDk), .i64 c.sretPtr, .i64 x22, .i64 x8]) := by
  intro x8; v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hdkB hg0 h224 hg232 ha1]
  wp_steps; dsimp only [spqrStatesFromPb_ir_273]
  v2_opt_dealloc_ite hctx, c.deps, m, bDk, dkBs, cDk, vdk, pa, sa, hdkB, hheap, spqrStatesFromPb_ir_274 =>
    (wp_steps; dsimp only [spqrStatesFromPb_ir_275]; wp_jump
     v2_forget64 h224, (c.a0 + 224#64) => u224; v2_merge_u [hg0 u224 hg232], c.a0, [224, 8, 2080] => ha0
     iApply (arm1_err_276 c x22 _ 0#64 pa sa herr hpa hsa rfl); v2_frame!)

private theorem arm1_err_266 (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator)
    (cEk cDk : Nat) (bEk bDk : BitVec 64) (ekBs dkBs : List (BitVec 8))
    (vek : VecProps bEk ekBs cEk) (vdk : VecProps bDk dkBs cDk) (x8 : BitVec 64) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m bEk ekBs cEk ∗ IteBuf m bDk dkBs cDk ∗ ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗
      U0 c.a0 208 8 ∗ W0 c.a0 216 bEk ∗ W0 c.a0 224 bDk ∗ U0 c.a0 232 8 ∗
      W0 c.a0 240 (BitVec.ofNat 64 cEk) ∗ U0 c.a0 248 2064 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      c.wp 266 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 dstRk, .i64 (BitVec.ofNat 64 cDk),
        .i64 c.sretPtr, .i64 x8] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hrkC hmkC hekB hdkB hg0 h200 hg208 h216 h224 hg232 h240 hg248 ha1]
  wp_steps; dsimp only [spqrStatesFromPb_ir_266]
  v2_forget64 h240, (c.a0 + 240#64) => u240; v2_merge_uo [hg232 u240 hg248], c.a0, 232, [8, 8, 2064] => hg232_all
  iCombine hsretU hpb hdkB h224 hg232_all as hK; v2_hide hK => K, hKeq
  have h270 : ∀ (x8' : BitVec 64), (ctx ∗ K ∗ m.Heap pa sa ∗ IteBuf m bEk ekBs cEk ∗
      ptsToUninit c.a0 216 ∗ W0 c.a0 216 bEk ∗ ptsToUninit c.a1 8) ⊢
      c.wp 270 [.i64 (BitVec.ofNat 64 cEk), .i64 (BitVec.ofNat 64 cDk), .i64 c.sretPtr,
        .i64 (BitVec.ofNat 64 a.rootKey.length), .i64 x8'] := by
    intro x8'; v2_unfold; iStart as [#hctx hK hheap hekB hg0 h216 ha1]
    wp_steps; dsimp only [spqrStatesFromPb_ir_270]
    v2_forget64 h216, (c.a0 + 216#64) => u216; v2_merge_u [hg0 u216], c.a0, [216, 8] => hg0_224
    iMod (iteBuf_to_uninit m bEk ekBs cEk vek) with [hekB] as hekD
    by_cases hc : cEk = 0
    · iDestruct (ite_emp_eq_zero hc) with [hekD] as _; wp_br_true (ofNat64_beq_zero_true hc)
      rw [hKeq]; iDestruct hK as [[[[hsretU hpb] hdkB] h224] hg232_all]
      iApply (arm1_err_272_273 c cDk bDk dkBs vdk _ pa sa herr hpa hsa x8'); v2_frame!
    · iDestruct (ite_emp_ne_zero hc) with [hekD] as [hu hblk]
      wp_br_false (ofNat64_beq_zero_false vek.hc63 hc)
      wp_steps; dsimp only [spqrStatesFromPb_ir_271]; wp_jump
      wp_steps; v2_dealloc hctx, c.deps, bEk, cEk, pa, sa, hu, hblk, hheap, vek.hne
      wp_steps; dsimp only [spqrStatesFromPb_ir_272]; wp_jump
      rw [hKeq]; iDestruct hK as [[[[hsretU hpb] hdkB] h224] hg232_all]
      iApply (arm1_err_272_273 c cDk bDk dkBs vdk _ pa sa herr hpa hsa _); v2_frame!
  have h268 : ∀ (x8' : BitVec 64), (ctx ∗ K ∗ m.Heap pa sa ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m bEk ekBs cEk ∗ ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗ W0 c.a0 216 bEk ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      c.wp 268 [.i64 (BitVec.ofNat 64 cEk), .i64 (BitVec.ofNat 64 cDk), .i64 c.sretPtr,
        .i64 (BitVec.ofNat 64 a.rootKey.length), .i64 x8'] := by
    intro x8'; v2_unfold; iStart as [#hctx hK hheap hmkC hekB hg0 h200 hg208 h216 ha1]
    wp_steps; rw [alloca1_sub8_eq]; wp_steps; dsimp only [spqrStatesFromPb_ir_268]
    v2_forget64 ha1, c.a1 => ha1u
    v2_opt_dealloc_cloned hctx, c.deps, m, dstMk, a.macKey, pa, sa, hmkC, hheap, spqrStatesFromPb_ir_269 =>
      (v2_forget64 h200, (c.a0 + 200#64) => u200
       v2_merge_u [hg0 u200 hg208], c.a0, [200, 8, 8] => hg0_216
       iApply (h270 _); iFrame [hK]; v2_frame!)
  v2_opt_dealloc_cloned hctx, c.deps, m, dstRk, a.rootKey, pa, sa, hrkC, hheap, spqrStatesFromPb_ir_267 =>
    (iApply (h268 _); iFrame [hK]; v2_frame!)

private theorem arm1_err_149 (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator)
    (cEk cDk : Nat) (bEk bDk : BitVec 64) (ekBs dkBs : List (BitVec 8))
    (vek : VecProps bEk ekBs cEk) (vdk : VecProps bDk dkBs cDk) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m bEk ekBs cEk ∗ IteBuf m bDk dkBs cDk ∗ ptsToUninit c.a0 88 ∗
      W0 c.a0 88 (BitVec.ofNat 64 cDk) ∗ U0 c.a0 96 104 ∗ W0 c.a0 200 dstMk ∗
      U0 c.a0 208 8 ∗ W0 c.a0 216 bEk ∗ W0 c.a0 224 bDk ∗ W0 c.a0 232 dstRk ∗
      U0 c.a0 240 2072 ∗ ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      c.wp 149 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 cEk), .i64 c.sretPtr] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hrkC hmkC hekB hdkB hg0 h88 hg96 h200 hg208 h216 h224 h232 hg240 ha1]
  wp_steps; dsimp only [spqrStatesFromPb_ir_149]
  iCombine hsretU hpb hdkB h224 hg240 as hK; v2_hide hK => K, hKeq
  have h153 : (ctx ∗ K ∗ m.Heap pa sa ∗ IteBuf m bEk ekBs cEk ∗ ptsToUninit c.a0 88 ∗
      W0 c.a0 88 (BitVec.ofNat 64 cDk) ∗ U0 c.a0 96 120 ∗ W0 c.a0 216 bEk ∗ U0 c.a0 232 8 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 153 [.i64 (BitVec.ofNat 64 cEk), .i64 c.sretPtr, .i64 (BitVec.ofNat 64 a.rootKey.length)] := by
    v2_unfold; iStart as [#hctx hK hheap hekB hg0 h88 hg96 h216 u232 ha1]
    wp_steps; dsimp only [spqrStatesFromPb_ir_153]
    v2_forget64 h88, (c.a0 + 88#64) => u88; v2_forget64 h216, (c.a0 + 216#64) => u216
    v2_merge_u [hg0 u88 hg96 u216], c.a0, [88, 8, 120, 8] => hg0_224
    iMod (iteBuf_to_uninit m bEk ekBs cEk vek) with [hekB] as hekD
    by_cases hc : cEk = 0
    · iDestruct (ite_emp_eq_zero hc) with [hekD] as _; wp_br_true (ofNat64_beq_zero_true hc)
      rw [hKeq]; iDestruct hK as [[[[hsretU hpb] hdkB] h224] hg240]
      v2_merge_uo [u232 hg240], c.a0, 232, [8, 2072] => hg232_all
      iApply (arm1_err_272_273 c cDk bDk dkBs vdk _ pa sa herr hpa hsa _); v2_frame!
    · iDestruct (ite_emp_ne_zero hc) with [hekD] as [hu hblk]
      wp_br_false (ofNat64_beq_zero_false vek.hc63 hc)
      wp_steps; dsimp only [spqrStatesFromPb_ir_154]; wp_jump
      wp_steps; v2_dealloc hctx, c.deps, bEk, cEk, pa, sa, hu, hblk, hheap, vek.hne
      wp_steps; dsimp only [spqrStatesFromPb_ir_272]; wp_jump
      rw [hKeq]; iDestruct hK as [[[[hsretU hpb] hdkB] h224] hg240]
      v2_merge_uo [u232 hg240], c.a0, 232, [8, 2072] => hg232_all
      iApply (arm1_err_272_273 c cDk bDk dkBs vdk _ pa sa herr hpa hsa _); v2_frame!
  have h151 : (ctx ∗ K ∗ m.Heap pa sa ∗ ClonedVecBuf m dstMk a.macKey ∗ IteBuf m bEk ekBs cEk ∗
      ptsToUninit c.a0 88 ∗ W0 c.a0 88 (BitVec.ofNat 64 cDk) ∗ U0 c.a0 96 104 ∗ W0 c.a0 200 dstMk ∗
      U0 c.a0 208 8 ∗ W0 c.a0 216 bEk ∗ U0 c.a0 232 8 ∗ ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      c.wp 151 [.i64 (BitVec.ofNat 64 cEk), .i64 c.sretPtr, .i64 (BitVec.ofNat 64 a.rootKey.length)] := by
    v2_unfold; iStart as [#hctx hK hheap hmkC hekB hg0 h88 hg96 h200 hg208 h216 u232 ha1]
    wp_steps; rw [alloca1_sub8_eq]; wp_steps; dsimp only [spqrStatesFromPb_ir_151]
    v2_forget64 ha1, c.a1 => ha1u
    v2_opt_dealloc_cloned hctx, c.deps, m, dstMk, a.macKey, pa, sa, hmkC, hheap, spqrStatesFromPb_ir_152 =>
      (v2_forget64 h200, (c.a0 + 200#64) => u200
       v2_merge_uo [hg96 u200 hg208], c.a0, 96, [104, 8, 8] => hg96_120
       iApply (h153); iFrame [hK]; v2_frame!)
  v2_opt_dealloc_cloned hctx, c.deps, m, dstRk, a.rootKey, pa, sa, hrkC, hheap, spqrStatesFromPb_ir_150 =>
    (v2_forget64 h232, (c.a0 + 232#64) => u232
     iApply (h151); iFrame [hK]; v2_frame!)

omit [SepPersistent ctx] in
private theorem arm1_pack_ok_v2 (dstRk dstMk : BitVec 64) (u : V1State.Unchunked.HeaderSent)
    (a : ProtoAuthenticator) (cEk cDk : Nat) (bEk bDk : BitVec 64)
    (vek : VecProps bEk u.ek cEk) (vdk : VecProps bDk u.dk cDk)
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (rb : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hx20 : rb.x20 = 3#64) (htag : rb.x18.truncate 32 = polyEncTag32 enc)
    (hbytes : sretBytes010_190 rb bbc s250 s360 ++ leBytes64 rb.x5 = core388 ++ pad4)
    (hx11 : rb.x11 = BitVec.ofNat 64 a.rootKey.length) (hwf0 : wf0 = dstRk)
    (hx24 : rb.x24 = BitVec.ofNat 64 a.rootKey.length) (hw918 : w918 = BitVec.ofNat 64 a.macKey.length)
    (hx10 : rb.x10 = dstMk) (hwc0 : wc0 = BitVec.ofNat 64 a.macKey.length)
    (hx26 : rb.x26 = BitVec.ofNat 64 cEk) (hx22 : rb.x22 = bEk) (hx2 : rb.x2 = BitVec.ofNat 64 u.ek.length)
    (hx27 : rb.x27 = BitVec.ofNat 64 cDk) (hx14 : rb.x14 = bDk)
    (hwd8 : wd8 = BitVec.ofNat 64 u.dk.length) (hx17 : rb.x17 = u.epoch) :
    (V2SretWritten c.sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
      ClonedVecBuf m dstMk a.macKey ∗ IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk) ⊢
      StatesResultOwn (F := F) m.Block c.sretPtr .full
        (.ok (.keysSampled { uc := { epoch := u.epoch, auth := Authenticator.fromPb a, ek := u.ek, dk := u.dk },
                             sending_hdr := enc })) := by
  have hsret := c.hsret
  have henc := pack_polyEncoder_at_008 m.Block c.sretPtr rb bbc s250 s360 enc core388 pad4 hsret hs250 hs360 hcore hpad4 htag hbytes
  have hrk := pack_cloned_byteVec m (c.sretPtr + 0x198#64) dstRk a.rootKey (add_ofNat_bound hsret (by decide))
  have hmk := pack_cloned_byteVec m (c.sretPtr + 0x1b0#64) dstMk a.macKey (add_ofNat_bound hsret (by decide))
  have hek := pack_byteVec_hdr m (c.sretPtr + 0x1c8#64) u.ek cEk bEk (add_ofNat_bound hsret (by decide)) vek.hle vek.hc63 vek.hne vek.hbnd
  have hdk := pack_byteVec_hdr m (c.sretPtr + 0x1e0#64) u.dk cDk bDk (add_ofNat_bound hsret (by decide)) vdk.hle vdk.hc63 vdk.hne vdk.hbnd
  have htail := pack_tail_200 c.sretPtr rb.simd.v4 wa8 b94 s100 s250 s770 hs100 (by omega) hs770
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at henc hrk hmk hek hdk htail
  dsimp only [V2SretWritten, StatesResultOwn, StatesOwn, UnchunkedHeaderSentOwn, AuthenticatorOwn, Authenticator.fromPb, IteBuf]
  simp only [hx20, hx11, hwf0, hx24, hw918, hx10, hwc0, hx26, hx22, hx2, hx27, hx14, hwd8, hx17,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iStart as [[hw0 [hw8 [hw10 [hw18 [hw20 [hw28 [hw30 [hw38 [hw40 [hw48 [hw50 [hw58 [hw60 [hw68 [hw78 [hw88 [hw90 [hwa8
    [hw190 [hw198 [hw1a0 [hw1a8 [hw1b0 [hw1b8 [hw1c0 [hw1c8 [hw1d0 [hw1d8 [hw1e0 [hw1e8 [hw1f0 [hw1f8 [hw200 [hw210 [hw218 [hw230 hw378]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]] [hcore [hrkC [hmkC [hekB hdkB]]]]]
  iDestruct (htail) with [hw200 hw210 hw218 hw230 hw378] as ⟨%tail, %htl, htlP⟩
  iDestruct (henc) with [hw8 hw10 hw18 hw20 hw28 hw30 hw38 hw40 hw48 hw50 hw58 hw60 hw68 hw78 hw88 hw90 hwa8 hw190 hcore] as hEncO
  iDestruct (hrk) with [hw198 hw1a0 hw1a8 hrkC] as hRkO; iDestruct (hmk) with [hw1b0 hw1b8 hw1c0 hmkC] as hMkO
  iDestruct (hek) with [hw1c8 hw1d0 hw1d8 hekB] as hEkO; iDestruct (hdk) with [hw1e0 hw1e8 hw1f0 hdkB] as hDkO
  iExists tail; iSplitL []; · iPureIntro; exact ⟨hsret, htl⟩
  iSplitL [hw0]; · iExact hw0
  iSplitL [hEncO]; · iExact hEncO
  iSplitR [htlP]; swap; · iExact htlP
  iSplitL []; · iPureIntro; exact add_ofNat_bound hsret (by decide)
  iSplitL [hRkO hMkO]
  · iSplitL []; · iPureIntro; exact add_ofNat_bound hsret (by decide)
    iFrame!
  iFrame!

private theorem arm1_ok_300 (dstRk dstMk : BitVec 64) (u : V1State.Unchunked.HeaderSent)
    (a : ProtoAuthenticator) (cEk cDk : Nat) (bEk bDk : BitVec 64)
    (vek : VecProps bEk u.ek cEk) (vdk : VecProps bDk u.dk cDk)
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8)) (pa sa : Nat)
    (hek1152 : u.ek.length = 0x480) (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.keysSampled { uc := { epoch := u.epoch, auth := Authenticator.fromPb a, ek := u.ek, dk := u.dk },
                          sending_hdr := enc }))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
      ClonedVecBuf m dstMk a.macKey ∗ IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk ∗
      ptsToUninit c.a0 88 ∗ W0 c.a0 88 (BitVec.ofNat 64 cDk) ∗ U0 c.a0 96 16 ∗ W0 c.a0 112 u.epoch ∗
      U0 c.a0 120 80 ∗ W0 c.a0 200 dstMk ∗ W0 c.a0 208 (BitVec.ofNat 64 u.dk.length) ∗
      W0 c.a0 216 bEk ∗ W0 c.a0 224 bDk ∗ W0 c.a0 232 dstRk ∗ U0 c.a0 240 1656 ∗
      W0 c.a0 1896 (polyEncTag64 enc) ∗ P0 c.a0 1904 (core388 ++ pad4) ∗ U0 c.a0 2296 16 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      c.wp 300 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 c.sretPtr,
        .i64 (polyEncTag64 enc), .i64 (BitVec.ofNat 64 cEk)] := by
  rcases c with ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hcore hrkC hmkC hekB hdkB hg0 h88 hg96 h112 hg120 h200 h208 h216 h224 h232 hg240 h1896 hsrc hg2296 ha1]
  generalize hsrc_def : (core388 ++ pad4) = src392
  have h392 : src392.length = 392 := by rw [← hsrc_def]; simp [hcore, hpad4]
  v2_split_uo hg120, allocaBase 0, 120, [20, 4, 16, 8, 12, 4, 8, 8] => [hg120a [hu140 [hg144 [hu160 [hg168 [hu180 [hu184 hg192]]]]]]]
  rw [split_a0_240_stage (allocaBase 0)]
  iDestruct hg240 as [hg240 [hu248 [hg576 [hu584 [hu616 [hu632 [hu648 [hu664 [hu680 [hu696 [hu712 [hu728 [hu744 [hu760 [hu776 [hu792 [hu808 [hu824 [hu840 [hg848 [hu856 [hu880 [hu888 hg904]]]]]]]]]]]]]]]]]]]]]]]
  iMaterialize hu856 as ⟨%u360lo, %hlo, h856⟩; iMaterialize hu888 as ⟨%u360hi, %hhi, h888⟩
  iCombine hsretU hpb hheap hcore hrkC hmkC hekB hdkB hg0 hg96 h112 hg120a hu140 hg144 hu160 hg168 hg192 h200 h208 h224 h232 hg240 hu248 hg576 hu584 hg848 hu880 hg904 h1896 hg2296 as hKeep
  v2_block spqrStatesFromPb_ir_300
  iApply (wpOps_frame_opaque); iFrame [hKeep]; iIntros %K300 %hK300
  v2_auto_steps
  rw [hK300]; clear hK300; iIntros hKeep
  v2_term spqrStatesFromPb_ir_300; v2_jump_fast
  iDestruct hKeep as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsretU hpb] hheap] hcore] hrkC] hmkC] hekB] hdkB] hg0] hg96] h112] hg120a] hu140] hg144] hu160] hg168] hg192] h200] h208] h224] h232] hg240] hu248] hg576] hu584] hg848] hu880] hg904] h1896] hg2296]
  v2_forget64 h88, (allocaBase 0 + 88#64) => u88; v2_forget64 h216, (allocaBase 0 + 216#64) => u216
  v2_merge_u [hg0 u88 hg96], allocaBase 0, [88, 8, 16] => hg0_112
  iMaterialize hu584 as ⟨%u250, %hu250, h584⟩; iMaterialize hu880 as ⟨%u360m, %hu360m, h880⟩
  iMaterialize hu140 as ⟨%b94, %hb94, hb94p⟩; iMaterialize hu160 as ⟨%ba8, %hba8, hba8p⟩
  iMaterialize hu248 as ⟨%s100, %hs100, hs100p⟩
  iDestruct (ptsTo_bytes8_eq_u64 (allocaBase 0 + 160#64) ba8 hba8) with [hba8p] as hwa8p
  simp only [list_headD_eq_getD0]
  iCombine hu664 hu680 hu744 hu760 hu776 hu792 hu808 hu824 h856 as hP1
  iCombine h584 hu616 hu632 hu648 hu696 hu712 hu728 hu840 h880 h888 h1896 hsrc hg2296 as hP2
  iCombine hP1 hP2 as hStg
  iMod (v2_enc392_stage_finish_L (allocaBase 0) (polyEncTag64 enc) u250 u360lo u360m u360hi src392 hu250 hlo hu360m hhi h392) with
    [hStg] as ⟨%s250, %s360, %s770, %hsP, hs250p, hs360p, hs770p, hg1936⟩
  rcases hsP with ⟨hs250l, hs250d, hs360l, hs360t, hs360r, hs770l⟩
  iApply (wp_ok_301 deps allocaBase pbPtr sretPtr
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    u.epoch dstMk bDk b94 (word64OfBytesLE ba8 0)
    (leBytes32 (BitVec.zeroExtend 32 ((readSlice src392 0x80 1).getD 0 0#8)))
    (BitVec.ofNat 64 a.macKey.length) (BitVec.ofNat 64 u.dk.length) dstRk
    s100 s250 s360 s770 (BitVec.ofNat 64 a.macKey.length)
    (PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
      ClonedVecBuf m dstMk a.macKey ∗ IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk)
    pb physAvail slotsAvail pa sa hab hsret hb94 (leBytes32_length _) hs100 hs250l hs360l hs770l hpa hsa ?_)
  · dsimp only [V2OkStageOwn]; iFrame!
  · rw [hres]
    refine arm1_pack_ok_v2 ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩ dstRk dstMk u a cEk cDk bEk bDk vek vdk enc core388 pad4 _
      b94 (word64OfBytesLE ba8 0) _ _ _ _ s100 s250 s360 s770 _ hcore hpad4 hs100 hs250l hs360l hs770l
      rfl (polyEncTag64_trunc32 enc) ?_ rfl rfl rfl rfl rfl rfl rfl rfl (by rw [hek1152]; rfl) rfl rfl rfl rfl
    rw [hsrc_def]
    refine enc392_sretBytes_eq _ _ s250 s360 src392 h392 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by dsimp only [mkOk429Regs]; rw [zext64_zext32_8]) (by dsimp only [mkOk429Regs]; exact v2_x28_eq_v1_x28 _ _ _)
      rfl (by dsimp only [mkOk429Regs]; rw [zext64_zext32_8]) hs360r rfl
      (leBytes32_zext8_slice1 src392 0x80 (by omega)) hs360t hs250d rfl

private abbrev Arm1UcSpec (m : MallocngIface onExit pl) (v : V1State.Chunked.KeysSampled)
    (u104 : List (BitVec 8)) (ucHeap : SepProp) : Prop :=
  u104.length = 104 ∧
    (match v.uc with
     | none => word64OfBytesLE (readSlice u104 0 8) 0 = vecNoneNicheWord ∧ ucHeap = emp
     | some u => ∃ (cEk cDk : Nat) (bEk bDk : BitVec 64),
         VecProps bEk u.ek cEk ∧ VecProps bDk u.dk cDk ∧
         word64OfBytesLE (readSlice u104 0 8) 0 = BitVec.ofNat 64 cEk ∧
         word64OfBytesLE (readSlice u104 8 8) 0 = bEk ∧
         word64OfBytesLE (readSlice u104 16 8) 0 = BitVec.ofNat 64 u.ek.length ∧
         word64OfBytesLE (readSlice u104 24 8) 0 = BitVec.ofNat 64 cDk ∧
         word64OfBytesLE (readSlice u104 32 8) 0 = bDk ∧
         word64OfBytesLE (readSlice u104 40 8) 0 = BitVec.ofNat 64 u.dk.length ∧
         word64OfBytesLE (readSlice u104 96 8) 0 = u.epoch ∧
         (match u.auth with
          | none => word64OfBytesLE (readSlice u104 48 8) 0 = vecNoneNicheWord ∧
              ucHeap = (IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk)
          | some a => ∃ (cRk cMk : Nat) (bRk bMk : BitVec 64),
              VecProps bRk a.rootKey cRk ∧ VecProps bMk a.macKey cMk ∧
              word64OfBytesLE (readSlice u104 48 8) 0 = BitVec.ofNat 64 cRk ∧
              word64OfBytesLE (readSlice u104 56 8) 0 = bRk ∧
              word64OfBytesLE (readSlice u104 64 8) 0 = BitVec.ofNat 64 a.rootKey.length ∧
              word64OfBytesLE (readSlice u104 72 8) 0 = BitVec.ofNat 64 cMk ∧
              word64OfBytesLE (readSlice u104 80 8) 0 = bMk ∧
              word64OfBytesLE (readSlice u104 88 8) 0 = BitVec.ofNat 64 a.macKey.length ∧
              ucHeap = ((IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk) ∗
                IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk)))

omit [SepPersistent ctx] in
private theorem arm1_flatten_uc (v : V1State.Chunked.KeysSampled) :
    OptUnchunkedHeaderSentPBOwn m.Block (c.pbPtr + 8#64) .full v.uc ⊢
      ∃ₛ u104 : List (BitVec 8), ∃ₛ ucHeap : SepProp,
        ⌜Arm1UcSpec m v u104 ucHeap⌝ ∗ ptsTo (c.pbPtr + 8#64) .full u104 ∗ ucHeap := by
  cases huc : v.uc with
  | none =>
    dsimp only [OptUnchunkedHeaderSentPBOwn]; iStart as ⟨%t96, %ht, hn, htP⟩
    iExists (leBytes64 vecNoneNicheWord ++ t96); iExists emp; iSplitL []
    · iPureIntro; dsimp only [Arm1UcSpec]; simp only [huc]; exact ⟨by simp [ht.2], word64_readSlice_0_leBytes64 _ _, trivial⟩
    · have hm := merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 96) (leBytes64 vecNoneNicheWord) t96 (leBytes64_length _) ht.2
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hm ⊢
      iCombine hn htP as hall; rw [hm]; iFrame!
  | some u =>
    dsimp only [OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn]
    iStart as [%_huB [hek [hdk [hauth hepoch]]]]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at *
    iDestruct (v2_flatten_byteVec24 m (c.pbPtr + 8#64) u.ek) with [hek] as ⟨%ek24, %cEk, %bEk, %hekP, hekP, hekB⟩
    iDestruct (v2_flatten_byteVec24 m (c.pbPtr + 32#64) u.dk) with [hdk] as ⟨%dk24, %cDk, %bDk, %hdkP, hdkP, hdkB⟩
    iDestruct (v2_flatten_optAuth48 m (c.pbPtr + 56#64) u.auth) with [hauth] as ⟨%a48, %aH, %haP, haP, haB⟩
    rcases hekP with ⟨hek24, vek, _, hek0, hek8, hek16⟩
    rcases hdkP with ⟨hdk24, vdk, _, hdk0, hdk8, hdk16⟩
    rcases haP with ⟨ha48, haSpec⟩
    set u104 := ek24 ++ dk24 ++ a48 ++ leBytes64 u.epoch
    have h104 : u104.length = 104 := by simp [u104, hek24, hdk24, ha48]
    have hmerg : (ptsTo (c.pbPtr + 8#64) .full ek24 ∗ ptsTo (c.pbPtr + 32#64) .full dk24 ∗
        ptsTo (c.pbPtr + 56#64) .full a48 ∗ ptsTo (c.pbPtr + 104#64) .full (leBytes64 u.epoch)) =
        ptsTo (c.pbPtr + 8#64) .full u104 := by
      rw [merge_pts_off (base := c.pbPtr) (o1 := 56) (o2 := 104) (n1 := 48) (n2 := 8) a48 _ ha48 (leBytes64_length _),
        merge_pts_off (base := c.pbPtr) (o1 := 32) (o2 := 56) (n1 := 24) (n2 := 56) dk24 _ hdk24 (by simp [ha48]),
        merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 32) (n1 := 24) (n2 := 80) ek24 _ hek24 (by simp [hdk24, ha48])]
      simp only [u104, List.append_assoc]
    have hek_r (o : Nat) (ho : o + 8 ≤ 24) : readSlice u104 o 8 = readSlice ek24 o 8 := by
      dsimp only [u104]; simp only [List.append_assoc]; rw [readSlice_append_left (by omega)]
    have hdk_r (o : Nat) (ho : o + 8 ≤ 24) : readSlice u104 (24 + o) 8 = readSlice dk24 o 8 := by
      dsimp only [u104]; rw [List.append_assoc, List.append_assoc, readSlice_append_right (by omega), hek24, show 24 + o - 24 = o by omega, readSlice_append_left (by omega)]
    have ha_r (o : Nat) (ho : o + 8 ≤ 48) : readSlice u104 (48 + o) 8 = readSlice a48 o 8 := by
      dsimp only [u104]; rw [readSlice_append_left (by simp [hek24, hdk24, ha48]; omega),
        readSlice_append_right (by simp [hek24, hdk24]), show (ek24 ++ dk24).length = 48 by simp [hek24, hdk24], show 48 + o - 48 = o by omega]
    have hep : word64OfBytesLE (readSlice u104 96 8) 0 = u.epoch := by
      dsimp only [u104]; rw [word64_readSlice_append_right (by simp [hek24, hdk24, ha48]),
        show (ek24 ++ dk24 ++ a48).length = 96 by simp [hek24, hdk24, ha48], Nat.sub_self]; exact word64_readSlice_leBytes64_exact _
    iCombine hekP hdkP haP hepoch as hall; simp only [sepConj_assoc]; rw [hmerg]
    cases hau : u.auth with
    | none =>
      simp only [OptAuthFlatSpec, hau] at haSpec; rcases haSpec with ⟨hw48, rfl⟩
      iExists u104; iExists (IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk); iSplitL []
      · iPureIntro; dsimp only [Arm1UcSpec]; simp only [huc, hau]
        exact ⟨h104, cEk, cDk, bEk, bDk, vek, vdk, by rw [hek_r 0 (by decide)]; exact hek0,
          by rw [hek_r 8 (by decide)]; exact hek8, by rw [hek_r 16 (by decide)]; exact hek16,
          by rw [hdk_r 0 (by decide)]; exact hdk0, by rw [hdk_r 8 (by decide)]; exact hdk8,
          by rw [hdk_r 16 (by decide)]; exact hdk16, hep, by rw [ha_r 0 (by decide)]; exact hw48, rfl⟩
      · iFrame!
    | some a =>
      simp only [OptAuthFlatSpec, hau] at haSpec
      rcases haSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hrc, hrb, hrl, hmc, hmb, hml, rfl⟩
      iExists u104; iExists ((IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk) ∗ IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk)
      iSplitL []
      · iPureIntro; dsimp only [Arm1UcSpec]; simp only [huc, hau]
        exact ⟨h104, cEk, cDk, bEk, bDk, vek, vdk, by rw [hek_r 0 (by decide)]; exact hek0,
          by rw [hek_r 8 (by decide)]; exact hek8, by rw [hek_r 16 (by decide)]; exact hek16,
          by rw [hdk_r 0 (by decide)]; exact hdk0, by rw [hdk_r 8 (by decide)]; exact hdk8,
          by rw [hdk_r 16 (by decide)]; exact hdk16, hep, cRk, cMk, bRk, bMk, vrk, vmk,
          by rw [ha_r 0 (by decide)]; exact hrc, by rw [ha_r 8 (by decide)]; exact hrb, by rw [ha_r 16 (by decide)]; exact hrl,
          by rw [ha_r 24 (by decide)]; exact hmc, by rw [ha_r 32 (by decide)]; exact hmb, by rw [ha_r 40 (by decide)]; exact hml, rfl⟩
      · iFrame!

private theorem arm1_b148_call (v : V1State.Chunked.KeysSampled) (u : V1State.Unchunked.HeaderSent)
    (a : ProtoAuthenticator) (epb : PolynomialEncoder) (cap0 cEk cDk : Nat)
    (bEk bDk dstRk dstMk : BitVec 64)
    (vek : VecProps bEk u.ek cEk) (vdk : VecProps bDk u.dk cDk)
    (pb160 enc48 : List (BitVec 8)) (pa2 sa2 : Nat)
    (hpb : c.pb.innerState = some (.keysSampled v))
    (huc_c : v.uc = some u) (hdk2400 : u.dk.length = 0x960) (hek1152 : u.ek.length = 0x480)
    (hau : u.auth = some a) (hsnd : v.sendingHdr = some epb) (hc0 : cap0 < 2 ^ 63)
    (hpb160_len : pb160.length = 160) (h48 : enc48.length = 48)
    (hpb_enc : ∀ o n, o + n ≤ 48 → readSlice pb160 (112 + o) n = readSlice enc48 o n)
    (hpa2_ge : c.deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa2)
    (hsa2_ge : c.deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa2)
    (hpa2_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 - c.deps.encPhysNeed (pbToProtoPolyEncoder epb))
    (hsa2_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 - c.deps.encSlotsNeed (pbToProtoPolyEncoder epb)) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb160 ∗
      ptsToUninit (c.pbPtr + 0xa8#64) 0x38 ∗ m.Heap pa2 sa2 ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk ∗
      StatesFromPbReloc.ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) cap0 (enc48.take 44) ∗
      ptsToUninit c.a0 88 ∗ U0 c.a0 88 8 ∗ U0 c.a0 96 16 ∗ W0 c.a0 112 u.epoch ∗ U0 c.a0 120 80 ∗
      W0 c.a0 200 dstMk ∗ W0 c.a0 208 (BitVec.ofNat 64 u.dk.length) ∗ W0 c.a0 216 bEk ∗ W0 c.a0 224 bDk ∗
      U0 c.a0 232 8 ∗ W0 c.a0 240 (BitVec.ofNat 64 cEk) ∗ U0 c.a0 248 1256 ∗
      W0 c.a0 1504 (BitVec.ofNat 64 cap0) ∗ P0 c.a0 1512 enc48 ∗ U0 c.a0 1560 752 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      c.wp 148 [.i64 c.pbPtr, .i64 (BitVec.ofNat 64 cap0), .i64 dstRk,
        .i64 (BitVec.ofNat 64 cDk), .i64 (BitVec.ofNat 64 a.rootKey.length), .i64 c.sretPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 hpb160P hpbHi hheap hrkC hmkC hekB hdkB hcoreE hg0 h88u hg96 h112 hg120 h200 h208 h216 h224 h232u h240 hg248 ha1504 ha1512 hg1560 ha1]
  have hab0 : c.a0.toNat + 2312 ≤ 2 ^ 64 := Nat.le_trans (c.hab 0 2312 (by decide)).2 (by unfold Arm64.USER_VA_LIMIT; decide)
  v2_split_uo hg248, c.a0, 248, [656, 8, 24, 16, 8, 544] => [hg248a [h904u [h912u [h936u [h952u hg960]]]]]
  v2_split_uo hg1560, c.a0, 1560, [336, 400, 16] => [hg1560a [h1896_400 hg2296]]
  iMaterialize h912u as ⟨%u24, %hu24, h912⟩
  iCombine hsretU hpb0 hpbHi hrkC hmkC hekB hdkB hg0 hg96 h112 hg120 h200 h208 h216 h224 hg248a hg960 hg1560a hg2296 ha1 as hKeep
  wp_block; (conv => arg -1; pattern spqrStatesFromPb_ir_148.ops; rw [← List.take_append_drop 34 spqrStatesFromPb_ir_148.ops])
  iApply (wpOpsG_append _ _)
  iCombine hKeep h240 hheap hcoreE ha1504 h1896_400 as hK148
  iApply (wpOps_frame_opaque); iFrame [hK148]; iIntros %K148 %hK148
  (conv => arg -1; pattern (spqrStatesFromPb_ir_148.ops.take 34); dsimp only [spqrStatesFromPb_ir_148, List.take])
  v2_auto_steps
  rw [hK148]; clear hK148; iIntros [[[[[hKeep h240] hheap] hcoreE] ha1504] h1896_400]
  v2_forget hpb160P, (c.pbPtr + 8#64), hpb160_len => hpb160u
  v2_forget64 ha1504, (c.a0 + 1504#64) => u1504; v2_forget ha1512, (c.a0 + 1512#64), h48 => u1512
  rw [hpb_enc 1 16 (by decide), hpb_enc 16 8 (by decide), hpb_enc 24 16 (by decide), hpb_enc 40 8 (by decide)]
  have hpk56 := pack_enc56_copy_v2 (c.a0 + 904#64) (BitVec.ofNat 64 cap0) u24 enc48 hu24 h48
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpk56
  iDestruct (hpk56) with [h904u h912 h936u h952u] as [h904c h912e]
  have hr := v2_repack_optPolyEnc_direct m (c.a0 + 904#64) epb cap0 enc48 (add_ofNat_bound hab0 (by decide)) hc0 h48
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hr
  iDestruct (hr) with [h904c h912e hcoreE] as hproto904
  iCombine hKeep hpb160u u1504 u1512 h88u h232u as hKcall
  conv => arg -1; pattern (List.drop 34 spqrStatesFromPb_ir_148.ops); dsimp only [spqrStatesFromPb_ir_148, List.drop]
  obtain ⟨encRes, hencRes⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
  iDestruct (polyEncFromPbV2_fnSpecAt c.deps (c.a0 + 1896#64) (c.a0 + 904#64) (pbToProtoPolyEncoder epb) encRes pa2 sa2) with [#hctx] as #hcallEnc
  wp_call; dsimp only [polyEncFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  v2_splitL [h1896_400 hproto904 hheap]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hencRes, add_ofNat_bound hab0 (by decide), add_ofNat_bound hab0 (by decide), hpa2_ge, hsa2_ge⟩
    iFrame!
  iIntros ⟨%pa3, %sa3, %hpa3, hencOut, h904_56u, hheap⟩
  cases encRes with
  | error errP =>
    dsimp only [PolyEncoderFromPbOutOwn]; iDestruct hencOut as [%_hb400 [htag2 [herrB herrRest]]]; dsimp only [ptsToU64]
    wp_steps; v2_term spqrStatesFromPb_ir_148; wp_br_f
    iDestruct hKcall as [[[[[hKeep hpb160u] u1504] u1512] h88u] h232u]
    iDestruct hKeep as [[[[[[[[[[[[[[[[[[[hsretU hpb0] hpbHi] hrkC] hmkC] hekB] hdkB] hg0] hg96] h112] hg120] h200] h208] h216] h224] hg248a] hg960] hg1560a] hg2296] ha1]
    v2_merge_u [hpb0 hpb160u hpbHi], c.pbPtr, [8, 160, 0x38] => hpbAll
    v2_merge_uo [hg248a h904_56u hg960 u1504 u1512 hg1560a], c.a0, 248, [656, 56, 544, 8, 48, 336] => hg248_1648
    have herr_un := polyEncOut_err_to_uninit (c.a0 + 1896#64) errP
    dsimp only [ptsToU64] at herr_un; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, Nat.reduceSub] at herr_un ⊢
    iCombine herrB herrRest as herrBR; iCombine htag2 herrBR as herrAll
    iMod (herr_un) with [herrAll] as u1896_400
    v2_forget64 h112, (c.a0 + 112#64) => u112; v2_forget64 h208, (c.a0 + 208#64) => u208; v2_forget64 h240, (c.a0 + 240#64) => u240
    v2_merge_uo [hg96 u112 hg120], c.a0, 96, [16, 8, 80] => hg96_104
    v2_merge_uo [u240 hg248_1648 u1896_400 hg2296], c.a0, 240, [8, 1648, 400, 16] => hg240_all
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
        huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb,
        hdk2400, hek1152, DECAPSULATION_KEY_SIZE, ENCAPSULATION_KEY_SIZE, hau,
        encoderFromPbStateDecode, hsnd, spqrPolyApi, hencRes, StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm1_err_149 c dstRk dstMk a cEk cDk bEk bDk u.ek u.dk vek vdk pa3 sa3 herr_pb (by omega) (by omega)); v2_frame!
  | ok enc =>
    dsimp only [PolyEncoderFromPbOutOwn]
    iDestruct (StatesFromPbReloc.unpack_polyEncoderTag64 m.Block (c.a0 + 1896#64) enc) with [hencOut] as ⟨%core388, %pad4, %hcp, htagP, hcoreP, hpadP, hcoreH⟩
    rcases hcp with ⟨_, hcoreL, hpadL⟩
    have hsrc_m : (ptsTo ((c.a0 + 1896#64) + 8#64) .full core388 ∗ ptsTo ((c.a0 + 1896#64) + 0x18c#64) .full pad4) =
        ptsTo (c.a0 + 1904#64) .full (core388 ++ pad4) := by
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      exact merge_pts_off (base := c.a0) (o1 := 1904) (o2 := 2292) (n1 := 388) (n2 := 4) core388 pad4 hcoreL hpadL
    iCombine hcoreP hpadP as hsrc392; rw [hsrc_m]; dsimp only [ptsToU64]
    wp_steps; v2_term spqrStatesFromPb_ir_148
    wp_br_true (subPState64_ne_true_of_ne (by have h := polyEncTag64_ne_two enc; intro heq; simp [heq] at h))
    iDestruct hKcall as [[[[[hKeep hpb160u] u1504] u1512] h88u] h232u]
    iDestruct hKeep as [[[[[[[[[[[[[[[[[[[hsretU hpb0] hpbHi] hrkC] hmkC] hekB] hdkB] hg0] hg96] h112] hg120] h200] h208] h216] h224] hg248a] hg960] hg1560a] hg2296] ha1]
    v2_merge_u [hpb0 hpb160u hpbHi], c.pbPtr, [8, 160, 0x38] => hpbAll
    v2_merge_uo [hg248a h904_56u hg960 u1504 u1512 hg1560a], c.a0, 248, [656, 56, 544, 8, 48, 336] => hg248_1648
    v2_forget64 h240, (c.a0 + 240#64) => u240; v2_merge_uo [u240 hg248_1648], c.a0, 240, [8, 1648] => hg240_1656
    have hres_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
        .ok (.keysSampled { uc := { epoch := u.epoch, auth := Authenticator.fromPb a, ek := u.ek, dk := u.dk }, sending_hdr := enc }) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
        huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb,
        hdk2400, hek1152, DECAPSULATION_KEY_SIZE, ENCAPSULATION_KEY_SIZE, hau,
        encoderFromPbStateDecode, hsnd, spqrPolyApi, spqrAuthApi, hencRes, StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm1_ok_300 c dstRk dstMk u a cEk cDk bEk bDk vek vdk enc core388 pad4 pa3 sa3 hek1152 hcoreL hpadL hres_pb (by omega) (by omega))
    v2_frame!

private theorem arm1_b146_enc (v : V1State.Chunked.KeysSampled) (u : V1State.Unchunked.HeaderSent)
    (a : ProtoAuthenticator) (cEk cDk : Nat) (bEk bDk dstRk dstMk encCap : BitVec 64)
    (vek : VecProps bEk u.ek cEk) (vdk : VecProps bDk u.dk cDk)
    (pb160 enc48 : List (BitVec 8)) (pa2 sa2 : Nat)
    (hpb : c.pb.innerState = some (.keysSampled v))
    (huc_c : v.uc = some u) (hdk2400 : u.dk.length = 0x960) (hek1152 : u.ek.length = 0x480)
    (hau : u.auth = some a) (hrk63 : a.rootKey.length < 2 ^ 63)
    (hpb160_len : pb160.length = 160) (h48 : enc48.length = 48)
    (hpb_enc : ∀ o n, o + n ≤ 48 → readSlice pb160 (112 + o) n = readSlice enc48 o n)
    (hpa2_ge : optEncPhys c.deps v.sendingHdr ≤ pa2) (hsa2_ge : optEncSlots c.deps v.sendingHdr ≤ sa2)
    (hpa2_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 - optEncPhys c.deps v.sendingHdr)
    (hsa2_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 - optEncSlots c.deps v.sendingHdr) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb160 ∗
      ptsToUninit (c.pbPtr + 0xa8#64) 0x38 ∗ m.Heap pa2 sa2 ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk ∗ OptEncHeap m.Block v.sendingHdr encCap enc48 ∗
      ptsToUninit c.a0 88 ∗ U0 c.a0 88 8 ∗ U0 c.a0 96 16 ∗ W0 c.a0 112 u.epoch ∗ U0 c.a0 120 80 ∗
      W0 c.a0 200 dstMk ∗ W0 c.a0 208 (BitVec.ofNat 64 u.dk.length) ∗ W0 c.a0 216 bEk ∗ W0 c.a0 224 bDk ∗
      U0 c.a0 232 8 ∗ W0 c.a0 240 (BitVec.ofNat 64 cEk) ∗ U0 c.a0 248 1256 ∗
      W0 c.a0 1504 encCap ∗ P0 c.a0 1512 enc48 ∗ U0 c.a0 1560 752 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      c.wp 146 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 dstRk, .i64 (dstRk >>> 8),
        .i64 c.pbPtr, .i64 (BitVec.ofNat 64 cDk), .i64 c.sretPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 hpb160P hpbHi hheap hrkC hmkC hekB hdkB hencH hg0 h88u hg96 h112 hg120 h200 h208 h216 h224 h232u h240 hg248 ha1504 ha1512 hg1560 ha1]
  wp_steps; dsimp only [spqrStatesFromPb_ir_146]
  wp_br_false (addPState_eq_false_of_lt63 hrk63)
  wp_steps; dsimp only [spqrStatesFromPb_ir_147]; rw [bfi_lsr8_reassemble_v2 dstRk]
  cases hsnd : v.sendingHdr with
  | none =>
    dsimp only [OptEncHeap, hsnd]; iDestruct hencH as %hnone; rw [hnone]; wp_br_t
    v2_forget hpb160P, (c.pbPtr + 8#64), hpb160_len => hpb160u
    v2_forget64 h112, (c.a0 + 112#64) => u112; v2_forget64 h208, (c.a0 + 208#64) => u208
    v2_forget64 ha1504, (c.a0 + 1504#64) => u1504; v2_forget ha1512, (c.a0 + 1512#64), h48 => u1512
    v2_merge_u [hpb0 hpb160u hpbHi], c.pbPtr, [8, 160, 0x38] => hpbAll
    v2_merge_u [hg0 h88u hg96 u112 hg120], c.a0, [88, 8, 16, 8, 80] => hg0_200
    v2_merge_uo [hg248 u1504 u1512 hg1560], c.a0, 248, [1256, 8, 48, 752] => hg248_all
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
        huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb,
        hdk2400, hek1152, DECAPSULATION_KEY_SIZE, ENCAPSULATION_KEY_SIZE, hau,
        encoderFromPbStateDecode, hsnd, Bind.bind, Except.bind, Functor.map, Except.map]
    simp only [hsnd, optEncPhys, optEncSlots] at hpa2_sub hsa2_sub
    iApply (arm1_err_266 c dstRk dstMk a cEk cDk bEk bDk u.ek u.dk vek vdk _ pa2 sa2 herr_pb (by omega) (by omega)); v2_frame!
  | some epb =>
    dsimp only [OptEncHeap, hsnd]; iDestruct hencH as ⟨%cap0, %hcP, hcoreE⟩; rcases hcP with ⟨hc0, rfl⟩
    wp_br_false (addPState_eq_false_of_lt63 hc0)
    simp only [hsnd, optEncPhys, optEncSlots] at hpa2_ge hsa2_ge hpa2_sub hsa2_sub
    iApply (arm1_b148_call c v u a epb cap0 cEk cDk bEk bDk dstRk dstMk vek vdk pb160 enc48 pa2 sa2 hpb huc_c hdk2400 hek1152 hau hsnd hc0 hpb160_len h48 hpb_enc hpa2_ge hsa2_ge hpa2_sub hsa2_sub)
    v2_frame!

private theorem arm1_b415_free (v : V1State.Chunked.KeysSampled) (u : V1State.Unchunked.HeaderSent)
    (a : ProtoAuthenticator) (cEk cDk cRk cMk : Nat) (bEk bDk bRk bMk dstRk dstMk encCap : BitVec 64)
    (vek : VecProps bEk u.ek cEk) (vdk : VecProps bDk u.dk cDk)
    (vrk : VecProps bRk a.rootKey cRk) (vmk : VecProps bMk a.macKey cMk)
    (pb160 enc48 : List (BitVec 8)) (pa2 sa2 : Nat)
    (hpb : c.pb.innerState = some (.keysSampled v))
    (huc_c : v.uc = some u) (hdk2400 : u.dk.length = 0x960) (hek1152 : u.ek.length = 0x480)
    (hau : u.auth = some a) (hpb160_len : pb160.length = 160) (h48 : enc48.length = 48)
    (hpb_enc : ∀ o n, o + n ≤ 48 → readSlice pb160 (112 + o) n = readSlice enc48 o n)
    (hpa2_ge : optEncPhys c.deps v.sendingHdr ≤ pa2) (hsa2_ge : optEncSlots c.deps v.sendingHdr ≤ sa2)
    (hpa2_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 - optEncPhys c.deps v.sendingHdr)
    (hsa2_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 - optEncSlots c.deps v.sendingHdr) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb160 ∗
      ptsToUninit (c.pbPtr + 0xa8#64) 0x38 ∗ m.Heap pa2 sa2 ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗
      IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk ∗ OptEncHeap m.Block v.sendingHdr encCap enc48 ∗
      ptsToUninit c.a0 88 ∗ U0 c.a0 88 8 ∗ U0 c.a0 96 16 ∗ W0 c.a0 112 u.epoch ∗ U0 c.a0 120 80 ∗
      W0 c.a0 200 dstMk ∗ W0 c.a0 208 (BitVec.ofNat 64 u.dk.length) ∗ W0 c.a0 216 bEk ∗ W0 c.a0 224 bDk ∗
      U0 c.a0 232 8 ∗ W0 c.a0 240 (BitVec.ofNat 64 cEk) ∗ U0 c.a0 248 1256 ∗
      W0 c.a0 1504 encCap ∗ P0 c.a0 1512 enc48 ∗ U0 c.a0 1560 752 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      c.wp 415 [.i64 (BitVec.ofNat 64 cRk), .i64 dstRk, .i64 (BitVec.ofNat 64 cMk), .i64 bRk,
        .i64 bMk, .i64 (BitVec.ofNat 64 a.rootKey.length), .i64 c.pbPtr,
        .i64 (BitVec.ofNat 64 cDk), .i64 c.sretPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 hpb160P hpbHi hheap hrkC hmkC hrkB hmkB hekB hdkB hencH hg0 h88u hg96 h112 hg120 h200 h208 h216 h224 h232u h240 hg248 ha1504 ha1512 hg1560 ha1]
  have hrk63 : a.rootKey.length < 2 ^ 63 := by have := vrk.hle; have := vrk.hc63; omega
  iCombine hsretU hpb0 hpb160P hpbHi hrkC hmkC hekB hdkB hencH hg0 h88u hg96 h112 hg120 h200 h208 h216 h224 h232u h240 hg248 ha1504 ha1512 hg1560 ha1 as hK
  v2_hide hK => K, hKeq
  have h417 : (ctx ∗ K ∗ m.Heap pa2 sa2 ∗ IteBuf m bMk a.macKey cMk) ⊢
      c.wp 417 [.i64 dstRk, .i64 (BitVec.ofNat 64 cMk), .i64 bMk,
        .i64 (BitVec.ofNat 64 a.rootKey.length), .i64 c.pbPtr, .i64 (BitVec.ofNat 64 cDk), .i64 c.sretPtr] := by
    iStart as [#hctx hK hheap hmkB]; iMod (iteBuf_to_uninit m bMk a.macKey cMk vmk) with [hmkB] as hmkD
    wp_steps; dsimp only [spqrStatesFromPb_ir_417]
    by_cases hc : cMk = 0
    · iDestruct (ite_emp_eq_zero hc) with [hmkD] as _; rw [hc]; wp_br_f
      wp_steps; dsimp only [spqrStatesFromPb_ir_418]; wp_jump
      rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[[[[[[[[[hsretU hpb0] hpb160P] hpbHi] hrkC] hmkC] hekB] hdkB] hencH] hg0] h88u] hg96] h112] hg120] h200] h208] h216] h224] h232u] h240] hg248] ha1504] ha1512] hg1560] ha1]
      iApply (arm1_b146_enc c v u a cEk cDk bEk bDk dstRk dstMk encCap vek vdk pb160 enc48 pa2 sa2 hpb huc_c hdk2400 hek1152 hau hrk63 hpb160_len h48 hpb_enc hpa2_ge hsa2_ge hpa2_sub hsa2_sub); v2_frame!
    · iDestruct (ite_emp_ne_zero hc) with [hmkD] as [hu hblk]
      wp_br_true (ofNat64_bne_zero_true vmk.hc63 hc)
      wp_steps; v2_dealloc hctx, c.deps, bMk, cMk, pa2, sa2, hu, hblk, hheap, vmk.hne
      wp_steps; dsimp only [spqrStatesFromPb_ir_145]; wp_jump
      rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[[[[[[[[[hsretU hpb0] hpb160P] hpbHi] hrkC] hmkC] hekB] hdkB] hencH] hg0] h88u] hg96] h112] hg120] h200] h208] h216] h224] h232u] h240] hg248] ha1504] ha1512] hg1560] ha1]
      iApply (arm1_b146_enc c v u a cEk cDk bEk bDk dstRk dstMk encCap vek vdk pb160 enc48 pa2 sa2 hpb huc_c hdk2400 hek1152 hau hrk63 hpb160_len h48 hpb_enc hpa2_ge hsa2_ge hpa2_sub hsa2_sub); v2_frame!
  wp_steps; dsimp only [spqrStatesFromPb_ir_415]
  v2_opt_dealloc_ite hctx, c.deps, m, bRk, a.rootKey, cRk, vrk, pa2, sa2, hrkB, hheap, spqrStatesFromPb_ir_416 =>
    (iApply (h417); iFrame [hK]; v2_frame!)

private theorem arm1_b381_clone_mk (v : V1State.Chunked.KeysSampled) (u : V1State.Unchunked.HeaderSent)
    (a : ProtoAuthenticator) (cEk cDk cRk cMk : Nat) (bEk bDk bRk bMk dstRk encCap : BitVec 64)
    (vek : VecProps bEk u.ek cEk) (vdk : VecProps bDk u.dk cDk)
    (vrk : VecProps bRk a.rootKey cRk) (vmk : VecProps bMk a.macKey cMk)
    (pb160 enc48 : List (BitVec 8)) (pa1 sa1 : Nat)
    (hpb : c.pb.innerState = some (.keysSampled v))
    (hmax : V1StateAuthMaxOk c.pb ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail)
    (huc_c : v.uc = some u) (hdk2400 : u.dk.length = 0x960) (hek1152 : u.ek.length = 0x480)
    (hau : u.auth = some a) (hpb160_len : pb160.length = 160) (h48 : enc48.length = 48)
    (hpb_enc : ∀ o n, o + n ≤ 48 → readSlice pb160 (112 + o) n = readSlice enc48 o n)
    (hpa1_ge : optAllocPhysCost a.macKey.length + optEncPhys c.deps v.sendingHdr ≤ pa1)
    (hsa1_ge : optAllocSlotsCost a.macKey.length + optEncSlots c.deps v.sendingHdr ≤ sa1)
    (hpa1_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 - (optAllocPhysCost a.macKey.length + optEncPhys c.deps v.sendingHdr))
    (hsa1_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 - (optAllocSlotsCost a.macKey.length + optEncSlots c.deps v.sendingHdr)) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb160 ∗
      ptsToUninit (c.pbPtr + 0xa8#64) 0x38 ∗ m.Heap pa1 sa1 ∗
      ClonedVecBuf m dstRk a.rootKey ∗ IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗
      IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk ∗ OptEncHeap m.Block v.sendingHdr encCap enc48 ∗
      ptsToUninit c.a0 88 ∗ U0 c.a0 88 8 ∗ U0 c.a0 96 16 ∗ W0 c.a0 112 u.epoch ∗ U0 c.a0 120 80 ∗
      U0 c.a0 200 8 ∗ W0 c.a0 208 (BitVec.ofNat 64 u.dk.length) ∗ W0 c.a0 216 bEk ∗ W0 c.a0 224 bDk ∗
      U0 c.a0 232 8 ∗ W0 c.a0 240 (BitVec.ofNat 64 cEk) ∗ U0 c.a0 248 1256 ∗
      W0 c.a0 1504 encCap ∗ P0 c.a0 1512 enc48 ∗ U0 c.a0 1560 752 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      c.wp 381 [.i64 (BitVec.ofNat 64 cRk), .i64 bMk, .i64 dstRk, .i64 (BitVec.ofNat 64 cMk),
        .i64 bRk, .i64 (BitVec.ofNat 64 a.rootKey.length), .i64 c.pbPtr,
        .i64 (BitVec.ofNat 64 cDk), .i64 c.sretPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 hpb160P hpbHi hheap hrkC hrkB hmkB hekB hdkB hencH hg0 h88u hg96 h112 hg120 h200u h208 h216 h224 h232u h240 hg248 ha1504 ha1512 hg1560 ha1]
  have hpn_eq : statesFromPbPhysNeed c.deps c.pb = optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length + optEncPhys c.deps v.sendingHdr := by
    simp [statesFromPbPhysNeed, hpb, huc_c, hau, optInlineAuthPhys, inlineAuthPhysCost]
  have hmk_leMax : a.macKey.length ≠ 0 → a.macKey.length ≤ MAX_MALLOC_REQ := fun hnz =>
    req_le_max_of_phys_avail (by simp only [hnz, optAllocPhysCost, ↓reduceIte] at hpn_eq; omega)
      (hmax.imp (fun h => (by simpa [V1StateAuthMaxOk, hpb, huc_c, hau, OptAuthMaxOk] using h : _ ∧ _).2) id)
  iCombine hsretU hpb0 hpb160P hpbHi hrkC hrkB hekB hdkB hencH hg0 h88u hg96 h112 hg120 h208 h216 h224 h232u h240 hg248 ha1504 ha1512 hg1560 as hK
  v2_hide hK => K, hKeq
  wp_steps; rw [alloca1_sub8_eq]; wp_steps; dsimp only [spqrStatesFromPb_ir_381]
  by_cases hmk0 : a.macKey.length = 0
  · wp_br_true (ofNat64_beq_zero_true hmk0); wp_steps; dsimp only [spqrStatesFromPb_ir_414]; wp_jump
    simp only [hmk0, optAllocPhysCost, optAllocSlotsCost, ↓reduceIte, Nat.zero_add] at hpa1_ge hsa1_ge hpa1_sub hsa1_sub
    rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
    rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[[[[[[[hsretU hpb0] hpb160P] hpbHi] hrkC] hrkB] hekB] hdkB] hencH] hg0] h88u] hg96] h112] hg120] h208] h216] h224] h232u] h240] hg248] ha1504] ha1512] hg1560]
    iDestruct (clonedVecBuf_empty m a.macKey hmk0) as hmkC
    iApply (arm1_b415_free c v u a cEk cDk cRk cMk bEk bDk bRk bMk dstRk 1#64 encCap vek vdk vrk vmk pb160 enc48 pa1 sa1 hpb huc_c hdk2400 hek1152 hau hpb160_len h48 hpb_enc hpa1_ge hsa1_ge hpa1_sub hsa1_sub)
    v2_frame!
  · have hmk63 : a.macKey.length < 2 ^ 63 := by have := vmk.hle; have := vmk.hc63; omega
    have hmkNe : cMk ≠ 0 := by have := vmk.hle; omega
    wp_br_false (ofNat64_beq_zero_false hmk63 hmk0)
    simp only [hmk0, optAllocPhysCost, optAllocSlotsCost, ↓reduceIte] at hpa1_ge hsa1_ge hpa1_sub hsa1_sub
    have hreq : (BitVec.ofNat 64 a.macKey.length).toNat = a.macKey.length := by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    wp_steps; v2_shim hctx, c.deps; wp_steps
    v2_alloc hctx, c.deps, pa1, sa1, hheap,
      ⟨by rw [hreq]; omega, by rw [hreq]; exact hmk_leMax hmk0, by decide,
       by rw [hreq, show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]; omega, by rw [hreq]; omega, by rw [hreq]; omega⟩
    iIntros %dstMk [%hretP [hdstU [hdstBlk hheap]]]; rw [hreq] at hretP ⊢
    wp_steps; dsimp only [spqrStatesFromPb_ir_382]
    have hfl : (dstMk == 0#64) = false := by simp [hretP.1]
    wp_br_false hfl
    iDestruct (iteBuf_open_ne m bMk a.macKey cMk hmkNe) with [hmkB] as [hmkSrc [hmkTail hmkSrcBlk]]
    wp_steps; v2_memcpy hctx, c.deps, a.macKey, hdstU, hmkSrc, (by rw [hreq]), (by rw [hreq]; exact hretP.2.2.2), (by have := vmk.hle; have := vmk.hbnd; omega)
    iIntros %_mc [hdstBs [hmkSrc %_hmc]]; wp_steps; dsimp only [spqrStatesFromPb_ir_383]; wp_jump
    rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[[[[[[[hsretU hpb0] hpb160P] hpbHi] hrkC] hrkB] hekB] hdkB] hencH] hg0] h88u] hg96] h112] hg120] h208] h216] h224] h232u] h240] hg248] ha1504] ha1512] hg1560]
    iDestruct (clonedVecBuf_nonempty m dstMk a.macKey hmk0 hretP.1 hretP.2.2.2 hmk63) with [hdstBs hdstBlk] as hmkC
    iDestruct (iteBuf_close_ne m bMk a.macKey cMk hmkNe) with [hmkSrc hmkTail hmkSrcBlk] as hmkB
    iApply (arm1_b415_free c v u a cEk cDk cRk cMk bEk bDk bRk bMk dstRk dstMk encCap vek vdk vrk vmk pb160 enc48 (pa1 - mallocPhysCost a.macKey.length) (sa1 - mallocSlotsCost a.macKey.length) hpb huc_c hdk2400 hek1152 hau hpb160_len h48 hpb_enc (by omega) (by omega) (by omega) (by omega))
    v2_frame!

private theorem arm1_b53_clone (v : V1State.Chunked.KeysSampled) (u : V1State.Unchunked.HeaderSent)
    (a : ProtoAuthenticator) (cEk cDk cRk cMk : Nat) (bEk bDk bRk bMk encCap : BitVec 64)
    (vek : VecProps bEk u.ek cEk) (vdk : VecProps bDk u.dk cDk)
    (vrk : VecProps bRk a.rootKey cRk) (vmk : VecProps bMk a.macKey cMk)
    (u104 pb160 enc48 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.keysSampled v))
    (hmax : V1StateAuthMaxOk c.pb ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail) (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (huc_c : v.uc = some u) (hdk2400 : u.dk.length = 0x960) (hek1152 : u.ek.length = 0x480)
    (hau : u.auth = some a) (hu104_len : u104.length = 104)
    (hpb160_len : pb160.length = 160) (h48 : enc48.length = 48)
    (hw64 : word64OfBytesLE (readSlice u104 64 8) 0 = BitVec.ofNat 64 a.rootKey.length)
    (hw88 : word64OfBytesLE (readSlice u104 88 8) 0 = BitVec.ofNat 64 a.macKey.length)
    (hw96 : word64OfBytesLE (readSlice u104 96 8) 0 = u.epoch)
    (hpb_enc : ∀ o n, o + n ≤ 48 → readSlice pb160 (112 + o) n = readSlice enc48 o n) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb160 ∗
      ptsToUninit (c.pbPtr + 0xa8#64) 0x38 ∗ m.Heap c.physAvail c.slotsAvail ∗
      IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗
      IteBuf m bEk u.ek cEk ∗ IteBuf m bDk u.dk cDk ∗ OptEncHeap m.Block v.sendingHdr encCap enc48 ∗
      ptsToUninit c.a0 88 ∗ U0 c.a0 88 8 ∗ U0 c.a0 96 16 ∗ U0 c.a0 112 8 ∗ U0 c.a0 120 80 ∗
      U0 c.a0 200 8 ∗ W0 c.a0 208 (BitVec.ofNat 64 u.dk.length) ∗ U0 c.a0 216 8 ∗ W0 c.a0 224 bDk ∗
      U0 c.a0 232 8 ∗ W0 c.a0 240 (BitVec.ofNat 64 cEk) ∗ U0 c.a0 248 1152 ∗ P0 c.a0 1400 u104 ∗
      W0 c.a0 1504 encCap ∗ P0 c.a0 1512 enc48 ∗ U0 c.a0 1560 752 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 53 [.i64 bEk, .i64 bRk, .i64 (BitVec.ofNat 64 cRk), .i64 bMk, .i64 (BitVec.ofNat 64 cMk),
        .i64 c.pbPtr, .i64 (BitVec.ofNat 64 cDk), .i64 c.sretPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 hpb160P hpbHi hheap hrkB hmkB hekB hdkB hencH hg0 h88u hg96 h112u hg120 h200u h208u h216u h224u h232u h240u hg248 ha1400_u ha1504 ha1512 hg1560 ha1]
  iCombine hsretU hpb0 hpb160P hpbHi hheap hrkB hmkB hekB hdkB hencH hg0 h88u hg96 hg120 h200u h208u h224u h232u h240u hg248 ha1504 ha1512 hg1560 as hK53
  v2_block spqrStatesFromPb_ir_53
  iApply (wpOps_frame_opaque); iFrame [hK53]; iIntros %K53 %hK53
  v2_auto_steps
  rw [hK53]; clear hK53; iIntros hK53; v2_term spqrStatesFromPb_ir_53
  iDestruct hK53 as [[[[[[[[[[[[[[[[[[[[[[hsretU hpb0] hpb160P] hpbHi] hheap] hrkB] hmkB] hekB] hdkB] hencH] hg0] h88u] hg96] hg120] h200u] h208u] h224u] h232u] h240u] hg248] ha1504] ha1512] hg1560]
  rw [hw64, hw88, hw96]
  v2_forget ha1400_u, (c.a0 + 1400#64), hu104_len => u1400
  v2_merge_uo [hg248 u1400], c.a0, 248, [1152, 104] => hg248_all
  have hpn_eq : statesFromPbPhysNeed c.deps c.pb = optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length + optEncPhys c.deps v.sendingHdr := by
    simp [statesFromPbPhysNeed, hpb, huc_c, hau, optInlineAuthPhys, inlineAuthPhysCost]
  have hsn_eq : statesFromPbSlotsNeed c.deps c.pb = optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length + optEncSlots c.deps v.sendingHdr := by
    simp [statesFromPbSlotsNeed, hpb, huc_c, hau, optInlineAuthSlots, inlineAuthSlotsCost]
  iCombine hsretU hpb0 hpb160P hpbHi hmkB hekB hdkB hencH hg0 h88u hg96 h112u hg120 h200u h208u h216u h224u h232u h240u hg248_all ha1504 ha1512 hg1560 ha1 as hK
  v2_hide hK => K, hKeq
  by_cases hrk0 : a.rootKey.length = 0
  · wp_br_true (ofNat64_beq_zero_true hrk0); wp_steps; dsimp only [spqrStatesFromPb_ir_380]; wp_jump
    simp only [hrk0, optAllocPhysCost, optAllocSlotsCost, ↓reduceIte, Nat.zero_add] at hpn_eq hsn_eq
    rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
    rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[[[[[[[[hsretU hpb0] hpb160P] hpbHi] hmkB] hekB] hdkB] hencH] hg0] h88u] hg96] h112u] hg120] h200u] h208u] h216u] h224u] h232u] h240u] hg248_all] ha1504] ha1512] hg1560] ha1]
    iDestruct (clonedVecBuf_empty m a.rootKey hrk0) as hrkC
    iApply (arm1_b381_clone_mk c v u a cEk cDk cRk cMk bEk bDk bRk bMk 1#64 encCap vek vdk vrk vmk pb160 enc48 c.physAvail c.slotsAvail hpb hmax hpa_ge huc_c hdk2400 hek1152 hau hpb160_len h48 hpb_enc
      (by dsimp only [optAllocPhysCost] at *; omega) (by dsimp only [optAllocSlotsCost] at *; omega)
      (by dsimp only [optAllocPhysCost] at *; omega) (by dsimp only [optAllocSlotsCost] at *; omega))
    v2_frame!
  · have hrk63 : a.rootKey.length < 2 ^ 63 := by have := vrk.hle; have := vrk.hc63; omega
    have hrkNe : cRk ≠ 0 := by have := vrk.hle; omega
    wp_br_false (ofNat64_beq_zero_false hrk63 hrk0)
    simp only [hrk0, optAllocPhysCost, optAllocSlotsCost, ↓reduceIte] at hpn_eq hsn_eq
    have hrk_leMax : a.rootKey.length ≤ MAX_MALLOC_REQ :=
      req_le_max_of_phys_avail (by omega : mallocPhysCost a.rootKey.length ≤ c.physAvail)
        (hmax.imp (fun h => (by simpa [V1StateAuthMaxOk, hpb, huc_c, hau, OptAuthMaxOk] using h : _ ∧ _).1) id)
    have hreq : (BitVec.ofNat 64 a.rootKey.length).toNat = a.rootKey.length := by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    wp_steps; v2_shim hctx, c.deps; wp_steps
    v2_alloc hctx, c.deps, c.physAvail, c.slotsAvail, hheap,
      ⟨by rw [hreq]; omega, by rw [hreq]; omega, by decide,
       by rw [hreq, show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]; omega, by rw [hreq]; omega, by rw [hreq]; omega⟩
    iIntros %dstRk [%hretP [hdstU [hdstBlk hheap]]]; rw [hreq] at hretP ⊢
    wp_steps; dsimp only [spqrStatesFromPb_ir_54]
    have hfl : (dstRk == 0#64) = false := by simp [hretP.1]
    wp_br_false hfl
    iDestruct (iteBuf_open_ne m bRk a.rootKey cRk hrkNe) with [hrkB] as [hrkSrc [hrkTail hrkSrcBlk]]
    wp_steps; v2_memcpy hctx, c.deps, a.rootKey, hdstU, hrkSrc, (by rw [hreq]), (by rw [hreq]; exact hretP.2.2.2), (by have := vrk.hle; have := vrk.hbnd; omega)
    iIntros %_mc [hdstBs [hrkSrc %_hmc]]; wp_steps; dsimp only [spqrStatesFromPb_ir_55]; wp_jump
    rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[[[[[[[[hsretU hpb0] hpb160P] hpbHi] hmkB] hekB] hdkB] hencH] hg0] h88u] hg96] h112u] hg120] h200u] h208u] h216u] h224u] h232u] h240u] hg248_all] ha1504] ha1512] hg1560] ha1]
    iDestruct (clonedVecBuf_nonempty m dstRk a.rootKey hrk0 hretP.1 hretP.2.2.2 hrk63) with [hdstBs hdstBlk] as hrkC
    iDestruct (iteBuf_close_ne m bRk a.rootKey cRk hrkNe) with [hrkSrc hrkTail hrkSrcBlk] as hrkB
    iApply (arm1_b381_clone_mk c v u a cEk cDk cRk cMk bEk bDk bRk bMk dstRk encCap vek vdk vrk vmk pb160 enc48 (c.physAvail - mallocPhysCost a.rootKey.length) (c.slotsAvail - mallocSlotsCost a.rootKey.length) hpb hmax hpa_ge huc_c hdk2400 hek1152 hau hpb160_len h48 hpb_enc
      (by dsimp only [optAllocPhysCost] at *; omega) (by dsimp only [optAllocSlotsCost] at *; omega)
      (by dsimp only [optAllocPhysCost] at *; omega) (by dsimp only [optAllocSlotsCost] at *; omega))
    v2_frame!

end Arm1

/-- Top-level V2 theorem for Arm 1 (`KeysSampled`, entry block `B49`). -/
theorem wp_arm1_keysSampled {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail : Nat) (v : V1State.Chunked.KeysSampled)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.keysSampled v))
    (hmax : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hsa_ge : statesFromPbSlotsNeed deps pb ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 8 ∗ ChunkedKeysSampledPBOwn m.Block (pbPtr + 8#64) .full v ∗
      ptsToUninit (pbPtr + 0xa8#64) 0x38 ∗
      m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 49 [.i64 pbPtr, .i64 sretPtr] := by
  let c : @StatesV2Ctx F onExit pl ctx m := ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  iStart as [#hctx hsretU hpb0 hchunk hpbHi hheap ha0 ha1]
  dsimp only [ChunkedKeysSampledPBOwn]; iDestruct hchunk as [%_hchunkB [hucOwn hencOwn]]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iDestruct (unpack_optPolyEncPB m.Block (pbPtr + 0x70#64) v.sendingHdr) with [hencOwn] as ⟨%encCap, %enc48, %hencP, hencCapP, henc48P, hencH⟩
  have h48 : enc48.length = 48 := hencP.2; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iDestruct (arm1_flatten_uc c v) with [hucOwn] as ⟨%u104, %ucHeap, %hu104P, hu104P_pts, hucH⟩
  rcases hu104P with ⟨hu104_len, hucSpec⟩
  set pb160 := u104 ++ leBytes64 encCap ++ enc48
  have hpb160_len : pb160.length = 160 := by simp [pb160, hu104_len, h48]
  have hpb160_m : (ptsTo (pbPtr + 8#64) .full u104 ∗ ptsTo (pbPtr + 0x70#64) .full (leBytes64 encCap) ∗ ptsTo (pbPtr + 0x78#64) .full enc48) =
      ptsTo (pbPtr + 8#64) .full pb160 := by
    rw [merge_pts_off (base := pbPtr) (o1 := 0x70) (o2 := 0x78) (n1 := 8) (n2 := 48) (leBytes64 encCap) enc48 (leBytes64_length _) h48,
      merge_pts_off (base := pbPtr) (o1 := 8) (o2 := 0x70) (n1 := 104) (n2 := 56) u104 _ hu104_len (by simp [h48])]
    simp only [pb160, List.append_assoc]
  dsimp only [ptsToU64]; iCombine hu104P_pts hencCapP henc48P as hpb160P; simp only [sepConj_assoc]; rw [hpb160_m]
  v2_split_u ha0, (allocaBase 0), [1400, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 752] => [hg0 [hq0 [hq1 [hq2 [hq3 [hq4 [hq5 [hq6 [hq7 [hq8 [hq9 hg1560]]]]]]]]]]]
  iCombine hsretU hpb0 hpbHi hheap hucH hencH hg0 hg1560 ha1 as hK49
  v2_block spqrStatesFromPb_ir_49
  iApply (wpOps_frame_opaque); iFrame [hK49]; iIntros %K49 %hK49
  v2_auto_steps
  rw [hK49]; clear hK49; iIntros hK49
  iDestruct hK49 as [[[[[[[[hsretU hpb0] hpbHi] hheap] hucH] hencH] hg0] hg1560] ha1]
  iCombine hq8 hq9 as ha_t8; iCombine hq7 ha_t8 as ha_t7; iCombine hq6 ha_t7 as ha_t6; iCombine hq5 ha_t6 as ha_t5
  iCombine hq4 ha_t5 as ha_t4; iCombine hq3 ha_t4 as ha_t3; iCombine hq2 ha_t3 as ha_t2; iCombine hq1 ha_t2 as ha_t1
  iCombine hq0 ha_t1 as ha1400_raw
  have hm160 := merge_10x16_v2 (allocaBase 0 + 1400#64) pb160 hpb160_len
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm160
  iDestruct (hm160) with [ha1400_raw] as ha1400P
  have hsp1400 : ptsTo (allocaBase 0 + 1400#64) .full pb160 =
      (ptsTo (allocaBase 0 + 1400#64) .full u104 ∗ ptsTo (allocaBase 0 + 1504#64) .full (leBytes64 encCap) ∗ ptsTo (allocaBase 0 + 1512#64) .full enc48) := by
    dsimp only [pb160]; simp only [List.append_assoc]
    rw [ptsTo_append (by simp [hu104_len, h48]), ptsTo_append (by simp [h48]), hu104_len, leBytes64_length]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [hsp1400]; iDestruct ha1400P as [ha1400_u [ha1504 ha1512]]
  have hw0_eq : word64OfBytesLE (readSlice (leBytes128 (word128OfBytesLE (readSlice pb160 0 16) 0)) 0 8) 0 =
      word64OfBytesLE (readSlice u104 0 8) 0 := by
    have hl : (readSlice pb160 0 16).length = 16 := readSlice_length (by omega)
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega),
      show readSlice (readSlice pb160 0 16) 0 8 = readSlice pb160 0 8 by unfold readSlice; simp [List.take_take]]
    dsimp only [pb160]; simp only [List.append_assoc]; rw [readSlice_append_left (by omega)]
  v2_term spqrStatesFromPb_ir_49; rw [hw0_eq]
  cases huc_c : v.uc with
  | none =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨hw0, rfl⟩; rw [hw0]; wp_br_t
    wp_steps; dsimp only [spqrStatesFromPb_ir_158]; wp_jump
    v2_forget hpb160P, (pbPtr + 8#64), hpb160_len => hpb160u; v2_forget ha1400_u, (allocaBase 0 + 1400#64), hu104_len => u1400
    v2_merge_u [hpb0 hpb160u hpbHi], pbPtr, [8, 160, 0x38] => hpbAll
    v2_merge_u [hg0 u1400], (allocaBase 0), [1400, 104] => hg0_1504
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb, huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm1_err_169 c v.sendingHdr encCap _ 0#64 enc48 physAvail slotsAvail h48 herr_pb (Nat.sub_le _ _) (Nat.sub_le _ _) rfl); v2_frame!
  | some u =>
    simp only [huc_c] at hucSpec
    rcases hucSpec with ⟨cEk, cDk, bEk, bDk, vek, vdk, hw0, hw8, hw16, hw24, hw32, hw40, hw96, hauSpec⟩
    rw [hw0]; wp_br_false (addPState_eq_false_of_lt63 vek.hc63)
    v2_split_u hg0, (allocaBase 0), [88, 8, 16, 8, 80, 8, 8, 8, 8, 8, 8, 1152] => [hg0 [h88u [hg96 [h112u [hg120 [h200u [h208u [h216u [h224u [h232u [h240u hg248]]]]]]]]]]]
    iCombine hsretU hpb0 hpb160P hpbHi hheap hucH hencH hg0 h88u hg96 h112u hg120 h200u h216u h232u hg248 ha1504 ha1512 hg1560 ha1 as hK50
    v2_block spqrStatesFromPb_ir_50
    iApply (wpOps_frame_opaque); iFrame [hK50]; iIntros %K50 %hK50
    v2_auto_steps
    rw [hK50]; clear hK50; iIntros hK50; v2_term spqrStatesFromPb_ir_50
    iDestruct hK50 as [[[[[[[[[[[[[[[[[[[hsretU hpb0] hpb160P] hpbHi] hheap] hucH] hencH] hg0] h88u] hg96] h112u] hg120] h200u] h216u] h232u] hg248] ha1504] ha1512] hg1560] ha1]
    rw [hw8, hw24, hw32, hw40]
    have hTo136 : ∀ (herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode)),
        (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 8 ∗ ptsTo (pbPtr + 8#64) .full pb160 ∗
          ptsToUninit (pbPtr + 0xa8#64) 0x38 ∗ m.Heap physAvail slotsAvail ∗ ucHeap ∗ OptEncHeap m.Block v.sendingHdr encCap enc48 ∗
          ptsToUninit (allocaBase 0) 88 ∗ U0 (allocaBase 0) 88 8 ∗ U0 (allocaBase 0) 96 16 ∗
          U0 (allocaBase 0) 112 8 ∗ U0 (allocaBase 0) 120 80 ∗ U0 (allocaBase 0) 200 8 ∗
          W0 (allocaBase 0) 208 (BitVec.ofNat 64 u.dk.length) ∗ U0 (allocaBase 0) 216 8 ∗
          W0 (allocaBase 0) 224 bDk ∗ U0 (allocaBase 0) 232 8 ∗ W0 (allocaBase 0) 240 (BitVec.ofNat 64 cEk) ∗
          U0 (allocaBase 0) 248 1152 ∗ P0 (allocaBase 0) 1400 u104 ∗ W0 (allocaBase 0) 1504 encCap ∗
          P0 (allocaBase 0) 1512 enc48 ∗ U0 (allocaBase 0) 1560 752 ∗ ptsToUninit (allocaBase 1) 8) ⊢
        c.wp 136 [.i64 (word64OfBytesLE (readSlice u104 48 8) 0), .i64 (BitVec.ofNat 64 cEk),
          .i64 (BitVec.ofNat 64 cDk), .i64 bEk, .i64 (word64OfBytesLE (readSlice u104 72 8) 0),
          .i64 (word64OfBytesLE (readSlice u104 56 8) 0), .i64 bDk,
          .i64 (word64OfBytesLE (readSlice u104 80 8) 0), .i64 sretPtr, .i64 pbPtr] := by
      intro herr_pb; v2_unfold; iStart as [#hctx hsretU hpb0 hpb160P hpbHi hheap hucH hencH hg0 h88u hg96 h112u hg120 h200u h208 h216u h224 h232u h240 hg248 ha1400 ha1504 ha1512 hg1560 ha1]
      v2_forget hpb160P, (pbPtr + 8#64), hpb160_len => hpb160u; v2_forget64 h208, (allocaBase 0 + 208#64) => u208
      v2_forget64 h240, (allocaBase 0 + 240#64) => u240; v2_forget ha1400, (allocaBase 0 + 1400#64), hu104_len => u1400
      v2_merge_u [hpb0 hpb160u hpbHi], pbPtr, [8, 160, 0x38] => hpbAll
      v2_merge_u [hg0 h88u hg96 h112u hg120 h200u u208 h216u], (allocaBase 0), [88, 8, 16, 8, 80, 8, 8, 8] => hg0_224
      v2_merge_uo [h232u u240 hg248 u1400], (allocaBase 0), 232, [8, 8, 1152, 104] => hg232_all
      cases hau : u.auth with
      | none =>
        simp only [hau] at hauSpec; rcases hauSpec with ⟨hw48, rfl⟩
        iApply (arm1_err_136 c v.sendingHdr encCap enc48 cEk cDk bEk bDk u.ek u.dk vek vdk none _ _ _ _ emp ⟨hw48, rfl⟩ h48 herr_pb); v2_frame!
      | some a =>
        simp only [hau] at hauSpec; rcases hauSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw48, hw56, _, hw72, hw80, _, rfl⟩
        iDestruct hucH as [hauthH [hekB hdkB]]
        iApply (arm1_err_136 c v.sendingHdr encCap enc48 cEk cDk bEk bDk u.ek u.dk vek vdk (some a) _ _ _ _ (IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk) ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw48, hw56, hw72, hw80, rfl⟩ h48 herr_pb); v2_frame!
    by_cases hdk2400 : u.dk.length = 0x960
    · have hfl_dk : ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 u.dk.length) 0x960#64) = false := by rw [hdk2400]; decide
      wp_br_false hfl_dk
      v2_block spqrStatesFromPb_ir_51; v2_auto_steps; v2_term spqrStatesFromPb_ir_51; rw [hw16]
      by_cases hek1152 : u.ek.length = 0x480
      · have hfl_ek : ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 u.ek.length) 0x480#64) = false := by rw [hek1152]; decide
        wp_br_false hfl_ek; wp_steps; dsimp only [spqrStatesFromPb_ir_52]
        cases hau : u.auth with
        | none =>
          simp only [hau] at hauSpec; rcases hauSpec with ⟨hw48, rfl⟩; rw [hw48]; wp_br_t
          iDestruct hucH as [hekB hdkB]
          v2_forget hpb160P, (pbPtr + 8#64), hpb160_len => hpb160u; v2_forget64 h208u, (allocaBase 0 + 208#64) => u208
          v2_forget64 h240u, (allocaBase 0 + 240#64) => u240; v2_forget ha1400_u, (allocaBase 0 + 1400#64), hu104_len => u1400
          v2_merge_u [hpb0 hpb160u hpbHi], pbPtr, [8, 160, 0x38] => hpbAll
          v2_merge_u [hg0 h88u hg96 h112u hg120 h200u u208 h216u], (allocaBase 0), [88, 8, 16, 8, 80, 8, 8, 8] => hg0_224
          v2_merge_uo [h232u u240 hg248 u1400], (allocaBase 0), 232, [8, 8, 1152, 104] => hg232_all
          have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
            simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
              huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb,
              hdk2400, hek1152, DECAPSULATION_KEY_SIZE, ENCAPSULATION_KEY_SIZE, hau, Bind.bind, Except.bind, Functor.map, Except.map]
          iApply (arm1_err_141 c v.sendingHdr encCap enc48 cEk cDk bEk bDk u.ek u.dk vek vdk h48 herr_pb); v2_frame!
        | some a =>
          simp only [hau] at hauSpec; rcases hauSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw48, hw56, hw64, hw72, hw80, hw88, rfl⟩
          rw [hw48, hw56, hw72, hw80]; wp_br_false (addPState_eq_false_of_lt63 vrk.hc63)
          iDestruct hucH as [[hrkB hmkB] [hekB hdkB]]
          have hpb_enc (o n : Nat) (ho : o + n ≤ 48) : readSlice pb160 (112 + o) n = readSlice enc48 o n := by
            dsimp only [pb160]; unfold readSlice
            rw [List.drop_append, List.drop_of_length_le (by simp [hu104_len]),
              show (u104 ++ leBytes64 encCap).length = 112 by simp [hu104_len], show 112 + o - 112 = o by omega, List.nil_append]
          iApply (arm1_b53_clone c v u a cEk cDk cRk cMk bEk bDk bRk bMk encCap vek vdk vrk vmk u104 pb160 enc48 hpb hmax hpa_ge hsa_ge huc_c hdk2400 hek1152 hau hu104_len hpb160_len h48 hw64 hw88 hw96 hpb_enc)
          v2_frame!
      · have hne : BitVec.ofNat 64 u.ek.length ≠ 0x480#64 := by
          intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; have := vek.hle; have := vek.hc63; omega
        wp_br_true (subPState64_ne_true_of_ne hne)
        have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
            huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb, hek1152, ENCAPSULATION_KEY_SIZE, Bind.bind, Except.bind, Functor.map, Except.map]
        iApply (hTo136 herr_pb); v2_frame!
    · have hne : BitVec.ofNat 64 u.dk.length ≠ 0x960#64 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; have := vdk.hle; have := vdk.hc63; omega
      wp_br_true (subPState64_ne_true_of_ne hne)
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.from_pb,
          huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.from_pb, hdk2400, DECAPSULATION_KEY_SIZE, Bind.bind, Except.bind, Functor.map, Except.map]
      iApply (hTo136 herr_pb); v2_frame!

/-! ## 2. Arm 8: `EkReceivedCt1Sampled` (`B78`, 61 blocks) -/

private structure UcRaw where
  capEs : Nat
  ptrEs : BitVec 64
  capEk : Nat
  ptrEk : BitVec 64
  capCt1 : Nat
  ptrCt1 : BitVec 64
  w0 : BitVec 64
  w1 : BitVec 64
  w2 : BitVec 64
  w3 : BitVec 64
  w4 : BitVec 64
  w5 : BitVec 64

private structure UcRawProps (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) : Prop where
  ves : VecProps r.ptrEs u.es r.capEs
  vek : VecProps r.ptrEk u.ek r.capEk
  vct1 : VecProps r.ptrCt1 u.ct1 r.capCt1

private def UcRaw.bytes (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) : List (BitVec 8) :=
  leBytes64 (BitVec.ofNat 64 r.capEs) ++ leBytes64 r.ptrEs ++ leBytes64 (BitVec.ofNat 64 u.es.length) ++
  leBytes64 (BitVec.ofNat 64 r.capEk) ++ leBytes64 r.ptrEk ++ leBytes64 (BitVec.ofNat 64 u.ek.length) ++
  leBytes64 (BitVec.ofNat 64 r.capCt1) ++ leBytes64 r.ptrCt1 ++ leBytes64 (BitVec.ofNat 64 u.ct1.length) ++
  leBytes64 r.w0 ++ leBytes64 r.w1 ++ leBytes64 r.w2 ++
  leBytes64 r.w3 ++ leBytes64 r.w4 ++ leBytes64 r.w5 ++ leBytes64 u.epoch

private theorem UcRaw.bytes_len (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) :
    (r.bytes u).length = 128 := by simp [UcRaw.bytes]

private def UcRaw.Slots (ptr : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) : SepProp :=
  ptsTo ptr .full (leBytes64 (BitVec.ofNat 64 r.capEs)) ∗ ptsTo (ptr + 8#64) .full (leBytes64 r.ptrEs) ∗
  ptsTo (ptr + 16#64) .full (leBytes64 (BitVec.ofNat 64 u.es.length)) ∗
  ptsTo (ptr + 24#64) .full (leBytes64 (BitVec.ofNat 64 r.capEk)) ∗ ptsTo (ptr + 32#64) .full (leBytes64 r.ptrEk) ∗
  ptsTo (ptr + 40#64) .full (leBytes64 (BitVec.ofNat 64 u.ek.length)) ∗
  ptsTo (ptr + 48#64) .full (leBytes64 (BitVec.ofNat 64 r.capCt1)) ∗ ptsTo (ptr + 56#64) .full (leBytes64 r.ptrCt1) ∗
  ptsTo (ptr + 64#64) .full (leBytes64 (BitVec.ofNat 64 u.ct1.length)) ∗
  ptsTo (ptr + 72#64) .full (leBytes64 r.w0) ∗ ptsTo (ptr + 80#64) .full (leBytes64 r.w1) ∗
  ptsTo (ptr + 88#64) .full (leBytes64 r.w2) ∗ ptsTo (ptr + 96#64) .full (leBytes64 r.w3) ∗
  ptsTo (ptr + 104#64) .full (leBytes64 r.w4) ∗ ptsTo (ptr + 112#64) .full (leBytes64 r.w5) ∗
  ptsTo (ptr + 120#64) .full (leBytes64 u.epoch)

private def UcRaw.OptAuthHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    Option ProtoAuthenticator → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → SepProp
  | none, w0, _, _, _, _, _ => ⌜w0 = vecNoneNicheWord⌝
  | some a, w0, w1, w2, w3, w4, w5 =>
      ∃ₛ cRk : Nat, ∃ₛ cMk : Nat,
        ⌜VecProps w1 a.rootKey cRk ∧ VecProps w4 a.macKey cMk ∧
          w0 = BitVec.ofNat 64 cRk ∧ w2 = BitVec.ofNat 64 a.rootKey.length ∧
          w3 = BitVec.ofNat 64 cMk ∧ w5 = BitVec.ofNat 64 a.macKey.length⌝ ∗
        IteBuf m w1 a.rootKey cRk ∗ IteBuf m w4 a.macKey cMk

private def UcRaw.Heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) : SepProp :=
  IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗
  IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ UcRaw.OptAuthHeap m u.auth r.w0 r.w1 r.w2 r.w3 r.w4 r.w5

private theorem ucSlots_eq_bytes (ptr : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) :
    r.Slots ptr u = ptsTo ptr .full (r.bytes u) := by
  dsimp only [UcRaw.Slots, UcRaw.bytes]
  have hp0 : ptsTo ptr = ptsTo (ptr + BitVec.ofNat 64 0) := by rw [BitVec.add_zero]
  rw [hp0]; simp only [List.append_assoc, ← sepConj_assoc]
  rw [merge_pts_off (o1 := 0) (o2 := 8) (n1 := 8) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0) (o2 := 16) (n1 := 16) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0) (o2 := 24) (n1 := 24) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0) (o2 := 32) (n1 := 32) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0) (o2 := 40) (n1 := 40) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0) (o2 := 48) (n1 := 48) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0) (o2 := 56) (n1 := 56) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0) (o2 := 64) (n1 := 64) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0) (o2 := 72) (n1 := 72) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0) (o2 := 80) (n1 := 80) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0) (o2 := 88) (n1 := 88) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0) (o2 := 96) (n1 := 96) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0) (o2 := 104) (n1 := 104) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0) (o2 := 112) (n1 := 112) (n2 := 8) _ _ (by simp) (by simp),
    merge_pts_off (o1 := 0) (o2 := 120) (n1 := 120) (n2 := 8) _ _ (by simp) (by simp)]
  simp only [List.append_assoc]

private theorem ucSlots_to_uninit (ptr : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) :
    r.Slots ptr u ⊢ |==> ptsToUninit ptr 128 := by
  rw [ucSlots_eq_bytes]; simpa [r.bytes_len u] using ptsTo_uninit_of_full ptr (r.bytes u)

private theorem unpack_uc_arm8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (u : V1State.Unchunked.Ct1SentEkReceived) :
    UnchunkedCt1SentEkReceivedPBOwn m.Block ptr .full u ⊢
      ∃ₛ r : UcRaw, ⌜UcRawProps u r⌝ ∗ ptsTo ptr .full (r.bytes u) ∗ r.Heap m u := by
  dsimp only [UnchunkedCt1SentEkReceivedPBOwn, SpqrByteVecOwn]; simp only [↓reduceIte]
  iStart as [%_hptr [hes [hek [hct1 [hauth hepoch]]]]]
  iDestruct hes as ⟨%cEs, %bEs, %hEsP, hcEs, hbEs, hlEs, hEsB⟩
  iDestruct hek as ⟨%cEk, %bEk, %hEkP, hcEk, hbEk, hlEk, hEkB⟩
  iDestruct hct1 as ⟨%cCt, %bCt, %hCtP, hcCt, hbCt, hlCt, hCtB⟩
  rcases hEsP with ⟨_, hEsLe, hEs63, hEsNe, hEsBnd⟩
  rcases hEkP with ⟨_, hEkLe, hEk63, hEkNe, hEkBnd⟩
  rcases hCtP with ⟨_, hCtLe, hCt63, hCtNe, hCtBnd⟩
  cases hau : u.auth with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn, hau]; iDestruct hauth as ⟨%t40, %ht40, haN, haTP⟩
    have h40 : t40.length = 40 := ht40.2
    have hsp40 : ptsTo (ptr + 0x48#64 + 8#64) .full t40 =
        (ptsTo (ptr + 80#64) .full (leBytes64 (word64OfBytesLE (readSlice t40 0 8) 0)) ∗
         ptsTo (ptr + 88#64) .full (leBytes64 (word64OfBytesLE (readSlice t40 8 8) 0)) ∗
         ptsTo (ptr + 96#64) .full (leBytes64 (word64OfBytesLE (readSlice t40 16 8) 0)) ∗
         ptsTo (ptr + 104#64) .full (leBytes64 (word64OfBytesLE (readSlice t40 24 8) 0)) ∗
         ptsTo (ptr + 112#64) .full (leBytes64 (word64OfBytesLE (readSlice t40 32 8) 0))) := by
      rw [leBytes64_word64_readSlice8 t40 0 (by omega), leBytes64_word64_readSlice8 t40 8 (by omega),
        leBytes64_word64_readSlice8 t40 16 (by omega), leBytes64_word64_readSlice8 t40 24 (by omega),
        leBytes64_word64_readSlice8 t40 32 (by omega),
        merge_pts_off (base := ptr) (o1 := 104) (o2 := 112) (n1 := 8) (n2 := 8) _ _ (readSlice_length (by omega)) (readSlice_length (by omega)),
        readSlice_adj_append t40 24 8 8 (by omega),
        merge_pts_off (base := ptr) (o1 := 96) (o2 := 104) (n1 := 8) (n2 := 16) _ _ (readSlice_length (by omega)) (readSlice_length (by omega)),
        readSlice_adj_append t40 16 8 16 (by omega),
        merge_pts_off (base := ptr) (o1 := 88) (o2 := 96) (n1 := 8) (n2 := 24) _ _ (readSlice_length (by omega)) (readSlice_length (by omega)),
        readSlice_adj_append t40 8 8 24 (by omega),
        merge_pts_off (base := ptr) (o1 := 80) (o2 := 88) (n1 := 8) (n2 := 32) _ _ (readSlice_length (by omega)) (readSlice_length (by omega)),
        readSlice_adj_append t40 0 8 32 (by omega),
        show readSlice t40 0 40 = t40 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h40)],
        show ptr + 0x48#64 + 8#64 = ptr + 80#64 by rw [BitVec.add_assoc]; rfl]
    rw [hsp40]; iDestruct haTP as [hw1 [hw2 [hw3 [hw4 hw5]]]]
    let r : UcRaw := ⟨cEs, bEs, cEk, bEk, cCt, bCt, vecNoneNicheWord,
      word64OfBytesLE (readSlice t40 0 8) 0, word64OfBytesLE (readSlice t40 8 8) 0,
      word64OfBytesLE (readSlice t40 16 8) 0, word64OfBytesLE (readSlice t40 24 8) 0,
      word64OfBytesLE (readSlice t40 32 8) 0⟩
    iExists r; iSplitL []; · iPureIntro; exact ⟨⟨hEsLe, hEs63, hEsNe, hEsBnd⟩, ⟨hEkLe, hEk63, hEkNe, hEkBnd⟩, ⟨hCtLe, hCt63, hCtNe, hCtBnd⟩⟩
    rw [← ucSlots_eq_bytes ptr u r]
    dsimp only [UcRaw.Slots, UcRaw.Heap, UcRaw.OptAuthHeap, IteBuf, ptsToU64, r]
    simp only [hau, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; iFrame!
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn, hau, ProtoAuthenticatorOwn, SpqrByteVecOwn]
    iDestruct hauth as [%_haB [hrk hmk]]
    iDestruct hrk as ⟨%cRk, %bRk, %hRkP, hcR, hbR, hlR, hRkB⟩
    iDestruct hmk as ⟨%cMk, %bMk, %hMkP, hcM, hbM, hlM, hMkB⟩
    rcases hRkP with ⟨_, hRLe, hR63, hRNe, hRBnd⟩; rcases hMkP with ⟨_, hMLe, hM63, hMNe, hMBnd⟩
    let r : UcRaw := ⟨cEs, bEs, cEk, bEk, cCt, bCt, BitVec.ofNat 64 cRk, bRk, BitVec.ofNat 64 a.rootKey.length,
      BitVec.ofNat 64 cMk, bMk, BitVec.ofNat 64 a.macKey.length⟩
    iExists r; iSplitL []; · iPureIntro; exact ⟨⟨hEsLe, hEs63, hEsNe, hEsBnd⟩, ⟨hEkLe, hEk63, hEkNe, hEkBnd⟩, ⟨hCtLe, hCt63, hCtNe, hCtBnd⟩⟩
    rw [← ucSlots_eq_bytes ptr u r]
    iSplitR [hEsB hEkB hCtB hRkB hMkB]
    · dsimp only [UcRaw.Slots, ptsToU64, r]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; iFrame!
    · dsimp only [UcRaw.Heap, UcRaw.OptAuthHeap, IteBuf, r]; simp only [hau]
      iSplitL [hEsB]; · iExact hEsB
      iSplitL [hEkB]; · iExact hEkB
      iSplitL [hCtB]; · iExact hCtB
      iExists cRk; iExists cMk
      iSplitL []; · iPureIntro; exact ⟨⟨hRLe, hR63, hRNe, hRBnd⟩, ⟨hMLe, hM63, hMNe, hMBnd⟩, rfl, trivial, rfl, trivial⟩
      iFrame!

private theorem repack_ucSlots_none_arm8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw)
    (hptr : ptr.toNat + 0x80 ≤ 2 ^ 64) (hp : UcRawProps u r)
    (hnone : u.auth = none) (hw0 : r.w0 = vecNoneNicheWord) :
    (r.Slots ptr u ∗ IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗
      IteBuf m r.ptrCt1 u.ct1 r.capCt1) ⊢ UnchunkedCt1SentEkReceivedPBOwn m.Block ptr .full u := by
  dsimp only [UcRaw.Slots, UnchunkedCt1SentEkReceivedPBOwn]; rw [hnone, hw0]; dsimp only [OptProtoAuthenticatorOwn]
  iStart as [[h0 [h8 [h10 [h18 [h20 [h28 [h30 [h38 [h40 [h48 [h50 [h58 [h60 [h68 [h70 h78]]]]]]]]]]]]]]] [hesB [hekB hctB]]]
  have hes := pack_byteVec_hdr m ptr u.es r.capEs r.ptrEs (by omega) hp.ves.hle hp.ves.hc63 hp.ves.hne hp.ves.hbnd
  have hek := pack_byteVec_hdr m (ptr + 0x18#64) u.ek r.capEk r.ptrEk (add_ofNat_bound hptr (by decide)) hp.vek.hle hp.vek.hc63 hp.vek.hne hp.vek.hbnd
  have hct := pack_byteVec_hdr m (ptr + 0x30#64) u.ct1 r.capCt1 r.ptrCt1 (add_ofNat_bound hptr (by decide)) hp.vct1.hle hp.vct1.hc63 hp.vct1.hne hp.vct1.hbnd
  dsimp only [ptsToU64, IteBuf] at hes hek hct ⊢; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hes hek hct
  iDestruct (hes) with [h0 h8 h10 hesB] as hEsO; iDestruct (hek) with [h18 h20 h28 hekB] as hEkO
  iDestruct (hct) with [h30 h38 h40 hctB] as hCtO
  set t40 := leBytes64 r.w1 ++ leBytes64 r.w2 ++ leBytes64 r.w3 ++ leBytes64 r.w4 ++ leBytes64 r.w5
  have hm40 : (ptsTo (ptr + 80#64) .full (leBytes64 r.w1) ∗ ptsTo (ptr + 88#64) .full (leBytes64 r.w2) ∗
      ptsTo (ptr + 96#64) .full (leBytes64 r.w3) ∗ ptsTo (ptr + 104#64) .full (leBytes64 r.w4) ∗
      ptsTo (ptr + 112#64) .full (leBytes64 r.w5)) = ptsTo (ptr + 80#64) .full t40 := by
    dsimp only [t40]; simp only [← sepConj_assoc]
    rw [merge_pts_off (o1 := 80) (o2 := 88) (n1 := 8) (n2 := 8) _ _ (by simp) (by simp),
      merge_pts_off (o1 := 80) (o2 := 96) (n1 := 16) (n2 := 8) _ _ (by simp) (by simp),
      merge_pts_off (o1 := 80) (o2 := 104) (n1 := 24) (n2 := 8) _ _ (by simp) (by simp),
      merge_pts_off (o1 := 80) (o2 := 112) (n1 := 32) (n2 := 8) _ _ (by simp) (by simp)]
  iCombine h68 h70 as ht3; iCombine h60 ht3 as ht2; iCombine h58 ht2 as ht1; iCombine h50 ht1 as ht40_raw
  iDestruct (Entails.of_eq hm40) with [ht40_raw] as ht40P
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iSplitL []; · iPureIntro; exact hptr
  iFrame!; iExists t40; iSplitL []; · iPureIntro; exact ⟨add_ofNat_bound hptr (by decide), by simp [t40]⟩
  iFrame!

private theorem readSlice_u24_mid8 (u24 u128 : List (BitVec 8)) (hu24 : u24.length = 24) (h128 : u128.length = 128) :
    readSlice (writeSlice (writeSlice u24 0 [(readSlice (u128.drop 8) 0 1).headD 0#8]) 1
        (leBytes128 (word128OfBytesLE (readSlice u128 9 16) 0))) 8 8 = readSlice u128 16 8 := by
  have hl : (readSlice u128 9 16).length = 16 := readSlice_length (by omega)
  have h16 : leBytes128 (word128OfBytesLE (readSlice u128 9 16) 0) = readSlice u128 9 16 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  set w1 := writeSlice u24 0 [(readSlice (u128.drop 8) 0 1).headD 0#8]
  have hw1 : w1.length = 24 := (writeSlice_length_eq (by simp [hu24])).trans hu24
  rw [h16]; unfold writeSlice readSlice
  rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by simp [hw1]), List.length_take, hw1,
    show min 1 24 = 1 from rfl, show 8 - 1 = 7 from rfl, List.nil_append,
    List.drop_append, List.take_append_of_le_length (by simp [List.length_drop, h128]),
    List.drop_take, List.drop_drop, List.take_take]; rfl

private theorem word64_readSlice0_of_leBytes128 (bs : List (BitVec 8)) (hbs : 16 ≤ bs.length) :
    word64OfBytesLE (readSlice (leBytes128 (word128OfBytesLE (readSlice bs 0 16) 0)) 0 8) 0 =
      word64OfBytesLE (readSlice bs 0 8) 0 := by
  have hl : (readSlice bs 0 16).length = 16 := readSlice_length (by omega)
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  unfold readSlice; rw [List.drop_zero, List.drop_zero, List.take_take]; rfl

section Arm8

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : @StatesV2Ctx F onExit pl ctx m)

omit [SepPersistent ctx] in
private theorem arm8_err_162 (x20 x21 : BitVec 64) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa)
    (hx20 : x20.truncate 8 = 0#8) :
    (ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 162 [.i64 c.sretPtr, .i64 x20, .i64 x21] := by
  v2_unfold; iStart as [hsretU hpb hheap ha0 ha1]
  v2_split_u hsretU, c.sretPtr, [8, 8, 16, 0x380] => [hs0 [hs8 [hs10 hsTail]]]
  wp_steps; dsimp only [spqrStatesFromPb_ir_162]; wp_jump; simp only [Nat.reduceAdd]
  have hpack := pack_spqrErr_3u64 (c.sretPtr + 8#64) x20 0xffffffffffffffff#64 x21 .stateDecode (add_ofNat_bound c.hsret (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hpack
  iApply (wp_err_443 c.deps c.allocaBase c.pbPtr c.sretPtr c.pb .stateDecode c.physAvail c.slotsAvail pa sa c.hsret herr hpa hsa)
  iFrame!; iApply (hpack); iFrame!; iApply (spqrErrWitness_of_tag_stateDecode x20 0xffffffffffffffff#64 x21 hx20); iPureIntro

private theorem arm8_err_160 (optEnc : Option PolynomialEncoder) (encCap x20 x21 : BitVec 64)
    (enc48 : List (BitVec 8)) (pa sa : Nat) (h48 : enc48.length = 48)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa)
    (hx20 : x20.truncate 8 = 0#8) :
    (c.base pa sa ∗ ptsToUninit c.a0 1528 ∗ W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗
      U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8 ∗ OptEncHeap m.Block optEnc encCap enc48) ⊢
      c.wp 160 [.i64 c.sretPtr, .i64 x20, .i64 x21] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hg0 h1528 h1536 hg1584 ha1 hencH]
  have hab0 : c.a0.toNat + 2312 ≤ 2 ^ 64 := Nat.le_trans (c.hab 0 2312 (by decide)).2 (by unfold Arm64.USER_VA_LIMIT; decide)
  wp_steps; dsimp only [spqrStatesFromPb_ir_160]
  cases optEnc with
  | none =>
    dsimp only [OptEncHeap]; iDestruct hencH as %hnone; rw [hnone]; wp_br_t
    v2_forget64 h1528, (c.a0 + 1528#64) => u1528; v2_forget h1536, (c.a0 + 1536#64), h48 => u1536
    v2_merge_u [hg0 u1528 u1536 hg1584], c.a0, [1528, 8, 48, 728] => ha0
    iApply (arm8_err_162 c x20 x21 pa sa herr hpa hsa hx20); v2_frame!
  | some epb =>
    dsimp only [OptEncHeap]; iDestruct hencH as ⟨%cap0, %hcP, hcore⟩; rcases hcP with ⟨hc0, rfl⟩
    wp_br_false (addPState_eq_false_of_lt63 hc0)
    have hr := v2_repack_optPolyEnc_direct m (c.a0 + 1528#64) epb cap0 enc48 (add_ofNat_bound hab0 (by decide)) hc0 h48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hr
    iDestruct (hr) with [h1528 h1536 hcore] as hproto
    wp_steps; v2_drop_glue hctx, dropProtoPolyEncV2_fnSpecAt c.deps (c.a0 + 1528#64) (pbToProtoPolyEncoder epb) pa sa, hproto, hheap, add_ofNat_bound hab0 (by decide)
    iIntros ⟨%pa', %hpa', h1528u, hheap⟩; wp_steps; dsimp only [spqrStatesFromPb_ir_161]; wp_jump
    v2_merge_u [hg0 h1528u hg1584], c.a0, [1528, 56, 728] => ha0
    iApply (arm8_err_162 c x20 x21 pa' sa herr (by omega) hsa hx20); v2_frame!

private theorem arm8_err_102 (optEnc : Option PolynomialEncoder) (encCap : BitVec 64)
    (enc48 : List (BitVec 8)) (pa sa : Nat) (h48 : enc48.length = 48)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 1528 ∗ W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗
      U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8 ∗ OptEncHeap m.Block optEnc encCap enc48) ⊢
      c.wp 102 [.i64 c.sretPtr] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hg0 h1528 h1536 hg1584 ha1 hencH]
  wp_steps; dsimp only [spqrStatesFromPb_ir_102]; wp_jump
  wp_steps; dsimp only [spqrStatesFromPb_ir_103]; wp_jump
  iApply (arm8_err_160 c optEnc encCap _ _ enc48 pa sa h48 herr hpa hsa rfl); v2_frame!

private theorem arm8_err_96 (optEnc : Option PolynomialEncoder) (encCap : BitVec 64)
    (enc48 : List (BitVec 8)) (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (pa sa : Nat) (h48 : enc48.length = 48)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 904 ∗ r.Slots (c.a0 + 904#64) u ∗ U0 c.a0 1032 496 ∗
      W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗ U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8 ∗
      IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗
      IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ OptEncHeap m.Block optEnc encCap enc48) ⊢
      c.wp 96 [.i64 (BitVec.ofNat 64 r.capEs), .i64 c.sretPtr] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hg0 hslots hg1032 h1528 h1536 hg1584 ha1 hesB hekB hctB hencH]
  dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iDestruct hslots as [s904 [s912 [s920 [s928 [s936 [s944 [s952 [s960 [s968 [s976 [s984 [s992 [s1000 [s1008 [s1016 s1024]]]]]]]]]]]]]]]
  iCombine hsretU hpb hg0 s904 s920 s944 s968 s976 s984 s992 s1000 s1008 s1016 s1024 hg1032 h1528 h1536 hg1584 ha1 hencH as hK
  v2_hide hK => K, hKeq
  have h100 : (ctx ∗ K ∗ m.Heap pa sa ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      W0 c.a0 912 r.ptrEs ∗ W0 c.a0 928 (BitVec.ofNat 64 r.capEk) ∗ W0 c.a0 936 r.ptrEk ∗
      W0 c.a0 952 (BitVec.ofNat 64 r.capCt1) ∗ W0 c.a0 960 r.ptrCt1) ⊢
      c.wp 100 [.i64 c.sretPtr] := by
    v2_unfold; iStart as [#hctx hK hheap hctB s912 s928 s936 s952 s960]
    wp_steps; dsimp only [spqrStatesFromPb_ir_100]
    v2_opt_dealloc_ite hctx, c.deps, m, r.ptrCt1, u.ct1, r.capCt1, hp.vct1, pa, sa, hctB, hheap, spqrStatesFromPb_ir_101 =>
      (rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[[[[hsretU hpb] hg0] s904] s920] s944] s968] s976] s984] s992] s1000] s1008] s1016] s1024] hg1032] h1528] h1536] hg1584] ha1] hencH]
       have hdu := ucSlots_to_uninit (c.a0 + 904#64) u r
       dsimp only [UcRaw.Slots] at hdu; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hdu
       iCombine s1016 s1024 as t14; iCombine s1008 t14 as t13; iCombine s1000 t13 as t12; iCombine s992 t12 as t11
       iCombine s984 t11 as t10; iCombine s976 t10 as t9; iCombine s968 t9 as t8; iCombine s960 t8 as t7
       iCombine s952 t7 as t6; iCombine s944 t6 as t5; iCombine s936 t5 as t4; iCombine s928 t4 as t3
       iCombine s920 t3 as t2; iCombine s912 t2 as t1; iCombine s904 t1 as t0
       iMod (hdu) with [t0] as u904
       v2_merge_u [hg0 u904 hg1032], c.a0, [904, 128, 496] => hg0_all
       iApply (arm8_err_102 c optEnc encCap enc48 pa sa h48 herr hpa hsa); v2_frame!)
  have h98 : (ctx ∗ K ∗ m.Heap pa sa ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      W0 c.a0 912 r.ptrEs ∗ W0 c.a0 928 (BitVec.ofNat 64 r.capEk) ∗ W0 c.a0 936 r.ptrEk ∗
      W0 c.a0 952 (BitVec.ofNat 64 r.capCt1) ∗ W0 c.a0 960 r.ptrCt1) ⊢
      c.wp 98 [.i64 c.sretPtr] := by
    v2_unfold; iStart as [#hctx hK hheap hekB hctB s912 s928 s936 s952 s960]
    wp_steps; dsimp only [spqrStatesFromPb_ir_98]
    v2_opt_dealloc_ite hctx, c.deps, m, r.ptrEk, u.ek, r.capEk, hp.vek, pa, sa, hekB, hheap, spqrStatesFromPb_ir_99 =>
      (iApply (h100); iFrame [hK]; v2_frame!)
  wp_steps; dsimp only [spqrStatesFromPb_ir_96]
  v2_opt_dealloc_ite hctx, c.deps, m, r.ptrEs, u.es, r.capEs, hp.ves, pa, sa, hesB, hheap, spqrStatesFromPb_ir_97 =>
    (iApply (h98); iFrame [hK]; v2_frame!)

private theorem arm8_err_91 (optEnc : Option PolynomialEncoder) (encCap : BitVec 64)
    (enc48 : List (BitVec 8)) (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (pa sa : Nat) (h48 : enc48.length = 48)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 904 ∗ r.Slots (c.a0 + 904#64) u ∗ U0 c.a0 1032 496 ∗
      W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗ U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8 ∗
      r.Heap m u ∗ OptEncHeap m.Block optEnc encCap enc48) ⊢
      c.wp 91 [.i64 (BitVec.ofNat 64 r.capEs), .i64 c.sretPtr] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hg0 hslots hg1032 h1528 h1536 hg1584 ha1 hucH hencH]
  dsimp only [UcRaw.Heap]; iDestruct hucH as [hesB [hekB [hctB hauthH]]]
  dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iDestruct hslots as [s904 [s912 [s920 [s928 [s936 [s944 [s952 [s960 [s968 [s976 [s984 [s992 [s1000 [s1008 [s1016 s1024]]]]]]]]]]]]]]]
  wp_steps; dsimp only [spqrStatesFromPb_ir_91]
  cases hau : u.auth with
  | none =>
    dsimp only [UcRaw.OptAuthHeap, hau]; iDestruct hauthH as %hw0; rw [hw0]; wp_br_t
    iApply (arm8_err_96 c optEnc encCap enc48 u r hp pa sa h48 herr hpa hsa)
    dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0]; v2_frame!
  | some a =>
    dsimp only [UcRaw.OptAuthHeap, hau]
    iDestruct hauthH as ⟨%cRk, %cMk, %haP, hrkB, hmkB⟩; rcases haP with ⟨vrk, vmk, hw0, _, hw3, _⟩
    rw [hw0, hw3]; wp_br_false (addPState_eq_false_of_lt63 vrk.hc63)
    iCombine hsretU hpb hg0 s904 s912 s920 s928 s936 s944 s952 s960 s968 s976 s992 s1016 s1024 hg1032 h1528 h1536 hg1584 ha1 hesB hekB hctB hencH as hK
    v2_hide hK => K, hKeq
    have h94 : (ctx ∗ K ∗ m.Heap pa sa ∗ IteBuf m r.w4 a.macKey cMk ∗
        W0 c.a0 984 r.w1 ∗ W0 c.a0 1000 (BitVec.ofNat 64 cMk) ∗ W0 c.a0 1008 r.w4) ⊢
        c.wp 94 [.i64 (BitVec.ofNat 64 r.capEs), .i64 c.sretPtr] := by
      v2_unfold; iStart as [#hctx hK hheap hmkB s984 s1000 s1008]
      wp_steps; dsimp only [spqrStatesFromPb_ir_94]
      v2_opt_dealloc_ite hctx, c.deps, m, r.w4, a.macKey, cMk, vmk, pa, sa, hmkB, hheap, spqrStatesFromPb_ir_95 =>
        (rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[[[[[[[[[hsretU hpb] hg0] s904] s912] s920] s928] s936] s944] s952] s960] s968] s976] s992] s1016] s1024] hg1032] h1528] h1536] hg1584] ha1] hesB] hekB] hctB] hencH]
         iApply (arm8_err_96 c optEnc encCap enc48 u r hp pa sa h48 herr hpa hsa)
         dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw3]; v2_frame!)
    wp_steps; dsimp only [spqrStatesFromPb_ir_92]
    v2_opt_dealloc_ite hctx, c.deps, m, r.w1, a.rootKey, cRk, vrk, pa, sa, hrkB, hheap, spqrStatesFromPb_ir_93 =>
      (iApply (h94); iFrame [hK]; v2_frame!)

private theorem arm8_err_507 (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (x21 : BitVec 64) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ ptsToUninit c.a0 112 ∗
      W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ U0 c.a0 120 2192 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 507 [.i64 r.ptrCt1, .i64 c.sretPtr, .i64 x21] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hctB hg0 h112 hg120 ha1]
  wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_507]
  v2_forget64 h112, (c.a0 + 112#64) => u112; v2_merge_u [hg0 u112 hg120], c.a0, [112, 8, 2192] => ha0
  iMod (iteBuf_to_uninit m r.ptrCt1 u.ct1 r.capCt1 hp.vct1) with [hctB] as hctD
  by_cases hc : r.capCt1 = 0
  · iDestruct (ite_emp_eq_zero hc) with [hctD] as _; wp_br_true (ofNat64_beq_zero_true hc)
    wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_513]; wp_jump
    iApply (arm8_err_162 c 0#64 x21 pa sa herr hpa hsa rfl); v2_frame!
  · iDestruct (ite_emp_ne_zero hc) with [hctD] as [hu hblk]
    wp_br_false (ofNat64_beq_zero_false hp.vct1.hc63 hc)
    wp_block_hi; wp_steps; v2_dealloc hctx, c.deps, r.ptrCt1, r.capCt1, pa, sa, hu, hblk, hheap, hp.vct1.hne
    wp_steps; dsimp only [spqrStatesFromPb_ir_508]; wp_jump
    iApply (arm8_err_162 c 0#64 x21 pa sa herr hpa hsa rfl); v2_frame!

private theorem arm8_err_504 (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (x21 : BitVec 64) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      ptsToUninit c.a0 112 ∗ W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ U0 c.a0 120 104 ∗
      W0 c.a0 224 r.ptrEk ∗ U0 c.a0 232 2080 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 504 [.i64 (BitVec.ofNat 64 r.capEk), .i64 r.ptrCt1, .i64 c.sretPtr, .i64 x21] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hekB hctB hg0 h112 hg120 h224 hg232 ha1]
  wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_504]
  iMod (iteBuf_to_uninit m r.ptrEk u.ek r.capEk hp.vek) with [hekB] as hekD
  by_cases hc : r.capEk = 0
  · iDestruct (ite_emp_eq_zero hc) with [hekD] as _; wp_br_true (ofNat64_beq_zero_true hc)
    v2_forget64 h224, (c.a0 + 224#64) => u224; v2_merge_uo [hg120 u224 hg232], c.a0, 120, [104, 8, 2080] => hg120_all
    iApply (arm8_err_507 c u r hp x21 pa sa herr hpa hsa); v2_frame!
  · iDestruct (ite_emp_ne_zero hc) with [hekD] as [hu hblk]
    wp_br_false (ofNat64_beq_zero_false hp.vek.hc63 hc)
    wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_505]; wp_jump
    wp_block_hi; wp_steps; v2_dealloc hctx, c.deps, r.ptrEk, r.capEk, pa, sa, hu, hblk, hheap, hp.vek.hne
    wp_steps; dsimp only [spqrStatesFromPb_ir_506]; wp_jump
    v2_forget64 h224, (c.a0 + 224#64) => u224; v2_merge_uo [hg120 u224 hg232], c.a0, 120, [104, 8, 2080] => hg120_all
    iApply (arm8_err_507 c u r hp x21 pa sa herr hpa hsa); v2_frame!

private theorem arm8_err_498 (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      ptsToUninit c.a0 112 ∗ W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ U0 c.a0 120 80 ∗
      W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗ W0 c.a0 216 r.ptrEs ∗ W0 c.a0 224 r.ptrEk ∗
      W0 c.a0 232 dstRk ∗ U0 c.a0 240 2072 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 498 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 a.macKey.length),
        .i64 (BitVec.ofNat 64 r.capEs), .i64 (BitVec.ofNat 64 r.capEk), .i64 r.ptrCt1, .i64 c.sretPtr] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hrkC hmkC hesB hekB hctB hg0 h112 hg120 h200 hg208 h216 h224 h232 hg240 ha1]
  wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_498]
  iCombine hsretU hpb hekB hctB hg0 h112 h224 hg240 ha1 as hK; v2_hide hK => K, hKeq
  have h502 : ∀ (x21 : BitVec 64), (ctx ∗ K ∗ m.Heap pa sa ∗ IteBuf m r.ptrEs u.es r.capEs ∗
      U0 c.a0 120 96 ∗ W0 c.a0 216 r.ptrEs ∗ U0 c.a0 232 8) ⊢
      c.wp 502 [.i64 (BitVec.ofNat 64 r.capEs), .i64 (BitVec.ofNat 64 r.capEk), .i64 r.ptrCt1, .i64 c.sretPtr, .i64 x21] := by
    intro x21; v2_unfold; iStart as [#hctx hK hheap hesB hg120 h216 u232]
    wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_502]
    v2_forget64 h216, (c.a0 + 216#64) => u216; v2_merge_uo [hg120 u216], c.a0, 120, [96, 8] => hg120_104
    v2_opt_dealloc_ite_hi hctx, c.deps, m, r.ptrEs, u.es, r.capEs, hp.ves, pa, sa, hesB, hheap, spqrStatesFromPb_ir_503 =>
      (rw [hKeq]; iDestruct hK as [[[[[[[[hsretU hpb] hekB] hctB] hg0] h112] h224] hg240] ha1]
       v2_merge_uo [u232 hg240], c.a0, 232, [8, 2072] => hg232_all
       iApply (arm8_err_504 c u r hp x21 pa sa herr hpa hsa); v2_frame!)
  have h500 : (ctx ∗ K ∗ m.Heap pa sa ∗ ClonedVecBuf m dstMk a.macKey ∗ IteBuf m r.ptrEs u.es r.capEs ∗
      U0 c.a0 120 80 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗ W0 c.a0 216 r.ptrEs ∗ U0 c.a0 232 8) ⊢
      c.wp 500 [.i64 (BitVec.ofNat 64 a.macKey.length), .i64 (BitVec.ofNat 64 r.capEs),
        .i64 (BitVec.ofNat 64 r.capEk), .i64 r.ptrCt1, .i64 c.sretPtr] := by
    v2_unfold; iStart as [#hctx hK hheap hmkC hesB hg120 h200 hg208 h216 u232]
    wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_500]
    v2_opt_dealloc_cloned_hi hctx, c.deps, m, dstMk, a.macKey, pa, sa, hmkC, hheap, spqrStatesFromPb_ir_501 =>
      (v2_forget64 h200, (c.a0 + 200#64) => u200; v2_merge_uo [hg120 u200 hg208], c.a0, 120, [80, 8, 8] => hg120_96
       iApply (h502 _); iFrame [hK]; v2_frame!)
  v2_opt_dealloc_cloned_hi hctx, c.deps, m, dstRk, a.rootKey, pa, sa, hrkC, hheap, spqrStatesFromPb_ir_499 =>
    (v2_forget64 h232, (c.a0 + 232#64) => u232
     iApply (h500); iFrame [hK]; v2_frame!)

private theorem arm8_err_481 (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      ptsToUninit c.a0 112 ∗ W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ U0 c.a0 120 80 ∗
      W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗ W0 c.a0 216 r.ptrEs ∗ W0 c.a0 224 r.ptrEk ∗
      W0 c.a0 232 dstRk ∗ U0 c.a0 240 2072 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 481 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 a.macKey.length),
        .i64 (BitVec.ofNat 64 r.capEs), .i64 (BitVec.ofNat 64 r.capEk), .i64 r.ptrCt1, .i64 c.sretPtr] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hrkC hmkC hesB hekB hctB hg0 h112 hg120 h200 hg208 h216 h224 h232 hg240 ha1]
  wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_481]
  iCombine hsretU hpb hctB hg0 h112 hg240 ha1 as hK; v2_hide hK => K, hKeq
  have h485 : ∀ (x21 : BitVec 64), (ctx ∗ K ∗ m.Heap pa sa ∗ IteBuf m r.ptrEs u.es r.capEs ∗
      IteBuf m r.ptrEk u.ek r.capEk ∗ U0 c.a0 120 96 ∗ W0 c.a0 216 r.ptrEs ∗ W0 c.a0 224 r.ptrEk ∗ U0 c.a0 232 8) ⊢
      c.wp 485 [.i64 (BitVec.ofNat 64 r.capEs), .i64 (BitVec.ofNat 64 r.capEk), .i64 r.ptrCt1, .i64 c.sretPtr, .i64 x21] := by
    intro x21; v2_unfold; iStart as [#hctx hK hheap hesB hekB hg120 h216 h224 u232]
    have h487 : (ctx ∗ K ∗ m.Heap pa sa ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ U0 c.a0 120 104 ∗ W0 c.a0 224 r.ptrEk ∗ U0 c.a0 232 8) ⊢
        c.wp 487 [.i64 (BitVec.ofNat 64 r.capEk), .i64 r.ptrCt1, .i64 c.sretPtr, .i64 x21] := by
      v2_unfold; iStart as [#hctx hK hheap hekB hg120 h224 u232]
      wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_487]
      v2_forget64 h224, (c.a0 + 224#64) => u224
      iMod (iteBuf_to_uninit m r.ptrEk u.ek r.capEk hp.vek) with [hekB] as hekD
      by_cases hc : r.capEk = 0
      · iDestruct (ite_emp_eq_zero hc) with [hekD] as _; rw [hc]; wp_br_f
        wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_488]; wp_jump
        rw [hKeq]; iDestruct hK as [[[[[[hsretU hpb] hctB] hg0] h112] hg240] ha1]
        v2_merge_uo [hg120 u224 u232 hg240], c.a0, 120, [104, 8, 8, 2072] => hg120_all
        iApply (arm8_err_507 c u r hp x21 pa sa herr hpa hsa); v2_frame!
      · iDestruct (ite_emp_ne_zero hc) with [hekD] as [hu hblk]
        wp_br_true (ofNat64_bne_zero_true hp.vek.hc63 hc)
        wp_block_hi; wp_steps; v2_dealloc hctx, c.deps, r.ptrEk, r.capEk, pa, sa, hu, hblk, hheap, hp.vek.hne
        wp_steps; dsimp only [spqrStatesFromPb_ir_506]; wp_jump
        rw [hKeq]; iDestruct hK as [[[[[[hsretU hpb] hctB] hg0] h112] hg240] ha1]
        v2_merge_uo [hg120 u224 u232 hg240], c.a0, 120, [104, 8, 8, 2072] => hg120_all
        iApply (arm8_err_507 c u r hp x21 pa sa herr hpa hsa); v2_frame!
    wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_485]
    v2_forget64 h216, (c.a0 + 216#64) => u216; v2_merge_uo [hg120 u216], c.a0, 120, [96, 8] => hg120_104
    v2_opt_dealloc_ite_hi hctx, c.deps, m, r.ptrEs, u.es, r.capEs, hp.ves, pa, sa, hesB, hheap, spqrStatesFromPb_ir_486 =>
      (iApply (h487); iFrame [hK]; v2_frame!)
  have h483 : (ctx ∗ K ∗ m.Heap pa sa ∗ ClonedVecBuf m dstMk a.macKey ∗ IteBuf m r.ptrEs u.es r.capEs ∗
      IteBuf m r.ptrEk u.ek r.capEk ∗ U0 c.a0 120 80 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗
      W0 c.a0 216 r.ptrEs ∗ W0 c.a0 224 r.ptrEk ∗ U0 c.a0 232 8) ⊢
      c.wp 483 [.i64 (BitVec.ofNat 64 a.macKey.length), .i64 (BitVec.ofNat 64 r.capEs),
        .i64 (BitVec.ofNat 64 r.capEk), .i64 r.ptrCt1, .i64 c.sretPtr] := by
    v2_unfold; iStart as [#hctx hK hheap hmkC hesB hekB hg120 h200 hg208 h216 h224 u232]
    wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_483]
    v2_opt_dealloc_cloned_hi hctx, c.deps, m, dstMk, a.macKey, pa, sa, hmkC, hheap, spqrStatesFromPb_ir_484 =>
      (v2_forget64 h200, (c.a0 + 200#64) => u200; v2_merge_uo [hg120 u200 hg208], c.a0, 120, [80, 8, 8] => hg120_96
       iApply (h485 _); iFrame [hK]; v2_frame!)
  v2_opt_dealloc_cloned_hi hctx, c.deps, m, dstRk, a.rootKey, pa, sa, hrkC, hheap, spqrStatesFromPb_ir_482 =>
    (v2_forget64 h232, (c.a0 + 232#64) => u232
     iApply (h483); iFrame [hK]; v2_frame!)

omit [SepPersistent ctx] in
private theorem arm8_pack_ok_v2 (dstRk dstMk : BitVec 64)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (a : ProtoAuthenticator) (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (rb : MachineRegs) (b94 : List (BitVec 8)) (wa8 : BitVec 64) (bbc : List (BitVec 8))
    (wc0 wd8 wf0 : BitVec 64) (s100 s250 s360 s770 : List (BitVec 8)) (w918 : BitVec 64)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hs100 : s100.length = 0x148) (hs250 : s250.length = 0x108) (hs360 : s360.length = 0x30) (hs770 : s770.length = 0x28)
    (hes_len : u.es.length = 2080) (hct_len : u.ct1.length = 960) (hek_len : u.ek.length = 1152)
    (hx20 : rb.x20 = 10#64) (htag : rb.x18.truncate 32 = polyEncTag32 enc)
    (hbytes : sretBytes010_190 rb bbc s250 s360 ++ leBytes64 rb.x5 = core388 ++ pad4)
    (hx11 : rb.x11 = BitVec.ofNat 64 a.rootKey.length) (hwf0 : wf0 = dstRk)
    (hx24 : rb.x24 = BitVec.ofNat 64 a.rootKey.length) (hw918 : w918 = BitVec.ofNat 64 a.macKey.length)
    (hx10 : rb.x10 = dstMk) (hwc0 : wc0 = BitVec.ofNat 64 a.macKey.length)
    (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs) (hx22 : rb.x22 = r.ptrEs) (hx2 : rb.x2 = 0x820#64)
    (hx27 : rb.x27 = BitVec.ofNat 64 r.capEk) (hx14 : rb.x14 = r.ptrEk) (hwd8 : wd8 = 0x480#64)
    (hx17 : rb.x17 = BitVec.ofNat 64 r.capCt1)
    (hv4_eq : leBytes128 rb.simd.v4 = leBytes64 r.ptrCt1 ++ leBytes64 0x3c0#64) (hwa8 : wa8 = u.epoch) :
    (V2SretWritten c.sretPtr rb b94 wa8 bbc wc0 wd8 wf0 s100 s250 s360 s770 w918 ∗
      PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
      ClonedVecBuf m dstMk a.macKey ∗ IteBuf m r.ptrEs u.es r.capEs ∗
      IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1) ⊢
      StatesResultOwn (F := F) m.Block c.sretPtr .full
        (.ok (.ekReceivedCt1Sampled
          { uc := { epoch := u.epoch, auth := Authenticator.fromPb a, es := u.es, ek := u.ek, ct1 := u.ct1 },
            sending_ct1 := enc })) := by
  have hsret := c.hsret
  have henc := pack_polyEncoder_at_008 m.Block c.sretPtr rb bbc s250 s360 enc core388 pad4 hsret hs250 hs360 hcore hpad4 htag hbytes
  have hrk := pack_cloned_byteVec m (c.sretPtr + 0x198#64) dstRk a.rootKey (add_ofNat_bound hsret (by decide))
  have hmk := pack_cloned_byteVec m (c.sretPtr + 0x1b0#64) dstMk a.macKey (add_ofNat_bound hsret (by decide))
  have hes := pack_byteVec_hdr m (c.sretPtr + 0x1c8#64) u.es r.capEs r.ptrEs (add_ofNat_bound hsret (by decide)) hp.ves.hle hp.ves.hc63 hp.ves.hne hp.ves.hbnd
  have hek := pack_byteVec_hdr m (c.sretPtr + 0x1e0#64) u.ek r.capEk r.ptrEk (add_ofNat_bound hsret (by decide)) hp.vek.hle hp.vek.hc63 hp.vek.hne hp.vek.hbnd
  have hct1 := pack_byteVec_hdr m (c.sretPtr + 0x1f8#64) u.ct1 r.capCt1 r.ptrCt1 (add_ofNat_bound hsret (by decide)) hp.vct1.hle hp.vct1.hc63 hp.vct1.hne hp.vct1.hbnd
  rw [hes_len] at hes; rw [hek_len] at hek; rw [hct_len] at hct1
  have htail := pack_tail_218 c.sretPtr b94 s100 s250 s770 hs100 (by omega) hs770
  have hv4_sp : ptsTo (c.sretPtr + 0x200#64) .full (leBytes128 rb.simd.v4) =
      (ptsToU64 (c.sretPtr + 0x200#64) .full r.ptrCt1 ∗ ptsToU64 (c.sretPtr + 0x208#64) .full 960#64) := by
    rw [hv4_eq, ptsTo_append (by simp), leBytes64_length, BitVec.add_assoc]; rfl
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at henc hrk hmk hes hek hct1 htail hv4_sp
  dsimp only [V2SretWritten, StatesResultOwn, StatesOwn, ChunkedEkReceivedCt1SampledOwn,
    UnchunkedCt1SentEkReceivedOwn, AuthenticatorOwn, Authenticator.fromPb, IteBuf]
  rw [hv4_sp]
  simp only [hx20, hx11, hwf0, hx24, hw918, hx10, hwc0, hx26, hx22, hx2, hx27, hx14, hwd8, hx17, hwa8,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iStart as [[hw0 [hw8 [hw10 [hw18 [hw20 [hw28 [hw30 [hw38 [hw40 [hw48 [hw50 [hw58 [hw60 [hw68 [hw78 [hw88 [hw90 [hwa8
    [hw190 [hw198 [hw1a0 [hw1a8 [hw1b0 [hw1b8 [hw1c0 [hw1c8 [hw1d0 [hw1d8 [hw1e0 [hw1e8 [hw1f0 [hw1f8 [[hw200 hw208] [hw210 [hw218 [hw230 hw378]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]] [hcore [hrkC [hmkC [hesB [hekB hctB]]]]]]
  iDestruct (htail) with [hw218 hw230 hw378] as ⟨%tail, %htl, htlP⟩
  iDestruct (henc) with [hw8 hw10 hw18 hw20 hw28 hw30 hw38 hw40 hw48 hw50 hw58 hw60 hw68 hw78 hw88 hw90 hwa8 hw190 hcore] as hEncO
  iDestruct (hrk) with [hw198 hw1a0 hw1a8 hrkC] as hRkO; iDestruct (hmk) with [hw1b0 hw1b8 hw1c0 hmkC] as hMkO
  rw [hes_len, hek_len, hct_len]
  iDestruct (hes) with [hw1c8 hw1d0 hw1d8 hesB] as hEsO; iDestruct (hek) with [hw1e0 hw1e8 hw1f0 hekB] as hEkO
  iDestruct (hct1) with [hw1f8 hw200 hw208 hctB] as hCtO
  iExists tail; iSplitL []; · iPureIntro; exact ⟨hsret, htl⟩
  iSplitL [hw0]; · iExact hw0
  iSplitR [htlP]; swap; · iExact htlP
  iSplitL []; · iPureIntro; exact add_ofNat_bound hsret (by decide)
  iSplitL [hEncO]; · iExact hEncO
  iSplitL []; · iPureIntro; exact add_ofNat_bound hsret (by decide)
  iSplitL [hRkO hMkO]
  · iSplitL []; · iPureIntro; exact add_ofNat_bound hsret (by decide)
    iFrame!
  iFrame!

private theorem arm8_ok_511 (dstRk dstMk : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived)
    (r : UcRaw) (hp : UcRawProps u r) (a : ProtoAuthenticator)
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8)) (pa sa : Nat)
    (hes_len : u.es.length = 2080) (hct_len : u.ct1.length = 960) (hek_len : u.ek.length = 1152)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.ekReceivedCt1Sampled
        { uc := { epoch := u.epoch, auth := Authenticator.fromPb a, es := u.es, ek := u.ek, ct1 := u.ct1 },
          sending_ct1 := enc }))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
      ClonedVecBuf m dstMk a.macKey ∗ IteBuf m r.ptrEs u.es r.capEs ∗
      IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      ptsToUninit c.a0 112 ∗ W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ U0 c.a0 120 40 ∗
      W0 c.a0 160 u.epoch ∗ U0 c.a0 168 32 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗
      W0 c.a0 216 r.ptrEs ∗ W0 c.a0 224 r.ptrEk ∗ W0 c.a0 232 dstRk ∗ U0 c.a0 240 1656 ∗
      W0 c.a0 1896 (polyEncTag64 enc) ∗ P0 c.a0 1904 (core388 ++ pad4) ∗ U0 c.a0 2296 16 ∗
      ptsToUninit c.a1 8) ⊢
      c.wp 511 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 a.macKey.length),
        .i64 r.ptrCt1, .i64 c.sretPtr, .i64 (BitVec.ofNat 64 r.capEk),
        .i64 (polyEncTag64 enc), .i64 (BitVec.ofNat 64 r.capEs)] := by
  rcases c with ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hcore hrkC hmkC hesB hekB hctB hg0 h112 hg120 h160 hg168 h200 hu208 h216 h224 h232 hg240 h1896 hsrc hg2296 ha1]
  generalize hsrc_def : (core388 ++ pad4) = src392
  have h392 : src392.length = 392 := by rw [← hsrc_def]; simp [hcore, hpad4]
  v2_split_uo hg120, allocaBase 0, 120, [20, 4, 16] => [hg120a [hu140 hg144]]
  v2_split_uo hg168, allocaBase 0, 168, [12, 4, 8, 8] => [hg168a [hu180 [hu184 hg192]]]
  rw [split_a0_240_stage (allocaBase 0)]
  iDestruct hg240 as [hg240 [hu248 [hg576 [hu584 [hu616 [hu632 [hu648 [hu664 [hu680 [hu696 [hu712 [hu728 [hu744 [hu760 [hu776 [hu792 [hu808 [hu824 [hu840 [hg848 [hu856 [hu880 [hu888 hg904]]]]]]]]]]]]]]]]]]]]]]]
  iMaterialize hu856 as ⟨%u360lo, %hlo, h856⟩; iMaterialize hu888 as ⟨%u360hi, %hhi, h888⟩
  iCombine hsretU hpb hheap hcore hrkC hmkC hesB hekB hctB hg0 h112 hg120a hu140 hg144 h160 hg168a hg192 h200 h224 h232 hg240 hu248 hg576 hu584 hg848 hu880 hg904 h1896 hg2296 as hKeep
  v2_block_hi spqrStatesFromPb_ir_511
  iApply (wpOps_frame_opaque); iFrame [hKeep]; iIntros %K511 %hK511
  v2_auto_steps
  rw [hK511]; clear hK511; iIntros hKeep; v2_term spqrStatesFromPb_ir_511; v2_jump_fast
  v2_block_hi spqrStatesFromPb_ir_512
  iApply (wpOps_frame_opaque); iFrame [hKeep]; iIntros %K512 %hK512
  v2_auto_steps
  rw [hK512]; clear hK512; iIntros hKeep; v2_term spqrStatesFromPb_ir_512; v2_jump_fast
  iDestruct hKeep as [[[[[[[[[[[[[[[[[[[[[[[[[[[[hsretU hpb] hheap] hcore] hrkC] hmkC] hesB] hekB] hctB] hg0] h112] hg120a] hu140] hg144] h160] hg168a] hg192] h200] h224] h232] hg240] hu248] hg576] hu584] hg848] hu880] hg904] h1896] hg2296]
  v2_forget64 h216, (allocaBase 0 + 216#64) => u216
  iMaterialize hu584 as ⟨%u250, %hu250, h584⟩; iMaterialize hu880 as ⟨%u360m, %hu360m, h880⟩
  iMaterialize hu140 as ⟨%b94, %hb94, hb94p⟩; iMaterialize hu248 as ⟨%s100, %hs100, hs100p⟩
  simp only [list_headD_eq_getD0]
  iCombine hu664 hu680 hu744 hu760 hu776 hu792 hu808 hu824 h856 as hP1
  iCombine h584 hu616 hu632 hu648 hu696 hu712 hu728 hu840 h880 h888 h1896 hsrc hg2296 as hP2
  iCombine hP1 hP2 as hStg
  iMod (v2_enc392_stage_finish_L (allocaBase 0) (polyEncTag64 enc) u250 u360lo u360m u360hi src392 hu250 hlo hu360m hhi h392) with
    [hStg] as ⟨%s250, %s360, %s770, %hsP, hs250p, hs360p, hs770p, hg1936⟩
  rcases hsP with ⟨hs250l, hs250d, hs360l, hs360t, hs360r, hs770l⟩
  iApply (wp_ok_301 deps allocaBase pbPtr sretPtr
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (BitVec.ofNat 64 r.capCt1) dstMk r.ptrEk b94 u.epoch
    (leBytes32 (BitVec.zeroExtend 32 ((readSlice src392 0x80 1).getD 0 0#8)))
    (BitVec.ofNat 64 a.macKey.length) 0x480#64 dstRk
    s100 s250 s360 s770 (BitVec.ofNat 64 a.macKey.length)
    (PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
      ClonedVecBuf m dstMk a.macKey ∗ IteBuf m r.ptrEs u.es r.capEs ∗
      IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1)
    pb physAvail slotsAvail pa sa hab hsret hb94 (leBytes32_length _) hs100 hs250l hs360l hs770l hpa hsa ?_)
  · dsimp only [V2OkStageOwn]; iFrame!
  · rw [hres]
    have hv4_hi : (VDec.IR.evalSimdInsDupVecVal true false 8#5 1#4 ((0x3c0#64).zeroExtend 128) 0#128).extractLsb' 64 64 = 0x3c0#64 := by
      have h1 := VDec.IR.lane64_evalSimdInsDupVecVal_dup_gpr (imm5 := 8#5) rfl ((0x3c0#64).zeroExtend 128) 0#128 (i := 1) (by decide)
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simpa [AtomSep.Pure.lane64, BitVec.truncate, hi, Nat.add_comm] using congrArg (fun x => x.getLsbD i) h1
    have hv4_eq : leBytes128 (VDec.IR.evalSimdInsDupVecVal true false 8#5 3#4 (r.ptrCt1.zeroExtend 128)
        (VDec.IR.evalSimdInsDupVecVal true false 8#5 1#4 ((0x3c0#64).zeroExtend 128) 0#128)) =
        leBytes64 r.ptrCt1 ++ leBytes64 0x3c0#64 := leBytes128_simdIns64_lo _ r.ptrCt1 0x3c0#64 hv4_hi
    refine arm8_pack_ok_v2 ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩ dstRk dstMk u r hp a enc core388 pad4 _
      b94 u.epoch _ _ _ _ s100 s250 s360 s770 _ hcore hpad4 hs100 hs250l hs360l hs770l
      hes_len hct_len hek_len rfl (polyEncTag64_trunc32 enc) ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hv4_eq rfl
    rw [hsrc_def]
    refine enc392_sretBytes_eq _ _ s250 s360 src392 h392 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by dsimp only [mkOk429Regs]; rw [zext64_zext32_8]) (by dsimp only [mkOk429Regs]; exact v2_x28_eq_v1_x28 _ _ _)
      rfl (by dsimp only [mkOk429Regs]; rw [zext64_zext32_8]) hs360r rfl
      (leBytes32_zext8_slice1 src392 0x80 (by omega)) hs360t hs250d rfl

private theorem arm8_b480_call (v : V1State.Chunked.EkReceivedCt1Sampled)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (a : ProtoAuthenticator) (epb : PolynomialEncoder) (cap0 : Nat)
    (dstRk dstMk : BitVec 64) (pb184 enc48 : List (BitVec 8)) (pa2 sa2 : Nat)
    (hpb : c.pb.innerState = some (.ekReceivedCt1Sampled v))
    (huc_c : v.uc = some u) (hes_len : u.es.length = 2080) (hct_len : u.ct1.length = 960)
    (hek_len : u.ek.length = 1152) (hau : u.auth = some a)
    (hsnd : v.sendingCt1 = some epb) (hc0 : cap0 < 2 ^ 63)
    (h184 : pb184.length = 184) (h48 : enc48.length = 48)
    (hpb_enc : ∀ o n, o + n ≤ 48 → readSlice pb184 (136 + o) n = readSlice enc48 o n)
    (hpa2_ge : c.deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa2)
    (hsa2_ge : c.deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa2)
    (hpa2_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 - c.deps.encPhysNeed (pbToProtoPolyEncoder epb))
    (hsa2_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 - c.deps.encSlotsNeed (pbToProtoPolyEncoder epb)) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb184 ∗
      ptsToUninit (c.pbPtr + 0xc0#64) 0x20 ∗ m.Heap pa2 sa2 ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      StatesFromPbReloc.ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) cap0 (enc48.take 44) ∗
      ptsToUninit c.a0 112 ∗ W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ U0 c.a0 120 40 ∗
      W0 c.a0 160 u.epoch ∗ U0 c.a0 168 32 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗
      W0 c.a0 216 r.ptrEs ∗ W0 c.a0 224 r.ptrEk ∗ W0 c.a0 232 dstRk ∗ U0 c.a0 240 1288 ∗
      W0 c.a0 1528 (BitVec.ofNat 64 cap0) ∗ P0 c.a0 1536 enc48 ∗ U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 480 [.i64 c.pbPtr, .i64 (BitVec.ofNat 64 cap0), .i64 (BitVec.ofNat 64 a.rootKey.length),
        .i64 (BitVec.ofNat 64 a.macKey.length), .i64 r.ptrCt1,
        .i64 (BitVec.ofNat 64 r.capEs), .i64 c.sretPtr, .i64 (BitVec.ofNat 64 r.capEk)] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 hpb184P hpbHi hheap hrkC hmkC hesB hekB hctB hcoreE hg0 h112 hg120 h160 hg168 h200 hg208 h216 h224 h232 hg240 ha1528 ha1536 hg1584 ha1]
  have hab0 : c.a0.toNat + 2312 ≤ 2 ^ 64 := Nat.le_trans (c.hab 0 2312 (by decide)).2 (by unfold Arm64.USER_VA_LIMIT; decide)
  v2_split_uo hg240, c.a0, 240, [8, 8, 24, 16, 8, 1224] => [hg240a [h248u [h256u [h280u [h296u hg304]]]]]
  v2_split_uo hg1584, c.a0, 1584, [312, 400, 16] => [hg1584a [h1896_400 hg2296]]
  iMaterialize h256u as ⟨%u24, %hu24, h256⟩
  iCombine hsretU hpb0 hpbHi hrkC hmkC hesB hekB hctB hg0 h112 hg120 h160 hg168 h200 hg208 h216 h224 h232 hg240a hg304 hg1584a hg2296 ha1 as hKeep
  wp_block_hi; (conv => arg -1; pattern spqrStatesFromPb_ir_480.ops; rw [← List.take_append_drop 30 spqrStatesFromPb_ir_480.ops])
  iApply (wpOpsG_append _ _)
  iCombine hKeep hheap hcoreE ha1528 h1896_400 as hK480
  iApply (wpOps_frame_opaque); iFrame [hK480]; iIntros %K480 %hK480
  (conv => arg -1; pattern (spqrStatesFromPb_ir_480.ops.take 30); dsimp only [spqrStatesFromPb_ir_480, List.take])
  v2_auto_steps
  rw [hK480]; clear hK480; iIntros [[[[hKeep hheap] hcoreE] ha1528] h1896_400]
  v2_forget hpb184P, (c.pbPtr + 8#64), h184 => hpb184u
  v2_forget64 ha1528, (c.a0 + 1528#64) => u1528; v2_forget ha1536, (c.a0 + 1536#64), h48 => u1536
  rw [hpb_enc 1 16 (by decide), hpb_enc 16 8 (by decide), hpb_enc 24 16 (by decide), hpb_enc 40 8 (by decide)]
  have hpk56 := pack_enc56_copy_v2 (c.a0 + 248#64) (BitVec.ofNat 64 cap0) u24 enc48 hu24 h48
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpk56
  iDestruct (hpk56) with [h248u h256 h280u h296u] as [h248c h256e]
  have hr := v2_repack_optPolyEnc_direct m (c.a0 + 248#64) epb cap0 enc48 (add_ofNat_bound hab0 (by decide)) hc0 h48
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hr
  iDestruct (hr) with [h248c h256e hcoreE] as hproto248
  iCombine hKeep hpb184u u1528 u1536 as hKcall
  conv => arg -1; pattern (List.drop 30 spqrStatesFromPb_ir_480.ops); dsimp only [spqrStatesFromPb_ir_480, List.drop]
  obtain ⟨encRes, hencRes⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
  iDestruct (polyEncFromPbV2_fnSpecAt c.deps (c.a0 + 1896#64) (c.a0 + 248#64) (pbToProtoPolyEncoder epb) encRes pa2 sa2) with [#hctx] as #hcallEnc
  wp_call; dsimp only [polyEncFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  v2_splitL [h1896_400 hproto248 hheap]
  · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hencRes, add_ofNat_bound hab0 (by decide), add_ofNat_bound hab0 (by decide), hpa2_ge, hsa2_ge⟩
    iFrame!
  iIntros ⟨%pa3, %sa3, %hpa3, hencOut, h248_56u, hheap⟩
  cases encRes with
  | error errP =>
    dsimp only [PolyEncoderFromPbOutOwn]; iDestruct hencOut as [%_hb400 [htag2 [herrB herrRest]]]; dsimp only [ptsToU64]
    wp_steps; v2_term spqrStatesFromPb_ir_480; wp_br_f
    iDestruct hKcall as [[[hKeep hpb184u] u1528] u1536]
    iDestruct hKeep as [[[[[[[[[[[[[[[[[[[[[[hsretU hpb0] hpbHi] hrkC] hmkC] hesB] hekB] hctB] hg0] h112] hg120] h160] hg168] h200] hg208] h216] h224] h232] hg240a] hg304] hg1584a] hg2296] ha1]
    v2_merge_u [hpb0 hpb184u hpbHi], c.pbPtr, [8, 184, 0x20] => hpbAll
    v2_merge_uo [hg240a h248_56u hg304 u1528 u1536 hg1584a], c.a0, 240, [8, 56, 1224, 8, 48, 312] => hg240_1656
    have herr_un := polyEncOut_err_to_uninit (c.a0 + 1896#64) errP
    dsimp only [ptsToU64] at herr_un; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, Nat.reduceSub] at herr_un ⊢
    iCombine herrB herrRest as herrBR; iCombine htag2 herrBR as herrAll
    iMod (herr_un) with [herrAll] as u1896_400
    v2_forget64 h160, (c.a0 + 160#64) => u160
    v2_merge_uo [hg120 u160 hg168], c.a0, 120, [40, 8, 32] => hg120_80
    v2_merge_uo [hg240_1656 u1896_400 hg2296], c.a0, 240, [1656, 400, 16] => hg240_all
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
        huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
        ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, ENCAPSULATION_KEY_SIZE, hes_len, hct_len, hek_len,
        hau, encoderFromPbStateDecode, hsnd, spqrPolyApi, hencRes, StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm8_err_481 c dstRk dstMk a u r hp pa3 sa3 herr_pb (by omega) (by omega)); v2_frame!
  | ok enc =>
    dsimp only [PolyEncoderFromPbOutOwn]
    iDestruct (StatesFromPbReloc.unpack_polyEncoderTag64 m.Block (c.a0 + 1896#64) enc) with [hencOut] as ⟨%core388, %pad4, %hcp, htagP, hcoreP, hpadP, hcoreH⟩
    rcases hcp with ⟨_, hcoreL, hpadL⟩
    have hm392 : (ptsTo (c.a0 + 1904#64) .full core388 ∗ ptsTo (c.a0 + 2292#64) .full pad4) =
        ptsTo (c.a0 + 1904#64) .full (core388 ++ pad4) :=
      merge_pts_off (base := c.a0) (o1 := 1904) (o2 := 2292) (n1 := 388) (n2 := 4) core388 pad4 hcoreL hpadL
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64]
    iCombine hcoreP hpadP as hsrc392; rw [hm392]
    wp_steps; v2_term spqrStatesFromPb_ir_480
    wp_br_true (subPState64_ne_true_of_ne (by have h := polyEncTag64_ne_two enc; intro heq; simp [heq] at h))
    iDestruct hKcall as [[[hKeep hpb184u] u1528] u1536]
    iDestruct hKeep as [[[[[[[[[[[[[[[[[[[[[[hsretU hpb0] hpbHi] hrkC] hmkC] hesB] hekB] hctB] hg0] h112] hg120] h160] hg168] h200] hg208] h216] h224] h232] hg240a] hg304] hg1584a] hg2296] ha1]
    v2_merge_u [hpb0 hpb184u hpbHi], c.pbPtr, [8, 184, 0x20] => hpbAll
    v2_merge_uo [hg240a h248_56u hg304 u1528 u1536 hg1584a], c.a0, 240, [8, 56, 1224, 8, 48, 312] => hg240_1656
    have hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
        .ok (.ekReceivedCt1Sampled
          { uc := { epoch := u.epoch, auth := Authenticator.fromPb a, es := u.es, ek := u.ek, ct1 := u.ct1 }, sending_ct1 := enc }) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
        huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
        ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, ENCAPSULATION_KEY_SIZE, hes_len, hct_len, hek_len,
        hau, encoderFromPbStateDecode, hsnd, spqrPolyApi, spqrAuthApi, hencRes, Except.mapError, StatesResult.ofPanic, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm8_ok_511 c dstRk dstMk u r hp a enc core388 pad4 pa3 sa3 hes_len hct_len hek_len hcoreL hpadL hres (by omega) (by omega))
    v2_frame!

private theorem arm8_b478_enc (v : V1State.Chunked.EkReceivedCt1Sampled)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (a : ProtoAuthenticator) (dstRk dstMk encCap : BitVec 64)
    (pb184 enc48 : List (BitVec 8)) (pa2 sa2 : Nat)
    (hpb : c.pb.innerState = some (.ekReceivedCt1Sampled v))
    (huc_c : v.uc = some u) (hes_len : u.es.length = 2080) (hct_len : u.ct1.length = 960)
    (hek_len : u.ek.length = 1152) (hau : u.auth = some a)
    (hrk63 : a.rootKey.length < 2 ^ 63) (h184 : pb184.length = 184) (h48 : enc48.length = 48)
    (hpb_enc : ∀ o n, o + n ≤ 48 → readSlice pb184 (136 + o) n = readSlice enc48 o n)
    (hpa2_ge : optEncPhys c.deps v.sendingCt1 ≤ pa2) (hsa2_ge : optEncSlots c.deps v.sendingCt1 ≤ sa2)
    (hpa2_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 - optEncPhys c.deps v.sendingCt1)
    (hsa2_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 - optEncSlots c.deps v.sendingCt1) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb184 ∗
      ptsToUninit (c.pbPtr + 0xc0#64) 0x20 ∗ m.Heap pa2 sa2 ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗
      ptsToUninit c.a0 112 ∗ W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗ U0 c.a0 120 40 ∗
      W0 c.a0 160 u.epoch ∗ U0 c.a0 168 32 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗
      W0 c.a0 216 r.ptrEs ∗ W0 c.a0 224 r.ptrEk ∗ W0 c.a0 232 dstRk ∗ U0 c.a0 240 1288 ∗
      W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗ U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 478 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 c.pbPtr,
        .i64 (BitVec.ofNat 64 a.macKey.length), .i64 r.ptrCt1, .i64 c.sretPtr,
        .i64 (BitVec.ofNat 64 r.capEs), .i64 (BitVec.ofNat 64 r.capEk)] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 hpb184P hpbHi hheap hrkC hmkC hesB hekB hctB hencH hg0 h112 hg120 h160 hg168 h200 hg208 h216 h224 h232 hg240 ha1528 ha1536 hg1584 ha1]
  wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_478]
  wp_br_false (addPState_eq_false_of_lt63 hrk63)
  wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_479]
  cases hsnd : v.sendingCt1 with
  | none =>
    dsimp only [OptEncHeap, hsnd]; iDestruct hencH as %hnone; rw [hnone]; wp_br_t
    v2_forget hpb184P, (c.pbPtr + 8#64), h184 => hpb184u; v2_forget64 h160, (c.a0 + 160#64) => u160
    v2_forget64 ha1528, (c.a0 + 1528#64) => u1528; v2_forget ha1536, (c.a0 + 1536#64), h48 => u1536
    v2_merge_u [hpb0 hpb184u hpbHi], c.pbPtr, [8, 184, 0x20] => hpbAll
    v2_merge_uo [hg120 u160 hg168], c.a0, 120, [40, 8, 32] => hg120_80
    v2_merge_uo [hg240 u1528 u1536 hg1584], c.a0, 240, [1288, 8, 48, 728] => hg240_all
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
        huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
        ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, ENCAPSULATION_KEY_SIZE, hes_len, hct_len, hek_len,
        hau, encoderFromPbStateDecode, hsnd, Bind.bind, Except.bind, Functor.map, Except.map]
    simp only [hsnd, optEncPhys, optEncSlots] at hpa2_sub hsa2_sub
    iApply (arm8_err_498 c dstRk dstMk a u r hp pa2 sa2 herr_pb (by omega) (by omega)); v2_frame!
  | some epb =>
    dsimp only [OptEncHeap, hsnd]; iDestruct hencH as ⟨%cap0, %hcP, hcoreE⟩; rcases hcP with ⟨hc0, rfl⟩
    wp_br_false (addPState_eq_false_of_lt63 hc0)
    simp only [hsnd, optEncPhys, optEncSlots] at hpa2_ge hsa2_ge hpa2_sub hsa2_sub
    iApply (arm8_b480_call c v u r hp a epb cap0 dstRk dstMk pb184 enc48 pa2 sa2 hpb huc_c hes_len hct_len hek_len hau hsnd hc0 h184 h48 hpb_enc hpa2_ge hsa2_ge hpa2_sub hsa2_sub)
    v2_frame!

private theorem arm8_b474_drop (v : V1State.Chunked.EkReceivedCt1Sampled)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (a : ProtoAuthenticator) (cRk cMk : Nat) (vrk : VecProps r.w1 a.rootKey cRk) (vmk : VecProps r.w4 a.macKey cMk)
    (dstRk dstMk encCap : BitVec 64) (pb184 enc48 : List (BitVec 8)) (pa2 sa2 : Nat)
    (hpb : c.pb.innerState = some (.ekReceivedCt1Sampled v))
    (huc_c : v.uc = some u) (hes_len : u.es.length = 2080) (hct_len : u.ct1.length = 960)
    (hek_len : u.ek.length = 1152) (hau : u.auth = some a)
    (hw0 : r.w0 = BitVec.ofNat 64 cRk) (hw2 : r.w2 = BitVec.ofNat 64 a.rootKey.length)
    (hw3 : r.w3 = BitVec.ofNat 64 cMk) (hw5 : r.w5 = BitVec.ofNat 64 a.macKey.length)
    (h184 : pb184.length = 184) (h48 : enc48.length = 48)
    (hpb_enc : ∀ o n, o + n ≤ 48 → readSlice pb184 (136 + o) n = readSlice enc48 o n)
    (hpa2_ge : optEncPhys c.deps v.sendingCt1 ≤ pa2) (hsa2_ge : optEncSlots c.deps v.sendingCt1 ≤ sa2)
    (hpa2_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 - optEncPhys c.deps v.sendingCt1)
    (hsa2_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 - optEncSlots c.deps v.sendingCt1) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb184 ∗
      ptsToUninit (c.pbPtr + 0xc0#64) 0x20 ∗ m.Heap pa2 sa2 ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      IteBuf m r.w1 a.rootKey cRk ∗ IteBuf m r.w4 a.macKey cMk ∗ OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗
      ptsToUninit c.a0 112 ∗ U0 c.a0 112 8 ∗ U0 c.a0 120 40 ∗ W0 c.a0 160 u.epoch ∗ U0 c.a0 168 32 ∗
      W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗ U0 c.a0 216 8 ∗ U0 c.a0 224 8 ∗ W0 c.a0 232 dstRk ∗
      U0 c.a0 240 664 ∗ r.Slots (c.a0 + 904#64) u ∗ U0 c.a0 1032 496 ∗
      W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗ U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 474 [.i64 (BitVec.ofNat 64 cRk), .i64 r.w1, .i64 (BitVec.ofNat 64 a.rootKey.length),
        .i64 r.w4, .i64 c.pbPtr, .i64 (BitVec.ofNat 64 a.macKey.length), .i64 c.sretPtr,
        .i64 (BitVec.ofNat 64 r.capEs)] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 hpb184P hpbHi hheap hrkC hmkC hesB hekB hctB hrkB hmkB hencH hg0a h112u hg120 h160 hg168 h200 hg208 h216u h224u h232 hg240 hslots hg1032 ha1528 ha1536 hg1584 ha1]
  dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw2, hw3, hw5]
  iDestruct hslots as [s904 [s912 [s920 [s928 [s936 [s944 [s952 [s960 [s968 [s976 [s984 [s992 [s1000 [s1008 [s1016 s1024]]]]]]]]]]]]]]]
  iDestruct (uninit_off_merge2 c.a0 216 8 8) with [h216u h224u] as h216_16u
  iCombine hsretU hpb0 hpb184P hpbHi hrkC hmkC hesB hekB hctB hencH hg0a hg120 h160 hg168 hg208 h232 hg240 s904 s920 s944 s968 s976 s984 s992 s1008 s1016 s1024 hg1032 ha1528 ha1536 hg1584 ha1 as hK
  v2_hide hK => K, hKeq
  wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_474]; simp only [Nat.reduceAdd]
  have hB476 : (ctx ∗ K ∗ m.Heap pa2 sa2 ∗ IteBuf m r.w4 a.macKey cMk ∗ W0 c.a0 112 (BitVec.ofNat 64 r.capCt1) ∗
      W0 c.a0 200 dstMk ∗ W0 c.a0 216 r.ptrEs ∗ W0 c.a0 224 r.ptrEk ∗
      W0 c.a0 912 r.ptrEs ∗ W0 c.a0 928 (BitVec.ofNat 64 r.capEk) ∗ W0 c.a0 936 r.ptrEk ∗
      W0 c.a0 952 (BitVec.ofNat 64 r.capCt1) ∗ W0 c.a0 960 r.ptrCt1 ∗ W0 c.a0 1000 (BitVec.ofNat 64 cMk)) ⊢
      c.wp 476 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 r.w4, .i64 c.pbPtr,
        .i64 (BitVec.ofNat 64 a.macKey.length), .i64 r.ptrCt1, .i64 c.sretPtr,
        .i64 (BitVec.ofNat 64 r.capEs), .i64 (BitVec.ofNat 64 r.capEk)] := by
    v2_unfold; iStart as [#hctx hK hheap hmkB h112 h200 h216 h224 s912 s928 s936 s952 s960 s1000]
    wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_476]
    have hrk63 : a.rootKey.length < 2 ^ 63 := by have := vrk.hle; have := vrk.hc63; omega
    v2_opt_dealloc_ite_hi hctx, c.deps, m, r.w4, a.macKey, cMk, vmk, pa2, sa2, hmkB, hheap, spqrStatesFromPb_ir_477 =>
      (rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsretU hpb0] hpb184P] hpbHi] hrkC] hmkC] hesB] hekB] hctB] hencH] hg0a] hg120] h160] hg168] hg208] h232] hg240] s904] s920] s944] s968] s976] s984] s992] s1008] s1016] s1024] hg1032] ha1528] ha1536] hg1584] ha1]
       have hdu := ucSlots_to_uninit (c.a0 + 904#64) u r
       dsimp only [UcRaw.Slots] at hdu; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw2, hw3, hw5] at hdu
       iCombine s1016 s1024 as t14; iCombine s1008 t14 as t13; iCombine s1000 t13 as t12; iCombine s992 t12 as t11
       iCombine s984 t11 as t10; iCombine s976 t10 as t9; iCombine s968 t9 as t8; iCombine s960 t8 as t7
       iCombine s952 t7 as t6; iCombine s944 t6 as t5; iCombine s936 t5 as t4; iCombine s928 t4 as t3
       iCombine s920 t3 as t2; iCombine s912 t2 as t1; iCombine s904 t1 as t0
       iMod (hdu) with [t0] as u904
       v2_merge_uo [hg240 u904 hg1032], c.a0, 240, [664, 128, 496] => hg240_1288
       iApply (arm8_b478_enc c v u r hp a dstRk dstMk encCap pb184 enc48 pa2 sa2 hpb huc_c hes_len hct_len hek_len hau hrk63 h184 h48 hpb_enc hpa2_ge hsa2_ge hpa2_sub hsa2_sub); v2_frame!)
  v2_opt_dealloc_ite_hi hctx, c.deps, m, r.w1, a.rootKey, cRk, vrk, pa2, sa2, hrkB, hheap, spqrStatesFromPb_ir_475 =>
    (iApply (hB476); iFrame [hK]; v2_frame!)

private theorem arm8_b470_clone_mk (v : V1State.Chunked.EkReceivedCt1Sampled)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (a : ProtoAuthenticator) (cRk cMk : Nat) (vrk : VecProps r.w1 a.rootKey cRk) (vmk : VecProps r.w4 a.macKey cMk)
    (dstRk encCap : BitVec 64) (pb184 enc48 : List (BitVec 8)) (pa1 sa1 : Nat)
    (hpb : c.pb.innerState = some (.ekReceivedCt1Sampled v))
    (hmax : V1StateAuthMaxOk c.pb ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail)
    (huc_c : v.uc = some u) (hes_len : u.es.length = 2080) (hct_len : u.ct1.length = 960)
    (hek_len : u.ek.length = 1152) (hau : u.auth = some a)
    (hw0 : r.w0 = BitVec.ofNat 64 cRk) (hw2 : r.w2 = BitVec.ofNat 64 a.rootKey.length)
    (hw3 : r.w3 = BitVec.ofNat 64 cMk) (hw5 : r.w5 = BitVec.ofNat 64 a.macKey.length)
    (h184 : pb184.length = 184) (h48 : enc48.length = 48)
    (hpb_enc : ∀ o n, o + n ≤ 48 → readSlice pb184 (136 + o) n = readSlice enc48 o n)
    (hpa1_ge : optAllocPhysCost a.macKey.length + optEncPhys c.deps v.sendingCt1 ≤ pa1)
    (hsa1_ge : optAllocSlotsCost a.macKey.length + optEncSlots c.deps v.sendingCt1 ≤ sa1)
    (hpa1_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 - (optAllocPhysCost a.macKey.length + optEncPhys c.deps v.sendingCt1))
    (hsa1_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 - (optAllocSlotsCost a.macKey.length + optEncSlots c.deps v.sendingCt1)) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb184 ∗
      ptsToUninit (c.pbPtr + 0xc0#64) 0x20 ∗ m.Heap pa1 sa1 ∗
      ClonedVecBuf m dstRk a.rootKey ∗
      IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      IteBuf m r.w1 a.rootKey cRk ∗ IteBuf m r.w4 a.macKey cMk ∗ OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗
      ptsToUninit c.a0 112 ∗ U0 c.a0 112 8 ∗ U0 c.a0 120 40 ∗ W0 c.a0 160 u.epoch ∗ U0 c.a0 168 32 ∗
      U0 c.a0 200 8 ∗ U0 c.a0 208 8 ∗ U0 c.a0 216 8 ∗ U0 c.a0 224 8 ∗ W0 c.a0 232 dstRk ∗
      U0 c.a0 240 664 ∗ r.Slots (c.a0 + 904#64) u ∗ U0 c.a0 1032 496 ∗
      W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗ U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 470 [.i64 (BitVec.ofNat 64 cRk), .i64 r.w1, .i64 (BitVec.ofNat 64 a.rootKey.length),
        .i64 c.pbPtr, .i64 c.sretPtr, .i64 (BitVec.ofNat 64 r.capEs)] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 hpb184P hpbHi hheap hrkC hesB hekB hctB hrkB hmkB hencH hg0a h112u hg120 h160 hg168 h200u hg208 h216u h224u h232 hg240 hslots hg1032 ha1528 ha1536 hg1584 ha1]
  dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw2, hw3, hw5]
  iDestruct hslots as [s904 [s912 [s920 [s928 [s936 [s944 [s952 [s960 [s968 [s976 [s984 [s992 [s1000 [s1008 [s1016 s1024]]]]]]]]]]]]]]]
  have hpn_eq : statesFromPbPhysNeed c.deps c.pb = optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length + optEncPhys c.deps v.sendingCt1 := by
    simp [statesFromPbPhysNeed, hpb, huc_c, hau, optInlineAuthPhys, inlineAuthPhysCost]
  have hmk_leMax : a.macKey.length ≠ 0 → a.macKey.length ≤ MAX_MALLOC_REQ := fun hnz =>
    req_le_max_of_phys_avail (by simp only [hnz, optAllocPhysCost, ↓reduceIte] at hpn_eq; omega)
      (hmax.imp (fun h => (by simpa [V1StateAuthMaxOk, hpb, huc_c, hau, OptAuthMaxOk] using h : _ ∧ _).2) id)
  iCombine hsretU hpb0 hpb184P hpbHi hrkC hesB hekB hctB hrkB hencH hg0a h112u hg120 h160 hg168 hg208 h216u h224u h232 hg240 s904 s912 s920 s928 s936 s944 s952 s960 s968 s976 s984 s992 s1000 s1024 hg1032 ha1528 ha1536 hg1584 ha1 as hK
  v2_hide hK => K, hKeq
  wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_470]
  by_cases hmk0 : a.macKey.length = 0
  · wp_br_true (ofNat64_beq_zero_true hmk0); wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_473]; wp_jump
    simp only [hmk0, optAllocPhysCost, optAllocSlotsCost, ↓reduceIte, Nat.zero_add] at hpa1_ge hsa1_ge hpa1_sub hsa1_sub
    rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
    rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsretU hpb0] hpb184P] hpbHi] hrkC] hesB] hekB] hctB] hrkB] hencH] hg0a] h112u] hg120] h160] hg168] hg208] h216u] h224u] h232] hg240] s904] s912] s920] s928] s936] s944] s952] s960] s968] s976] s984] s992] s1000] s1024] hg1032] ha1528] ha1536] hg1584] ha1]
    iDestruct (clonedVecBuf_empty m a.macKey hmk0) as hmkC
    iApply (arm8_b474_drop c v u r hp a cRk cMk vrk vmk dstRk 1#64 encCap pb184 enc48 pa1 sa1 hpb huc_c hes_len hct_len hek_len hau hw0 hw2 hw3 hw5 h184 h48 hpb_enc hpa1_ge hsa1_ge hpa1_sub hsa1_sub)
    dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw2, hw3, hw5]; v2_frame!
  · have hmk63 : a.macKey.length < 2 ^ 63 := by have := vmk.hle; have := vmk.hc63; omega
    have hmkNe : cMk ≠ 0 := by have := vmk.hle; omega
    wp_br_false (ofNat64_beq_zero_false hmk63 hmk0)
    simp only [hmk0, optAllocPhysCost, optAllocSlotsCost, ↓reduceIte] at hpa1_ge hsa1_ge hpa1_sub hsa1_sub
    have hreq : (BitVec.ofNat 64 a.macKey.length).toNat = a.macKey.length := by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    wp_block_hi; wp_steps; v2_shim hctx, c.deps; wp_steps
    v2_alloc hctx, c.deps, pa1, sa1, hheap,
      ⟨by rw [hreq]; omega, by rw [hreq]; exact hmk_leMax hmk0, by decide,
       by rw [hreq, show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]; omega, by rw [hreq]; omega, by rw [hreq]; omega⟩
    iIntros %dstMk [%hretP [hdstU [hdstBlk hheap]]]; rw [hreq] at hretP ⊢
    wp_steps; dsimp only [spqrStatesFromPb_ir_471]
    have hfl : (dstMk == 0#64) = false := by simp [hretP.1]
    wp_br_false hfl
    iDestruct (iteBuf_open_ne m r.w4 a.macKey cMk hmkNe) with [hmkB] as [hmkSrc [hmkTail hmkSrcBlk]]
    wp_block_hi; wp_steps; v2_memcpy hctx, c.deps, a.macKey, hdstU, hmkSrc, (by rw [hreq]), (by rw [hreq]; exact hretP.2.2.2), (by have := vmk.hle; have := vmk.hbnd; omega)
    iIntros %_mc [hdstBs [hmkSrc %_hmc]]; wp_steps; dsimp only [spqrStatesFromPb_ir_472]; wp_jump
    rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsretU hpb0] hpb184P] hpbHi] hrkC] hesB] hekB] hctB] hrkB] hencH] hg0a] h112u] hg120] h160] hg168] hg208] h216u] h224u] h232] hg240] s904] s912] s920] s928] s936] s944] s952] s960] s968] s976] s984] s992] s1000] s1024] hg1032] ha1528] ha1536] hg1584] ha1]
    iDestruct (clonedVecBuf_nonempty m dstMk a.macKey hmk0 hretP.1 hretP.2.2.2 hmk63) with [hdstBs hdstBlk] as hmkC
    iDestruct (iteBuf_close_ne m r.w4 a.macKey cMk hmkNe) with [hmkSrc hmkTail hmkSrcBlk] as hmkB
    iApply (arm8_b474_drop c v u r hp a cRk cMk vrk vmk dstRk dstMk encCap pb184 enc48 (pa1 - mallocPhysCost a.macKey.length) (sa1 - mallocSlotsCost a.macKey.length) hpb huc_c hes_len hct_len hek_len hau hw0 hw2 hw3 hw5 h184 h48 hpb_enc (by omega) (by omega) (by omega) (by omega))
    dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw2, hw3, hw5]; v2_frame!

private theorem arm8_b83_clone (v : V1State.Chunked.EkReceivedCt1Sampled)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (a : ProtoAuthenticator) (cRk cMk : Nat) (vrk : VecProps r.w1 a.rootKey cRk) (vmk : VecProps r.w4 a.macKey cMk)
    (encCap : BitVec 64) (pb184 enc48 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.ekReceivedCt1Sampled v))
    (hmax : V1StateAuthMaxOk c.pb ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail) (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (huc_c : v.uc = some u) (hes_len : u.es.length = 2080) (hct_len : u.ct1.length = 960)
    (hek_len : u.ek.length = 1152) (hau : u.auth = some a)
    (hw0 : r.w0 = BitVec.ofNat 64 cRk) (hw2 : r.w2 = BitVec.ofNat 64 a.rootKey.length)
    (hw3 : r.w3 = BitVec.ofNat 64 cMk) (hw5 : r.w5 = BitVec.ofNat 64 a.macKey.length)
    (h184 : pb184.length = 184) (h48 : enc48.length = 48)
    (hpb_enc : ∀ o n, o + n ≤ 48 → readSlice pb184 (136 + o) n = readSlice enc48 o n) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb184 ∗
      ptsToUninit (c.pbPtr + 0xc0#64) 0x20 ∗ m.Heap c.physAvail c.slotsAvail ∗
      IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
      IteBuf m r.w1 a.rootKey cRk ∗ IteBuf m r.w4 a.macKey cMk ∗ OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗
      ptsToUninit c.a0 904 ∗ r.Slots (c.a0 + 904#64) u ∗ U0 c.a0 1032 496 ∗
      W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗ U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 83 [.i64 (BitVec.ofNat 64 cRk), .i64 c.pbPtr, .i64 c.sretPtr, .i64 (BitVec.ofNat 64 r.capEs)] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 hpb184P hpbHi hheap hesB hekB hctB hrkB hmkB hencH hg0 hslots hg1032 ha1528 ha1536 hg1584 ha1]
  v2_split_u hg0, c.a0, [112, 8, 40, 8, 32, 8, 8, 8, 8, 8, 664] => [hg0a [h112u [hg120 [h160u [hg168 [h200u [hg208 [h216u [h224u [h232u hg240]]]]]]]]]]
  dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw2, hw3, hw5]
  iDestruct hslots as [s904 [s912 [s920 [s928 [s936 [s944 [s952 [s960 [s968 [s976 [s984 [s992 [s1000 [s1008 [s1016 s1024]]]]]]]]]]]]]]]
  have hpn_eq : statesFromPbPhysNeed c.deps c.pb = optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length + optEncPhys c.deps v.sendingCt1 := by
    simp [statesFromPbPhysNeed, hpb, huc_c, hau, optInlineAuthPhys, inlineAuthPhysCost]
  have hsn_eq : statesFromPbSlotsNeed c.deps c.pb = optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length + optEncSlots c.deps v.sendingCt1 := by
    simp [statesFromPbSlotsNeed, hpb, huc_c, hau, optInlineAuthSlots, inlineAuthSlotsCost]
  iCombine hsretU hpb0 hpb184P hpbHi hesB hekB hctB hmkB hencH hg0a h112u hg120 hg168 h200u hg208 h216u h224u hg240 s904 s912 s920 s928 s936 s944 s952 s960 s968 s1000 s1008 s1016 hg1032 ha1528 ha1536 hg1584 ha1 as hK
  v2_hide hK => K, hKeq
  wp_steps; dsimp only [spqrStatesFromPb_ir_83]
  by_cases hrk0 : a.rootKey.length = 0
  · wp_br_true (ofNat64_beq_zero_true hrk0); wp_block_hi; wp_steps; dsimp only [spqrStatesFromPb_ir_469]; wp_jump
    simp only [hrk0, optAllocPhysCost, optAllocSlotsCost, ↓reduceIte, Nat.zero_add] at hpn_eq hsn_eq
    rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
    rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsretU hpb0] hpb184P] hpbHi] hesB] hekB] hctB] hmkB] hencH] hg0a] h112u] hg120] hg168] h200u] hg208] h216u] h224u] hg240] s904] s912] s920] s928] s936] s944] s952] s960] s968] s1000] s1008] s1016] hg1032] ha1528] ha1536] hg1584] ha1]
    iDestruct (clonedVecBuf_empty m a.rootKey hrk0) as hrkC
    iApply (arm8_b470_clone_mk c v u r hp a cRk cMk vrk vmk 1#64 encCap pb184 enc48 c.physAvail c.slotsAvail hpb hmax hpa_ge huc_c hes_len hct_len hek_len hau hw0 hw2 hw3 hw5 h184 h48 hpb_enc
      (by dsimp only [optAllocPhysCost] at *; omega) (by dsimp only [optAllocSlotsCost] at *; omega)
      (by dsimp only [optAllocPhysCost] at *; omega) (by dsimp only [optAllocSlotsCost] at *; omega))
    dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw2, hw3, hw5]; v2_frame!
  · have hrk63 : a.rootKey.length < 2 ^ 63 := by have := vrk.hle; have := vrk.hc63; omega
    have hrkNe : cRk ≠ 0 := by have := vrk.hle; omega
    wp_br_false (ofNat64_beq_zero_false hrk63 hrk0)
    simp only [hrk0, optAllocPhysCost, optAllocSlotsCost, ↓reduceIte] at hpn_eq hsn_eq
    have hrk_leMax : a.rootKey.length ≤ MAX_MALLOC_REQ :=
      req_le_max_of_phys_avail (by omega : mallocPhysCost a.rootKey.length ≤ c.physAvail)
        (hmax.imp (fun h => (by simpa [V1StateAuthMaxOk, hpb, huc_c, hau, OptAuthMaxOk] using h : _ ∧ _).1) id)
    have hreq : (BitVec.ofNat 64 a.rootKey.length).toNat = a.rootKey.length := by simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    wp_steps; v2_shim hctx, c.deps; wp_steps
    v2_alloc hctx, c.deps, c.physAvail, c.slotsAvail, hheap,
      ⟨by rw [hreq]; omega, by rw [hreq]; omega, by decide,
       by rw [hreq, show (BitVec.zeroExtend 64 1#32).toNat = 1 from rfl]; omega, by rw [hreq]; omega, by rw [hreq]; omega⟩
    iIntros %dstRk [%hretP [hdstU [hdstBlk hheap]]]; rw [hreq] at hretP ⊢
    wp_steps; dsimp only [spqrStatesFromPb_ir_84]
    have hfl : (dstRk == 0#64) = false := by simp [hretP.1]
    wp_br_false hfl
    iDestruct (iteBuf_open_ne m r.w1 a.rootKey cRk hrkNe) with [hrkB] as [hrkSrc [hrkTail hrkSrcBlk]]
    wp_steps; v2_memcpy hctx, c.deps, a.rootKey, hdstU, hrkSrc, (by rw [hreq]), (by rw [hreq]; exact hretP.2.2.2), (by have := vrk.hle; have := vrk.hbnd; omega)
    iIntros %_mc [hdstBs [hrkSrc %_hmc]]; wp_steps; dsimp only [spqrStatesFromPb_ir_85]; wp_jump
    rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[hsretU hpb0] hpb184P] hpbHi] hesB] hekB] hctB] hmkB] hencH] hg0a] h112u] hg120] hg168] h200u] hg208] h216u] h224u] hg240] s904] s912] s920] s928] s936] s944] s952] s960] s968] s1000] s1008] s1016] hg1032] ha1528] ha1536] hg1584] ha1]
    iDestruct (clonedVecBuf_nonempty m dstRk a.rootKey hrk0 hretP.1 hretP.2.2.2 hrk63) with [hdstBs hdstBlk] as hrkC
    iDestruct (iteBuf_close_ne m r.w1 a.rootKey cRk hrkNe) with [hrkSrc hrkTail hrkSrcBlk] as hrkB
    iApply (arm8_b470_clone_mk c v u r hp a cRk cMk vrk vmk dstRk encCap pb184 enc48 (c.physAvail - mallocPhysCost a.rootKey.length) (c.slotsAvail - mallocSlotsCost a.rootKey.length) hpb hmax hpa_ge huc_c hes_len hct_len hek_len hau hw0 hw2 hw3 hw5 h184 h48 hpb_enc
      (by dsimp only [optAllocPhysCost] at *; omega) (by dsimp only [optAllocSlotsCost] at *; omega)
      (by dsimp only [optAllocPhysCost] at *; omega) (by dsimp only [optAllocSlotsCost] at *; omega))
    dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, hw2, hw3, hw5]; v2_frame!

private theorem arm8_b80_check (v : V1State.Chunked.EkReceivedCt1Sampled)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (encCap : BitVec 64) (pb184 enc48 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.ekReceivedCt1Sampled v))
    (hmax : V1StateAuthMaxOk c.pb ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail) (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (huc_c : v.uc = some u) (hes2080 : u.es.length = 2080) (h48 : enc48.length = 48)
    (hpb184_def : r.bytes u ++ leBytes64 encCap ++ enc48 = pb184) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb184 ∗
      ptsToUninit (c.pbPtr + 0xc0#64) 0x20 ∗ m.Heap c.physAvail c.slotsAvail ∗
      ptsToUninit c.a0 904 ∗ r.Slots (c.a0 + 904#64) u ∗ U0 c.a0 1032 496 ∗
      W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗ U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8 ∗
      r.Heap m u ∗ OptEncHeap m.Block v.sendingCt1 encCap enc48) ⊢
      c.wp 80 [.i64 (BitVec.ofNat 64 r.capEs), .i64 c.sretPtr, .i64 c.pbPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 hpb184P hpbHi hheap hg0a h904_128 hg1032_496 ha1528 ha1536 hg1584 ha1 hucH hencH]
  have hab0 : c.a0.toNat + 2312 ≤ 2 ^ 64 := Nat.le_trans (c.hab 0 2312 (by decide)).2 (by unfold Arm64.USER_VA_LIMIT; decide)
  have h184 : pb184.length = 184 := by rw [← hpb184_def]; simp [r.bytes_len u, h48]
  dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iDestruct h904_128 as [s904 [s912 [s920 [s928 [s936 [s944 [s952 [s960 [s968 [s976 [s984 [s992 [s1000 [s1008 [s1016 s1024]]]]]]]]]]]]]]]
  iCombine hsretU hpb0 hpb184P hpbHi hheap hg0a hg1032_496 ha1528 ha1536 hg1584 ha1 hucH hencH s904 s912 s920 s928 s936 s952 s960 s984 s992 s1000 s1008 s1016 s1024 as hK
  v2_hide hK => K, hKeq
  have hTo91 : ∀ (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode)),
      (ctx ∗ K ∗ W0 c.a0 944 (BitVec.ofNat 64 u.ek.length) ∗ W0 c.a0 968 (BitVec.ofNat 64 u.ct1.length) ∗ W0 c.a0 976 r.w0) ⊢
      c.wp 91 [.i64 (BitVec.ofNat 64 r.capEs), .i64 c.sretPtr] := by
    intro herr; v2_unfold; iStart as [#hctx hK s944 s968 s976]
    rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[[[[[[[[[[hsretU hpb0] hpb184P] hpbHi] hheap] hg0a] hg1032_496] ha1528] ha1536] hg1584] ha1] hucH] hencH] s904] s912] s920] s928] s936] s952] s960] s984] s992] s1000] s1008] s1016] s1024]
    v2_forget hpb184P, (c.pbPtr + 8#64), h184 => hpb184u
    v2_merge_u [hpb0 hpb184u hpbHi], c.pbPtr, [8, 184, 0x20] => hpbAll
    iApply (arm8_err_91 c v.sendingCt1 encCap enc48 u r hp c.physAvail c.slotsAvail h48 herr (Nat.sub_le _ _) (Nat.sub_le _ _))
    dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; v2_frame!
  wp_steps; dsimp only [spqrStatesFromPb_ir_80]
  by_cases hct960 : u.ct1.length = 960
  · have hfl_ct : ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 u.ct1.length) 0x3c0#64) = false := by rw [hct960]; decide
    wp_br_false hfl_ct; wp_steps; dsimp only [spqrStatesFromPb_ir_81]
    by_cases hek1152 : u.ek.length = 1152
    · have hfl_ek : ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 u.ek.length) 0x480#64) = false := by rw [hek1152]; decide
      wp_br_false hfl_ek; wp_steps; dsimp only [spqrStatesFromPb_ir_82]
      rw [hKeq]; iDestruct hK as [[[[[[[[[[[[[[[[[[[[[[[[[hsretU hpb0] hpb184P] hpbHi] hheap] hg0a] hg1032_496] ha1528] ha1536] hg1584] ha1] hucH] hencH] s904] s912] s920] s928] s936] s952] s960] s984] s992] s1000] s1008] s1016] s1024]
      dsimp only [UcRaw.Heap]; iDestruct hucH as [hesB [hekB [hctB hauthH]]]
      cases hau : u.auth with
      | none =>
        dsimp only [UcRaw.OptAuthHeap, hau]; iDestruct hauthH as %hw0; rw [hw0]; wp_br_t
        v2_forget hpb184P, (c.pbPtr + 8#64), h184 => hpb184u
        v2_merge_u [hpb0 hpb184u hpbHi], c.pbPtr, [8, 184, 0x20] => hpbAll
        have hrep := repack_ucSlots_none_arm8 m (c.a0 + 904#64) u r (add_ofNat_bound hab0 (by decide)) hp hau hw0
        dsimp only [UcRaw.Slots] at hrep; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0, sepConj_assoc] at hrep
        iDestruct (hrep) with [s904 s912 s920 s928 s936 s944 s952 s960 s968 s976 s984 s992 s1000 s1008 s1016 s1024 hesB hekB hctB] as huc904
        wp_block_hi; wp_steps
        v2_drop_glue hctx, dropPbCt1EkV2_fnSpecAt c.deps (c.a0 + 904#64) u c.physAvail c.slotsAvail, huc904, hheap, add_ofNat_bound hab0 (by decide)
        iIntros ⟨%pa1, %hpa1, u904, hheap⟩; wp_steps; dsimp only [spqrStatesFromPb_ir_458]; wp_jump
        v2_merge_u [hg0a u904 hg1032_496], c.a0, [904, 128, 496] => hg0_1528
        have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
            huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
            ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, ENCAPSULATION_KEY_SIZE, hes2080, hct960, hek1152, hau, Bind.bind, Except.bind, Functor.map, Except.map]
        iApply (arm8_err_102 c v.sendingCt1 encCap enc48 pa1 c.slotsAvail h48 herr_pb (by omega) (Nat.sub_le _ _)); v2_frame!
      | some a =>
        dsimp only [UcRaw.OptAuthHeap, hau]; iDestruct hauthH as ⟨%cRk, %cMk, %haP, hrkB, hmkB⟩
        rcases haP with ⟨vrk, vmk, hw0, hw2, hw3, hw5⟩
        rw [hw0]; wp_br_false (addPState_eq_false_of_lt63 vrk.hc63)
        have hpb_enc (o n : Nat) (ho : o + n ≤ 48) : readSlice pb184 (136 + o) n = readSlice enc48 o n := by
          rw [← hpb184_def]; unfold readSlice
          rw [List.drop_append, List.drop_of_length_le (by simp [r.bytes_len u]),
            show (r.bytes u ++ leBytes64 encCap).length = 136 by simp [r.bytes_len u], show 136 + o - 136 = o by omega, List.nil_append]
        iApply (arm8_b83_clone c v u r hp a cRk cMk vrk vmk encCap pb184 enc48 hpb hmax hpa_ge hsa_ge huc_c hes2080 hct960 hek1152 hau hw0 hw2 hw3 hw5 h184 h48 hpb_enc)
        dsimp only [UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0]; v2_frame!
    · have hne : BitVec.ofNat 64 u.ek.length ≠ 0x480#64 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; have := hp.vek.hle; have := hp.vek.hc63; omega
      wp_br_true (subPState64_ne_true_of_ne hne)
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
          huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
          ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, ENCAPSULATION_KEY_SIZE, hes2080, hct960, hek1152, Bind.bind, Except.bind, Functor.map, Except.map]
      iApply (hTo91 herr_pb); iFrame [hK]; v2_frame!
  · have hne : BitVec.ofNat 64 u.ct1.length ≠ 0x3c0#64 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; have := hp.vct1.hle; have := hp.vct1.hc63; omega
    wp_br_true (subPState64_ne_true_of_ne hne)
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
        huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
        ENCAPSULATION_STATE_SIZE, CIPHERTEXT1_SIZE, ENCAPSULATION_KEY_SIZE, hes2080, hct960, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (hTo91 herr_pb); iFrame [hK]; v2_frame!

private theorem arm8_b79_check (v : V1State.Chunked.EkReceivedCt1Sampled)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (hp : UcRawProps u r)
    (encCap : BitVec 64) (pb184 enc48 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.ekReceivedCt1Sampled v))
    (hmax : V1StateAuthMaxOk c.pb ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail) (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (huc_c : v.uc = some u) (h48 : enc48.length = 48)
    (hpb184_def : r.bytes u ++ leBytes64 encCap ++ enc48 = pb184) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb184 ∗
      ptsToUninit (c.pbPtr + 0xc0#64) 0x20 ∗ m.Heap c.physAvail c.slotsAvail ∗
      r.Heap m u ∗ OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗
      ptsToUninit c.a0 1400 ∗ P0 c.a0 1400 (r.bytes u) ∗ W0 c.a0 1528 encCap ∗ P0 c.a0 1536 enc48 ∗
      U0 c.a0 1584 728 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 79 [.i64 c.pbPtr, .i64 (BitVec.ofNat 64 r.capEs), .i64 c.sretPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 hpb184P hpbHi hheap hucH hencH hg0 ha1400u ha1528 ha1536 hg1584 ha1]
  have h184 : pb184.length = 184 := by rw [← hpb184_def]; simp [r.bytes_len u, h48]
  have hw0_eq : word64OfBytesLE (readSlice (r.bytes u) 0 8) 0 = BitVec.ofNat 64 r.capEs := by
    dsimp only [UcRaw.bytes]; simp only [List.append_assoc]; exact word64_readSlice_0_leBytes64 _ _
  v2_split_u hg0, c.a0, [904, 8, 24, 16, 16, 16, 16, 16, 16, 368] => [hg0a [h904u [h912u [h936u [h952u [h968u [h984u [h1000u [h1016u hg1032]]]]]]]]]
  iMaterialize h912u as ⟨%u24, %hu24, h912⟩
  generalize hrbytes_def : r.bytes u = uc128
  have huc128_len : uc128.length = 128 := by rw [← hrbytes_def]; exact r.bytes_len u
  iCombine hsretU hpb0 hpbHi hheap hucH hencH hg0a hg1032 ha1528 ha1536 hg1584 ha1 as hK79
  v2_block spqrStatesFromPb_ir_79
  iApply (wpOps_frame_opaque); iFrame [hK79]; iIntros %K79 %hK79
  v2_auto_steps
  rw [hK79]; clear hK79; iIntros hK79
  v2_forget ha1400u, (c.a0 + 1400#64), huc128_len => u1400
  have hr_uc (o n : Nat) (ho : o + n ≤ 128) : readSlice pb184 o n = readSlice uc128 o n := by
    rw [← hpb184_def, ← hrbytes_def, List.append_assoc, readSlice_append_left (by rw [r.bytes_len u]; omega)]
  have hb8_eq : readSlice uc128 8 1 = readSlice (uc128.drop 8) 0 1 := by
    unfold readSlice; rw [List.drop_drop]
  rw [hb8_eq, hr_uc 9 16 (by decide), hr_uc 24 8 (by decide), hr_uc 32 16 (by decide), hr_uc 48 16 (by decide),
    hr_uc 64 16 (by decide), hr_uc 80 16 (by decide), hr_uc 96 16 (by decide), hr_uc 112 16 (by decide)]
  have hw920 : word64OfBytesLE (readSlice (writeSlice (writeSlice u24 0
      [(readSlice (uc128.drop 8) 0 1).headD 0#8]) 1
      (leBytes128 (word128OfBytesLE (readSlice uc128 9 16) 0))) 8 8) 0 = BitVec.ofNat 64 u.es.length := by
    rw [← hrbytes_def, readSlice_u24_mid8 u24 (r.bytes u) hu24 (r.bytes_len u)]
    dsimp only [UcRaw.bytes]; simp only [List.append_assoc]
    rw [← List.append_assoc (leBytes64 (BitVec.ofNat 64 r.capEs)), ← List.append_assoc (leBytes64 (BitVec.ofNat 64 r.capEs) ++ leBytes64 r.ptrEs)]
    exact word64_readSlice_16_leBytes64 _ _ _ _
  have hpk128 := pack_uc128_copy_v2 (c.a0 + 904#64) uc128 u24 huc128_len hu24
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpk128
  rw [← hrbytes_def, hw0_eq] at hpk128; rw [hrbytes_def] at hpk128
  iCombine h1000u h1016u as hp6; iCombine h984u hp6 as hp5; iCombine h968u hp5 as hp4; iCombine h952u hp4 as hp3
  iCombine h936u hp3 as hp2; iCombine h912 hp2 as hp1; iCombine h904u hp1 as h904_raw
  iDestruct (hpk128) with [h904_raw] as h904_128
  have h904_slots : ptsTo (c.a0 + 904#64) .full uc128 ⊢ r.Slots (c.a0 + 904#64) u := by
    rw [← hrbytes_def, ucSlots_eq_bytes]; exact Entails.rfl
  iDestruct (h904_slots) with [h904_128] as h904_sl
  iDestruct hK79 as [[[[[[[[[[[hsretU hpb0] hpbHi] hheap] hucH] hencH] hg0a] hg1032] ha1528] ha1536] hg1584] ha1]
  v2_merge_uo [hg1032 u1400], c.a0, 1032, [368, 128] => hg1032_496
  v2_term spqrStatesFromPb_ir_79; rw [hw920]
  by_cases hes2080 : u.es.length = 2080
  · have hfl_es : ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 u.es.length) 0x820#64) = false := by rw [hes2080]; decide
    wp_br_false hfl_es
    iApply (arm8_b80_check c v u r hp encCap pb184 enc48 hpb hmax hpa_ge hsa_ge huc_c hes2080 h48 hpb184_def); v2_frame!
  · have hne : BitVec.ofNat 64 u.es.length ≠ 0x820#64 := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; have := hp.ves.hle; have := hp.ves.hc63; omega
    wp_br_true (subPState64_ne_true_of_ne hne)
    v2_forget hpb184P, (c.pbPtr + 8#64), h184 => hpb184u
    v2_merge_u [hpb0 hpb184u hpbHi], c.pbPtr, [8, 184, 0x20] => hpbAll
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb,
        huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.from_pb,
        ENCAPSULATION_STATE_SIZE, hes2080, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm8_err_91 c v.sendingCt1 encCap enc48 u r hp c.physAvail c.slotsAvail h48 herr_pb (Nat.sub_le _ _) (Nat.sub_le _ _)); v2_frame!

end Arm8

/-- Top-level V2 theorem for Arm 8 (`EkReceivedCt1Sampled`, entry block `B78`). -/
theorem wp_arm8_ekReceivedCt1Sampled {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail : Nat) (v : V1State.Chunked.EkReceivedCt1Sampled)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.ekReceivedCt1Sampled v))
    (hmax : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hsa_ge : statesFromPbSlotsNeed deps pb ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 8 ∗ ChunkedEkReceivedCt1SampledPBOwn m.Block (pbPtr + 8#64) .full v ∗
      ptsToUninit (pbPtr + 0xc0#64) 0x20 ∗
      m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 78 [.i64 pbPtr, .i64 sretPtr] := by
  let c : @StatesV2Ctx F onExit pl ctx m := ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  iStart as [#hctx hsretU hpb0 hchunk hpbHi hheap ha0 ha1]
  dsimp only [ChunkedEkReceivedCt1SampledPBOwn]; iDestruct hchunk as [%_hchunkB [hucOwn hencOwn]]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iDestruct (unpack_optPolyEncPB m.Block (pbPtr + 0x88#64) v.sendingCt1) with [hencOwn] as ⟨%encCap, %enc48, %he48P, heCapP, he48P_pts, hencH⟩
  have h48 : enc48.length = 48 := he48P.2; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hucFlat : OptUnchunkedCt1SentEkReceivedPBOwn m.Block (pbPtr + 8#64) .full v.uc ⊢
      ∃ₛ u128 : List (BitVec 8), ∃ₛ ucHeap : SepProp,
        ⌜u128.length = 128 ∧
          (match v.uc with
           | none => word64OfBytesLE (readSlice u128 0 8) 0 = vecNoneNicheWord ∧ ucHeap = emp
           | some u => ∃ r : UcRaw, UcRawProps u r ∧ u128 = r.bytes u ∧ ucHeap = r.Heap m u)⌝ ∗
        ptsTo (pbPtr + 8#64) .full u128 ∗ ucHeap := by
    cases huc : v.uc with
    | none =>
      dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]; iStart as ⟨%t120, %ht, hn, htP⟩
      iExists (leBytes64 vecNoneNicheWord ++ t120); iExists emp; iSplitL []
      · iPureIntro; exact ⟨by simp [ht.2], word64_readSlice_0_leBytes64 _ _, rfl⟩
      · have hm := merge_pts_off (base := pbPtr) (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 120) (leBytes64 vecNoneNicheWord) t120 (leBytes64_length _) ht.2
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hm ⊢
        iCombine hn htP as hall; rw [hm]; iFrame!
    | some u =>
      dsimp only [OptUnchunkedCt1SentEkReceivedPBOwn]; iStart as h
      iDestruct (unpack_uc_arm8 m (pbPtr + 8#64) u) with [h] as ⟨%r, %hp, hbytes, hH⟩
      iExists (r.bytes u); iExists (r.Heap m u); iSplitL []; · iPureIntro; exact ⟨r.bytes_len u, r, hp, rfl, rfl⟩
      iFrame!
  iDestruct (hucFlat) with [hucOwn] as ⟨%u128, %ucHeap, %hu128P, hu128P_pts, hucH⟩
  rcases hu128P with ⟨hu128_len, hucSpec⟩
  set pb184 := u128 ++ leBytes64 encCap ++ enc48
  have h184 : pb184.length = 184 := by simp [pb184, hu128_len, h48]
  have hpb184_m : (ptsTo (pbPtr + 8#64) .full u128 ∗ ptsTo (pbPtr + 0x88#64) .full (leBytes64 encCap) ∗ ptsTo (pbPtr + 0x90#64) .full enc48) =
      ptsTo (pbPtr + 8#64) .full pb184 := by
    rw [merge_pts_off (base := pbPtr) (o1 := 0x88) (o2 := 0x90) (n1 := 8) (n2 := 48) (leBytes64 encCap) enc48 (leBytes64_length _) h48,
      merge_pts_off (base := pbPtr) (o1 := 8) (o2 := 0x88) (n1 := 128) (n2 := 56) u128 _ hu128_len (by simp [h48])]
    simp only [pb184, List.append_assoc]
  dsimp only [ptsToU64]; iCombine hu128P_pts heCapP he48P_pts as hpb184P; simp only [sepConj_assoc]; rw [hpb184_m]
  v2_split_u ha0, (allocaBase 0), [1400, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 728] =>
    [hg0 [a1400 [a1416 [a1432 [a1448 [a1464 [a1480 [a1496 [a1512 [a1528 [a1544 [a1560 [a1576 hg1584]]]]]]]]]]]]]
  iCombine hsretU hpb0 hpbHi hheap hucH hencH hg0 hg1584 ha1 as hK78
  v2_block spqrStatesFromPb_ir_78
  iApply (wpOps_frame_opaque); iFrame [hK78]; iIntros %K78 %hK78
  v2_auto_steps
  rw [hK78]; clear hK78; iIntros hK78
  iDestruct hK78 as [[[[[[[[hsretU hpb0] hpbHi] hheap] hucH] hencH] hg0] hg1584] ha1]
  iCombine a1560 a1576 as t10; iCombine a1544 t10 as t9; iCombine a1528 t9 as t8; iCombine a1512 t8 as t7
  iCombine a1496 t7 as t6; iCombine a1480 t6 as t5; iCombine a1464 t5 as t4; iCombine a1448 t4 as t3
  iCombine a1432 t3 as t2; iCombine a1416 t2 as t1; iCombine a1400 t1 as ha1400_raw
  have hm184 := merge_11x16_8_v2 (allocaBase 0 + 1400#64) pb184 h184
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm184
  iDestruct (hm184) with [ha1400_raw] as ha1400_all
  have ha1400_sp : ptsTo (allocaBase 0 + 1400#64) .full pb184 =
      (ptsTo (allocaBase 0 + 1400#64) .full u128 ∗ ptsTo (allocaBase 0 + 1528#64) .full (leBytes64 encCap) ∗ ptsTo (allocaBase 0 + 1536#64) .full enc48) := by
    dsimp only [pb184]; rw [ptsTo_append (by simp [hu128_len, h48]), ptsTo_append (by simp [hu128_len]),
      List.length_append, hu128_len, leBytes64_length, sepConj_assoc]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [ha1400_sp]; iDestruct ha1400_all as [ha1400u [ha1528 ha1536]]
  have hw0_pb : word64OfBytesLE (readSlice (leBytes128 (word128OfBytesLE (readSlice pb184 0 16) 0)) 0 8) 0 =
      word64OfBytesLE (readSlice u128 0 8) 0 := by
    rw [word64_readSlice0_of_leBytes128 pb184 (by omega)]
    dsimp only [pb184]; rw [List.append_assoc, word64_readSlice_append_left (by omega)]
  v2_term spqrStatesFromPb_ir_78; rw [hw0_pb]
  cases huc_c : v.uc with
  | none =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨hw0, rfl⟩; rw [hw0]; wp_br_t
    wp_steps; dsimp only [spqrStatesFromPb_ir_159]; wp_jump
    v2_forget hpb184P, (pbPtr + 8#64), h184 => hpb184u; v2_forget ha1400u, (allocaBase 0 + 1400#64), hu128_len => u1400
    v2_merge_u [hpb0 hpb184u hpbHi], pbPtr, [8, 184, 0x20] => hpbAll
    v2_merge_u [hg0 u1400], (allocaBase 0), [1400, 128] => hg0_1528
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.from_pb, huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm8_err_160 c v.sendingCt1 encCap _ _ enc48 physAvail slotsAvail h48 herr_pb (Nat.sub_le _ _) (Nat.sub_le _ _) rfl); v2_frame!
  | some u =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨r, hp, rfl, rfl⟩
    have hw0_eq : word64OfBytesLE (readSlice (r.bytes u) 0 8) 0 = BitVec.ofNat 64 r.capEs := by
      dsimp only [UcRaw.bytes]; simp only [List.append_assoc]; exact word64_readSlice_0_leBytes64 _ _
    rw [hw0_eq]; wp_br_false (addPState_eq_false_of_lt63 hp.ves.hc63)
    iApply (arm8_b79_check c v u r hp encCap pb184 enc48 hpb hmax hpa_ge hsa_ge huc_c h48 rfl); v2_frame!

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group4
