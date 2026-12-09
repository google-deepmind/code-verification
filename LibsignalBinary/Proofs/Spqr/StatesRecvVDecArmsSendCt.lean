/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
import GeneratedLean.VDec.SpqrStatesRecvDecomp
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers2
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics

/-!
# SPQR v1.6.0 `States::recv` VDec SendCt Arms (`StatesRecvVDecArmsSendCt`)

VDec proofs of:
- Arm 5 (`NoHeaderReceived`, tag `7`, `blk 44`),
- Arm 9 (`Ct1Acknowledged`, tag `11`, `blk 9`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendCt

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU8 ptsToU64 ptsToUninit
  bupd_intro ptsTo_append ptsToUninit_add
  sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_elim sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VDec.IR (Val)
open VDec.Lift (abiCallSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem States StatesResult Message MessagePayload spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrStatesRecvDecomp (spqrStatesRecvMachCFG spqrStatesRecvIR)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord MessageOwn ChunkOwn PolyDecoderOwn SortedSetSliceOwn
  AuthenticatorOwn SpqrByteVecOwn extMaxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn UnchunkedNoHeaderReceivedOwn UnchunkedHeaderReceivedOwn
  UnchunkedCt1SentOwn ChunkedCt2SampledOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts NoHdrRecvHdrResOwn noHdrRecvHdrChunkSpec
  Ct1AckRecvEkResOwn ct1AckRecvEkChunkSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn OptEpochSecretOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  pack_tagged_statesOwn pack_optEpochSecret_none
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound ptsToUninit_split2)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  statesRecvJtAtom_bytes_len statesRecvJtAtom_entry_eq statesRecvCalleeEnv
  epilogueStateBytes epilogueStateBytes_length
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split
  statesRecvResultOwn_err_epochOutOfRange
  ByteVecTail spqrByteVecOwn_unpack byteVecTail_zero byteVecTail_reclaim cap_eq_zero_of_bv
  ptsTo_bytes8_eq_u64 ptsTo_discarded_elim slice_append_contig
  relocatable_chunkedCt2SampledOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers (rustOrd64_eval)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecSliceHelpers2 (subPState_u8_ne_true)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3 (
  statesRecv_lift_spec epilogue_163_raw_ok blk104_err_ok
  addPState_eq_false_of_lt63 addPState_ne_true_of_lt63 open_spqrErrorOwn
  open_noHeaderReceivedOwn open_headerReceivedOwn open_ct1AcknowledgedOwn
  messageOwn_open_tag_ne
  leBytes64_word64OfBytesLE_eq_take_drop leBytes128_word128OfBytesLE_eq_readSlice
  epilogueStateBytes_take464_off epilogueStateBytes_take488_off epilogueStateBytes_take536_off
)

/-! ## 1. Arm 5 (`NoHeaderReceived`, tag `7`, `blk 44`) -/

set_option maxHeartbeats 1600000 in
/-- Arm 5 (`NoHeaderReceived`): `States::recv` via VDec (`blk 44`). -/
theorem arm_noHeaderReceived_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.noHeaderReceived s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.noHeaderReceived s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.noHeaderReceived s))
        (statesRecvSlotsNeed deps contracts (.noHeaderReceived s))
        (statesRecvStackNeed deps contracts)) := by
  refine statesRecv_lift_spec deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab
  dsimp only [statesRecvSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩
  subst x0 x1 x2
  have ⟨hab_nn, hab_al, hab_va⟩ := hab 0 4064 rfl
  have hab_bnd : (ab 0).toNat + 4064 ≤ 2 ^ 64 := by
    have : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  -- Unpack `StatesOwn (.noHeaderReceived s)` at `selfPtr` (`8 + 456 + 464 = 928`)
  dsimp only [StatesOwn]
  ir_exists tail464
  ir_pure_left ⟨_, htail464⟩
  ir_sep_apply (show (UnchunkedNoHeaderReceivedOwn m.Block (selfPtr + 8#64) .full s.uc ∗
      PolyDecoderOwn m.Block (selfPtr + 0x40#64) .full s.receiving_hdr) ⊢
      UnchunkedNoHeaderReceivedOwn m.Block (selfPtr + 8#64) .full s.uc ∗
      PolyDecoderOwn m.Block (selfPtr + 8#64 + 0x38#64) .full s.receiving_hdr by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl)
  ir_sep_apply (open_noHeaderReceivedOwn m.Block s (selfPtr + 8#64))
  ir_exists bs456
  ir_exists H456
  ir_pure_left ⟨hbs456_len, _hcap_self, hepoch_self, h456_rec⟩
  -- Shared state packer for returning `.noHeaderReceived s'` (`tag = 7`) from `bs.drop off0` (`456` B)
  have hpack_nhr : ∀ (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F)) (bs bs456' : List (BitVec 8)) (H : SepProp) (off0 : Nat)
      (hbs_len : off0 + 456 ≤ bs.length) (hbs456' : bs456'.length = 456)
      (hslice : List.take 456 (List.drop off0 bs) = bs456')
      (hrec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
        (ptsTo dst .full bs456' ∗ H ⊢
          UnchunkedNoHeaderReceivedOwn m.Block dst .full s'.uc ∗
          PolyDecoderOwn m.Block (dst + 0x38#64) .full s'.receiving_hdr))
      (p1 p34 p35 w400 w480 : BitVec 64) (b448 b496 b880 : List (BitVec 8)),
      b448.length = 32 → b496.length = 376 → b880.length = 16 →
      (ptsTo outPtr .full
        (epilogueStateBytes p1
          (word64OfBytesLE bs (off0 + 16)) (BitVec.zeroExtend 64 7#32)
          (word64OfBytesLE bs (off0 + 0)) (word64OfBytesLE bs (off0 + 24))
          (word64OfBytesLE bs (off0 + 48)) (word64OfBytesLE bs (off0 + 96))
          (word64OfBytesLE bs (off0 + 120)) p34 p35
          (word128OfBytesLE bs (off0 + 32)) (word128OfBytesLE bs (off0 + 56))
          (word128OfBytesLE bs (off0 + 80)) (word128OfBytesLE bs (off0 + 104))
          (word128OfBytesLE bs (off0 + 128)) (word128OfBytesLE bs (off0 + 144))
          (word128OfBytesLE bs (off0 + 160)) (word128OfBytesLE bs (off0 + 176))
          (word128OfBytesLE bs (off0 + 192)) (word128OfBytesLE bs (off0 + 208))
          (word128OfBytesLE bs (off0 + 224)) (word128OfBytesLE bs (off0 + 240))
          (word128OfBytesLE bs (off0 + 256)) (word128OfBytesLE bs (off0 + 272))
          (word128OfBytesLE bs (off0 + 288)) (word128OfBytesLE bs (off0 + 304))
          (word128OfBytesLE bs (off0 + 320)) (word128OfBytesLE bs (off0 + 336))
          (word128OfBytesLE bs (off0 + 352)) (word128OfBytesLE bs (off0 + 368))
          (word128OfBytesLE bs (off0 + 384)) (word128OfBytesLE bs (off0 + 400))
          (word128OfBytesLE bs (off0 + 416)) (word128OfBytesLE bs (off0 + 432))
          w400 (word64OfBytesLE bs (off0 + 72)) (word64OfBytesLE bs (off0 + 448))
          (word64OfBytesLE bs (off0 + 8)) w480 b448 b496 b880) ∗ H) ⊢
        StatesOwn m.Block outPtr .full (.noHeaderReceived s') := by
    intro s' bs bs456' H off0 hbs_len hbs456' hslice hrec p1 p34 p35 w400 w480 b448 b496 b880 hb448 hb496 hb880
    set stBytes := epilogueStateBytes p1
      (word64OfBytesLE bs (off0 + 16)) (BitVec.zeroExtend 64 7#32)
      (word64OfBytesLE bs (off0 + 0)) (word64OfBytesLE bs (off0 + 24))
      (word64OfBytesLE bs (off0 + 48)) (word64OfBytesLE bs (off0 + 96))
      (word64OfBytesLE bs (off0 + 120)) p34 p35
      (word128OfBytesLE bs (off0 + 32)) (word128OfBytesLE bs (off0 + 56))
      (word128OfBytesLE bs (off0 + 80)) (word128OfBytesLE bs (off0 + 104))
      (word128OfBytesLE bs (off0 + 128)) (word128OfBytesLE bs (off0 + 144))
      (word128OfBytesLE bs (off0 + 160)) (word128OfBytesLE bs (off0 + 176))
      (word128OfBytesLE bs (off0 + 192)) (word128OfBytesLE bs (off0 + 208))
      (word128OfBytesLE bs (off0 + 224)) (word128OfBytesLE bs (off0 + 240))
      (word128OfBytesLE bs (off0 + 256)) (word128OfBytesLE bs (off0 + 272))
      (word128OfBytesLE bs (off0 + 288)) (word128OfBytesLE bs (off0 + 304))
      (word128OfBytesLE bs (off0 + 320)) (word128OfBytesLE bs (off0 + 336))
      (word128OfBytesLE bs (off0 + 352)) (word128OfBytesLE bs (off0 + 368))
      (word128OfBytesLE bs (off0 + 384)) (word128OfBytesLE bs (off0 + 400))
      (word128OfBytesLE bs (off0 + 416)) (word128OfBytesLE bs (off0 + 432))
      w400 (word64OfBytesLE bs (off0 + 72)) (word64OfBytesLE bs (off0 + 448))
      (word64OfBytesLE bs (off0 + 8)) w480 b448 b496 b880
    have hst_len : stBytes.length = 928 :=
      epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 hb496 hb880
    have hst_pref : stBytes.take 464 = leBytes64 7#64 ++ bs456' := by
      have h0 := epilogueStateBytes_take464_off 7#64 p1 p34 p35 w400 w480 bs b448 b496 b880 off0 hbs_len
      rw [hslice] at h0
      simpa [stBytes] using h0
    refine pack_tagged_statesOwn m.Block outPtr 7#64 456 (.noHeaderReceived s') stBytes
      bs456' H hst_len (by omega) hbs456' hst_pref ?_
    dsimp only [StatesOwn]
    refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 456) stBytes))
    refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
    have h464 : BitVec.ofNat 64 (8 + 456) = 0x1d0#64 := by decide
    rw [h464]
    have hr := hrec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 456) (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr
    sep_rw [hr]
    sep_cancel
  -- `blk 0`: jump-table dispatch tag `7` → index `5` → `0x015a = 346` → `blk 44`
  have hjt : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 23 =
      pl.atomAddr statesRecvJtAtom.id := BitVec.add_zero _
  ir_enter
  ir_steps
  ir_load16_u32_slice_dq .discarded, (pl.atomAddr statesRecvJtAtom.id), 5, statesRecvJtAtom.bytes,
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hjt]; congr 1),
    (by rw [statesRecvJtAtom_bytes_len]; omega)
  rw [statesRecvJtAtom_entry_eq 5 (by omega)]
  ir_switch (346#64)
  -- `blk 44`: `memcpy(ab 0 + 2672, selfPtr + 8, 456)`, load `epoch` at `2720`, compare
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  ir_pure_left _
  ir_enter
  ir_alloca_split (ab 0) [2672, 456, 936]
  ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full bs456)) with rvMc44
  rotate_left 1
  · exact ⟨.full, bs456, rfl⟩
  · refine ⟨by simp [hbs456_len],
      add_ofNat_bound (ptr := ab 0) (n1 := 2672) (n2 := 456) (by omega),
      add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 456) (by omega)⟩
  ir_pure_left _
  ir_steps_all
  rw [hepoch_self]
  have hord := rustOrd64_eval msg.epoch s.uc.epoch
  simp only [AtomSep.logicalPState, hord]
  -- Shared closure for `blk 105 → blk 163` (unchanged `.noHeaderReceived s`)
  have hblk105_unchanged :
      ∀ (tailPost : List Val → SepProp) (w2 w3 : BitVec 64)
      (hr : States.recv K (.noHeaderReceived s) msg = .ok { key := none, state := .noHeaderReceived s }),
      VDec.IR.IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        (fun _ =>
          (∃ₛ physAfter slotsAfter,
            ⌜physAvail - statesRecvPhysNeed deps contracts (.noHeaderReceived s) ≤ physAfter ∧
              slotsAvail - statesRecvSlotsNeed deps contracts (.noHeaderReceived s) ≤ slotsAfter⌝ ∗
            StatesRecvResultOwn m.Block outPtr .full (States.recv K (.noHeaderReceived s) msg) ∗
            ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
            m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) ∗
          ptsToUninit (ab 0) 4064 ∗ AtomSep.emp)
        105
        [.i64 outPtr, .i64 s.uc.epoch, .i64 w2, .i64 w3]
        (ptsToUninit outPtr 960 ∗
          ptsToU64 selfPtr .full 7#64 ∗ ptsTo (selfPtr + 8#64) .full bs456 ∗
          ptsTo (selfPtr + 0x1d0#64) .full tail464 ∗ H456 ∗
          MessageOwn msgPtr dqMsg msg ∗
          ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
          ptsToUninit (ab 0) 2672 ∗
          ptsTo (ab 0 + 2672#64) .full bs456 ∗
          ptsToUninit (ab 0 + 3128#64) 936)
        (tailPost := tailPost) := by
    intro tailPost w2 w3 hr
    rw [hr]
    ir_enter
    ir_alloca_split (ab 0) [400, 8, 8, 8, 8, 16, 32, 8, 8, 376, 8, 16, 1776]
    ir_steps_all
    ir_undef _u64
    ir_alloca_reclaim selfPtr 928 [8, 456, 464]
    ir_alloca_reclaim (ab 0 + 896#64) 3168 [1776, 456, 936]
    ir_materialize_uninit (ab 0 + 400#64) b400 hb400
    ir_materialize_uninit (ab 0 + 432#64) b432 hb432
    ir_materialize_uninit (ab 0 + 448#64) b448 hb448
    ir_materialize_uninit (ab 0 + 480#64) b480 hb480
    ir_materialize_uninit (ab 0 + 496#64) b496 hb496
    ir_materialize_uninit (ab 0 + 880#64) b880 hb880
    ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 400#64) b400 hb400]
    ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
    refine VDec.IR.IRReaches.conseq ?_
      (epilogue_163_raw_ok deps contracts ab hab _ _
        (ptsToUninit selfPtr 928 ∗ H456 ∗ MessageOwn msgPtr dqMsg msg ∗
          ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
        outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (word64OfBytesLE b400 0) (word64OfBytesLE bs456 72)
        (word64OfBytesLE bs456 448) (word64OfBytesLE bs456 8)
        (word64OfBytesLE b480 0) b432 b448 b496 b880
        hout_bnd hb432 hb448 hb496 hb880 ?_)
    · simp only [BitVec.ofNat_eq_ofNat]
      sep_cancel
    · refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl))
      have hstate : ∀ (p34 p35 : BitVec 64),
          (ptsTo outPtr .full
            (epilogueStateBytes _u64
              (word64OfBytesLE bs456 16) (BitVec.zeroExtend 64 7#32)
              (word64OfBytesLE bs456 0) (word64OfBytesLE bs456 24)
              s.uc.epoch (word64OfBytesLE bs456 96)
              (word64OfBytesLE bs456 120) p34 p35
              (word128OfBytesLE bs456 32) (word128OfBytesLE bs456 56)
              (word128OfBytesLE bs456 80) (word128OfBytesLE bs456 104)
              (word128OfBytesLE bs456 128) (word128OfBytesLE bs456 144)
              (word128OfBytesLE bs456 160) (word128OfBytesLE bs456 176)
              (word128OfBytesLE bs456 192) (word128OfBytesLE bs456 208)
              (word128OfBytesLE bs456 224) (word128OfBytesLE bs456 240)
              (word128OfBytesLE bs456 256) (word128OfBytesLE bs456 272)
              (word128OfBytesLE bs456 288) (word128OfBytesLE bs456 304)
              (word128OfBytesLE bs456 320) (word128OfBytesLE bs456 336)
              (word128OfBytesLE bs456 352) (word128OfBytesLE bs456 368)
              (word128OfBytesLE bs456 384) (word128OfBytesLE bs456 400)
              (word128OfBytesLE bs456 416) (word128OfBytesLE bs456 432)
              (word64OfBytesLE b400 0) (word64OfBytesLE bs456 72)
              (word64OfBytesLE bs456 448) (word64OfBytesLE bs456 8)
              (word64OfBytesLE b480 0) b448 b496 b880) ∗ H456) ⊢
            StatesOwn m.Block outPtr .full (.noHeaderReceived s) := fun p34 p35 => by
        have h := hpack_nhr s bs456 bs456 H456 0 (by omega) hbs456_len
          (by simp [hbs456_len]) h456_rec _u64 p34 p35
          (word64OfBytesLE b400 0) (word64OfBytesLE b480 0) b448 b496 b880 hb448 hb496 hb880
        simpa only [Nat.zero_add, hepoch_self] using h
      have hopt : ∀ (w35 : BitVec 64),
          ptsTo (outPtr + 0x3a0#64) .full (leBytes64 18446744073709551615#64 ++ (leBytes64 w35 ++ b432)) ⊢
            OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none := fun w35 =>
        pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) w35 b432
          (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
      dsimp only [StatesRecvResultOwn]
      set optBytes := leBytes64 18446744073709551615#64 ++ (leBytes64 w3 ++ b432)
      refine Entails.trans (sepConj_mono_right _ (by sep_perm :
          (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit (ab 0) 4064 ∗
            ptsToUninit selfPtr 928 ∗ H456 ∗ MessageOwn msgPtr dqMsg msg ∗
            ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) ⊢
          (H456 ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit selfPtr 928 ∗
            MessageOwn msgPtr dqMsg msg ∗
            ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064))) ?_
      rw [← sepConj_assoc]
      refine Entails.trans (sepConj_mono_left _ (hstate _ _)) ?_
      sep_rw [hopt w3, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
      sep_cancel
  -- Branch on `msg.epoch == s.uc.epoch`
  by_cases heq : msg.epoch = s.uc.epoch
  · -- `msg.epoch = s.uc.epoch` → `blk 102`
    have hcmp_eq :
        (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
         else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 0#32 := by
      rw [heq]; simp
    rw [hcmp_eq]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    cases hpay : msg.payload with
    | hdr c =>
      -- `blk 102` (`tag = 1#8`) → `blk 103`
      dsimp only [MessagePayloadOwn]
      ir_exists p0
      ir_exists p1
      ir_pure_left ⟨hp0, hp1⟩
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_unfold : States.recv K (.noHeaderReceived s) msg =
          match s.recv_hdr_chunk msg.epoch c with
          | .error e => .error e
          | .ok (.stillReceiving s') => .ok { key := none, state := .noHeaderReceived s' }
          | .ok (.done hr) => .ok { key := none, state := .headerReceived hr } := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch]
        simp only [hgt_f, hlt_f, hpay, ↓reduceIte, Bind.bind, Except.bind]
        cases s.recv_hdr_chunk msg.epoch c with
        | error e => rfl
        | ok r => cases r with | stillReceiving _ => rfl | done _ => rfl
      have hnp_inner : !(s.recv_hdr_chunk msg.epoch c).isPanic = true := by
        rw [hrecv_unfold] at hnp
        cases h0 : s.recv_hdr_chunk msg.epoch c with
        | error e => rw [h0] at hnp; exact hnp
        | ok _ => rfl
      have hmsg_close :
          (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗
           ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
           ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ MessageOwn msgPtr dqMsg msg := by
        dsimp only [MessageOwn]; rw [hpay]
        refine pure_sepConj_intro_left hmsg_bnd ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p0))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
        refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hp0, hp1⟩ Entails.rfl))
        sep_perm
      -- `blk 103`: `memcpy(ab 0 + 896, selfPtr + 8, 456)`, call `sym 20` (`noHdrRecvHdrChunkSpec`)
      ir_enter
      ir_alloca_reclaim (ab 0) 4064 [2672, 456, 936]
      ir_alloca_split (ab 0) [400, 8, 8, 8, 8, 464, 456, 424, 480, 1808]
      ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full bs456)) with rvMc103
      rotate_left 1
      · exact ⟨.full, bs456, rfl⟩
      · refine ⟨by simp [hbs456_len],
          add_ofNat_bound (ptr := ab 0) (n1 := 896) (n2 := 456) (by omega),
          add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 456) (by omega)⟩
      ir_pure_left _
      ir_steps
      ir_sep_apply (h456_rec (ab 0 + 896#64) (add_ofNat_bound (ptr := ab 0) (n1 := 896) (n2 := 456) (by omega)))
      ir_call (abiCallSpec 4 0 (noHdrRecvHdrChunkSpec F m.Heap m.Block
          (ab 0 + 1776#64) (ab 0 + 896#64) (msgPtr + 10#64) dqMsg s msg.epoch c
          physAvail slotsAvail (contracts.noHdrPN s) (contracts.noHdrSlN s) contracts.noHdrSN))
      rotate_left 1
      · exact ⟨ab 0 + 1776#64, ab 0 + 896#64, msgPtr + 10#64, dqMsg, s, msg.epoch, c, physAvail, slotsAvail, rfl⟩
      · simp only [statesRecvPhysNeed, statesRecvSlotsNeed, StatesWf] at hphys hslots hwf
        refine ⟨rfl, rfl, rfl, rfl, hnp_inner, hwf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        · exact add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 0x1e0) (by omega)
        · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        · exact add_ofNat_bound (ptr := ab 0) (n1 := 896) (n2 := 0x1c8) (by omega)
        · exact add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega)
        · omega
        · omega
      ir_exists physAfter
      ir_exists slotsAfter
      ir_pure_left ⟨hpa, hsa⟩
      rw [hrecv_unfold]
      cases hres : s.recv_hdr_chunk msg.epoch c with
      | error e =>
        cases e with
        | panic p =>
          rw [hres] at hnp_inner
          simp [StatesResult.isPanic, CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp_inner
        | err err =>
          dsimp only [NoHdrRecvHdrResOwn]
          ir_exists tail448
          ir_pure_left ⟨_, htail448⟩
          ir_sep_apply (open_spqrErrorOwn (ab 0 + 1776#64 + 8#64) err)
          simp only [BitVec.add_assoc]
          ir_exists w0; ir_exists w1; ir_exists w2; ir_exists Rerr
          ir_pure_left hpackErr
          ir_steps
          refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          ir_alloca_reclaim selfPtr 928 [8, 456, 464]
          ir_alloca_reclaim (ab 0) 424 [400, 8, 8, 8]
          ir_alloca_reclaim (ab 0 + 432#64) 3632 [464, 456, 424, 8, 8, 8, 8, 448, 1808]
          refine VDec.IR.IRReaches.conseq ?_
            (blk104_err_ok deps contracts ab _ _
              (ptsToUninit selfPtr 928 ∗
                ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗
                ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal)
              outPtr w0 w1 w2 err hout_bnd Rerr
              (by simpa only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using
                hpackErr (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega))) ?_)
          · simp only [BitVec.ofNat_eq_ofNat]
            sep_cancel
          · refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAfter))
            have hpa' : physAvail - statesRecvPhysNeed deps contracts (.noHeaderReceived s) ≤ physAfter := by
              simp only [statesRecvPhysNeed]; omega
            have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.noHeaderReceived s) ≤ slotsAfter := by
              simp only [statesRecvSlotsNeed]; omega
            refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
            sep_rw [hmsg_close, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
            sep_cancel
      | ok res =>
        cases res with
        | stillReceiving s' =>
          dsimp only [NoHdrRecvHdrResOwn]
          ir_exists tail16
          ir_pure_left ⟨_, htail16, _⟩
          ir_sep_apply (show (UnchunkedNoHeaderReceivedOwn m.Block (ab 0 + 1776#64 + 8#64) .full s'.uc ∗
              PolyDecoderOwn m.Block (ab 0 + 1776#64 + 0x40#64) .full s'.receiving_hdr) ⊢
              UnchunkedNoHeaderReceivedOwn m.Block (ab 0 + 1784#64) .full s'.uc ∗
              PolyDecoderOwn m.Block (ab 0 + 1784#64 + 0x38#64) .full s'.receiving_hdr by
            simp only [BitVec.add_assoc]; exact Entails.rfl)
          ir_sep_apply (open_noHeaderReceivedOwn m.Block s' (ab 0 + 1784#64))
          ir_exists bs456'; ir_exists H456'
          ir_pure_left ⟨hbs456'_len, _hcap', _hep', h456'_rec⟩
          let bs480 := leBytes64 vecNoneNicheWord ++ (bs456' ++ tail16)
          have hbs480_len : bs480.length = 480 := by simp [bs480, hbs456'_len, htail16]
          have hjoin480 :
              (ptsToU64 (ab 0 + 1776#64) .full vecNoneNicheWord ∗
                ptsTo (ab 0 + 1784#64) .full bs456' ∗
                ptsTo (ab 0 + 1776#64 + 0x1d0#64) .full tail16) ⊢
              ptsTo (ab 0 + 1776#64) .full bs480 := by
            dsimp only [bs480]
            rw [ptsTo_append (by simp [hbs456'_len, htail16]),
                ptsTo_append (by simp [hbs456'_len, htail16])]
            have h8 : BitVec.ofNat 64 (leBytes64 vecNoneNicheWord).length = 8#64 := by decide
            have h456 : BitVec.ofNat 64 bs456'.length = 456#64 := by rw [hbs456'_len]
            rw [h8, h456]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            change _ ⊢ ptsToU64 (ab 0 + 1776#64) .full vecNoneNicheWord ∗ _
            sep_perm
          ir_sep_apply hjoin480
          ir_steps_all
          have hw0 : word64OfBytesLE bs480 0 = vecNoneNicheWord := by
            rw [← VDec.IR.word64OfBytesLE_readSlice bs480 0]
            have htk : AtomSep.Pure.readSlice bs480 0 8 = leBytes64 vecNoneNicheWord := by
              dsimp only [bs480, AtomSep.Pure.readSlice]; exact List.take_left' (by simp)
            rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
          rw [hw0]
          refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          -- `blk 132`: `vecNoneNicheWord + 1 == 0` → `blk 162 → blk 163`
          ir_enter; ir_steps_all
          refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          ir_enter; ir_steps_all
          ir_undef _u64
          ir_alloca_reclaim selfPtr 928 [8, 456, 464]
          ir_alloca_reclaim (ab 0 + 896#64) 3168 [456, 424, 480, 1808]
          ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8, 16]
          ir_materialize_uninit (ab 0 + 432#64) b432 hb432
          ir_materialize_uninit (ab 0 + 448#64) b448 hb448
          ir_materialize_uninit (ab 0 + 480#64) b480 hb480
          ir_materialize_uninit (ab 0 + 496#64) b496 hb496
          ir_materialize_uninit (ab 0 + 880#64) b880 hb880
          ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
          refine VDec.IR.IRReaches.conseq ?_
            (epilogue_163_raw_ok deps contracts ab hab _ _
              (ptsToUninit selfPtr 928 ∗ H456' ∗
                ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗
                ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal)
              outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (word64OfBytesLE bs480 456) (word64OfBytesLE bs480 80)
              (word64OfBytesLE bs480 456) (word64OfBytesLE bs480 16)
              (word64OfBytesLE b480 0) b432 b448 b496 b880
              hout_bnd hb432 hb448 hb496 hb880 ?_)
          · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
            sep_cancel
          · refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAfter))
            have hpa' : physAvail - statesRecvPhysNeed deps contracts (.noHeaderReceived s) ≤ physAfter := by
              simp only [statesRecvPhysNeed]; omega
            have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.noHeaderReceived s) ≤ slotsAfter := by
              simp only [statesRecvSlotsNeed]; omega
            refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
            have hnhr_sl : List.take 456 (List.drop 8 bs480) = bs456' := by
              dsimp only [bs480]
              rw [List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append,
                  show 8 - (leBytes64 vecNoneNicheWord).length = 0 by simp, List.drop_zero]
              exact List.take_left' (by omega)
            have hstate : ∀ p34 p35 : BitVec 64,
                (ptsTo outPtr .full
                  (epilogueStateBytes _u64
                    (word64OfBytesLE bs480 (8 + 16)) (BitVec.zeroExtend 64 7#32)
                    (word64OfBytesLE bs480 (8 + 0)) (word64OfBytesLE bs480 (8 + 24))
                    (word64OfBytesLE bs480 (8 + 48)) (word64OfBytesLE bs480 (8 + 96))
                    (word64OfBytesLE bs480 (8 + 120)) p34 p35
                    (word128OfBytesLE bs480 (8 + 32)) (word128OfBytesLE bs480 (8 + 56))
                    (word128OfBytesLE bs480 (8 + 80)) (word128OfBytesLE bs480 (8 + 104))
                    (word128OfBytesLE bs480 (8 + 128)) (word128OfBytesLE bs480 (8 + 144))
                    (word128OfBytesLE bs480 (8 + 160)) (word128OfBytesLE bs480 (8 + 176))
                    (word128OfBytesLE bs480 (8 + 192)) (word128OfBytesLE bs480 (8 + 208))
                    (word128OfBytesLE bs480 (8 + 224)) (word128OfBytesLE bs480 (8 + 240))
                    (word128OfBytesLE bs480 (8 + 256)) (word128OfBytesLE bs480 (8 + 272))
                    (word128OfBytesLE bs480 (8 + 288)) (word128OfBytesLE bs480 (8 + 304))
                    (word128OfBytesLE bs480 (8 + 320)) (word128OfBytesLE bs480 (8 + 336))
                    (word128OfBytesLE bs480 (8 + 352)) (word128OfBytesLE bs480 (8 + 368))
                    (word128OfBytesLE bs480 (8 + 384)) (word128OfBytesLE bs480 (8 + 400))
                    (word128OfBytesLE bs480 (8 + 416)) (word128OfBytesLE bs480 (8 + 432))
                    (word64OfBytesLE bs480 456) (word64OfBytesLE bs480 (8 + 72))
                    (word64OfBytesLE bs480 (8 + 448)) (word64OfBytesLE bs480 (8 + 8))
                    (word64OfBytesLE b480 0) b448 b496 b880) ∗ H456') ⊢
                  StatesOwn m.Block outPtr .full (.noHeaderReceived s') := fun p34 p35 =>
              hpack_nhr s' bs480 bs456' H456' 8 (by omega) hbs456'_len hnhr_sl h456'_rec
                _u64 p34 p35 (word64OfBytesLE bs480 456) (word64OfBytesLE b480 0) b448 b496 b880 hb448 hb496 hb880
            have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) vecNoneNicheWord b432
              (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
            dsimp only [StatesRecvResultOwn]
            set optBytes := leBytes64 18446744073709551615#64 ++ (leBytes64 vecNoneNicheWord ++ b432)
            refine Entails.trans (sepConj_mono_right _ (by sep_perm :
                (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit (ab 0) 4064 ∗
                  ptsToUninit selfPtr 928 ∗ H456' ∗
                  ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗
                  ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                  ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                  ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                  m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) ⊢
                (H456' ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit selfPtr 928 ∗
                  (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗
                   ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                   ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗
                  ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                  m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064))) ?_
            rw [← sepConj_assoc]
            refine Entails.trans (sepConj_mono_left _ (hstate _ _)) ?_
            sep_rw [hopt, hmsg_close, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
            sep_cancel
        | done hr =>
          dsimp only [NoHdrRecvHdrResOwn]
          ir_pure_left ⟨_, _⟩
          ir_sep_apply (open_headerReceivedOwn m.Block hr (ab 0 + 1776#64))
          ir_exists bs480; ir_exists H480
          ir_pure_left ⟨hbs480_len, hcap_hr, h480_rec⟩
          ir_steps_all
          have hne_m2 := addPState_ne_true_of_lt63 (word64OfBytesLE bs480 0) hcap_hr 2#64 (by decide) (by decide)
          refine ⟨fun _ => ?_, fun h => absurd h (by rw [hne_m2]; decide)⟩
          -- `blk 132`: `rkCap + 1 ≠ 0` → `blk 133`
          ir_enter; ir_steps_all
          have hne_m1 := addPState_eq_false_of_lt63 (word64OfBytesLE bs480 0) hcap_hr 1#64 (by decide) (by decide)
          refine ⟨fun h => absurd h (by rw [hne_m1]; decide), fun _ => ?_⟩
          -- `blk 133`: check `LogFilterOff` (`logVal < 3`) → `blk 167 → blk 168 → blk 72 → blk 163`
          have _hlog_sym : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 24 =
              pl.symAddr extMaxLogLevelFilterSym := rfl
          ir_sep_apply (show LogFilterOff pl dqLog logVal ⊢
            ⌜logVal.toNat ≤ 1⌝ ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal from Entails.rfl)
          ir_pure_left hlog_le
          ir_enter; ir_steps_all
          have hcc_log : Arm64.ConditionHolds .CC (AtomSep.subPState logVal 3#64) = true := by
            have hcases : logVal = 0#64 ∨ logVal = 1#64 := by
              cases h0 : logVal.toNat with
              | zero => left; exact BitVec.eq_of_toNat_eq (by simpa using h0)
              | succ k => right; exact BitVec.eq_of_toNat_eq (by simp; omega)
            rcases hcases with rfl | rfl <;> decide
          refine ⟨fun _ => ?_, fun h => absurd hcc_log (by rw [h]; decide)⟩
          ir_enter; ir_steps_all
          ir_enter; ir_steps_all
          ir_undef _u64
          ir_enter; ir_steps_all
          ir_alloca_reclaim selfPtr 928 [8, 456, 464]
          ir_alloca_reclaim (ab 0 + 896#64) 3168 [456, 424, 480, 1808]
          ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8, 16]
          ir_materialize_uninit (ab 0 + 432#64) b432 hb432
          ir_materialize_uninit (ab 0 + 448#64) b448 hb448
          ir_materialize_uninit (ab 0 + 480#64) b480 hb480
          ir_materialize_uninit (ab 0 + 496#64) b496 hb496
          ir_materialize_uninit (ab 0 + 880#64) b880 hb880
          ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
          refine VDec.IR.IRReaches.conseq ?_
            (epilogue_163_raw_ok deps contracts ab hab _ _
              (ptsToUninit selfPtr 928 ∗ H480 ∗
                ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗
                ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
              outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (word64OfBytesLE bs480 456) (word64OfBytesLE bs480 72)
              (word64OfBytesLE bs480 448) (word64OfBytesLE bs480 8)
              (word64OfBytesLE b480 0) b432 b448 b496 b880
              hout_bnd hb432 hb448 hb496 hb880 ?_)
          · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
            sep_cancel
          · refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAfter))
            have hpa' : physAvail - statesRecvPhysNeed deps contracts (.noHeaderReceived s) ≤ physAfter := by
              simp only [statesRecvPhysNeed]; omega
            have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.noHeaderReceived s) ≤ slotsAfter := by
              simp only [statesRecvSlotsNeed]; omega
            refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
            have hstate : ∀ (w0 : BitVec 64),
                (ptsTo outPtr .full
                  (epilogueStateBytes w0
                    (word64OfBytesLE bs480 16) (BitVec.zeroExtend 64 8#32)
                    (word64OfBytesLE bs480 0) (word64OfBytesLE bs480 24)
                    (word64OfBytesLE bs480 48) (word64OfBytesLE bs480 96)
                    (word64OfBytesLE bs480 120)
                    (word64OfBytesLE bs480 464) (word64OfBytesLE bs480 472)
                    (word128OfBytesLE bs480 32) (word128OfBytesLE bs480 56)
                    (word128OfBytesLE bs480 80) (word128OfBytesLE bs480 104)
                    (word128OfBytesLE bs480 128) (word128OfBytesLE bs480 144)
                    (word128OfBytesLE bs480 160) (word128OfBytesLE bs480 176)
                    (word128OfBytesLE bs480 192) (word128OfBytesLE bs480 208)
                    (word128OfBytesLE bs480 224) (word128OfBytesLE bs480 240)
                    (word128OfBytesLE bs480 256) (word128OfBytesLE bs480 272)
                    (word128OfBytesLE bs480 288) (word128OfBytesLE bs480 304)
                    (word128OfBytesLE bs480 320) (word128OfBytesLE bs480 336)
                    (word128OfBytesLE bs480 352) (word128OfBytesLE bs480 368)
                    (word128OfBytesLE bs480 384) (word128OfBytesLE bs480 400)
                    (word128OfBytesLE bs480 416) (word128OfBytesLE bs480 432)
                    (word64OfBytesLE bs480 456) (word64OfBytesLE bs480 72)
                    (word64OfBytesLE bs480 448) (word64OfBytesLE bs480 8)
                    (word64OfBytesLE b480 0) b448 b496 b880) ∗ H480) ⊢
                  StatesOwn m.Block outPtr .full (.headerReceived hr) := by
              intro w0
              set stBytes := epilogueStateBytes w0
                (word64OfBytesLE bs480 16) (BitVec.zeroExtend 64 8#32)
                (word64OfBytesLE bs480 0) (word64OfBytesLE bs480 24)
                (word64OfBytesLE bs480 48) (word64OfBytesLE bs480 96)
                (word64OfBytesLE bs480 120)
                (word64OfBytesLE bs480 464) (word64OfBytesLE bs480 472)
                (word128OfBytesLE bs480 32) (word128OfBytesLE bs480 56)
                (word128OfBytesLE bs480 80) (word128OfBytesLE bs480 104)
                (word128OfBytesLE bs480 128) (word128OfBytesLE bs480 144)
                (word128OfBytesLE bs480 160) (word128OfBytesLE bs480 176)
                (word128OfBytesLE bs480 192) (word128OfBytesLE bs480 208)
                (word128OfBytesLE bs480 224) (word128OfBytesLE bs480 240)
                (word128OfBytesLE bs480 256) (word128OfBytesLE bs480 272)
                (word128OfBytesLE bs480 288) (word128OfBytesLE bs480 304)
                (word128OfBytesLE bs480 320) (word128OfBytesLE bs480 336)
                (word128OfBytesLE bs480 352) (word128OfBytesLE bs480 368)
                (word128OfBytesLE bs480 384) (word128OfBytesLE bs480 400)
                (word128OfBytesLE bs480 416) (word128OfBytesLE bs480 432)
                (word64OfBytesLE bs480 456) (word64OfBytesLE bs480 72)
                (word64OfBytesLE bs480 448) (word64OfBytesLE bs480 8)
                (word64OfBytesLE b480 0) b448 b496 b880
              have hst_len : stBytes.length = 928 :=
                epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 hb496 hb880
              have hst_pref : stBytes.take 488 = leBytes64 8#64 ++ bs480 := by
                have h0 := epilogueStateBytes_take488_off 8#64 w0 (word64OfBytesLE b480 0) bs480 b448 b496 b880 0 (by omega)
                simp only [Nat.zero_add, List.drop_zero, List.take_of_length_le (by omega : bs480.length ≤ 480)] at h0
                simpa [stBytes] using h0
              refine pack_tagged_statesOwn m.Block outPtr 8#64 480 (.headerReceived hr) stBytes
                bs480 H480 hst_len (by omega) hbs480_len hst_pref ?_
              dsimp only [StatesOwn]
              refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 480) stBytes))
              refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
              have h488 : BitVec.ofNat 64 (8 + 480) = 0x1e8#64 := by decide
              rw [h488]
              have hrec := h480_rec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 480) (by omega))
              simp only [BitVec.add_assoc] at hrec
              sep_rw [hrec]
              sep_cancel
            have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) (word64OfBytesLE bs480 472) b432
              (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
            have hlog_repack :
                ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢ LogFilterOff pl dqLog logVal :=
              pure_sepConj_intro_left hlog_le Entails.rfl
            dsimp only [StatesRecvResultOwn]
            set optBytes := leBytes64 18446744073709551615#64 ++ (leBytes64 (word64OfBytesLE bs480 472) ++ b432)
            refine Entails.trans (sepConj_mono_right _ (by sep_perm :
                (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit (ab 0) 4064 ∗
                  ptsToUninit selfPtr 928 ∗ H480 ∗
                  ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗
                  ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                  ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                  ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                  m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal) ⊢
                (H480 ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit selfPtr 928 ∗
                  (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗
                   ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                   ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗
                  ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                  m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
                  ptsToUninit (ab 0) 4064))) ?_
            rw [← sepConj_assoc]
            refine Entails.trans (sepConj_mono_left _ (hstate _u64)) ?_
            sep_rw [hopt, hmsg_close, hlog_repack,
              ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
            sep_cancel
    | none | ek _ | ekCt1Ack _ | ct1Ack _ | ct1 _ | ct2 _ =>
      -- Non-`.hdr` payload (`tag ≠ 1#8`): `blk 102 → blk 105 → blk 163`
      rw [← hpay]
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_sep_apply (messageOwn_open_tag_ne msgPtr dqMsg msg (fun t => t ≠ 1#8) (by rw [hpay]; dsimp only; decide))
      ir_exists mtag; ir_exists Rmsg
      ir_pure_left ⟨hmtag_ne, hmtag_close⟩
      ir_enter; ir_steps
      have hne : Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.zeroExtend 32 mtag) 1#32) = true :=
        subPState_u8_ne_true mtag 1#8 hmtag_ne
      refine ⟨fun _ => ?_, fun h => absurd h (by rw [hne]; decide)⟩
      ir_sep_apply hmtag_close
      have hr : States.recv K (.noHeaderReceived s) msg = .ok { key := none, state := .noHeaderReceived s } := by
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch]
        simp only [hgt_f, hlt_f, hpay, ↓reduceIte]
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hblk105_unchanged _ _ _ hr)
  · -- `msg.epoch ≠ s.uc.epoch` → `blk 45`
    by_cases hlt : msg.epoch.toNat < s.uc.epoch.toNat
    · -- `msg.epoch < s.uc.epoch` → `blk 45` (`255 - 1 ≠ 0`) → `blk 105 → blk 163`
      have hcmp_lt :
          (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
           else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 255#32 := by
        simp [hlt]
      rw [hcmp_lt]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hr : States.recv K (.noHeaderReceived s) msg = .ok { key := none, state := .noHeaderReceived s } := by
        have hlt_bv : msg.epoch < s.uc.epoch := by simp [BitVec.lt_def, hlt]
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by simp [BitVec.lt_def]; omega
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch]
        simp only [hgt_f, hlt_bv, ↓reduceIte]
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hblk105_unchanged _ _ _ hr)
    · -- `msg.epoch > s.uc.epoch` → `blk 45` (`1 - 1 = 0`) → `blk 46..50 → 166`
      have hcmp_gt :
          (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
           else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 1#32 := by
        simp [hlt, heq]
      rw [hcmp_gt]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hgt_bv : msg.epoch > s.uc.epoch := by
        have hne_nat : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        simp [BitVec.lt_def]; omega
      have hr : States.recv K (.noHeaderReceived s) msg = .error (.err (.epochOutOfRange msg.epoch)) := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch]
        simp only [hgt_bv, ↓reduceIte]
      rw [hr]
      -- `blk 46`: reopen `bs456` at `ab 0 + 2672` into `UnchunkedNoHeaderReceivedOwn ∗ PolyDecoderOwn`, drop rk, mk, sortedSet
      ir_alloca_reclaim selfPtr 928 [8, 456, 464]
      ir_sep_apply (h456_rec (ab 0 + 2672#64) (add_ofNat_bound (ptr := ab 0) (n1 := 2672) (n2 := 456) (by omega)))
      dsimp only [UnchunkedNoHeaderReceivedOwn, AuthenticatorOwn, PolyDecoderOwn]
      ir_pure_left _
      ir_exists decPad
      ir_pure_left ⟨_, hdec_pts16, _, hdec_pad7⟩
      ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 2672#64) s.uc.auth.rootKey)
      ir_exists rkCap; ir_exists rkPtr
      ir_pure_left ⟨_, hrk_le, hrk_cap, hrk_nn, _⟩
      ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 2672#64 + 0x18#64) s.uc.auth.macKey)
      ir_exists mkCap; ir_exists mkPtr
      ir_pure_left ⟨_, hmk_le, hmk_cap, hmk_nn, _⟩
      simp only [BitVec.add_assoc]
      ir_enter
      ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
      ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
      ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
      ir_materialize_uninit (outPtr + 32#64) tail928 htail928
      ir_steps
      have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
        pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
      have h4 : BitVec.truncate 8 4#32 = 4#8 := by decide
      let tailPost46 : List Val → SepProp := fun _ =>
        ∃ₛ physAfter slotsAfter,
          ⌜physAvail - statesRecvPhysNeed deps contracts (.noHeaderReceived s) ≤ physAfter ∧
            slotsAvail - statesRecvSlotsNeed deps contracts (.noHeaderReceived s) ≤ slotsAfter⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
          ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
          m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal
      let post46 : List Val → SepProp := fun rv =>
        tailPost46 rv ∗ ptsToUninit (ab 0) 4064 ∗ AtomSep.emp
      -- Factor `blk 50 → blk 166`: drop `SortedSetSliceOwn` at `ab 0 + 2728`
      have hblk50 :
          VDec.IR.IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
            post46 50 []
            (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
              ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
              SortedSetSliceOwn m.Block (ab 0 + 2728#64) .full s.receiving_hdr.pts ∗
              ptsToUninit (ab 0) 2728 ∗ ptsToUninit (ab 0 + 3112#64) 952 ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
            (tailPost := tailPost46) := by
        ir_enter
        ir_call (abiCallSpec 1 0
          (dropGlueSpec m.Heap (ab 0 + 2728#64) 0x180
            (SortedSetSliceOwn m.Block (ab 0 + 2728#64) .full s.receiving_hdr.pts)
            physAvail slotsAvail deps.dropSortedSet16SN))
        rotate_left 1
        · exact ⟨ab 0 + 2728#64, s.receiving_hdr.pts, physAvail, slotsAvail, hdec_pts16, rfl⟩
        · exact ⟨rfl, add_ofNat_bound (ptr := ab 0) (n1 := 2728) (n2 := 0x180) (by omega)⟩
        ir_exists physAfter
        ir_pure_left hpa
        ir_steps
        ir_alloca_reclaim (ab 0) 4064 [2728, 384, 952]
        ir_enter
        dsimp only [post46, tailPost46]
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
        refine Entails.trans ?_ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ Entails.rfl))
        sep_cancel
      -- Factor `blk 48 → 49/50`: optional free of `mkPtr`
      have hblk48 :
          VDec.IR.IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
            post46 48 []
            (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
              ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
              ptsToU64 (ab 0 + 2696#64) .full (BitVec.ofNat 64 mkCap) ∗
              ptsToU64 (ab 0 + 2704#64) .full mkPtr ∗
              ptsTo mkPtr .full s.uc.auth.macKey ∗ ByteVecTail m.Block mkCap mkPtr s.uc.auth.macKey.length ∗
              SortedSetSliceOwn m.Block (ab 0 + 2728#64) .full s.receiving_hdr.pts ∗
              ptsToUninit (ab 0) 2696 ∗ ptsToUninit (ab 0 + 2712#64) 16 ∗ ptsToUninit (ab 0 + 3112#64) 952 ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
            (tailPost := tailPost46) := by
        ir_enter; ir_steps
        ir_branch_bv hmk0
        · have hz : mkCap = 0 := cap_eq_zero_of_bv hmk_cap (beq_iff_eq.mp hmk0)
          subst hz
          ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := mkPtr) hmk_le)
          ir_alloca_reclaim (ab 0) 2728 [2696, 8, 8, 16]
          exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk50
        · have hnz : mkCap ≠ 0 := fun h => by subst h; simp at hmk0
          ir_sep_apply (byteVecTail_reclaim m hnz hmk_le hmk_cap)
          ir_enter; ir_steps
          ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block mkPtr mkCap physAvail slotsAvail deps.deallocSN))
          rotate_left 1
          · exact ⟨mkPtr, mkCap, physAvail, slotsAvail, rfl⟩
          ir_steps
          ir_alloca_reclaim (ab 0) 2728 [2696, 8, 8, 16]
          exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk50
      -- `blk 46 → 47/48`: optional free of `rkPtr`
      ir_branch_bv hrk0
      · have hz : rkCap = 0 := cap_eq_zero_of_bv hrk_cap (beq_iff_eq.mp hrk0)
        subst hz
        ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := rkPtr) hrk_le)
        ir_alloca_reclaim (ab 0) 2696 [2672, 8, 8, 8]
        ir_alloca_reclaim (ab 0 + 2712#64) 16 [8, 8]
        ir_alloca_reclaim (ab 0 + 3112#64) 952 [8, 1, 7, 936]
        refine VDec.IR.IRReaches.conseq ?_ hblk48
        simp only [BitVec.ofNat_eq_ofNat, h4]
        dsimp only [vecNoneNicheWord] at herr_pack
        sep_rw [herr_pack, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
        sep_cancel
      · have hnz : rkCap ≠ 0 := fun h => by subst h; simp at hrk0
        ir_sep_apply (byteVecTail_reclaim m hnz hrk_le hrk_cap)
        ir_enter; ir_steps
        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block rkPtr rkCap physAvail slotsAvail deps.deallocSN))
        rotate_left 1
        · exact ⟨rkPtr, rkCap, physAvail, slotsAvail, rfl⟩
        ir_steps
        ir_alloca_reclaim (ab 0) 2696 [2672, 8, 8, 8]
        ir_alloca_reclaim (ab 0 + 2712#64) 16 [8, 8]
        ir_alloca_reclaim (ab 0 + 3112#64) 952 [8, 1, 7, 936]
        refine VDec.IR.IRReaches.conseq ?_ hblk48
        simp only [BitVec.ofNat_eq_ofNat, h4]
        dsimp only [vecNoneNicheWord] at herr_pack
        sep_rw [herr_pack, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
        sep_cancel

/-! ## 2. Arm 9 (`Ct1Acknowledged`, tag `11`, `blk 9`) -/

private theorem join_b496_528 (base : BitVec 64) (w128 : BitVec 128) (w64 : BitVec 64)
    (rem352 : List (BitVec 8)) (hrem : rem352.length = 352) :
    (ptsTo (base + 496#64) .full (leBytes128 w128) ∗
      ptsToU64 (base + 512#64) .full w64 ∗
      ptsTo (base + 520#64) .full rem352) ⊢
    ptsTo (base + 496#64) .full (leBytes128 w128 ++ (leBytes64 w64 ++ rem352)) := by
  rw [ptsTo_append (by simp [hrem]), ptsTo_append (by simp [hrem])]
  have h16 : BitVec.ofNat 64 (leBytes128 w128).length = 16#64 := by simp
  have h8 : BitVec.ofNat 64 (leBytes64 w64).length = 8#64 := by simp
  rw [h16, h8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  change _ ⊢ ptsTo (base + 496#64) .full (leBytes128 w128) ∗
    ptsToU64 (base + 512#64) .full w64 ∗ ptsTo (base + 520#64) .full rem352
  exact Entails.rfl

set_option maxHeartbeats 2400000 in
/-- Arm 9 (`Ct1Acknowledged`): `States::recv` via VDec (`blk 9`). -/
theorem arm_ct1Acknowledged_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.ct1Acknowledged s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Acknowledged s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ct1Acknowledged s))
        (statesRecvSlotsNeed deps contracts (.ct1Acknowledged s))
        (statesRecvStackNeed deps contracts)) := by
  refine statesRecv_lift_spec deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab
  dsimp only [statesRecvSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩
  subst x0 x1 x2
  have ⟨hab_nn, hab_al, hab_va⟩ := hab 0 4064 rfl
  have hab_bnd : (ab 0).toNat + 4064 ≤ 2 ^ 64 := by
    have : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  -- Unpack `StatesOwn (.ct1Acknowledged s)` at `selfPtr` (`8 + 528 + 392 = 928`)
  dsimp only [StatesOwn]
  ir_exists tail392
  ir_pure_left ⟨_, htail392⟩
  ir_sep_apply (show (UnchunkedCt1SentOwn m.Block (selfPtr + 8#64) .full s.uc ∗
      PolyDecoderOwn m.Block (selfPtr + 0x88#64) .full s.receiving_ek) ⊢
      UnchunkedCt1SentOwn m.Block (selfPtr + 8#64) .full s.uc ∗
      PolyDecoderOwn m.Block (selfPtr + 8#64 + 0x80#64) .full s.receiving_ek by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl)
  ir_sep_apply (open_ct1AcknowledgedOwn m.Block s (selfPtr + 8#64))
  ir_exists bs528
  ir_exists H528
  ir_pure_left ⟨hbs528_len, _hcap_self, hepoch_self, h528_rec⟩
  -- Shared state packer for returning `.ct1Acknowledged s'` (`tag = 11`) from `528`-byte `bs`
  have hpack_ct1Ack : ∀ (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F)) (bs bs528' : List (BitVec 8)) (H : SepProp)
      (hbs_len : 528 ≤ bs.length) (hbs528' : bs528'.length = 528)
      (hslice : List.take 528 bs = bs528')
      (hrec : ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
        (ptsTo dst .full bs528' ∗ H ⊢
          UnchunkedCt1SentOwn m.Block dst .full s'.uc ∗
          PolyDecoderOwn m.Block (dst + 0x80#64) .full s'.receiving_ek))
      (w480 : BitVec 64) (b448 rem352 : List (BitVec 8)),
      b448.length = 32 → rem352.length = 352 →
      (ptsTo outPtr .full
        (epilogueStateBytes
          (word64OfBytesLE bs 496) (word64OfBytesLE bs 16) (BitVec.zeroExtend 64 11#32)
          (word64OfBytesLE bs 0) (word64OfBytesLE bs 24) (word64OfBytesLE bs 48)
          (word64OfBytesLE bs 96) (word64OfBytesLE bs 120)
          (word64OfBytesLE bs 464) (word64OfBytesLE bs 472)
          (word128OfBytesLE bs 32) (word128OfBytesLE bs 56) (word128OfBytesLE bs 80)
          (word128OfBytesLE bs 104) (word128OfBytesLE bs 128) (word128OfBytesLE bs 144)
          (word128OfBytesLE bs 160) (word128OfBytesLE bs 176) (word128OfBytesLE bs 192)
          (word128OfBytesLE bs 208) (word128OfBytesLE bs 224) (word128OfBytesLE bs 240)
          (word128OfBytesLE bs 256) (word128OfBytesLE bs 272) (word128OfBytesLE bs 288)
          (word128OfBytesLE bs 304) (word128OfBytesLE bs 320) (word128OfBytesLE bs 336)
          (word128OfBytesLE bs 352) (word128OfBytesLE bs 368) (word128OfBytesLE bs 384)
          (word128OfBytesLE bs 400) (word128OfBytesLE bs 416) (word128OfBytesLE bs 432)
          (word64OfBytesLE bs 456) (word64OfBytesLE bs 72) (word64OfBytesLE bs 448)
          (word64OfBytesLE bs 8) w480 b448
          (leBytes128 (word128OfBytesLE bs 504) ++ (leBytes64 (word64OfBytesLE bs 520) ++ rem352))
          (leBytes128 (word128OfBytesLE bs 480))) ∗ H) ⊢
        StatesOwn m.Block outPtr .full (.ct1Acknowledged s') := by
    intro s' bs bs528' H hbs_len hbs528' hslice hrec w480 b448 rem352 hb448 hrem352
    set b496 := leBytes128 (word128OfBytesLE bs 504) ++ (leBytes64 (word64OfBytesLE bs 520) ++ rem352)
    have hb496 : b496.length = 376 := by simp [b496, hrem352]
    set stBytes := epilogueStateBytes
      (word64OfBytesLE bs 496) (word64OfBytesLE bs 16) (BitVec.zeroExtend 64 11#32)
      (word64OfBytesLE bs 0) (word64OfBytesLE bs 24) (word64OfBytesLE bs 48)
      (word64OfBytesLE bs 96) (word64OfBytesLE bs 120)
      (word64OfBytesLE bs 464) (word64OfBytesLE bs 472)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 56) (word128OfBytesLE bs 80)
      (word128OfBytesLE bs 104) (word128OfBytesLE bs 128) (word128OfBytesLE bs 144)
      (word128OfBytesLE bs 160) (word128OfBytesLE bs 176) (word128OfBytesLE bs 192)
      (word128OfBytesLE bs 208) (word128OfBytesLE bs 224) (word128OfBytesLE bs 240)
      (word128OfBytesLE bs 256) (word128OfBytesLE bs 272) (word128OfBytesLE bs 288)
      (word128OfBytesLE bs 304) (word128OfBytesLE bs 320) (word128OfBytesLE bs 336)
      (word128OfBytesLE bs 352) (word128OfBytesLE bs 368) (word128OfBytesLE bs 384)
      (word128OfBytesLE bs 400) (word128OfBytesLE bs 416) (word128OfBytesLE bs 432)
      (word64OfBytesLE bs 456) (word64OfBytesLE bs 72) (word64OfBytesLE bs 448)
      (word64OfBytesLE bs 8) w480 b448 b496 (leBytes128 (word128OfBytesLE bs 480))
    have hst_len : stBytes.length = 928 :=
      epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 hb496 (by simp)
    have hst_pref : stBytes.take 536 = leBytes64 11#64 ++ bs528' := by
      have h0 := epilogueStateBytes_take536_off 11#64 w480 bs b448 rem352 0 (by omega)
      simp only [Nat.zero_add, List.drop_zero, hslice] at h0
      simpa [stBytes, b496] using h0
    refine pack_tagged_statesOwn m.Block outPtr 11#64 528 (.ct1Acknowledged s') stBytes
      bs528' H hst_len (by omega) hbs528' hst_pref ?_
    dsimp only [StatesOwn]
    refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 528) stBytes))
    refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
    have h536 : BitVec.ofNat 64 (8 + 528) = 0x218#64 := by decide
    rw [h536]
    have hr := hrec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 528) (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr
    sep_rw [hr]
    sep_cancel
  -- `blk 0`: jump-table dispatch tag `11` → index `9` → `0x0058 = 88` → `blk 9`
  have hjt : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 23 =
      pl.atomAddr statesRecvJtAtom.id := BitVec.add_zero _
  ir_enter
  ir_steps
  ir_load16_u32_slice_dq .discarded, (pl.atomAddr statesRecvJtAtom.id), 9, statesRecvJtAtom.bytes,
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hjt]; congr 1),
    (by rw [statesRecvJtAtom_bytes_len]; omega)
  rw [statesRecvJtAtom_entry_eq 9 (by omega)]
  ir_switch (88#64)
  -- `blk 9`: `memcpy(ab 0 + 896, selfPtr + 8, 528)`, load `epoch` at `1016`, compare
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  ir_pure_left _
  ir_enter
  ir_alloca_split (ab 0) [896, 528, 2640]
  ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full bs528)) with rvMc9
  rotate_left 1
  · exact ⟨.full, bs528, rfl⟩
  · refine ⟨by simp [hbs528_len],
      add_ofNat_bound (ptr := ab 0) (n1 := 896) (n2 := 528) (by omega),
      add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 528) (by omega)⟩
  ir_pure_left _
  ir_steps_all
  rw [hepoch_self]
  have hord := rustOrd64_eval msg.epoch s.uc.epoch
  simp only [AtomSep.logicalPState, hord]
  -- Shared closure for `blk 82 → blk 163` (unchanged `.ct1Acknowledged s`)
  have hblk82_unchanged :
      ∀ (tailPost : List Val → SepProp)
      (hr : States.recv K (.ct1Acknowledged s) msg = .ok { key := none, state := .ct1Acknowledged s }),
      VDec.IR.IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
        (fun _ =>
          (∃ₛ physAfter slotsAfter,
            ⌜physAvail - statesRecvPhysNeed deps contracts (.ct1Acknowledged s) ≤ physAfter ∧
              slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Acknowledged s) ≤ slotsAfter⌝ ∗
            StatesRecvResultOwn m.Block outPtr .full (States.recv K (.ct1Acknowledged s) msg) ∗
            ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
            m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) ∗
          ptsToUninit (ab 0) 4064 ∗ AtomSep.emp)
        82
        [.i64 outPtr, .i64 s.uc.epoch, .i64 selfPtr]
        (ptsToUninit outPtr 960 ∗
          ptsToU64 selfPtr .full 11#64 ∗ ptsTo (selfPtr + 8#64) .full bs528 ∗
          ptsTo (selfPtr + 0x218#64) .full tail392 ∗ H528 ∗
          MessageOwn msgPtr dqMsg msg ∗
          ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
          ptsToUninit (ab 0) 896 ∗
          ptsTo (ab 0 + 896#64) .full bs528 ∗
          ptsToUninit (ab 0 + 1424#64) 2640)
        (tailPost := tailPost) := by
    intro tailPost hr
    rw [hr]
    ir_enter
    ir_alloca_split (ab 0) [400, 16, 16, 16, 32, 8, 8, 16, 8, 352, 8, 16]
    ir_steps_all
    ir_alloca_reclaim selfPtr 928 [8, 528, 392]
    ir_alloca_reclaim (ab 0 + 896#64) 3168 [528, 2640]
    ir_materialize_uninit (ab 0 + 432#64) b432 hb432
    ir_materialize_uninit (ab 0 + 448#64) b448 hb448
    ir_materialize_uninit (ab 0 + 480#64) b480 hb480
    ir_materialize_uninit (ab 0 + 520#64) rem352 hrem352
    ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
    ir_sep_apply (join_b496_528 (ab 0) (word128OfBytesLE bs528 504) (word64OfBytesLE bs528 520) rem352 hrem352)
    refine VDec.IR.IRReaches.conseq ?_
      (epilogue_163_raw_ok deps contracts ab hab _ _
        (ptsToUninit selfPtr 928 ∗ H528 ∗ MessageOwn msgPtr dqMsg msg ∗
          ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
        outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (word64OfBytesLE bs528 456) (word64OfBytesLE bs528 72)
        (word64OfBytesLE bs528 448) (word64OfBytesLE bs528 8)
        (word64OfBytesLE b480 0) b432 b448
        (leBytes128 (word128OfBytesLE bs528 504) ++ (leBytes64 (word64OfBytesLE bs528 520) ++ rem352))
        (leBytes128 (word128OfBytesLE bs528 480))
        hout_bnd hb432 hb448 (by simp [hrem352]) (by simp) ?_)
    · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
      sep_cancel
    · refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl))
      have hstate := hpack_ct1Ack s bs528 bs528 H528 (by omega) hbs528_len
        (by simp [hbs528_len]) h528_rec (word64OfBytesLE b480 0) b448 rem352 hb448 hrem352
      rw [hepoch_self] at hstate
      have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) (word64OfBytesLE bs528 472) b432
        (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
      dsimp only [StatesRecvResultOwn]
      set optBytes := leBytes64 18446744073709551615#64 ++ (leBytes64 (word64OfBytesLE bs528 472) ++ b432)
      refine Entails.trans (sepConj_mono_right _ (by sep_perm :
          (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit (ab 0) 4064 ∗
            ptsToUninit selfPtr 928 ∗ H528 ∗ MessageOwn msgPtr dqMsg msg ∗
            ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal) ⊢
          (H528 ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit selfPtr 928 ∗
            MessageOwn msgPtr dqMsg msg ∗
            ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064))) ?_
      rw [← sepConj_assoc]
      refine Entails.trans (sepConj_mono_left _ hstate) ?_
      sep_rw [hopt, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
      sep_cancel
  -- Branch on `msg.epoch == s.uc.epoch`
  by_cases heq : msg.epoch = s.uc.epoch
  · -- `msg.epoch = s.uc.epoch` → `blk 78`
    have hcmp_eq :
        (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
         else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 0#32 := by
      rw [heq]; simp
    rw [hcmp_eq]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    -- Shared closure for `blk 79` (`.ek c` or `.ekCt1Ack c`)
    have hblk79_ek :
        ∀ (tailPost : List Val → SepProp) (c : CryptoVerification.LibsignalSpqrV1.Chunk)
        (mtag : BitVec 8) (p0 p1 : List (BitVec 8))
        (hmsg_close :
          (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg mtag ∗
           ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
           ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ MessageOwn msgPtr dqMsg msg)
        (hrecv_unfold : States.recv K (.ct1Acknowledged s) msg =
          match s.recv_ek_chunk K msg.epoch c with
          | .error e => .error e
          | .ok (.stillReceiving s') => .ok { key := none, state := .ct1Acknowledged s' }
          | .ok (.done ct2s) => .ok { key := none, state := .ct2Sampled ct2s }),
        VDec.IR.IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
          (fun _ =>
            (∃ₛ physAfter slotsAfter,
              ⌜physAvail - statesRecvPhysNeed deps contracts (.ct1Acknowledged s) ≤ physAfter ∧
                slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Acknowledged s) ≤ slotsAfter⌝ ∗
              StatesRecvResultOwn m.Block outPtr .full (States.recv K (.ct1Acknowledged s) msg) ∗
              ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
              m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) ∗
            ptsToUninit (ab 0) 4064 ∗ AtomSep.emp)
          79
          [.i64 selfPtr, .i64 msgPtr, .i64 msg.epoch, .i64 outPtr]
          (ptsToUninit outPtr 960 ∗
            ptsToU64 selfPtr .full 11#64 ∗ ptsTo (selfPtr + 8#64) .full bs528 ∗
            ptsTo (selfPtr + 0x218#64) .full tail392 ∗ H528 ∗
            ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg mtag ∗
            ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
            ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
            ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
            ptsToUninit (ab 0) 896 ∗
            ptsTo (ab 0 + 896#64) .full bs528 ∗
            ptsToUninit (ab 0 + 1424#64) 2640)
          (tailPost := tailPost) := by
      intro tailPost c mtag p0 p1 hmsg_close hrecv_unfold
      have hnp_inner : !(s.recv_ek_chunk K msg.epoch c).isPanic = true := by
        rw [hrecv_unfold] at hnp
        cases h0 : s.recv_ek_chunk K msg.epoch c with
        | error e => rw [h0] at hnp; exact hnp
        | ok _ => rfl
      ir_enter
      ir_alloca_split (ab 0 + 1424#64) [352, 536, 1752]
      ir_sep_apply (h528_rec (selfPtr + 8#64) (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 528) (by omega)))
      ir_call (abiCallSpec 4 0 (ct1AckRecvEkChunkSpec F K m.Heap m.Block
          (ab 0 + 1776#64) (selfPtr + 8#64) (msgPtr + 10#64) dqMsg s msg.epoch c
          (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail (contracts.ct1AckPN s) (contracts.ct1AckSlN s) contracts.ct1AckSN))
      rotate_left 1
      · exact ⟨ab 0 + 1776#64, selfPtr + 8#64, msgPtr + 10#64, dqMsg, s, msg.epoch, c,
          dqLog, logVal, physAvail, slotsAvail, rfl⟩
      · simp only [statesRecvPhysNeed, statesRecvSlotsNeed, StatesWf] at hphys hslots hwf
        refine ⟨rfl, rfl, rfl, rfl, hnp_inner, hwf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        · exact add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 0x218) (by omega)
        · rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        · exact add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 0x210) (by omega)
        · exact add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega)
        · omega
        · omega
      ir_exists physAfter
      ir_exists slotsAfter
      ir_pure_left ⟨hpa, hsa⟩
      ir_alloca_reclaim selfPtr 928 [8, 528, 392]
      rw [hrecv_unfold]
      cases hres : s.recv_ek_chunk K msg.epoch c with
      | error e =>
        cases e with
        | panic p =>
          rw [hres] at hnp_inner
          simp [StatesResult.isPanic, CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp_inner
        | err err =>
          dsimp only [Ct1AckRecvEkResOwn]
          ir_exists tail504
          ir_pure_left ⟨_, htail504⟩
          ir_sep_apply (open_spqrErrorOwn (ab 0 + 1776#64 + 8#64) err)
          simp only [BitVec.add_assoc]
          ir_exists w0; ir_exists w1; ir_exists w2; ir_exists Rerr
          ir_pure_left hpackErr
          ir_alloca_split (ab 0) [424, 8, 464]
          ir_steps
          refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          ir_alloca_reclaim (ab 0 + 432#64) 3632 [464, 528, 352, 8, 8, 8, 8, 504, 1752]
          refine VDec.IR.IRReaches.conseq ?_
            (blk104_err_ok deps contracts ab _ _
              (ptsToUninit selfPtr 928 ∗
                ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg mtag ∗
                ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal)
              outPtr w0 w1 w2 err hout_bnd Rerr
              (by simpa only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using
                hpackErr (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega))) ?_)
          · simp only [BitVec.ofNat_eq_ofNat]
            sep_cancel
          · refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAfter))
            have hpa' : physAvail - statesRecvPhysNeed deps contracts (.ct1Acknowledged s) ≤ physAfter := by
              simp only [statesRecvPhysNeed]; omega
            have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Acknowledged s) ≤ slotsAfter := by
              simp only [statesRecvSlotsNeed]; omega
            refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
            sep_rw [hmsg_close, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
            sep_cancel
      | ok res =>
        cases res with
        | stillReceiving s' =>
          dsimp only [Ct1AckRecvEkResOwn]
          ir_exists tail8
          ir_pure_left ⟨_, htail8, _⟩
          ir_sep_apply (open_ct1AcknowledgedOwn m.Block s' (ab 0 + 1776#64))
          ir_exists bs528'; ir_exists H528'
          ir_pure_left ⟨hbs528'_len, hcap', _hep', h528'_rec⟩
          let bs536 := bs528' ++ tail8
          have hbs536_len : bs536.length = 536 := by simp [bs536, hbs528'_len, htail8]
          have hjoin536 :
              (ptsTo (ab 0 + 1776#64) .full bs528' ∗
                ptsTo (ab 0 + 1776#64 + 0x210#64) .full tail8) ⊢
              ptsTo (ab 0 + 1776#64) .full bs536 := by
            dsimp only [bs536]
            rw [ptsTo_append (by simp [hbs528'_len, htail8])]
            have h528 : BitVec.ofNat 64 bs528'.length = 0x210#64 := by rw [hbs528'_len]
            rw [h528]
            exact Entails.rfl
          ir_sep_apply hjoin536
          ir_alloca_split (ab 0) [424, 8, 464]
          ir_steps_all
          have hcap536 : (word64OfBytesLE bs536 0).toNat < 2 ^ 63 := by
            have hw0 : word64OfBytesLE bs536 0 = word64OfBytesLE bs528' 0 := by
              rw [← VDec.IR.word64OfBytesLE_readSlice bs536 0,
                  ← VDec.IR.word64OfBytesLE_readSlice bs528' 0]
              have htk : AtomSep.Pure.readSlice bs536 0 8 = AtomSep.Pure.readSlice bs528' 0 8 := by
                simp [bs536, AtomSep.Pure.readSlice, List.take_append_of_le_length (by omega : 8 ≤ bs528'.length)]
              rw [htk]
            rw [hw0]; exact hcap'
          have hne_m2 := addPState_eq_false_of_lt63 (word64OfBytesLE bs536 0) hcap536 2#64 (by decide) (by decide)
          refine ⟨fun h => absurd h (by rw [hne_m2]; decide), fun _ => ?_⟩
          -- `blk 80`: step all 183 ops against `bs536`!
          ir_enter
          ir_steps_all
          have hne_m1 := addPState_eq_false_of_lt63 (word64OfBytesLE bs536 0) hcap536 1#64 (by decide) (by decide)
          refine ⟨fun h => absurd h (by rw [hne_m1]; decide), fun _ => ?_⟩
          -- `blk 81 → blk 163`
          ir_enter; ir_steps_all
          conv => arg 6; simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128,
            VDec.IR.evalSimdThreeSameVal_orr_self, BitVec.zero_or]
          conv => arg 7; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
          ir_alloca_reclaim (ab 0) 400 [144, 16, 16, 16, 16, 16, 16, 16, 32, 32, 16, 16, 16, 16, 16]
          ir_alloca_reclaim (ab 0 + 896#64) 3168 [528, 352, 536, 1256, 16, 8, 8, 16, 448]
          ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8]
          ir_alloca_split (ab 0 + 520#64) [352, 8]
          ir_materialize_uninit (ab 0 + 432#64) b432 hb432
          ir_materialize_uninit (ab 0 + 448#64) b448 hb448
          ir_materialize_uninit (ab 0 + 480#64) b480 hb480
          ir_materialize_uninit (ab 0 + 520#64) rem352 hrem352
          ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
          ir_sep_apply (join_b496_528 (ab 0) (word128OfBytesLE bs536 504) (word64OfBytesLE bs536 520) rem352 hrem352)
          refine VDec.IR.IRReaches.conseq ?_
            (epilogue_163_raw_ok deps contracts ab hab _ _
              (ptsToUninit selfPtr 928 ∗ H528' ∗
                ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg mtag ∗
                ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal)
              outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (word64OfBytesLE bs536 456) (word64OfBytesLE bs536 72)
              (word64OfBytesLE bs536 448) (word64OfBytesLE bs536 8)
              (word64OfBytesLE b480 0) b432 b448
              (leBytes128 (word128OfBytesLE bs536 504) ++ (leBytes64 (word64OfBytesLE bs536 520) ++ rem352))
              (leBytes128 (word128OfBytesLE bs536 480))
              hout_bnd hb432 hb448 (by simp [hrem352]) (by simp) ?_)
          · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
            sep_cancel
          · refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAfter))
            have hpa' : physAvail - statesRecvPhysNeed deps contracts (.ct1Acknowledged s) ≤ physAfter := by
              simp only [statesRecvPhysNeed]; omega
            have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Acknowledged s) ≤ slotsAfter := by
              simp only [statesRecvSlotsNeed]; omega
            refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
            have htk528 : List.take 528 bs536 = bs528' := by
              dsimp only [bs536]; exact List.take_left' (by omega)
            have hstate := hpack_ct1Ack s' bs536 bs528' H528' (by omega) hbs528'_len htk528 h528'_rec
              (word64OfBytesLE b480 0) b448 rem352 hb448 hrem352
            have hopt := pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) (word64OfBytesLE bs536 472) b432
              (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
            dsimp only [StatesRecvResultOwn]
            set optBytes := leBytes64 18446744073709551615#64 ++ (leBytes64 (word64OfBytesLE bs536 472) ++ b432)
            refine Entails.trans (sepConj_mono_right _ (by sep_perm :
                (ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit (ab 0) 4064 ∗
                  ptsToUninit selfPtr 928 ∗ H528' ∗
                  ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg mtag ∗
                  ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                  ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                  ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                  m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal) ⊢
                (H528' ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ ptsToUninit selfPtr 928 ∗
                  (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg mtag ∗
                   ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                   ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗
                  ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                  m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064))) ?_
            rw [← sepConj_assoc]
            refine Entails.trans (sepConj_mono_left _ hstate) ?_
            sep_rw [hopt, hmsg_close, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
            sep_cancel
        | done ct2s =>
          dsimp only [Ct1AckRecvEkResOwn]
          ir_exists tail72
          ir_pure_left ⟨_, htail72⟩
          simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
          ir_sep_apply (relocatable_chunkedCt2SampledOwn m.Block ct2s (ab 0 + 1784#64)
            (add_ofNat_bound (ptr := ab 0) (n1 := 1784) (n2 := 0x1c8) (by omega)))
          ir_exists bs456; ir_exists Hct2s
          ir_pure_left ⟨hbs456_len, hct2s_rec⟩
          let bsDone := leBytes64 vecNoneNicheWord ++ (bs456 ++ tail72)
          have hbsDone_len : bsDone.length = 536 := by simp [bsDone, hbs456_len, htail72]
          have hjoinDone :
              (ptsToU64 (ab 0 + 1776#64) .full vecNoneNicheWord ∗
                ptsTo (ab 0 + 1784#64) .full bs456 ∗
                ptsTo (ab 0 + 2240#64) .full tail72) ⊢
              ptsTo (ab 0 + 1776#64) .full bsDone := by
            dsimp only [bsDone]
            rw [ptsTo_append (by simp [hbs456_len, htail72]),
                ptsTo_append (by simp [hbs456_len, htail72])]
            have h8 : BitVec.ofNat 64 (leBytes64 vecNoneNicheWord).length = 8#64 := by decide
            have h456 : BitVec.ofNat 64 bs456.length = 456#64 := by rw [hbs456_len]
            rw [h8, h456]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            change _ ⊢ ptsToU64 (ab 0 + 1776#64) .full vecNoneNicheWord ∗ _
            sep_perm
          ir_sep_apply hjoinDone
          ir_alloca_split (ab 0) [424, 8, 464]
          ir_steps_all
          have hw0_done : word64OfBytesLE bsDone 0 = vecNoneNicheWord := by
            rw [← VDec.IR.word64OfBytesLE_readSlice bsDone 0]
            have htk : AtomSep.Pure.readSlice bsDone 0 8 = leBytes64 vecNoneNicheWord := by
              dsimp only [bsDone, AtomSep.Pure.readSlice]; exact List.take_left' (by simp)
            rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
          rw [hw0_done]
          refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          -- `blk 80`: `vecNoneNicheWord + 1 == 0` → `blk 159 → blk 161 → blk 163`
          ir_enter; ir_steps_all
          refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
          have _hlog_sym : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 24 =
              pl.symAddr extMaxLogLevelFilterSym := rfl
          ir_sep_apply (show LogFilterOff pl dqLog logVal ⊢
            ⌜logVal.toNat ≤ 1⌝ ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal from Entails.rfl)
          ir_pure_left hlog_le
          ir_enter; ir_steps_all
          refine ⟨fun _ => ?_, fun h => absurd
            (by simp [BitVec.le_def]; omega : Arm64.ConditionHolds .LS (AtomSep.subPState logVal 2#64) = true)
            (by rw [h]; decide)⟩
          ir_enter; ir_steps_all
          conv => arg 6; simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128,
            VDec.IR.evalSimdThreeSameVal_orr_self, BitVec.zero_or]
          ir_alloca_reclaim (ab 0) 400 [128, 16, 16, 16, 16, 16, 16, 16, 16, 32, 32, 16, 16, 16, 16, 16]
          ir_alloca_reclaim (ab 0 + 896#64) 3168 [528, 352, 536, 1256, 16, 8, 8, 16, 448]
          ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8, 16]
          ir_materialize_uninit (ab 0 + 432#64) b432 hb432
          ir_materialize_uninit (ab 0 + 448#64) b448 hb448
          ir_materialize_uninit (ab 0 + 480#64) b480 hb480
          ir_materialize_uninit (ab 0 + 496#64) b496 hb496
          ir_materialize_uninit (ab 0 + 880#64) b880 hb880
          ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
          refine VDec.IR.IRReaches.conseq ?_
            (epilogue_163_raw_ok deps contracts ab hab _ _
              (ptsToUninit selfPtr 928 ∗ Hct2s ∗
                ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg mtag ∗
                ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
              outPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 80)
              (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 16)
              (word64OfBytesLE b480 0) b432 b448 b496 b880
              hout_bnd hb432 hb448 hb496 hb880 ?_)
          · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
            sep_cancel
          · refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAfter))
            have hpa' : physAvail - statesRecvPhysNeed deps contracts (.ct1Acknowledged s) ≤ physAfter := by
              simp only [statesRecvPhysNeed]; omega
            have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Acknowledged s) ≤ slotsAfter := by
              simp only [statesRecvSlotsNeed]; omega
            refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
            have hct2_sl : List.take 456 (List.drop 8 bsDone) = bs456 := by
              dsimp only [bsDone]
              rw [List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append,
                  show 8 - (leBytes64 vecNoneNicheWord).length = 0 by simp, List.drop_zero]
              exact List.take_left' (by omega)
            have hstate : ∀ (w0 w34 w35 : BitVec 64),
                (ptsTo outPtr .full
                  (epilogueStateBytes w0
                    (word64OfBytesLE bsDone 24) (BitVec.zeroExtend 64 12#32)
                    (word64OfBytesLE bsDone 8) (word64OfBytesLE bsDone 32)
                    (word64OfBytesLE bsDone 56) (word64OfBytesLE bsDone 104)
                    (word64OfBytesLE bsDone 128) w34 w35
                    (word128OfBytesLE bsDone 40) (word128OfBytesLE bsDone 64)
                    (word128OfBytesLE bsDone 88) (word128OfBytesLE bsDone 112)
                    (word128OfBytesLE bsDone 136) (word128OfBytesLE bsDone 152)
                    (word128OfBytesLE bsDone 168) (word128OfBytesLE bsDone 184)
                    (word128OfBytesLE bsDone 200) (word128OfBytesLE bsDone 216)
                    (word128OfBytesLE bsDone 232) (word128OfBytesLE bsDone 248)
                    (word128OfBytesLE bsDone 264) (word128OfBytesLE bsDone 280)
                    (word128OfBytesLE bsDone 296) (word128OfBytesLE bsDone 312)
                    (word128OfBytesLE bsDone 328) (word128OfBytesLE bsDone 344)
                    (word128OfBytesLE bsDone 360) (word128OfBytesLE bsDone 376)
                    (word128OfBytesLE bsDone 392) (word128OfBytesLE bsDone 408)
                    (word128OfBytesLE bsDone 424) (word128OfBytesLE bsDone 440)
                    (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 80)
                    (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 16)
                    (word64OfBytesLE b480 0) b448 b496 b880) ∗ Hct2s) ⊢
                  StatesOwn m.Block outPtr .full (.ct2Sampled ct2s) := by
              intro w0 w34 w35
              set stBytes := epilogueStateBytes w0
                (word64OfBytesLE bsDone 24) (BitVec.zeroExtend 64 12#32)
                (word64OfBytesLE bsDone 8) (word64OfBytesLE bsDone 32)
                (word64OfBytesLE bsDone 56) (word64OfBytesLE bsDone 104)
                (word64OfBytesLE bsDone 128) w34 w35
                (word128OfBytesLE bsDone 40) (word128OfBytesLE bsDone 64)
                (word128OfBytesLE bsDone 88) (word128OfBytesLE bsDone 112)
                (word128OfBytesLE bsDone 136) (word128OfBytesLE bsDone 152)
                (word128OfBytesLE bsDone 168) (word128OfBytesLE bsDone 184)
                (word128OfBytesLE bsDone 200) (word128OfBytesLE bsDone 216)
                (word128OfBytesLE bsDone 232) (word128OfBytesLE bsDone 248)
                (word128OfBytesLE bsDone 264) (word128OfBytesLE bsDone 280)
                (word128OfBytesLE bsDone 296) (word128OfBytesLE bsDone 312)
                (word128OfBytesLE bsDone 328) (word128OfBytesLE bsDone 344)
                (word128OfBytesLE bsDone 360) (word128OfBytesLE bsDone 376)
                (word128OfBytesLE bsDone 392) (word128OfBytesLE bsDone 408)
                (word128OfBytesLE bsDone 424) (word128OfBytesLE bsDone 440)
                (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 80)
                (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 16)
                (word64OfBytesLE b480 0) b448 b496 b880
              have hst_len : stBytes.length = 928 :=
                epilogueStateBytes_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb448 hb496 hb880
              have hst_pref : stBytes.take 464 = leBytes64 12#64 ++ bs456 := by
                have h0 := epilogueStateBytes_take464_off 12#64 w0 w34 w35
                  (word64OfBytesLE bsDone 456) (word64OfBytesLE b480 0) bsDone b448 b496 b880 8 (by omega)
                rw [hct2_sl] at h0
                simpa [stBytes] using h0
              refine pack_tagged_statesOwn m.Block outPtr 12#64 456 (.ct2Sampled ct2s) stBytes
                bs456 Hct2s hst_len (by omega) hbs456_len hst_pref ?_
              dsimp only [StatesOwn]
              refine Entails.trans ?_ (sepExists_intro _ (List.drop (8 + 456) stBytes))
              refine pure_sepConj_intro_left ⟨by omega, by simp [hst_len]⟩ ?_
              have h464 : BitVec.ofNat 64 (8 + 456) = 0x1d0#64 := by decide
              rw [h464]
              sep_rw [hct2s_rec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 456) (by omega))]
              sep_cancel
            have hopt : ∀ (w35 : BitVec 64),
                ptsTo (outPtr + 0x3a0#64) .full (leBytes64 18446744073709551615#64 ++ (leBytes64 w35 ++ b432)) ⊢
                  OptEpochSecretOwn m.Block (outPtr + 0x3a0#64) .full none := fun w35 =>
              pack_optEpochSecret_none m.Block (outPtr + 0x3a0#64) w35 b432
                (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
            have hlog_repack :
                ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢ LogFilterOff pl dqLog logVal :=
              pure_sepConj_intro_left hlog_le Entails.rfl
            dsimp only [StatesRecvResultOwn]
            have hperm : ∀ (A : SepProp),
                (A ∗ ptsToUninit (ab 0) 4064 ∗
                  ptsToUninit selfPtr 928 ∗ Hct2s ∗
                  ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg mtag ∗
                  ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                  ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
                  ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                  m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal) ⊢
                (Hct2s ∗ A ∗ ptsToUninit selfPtr 928 ∗
                  (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg mtag ∗
                   ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
                   ptsTo (msgPtr + 0x2c#64) dqMsg p1) ∗
                  ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
                  m.Heap physAfter slotsAfter ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
                  ptsToUninit (ab 0) 4064) := fun _ => by sep_perm
            refine Entails.trans (sepConj_mono_right _ (hperm _)) ?_
            rw [← sepConj_assoc]
            refine Entails.trans (sepConj_mono_left _ (hstate _ _ _)) ?_
            sep_rw [hopt (word64OfBytesLE bsDone 472), hmsg_close, hlog_repack,
              ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
            sep_cancel
    cases hpay : msg.payload with
    | ek c =>
      dsimp only [MessagePayloadOwn]
      ir_exists p0; ir_exists p1
      ir_pure_left ⟨hp0, hp1⟩
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_unfold : States.recv K (.ct1Acknowledged s) msg =
          match s.recv_ek_chunk K msg.epoch c with
          | .error e => .error e
          | .ok (.stillReceiving s') => .ok { key := none, state := .ct1Acknowledged s' }
          | .ok (.done ct2s) => .ok { key := none, state := .ct2Sampled ct2s } := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch]
        simp only [hgt_f, hlt_f, hpay, ↓reduceIte, Bind.bind, Except.bind]
        cases s.recv_ek_chunk K msg.epoch c with
        | error e => rfl
        | ok r => cases r with | stillReceiving _ => rfl | done _ => rfl
      have hmsg_close :
          (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 2#8 ∗
           ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
           ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ MessageOwn msgPtr dqMsg msg := by
        dsimp only [MessageOwn]; rw [hpay]
        refine pure_sepConj_intro_left hmsg_bnd ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p0))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
        refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hp0, hp1⟩ Entails.rfl))
        sep_perm
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hblk79_ek _ c 2#8 p0 p1 hmsg_close hrecv_unfold)
    | ekCt1Ack c =>
      dsimp only [MessagePayloadOwn]
      ir_exists p0; ir_exists p1
      ir_pure_left ⟨hp0, hp1⟩
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_unfold : States.recv K (.ct1Acknowledged s) msg =
          match s.recv_ek_chunk K msg.epoch c with
          | .error e => .error e
          | .ok (.stillReceiving s') => .ok { key := none, state := .ct1Acknowledged s' }
          | .ok (.done ct2s) => .ok { key := none, state := .ct2Sampled ct2s } := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch]
        simp only [hgt_f, hlt_f, hpay, ↓reduceIte, Bind.bind, Except.bind]
        cases s.recv_ek_chunk K msg.epoch c with
        | error e => rfl
        | ok r => cases r with | stillReceiving _ => rfl | done _ => rfl
      have hmsg_close :
          (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗
           ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
           ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ MessageOwn msgPtr dqMsg msg := by
        dsimp only [MessageOwn]; rw [hpay]
        refine pure_sepConj_intro_left hmsg_bnd ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p0))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
        refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hp0, hp1⟩ Entails.rfl))
        sep_perm
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hblk79_ek _ c 3#8 p0 p1 hmsg_close hrecv_unfold)
    | none | hdr _ | ct1Ack _ | ct1 _ | ct2 _ =>
      rw [← hpay]
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_sep_apply (messageOwn_open_tag_ne msgPtr dqMsg msg
        (fun t => Arm64.ConditionHolds .NE (AtomSep.subPState ((BitVec.zeroExtend 32 t) &&& 6#32) 2#32) = true)
        (by rw [hpay]; dsimp only; decide))
      ir_exists mtag; ir_exists Rmsg
      ir_pure_left ⟨hmtag_ne, hmtag_close⟩
      ir_enter; ir_steps
      refine ⟨fun _ => ?_, fun h => absurd hmtag_ne (by rw [h]; decide)⟩
      ir_sep_apply hmtag_close
      have hr : States.recv K (.ct1Acknowledged s) msg = .ok { key := none, state := .ct1Acknowledged s } := by
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch]
        simp only [hgt_f, hlt_f, hpay, ↓reduceIte]
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hblk82_unchanged _ hr)
  · -- `msg.epoch ≠ s.uc.epoch` → `blk 10`
    by_cases hlt : msg.epoch.toNat < s.uc.epoch.toNat
    · -- `msg.epoch < s.uc.epoch` → `blk 10` (`255 - 1 ≠ 0`) → `blk 82 → blk 163`
      have hcmp_lt :
          (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
           else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 255#32 := by
        simp [hlt]
      rw [hcmp_lt]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hr : States.recv K (.ct1Acknowledged s) msg = .ok { key := none, state := .ct1Acknowledged s } := by
        have hlt_bv : msg.epoch < s.uc.epoch := by simp [BitVec.lt_def, hlt]
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by simp [BitVec.lt_def]; omega
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch]
        simp only [hgt_f, hlt_bv, ↓reduceIte]
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hblk82_unchanged _ hr)
    · -- `msg.epoch > s.uc.epoch` → `blk 10` (`1 - 1 = 0`) → `blk 11..21 → 166`
      have hcmp_gt :
          (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
           else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 1#32 := by
        simp [hlt, heq]
      rw [hcmp_gt]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hgt_bv : msg.epoch > s.uc.epoch := by
        have hne_nat : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        simp [BitVec.lt_def]; omega
      have hr : States.recv K (.ct1Acknowledged s) msg = .error (.err (.epochOutOfRange msg.epoch)) := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch]
        simp only [hgt_bv, ↓reduceIte]
      rw [hr]
      -- `blk 11`: reopen `bs528` at `ab 0 + 896`, drop 5 ByteVecs (`rk, mk, hdr, es, ct1`) + `SortedSetSliceOwn`
      ir_alloca_reclaim selfPtr 928 [8, 528, 392]
      ir_sep_apply (h528_rec (ab 0 + 896#64) (add_ofNat_bound (ptr := ab 0) (n1 := 896) (n2 := 528) (by omega)))
      dsimp only [UnchunkedCt1SentOwn, AuthenticatorOwn, PolyDecoderOwn]
      ir_pure_left _
      ir_exists decPad
      ir_pure_left ⟨_, hdec_pts16, _, hdec_pad7⟩
      ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 896#64) s.uc.auth.rootKey)
      ir_exists rkCap; ir_exists rkPtr; ir_pure_left ⟨_, hrk_le, hrk_cap, hrk_nn, _⟩
      ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 896#64 + 0x18#64) s.uc.auth.macKey)
      ir_exists mkCap; ir_exists mkPtr; ir_pure_left ⟨_, hmk_le, hmk_cap, hmk_nn, _⟩
      ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 896#64 + 0x30#64) s.uc.hdr)
      ir_exists hdrCap; ir_exists hdrPtr; ir_pure_left ⟨_, hhdr_le, hhdr_cap, hhdr_nn, _⟩
      ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 896#64 + 0x48#64) s.uc.es)
      ir_exists esCap; ir_exists esPtr; ir_pure_left ⟨_, hes_le, hes_cap, hes_nn, _⟩
      ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 896#64 + 0x60#64) s.uc.ct1)
      ir_exists ct1Cap; ir_exists ct1Ptr; ir_pure_left ⟨_, hct1_le, hct1_cap, hct1_nn, _⟩
      simp only [BitVec.add_assoc]
      ir_enter
      ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
      ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
      ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
      ir_materialize_uninit (outPtr + 32#64) tail928 htail928
      ir_steps
      have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
        pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
      have h4 : BitVec.truncate 8 4#32 = 4#8 := by decide
      let tailPost11 : List Val → SepProp := fun _ =>
        ∃ₛ physAfter slotsAfter,
          ⌜physAvail - statesRecvPhysNeed deps contracts (.ct1Acknowledged s) ≤ physAfter ∧
            slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Acknowledged s) ≤ slotsAfter⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
          ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
          m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal
      let post11 : List Val → SepProp := fun rv =>
        tailPost11 rv ∗ ptsToUninit (ab 0) 4064 ∗ AtomSep.emp
      -- `blk 21 → 166`: drop `SortedSetSliceOwn` at `ab 0 + 1024`
      have hblk21 :
          VDec.IR.IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
            post11 21 []
            (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
              ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
              SortedSetSliceOwn m.Block (ab 0 + 1024#64) .full s.receiving_ek.pts ∗
              ptsToUninit (ab 0) 1024 ∗ ptsToUninit (ab 0 + 1408#64) 2656 ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
            (tailPost := tailPost11) := by
        ir_enter
        ir_call (abiCallSpec 1 0
          (dropGlueSpec m.Heap (ab 0 + 1024#64) 0x180
            (SortedSetSliceOwn m.Block (ab 0 + 1024#64) .full s.receiving_ek.pts)
            physAvail slotsAvail deps.dropSortedSet16SN))
        rotate_left 1
        · exact ⟨ab 0 + 1024#64, s.receiving_ek.pts, physAvail, slotsAvail, hdec_pts16, rfl⟩
        · exact ⟨rfl, add_ofNat_bound (ptr := ab 0) (n1 := 1024) (n2 := 0x180) (by omega)⟩
        ir_exists physAfter; ir_pure_left hpa
        ir_steps
        ir_alloca_reclaim (ab 0) 4064 [1024, 384, 2656]
        ir_enter
        dsimp only [post11, tailPost11]
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
        refine Entails.trans ?_ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ Entails.rfl))
        sep_cancel
      -- `blk 19 → 20/21`: drop `ct1` (`ab 0 + 992`)
      have hblk19 :
          VDec.IR.IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
            post11 19 []
            (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
              ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
              ptsToU64 (ab 0 + 992#64) .full (BitVec.ofNat 64 ct1Cap) ∗
              ptsToU64 (ab 0 + 1000#64) .full ct1Ptr ∗
              ptsTo ct1Ptr .full s.uc.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Ptr s.uc.ct1.length ∗
              SortedSetSliceOwn m.Block (ab 0 + 1024#64) .full s.receiving_ek.pts ∗
              ptsToUninit (ab 0) 992 ∗ ptsToUninit (ab 0 + 1008#64) 16 ∗ ptsToUninit (ab 0 + 1408#64) 2656 ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
            (tailPost := tailPost11) := by
        ir_enter; ir_steps
        ir_branch_bv hct10
        · have hz : ct1Cap = 0 := cap_eq_zero_of_bv hct1_cap (beq_iff_eq.mp hct10)
          subst hz; ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := ct1Ptr) hct1_le)
          ir_alloca_reclaim (ab 0) 1024 [992, 8, 8, 16]
          exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk21
        · have hnz : ct1Cap ≠ 0 := fun h => by subst h; simp at hct10
          ir_sep_apply (byteVecTail_reclaim m hnz hct1_le hct1_cap)
          ir_enter; ir_steps
          ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ct1Ptr ct1Cap physAvail slotsAvail deps.deallocSN))
          rotate_left 1
          · exact ⟨ct1Ptr, ct1Cap, physAvail, slotsAvail, rfl⟩
          ir_steps
          ir_alloca_reclaim (ab 0) 1024 [992, 8, 8, 16]
          exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk21
      -- `blk 17 → 18/19`: drop `es` (`ab 0 + 968`)
      have hblk17 :
          VDec.IR.IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
            post11 17 []
            (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
              ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
              ptsToU64 (ab 0 + 968#64) .full (BitVec.ofNat 64 esCap) ∗
              ptsToU64 (ab 0 + 976#64) .full esPtr ∗
              ptsTo esPtr .full s.uc.es ∗ ByteVecTail m.Block esCap esPtr s.uc.es.length ∗
              ptsToU64 (ab 0 + 992#64) .full (BitVec.ofNat 64 ct1Cap) ∗
              ptsToU64 (ab 0 + 1000#64) .full ct1Ptr ∗
              ptsTo ct1Ptr .full s.uc.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Ptr s.uc.ct1.length ∗
              SortedSetSliceOwn m.Block (ab 0 + 1024#64) .full s.receiving_ek.pts ∗
              ptsToUninit (ab 0) 968 ∗ ptsToUninit (ab 0 + 984#64) 8 ∗ ptsToUninit (ab 0 + 1008#64) 16 ∗ ptsToUninit (ab 0 + 1408#64) 2656 ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
            (tailPost := tailPost11) := by
        ir_enter; ir_steps
        ir_branch_bv hes0
        · have hz : esCap = 0 := cap_eq_zero_of_bv hes_cap (beq_iff_eq.mp hes0)
          subst hz; ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := esPtr) hes_le)
          ir_alloca_reclaim (ab 0) 992 [968, 8, 8, 8]
          exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk19
        · have hnz : esCap ≠ 0 := fun h => by subst h; simp at hes0
          ir_sep_apply (byteVecTail_reclaim m hnz hes_le hes_cap)
          ir_enter; ir_steps
          ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block esPtr esCap physAvail slotsAvail deps.deallocSN))
          rotate_left 1
          · exact ⟨esPtr, esCap, physAvail, slotsAvail, rfl⟩
          ir_steps
          ir_alloca_reclaim (ab 0) 992 [968, 8, 8, 8]
          exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk19
      -- `blk 15 → 16/17`: drop `hdr` (`ab 0 + 944`)
      have hblk15 :
          VDec.IR.IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
            post11 15 []
            (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
              ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
              ptsToU64 (ab 0 + 944#64) .full (BitVec.ofNat 64 hdrCap) ∗
              ptsToU64 (ab 0 + 952#64) .full hdrPtr ∗
              ptsTo hdrPtr .full s.uc.hdr ∗ ByteVecTail m.Block hdrCap hdrPtr s.uc.hdr.length ∗
              ptsToU64 (ab 0 + 968#64) .full (BitVec.ofNat 64 esCap) ∗
              ptsToU64 (ab 0 + 976#64) .full esPtr ∗
              ptsTo esPtr .full s.uc.es ∗ ByteVecTail m.Block esCap esPtr s.uc.es.length ∗
              ptsToU64 (ab 0 + 992#64) .full (BitVec.ofNat 64 ct1Cap) ∗
              ptsToU64 (ab 0 + 1000#64) .full ct1Ptr ∗
              ptsTo ct1Ptr .full s.uc.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Ptr s.uc.ct1.length ∗
              SortedSetSliceOwn m.Block (ab 0 + 1024#64) .full s.receiving_ek.pts ∗
              ptsToUninit (ab 0) 944 ∗ ptsToUninit (ab 0 + 960#64) 8 ∗ ptsToUninit (ab 0 + 984#64) 8 ∗
              ptsToUninit (ab 0 + 1008#64) 16 ∗ ptsToUninit (ab 0 + 1408#64) 2656 ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
            (tailPost := tailPost11) := by
        ir_enter; ir_steps
        ir_branch_bv hhdr0
        · have hz : hdrCap = 0 := cap_eq_zero_of_bv hhdr_cap (beq_iff_eq.mp hhdr0)
          subst hz; ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := hdrPtr) hhdr_le)
          ir_alloca_reclaim (ab 0) 968 [944, 8, 8, 8]
          exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk17
        · have hnz : hdrCap ≠ 0 := fun h => by subst h; simp at hhdr0
          ir_sep_apply (byteVecTail_reclaim m hnz hhdr_le hhdr_cap)
          ir_enter; ir_steps
          ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block hdrPtr hdrCap physAvail slotsAvail deps.deallocSN))
          rotate_left 1
          · exact ⟨hdrPtr, hdrCap, physAvail, slotsAvail, rfl⟩
          ir_steps
          ir_alloca_reclaim (ab 0) 968 [944, 8, 8, 8]
          exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk17
      -- `blk 13 → 14/15`: drop `mk` (`ab 0 + 920`)
      have hblk13 :
          VDec.IR.IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
            post11 13 []
            (StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err (.epochOutOfRange msg.epoch))) ∗
              ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
              ptsToU64 (ab 0 + 920#64) .full (BitVec.ofNat 64 mkCap) ∗
              ptsToU64 (ab 0 + 928#64) .full mkPtr ∗
              ptsTo mkPtr .full s.uc.auth.macKey ∗ ByteVecTail m.Block mkCap mkPtr s.uc.auth.macKey.length ∗
              ptsToU64 (ab 0 + 944#64) .full (BitVec.ofNat 64 hdrCap) ∗
              ptsToU64 (ab 0 + 952#64) .full hdrPtr ∗
              ptsTo hdrPtr .full s.uc.hdr ∗ ByteVecTail m.Block hdrCap hdrPtr s.uc.hdr.length ∗
              ptsToU64 (ab 0 + 968#64) .full (BitVec.ofNat 64 esCap) ∗
              ptsToU64 (ab 0 + 976#64) .full esPtr ∗
              ptsTo esPtr .full s.uc.es ∗ ByteVecTail m.Block esCap esPtr s.uc.es.length ∗
              ptsToU64 (ab 0 + 992#64) .full (BitVec.ofNat 64 ct1Cap) ∗
              ptsToU64 (ab 0 + 1000#64) .full ct1Ptr ∗
              ptsTo ct1Ptr .full s.uc.ct1 ∗ ByteVecTail m.Block ct1Cap ct1Ptr s.uc.ct1.length ∗
              SortedSetSliceOwn m.Block (ab 0 + 1024#64) .full s.receiving_ek.pts ∗
              ptsToUninit (ab 0) 920 ∗ ptsToUninit (ab 0 + 936#64) 8 ∗ ptsToUninit (ab 0 + 960#64) 8 ∗
              ptsToUninit (ab 0 + 984#64) 8 ∗ ptsToUninit (ab 0 + 1008#64) 16 ∗ ptsToUninit (ab 0 + 1408#64) 2656 ∗
              m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
            (tailPost := tailPost11) := by
        ir_enter; ir_steps
        ir_branch_bv hmk0
        · have hz : mkCap = 0 := cap_eq_zero_of_bv hmk_cap (beq_iff_eq.mp hmk0)
          subst hz; ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := mkPtr) hmk_le)
          ir_alloca_reclaim (ab 0) 944 [920, 8, 8, 8]
          exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk15
        · have hnz : mkCap ≠ 0 := fun h => by subst h; simp at hmk0
          ir_sep_apply (byteVecTail_reclaim m hnz hmk_le hmk_cap)
          ir_enter; ir_steps
          ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block mkPtr mkCap physAvail slotsAvail deps.deallocSN))
          rotate_left 1
          · exact ⟨mkPtr, mkCap, physAvail, slotsAvail, rfl⟩
          ir_steps
          ir_alloca_reclaim (ab 0) 944 [920, 8, 8, 8]
          exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk15
      -- `blk 11 → 12/13`: drop `rk` (`ab 0 + 896`)
      ir_branch_bv hrk0
      · have hz : rkCap = 0 := cap_eq_zero_of_bv hrk_cap (beq_iff_eq.mp hrk0)
        subst hz; ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := rkPtr) hrk_le)
        ir_alloca_reclaim (ab 0) 920 [896, 8, 8, 8]
        ir_alloca_reclaim (ab 0 + 936#64) 8 [8]
        ir_alloca_reclaim (ab 0 + 960#64) 8 [8]
        ir_alloca_reclaim (ab 0 + 984#64) 8 [8]
        ir_alloca_reclaim (ab 0 + 1008#64) 16 [8, 8]
        ir_alloca_reclaim (ab 0 + 1408#64) 2656 [8, 1, 7, 2640]
        refine VDec.IR.IRReaches.conseq ?_ hblk13
        simp only [BitVec.ofNat_eq_ofNat, h4]
        dsimp only [vecNoneNicheWord] at herr_pack
        sep_rw [herr_pack, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
        sep_cancel
      · have hnz : rkCap ≠ 0 := fun h => by subst h; simp at hrk0
        ir_sep_apply (byteVecTail_reclaim m hnz hrk_le hrk_cap)
        ir_enter; ir_steps
        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block rkPtr rkCap physAvail slotsAvail deps.deallocSN))
        rotate_left 1
        · exact ⟨rkPtr, rkCap, physAvail, slotsAvail, rfl⟩
        ir_steps
        ir_alloca_reclaim (ab 0) 920 [896, 8, 8, 8]
        ir_alloca_reclaim (ab 0 + 936#64) 8 [8]
        ir_alloca_reclaim (ab 0 + 960#64) 8 [8]
        ir_alloca_reclaim (ab 0 + 984#64) 8 [8]
        ir_alloca_reclaim (ab 0 + 1008#64) 16 [8, 8]
        ir_alloca_reclaim (ab 0 + 1408#64) 2656 [8, 1, 7, 2640]
        refine VDec.IR.IRReaches.conseq ?_ hblk13
        simp only [BitVec.ofNat_eq_ofNat, h4]
        dsimp only [vecNoneNicheWord] at herr_pack
        sep_rw [herr_pack, ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
        sep_cancel

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendCt
