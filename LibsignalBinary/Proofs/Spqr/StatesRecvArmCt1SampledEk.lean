/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledStale -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSelf
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoinAux
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledNoneNoAck
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledNone
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSomeStill
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledEkAux
import LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledEkSome

/-!
# SPQR v1.6.0 `States::recv` `Ct1Sampled` EK Chunk Execution (`StatesRecvArmCt1SampledEk`)

Symbolic execution of `0x1df8..0x1ed8` (`add_chunk` -> `decoded_message` -> `Ct1Sent::recv_ek`)
connecting to `None`, `JoinAux` (`Err`), `SomeStill`, and `EkSome` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledEk

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac SepPersistent Entails MachineRegs Reaches CalleeSavedPreserved StackBelow
  CodeAtomLoaded ptsTo ptsToU64 ptsToUninit regsOwn
  sepConj_assoc bupd_intro
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Chunk PolyDecoder Message States MlKem spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrOptByteVecOwn PolyDecoderOwn ChunkOwn MessageOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (PolyDecoderWf)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom statesRecvSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  DecoderRecvWf LogFilterOff SpqrRecvPlacement relocatable_unchunkedCt1SentOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps polyDecoderAddChunkCallSpec_frameX16 polyDecoderAddChunkCallSpec_frameX30
  polyDecoderDecodedMsgCallSpec_frameX16 polyDecoderDecodedMsgCallSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts Ct1SentRecvEkResOwn
  ct1SentRecvEkSpec_frameX16 ct1SentRecvEkSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  bs_split bs_words1 leBytes64_length leBytes128_length leBytes128_append64_simp ptsTo_merge_off
  bupd_uninit_join_off bupd_uninit_ptsTo bupd_uninit_u64
  reaches_open_exists reaches_pure_focus reaches_reloc_focus reaches_bupd_focus
  relocatable_spqrErrorOwn
  sp_sub_add_bnd_al8
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_veneer_none reaches_with_subAtom
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  FrameSavedOwn EpilogueStageOwn spF_mod16
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux (
  messageOwn_expose_chunk spqrByteVecOwn_reloc_word0
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledStale (
  le_max_chain PolyEncBodyOwn polyEncTagWord
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSelf (readSlice_zero_pair64)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledJoinAux (
  reaches_drop_subAtom reaches_bind_regs ct1Sampled_err_reaches
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledNoneNoAck (u_split_off)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledNone (ct1Sampled_none_reaches)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledSomeStill (ct1Sampled_still_send_reaches)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledEkAux (
  ct1SampledEkEntrySubAtom ct1SampledEkEntrySubAtom_ok
  ct1Sent_recv_ek_eq_epoch ct1Sampled_recv_ek_inv
  add_one_ne_zero_of_ne_niche unchunkedCt1SentEkReceived_reloc_word0
  decompose_128_q8 decompose_128_w4_q6
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledEkSome (ct1Sampled_some_ack_step)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  polyDecoderAddChunkCallSpec_frameX16 polyDecoderAddChunkCallSpec_frameX30
  polyDecoderDecodedMsgCallSpec_frameX16 polyDecoderDecodedMsgCallSpec_frameX30
  ct1SentRecvEkSpec_frameX16 ct1SentRecvEkSpec_frameX30

private theorem merge_r {base : BitVec 64} {o1 o2 n1 n2 : Nat} {b1 acc : List (BitVec 8)}
    (hb1 : b1.length = n1) (hacc : acc.length = n2)
    (ho : o1 + n1 = o2 := by decide) (h64 : n1 + n2 ≤ 2 ^ 64 := by decide) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (base + BitVec.ofNat 64 o2) .full acc) =
      ptsTo (base + BitVec.ofNat 64 o1) .full (b1 ++ acc) ∧
    (b1 ++ acc).length = n1 + n2 :=
  ⟨ptsTo_merge_off base o1 o2 b1 acc (by omega) (by omega), by rw [List.length_append, hb1, hacc]⟩

private theorem bs_words3 {bs : List (BitVec 8)} (h : bs.length = 24) :
    ∃ w0 w1 w2 : BitVec 64, bs = leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2) := by
  rcases bs_split (n1 := 8) (n2 := 16) h with ⟨b0, t1, hb0, ht1, rfl⟩
  rcases bs_split (n1 := 8) (n2 := 8) (by omega : t1.length = 8 + 8) with ⟨b1, b2, hb1, hb2, rfl⟩
  rcases bs_words1 hb0 with ⟨w0, rfl⟩; rcases bs_words1 hb1 with ⟨w1, rfl⟩
  rcases bs_words1 hb2 with ⟨w2, rfl⟩; exact ⟨w0, w1, w2, rfl⟩

private theorem pair128_len (a b : BitVec 128) : (leBytes128 a ++ leBytes128 b).length = 32 := rfl

private theorem uc1_128_ptsTo_eq (spF : BitVec 64) (o : Nat) (bsUc1 : List (BitVec 8))
    (wu0 wu1 wu2 wu3 : BitVec 64) (qu2 qu3 qu4 qu5 qu6 qu7 : BitVec 128)
    (hbsUc1 : bsUc1 = (leBytes64 wu0 ++ leBytes64 wu1) ++ ((leBytes64 wu2 ++ leBytes64 wu3) ++
      (leBytes128 qu2 ++ (leBytes128 qu3 ++ (leBytes128 qu4 ++
        (leBytes128 qu5 ++ (leBytes128 qu6 ++ leBytes128 qu7))))))) :
    (ptsTo (spF + BitVec.ofNat 64 o) .full (leBytes64 wu0) ∗
     ptsTo (spF + BitVec.ofNat 64 (o + 8)) .full (leBytes64 wu1) ∗
     ptsTo (spF + BitVec.ofNat 64 (o + 16)) .full (leBytes64 wu2) ∗
     ptsTo (spF + BitVec.ofNat 64 (o + 24)) .full (leBytes64 wu3) ∗
     ptsTo (spF + BitVec.ofNat 64 (o + 32)) .full (leBytes128 qu2) ∗
     ptsTo (spF + BitVec.ofNat 64 (o + 48)) .full (leBytes128 qu3) ∗
     ptsTo (spF + BitVec.ofNat 64 (o + 64)) .full (leBytes128 qu4) ∗
     ptsTo (spF + BitVec.ofNat 64 (o + 80)) .full (leBytes128 qu5) ∗
     ptsTo (spF + BitVec.ofNat 64 (o + 96)) .full (leBytes128 qu6) ∗
     ptsTo (spF + BitVec.ofNat 64 (o + 112)) .full (leBytes128 qu7)) =
    ptsTo (spF + BitVec.ofNat 64 o) .full bsUc1 := by
  rw [hbsUc1]
  rcases merge_r (base := spF) (o1 := o + 96) (o2 := o + 112) (leBytes128_length qu6) (leBytes128_length qu7) (by omega) with ⟨e1, l1⟩
  rcases merge_r (base := spF) (o1 := o + 80) (o2 := o + 96) (leBytes128_length qu5) l1 (by omega) with ⟨e2, l2⟩
  rcases merge_r (base := spF) (o1 := o + 64) (o2 := o + 80) (leBytes128_length qu4) l2 (by omega) with ⟨e3, l3⟩
  rcases merge_r (base := spF) (o1 := o + 48) (o2 := o + 64) (leBytes128_length qu3) l3 (by omega) with ⟨e4, l4⟩
  rcases merge_r (base := spF) (o1 := o + 32) (o2 := o + 48) (leBytes128_length qu2) l4 (by omega) with ⟨e5, l5⟩
  rcases merge_r (base := spF) (o1 := o + 24) (o2 := o + 32) (leBytes64_length wu3) l5 (by omega) with ⟨e6, l6⟩
  rcases merge_r (base := spF) (o1 := o + 16) (o2 := o + 24) (leBytes64_length wu2) l6 (by omega) with ⟨e7, l7⟩
  rcases merge_r (base := spF) (o1 := o + 8) (o2 := o + 16) (leBytes64_length wu1) l7 (by omega) with ⟨e8, l8⟩
  rcases merge_r (base := spF) (o1 := o) (o2 := o + 8) (leBytes64_length wu0) l8 (by omega) with ⟨e9, _⟩
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]; simp only [List.append_assoc]

/-! ## 2. `0x1dfc..0x1ed8` & `0x1df8`: `Ct1Sampled` EK Chunk Entry -/

set_option maxHeartbeats 400000 in
theorem ct1Sampled_ek_0x1dfc_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb r : MachineRegs) (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (chunk : Chunk) (ack : Bool)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx29 : r.x29 = (rb.sp - 0x10a0#64) + 0x1040#64)
    (hx19 : r.x19 = outPtr) (hx1 : r.x1 = selfPtr)
    (hx20 : r.x20 = msg.epoch) (hx21 : r.x21 = polyEncTagWord s.sending_ct1)
    (hx22 : r.x22 = (rb.sp - 0x10a0#64) + 0x710#64) (hx23 : r.x23 = msgPtr)
    (hx24 : r.x24 = (rb.sp - 0x10a0#64) + 0xee0#64)
    (hx26 : r.x26 = if ack then 1#64 else 0#64) (hx28 : r.x28 = selfPtr + 0x108#64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hwf : DecoderRecvWf s.receiving_ek)
    (heq : msg.epoch = s.uc.epoch)
    (hpay : (ack = false ∧ msg.payload = .ek chunk) ∨ (ack = true ∧ msg.payload = .ekCt1Ack chunk))
    (hnp : !(States.recv K (.ct1Sampled s) msg).isPanic = true)
    (hp_ge : statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physAvail)
    (hs_ge : statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsAvail)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl) :
    let spF := rb.sp - 0x10a0#64
    let stackNeed := statesRecvStackNeed deps contracts
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1dfc#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       ptsToUninit spF 0x1b0 ∗
       EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit (spF + 0x3a0#64) 0x370 ∗
       ptsToUninit (spF + 0x710#64) 0x380 ∗
       ptsToUninit (spF + 0xa90#64) 0x570 ∗
       FrameSavedOwn rb stackNeed ∗
       ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
       PolyEncBodyOwn m.Block (selfPtr + 8#64) s.sending_ct1 ∗
       UnchunkedCt1SentOwn m.Block (selfPtr + 0x190#64) .full s.uc ∗
       PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
       MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
          (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail
          (statesRecvPhysNeed deps contracts (.ct1Sampled s))
          (statesRecvSlotsNeed deps contracts (.ct1Sampled s))
          stackNeed).post rb rb') := by
  dsimp only
  rcases ct1Sampled_recv_ek_inv K s msg chunk ack heq hpay hnp with
    ⟨d1, optMsg, hadd_ok, hdec_ok, hinv_none, hinv_some⟩
  refine reaches_with_subAtom statesRecvAtom ct1SampledEkEntrySubAtom 0x1df8 4 hcode rfl
    ct1SampledEkEntrySubAtom_ok fun _ liftSym liftAtom => ?_
  have hv44 : (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8).veneerAt
      ct1SampledEkEntrySubAtom.id 0x44 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x1e3c (by decide))
  have hv50 : (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8).veneerAt
      ct1SampledEkEntrySubAtom.id 0x50 = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x1e48 (by decide))
  have hv5c : (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8).veneerAt
      ct1SampledEkEntrySubAtom.id 0x5c = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x1e54 (by decide))
  have hv7c : (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8).veneerAt
      ct1SampledEkEntrySubAtom.id 0x7c = none :=
    shiftAtomPl_veneer_none rfl (hpl.ven_states_recv 0x1e74 (by decide))
  have hmc_sn : 0 ≤ statesRecvStackNeed deps contracts - 0x10a0 := Nat.zero_le _
  have hadd_sn : deps.addChunkSN ≤ statesRecvStackNeed deps contracts - 0x10a0 := by
    unfold statesRecvStackNeed StatesRecvArmHelpers.statesRecvMaxCalleeSN
    rw [Nat.add_sub_cancel_left]
    repeat (first | apply Nat.le_max_left | apply le_max_chain)
  have hdec_sn : deps.decodedMsgSN ≤ statesRecvStackNeed deps contracts - 0x10a0 := by
    unfold statesRecvStackNeed StatesRecvArmHelpers.statesRecvMaxCalleeSN
    rw [Nat.add_sub_cancel_left]
    repeat (first | apply Nat.le_max_left | apply le_max_chain)
  have hrek_sn : contracts.ct1RecvEkSN ≤ statesRecvStackNeed deps contracts - 0x10a0 := by
    unfold statesRecvStackNeed StatesRecvArmHelpers.statesRecvMaxCalleeSN
    rw [Nat.add_sub_cancel_left]
    repeat (first | apply Nat.le_max_left | apply le_max_chain)
  have hspF16 : (rb.sp - 0x10a0#64).toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  have ha90_al := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0xa90) (sz := 0x190)
    (by decide) (by decide) (by decide) (by decide)
  have hec8_al := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0xec8) (sz := 24)
    (by decide) (by decide) (by decide) (by decide)
  have he40_al := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0xe40) (sz := 0x80)
    (by decide) (by decide) (by decide) (by decide)
  have h710_al80 := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0x710) (sz := 0x80)
    (by decide) (by decide) (by decide) (by decide)
  have hee0_al := sp_sub_add_bnd_al8 hsp16 hsp_bnd (off := 0xee0) (sz := 0x80)
    (by decide) (by decide) (by decide) (by decide)
  have h190_bnd : (selfPtr + 0x190#64).toNat + 0x80 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 0x190) (n2 := 0x80) (by omega)
  have h210_bnd : (selfPtr + 0x210#64).toNat + 0x190 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 0x210) (n2 := 0x190) (by omega)
  have hpay_or : msg.payload = .hdr chunk ∨ msg.payload = .ek chunk ∨ msg.payload = .ekCt1Ack chunk := by
    rcases hpay with ⟨_, hp⟩ | ⟨_, hp⟩
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hp)
  refine Reaches.mono_pre
    (show _ ⊢ _ by sep_rw [messageOwn_expose_chunk msgPtr dqMsg msg hpay_or]; exact Entails.rfl) ?_
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro restMsg
  refine reaches_pure_focus (φ := (msgPtr + 0x0a#64).toNat + 34 ≤ 2 ^ 64 ∧
      ((ptsToU64 msgPtr dqMsg msg.epoch ∗
        Carbon.ptsToU8 (msgPtr + 8#64) dqMsg (StatesRecvArmSendCtAux.msgTagByte msg.payload) ∗
        ChunkOwn (msgPtr + 0x0a#64) dqMsg chunk ∗ restMsg) ⊢ MessageOwn msgPtr dqMsg msg)) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  rintro ⟨hchunk_bnd, hmsg_pack⟩
  refine reaches_reloc_focus (relocatable_unchunkedCt1SentOwn m.Block s.uc) h190_bnd
    (fun bsUc Huc hUc hrecUc => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ek) h210_bnd
    (fun bsD0 Hd0 hD0 hrecD0 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  rcases decompose_128_q8 hUc with ⟨qu0, qu1, qu2, qu3, qu4, qu5, qu6, qu7, hbsUc⟩
  have hself_uc : ptsTo (selfPtr + 0x190#64) .full bsUc =
      (ptsTo (selfPtr + 400#64) .full (leBytes128 qu0 ++ leBytes128 qu1) ∗
       ptsTo (selfPtr + 432#64) .full (leBytes128 qu2 ++ leBytes128 qu3) ∗
       ptsTo (selfPtr + 464#64) .full (leBytes128 qu4 ++ leBytes128 qu5) ∗
       ptsTo (selfPtr + 496#64) .full (leBytes128 qu6 ++ leBytes128 qu7)) := by
    rw [hbsUc]
    rcases merge_r (base := selfPtr) (o1 := 464) (o2 := 496) (pair128_len qu4 qu5) (pair128_len qu6 qu7) with ⟨e1, l1⟩
    rcases merge_r (base := selfPtr) (o1 := 432) (o2 := 464) (pair128_len qu2 qu3) l1 with ⟨e2, l2⟩
    rcases merge_r (base := selfPtr) (o1 := 400) (o2 := 432) (pair128_len qu0 qu1) l2 with ⟨e3, _⟩
    rw [e1, e2, e3]
  rw [hself_uc]
  rw [u_split_off (rb.sp - 0x10a0#64) (o1 := 0xa90) (o2 := 0xc20) (n1 := 400) (n2 := 992),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xc20) (o2 := 0xe40) (n1 := 544) (n2 := 448),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xe40) (o2 := 0xe50) (n1 := 16) (n2 := 432),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xe50) (o2 := 0xe60) (n1 := 16) (n2 := 416),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xe60) (o2 := 0xe70) (n1 := 16) (n2 := 400),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xe70) (o2 := 0xe80) (n1 := 16) (n2 := 384),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xe80) (o2 := 0xe90) (n1 := 16) (n2 := 368),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xe90) (o2 := 0xea0) (n1 := 16) (n2 := 352),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xea0) (o2 := 0xeb0) (n1 := 16) (n2 := 336),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xeb0) (o2 := 0xec0) (n1 := 16) (n2 := 320),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xec0) (o2 := 0xec8) (n1 := 8) (n2 := 312),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xec8) (o2 := 0xee0) (n1 := 24) (n2 := 288),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xee0) (o2 := 0xf60) (n1 := 128) (n2 := 160),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xf60) (o2 := 0xf68) (n1 := 8) (n2 := 152),
      u_split_off (rb.sp - 0x10a0#64) (o1 := 0xf68) (o2 := 0xfd0) (n1 := 104) (n2 := 48)]
  have hr : r = { r with
      sp := rb.sp - 0x10a0#64, x29 := (rb.sp - 0x10a0#64) + 0x1040#64,
      x19 := outPtr, x1 := selfPtr, x20 := msg.epoch, x21 := polyEncTagWord s.sending_ct1,
      x22 := (rb.sp - 0x10a0#64) + 0x710#64, x23 := msgPtr,
      x24 := (rb.sp - 0x10a0#64) + 0xee0#64, x26 := (if ack then 1#64 else 0#64),
      x28 := selfPtr + 0x108#64 } := by
    cases r; dsimp only at hrsp hx29 hx19 hx1 hx20 hx21 hx22 hx23 hx24 hx26 hx28 ⊢
    subst hrsp; subst hx29; subst hx19; subst hx1; subst hx20; subst hx21
    subst hx22; subst hx23; subst hx24; subst hx26; subst hx28; rfl
  rw [hr]
  unfold FrameSavedOwn
  sym_steps 16
  sym_call (liftSym (deps.memcpy_ok .full bsD0))
  -- Reclaim selfPtr + 528 (bsD0) -> uninit, reconstitute PolyDecoderOwn at spF + 2704
  refine reaches_bupd_focus (bupd_uninit_ptsTo (selfPtr + 528#64) bsD0 hD0) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_bupd_focus (Entails.trans (hrecD0 ((rb.sp - 0x10a0#64) + 2704#64) ha90_al.1) (bupd_intro _)) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  -- Merge spF + 3648..3776 back into ptsTo (spF + 3648) bsUc and selfPtr + 400..528 back into ptsTo (selfPtr + 400) bsUc
  have hsp_uc : (ptsTo ((rb.sp - 0x10a0#64) + 3648#64) .full (leBytes128 qu0) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 3664#64) .full (leBytes128 qu1) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 3680#64) .full (leBytes128 qu2) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 3696#64) .full (leBytes128 qu3) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 3712#64) .full (leBytes128 qu4) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 3728#64) .full (leBytes128 qu5) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 3744#64) .full (leBytes128 qu6) ∗
      ptsTo ((rb.sp - 0x10a0#64) + 3760#64) .full (leBytes128 qu7)) =
      ptsTo ((rb.sp - 0x10a0#64) + 3648#64) .full bsUc := by
    rw [hbsUc]
    rcases merge_r (base := rb.sp - 0x10a0#64) (o1 := 3744) (o2 := 3760) (leBytes128_length qu6) (leBytes128_length qu7) with ⟨e1, l1⟩
    rcases merge_r (base := rb.sp - 0x10a0#64) (o1 := 3728) (o2 := 3744) (leBytes128_length qu5) l1 with ⟨e2, l2⟩
    rcases merge_r (base := rb.sp - 0x10a0#64) (o1 := 3712) (o2 := 3728) (leBytes128_length qu4) l2 with ⟨e3, l3⟩
    rcases merge_r (base := rb.sp - 0x10a0#64) (o1 := 3696) (o2 := 3712) (leBytes128_length qu3) l3 with ⟨e4, l4⟩
    rcases merge_r (base := rb.sp - 0x10a0#64) (o1 := 3680) (o2 := 3696) (leBytes128_length qu2) l4 with ⟨e5, l5⟩
    rcases merge_r (base := rb.sp - 0x10a0#64) (o1 := 3664) (o2 := 3680) (leBytes128_length qu1) l5 with ⟨e6, l6⟩
    rcases merge_r (base := rb.sp - 0x10a0#64) (o1 := 3648) (o2 := 3664) (leBytes128_length qu0) l6 with ⟨e7, _⟩
    rw [e1, e2, e3, e4, e5, e6, e7]; simp only [List.append_assoc]
  sep_rw [Entails.of_eq hsp_uc]
  sep_rw [Entails.of_eq hself_uc.symm]
  -- Step 1e40..1e48: PolyDecoder::add_chunk
  have hpn_all : deps.addChunkPhysNeed + deps.decodedMsgPhysNeed s.receiving_ek.ptsNeeded +
      contracts.sendCt2PN s.uc.ct1.length + contracts.sendCt2EncPN ≤ physAvail := hp_ge
  have hsln_all : deps.addChunkSlotsNeed + deps.decodedMsgSlotsNeed s.receiving_ek.ptsNeeded +
      contracts.sendCt2SlN + contracts.sendCt2EncSlN ≤ slotsAvail := hs_ge
  have hpn_add : deps.addChunkPhysNeed ≤ physAvail := by omega
  have hsln_add : deps.addChunkSlotsNeed ≤ slotsAvail := by omega
  have hd0_wf : PolyDecoderWf s.receiving_ek := hwf.1
  sym_steps 2
  sym_call (liftSym (deps.poly_add_chunk_ok
    ((rb.sp - 0x10a0#64) + 2704#64) (msgPtr + 10#64) dqMsg s.receiving_ek d1 chunk physAvail slotsAvail))
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro pa1
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro sa1
  refine reaches_pure_focus (φ := physAvail - deps.addChunkPhysNeed ≤ pa1 ∧
      slotsAvail - deps.addChunkSlotsNeed ≤ sa1 ∧
      PolyDecoderWf d1 ∧ d1.ptsNeeded = s.receiving_ek.ptsNeeded) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  rintro ⟨hpa1, hsa1, hd1_wf, hd1_pts⟩
  have hd1_rwf : DecoderRecvWf d1 := ⟨hd1_wf, by rw [hd1_pts]; exact hwf.2⟩
  -- Re-pack MessageOwn right after add_chunk
  refine reaches_bupd_focus (Entails.trans hmsg_pack (bupd_intro _)) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  -- Step 1e4c..1e54: PolyDecoder::decoded_message
  have hpn_dec : deps.decodedMsgPhysNeed d1.ptsNeeded ≤ pa1 := by rw [hd1_pts]; omega
  have hsln_dec : deps.decodedMsgSlotsNeed d1.ptsNeeded ≤ sa1 := by rw [hd1_pts]; omega
  sym_steps 2
  sym_call (liftSym (deps.poly_decoded_msg_ok
    ((rb.sp - 0x10a0#64) + 2704#64) ((rb.sp - 0x10a0#64) + 3784#64) .full d1 optMsg pa1 sa1))
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro pa2
  refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro sa2
  refine reaches_pure_focus (φ := pa1 - deps.decodedMsgPhysNeed d1.ptsNeeded ≤ pa2 ∧
      sa1 - deps.decodedMsgSlotsNeed d1.ptsNeeded ≤ sa2) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  rintro ⟨hpa2, hsa2⟩
  rw [hd1_pts] at hpa2 hsa2
  -- Branch on optMsg
  cases optMsg with
  | none =>
    have hrecv_eq := hinv_none rfl
    unfold SpqrOptByteVecOwn; dsimp only
    refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro tail16
    refine reaches_pure_focus (φ := ((rb.sp - 0x10a0#64) + 3784#64).toNat + 24 ≤ 2 ^ 64 ∧ tail16.length = 16) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    rintro ⟨_, htail16⟩
    sym_steps 3
    have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8).atomAddr
        ct1SampledEkEntrySubAtom.id + 0x37c#64 = pl.atomAddr statesRecvAtom.id + 0x2174#64 := by
      rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc]
    let spF := rb.sp - 0x10a0#64
    have hself_uc_pack : (ptsTo (selfPtr + 0x190#64) .full bsUc ∗ Huc) ⊢
        |==> UnchunkedCt1SentOwn m.Block (selfPtr + 0x190#64) .full s.uc :=
      Entails.trans (hrecUc (selfPtr + 0x190#64) h190_bnd) (bupd_intro _)
    have hc20_rec : (ptsToUninit (spF + 3104#64) 544 ∗ ptsTo (spF + 3648#64) .full bsUc ∗
        ptsToUninit (spF + 3776#64) 8 ∗ ptsToU64 (spF + 3784#64) .full vecNoneNicheWord ∗
        ptsTo ((spF + 3784#64) + 8#64) .full tail16 ∗
        ptsToUninit (spF + 3808#64) 128 ∗ ptsToUninit (spF + 3936#64) 8 ∗
        ptsToUninit (spF + 3944#64) 104 ∗ ptsToUninit (spF + 4048#64) 48) ⊢
        |==> ptsToUninit (spF + 0xc20#64) 0x3e0 := by
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      have s1 := bupd_uninit_join_off spF (o1 := 3944) (o2 := 4048) (n1 := 104) (n2 := 48) (n := 152) (bupd_intro _) (bupd_intro _)
      have s2 := bupd_uninit_join_off spF (o1 := 3936) (o2 := 3944) (n1 := 8) (n2 := 152) (n := 160) (bupd_intro _) s1
      have s3 := bupd_uninit_join_off spF (o1 := 3808) (o2 := 3936) (n1 := 128) (n2 := 160) (n := 288) (bupd_intro _) s2
      have s4 := bupd_uninit_join_off spF (o1 := 3792) (o2 := 3808) (n1 := 16) (n2 := 288) (n := 304)
        (bupd_uninit_ptsTo (spF + 3792#64) tail16 htail16) s3
      have s5 := bupd_uninit_join_off spF (o1 := 3784) (o2 := 3792) (n1 := 8) (n2 := 304) (n := 312)
        (bupd_uninit_u64 (spF + 3784#64) vecNoneNicheWord) s4
      have s6 := bupd_uninit_join_off spF (o1 := 3776) (o2 := 3784) (n1 := 8) (n2 := 312) (n := 320) (bupd_intro _) s5
      have s7 := bupd_uninit_join_off spF (o1 := 3648) (o2 := 3776) (n1 := 128) (n2 := 320) (n := 448)
        (bupd_uninit_ptsTo (spF + 3648#64) bsUc hUc) s6
      exact Entails.trans (by sep_perm)
        (bupd_uninit_join_off spF (o1 := 3104) (o2 := 3648) (n1 := 544) (n2 := 448) (n := 992) (bupd_intro _) s7)
    refine reaches_bupd_focus hself_uc_pack ?_ (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_bupd_focus hc20_rec ?_ (hperm := by sep_frame; try exact Entails.rfl)
    sep_rw [Entails.of_eq (u_split_off spF (o1 := 0x3a0) (o2 := 0x710) (n1 := 880) (n2 := 896) (n := 0x6f0)).symm]
    refine reaches_drop_subAtom ct1SampledEkEntrySubAtom
      (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8) ?_
    refine reaches_bind_regs fun rCur hrCur => ?_
    exact Reaches.mono_pre
      (by unfold FrameSavedOwn; dsimp only [spF]; sep_frame; try exact Entails.rfl)
      (ct1Sampled_none_reaches deps contracts ack rb rCur outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg d1 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 physAvail slotsAvail pa2 sa2
        hsp16 hsp_bnd (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        hout_al hout_bnd hself_bnd hb1d0 hb1e0 hb210 hb390
        (by dsimp only [statesRecvPhysNeed]; omega) (by dsimp only [statesRecvSlotsNeed]; omega)
        hcode hpl hrecv_eq)
  | some ek =>
    rcases hinv_some ek rfl with ⟨hinv_err, hinv_ok⟩
    rcases ct1Sent_recv_ek_eq_epoch K s.uc msg.epoch ek heq with ⟨hrek_np, hrek_ct1⟩
    unfold SpqrOptByteVecOwn; dsimp only
    refine Reaches.mono_pre
      (show _ ⊢ _ by sep_rw [spqrByteVecOwn_reloc_word0 m.Block ((rb.sp - 0x10a0#64) + 3784#64) ek]; exact Entails.rfl) ?_
    refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro bsEk
    refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro Hek
    refine reaches_pure_focus (φ := bsEk.length = 24 ∧
        word64OfBytesLE bsEk 0 ≠ vecNoneNicheWord ∧
        word64OfBytesLE bsEk 0 ≠ ChunkedRecvPlacement.resultErrNicheWord ∧
        (∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
          (ptsTo dst .full bsEk ∗ Hek) ⊢ SpqrByteVecOwn m.Block dst .full ek)) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    rintro ⟨hbsEk, hw0_ek_ne, _, hrecEk⟩
    rcases bs_words3 hbsEk with ⟨wek0, wek1, wek2, rfl⟩
    have hwek0_eq : word64OfBytesLE (leBytes64 wek0 ++ (leBytes64 wek1 ++ leBytes64 wek2)) 0 = wek0 :=
      Carbon.word64OfBytesLE_append_leBytes64_zero wek0 _
    rw [hwek0_eq] at hw0_ek_ne
    rcases add_one_ne_zero_of_ne_niche hw0_ek_ne with ⟨hwek_beq, hwek_dec⟩
    have hek_sp : ptsTo ((rb.sp - 0x10a0#64) + 3784#64) .full (leBytes64 wek0 ++ (leBytes64 wek1 ++ leBytes64 wek2)) =
        (ptsToU64 ((rb.sp - 0x10a0#64) + 3784#64) .full wek0 ∗
         ptsTo ((rb.sp - 0x10a0#64) + 3792#64) .full (leBytes64 wek1 ++ leBytes64 wek2)) :=
      (ptsTo_merge_off (rb.sp - 0x10a0#64) 3784 3792 (leBytes64 wek0) (leBytes64 wek1 ++ leBytes64 wek2) rfl (by simp)).symm
    rw [hek_sp]
    sym_steps 2
    try simp only [hwek_beq, hwek_dec]
    sym_steps 1
    -- Re-pack ek SpqrByteVecOwn at spF + 3784, reclaim selfPtr + 0x190..0x3a0 -> 0x210 uninit, pack s.uc at spF + 3648
    sep_rw [Entails.of_eq hek_sp.symm]
    refine reaches_bupd_focus
      (Entails.trans (hrecEk ((rb.sp - 0x10a0#64) + 3784#64) hec8_al.1) (bupd_intro _)) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    have hself_210 : (ptsTo (selfPtr + 0x190#64) .full bsUc ∗ ptsToUninit (selfPtr + 528#64) 400) ⊢
        |==> ptsToUninit (selfPtr + 0x190#64) 0x210 :=
      bupd_uninit_join_off selfPtr (o1 := 400) (o2 := 528) (n1 := 128) (n2 := 400) (n := 528)
        (bupd_uninit_ptsTo (selfPtr + 400#64) bsUc hUc) (bupd_intro _)
    refine reaches_bupd_focus hself_210 ?_ (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_bupd_focus
      (Entails.trans (hrecUc ((rb.sp - 0x10a0#64) + 3648#64) he40_al.1) (bupd_intro _)) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    rw [u_split_off (rb.sp - 0x10a0#64) (o1 := 0x710) (o2 := 0x790) (n1 := 128) (n2 := 768)]
    -- Step 1e64..1e74: Ct1Sent::recv_ek
    have hrek_np' : (!(s.uc.recv_ek K msg.epoch ek).isPanic) = true := by simpa using hrek_np
    sym_steps 4
    sym_call (liftAtom (contracts.ct1_recv_ek_ok
      ((rb.sp - 0x10a0#64) + 1808#64) ((rb.sp - 0x10a0#64) + 3648#64) ((rb.sp - 0x10a0#64) + 3784#64)
      s.uc msg.epoch ek pa2 sa2) (by decide))
    refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro pa3
    refine reaches_pure_focus (φ := pa2 ≤ pa3) ?_ (hperm := by sep_frame; try exact Entails.rfl); intro hpa3
    cases hrek_res : s.uc.recv_ek K msg.epoch ek with
    | error e =>
      cases e with
      | panic p =>
        simp [hrek_res, CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hrek_np
      | err err =>
        have hrecv_eq := hinv_err err hrek_res
        unfold Ct1SentRecvEkResOwn; dsimp only
        refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro tail96
        refine reaches_pure_focus (φ := ((rb.sp - 0x10a0#64) + 1808#64).toNat + 128 ≤ 2 ^ 64 ∧ tail96.length = 96) ?_
          (hperm := by sep_frame; try exact Entails.rfl)
        rintro ⟨_, htail96⟩
        have h718_bnd : (((rb.sp - 0x10a0#64) + 1808#64) + 8#64).toNat + 24 ≤ 2 ^ 64 :=
          add_ofNat_bound (ptr := (rb.sp - 0x10a0#64) + 1808#64) (n1 := 8) (n2 := 24) (by omega)
        refine reaches_reloc_focus (relocatable_spqrErrorOwn err) h718_bnd
          (fun bsErr Herr hbsErr hrecErr => ?_) (hperm := by sep_frame; try exact Entails.rfl)
        rcases bs_words3 hbsErr with ⟨w718, w720, w728, rfl⟩
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        have herr_sp : ptsTo ((rb.sp - 0x10a0#64) + 1816#64) .full (leBytes64 w718 ++ (leBytes64 w720 ++ leBytes64 w728)) =
            (ptsToU64 ((rb.sp - 0x10a0#64) + 1816#64) .full w718 ∗
             ptsToU64 ((rb.sp - 0x10a0#64) + 1824#64) .full w720 ∗
             ptsToU64 ((rb.sp - 0x10a0#64) + 1832#64) .full w728) := by
          unfold Carbon.ptsToU64
          rcases merge_r (base := rb.sp - 0x10a0#64) (o1 := 1824) (o2 := 1832) (leBytes64_length w720) (leBytes64_length w728) with ⟨e1, l1⟩
          rcases merge_r (base := rb.sp - 0x10a0#64) (o1 := 1816) (o2 := 1824) (leBytes64_length w718) l1 with ⟨e2, _⟩
          rw [e1, e2]
        rw [herr_sp]
        sym_steps 6
        have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8).atomAddr
            ct1SampledEkEntrySubAtom.id + 0x76c#64 = pl.atomAddr statesRecvAtom.id + 0x2564#64 := by
          rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
        rw [hpc]
        let spF := rb.sp - 0x10a0#64
        have ha90_rec : (ptsToUninit spF 0x1b0 ∗
            EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
            ptsToUninit (spF + 0x3a0#64) 0x370 ∗
            ptsToU64 (spF + 1808#64) .full vecNoneNicheWord ∗
            ptsToU64 (spF + 1816#64) .full w718 ∗
            ptsToU64 (spF + 1824#64) .full w720 ∗
            ptsToU64 (spF + 1832#64) .full w728 ∗
            ptsTo (spF + 1840#64) .full tail96 ∗
            ptsToUninit (spF + 1936#64) 768) ⊢ |==> ptsToUninit spF 0xa90 := by
          have e1 := bupd_uninit_join_off spF (o1 := 1840) (o2 := 1936) (n1 := 96) (n2 := 768) (n := 864)
            (bupd_uninit_ptsTo (spF + 1840#64) tail96 htail96) (bupd_intro _)
          have e2 := bupd_uninit_join_off spF (o1 := 1832) (o2 := 1840) (n1 := 8) (n2 := 864) (n := 872)
            (bupd_uninit_u64 (spF + 1832#64) w728) e1
          have e3 := bupd_uninit_join_off spF (o1 := 1824) (o2 := 1832) (n1 := 8) (n2 := 872) (n := 880)
            (bupd_uninit_u64 (spF + 1824#64) w720) e2
          have e4 := bupd_uninit_join_off spF (o1 := 1816) (o2 := 1824) (n1 := 8) (n2 := 880) (n := 888)
            (bupd_uninit_u64 (spF + 1816#64) w718) e3
          have e5 := bupd_uninit_join_off spF (o1 := 1808) (o2 := 1816) (n1 := 8) (n2 := 888) (n := 896)
            (bupd_uninit_u64 (spF + 1808#64) vecNoneNicheWord) e4
          have e6 := bupd_uninit_join_off spF (o1 := 928) (o2 := 1808) (n1 := 880) (n2 := 896) (n := 1776)
            (bupd_intro _) e5
          have e7 := bupd_uninit_join_off spF (o1 := 432) (o2 := 928) (n1 := 496) (n2 := 1776) (n := 2272)
            (StatesRecvArmBase.epilogueStage_reclaim spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 hb1d0 hb1e0 hb210 hb390) e6
          exact Entails.trans (by sep_perm)
            (StatesRecvArmHelpers.bupd_uninit_join_zero spF (n1 := 432) (n2 := 2272) (n := 2704) (bupd_intro _) e7)
        have hc20_rec : (ptsToUninit (spF + 3104#64) 544 ∗ ptsToUninit (spF + 3648#64) 128 ∗
            ptsToUninit (spF + 3776#64) 8 ∗ ptsToUninit (spF + 3784#64) 24 ∗
            ptsToUninit (spF + 3808#64) 128 ∗ ptsToUninit (spF + 3936#64) 8 ∗
            ptsToUninit (spF + 3944#64) 104 ∗ ptsToUninit (spF + 4048#64) 48) ⊢
            |==> ptsToUninit (spF + 0xc20#64) 0x3e0 := by
          have s1 := bupd_uninit_join_off spF (o1 := 3944) (o2 := 4048) (n1 := 104) (n2 := 48) (n := 152) (bupd_intro _) (bupd_intro _)
          have s2 := bupd_uninit_join_off spF (o1 := 3936) (o2 := 3944) (n1 := 8) (n2 := 152) (n := 160) (bupd_intro _) s1
          have s3 := bupd_uninit_join_off spF (o1 := 3808) (o2 := 3936) (n1 := 128) (n2 := 160) (n := 288) (bupd_intro _) s2
          have s4 := bupd_uninit_join_off spF (o1 := 3784) (o2 := 3808) (n1 := 24) (n2 := 288) (n := 312) (bupd_intro _) s3
          have s5 := bupd_uninit_join_off spF (o1 := 3776) (o2 := 3784) (n1 := 8) (n2 := 312) (n := 320) (bupd_intro _) s4
          have s6 := bupd_uninit_join_off spF (o1 := 3648) (o2 := 3776) (n1 := 128) (n2 := 320) (n := 448) (bupd_intro _) s5
          exact Entails.trans (by sep_perm)
            (bupd_uninit_join_off spF (o1 := 3104) (o2 := 3648) (n1 := 544) (n2 := 448) (n := 992) (bupd_intro _) s6)
        refine reaches_bupd_focus ha90_rec ?_ (hperm := by sep_frame; try exact Entails.rfl)
        refine reaches_bupd_focus hc20_rec ?_ (hperm := by sep_frame; try exact Entails.rfl)
        refine reaches_drop_subAtom ct1SampledEkEntrySubAtom
          (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8) ?_
        refine reaches_bind_regs fun rCur hrCur => ?_
        exact Reaches.mono_pre
          (by unfold FrameSavedOwn; dsimp only [spF]; sep_frame; try exact Entails.rfl)
          (ct1Sampled_err_reaches deps contracts rb rCur outPtr selfPtr msgPtr dqMsg dqLog logVal
            s msg d1 err w718 w720 w728 Herr physAvail slotsAvail pa3 sa2
            hsp16 hsp_bnd (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
            (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
            hout_al hout_bnd hself_al hself_bnd
            (by dsimp only [statesRecvPhysNeed]; omega) (by dsimp only [statesRecvSlotsNeed]; omega)
            hcode hpl (hrecErr (outPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 24) (by omega)))
            hrecv_eq)
    | ok uc1 =>
      rcases hinv_ok uc1 hrek_res with ⟨hinv_still, hinv_done⟩
      have hct1_eq := hrek_ct1 uc1 hrek_res
      unfold Ct1SentRecvEkResOwn; dsimp only
      refine Reaches.mono_pre
        (show _ ⊢ _ by sep_rw [unchunkedCt1SentEkReceived_reloc_word0 m.Block ((rb.sp - 0x10a0#64) + 1808#64) uc1]; exact Entails.rfl) ?_
      refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro bsUc1
      refine reaches_open_exists ?_ (hperm := by sep_frame; try exact Entails.rfl); intro Huc1
      refine reaches_pure_focus (φ := bsUc1.length = 128 ∧
          word64OfBytesLE bsUc1 0 ≠ vecNoneNicheWord ∧
          (∀ dst : BitVec 64, dst.toNat + 0x80 ≤ 2 ^ 64 →
            (ptsTo dst .full bsUc1 ∗ Huc1) ⊢ UnchunkedCt1SentEkReceivedOwn m.Block dst .full uc1)) ?_
        (hperm := by sep_frame; try exact Entails.rfl)
      rintro ⟨hUc1, hw0_uc1_ne, hrecUc1⟩
      rcases decompose_128_w4_q6 hUc1 with
        ⟨wu0, wu1, wu2, wu3, qu2, qu3, qu4, qu5, qu6, qu7, hwu0_eq, huc1_t16, huc1_d16, hbsUc1⟩
      rw [← hwu0_eq] at hw0_uc1_ne
      rcases add_one_ne_zero_of_ne_niche hw0_uc1_ne with ⟨hwu_beq, hwu_dec⟩
      have h710_split : ptsTo ((rb.sp - 0x10a0#64) + 1808#64) .full bsUc1 =
          (ptsToU64 ((rb.sp - 0x10a0#64) + 1808#64) .full wu0 ∗
           ptsToU64 ((rb.sp - 0x10a0#64) + 1816#64) .full wu1 ∗
           ptsToU64 ((rb.sp - 0x10a0#64) + 1824#64) .full wu2 ∗
           ptsToU64 ((rb.sp - 0x10a0#64) + 1832#64) .full wu3 ∗
           ptsTo ((rb.sp - 0x10a0#64) + 1840#64) .full (leBytes128 qu2) ∗
           ptsTo ((rb.sp - 0x10a0#64) + 1856#64) .full (leBytes128 qu3) ∗
           ptsTo ((rb.sp - 0x10a0#64) + 1872#64) .full (leBytes128 qu4) ∗
           ptsTo ((rb.sp - 0x10a0#64) + 1888#64) .full (leBytes128 qu5) ∗
           ptsTo ((rb.sp - 0x10a0#64) + 1904#64) .full (leBytes128 qu6) ∗
           ptsTo ((rb.sp - 0x10a0#64) + 1920#64) .full (leBytes128 qu7)) := by
        unfold Carbon.ptsToU64
        exact (uc1_128_ptsTo_eq (rb.sp - 0x10a0#64) 1808 bsUc1 wu0 wu1 wu2 wu3 qu2 qu3 qu4 qu5 qu6 qu7 hbsUc1).symm
      rw [h710_split]
      sym_steps 5
      try simp only [hwu_beq, hwu_dec]
      sym_steps 1
      -- Merge 0x710+0x718 and 0x720+0x728 into 16 B for ldr q0 / ldr q1, and split 0xee0..0xf60
      sep_rw [Entails.of_eq (ptsTo_merge_off (rb.sp - 0x10a0#64) 1808 1816 (leBytes64 wu0) (leBytes64 wu1) rfl (by simp))]
      sep_rw [Entails.of_eq (ptsTo_merge_off (rb.sp - 0x10a0#64) 1824 1832 (leBytes64 wu2) (leBytes64 wu3) rfl (by simp))]
      rw [u_split_off (rb.sp - 0x10a0#64) (o1 := 3808) (o2 := 3816) (n1 := 8) (n2 := 120),
          u_split_off (rb.sp - 0x10a0#64) (o1 := 3816) (o2 := 3824) (n1 := 8) (n2 := 112),
          u_split_off (rb.sp - 0x10a0#64) (o1 := 3824) (o2 := 3832) (n1 := 8) (n2 := 104),
          u_split_off (rb.sp - 0x10a0#64) (o1 := 3832) (o2 := 3840) (n1 := 8) (n2 := 96),
          u_split_off (rb.sp - 0x10a0#64) (o1 := 3840) (o2 := 3856) (n1 := 16) (n2 := 80),
          u_split_off (rb.sp - 0x10a0#64) (o1 := 3856) (o2 := 3872) (n1 := 16) (n2 := 64),
          u_split_off (rb.sp - 0x10a0#64) (o1 := 3872) (o2 := 3888) (n1 := 16) (n2 := 48),
          u_split_off (rb.sp - 0x10a0#64) (o1 := 3888) (o2 := 3904) (n1 := 16) (n2 := 32),
          u_split_off (rb.sp - 0x10a0#64) (o1 := 3904) (o2 := 3920) (n1 := 16) (n2 := 16)]
      sym_steps 18
      -- Merge spF + 3808..3936 into ptsTo (spF + 0xee0) bsUc1 and reclaim 0x710..0xa90 + 0xc20..0xee0
      have hee0_merge : (ptsTo ((rb.sp - 0x10a0#64) + 3808#64) .full (leBytes64 wu0) ∗
          ptsTo ((rb.sp - 0x10a0#64) + 3816#64) .full (leBytes64 wu1) ∗
          ptsTo ((rb.sp - 0x10a0#64) + 3824#64) .full (leBytes64 wu2) ∗
          ptsTo ((rb.sp - 0x10a0#64) + 3832#64) .full (leBytes64 wu3) ∗
          ptsTo ((rb.sp - 0x10a0#64) + 3840#64) .full (leBytes128 qu2) ∗
          ptsTo ((rb.sp - 0x10a0#64) + 3856#64) .full (leBytes128 qu3) ∗
          ptsTo ((rb.sp - 0x10a0#64) + 3872#64) .full (leBytes128 qu4) ∗
          ptsTo ((rb.sp - 0x10a0#64) + 3888#64) .full (leBytes128 qu5) ∗
          ptsTo ((rb.sp - 0x10a0#64) + 3904#64) .full (leBytes128 qu6) ∗
          ptsTo ((rb.sp - 0x10a0#64) + 3920#64) .full (leBytes128 qu7)) =
          ptsTo ((rb.sp - 0x10a0#64) + 3808#64) .full bsUc1 :=
        uc1_128_ptsTo_eq (rb.sp - 0x10a0#64) 3808 bsUc1 wu0 wu1 wu2 wu3 qu2 qu3 qu4 qu5 qu6 qu7 hbsUc1
      sep_rw [Entails.of_eq hee0_merge]
      have h710_reclaim : (ptsTo ((rb.sp - 0x10a0#64) + 1808#64) .full (leBytes64 wu0 ++ leBytes64 wu1) ∗
          ptsTo ((rb.sp - 0x10a0#64) + 1824#64) .full (leBytes64 wu2 ++ leBytes64 wu3) ∗
          ptsTo ((rb.sp - 0x10a0#64) + 1840#64) .full (leBytes128 qu2) ∗
          ptsTo ((rb.sp - 0x10a0#64) + 1856#64) .full (leBytes128 qu3) ∗
          ptsTo ((rb.sp - 0x10a0#64) + 1872#64) .full (leBytes128 qu4) ∗
          ptsTo ((rb.sp - 0x10a0#64) + 1888#64) .full (leBytes128 qu5) ∗
          ptsTo ((rb.sp - 0x10a0#64) + 1904#64) .full (leBytes128 qu6) ∗
          ptsTo ((rb.sp - 0x10a0#64) + 1920#64) .full (leBytes128 qu7) ∗
          ptsToUninit ((rb.sp - 0x10a0#64) + 1936#64) 768) ⊢
          |==> ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 := by
        let spF := rb.sp - 0x10a0#64
        have u1 := bupd_uninit_join_off spF (o1 := 1920) (o2 := 1936) (n1 := 16) (n2 := 768) (n := 784)
          (bupd_uninit_ptsTo (spF + 1920#64) (leBytes128 qu7) (leBytes128_length qu7)) (bupd_intro _)
        have u2 := bupd_uninit_join_off spF (o1 := 1904) (o2 := 1920) (n1 := 16) (n2 := 784) (n := 800)
          (bupd_uninit_ptsTo (spF + 1904#64) (leBytes128 qu6) (leBytes128_length qu6)) u1
        have u3 := bupd_uninit_join_off spF (o1 := 1888) (o2 := 1904) (n1 := 16) (n2 := 800) (n := 816)
          (bupd_uninit_ptsTo (spF + 1888#64) (leBytes128 qu5) (leBytes128_length qu5)) u2
        have u4 := bupd_uninit_join_off spF (o1 := 1872) (o2 := 1888) (n1 := 16) (n2 := 816) (n := 832)
          (bupd_uninit_ptsTo (spF + 1872#64) (leBytes128 qu4) (leBytes128_length qu4)) u3
        have u5 := bupd_uninit_join_off spF (o1 := 1856) (o2 := 1872) (n1 := 16) (n2 := 832) (n := 848)
          (bupd_uninit_ptsTo (spF + 1856#64) (leBytes128 qu3) (leBytes128_length qu3)) u4
        have u6 := bupd_uninit_join_off spF (o1 := 1840) (o2 := 1856) (n1 := 16) (n2 := 848) (n := 864)
          (bupd_uninit_ptsTo (spF + 1840#64) (leBytes128 qu2) (leBytes128_length qu2)) u5
        have u7 := bupd_uninit_join_off spF (o1 := 1824) (o2 := 1840) (n1 := 16) (n2 := 864) (n := 880)
          (bupd_uninit_ptsTo (spF + 1824#64) (leBytes64 wu2 ++ leBytes64 wu3) rfl) u6
        exact Entails.trans (by sep_perm)
          (bupd_uninit_join_off spF (o1 := 1808) (o2 := 1824) (n1 := 16) (n2 := 880) (n := 896)
            (bupd_uninit_ptsTo (spF + 1808#64) (leBytes64 wu0 ++ leBytes64 wu1) rfl) u7)
      have hc20_2c0 : (ptsToUninit ((rb.sp - 0x10a0#64) + 3104#64) 544 ∗
          ptsToUninit ((rb.sp - 0x10a0#64) + 3648#64) 128 ∗
          ptsToUninit ((rb.sp - 0x10a0#64) + 3776#64) 8 ∗
          ptsToUninit ((rb.sp - 0x10a0#64) + 3784#64) 24) ⊢
          |==> ptsToUninit ((rb.sp - 0x10a0#64) + 0xc20#64) 0x2c0 := by
        let spF := rb.sp - 0x10a0#64
        have s1 := bupd_uninit_join_off spF (o1 := 3776) (o2 := 3784) (n1 := 8) (n2 := 24) (n := 32) (bupd_intro _) (bupd_intro _)
        have s2 := bupd_uninit_join_off spF (o1 := 3648) (o2 := 3776) (n1 := 128) (n2 := 32) (n := 160) (bupd_intro _) s1
        exact Entails.trans (by sep_perm)
          (bupd_uninit_join_off spF (o1 := 3104) (o2 := 3648) (n1 := 544) (n2 := 160) (n := 704) (bupd_intro _) s2)
      refine reaches_bupd_focus h710_reclaim ?_ (hperm := by sep_frame; try exact Entails.rfl)
      refine reaches_bupd_focus hc20_2c0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
      cases ack with
      | false =>
        have hrecv_eq := hinv_still rfl
        simp only [Bool.false_eq_true, ↓reduceIte]
        sym_steps 1
        have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8).atomAddr
            ct1SampledEkEntrySubAtom.id + 0x78c#64 = pl.atomAddr statesRecvAtom.id + 0x2584#64 := by
          rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
        rw [hpc]
        let spF := rb.sp - 0x10a0#64
        have h3a0_6f0 : (ptsToUninit (spF + 0x3a0#64) 0x370 ∗ ptsToUninit (spF + 0x710#64) 0x380) ⊢
            |==> ptsToUninit (spF + 0x3a0#64) 0x6f0 :=
          bupd_uninit_join_off spF (o1 := 928) (o2 := 1808) (n1 := 880) (n2 := 896) (n := 1776) (bupd_intro _) (bupd_intro _)
        have hf60_a0 : (ptsToUninit (spF + 3936#64) 8 ∗ ptsToUninit (spF + 3944#64) 104 ∗ ptsToUninit (spF + 4048#64) 48) ⊢
            |==> ptsToUninit (spF + 0xf60#64) 0xa0 := by
          have s1 := bupd_uninit_join_off spF (o1 := 3944) (o2 := 4048) (n1 := 104) (n2 := 48) (n := 152) (bupd_intro _) (bupd_intro _)
          exact Entails.trans (by sep_perm)
            (bupd_uninit_join_off spF (o1 := 3936) (o2 := 3944) (n1 := 8) (n2 := 152) (n := 160) (bupd_intro _) s1)
        refine reaches_bupd_focus h3a0_6f0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
        refine reaches_bupd_focus hf60_a0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
        refine reaches_drop_subAtom ct1SampledEkEntrySubAtom
          (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8) ?_
        refine reaches_bind_regs fun rCur hrCur => ?_
        exact Reaches.mono_pre
          (by unfold FrameSavedOwn; dsimp only [spF]; sep_frame; try exact Entails.rfl)
          (ct1Sampled_still_send_reaches deps contracts rb rCur outPtr selfPtr msgPtr dqMsg dqLog logVal
            s msg d1 uc1 bsUc1 Huc1 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
            physAvail slotsAvail pa3 sa2
            hsp16 hsp_bnd (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
            (by rw [hrCur]) (by rw [hrCur])
            (by rw [hrCur]; dsimp only; rw [leBytes128_append64_simp, huc1_t16])
            (by rw [hrCur]; dsimp only; rw [leBytes128_append64_simp, huc1_d16])
            hout_al hout_bnd hself_bnd hUc1 hrecUc1 hb1d0 hb1e0 hb210 hb390
            (by dsimp only [statesRecvPhysNeed]; omega) (by dsimp only [statesRecvSlotsNeed]; omega)
            hcode hpl hrecv_eq)
      | true =>
        rcases hinv_done rfl with ⟨uc2, ct2, mac, enc2, hs2, henc, hrecv_eq⟩
        simp only [↓reduceIte]
        sym_steps 1
        have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8).atomAddr
            ct1SampledEkEntrySubAtom.id + 0xe4#64 = pl.atomAddr statesRecvAtom.id + 0x1edc#64 := by
          rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
        rw [hpc]
        refine reaches_bupd_focus
          (Entails.trans (hrecUc1 ((rb.sp - 0x10a0#64) + 3808#64) hee0_al.1) (bupd_intro _)) ?_
          (hperm := by sep_frame; try exact Entails.rfl)
        refine reaches_drop_subAtom ct1SampledEkEntrySubAtom
          (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8) ?_
        refine reaches_bind_regs fun rCur hrCur => ?_
        exact Reaches.mono_pre
          (by unfold FrameSavedOwn; sep_frame; try exact Entails.rfl)
          (ct1Sampled_some_ack_step deps contracts rb rCur outPtr selfPtr msgPtr dqMsg dqLog logVal
            s msg d1 uc1 uc2 ct2 mac enc2 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
            physAvail slotsAvail pa3 sa2
            hsp16 hsp_bnd (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
            (by rw [hrCur]) (by rw [hrCur])
            hout_al hout_bnd hself_bnd hb1d0 hb1e0 hb210 hb390
            hct1_eq hs2 henc
            (by dsimp only [statesRecvPhysNeed] at hp_ge ⊢; omega)
            (by dsimp only [statesRecvSlotsNeed] at hs_ge ⊢; omega)
            hcode hpl hrecv_eq)

/-- `0x1df8`: `mov w26, wzr` followed by `ct1Sampled_ek_0x1dfc_reaches` (`ack = false`, `.ek chunk`). -/
theorem ct1Sampled_ek_0x1df8_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb r : MachineRegs) (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (chunk : Chunk)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx29 : r.x29 = (rb.sp - 0x10a0#64) + 0x1040#64)
    (hx19 : r.x19 = outPtr) (hx1 : r.x1 = selfPtr)
    (hx20 : r.x20 = msg.epoch) (hx21 : r.x21 = polyEncTagWord s.sending_ct1)
    (hx22 : r.x22 = (rb.sp - 0x10a0#64) + 0x710#64) (hx23 : r.x23 = msgPtr)
    (hx24 : r.x24 = (rb.sp - 0x10a0#64) + 0xee0#64) (hx28 : r.x28 = selfPtr + 0x108#64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hwf : DecoderRecvWf s.receiving_ek)
    (heq : msg.epoch = s.uc.epoch) (hpay : msg.payload = .ek chunk)
    (hnp : !(States.recv K (.ct1Sampled s) msg).isPanic = true)
    (hp_ge : statesRecvPhysNeed deps contracts (.ct1Sampled s) ≤ physAvail)
    (hs_ge : statesRecvSlotsNeed deps contracts (.ct1Sampled s) ≤ slotsAvail)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hpl : SpqrRecvPlacement pl) :
    let spF := rb.sp - 0x10a0#64
    let stackNeed := statesRecvStackNeed deps contracts
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x1df8#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       ptsToUninit spF 0x1b0 ∗
       EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit (spF + 0x3a0#64) 0x370 ∗
       ptsToUninit (spF + 0x710#64) 0x380 ∗
       ptsToUninit (spF + 0xa90#64) 0x570 ∗
       FrameSavedOwn rb stackNeed ∗
       ptsToU64 selfPtr .full (polyEncTagWord s.sending_ct1) ∗
       PolyEncBodyOwn m.Block (selfPtr + 8#64) s.sending_ct1 ∗
       UnchunkedCt1SentOwn m.Block (selfPtr + 0x190#64) .full s.uc ∗
       PolyDecoderOwn m.Block (selfPtr + 0x210#64) .full s.receiving_ek ∗
       MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗
        (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Sampled s) msg
          (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail
          (statesRecvPhysNeed deps contracts (.ct1Sampled s))
          (statesRecvSlotsNeed deps contracts (.ct1Sampled s))
          stackNeed).post rb rb') := by
  dsimp only
  refine reaches_with_subAtom statesRecvAtom ct1SampledEkEntrySubAtom 0x1df8 0 hcode rfl
    ct1SampledEkEntrySubAtom_ok fun _ _ _ => ?_
  sym_steps 1
  have hpc : (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8).atomAddr
      ct1SampledEkEntrySubAtom.id + 4#64 = pl.atomAddr statesRecvAtom.id + 0x1dfc#64 := by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc]
  refine reaches_drop_subAtom ct1SampledEkEntrySubAtom
    (shiftAtomPl pl statesRecvAtom.id ct1SampledEkEntrySubAtom.id 0x1df8) ?_
  refine reaches_bind_regs fun rCur hrCur => ?_
  exact Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (ct1Sampled_ek_0x1dfc_reaches deps contracts rb rCur outPtr selfPtr msgPtr dqMsg dqLog logVal
      s msg chunk false w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 physAvail slotsAvail
      hsp16 hsp_bnd (by rw [hrCur]; exact hrsp) (by rw [hrCur]; exact hx29)
      (by rw [hrCur]; exact hx19) (by rw [hrCur]; exact hx1)
      (by rw [hrCur]; exact hx20) (by rw [hrCur]; exact hx21)
      (by rw [hrCur]; exact hx22) (by rw [hrCur]; exact hx23)
      (by rw [hrCur]; exact hx24) (by rw [hrCur]; rfl) (by rw [hrCur]; exact hx28)
      hout_al hout_bnd hself_al hself_bnd hb1d0 hb1e0 hb210 hb390
      hwf heq (Or.inl ⟨rfl, hpay⟩) hnp hp_ge hs_ge hcode hpl)

end LibsignalBinary.Proofs.Spqr.StatesRecvArmCt1SampledEk
