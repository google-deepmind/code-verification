/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.Defs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom
import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtPack
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtNoHdrBlocks
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtNoHdr
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAckBlocks
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAckBraid

/-!
# SPQR v1.6.0 `States::recv` `SendCt` Arms (`StatesRecvArmSendCt`)

Top-level `AbiCallOk` proofs for `States.noHeaderReceived` (`tagWord = 7#64`, `0x05f0`) and
`States.ct1Acknowledged` (`tagWord = 11#64`, `0x01e8`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCt

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow
  CodeAtomLoaded
  ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn
  sepConj_assoc sepConj_mono
  sepExists_intro sepExists_elim
  pure_sepConj_intro_left bupd_intro
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Chunk Message MlKem States StatesResult spqrAuthApi spqrPolyApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  extMaxLogLevelFilterSym vecNoneNicheWord
  ChunkOwn MessageOwn PolyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn UnchunkedCt1SentOwn
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  DecoderRecvWf LogFilterOff SpqrRecvCodeCtx SpqrRecvPlacement StatesWf
  relocatable_chunkedCt2SampledOwn resultErrNicheWord
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  Ct1AckRecvEkResOwn SpqrChunkedRecvContracts
  ct1AckRecvEkChunkSpec_frameX16 ct1AckRecvEkChunkSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  bupd_uninit_join_off bupd_uninit_join_zero bupd_uninit_ptsTo bupd_uninit_u64
  epoch_gt_decide epoch_lt_decide epoch_trichotomy
  leBytes64_length memcpy_pure ptsTo_merge_off ptsTo_merge_zero
  reaches_bupd_focus reaches_open_exists reaches_pure_focus reaches_reloc_focus
  reaches_split_uninit_focus reaches_to_uninit
  relocatable_spqrErrorOwn sp_sub_add_bnd_al8
  statesRecvPhysNeed statesRecvSlotsNeed statesRecvStackNeed
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_veneer_none
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  EpilogueStageOwn FrameSavedOwn SavedRegsOwn ValidRecvTagEntry
  epilogueStage_reclaim prologue_dispatch_ok spF_mod16 states_recv_err_epilogue
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAux (
  Ct1SentVecs78 WordsOwn codeCtx_statesRecv codeCtx_statesRecvJt
  messageOwn_expose_chunk messageOwn_expose_tag msgTagByte msgTagByte_ek msgTagByte_ne_ek
  ptsTo_eq_wordsOwn_zero relocatable_ct1SentVecs78 stackNeed_bounds
  word64OfBytesLE_append_left word64OfBytesLE_mid
  wordsBytes wordsBytes_eq_zero wordsOwn_bupd_uninit_zero
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtPack (
  Ct1AckTy ct1Ack_recv_ek_eq ct1Ack_recv_ek_nopanic
  ct1Ack_recv_gt ct1Ack_recv_lt ct1Ack_recv_non_ek
  unchunkedCt1Sent_reloc_word0
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtNoHdrBlocks (reaches_subAtom_focus)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtNoHdr (arm_noHeaderReceived_ok_aux)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAckBlocks (
  ct1Ack_epoch_gt ct1Ack_self_0ea0
  subCt1AckEntry subCt1AckEntry_ok subCt1AckMid subCt1AckMid_ok
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCtAckBraid (
  ct1Ack_done_0ce0 ct1Ack_still_0ce0
)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30
  ct1AckRecvEkChunkSpec_frameX16 ct1AckRecvEkChunkSpec_frameX30

/-! ## 1. `States.noHeaderReceived` Public Theorem (`tagWord = 7#64`, `0x05f0`) -/

/-- `AbiCallOk` for the `States.noHeaderReceived` (`tagWord = 7#64`, `0x05f0`) arm. -/
theorem arm_noHeaderReceived_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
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
        (statesRecvStackNeed deps contracts)) :=
  arm_noHeaderReceived_ok_aux deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal
    s msg physAvail slotsAvail hctx hpl hwf

/-! ## 2. `States.ct1Acknowledged` Equal-Epoch Dispatch (`0x0cbc`) -/

set_option maxHeartbeats 400000 in
private theorem ct1Ack_eq_epoch {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (rb : MachineRegs) {r : MachineRegs} (stackNeed : Nat) (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : Ct1AckTy F) (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (fullBs tailSelf : List (BitVec 8)) (Hrec : SepProp)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1d0 b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8))
    (hsp16 : rb.sp.toNat % 16 = 0) (hsp_bnd : 0x10a0 ≤ rb.sp.toNat) (hstk : 0x10a0 ≤ stackNeed)
    (hsn_ack : contracts.ct1AckSN ≤ stackNeed - 0x10a0)
    (hrsp : r.sp = rb.sp - 0x10a0#64) (hx19 : r.x19 = outPtr) (hx20 : r.x20 = selfPtr)
    (hx2 : r.x2 = msg.epoch) (hx9 : r.x9 = word64OfBytesLE fullBs 120)
    (hx22 : r.x22 = (rb.sp - 0x10a0#64) + 0x710#64)
    (hx23 : r.x23 = msgPtr)
    (hx25 : r.x25 = (rb.sp - 0x10a0#64) + 0x3a0#64)
    (hx26 : r.x26 = (rb.sp - 0x10a0#64) + 0x818#64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hself_al : selfPtr.toNat % 8 = 0) (hself_bnd : selfPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (heq : msg.epoch = s.uc.epoch) (hwf : DecoderRecvWf s.receiving_ek)
    (hnp : !((States.ct1Acknowledged s).recv K msg).isPanic)
    (hpa : contracts.ct1AckPN s ≤ physAvail) (hsa : contracts.ct1AckSlN s ≤ slotsAvail)
    (hfull : fullBs.length = 528) (htself : tailSelf.length = 392) (hlog : logVal.toNat ≤ 1)
    (hb1d0 : b1d0.length = 16) (hb1e0 : b1e0.length = 32)
    (hb210 : b210.length = 376) (hb390 : b390.length = 16)
    (hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl)
    (hvcdc : pl.veneerAt statesRecvAtom.id 0xcdc = none)
    (hv2d5c : pl.veneerAt statesRecvAtom.id 0x2d5c = none)
    (hrec : ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo dst .full fullBs ∗ Hrec) ⊢
        UnchunkedCt1SentOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x80#64) .full s.receiving_ek) :
    let spF := rb.sp - 0x10a0#64
    let postOut := (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg
      (.ct1Acknowledged s) msg (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail (statesRecvPhysNeed deps contracts (.ct1Acknowledged s))
      (statesRecvSlotsNeed deps contracts (.ct1Acknowledged s)) stackNeed).post rb rb
    Reaches onExit (pl.atomAddr statesRecvAtom.id + 0x0cbc#64)
      (ctx ∗ regsOwn r ∗ ptsToUninit outPtr 960 ∗
       EpilogueStageOwn spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 ∗
       ptsToUninit spF 0x1b0 ∗
       ptsTo (spF + 0x3a0#64) .full fullBs ∗ ptsToUninit (spF + 0x5b0#64) 352 ∗
       ptsToUninit (spF + 0x710#64) 0x380 ∗ ptsToUninit (spF + 0xa90#64) 0x570 ∗
       ptsToU64 selfPtr .full 11#64 ∗ ptsTo (selfPtr + 8#64) .full fullBs ∗
       ptsTo (selfPtr + 0x218#64) .full tailSelf ∗
       MessageOwn msgPtr dqMsg msg ∗
       ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ∗
       FrameSavedOwn rb stackNeed ∗ m.Heap physAvail slotsAvail ∗ Hrec)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp stackNeed ∗ postOut) := by
  intro spF postOut
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  by_cases hek : ∃ c : Chunk, msg.payload = .ek c ∨ msg.payload = .ekCt1Ack c
  · rcases hek with ⟨chunk, hp_ek⟩
    have hnp_call := ct1Ack_recv_ek_nopanic heq hp_ek hnp
    have htag_ek := msgTagByte_ek hp_ek
    refine Reaches.mono_pre (show _ ⊢ _ by
      sep_rw [messageOwn_expose_chunk msgPtr dqMsg msg (Or.inr hp_ek)]; exact Entails.rfl) ?_
    refine reaches_open_exists (fun restMsg => ?_) (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_pure_focus (φ := (msgPtr + 0x0a#64).toNat + 34 ≤ 2 ^ 64 ∧
      ((ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg (msgTagByte msg.payload) ∗
        ChunkOwn (msgPtr + 0x0a#64) dqMsg chunk ∗ restMsg) ⊢ MessageOwn msgPtr dqMsg msg))
      (fun ⟨hcbnd, hmsg_rec⟩ => ?_) (hperm := by sep_frame; try exact Entails.rfl)
    -- Reclaim unused `0x3a0` copy (`528 + 352 = 0x370`) and split `0x710..0x1000` (`0x218 + 0x6d8`):
    have hu_3a0 := bupd_uninit_join_off (o1 := 0x3a0) (o2 := 0x5b0) (n1 := 528) (n2 := 352)
      (n := 0x370) spF (bupd_uninit_ptsTo (spF + 0x3a0#64) fullBs hfull)
      (bupd_intro (ptsToUninit (spF + 0x5b0#64) 352))
    have hu_710_8f0 := bupd_uninit_join_off (o1 := 0x710) (o2 := 0xa90) (n1 := 0x380) (n2 := 0x570)
      (n := 0x8f0) spF (bupd_intro (ptsToUninit (spF + 0x710#64) 0x380))
      (bupd_intro (ptsToUninit (spF + 0xa90#64) 0x570))
    refine reaches_bupd_focus hu_3a0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_bupd_focus hu_710_8f0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_split_uninit_focus (spF + 0x710#64) 0x218 0x6d8 ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    -- Reconstruct `UnchunkedCt1SentOwn ∗ PolyDecoderOwn` at `selfPtr + 8`:
    have hs_self := hrec (selfPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 528) (by omega))
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hs_self
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hs_self]; exact Entails.rfl) ?_
    have hlog_pack :
        ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢ LogFilterOff pl dqLog logVal :=
      pure_sepConj_intro_left hlog Entails.rfl
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hlog_pack]; exact Entails.rfl) ?_
    have hr_eq : r =
        { r with
          sp := spF, x19 := outPtr, x20 := selfPtr, x2 := msg.epoch,
          x22 := spF + 0x710#64, x23 := msgPtr, x26 := spF + 0x818#64 } := by
      cases r; dsimp [spF] at hrsp hx19 hx20 hx2 hx22 hx23 hx26 ⊢
      simp [hrsp, hx19, hx20, hx2, hx22, hx23, hx26]
    have hfs : FrameSavedOwn rb stackNeed = (SavedRegsOwn rb ∗ StackBelow spF (stackNeed - 0x10a0)) := rfl
    rw [hr_eq, hfs]
    refine reaches_subAtom_focus statesRecvAtom subCt1AckMid 0x0cbc 0 hcode rfl subCt1AckMid_ok
      (fun hsub _ liftAtom => ?_)
    have hv20 : (shiftAtomPl pl statesRecvAtom.id subCt1AckMid.id 0x0cbc).veneerAt
        subCt1AckMid.id 0x20 = none := shiftAtomPl_veneer_none rfl hvcdc
    have ⟨h710_bnd218, h710_al8⟩ := sp_sub_add_bnd_al8 (off := 0x710) (sz := 0x218)
      hsp16 hsp_bnd (by decide) (by decide) (by decide) (by decide)
    have hself8_al : (selfPtr + 8#64).toNat % 8 = 0 := by
      have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
      have hm : (selfPtr.toNat + 8) % 2 ^ 64 = selfPtr.toNat + 8 := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_add, h8, hm]; omega
    have hself8_bnd : (selfPtr + 8#64).toNat + 0x210 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 8) (n2 := 0x210) (by omega)
    have h710_le : (spF + 0x710#64).toNat ≤ 18446744073709551080 := Nat.le_sub_of_add_le h710_bnd218
    have hself8_le : (selfPtr + 8#64).toNat ≤ 18446744073709551088 := Nat.le_sub_of_add_le hself8_bnd
    have hmsg_le : (msgPtr + 0x0a#64).toNat ≤ 18446744073709551582 := Nat.le_sub_of_add_le hcbnd
    sym_steps 3
    sym_branch hbr_tag
    · exfalso
      cases hp : msg.payload <;> simp [hp, msgTagByte] at htag_ek <;>
        (revert hbr_tag; simp [hp, msgTagByte])
    · sym_steps 4
      sym_call (liftAtom (contracts.ct1_ack_ok (spF + 0x710#64) (selfPtr + 8#64) (msgPtr + 0x0a#64)
        dqMsg s msg.epoch chunk dqLog logVal physAvail slotsAvail) (by decide))
      refine reaches_open_exists (fun pa' => ?_) (hperm := by sep_frame; try exact Entails.rfl)
      refine reaches_open_exists (fun sa' => ?_) (hperm := by sep_frame; try exact Entails.rfl)
      refine reaches_pure_focus (φ := physAvail - contracts.ct1AckPN s ≤ pa' ∧
        slotsAvail - contracts.ct1AckSlN s ≤ sa') (fun ⟨hpa', hsa'⟩ => ?_)
        (hperm := by sep_frame; try exact Entails.rfl)
      have hself_recl :
          (ptsToU64 selfPtr .full 11#64 ∗
           (ptsToUninit (selfPtr + 8#64) 0x210 ∗ ptsTo (selfPtr + 0x218#64) .full tailSelf)) ⊢
            |==> ptsToUninit selfPtr 0x3a0 :=
        bupd_uninit_join_zero (n1 := 8) (n2 := 920) (n := 0x3a0) selfPtr
          (bupd_uninit_u64 selfPtr 11#64)
          (bupd_uninit_join_off (o1 := 8) (o2 := 0x218) (n1 := 0x210) (n2 := 392) (n := 920) selfPtr
            (bupd_intro (ptsToUninit (selfPtr + 8#64) 0x210))
            (bupd_uninit_ptsTo (selfPtr + 0x218#64) tailSelf htself))
      refine reaches_bupd_focus hself_recl ?_ (hperm := by sep_frame; try exact Entails.rfl)
      refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hmsg_rec]; exact Entails.rfl) ?_
      rcases hres : s.recv_ek_chunk K msg.epoch chunk with (err | _) | (s' | ct2s)
      · -- `.error (.err err)` -> `0x1788`:
        dsimp only [Ct1AckRecvEkResOwn]
        refine reaches_open_exists (fun tail504 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
        refine reaches_pure_focus (φ := (spF + 0x710#64).toNat + 0x218 ≤ 2 ^ 64 ∧ tail504.length = 504)
          (fun ⟨hbnd710, ht504⟩ => ?_) (hperm := by sep_frame; try exact Entails.rfl)
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        have hbnd718 : (spF + 0x718#64).toNat + 24 ≤ 2 ^ 64 := by
          have := add_ofNat_bound (ptr := spF + 0x710#64) (n1 := 8) (n2 := 24) (by omega)
          simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using this
        refine reaches_reloc_focus (relocatable_spqrErrorOwn err) hbnd718
          (fun bsErr Herr hbs24 hrecErr => ?_) (hperm := by sep_frame; try exact Entails.rfl)
        rw [ptsTo_eq_wordsOwn_zero (spF + 0x718#64) 3 (by decide) hbs24]
        dsimp only [WordsOwn, EpilogueStageOwn, Nat.reduceAdd]
        simp only [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        refine Reaches.mono_pre
          (show _ ⊢ (CodeAtomLoaded subCt1AckMid (shiftAtomPl pl statesRecvAtom.id subCt1AckMid.id 0x0cbc) ∗ ctx) ∗ _
            by sep_frame; try exact Entails.rfl) ?_
        sym_steps 7
        rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
        have hu_lo := bupd_uninit_join_zero (n1 := 0x1b0) (n2 := 24) (n := 0x1c8) spF
          (bupd_intro (ptsToUninit spF 0x1b0))
          (bupd_uninit_join_off (o1 := 0x1b0) (o2 := 0x1b8) (n1 := 8) (n2 := 16) (n := 24) spF
            (bupd_uninit_u64 (spF + 0x1b0#64) w1b0)
            (bupd_uninit_join_off (o1 := 0x1b8) (o2 := 0x1c0) (n1 := 8) (n2 := 8) (n := 16) spF
              (bupd_uninit_u64 (spF + 0x1b8#64) w1b8) (bupd_uninit_u64 (spF + 0x1c0#64) w1c0)))
        have hu_stage_hi := bupd_uninit_join_off (o1 := 0x1d0) (o2 := 0x1e0) (n1 := 16) (n2 := 448)
          (n := 464) spF (bupd_uninit_ptsTo (spF + 0x1d0#64) b1d0 hb1d0)
          (bupd_uninit_join_off (o1 := 0x1e0) (o2 := 0x200) (n1 := 32) (n2 := 416) (n := 448) spF
            (bupd_uninit_ptsTo (spF + 0x1e0#64) b1e0 hb1e0)
            (bupd_uninit_join_off (o1 := 0x200) (o2 := 0x208) (n1 := 8) (n2 := 408) (n := 416) spF
              (bupd_uninit_u64 (spF + 0x200#64) w200)
              (bupd_uninit_join_off (o1 := 0x208) (o2 := 0x210) (n1 := 8) (n2 := 400) (n := 408) spF
                (bupd_intro (ptsToUninit (spF + 0x208#64) 8))
                (bupd_uninit_join_off (o1 := 0x210) (o2 := 0x388) (n1 := 376) (n2 := 24) (n := 400) spF
                  (bupd_uninit_ptsTo (spF + 0x210#64) b210 hb210)
                  (bupd_uninit_join_off (o1 := 0x388) (o2 := 0x390) (n1 := 8) (n2 := 16) (n := 24) spF
                    (bupd_intro (ptsToUninit (spF + 0x388#64) 8))
                    (bupd_uninit_ptsTo (spF + 0x390#64) b390 hb390))))))
        have hu_710 := bupd_uninit_join_off (o1 := 0x710) (o2 := 0x718) (n1 := 8) (n2 := 0x8e8)
          (n := 0x8f0) spF (bupd_uninit_u64 (spF + 0x710#64) resultErrNicheWord)
          (bupd_uninit_join_off (o1 := 0x718) (o2 := 0x730) (n1 := 24) (n2 := 0x8d0) (n := 0x8e8) spF
            (wordsOwn_bupd_uninit_zero (spF + 0x718#64) 3 (by decide) hbs24)
            (bupd_uninit_join_off (o1 := 0x730) (o2 := 0x928) (n1 := 504) (n2 := 0x6d8) (n := 0x8d0) spF
              (bupd_uninit_ptsTo (spF + 0x730#64) tail504 ht504)
              (bupd_intro (ptsToUninit (spF + 0x928#64) 0x6d8))))
        have hu_hi := bupd_uninit_join_off (o1 := 0x1d0) (o2 := 0x3a0) (n1 := 464) (n2 := 0xc60)
          (n := 0xe30) spF hu_stage_hi
          (bupd_uninit_join_off (o1 := 0x3a0) (o2 := 0x710) (n1 := 0x370) (n2 := 0x8f0) (n := 0xc60)
            spF (bupd_intro (ptsToUninit (spF + 0x3a0#64) 0x370)) hu_710)
        refine reaches_bupd_focus hu_lo ?_ (hperm := by sep_frame; try exact Entails.rfl)
        refine reaches_bupd_focus hu_hi ?_ (hperm := by
          dsimp only [WordsOwn, Nat.reduceAdd]
          simp only [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
          sep_frame; try exact Entails.rfl)
        have herr_bytes :
            leBytes64 (word64OfBytesLE bsErr 0) ++
              (leBytes64 (word64OfBytesLE bsErr 8) ++ leBytes64 (word64OfBytesLE bsErr 16)) = bsErr := by
          simpa [wordsBytes, List.append_nil] using wordsBytes_eq_zero (n := 3) hbs24
        refine Reaches.mono_post (fun _ => ?_)
          (Reaches.mono_pre (by dsimp only [FrameSavedOwn, ptsToU64]; sep_frame; try sep_cancel)
            (states_recv_err_epilogue (F := F) m.Block rb _ stackNeed outPtr
              (word64OfBytesLE bsErr 8) err Herr
              (postRest := ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗
                m.Heap pa' sa' ∗ LogFilterOff pl dqLog logVal)
              hsp16 hsp_bnd hstk (by rfl) (by rfl) hout_al hout_bnd hcode
              (by
                rw [herr_bytes]
                exact hrecErr (outPtr + 8#64)
                  (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega)))))
        refine sepConj_mono Entails.rfl (sepExists_elim fun rb' =>
          Entails.trans
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)))
            (sepExists_intro
              (fun rb'' => ⌜CalleeSavedPreserved rb rb''⌝ ∗ regsOwn rb'' ∗
                StackBelow rb.sp stackNeed ∗ postOut) rb'))
        dsimp only [postOut, statesRecvSpec, statesRecvPhysNeed, statesRecvSlotsNeed]
        rw [ct1Ack_recv_ek_eq heq hp_ek, hres]; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ pa')
        refine Entails.trans ?_ (sepExists_intro _ sa')
        exact pure_sepConj_intro_left ⟨hpa', hsa'⟩ (by sep_perm)
      · exact absurd (by rw [hres]; rfl : (s.recv_ek_chunk K msg.epoch chunk).isPanic = true)
          (by simpa using hnp_call)
      · -- `.ok (.stillReceiving s')` -> `ct1Ack_still_0ce0`:
        dsimp only [Ct1AckRecvEkResOwn]
        refine reaches_open_exists (fun tail8 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
        refine reaches_pure_focus (φ := (spF + 0x710#64).toNat + 0x218 ≤ 2 ^ 64 ∧ tail8.length = 8 ∧
          DecoderRecvWf s'.receiving_ek) (fun ⟨hbnd710, ht8, _⟩ => ?_)
          (hperm := by sep_frame; try exact Entails.rfl)
        refine Reaches.mono_pre (show _ ⊢ _ by
          sep_rw [unchunkedCt1Sent_reloc_word0 m.Block (spF + 0x710#64) s'.uc]; exact Entails.rfl) ?_
        refine reaches_open_exists (fun bsUc => ?_) (hperm := by sep_frame; try exact Entails.rfl)
        refine reaches_open_exists (fun Huc => ?_) (hperm := by sep_frame; try exact Entails.rfl)
        refine reaches_pure_focus (φ := bsUc.length = 0x80 ∧
          word64OfBytesLE bsUc 0 ≠ vecNoneNicheWord ∧
          word64OfBytesLE bsUc 0 ≠ resultErrNicheWord ∧
          (∀ dst : BitVec 64, dst.toNat + 0x80 ≤ 2 ^ 64 →
            (ptsTo dst .full bsUc ∗ Huc) ⊢ UnchunkedCt1SentOwn m.Block dst .full s'.uc))
          (fun ⟨hbsUc, hn1, hn2, hrecUc⟩ => ?_) (hperm := by sep_frame; try exact Entails.rfl)
        have hadj790 : (spF + 0x710#64) + 0x80#64 = spF + 0x790#64 := by
          simp [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hbnd790 : (spF + 0x790#64).toNat + 0x190 ≤ 2 ^ 64 := by
          have := add_ofNat_bound (ptr := spF + 0x710#64) (n1 := 0x80) (n2 := 0x190) (by omega)
          simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using this
        rw [hadj790]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        refine reaches_reloc_focus (relocatable_polyDecoderOwn m.Block s'.receiving_ek) hbnd790
          (fun bsDec Hdec hbsDec hrecDec => ?_) (hperm := by sep_frame; try exact Entails.rfl)
        let bsS' := bsUc ++ bsDec
        have hbsS' : bsS'.length = 528 := by simp [bsS', hbsUc, hbsDec]
        have hmS' : (ptsTo (spF + 0x710#64) .full bsUc ∗ ptsTo (spF + 0x790#64) .full bsDec) =
            ptsTo (spF + 0x710#64) .full bsS' := by
          rw [← hadj790]; exact ptsTo_merge_zero (spF + 0x710#64) 0x80 bsUc bsDec hbsUc (by omega)
        have hw0_eq : word64OfBytesLE bsS' 0 = word64OfBytesLE bsUc 0 :=
          word64OfBytesLE_append_left (by omega)
        have hw0_n1 : word64OfBytesLE bsS' 0 ≠ vecNoneNicheWord := by rw [hw0_eq]; exact hn1
        have hw0_n2 : word64OfBytesLE bsS' 0 ≠ resultErrNicheWord := by rw [hw0_eq]; exact hn2
        have hrecS' : ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
            (ptsTo dst .full bsS' ∗ (Huc ∗ Hdec)) ⊢
              UnchunkedCt1SentOwn m.Block dst .full s'.uc ∗
              PolyDecoderOwn m.Block (dst + 0x80#64) .full s'.receiving_ek := by
          intro dst hdst
          rw [← ptsTo_merge_zero dst 0x80 bsUc bsDec hbsUc (by omega)]
          refine Entails.trans (by sep_perm)
            (sepConj_mono (hrecUc dst (by omega))
              (hrecDec (dst + 0x80#64) (add_ofNat_bound (n1 := 0x80) (n2 := 0x190) (by omega))))
        rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
        refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [Entails.of_eq hmS']; exact Entails.rfl) ?_
        refine Reaches.mono_pre
          (by dsimp only [FrameSavedOwn]; sep_frame; try sep_cancel)
          (ct1Ack_still_0ce0 deps rb stackNeed outPtr s' bsS' tail8 (Huc ∗ Hdec)
            (ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap pa' sa' ∗
              LogFilterOff pl dqLog logVal)
            postOut w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
            hsp16 hsp_bnd hstk (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hout_al hout_bnd
            hbsS' ht8 hw0_n1 hw0_n2 hb1d0 hb1e0 hb210 hb390 hcode hv2d5c hrecS' ?_)
        dsimp only [postOut, statesRecvSpec, statesRecvPhysNeed, statesRecvSlotsNeed]
        rw [ct1Ack_recv_ek_eq heq hp_ek, hres]; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ pa')
        refine Entails.trans ?_ (sepExists_intro _ sa')
        exact pure_sepConj_intro_left ⟨hpa', hsa'⟩ (by sep_perm)
      · -- `.ok (.done ct2s)` -> `ct1Ack_done_0ce0`:
        have hlog_drop : LogFilterOff pl dqLog logVal ⊢
            ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal :=
          Carbon.sepConj_elim_right _ _
        refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hlog_drop]; exact Entails.rfl) ?_
        dsimp only [Ct1AckRecvEkResOwn]
        refine reaches_open_exists (fun tail72 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
        refine reaches_pure_focus (φ := (spF + 0x710#64).toNat + 0x218 ≤ 2 ^ 64 ∧ tail72.length = 72)
          (fun ⟨hbnd710, ht72⟩ => ?_) (hperm := by sep_frame; try exact Entails.rfl)
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        have hbnd718 : (spF + 0x718#64).toNat + 456 ≤ 2 ^ 64 := by
          have := add_ofNat_bound (ptr := spF + 0x710#64) (n1 := 8) (n2 := 456) (by omega)
          simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using this
        refine reaches_reloc_focus (relocatable_chunkedCt2SampledOwn m.Block ct2s) hbnd718
          (fun bsCt2 Hct2 hbsCt2 hrecCt2 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
        rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
        refine Reaches.mono_pre
          (by dsimp only [FrameSavedOwn]; sep_frame; try sep_cancel)
          (ct1Ack_done_0ce0 deps rb stackNeed outPtr dqLog logVal ct2s bsCt2 tail72 Hct2
            (ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗ m.Heap pa' sa')
            postOut w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
            hsp16 hsp_bnd hstk (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hout_al hout_bnd
            hbsCt2 ht72 hlog hb1d0 hb1e0 hb210 hb390 hcode hv2d5c hrecCt2 ?_)
        dsimp only [postOut, statesRecvSpec, statesRecvPhysNeed, statesRecvSlotsNeed, LogFilterOff]
        rw [ct1Ack_recv_ek_eq heq hp_ek, hres]; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ pa')
        refine Entails.trans ?_ (sepExists_intro _ sa')
        exact pure_sepConj_intro_left ⟨hpa', hsa'⟩
          (Entails.trans (by sep_perm) (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (pure_sepConj_intro_left hlog Entails.rfl))))))
  · -- Non-`.ek`/`.ekCt1Ack` payload -> `0x0ea0` self-return:
    have h1 : ∀ c : Chunk, msg.payload ≠ .ek c := fun c hc => hek ⟨c, Or.inl hc⟩
    have h2 : ∀ c : Chunk, msg.payload ≠ .ekCt1Ack c := fun c hc => hek ⟨c, Or.inr hc⟩
    have hne_ek := msgTagByte_ne_ek h1 h2
    refine Reaches.mono_pre (show _ ⊢ _ by
      sep_rw [messageOwn_expose_tag msgPtr dqMsg msg]; exact Entails.rfl) ?_
    refine reaches_open_exists (fun restMsg => ?_) (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_pure_focus (φ := (ptsToU64 msgPtr dqMsg msg.epoch ∗
      ptsToU8 (msgPtr + 8#64) dqMsg (msgTagByte msg.payload) ∗ restMsg) ⊢ MessageOwn msgPtr dqMsg msg)
      (fun hmsg_rec => ?_) (hperm := by sep_frame; try exact Entails.rfl)
    have hr_eq : r =
        { r with
          sp := spF, x19 := outPtr, x20 := selfPtr, x23 := msgPtr,
          x25 := spF + 0x3a0#64, x9 := word64OfBytesLE fullBs 120 } := by
      cases r; dsimp [spF] at hrsp hx19 hx20 hx23 hx25 hx9 ⊢
      simp [hrsp, hx19, hx20, hx23, hx25, hx9]
    rw [hr_eq]
    refine reaches_subAtom_focus statesRecvAtom subCt1AckMid 0x0cbc 0 hcode rfl subCt1AckMid_ok
      (fun hsub _ _ => ?_)
    sym_steps 3
    sym_branch hbr_ek
    · rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
      have hu_5b0 := bupd_uninit_join_off (o1 := 0x5b0) (o2 := 0x710) (n1 := 352) (n2 := 0x8f0)
        (n := 0xa50) spF (bupd_intro (ptsToUninit (spF + 0x5b0#64) 352))
        (bupd_uninit_join_off (o1 := 0x710) (o2 := 0xa90) (n1 := 0x380) (n2 := 0x570) (n := 0x8f0)
          spF (bupd_intro (ptsToUninit (spF + 0x710#64) 0x380))
          (bupd_intro (ptsToUninit (spF + 0xa90#64) 0x570)))
      refine reaches_bupd_focus hu_5b0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
      refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hmsg_rec]; exact Entails.rfl) ?_
      refine Reaches.mono_pre (by sep_frame; try sep_cancel)
        (ct1Ack_self_0ea0 deps rb stackNeed outPtr selfPtr s fullBs tailSelf Hrec
          (MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗
            ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
          postOut w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
          hsp16 hsp_bnd hstk (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hout_al hout_bnd
          hfull htself hb1d0 hb1e0 hb210 hb390 hcode hv2d5c hrec ?_)
      dsimp only [postOut, statesRecvSpec, statesRecvPhysNeed, statesRecvSlotsNeed, LogFilterOff]
      rw [ct1Ack_recv_non_ek heq h1 h2]
      refine Entails.trans ?_ (sepExists_intro _ physAvail)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩
        (Entails.trans (by sep_perm)
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
              (pure_sepConj_intro_left hlog Entails.rfl))))))
    · exfalso
      cases hp : msg.payload <;> simp [hp, msgTagByte] at hne_ek <;>
        (revert hbr_ek; simp [hp, msgTagByte])

/-! ## 3. `States.ct1Acknowledged` Public Theorem (`tagWord = 11#64`, `0x01e8`) -/

set_option maxHeartbeats 400000 in
/-- `AbiCallOk` for the `States.ct1Acknowledged` (`tagWord = 11#64`, `0x01e8`) arm. -/
theorem arm_ct1Acknowledged_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged spqrPolyApi (spqrAuthApi F))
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
  have hcode := codeCtx_statesRecv hctx
  have hjt := codeCtx_statesRecvJt hctx
  have ⟨hstk, hsn_dealloc, hsn_drop, _, hsn_ack⟩ := stackNeed_bounds deps contracts
  have hv1f8 := hpl.ven_states_recv 0x1f8 (by decide)
  have hv248 := hpl.ven_states_recv 0x248 (by decide)
  have hv25c := hpl.ven_states_recv 0x25c (by decide)
  have hv270 := hpl.ven_states_recv 0x270 (by decide)
  have hv284 := hpl.ven_states_recv 0x284 (by decide)
  have hv298 := hpl.ven_states_recv 0x298 (by decide)
  have hv2a4 := hpl.ven_states_recv 0x2a4 (by decide)
  have hvcdc := hpl.ven_states_recv 0xcdc (by decide)
  have hv2d5c := hpl.ven_states_recv 0x2d5c (by decide)
  apply AbiCallOk.of_exact_stack; intro rb hsp16
  let stackNeed := statesRecvStackNeed deps contracts
  dsimp only [statesRecvSpec]
  refine reaches_pure_focus (φ :=
    rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
    outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧
    selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧
    msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
    !((States.ct1Acknowledged s).recv K msg).isPanic ∧
    statesRecvPhysNeed deps contracts (.ct1Acknowledged s) ≤ physAvail ∧
    statesRecvSlotsNeed deps contracts (.ct1Acknowledged s) ≤ slotsAvail)
    (fun ⟨hx0, hx1, hx2, _, hout_al, hout_bnd, _, hself_al, hself_bnd, _, _, _, hnp, hpa, hsa⟩ => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  have hst_open : StatesOwn m.Block selfPtr .full (.ct1Acknowledged s) ⊢
      ∃ₛ tail : List (BitVec 8),
        ⌜selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail.length = 392⌝ ∗
        ptsToU64 selfPtr .full 11#64 ∗
        UnchunkedCt1SentOwn m.Block (selfPtr + 8#64) .full s.uc ∗
        PolyDecoderOwn m.Block (selfPtr + 0x88#64) .full s.receiving_ek ∗
        ptsTo (selfPtr + 0x218#64) .full tail := Entails.rfl
  have hlog_open : LogFilterOff pl dqLog logVal ⊢
      ⌜logVal.toNat ≤ 1⌝ ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal := Entails.rfl
  refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hlog_open]; exact Entails.rfl) ?_
  refine reaches_pure_focus (φ := logVal.toNat ≤ 1) (fun hlog => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hst_open]; exact Entails.rfl) ?_
  refine reaches_open_exists (fun tailSelf => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_focus (φ := selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tailSelf.length = 392)
    (fun ⟨_, htself⟩ => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  rw [← hx1] at hself_bnd hself_al
  have htag_x1 : ptsToU64 selfPtr .full 11#64 = ptsToU64 rb.x1 .full 11#64 := by rw [hx1]
  refine Reaches.mono_pre (show _ ⊢ _ by rw [htag_x1]; sep_frame; try exact Entails.rfl)
    (prologue_dispatch_ok rb stackNeed 11#64 0x01e8#64 hsp16 hstk hself_bnd hself_al hcode hjt
      (by unfold ValidRecvTagEntry; simp)
      fun w8 w9 w10 w11 ps0 spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        hsp424 hb1d0 hb1e0 hb210 hb390 hsp_bnd => ?_)
  rw [hx0, hx1, hx2]; rw [hx1] at hself_bnd hself_al
  let spF := rb.sp - 0x10a0#64
  have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp16 hsp_bnd
  refine reaches_to_uninit spF (bs := leBytes64 0#64 ++ spill424) 0x1b0 (by simp [hsp424]) ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  have huc_split :
      UnchunkedCt1SentOwn m.Block (selfPtr + 8#64) .full s.uc ⊢
        ⌜(selfPtr + 8#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗
        Ct1SentVecs78 m.Block (selfPtr + 8#64) s.uc ∗
        ptsToU64 ((selfPtr + 8#64) + 0x78#64) .full s.uc.epoch := by
    unfold UnchunkedCt1SentOwn Ct1SentVecs78; sep_perm
  refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [huc_split]; exact Entails.rfl) ?_
  refine reaches_pure_focus (φ := (selfPtr + 8#64).toNat + 0x80 ≤ 2 ^ 64) (fun _ => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (relocatable_ct1SentVecs78 m.Block s.uc)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 0x78) (by omega))
    (fun bsVecs Hvecs hbsVecs hrecVecs => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_reloc_focus (relocatable_polyDecoderOwn m.Block s.receiving_ek)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 0x88) (n2 := 0x190) (by omega))
    (fun bsDec Hdec hbsDec hrecDec => ?_)
    (hperm := by sep_frame; try exact Entails.rfl)
  let fullBs := bsVecs ++ (leBytes64 s.uc.epoch ++ bsDec)
  have hfull : fullBs.length = 528 := by simp [fullBs, hbsVecs, hbsDec]
  have hw_ep : word64OfBytesLE fullBs 120 = s.uc.epoch := word64OfBytesLE_mid hbsVecs
  have hm_ep_dec :
      (ptsToU64 ((selfPtr + 8#64) + 0x78#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 0x88#64) .full bsDec) =
        ptsTo ((selfPtr + 8#64) + 0x78#64) .full (leBytes64 s.uc.epoch ++ bsDec) := by
    have hadj : (selfPtr + 8#64) + 0x78#64 + 8#64 = selfPtr + 0x88#64 := by
      simp [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [← hadj]
    exact ptsTo_merge_zero ((selfPtr + 8#64) + 0x78#64) 8 (leBytes64 s.uc.epoch) bsDec rfl
      (by simp only [leBytes64_length, hbsDec]; omega)
  have hm_self :
      (ptsTo (selfPtr + 8#64) .full bsVecs ∗
       (ptsToU64 ((selfPtr + 8#64) + 0x78#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 0x88#64) .full bsDec)) =
        ptsTo (selfPtr + 8#64) .full fullBs := by
    rw [hm_ep_dec]
    exact ptsTo_merge_zero (selfPtr + 8#64) 0x78 bsVecs (leBytes64 s.uc.epoch ++ bsDec) hbsVecs
      (by simp only [List.length_append, leBytes64_length, hbsVecs, hbsDec]; omega)
  have hrecFull : ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo dst .full fullBs ∗ (Hvecs ∗ Hdec)) ⊢
        UnchunkedCt1SentOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x80#64) .full s.receiving_ek := by
    intro dst hdst
    rw [← ptsTo_merge_zero dst 0x78 bsVecs (leBytes64 s.uc.epoch ++ bsDec) hbsVecs
          (by simp only [List.length_append, leBytes64_length, hbsVecs, hbsDec]; omega),
        ← ptsTo_merge_zero (dst + 0x78#64) 8 (leBytes64 s.uc.epoch) bsDec rfl
          (by simp only [leBytes64_length, hbsDec]; omega)]
    have hadj : (dst + 0x78#64) + 8#64 = dst + 0x80#64 := by simp [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadj]
    have huc_pack :
        (Ct1SentVecs78 m.Block dst s.uc ∗ ptsToU64 (dst + 0x78#64) .full s.uc.epoch) ⊢
          UnchunkedCt1SentOwn m.Block dst .full s.uc := by
      unfold UnchunkedCt1SentOwn Ct1SentVecs78
      exact pure_sepConj_intro_left (by omega) (by sep_perm)
    refine Entails.trans (by sep_perm)
      (sepConj_mono
        (Entails.trans (sepConj_mono (hrecVecs dst (by omega)) Entails.rfl) huc_pack)
        (hrecDec (dst + 0x80#64) (add_ofNat_bound (ptr := dst) (n1 := 0x80) (n2 := 0x190) (by omega))))
  refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [Entails.of_eq hm_self]; exact Entails.rfl) ?_
  refine reaches_split_uninit_focus (spF + 0x3a0#64) 528 352 ?_
    (hperm := by sep_frame; try exact Entails.rfl)
  refine Reaches.mono_pre (show _ ⊢ _ by
    sep_rw [messageOwn_expose_tag msgPtr dqMsg msg]; exact Entails.rfl) ?_
  refine reaches_open_exists (fun restMsg0 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_focus (φ := (ptsToU64 msgPtr dqMsg msg.epoch ∗
    ptsToU8 (msgPtr + 8#64) dqMsg (msgTagByte msg.payload) ∗ restMsg0) ⊢ MessageOwn msgPtr dqMsg msg)
    (fun hmsg_rec0 => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  dsimp only [FrameSavedOwn]
  refine reaches_subAtom_focus statesRecvAtom subCt1AckEntry 0x01e8 0 hcode rfl subCt1AckEntry_ok
    (fun hsub liftSym _ => ?_)
  have hv10 : (shiftAtomPl pl statesRecvAtom.id subCt1AckEntry.id 0x01e8).veneerAt
      subCt1AckEntry.id 0x10 = none := shiftAtomPl_veneer_none rfl hv1f8
  have ⟨h3a0_bnd, _⟩ := sp_sub_add_bnd_al8 (off := 0x3a0) (sz := 528)
    hsp16 hsp_bnd (by decide) (by decide) (by decide) (by decide)
  have hmc0 := memcpy_pure fullBs (spF + 0x3a0#64) (selfPtr + 8#64) 0x210#64 528 rfl hfull
    h3a0_bnd (add_ofNat_bound (n1 := 8) (n2 := 528) (by omega))
  sym_steps 4
  sym_call (liftSym (deps.memcpy_ok .full fullBs))
  have hsplit_3a0 :
      ptsTo ((rb.sp - 0x10a0#64) + 0x3a0#64) .full fullBs =
        (ptsTo ((rb.sp - 0x10a0#64) + 0x3a0#64) .full bsVecs ∗
         ptsToU64 ((rb.sp - 0x10a0#64) + 0x418#64) .full s.uc.epoch ∗
         ptsTo ((rb.sp - 0x10a0#64) + 0x420#64) .full bsDec) := by
    have hm2 := ptsTo_merge_off (rb.sp - 0x10a0#64) 0x418 0x420 (leBytes64 s.uc.epoch) bsDec
      rfl (by simp only [leBytes64_length, hbsDec]; omega)
    have hm1 := ptsTo_merge_off (rb.sp - 0x10a0#64) 0x3a0 0x418 bsVecs
      (leBytes64 s.uc.epoch ++ bsDec) (by omega)
      (by simp only [List.length_append, leBytes64_length, hbsVecs, hbsDec]; omega)
    dsimp only [ptsToU64, fullBs]; rw [hm2, hm1]
  rw [hsplit_3a0]
  rcases epoch_trichotomy msg.epoch s.uc.epoch with heq | hgt | hlt
  · sym_steps 6
    try simp only [heq, BitVec.le_refl, decide_true]
    sym_steps 2
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [Entails.of_eq hsplit_3a0.symm]; exact Entails.rfl) ?_
    rw [heq] at hmsg_rec0
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hmsg_rec0]; exact Entails.rfl) ?_
    exact Reaches.mono_pre
      (by dsimp only [FrameSavedOwn]; sep_frame; try sep_cancel)
      (ct1Ack_eq_epoch deps contracts rb stackNeed outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg physAvail slotsAvail fullBs tailSelf (Hvecs ∗ Hdec)
        w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        hsp16 hsp_bnd hstk hsn_ack (by rfl) (by rfl) (by rfl) (by exact heq.symm)
        (by exact hw_ep.symm) (by rfl) (by rfl) (by rfl) (by rfl)
        hout_al hout_bnd hself_al hself_bnd
        heq hwf hnp hpa hsa hfull htself hlog hb1d0 hb1e0 hb210 hb390
        hcode hvcdc hv2d5c hrecFull)
  · have ⟨hd_lt, hd_le, hd_le2, hd_eq⟩ := epoch_gt_decide hgt
    sym_steps 6
    try simp only [hd_lt, hd_le, hd_le2, hd_eq]
    sym_steps 4
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hmsg_rec0]; exact Entails.rfl) ?_
    have hself_recl :
        (ptsToU64 selfPtr .full 11#64 ∗
         (ptsTo (selfPtr + 8#64) .full fullBs ∗ ptsTo (selfPtr + 0x218#64) .full tailSelf)) ⊢
          |==> ptsToUninit selfPtr 0x3a0 :=
      bupd_uninit_join_zero (n1 := 8) (n2 := 920) (n := 0x3a0) selfPtr
        (bupd_uninit_u64 selfPtr 11#64)
        (bupd_uninit_join_off (o1 := 8) (o2 := 0x218) (n1 := 528) (n2 := 392) (n := 920) selfPtr
          (bupd_uninit_ptsTo (selfPtr + 8#64) fullBs hfull)
          (bupd_uninit_ptsTo (selfPtr + 0x218#64) tailSelf htself))
    refine reaches_bupd_focus hself_recl ?_ (hperm := by sep_frame; try exact Entails.rfl)
    have hu_lo := bupd_uninit_join_zero (n1 := 0x1b0) (n2 := 496) (n := 0x3a0) spF
      (bupd_intro (ptsToUninit spF 0x1b0))
      (epilogueStage_reclaim spF w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390 hb1d0 hb1e0 hb210 hb390)
    have hu_5b0 := bupd_uninit_join_off (o1 := 0x5b0) (o2 := 0x710) (n1 := 352) (n2 := 0x8f0)
      (n := 0xa50) spF (bupd_intro (ptsToUninit (spF + 0x5b0#64) 352))
      (bupd_uninit_join_off (o1 := 0x710) (o2 := 0xa90) (n1 := 0x380) (n2 := 0x570) (n := 0x8f0)
        spF (bupd_intro (ptsToUninit (spF + 0x710#64) 0x380))
        (bupd_intro (ptsToUninit (spF + 0xa90#64) 0x570)))
    refine reaches_bupd_focus hu_lo ?_ (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_bupd_focus (bupd_uninit_u64 (spF + 0x418#64) s.uc.epoch) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_bupd_focus hu_5b0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
    have hv_rec := hrecVecs (spF + 0x3a0#64) (by omega)
    have hd_rec := hrecDec (spF + 0x420#64) (by
      have := add_ofNat_bound (ptr := spF + 0x3a0#64) (n1 := 0x80) (n2 := 0x190) (by omega)
      simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using this)
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hv_rec]; exact Entails.rfl) ?_
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hd_rec]; exact Entails.rfl) ?_
    refine Reaches.mono_pre
      (by dsimp only [FrameSavedOwn]; sep_frame; try sep_cancel)
      (ct1Ack_epoch_gt deps rb stackNeed outPtr msg.epoch s physAvail slotsAvail
        (ptsToUninit selfPtr 0x3a0 ∗ MessageOwn msgPtr dqMsg msg ∗
          ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
        ((statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Acknowledged s) msg
          (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal) physAvail slotsAvail
          (statesRecvPhysNeed deps contracts (.ct1Acknowledged s))
          (statesRecvSlotsNeed deps contracts (.ct1Acknowledged s)) stackNeed).post rb rb)
        hsp16 hsp_bnd hstk hsn_dealloc hsn_drop (by rfl) (by rfl) (by rfl) hout_bnd
        hcode hv248 hv25c hv270 hv284 hv298 hv2a4 ?_)
    intro pa' hpa'
    dsimp only [statesRecvSpec, statesRecvPhysNeed, statesRecvSlotsNeed, LogFilterOff]
    rw [ct1Ack_recv_gt hgt]
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩
      (Entails.trans (by sep_perm)
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (pure_sepConj_intro_left hlog Entails.rfl))))))
  · have ⟨hd_lt, hd_le, hd_le2, hd_eq⟩ := epoch_lt_decide hlt
    sym_steps 6
    try simp only [hd_lt, hd_le, hd_le2, hd_eq]
    sym_steps 4
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; simp only [← BitVec.ofNat_add, Nat.reduceAdd]
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [Entails.of_eq hsplit_3a0.symm]; exact Entails.rfl) ?_
    refine Reaches.mono_pre (show _ ⊢ _ by sep_rw [hmsg_rec0]; exact Entails.rfl) ?_
    have hu_5b0 := bupd_uninit_join_off (o1 := 0x5b0) (o2 := 0x710) (n1 := 352) (n2 := 0x8f0)
      (n := 0xa50) spF (bupd_intro (ptsToUninit (spF + 0x5b0#64) 352))
      (bupd_uninit_join_off (o1 := 0x710) (o2 := 0xa90) (n1 := 0x380) (n2 := 0x570) (n := 0x8f0)
        spF (bupd_intro (ptsToUninit (spF + 0x710#64) 0x380))
        (bupd_intro (ptsToUninit (spF + 0xa90#64) 0x570)))
    refine reaches_bupd_focus hu_5b0 ?_ (hperm := by sep_frame; try exact Entails.rfl)
    refine Reaches.mono_pre
      (by dsimp only [FrameSavedOwn]; sep_frame; try sep_cancel)
      (ct1Ack_self_0ea0 deps rb stackNeed outPtr selfPtr s fullBs tailSelf (Hvecs ∗ Hdec)
        (MessageOwn msgPtr dqMsg msg ∗ m.Heap physAvail slotsAvail ∗
          ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
        ((statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Acknowledged s) msg
          (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal) physAvail slotsAvail
          (statesRecvPhysNeed deps contracts (.ct1Acknowledged s))
          (statesRecvSlotsNeed deps contracts (.ct1Acknowledged s)) stackNeed).post rb rb)
        w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
        hsp16 hsp_bnd hstk (by rfl) (by rfl) (by rfl) (by rfl) (by exact hw_ep.symm) hout_al hout_bnd
        hfull htself hb1d0 hb1e0 hb210 hb390 hcode hv2d5c hrecFull ?_)
    dsimp only [statesRecvSpec, statesRecvPhysNeed, statesRecvSlotsNeed, LogFilterOff]
    rw [ct1Ack_recv_lt hlt]
    refine Entails.trans ?_ (sepExists_intro _ physAvail)
    refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    exact pure_sepConj_intro_left ⟨by omega, by omega⟩
      (Entails.trans (by sep_perm)
        (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
          (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
            (pure_sepConj_intro_left hlog Entails.rfl))))))

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSendCt
